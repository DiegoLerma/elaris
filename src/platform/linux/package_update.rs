// SPDX-License-Identifier: GPL-3.0-only

//! Detects in-place APT/DNF package replacements on Linux and coordinates a clean relaunch.
//!
//! Package managers replace `/usr/lib{,64}/elaris/{bin,lib,libexec,share}` atomically via
//! temporary files and `rename()` while an older browser process is still running. On-demand
//! helpers (such as `ladybird-media`) can then launch against mismatched shared libraries until
//! the browser restarts. The on-disk checks provide a best-effort consistency guard rather than
//! an OS package-manager transaction lock.

use std::fs::{self, Metadata};
use std::os::unix::fs::MetadataExt;
use std::os::unix::process::CommandExt;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicBool, AtomicU8, AtomicU64, Ordering};
use std::sync::{Mutex, OnceLock, mpsc};
use std::time::{Duration, Instant};

const POLL_INTERVAL: Duration = Duration::from_secs(30);
const SETTLE_INTERVAL: Duration = Duration::from_secs(5);
const NUDGE_COOLDOWN: Duration = Duration::from_secs(5);
const DELETED_SUFFIX: &str = " (deleted)";
const ROOT_UID: u32 = 0;

/// Lifecycle of a detected on-disk Linux package replacement.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
#[repr(u8)]
pub(crate) enum Status {
    #[default]
    Idle = 0,
    RestartRequired = 1,
    Restarting = 2,
}

impl Status {
    fn from_u8(value: u8) -> Self {
        match value {
            1 => Self::RestartRequired,
            2 => Self::Restarting,
            _ => Self::Idle,
        }
    }
}

/// Outcome of re-checking the package tree before initiating a coordinated restart.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum RestartCheck {
    Ready,
    Updating,
    Unavailable,
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct Baseline {
    running_exe: (u64, u64),
    initial_tree: Option<TreeFingerprint>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct Installation {
    manager: &'static str,
    prefix: PathBuf,
    executable: PathBuf,
    baseline: Baseline,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct TreeFingerprint {
    executable: (u64, u64),
    executable_size: u64,
    executable_mtime: (i64, i64),
    bridge: (u64, u64),
    bridge_size: u64,
    bridge_mtime: (i64, i64),
    dir_mtimes: [(i64, i64); 4],
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Candidate {
    Unchanged,
    Changed(TreeFingerprint),
    Unavailable,
}

#[derive(Debug, Default)]
struct WatcherState {
    status: Status,
    pending: Option<TreeFingerprint>,
    confirmed: Option<TreeFingerprint>,
    toast_dismissed: bool,
    approved: Option<TreeFingerprint>,
}

impl WatcherState {
    /// Applies one on-disk inspection. Returns whether visible UI state changed and whether
    /// another quick check is needed to confirm the package tree settled.
    fn apply(&mut self, candidate: Candidate) -> (bool, bool) {
        if self.status == Status::Restarting {
            return (false, false);
        }
        match candidate {
            Candidate::Unchanged | Candidate::Unavailable => {
                self.pending = None;
                let changed = self.status != Status::Idle;
                if changed {
                    self.status = Status::Idle;
                    self.confirmed = None;
                    self.toast_dismissed = false;
                    self.approved = None;
                }
                (changed, false)
            }
            Candidate::Changed(fingerprint) => match self.status {
                Status::Idle => {
                    if self.pending == Some(fingerprint) {
                        self.pending = None;
                        self.status = Status::RestartRequired;
                        self.confirmed = Some(fingerprint);
                        self.toast_dismissed = false;
                        (true, false)
                    } else {
                        self.pending = Some(fingerprint);
                        (false, true)
                    }
                }
                Status::RestartRequired => {
                    if self.confirmed == Some(fingerprint) {
                        self.pending = None;
                        (false, false)
                    } else if self.pending == Some(fingerprint) {
                        // A second upgrade settled on disk; re-show the notice for the new build.
                        self.pending = None;
                        self.confirmed = Some(fingerprint);
                        let changed = std::mem::replace(&mut self.toast_dismissed, false);
                        (changed, false)
                    } else {
                        self.pending = Some(fingerprint);
                        (false, true)
                    }
                }
                Status::Restarting => (false, false),
            },
        }
    }

    /// Returns the confirmed build only when it is ready and no newer replacement is settling.
    fn restart_target(&self) -> Result<TreeFingerprint, RestartCheck> {
        if self.status != Status::RestartRequired {
            return Err(RestartCheck::Unavailable);
        }
        if self.pending.is_some() {
            return Err(RestartCheck::Updating);
        }
        self.confirmed.ok_or(RestartCheck::Unavailable)
    }

    fn begin_restart(&mut self) -> bool {
        if self.restart_target().is_err() {
            return false;
        }
        self.status = Status::Restarting;
        self.approved = None;
        true
    }

    fn approve_restart(&mut self) -> bool {
        if self.status != Status::Restarting {
            return false;
        }
        let Some(confirmed) = self.confirmed else {
            return false;
        };
        self.approved = Some(confirmed);
        true
    }

    fn cancel_restart(&mut self) -> bool {
        let changed = self.status == Status::Restarting || self.approved.is_some();
        self.approved = None;
        if self.status == Status::Restarting {
            self.status = if self.confirmed.is_some() {
                Status::RestartRequired
            } else {
                Status::Idle
            };
        }
        changed
    }

    fn dismiss_toast(&mut self) -> bool {
        if self.status != Status::RestartRequired || self.toast_dismissed {
            return false;
        }
        self.toast_dismissed = true;
        true
    }

    fn should_show_toast(&self) -> bool {
        self.status == Status::RestartRequired && !self.toast_dismissed
    }

    fn take_approved(&mut self) -> Option<TreeFingerprint> {
        self.approved.take()
    }
}

struct Shared {
    state: WatcherState,
    nudge: Option<mpsc::SyncSender<()>>,
    last_nudge: Option<Instant>,
}

static INSTALLATION: OnceLock<Option<Installation>> = OnceLock::new();
static SHARED: OnceLock<Mutex<Shared>> = OnceLock::new();
static REVISION: AtomicU64 = AtomicU64::new(0);
static STATUS: AtomicU8 = AtomicU8::new(Status::Idle as u8);
static SHOW_TOAST: AtomicBool = AtomicBool::new(false);

#[cfg(all(test, not(all(feature = "update-preview", debug_assertions))))]
thread_local! {
    static TEST_STATUS: std::cell::Cell<Option<Status>> = const { std::cell::Cell::new(None) };
}

fn publish_atomics(state: &WatcherState) {
    STATUS.store(state.status as u8, Ordering::Release);
    SHOW_TOAST.store(state.should_show_toast(), Ordering::Release);
}

fn shared() -> &'static Mutex<Shared> {
    SHARED.get_or_init(|| {
        Mutex::new(Shared {
            state: WatcherState::default(),
            nudge: None,
            last_nudge: None,
        })
    })
}

fn lock_shared(shared: &Mutex<Shared>) -> std::sync::MutexGuard<'_, Shared> {
    shared
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner)
}

fn lock() -> std::sync::MutexGuard<'static, Shared> {
    lock_shared(shared())
}

fn installation() -> Option<&'static Installation> {
    INSTALLATION
        .get_or_init(|| {
            let exe = std::env::current_exe().ok()?;
            let (manager, prefix, executable) = classify_executable(&exe)?;
            let running = fs::metadata("/proc/self/exe").ok()?;
            let running_exe = (running.dev(), running.ino());
            let initial_tree =
                read_tree_fingerprint(&prefix, ROOT_UID).filter(|fp| fp.executable == running_exe);
            Some(Installation {
                manager,
                prefix,
                executable,
                baseline: Baseline {
                    running_exe,
                    initial_tree,
                },
            })
        })
        .as_ref()
}

/// Captures the running native package installation before an upgrade can unlink `/proc/self/exe`.
pub(crate) fn capture_installation() {
    let _ = installation();
}

/// The native Linux package manager that owns this installation, if any.
pub(crate) fn package_manager() -> Option<&'static str> {
    installation().map(|installation| installation.manager)
}

/// Starts the background check on native APT/DNF installations.
pub(crate) fn start() {
    static STARTED: OnceLock<()> = OnceLock::new();
    STARTED.get_or_init(|| {
        let Some(installation) = installation().cloned() else {
            return;
        };
        let (send, receive) = mpsc::sync_channel(1);
        lock().nudge = Some(send);
        if let Err(error) = std::thread::Builder::new()
            .name("elaris-package-watch".to_owned())
            .spawn(move || {
                watch_loop_with(
                    shared(),
                    installation,
                    receive,
                    ROOT_UID,
                    POLL_INTERVAL,
                    SETTLE_INTERVAL,
                    true,
                )
            })
        {
            elaris_core::log::warn!(
                "platform",
                "could not start Linux package update watcher: {error}"
            );
            lock().nudge = None;
        }
    });
}

/// Requests an immediate check when a window regains focus, rate-limited to avoid busy work.
pub(crate) fn nudge() {
    if installation().is_none() {
        return;
    }
    let mut shared = lock();
    if shared.nudge.is_none() {
        return;
    }
    let now = Instant::now();
    if shared
        .last_nudge
        .is_some_and(|previous| now.saturating_duration_since(previous) < NUDGE_COOLDOWN)
    {
        return;
    }
    shared.last_nudge = Some(now);
    if let Some(sender) = shared.nudge.as_ref() {
        let _ = sender.try_send(());
    }
}

fn force_nudge_shared(shared: &Mutex<Shared>) {
    if let Some(sender) = lock_shared(shared).nudge.as_ref() {
        let _ = sender.try_send(());
    }
}

pub(crate) fn status() -> Status {
    #[cfg(all(test, not(all(feature = "update-preview", debug_assertions))))]
    if let Some(status) = TEST_STATUS.get() {
        return status;
    }
    Status::from_u8(STATUS.load(Ordering::Acquire))
}

#[cfg(all(test, not(all(feature = "update-preview", debug_assertions))))]
pub(crate) fn with_test_status<T>(status: Status, run: impl FnOnce() -> T) -> T {
    struct Reset(Option<Status>);
    impl Drop for Reset {
        fn drop(&mut self) {
            TEST_STATUS.set(self.0);
        }
    }
    let _reset = Reset(TEST_STATUS.replace(Some(status)));
    run()
}

pub(crate) fn revision() -> u64 {
    REVISION.load(Ordering::Acquire)
}

pub(crate) fn should_show_toast() -> bool {
    SHOW_TOAST.load(Ordering::Acquire)
}

pub(crate) fn dismiss_toast() {
    let changed = {
        let mut shared = lock();
        let changed = shared.state.dismiss_toast();
        publish_atomics(&shared.state);
        changed
    };
    if changed {
        wake();
    }
}

/// Revalidates that the confirmed package replacement is still intact on disk before quitting.
pub(crate) fn prepare_restart() -> RestartCheck {
    let Some(installation) = installation() else {
        return RestartCheck::Unavailable;
    };
    prepare_restart_with(shared(), installation, ROOT_UID, true)
}

fn prepare_restart_with(
    shared: &Mutex<Shared>,
    installation: &Installation,
    expected_uid: u32,
    publish: bool,
) -> RestartCheck {
    // Release the lock before branching; when `Updating` is returned here, `pending` is already
    // populated and the watcher is in its settle window.
    let target = lock_shared(shared).state.restart_target();
    let expected = match target {
        Ok(expected) => expected,
        Err(other) => return other,
    };
    let candidate = inspect_candidate(&installation.prefix, &installation.baseline, expected_uid);
    match evaluate_restart_candidate(expected, candidate, installation.executable.exists()) {
        RestartCheck::Ready => RestartCheck::Ready,
        RestartCheck::Updating => {
            force_nudge_shared(shared);
            RestartCheck::Updating
        }
        RestartCheck::Unavailable => {
            let changed = {
                let mut guard = lock_shared(shared);
                let (changed, _) = guard.state.apply(candidate);
                if publish {
                    publish_atomics(&guard.state);
                }
                changed
            };
            if publish && changed {
                wake();
            }
            RestartCheck::Unavailable
        }
    }
}

fn evaluate_restart_candidate(
    expected: TreeFingerprint,
    candidate: Candidate,
    executable_present: bool,
) -> RestartCheck {
    match candidate {
        Candidate::Changed(found) if found == expected => RestartCheck::Ready,
        // A newer package appeared on disk or is mid-unpack; let the watcher settle it first.
        Candidate::Changed(_) => RestartCheck::Updating,
        Candidate::Unavailable if executable_present => RestartCheck::Updating,
        Candidate::Unchanged | Candidate::Unavailable => RestartCheck::Unavailable,
    }
}

pub(crate) fn begin_restart() -> bool {
    let started = {
        let mut shared = lock();
        let started = shared.state.begin_restart();
        publish_atomics(&shared.state);
        started
    };
    if started {
        wake();
    }
    started
}

/// Re-checks the confirmed build on disk before authorizing `tx.quit()`, so a replacement that
/// begins while pages handle `beforeunload` cancels shutdown instead of exiting without relaunch.
pub(crate) fn approve_restart() -> RestartCheck {
    let Some(installation) = installation() else {
        return RestartCheck::Unavailable;
    };
    approve_restart_with(shared(), installation, ROOT_UID, true)
}

fn approve_restart_with(
    shared: &Mutex<Shared>,
    installation: &Installation,
    expected_uid: u32,
    publish: bool,
) -> RestartCheck {
    let expected = {
        let guard = lock_shared(shared);
        if guard.state.status != Status::Restarting {
            return RestartCheck::Unavailable;
        }
        match guard.state.confirmed {
            Some(confirmed) => confirmed,
            None => return RestartCheck::Unavailable,
        }
    };
    let candidate = inspect_candidate(&installation.prefix, &installation.baseline, expected_uid);
    let outcome = evaluate_restart_candidate(expected, candidate, installation.executable.exists());
    let mut should_wake = false;
    let result = {
        let mut guard = lock_shared(shared);
        match outcome {
            RestartCheck::Ready
                if guard.state.status == Status::Restarting
                    && guard.state.confirmed == Some(expected) =>
            {
                if guard.state.approve_restart() {
                    RestartCheck::Ready
                } else {
                    RestartCheck::Unavailable
                }
            }
            RestartCheck::Updating => {
                should_wake = guard.state.cancel_restart();
                if publish {
                    publish_atomics(&guard.state);
                }
                RestartCheck::Updating
            }
            _ => {
                let cancelled = guard.state.cancel_restart();
                let (applied, _) = guard.state.apply(candidate);
                if publish {
                    publish_atomics(&guard.state);
                }
                should_wake = cancelled || applied;
                RestartCheck::Unavailable
            }
        }
    };
    if publish && should_wake {
        wake();
    }
    if result == RestartCheck::Updating {
        force_nudge_shared(shared);
    }
    result
}

pub(crate) fn cancel_restart() {
    let changed = {
        let mut shared = lock();
        let changed = shared.state.cancel_restart();
        publish_atomics(&shared.state);
        changed
    };
    if changed {
        wake();
    }
}

/// Replaces this process with the confirmed package binary after engine shutdown.
///
/// The final disk inspection is a best-effort consistency check before `exec()` rather than an
/// atomic OS transaction lock against concurrent package manager writes.
pub(crate) fn finish() {
    let Some(expected) = lock().state.take_approved() else {
        return;
    };
    let Some(installation) = installation() else {
        return;
    };
    let candidate = inspect_candidate(&installation.prefix, &installation.baseline, ROOT_UID);
    if candidate != Candidate::Changed(expected) {
        elaris_core::log::error!(
            "lifecycle",
            "package update relaunch aborted: installed package changed or became unavailable"
        );
        return;
    }
    let error = relaunch_command(&installation.executable).exec();
    elaris_core::log::error!("lifecycle", "package update relaunch failed: {error}");
}

/// Relaunch without replaying original CLI arguments so saved sessions restore normally.
fn relaunch_command(executable: &Path) -> Command {
    let mut command = Command::new(executable);
    command.env_remove("ELARIS_LADYBIRD_RESOURCE_DIR");
    command
}

fn wake() {
    REVISION.fetch_add(1, Ordering::Release);
    crate::engine::wake_all_windows();
}

fn watch_loop_with(
    shared: &Mutex<Shared>,
    installation: Installation,
    receive: mpsc::Receiver<()>,
    expected_uid: u32,
    poll_interval: Duration,
    settle_interval: Duration,
    publish: bool,
) {
    let mut settling = false;
    loop {
        if settling {
            // Keep the full settle window even if a window-focus nudge arrives in the meantime.
            let deadline = Instant::now() + settle_interval;
            while let Some(remaining) = deadline.checked_duration_since(Instant::now()) {
                match receive.recv_timeout(remaining) {
                    Ok(()) => continue,
                    Err(mpsc::RecvTimeoutError::Timeout) => break,
                    Err(mpsc::RecvTimeoutError::Disconnected) => return,
                }
            }
        } else {
            match receive.recv_timeout(poll_interval) {
                Ok(()) | Err(mpsc::RecvTimeoutError::Timeout) => {}
                Err(mpsc::RecvTimeoutError::Disconnected) => return,
            }
        }
        let candidate =
            inspect_candidate(&installation.prefix, &installation.baseline, expected_uid);
        let (changed, needs_settle) = {
            let mut guard = lock_shared(shared);
            let result = guard.state.apply(candidate);
            if publish {
                publish_atomics(&guard.state);
            }
            result
        };
        settling = needs_settle;
        if publish && changed {
            wake();
        }
    }
}

fn classify_executable(path: &Path) -> Option<(&'static str, PathBuf, PathBuf)> {
    let raw = path.to_str()?;
    let normalized = raw.strip_suffix(DELETED_SUFFIX).unwrap_or(raw);
    match normalized {
        "/usr/lib/elaris/bin/elaris" => Some((
            "APT",
            PathBuf::from("/usr/lib/elaris"),
            PathBuf::from("/usr/lib/elaris/bin/elaris"),
        )),
        "/usr/lib64/elaris/bin/elaris" => Some((
            "DNF",
            PathBuf::from("/usr/lib64/elaris"),
            PathBuf::from("/usr/lib64/elaris/bin/elaris"),
        )),
        _ => None,
    }
}

fn valid_dir(path: &Path, expected_uid: u32) -> Option<Metadata> {
    let meta = fs::symlink_metadata(path).ok()?;
    let mode = meta.mode();
    if !meta.is_dir() || meta.uid() != expected_uid || mode & 0o7022 != 0 || mode & 0o555 != 0o555 {
        return None;
    }
    Some(meta)
}

fn valid_file(path: &Path, expected_uid: u32, required_mode: u32) -> Option<Metadata> {
    let meta = fs::symlink_metadata(path).ok()?;
    let mode = meta.mode();
    if !meta.is_file()
        || meta.uid() != expected_uid
        || mode & 0o7022 != 0
        || mode & required_mode != required_mode
    {
        return None;
    }
    Some(meta)
}

fn is_package_temp_name(name: &str) -> bool {
    if name.ends_with(".dpkg-new") || name.ends_with(".dpkg-tmp") {
        return true;
    }
    // RPM extracts temporary files as `<name>;<8-hex-txid>` before renaming them into place.
    name.rsplit_once(';').is_some_and(|(_, suffix)| {
        suffix.len() == 8 && suffix.bytes().all(|b| b.is_ascii_hexdigit())
    })
}

/// Verifies `directory` contains at least one non-directory entry and no dpkg/RPM temporary files
/// up to `depth` nested subdirectories.
fn tree_clean_and_non_empty(directory: &Path, depth: usize) -> bool {
    scan_dir_clean(directory, depth) == Some(true)
}

/// Returns `None` if reading fails or any dpkg/RPM temporary file is found, otherwise `Some(has_file)`.
fn scan_dir_clean(directory: &Path, depth: usize) -> Option<bool> {
    let entries = fs::read_dir(directory).ok()?;
    let mut saw_file = false;
    for entry in entries {
        let entry = entry.ok()?;
        if entry.file_name().to_str().is_some_and(is_package_temp_name) {
            return None;
        }
        let kind = entry.file_type().ok()?;
        if kind.is_dir() {
            if depth > 0 {
                saw_file |= scan_dir_clean(&entry.path(), depth - 1)?;
            }
        } else {
            saw_file = true;
        }
    }
    Some(saw_file)
}

fn read_tree_fingerprint(prefix: &Path, expected_uid: u32) -> Option<TreeFingerprint> {
    valid_dir(prefix, expected_uid)?;
    let bin_dir = prefix.join("bin");
    let lib_dir = prefix.join("lib");
    let libexec_dir = prefix.join("libexec");
    let share_dir = prefix.join("share");
    let lagom_dir = share_dir.join("Lagom");

    let bin_meta = valid_dir(&bin_dir, expected_uid)?;
    let lib_meta = valid_dir(&lib_dir, expected_uid)?;
    let libexec_meta = valid_dir(&libexec_dir, expected_uid)?;
    valid_dir(&share_dir, expected_uid)?;
    let lagom_meta = valid_dir(&lagom_dir, expected_uid)?;

    let exe_meta = valid_file(&bin_dir.join("elaris"), expected_uid, 0o555)?;
    let bridge_meta = valid_file(&lib_dir.join("libelaris_ladybird.so"), expected_uid, 0o444)?;
    valid_file(&libexec_dir.join("ladybird-render"), expected_uid, 0o555)?;
    valid_file(&libexec_dir.join("ladybird-media"), expected_uid, 0o555)?;

    Some(TreeFingerprint {
        executable: (exe_meta.dev(), exe_meta.ino()),
        executable_size: exe_meta.len(),
        executable_mtime: (exe_meta.mtime(), exe_meta.mtime_nsec()),
        bridge: (bridge_meta.dev(), bridge_meta.ino()),
        bridge_size: bridge_meta.len(),
        bridge_mtime: (bridge_meta.mtime(), bridge_meta.mtime_nsec()),
        dir_mtimes: [
            (bin_meta.mtime(), bin_meta.mtime_nsec()),
            (lib_meta.mtime(), lib_meta.mtime_nsec()),
            (libexec_meta.mtime(), libexec_meta.mtime_nsec()),
            (lagom_meta.mtime(), lagom_meta.mtime_nsec()),
        ],
    })
}

fn inspect_candidate(prefix: &Path, baseline: &Baseline, expected_uid: u32) -> Candidate {
    let Some(fingerprint) = read_tree_fingerprint(prefix, expected_uid) else {
        return Candidate::Unavailable;
    };

    if fingerprint.executable == baseline.running_exe
        && baseline
            .initial_tree
            .is_some_and(|initial| initial == fingerprint)
    {
        return Candidate::Unchanged;
    }

    if !tree_clean_and_non_empty(&prefix.join("bin"), 0)
        || !tree_clean_and_non_empty(&prefix.join("lib"), 1)
        || !tree_clean_and_non_empty(&prefix.join("libexec"), 0)
        || !tree_clean_and_non_empty(&prefix.join("share/Lagom"), 6)
    {
        return Candidate::Unavailable;
    }

    Candidate::Changed(fingerprint)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::os::unix::fs::{PermissionsExt, symlink};

    fn current_uid() -> u32 {
        fs::metadata(".").unwrap().uid()
    }

    fn write_file(path: &Path, content: &[u8], mode: u32) {
        fs::write(path, content).unwrap();
        fs::set_permissions(path, fs::Permissions::from_mode(mode)).unwrap();
    }

    fn make_prefix() -> (tempfile::TempDir, Baseline) {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        fs::set_permissions(root, fs::Permissions::from_mode(0o755)).unwrap();
        for sub in [
            "bin",
            "lib",
            "libexec",
            "share",
            "share/Lagom",
            "share/Lagom/ladybird",
        ] {
            let path = root.join(sub);
            fs::create_dir(&path).unwrap();
            fs::set_permissions(&path, fs::Permissions::from_mode(0o755)).unwrap();
        }
        write_file(&root.join("bin/elaris"), b"old-binary", 0o755);
        write_file(
            &root.join("lib/libelaris_ladybird.so"),
            b"old-bridge",
            0o644,
        );
        write_file(&root.join("libexec/ladybird-render"), b"old-render", 0o755);
        write_file(&root.join("libexec/ladybird-media"), b"old-media", 0o755);
        write_file(
            &root.join("share/Lagom/ladybird/about.html"),
            b"<p>ok</p>",
            0o644,
        );
        let uid = current_uid();
        let initial_tree = read_tree_fingerprint(root, uid).expect("valid initial tree");
        (
            dir,
            Baseline {
                running_exe: initial_tree.executable,
                initial_tree: Some(initial_tree),
            },
        )
    }

    fn replace_file(path: &Path, content: &[u8], mode: u32) {
        let staged = path.with_extension("staging");
        write_file(&staged, content, mode);
        fs::rename(&staged, path).unwrap();
    }

    #[test]
    fn classifies_apt_and_dnf_paths_even_after_deletion_suffix() {
        assert_eq!(
            classify_executable(Path::new("/usr/lib/elaris/bin/elaris")).map(|v| v.0),
            Some("APT")
        );
        assert_eq!(
            classify_executable(Path::new("/usr/lib/elaris/bin/elaris (deleted)")).map(|v| v.0),
            Some("APT")
        );
        assert_eq!(
            classify_executable(Path::new("/usr/lib64/elaris/bin/elaris")).map(|v| v.0),
            Some("DNF")
        );
        assert_eq!(
            classify_executable(Path::new("/usr/lib64/elaris/bin/elaris (deleted)")).map(|v| v.0),
            Some("DNF")
        );
        assert!(classify_executable(Path::new("/home/user/Elaris.AppImage")).is_none());
        assert!(classify_executable(Path::new("/app/bin/elaris")).is_none());
    }

    #[test]
    fn detects_package_temp_filenames_for_dpkg_and_rpm() {
        assert!(is_package_temp_name("elaris.dpkg-new"));
        assert!(is_package_temp_name("liblagom-web.so.0.dpkg-tmp"));
        assert!(is_package_temp_name("elaris;6948a1b2"));
        assert!(is_package_temp_name("liblagom-web.so.0;ABCDEF01"));
        assert!(!is_package_temp_name("elaris"));
        assert!(!is_package_temp_name("liblagom-web.so.0"));
        assert!(!is_package_temp_name("foo;short"));
        assert!(!is_package_temp_name("foo;zzzzzzzz"));
    }

    #[test]
    fn detects_binary_and_library_replacements_and_rejects_partial_or_unsafe_trees() {
        let uid = current_uid();
        let (dir, baseline) = make_prefix();
        let root = dir.path();

        assert_eq!(
            inspect_candidate(root, &baseline, uid),
            Candidate::Unchanged
        );

        // Replacing only the bridge library without touching bin/elaris is still detected.
        replace_file(
            &root.join("lib/libelaris_ladybird.so"),
            b"new-bridge",
            0o644,
        );
        assert!(matches!(
            inspect_candidate(root, &baseline, uid),
            Candidate::Changed(_)
        ));

        replace_file(&root.join("bin/elaris"), b"new-binary", 0o755);
        assert!(matches!(
            inspect_candidate(root, &baseline, uid),
            Candidate::Changed(_)
        ));

        // Temp files in lib/, libexec/, or nested inside share/Lagom/ hold off detection.
        for temp in [
            "lib/liblagom-mediacodecs.so.0.dpkg-new",
            "libexec/ladybird-media;0123abcd",
            "share/Lagom/ladybird/about.html.dpkg-tmp",
        ] {
            let path = root.join(temp);
            write_file(&path, b"partial", 0o644);
            assert_eq!(
                inspect_candidate(root, &baseline, uid),
                Candidate::Unavailable,
                "expected temp entry {temp} to block detection"
            );
            fs::remove_file(&path).unwrap();
        }

        // An empty extra subdirectory inside share/Lagom does not break detection as long as
        // actual resource files exist, while removing all resource files does fail closed.
        let empty_subdir = root.join("share/Lagom/empty-dir");
        fs::create_dir(&empty_subdir).unwrap();
        assert!(matches!(
            inspect_candidate(root, &baseline, uid),
            Candidate::Changed(_)
        ));
        fs::remove_dir(&empty_subdir).unwrap();

        // Missing required helpers, bridge library, or empty resource directory fail closed.
        for required in [
            ("libexec/ladybird-render", 0o755),
            ("libexec/ladybird-media", 0o755),
            ("lib/libelaris_ladybird.so", 0o644),
            ("share/Lagom/ladybird/about.html", 0o644),
        ] {
            let path = root.join(required.0);
            fs::remove_file(&path).unwrap();
            assert_eq!(
                inspect_candidate(root, &baseline, uid),
                Candidate::Unavailable,
                "expected missing {} to fail closed",
                required.0
            );
            write_file(&path, b"restored", required.1);
        }

        // Unreadable/non-public executable modes (0o001), group-writable (0o775), and sticky/setuid
        // bits (0o1755) are all rejected.
        for bad_mode in [0o001, 0o775, 0o1755] {
            fs::set_permissions(
                root.join("bin/elaris"),
                fs::Permissions::from_mode(bad_mode),
            )
            .unwrap();
            assert_eq!(
                inspect_candidate(root, &baseline, uid),
                Candidate::Unavailable,
                "expected mode {bad_mode:o} to be rejected"
            );
        }
        fs::set_permissions(root.join("bin/elaris"), fs::Permissions::from_mode(0o755)).unwrap();

        // Symlinked executable is rejected.
        let target = root.join("bin/other");
        write_file(&target, b"other", 0o755);
        fs::remove_file(root.join("bin/elaris")).unwrap();
        symlink(&target, root.join("bin/elaris")).unwrap();
        assert_eq!(
            inspect_candidate(root, &baseline, uid),
            Candidate::Unavailable
        );

        // Wrong owner uid is rejected.
        fs::remove_file(root.join("bin/elaris")).unwrap();
        replace_file(&root.join("bin/elaris"), b"new-binary-2", 0o755);
        assert_eq!(
            inspect_candidate(root, &baseline, uid.wrapping_add(1)),
            Candidate::Unavailable
        );
        assert!(matches!(
            inspect_candidate(root, &baseline, uid),
            Candidate::Changed(_)
        ));
    }

    #[test]
    fn watcher_pins_restart_approval_to_confirmed_fingerprint_and_rejects_unsettled_upgrades() {
        let fp1 = TreeFingerprint {
            executable: (1, 100),
            executable_size: 10,
            executable_mtime: (1, 0),
            bridge: (1, 101),
            bridge_size: 10,
            bridge_mtime: (1, 0),
            dir_mtimes: [(1, 0); 4],
        };
        let fp2 = TreeFingerprint {
            executable: (1, 200),
            executable_size: 20,
            executable_mtime: (2, 0),
            bridge: (1, 201),
            bridge_size: 20,
            bridge_mtime: (2, 0),
            dir_mtimes: [(2, 0); 4],
        };
        let mut watcher = WatcherState::default();

        // First sighting schedules settle without notifying yet.
        assert_eq!(watcher.apply(Candidate::Changed(fp1)), (false, true));
        assert_eq!(watcher.status, Status::Idle);
        assert_eq!(watcher.restart_target(), Err(RestartCheck::Unavailable));

        // Second identical reading confirms and shows the toast.
        assert_eq!(watcher.apply(Candidate::Changed(fp1)), (true, false));
        assert_eq!(watcher.status, Status::RestartRequired);
        assert!(watcher.should_show_toast());
        assert_eq!(watcher.restart_target(), Ok(fp1));

        // A second upgrade seen once holds off restart until it settles.
        assert_eq!(watcher.apply(Candidate::Changed(fp2)), (false, true));
        assert_eq!(watcher.restart_target(), Err(RestartCheck::Updating));
        assert!(!watcher.begin_restart());

        // Evaluating a changed or mid-unpack disk state also reports Updating rather than Ready.
        assert_eq!(
            evaluate_restart_candidate(fp1, Candidate::Changed(fp2), true),
            RestartCheck::Updating
        );
        assert_eq!(
            evaluate_restart_candidate(fp1, Candidate::Unavailable, true),
            RestartCheck::Updating
        );
        assert_eq!(
            evaluate_restart_candidate(fp1, Candidate::Unavailable, false),
            RestartCheck::Unavailable
        );

        // Once fp2 settles, restart targets fp2 and approval carries fp2 specifically.
        assert_eq!(watcher.apply(Candidate::Changed(fp2)), (false, false));
        assert_eq!(watcher.restart_target(), Ok(fp2));
        assert!(watcher.dismiss_toast());
        assert!(!watcher.should_show_toast());

        assert!(watcher.begin_restart());
        assert_eq!(watcher.status, Status::Restarting);
        assert!(watcher.approve_restart());
        assert!(watcher.cancel_restart());
        assert_eq!(watcher.status, Status::RestartRequired);
        assert_eq!(watcher.take_approved(), None);

        assert!(watcher.begin_restart());
        assert!(watcher.approve_restart());
        assert_eq!(watcher.take_approved(), Some(fp2));

        // Uninstalling clears RestartRequired; rolling back to baseline clears it too.
        watcher.status = Status::RestartRequired;
        assert_eq!(watcher.apply(Candidate::Unavailable), (true, false));
        assert_eq!(watcher.status, Status::Idle);
        assert_eq!(watcher.apply(Candidate::Changed(fp1)), (false, true));
        assert_eq!(watcher.apply(Candidate::Changed(fp1)), (true, false));
        assert_eq!(watcher.apply(Candidate::Unchanged), (true, false));
        assert_eq!(watcher.status, Status::Idle);
    }

    #[test]
    fn relaunch_command_strips_resource_dir_and_passes_no_arguments() {
        let dir = tempfile::tempdir().unwrap();
        let script = dir.path().join("fake-elaris");
        write_file(
            &script,
            b"#!/bin/sh\nprintf 'argc=%s;res=%s' \"$#\" \"${ELARIS_LADYBIRD_RESOURCE_DIR:-unset}\"\n",
            0o755,
        );
        let mut command = relaunch_command(&script);
        assert!(command.get_args().next().is_none());
        assert!(command.get_envs().any(|(key, value)| {
            key == std::ffi::OsStr::new("ELARIS_LADYBIRD_RESOURCE_DIR") && value.is_none()
        }));
        let output = command.output().unwrap();
        assert!(output.status.success());
        assert_eq!(
            String::from_utf8(output.stdout).unwrap(),
            "argc=0;res=unset"
        );
    }

    #[test]
    fn prepare_restart_returns_updating_without_deadlock_while_second_upgrade_settles() {
        let uid = current_uid();
        let (dir, baseline) = make_prefix();
        let root = dir.path().to_path_buf();
        let installation = Installation {
            manager: "APT",
            prefix: root.clone(),
            executable: root.join("bin/elaris"),
            baseline,
        };
        let shared = std::sync::Arc::new(Mutex::new(Shared {
            state: WatcherState::default(),
            nudge: None,
            last_nudge: None,
        }));
        let (send, receive) = mpsc::sync_channel(1);
        lock_shared(&shared).nudge = Some(send);

        let watcher_shared = std::sync::Arc::clone(&shared);
        let watcher_install = installation.clone();
        let handle = std::thread::spawn(move || {
            watch_loop_with(
                &watcher_shared,
                watcher_install,
                receive,
                uid,
                Duration::from_millis(15),
                Duration::from_millis(120),
                false,
            );
        });

        replace_file(&root.join("bin/elaris"), b"upgrade-1", 0o755);
        force_nudge_shared(&shared);
        let deadline = Instant::now() + Duration::from_secs(2);
        while lock_shared(&shared).state.status != Status::RestartRequired {
            assert!(Instant::now() < deadline, "first upgrade never confirmed");
            std::thread::sleep(Duration::from_millis(10));
        }
        assert_eq!(
            prepare_restart_with(&shared, &installation, uid, false),
            RestartCheck::Ready
        );

        // Start a second replacement and wait until the watcher records it as `pending`.
        replace_file(&root.join("bin/elaris"), b"upgrade-2-longer", 0o755);
        force_nudge_shared(&shared);
        let deadline = Instant::now() + Duration::from_secs(2);
        while lock_shared(&shared).state.pending.is_none() {
            assert!(Instant::now() < deadline, "second upgrade never seen");
            std::thread::sleep(Duration::from_millis(5));
        }

        // Regression test: `prepare_restart_with` must return `Updating` immediately without
        // re-locking `shared` inside the `match` guard scope.
        let (done_tx, done_rx) = mpsc::channel();
        let check_shared = std::sync::Arc::clone(&shared);
        let check_install = installation.clone();
        std::thread::spawn(move || {
            let outcome = prepare_restart_with(&check_shared, &check_install, uid, false);
            let _ = done_tx.send(outcome);
        });
        assert_eq!(
            done_rx
                .recv_timeout(Duration::from_secs(1))
                .expect("prepare_restart_with deadlocked"),
            RestartCheck::Updating
        );

        // Once the second upgrade settles, `prepare_restart_with` returns `Ready` for it.
        let deadline = Instant::now() + Duration::from_secs(2);
        while lock_shared(&shared).state.pending.is_some() {
            assert!(Instant::now() < deadline, "second upgrade never settled");
            std::thread::sleep(Duration::from_millis(10));
        }
        assert_eq!(
            prepare_restart_with(&shared, &installation, uid, false),
            RestartCheck::Ready
        );

        lock_shared(&shared).nudge = None;
        handle.join().unwrap();
    }

    #[test]
    fn approve_restart_cancels_when_package_changes_during_beforeunload() {
        let uid = current_uid();
        let (dir, baseline) = make_prefix();
        let root = dir.path().to_path_buf();
        let installation = Installation {
            manager: "APT",
            prefix: root.clone(),
            executable: root.join("bin/elaris"),
            baseline,
        };
        let (send, _receive) = mpsc::sync_channel(1);
        let shared = Mutex::new(Shared {
            state: WatcherState::default(),
            nudge: Some(send),
            last_nudge: None,
        });

        replace_file(&root.join("bin/elaris"), b"upgrade-1", 0o755);
        let fp1 = inspect_candidate(&root, &installation.baseline, uid);
        {
            let mut guard = lock_shared(&shared);
            guard.state.apply(fp1);
            guard.state.apply(fp1);
            assert!(guard.state.begin_restart());
        }

        // Another package write lands while a page is handling beforeunload.
        replace_file(&root.join("bin/elaris"), b"upgrade-2-during-close", 0o755);
        assert_eq!(
            approve_restart_with(&shared, &installation, uid, false),
            RestartCheck::Updating
        );
        let guard = lock_shared(&shared);
        assert_eq!(guard.state.status, Status::RestartRequired);
        assert_eq!(guard.state.approved, None);
    }
}
