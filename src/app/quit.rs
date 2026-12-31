// SPDX-License-Identifier: GPL-3.0-only

use super::AppState;
use elaris_ui::Tx;
use std::cell::RefCell;
use std::collections::HashSet;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Action {
    Quit,
    #[cfg(target_os = "linux")]
    Restart,
}

struct Pending {
    action: Action,
    windows: HashSet<u64>,
    #[cfg(target_os = "linux")]
    downloads: Vec<std::sync::Arc<std::sync::Mutex<elaris_core::downloads::DownloadList>>>,
}

#[cfg(target_os = "linux")]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum RestartApproval {
    Approved,
    Updating,
    Cancelled,
}

thread_local! {
    static PENDING: RefCell<Option<Pending>> = const { RefCell::new(None) };
}

impl AppState {
    pub(crate) fn quit_shortcut(&mut self, tx: &mut Tx) {
        if !pending() && self.toasts.confirm_quit_shortcut(tx) {
            begin(Action::Quit, Some((self, tx)));
        }
    }

    fn check_quit(&mut self, tx: &mut Tx) {
        if waiting_for(self.window_id) {
            self.quit_confirmation = false;
            self.request_window_unload(true, tx);
        }
    }
}

pub(crate) fn pending() -> bool {
    PENDING.with_borrow(Option::is_some)
}

fn waiting_for(id: u64) -> bool {
    PENDING.with_borrow(|pending| pending.as_ref().is_some_and(|p| p.windows.contains(&id)))
}

pub(crate) fn begin(action: Action, current: Option<(&mut AppState, &mut Tx)>) {
    if pending() {
        return;
    }
    let mut handles = super::registry::app_handles();
    let mut windows: HashSet<_> = handles.keys().copied().collect();
    if let Some((state, _)) = &current {
        windows.insert(state.window_id);
        handles.remove(&state.window_id);
    }
    if windows.is_empty() {
        return;
    }
    PENDING.set(Some(Pending {
        action,
        windows,
        #[cfg(target_os = "linux")]
        downloads: Vec::new(),
    }));
    if let Some((state, tx)) = current {
        state.check_quit(tx);
    }
    for handle in handles.into_values() {
        handle.update(AppState::check_quit);
    }
}

pub(super) fn approved(state: &mut AppState, tx: &mut Tx) {
    #[cfg(target_os = "linux")]
    let blocked_by_downloads = PENDING.with_borrow_mut(|pending| {
        let Some(request) = pending.as_mut() else {
            return false;
        };
        if request.action != Action::Restart {
            return false;
        }
        // Track every window's shared download lists so a transfer started in an already-approved
        // window while another window was on `beforeunload` still blocks the final quit.
        for list in state.browser.download_lists() {
            if !request
                .downloads
                .iter()
                .any(|existing| std::sync::Arc::ptr_eq(existing, &list))
            {
                request.downloads.push(list);
            }
        }
        request
            .downloads
            .iter()
            .any(crate::browser::Browser::download_list_has_active)
    });
    #[cfg(target_os = "linux")]
    if blocked_by_downloads {
        cancel();
        state.show_downloads_block_restart(tx);
        return;
    }
    let finished = PENDING.with_borrow_mut(|pending| {
        let request = pending.as_mut()?;
        if request.windows.remove(&state.window_id) && request.windows.is_empty() {
            pending.take().map(|p| p.action)
        } else {
            None
        }
    });
    match finished {
        Some(Action::Quit) => {
            #[cfg(target_os = "macos")]
            crate::platform::macos::menu::quit_confirmed();
            tx.quit();
        }
        #[cfg(target_os = "linux")]
        Some(Action::Restart) => match approve_restart() {
            RestartApproval::Approved => tx.quit(),
            RestartApproval::Updating => {
                state.restore_package_update_toast(tx);
                state
                    .toasts
                    .show(tx, "Elaris is still updating. Try again shortly.");
            }
            RestartApproval::Cancelled => {}
        },
        _ => {}
    }
}

#[cfg(target_os = "linux")]
fn approve_restart() -> RestartApproval {
    #[cfg(feature = "linux-updates")]
    if super::linux_updates::approve_restart() {
        return RestartApproval::Approved;
    }
    match crate::platform::linux::package_update::approve_restart() {
        crate::platform::linux::package_update::RestartCheck::Ready => RestartApproval::Approved,
        crate::platform::linux::package_update::RestartCheck::Updating => RestartApproval::Updating,
        crate::platform::linux::package_update::RestartCheck::Unavailable => {
            RestartApproval::Cancelled
        }
    }
}

pub(super) fn window_closed(id: u64) {
    if waiting_for(id) {
        cancel();
    }
}

pub(super) fn cancel() {
    #[cfg(target_os = "macos")]
    if pending() {
        crate::platform::macos::menu::quit_cancelled();
    }
    #[cfg(target_os = "linux")]
    crate::platform::linux::package_update::cancel_restart();
    PENDING.set(None);
}

#[cfg(all(test, target_os = "linux"))]
mod tests {
    use super::*;
    use elaris_core::context::ProfileId;
    use elaris_core::downloads::{DownloadId, Status, Update};
    use std::path::PathBuf;
    use std::sync::{Arc, Mutex};

    #[test]
    fn download_started_in_previously_approved_window_blocks_final_restart() {
        let mut first = AppState::new(Some("example.com"));
        let mut second = AppState::new(Some("example.com"));
        let list_a = Arc::new(Mutex::new(elaris_core::downloads::DownloadList::default()));
        let list_b = Arc::new(Mutex::new(elaris_core::downloads::DownloadList::default()));
        first
            .browser
            .share_downloads(ProfileId::DEFAULT, Arc::clone(&list_a));
        second
            .browser
            .share_downloads(ProfileId::DEFAULT, Arc::clone(&list_b));

        let mut windows = HashSet::new();
        windows.insert(first.window_id);
        windows.insert(second.window_id);
        PENDING.set(Some(Pending {
            action: Action::Restart,
            windows,
            downloads: Vec::new(),
        }));

        let mut tx_a = Tx::default();
        approved(&mut first, &mut tx_a);
        assert!(pending());

        // A download begins in window A after it already approved, while window B is still open.
        let id = DownloadId::next().unwrap();
        list_a.lock().unwrap().apply(
            id,
            Update {
                source_url: "https://example.com/archive.tar.gz".into(),
                filename: "archive.tar.gz".into(),
                destination: Some(PathBuf::from("/tmp/archive.tar.gz")),
                bytes_downloaded: 512,
                total_bytes: Some(1024),
                status: Status::Downloading,
                error: None,
                private: false,
                can_resume: false,
                retrying: false,
                announced: true,
                native_id: 1,
            },
            false,
        );

        let mut tx_b = Tx::default();
        approved(&mut second, &mut tx_b);
        assert!(
            !pending(),
            "restart should be cancelled when A starts a download"
        );
        assert!(
            second
                .toasts
                .shown
                .iter()
                .any(|shown| shown.toast.message.contains("Finish active downloads")),
            "expected download-blocking toast on B"
        );
    }

    #[test]
    fn toast_action_during_pending_quit_does_not_leave_stale_toast_id() {
        let mut state = AppState::new(Some("example.com"));
        let mut tx = Tx::default();
        assert!(state.sync_package_update_toast_visible(true, false, &mut tx));
        let toast_id = state.package_update_toast.expect("tracked toast id");

        let mut windows = HashSet::new();
        windows.insert(state.window_id);
        PENDING.set(Some(Pending {
            action: Action::Quit,
            windows,
            downloads: Vec::new(),
        }));
        assert!(pending());

        crate::runtime::toast::Toasts::run_action(&mut state, toast_id, &mut tx);
        assert!(
            state.package_update_toast.is_none(),
            "stale toast id must be cleared after Toasts::run_action removes the card"
        );
        cancel();
        assert!(
            state.sync_package_update_toast_visible(true, false, &mut tx),
            "toast must be able to re-appear cleanly once the pending quit cancels"
        );
    }

    #[test]
    fn unavailable_restart_from_sidebar_dismisses_existing_toast_card() {
        let mut state = AppState::new(Some("example.com"));
        let mut tx = Tx::default();
        assert!(state.sync_package_update_toast_visible(true, false, &mut tx));
        assert_eq!(state.toasts.shown.len(), 1);

        // No native /usr/lib/elaris installation exists in unit tests, so prepare_restart returns
        // Unavailable; triggering from sidebar/About must dismiss the orphaned toast card.
        state.restart_for_package_update(&mut tx);
        assert!(state.package_update_toast.is_none());
        assert!(state.toasts.shown.is_empty());
    }
}
