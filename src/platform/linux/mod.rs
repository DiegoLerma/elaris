// SPDX-License-Identifier: GPL-3.0-only

//! Linux integration: desktop-file default browser handling and X11 window placement.

pub(crate) mod appearance;
pub(crate) mod default_browser;
pub(crate) mod package_update;
pub(crate) mod x11;

pub(crate) fn package_manager() -> Option<&'static str> {
    package_update::package_manager()
}
