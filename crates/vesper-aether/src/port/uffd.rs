//! Typed userfaultfd probes and descriptor negotiation for the Linux host.
#![deny(unsafe_code)]

use super::host_binding as binding;
use crate::host::{UffdProbe, UffdRoute, Unavailable};
use binding::{
    vesper__aether_2kvm__userfaultfd__UffdError as Error,
    vesper__aether_2kvm__userfaultfd__UffdRoute as Route,
};
use std::os::fd::RawFd;

fn route(value: Route) -> UffdRoute {
    match value {
        Route::Syscall => UffdRoute::Syscall,
        Route::SyscallUserModeOnly => UffdRoute::SyscallUserModeOnly,
        Route::DevNode => UffdRoute::DevNode,
    }
}

fn unavailable(
    error: Error,
    unprivileged_userfaultfd: Option<u8>,
    cap_sys_ptrace: bool,
) -> Unavailable {
    match error {
        Error::NoSyscall => Unavailable::MissingFeature("userfaultfd(2)"),
        Error::Denied(errno) => Unavailable::UserfaultfdDenied {
            unprivileged_userfaultfd,
            cap_sys_ptrace,
            errno: errno as i32,
        },
        Error::ApiRefused(errno) => Unavailable::KernelRefused {
            op: "UFFDIO_API",
            errno: errno as i32,
        },
        Error::NoRegister => Unavailable::MissingFeature("UFFDIO_REGISTER"),
        Error::NoMinorShmem => Unavailable::MissingFeature("UFFD_FEATURE_MINOR_SHMEM"),
        Error::NoMinorHugetlbfs => Unavailable::MissingFeature("UFFD_FEATURE_MINOR_HUGETLBFS"),
    }
}

/// Reads the Linux sysctl and effective capabilities and probes UFFDIO_API.
pub fn probe_userfaultfd() -> UffdProbe {
    let probe = binding::host_uffd_probe();
    let unprivileged_userfaultfd = probe.unprivileged_userfaultfd;
    let cap_sys_ptrace = probe.cap_sys_ptrace;
    let route = probe
        .route
        .map(route)
        .map_err(|error| unavailable(error, unprivileged_userfaultfd, cap_sys_ptrace));
    UffdProbe {
        unprivileged_userfaultfd,
        cap_sys_ptrace,
        route,
    }
}

/// On success the caller adopts the freshly opened userfaultfd.
pub(super) fn open_ready(features: u64) -> Result<(RawFd, UffdRoute), Unavailable> {
    let probe = probe_userfaultfd();
    probe.route?;
    binding::host_uffd_open(features)
        .map(|(fd, value)| (fd, route(value)))
        .map_err(|error| unavailable(error, probe.unprivileged_userfaultfd, probe.cap_sys_ptrace))
}

/// Free 2 MiB pages in the host pool, if reported by Linux.
pub fn free_huge_pages() -> Option<u64> {
    binding::host_free_huge_pages()
}
