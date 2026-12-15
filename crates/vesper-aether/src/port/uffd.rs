//! Typed userfaultfd probes and descriptor negotiation for the Linux host.
#![deny(unsafe_code)]

use super::host_binding as binding;
use crate::host::{UffdError, UffdProbe, UffdRoute, Unavailable};
use binding::{
    vesper__aether_2kvm__events__FaultEvent as Event,
    vesper__aether_2kvm__uffd__UffdAction as Action,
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

pub(super) fn register_range(fd: RawFd, start: u64, len: u64, minor: bool) -> Result<bool, i32> {
    binding::host_uffd_register(fd, start, len, minor).map_err(|errno| errno as i32)
}

fn range(fd: RawFd, start: u64, len: u64, action: Action) -> Result<(), i32> {
    match binding::host_uffd_range(fd, start, len, action) {
        Ok(true) => Ok(()),
        Ok(false) => Err(libc::EIO), // A short successful mapping cannot resolve the fault.
        Err(errno) => Err(errno as i32),
    }
}

pub(super) fn copy_range(fd: RawFd, start: u64, bytes: &[u8]) -> Result<(), i32> {
    // UFFDIO_COPY reads synchronously. Keep the source borrowed across
    // the call and derive its pointer and length from the same slice.
    range(
        fd,
        start,
        bytes.len() as u64,
        Action::CopyFrom(bytes.as_ptr() as u64),
    )
}

pub(super) fn zero_page(fd: RawFd, start: u64) -> Result<(), i32> {
    range(fd, start, crate::PAGE_BYTES as u64, Action::ZeroPage)
}

pub(super) fn continue_range(fd: RawFd, start: u64, len: u64) -> Result<(), i32> {
    range(fd, start, len, Action::ContinueRange)
}

pub(super) fn wake_range(fd: RawFd, start: u64, len: u64) -> Result<(), i32> {
    range(fd, start, len, Action::WakeRange)
}

pub(super) fn unregister_range(fd: RawFd, start: u64, len: u64) -> Result<(), i32> {
    range(fd, start, len, Action::Unregister)
}

pub(super) fn wait_faults(fd: RawFd, stop: RawFd) -> Result<(bool, bool), UffdError> {
    binding::host_uffd_wait(fd, stop).map_err(|errno| UffdError::Os {
        op: "ppoll",
        errno: errno as i32,
    })
}

pub(super) fn read_fault(fd: RawFd, minor: bool) -> Result<Option<u64>, UffdError> {
    match binding::host_uffd_read(fd, minor) {
        Event::Address(address) => Ok(Some(address)),
        Event::RetryRead => Ok(None),
        Event::ShortRead => Err(UffdError::Os {
            op: "short read(userfaultfd)",
            errno: 0,
        }),
        Event::ReadError(errno) => Err(UffdError::Os {
            op: "read(userfaultfd)",
            errno: errno as i32,
        }),
        Event::UnexpectedEvent(kind) => Err(UffdError::UnexpectedEvent(kind)),
    }
}
