//! Typed userfaultfd and sealed snapshot operations for the Linux host.
#![deny(unsafe_code)]

use super::host_binding as binding;
use super::uffd::FaultPage;
use crate::host::{UffdError, UffdProbe, UffdRoute, Unavailable};
use binding::{
    vesper__aether_2kvm__events__FaultError as FaultError,
    vesper__aether_2kvm__events__FaultEvent as Event,
    vesper__aether_2kvm__region__RegionError as RegionError,
    vesper__aether_2kvm__snapshot__SnapshotError as SnapshotError,
    vesper__aether_2kvm__uffd__PageResolution as Resolution,
    vesper__aether_2kvm__uffd__UffdAction as Action,
    vesper__aether_2kvm__userfaultfd__UffdError as Error,
    vesper__aether_2kvm__userfaultfd__UffdRoute as Route,
};
use std::os::fd::{AsRawFd, RawFd};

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
#[cfg(test)]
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

/// On success the caller adopts the userfaultfd and the private mapping.
pub(super) fn register_memory(
    len: usize,
    kind: Mapping,
    backing: RawFd,
) -> Result<(binding::HostRegion, UffdRoute), UffdError> {
    let probe = probe_userfaultfd();
    probe.route?;
    let region = binding::host_region(len as u64, backing, kind).map_err(|error| match error {
        RegionError::InvalidRegistration => UffdError::InvalidRegion,
        RegionError::OpenFailed(err) => UffdError::Unavailable(unavailable(
            err,
            probe.unprivileged_userfaultfd,
            probe.cap_sys_ptrace,
        )),
        RegionError::MappingFailed(errno) => UffdError::Os {
            op: "mmap",
            errno: errno as i32,
        },
        RegionError::WatchFailed(errno) => UffdError::Os {
            op: "UFFDIO_REGISTER",
            errno: errno as i32,
        },
        RegionError::MissingOps(minor) => {
            UffdError::Unavailable(Unavailable::MissingFeature(if minor {
                "UFFDIO_CONTINUE"
            } else {
                "UFFDIO_COPY/UFFDIO_ZEROPAGE"
            }))
        }
    })?;
    Ok((region, route(region.route)))
}

#[test]
fn registration_rejects_invalid_layouts_before_open() {
    let page = crate::PAGE_BYTES as u64;
    for (kind, len) in [
        (Mapping::SharedWriter, page),
        (Mapping::PrivateCopy, page),
        (Mapping::LazyCopy, page - 1),
        (Mapping::LazyAnonymous, 0),
    ] {
        assert!(matches!(
            binding::host_region(len, -1, kind),
            Err(RegionError::InvalidRegistration)
        ));
    }
}

#[cfg(test)]
pub(super) fn register_range(fd: RawFd, start: u64, len: u64, minor: bool) -> Result<bool, i32> {
    binding::host_uffd_register(fd, start, len, minor).map_err(|errno| errno as i32)
}

#[cfg(test)]
fn range(fd: RawFd, start: u64, len: u64, action: Action) -> Result<(), i32> {
    match binding::host_uffd_range(fd, start, len, action) {
        Ok(true) => Ok(()),
        Ok(false) => Err(libc::EIO), // A short successful mapping cannot resolve the fault.
        Err(errno) => Err(errno as i32),
    }
}

#[cfg(test)]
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

#[cfg(test)]
pub(super) fn zero_page(fd: RawFd, start: u64) -> Result<(), i32> {
    range(fd, start, crate::PAGE_BYTES as u64, Action::ZeroPage)
}

#[cfg(test)]
pub(super) fn continue_range(fd: RawFd, start: u64, len: u64) -> Result<(), i32> {
    range(fd, start, len, Action::ContinueRange)
}

#[cfg(test)]
pub(super) fn wake_range(fd: RawFd, start: u64, len: u64) -> Result<(), i32> {
    range(fd, start, len, Action::WakeRange)
}

#[cfg(test)]
pub(super) fn unregister_range(fd: RawFd, start: u64, len: u64) -> Result<(), i32> {
    range(fd, start, len, Action::Unregister)
}

pub(super) fn resolve_page(
    fd: RawFd,
    dst: u64,
    page: FaultPage<'_>,
    stats: &mut crate::host::UffdStats,
) -> Result<(), UffdError> {
    // The source, whether owned or borrowed, is live for this synchronous call.
    let (granule, action) = match page {
        FaultPage::Zero => (crate::PAGE_BYTES as u64, Action::ZeroPage),
        FaultPage::Copy(bytes) => (
            crate::PAGE_BYTES as u64,
            Action::CopyFrom(bytes.as_ptr() as u64),
        ),
        FaultPage::Continue(len) => (len, Action::ContinueRange),
    };
    match binding::host_resolve_page(fd, dst, granule, action) {
        Resolution::Copied => stats.copied += 1,
        Resolution::Continued => stats.continued += 1,
        Resolution::Zeroed => stats.zeroed += 1,
        Resolution::Raced => stats.raced += 1,
        Resolution::ResolveFailed(errno) => {
            return Err(UffdError::Os {
                op: "UFFDIO_COPY/ZEROPAGE/CONTINUE",
                errno: errno as i32,
            });
        }
        Resolution::WakeFailed(errno) => {
            stats.raced += 1;
            return Err(UffdError::Os {
                op: "UFFDIO_WAKE",
                errno: errno as i32,
            });
        }
    }
    Ok(())
}

pub(super) fn cancel_faults(fd: RawFd, base: u64, len: u64) {
    let _ = binding::host_cancel_faults(fd, base, len);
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

fn snapshot_error(error: SnapshotError, huge: bool) -> UffdError {
    let huge_error = |op, errno| {
        UffdError::Unavailable(Unavailable::HugePages {
            op,
            errno,
            free: free_huge_pages(),
        })
    };
    let (op, errno) = match error {
        SnapshotError::InvalidSize => return UffdError::InvalidRegion,
        SnapshotError::CreateMemfd(e) if huge => {
            return huge_error("memfd_create(MFD_HUGETLB)", e as i32);
        }
        SnapshotError::CreateMemfd(e) => ("memfd_create", e),
        SnapshotError::ResizeMemfd(e) => ("ftruncate(memfd)", e),
        SnapshotError::AllocateMemfd(e) if huge => {
            return huge_error("fallocate(hugetlb memfd)", e as i32);
        }
        SnapshotError::AllocateMemfd(e) => ("fallocate(memfd)", e),
        SnapshotError::AddSeals(e) => ("F_ADD_SEALS", e),
        SnapshotError::GetSeals(e) => ("F_GET_SEALS", e),
    };
    UffdError::Os {
        op,
        errno: errno as i32,
    }
}

pub(super) fn allocate_snapshot(length: u64, huge: bool) -> Result<RawFd, UffdError> {
    binding::host_snapshot_allocate(length, huge).map_err(|error| snapshot_error(error, huge))
}

pub(super) fn seal_snapshot(fd: RawFd) -> Result<u32, UffdError> {
    binding::host_snapshot_seal(fd).map_err(|error| snapshot_error(error, false))
}

pub(super) fn snapshot_seals(fd: RawFd) -> Result<u32, UffdError> {
    binding::host_snapshot_seals(fd).map_err(|error| snapshot_error(error, false))
}

pub(super) use binding::vesper__aether_2kvm__snapshot__GuestMapping as Mapping;

pub(super) fn mmap(len: usize, kind: Mapping, fd: RawFd) -> Result<usize, UffdError> {
    binding::host_map_guest(fd, len as u64, kind)
        .map(|base| base as usize)
        .map_err(|errno| UffdError::Os {
            op: "mmap",
            errno: errno as i32,
        })
}

pub(super) fn snapshot_write_page(
    file: &std::fs::File,
    index: usize,
    page: &[u8; crate::PAGE_BYTES],
) -> Result<(), UffdError> {
    binding::host_snapshot_write(file.as_raw_fd(), index as u64, page).map_err(|errno| {
        UffdError::Os {
            op: "pwrite(memfd)",
            errno: errno as i32,
        }
    })
}

pub(super) fn snapshot_read_page(
    file: &std::fs::File,
    index: usize,
    page: &mut [u8; crate::PAGE_BYTES],
) -> Result<(), UffdError> {
    binding::host_snapshot_read(file.as_raw_fd(), index as u64, page).map_err(|errno| {
        UffdError::Os {
            op: "pread(memfd)",
            errno: errno as i32,
        }
    })
}

pub(super) fn new_stop() -> Result<RawFd, UffdError> {
    binding::host_stop_new().map_err(|errno| UffdError::Os {
        op: "eventfd",
        errno: errno as i32,
    })
}

pub(super) fn notify_stop(fd: RawFd) -> bool {
    binding::host_stop_notify(fd)
}

pub(super) fn fault_target(
    base: usize,
    len: usize,
    granule: usize,
    address: u64,
    served: u64,
    budget: u64,
) -> Result<(usize, u64), UffdError> {
    binding::host_fault_target(
        base as u64,
        len as u64,
        granule as u64,
        address,
        served,
        budget,
    )
    .map(|(index, dst)| (index as usize, dst))
    .map_err(|error| match error {
        FaultError::BadGranule => UffdError::InvalidRegion,
        FaultError::BudgetExhausted => UffdError::FaultBudget,
        FaultError::OutsideRegion => UffdError::FaultOutsideRegion { address },
    })
}

pub(super) fn prefetch_range(
    fd: RawFd,
    start: u64,
    length: usize,
    granule: usize,
    source: Option<&[u8]>,
) -> Result<(u64, u64), i32> {
    let action = match source {
        Some(bytes) if bytes.len() == length => Action::CopyFrom(bytes.as_ptr() as u64),
        Some(_) => return Err(libc::EINVAL),
        None => Action::ContinueRange,
    };
    // The source slice is live across the whole call, including retries.
    binding::host_prefetch_range(fd, start, length as u64, granule as u64, action)
        .map_err(|errno| errno as i32)
}

pub(super) fn prefetch_minor(
    fd: RawFd,
    base: usize,
    length: usize,
    granule: usize,
    hot: &crate::hotset::HotSet,
) -> Result<crate::host::UffdStats, UffdError> {
    let pages: Vec<u64> = hot.pages().iter().map(|&page| page as u64).collect();
    let (mapped, raced) =
        binding::host_prefetch_minor(fd, base as u64, length as u64, granule as u64, &pages)
            .map_err(|errno| UffdError::Os {
                op: "UFFDIO_CONTINUE (prefetch)",
                errno: errno as i32,
            })?;
    Ok(crate::host::UffdStats {
        continued: mapped,
        prefetched: mapped,
        raced,
        ..Default::default()
    })
}
