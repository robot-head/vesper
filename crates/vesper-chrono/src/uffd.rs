//! Each registration belongs to one live anonymous mapping. The Vesper
//! backend owns the Linux UAPI. Collection is only allowed with writers
//! quiescent (a parked fiber or an exclusively borrowed arena).
use std::fs::File;
use std::io;
use std::os::fd::AsRawFd;

#[allow(unsafe_code, missing_docs, dead_code, clippy::all)]
#[rustfmt::skip]
#[path = "../port/uffd_binding.rs"]
mod sys;

#[derive(Debug)]
pub(crate) struct Watch {
    fd: i64,
    pagemap: File,
    start: u64,
    end: u64,
}

impl Drop for Watch {
    fn drop(&mut self) {
        sys::uffd_close(self.fd);
    }
}

fn checked(rc: i64) -> io::Result<i64> {
    if rc < 0 {
        Err(io::Error::from_raw_os_error((-rc) as i32))
    } else {
        Ok(rc)
    }
}

impl Watch {
    pub(crate) fn register((start, end): (u64, u64)) -> io::Result<Self> {
        let pagemap = File::open("/proc/self/pagemap")?;
        let fd = checked(sys::uffd_open(libc::SYS_userfaultfd, start, end - start))?;
        let watch = Self {
            fd,
            pagemap,
            start,
            end,
        };
        watch.arm()?;
        // A successful UFFDIO_API alone doesn't establish that this kernel
        // allows PAGEMAP_SCAN. Test both before committing to this backend.
        if !watch.scan()?.is_empty() {
            return Err(io::Error::other("new userfaultfd epoch already dirty"));
        }
        Ok(watch)
    }

    fn arm(&self) -> io::Result<()> {
        checked(sys::uffd_arm(self.fd, self.start, self.end - self.start))?;
        Ok(())
    }

    fn scan(&self) -> io::Result<Vec<usize>> {
        const RUNS: usize = 64;
        // linux/fs.h struct page_region, native words.
        const REGION_WORDS: usize = 3;
        let mut regions = [[0u64; REGION_WORDS]; RUNS];
        let page = vesper_fiber_abi::write_watch::page_size() as u64;
        let mut cursor = self.start;
        let mut dirty = Vec::new();
        while cursor < self.end {
            let mut next = [0];
            // The ioctl writes at most RUNS page_region records to this
            // exclusive buffer and retains no pointer after it returns.
            let count = checked(sys::uffd_scan(
                i64::from(self.pagemap.as_raw_fd()),
                cursor,
                self.end,
                regions.as_mut_ptr() as u64,
                RUNS as u64,
                &mut next,
            ))? as usize;
            for &[lo, hi, _] in &regions[..count] {
                if lo < cursor
                    || hi <= lo
                    || hi > next[0]
                    || !lo.is_multiple_of(page)
                    || !hi.is_multiple_of(page)
                {
                    return Err(io::Error::other("invalid PAGEMAP_SCAN range"));
                }
                let index = |addr| ((addr - self.start) / page) as usize;
                dirty.extend(index(lo)..index(hi));
                cursor = hi;
            }
            cursor = next[0];
        }
        Ok(dirty)
    }

    pub(crate) fn take_dirty(&mut self) -> io::Result<Vec<usize>> {
        let dirty = self.scan()?;
        if !dirty.is_empty() {
            self.arm()?;
        }
        Ok(dirty)
    }
}
