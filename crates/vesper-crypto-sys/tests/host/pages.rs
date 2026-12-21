//! Observe locked-page behavior through the public Rust API and C ABI.
//! Vesper checks the transcript, including handle counts and status codes.

use std::sync::Mutex;
use vesper_crypto_sys::live_handles;
use vesper_crypto_sys::pages::*;

const BINARY: &str = "VESPER_CRYPTO_TEST";
const SUITE: &str = "crypto-host";
#[path = "../../../../tests/integration/host/trace.rs"]
mod trace;
use trace::Trace;

// The live counters are process-wide.
static SERIAL: Mutex<()> = Mutex::new(());
const PAGES_COUNTER: usize = 3;
const SAMPLE_LEN: usize = 48;
const WINDOW: usize = 4;
const OFFSET: u64 = 10;
const OPTIONAL_LOCK: u32 = 0;
const UNMAPPABLE: u64 = u64::MAX / 2;

fn pages() -> *mut Pages {
    let mut fail = [0u8; PAGES_FAIL_LEN];
    unsafe {
        vcr_pages_new(
            SAMPLE_LEN as u64,
            OPTIONAL_LOCK,
            fail.as_mut_ptr(),
            fail.len(),
        )
    }
}

fn handles(t: &mut Trace) {
    t.words(&[live_handles()[PAGES_COUNTER] as u64]);
}

#[test]
fn pages_round_trip_and_count_handles() {
    let serial = SERIAL.lock().unwrap();
    let mut t = Trace::default();
    handles(&mut t);
    let p = pages();
    t.words(&[u64::from(p.is_null())]);
    handles(&mut t);
    if !p.is_null() {
        let sample = (1..=SAMPLE_LEN as u8).collect::<Vec<_>>();
        let mut back = [0; SAMPLE_LEN];
        let mut mid = [0; WINDOW];
        unsafe {
            t.words(&[
                vcr_pages_info(p, INFO_LEN),
                vcr_pages_info(p, INFO_PAGE_ALIGNED),
                vcr_pages_info(p, INFO_MAPPED_LEN),
                vcr_pages_all_zero(p).into(),
                vcr_pages_write(p, 0, sample.as_ptr(), sample.len()).into(),
                vcr_pages_all_zero(p).into(),
                vcr_pages_read(p, 0, back.as_mut_ptr(), back.len()).into(),
            ]);
            t.bytes(&back);
            t.words(&[vcr_pages_read(p, OFFSET, mid.as_mut_ptr(), mid.len()).into()]);
            t.bytes(&mid);
            t.words(&[vcr_pages_wipe(p).into(), vcr_pages_all_zero(p).into()]);
            vcr_pages_free(p);
            vcr_pages_free(std::ptr::null_mut());
        }
    }
    handles(&mut t);
    drop(serial);
    t.verdict("pages_round_trip_and_count_handles");
}

#[test]
fn out_of_range_copies_are_refused_untouched() {
    let serial = SERIAL.lock().unwrap();
    let mut t = Trace::default();
    let p = pages();
    t.words(&[u64::from(p.is_null())]);
    if !p.is_null() {
        let ones = [0xff; SAMPLE_LEN];
        let mut out = [0xaa; SAMPLE_LEN + 1];
        unsafe {
            t.words(&[
                vcr_pages_write(p, 1, ones.as_ptr(), ones.len()).into(),
                vcr_pages_write(p, u64::MAX, ones.as_ptr(), 1).into(),
                vcr_pages_all_zero(p).into(),
                vcr_pages_read(p, 0, out.as_mut_ptr(), out.len()).into(),
            ]);
            t.bytes(&out);
            t.words(&[
                vcr_pages_info(p, INFO_MAPPED_LEN),
                vcr_pages_write(p, SAMPLE_LEN as u64, ones.as_ptr(), 1).into(),
            ]);
            vcr_pages_free(p);
        }
    }
    drop(serial);
    t.verdict("out_of_range_copies_are_refused_untouched");
}

fn failure(t: &mut Trace, len: u64, record: &mut [u8]) {
    let p = unsafe { vcr_pages_new(len, OPTIONAL_LOCK, record.as_mut_ptr(), record.len()) };
    t.words(&[u64::from(p.is_null())]);
    t.bytes(record);
    if !p.is_null() {
        unsafe { vcr_pages_free(p) };
    }
}

#[test]
fn failures_are_reported_in_the_record() {
    let serial = SERIAL.lock().unwrap();
    let mut t = Trace::default();
    handles(&mut t);
    failure(&mut t, 0, &mut [0; PAGES_FAIL_LEN]);
    failure(&mut t, UNMAPPABLE, &mut [0; PAGES_FAIL_LEN]);
    failure(&mut t, 0, &mut [0x55; PAGES_FAIL_LEN - 1]);
    handles(&mut t);
    drop(serial);
    t.verdict("failures_are_reported_in_the_record");
}

#[test]
fn rust_api_matches_the_abi_view() {
    let serial = SERIAL.lock().unwrap();
    let mut t = Trace::default();
    let mut page = Pages::new(SAMPLE_LEN).unwrap();
    t.words(&[
        page.len() as u64,
        page.is_page_aligned().into(),
        page.mapped_len() as u64,
    ]);
    page.bytes_mut().fill(0x5a);
    t.bytes(page.bytes());
    t.words(&[page.all_zero().into()]);
    page.wipe();
    t.words(&[page.all_zero().into()]);
    t.bytes(format!("{:?}", Pages::new(0).err()).as_bytes());
    t.bytes(match page.mlock() {
        Protection::Applied => b"Applied",
        Protection::Failed { .. } => b"Failed",
        Protection::Unavailable => b"Unavailable",
    });
    t.words(&[unsafe { vcr_pages_info(&page, INFO_MLOCK) }]);
    drop(serial);
    t.verdict("rust_api_matches_the_abi_view");
}
