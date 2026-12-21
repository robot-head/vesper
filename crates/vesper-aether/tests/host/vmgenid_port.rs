//! The Vesper vmgenid address validation and ID encoding against the Rust
//! reference (under `vesper-port`).
#![cfg(feature = "vesper-port")]
mod observe;

use vesper_aether::devices::vmgenid::VmGenIdDevice;
use vesper_aether::fork::VmGenId;

#[test]
fn address_validation_matches_rust() {
    let addrs = [
        0u64,
        8,
        4080,
        4088, // crosses 4 KiB page boundary
        4092,
        4096,
        0x1000_0ff0,
        0x1000_0ff8,
    ];
    let mut t = observe::start();
    for gpa in addrs {
        t.words(&[
            gpa,
            VmGenIdDevice::new(gpa, 5).is_ok().into(),
            VmGenIdDevice::valid_addr_reference(gpa).into(),
        ]);
    }
    t.verdict("address_validation_matches_rust");
}

#[test]
fn encode_matches_rust() {
    let id = VmGenId {
        lo: 0x0123_4567_89ab_cdef,
        hi: 0xfedc_ba98_7654_3210,
    };
    let mut t = observe::start();
    t.bytes(&VmGenIdDevice::encode(id));
    t.bytes(&VmGenIdDevice::encode_reference(id));
    t.verdict("encode_matches_rust");
}
