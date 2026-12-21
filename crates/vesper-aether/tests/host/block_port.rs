//! The Vesper virtio-blk device's span math, discard/write-zeroes
//! validation and configuration space against the rules of virtio-v1.2
//! §5.2 (the Rust device it replaced is compared in
//! src/port_reference_tests/block.rs).

mod observe;
use vesper_aether::devices::block::{
    BlockDevice, SECTOR_BYTES, VIRTIO_BLK_WRITE_ZEROES_FLAG_UNMAP,
};
use vesper_aether::devices::mmio::VirtioDevice;

const REQUEST_BYTES: usize = 16;
const CONFIG_BYTES: usize = 60;
const SECTOR_OFFSET: usize = 8;
const COUNT_OFFSET: usize = 8;
const FLAGS_OFFSET: usize = 12;
const SEGMENT_BYTES: usize = 16;
const DISCARD: u32 = 11;
const WRITE_ZEROES: u32 = 13;
const DISCARD_AND_ZEROES: u64 = (1 << 13) | (1 << 14);

fn seg(sector: u64, num_sectors: u32, flags: u32) -> [u8; SEGMENT_BYTES] {
    let mut b = [0u8; SEGMENT_BYTES];
    b[..COUNT_OFFSET].copy_from_slice(&sector.to_le_bytes());
    b[COUNT_OFFSET..FLAGS_OFFSET].copy_from_slice(&num_sectors.to_le_bytes());
    b[FLAGS_OFFSET..].copy_from_slice(&flags.to_le_bytes());
    b
}

#[test]
fn span_and_config_match_rust() {
    let dev = BlockDevice::new(vec![0xAA; 64 * SECTOR_BYTES as usize], false, "test-disk")
        .unwrap()
        .with_queues(4)
        .unwrap();
    let mut t = observe::start();
    for (sector, len) in [
        (0, 512),
        (1, 1024),
        (63, 512),
        (64, 512),
        (0, 513),
        (u64::MAX / 512, 1024),
    ] {
        let mut d =
            BlockDevice::new(vec![0xAA; 64 * SECTOR_BYTES as usize], false, "test-disk").unwrap();
        let mut req = [0u8; REQUEST_BYTES];
        req[SECTOR_OFFSET..].copy_from_slice(&sector.to_le_bytes());
        let resp = d.handle_for_port_test(&req, len + 1).unwrap();
        t.words(&[
            sector,
            len,
            (*resp.last().unwrap()).into(),
            resp.len() as u64,
        ]);
    }

    let mut cfg = [0u8; CONFIG_BYTES];
    dev.read_config(0, &mut cfg);
    t.bytes(&cfg);

    let ro = BlockDevice::new(vec![0xBB; 16 * SECTOR_BYTES as usize], true, "test-ro").unwrap();
    let mut ro_cfg = [0u8; CONFIG_BYTES];
    ro.read_config(0, &mut ro_cfg);
    t.bytes(&ro_cfg);
    t.verdict("span_and_config_match_rust");
}

#[test]
fn discard_and_write_zeroes_match_rust() {
    let cases: &[(bool, bool, Vec<u8>, u64)] = &[
        (false, true, seg(0, 8, 0).to_vec(), 0),
        // Unaligned discard sector must return IOERR.
        (false, true, seg(1, 8, 0).to_vec(), 0),
        // Unaligned discard count must return IOERR.
        (false, true, seg(0, 4, 0).to_vec(), 0),
        // UNMAP flag on discard must return UNSUPP.
        (
            false,
            true,
            seg(0, 8, VIRTIO_BLK_WRITE_ZEROES_FLAG_UNMAP).to_vec(),
            0,
        ),
        // Unknown flag on write-zeroes must return UNSUPP.
        (false, false, seg(0, 1, 2).to_vec(), 0),
        // Valid write-zeroes with UNMAP flag.
        (
            false,
            false,
            seg(3, 2, VIRTIO_BLK_WRITE_ZEROES_FLAG_UNMAP).to_vec(),
            0,
        ),
        // Multi-segment where second segment is out of range -> atomic IOERR.
        (false, false, [seg(0, 2, 0), seg(63, 2, 0)].concat(), 0),
        // Read-only disk -> IOERR.
        (true, false, seg(0, 1, 0).to_vec(), 0),
        // Non-zero data_in -> IOERR.
        (false, false, seg(0, 1, 0).to_vec(), 1),
    ];

    let mut t = observe::start();
    for (ro, discard, payload, data_in) in cases {
        let mut dev =
            BlockDevice::new(vec![0x5A; 64 * SECTOR_BYTES as usize], *ro, "test-disk").unwrap();
        let kind = if *discard { DISCARD } else { WRITE_ZEROES };
        let mut req = Vec::with_capacity(REQUEST_BYTES + payload.len());
        req.extend_from_slice(&kind.to_le_bytes());
        req.extend_from_slice(&0u32.to_le_bytes());
        req.extend_from_slice(&0u64.to_le_bytes());
        req.extend_from_slice(payload);
        // Activate with DISCARD + WRITE_ZEROES features.
        dev.activate(DISCARD_AND_ZEROES);
        let resp = dev.handle_for_port_test(&req, *data_in + 1).unwrap();
        let status = *resp.last().unwrap();
        t.words(&[status.into()]);
        t.bytes(payload);
        t.bytes(dev.disk());
    }
    t.verdict("discard_and_write_zeroes_match_rust");
}
