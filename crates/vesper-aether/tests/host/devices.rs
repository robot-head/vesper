//! VirtIO MMIO transport and device models, driven by the specification-level
//! driver in `common` (virtio-v1.2 §2.1, §2.8, §3.1, §4.2, §5.1, §5.2, §5.10).
#[path = "../common/mod.rs"]
mod common;
mod completion;
mod observe;

use common::*;
use vesper_aether::devices::block::*;
use vesper_aether::devices::mmio::*;
use vesper_aether::devices::net::*;
use vesper_aether::devices::vsock::*;

const BASE: u64 = VIRTIO_F_VERSION_1 | VIRTIO_F_RING_PACKED;

fn disk(sectors: usize) -> Vec<u8> {
    (0..sectors * 512).map(|i| (i / 512) as u8).collect()
}

fn blk_req(kind: u32, sector: u64) -> [u8; 16] {
    let mut h = [0u8; 16];
    h[0..4].copy_from_slice(&kind.to_le_bytes());
    h[8..16].copy_from_slice(&sector.to_le_bytes());
    h
}

fn block(
    trace: &mut observe::Trace,
    read_only: bool,
) -> (
    MmioTransport<BlockDevice>,
    vesper_aether::guest_mem::GuestMemory,
    DriverQueue,
) {
    let mut m = ram();
    let mut t = MmioTransport::new(
        BlockDevice::new(disk(64), read_only, "aether-disk-0").unwrap(),
        7,
    );
    let q = DriverQueue::new(0, 0x1000, 8);
    let st = init(&mut t, &mut m, BASE | VIRTIO_BLK_F_FLUSH, &[&q]);
    trace.words(&[st.into()]);
    (t, m, q)
}

#[test]
fn register_file_identifies_a_version_2_device() {
    let mut t = MmioTransport::new(BlockDevice::new(disk(8), false, "d").unwrap(), 1);
    let mut trace = observe::start();
    for offset in [
        reg::MAGIC_VALUE,
        reg::VERSION,
        reg::DEVICE_ID,
        reg::VENDOR_ID,
    ] {
        trace.words(&[r32(&mut t, offset).into()]);
    }
    let mut m = ram();
    w32(&mut t, &mut m, reg::DEVICE_FEATURES_SEL, 1);
    let hi = r32(&mut t, reg::DEVICE_FEATURES);
    w32(&mut t, &mut m, reg::DEVICE_FEATURES_SEL, 0);
    let lo = r32(&mut t, reg::DEVICE_FEATURES);
    trace.words(&[(u64::from(hi) << u32::BITS) | u64::from(lo)]);
    w32(&mut t, &mut m, reg::DEVICE_FEATURES_SEL, 2);
    trace.words(&[r32(&mut t, reg::DEVICE_FEATURES).into()]);
    // Queue 0 exists; queue 1 reports QueueNumMax 0.
    trace.words(&[r32(&mut t, reg::QUEUE_NUM_MAX).into()]);
    w32(&mut t, &mut m, reg::QUEUE_SEL, 1);
    trace.words(&[r32(&mut t, reg::QUEUE_NUM_MAX).into()]);
    // No shared memory regions: length reads as -1.
    trace.words(&[
        r32(&mut t, reg::SHM_LEN_LOW).into(),
        r32(&mut t, reg::SHM_LEN_HIGH).into(),
    ]);
    // Block config: capacity (64-bit) and blk_size.
    let mut cap = [0u8; 8];
    t.read(reg::CONFIG, &mut cap).unwrap();
    trace.words(&[u64::from_le_bytes(cap)]);
    let mut bs = [0u8; 4];
    t.read(reg::CONFIG + 20, &mut bs).unwrap();
    trace.words(&[u32::from_le_bytes(bs).into()]);
    trace.verdict("register_file_identifies_a_version_2_device");
}

#[test]
fn register_access_rules_are_typed_errors() {
    let mut t = MmioTransport::new(BlockDevice::new(disk(8), false, "d").unwrap(), 1);
    let mut m = ram();
    let mut b2 = [0u8; 2];
    let mut trace = observe::start();
    trace.response(t.read(reg::STATUS, &mut b2));
    let mut b4 = [0u8; 4];
    trace.response(t.read(reg::STATUS + 1, &mut b4));
    trace.response(t.read(reg::QUEUE_NOTIFY, &mut b4));
    trace.response(t.read(reg::DRIVER_FEATURES, &mut b4));
    trace.response(t.write(&mut m, reg::MAGIC_VALUE, &[0; 4]));
    trace.response(t.read(0x200, &mut b4));
    trace.response(t.read(reg::QUEUE_RESET, &mut b4));
    let mut b3 = [0u8; 3];
    trace.response(t.read(reg::CONFIG, &mut b3));
    let mut b8 = [0u8; 8];
    trace.response(t.read(reg::CONFIG + 56, &mut b8));
    trace.response(t.write(&mut m, reg::CONFIG, &[0; 4]));
    // Notify before DRIVER_OK.
    trace.response(t.write(&mut m, reg::QUEUE_NOTIFY, &0u32.to_le_bytes()));
    trace.verdict("register_access_rules_are_typed_errors");
}

#[test]
fn feature_negotiation_follows_section_3_1() {
    let mut m = ram();
    let q = DriverQueue::new(0, 0x1000, 8);
    // A driver that does not accept RING_PACKED gets split rings.
    let mut t = MmioTransport::new(BlockDevice::new(disk(8), false, "d").unwrap(), 1);
    let split = DriverQueue::split(0, 0x1000, 8);
    let st = init(&mut t, &mut m, VIRTIO_F_VERSION_1, &[&split]);
    let mut trace = observe::start();
    trace.words(&[st.into()]);
    trace.response(t.ring_format());
    // Accepting a feature the device did not offer sees FEATURES_OK cleared.
    let st = init(&mut t, &mut m, VIRTIO_F_VERSION_1 | (1 << 41), &[&q]);
    trace.words(&[st.into(), t.stats().rejected_feature_sets]);
    trace.response(t.write(
        &mut m,
        reg::STATUS,
        &(status::ACKNOWLEDGE | status::DRIVER | status::DRIVER_OK).to_le_bytes(),
    ));
    // So is a device feature it did not offer (RO on a writable disk).
    let st = init(&mut t, &mut m, BASE | VIRTIO_BLK_F_RO, &[&q]);
    trace.words(&[st.into()]);
    // Legacy-only (no VERSION_1) is refused.
    let st = init(&mut t, &mut m, VIRTIO_F_RING_PACKED, &[&q]);
    trace.words(&[st.into()]);
    // A valid set negotiates and activates.
    let st = init(&mut t, &mut m, BASE | VIRTIO_BLK_F_FLUSH, &[&q]);
    trace.words(&[st.into(), t.negotiated_features()]);
    // Features are frozen after FEATURES_OK; status bits cannot be cleared.
    trace.response(t.write(&mut m, reg::DRIVER_FEATURES, &0u32.to_le_bytes()));
    trace.response(t.write(&mut m, reg::STATUS, &status::ACKNOWLEDGE.to_le_bytes()));
    trace.response(t.write(
        &mut m,
        reg::STATUS,
        &(st | status::DEVICE_NEEDS_RESET).to_le_bytes(),
    ));
    trace.verdict("feature_negotiation_follows_section_3_1");
}

#[test]
fn queue_registers_are_validated() {
    let mut m = ram();
    let mut t = MmioTransport::new(BlockDevice::new(disk(8), false, "d").unwrap(), 1);
    w32(&mut t, &mut m, reg::QUEUE_SEL, 0);
    w32(&mut t, &mut m, reg::QUEUE_NUM, 8);
    // The ring format is only known after FEATURES_OK.
    let mut trace = observe::start();
    trace.response(t.write(&mut m, reg::QUEUE_READY, &1u32.to_le_bytes()));
    trace.words(&[init(&mut t, &mut m, BASE, &[]).into()]);
    w32(&mut t, &mut m, reg::QUEUE_SEL, 0);
    trace.response(t.write(&mut m, reg::QUEUE_NUM, &257u32.to_le_bytes()));
    trace.response(t.write(&mut m, reg::QUEUE_NUM, &0u32.to_le_bytes()));
    w32(&mut t, &mut m, reg::QUEUE_NUM, 8);
    // Descriptor ring outside RAM.
    w32(&mut t, &mut m, reg::QUEUE_DESC_LOW, 0xffff_f000);
    w32(&mut t, &mut m, reg::QUEUE_DRIVER_LOW, 0x8_0000);
    w32(&mut t, &mut m, reg::QUEUE_DEVICE_LOW, 0x8_0080);
    trace.response(t.write(&mut m, reg::QUEUE_READY, &1u32.to_le_bytes()));
    // Misaligned ring.
    w32(&mut t, &mut m, reg::QUEUE_DESC_LOW, 0x1008);
    trace.response(t.write(&mut m, reg::QUEUE_READY, &1u32.to_le_bytes()));
    w32(&mut t, &mut m, reg::QUEUE_DESC_LOW, 0x1000);
    w32(&mut t, &mut m, reg::QUEUE_READY, 1);
    trace.words(&[r32(&mut t, reg::QUEUE_READY).into()]);
    // Queue registers are frozen while ready.
    trace.response(t.write(&mut m, reg::QUEUE_NUM, &4u32.to_le_bytes()));
    w32(&mut t, &mut m, reg::QUEUE_SEL, 3);
    trace.response(t.write(&mut m, reg::QUEUE_NUM, &4u32.to_le_bytes()));
    trace.verdict("queue_registers_are_validated");
}

#[test]
fn block_read_write_flush_and_get_id() {
    let mut trace = observe::start();
    let (mut t, mut m, mut q) = block(&mut trace, false);
    // OUT: write sector 3 with 0xAB.
    m.write(0x1_0000, &blk_req(VIRTIO_BLK_T_OUT, 3)).unwrap();
    m.write(0x1_1000, &[0xAB; 512]).unwrap();
    let id = q.post(
        &mut m,
        &[
            (0x1_0000, 16, false),
            (0x1_1000, 512, false),
            (0x1_2000, 1, true),
        ],
    );
    w32(&mut t, &mut m, reg::QUEUE_NOTIFY, 0);
    trace.completed(id, q.used(&m));
    trace.words(&[
        (m.read_u16(0x1_2000).unwrap() as u8).into(),
        t.interrupt_pending().into(),
        r32(&mut t, reg::INTERRUPT_STATUS).into(),
    ]);
    w32(&mut t, &mut m, reg::INTERRUPT_ACK, INT_USED_BUFFER);
    trace.words(&[t.interrupt_pending().into()]);
    trace.bytes(&t.device().disk()[3 * 512..4 * 512]);
    trace.bytes(&t.device().durable()[3 * 512..4 * 512]);
    // IN: read sectors 2..4 back, split over two writable buffers.
    m.write(0x1_0000, &blk_req(VIRTIO_BLK_T_IN, 2)).unwrap();
    let id = q.post(
        &mut m,
        &[
            (0x1_0000, 16, false),
            (0x2_0000, 512, true),
            (0x2_1000, 513, true),
        ],
    );
    w32(&mut t, &mut m, reg::QUEUE_NOTIFY, 0);
    trace.completed(id, q.used(&m));
    let mut a = [0u8; 512];
    m.read(0x2_0000, &mut a).unwrap();
    trace.bytes(&a);
    let mut b = [0u8; 513];
    m.read(0x2_1000, &mut b).unwrap();
    trace.bytes(&b[..512]);
    trace.words(&[b[512].into()]);
    // FLUSH makes the write durable.
    m.write(0x1_0000, &blk_req(VIRTIO_BLK_T_FLUSH, 0)).unwrap();
    let id = q.post(&mut m, &[(0x1_0000, 16, false), (0x1_2000, 1, true)]);
    w32(&mut t, &mut m, reg::QUEUE_NOTIFY, 0);
    trace.completed(id, q.used(&m));
    trace.bytes(&t.device().durable()[3 * 512..4 * 512]);
    // GET_ID: 20 bytes, NUL padded.
    m.write(0x1_0000, &blk_req(VIRTIO_BLK_T_GET_ID, 0)).unwrap();
    let id = q.post(&mut m, &[(0x1_0000, 16, false), (0x3_0000, 21, true)]);
    w32(&mut t, &mut m, reg::QUEUE_NOTIFY, 0);
    trace.completed(id, q.used(&m));
    let mut idb = [0u8; 21];
    m.read(0x3_0000, &mut idb).unwrap();
    trace.bytes(&idb);
    trace.words(&[
        t.device().stats().writes,
        t.device().stats().reads,
        t.device().stats().flushes,
    ]);
    trace.verdict("block_read_write_flush_and_get_id");
}

#[test]
fn block_errors_report_in_band_and_leave_the_disk_unchanged() {
    let mut trace = observe::start();
    let (mut t, mut m, mut q) = block(&mut trace, false);
    trace.bytes(t.device().disk());
    let cases: &[(u32, u64, u32)] = &[
        (VIRTIO_BLK_T_OUT, 64, 512),             // past the end
        (VIRTIO_BLK_T_OUT, u64::MAX / 256, 512), // overflow
        (VIRTIO_BLK_T_OUT, 0, 100),              // partial sector
        (77, 0, 0),                              // unknown type
    ];
    for &(kind, sector, n) in cases {
        m.write(0x1_0000, &blk_req(kind, sector)).unwrap();
        let mut bufs = vec![(0x1_0000, 16, false)];
        if n > 0 {
            bufs.push((0x1_1000, n, false));
        }
        bufs.push((0x1_2000, 1, true));
        let id = q.post(&mut m, &bufs);
        w32(&mut t, &mut m, reg::QUEUE_NOTIFY, 0);
        trace.completed(id, q.used(&m));
        let mut s = [0u8];
        m.read(0x1_2000, &mut s).unwrap();
        trace.words(&[s[0].into()]);
    }
    // IN past the end: status at the last writable byte.
    m.write(0x1_0000, &blk_req(VIRTIO_BLK_T_IN, 63)).unwrap();
    let id = q.post(&mut m, &[(0x1_0000, 16, false), (0x2_0000, 1025, true)]);
    w32(&mut t, &mut m, reg::QUEUE_NOTIFY, 0);
    trace.completed(id, q.used(&m));
    let mut s = [0u8];
    m.read(0x2_0000 + 1024, &mut s).unwrap();
    trace.words(&[s[0].into()]);
    // Short header.
    let id = q.post(&mut m, &[(0x1_0000, 8, false), (0x1_2000, 1, true)]);
    w32(&mut t, &mut m, reg::QUEUE_NOTIFY, 0);
    trace.completed(id, q.used(&m));
    m.read(0x1_2000, &mut s).unwrap();
    trace.words(&[s[0].into()]);
    trace.bytes(t.device().disk());

    // A read-only disk refuses OUT and offers VIRTIO_BLK_F_RO.
    let (mut t, mut m, mut q) = block(&mut trace, true);
    trace.words(&[t.offered_features()]);
    m.write(0x1_0000, &blk_req(VIRTIO_BLK_T_OUT, 0)).unwrap();
    let id = q.post(
        &mut m,
        &[
            (0x1_0000, 16, false),
            (0x1_1000, 512, false),
            (0x1_2000, 1, true),
        ],
    );
    w32(&mut t, &mut m, reg::QUEUE_NOTIFY, 0);
    trace.completed(id, q.used(&m));
    m.read(0x1_2000, &mut s).unwrap();
    trace.words(&[s[0].into()]);
    trace.bytes(t.device().disk());
    trace.verdict("block_errors_report_in_band_and_leave_the_disk_unchanged");
}

#[test]
fn ring_wraps_many_times_with_in_order_completion() {
    let mut trace = observe::start();
    let (mut t, mut m, mut q) = block(&mut trace, false);
    for round in 0..40u64 {
        // Two requests per notification on an 8-entry ring (3 descriptors
        // each): the ring wraps every few rounds.
        let mut ids = Vec::new();
        for k in 0..2u64 {
            let hdr = 0x1_0000 + k * 0x100;
            let st = 0x1_2000 + k;
            m.write(hdr, &blk_req(VIRTIO_BLK_T_IN, (round + k) % 64))
                .unwrap();
            ids.push(q.post(
                &mut m,
                &[
                    (hdr, 16, false),
                    (0x4_0000 + k * 0x1000, 512, true),
                    (st, 1, true),
                ],
            ));
        }
        w32(&mut t, &mut m, reg::QUEUE_NOTIFY, 0);
        for (k, id) in ids.into_iter().enumerate() {
            trace.completed(id, q.used(&m));
            let mut b = [0u8; 1];
            m.read(0x4_0000 + k as u64 * 0x1000, &mut b).unwrap();
            trace.words(&[b[0].into()]);
        }
        trace.words(&[q.used(&m).is_some().into()]);
    }
    trace.words(&[t.stats().chains_completed]);
    trace.verdict("ring_wraps_many_times_with_in_order_completion");
}

#[test]
fn malformed_chains_set_needs_reset_and_reset_recovers() {
    let mut trace = observe::start();
    let (mut t, mut m, mut q) = block(&mut trace, false);
    // A descriptor pointing outside guest RAM.
    m.write(0x1_0000, &blk_req(VIRTIO_BLK_T_IN, 0)).unwrap();
    q.post(&mut m, &[(0x1_0000, 16, false), (0xdead_0000, 512, true)]);
    trace.response(t.write(&mut m, reg::QUEUE_NOTIFY, &0u32.to_le_bytes()));
    trace.words(&[t.status().into(), r32(&mut t, reg::INTERRUPT_STATUS).into()]);
    trace.response(t.write(&mut m, reg::QUEUE_NOTIFY, &0u32.to_le_bytes()));
    // Reset and reinitialise: the device works again.
    let mut q = DriverQueue::new(0, 0x1000, 8);
    let st = init(&mut t, &mut m, BASE, &[&q]);
    trace.words(&[st.into()]);
    m.write(0x1_0000, &blk_req(VIRTIO_BLK_T_IN, 5)).unwrap();
    let id = q.post(&mut m, &[(0x1_0000, 16, false), (0x2_0000, 513, true)]);
    w32(&mut t, &mut m, reg::QUEUE_NOTIFY, 0);
    trace.completed(id, q.used(&m));

    // Readable-after-writable ordering is malformed (§2.8.4).
    let mut q2 = DriverQueue::new(0, 0x1000, 8);
    init(&mut t, &mut m, BASE, &[&q2]);
    q2.post(&mut m, &[(0x2_0000, 16, true), (0x1_0000, 16, false)]);
    trace.response(t.write(&mut m, reg::QUEUE_NOTIFY, &0u32.to_le_bytes()));
    // A chain without a status byte cannot be answered in-band.
    let mut q3 = DriverQueue::new(0, 0x1000, 8);
    init(&mut t, &mut m, BASE, &[&q3]);
    q3.post(&mut m, &[(0x1_0000, 16, false)]);
    trace.response(t.write(&mut m, reg::QUEUE_NOTIFY, &0u32.to_le_bytes()));
    trace.verdict("malformed_chains_set_needs_reset_and_reset_recovers");
}

fn net(
    trace: &mut observe::Trace,
) -> (
    MmioTransport<NetDevice>,
    vesper_aether::guest_mem::GuestMemory,
    DriverQueue,
    DriverQueue,
) {
    let mut m = ram();
    let mut t = MmioTransport::new(NetDevice::new([2, 0, 0, 0, 0, 1], 1500).unwrap(), 3);
    let rx = DriverQueue::new(0, 0x1000, 16);
    let tx = DriverQueue::new(1, 0x2000, 16);
    let f = BASE | VIRTIO_NET_F_MAC | VIRTIO_NET_F_STATUS | VIRTIO_NET_F_MTU;
    trace.words(&[init(&mut t, &mut m, f, &[&rx, &tx]).into()]);
    (t, m, rx, tx)
}

fn frame(n: usize, tag: u8) -> Vec<u8> {
    let mut f = vec![tag; n];
    f[12] = 0x08; // EtherType IPv4
    f[13] = 0x00;
    f
}

#[test]
fn net_transmit_and_receive_frames() {
    let mut trace = observe::start();
    let (mut t, mut m, mut rx, mut tx) = net(&mut trace);
    let mut mac = [0u8; 6];
    for (i, b) in mac.iter_mut().enumerate() {
        let mut x = [0u8];
        t.read(reg::CONFIG + i as u64, &mut x).unwrap();
        *b = x[0];
    }
    trace.bytes(&mac);
    let mut st = [0u8; 2];
    t.read(reg::CONFIG + 6, &mut st).unwrap();
    trace.words(&[u16::from_le_bytes(st).into()]);
    // TX: header and frame in separate descriptors.
    let f = frame(60, 0x11);
    m.write(0x1_0000, &[0u8; NET_HDR_BYTES]).unwrap();
    m.write(0x1_1000, &f).unwrap();
    let id = tx.post(
        &mut m,
        &[
            (0x1_0000, NET_HDR_BYTES as u32, false),
            (0x1_1000, 60, false),
        ],
    );
    w32(&mut t, &mut m, reg::QUEUE_NOTIFY, 1);
    trace.completed(id, tx.used(&m));
    trace.bytes(&t.with_device(|d| d.take_tx()).unwrap_or_default());
    // TX with a GSO header is dropped (no offloads negotiated), buffer returned.
    let mut h = [0u8; NET_HDR_BYTES];
    h[1] = 1; // GSO_TCPV4
    m.write(0x1_0000, &h).unwrap();
    let id = tx.post(
        &mut m,
        &[
            (0x1_0000, NET_HDR_BYTES as u32, false),
            (0x1_1000, 60, false),
        ],
    );
    w32(&mut t, &mut m, reg::QUEUE_NOTIFY, 1);
    trace.completed(id, tx.used(&m));
    trace.words(&[
        t.with_device(|d| d.take_tx()).is_some().into(),
        t.device().stats().tx_dropped,
    ]);
    // RX: a frame arriving before buffers waits; posting buffers delivers it.
    let g = frame(100, 0x22);
    trace.words(&[t.with_device(|d| d.inject_rx(&g)).into()]);
    let id_small = rx.post(&mut m, &[(0x2_0000, 64, true)]);
    let id_big = rx.post(&mut m, &[(0x3_0000, 1526, true)]);
    w32(&mut t, &mut m, reg::QUEUE_NOTIFY, 0);
    // The too-small buffer is returned empty; the frame goes to the next.
    trace.completed(id_small, rx.used(&m));
    trace.completed(id_big, rx.used(&m));
    let mut got = vec![0u8; NET_HDR_BYTES + 100];
    m.read(0x3_0000, &mut got).unwrap();
    trace.bytes(&got[..NET_HDR_BYTES]);
    trace.bytes(&got[NET_HDR_BYTES..]);
    // A frame injected while buffers are posted is delivered on poll.
    let id = rx.post(&mut m, &[(0x3_0000, 1526, true)]);
    trace.words(&[t.with_device(|d| d.inject_rx(&frame(70, 0x33))).into()]);
    t.poll(&mut m, 0).unwrap();
    trace.completed(id, rx.used(&m));
    // Oversized frames are refused at injection.
    trace.words(&[
        t.with_device(|d| d.inject_rx(&frame(1600, 0))).into(),
        t.device().stats().rx_frames,
        t.device().stats().rx_dropped_small_buffer,
    ]);
    trace.verdict("net_transmit_and_receive_frames");
}

#[test]
fn net_transmit_backlog_is_bounded() {
    let mut trace = observe::start();
    let (mut t, mut m, _rx, mut tx) = net(&mut trace);
    let f = frame(60, 0x44);
    m.write(0x1_0000, &[0u8; NET_HDR_BYTES]).unwrap();
    m.write(0x1_1000, &f).unwrap();
    for _ in 0..TX_BACKLOG + 10 {
        let id = tx.post(
            &mut m,
            &[
                (0x1_0000, NET_HDR_BYTES as u32, false),
                (0x1_1000, 60, false),
            ],
        );
        w32(&mut t, &mut m, reg::QUEUE_NOTIFY, 1);
        trace.completed(id, tx.used(&m));
    }
    let stats = t.device().stats();
    trace.words(&[stats.tx_frames, stats.tx_dropped_backlog]);
    let mut drained = 0;
    while t.with_device(|d| d.take_tx()).is_some() {
        drained += 1;
    }
    trace.words(&[drained]);
    trace.verdict("net_transmit_backlog_is_bounded");
}

#[test]
fn net_link_change_bumps_config_generation() {
    let mut trace = observe::start();
    let (mut t, mut m, _rx, _tx) = net(&mut trace);
    let g0 = r32(&mut t, reg::CONFIG_GENERATION);
    w32(&mut t, &mut m, reg::INTERRUPT_ACK, 3);
    t.with_device(|d| d.set_link(false));
    trace.words(&[
        g0.into(),
        r32(&mut t, reg::CONFIG_GENERATION).into(),
        r32(&mut t, reg::INTERRUPT_STATUS).into(),
    ]);
    let mut st = [0u8; 2];
    t.read(reg::CONFIG + 6, &mut st).unwrap();
    trace.words(&[u16::from_le_bytes(st).into()]);
    trace.verdict("net_link_change_bumps_config_generation");
}

fn vsock(
    trace: &mut observe::Trace,
) -> (
    MmioTransport<VsockDevice>,
    vesper_aether::guest_mem::GuestMemory,
    DriverQueue,
    DriverQueue,
    DriverQueue,
) {
    let mut m = ram();
    let mut dev = VsockDevice::new(42).unwrap();
    dev.listen(5000).unwrap();
    let mut t = MmioTransport::new(dev, 9);
    let rx = DriverQueue::new(0, 0x1000, 16);
    let tx = DriverQueue::new(1, 0x2000, 16);
    let ev = DriverQueue::new(2, 0x3000, 4);
    trace.words(&[init(&mut t, &mut m, BASE, &[&rx, &tx, &ev]).into()]);
    (t, m, rx, tx, ev)
}

fn guest_pkt(op: u16, src_port: u32, dst_port: u32, payload: &[u8], fwd_cnt: u32) -> Vec<u8> {
    let mut v = VsockHeader {
        src_cid: 42,
        dst_cid: HOST_CID,
        src_port,
        dst_port,
        len: payload.len() as u32,
        kind: TYPE_STREAM,
        op,
        flags: 0,
        buf_alloc: 8192,
        fwd_cnt,
    }
    .encode()
    .to_vec();
    v.extend_from_slice(payload);
    v
}

/// Sends one guest packet on TX; returns nothing (TX completions are length 0).
fn send<D: vesper_aether::devices::mmio::VirtioDevice>(
    trace: &mut observe::Trace,
    t: &mut MmioTransport<D>,
    m: &mut vesper_aether::guest_mem::GuestMemory,
    tx: &mut DriverQueue,
    pkt: &[u8],
) {
    m.write(0x5_0000, pkt).unwrap();
    let id = tx.post(m, &[(0x5_0000, pkt.len() as u32, false)]);
    w32(t, m, vesper_aether::devices::mmio::reg::QUEUE_NOTIFY, 1);
    trace.completed(id, tx.used(m));
}

/// Posts one RX buffer, polls, and returns the packet delivered into it.
fn recv(
    t: &mut MmioTransport<VsockDevice>,
    m: &mut vesper_aether::guest_mem::GuestMemory,
    rx: &mut DriverQueue,
) -> Option<(VsockHeader, Vec<u8>)> {
    if rx.outstanding() == 0 {
        rx.post(m, &[(0x6_0000, 4096 + 44, true)]);
    }
    t.poll(m, 0).unwrap();
    let (_, len) = rx.used(m)?;
    let mut b = vec![0u8; len as usize];
    m.read(0x6_0000, &mut b).unwrap();
    let h = VsockHeader::decode(&b).unwrap();
    Some((h, b[44..].to_vec()))
}

#[test]
fn vsock_stream_connect_data_and_credit() {
    let mut trace = observe::start();
    let (mut t, mut m, mut rx, mut tx, _ev) = vsock(&mut trace);
    let mut cid = [0u8; 8];
    t.read(reg::CONFIG, &mut cid).unwrap();
    trace.words(&[u64::from_le_bytes(cid)]);
    // Guest connects to host port 5000.
    send(
        &mut trace,
        &mut t,
        &mut m,
        &mut tx,
        &guest_pkt(OP_REQUEST, 1234, 5000, &[], 0),
    );
    let (h, _) = recv(&mut t, &mut m, &mut rx).unwrap();
    trace.words(&[
        h.op.into(),
        h.src_cid,
        h.dst_cid,
        h.src_port.into(),
        h.dst_port.into(),
        h.buf_alloc.into(),
    ]);
    let key = (1234, 5000);
    trace.response(t.device().connection_state(key));
    // Guest sends data; the host reads it and returns credit.
    send(
        &mut trace,
        &mut t,
        &mut m,
        &mut tx,
        &guest_pkt(OP_RW, 1234, 5000, b"hello aether", 0),
    );
    trace.bytes(&t.with_device(|d| d.recv(key)).unwrap());
    let (h, _) = recv(&mut t, &mut m, &mut rx).unwrap();
    trace.words(&[h.op.into(), h.fwd_cnt.into()]);
    // Host sends no more than the guest's 8 KiB credit.
    let big = vec![7u8; 20_000];
    let sent = t.with_device(|d| d.send(key, &big)).unwrap();
    trace.words(&[sent as u64]);
    while let Some((h, p)) = recv(&mut t, &mut m, &mut rx) {
        trace.words(&[1, h.op.into(), h.len.into()]);
        trace.bytes(&p);
    }
    trace.words(&[0, t.with_device(|d| d.send(key, &big)).unwrap() as u64]);
    // The guest consumes 4096 and says so (fwd_cnt): 4096 more may flow.
    send(
        &mut trace,
        &mut t,
        &mut m,
        &mut tx,
        &guest_pkt(OP_CREDIT_UPDATE, 1234, 5000, &[], 4096),
    );
    trace.words(&[t.with_device(|d| d.send(key, &big)).unwrap() as u64]);
    // The guest shrinks its allocation below what is in flight (8192 bytes):
    // credit saturates at zero rather than wrapping into a fresh grant.
    let mut shrink = guest_pkt(OP_CREDIT_UPDATE, 1234, 5000, &[], 4096);
    shrink[36..40].copy_from_slice(&4096u32.to_le_bytes());
    send(&mut trace, &mut t, &mut m, &mut tx, &shrink);
    trace.words(&[t.with_device(|d| d.send(key, &big)).unwrap() as u64]);
    // Full shutdown from the guest: host answers RST and forgets the socket.
    while recv(&mut t, &mut m, &mut rx).is_some() {}
    let mut sd = guest_pkt(OP_SHUTDOWN, 1234, 5000, &[], 4096);
    sd[32..36].copy_from_slice(&(SHUTDOWN_RCV | SHUTDOWN_SEND).to_le_bytes());
    send(&mut trace, &mut t, &mut m, &mut tx, &sd);
    let (h, _) = recv(&mut t, &mut m, &mut rx).unwrap();
    trace.words(&[h.op.into()]);
    trace.response(t.device().connection_state(key));
    trace.verdict("vsock_stream_connect_data_and_credit");
}

#[test]
fn vsock_rejects_spoofed_malformed_and_unknown_traffic() {
    let mut trace = observe::start();
    let (mut t, mut m, mut rx, mut tx, _ev) = vsock(&mut trace);
    // No listener on 6000: RST.
    send(
        &mut trace,
        &mut t,
        &mut m,
        &mut tx,
        &guest_pkt(OP_REQUEST, 1, 6000, &[], 0),
    );
    trace.words(&[recv(&mut t, &mut m, &mut rx).unwrap().0.op.into()]);
    // Data on an unknown connection: RST.
    send(
        &mut trace,
        &mut t,
        &mut m,
        &mut tx,
        &guest_pkt(OP_RW, 9, 5000, b"x", 0),
    );
    trace.words(&[recv(&mut t, &mut m, &mut rx).unwrap().0.op.into()]);
    // Spoofed source CID: dropped, no reply.
    let mut p = guest_pkt(OP_REQUEST, 1, 5000, &[], 0);
    p[0..8].copy_from_slice(&43u64.to_le_bytes());
    send(&mut trace, &mut t, &mut m, &mut tx, &p);
    // len disagreeing with the payload: dropped.
    let mut p = guest_pkt(OP_RW, 1, 5000, b"abc", 0);
    p[24..28].copy_from_slice(&10u32.to_le_bytes());
    send(&mut trace, &mut t, &mut m, &mut tx, &p);
    // Truncated header: dropped.
    send(&mut trace, &mut t, &mut m, &mut tx, &[0u8; 20]);
    trace.words(&[recv(&mut t, &mut m, &mut rx).is_some().into()]);
    let s = t.device().stats();
    trace.words(&[s.spoofed, s.malformed]);
    // Credit violation: guest sends more than HOST_BUF_ALLOC without the host
    // consuming: the connection is reset.
    send(
        &mut trace,
        &mut t,
        &mut m,
        &mut tx,
        &guest_pkt(OP_REQUEST, 77, 5000, &[], 0),
    );
    trace.words(&[recv(&mut t, &mut m, &mut rx).unwrap().0.op.into()]);
    let chunk = vec![1u8; 4096];
    for _ in 0..16 {
        send(
            &mut trace,
            &mut t,
            &mut m,
            &mut tx,
            &guest_pkt(OP_RW, 77, 5000, &chunk, 0),
        );
    }
    trace.response(t.device().connection_state((77, 5000)));
    send(
        &mut trace,
        &mut t,
        &mut m,
        &mut tx,
        &guest_pkt(OP_RW, 77, 5000, &chunk, 0),
    );
    trace.response(t.device().connection_state((77, 5000)));
    trace.words(&[
        t.device().stats().credit_violations,
        recv(&mut t, &mut m, &mut rx).unwrap().0.op.into(),
        VsockDevice::new(2).is_err().into(),
        VsockDevice::new(u64::from(u32::MAX)).is_err().into(),
    ]);
    trace.verdict("vsock_rejects_spoofed_malformed_and_unknown_traffic");
}

#[test]
fn vsock_host_connect_and_transport_reset_event() {
    let mut trace = observe::start();
    let (mut t, mut m, mut rx, mut tx, mut ev) = vsock(&mut trace);
    let key = t.with_device(|d| d.connect(7000, 80)).unwrap();
    let (h, _) = recv(&mut t, &mut m, &mut rx).unwrap();
    trace.words(&[h.op.into(), h.dst_port.into(), h.src_port.into()]);
    trace.response(t.device().connection_state(key));
    send(
        &mut trace,
        &mut t,
        &mut m,
        &mut tx,
        &guest_pkt(OP_RESPONSE, 80, 7000, &[], 0),
    );
    trace.response(t.device().connection_state(key));
    // Snapshot restore: every connection is dropped and the guest is told.
    let id = ev.post(&mut m, &[(0x7_0000, 4, true)]);
    t.with_device(|d| d.transport_reset());
    trace.words(&[t.device().connections().len() as u64]);
    t.poll(&mut m, 2).unwrap();
    trace.completed(id, ev.used(&m));
    trace.words(&[m.read_u32(0x7_0000).unwrap().into()]);
    trace.verdict("vsock_host_connect_and_transport_reset_event");
}
