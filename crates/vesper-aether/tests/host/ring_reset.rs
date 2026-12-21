//! `VIRTIO_F_RING_RESET` (virtio-v1.2 §2.6.1, §4.2.2): a driver resets one
//! queue through `QueueReset`, the other queues keep running, and the reset
//! queue comes back with another size and ring address, as Linux does when
//! `ethtool -G` resizes a virtio-net ring.
#[path = "../common/mod.rs"]
mod common;
mod completion;
mod observe;

use common::*;
use vesper_aether::devices::mmio::*;
use vesper_aether::devices::net::*;
use vesper_aether::guest_mem::GuestMemory;

const RX: u32 = 0;
const TX: u32 = 1;
/// Room for one full frame and its header in a receive buffer.
const RX_BUFFER_BYTES: u32 = 1526;
const NET_FEATURES: u64 =
    VIRTIO_F_VERSION_1 | VIRTIO_F_RING_PACKED | VIRTIO_NET_F_MAC | VIRTIO_NET_F_MTU;

fn net(
    trace: &mut observe::Trace,
    features: u64,
) -> (
    MmioTransport<NetDevice>,
    GuestMemory,
    DriverQueue,
    DriverQueue,
) {
    let mut m = ram();
    let mut t = MmioTransport::new(NetDevice::new([2, 0, 0, 0, 0, 1], 1500).unwrap(), 3);
    let rx = DriverQueue::new(RX, 0x1000, 16);
    let tx = DriverQueue::new(TX, 0x2000, 16);
    trace.words(&[init(&mut t, &mut m, features, &[&rx, &tx]).into()]);
    (t, m, rx, tx)
}

fn frame(n: usize, tag: u8) -> Vec<u8> {
    let mut f = vec![tag; n];
    // EtherType IPv4.
    f[12] = 0x08;
    f[13] = 0x00;
    f
}

fn transmit(
    trace: &mut observe::Trace,
    t: &mut MmioTransport<NetDevice>,
    m: &mut GuestMemory,
    tx: &mut DriverQueue,
    tag: u8,
) {
    let f = frame(60, tag);
    m.write(0x1_0000, &[0u8; NET_HDR_BYTES]).unwrap();
    m.write(0x1_1000, &f).unwrap();
    let id = tx.post(
        m,
        &[
            (0x1_0000, NET_HDR_BYTES as u32, false),
            (0x1_1000, 60, false),
        ],
    );
    w32(t, m, reg::QUEUE_NOTIFY, TX);
    trace.completed(id, tx.used(m));
    trace.bytes(&t.with_device(|d| d.take_tx()).unwrap_or_default());
}

fn reset(
    t: &mut MmioTransport<NetDevice>,
    m: &mut GuestMemory,
    index: u32,
    value: u32,
) -> Result<(), MmioError> {
    w32(t, m, reg::QUEUE_SEL, index);
    t.write(m, reg::QUEUE_RESET, &value.to_le_bytes())
}

/// Programs `q`'s registers and sets QueueReady, as `init` does per queue.
fn enable(t: &mut MmioTransport<NetDevice>, m: &mut GuestMemory, q: &DriverQueue) {
    q.clear(m);
    w32(t, m, reg::QUEUE_SEL, q.index);
    w32(t, m, reg::QUEUE_NUM, u32::from(q.size));
    w32(t, m, reg::QUEUE_DESC_LOW, q.desc as u32);
    w32(t, m, reg::QUEUE_DESC_HIGH, (q.desc >> 32) as u32);
    w32(t, m, reg::QUEUE_DRIVER_LOW, q.driver as u32);
    w32(t, m, reg::QUEUE_DRIVER_HIGH, (q.driver >> 32) as u32);
    w32(t, m, reg::QUEUE_DEVICE_LOW, q.device as u32);
    w32(t, m, reg::QUEUE_DEVICE_HIGH, (q.device >> 32) as u32);
    w32(t, m, reg::QUEUE_READY, 1);
}

#[test]
fn ring_reset_is_offered_and_needs_negotiation() {
    let mut trace = observe::start();
    let (mut t, mut m, _rx, _tx) = net(&mut trace, NET_FEATURES);
    trace.words(&[t.offered_features(), t.negotiated_features()]);
    let mut b = [0u8; 4];
    trace.response(t.read(reg::QUEUE_RESET, &mut b));
    trace.response(reset(&mut t, &mut m, RX, QUEUE_RESET_REQUEST));
    trace.words(&[r32(&mut t, reg::QUEUE_READY).into()]);
    // An embedder that narrows the ring features can leave it out.
    let narrowed = MmioTransport::with_ring_features(
        NetDevice::new([2, 0, 0, 0, 0, 1], 1500).unwrap(),
        3,
        RING_FEATURES & !VIRTIO_F_RING_RESET,
    );
    trace.words(&[narrowed.offered_features()]);
    trace.verdict("ring_reset_is_offered_and_needs_negotiation");
}

#[test]
fn queue_reset_rejects_bad_values_and_queues() {
    let mut trace = observe::start();
    let (mut t, mut m, _rx, _tx) = net(&mut trace, NET_FEATURES | VIRTIO_F_RING_RESET);
    trace.response(reset(&mut t, &mut m, RX, 2));
    trace.response(reset(&mut t, &mut m, RX, 0));
    trace.words(&[r32(&mut t, reg::QUEUE_READY).into()]);
    let missing = 7;
    trace.response(reset(&mut t, &mut m, missing, QUEUE_RESET_REQUEST));
    let mut b = [0u8; 4];
    trace.response(t.read(reg::QUEUE_RESET, &mut b));
    // A full device reset forgets the negotiated feature.
    w32(&mut t, &mut m, reg::STATUS, 0);
    trace.response(reset(&mut t, &mut m, RX, QUEUE_RESET_REQUEST));
    trace.verdict("queue_reset_rejects_bad_values_and_queues");
}

#[test]
fn a_reset_receive_queue_comes_back_resized_while_transmit_keeps_running() {
    let mut trace = observe::start();
    let (mut t, mut m, mut rx, mut tx) = net(&mut trace, NET_FEATURES | VIRTIO_F_RING_RESET);
    transmit(&mut trace, &mut t, &mut m, &mut tx, 0x11);
    // Receive buffers with no frame to deliver: the device holds the chains.
    for i in 0..3 {
        rx.post(&mut m, &[(0x2_0000 + i * 0x1000, RX_BUFFER_BYTES, true)]);
    }
    w32(&mut t, &mut m, reg::QUEUE_NOTIFY, RX);
    trace.words(&[
        rx.used(&m).is_some().into(),
        t.queue_stats(RX).unwrap().chains,
    ]);

    reset(&mut t, &mut m, RX, QUEUE_RESET_REQUEST).unwrap();
    // The reset completed within the write: QueueReset and QueueReady read 0.
    trace.words(&[
        r32(&mut t, reg::QUEUE_RESET).into(),
        r32(&mut t, reg::QUEUE_READY).into(),
        r32(&mut t, reg::QUEUE_NUM_MAX).into(),
        t.queue_stats(RX).is_some().into(),
    ]);
    trace.response(t.write(&mut m, reg::QUEUE_NOTIFY, &RX.to_le_bytes()));
    // The device itself carries on: transmit still works, and the status is
    // unchanged.
    trace.words(&[t.status().into()]);
    transmit(&mut trace, &mut t, &mut m, &mut tx, 0x22);

    // Re-enable with twice the entries at another address. The held chains
    // were abandoned: the frame lands in the first buffer of the new ring.
    let mut rx = DriverQueue::new(RX, 0x4000, 32);
    enable(&mut t, &mut m, &rx);
    trace.words(&[r32(&mut t, reg::QUEUE_READY).into()]);
    let id = rx.post(&mut m, &[(0x5_0000, RX_BUFFER_BYTES, true)]);
    w32(&mut t, &mut m, reg::QUEUE_NOTIFY, RX);
    let g = frame(100, 0x33);
    trace.words(&[t.with_device(|d| d.inject_rx(&g)).into()]);
    t.poll(&mut m, RX).unwrap();
    trace.completed(id, rx.used(&m));
    let mut got = vec![0u8; NET_HDR_BYTES + g.len()];
    m.read(0x5_0000, &mut got).unwrap();
    trace.bytes(&got[NET_HDR_BYTES..]);
    trace.words(&[t.queue_stats(RX).unwrap().chains]);
    transmit(&mut trace, &mut t, &mut m, &mut tx, 0x44);
    trace.verdict("a_reset_receive_queue_comes_back_resized_while_transmit_keeps_running");
}

#[test]
fn reset_queue_registers_return_to_their_reset_values() {
    let mut trace = observe::start();
    let (mut t, mut m, _rx, _tx) = net(&mut trace, NET_FEATURES | VIRTIO_F_RING_RESET);
    reset(&mut t, &mut m, TX, QUEUE_RESET_REQUEST).unwrap();
    // QueueNum is back to 0, so QueueReady=1 without a new size is refused.
    trace.response(t.write(&mut m, reg::QUEUE_READY, &1u32.to_le_bytes()));
    // A second reset of an already reset queue is harmless.
    reset(&mut t, &mut m, TX, QUEUE_RESET_REQUEST).unwrap();
    trace.words(&[r32(&mut t, reg::QUEUE_READY).into()]);
    let mut tx = DriverQueue::new(TX, 0x6000, 8);
    enable(&mut t, &mut m, &tx);
    transmit(&mut trace, &mut t, &mut m, &mut tx, 0x55);
    trace.verdict("reset_queue_registers_return_to_their_reset_values");
}
