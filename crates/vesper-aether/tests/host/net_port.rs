//! The Vesper virtio-net device's transmit validation, control queue and
//! configuration space against the rules of virtio-v1.2 §5.1 (the Rust
//! device it replaced is compared in src/port_reference_tests/net.rs).

mod observe;
use vesper_aether::devices::mmio::VirtioDevice;
use vesper_aether::devices::net::{
    ETHERNET_HEADER_BYTES, NET_HDR_BYTES, NetDevice, VIRTIO_NET_CTRL_MQ,
    VIRTIO_NET_CTRL_MQ_VQ_PAIRS_SET, VIRTIO_NET_F_MQ,
};

#[test]
fn config_space_matches_rust() {
    let mut dev = NetDevice::new([0x52, 0x54, 0x00, 0x12, 0x34, 0x56], 1500)
        .unwrap()
        .with_queue_pairs(4)
        .unwrap();
    let mut cfg = [0u8; 12];
    dev.read_config(0, &mut cfg);
    let mut t = observe::start();
    t.bytes(&cfg);
    dev.set_link(false);
    let mut sub = [0u8; 6];
    dev.read_config(6, &mut sub);
    t.bytes(&sub);
    t.verdict("config_space_matches_rust");
}

#[test]
fn tx_and_ctrl_match_rust() {
    let mtu = 1500u16;
    let max_frame = ETHERNET_HEADER_BYTES + usize::from(mtu);

    let short = vec![0u8; NET_HDR_BYTES + ETHERNET_HEADER_BYTES - 1];
    let mut bad_flags = vec![0u8; NET_HDR_BYTES + ETHERNET_HEADER_BYTES];
    bad_flags[0] = 1;
    let mut bad_gso = vec![0u8; NET_HDR_BYTES + ETHERNET_HEADER_BYTES];
    bad_gso[1] = 1;
    let valid_min = vec![0u8; NET_HDR_BYTES + ETHERNET_HEADER_BYTES];
    let valid_max = vec![0u8; NET_HDR_BYTES + max_frame];
    let oversized = vec![0u8; NET_HDR_BYTES + max_frame + 1];

    let mut t = observe::start();
    for link_up in [true, false] {
        for frame in [
            &short, &bad_flags, &bad_gso, &valid_min, &valid_max, &oversized,
        ] {
            let mut dev = NetDevice::new([0x02, 0, 0, 0, 0, 1], mtu).unwrap();
            dev.set_link(link_up);
            dev.transmit_for_port_test(frame);
            t.words(&[
                dev.stats().tx_frames,
                dev.stats().tx_dropped,
                dev.take_tx().is_some().into(),
            ]);
        }
    }

    let ctrl_cmds: &[&[u8]] = &[
        &[VIRTIO_NET_CTRL_MQ, VIRTIO_NET_CTRL_MQ_VQ_PAIRS_SET, 0, 0],
        &[VIRTIO_NET_CTRL_MQ, VIRTIO_NET_CTRL_MQ_VQ_PAIRS_SET, 1, 0],
        &[VIRTIO_NET_CTRL_MQ, VIRTIO_NET_CTRL_MQ_VQ_PAIRS_SET, 4, 0],
        &[VIRTIO_NET_CTRL_MQ, VIRTIO_NET_CTRL_MQ_VQ_PAIRS_SET, 5, 0],
        &[VIRTIO_NET_CTRL_MQ, 1, 2, 0],
        &[9, VIRTIO_NET_CTRL_MQ_VQ_PAIRS_SET, 2, 0],
        &[VIRTIO_NET_CTRL_MQ, VIRTIO_NET_CTRL_MQ_VQ_PAIRS_SET, 2],
    ];
    for features in [0u64, VIRTIO_NET_F_MQ] {
        for &cmd in ctrl_cmds {
            let mut dev = NetDevice::new([0x02, 0, 0, 0, 0, 2], mtu)
                .unwrap()
                .with_queue_pairs(4)
                .unwrap();
            dev.activate(features);
            let ack = dev.control_for_port_test(cmd);
            t.words(&[
                ack.into(),
                dev.active_pairs().into(),
                dev.stats().ctrl_ok,
                dev.stats().ctrl_err,
            ]);
        }
    }
    t.verdict("tx_and_ctrl_match_rust");
}
