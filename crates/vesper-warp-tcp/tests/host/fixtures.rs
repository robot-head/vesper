//! Checksums and parsing against hand-constructed pcap fixtures
//! (`aspect crate warp-tcp gen-fixtures` computes checksums with an independent
//! RFC 1071 implementation).

pub mod observations;

use vesper_warp_tcp::wire::{self, HeaderFields};
use vesper_warp_tcp::{Flags, IpPair, Segment};

struct Packet {
    ips: IpPair,
    tcp: Vec<u8>,
}

fn load() -> Vec<Packet> {
    let bytes = include_bytes!("../../fixtures/tcp_fixtures.pcap");
    crate::observations::pair(
        "load.pcap signature",
        &&bytes[..4],
        &&0xa1b2c3d4u32.to_le_bytes(),
    );
    crate::observations::sample(
        "load.pcap link type",
        &u32::from_le_bytes(bytes[20..24].try_into().unwrap()),
    );
    let mut i = 24;
    let mut out = Vec::new();
    while i < bytes.len() {
        let incl = u32::from_le_bytes(bytes[i + 8..i + 12].try_into().unwrap()) as usize;
        let ip = &bytes[i + 16..i + 16 + incl];
        i += 16 + incl;
        match ip[0] >> 4 {
            4 => {
                let ihl = usize::from(ip[0] & 15) * 4;
                crate::observations::sample(
                    "load.IPv4 header checksum",
                    &wire::fold(wire::sum_bytes(0, &ip[..ihl])),
                );
                crate::observations::sample("load.IPv4 protocol", &ip[9]);
                out.push(Packet {
                    ips: IpPair::V4 {
                        src: ip[12..16].try_into().unwrap(),
                        dst: ip[16..20].try_into().unwrap(),
                    },
                    tcp: ip[ihl..].to_vec(),
                });
            }
            6 => {
                crate::observations::sample("load.IPv6 next header", &ip[6]);
                out.push(Packet {
                    ips: IpPair::V6 {
                        src: ip[8..24].try_into().unwrap(),
                        dst: ip[24..40].try_into().unwrap(),
                    },
                    tcp: ip[40..].to_vec(),
                });
            }
            v => panic!("ip version {v}"),
        }
    }
    out
}

#[test]
fn fixture_checksums_verify_and_recompute() {
    crate::observations::collect("fixtures/fixture_checksums_verify_and_recompute", || {
        let pkts = load();
        crate::observations::sample("packet count", &pkts.len());
        for (k, p) in pkts.iter().enumerate() {
            wire::verify_checksum(p.ips, &p.tcp).unwrap_or_else(|e| panic!("packet {k}: {e}"));
            let stored = u16::from_be_bytes([p.tcp[16], p.tcp[17]]);
            crate::observations::pair(
                "checksum",
                &wire::compute_checksum(p.ips, &p.tcp).unwrap(),
                &stored,
            );
            // Any single-bit flip is detected.
            let mut bad = p.tcp.clone();
            let last = bad.len() - 1;
            bad[last] ^= 0x10;
            crate::observations::sample(
                "corrupt segment rejected",
                &wire::verify_checksum(p.ips, &bad).is_err(),
            );
            // The wrong pseudo-header is detected.
            crate::observations::sample(
                "reverse address checksum valid",
                &wire::verify_checksum(p.ips.reversed(), &p.tcp).is_ok(),
            );
            let other = match p.ips {
                IpPair::V4 { src, .. } => IpPair::V4 {
                    src,
                    dst: [1, 1, 1, 1],
                },
                IpPair::V6 { src, .. } => IpPair::V6 { src, dst: [1; 16] },
            };
            crate::observations::sample(
                "changed destination rejected",
                &wire::verify_checksum(other, &p.tcp).is_err(),
            );
        }
    })
}

#[test]
fn fixture_known_checksum_values() {
    crate::observations::collect("fixtures/fixture_known_checksum_values", || {
        let pkts = load();
        // Values printed by the Aspect task (independent implementation).
        let sums: Vec<u16> = pkts
            .iter()
            .map(|p| u16::from_be_bytes([p.tcp[16], p.tcp[17]]))
            .collect();
        crate::observations::sample("first checksum", &sums[0]);
        crate::observations::sample("second checksum", &sums[1]);
    })
}

#[test]
fn fixture_fields_and_options_decode() {
    crate::observations::collect("fixtures/fixture_fields_and_options_decode", || {
        let pkts = load();
        let syn = Segment::parse(&pkts[0].tcp).unwrap();
        crate::observations::pair(
            "SYN endpoint and flags",
            &(syn.src_port, syn.dst_port, syn.seq.0, syn.flags),
            &(40000, 80, 0x0102_0304, Flags::SYN),
        );
        crate::observations::sample("syn.window", &syn.window);
        crate::observations::sample("syn.options.mss", &syn.options.mss);
        crate::observations::sample("syn.options.window scale", &syn.options.window_scale);
        crate::observations::sample("syn.options.sack permitted", &syn.options.sack_permitted);
        crate::observations::sample(
            "SYN timestamps",
            &syn.options.timestamps.map(|t| (t.val, t.ecr)),
        );
        let data = Segment::parse(&pkts[2].tcp).unwrap();
        crate::observations::pair("HTTP request", &data.payload, &b"GET / HTTP/1.1\r\n\r\n!");
        crate::observations::sample("data.payload.len 2", &(data.payload.len() % 2));
        crate::observations::sample("data flags", &data.flags.contains(Flags::PSH | Flags::ACK));
        let fin = Segment::parse(&pkts[3].tcp).unwrap();
        crate::observations::sample("fin.seq len", &fin.seq_len());
        let urg = Segment::parse(&pkts[4].tcp).unwrap();
        crate::observations::sample("urg.urgent", &urg.urgent);
        let rst = Segment::parse(&pkts[5].tcp).unwrap();
        crate::observations::pair("reset", &(rst.flags, rst.seq.0), &(Flags::RST, 0xffff_fffe));
        let sack = Segment::parse(&pkts[6].tcp).unwrap();
        let b = sack.options.sack();
        crate::observations::sample("SACK count", &b.len());
        crate::observations::sample(
            "SACK endpoints",
            &(b[0].left.0, b[0].right.0, b[1].left.0, b[1].right.0),
        );
        let v6 = Segment::parse(&pkts[7].tcp).unwrap();
        crate::observations::sample("v6.payload.len", &v6.payload.len());
    })
}

#[test]
fn fixtures_reserialize_byte_for_byte() {
    crate::observations::collect("fixtures/fixtures_reserialize_byte_for_byte", || {
        // Packets whose options use this crate's canonical layout.
        let pkts = load();
        for k in [2usize, 3, 5, 6, 7] {
            let p = &pkts[k];
            let s = Segment::parse(&p.tcp).unwrap();
            let mut out = vec![0u8; p.tcp.len()];
            let h = HeaderFields {
                src_port: s.src_port,
                dst_port: s.dst_port,
                seq: s.seq,
                ack: s.ack,
                flags: s.flags,
                window: s.window,
                urgent: s.urgent,
            };
            let hl = wire::write_header(&mut out, &h, &s.options).unwrap();
            crate::observations::pair("hl", &hl, &s.header_len);
            out[hl..].copy_from_slice(s.payload);
            wire::fill_checksum(p.ips, &mut out).unwrap();
            crate::observations::bytes("canonical packet", &out, &p.tcp);
        }
    })
}
