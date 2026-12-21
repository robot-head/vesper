//! Unit tests of seq, rtt, cc and wire, written against the public API (see
//! docs/maintenance/porting-a-crate.md, "The unit-test rule").

pub mod observations;

use vesper_warp_tcp::cc::{
    AckedPacket, CongestionController, CongestionEvent, LostPacket, NewReno,
};
use vesper_warp_tcp::rtt::{RtoConfig, RttEstimator};
use vesper_warp_tcp::seq::{Seq, SeqMap};
use vesper_warp_tcp::wire::{SackBlock, TcpOptions, Timestamps, WireError, fold, sum_bytes};

// ---- seq.rs
#[test]
fn wraparound_ordering() {
    crate::observations::collect("units/wraparound_ordering", || {
        let a = Seq(u32::MAX - 5);
        let b = a.add(10);
        crate::observations::pair("b", &b, &Seq(4));
        {
            crate::observations::sample("a.lt(b)", &a.lt(b));
            crate::observations::sample("b.gt(a)", &b.gt(a));
            crate::observations::sample("a.le(a)", &a.le(a));
            crate::observations::sample("a.ge(a)", &a.ge(a));
        };
        crate::observations::sample("b.diff a", &b.diff(a));
        crate::observations::sample("a.diff b", &a.diff(b));
        crate::observations::sample("wrapped interval", &Seq(0).in_window(a, b));
        crate::observations::sample("right endpoint", &b.in_window(a, b));
    })
}

#[test]
fn lift_absolute_positions() {
    crate::observations::collect("units/lift_absolute_positions", || {
        let map = SeqMap {
            isn: Seq(u32::MAX - 1),
        };
        crate::observations::pair("map.seq 0", &map.seq(0), &Seq(u32::MAX - 1));
        crate::observations::pair("map.seq 3", &map.seq(3), &Seq(1));
        crate::observations::sample("map.abs 0 Seq 1", &map.abs(0, Seq(1)));
        let far = 5u64 << 32;
        crate::observations::pair("map.abs", &map.abs(far, map.seq(far + 7)), &Some(far + 7));
        crate::observations::pair("map.abs 2", &map.abs(far, map.seq(far - 7)), &Some(far - 7));
        crate::observations::sample("map.abs 0 Seq", &map.abs(0, Seq(u32::MAX - 3)));
    })
}

// ---- rtt.rs
#[test]
fn rfc6298_formulas_and_backoff() {
    crate::observations::collect("units/rfc6298_formulas_and_backoff", || {
        let cfg = RtoConfig {
            initial_ns: 1000,
            min_ns: 10,
            max_ns: 100_000,
            granularity_ns: 1,
        };
        let mut e = RttEstimator::new(cfg);
        crate::observations::sample("e.rto ns", &e.rto_ns());
        e.sample(800);
        crate::observations::sample("e.srtt ns e.rttvar ns", &(e.srtt_ns(), e.rttvar_ns()));
        crate::observations::pair("e.rto ns 2", &e.rto_ns(), &(800 + 1600));
        e.sample(400);
        // RTTVAR = 300 + 100 = 400, SRTT = 700 + 50 = 750.
        crate::observations::sample("e.srtt ns e.rttvar ns 2", &(e.srtt_ns(), e.rttvar_ns()));
        crate::observations::sample("e.rto ns 3", &e.rto_ns());
        e.backoff();
        crate::observations::sample("e.rto ns 4", &e.rto_ns());
        for _ in 0..40 {
            e.backoff();
        }
        crate::observations::sample("e.rto ns 5", &e.rto_ns());
        e.sample(750);
        crate::observations::sample("e.min ns", &e.min_ns());
        crate::observations::ordering("e.rto ns 6", &e.rto_ns(), &100_000);
    })
}

// ---- cc.rs
fn acked(sent_ns: u64, bytes: u32) -> CongestionEvent {
    CongestionEvent::Acked {
        packet: AckedPacket {
            pn: 0,
            sent_ns,
            bytes,
        },
        bytes_in_flight: 0,
    }
}

#[test]
fn slow_start_then_one_reduction_per_episode() {
    crate::observations::collect("units/slow_start_then_one_reduction_per_episode", || {
        let mut cc = NewReno::new(1000, 2);
        cc.on_event(acked(1, 1000), 2);
        crate::observations::sample("cc.cwnd bytes", &cc.cwnd_bytes());
        let lost = |sent_ns| CongestionEvent::Lost {
            packet: LostPacket {
                pn: 0,
                sent_ns,
                bytes: 1000,
            },
            bytes_in_flight: 3000,
        };
        cc.on_event(lost(5), 10);
        crate::observations::sample("cc.cwnd bytes 2", &cc.cwnd_bytes());
        cc.on_event(lost(6), 11); // same episode
        crate::observations::sample("cc.cwnd bytes 3", &cc.cwnd_bytes());
        cc.on_event(acked(9, 1000), 12); // sent before recovery: no growth
        crate::observations::sample("cc.cwnd bytes 4", &cc.cwnd_bytes());
        cc.on_event(acked(20, 2000), 30); // congestion avoidance
        crate::observations::sample("cc.cwnd bytes 5", &cc.cwnd_bytes());
        cc.on_event(CongestionEvent::PersistentCongestion, 40);
        crate::observations::sample("cc.cwnd bytes 6", &cc.cwnd_bytes());
        crate::observations::sample("cc.ssthresh", &cc.ssthresh());
        crate::observations::sample("cc.schedule edt ns 100 77", &cc.schedule_edt_ns(100, 77));
    })
}

// ---- wire.rs
#[test]
fn rfc1071_numeric_example() {
    crate::observations::collect("units/rfc1071_numeric_example", || {
        // RFC 1071 §3: bytes 00 01 f2 03 f4 f5 f6 f7 sum to ddf2.
        let bytes = [0x00, 0x01, 0xf2, 0x03, 0xf4, 0xf5, 0xf6, 0xf7];
        crate::observations::sample("RFC 1071 sum", &fold(sum_bytes(0, &bytes)));
        crate::observations::sample("RFC 1071 complement", &!fold(sum_bytes(0, &bytes)));
    })
}

#[test]
fn options_roundtrip() {
    crate::observations::collect("units/options_roundtrip", || {
        let mut o = TcpOptions {
            mss: Some(1460),
            window_scale: Some(7),
            sack_permitted: true,
            timestamps: Some(Timestamps { val: 1, ecr: 2 }),
            ..TcpOptions::default()
        };
        let mut buf = [0u8; 40];
        let n = o.write(&mut buf).unwrap();
        crate::observations::sample("n", &n);
        crate::observations::pair("parse buf..n", &TcpOptions::parse(&buf[..n]).unwrap(), &o);
        o = TcpOptions {
            timestamps: Some(Timestamps { val: 9, ecr: 8 }),
            ..TcpOptions::default()
        };
        o.sack_len = 3;
        for (k, block) in (0u32..).zip(o.sack_blocks.iter_mut().take(3)) {
            *block = SackBlock {
                left: Seq(k * 10),
                right: Seq(k * 10 + 5),
            };
        }
        let n = o.write(&mut buf).unwrap();
        crate::observations::sample("n 2", &n);
        crate::observations::pair("parse buf..n 2", &TcpOptions::parse(&buf[..n]).unwrap(), &o);
    })
}

#[test]
fn malformed_options_are_errors() {
    crate::observations::collect("units/malformed_options_are_errors", || {
        for bad in [
            &[2u8][..],
            &[2, 3, 0][..],
            &[2, 4, 0][..],
            &[3, 2][..],
            &[5, 9, 0, 0, 0, 0, 0, 0, 0][..],
            &[5, 2][..],
            &[8, 9, 0, 0, 0, 0, 0, 0, 0][..],
            &[99, 0][..],
            &[99, 1][..],
            &[4, 2, 4, 2][..],
        ] {
            crate::observations::sample(
                "malformed option",
                &matches!(
                    TcpOptions::parse(bad),
                    Err(WireError::MalformedOption { .. })
                ),
            );
        }
        // Unknown options are skipped; EOL ends the list.
        let o = TcpOptions::parse(&[99, 4, 1, 2, 0, 77, 77]).unwrap();
        crate::observations::pair("o", &o, &TcpOptions::default());
    })
}
