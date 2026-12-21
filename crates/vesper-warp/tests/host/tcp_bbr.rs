//! vesper-warp-tcp's TCP with vesper-warp-bbr's BBRv3 behind the
//! integration adapter.

#[path = "sample.rs"]
pub mod sample;

use vesper_warp::cc::TcpBbr;
use vesper_warp_tcp::cc::{
    AckedPacket, CongestionController, CongestionEvent, LostPacket, SentPacket,
};
use vesper_warp_tcp::conn::Config;
use vesper_warp_tcp::harness::{Harness, LinkConfig};
use vesper_warp_tcp::rtt::RtoConfig;
use vesper_warp_tcp::{Connection, State};

const MS: u64 = 1_000_000;
const SEC: u64 = 1_000_000_000;

fn cfg(port: u16) -> Config {
    Config {
        local_port: port,
        mss: 1000,
        recv_buffer: 64 * 1024,
        rto: RtoConfig {
            initial_ns: 200 * MS,
            min_ns: 50 * MS,
            max_ns: 4 * SEC,
            granularity_ns: MS,
        },
        time_wait_ns: 100 * MS,
        delayed_ack_ns: 10 * MS,
        max_in_flight_segments: 256,
        ..Config::default()
    }
}

fn conn(port: u16) -> Connection<TcpBbr> {
    let cc = TcpBbr::new(TcpBbr::tcp_config(1000), 0, 512).unwrap();
    Connection::with_controller(cfg(port), cc).unwrap()
}

fn pattern(n: usize) -> Vec<u8> {
    let mut x = 0x9e37_79b9_u64;
    (0..n)
        .map(|_| {
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            x as u8
        })
        .collect()
}

fn transfer(link: LinkConfig, len: usize) -> Harness<TcpBbr> {
    let mut h = Harness::new(conn(40000), conn(80), link).unwrap();
    sample::sample(
        "established",
        &(h.run_until(30 * SEC, |h| h.both(State::Established))
            .unwrap()),
    );
    let data = pattern(len);
    h.a.write(&data).unwrap();
    h.a.conn.close().unwrap();
    let done = h.run_until(600 * SEC, |h| h.b.peer_finished).unwrap();
    sample::sample("drained", &(done));
    sample::sample("bytes", &(h.b.received == data));
    sample::sample("errors", &(h.a.errors.is_empty() && h.b.errors.is_empty()));
    // Let the final acknowledgements reach the sender.
    let until = h.now + 10 * SEC;
    sample::sample(
        "acknowledged",
        &(h.run_until(until, |h| h.a.conn.bytes_in_flight() == 0)
            .unwrap()),
    );
    h
}

#[test]
fn bulk_transfer_over_tcp_with_bbrv3() {
    sample::collect("tcp_bbr/bulk_transfer_over_tcp_with_bbrv3", || {
        let h = transfer(LinkConfig::default(), 400_000);
        let cc = h.a.conn.controller();
        sample::sample("controller", &(cc.stats().bbr_errors));
        sample::sample("unknown", &(cc.stats().unknown));
        let bbr = cc.controller();
        sample::sample("delivered", &(bbr.delivered_bytes() >= 400_000));
        sample::sample("rounds", &(bbr.round_count() > 3));
        // The link serializes at 12.5 MB/s; BBR's estimate is in that range.
        sample::sample("floor", &(bbr.max_bw() > 1_000_000));
        sample::sample("ceiling", &(bbr.max_bw() < 40_000_000));
        sample::sample("RTT", &(bbr.min_rtt_ns().unwrap() >= 10 * MS));
        sample::sample("timeouts", &(h.a.conn.stats().rtos));
    })
}

#[test]
fn lossy_reordering_transfers_over_tcp_with_bbrv3() {
    sample::collect(
        "tcp_bbr/lossy_reordering_transfers_over_tcp_with_bbrv3",
        || {
            let mut lost = 0;
            for seed in 1..=4 {
                let link = LinkConfig {
                    delay_ns: 10 * MS,
                    jitter_ns: 8 * MS,
                    loss_ppm: 50_000,
                    dup_ppm: 10_000,
                    seed,
                    ..LinkConfig::default()
                };
                let h = transfer(link, 150_000);
                let cc = h.a.conn.controller();
                sample::sample("controller", &(cc.stats().bbr_errors));
                sample::sample("in flight", &(cc.controller().bytes_in_flight()));
                lost += cc.controller().lost_bytes();
            }
            sample::sample("lost", &(lost > 0));
        },
    )
}

#[test]
fn partial_acks_and_late_acks_of_lost_segments_balance_the_flight() {
    sample::collect(
        "tcp_bbr/partial_acks_and_late_acks_of_lost_segments_balance_the_flight",
        || {
            let mut cc = TcpBbr::new(TcpBbr::tcp_config(1000), 0, 8).unwrap();
            cc.schedule_edt_ns(1000, 0);
            cc.on_sent(SentPacket {
                pn: 0,
                sent_ns: 0,
                bytes: 1000,
                ack_eliciting: true,
                in_flight: true,
            });
            cc.on_sent(SentPacket {
                pn: 1,
                sent_ns: 0,
                bytes: 1000,
                ack_eliciting: true,
                in_flight: true,
            });
            sample::sample("initial", &(cc.controller().bytes_in_flight()));
            let acked = |pn, bytes| CongestionEvent::Acked {
                packet: AckedPacket {
                    pn,
                    sent_ns: 0,
                    bytes,
                },
                bytes_in_flight: 0,
            };
            // pn 0 acknowledged in two parts.
            cc.on_event(acked(0, 400), 10 * MS);
            sample::sample("partial", &(cc.controller().bytes_in_flight()));
            cc.on_event(acked(0, 600), 11 * MS);
            sample::sample("loss", &(cc.controller().bytes_in_flight()));
            // pn 1 lost, then acknowledged anyway: the flight is released once.
            cc.on_event(
                CongestionEvent::Lost {
                    packet: LostPacket {
                        pn: 1,
                        sent_ns: 0,
                        bytes: 1000,
                    },
                    bytes_in_flight: 0,
                },
                12 * MS,
            );
            sample::sample("final", &(cc.controller().bytes_in_flight()));
            cc.on_event(acked(1, 1000), 13 * MS);
            sample::sample("late", &(cc.controller().bytes_in_flight()));
            sample::sample("delivered", &(cc.controller().delivered_bytes()));
            // A second loss report or an unknown transmission changes nothing.
            cc.on_event(acked(9, 1000), 14 * MS);
            sample::sample("unknown", &(cc.stats().unknown));
            sample::sample("controller", &(cc.stats().bbr_errors));
        },
    )
}
