//! Deterministic link inputs and sampled BBR state. The Vesper consumer
//! compares these model observations, including the raw launch timeline.
mod client;
#[path = "../sim/mod.rs"]
mod sim;

use client::Trace;
use sim::{Burst, LinkConfig, MS, SEC, Sim};
use vesper_warp_bbr::BbrState;

fn run(trace: &mut Trace, link: LinkConfig, secs: u64) -> Sim {
    let mut s = Sim::new(link);
    s.run_until(secs * SEC);
    trace.words(&[
        link.packet_bytes.into(),
        s.stats.max_send_overshoot as u64,
        s.stats.launches.len() as u64,
    ]);
    for &launch in &s.stats.launches {
        trace.words(&[launch]);
    }
    s
}

fn queue(trace: &mut Trace, s: &Sim) {
    trace.words(&[s.link.buffer_bytes, s.stats.queue_at_enqueue.len() as u64]);
    for &(time, bytes) in &s.stats.queue_at_enqueue {
        trace.words(&[time, bytes]);
    }
}

#[test]
fn startup_exits_on_full_pipe_then_drains_into_probe_bw() {
    let link = LinkConfig::new(1_250_000, 40 * MS, 4000);
    let mut trace = Trace::default();
    let s = run(&mut trace, link, 3);
    trace.bytes(format!("{:?}", s.stats.transitions[0].1).as_bytes());
    let drain = s.first_time_in(BbrState::Drain).expect("left Startup");
    let probe = s
        .stats
        .transitions
        .iter()
        .find(|(_, st)| st.is_probe_bw())
        .expect("entered ProbeBW")
        .0;
    trace.words(&[
        drain,
        probe,
        u64::from(s.bbr.full_bw_reached()),
        s.bbr.max_bw(),
        link.rate_bytes_per_sec,
        u64::from(s.bbr.inflight_hi().is_some()),
    ]);
    queue(&mut trace, &s);
    trace.verdict("startup");
}

#[test]
fn probe_rtt_follows_min_rtt_window_and_lasts_at_least_200ms() {
    let link = LinkConfig::new(1_250_000, 40 * MS, 2000);
    let mut trace = Trace::default();
    let s = run(&mut trace, link, 32);
    let entries = s.times_in(BbrState::ProbeRtt);
    trace.words(&[entries.len() as u64]);
    for enter in entries {
        let exit = s
            .stats
            .transitions
            .iter()
            .find(|(t, st)| *t > enter && *st != BbrState::ProbeRtt)
            .expect("left ProbeRTT")
            .0;
        let state = s
            .stats
            .transitions
            .iter()
            .find(|(t, _)| *t == exit)
            .unwrap()
            .1;
        trace.words(&[enter, exit]);
        trace.bytes(format!("{state:?}").as_bytes());
    }
    let windows: Vec<_> = s
        .stats
        .samples
        .iter()
        .filter(|x| x.state == BbrState::ProbeRtt)
        .collect();
    trace.words(&[link.bdp_bytes(), windows.len() as u64]);
    for sample in windows {
        trace.words(&[sample.cwnd.into()]);
    }
    trace.verdict("probe");
}

fn observe_path(trace: &mut Trace, rate: u64, rtt: u64, secs: u64) {
    let link = LinkConfig::new(rate, rtt, 4000);
    let s = run(trace, link, secs);
    let from = 3 * SEC;
    let to = secs * SEC;
    let goodput = s.goodput_bytes_per_sec(from, to);
    let (mean, max) = s.queue_stats(from, to);
    trace.words(&[
        rate,
        goodput,
        link.bdp_bytes(),
        mean,
        max,
        s.stats.dropped_packets,
    ]);
}

#[test]
fn steady_state_converges_near_bottleneck_with_bounded_queue() {
    let mut trace = Trace::default();
    observe_path(&mut trace, 1_250_000, 40 * MS, 25);
    observe_path(&mut trace, 12_500_000, 10 * MS, 12);
    observe_path(&mut trace, 250_000, 100 * MS, 25);
    trace.verdict("converges");
}

#[test]
fn inflight_hi_reacts_to_loss_above_threshold() {
    let link = LinkConfig::new(1_250_000, 40 * MS, 300);
    let mut trace = Trace::default();
    let s = run(&mut trace, link, 20);
    trace.words(&[
        s.stats.dropped_packets,
        s.bbr.inflight_hi().expect("inflight_hi set by loss"),
        link.bdp_bytes(),
        link.buffer_bytes,
        s.goodput_bytes_per_sec(3 * SEC, 20 * SEC),
    ]);
    queue(&mut trace, &s);
    let mut lossy = LinkConfig::new(1_250_000, 40 * MS, 4000);
    lossy.random_loss_ppm = 50_000;
    let noisy = run(&mut trace, lossy, 10);
    trace.words(&[u64::from(noisy.bbr.inflight_hi().is_some())]);
    trace.verdict("loss");
}

#[test]
fn ecn_ce_marks_are_a_congestion_signal() {
    let mut link = LinkConfig::new(1_250_000, 40 * MS, 8000);
    link.ecn_threshold_bytes = Some(link.bdp_bytes() / 4);
    let mut trace = Trace::default();
    let s = run(&mut trace, link, 20);
    let (_, max) = s.queue_stats(5 * SEC, 20 * SEC);
    trace.words(&[
        s.stats.dropped_packets,
        s.stats.ce_marks,
        u64::from(s.bbr.inflight_hi().is_some()),
        max,
        link.bdp_bytes(),
        s.goodput_bytes_per_sec(3 * SEC, 20 * SEC),
    ]);
    trace.verdict("ecn");
}

#[test]
fn burst_loss_is_survived_deterministically() {
    let mut link = LinkConfig::new(1_250_000, 40 * MS, 2000);
    link.burst = Some(Burst {
        enter_ppm: 500,
        exit_ppm: 200_000,
        loss_ppm: 500_000,
    });
    link.seed = 42;
    let mut trace = Trace::default();
    let a = run(&mut trace, link, 15);
    let b = run(&mut trace, link, 15);
    trace.bytes(format!("{:?}", a.stats.transitions).as_bytes());
    trace.bytes(format!("{:?}", b.stats.transitions).as_bytes());
    trace.words(&[
        a.stats.dropped_packets,
        a.goodput_bytes_per_sec(3 * SEC, 15 * SEC),
    ]);
    trace.verdict("burst");
}

#[test]
fn app_limited_idle_keeps_bandwidth_estimate() {
    let link = LinkConfig::new(1_250_000, 40 * MS, 2000);
    let mut s = Sim::new(link);
    s.idle_windows.push((4 * SEC, 5 * SEC));
    s.run_until(4 * SEC);
    let before = s.bbr.max_bw();
    s.run_until(5 * SEC);
    let mut trace = Trace::default();
    trace.words(&[s.bbr.bytes_in_flight(), before, s.bbr.max_bw()]);
    s.run_until(8 * SEC);
    trace.words(&[s.goodput_bytes_per_sec(5 * SEC + 200 * MS, 8 * SEC)]);
    trace.verdict("idle");
}
