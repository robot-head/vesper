//! Regression (seed 246): the adapter's pacing schedule
//! never leads the clock by more than its configured lead, so a collapsed
//! BBR pacing rate cannot push every send out of the launch horizon.

#[path = "sample.rs"]
pub mod sample;

use vesper_warp::cc::QuicBbr;
use vesper_warp_bbr::BbrConfig;

const MS: u64 = 1_000_000;

#[test]
fn the_pacing_schedule_stays_within_its_lead() {
    sample::collect(
        "pacing_lead/the_pacing_schedule_stays_within_its_lead",
        || {
            let lead = MS;
            let mut cc = QuicBbr::new(BbrConfig::quic(1200), 0, 64)
                .expect("config")
                .with_max_lead_ns(lead);
            let now = 10 * MS;
            // Thousands of back-to-back packets at one instant run BBR's own
            // schedule far past the lead.
            let mut last = 0;
            for _ in 0..5_000 {
                last = cc.schedule_edt_ns(1200, now);
                sample::ordering("launch", &(last), &(now + lead));
                sample::ordering("schedule", &(cc.next_edt_ns(now)), &(now + lead));
            }
            sample::ordering("paced", &(last), &(now));
            sample::ordering("uncapped", &(cc.controller().next_edt_ns()), &(now + lead));
        },
    )
}
