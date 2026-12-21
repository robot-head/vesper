//! Keep counting isolated in a single-test process. The verdict process is
//! launched only after closing the allocator's observation window.
#[path = "../common/mod.rs"]
mod common;
mod counting;
#[path = "../../../../tests/integration/host/trace.rs"]
mod trace;

use vesper_kinetic::{SnapshotRing, hash_world};

const BINARY: &str = "VESPER_KINETIC_TEST";
const SUITE: &str = "kinetic";
const STEPS: u64 = 6;
const ROUNDS: u64 = 20;
const HASH_BYTES: usize = 32;

#[test]
fn steady_state_steps_snapshots_and_rewinds_do_not_allocate() {
    let mut world = common::scene();
    let mut ring = SnapshotRing::new(&world, 4).unwrap();
    for _ in 0..counting::WARMUP {
        world.step().unwrap();
    }
    let mut expected = [[0u8; HASH_BYTES]; ROUNDS as usize];
    let mut observed = expected;
    let calibration = counting::control();
    let calls = counting::measure(|| {
        let mut checksum = 0u8;
        for (round, (header_hash, actual)) in expected.iter_mut().zip(&mut observed).enumerate() {
            let ticket = ring.capture(&world).unwrap();
            for _ in 0..STEPS {
                let header = world.step().unwrap();
                *header_hash = header.world_state_blake3;
                checksum ^= header.world_state_blake3[0];
            }
            checksum ^= hash_world(world.tick(), world.bodies()).sha256[0];
            if round % 2 == 0 {
                ring.rewind_and_resimulate(ticket, &mut world, STEPS, |_, _| {})
                    .unwrap();
            } else {
                ring.confirm(ticket).unwrap();
            }
            *actual = hash_world(world.tick(), world.bodies()).blake3;
        }
        std::hint::black_box(checksum);
    });
    let mut t = trace::Trace::default();
    t.words(&[calibration, calls, world.tick()]);
    t.bytes(expected.as_flattened());
    t.bytes(observed.as_flattened());
    t.verdict("steady_state_steps_snapshots_and_rewinds_do_not_allocate");
}
