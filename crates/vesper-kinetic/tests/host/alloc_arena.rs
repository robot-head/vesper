//! Observe both broadphases and the first reserved LBVH query without
//! overlapping allocation-counting windows or starting a second test thread.
#[path = "../common/mod.rs"]
mod common;
mod counting;
#[path = "../../../../tests/integration/host/trace.rs"]
mod trace;
use trace::Trace;
use vesper_alloc::Region;
use vesper_kinetic::lbvh::{Aabb, Lbvh};
use vesper_kinetic::{BroadphaseMode, ContactMaterial, SolverMode, hash_world};

const BINARY: &str = "VESPER_KINETIC_TEST";
const SUITE: &str = "kinetic";
const STEPS: usize = 120;
const PAIRS: usize = 100;

#[test]
fn region_arena_steps_do_not_allocate_in_steady_state() {
    let mut t = Trace::default();
    for broadphase in [BroadphaseMode::Lbvh, BroadphaseMode::SweepAndPrune] {
        observe(&mut t, broadphase);
    }
    let apart = [
        Aabb {
            min: [0.0; 3],
            max: [1.0; 3],
        },
        Aabb {
            min: [5.0; 3],
            max: [6.0; 3],
        },
    ];
    let mut tree = Lbvh::with_capacity(apart.len());
    tree.reserve_pairs(PAIRS);
    let mut out = Vec::with_capacity(PAIRS);
    let calls = counting::measure(|| {
        tree.build(&apart).unwrap();
        tree.overlapping_pairs(&mut out, PAIRS).unwrap();
    });
    t.words(&[calls, out.len() as u64]);
    t.verdict("region_arena_steps_do_not_allocate_in_steady_state");
}

fn observe(t: &mut Trace, broadphase: BroadphaseMode) {
    let mut world = common::scene();
    world.set_solver_mode(SolverMode::Batched16);
    world.set_broadphase(broadphase);
    world
        .set_contact_material(ContactMaterial {
            static_friction: 0.6,
            dynamic_friction: 0.4,
            restitution: 0.5,
        })
        .unwrap();
    let mut arena = Region::new(world.step_arena_config()).unwrap();
    for _ in 0..counting::WARMUP {
        world.step_in(&mut arena).unwrap();
    }
    let warmed = arena.stats();
    let calibration = counting::control();
    let calls = counting::measure(|| {
        let mut checksum = 0u8;
        for _ in 0..STEPS {
            let header = world.step_in(&mut arena).unwrap();
            checksum ^= header.world_state_blake3[0];
        }
        checksum ^= hash_world(world.tick(), world.bodies()).sha256[0];
        std::hint::black_box(checksum);
    });
    let after = arena.stats();
    t.bytes(format!("{broadphase:?}").as_bytes());
    t.words(&[
        calibration,
        calls,
        world.tick(),
        after.used_bytes as u64,
        after.tracked_allocations as u64,
        warmed.reserved_bytes as u64,
        after.reserved_bytes as u64,
        after.chunks as u64,
    ]);
}
