//! Cross-architecture bit determinism: the fixed scene, run for a fixed
//! number of ticks, must hash to the committed golden value. CI runs this on
//! Linux x86_64, macOS AArch64 and Windows x86_64 MSVC, so one green CI run is
//! the cross-ISA evidence. The hash covers every body's position, velocity,
//! mass, compliance, collider and layer bits (see `hash_world`).

#[path = "../common/mod.rs"]
mod common;
pub mod observations;

use vesper_alloc::Region;
use vesper_kinetic::{BroadphaseMode, ContactMaterial, SimdBackend, SolverMode, World, hash_world};

const TICKS: u64 = 600;

#[test]
fn fixed_scene_matches_committed_golden_hash() {
    observations::collect("golden/fixed_scene_matches_committed_golden_hash", || {
        let mut world = common::scene();
        let mut after_first = String::new();
        let mut max_contacts = 0;
        for tick in 1..=TICKS {
            let header = world.step().expect("step");
            max_contacts = max_contacts.max(header.manifold_count);
            // The scene must stay physically sane, not merely reproducible.
            for i in 0..world.bodies().len() {
                let b = world.bodies().get(i).unwrap();
                let speed = b.vel.iter().map(|v| v.abs()).sum::<f32>();
                observations::bytes("speed", &(speed).to_le_bytes(), &[]);
            }
            if tick == 1 {
                after_first = common::hex(&hash_world(world.tick(), world.bodies()).sha256);
            }
        }
        let hashes = hash_world(world.tick(), world.bodies());
        let sha = common::hex(&hashes.sha256);
        let b3 = common::hex(&hashes.blake3);
        eprintln!(
            "arch={} os={} tick1={after_first} final_sha256={sha} final_blake3={b3} max_contacts={max_contacts} colours={}",
            std::env::consts::ARCH,
            std::env::consts::OS,
            world.last_layer_count()
        );
        observations::ordering("contacts", &max_contacts, &50);
        observations::bytes("initial", (after_first).as_bytes(), &[]);
        observations::bytes("final_sha", (sha).as_bytes(), &[]);
        observations::bytes("final_blake", (b3).as_bytes(), &[]);
        observations::pair(
            "header",
            &(world.header().world_state_blake3),
            &hashes.blake3,
        );
    });
}

/// Run `ticks` ticks of `world`, stepping through a region arena when
/// `arena` is set; returns (tick-1 SHA-256, final SHA-256, final BLAKE3).
fn run(mut world: World, ticks: u64, arena: bool) -> (String, String, String) {
    let mut region = arena.then(|| Region::new(world.step_arena_config()).unwrap());
    let mut first = String::new();
    for tick in 1..=ticks {
        match region.as_mut() {
            Some(r) => world.step_in(r).expect("step_in"),
            None => world.step().expect("step"),
        };
        if tick == 1 {
            first = common::hex(&hash_world(world.tick(), world.bodies()).sha256);
        }
    }
    let h = hash_world(world.tick(), world.bodies());
    (first, common::hex(&h.sha256), common::hex(&h.blake3))
}

/// The 16-lane batched solver, the LBVH and sort-and-sweep broadphases and the region-arena
/// step reproduce the scalar golden bits exactly, in every combination.
#[test]
fn batched_solver_lbvh_and_arena_match_the_scalar_golden_hash() {
    observations::collect(
        "golden/batched_solver_lbvh_and_arena_match_the_scalar_golden_hash",
        || {
            for solver in [SolverMode::Scalar, SolverMode::Batched16] {
                for broadphase in [
                    BroadphaseMode::MortonCells,
                    BroadphaseMode::Lbvh,
                    BroadphaseMode::SweepAndPrune,
                ] {
                    for arena in [false, true] {
                        let mut world = common::scene();
                        world.set_solver_mode(solver);
                        world.set_broadphase(broadphase);
                        let (first, sha, b3) = run(world, TICKS, arena);
                        observations::bytes("first_snapshot", (first).as_bytes(), &[]);
                        observations::bytes("solver_sha", (sha).as_bytes(), &[]);
                        observations::bytes("solver_blake", (b3).as_bytes(), &[]);
                    }
                }
            }
        },
    );
}

/// With friction and restitution on, scalar and batched projection still
/// agree bit for bit, and the result is pinned across architectures.
#[test]
fn friction_and_restitution_scene_is_bit_identical_across_solvers() {
    observations::collect(
        "golden/friction_and_restitution_scene_is_bit_identical_across_solvers",
        || {
            let material = ContactMaterial {
                static_friction: 0.6,
                dynamic_friction: 0.4,
                restitution: 0.5,
            };
            let mut hashes = Vec::new();
            for solver in [SolverMode::Scalar, SolverMode::Batched16] {
                for broadphase in [
                    BroadphaseMode::MortonCells,
                    BroadphaseMode::Lbvh,
                    BroadphaseMode::SweepAndPrune,
                ] {
                    let mut world = common::scene();
                    world.set_contact_material(material).unwrap();
                    world.set_solver_mode(solver);
                    world.set_broadphase(broadphase);
                    hashes.push(run(world, 300, broadphase != BroadphaseMode::MortonCells).1);
                }
            }
            eprintln!(
                "arch={} friction sha256={}",
                std::env::consts::ARCH,
                hashes[0]
            );
            for hash in &hashes {
                observations::pair("hashes", hash, &hashes[0]);
            }
            observations::bytes("friction_sha", (hashes[0]).as_bytes(), &[]);
            // Friction changes the outcome (it is not silently ignored).
            observations::pair(
                "no_friction",
                &hashes[0],
                &(run(common::scene(), 300, false).1),
            );
        },
    );
}

/// Every SIMD backend this host has, serial or split across threads (every
/// colour, however small, is parallel here), reproduces the golden bits,
/// with friction and restitution off and on.
#[test]
fn simd_backends_and_threads_match_the_golden_hashes() {
    observations::collect(
        "golden/simd_backends_and_threads_match_the_golden_hashes",
        || {
            let material = ContactMaterial {
                static_friction: 0.6,
                dynamic_friction: 0.4,
                restitution: 0.5,
            };
            for backend in SimdBackend::available() {
                for threads in [1, 2, 3] {
                    let mut world = common::scene();
                    world.set_solver_mode(SolverMode::Batched16);
                    world.set_simd_backend(backend).unwrap();
                    world.set_solver_threads(threads).unwrap();
                    world.set_parallel_threshold(1);
                    let (first, sha, b3) = run(world, TICKS, false);
                    observations::bytes("threaded_first", (first).as_bytes(), &[]);
                    observations::bytes("threaded_sha", (sha).as_bytes(), &[]);
                    observations::bytes("threaded_blake", (b3).as_bytes(), &[]);

                    let mut world = common::scene();
                    world.set_contact_material(material).unwrap();
                    world.set_solver_mode(SolverMode::Batched16);
                    world.set_simd_backend(backend).unwrap();
                    world.set_solver_threads(threads).unwrap();
                    world.set_parallel_threshold(1);
                    observations::bytes(
                        "threaded_friction",
                        (run(world, 300, true).1).as_bytes(),
                        &[],
                    );
                }
            }
        },
    );
}
