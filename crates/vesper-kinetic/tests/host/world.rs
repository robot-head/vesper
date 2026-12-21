//! Solver sanity: energy, constraint satisfaction, contacts, validation.

#[path = "../common/mod.rs"]
mod common;
pub mod observations;

use common::{RADIUS, anchor, dynamic};
use vesper_alloc::{Region, RegionConfig};
use vesper_kinetic::{
    BroadphaseMode, DistanceConstraint, KineticSnapshotWireHdr, SNAPSHOT_HEADER_LEN,
    SphereCollider, World, WorldConfig, hash_world,
};

const BALL: [SphereCollider; 1] = [SphereCollider { radius: RADIUS }];

fn total_energy(w: &World) -> f64 {
    w.kinetic_energy() + w.potential_energy()
}

#[test]
fn free_flight_without_gravity_keeps_velocity_and_moves_linearly() {
    observations::collect(
        "world/free_flight_without_gravity_keeps_velocity_and_moves_linearly",
        || {
            let cfg = WorldConfig {
                gravity: [0.0; 3],
                ground_y: None,
                ..common::config()
            };
            let mut w = World::new(
                cfg,
                &[dynamic([0.0, 5.0, 0.0], [1.0, 0.5, -2.0])],
                &BALL,
                &[],
            )
            .unwrap();
            for _ in 0..120 {
                w.step().unwrap();
            }
            let b = w.bodies().get(0).unwrap();
            // XPBD re-derives velocity from binary32 positions each substep, so it
            // drifts by about one position ulp divided by the substep (~2e-4 here).
            for (got, want) in b.vel.iter().zip([1.0, 0.5, -2.0]) {
                observations::bytes("velocity", &((got - want).abs()).to_le_bytes(), &[]);
            }
            for (got, want) in b.pos.iter().zip([1.0, 5.5, -2.0]) {
                observations::bytes("position", &((got - want).abs()).to_le_bytes(), &[]);
            }
        },
    );
}

#[test]
fn dropped_sphere_comes_to_rest_on_the_ground_and_loses_energy() {
    observations::collect(
        "world/dropped_sphere_comes_to_rest_on_the_ground_and_loses_energy",
        || {
            let mut w = World::new(
                common::config(),
                &[dynamic([0.0, 2.0, 0.0], [0.0; 3])],
                &BALL,
                &[],
            )
            .unwrap();
            let start = total_energy(&w);
            let mut last = start;
            for _ in 0..360 {
                w.step().unwrap();
                let e = total_energy(&w);
                observations::ordering("energy", &e, &(last + 1e-3));
                last = e;
                observations::bytes("penetration", &(w.max_penetration()).to_le_bytes(), &[]);
            }
            let b = w.bodies().get(0).unwrap();
            observations::bytes("height", &((b.pos[1] - RADIUS).abs()).to_le_bytes(), &[]);
            observations::bytes("speed", &(b.vel[1].abs()).to_le_bytes(), &[]);
            observations::ordering("dissipated", &last, &start);
        },
    );
}

#[test]
fn stacked_spheres_settle_without_deep_penetration() {
    observations::collect(
        "world/stacked_spheres_settle_without_deep_penetration",
        || {
            let bodies: Vec<_> = (0..5)
                .map(|i| dynamic([0.0, 0.3 + i as f32 * 0.55, 0.0], [0.0; 3]))
                .collect();
            let mut w = World::new(common::config(), &bodies, &BALL, &[]).unwrap();
            for _ in 0..480 {
                w.step().unwrap();
            }
            observations::bytes("penetration", &(w.max_penetration()).to_le_bytes(), &[]);
            for i in 0..5 {
                let b = w.bodies().get(i).unwrap();
                observations::bytes("minimum", &(b.pos[1]).to_le_bytes(), &[]);
                observations::bytes("maximum", &(b.pos[1]).to_le_bytes(), &[]);
            }
        },
    );
}

#[test]
fn pendulum_chain_keeps_joint_lengths_and_does_not_gain_energy() {
    observations::collect(
        "world/pendulum_chain_keeps_joint_lengths_and_does_not_gain_energy",
        || {
            let mut bodies = vec![anchor([0.0, 5.0, 0.0])];
            let mut joints = Vec::new();
            for link in 1..=6u32 {
                bodies.push(dynamic([link as f32 * 0.5, 5.0, 0.0], [0.0; 3]));
                joints.push(DistanceConstraint {
                    a: link - 1,
                    b: link,
                    rest_length: 0.5,
                    compliance: 0.0,
                });
            }
            let cfg = WorldConfig {
                ground_y: None,
                ..common::config()
            };
            // Different layer masks keep links from colliding with each other.
            for (i, b) in bodies.iter_mut().enumerate() {
                b.collision_layer_mask = 1 << i;
            }
            let mut w = World::new(cfg, &bodies, &BALL, &joints).unwrap();
            let start = total_energy(&w);
            for _ in 0..600 {
                w.step().unwrap();
                observations::bytes("error", &(w.max_joint_error()).to_le_bytes(), &[]);
            }
            observations::ordering("energy", &total_energy(&w), &(start + 1e-3));
            let anchor_now = w.bodies().get(0).unwrap();
            observations::sample("anchor", &anchor_now.pos);
        },
    );
}

#[test]
fn identical_worlds_stay_bit_identical_and_use_several_colours() {
    observations::collect(
        "world/identical_worlds_stay_bit_identical_and_use_several_colours",
        || {
            let mut a = common::scene();
            let mut b = common::scene();
            for _ in 0..120 {
                let ha = a.step().unwrap();
                let hb = b.step().unwrap();
                observations::pair("headers", &ha, &hb);
            }
            observations::ordering("layers", &a.last_layer_count(), &2);
            observations::pair(
                "hash",
                &(hash_world(a.tick(), a.bodies())),
                &(hash_world(b.tick(), b.bodies())),
            );
        },
    );
}

#[test]
fn snapshot_header_is_48_padding_free_bytes() {
    observations::collect("world/snapshot_header_is_48_padding_free_bytes", || {
        let mut w = common::scene();
        let h = w.step().unwrap();
        let bytes = h.encode();
        observations::pair("length", &bytes.len(), &SNAPSHOT_HEADER_LEN);
        observations::pair("tick", &(&bytes[0..8]), &(&1u64.to_le_bytes()));
        observations::pair(
            "count",
            &(&bytes[8..12]),
            &(&(w.bodies().len() as u32).to_le_bytes()),
        );
        observations::pair(
            "header",
            &(KineticSnapshotWireHdr::decode(&bytes).unwrap()),
            &h,
        );
        observations::sample(
            "short",
            &(KineticSnapshotWireHdr::decode(&bytes[..47]).is_err()),
        );
        observations::sample(
            "long",
            &(KineticSnapshotWireHdr::decode(&[0u8; 49]).is_err()),
        );
    });
}

#[test]
fn invalid_inputs_are_typed_errors() {
    observations::collect("world/invalid_inputs_are_typed_errors", || {
        let ok = dynamic([0.0, 1.0, 0.0], [0.0; 3]);
        let cfg = common::config();
        let bad_dt = WorldConfig { dt: 0.0, ..cfg };
        observations::sample("interval", &(World::new(bad_dt, &[ok], &BALL, &[])).err());
        let bad_sub = WorldConfig { substeps: 0, ..cfg };
        observations::sample("substeps", &(World::new(bad_sub, &[ok], &BALL, &[])).err());
        let small_cell = WorldConfig {
            cell_size: 0.5,
            ..cfg
        };
        observations::sample("cells", &(World::new(small_cell, &[ok], &BALL, &[])).err());
        let nan = dynamic([f32::NAN, 1.0, 0.0], [0.0; 3]);
        observations::sample("nan", &(World::new(cfg, &[nan], &BALL, &[])).err());
        let neg = vesper_kinetic::Body {
            inv_mass: -1.0,
            ..ok
        };
        observations::sample("mass", &(World::new(cfg, &[neg], &BALL, &[])).err());
        let ghost = vesper_kinetic::Body {
            collider_asset_id: 3,
            ..ok
        };
        observations::sample("collider", &(World::new(cfg, &[ghost], &BALL, &[])).err());
        let joint = |a, b, rest| DistanceConstraint {
            a,
            b,
            rest_length: rest,
            compliance: 0.0,
        };
        observations::sample(
            "range",
            &(World::new(cfg, &[ok, ok], &BALL, &[joint(0, 2, 1.0)])).err(),
        );
        observations::sample(
            "identical",
            &(World::new(cfg, &[ok, ok], &BALL, &[joint(1, 1, 1.0)])).err(),
        );
        observations::sample(
            "negative",
            &(World::new(cfg, &[ok, ok], &BALL, &[joint(0, 1, -1.0)])).err(),
        );

        let mut w = World::new(cfg, &[ok, anchor([0.0; 3])], &BALL, &[]).unwrap();
        observations::sample(
            "static_body",
            &(w.apply_velocity_change(1, [1.0, 0.0, 0.0]).is_err()),
        );
        observations::sample(
            "index",
            &(w.apply_velocity_change(2, [1.0, 0.0, 0.0]).is_err()),
        );
        observations::sample(
            "velocity",
            &(w.apply_velocity_change(0, [f32::INFINITY, 0.0, 0.0])
                .is_err()),
        );
        w.apply_velocity_change(0, [1.0, 0.0, 0.0]).unwrap();
    });
}

#[test]
fn contact_overflow_fails_the_step_and_leaves_the_world_unchanged() {
    observations::collect(
        "world/contact_overflow_fails_the_step_and_leaves_the_world_unchanged",
        || {
            let cfg = WorldConfig {
                max_contacts: 3,
                ..common::config()
            };
            let bodies: Vec<_> = (0..8)
                .map(|i| dynamic([i as f32 * 0.4, 0.2, 0.0], [0.0; 3]))
                .collect();
            let mut w = World::new(cfg, &bodies, &BALL, &[]).unwrap();
            let before = hash_world(w.tick(), w.bodies());
            observations::sample("overflow", &w.step());
            observations::sample("tick", &w.tick());
            observations::pair("unchanged", &(hash_world(w.tick(), w.bodies())), &before);
        },
    );
}

#[test]
fn fast_bodies_do_not_tunnel_through_each_other_within_a_tick() {
    observations::collect(
        "world/fast_bodies_do_not_tunnel_through_each_other_within_a_tick",
        || {
            // 72 units/s toward each other: without swept candidates one tick swaps
            // them with no contact.
            let cfg = WorldConfig {
                gravity: [0.0; 3],
                ground_y: None,
                ..common::config()
            };
            let bodies = [
                dynamic([-0.3, 0.0, 0.0], [36.0, 0.0, 0.0]),
                dynamic([0.3, 0.0, 0.0], [-36.0, 0.0, 0.0]),
            ];
            let mut w = World::new(cfg, &bodies, &BALL, &[]).unwrap();
            let h = w.step().unwrap();
            observations::ordering("manifold", &h.manifold_count, &1);
            let (a, b) = (w.bodies().get(0).unwrap(), w.bodies().get(1).unwrap());
            observations::ordering("order", &a.pos[0], &b.pos[0]);
            observations::bytes("penetration", &(w.max_penetration()).to_le_bytes(), &[]);

            // Too fast for the bounded search: a typed error, world unchanged.
            let rocket = [dynamic([0.0; 3], [1.0e4, 0.0, 0.0])];
            let mut w = World::new(cfg, &rocket, &BALL, &[]).unwrap();
            observations::sample("overflow", &w.step());
            observations::sample("tick", &w.tick());
        },
    );
}

#[test]
fn coincident_centres_are_separated_deterministically() {
    observations::collect(
        "world/coincident_centres_are_separated_deterministically",
        || {
            let cfg = WorldConfig {
                gravity: [0.0; 3],
                ground_y: None,
                ..common::config()
            };
            let same = [
                dynamic([1.0, 2.0, 3.0], [0.0; 3]),
                dynamic([1.0, 2.0, 3.0], [0.0; 3]),
            ];
            let mut w = World::new(cfg, &same, &BALL, &[]).unwrap();
            for _ in 0..10 {
                w.step().unwrap();
            }
            observations::bytes("penetration", &(w.max_penetration()).to_le_bytes(), &[]);
            let (a, b) = (w.bodies().get(0).unwrap(), w.bodies().get(1).unwrap());
            observations::ordering("order", &a.pos[1], &b.pos[1]);

            let mut joined = same;
            for body in &mut joined {
                body.collision_layer_mask = 0;
            }
            let joint = DistanceConstraint {
                a: 0,
                b: 1,
                rest_length: 0.5,
                compliance: 0.0,
            };
            let mut w = World::new(cfg, &joined, &BALL, &[joint]).unwrap();
            for _ in 0..10 {
                w.step().unwrap();
            }
            observations::bytes("error", &(w.max_joint_error()).to_le_bytes(), &[]);
        },
    );
}

#[test]
fn lbvh_broadphase_has_no_search_radius_limit() {
    observations::collect("world/lbvh_broadphase_has_no_search_radius_limit", || {
        // The rocket that the bounded cell search refuses still meets its
        // partner through the LBVH, whose boxes cover the whole sweep.
        // 300 units/s with 8 substeps moves 0.31 per substep (less than a
        // diameter, so the substeps can resolve the contact) but 2.5 per tick,
        // beyond the cell search radius.
        let cfg = WorldConfig {
            gravity: [0.0; 3],
            ground_y: None,
            substeps: 8,
            ..common::config()
        };
        let bodies = [
            dynamic([0.0; 3], [300.0, 0.0, 0.0]),
            dynamic([2.0, 0.0, 0.0], [0.0; 3]),
        ];
        let mut cells = World::new(cfg, &bodies, &BALL, &[]).unwrap();
        observations::sample("overflow", &cells.step());
        let mut w = World::new(cfg, &bodies, &BALL, &[]).unwrap();
        w.set_broadphase(BroadphaseMode::Lbvh);
        let h = w.step().unwrap();
        observations::sample("manifold", &h.manifold_count);
        let (a, b) = (w.bodies().get(0).unwrap(), w.bodies().get(1).unwrap());
        observations::ordering("order", &a.pos[0], &b.pos[0]);
    });
}

#[test]
fn a_too_small_step_arena_is_a_typed_error_and_changes_nothing() {
    observations::collect(
        "world/a_too_small_step_arena_is_a_typed_error_and_changes_nothing",
        || {
            let mut w = common::scene();
            let mut arena = Region::new(RegionConfig::bounded(256)).unwrap();
            let before = hash_world(w.tick(), w.bodies());
            observations::sample("arena", &(w.step_in(&mut arena)).err());
            observations::sample("tick", &w.tick());
            observations::pair("unchanged", &(hash_world(w.tick(), w.bodies())), &before);
            // The failed step left nothing behind in the arena.
            observations::sample("bytes", &(arena.stats().used_bytes));
            observations::sample("checkpoints", &(arena.stats().checkpoints));
            // A correctly sized arena works and matches `step`.
            let mut arena = Region::new(w.step_arena_config()).unwrap();
            let mut reference = common::scene();
            for _ in 0..5 {
                observations::pair(
                    "headers",
                    &(w.step_in(&mut arena).unwrap()),
                    &(reference.step().unwrap()),
                );
            }
        },
    );
}
