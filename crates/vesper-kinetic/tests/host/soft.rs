//! XPBD soft bodies: volume preservation, a hanging rope, thread-count
//! independence, the colouring check and typed errors.

pub mod observations;
use vesper_kinetic::coloring::sets_are_disjoint;
use vesper_kinetic::soft::{SoftConfig, SoftConstraint, SoftError, SoftParticle, SoftWorld};

fn jelly(threads: usize, threshold: usize) -> SoftWorld {
    jelly_cells(threads, threshold, 4)
}

fn jelly_cells(threads: usize, threshold: usize, cells: u32) -> SoftWorld {
    let cell = 1.0 / cells as f32;
    let (particles, constraints) =
        SoftWorld::tetrahedral_box([-0.5, 0.4, -0.5], cell, [cells; 3], 2.0, 1e-6, 0.0).unwrap();
    let mut w = SoftWorld::new(SoftConfig::default(), &particles, &constraints).unwrap();
    w.set_solver_threads(threads).unwrap();
    w.set_parallel_threshold(threshold);
    w
}

#[test]
fn a_jelly_cube_lands_and_keeps_its_volume() {
    observations::collect("soft/a_jelly_cube_lands_and_keeps_its_volume", || {
        let mut w = jelly(1, 64);
        let rest = w.rest_volume();
        observations::bytes("rest_volume", &((rest - 1.0).abs()).to_le_bytes(), &[]);
        observations::bytes(
            "initial_volume",
            &((w.volume() - rest).abs()).to_le_bytes(),
            &[],
        );
        let mut worst = 0.0f64;
        for _ in 0..360 {
            w.step().unwrap();
            worst = worst.max((w.volume() - rest).abs() / rest);
        }
        let lowest = (0..w.len())
            .map(|i| w.particle(i).unwrap().pos[1])
            .fold(f32::MAX, f32::min);
        let fastest = (0..w.len())
            .map(|i| {
                let v = w.particle(i).unwrap().vel;
                (v[0] * v[0] + v[1] * v[1] + v[2] * v[2]).sqrt()
            })
            .fold(0.0, f32::max);
        eprintln!(
            "jelly: worst volume error {worst}, strain {}, lowest {lowest}, fastest {fastest}",
            w.max_strain()
        );
        observations::bytes("volume_error", &(worst).to_le_bytes(), &[]);
        observations::bytes("floor", &(lowest).to_le_bytes(), &[]);
        observations::bytes("speed", &(fastest).to_le_bytes(), &[]);
        observations::bytes("strain", &(w.max_strain()).to_le_bytes(), &[]);
    });
}

#[test]
fn soft_solve_is_bit_identical_for_every_thread_count() {
    observations::collect(
        "soft/soft_solve_is_bit_identical_for_every_thread_count",
        || {
            let reference = {
                let mut w = jelly_cells(1, 1, 3);
                for _ in 0..30 {
                    w.step().unwrap();
                }
                w.hash()
            };
            for threads in [2, 3, 5] {
                let mut w = jelly_cells(threads, 1, 3);
                for _ in 0..30 {
                    w.step().unwrap();
                }
                observations::pair("parallel_sha", &w.hash(), &reference);
            }
            let hex: String = reference
                .sha256
                .iter()
                .map(|b| format!("{b:02x}"))
                .collect();
            eprintln!("arch={} soft sha256={hex}", std::env::consts::ARCH);
            observations::bytes("golden_sha", (hex).as_bytes(), &[]);
        },
    );
}

#[test]
fn colours_of_the_tetrahedral_mesh_are_disjoint() {
    observations::collect("soft/colours_of_the_tetrahedral_mesh_are_disjoint", || {
        let w = jelly(1, 64);
        let (bodies, offsets) = w.constraint_sets();
        observations::sample(
            "disjoint",
            &(sets_are_disjoint(w.colorer(), bodies, offsets)),
        );
        observations::ordering("colours", &w.layer_count(), &4);
        observations::ordering("colour_limit", &w.layer_count(), &64);
    });
}

#[test]
fn a_rope_hangs_straight_at_its_length() {
    observations::collect("soft/a_rope_hangs_straight_at_its_length", || {
        let links = 20;
        let seg = 0.05f32;
        let mut particles = vec![SoftParticle {
            pos: [0.0, 2.0, 0.0],
            vel: [0.0; 3],
            inv_mass: 0.0,
        }];
        let mut constraints = Vec::new();
        for i in 1..=links {
            particles.push(SoftParticle {
                pos: [seg * i as f32, 2.0, 0.0],
                vel: [0.0; 3],
                inv_mass: 1.0,
            });
            constraints.push(SoftConstraint::Distance {
                a: i as u32 - 1,
                b: i as u32,
                rest: seg,
                compliance: 0.0,
            });
        }
        let cfg = SoftConfig {
            ground: None,
            substeps: 32,
            ..SoftConfig::default()
        };
        let mut w = SoftWorld::new(cfg, &particles, &constraints).unwrap();
        let energy = |w: &SoftWorld| -> f64 {
            (1..=links)
                .map(|i| {
                    let p = w.particle(i).unwrap();
                    let v2: f32 = p.vel.iter().map(|v| v * v).sum();
                    f64::from(0.5 * v2 + 9.81 * p.pos[1])
                })
                .sum()
        };
        let e0 = energy(&w);
        let mut lowest = f32::MAX;
        for _ in 0..600 {
            w.step().unwrap();
            // The energy read from the last substep's velocities Δx/h swings
            // while the tip whips (by up to ~2% here) and trends down with
            // XPBD's damping.
            let e = energy(&w);
            observations::ordering("energy_limit", &e, &(e0 * 1.03));
            observations::bytes("rope_strain", &(w.max_strain()).to_le_bytes(), &[]);
            lowest = lowest.min(w.particle(links).unwrap().pos[1]);
        }
        eprintln!("rope lowest tip {lowest}, strain {}", w.max_strain());
        observations::ordering("dissipation", &energy(&w), &e0);
        // The whip stretches a link by under 1% at worst; at rest the strain
        // is ~2e-4. It swung down to nearly its full length below the pivot.
        observations::ordering("extension", &lowest, &(2.0 - 0.9 * seg * links as f32));
    });
}

#[test]
fn malformed_soft_worlds_are_typed_errors() {
    observations::collect("soft/malformed_soft_worlds_are_typed_errors", || {
        let p = |x: f32| SoftParticle {
            pos: [x, 0.0, 0.0],
            vel: [0.0; 3],
            inv_mass: 1.0,
        };
        let ps = [p(0.0), p(1.0), p(2.0), p(3.0)];
        let cfg = SoftConfig::default();
        let bad = |cs: &[SoftConstraint]| SoftWorld::new(cfg, &ps, cs).err();
        observations::sample(
            "unknown_particle",
            &bad(&[SoftConstraint::Distance {
                a: 0,
                b: 9,
                rest: 1.0,
                compliance: 0.0,
            }]),
        );
        observations::sample(
            "coincident_pair",
            &bad(&[SoftConstraint::Distance {
                a: 1,
                b: 1,
                rest: 1.0,
                compliance: 0.0,
            }]),
        );
        observations::sample(
            "nan_rest",
            &bad(&[SoftConstraint::Distance {
                a: 0,
                b: 1,
                rest: f32::NAN,
                compliance: 0.0,
            }]),
        );
        observations::sample(
            "repeated_corner",
            &bad(&[SoftConstraint::Volume {
                tet: [0, 1, 2, 2],
                rest_volume: 1.0,
                compliance: 0.0,
            }]),
        );
        observations::sample(
            "zero_volume",
            &bad(&[SoftConstraint::Volume {
                tet: [0, 1, 2, 3],
                rest_volume: 0.0,
                compliance: 0.0,
            }]),
        );
        let mut nan = ps;
        nan[2].pos[1] = f32::INFINITY;
        observations::sample("nan_particle", &(SoftWorld::new(cfg, &nan, &[])).err());
        observations::sample(
            "zero_substeps",
            &(SoftWorld::new(SoftConfig { substeps: 0, ..cfg }, &ps, &[])).err(),
        );
        let mut w = SoftWorld::new(cfg, &ps, &[]).unwrap();
        observations::pair(
            "zero_threads",
            &w.set_solver_threads(0),
            &(Err(SoftError::InvalidThreads(0))),
        );
        observations::pair(
            "excessive_threads",
            &w.set_solver_threads(65),
            &(Err(SoftError::InvalidThreads(65))),
        );
        observations::sample(
            "zero_spacing",
            &(SoftWorld::tetrahedral_box([0.0; 3], 0.0, [1, 1, 1], 1.0, 0.0, 0.0).is_err()),
        );
        observations::sample(
            "zero_cells",
            &(SoftWorld::tetrahedral_box([0.0; 3], 1.0, [0, 1, 1], 1.0, 0.0, 0.0).is_err()),
        );
    });
}
