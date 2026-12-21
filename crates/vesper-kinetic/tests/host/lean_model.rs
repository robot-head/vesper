//! Collect the implementation's results for comparison with the executable
//! Lean model. Vesper checks the source, axiom inventory, and every answer.
#[path = "../../../../tests/integration/host/trace.rs"]
mod trace;
use trace::Trace;
use vesper_kinetic::lbvh::morton64;
use vesper_kinetic::morton::{decode_masked, encode_masked};
use vesper_kinetic::soft::SoftWorld;
use vesper_kinetic::{Colorer, ConstraintBodies, MultiColorer};

const BINARY: &str = "VESPER_KINETIC_MODEL";
const SUITE: &str = "kinetic-model";
const AXIS: u16 = 1023;
const AXIS_BITS: u32 = 10;
const WIDE: u64 = 0x1f_ffff;
const WIDE_BITS: u32 = 21;
const STRIDE: usize = 31;
const MORTON_SAMPLES: usize = 300;
const WIDE_SAMPLES: usize = 200;
const BATCHES: usize = 150;
const MAX_CONSTRAINTS: u64 = 40;
const MAX_BODIES: u64 = 4;
const PAIR_SPAN: u64 = 24;
const SET_SPAN: u64 = 28;

fn source(name: &str) -> Vec<u8> {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lean");
    std::fs::read(root.join(name)).expect("Lean source")
}

fn model() -> Trace {
    let mut t = Trace::default();
    t.bytes(&source("KineticColoring.lean"));
    t
}

#[test]
fn lean_model_source_audit() {
    model().verdict("lean_model_source_audit");
}

mod samples;
use samples::SplitMix;

#[test]
fn lean_model_matches_rust_morton_and_colouring() {
    if std::env::var_os("VESPER_LEAN").is_none() {
        eprintln!("VESPER_LEAN unset; Lean model compilation and differential skipped");
        return;
    };
    let mut t = model();
    t.bytes(&source("KineticColoring/Fixture.lean"));
    t.bytes(std::env::temp_dir().to_str().unwrap().as_bytes());
    let mut rng = SplitMix(0x4b1e);
    let mut push = |line: String, want: String| {
        t.bytes(line.as_bytes());
        t.bytes(want.as_bytes());
    };
    let mut morton_cases: Vec<(u16, u16, u16)> = (0..=AXIS)
        .step_by(STRIDE)
        .map(|v| (v, AXIS - v, v / 3))
        .collect();
    morton_cases.extend([
        (0, 0, 0),
        (1023, 1023, 1023),
        (1, 0, 0),
        (0, 1, 0),
        (0, 0, 1),
    ]);
    morton_cases.extend((0..MORTON_SAMPLES).map(|_| {
        let r = rng.next();
        (
            (r as u16) & AXIS,
            ((r >> AXIS_BITS) as u16) & AXIS,
            ((r >> (2 * AXIS_BITS)) as u16) & AXIS,
        )
    }));
    for (x, y, z) in morton_cases {
        let code = encode_masked(x, y, z);
        let (a, b, c) = decode_masked(code);
        push(format!("0 {x} {y} {z}"), format!("{code} {a} {b} {c}"));
    }
    for round in 0..BATCHES {
        let bodies = 2 + (rng.next() % PAIR_SPAN) as u32;
        let count = (rng.next() % MAX_CONSTRAINTS) as usize;
        let cs: Vec<ConstraintBodies> = (0..count)
            .map(|_| {
                let a = (rng.next() % u64::from(bodies)) as u32;
                let b = (rng.next() % u64::from(bodies)) as u32;
                ConstraintBodies {
                    a,
                    b: (a != b).then_some(b),
                }
            })
            .collect();
        let mut colorer = Colorer::new(bodies as usize, cs.len());
        colorer
            .color(&cs)
            .unwrap_or_else(|e| panic!("round {round}: {e}"));
        // Feed the Rust visiting order to the model, which colours in list
        // order; it must assign the same colour to each constraint.
        let order = colorer.visiting_order();
        let mut line = String::from("1");
        let mut want = Vec::new();
        for &i in order {
            let c = cs[i as usize];
            line.push_str(&format!(" {} {}", c.a, c.b.unwrap_or(c.a)));
            want.push(colorer.color_of(i as usize).to_string());
        }
        push(line, want.join(" "));
    }
    // k-body batches: random sets of 1 to 4 bodies, and the soft-body
    // tetrahedral mesh (distance and volume constraints together).
    let set_case =
        |bodies: &[u32], offsets: &[u32], n: usize, push: &mut dyn FnMut(String, String)| {
            let mut colorer = MultiColorer::new(n, offsets.len() - 1);
            colorer.color(bodies, offsets).expect("colour sets");
            let mut line = String::from("2");
            let mut want = Vec::new();
            for &i in colorer.visiting_order() {
                let set = &bodies[offsets[i as usize] as usize..offsets[i as usize + 1] as usize];
                line.push_str(&format!(" {}", set.len()));
                for b in set {
                    line.push_str(&format!(" {b}"));
                }
                want.push(colorer.color_of(i as usize).to_string());
            }
            push(line, want.join(" "));
        };
    for _ in 0..BATCHES {
        let n = MAX_BODIES as usize + (rng.next() % SET_SPAN) as usize;
        let count = (rng.next() % MAX_CONSTRAINTS) as usize;
        let mut bodies = Vec::new();
        let mut offsets = vec![0u32];
        for _ in 0..count {
            let k = 1 + (rng.next() % MAX_BODIES) as usize;
            let mut set: Vec<u32> = Vec::new();
            while set.len() < k {
                let b = (rng.next() % n as u64) as u32;
                if !set.contains(&b) {
                    set.push(b);
                }
            }
            bodies.extend(set);
            offsets.push(bodies.len() as u32);
        }
        set_case(&bodies, &offsets, n, &mut push);
    }
    let (particles, constraints) =
        SoftWorld::tetrahedral_box([0.0; 3], 1.0, [2, 2, 2], 1.0, 0.0, 0.0).expect("mesh");
    let world = SoftWorld::new(Default::default(), &particles, &constraints).expect("world");
    let (bodies, offsets) = world.constraint_sets();
    set_case(bodies, offsets, particles.len(), &mut push);
    // The LBVH's 63-bit codes against the model's 21-bit interleave.
    for (x, y, z) in [
        (0u32, 0u32, 0u32),
        (0x1f_ffff, 0x1f_ffff, 0x1f_ffff),
        (1, 0, 0),
        (0, 0, 1),
    ]
    .into_iter()
    .chain((0..WIDE_SAMPLES).map(|_| {
        let r = rng.next();
        (
            (r & WIDE) as u32,
            ((r >> WIDE_BITS) & WIDE) as u32,
            ((r >> (2 * WIDE_BITS)) & WIDE) as u32,
        )
    })) {
        push(format!("3 {x} {y} {z}"), morton64(x, y, z).to_string());
    }
    t.verdict("lean_model_matches_rust_morton_and_colouring");
}
