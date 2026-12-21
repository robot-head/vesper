//! Actual constraint-colour outputs. Canonicalize only the unordered pair
//! sets; keep merge order, duplicates and the layer boundaries observable.
#[path = "../../../../tests/integration/host/trace.rs"]
mod trace;
use trace::Trace;
use vesper_kinetic::coloring::{MAX_COLORS, islands_are_disjoint};
use vesper_kinetic::{Colorer, ColoringError, ConstraintBodies};

const BINARY: &str = "VESPER_KINETIC_TEST";
const SUITE: &str = "kinetic";
const ROUNDS: u64 = 200;
const MIN_BODIES: u32 = 2;
const BODY_SPAN: u32 = 60;
const COUNT_LIMIT: u32 = 200;

fn pair(a: u32, b: u32) -> ConstraintBodies {
    ConstraintBodies { a, b: Some(b) }
}

fn single(a: u32) -> ConstraintBodies {
    ConstraintBodies { a, b: None }
}

struct Lcg(u64);

impl Lcg {
    fn next(&mut self) -> u32 {
        const MULTIPLIER: u64 = 6_364_136_223_846_793_005;
        const INCREMENT: u64 = 1_442_695_040_888_963_407;
        const SHIFT: u32 = 33;
        self.0 = self.0.wrapping_mul(MULTIPLIER).wrapping_add(INCREMENT);
        (self.0 >> SHIFT) as u32
    }
}

fn indices(t: &mut Trace, ids: &[u32]) {
    t.words(&[ids.len() as u64]);
    for &id in ids {
        t.words(&[id.into()]);
    }
}

#[test]
fn chain_uses_two_colours_and_islands_are_disjoint() {
    let chain: Vec<_> = (0..9).map(|i| pair(i, i + 1)).collect();
    let mut c = Colorer::new(10, 16);
    c.color(&chain).unwrap();
    let mut t = Trace::default();
    t.words(&[c.layer_count() as u64]);
    for i in 0..c.layer_count() {
        indices(&mut t, c.layer(i));
    }
    t.words(&[islands_are_disjoint(&c, &chain).into()]);
    t.verdict("chain_uses_two_colours_and_islands_are_disjoint");
}

#[test]
fn colouring_is_greedy_lowest_free_in_body_order() {
    let cs = [pair(2, 1), single(2), pair(4, 3), pair(0, 2), pair(1, 0)];
    let mut c = Colorer::new(5, 8);
    c.color(&cs).unwrap();
    let mut t = Trace::default();
    indices(&mut t, c.visiting_order());
    for i in 0..cs.len() {
        t.words(&[c.color_of(i).into()]);
    }
    t.words(&[islands_are_disjoint(&c, &cs).into()]);
    t.verdict("colouring_is_greedy_lowest_free_in_body_order");
}

fn sets(t: &mut Trace, c: &Colorer, cs: &[ConstraintBodies]) {
    t.words(&[islands_are_disjoint(c, cs).into()]);
    let mut layers: Vec<_> = c
        .layers()
        .map(|layer| {
            let mut entries: Vec<_> = layer
                .iter()
                .map(|&i| {
                    let constraint = cs[i as usize];
                    let a = constraint.a;
                    let b = constraint.b.unwrap_or(a);
                    (a.min(b), a.max(b))
                })
                .collect();
            entries.sort();
            entries
        })
        .collect();
    layers.sort();
    let mut bytes = vec![];
    bytes.extend_from_slice(&(layers.len() as u64).to_le_bytes());
    for layer in layers {
        bytes.extend_from_slice(&(layer.len() as u64).to_le_bytes());
        for (a, b) in layer {
            bytes.extend_from_slice(&u64::from(a).to_le_bytes());
            bytes.extend_from_slice(&u64::from(b).to_le_bytes());
        }
    }
    t.bytes(&bytes);
}

#[test]
fn random_graphs_are_disjoint_and_independent_of_input_order() {
    let mut t = Trace::default();
    let mut rng = Lcg(42);
    for _ in 0..ROUNDS {
        let bodies = MIN_BODIES + rng.next() % BODY_SPAN;
        let count = rng.next() % COUNT_LIMIT;
        let mut cs: Vec<_> = (0..count)
            .map(|_| {
                let a = rng.next() % bodies;
                let b = if rng.next().is_multiple_of(2) {
                    (a + 1) % bodies
                } else {
                    rng.next() % bodies
                };
                if b == a { single(a) } else { pair(a, b) }
            })
            .collect();
        let mut c = Colorer::new(bodies as usize, cs.len());
        t.words(&[bodies.into(), count.into()]);
        match c.color(&cs) {
            Ok(()) => t.words(&[0]),
            Err(ColoringError::TooManyColors { constraint }) => {
                t.words(&[1, constraint as u64]);
                continue;
            }
            Err(error) => panic!("color: {error}"),
        }
        sets(&mut t, &c, &cs);
        cs.reverse();
        let mut r = Colorer::new(bodies as usize, cs.len());
        r.color(&cs).unwrap();
        sets(&mut t, &r, &cs);
    }
    t.verdict("random_graphs_are_disjoint_and_independent_of_input_order");
}

#[test]
fn malformed_and_over_budget_inputs_are_typed_errors() {
    let mut t = Trace::default();
    let mut c = Colorer::new(3, 4);
    t.bytes(format!("{:?}", c.color(&[pair(0, 3)])).as_bytes());
    t.bytes(format!("{:?}", c.color(&[pair(1, 1)])).as_bytes());
    t.bytes(format!("{:?}", c.color(&[single(0); 5])).as_bytes());
    let star: Vec<_> = (1..=MAX_COLORS as u32 + 1).map(|i| pair(0, i)).collect();
    let mut s = Colorer::new(MAX_COLORS + 2, star.len());
    t.bytes(format!("{:?}", s.color(&star)).as_bytes());
    s.color(&star[..MAX_COLORS]).unwrap();
    t.words(&[s.layer_count() as u64]);
    t.verdict("malformed_and_over_budget_inputs_are_typed_errors");
}
