//! Domain 3: Modal Ownership, Disjoint Projections & FIP (optimal Rust baseline).
//! Uses split struct-field borrows, RVO placement, zero-allocation in-place Box
//! tree rotation, and stack RAII Drop guards.

use crate::common::{mix_checksum, mix_word, next_u64};

const PROJ_STEPS: u64 = 8192;
const COEFF_ALPHA: u64 = 0x517c_c1b7_2722_0a95;
const COEFF_BETA: u64 = 0x9e37_79b9_7f4a_7c15;
const MASK_LOW_U16: u64 = 0xffff;

const FIP_DEPTH: u64 = 6;
const FIP_PASSES: u64 = 128;
const FIP_KEY_STEP: u64 = 17;
const FIP_CHILD_MULT: u64 = 2;
const FIP_RIGHT_OFFSET: u64 = 2;

const LEASE_CYCLES: u64 = 4096;
const LEASE_REJECT_MASK: u64 = 15;
const LEASE_ERR_OVER_QUOTA: u64 = 0xe001;
const LEASE_CLOSE_TAG: u64 = 0xa5a5;

#[derive(Clone, Copy)]
struct Tuning {
    alpha: u64,
    beta: u64,
    mask: u64,
}

#[derive(Clone, Copy)]
struct TelemetryFrame {
    seq: u64,
    digest: u64,
}

struct ChannelEngine {
    left_lane: u64,
    right_lane: u64,
    processed: u64,
    tuning: Tuning,
}

#[inline(always)]
fn advance_channels(
    left_lane: &mut u64,
    right_lane: &mut u64,
    processed: &mut u64,
    tuning: &Tuning,
    sample: u64,
) -> TelemetryFrame {
    let l = left_lane.wrapping_add(sample).wrapping_mul(tuning.alpha) ^ (sample & tuning.mask);
    let r = (*right_lane ^ l).wrapping_add(tuning.beta) ^ processed.wrapping_mul(COEFF_BETA);
    *left_lane = l;
    *right_lane = r;
    *processed = processed.wrapping_add(1);
    TelemetryFrame {
        seq: *processed,
        digest: mix_word(l ^ r.wrapping_mul(COEFF_ALPHA)),
    }
}

pub fn bench_disjoint_projections(seed: u64) -> u64 {
    let mut rng = seed;
    let mut engine = ChannelEngine {
        left_lane: seed ^ COEFF_ALPHA,
        right_lane: seed ^ COEFF_BETA,
        processed: 0,
        tuning: Tuning {
            alpha: COEFF_ALPHA,
            beta: COEFF_BETA,
            mask: MASK_LOW_U16,
        },
    };
    let mut acc = 0u64;
    for _ in 0..PROJ_STEPS {
        let sample = next_u64(&mut rng);
        let frame = advance_channels(
            &mut engine.left_lane,
            &mut engine.right_lane,
            &mut engine.processed,
            &engine.tuning,
            sample,
        );
        acc = mix_checksum(acc, frame.digest ^ frame.seq);
    }
    mix_checksum(acc, engine.left_lane ^ engine.right_lane)
}

enum FipTree {
    Leaf(u64),
    Branch(u64, Box<FipTree>, Box<FipTree>),
}

fn build_fip_tree(depth: u64, base: u64) -> Box<FipTree> {
    if depth == 0 {
        Box::new(FipTree::Leaf(base))
    } else {
        let next_d = depth - 1;
        let left = build_fip_tree(next_d, base.wrapping_mul(FIP_CHILD_MULT).wrapping_add(1));
        let right = build_fip_tree(
            next_d,
            base.wrapping_mul(FIP_CHILD_MULT)
                .wrapping_add(FIP_RIGHT_OFFSET),
        );
        Box::new(FipTree::Branch(base, left, right))
    }
}

// Maximally optimal in-place Rust baseline: mutates and swaps Box children directly
// in place with zero heap allocations across all passes.
fn rewrite_fip_tree_in_place(node: &mut FipTree, delta: u64) {
    match node {
        FipTree::Leaf(v) => {
            *v = mix_word(v.wrapping_add(delta));
        }
        FipTree::Branch(tag, left, right) => {
            rewrite_fip_tree_in_place(left, delta.wrapping_add(1));
            rewrite_fip_tree_in_place(right, delta.wrapping_add(FIP_KEY_STEP));
            std::mem::swap(left, right);
            *tag ^= delta;
        }
    }
}

fn fold_fip_tree(node: &FipTree) -> u64 {
    match node {
        FipTree::Leaf(v) => *v,
        FipTree::Branch(tag, left, right) => {
            let lv = fold_fip_tree(left);
            let rv = fold_fip_tree(right);
            mix_checksum(*tag ^ lv, rv)
        }
    }
}

pub fn bench_fip_tree_rewrite(seed: u64) -> u64 {
    let mut tree = build_fip_tree(FIP_DEPTH, seed & MASK_LOW_U16);
    for pass in 0..FIP_PASSES {
        rewrite_fip_tree_in_place(&mut tree, pass.wrapping_mul(FIP_KEY_STEP).wrapping_add(1));
    }
    fold_fip_tree(&tree)
}

struct ScopeAuditGuard<'a> {
    audit_log: &'a mut u64,
}

impl Drop for ScopeAuditGuard<'_> {
    #[inline(always)]
    fn drop(&mut self) {
        *self.audit_log = self.audit_log.wrapping_add(1);
    }
}

struct ResourceLease {
    id: u64,
    credits: u64,
}

#[inline(always)]
fn settle_lease(lease: ResourceLease, audit_log: &mut u64) -> u64 {
    *audit_log = mix_checksum(*audit_log, lease.id ^ LEASE_CLOSE_TAG);
    lease.credits.wrapping_add(lease.id)
}

#[inline(always)]
fn process_ticket(raw: Option<u64>, cycle: u64, audit_log: &mut u64) -> Result<u64, u64> {
    let guard = ScopeAuditGuard { audit_log };
    let amount = raw.ok_or(0u64)?;
    if (cycle & LEASE_REJECT_MASK) == LEASE_REJECT_MASK {
        return Err(LEASE_ERR_OVER_QUOTA);
    }
    let lease = ResourceLease {
        id: cycle.wrapping_add(1),
        credits: mix_word(amount),
    };
    let settled = settle_lease(lease, guard.audit_log);
    Ok(settled)
}

pub fn bench_linear_raii_guards(seed: u64) -> u64 {
    let mut rng = seed;
    let mut audit_log = 0u64;
    let mut acc = 0u64;
    for cycle in 0..LEASE_CYCLES {
        let draw = next_u64(&mut rng);
        let opt = if (draw & LEASE_REJECT_MASK) == 0 {
            None
        } else {
            Some(draw)
        };
        let outcome = match process_ticket(opt, cycle, &mut audit_log) {
            Ok(v) => v,
            Err(code) => code,
        };
        acc = mix_checksum(acc, outcome);
    }
    mix_checksum(acc, audit_log)
}
