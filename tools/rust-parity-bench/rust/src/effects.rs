//! Domain 4: Algebraic Effects & Continuations (optimal Rust baseline).
//! Compares Vesper's flat algebraic effect handlers and continuation fission
//! against direct Rust mutable state, `Result` `?` unwinding, and state-machine
//! RAII coroutines.

use crate::common::{mix_checksum, mix_word, next_u64};

const EFFECT_STATE_STEPS: u64 = 8192;
const LCG_MULT: u64 = 6_364_136_223_846_793_005;
const LCG_INC: u64 = 1_442_695_040_888_963_407;

const FAIL_BATCHES: u64 = 512;
const BATCH_RECORDS: u64 = 16;
const FAIL_MASK: u64 = 15;
const HEADER_TRAP_MASK: u64 = 0xff;
const HEADER_TAG_MASK: u64 = 0xffff;
const ERR_BAD_HEADER: u64 = 0xb001;
const ERR_BAD_PAYLOAD: u64 = 0xb002;

const FISSION_ROUNDS: u64 = 4096;
const CANCEL_MASK: u64 = 3;
const RESUME_GRANT: u64 = 35;
const GRANT_TAG_MASK: u64 = 0xff;
const TICKET_BASE: u64 = 7;

struct LedgerState {
    balance: u64,
    ops: u64,
}

impl LedgerState {
    #[inline(always)]
    fn post_delta(&mut self, delta: u64) -> u64 {
        self.balance = mix_word(self.balance.wrapping_add(delta));
        self.ops = self.ops.wrapping_add(1);
        self.balance ^ self.ops
    }
}

pub fn bench_effect_state_fold(seed: u64) -> u64 {
    let mut state = LedgerState {
        balance: seed,
        ops: 0,
    };
    let mut cur = seed;
    let mut client_xor = 0u64;
    for _ in 0..EFFECT_STATE_STEPS {
        cur = cur.wrapping_mul(LCG_MULT).wrapping_add(LCG_INC);
        client_xor ^= state.post_delta(cur);
    }
    mix_checksum(client_xor, state.balance ^ state.ops)
}

#[derive(Clone, Copy)]
enum ParityDecodeError {
    BadHeader(u64),
    BadPayload(u64),
}

#[inline(always)]
fn decode_leaf(word: u64, idx: u64) -> Result<u64, ParityDecodeError> {
    if (word & FAIL_MASK) == FAIL_MASK && idx == (BATCH_RECORDS - 1) {
        Err(ParityDecodeError::BadPayload(idx))
    } else {
        Ok(mix_word(word ^ idx))
    }
}

#[inline(always)]
fn decode_frame(word: u64, idx: u64) -> Result<u64, ParityDecodeError> {
    if (word & HEADER_TRAP_MASK) == HEADER_TRAP_MASK {
        Err(ParityDecodeError::BadHeader(word & HEADER_TAG_MASK))
    } else {
        let body = decode_leaf(word, idx)?;
        Ok(body.wrapping_add(idx))
    }
}

#[inline(always)]
fn decode_batch(rng: &mut u64) -> Result<u64, ParityDecodeError> {
    let mut batch_acc = 0u64;
    for idx in 0..BATCH_RECORDS {
        let word = next_u64(rng);
        let val = decode_frame(word, idx)?;
        batch_acc = mix_checksum(batch_acc, val);
    }
    Ok(batch_acc)
}

pub fn bench_effect_fail_shortcircuit(seed: u64) -> u64 {
    let mut rng = seed;
    let mut acc = 0u64;
    for _ in 0..FAIL_BATCHES {
        let batch_val = match decode_batch(&mut rng) {
            Ok(ok) => ok,
            Err(ParityDecodeError::BadHeader(tag)) => ERR_BAD_HEADER ^ tag,
            Err(ParityDecodeError::BadPayload(pos)) => ERR_BAD_PAYLOAD ^ pos,
        };
        acc = mix_checksum(acc, batch_val);
    }
    acc
}

struct EscrowTicket<'a> {
    id: u64,
    _page: &'a u64,
    committed: bool,
}

impl<'a> EscrowTicket<'a> {
    #[inline(always)]
    fn open(step_id: u64, page: &'a u64) -> Self {
        Self {
            id: TICKET_BASE.wrapping_add(step_id),
            _page: page,
            committed: false,
        }
    }

    #[inline(always)]
    fn commit(mut self) -> u64 {
        self.committed = true;
        self.id
    }
}

impl Drop for EscrowTicket<'_> {
    #[inline(always)]
    fn drop(&mut self) {
        if !self.committed {
            let _reaped_id = self.id;
        }
    }
}

#[inline(always)]
fn run_fission_step(step_id: u64, cancel: bool) -> u64 {
    let page = step_id;
    let ticket = EscrowTicket::open(step_id, &page);
    if cancel {
        drop(ticket);
        step_id ^ CANCEL_MASK
    } else {
        let granted = RESUME_GRANT.wrapping_add(step_id & GRANT_TAG_MASK);
        ticket.commit().wrapping_mul(granted)
    }
}

pub fn bench_continuation_fission(seed: u64) -> u64 {
    let mut rng = seed;
    let mut acc = 0u64;
    for step in 0..FISSION_ROUNDS {
        let draw = next_u64(&mut rng);
        let cancel = (draw & CANCEL_MASK) == 0;
        let out_val = run_fission_step(step, cancel);
        acc = mix_checksum(acc, out_val);
    }
    acc
}
