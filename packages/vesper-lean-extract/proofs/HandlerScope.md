# Extracted handler lexical scope and capability lookup

The structured Lean generator in
`packages/vesper-lean-extract/src/gen.ves` (source blob
`9389426cc64063e28190ff4daaa57d154af1f1e4`) maintains stacks of
capability and continuation bindings, clause aliases and body layers.
A removed capability hides any earlier binding of the same key.
Entering a clause must hide prior clause aliases, and restoring a
saved lexical state must discard inner stack entries without reusing
the fresh context counter.

The artifact below checks those actual generator methods as emitted
by the Vesper compiler. It concerns handler lexical scope and
extraction, not full handler execution.

## Source and premises

The standalone projection retains the actual row types and all fields
of `G` read or written by these methods. The bodies of
`cap_in`, `cap`, `unlabeled_cap`, `cont`, `save`, `restore`,
`new_context`, `clear_body_layers`, `clear_clause_aliases`,
`has_clause_aliases`, `is_clause_alias`, and `enter_clause`
are copied verbatim. For correspondence to the production
generator the projected fields must equal the real generator
fields. The omitted unrelated generator pools are outside the
proof. The local `T` range and `inc` wrapping add definitions
match the production utilities.

- `indexNat` and `decIndex` establish the natural index and
  decrement equations. `cap_scan` and `cont_scan` relate the
  actual backward loops to the finite `lastMatch` recurrence
  at fuel `extra + 3 + 8*n`, for a prefix of length
  `n < 2^64`. Absent array entries are skipped. The exact
  result includes the production sentinel on no match.
- `cap_entry` and `cont_entry` apply the loop model to the
  complete emitted entries at fuel `extra + 5 + 8*size`
  for arrays of size below 2^64. `labeled_entry` and
  `unlabeled_entry` give the corresponding exact wrapper
  calls at `extra + 6 + 8*size`, including the choice of
  table. `last_none` and `last_some` characterize the
  model's no-match and highest-matching-index cases.
  `latest_removed_hides` proves that the actual label lookup
  returns a last matching removed row, not an older live row,
  given its index, key and lack of any later matching row.
- `save_exact` and `restore_exact` give the complete
  projected state read and update. `restore_prefix` proves that
  saving an outer state then restoring from an inner state
  restores every projected outer field except the fresh
  `next_context` counter, which retains the inner value.
  Its premise is that the seven saved stack prefixes in the
  inner state equal their original outer arrays and the outer
  sizes fit in 64 bits. It does not assume that arbitrary
  modifications to the old prefixes can be undone.
  `cap_after_restore`, `unlabeled_after_restore`, and
  `cont_after_restore` combine the actual restore with the
  complete emitted lookup results, giving exact equality
  to the original outer bindings.
- `enter_exact` proves the actual clause entry sets context to
  next_context, increments that counter with wrapping semantics,
  sets the body and alias start indices at their current sizes,
  and resets own_sync and alias_written. `entered_clause_has_no_alias`
  proves the immediate alias flag false. `alias_scan` and
  `alias_entry` relate the actual alias loop and complete
  entry to the finite suffix membership model, under the natural
  range equation and 64-bit size premise, at fuel
  `extra + 3 + 8*n` and `extra + 5 + 8*n` respectively.
  `entered_alias_invisible` proves no alias ID is visible
  immediately after actual clause entry.

These are proofs of emitted finite lookup, state and scope
operations. They do not establish dynamic handler cancellation,
arbitrary captured-state semantics, type preservation, context
counter nonwrapping, lawful arbitrary monadic lifting, or machine
execution. The context counter update is exact wrapping arithmetic;
freshness over multiple entries requires an independent nonwrap
premise.

## Reproduction

Use official bootstrap-vesper-4 Linux x86-64 built from source
`8d49ce537fdc83b0f9ee1f9140ad4e4e300a0026`:
[release archive](https://github.com/robot-head/vesper/releases/download/bootstrap-vesper-4/vesper-bootstrap-4-x86_64-unknown-linux-gnu.tar.xz).
Archive SHA-256:
`ecca1b5da4fbec45fdc50794e7cdf534e6289aac01f1987c1f518e6a9a44893d`.
Executable SHA-256:
`9221ead24b110205e5bc3f95bb6f670cf85be9a3c60835004060acae90adec38`.
Lean 4.37.1 commit `6be762c4573d467cf3159beda61a8e74cc269a36`.

Copy `HandlerScope.lean` to an isolated replay directory and save
the following exact source as `handler_scope.ves`. Set the two
absolute pinned executable paths `VESPER` and `LEAN`.

```vesper
const NONE32: u32 = 4294967295;
pub fn inc(value: u64) -> u64 { value +% 1 }
pub copy struct T { a: u64, n: u64 }

pub copy struct Local {
    name: u32,
    id: u64,
    ty: u32,
    // the number of enclosing handler layers at the declaration
    depth: u64,
}

pub copy struct Cur {
    id: u64,
    sym: u32,
}

pub copy struct Inst {
    name: u32,
    label: u32,
    arg_start: u64,
    arg_count: u64,
    key: u32,
}

pub copy struct Cap {
    key: u32,
    removed: bool,
    inst: Inst,
    term: T,
    depth: u64,
}

pub copy struct Resumption {
    key: u32,
    resume: u32,
    state: u32,
    stateful: bool,
    frame: u32,
    context: u64,
    depth: u64,
    alias_start: u64,
    alias_count: u64,
    // NONE32 when there is no first-class fallback
    fallback: u32,
}

pub copy struct Saved {
    scope_len: u64,
    current_len: u64,
    caps_len: u64,
    unlabeled_len: u64,
    conts_len: u64,
    context: u64,
    bl_len: u64,
    bl_start: u64,
    closures: u64,
    ca_len: u64,
    ca_start: u64,
    alias_written: bool,
    monad: T,
    monad_id: bool,
    own_sync: bool,
    own_sync_start: u64,
    own_sync_count: u64,
}

fn no_inst() -> Inst {
    Inst { name: 0, label: NONE32, arg_start: 0, arg_count: 0, key: NONE32 }
}

fn no_cap() -> Cap {
    Cap { key: NONE32, removed: true, inst: no_inst(), term: T { a: 0, n: 0 }, depth: 0 }
}

fn no_t() -> T {
    T { a: 0, n: 0 }
}

// Project to exactly the state fields read/written by the following methods.
pub struct G {
    scope: ChunkSeq[Local],
    current: ChunkSeq[Cur],
    monad: T,
    monad_id: bool,
    caps: ChunkSeq[Cap],
    unlabeled: ChunkSeq[Cap],
    conts: ChunkSeq[Resumption],
    context: u64,
    next_context: u64,
    body_layers: ChunkSeq[u64],
    bl_start: u64,
    closures: u64,
    clause_aliases: ChunkSeq[u64],
    ca_start: u64,
    alias_written: bool,
    own_sync: bool,
    own_sync_start: u64,
    own_sync_count: u64,
}

impl G {
    fn cap_in(in self, in table: ChunkSeq[Cap], key: u32) -> Cap {
        let mut i = table.len();
        loop {
            if i == 0 {
                return no_cap();
            }
            i = i -% 1;
            match table.try_get(i) {
                Option::Some(entry) => {
                    if entry.key == key {
                        return entry;
                    }
                },
                Option::None => {},
            }
        }
    }

    fn cap(in self, label: u32) -> Cap {
        self.cap_in(in self.caps, label)
    }

    fn unlabeled_cap(in self, name: u32) -> Cap {
        self.cap_in(in self.unlabeled, name)
    }

    fn cont(in self, key: u32) -> Resumption {
        let mut i = self.conts.len();
        loop {
            if i == 0 {
                return Resumption {
                    key: NONE32,
                    resume: 0,
                    state: 0,
                    stateful: false,
                    frame: 0,
                    context: 0,
                    depth: 0,
                    alias_start: 0,
                    alias_count: 0,
                    fallback: NONE32,
                };
            }
            i = i -% 1;
            match self.conts.try_get(i) {
                Option::Some(entry) => {
                    if entry.key == key {
                        return entry;
                    }
                },
                Option::None => {},
            }
        }
    }

    fn save(in self) -> Saved {
        Saved {
            scope_len: self.scope.len(),
            current_len: self.current.len(),
            caps_len: self.caps.len(),
            unlabeled_len: self.unlabeled.len(),
            conts_len: self.conts.len(),
            context: self.context,
            bl_len: self.body_layers.len(),
            bl_start: self.bl_start,
            closures: self.closures,
            ca_len: self.clause_aliases.len(),
            ca_start: self.ca_start,
            alias_written: self.alias_written,
            monad: self.monad,
            monad_id: self.monad_id,
            own_sync: self.own_sync,
            own_sync_start: self.own_sync_start,
            own_sync_count: self.own_sync_count,
        }
    }

    fn restore(
        inout self.{
            alias_written,
            bl_start,
            body_layers,
            ca_start,
            caps,
            clause_aliases,
            closures,
            context,
            conts,
            current,
            monad,
            monad_id,
            own_sync,
            own_sync_count,
            own_sync_start,
            scope,
            unlabeled
        },
        saved: Saved,
    ) {
        self.scope.truncate(saved.scope_len);
        self.current.truncate(saved.current_len);
        self.caps.truncate(saved.caps_len);
        self.unlabeled.truncate(saved.unlabeled_len);
        self.conts.truncate(saved.conts_len);
        self.context = saved.context;
        self.body_layers.truncate(saved.bl_len);
        self.bl_start = saved.bl_start;
        self.closures = saved.closures;
        self.clause_aliases.truncate(saved.ca_len);
        self.ca_start = saved.ca_start;
        self.alias_written = saved.alias_written;
        self.monad = saved.monad;
        self.monad_id = saved.monad_id;
        self.own_sync = saved.own_sync;
        self.own_sync_start = saved.own_sync_start;
        self.own_sync_count = saved.own_sync_count;
    }

    fn new_context(inout self.{context, next_context}) {
        self.context = self.next_context;
        self.next_context = inc(self.next_context);
    }

    fn clear_body_layers(inout self.{bl_start, body_layers}) {
        self.bl_start = self.body_layers.len();
    }

    fn clear_clause_aliases(inout self.{ca_start, clause_aliases}) {
        self.ca_start = self.clause_aliases.len();
    }

    fn has_clause_aliases(in self) -> bool {
        self.clause_aliases.len() > self.ca_start
    }

    fn is_clause_alias(in self, id: u64) -> bool {
        for i in self.ca_start..self.clause_aliases.len() {
            match self.clause_aliases.try_get(i) {
                Option::Some(alias_id) => {
                    if alias_id == id {
                        return true;
                    }
                },
                Option::None => {},
            }
        }
        false
    }

    fn enter_clause(
        inout self.{
            alias_written,
            bl_start,
            body_layers,
            ca_start,
            clause_aliases,
            context,
            next_context,
            own_sync
        }
    ) {
        self.new_context();
        self.own_sync = false;
        self.clear_body_layers();
        self.clear_clause_aliases();
        self.alias_written = false;
    }
}

```

```sh
"$VESPER" check handler_scope.ves
"$VESPER" emit handler_scope.ves --emit lean -o HandlerScopeExtract.lean
"$VESPER" emit handler_scope.ves --emit lean --no-opt -o HandlerScopeNoOpt.lean
cmp HandlerScopeExtract.lean HandlerScopeNoOpt.lean
"$LEAN" -o HandlerScopeExtract.olean HandlerScopeExtract.lean
LEAN_PATH=. "$LEAN" HandlerScope.lean
```

Observed: exact source checked, both emissions byte-identical,
generated unit compiled, and combined proof kernel-checked
all 22 source/model theorems and 13 concrete controls. Every
reported axiom is one of `propext`, `Classical.choice`,
`Quot.sound` (five of the theorems and controls reported
no axioms at all). Input SHA-256:
`06dcf69348fd6a119b44c66e7d0a6244984a5c43753cf13edf787ed9d8e9f28b`.
Both emitted inputs:
`fe643c60649c9a6ee9e02241ec712d331b38479a6e20ef1ccec8e4b294fbc5b0`.
Combined proof:
`a830c0128b707aad8b70c2f17923bb53f25cfce1aadb97fd91560da244305939`.

The controls include last tombstone, distinct keys, absent label,
separate unlabeled lookup, latest/absent continuation, restored
labeled/unlabeled/continuation lookup, exact restored scalar state,
visible current alias, hidden alias on clause entry, and entered
scalar state.

## Mutation sensitivity

Independently modify the Vesper source using each substitution
below. Check, emit and compile each modified generated unit.
Retain the definitions in `HandlerScopeControls` and just
the named *original* concrete theorem. It should fail to replay,
then replacing its expected observation with the changed result
proves the changed witness.

| Single source change | Original concrete theorem disproved | Changed observation |
|---|---|---|
| In `cap_in`, `if entry.key == key {` → `if entry.key == key && !entry.removed {` | `latest_tombstone` | `some (5,false,10)` |
| `self.caps.truncate(saved.caps_len);` → `self.caps.truncate(self.caps.len());` | `restore_label` | `some (5,true,20)` |
| `self.clear_clause_aliases();` → `self.ca_start = 0;` | `clause_hides` | `some true` |
| In `cont`, `if entry.key == key {` → `if entry.key != key {` | `latest_cont` | `some (6,10,3)` |

Observed: all four actual modified sources checked, emitted,
and their generated Lean modules compiled; all four unchanged
concrete propositions were rejected as false by `decide`;
all four changed witnesses kernel-checked with only the three
standard axioms. This is concrete source mutation sensitivity,
not full symbolic mutation replay.
