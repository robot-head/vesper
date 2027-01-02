# Direct source metadata mutation replay

Each mutation below replaces exactly one indicated source fragment in the complete finite Replay.ves, using an independent scratch copy of the unmodified replay. The original expected records stay unchanged. Check and build each mutation with the official bootstrap-vesper-4 compiler, `vesper build Replay.ves --no-opt -o replay`. The executable's expected nonzero exit identifies the first discrepant observed case. These are finite source projection mutations, not compiler rejection tests.

## Mutation 1: decoy equal content

Original:
```vesper
Option::Some(f)=>Option::Some(DeclSelection{at,f}),
```

Replacement:
```vesper
Option::Some(f)=>Option::Some(DeclSelection{at,f:FnNode{name:f.name,fip:f.fip,generics:f.generics,params:1,result:f.result,effects:f.effects,body:f.body,start:f.start,end:f.end}}),
```

Expected exit: 100.

## Mutation 2: param zero from one

Original:
```vesper
let pm0id=list_at(in a.core,target.f.params,0);
```

Replacement:
```vesper
let pm0id=list_at(in a.core,target.f.params,1);
```

Expected exit: 100.

## Mutation 3: arg zero from one

Original:
```vesper
let ar0id=list_at(in a.core,call.c,0);
```

Replacement:
```vesper
let ar0id=list_at(in a.core,call.c,1);
```

Expected exit: 100.

## Mutation 4: caller stmt ordinal zero

Original:
```vesper
stmt_ordinal=j;stmt_raw=raw;
```

Replacement:
```vesper
stmt_ordinal=0;stmt_raw=raw;
```

Expected exit: 101.

## Mutation 5: cross post first

Original:
```vesper
project_metadata(in a.core,0,site.pm0,site.pm1)
```

Replacement:
```vesper
project_metadata(in a.core,0,site.pm1,site.pm0)
```

Expected exit: 100.

## Mutation 6: wrong target name

Original:
```vesper
if f.name == callee.a {
```

Replacement:
```vesper
if f.name != callee.a {
```

Expected exit: 100.

## Mutation 7: arg read uses type list

Original:
```vesper
a.args.try_get(widen_u64(list_at(in a.core,e.c,i)))
```

Replacement:
```vesper
a.args.try_get(widen_u64(list_at(in a.core,e.b,i)))
```

Expected exit: 101.


## Focused kernel replay

For the equal-content declaration-list decoy mutation and the caller statement ordinal mutation, instead apply the corresponding replacement to the finite source core Declaration.ves. Work in two independent scratch directories. Normally emit Declaration.lean, add the same reversible Shape Nonempty type-only instance described in [DeclarationSourceProof.md](DeclarationSourceProof.md), and compile that generated module and the unmodified DeclarationData.lean with Lean 4.37.1 trust 0. The expected raw generated SHA-256 before the typing-only insertion is:

- Equal-content decoy: `d48492eb081b1cfa16aa81c1960f62346f1e92b7e9f1599d045b82322bd30d60`.
- Caller ordinal: `84d14ac8dc5e3914cd7f6d052c2ae79d814ae8df1e261b5b25e1f15cb7abfd9b`.

Save the corresponding exact theorem source as MutProof.lean with its final newline and compile it with `lean --trust=0 -o MutProof.olean MutProof.lean` in the same scratch import root. Each proof checks one actual changed full direct-site result and excludes the original result. Only standard axioms are expected.

### Equal-content decoy

```lean
import DeclarationData
open Vesper MetadataReplay
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def changed : DirectSite :=
  let f := { site0.target.f with params := 1 }
  { site0 with target := ⟨site0.target.at,f⟩ }
theorem mutant_result : «direct_site$fuel» (m:=Option) 998 decl0=some (some changed) := by rfl
#print axioms mutant_result
theorem original_rejected : «direct_site$fuel» (m:=Option) 998 decl0≠some (some site0) := by
  rw [mutant_result]
  intro h
  have ht := congrArg (fun s : DirectSite=>s.target.f.params) (Option.some.inj (Option.some.inj h))
  exact (by decide : (1:UInt32)≠7) ht
#print axioms original_rejected
```

### Caller ordinal

```lean
import DeclarationData
open Vesper MetadataReplay
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def changed : DirectSite := { site1 with stmt_ordinal := 0 }
theorem mutant_result : «direct_site$fuel» (m:=Option) 998 decl1=some (some changed) := by rfl
#print axioms mutant_result
theorem original_rejected : «direct_site$fuel» (m:=Option) 998 decl1≠some (some site1) := by
  rw [mutant_result]
  intro h
  have ht := congrArg (fun s : DirectSite=>s.stmt_ordinal) (Option.some.inj (Option.some.inj h))
  exact (by decide : (0:UInt64)≠2) ht
#print axioms original_rejected
```
