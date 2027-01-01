import AtomicMut15
namespace Vesper
set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def controlFuel : Nat := 512

def observeAtomState (o : Option (Option Term × Context)) : Option (Array UInt64) :=
  o.map fun (t,c) =>
    match t with
    | Option.none => #[0,c.next,c.g.inputs,c.falsity]
    | some val => #[1,c.next,c.g.inputs,c.falsity,val.kind,val.defined] ++ val.bits

private def sampleCtx : Context := ⟨⟨100⟩,7,2⟩
private def exhaustedCtx : Context := ⟨⟨14⟩,7,2⟩
private def wrapCtx : Context := ⟨⟨18446744073709551615⟩,18446744073709551612,2⟩

theorem atomic_mutation_15_exact : observeAtomState («fresh$fuel» (m:=Option) controlFuel sampleCtx 1 8) = some #[1,15,100,2,1,3,16,16,16,16,16,16,16,16] := by decide +kernel
#print axioms atomic_mutation_15_exact
theorem atomic_mutation_15_differs : observeAtomState («fresh$fuel» (m:=Option) controlFuel sampleCtx 1 8) ≠ some #[1,15,100,2,1,3,16,18,20,22,24,26,28,30] := by decide +kernel
#print axioms atomic_mutation_15_differs
end Vesper
