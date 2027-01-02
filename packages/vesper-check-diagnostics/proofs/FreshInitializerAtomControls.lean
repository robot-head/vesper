import Atom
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

theorem observed_wire_prefix : observeAtomState («fresh$fuel» (m:=Option) controlFuel sampleCtx 1 8) =
    some #[1,15,100,2,1,3,16,18,20,22,24,26,28,30] := by decide +kernel
#print axioms observed_wire_prefix

theorem observed_wire_bool : observeAtomState («fresh$fuel» (m:=Option) controlFuel sampleCtx 0 1) =
    some #[1,8,100,2,0,3,16] := by decide +kernel
#print axioms observed_wire_bool

theorem observed_wire_capacity_failure : observeAtomState («fresh$fuel» (m:=Option) controlFuel exhaustedCtx 1 8) =
    some #[0,7,14,2] := by decide +kernel
#print axioms observed_wire_capacity_failure

theorem observed_wire_wrap_failure : observeAtomState («fresh$fuel» (m:=Option) controlFuel wrapCtx 1 8) =
    some #[0,18446744073709551612,18446744073709551615,2] := by decide +kernel
#print axioms observed_wire_wrap_failure

theorem observed_wire_malformed_bool : observeAtomState («fresh$fuel» (m:=Option) controlFuel sampleCtx 0 2) =
    some #[0,7,100,2] := by decide +kernel
#print axioms observed_wire_malformed_bool

theorem observed_wire_zero : observeAtomState («fresh$fuel» (m:=Option) controlFuel sampleCtx 1 0) =
    some #[0,7,100,2] := by decide +kernel
#print axioms observed_wire_zero
end Vesper
