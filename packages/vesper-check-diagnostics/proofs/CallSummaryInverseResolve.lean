import WritebackInversePostKnown
namespace Vesper
set_option maxHeartbeats 600000
set_option maxRecDepth 16000

-- Resolve the actual AST argument, lexical root+slot, and actual
-- evaluated fresh descriptor. Missing extractor/lookup fuel or an
-- unknown fresh value cannot yield a nonunknown whole-call return.
theorem resolve_known_inverse {c fuel i bound pm arg fr p ret after out}
    (run : writebackResolve c fuel i bound pm arg fr p=some (ret,after,out))
    (known : ret.kind≠5) :
    ∃ n root steps slot renewed p1,
      fuel=n+1 ∧ «place_root$fuel» (m:=Option) n c.a arg.expr #[]=some (root,steps) ∧
      «lookup$fuel» (m:=Option) n fr.locals root=some slot ∧
      fresh_typed c.a p (before c.a pm.ty) 0=(renewed,p1) ∧ renewed.kind≠5 ∧
      writebackGuards c n i bound slot pm steps renewed fr p1=some (ret,after,out) := by
  cases fuel with
  | zero => simp [writebackResolve,«$block_apply_function_193$fuel»] at run
  | succ n =>
    cases hr : «place_root$fuel» (m:=Option) n c.a arg.expr #[] with
    | none =>
      simp only [writebackResolve,«$block_apply_function_193$fuel»] at run
      rw [show Array.emptyWithCapacity 0=(#[] : Array Step) from rfl,hr] at run
      contradiction
    | some pair =>
      obtain ⟨root,steps⟩:=pair
      cases hl : «lookup$fuel» (m:=Option) n fr.locals root with
      | none =>
        simp only [writebackResolve,«$block_apply_function_193$fuel»] at run
        rw [show Array.emptyWithCapacity 0=(#[] : Array Step) from rfl,hr] at run
        change (do let idx ← «lookup$fuel» (m:=Option) n fr.locals root; _) = _ at run
        rw [hl] at run
        contradiction
      | some slot =>
        cases hf : fresh_typed c.a p (before c.a pm.ty) 0 with
        | mk renewed p1 =>
          by_cases hu:renewed.kind=5
          · simp only [writebackResolve,«$block_apply_function_193$fuel»] at run
            rw [show Array.emptyWithCapacity 0=(#[] : Array Step) from rfl,hr] at run
            change (do let idx ← «lookup$fuel» (m:=Option) n fr.locals root; _) = _ at run
            rw [hl,hf] at run
            change (if renewed.kind == 5 then _ else _) = _ at run
            rw [hu] at run
            rcases n with _ | ⟨_ | ⟨_ | n⟩⟩
            all_goals simp [«$block_apply_function_197$fuel»,«$block_apply_function_199$fuel»,«$block_apply_function_200$fuel»] at run
            all_goals exact False.elim (known (by rw [←run.1] <;> rfl))
          · rw [show n+1=Nat.succ n from rfl,writeback_root_resolution c n i bound slot pm arg root steps renewed fr p p1 hr hl hf hu] at run
            exact ⟨n,root,steps,slot,renewed,p1,rfl,hr,hl,rfl,hu,run⟩
#print axioms resolve_known_inverse

-- All original source writable branch values are reconstructed by the
-- actual sequence of known-result cut inverses. PublicationFacts'
-- exact successful guard/metadata fields are derived, not assumed.
theorem writable_resolve_publication {c fuel i bound pm arg fr p ret after out}
    (run : writebackResolve c fuel i bound pm arg fr p=some (ret,after,out))
    (known : ret.kind≠5)
    (inRange : i<bound) (parameter : c.params[i.toNat]?=some pm)
    (argument : c.passed[i.toNat]?=some arg) (notErased : erased c.a pm.ty=false)
    (mode : pm.pass=1 ∨ pm.pass=3) :
    ∃ n, ∃ f : PublicationFacts c n i bound fr p,
      fuel=n+23 ∧ writebackLoop c n (i+1) bound f.frame f.state=some (ret,after,out) := by
  obtain ⟨resolveFuel,root,steps,slot,renewed,p1,rf,rootRead,slotRead,freshRead,freshKnown,fieldsRun⟩:=
    resolve_known_inverse run known
  obtain ⟨fieldsFuel,p2,ff,fieldRead,postRun⟩:=fields_known_inverse fieldsRun known
  obtain ⟨postFuel,p3,pf,postRead,invariantRun⟩:=post_known_inverse postRun known
  obtain ⟨holderFuel,p4,inf,invariantRead,holderRun⟩:=invariant_known_inverse invariantRun known
  obtain ⟨n,holder,whole,p5,owed,hf,holderRead,updateRead,updateKnown,owedRead,next⟩:=
    holder_known_inverse pm.pass root holderRun known
  have wholeFuel : fuel=n+23:=by omega
  have resolveEq : resolveFuel=n+22:=by omega
  rw [resolveEq] at rootRead slotRead
  exact ⟨n,⟨pm,arg,root,steps,slot,renewed,whole,holder,owed,p1,p2,p3,p4,p5,
    inRange,parameter,argument,notErased,mode,rootRead,slotRead,freshRead,freshKnown,
    fieldRead,postRead,invariantRead,holderRead,updateRead,updateKnown,owedRead⟩,
    wholeFuel,next⟩
#print axioms writable_resolve_publication

end Vesper
