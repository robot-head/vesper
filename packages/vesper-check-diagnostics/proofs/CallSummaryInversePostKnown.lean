import WritebackInversePostSmall
namespace Vesper
set_option maxHeartbeats 300000
set_option maxRecDepth 10000

-- Actual short-post result cannot be nonunknown. First rewrite with
-- the exact abstract cut equation proved over symbolic callback fields;
-- only then invoke the typed generic Option constructor lemma.
theorem post_small_known_impossible {c fuel i bound slot pm steps renewed fr p ret after out}
    (small : fuel<6)
    (run : writebackPost c fuel i bound slot pm steps renewed fr p=some (ret,after,out))
    (known : ret.kind≠5) : False := by
  generalize postRead : pred_of c.a (Vesper.after c.a pm.ty)=post
  by_cases malformed:post.state=2
  · rw [post_small_malformed_result c fuel i bound slot pm steps renewed fr p post postRead malformed] at run
    by_cases enough:2≤fuel
    · rw [if_pos enough] at run
      exact returned_unknown_impossible run known
    · rw [if_neg enough] at run
      exact option_none_some_false (α:=Val×Prover×Frame) (a:=(ret,after,out)) run
  · by_cases present:post.state=1
    · generalize guardRead : assume_pred c.a p fr.reach post renewed c.old=guard
      obtain ⟨ok,q⟩:=guard
      rw [post_small_present_none c fuel i bound slot pm steps renewed fr p post ok q postRead present guardRead small] at run
      exact option_none_some_false (α:=Val×Prover×Frame) (a:=(ret,after,out)) run
    · rw [post_small_absent_none c fuel i bound slot pm steps renewed fr p post postRead present malformed small] at run
      exact option_none_some_false (α:=Val×Prover×Frame) (a:=(ret,after,out)) run
#print axioms post_small_known_impossible

theorem post_known_inverse {c fuel i bound slot pm steps renewed fr p ret after out}
    (run : writebackPost c fuel i bound slot pm steps renewed fr p=some (ret,after,out))
    (known : ret.kind≠5) :
    ∃ n p3, fuel=n+6 ∧ PostPass c pm fr renewed p p3 ∧
      writebackInvariant c n i bound slot steps renewed fr p3=some (ret,after,out) := by
  have enough:6≤fuel:=by
    by_cases en:6≤fuel
    · exact en
    · exact False.elim (post_small_known_impossible (by omega) run known)
  let n:=fuel-6
  have feq:fuel=n+6:=by omega
  generalize hp : pred_of c.a (Vesper.after c.a pm.ty)=post
  rw [feq] at run
  change «$block_apply_function_202$fuel» (m:=Option) (n+6) i bound c.count c.old c.moved c.params c.passed pm steps slot renewed c.a c.e c.f fr c.owner p=some (ret,after,out) at run
  by_cases malformed:post.state=2
  · have fuelEq:n+6=(n+4)+2:=by omega
    rw [fuelEq,writeback_bad_post_refuses c (n+4) i bound slot pm steps renewed fr p post hp malformed] at run
    exact False.elim (returned_unknown_impossible run known)
  · by_cases present:post.state=1
    · have fuelEq:n+6=(n+3)+3:=by omega
      rw [fuelEq,writeback_good_post_dispatch c (n+3) i bound slot pm steps renewed fr p post hp present] at run
      generalize guardRead : assume_pred c.a p fr.reach post renewed c.old=guard
      obtain ⟨ok,p3⟩:=guard
      cases ok
      · rw [writeback_post_guard_refuses c n i bound slot steps renewed fr p p3 post guardRead] at run
        exact False.elim (returned_unknown_impossible run known)
      · rw [writeback_post_guard_pass c n i bound slot steps renewed fr p p3 post guardRead] at run
        exact ⟨n,p3,feq,.present hp present guardRead,run⟩
    · rw [actual_no_predicate_dispatch c n i bound slot pm steps renewed fr p post hp present malformed] at run
      exact ⟨n,p,feq,.absent hp present malformed,run⟩
#print axioms post_known_inverse

end Vesper
