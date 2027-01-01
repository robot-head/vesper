import SoundAdmission
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace Vesper.CanonicalProjection
open Vesper
open Vesper.CanonicalPermutation

abbrev FullResult := FullSoundCk × Array UInt32 × Array UInt32 × Array UInt32 × Array UInt32
structure FullArgs where
  hi : UInt64
  lo : UInt64
  outside : Array UInt32
  parents : SoundTailIds
  reborrows : Array UInt32
  selectors : Array UInt64
  shared : Array UInt32
  writes : Array UInt32
  uses : NameUses

theorem full_outer_enter (k bound pi : UInt64) (param : ParamSig) (ck : FullSoundCk) (out : FullResult) (ctx : FullArgs) (mixed : Bool)
    (p : Projections) (f : Nat) (lt : k < bound)
    (h : «$block_full_projections_sound_5$fuel» (m := Option) f k bound pi bound mixed param ck ctx.hi ctx.lo ctx.outside ctx.parents p ctx.reborrows ctx.selectors ctx.shared ctx.writes ctx.uses = some (true,out)) :
    ∃ g < f, ∃ chosen : Bool, ∃ newck : FullSoundCk, ∃ path : Array UInt32,
      path = admissionPath p pi k.toNat ∧
      «$block_full_projections_sound_28$fuel» (m := Option) g 0 k k bound pi bound chosen param path newck ctx.hi ctx.lo ctx.outside ctx.parents p ctx.reborrows ctx.selectors ctx.shared ctx.writes ctx.uses = some (true,out) := by
  cases f with
  | zero => simp [«$block_full_projections_sound_5$fuel»,VesperDiverge.diverge] at h
  | succ f =>
    rw [«$block_full_projections_sound_5$fuel»] at h
    simp only [lt,decide_true,ite_true] at h
    cases f with
    | zero => simp [«$block_full_projections_sound_6$fuel»,VesperDiverge.diverge] at h
    | succ f =>
      rw [«$block_full_projections_sound_6$fuel»] at h
      -- First reduce both pass branches to the same block10.
      have go : ∃ g < f+2, ∃ chosen : Bool,
        «$block_full_projections_sound_10$fuel» (m := Option) g k bound pi bound chosen k param ck ctx.hi ctx.lo ctx.outside ctx.parents p ctx.reborrows ctx.selectors ctx.shared ctx.writes ctx.uses = some (true,out) := by
        change (if path_pass p pi k != param.pass then _ else _) = _ at h
        split at h
        · cases f with
          | zero => simp [«$block_full_projections_sound_8$fuel»,VesperDiverge.diverge] at h
          | succ f =>
            rw [«$block_full_projections_sound_8$fuel»] at h
            change (if param.pass != 1 then _ else _) = _ at h
            split at h
            · cases f <;> simp [«$block_full_projections_sound_11$fuel»,VesperDiverge.diverge] at h
              rename_i f
              cases f <;> simp [«$block_full_projections_sound_13$fuel»,«$block_full_projections_sound_14$fuel»,VesperDiverge.diverge] at h
              rename_i f
              cases f <;> simp [] at h
            · cases f with
              | zero => simp [«$block_full_projections_sound_12$fuel»,VesperDiverge.diverge] at h
              | succ f =>
                rw [«$block_full_projections_sound_12$fuel»] at h
                cases f with
                | zero => simp [«$block_full_projections_sound_13$fuel»,VesperDiverge.diverge] at h
                | succ f =>
                  rw [«$block_full_projections_sound_13$fuel»] at h
                  change (if path_pass p pi k != 0 then _ else _) = _ at h
                  split at h
                  · cases f <;> simp [«$block_full_projections_sound_14$fuel»,VesperDiverge.diverge] at h
                  · cases f with
                    | zero => simp [«$block_full_projections_sound_15$fuel»,VesperDiverge.diverge] at h
                    | succ f =>
                      rw [«$block_full_projections_sound_15$fuel»] at h
                      cases f with
                      | zero => simp [«$block_full_projections_sound_16$fuel»,VesperDiverge.diverge] at h
                      | succ f =>
                        rw [«$block_full_projections_sound_16$fuel»] at h
                        exact ⟨f,by omega,true,h⟩
        · cases f with
          | zero => simp [«$block_full_projections_sound_9$fuel»,VesperDiverge.diverge] at h
          | succ f =>
            rw [«$block_full_projections_sound_9$fuel»] at h
            exact ⟨f,by omega,mixed,h⟩
      obtain ⟨g,hg,chosen,hgcall⟩ := go
      cases g with
      | zero => simp [«$block_full_projections_sound_10$fuel»,VesperDiverge.diverge] at hgcall
      | succ g =>
        rw [«$block_full_projections_sound_10$fuel»] at hgcall
        cases hp : «declared_path$fuel» (m := Option) g p pi k with
        | none => simp [hp] at hgcall
        | some path =>
          simp only [hp] at hgcall
          change (if path.size.toUInt64 == 0 then _ else _) = _ at hgcall
          have pathEq : path = admissionPath p pi k.toNat := by
            simpa [admissionPath] using admission_path_success p pi k path g hp
          have next : ∃ t < g+1, ∃ newck : FullSoundCk,
            «$block_full_projections_sound_26$fuel» (m := Option) t k bound pi bound chosen k param path newck ctx.hi ctx.lo ctx.outside ctx.parents p ctx.reborrows ctx.selectors ctx.shared ctx.writes ctx.uses = some (true,out) := by
            split at hgcall
            · cases g <;> simp [«$block_full_projections_sound_18$fuel»,VesperDiverge.diverge] at hgcall
              rename_i g
              cases g <;> simp [«$block_full_projections_sound_20$fuel»,«$block_full_projections_sound_24$fuel»,VesperDiverge.diverge] at hgcall
              rename_i g
              cases g <;> simp [] at hgcall
            · cases g with
              | zero => simp [«$block_full_projections_sound_19$fuel»,VesperDiverge.diverge] at hgcall
              | succ g =>
                rw [«$block_full_projections_sound_19$fuel»] at hgcall
                cases hf : «full_field_path$fuel» (m := Option) g ck param.ty path with
                | none => simp [hf] at hgcall
                | some result =>
                  rcases result with ⟨ty,newck⟩
                  simp only [hf] at hgcall
                  change (if «Option::is_none» ty then _ else _) = _ at hgcall
                  have through : ∃ t < g+1, ∃ reject : Bool,
                    «$block_full_projections_sound_23$fuel» (m := Option) t k bound pi bound chosen k param path newck ctx.hi ctx.lo ctx.outside ctx.parents p ctx.reborrows ctx.selectors ctx.shared ctx.writes ctx.uses reject = some (true,out) := by
                    split at hgcall
                    · cases g with
                      | zero => simp [«$block_full_projections_sound_21$fuel»,VesperDiverge.diverge] at hgcall
                      | succ g =>
                        rw [«$block_full_projections_sound_21$fuel»] at hgcall
                        cases hc : «full_column_path$fuel» (m := Option) g newck param.ty path with
                        | none => simp [hc] at hgcall
                        | some col =>
                          simp only [hc] at hgcall
                          change «$block_full_projections_sound_23$fuel» (m := Option) g k bound pi bound chosen k param path newck ctx.hi ctx.lo ctx.outside ctx.parents p ctx.reborrows ctx.selectors ctx.shared ctx.writes ctx.uses (!col) = _ at hgcall
                          exact ⟨g,by omega,!col,hgcall⟩
                    · cases g with
                      | zero => simp [«$block_full_projections_sound_22$fuel»,VesperDiverge.diverge] at hgcall
                      | succ g =>
                        rw [«$block_full_projections_sound_22$fuel»] at hgcall
                        exact ⟨g,by omega,false,hgcall⟩
                  obtain ⟨t,ht,reject,hcall⟩ := through
                  cases t with
                  | zero => simp [«$block_full_projections_sound_23$fuel»,VesperDiverge.diverge] at hcall
                  | succ t =>
                    rw [«$block_full_projections_sound_23$fuel»] at hcall
                    cases t with
                    | zero => simp [«$block_full_projections_sound_20$fuel»,VesperDiverge.diverge] at hcall
                    | succ t =>
                      rw [«$block_full_projections_sound_20$fuel»] at hcall
                      cases reject
                      · change «$block_full_projections_sound_25$fuel» (m := Option) t k bound pi bound chosen k param path newck ctx.hi ctx.lo ctx.outside ctx.parents p ctx.reborrows ctx.selectors ctx.shared ctx.writes ctx.uses = _ at hcall
                        cases t with
                        | zero => simp [«$block_full_projections_sound_25$fuel»,VesperDiverge.diverge] at hcall
                        | succ t =>
                          rw [«$block_full_projections_sound_25$fuel»] at hcall
                          exact ⟨t,by omega,newck,hcall⟩
                      · change «$block_full_projections_sound_24$fuel» (m := Option) t newck ctx.outside ctx.reborrows ctx.shared ctx.writes = _ at hcall
                        cases t <;> simp [«$block_full_projections_sound_24$fuel»,VesperDiverge.diverge] at hcall
          obtain ⟨t,ht,newck,hcall⟩ := next
          cases t with
          | zero => simp [«$block_full_projections_sound_26$fuel»,VesperDiverge.diverge] at hcall
          | succ t =>
            rw [«$block_full_projections_sound_26$fuel»] at hcall
            exact ⟨t,by omega,chosen,newck,path,pathEq,hcall⟩
end Vesper.CanonicalProjection
#print axioms Vesper.CanonicalProjection.full_outer_enter
