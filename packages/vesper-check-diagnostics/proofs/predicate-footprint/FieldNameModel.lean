import AssumePredCommon
namespace Vesper
set_option maxRecDepth 16000

-- Read-only field metadata fact: each row is the actual FieldNode table row
-- and its predicate query result. This finite accumulator is not itself the
-- emitted field_decl loop. A later source cutpoint certificate must establish
-- exact row order/index and actual refined_type/refined_option query outcomes.
structure FieldQueryRow where
  field : FieldNode
  refined : Bool
structure FieldCounts where
  count : Nat
  refined : Nat
  declared : UInt32

def countFieldRow (label : UInt32) (c : FieldCounts) (r : FieldQueryRow) : FieldCounts :=
  if r.field.name=label then
    ⟨c.count+1,c.refined+(if r.refined then 1 else 0),r.field.ty⟩
  else c

def scanFieldRows (label : UInt32) (rows : List FieldQueryRow) (c : FieldCounts) : FieldCounts :=
  rows.foldl (countFieldRow label) c

def matchingFieldRows (label : UInt32) (rows : List FieldQueryRow) : List FieldQueryRow :=
  rows.filter (fun r=>r.field.name==label)
def refiningFieldRows (label : UInt32) (rows : List FieldQueryRow) : List FieldQueryRow :=
  rows.filter (fun r=>r.field.name==label && r.refined)

theorem scan_count (label : UInt32) (rows : List FieldQueryRow) (c : FieldCounts) :
    (scanFieldRows label rows c).count=c.count+(matchingFieldRows label rows).length := by
  induction rows generalizing c with
  | nil => rfl
  | cons r rs ih =>
    simp only [scanFieldRows,List.foldl_cons]
    change (scanFieldRows label rs (countFieldRow label c r)).count=_
    rw [ih]
    by_cases hm : r.field.name=label
    · simp [countFieldRow,matchingFieldRows,hm]; omega
    · simp [countFieldRow,matchingFieldRows,hm]

theorem scan_refined_count (label : UInt32) (rows : List FieldQueryRow) (c : FieldCounts) :
    (scanFieldRows label rows c).refined=c.refined+(refiningFieldRows label rows).length := by
  induction rows generalizing c with
  | nil => rfl
  | cons r rs ih =>
    simp only [scanFieldRows,List.foldl_cons]
    change (scanFieldRows label rs (countFieldRow label c r)).refined=_
    rw [ih]
    by_cases hm : r.field.name=label <;> cases hr : r.refined <;>
      simp [countFieldRow,refiningFieldRows,hm,hr] <;> omega

-- When no matching row remains, provenance of the last declared type is
-- retained. With one matching row, its type (not a guessed nominal ID)
-- becomes the actual scan accumulator's declared value.
theorem scan_no_match_last (label : UInt32) (rows : List FieldQueryRow) (c : FieldCounts)
    (h : matchingFieldRows label rows=[]) :
    (scanFieldRows label rows c).declared=c.declared := by
  induction rows generalizing c with
  | nil => rfl
  | cons r rs ih =>
    by_cases hm : r.field.name=label
    · simp [matchingFieldRows,hm] at h
    · have hr : matchingFieldRows label rs=[] := by simpa [matchingFieldRows,hm] using h
      have hs : countFieldRow label c r=c := by simp [countFieldRow,hm]
      change (scanFieldRows label rs (countFieldRow label c r)).declared=_
      rw [hs]
      exact ih c hr

theorem scan_unique_last (label : UInt32) (rows : List FieldQueryRow) (c : FieldCounts)
    (r : FieldQueryRow) (h : matchingFieldRows label rows=[r]) :
    (scanFieldRows label rows c).declared=r.field.ty := by
  induction rows generalizing c with
  | nil => simp [matchingFieldRows] at h
  | cons x xs ih =>
    by_cases hm : x.field.name=label
    · have pair : x=r ∧ matchingFieldRows label xs=[] := by
        simpa [matchingFieldRows,hm] using h
      have hs : (countFieldRow label c x).declared=x.field.ty := by simp [countFieldRow,hm]
      change (scanFieldRows label xs (countFieldRow label c x)).declared=_
      rw [scan_no_match_last label xs _ pair.2,hs,pair.1]
    · have hr : matchingFieldRows label xs=[r] := by simpa [matchingFieldRows,hm] using h
      change (scanFieldRows label xs (countFieldRow label c x)).declared=_
      exact ih (countFieldRow label c x) hr

def classifyFieldCounts (c : FieldCounts) : FieldDecl :=
  if c.refined=0 then .FieldPlain else
    if c.count=1 then .FieldDeclared c.declared else .FieldAmbiguous

-- Actual source guard order: no refined matching names means plain even if
-- several plain fields share a name; any refined and multiple matches
-- means ambiguous, never choose an arbitrary declared type.
theorem scan_plain (label : UInt32) (rows : List FieldQueryRow)
    (h : refiningFieldRows label rows=[]) :
    classifyFieldCounts (scanFieldRows label rows ⟨0,0,4294967295⟩)=.FieldPlain := by
  simp [classifyFieldCounts,scan_refined_count,h]

theorem scan_unique_refinement (label : UInt32) (rows : List FieldQueryRow) (r : FieldQueryRow)
    (h : matchingFieldRows label rows=[r]) (hr : (refiningFieldRows label rows).length>0) :
    classifyFieldCounts (scanFieldRows label rows ⟨0,0,4294967295⟩)=.FieldDeclared r.field.ty := by
  have hc := scan_count label rows ⟨0,0,4294967295⟩
  have hf := scan_refined_count label rows ⟨0,0,4294967295⟩
  have hd := scan_unique_last label rows ⟨0,0,4294967295⟩ r h
  simp [classifyFieldCounts,hc,hf,h,hd,show (refiningFieldRows label rows).length≠0 by omega]

theorem scan_ambiguous (label : UInt32) (rows : List FieldQueryRow)
    (hm : (matchingFieldRows label rows).length>1)
    (hr : (refiningFieldRows label rows).length>0) :
    classifyFieldCounts (scanFieldRows label rows ⟨0,0,4294967295⟩)=.FieldAmbiguous := by
  have hc := scan_count label rows ⟨0,0,4294967295⟩
  have hf := scan_refined_count label rows ⟨0,0,4294967295⟩
  simp [classifyFieldCounts,hc,hf,show (refiningFieldRows label rows).length≠0 by omega,
    show (matchingFieldRows label rows).length≠1 by omega]

end Vesper
#print axioms Vesper.scan_count
#print axioms Vesper.scan_refined_count
#print axioms Vesper.scan_no_match_last
#print axioms Vesper.scan_unique_last
#print axioms Vesper.scan_plain
#print axioms Vesper.scan_unique_refinement
#print axioms Vesper.scan_ambiguous
