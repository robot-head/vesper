import DeclProducerComposition
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace Vesper.CanonicalProjection
open Vesper

abbrev DeclBranch := UInt8 × List UInt32
abbrev DeclEntry := UInt64 × UInt64 × List DeclBranch

def astBranch (a : Ast) (p : ParamNode) (modes : UInt64) (j : Nat) : DeclBranch :=
  (srcPass a p modes j,
    (List.range' 0 (srcLength a p j).toNat).map (srcSymbol a (srcPath a p j)))

def astBranches (a : Ast) (p : ParamNode) (modes : UInt64) (j n : Nat) : List DeclBranch :=
  (List.range' j n).map (astBranch a p modes)

def astEntry (a : Ast) (i : Nat) : Option DeclEntry :=
  let p := srcParam a i
  let count := declParamCount a i
  let modes := declModeCount a i
  if count == 0 then Option.none else
    some (UInt64.ofInt (Int.ofNat p.start.toNat), UInt64.ofInt (Int.ofNat p.end.toNat),
      astBranches a p modes 0 count.toNat)

def astEntries (a : Ast) (i n : Nat) : List DeclEntry :=
  (List.range' i n).filterMap (astEntry a)

def branchSyms (branches : List DeclBranch) : List UInt32 := branches.flatMap Prod.snd

def encodeBranchRows (offset : Nat) : List DeclBranch → List ProjPath
  | [] => []
  | b::bs => ⟨offset.toUInt64,b.2.length.toUInt64,b.1⟩ ::
      encodeBranchRows (offset+b.2.length) bs

def entryBranches (entries : List DeclEntry) : List DeclBranch := entries.flatMap (fun e => e.2.2)

def encodeParamRows (first : Nat) : List DeclEntry → List ProjParam
  | [] => []
  | e::es =>
    ⟨e.1,e.2.1,first.toUInt64,e.2.2.length.toUInt64⟩ ::
      encodeParamRows (first+e.2.2.length) es

theorem encode_branch_append (a b : List DeclBranch) (offset : Nat) :
    encodeBranchRows offset (a++b) =
      encodeBranchRows offset a ++ encodeBranchRows (offset+(branchSyms a).length) b := by
  induction a generalizing offset with
  | nil => simp [encodeBranchRows,branchSyms]
  | cons e es ih =>
    simp only [List.cons_append,encodeBranchRows,ih,List.cons.injEq,true_and,branchSyms,List.flatMap_cons,List.length_append]
    rw [Nat.add_assoc]

theorem encode_param_append (a b : List DeclEntry) (first : Nat) :
    encodeParamRows first (a++b) =
      encodeParamRows first a ++ encodeParamRows (first+(entryBranches a).length) b := by
  induction a generalizing first with
  | nil => simp [encodeParamRows,entryBranches]
  | cons e es ih =>
    simp only [List.cons_append,encodeParamRows,ih,List.cons.injEq,true_and,entryBranches,List.flatMap_cons,List.length_append]
    rw [Nat.add_assoc]

theorem branches_encoding (a : Ast) (p : ParamNode) (modes : UInt64) (j n : Nat) (d : DeclStorage) :
    let out := appendDeclaredPaths a p modes j n d
    let bs := astBranches a p modes j n
    out.params = d.params ∧
    out.paths.toList = d.paths.toList ++ encodeBranchRows d.syms.size bs ∧
    out.syms.toList = d.syms.toList ++ branchSyms bs := by
  induction n generalizing j d with
  | zero => simp [appendDeclaredPaths,astBranches,encodeBranchRows,branchSyms]
  | succ n ih =>
    let b := astBranch a p modes j
    let d' : DeclStorage := {d with
      paths := d.paths.push ⟨d.syms.size.toUInt64,srcLength a p j,srcPass a p modes j⟩,
      syms := appendDeclaredSymbols a (srcPath a p j) 0 (srcLength a p j).toNat d.syms}
    have hsym : d'.syms.toList = d.syms.toList ++ b.2 :=
      decl_symbols_order a (srcPath a p j) 0 (srcLength a p j).toNat d.syms
    have hsize : d'.syms.size = d.syms.size + b.2.length := by simpa using congrArg List.length hsym
    have blen : b.2.length.toUInt64 = srcLength a p j := by
      apply UInt64.toNat_inj.mp
      simp [b,astBranch]
    have hpath : d'.paths.toList = d.paths.toList ++ encodeBranchRows d.syms.size [b] := by
      simp [d',encodeBranchRows,b,astBranch]
    obtain ⟨hp,ht,hs⟩ := ih (j+1) d'
    change (appendDeclaredPaths a p modes (j+1) n d').params = _
      ∧ (appendDeclaredPaths a p modes (j+1) n d').paths.toList = _
      ∧ (appendDeclaredPaths a p modes (j+1) n d').syms.toList = _
    have bs : astBranches a p modes j (n+1) = [b] ++ astBranches a p modes (j+1) n := by
      simp [astBranches,List.range'_succ,b]
    rw [bs]
    refine ⟨hp,?_,?_⟩
    · rw [ht,hpath,hsize,encode_branch_append]
      simp [branchSyms,List.append_assoc]
    · rw [hs,hsym]
      simp [branchSyms,List.append_assoc]

theorem add_param_encoding (a : Ast) (i : Nat) (d : DeclStorage)
    (count : declParamCount a i ≠ 0) :
    let out := addDeclParam a i d
    let es := (astEntry a i).toList
    out.params.toList = d.params.toList ++ encodeParamRows d.paths.size es ∧
    out.paths.toList = d.paths.toList ++ encodeBranchRows d.syms.size (entryBranches es) ∧
    out.syms.toList = d.syms.toList ++ branchSyms (entryBranches es) := by
  let p := srcParam a i
  let modes := declModeCount a i
  let bs := astBranches a p modes 0 (declParamCount a i).toNat
  let d' : DeclStorage := ⟨d.params.push ⟨UInt64.ofInt (Int.ofNat p.start.toNat),UInt64.ofInt (Int.ofNat p.end.toNat),d.paths.size.toUInt64,declParamCount a i⟩,d.paths,d.syms⟩
  obtain ⟨hp,ht,hs⟩ := branches_encoding a p modes 0 (declParamCount a i).toNat d'
  have blen : bs.length.toUInt64 = declParamCount a i := by
    apply UInt64.toNat_inj.mp
    simp [bs,astBranches]
  have he : (astEntry a i).toList =
      [(UInt64.ofInt (Int.ofNat p.start.toNat),UInt64.ofInt (Int.ofNat p.end.toNat),bs)] := by
    simp [astEntry,count,p,modes,bs]
  rw [he]
  change (appendDeclaredPaths a p modes 0 (declParamCount a i).toNat d').params.toList = _
      ∧ (appendDeclaredPaths a p modes 0 (declParamCount a i).toNat d').paths.toList = _
      ∧ (appendDeclaredPaths a p modes 0 (declParamCount a i).toNat d').syms.toList = _
  rw [hp,ht,hs]
  simp [d',encodeParamRows,entryBranches,blen,bs]

theorem declaration_fold_encoding (a : Ast) (i n : Nat) (d out : DeclStorage)
    (h : declFold a i n d = (true,out)) :
    let es := astEntries a i n
    out.params.toList = d.params.toList ++ encodeParamRows d.paths.size es ∧
    out.paths.toList = d.paths.toList ++ encodeBranchRows d.syms.size (entryBranches es) ∧
    out.syms.toList = d.syms.toList ++ branchSyms (entryBranches es) := by
  induction n generalizing i d with
  | zero =>
    have eq : d = out := by simpa [declFold] using h
    simp [eq,astEntries,encodeParamRows,encodeBranchRows,entryBranches,branchSyms]
  | succ n ih =>
    let count := declParamCount a i
    let modes := declModeCount a i
    have es : astEntries a i (n+1) = (astEntry a i).toList ++ astEntries a (i+1) n := by
      unfold astEntries
      rw [List.range'_succ]
      cases h1 : astEntry a i <;> simp [h1]
    rw [es]
    by_cases hc : count = 0
    · have he : (astEntry a i).toList = [] := by simp [astEntry,count,hc]
      rw [he]
      exact ih (i+1) d (by simpa [declFold,count,hc] using h)
    · by_cases hb : (modes != 0 && modes != count) = true
      · simp [declFold,count,modes,hc,hb] at h
      · have hb' : (modes != 0 && modes != count) = false := by
          cases hv : (modes != 0 && modes != count)
          · rfl
          · exact False.elim (hb hv)
        let mid := addDeclParam a i d
        have hm : declFold a (i+1) n mid = (true,out) := by
          simpa [declFold,count,modes,hc,hb',mid] using h
        obtain ⟨p1,t1,s1⟩ := add_param_encoding a i d hc
        obtain ⟨p2,t2,s2⟩ := ih (i+1) mid hm
        have psize : mid.paths.size = d.paths.size + (entryBranches (astEntry a i).toList).length := by
          have len := congrArg List.length t1
          have encode_len : ∀ (bs : List DeclBranch) (offset : Nat), (encodeBranchRows offset bs).length = bs.length := by
            intro bs
            induction bs with
            | nil => simp [encodeBranchRows]
            | cons b bs ih => intro offset; simp [encodeBranchRows,ih]
          simpa [mid,encode_len] using len
        have ssize : mid.syms.size = d.syms.size + (branchSyms (entryBranches (astEntry a i).toList)).length := by
          simpa [mid] using congrArg List.length s1
        refine ⟨?_,?_,?_⟩
        · rw [p2,show mid.params.toList = d.params.toList ++ encodeParamRows d.paths.size (astEntry a i).toList from p1,
            psize,encode_param_append]
          simp [List.append_assoc]
        · rw [t2,show mid.paths.toList = d.paths.toList ++ encodeBranchRows d.syms.size (entryBranches (astEntry a i).toList) from t1,ssize]
          simp [entryBranches,encode_branch_append,List.append_assoc]
        · rw [s2,show mid.syms.toList = d.syms.toList ++ branchSyms (entryBranches (astEntry a i).toList) from s1]
          simp [entryBranches,branchSyms,List.append_assoc]

theorem complete_decl_encoding (ck : Ck) (a : Ast) (direct : DirectRows)
    (valid : (completeProducer ck a direct).valid = true) :
    let es := astEntries a 0 a.params.items.size
    let p := completeProducer ck a direct
    p.params.toList = encodeParamRows 0 es ∧
    p.paths.toList = encodeBranchRows 0 (entryBranches es) ∧
    p.syms.toList = branchSyms (entryBranches es) := by
  rcases h : declFold a 0 a.params.items.size emptyDecl with ⟨ok,d⟩
  cases ok
  · simp [completeProducer,h,declaredProjection] at valid
  · obtain ⟨hp,ht,hs⟩ := declaration_fold_encoding a 0 a.params.items.size emptyDecl d h
    obtain ⟨p,t,s⟩ := complete_storage ck a direct
    simp only [h] at p t s
    simp [p,t,s,hp,ht,hs,emptyDecl]

end Vesper.CanonicalProjection
#print axioms Vesper.CanonicalProjection.encode_branch_append
#print axioms Vesper.CanonicalProjection.encode_param_append
#print axioms Vesper.CanonicalProjection.branches_encoding
#print axioms Vesper.CanonicalProjection.add_param_encoding
#print axioms Vesper.CanonicalProjection.declaration_fold_encoding
#print axioms Vesper.CanonicalProjection.complete_decl_encoding
