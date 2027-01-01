import ModeStream
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace Vesper.CanonicalProjection
open Vesper

structure DeclStorage where
  params : Array ProjParam
  paths : Array ProjPath
  syms : Array UInt32

def emptyDecl : DeclStorage := ⟨#[],#[],#[]⟩

def declaredProjection (d : DeclStorage) (valid : Bool) : Projections :=
  ⟨d.params,d.paths,d.syms,valid,#[]⟩

def srcParam (a : Ast) (i : Nat) : ParamNode :=
  «Arena::get_or» a.params (idx_from_raw (UInt32.ofInt (Int.ofNat i.toUInt64.toNat)))
    (ParamNode.mk none 0 0 0 none 0 0)

def srcPath (a : Ast) (p : ParamNode) (j : Nat) : UInt32 :=
  list_at a p.projections j.toUInt64

def srcLength (a : Ast) (p : ParamNode) (j : Nat) : UInt64 :=
  list_len a (srcPath a p j)

def srcPass (a : Ast) (p : ParamNode) (modeCount : UInt64) (j : Nat) : UInt8 :=
  if modeCount == 0 then p.pass
  else UInt8.ofInt (Int.ofNat (list_at a p.projection_passes j.toUInt64).toNat)

def srcSymbol (a : Ast) (path : UInt32) (k : Nat) : UInt32 :=
  (name_text a (list_at a path k.toUInt64)).symbol

def appendDeclaredSymbols (a : Ast) (path : UInt32) (k : Nat) :
    Nat → Array UInt32 → Array UInt32
  | 0,syms => syms
  | n+1,syms => appendDeclaredSymbols a path (k+1) n (syms.push (srcSymbol a path k))

theorem decl_symbol_scan (a : Ast) (ck : Ck) (path : UInt32)
    (k n extra : Nat) (fit : k+n < 2^64)
    (oi ob ji jb : UInt64) (params : Array ProjParam) (param : ParamNode)
    (paths : Array ProjPath) (modes : UInt64) (syms : Array UInt32) :
    «$block_projections_of_21$fuel» (m := Option) (extra+3*n+1)
      k.toUInt64 oi (k+n).toUInt64 ob ji jb path params param paths modes syms a ck =
    «$block_projections_of_23$fuel» (m := Option) extra
       oi ob ji jb params param paths modes (appendDeclaredSymbols a path k n syms) a ck := by
  induction n generalizing k syms with
  | zero => simp [appendDeclaredSymbols,«$block_projections_of_21$fuel»]
  | succ n ih =>
    have hk : k < 2^64 := by omega
    have hs : k+1 < 2^64 := by omega
    have hlt : k.toUInt64 < (k+(n+1)).toUInt64 := by
      rw [UInt64.lt_iff_toNat_lt]
      simp [UInt64.toNat_ofNat,Nat.mod_eq_of_lt hk,Nat.mod_eq_of_lt fit]
    have step : k.toUInt64+1 = (k+1).toUInt64 := by
      apply UInt64.toNat_inj.mp
      simp [UInt64.toNat_add,UInt64.toNat_ofNat,Nat.mod_eq_of_lt hk,Nat.mod_eq_of_lt hs]
    have next : k+(n+1) = k+1+n := by omega
    have hf : k+1+n < 2^64 := by omega
    have fe : extra+3*(n+1)+1 = (extra+3*n+1)+3 := by omega
    rw [fe,«$block_projections_of_21$fuel»]
    simp only [hlt,decide_true,ite_true]
    rw [«$block_projections_of_22$fuel»]
    change «$block_projections_of_24$fuel» (m := Option) (extra+3*n+2) k.toUInt64 oi (k+(n+1)).toUInt64 ob ji jb path params param paths modes (syms.push (srcSymbol a path k)) a ck = _
    rw [«$block_projections_of_24$fuel»]
    change «$block_projections_of_21$fuel» (m := Option) (extra+3*n+1)
      (k.toUInt64+1) oi (k+(n+1)).toUInt64 ob ji jb path params param paths modes
      (syms.push (srcSymbol a path k)) a ck = _
    rw [step,next,ih (k+1) hf]
    rfl

theorem decl_symbols_order (a : Ast) (path : UInt32) (k n : Nat) (syms : Array UInt32) :
    (appendDeclaredSymbols a path k n syms).toList =
      syms.toList ++ (List.range' k n).map (srcSymbol a path) := by
  induction n generalizing k syms with
  | zero => simp [appendDeclaredSymbols]
  | succ n ih => rw [appendDeclaredSymbols,ih]; simp [List.range'_succ,List.append_assoc]

def appendDeclaredPaths (a : Ast) (param : ParamNode) (modes : UInt64) (j : Nat) :
    Nat → DeclStorage → DeclStorage
  | 0,d => d
  | n+1,d =>
    let len := srcLength a param j
    let path := srcPath a param j
    let pass := srcPass a param modes j
    let d' : DeclStorage := ⟨d.params,d.paths.push ⟨d.syms.size.toUInt64,len,pass⟩,appendDeclaredSymbols a path 0 len.toNat d.syms⟩
    appendDeclaredPaths a param modes (j+1) n d'

def declaredPathCost (a : Ast) (param : ParamNode) (j : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => declaredPathCost a param (j+1) n + 3*(srcLength a param j).toNat+7

theorem decl_path_scan (a : Ast) (ck : Ck) (param : ParamNode) (modes : UInt64)
    (j n extra : Nat) (fit : j+n < 2^64)
    (oi ob : UInt64) (d : DeclStorage) :
    «$block_projections_of_15$fuel» (m := Option) (extra+declaredPathCost a param j n)
      oi ob j.toUInt64 (j+n).toUInt64 d.params param d.paths modes d.syms a ck =
    let out := appendDeclaredPaths a param modes j n d
    «$block_projections_of_17$fuel» (m := Option) extra oi ob out.params out.paths out.syms a ck := by
  induction n generalizing j d with
  | zero => simp [appendDeclaredPaths,declaredPathCost,«$block_projections_of_15$fuel»]
  | succ n ih =>
    have hj : j < 2^64 := by omega
    have hs : j+1 < 2^64 := by omega
    have hlt : j.toUInt64 < (j+(n+1)).toUInt64 := by
      rw [UInt64.lt_iff_toNat_lt]
      simp [UInt64.toNat_ofNat,Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt fit]
    have step : j.toUInt64+1 = (j+1).toUInt64 := by
      apply UInt64.toNat_inj.mp
      simp [UInt64.toNat_add,UInt64.toNat_ofNat,Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt hs]
    have next : j+(n+1) = j+1+n := by omega
    have hf : j+1+n < 2^64 := by omega
    let path := srcPath a param j
    let len := srcLength a param j
    let pass := srcPass a param modes j
    let tail := extra+declaredPathCost a param (j+1) n
    have fe : extra+declaredPathCost a param j (n+1) = (tail+2+3*len.toNat+1)+4 := by
      simp [declaredPathCost,tail,len]
      omega
    rw [fe,«$block_projections_of_15$fuel»]
    simp only [hlt,decide_true,ite_true]
    rw [«$block_projections_of_16$fuel»]
    change (if modes == 0 then _ else _) = _
    have enter : (if modes == 0 then
        «$block_projections_of_18$fuel» (m := Option) (tail+2+3*len.toNat+3)
          oi ob j.toUInt64 (j+(n+1)).toUInt64 path len d.params param d.paths modes d.syms a ck
      else
        «$block_projections_of_19$fuel» (m := Option) (tail+2+3*len.toNat+3)
          oi ob j.toUInt64 (j+(n+1)).toUInt64 path len d.params param d.paths modes d.syms j.toUInt64 a ck) =
      «$block_projections_of_20$fuel» (m := Option) (tail+2+3*len.toNat+2)
          oi ob j.toUInt64 (j+(n+1)).toUInt64 path len d.params param d.paths modes d.syms a ck pass := by
      by_cases hz : modes = 0
      · simp only [hz,beq_self_eq_true,ite_true]
        rw [«$block_projections_of_18$fuel»]
        simp [pass,srcPass,hz]
      · simp only [show (modes == 0) = false from beq_eq_false_iff_ne.mpr hz,Bool.false_eq_true,ite_false]
        rw [«$block_projections_of_19$fuel»]
        simp [pass,srcPass,hz]
    change (if modes == 0 then «$block_projections_of_18$fuel» (m := Option) (tail+2+3*len.toNat+3) oi ob j.toUInt64 (j+(n+1)).toUInt64 path len d.params param d.paths modes d.syms a ck else «$block_projections_of_19$fuel» (m := Option) (tail+2+3*len.toNat+3) oi ob j.toUInt64 (j+(n+1)).toUInt64 path len d.params param d.paths modes d.syms j.toUInt64 a ck) = _
    rw [enter,«$block_projections_of_20$fuel»]
    let paths' := d.paths.push ⟨d.syms.size.toUInt64,len,pass⟩
    have sl := decl_symbol_scan a ck path 0 len.toNat (tail+2) (by simpa using len.toNat_lt)
        oi ob j.toUInt64 (j+(n+1)).toUInt64 d.params param paths' modes d.syms
    have conv : len.toNat.toUInt64 = len := by apply UInt64.toNat_inj.mp; simp
    simp only [Nat.zero_add,conv,show (0 : Nat).toUInt64 = 0 from rfl] at sl
    change «$block_projections_of_21$fuel» (m := Option) (tail+2+3*len.toNat+1)
      0 oi len ob j.toUInt64 (j+(n+1)).toUInt64 path d.params param paths' modes d.syms a ck = _
    rw [sl,«$block_projections_of_23$fuel»,«$block_projections_of_25$fuel»]
    let d' : DeclStorage := ⟨d.params,paths',appendDeclaredSymbols a path 0 len.toNat d.syms⟩
    change «$block_projections_of_15$fuel» (m := Option) tail oi ob (j.toUInt64+1)
        (j+(n+1)).toUInt64 d'.params param d'.paths modes d'.syms a ck = _
    rw [step,next,show tail = extra+declaredPathCost a param (j+1) n from rfl,ih (j+1) hf d']
    cases d
    rfl

def declParamCount (a : Ast) (i : Nat) : UInt64 := list_len a (srcParam a i).projections
def declModeCount (a : Ast) (i : Nat) : UInt64 := list_len a (srcParam a i).projection_passes

def addDeclParam (a : Ast) (i : Nat) (d : DeclStorage) : DeclStorage :=
  let p := srcParam a i
  let count := declParamCount a i
  let modes := declModeCount a i
  let d' : DeclStorage := ⟨d.params.push ⟨UInt64.ofInt (Int.ofNat p.start.toNat), UInt64.ofInt (Int.ofNat p.end.toNat),d.paths.size.toUInt64,count⟩,d.paths,d.syms⟩
  appendDeclaredPaths a p modes 0 count.toNat d'

def declFold (a : Ast) (i : Nat) : Nat → DeclStorage → Bool × DeclStorage
  | 0,d => (true,d)
  | n+1,d =>
    let count := declParamCount a i
    let modes := declModeCount a i
    if count == 0 then declFold a (i+1) n d
    else if modes != 0 && modes != count then (false,d)
    else declFold a (i+1) n (addDeclParam a i d)

def declCost (a : Ast) (i : Nat) : Nat → Nat
  | 0 => 1
  | n+1 =>
    let count := declParamCount a i
    let modes := declModeCount a i
    let tail := declCost a (i+1) n
    if count == 0 then tail+5
    else if modes != 0 && modes != count then 7
    else tail+declaredPathCost a (srcParam a i) 0 count.toNat+11

theorem decl_param_scan (a : Ast) (ck : Ck) (i n extra : Nat) (fit : i+n < 2^64)
    (d : DeclStorage) :
    «$block_projections_of_1$fuel» (m := Option) (extra+declCost a i n)
      i.toUInt64 (i+n).toUInt64 d.params d.paths d.syms a ck =
    let (valid,out) := declFold a i n d
    if valid then «$block_projections_of_3$fuel» (m := Option) extra out.params out.paths out.syms a ck
    else some (declaredProjection out false,ck) := by
  induction n generalizing i d with
  | zero => simp [declCost,declFold,«$block_projections_of_1$fuel»]
  | succ n ih =>
    have hi : i < 2^64 := by omega
    have hs : i+1 < 2^64 := by omega
    have hlt : i.toUInt64 < (i+(n+1)).toUInt64 := by
      rw [UInt64.lt_iff_toNat_lt]
      simp [UInt64.toNat_ofNat,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt fit]
    have step : i.toUInt64+1 = (i+1).toUInt64 := by
      apply UInt64.toNat_inj.mp
      simp [UInt64.toNat_add,UInt64.toNat_ofNat,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hs]
    have next : i+(n+1) = i+1+n := by omega
    have hf : i+1+n < 2^64 := by omega
    let p := srcParam a i
    let count := declParamCount a i
    let modes := declModeCount a i
    let tail := extra+declCost a (i+1) n
    by_cases hc : count = 0
    · have fe : extra+declCost a i (n+1) = tail+5 := by
        simp [declCost,count,hc,tail]; omega
      rw [fe,«$block_projections_of_1$fuel»]
      simp only [hlt,decide_true,ite_true]
      rw [«$block_projections_of_2$fuel»]
      change (if count == 0 then _ else _) = _
      simp only [hc,beq_self_eq_true,ite_true]
      rw [«$block_projections_of_4$fuel»,«$block_projections_of_26$fuel»,«$block_projections_of_27$fuel»]
      change «$block_projections_of_1$fuel» (m := Option) tail
        (i.toUInt64+1) (i+(n+1)).toUInt64 d.params d.paths d.syms a ck = _
      rw [step,next,show tail = extra+declCost a (i+1) n from rfl,ih (i+1) hf d]
      simp [declFold,count,hc]
    · let pc := declaredPathCost a p 0 count.toNat
      have g : ∀ b : Nat, «$block_projections_of_1$fuel» (m := Option) (b+5)
          i.toUInt64 (i+(n+1)).toUInt64 d.params d.paths d.syms a ck =
          «$block_projections_of_10$fuel» (m := Option) b i.toUInt64 (i+(n+1)).toUInt64
            d.params p count d.paths modes d.syms a ck (modes != 0 && modes != count) := by
        intro b
        rw [«$block_projections_of_1$fuel»]
        simp only [hlt,decide_true,ite_true]
        rw [«$block_projections_of_2$fuel»]
        change (if count == 0 then _ else _) = _
        simp only [show (count == 0) = false from beq_eq_false_iff_ne.mpr hc,Bool.false_eq_true,ite_false]
        rw [«$block_projections_of_5$fuel»,«$block_projections_of_6$fuel»]
        change (if modes != 0 then «$block_projections_of_8$fuel» (m := Option) (b+1) i.toUInt64 (i+(n+1)).toUInt64 d.params p count d.paths modes d.syms a ck else «$block_projections_of_9$fuel» (m := Option) (b+1) i.toUInt64 (i+(n+1)).toUInt64 d.params p count d.paths modes d.syms a ck) = _
        by_cases hm : modes = 0
        · simp only [hm,bne_self_eq_false,Bool.false_and,Bool.false_eq_true,ite_false]
          rw [«$block_projections_of_9$fuel»]
        · simp only [bne_iff_ne.mpr hm,Bool.true_and,ite_true]
          rw [«$block_projections_of_8$fuel»]
      by_cases hb : (modes != 0 && modes != count) = true
      · have fe : extra+declCost a i (n+1) = (extra+2)+5 := by
          simp [declCost,count,modes,hc,hb]
        rw [fe,g]
        simp only [hb]
        rw [«$block_projections_of_10$fuel»,«$block_projections_of_11$fuel»]
        simp [declFold,count,modes,hc,hb,declaredProjection]
      · have hb' : (modes != 0 && modes != count) = false := by
          cases h : (modes != 0 && modes != count)
          · rfl
          · exact False.elim (hb h)
        have fe : extra+declCost a i (n+1) = ((tail+3)+pc+3)+5 := by
          simp [declCost,p,count,modes,hc,hb',tail,pc]
          omega
        rw [fe,g]
        simp only [hb']
        rw [«$block_projections_of_10$fuel»,«$block_projections_of_12$fuel»,«$block_projections_of_13$fuel»]
        let d' : DeclStorage := ⟨d.params.push ⟨UInt64.ofInt (Int.ofNat p.start.toNat),UInt64.ofInt (Int.ofNat p.end.toNat),d.paths.size.toUInt64,count⟩,d.paths,d.syms⟩
        have scan := decl_path_scan a ck p modes 0 count.toNat (tail+3)
          (by simpa using count.toNat_lt) i.toUInt64 (i+(n+1)).toUInt64 d'
        have conv : count.toNat.toUInt64 = count := by apply UInt64.toNat_inj.mp; simp
        simp only [Nat.zero_add,conv,show (0 : Nat).toUInt64 = 0 from rfl] at scan
        change «$block_projections_of_15$fuel» (m := Option) (tail+3+pc)
           i.toUInt64 (i+(n+1)).toUInt64 0 count d'.params p d'.paths modes d'.syms a ck = _
        rw [show pc = declaredPathCost a p 0 count.toNat from rfl,scan]
        let out := addDeclParam a i d
        change «$block_projections_of_17$fuel» (m := Option) (tail+3) i.toUInt64
          (i+(n+1)).toUInt64 out.params out.paths out.syms a ck = _
        rw [«$block_projections_of_17$fuel»,«$block_projections_of_26$fuel»,«$block_projections_of_27$fuel»]
        change «$block_projections_of_1$fuel» (m := Option) tail (i.toUInt64+1)
          (i+(n+1)).toUInt64 out.params out.paths out.syms a ck = _
        rw [step,next,show tail = extra+declCost a (i+1) n from rfl,ih (i+1) hf out]
        simp [declFold,count,modes,hc,hb',out]

theorem declaration_generation (a : Ast) (ck : Ck) (extra : Nat)
    (fit : a.params.items.size < 2^64) :
    «projections_of$fuel» (m := Option) (extra+declCost a 0 a.params.items.size+2) ck a =
    let (valid,out) := declFold a 0 a.params.items.size emptyDecl
    if valid then «$block_projections_of_3$fuel» (m := Option) extra out.params out.paths out.syms a ck
    else some (declaredProjection out false,ck) := by
  rw [«projections_of$fuel»,«$block_projections_of_0$fuel»]
  simpa [emptyDecl,«Arena::len»,«$block_Arena::len_0»] using
    decl_param_scan a ck 0 a.params.items.size extra (by simpa using fit) emptyDecl

end Vesper.CanonicalProjection
#print axioms Vesper.CanonicalProjection.decl_symbol_scan
#print axioms Vesper.CanonicalProjection.decl_symbols_order
#print axioms Vesper.CanonicalProjection.decl_path_scan
#print axioms Vesper.CanonicalProjection.decl_param_scan
#print axioms Vesper.CanonicalProjection.declaration_generation
