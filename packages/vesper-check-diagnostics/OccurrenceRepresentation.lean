import UpdateCorrespondence

/-!
Occurrence-aware initialized product representation for the mutable-place model.

An extensional Val can occur at several distinct owned places. A global
Val → Node representation conflates the outgoing child addresses of equal
products. The first namespace witnesses that obstruction on the existing
Resident predicate. The second separates the payload interpretation from
each occurrence's actual edges, constructs the model's initial OwnedTree,
and connects full typed local slots to the existing path/check/call proofs.

The canonical store uses classical selection of an injective slot/path key;
it is an existence construction for the Lean model, not an executable
allocator or a correspondence theorem for physical compiler addresses.
Strong-update Valid conditions are retained exactly. The exchange theorem
preserves actual endpoint nodes, their ownership paths, the store frame and
the typed leaf observation; it does not assert full internal payload
representation after arbitrary value-dependent product payload updates.
-/

namespace Vesper.RepeatedProductOccurrence
open Vesper.Metatheory.Places
open Vesper.StrongUpdate.Graph (Node OwnedTree)
open Vesper.TypedPlaceRefinements
open Vesper.UpdateCorrespondence (Resident)

theorem repeated_product_impossible {Slot : Type}
    {h : Vesper.StrongUpdate.Graph.Store}
    (tree : OwnedTree Slot h) {slot : Slot} {base : Nat}
    (atBase : tree.root slot = some base)
    (represent : Val → Node) (a b : Val) :
    ¬ RepresentsVal represent h base (.pair (.pair a b) (.pair a b)) := by
  intro rep
  obtain ⟨left, right, hit, edgeL, edgeR, repL, repR⟩ := rep
  have baseOwned : tree.parent base ≠ none := by
    rw [(tree.root_live slot base atBase).2]
    simp
  have ownL := (tree.field_owned base _ 0 left baseOwned hit edgeL).2
  have ownR := (tree.field_owned base _ 1 right baseOwned hit edgeR).2
  have separate : left ≠ right := by
    intro eq
    subst right
    rw [ownL] at ownR
    cases ownR
  obtain ⟨lc, _, hitL, fieldL, _, _, _⟩ := repL
  obtain ⟨rc, _, hitR, fieldR, _, _, _⟩ := repR
  have sameChild : lc = rc := Option.some.inj (fieldL.symm.trans fieldR)
  subst rc
  have leftOwned : tree.parent left ≠ none := by rw [ownL]; simp
  have rightOwned : tree.parent right ≠ none := by rw [ownR]; simp
  have parentL := (tree.field_owned left _ 0 lc leftOwned hitL fieldL).2
  have parentR := (tree.field_owned right _ 0 lc rightOwned hitR fieldR).2
  exact separate (congrArg Prod.fst (Sum.inr.inj (Option.some.inj (parentL.symm.trans parentR))))

def repeatedTy : Ty := .pair (.pair .nat .nat) (.pair .nat .nat)
def repeatedVal : Val := .pair (.pair (.nat 11) (.nat 28)) (.pair (.nat 11) (.nat 28))
def repeatedPcg : Pcg := ⟨[.full repeatedTy], []⟩
def repeatedFrame : Frame := ⟨[repeatedVal], [], []⟩

theorem repeated_copy_initialized : VT repeatedVal repeatedTy ∧ repeatedTy.kind = .copy := by
  constructor
  · simp [repeatedVal, repeatedTy, VT]
  · decide

theorem repeated_frame_ok : FrameOK [] [] 0 repeatedFrame repeatedPcg := by
  constructor
  · simp [repeatedFrame, repeatedPcg, VSL, VS, repeatedVal, repeatedTy, VT]
  · trivial
  · refine ⟨repeatedPcg, .nil _, ?_⟩
    intro sh mem
    simp [repeatedPcg] at mem
    subst sh
    simp [Sh.dropOK, repeatedTy, Ty.kind, Mode.join, Mode.Le]

theorem repeated_resident_impossible {h : Vesper.StrongUpdate.Graph.Store}
    (tree : OwnedTree UInt64 h) (represent : Val → Node) :
    ¬ Resident tree repeatedPcg repeatedFrame represent 0 := by
  intro resident
  obtain ⟨_, base, _, _, atBase, rep⟩ := resident
  have before : RepresentsVal represent h base repeatedVal := by
    simpa [repeatedFrame, Frame.get] using rep
  exact repeated_product_impossible tree atBase represent (.nat 11) (.nat 28) before

end Vesper.RepeatedProductOccurrence

#print axioms Vesper.RepeatedProductOccurrence.repeated_product_impossible
#print axioms Vesper.RepeatedProductOccurrence.repeated_copy_initialized
#print axioms Vesper.RepeatedProductOccurrence.repeated_frame_ok
#print axioms Vesper.RepeatedProductOccurrence.repeated_resident_impossible

namespace Vesper.OccurrenceRepresentation
open Vesper.Metatheory.Places
open Vesper.StrongUpdate.Graph (Node OwnedTree Valid StoreWalk)
open Vesper.RepeatedProductOccurrence
open Vesper.TypedPlaceRefinements (pathIndices LeafView TypedValue swapValues exchange_leaves exchange_paths)

abbrev Key := UInt64 × Path

-- Prefix-free slot encodings followed by the field path.
def slotPath : Nat → Path → Path
  | 0, p => false :: p
  | n+1, p => true :: slotPath n p

def pathCode : Path → Nat
  | [] => 1
  | b :: p => 2 * pathCode p + (if b then 1 else 0)

theorem pathCode_positive (p : Path) : 1 ≤ pathCode p := by
  induction p with
  | nil => decide
  | cons b p ih =>
    cases b <;> simp [pathCode] <;> omega

theorem pathCode_inj {p q : Path} (same : pathCode p = pathCode q) : p = q := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => rfl
    | cons b q =>
      have pos := pathCode_positive q
      cases b <;> simp [pathCode] at same <;> omega
  | cons b p ih =>
    cases q with
    | nil =>
      have pos := pathCode_positive p
      cases b <;> simp [pathCode] at same <;> omega
    | cons c q =>
      cases b <;> cases c
      · have equal : pathCode p = pathCode q := by simp [pathCode] at same; omega
        exact congrArg (List.cons false) (ih equal)
      · simp [pathCode] at same
        omega
      · simp [pathCode] at same
        omega
      · have equal : pathCode p = pathCode q := by simp [pathCode] at same; omega
        exact congrArg (List.cons true) (ih equal)

theorem slotPath_inj {s t : Nat} {p q : Path}
    (same : slotPath s p = slotPath t q) : s = t ∧ p = q := by
  induction s generalizing t with
  | zero =>
    cases t with
    | zero =>
      have eq : p = q := by simpa [slotPath] using same
      exact ⟨rfl, eq⟩
    | succ t => simp [slotPath] at same
  | succ s ih =>
    cases t with
    | zero => simp [slotPath] at same
    | succ t =>
      have eq : slotPath s p = slotPath t q := by simpa [slotPath] using same
      obtain ⟨rfl, equal⟩ := ih eq
      exact ⟨rfl, equal⟩

def address (key : Key) : Nat := pathCode (slotPath key.1.toNat key.2)

theorem address_inj {x y : Key} (same : address x = address y) : x = y := by
  rcases x with ⟨s, p⟩
  rcases y with ⟨t, q⟩
  obtain ⟨st, pq⟩ := slotPath_inj (pathCode_inj same)
  have slotEq : s = t := by
    calc
      s = UInt64.ofNat s.toNat := UInt64.ofNat_toNat.symm
      _ = UInt64.ofNat t.toNat := congrArg UInt64.ofNat st
      _ = t := UInt64.ofNat_toNat
  change p = q at pq
  subst t
  subst q
  rfl

def Occurs : Val → Path → Prop
  | _, [] => True
  | .pair a _, false :: p => Occurs a p
  | .pair _ b, true :: p => Occurs b p
  | _, _ :: _ => False

theorem occurs_append (v : Val) (p q : Path) :
    Occurs v (p ++ q) ↔ Occurs v p ∧ Occurs (v.at p) q := by
  induction p generalizing v with
  | nil => simp [Occurs]
  | cons b p ih =>
    cases b <;> cases v <;> simp [Occurs, Val.at, ih]

def FullSlot (G : Pcg) (slot : UInt64) : Prop :=
  ∃ root, G.own[slot.toNat]? = some (.full root)

def Occupied (G : Pcg) (frame : Frame) (key : Key) : Prop :=
  FullSlot G key.1 ∧ Occurs (frame.get key.1.toNat) key.2

def valueAt (frame : Frame) (key : Key) : Val :=
  (frame.get key.1.toNat).at key.2

def childKey (key : Key) (bit : Bool) : Key := (key.1, key.2 ++ [bit])

theorem child_occupied {G : Pcg} {frame : Frame} {key : Key} {a b : Val}
    (live : Occupied G frame key) (shape : valueAt frame key = .pair a b) (bit : Bool) :
    Occupied G frame (childKey key bit) := by
  refine ⟨live.1, ?_⟩
  apply (occurs_append _ _ _).mpr
  refine ⟨live.2, ?_⟩
  change Occurs (valueAt frame key) [bit]
  rw [shape]
  cases bit <;> simp [Occurs]

theorem child_value {frame : Frame} {key : Key} {a b : Val}
    (shape : valueAt frame key = .pair a b) :
    valueAt frame (childKey key false) = a ∧ valueAt frame (childKey key true) = b := by
  constructor <;> simp [childKey, valueAt, at_append] <;> rw [show (frame.get key.1.toNat).at key.2 = .pair a b from shape] <;> simp [Val.at]

theorem child_distinct (key : Key) : address (childKey key false) ≠ address (childKey key true) := by
  intro same
  have paths := congrArg Prod.snd (address_inj same)
  change key.2 ++ [false] = key.2 ++ [true] at paths
  simp at paths

-- An occurrence node stores the semantic payload and its own actual edges.
def binaryFields (left right : Nat) : Nat → Option Nat :=
  fun k => if k = 0 then some left else if k = 1 then some right else none

def leafNode (payload : Int) : Node := ⟨payload, fun _ => none⟩

def pairNode (payload : Int) (left right : Nat) : Node :=
  ⟨payload, binaryFields left right⟩

def nodeFor (payload : Val → Int) (key : Key) (v : Val) : Node :=
  match v with
  | .pair a b => pairNode (payload (.pair a b))
      (address (childKey key false)) (address (childKey key true))
  | v => leafNode (payload v)

def RepresentsAt (payload : Val → Int) (h : Vesper.StrongUpdate.Graph.Store) : Nat → Val → Prop
  | addr, .pair a b =>
    ∃ left right, h addr = some (pairNode (payload (.pair a b)) left right) ∧
      left ≠ right ∧ RepresentsAt payload h left a ∧ RepresentsAt payload h right b
  | addr, v => h addr = some (leafNode (payload v))

-- Each slot and path names one occurrence, not one extensional value.
noncomputable def keyAt (G : Pcg) (frame : Frame) (addr : Nat) : Option Key := by
  classical
  exact if h : ∃ key : Key, Occupied G frame key ∧ address key = addr then
    some (Classical.choose h) else none

theorem keyAt_hit {G : Pcg} {frame : Frame} {key : Key}
    (live : Occupied G frame key) : keyAt G frame (address key) = some key := by
  classical
  unfold keyAt
  split
  · rename_i h
    have same := address_inj (Classical.choose_spec h).2
    rw [same]
  · rename_i no
    exact False.elim (no ⟨key, live, rfl⟩)

theorem keyAt_sound {G : Pcg} {frame : Frame} {addr : Nat} {key : Key}
    (hit : keyAt G frame addr = some key) :
    Occupied G frame key ∧ address key = addr := by
  classical
  unfold keyAt at hit
  split at hit
  · rename_i h
    have same := Option.some.inj hit
    rw [← same]
    exact Classical.choose_spec h
  · simp at hit

noncomputable def canonicalStore (G : Pcg) (frame : Frame) (payload : Val → Int) :
    Vesper.StrongUpdate.Graph.Store :=
  fun i => (keyAt G frame i).map (fun key => nodeFor payload key (valueAt frame key))

theorem store_at {G : Pcg} {frame : Frame} {payload : Val → Int} {key : Key}
    (live : Occupied G frame key) :
    canonicalStore G frame payload (address key) = some (nodeFor payload key (valueAt frame key)) := by
  simp [canonicalStore, keyAt_hit live]

theorem canonical_rep {G : Pcg} {frame : Frame} {payload : Val → Int} {key : Key} {v : Val}
    (live : Occupied G frame key) (shape : valueAt frame key = v) :
    RepresentsAt payload (canonicalStore G frame payload) (address key) v := by
  induction v generalizing key with
  | nat n =>
    simpa [RepresentsAt, nodeFor, shape] using (store_at (payload := payload) live)
  | buf =>
    simpa [RepresentsAt, nodeFor, shape] using (store_at (payload := payload) live)
  | hdl r =>
    simpa [RepresentsAt, nodeFor, shape] using (store_at (payload := payload) live)
  | undef =>
    simpa [RepresentsAt, nodeFor, shape] using (store_at (payload := payload) live)
  | pair a b ha hb =>
    refine ⟨address (childKey key false), address (childKey key true), ?_, child_distinct key, ?_, ?_⟩
    · simpa [nodeFor, shape] using (store_at (payload := payload) live)
    · exact ha (child_occupied live shape false) (child_value shape).1
    · exact hb (child_occupied live shape true) (child_value shape).2


theorem node_payload (payload : Val → Int) (key : Key) (v : Val) :
    (nodeFor payload key v).payload = payload v := by
  cases v <;> rfl

def parentFor (key : Key) : Sum UInt64 (Nat × Nat) :=
  match key.2.reverse with
  | [] => .inl key.1
  | bit :: rest => .inr (address (key.1, rest.reverse), if bit then 1 else 0)

theorem parent_child (key : Key) (bit : Bool) :
    parentFor (childKey key bit) = .inr (address key, if bit then 1 else 0) := by
  cases key
  simp [parentFor, childKey, List.reverse_append]

noncomputable def canonicalParent (G : Pcg) (frame : Frame) :
    Nat → Option (Sum UInt64 (Nat × Nat)) :=
  fun i => (keyAt G frame i).map parentFor

noncomputable def canonicalRoot (G : Pcg) (slot : UInt64) : Option Nat := by
  classical
  exact if FullSlot G slot then some (address (slot, [])) else none

-- Every actual edge belongs to one occupied product occurrence and one
-- of its two child keys. This is also the boundary used to check Valid.
theorem canonical_field {G : Pcg} {frame : Frame} {payload : Val → Int}
    {i : Nat} {n : Node} {k j : Nat}
    (hit : canonicalStore G frame payload i = some n) (edge : n.field k = some j) :
    ∃ key a b, Occupied G frame key ∧ address key = i ∧
      valueAt frame key = .pair a b ∧ n.payload = payload (.pair a b) ∧
      ((k = 0 ∧ j = address (childKey key false)) ∨
       (k = 1 ∧ j = address (childKey key true))) := by
  cases keys : keyAt G frame i with
  | none => simp [canonicalStore, keys] at hit
  | some key =>
    have facts := keyAt_sound keys
    have eq : nodeFor payload key (valueAt frame key) = n := by
      simpa [canonicalStore, keys] using hit
    subst n
    cases shape : valueAt frame key with
    | nat _ => simp [nodeFor, shape, leafNode] at edge
    | buf => simp [nodeFor, shape, leafNode] at edge
    | hdl _ => simp [nodeFor, shape, leafNode] at edge
    | undef => simp [nodeFor, shape, leafNode] at edge
    | pair a b =>
      refine ⟨key, a, b, facts.1, facts.2, shape, by simp [node_payload], ?_⟩
      by_cases zero : k = 0
      · left
        exact ⟨zero, by simpa [nodeFor, shape, pairNode, binaryFields, zero] using edge.symm⟩
      by_cases one : k = 1
      · right
        exact ⟨one, by simpa [nodeFor, shape, pairNode, binaryFields, zero, one] using edge.symm⟩
      · simp [nodeFor, shape, pairNode, binaryFields, zero, one] at edge

noncomputable def canonicalTree (G : Pcg) (frame : Frame) (payload : Val → Int) :
    OwnedTree UInt64 (canonicalStore G frame payload) := by
  classical
  refine ⟨canonicalRoot G, canonicalParent G frame, ?_, ?_⟩
  · intro s i hit
    unfold canonicalRoot at hit
    split at hit
    · rename_i full
      have eq := Option.some.inj hit
      subst i
      have live : Occupied G frame (s, []) := ⟨full, by simp [Occurs]⟩
      exact ⟨⟨_, store_at live⟩, by simp [canonicalParent, keyAt_hit live, parentFor]⟩
    · simp at hit
  · intro i n k j _ hit edge
    obtain ⟨key, a, b, live, here, shape, _, step⟩ := canonical_field hit edge
    rcases step with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have next := child_occupied live shape false
      refine ⟨⟨_, store_at next⟩, ?_⟩
      simp [canonicalParent, keyAt_hit next, parent_child, here]
    · have next := child_occupied live shape true
      refine ⟨⟨_, store_at next⟩, ?_⟩
      simp [canonicalParent, keyAt_hit next, parent_child, here]

-- Retain the graph relation's actual compatibility conditions: the
-- construction alone cannot make an arbitrary incoming/outgoing refinement true.
def PayloadCompatible (G : Pcg) (frame : Frame) (payload : Val → Int)
    (rel : Vesper.StrongUpdate.Graph.Relation) : Prop :=
  ∀ key a b, Occupied G frame key → valueAt frame key = .pair a b →
    rel (payload (.pair a b)) 0 (payload a) ∧ rel (payload (.pair a b)) 1 (payload b)

theorem canonical_valid {G : Pcg} {frame : Frame} {payload : Val → Int}
    {rel : Vesper.StrongUpdate.Graph.Relation}
    (compatible : PayloadCompatible G frame payload rel) :
    Valid rel (canonicalStore G frame payload) := by
  intro i n hit k j edge
  obtain ⟨key, a, b, live, _, shape, pay, step⟩ := canonical_field hit edge
  have ok := compatible key a b live shape
  rcases step with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have next := child_occupied live shape false
    refine ⟨nodeFor payload (childKey key false) (valueAt frame (childKey key false)), store_at next, ?_⟩
    rw [pay, node_payload, (child_value shape).1]
    exact ok.1
  · have next := child_occupied live shape true
    refine ⟨nodeFor payload (childKey key true) (valueAt frame (childKey key true)), store_at next, ?_⟩
    rw [pay, node_payload, (child_value shape).2]
    exact ok.2

-- The original Resident obligation with occurrence-aware representation.
def ResidentAt {h : Vesper.StrongUpdate.Graph.Store} (tree : OwnedTree UInt64 h)
    (G : Pcg) (frame : Frame) (payload : Val → Int) (slot : UInt64) : Prop :=
  ∃ root i, G.own[slot.toNat]? = some (.full root) ∧ VT (frame.get slot.toNat) root ∧
    tree.root slot = some i ∧ RepresentsAt payload h i (frame.get slot.toNat)

theorem canonical_resident {G : Pcg} {frame : Frame} (payload : Val → Int)
    (typed : VSL frame.own G.own) {slot : UInt64} {root : Ty}
    (full : G.own[slot.toNat]? = some (.full root)) :
    ResidentAt (canonicalTree G frame payload) G frame payload slot := by
  obtain ⟨v, lookup, agree⟩ := vsl_get typed full
  have source : frame.get slot.toNat = v := frame_get_of lookup
  have vt : VT (frame.get slot.toNat) root := by rw [source]; simpa using agree
  have admitted : FullSlot G slot := ⟨root, full⟩
  have live : Occupied G frame (slot, []) := ⟨admitted, by simp [Occurs]⟩
  refine ⟨root, address (slot, []), full, vt, ?_, ?_⟩
  · change canonicalRoot G slot = some (address (slot, []))
    simp [canonicalRoot, admitted]
  · exact canonical_rep live (by simp [valueAt])

theorem canonical_frame_resident {P : Prog} {st : List Frame} {i : Nat}
    {G : Pcg} {frame : Frame} (payload : Val → Int)
    (typed : FrameOK P st i frame G) :
    ∀ slot root, G.own[slot.toNat]? = some (.full root) →
      ResidentAt (canonicalTree G frame payload) G frame payload slot := by
  intro slot root full
  exact canonical_resident payload typed.vals full

-- A concrete nonvacuity control: the formerly unrepresentable copy value
-- is represented as a seven-node occurrence tree, not a shared DAG.
def copyPayload : Val → Int
  | .nat n => Int.ofNat n
  | .pair _ _ => -1
  | _ => -2

theorem repeated_occurrence_resident :
    ResidentAt (canonicalTree repeatedPcg repeatedFrame copyPayload)
      repeatedPcg repeatedFrame copyPayload 0 := by
  apply canonical_frame_resident copyPayload repeated_frame_ok 0 repeatedTy
  rfl

theorem repeated_occurrence_valid :
    Valid (fun _ _ _ => True) (canonicalStore repeatedPcg repeatedFrame copyPayload) := by
  apply canonical_valid
  intro _ _ _ _ _
  exact ⟨trivial, trivial⟩

theorem repeated_distinct_children :
    address ((0 : UInt64), [false]) ≠ address (0, [true]) :=
  child_distinct (0, [])



theorem canonical_valid_iff {G : Pcg} {frame : Frame} {payload : Val → Int}
    {rel : Vesper.StrongUpdate.Graph.Relation} :
    Valid rel (canonicalStore G frame payload) ↔ PayloadCompatible G frame payload rel := by
  refine ⟨?_, canonical_valid⟩
  intro valid key a b live shape
  have hit : canonicalStore G frame payload (address key) =
      some (nodeFor payload key (.pair a b)) := by
    simpa [shape] using (store_at (payload := payload) live)
  constructor
  · have edge : (nodeFor payload key (.pair a b)).field 0 =
        some (address (childKey key false)) := by simp [nodeFor, pairNode, binaryFields]
    obtain ⟨m, found, ok⟩ := valid _ _ hit 0 _ edge
    rw [store_at (child_occupied live shape false)] at found
    cases found
    simpa [node_payload, (child_value shape).1] using ok
  · have edge : (nodeFor payload key (.pair a b)).field 1 =
        some (address (childKey key true)) := by simp [nodeFor, pairNode, binaryFields]
    obtain ⟨m, found, ok⟩ := valid _ _ hit 1 _ edge
    rw [store_at (child_occupied live shape true)] at found
    cases found
    simpa [node_payload, (child_value shape).2] using ok

theorem representsAt_root {payload : Val → Int} {h : Vesper.StrongUpdate.Graph.Store}
    {base : Nat} {v : Val} (rep : RepresentsAt payload h base v) :
    ∃ n, h base = some n ∧ n.payload = payload v := by
  cases v with
  | pair a b =>
    obtain ⟨l, r, hit, _, _, _⟩ := rep
    exact ⟨pairNode (payload (.pair a b)) l r, hit, rfl⟩
  | nat n => exact ⟨_, rep, rfl⟩
  | buf => exact ⟨_, rep, rfl⟩
  | hdl r => exact ⟨_, rep, rfl⟩
  | undef => exact ⟨_, rep, rfl⟩

theorem representsAt_walk_exists {payload : Val → Int} {h : Vesper.StrongUpdate.Graph.Store}
    {root field : Ty} {v : Val} {p : Path} {base : Nat}
    (rep : RepresentsAt payload h base v) (typed : VT v root)
    (valid : root.at p = some field) :
    ∃ addr n, StoreWalk h base (pathIndices p) addr ∧
      RepresentsAt payload h addr (v.at p) ∧ h addr = some n ∧ n.payload = payload (v.at p) := by
  induction p generalizing root v base with
  | nil =>
    obtain ⟨n, hit, pay⟩ := representsAt_root rep
    exact ⟨base, n, .refl, by simpa using rep, hit, by simpa using pay⟩
  | cons head tail ih =>
    cases head <;> cases root <;> simp [Ty.at] at valid <;>
      cases v <;> simp [VT] at typed
    · obtain ⟨left, right, hit, _, repL, _⟩ := rep
      obtain ⟨addr, n, walk, sub, read, pay⟩ := ih repL typed.1 valid
      exact ⟨addr, n, .step hit (by simp [pairNode, binaryFields]) walk, sub, read, pay⟩
    · obtain ⟨left, right, hit, _, _, repR⟩ := rep
      obtain ⟨addr, n, walk, sub, read, pay⟩ := ih repR typed.2 valid
      exact ⟨addr, n, .step hit (by simp [pairNode, binaryFields]) walk, sub, read, pay⟩

-- Same existing source path verification, now returning the actual occurrence
-- node rather than a globally chosen Node for an extensional Val.
theorem occurrence_represented_path {payload : Val → Int}
    {h : Vesper.StrongUpdate.Graph.Store} (tree : OwnedTree UInt64 h)
    {slot : UInt64} {base : Nat} (localRoot : tree.root slot = some base)
    {root field : Ty} {v : Val} {p : Path}
    (rep : RepresentsAt payload h base v) (typed : VT v root)
    (valid : root.at p = some field) :
    ∃ addr n,
      Vesper.UpdateCorrespondence.verifyPath (Vesper.UpdateCorrespondence.treeEnvironment tree)
        h ⟨slot, Vesper.UpdateCorrespondence.pathWords p⟩ = some (addr, true) ∧
      StoreWalk h base (pathIndices p) addr ∧ RepresentsAt payload h addr (v.at p) ∧
      h addr = some n ∧ n.payload = payload (v.at p) := by
  obtain ⟨addr, n, walk, sub, read, pay⟩ := representsAt_walk_exists rep typed valid
  exact ⟨addr, n, Vesper.UpdateCorrespondence.owned_path tree localRoot p walk, walk, sub, read, pay⟩



open Vesper.UpdateCorrespondence
  (FieldArgument Actual Snapshot Loan resolveFields treeEnvironment originals verifyLoan
   pathWords pathPool packRows certified arguments Obligations Unchanged
   pack_rows_stored pack_rows_actuals pooled_loans check_iff field_permissions checked_call)

-- Relate each actual original Node (including its actual child addresses) to
-- the source projection's payload and occurrence tree. No Val→Node lookup
-- reconstructs a product snapshot.
def SnapshotRep (payload : Val → Int) (h : Vesper.StrongUpdate.Graph.Store) (frame : Frame) :
    List FieldArgument → List Actual → Snapshot → Prop
  | [], [], [] => True
  | a :: args, x :: xs, some n :: ns =>
    h x.address = some n ∧ n.payload = payload ((frame.get a.slot.toNat).at a.path) ∧
      RepresentsAt payload h x.address ((frame.get a.slot.toNat).at a.path) ∧
      SnapshotRep payload h frame args xs ns
  | _, _, _ => False

theorem resolve_fields_at {h : Vesper.StrongUpdate.Graph.Store} (tree : OwnedTree UInt64 h)
    (G : Pcg) (frame : Frame) (payload : Val → Int) (args : List FieldArgument)
    (locals : ∀ a ∈ args, ResidentAt tree G frame payload a.slot)
    (reads : BorsOK G (args.map FieldArgument.source) (args.map FieldArgument.parameter)) :
    ∃ xs, resolveFields (treeEnvironment tree) h args = some xs ∧
      xs.map Actual.loan = args.map FieldArgument.loan ∧
      SnapshotRep payload h frame args xs (originals h xs) ∧
      ∀ x ∈ xs, verifyLoan (treeEnvironment tree) h x = true := by
  induction args with
  | nil => exact ⟨[], rfl, rfl, trivial, by simp⟩
  | cons a args ih =>
    obtain ⟨root, base, full, typed, atBase, rep⟩ := locals a (by simp)
    simp only [List.map_cons, FieldArgument.parameter, BorsOK] at reads
    have valid : root.at a.path = some a.field :=
      (Vesper.TypedPlaceRefinements.read_full_local full a.path).symm.trans reads.1
    obtain ⟨i, n, path, _, sub, value, pay⟩ := occurrence_represented_path tree atBase rep typed valid
    obtain ⟨xs, rest, loans, old, licensed⟩ :=
      ih (fun b mem => locals b (List.mem_cons_of_mem _ mem)) reads.2.2
    have hit : Vesper.UpdateCorrespondence.verifyPath (treeEnvironment tree) h a.loan.place =
        some (i, true) := path
    refine ⟨⟨a.loan, i, a.result⟩ :: xs, ?_, ?_, ?_, ?_⟩
    · simp [resolveFields, hit, rest]
    · simp [loans]
    · change SnapshotRep payload h frame (a :: args) (⟨a.loan, i, a.result⟩ :: xs)
        (h i :: originals h xs)
      rw [value]
      exact ⟨value, pay, sub, old⟩
    · intro x mem
      rcases List.mem_cons.mp mem with rfl | tail
      · simp [verifyLoan, hit, value]
      · exact licensed x tail

/-- The occurrence-aware analogue of the existing typed_field_call.
The same actual checker, version, path pool, call snapshot, and incoming
and outgoing refinement obligations remain; only the unusable global
Val→Node assumption is replaced. -/
theorem typed_field_call_at {h : Vesper.StrongUpdate.Graph.Store} (tree : OwnedTree UInt64 h)
    {G G' : Pcg} (frame : Frame) (payload : Val → Int) (args : List FieldArgument)
    {program : Prog} {f : Nat} {callee : Fn} (lookup : program[f]? = some callee)
    (signature : callee.bors = args.map FieldArgument.parameter)
    (typed : TyS program G (.call f [] (args.map FieldArgument.source)) G')
    (locals : ∀ a ∈ args, ResidentAt tree G frame payload a.slot)
    (fits : (args.flatMap fun a => pathWords a.path).length < UInt64.size)
    (rel : Vesper.StrongUpdate.Graph.Relation) (valid : Valid rel h) :
    ∃ xs, resolveFields (treeEnvironment tree) h args = some xs ∧
      SnapshotRep payload h frame args xs (originals h xs) ∧
      certified (treeEnvironment tree) h (pathPool xs) (packRows 0 xs) = true ∧
      (arguments h xs).Pairwise Vesper.StrongUpdate.Graph.Compatible ∧
      let after := Vesper.StrongUpdate.Graph.publish h (arguments h xs)
      (Valid rel after ↔ Obligations rel h xs) ∧
      (∀ i, Unchanged h xs i → after i = h i) ∧
      (∀ a ∈ xs, if a.loan.writes then
        a.loan.saved = a.loan.current ∧ after a.address = some (a.result (originals h xs))
        else after a.address = h a.address) := by
  cases typed with
  | call found _ reads compatible =>
    rw [lookup] at found
    cases found
    rw [signature] at reads compatible
    obtain ⟨xs, resolved, loans, old, verified⟩ := resolve_fields_at tree G frame payload args locals reads
    have pool : pathPool xs = args.flatMap fun a => pathWords a.path := by
      have matching := congrArg (List.flatMap (fun loan : Loan => loan.place.path)) loans
      simpa [List.flatMap_map, Function.comp_def, pathPool, FieldArgument.loan] using matching
    have packed := pack_rows_stored xs (pool ▸ fits)
    have cert : certified (treeEnvironment tree) h (pathPool xs) (packRows 0 xs) = true := by
      rw [certified, Bool.and_eq_true, pooled_loans _ _ packed, pack_rows_actuals, loans, check_iff]
      refine ⟨⟨?_, field_permissions args compatible⟩, ?_⟩
      · intro loan mem
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp mem
        exact fun _ => rfl
      · rw [List.all_eq_true]
        intro row mem
        apply verified
        rw [← pack_rows_actuals 0 xs]
        exact List.mem_map_of_mem mem
    refine ⟨xs, resolved, old, cert, ?_⟩
    have result := checked_call _ _ _ _ rel valid packed cert
    rw [pack_rows_actuals] at result
    exact result



/-- Existence of the initial occurrence-aware call state follows from the
actual typed model frame and explicit full-slot facts, with the graph's
semantic compatibility condition stated, not bypassed. -/
theorem canonical_typed_field_call
    {G G' : Pcg} {frame : Frame} {program : Prog} {stack : List Frame} {position f : Nat}
    {callee : Fn} (payload : Val → Int) (args : List FieldArgument)
    (frameTyped : FrameOK program stack position frame G)
    (fullSlots : ∀ a ∈ args, FullSlot G a.slot)
    (lookup : program[f]? = some callee)
    (signature : callee.bors = args.map FieldArgument.parameter)
    (typed : TyS program G (.call f [] (args.map FieldArgument.source)) G')
    (fits : (args.flatMap fun a => pathWords a.path).length < UInt64.size)
    (rel : Vesper.StrongUpdate.Graph.Relation)
    (compatible : PayloadCompatible G frame payload rel) :
    let h := canonicalStore G frame payload
    let tree := canonicalTree G frame payload
    ∃ xs, resolveFields (treeEnvironment tree) h args = some xs ∧
      SnapshotRep payload h frame args xs (originals h xs) ∧
      certified (treeEnvironment tree) h (pathPool xs) (packRows 0 xs) = true ∧
      (arguments h xs).Pairwise Vesper.StrongUpdate.Graph.Compatible ∧
      let after := Vesper.StrongUpdate.Graph.publish h (arguments h xs)
      (Valid rel after ↔ Obligations rel h xs) ∧
      (∀ i, Unchanged h xs i → after i = h i) ∧
      (∀ a ∈ xs, if a.loan.writes then
        a.loan.saved = a.loan.current ∧ after a.address = some (a.result (originals h xs))
        else after a.address = h a.address) := by
  apply typed_field_call_at (canonicalTree G frame payload) frame payload args lookup signature typed
  · intro a mem
    obtain ⟨root, full⟩ := fullSlots a mem
    exact canonical_resident payload frameTyped.vals full
  · exact fits
  · exact canonical_valid compatible

theorem occurrence_leaf_view {payload : Val → Int} {h : Vesper.StrongUpdate.Graph.Store}
    {base : Nat} {root : Ty} {before : TypedValue root}
    (rep : RepresentsAt payload h base before.val) :
    LeafView (fun v => leafNode (payload v)) h base before := by
  intro path leaf valid terminal
  obtain ⟨addr, _, walk, sub, _, _⟩ := representsAt_walk_exists rep before.property valid
  have typed := vt_at before.property valid
  refine ⟨addr, walk, ?_⟩
  cases shape : before.val.at path with
  | pair a b =>
    rw [shape] at typed
    cases leaf <;> simp [VT] at typed
    have impossible := terminal false []
    simp [Ty.at] at impossible
  | nat n => simpa [shape, RepresentsAt] using sub
  | buf => simpa [shape, RepresentsAt] using sub
  | hdl r => simpa [shape, RepresentsAt] using sub
  | undef => simpa [shape, RepresentsAt] using sub

private theorem lift_walk {Slot : Type} {h : Vesper.StrongUpdate.Graph.Store}
    {roots : Slot → Option Nat} {s : Slot} {p q : List Nat} {base addr : Nat}
    (start : Vesper.StrongUpdate.Graph.TreeWalk roots h s p base)
    (walk : StoreWalk h base q addr) :
    Vesper.StrongUpdate.Graph.TreeWalk roots h s (p ++ q) addr := by
  induction walk generalizing p with
  | refl => simpa using start
  | step hit edge _ ih => simpa using ih (.field start hit edge)

private theorem pathIndices_inj {p q : Path} (same : pathIndices p = pathIndices q) : p = q := by
  induction p generalizing q with
  | nil => cases q <;> simp [pathIndices] at same ⊢
  | cons b p ih =>
    cases q with
    | nil => simp [pathIndices] at same
    | cons c q =>
      cases b <;> cases c <;> simp [pathIndices] at same ⊢ <;> exact ih same

/-- Exchanging two disjoint products publishes their actual old Nodes and
moves their outgoing edges. The owned tree and typed leaf observation survive.
A separate theorem is needed for full internal payload representations after
updates if product payloads may depend on their descendants. -/
theorem occurrence_exchange {payload : Val → Int} {h : Vesper.StrongUpdate.Graph.Store}
    (tree : OwnedTree UInt64 h) {slot : UInt64} {base : Nat}
    (owner : tree.root slot = some base)
    {root field : Ty} {before : TypedValue root} {p q : Path}
    (validP : root.at p = some field) (validQ : root.at q = some field)
    (apart : ¬ Ovl p q) (rep : RepresentsAt payload h base before.val) :
    ∃ i j,
      StoreWalk h base (pathIndices p) i ∧ StoreWalk h base (pathIndices q) j ∧ i ≠ j ∧
      let after := Vesper.StrongUpdate.Graph.publish h [⟨i, h j⟩, ⟨j, h i⟩]
      after i = h j ∧ after j = h i ∧
      (∀ k, k ≠ i → k ≠ j → after k = h k) ∧
      (∃ next : OwnedTree UInt64 after, next.root = tree.root ∧
        StoreWalk after base (pathIndices p) i ∧ StoreWalk after base (pathIndices q) j) ∧
      LeafView (fun v => leafNode (payload v)) after base (swapValues p q validP validQ before) := by
  obtain ⟨i, nP, walkP, _, readP, _⟩ := representsAt_walk_exists rep before.property validP
  obtain ⟨j, nQ, walkQ, _, readQ, _⟩ := representsAt_walk_exists rep before.property validQ
  have distinct : i ≠ j := by
    intro eq
    subst j
    have left := lift_walk (.root owner) walkP
    have right := lift_walk (.root owner) walkQ
    have same := (Vesper.StrongUpdate.Graph.owned_tree_walk_unique tree left right).2
    simp only [List.nil_append] at same
    have paths := pathIndices_inj same
    subst q
    exact apart (.inl (pre_refl p))
  let after := Vesper.StrongUpdate.Graph.publish h [⟨i, h j⟩, ⟨j, h i⟩]
  have left : after i = h j := by
    simp [after, Vesper.StrongUpdate.Graph.publish, readQ]
  have right : after j = h i := by
    simp [after, Vesper.StrongUpdate.Graph.publish, readP, readQ, distinct]
  have frame : ∀ k, k ≠ i → k ≠ j → after k = h k := by
    intro k neI neJ
    simp [after, Vesper.StrongUpdate.Graph.publish, readP, readQ, neI.symm, neJ.symm]
  refine ⟨i, j, walkP, walkQ, distinct, left, right, frame, ?_, ?_⟩
  · exact exchange_paths tree owner walkP walkQ apart left right frame
  · exact exchange_leaves tree owner validP validQ apart before (occurrence_leaf_view rep) walkP walkQ left right frame



noncomputable def repeatedHeap : Vesper.StrongUpdate.Graph.Store :=
  canonicalStore repeatedPcg repeatedFrame copyPayload

noncomputable def repeatedTree : OwnedTree UInt64 repeatedHeap :=
  canonicalTree repeatedPcg repeatedFrame copyPayload

def repeatedBase := address (0, [])
def repeatedLeft := address (0, [false])
def repeatedRight := address (0, [true])

def repeatedLeftNode : Node :=
  pairNode (-1) (address (0, [false, false])) (address (0, [false, true]))

def repeatedRightNode : Node :=
  pairNode (-1) (address (0, [true, false])) (address (0, [true, true]))

theorem repeated_live : Occupied repeatedPcg repeatedFrame (0, []) :=
  ⟨⟨repeatedTy, rfl⟩, by simp [Occurs]⟩

theorem repeated_root : repeatedTree.root 0 = some repeatedBase := by
  change canonicalRoot repeatedPcg 0 = some repeatedBase
  have full : FullSlot repeatedPcg 0 := ⟨repeatedTy, rfl⟩
  simp [canonicalRoot, full, repeatedBase]

theorem repeated_rep :
    RepresentsAt copyPayload repeatedHeap repeatedBase repeatedVal := by
  apply canonical_rep repeated_live
  simp [valueAt, repeatedFrame, Frame.get]

theorem repeated_root_hit :
    repeatedHeap repeatedBase = some (pairNode (-1) repeatedLeft repeatedRight) := by
  have hit := store_at (payload := copyPayload) repeated_live
  simpa [repeatedHeap, repeatedBase, repeatedLeft, repeatedRight, nodeFor,
    valueAt, repeatedFrame, Frame.get, repeatedVal, copyPayload, childKey] using hit

theorem repeated_left_hit : repeatedHeap repeatedLeft = some repeatedLeftNode := by
  have shape : valueAt repeatedFrame (0, []) =
      .pair (.pair (.nat 11) (.nat 28)) (.pair (.nat 11) (.nat 28)) := by
    simp [valueAt, repeatedFrame, Frame.get, repeatedVal]
  have hit := store_at (payload := copyPayload) (child_occupied repeated_live shape false)
  simpa [repeatedHeap, repeatedLeft, repeatedLeftNode, nodeFor, valueAt,
    repeatedFrame, Frame.get, repeatedVal, copyPayload, childKey, Val.at] using hit

theorem repeated_right_hit : repeatedHeap repeatedRight = some repeatedRightNode := by
  have shape : valueAt repeatedFrame (0, []) =
      .pair (.pair (.nat 11) (.nat 28)) (.pair (.nat 11) (.nat 28)) := by
    simp [valueAt, repeatedFrame, Frame.get, repeatedVal]
  have hit := store_at (payload := copyPayload) (child_occupied repeated_live shape true)
  simpa [repeatedHeap, repeatedRight, repeatedRightNode, nodeFor, valueAt,
    repeatedFrame, Frame.get, repeatedVal, copyPayload, childKey, Val.at] using hit

theorem repeated_equal_payload_distinct_edges :
    repeatedLeftNode.payload = repeatedRightNode.payload ∧
      repeatedLeftNode.field 0 ≠ repeatedRightNode.field 0 := by
  constructor
  · rfl
  · change some (address (0, [false, false])) ≠ some (address (0, [true, false]))
    intro hit
    have same := address_inj (Option.some.inj hit)
    cases same

theorem repeated_left_walk :
    StoreWalk repeatedHeap repeatedBase (pathIndices [false]) repeatedLeft := by
  exact .step repeated_root_hit (by simp [pairNode, binaryFields]) .refl

theorem repeated_right_walk :
    StoreWalk repeatedHeap repeatedBase (pathIndices [true]) repeatedRight := by
  exact .step repeated_root_hit (by simp [pairNode, binaryFields]) .refl

theorem repeated_swap_typed :
    TyS [] repeatedPcg (.swap ⟨.own 0, [false]⟩ ⟨.own 0, [true]⟩) repeatedPcg := by
  apply TyS.swap (t := .pair .nat .nat)
  · trivial
  · rfl
  · rfl
  · exact .inr (by simp [Ovl, Pre])

def repeatedBefore : TypedValue repeatedTy := ⟨repeatedVal, repeated_copy_initialized.1⟩

/-- Equal-valued children still occupy distinct cells. Publishing the two
old nodes swaps their distinct child edges, not their extensional value
encodings; the real path verifier and leaf observation remain valid. -/
theorem repeated_physical_exchange :
    let after := Vesper.StrongUpdate.Graph.publish repeatedHeap
      [⟨repeatedLeft, repeatedHeap repeatedRight⟩, ⟨repeatedRight, repeatedHeap repeatedLeft⟩]
    after repeatedLeft = some repeatedRightNode ∧
    after repeatedRight = some repeatedLeftNode ∧
    ∃ next : OwnedTree UInt64 after, next.root = repeatedTree.root ∧
      Vesper.UpdateCorrespondence.verifyPath (treeEnvironment next) after
        ⟨0, pathWords [false]⟩ = some (repeatedLeft, true) ∧
      Vesper.UpdateCorrespondence.verifyPath (treeEnvironment next) after
        ⟨0, pathWords [true]⟩ = some (repeatedRight, true) ∧
      LeafView (fun v => leafNode (copyPayload v)) after repeatedBase
        (swapValues [false] [true]
          (show repeatedTy.at [false] = some (.pair .nat .nat) by rfl)
          (show repeatedTy.at [true] = some (.pair .nat .nat) by rfl) repeatedBefore) := by
  let after := Vesper.StrongUpdate.Graph.publish repeatedHeap
    [⟨repeatedLeft, repeatedHeap repeatedRight⟩, ⟨repeatedRight, repeatedHeap repeatedLeft⟩]
  have separate : repeatedLeft ≠ repeatedRight := repeated_distinct_children
  have left : after repeatedLeft = repeatedHeap repeatedRight := by
    simp [after, Vesper.StrongUpdate.Graph.publish, repeated_right_hit]
  have right : after repeatedRight = repeatedHeap repeatedLeft := by
    simp [after, Vesper.StrongUpdate.Graph.publish, repeated_left_hit, repeated_right_hit, separate]
  have frame : ∀ k, k ≠ repeatedLeft → k ≠ repeatedRight → after k = repeatedHeap k := by
    intro k neI neJ
    simp [after, Vesper.StrongUpdate.Graph.publish, repeated_left_hit, repeated_right_hit, neI.symm, neJ.symm]
  have apart : ¬ Ovl [false] [true] := by simp [Ovl, Pre]
  obtain ⟨next, same, lp, rq⟩ := exchange_paths repeatedTree repeated_root
    repeated_left_walk repeated_right_walk apart left right frame
  have root : next.root 0 = some repeatedBase := by rw [same]; exact repeated_root
  refine ⟨left.trans repeated_right_hit, right.trans repeated_left_hit, next, same,
    Vesper.UpdateCorrespondence.owned_path next root [false] lp,
    Vesper.UpdateCorrespondence.owned_path next root [true] rq, ?_⟩
  exact exchange_leaves repeatedTree repeated_root
    (show repeatedTy.at [false] = some (.pair .nat .nat) by rfl)
    (show repeatedTy.at [true] = some (.pair .nat .nat) by rfl)
    apart repeatedBefore (occurrence_leaf_view repeated_rep)
    repeated_left_walk repeated_right_walk left right frame



def repeatedVersion : Vesper.UpdateCorrespondence.Version := ⟨0, 0, 0⟩

def repeatedArgL : FieldArgument :=
  ⟨0, [false], .mut, .pair .nat .nat, repeatedVersion, Vesper.UpdateCorrespondence.otherValue 1⟩

def repeatedArgR : FieldArgument :=
  ⟨0, [true], .mut, .pair .nat .nat, repeatedVersion, Vesper.UpdateCorrespondence.otherValue 0⟩

def repeatedArgs : List FieldArgument := [repeatedArgL, repeatedArgR]

def repeatedActuals : List Actual :=
  [⟨repeatedArgL.loan, repeatedLeft, repeatedArgL.result⟩,
   ⟨repeatedArgR.loan, repeatedRight, repeatedArgR.result⟩]

def repeatedCallee : Fn := ⟨[], repeatedArgs.map FieldArgument.parameter, [], []⟩

theorem repeated_call_typed :
    TyS [repeatedCallee] repeatedPcg
      (.call 0 [] (repeatedArgs.map FieldArgument.source)) repeatedPcg := by
  apply TyS.call (F := repeatedCallee)
  · rfl
  · trivial
  · simp [repeatedArgs, repeatedArgL, repeatedArgR, repeatedCallee, FieldArgument.parameter,
      FieldArgument.source, BorsOK, Pcg.read, repeatedPcg, repeatedTy, Sh.at, Sh.full?, Pcg.Writable]
  · simp [repeatedArgs, repeatedArgL, repeatedArgR, repeatedCallee, FieldArgument.parameter,
      FieldArgument.source, argList, AllCompat, Compat, Place.Disj, Ovl, Pre]

theorem repeated_resolved :
    resolveFields (treeEnvironment repeatedTree) repeatedHeap repeatedArgs = some repeatedActuals := by
  have left := Vesper.UpdateCorrespondence.owned_path repeatedTree repeated_root [false] repeated_left_walk
  have right := Vesper.UpdateCorrespondence.owned_path repeatedTree repeated_root [true] repeated_right_walk
  simp [resolveFields, repeatedArgs, repeatedArgL, repeatedArgR, repeatedActuals,
    FieldArgument.loan, left, right]

theorem repeated_actual_originals :
    originals repeatedHeap repeatedActuals = [some repeatedLeftNode, some repeatedRightNode] := by
  simp [originals, repeatedActuals, repeated_left_hit, repeated_right_hit]

theorem repeated_actual_arguments :
    arguments repeatedHeap repeatedActuals =
      [⟨repeatedLeft, some repeatedRightNode⟩, ⟨repeatedRight, some repeatedLeftNode⟩] := by
  unfold arguments
  rw [repeated_actual_originals]
  simp [repeatedActuals, repeatedArgL, repeatedArgR,
    FieldArgument.loan, Vesper.UpdateCorrespondence.prepare, Vesper.UpdateCorrespondence.otherValue]

/-- Actual T-CallProj over the duplicated copy products is certified using the
canonical occurrence model, with the two actual original Nodes in the snapshot.
The dependent callee swaps those Nodes rather than re-encoding Val. -/
theorem repeated_call_certified :
    SnapshotRep copyPayload repeatedHeap repeatedFrame repeatedArgs repeatedActuals
      (originals repeatedHeap repeatedActuals) ∧
    certified (treeEnvironment repeatedTree) repeatedHeap (pathPool repeatedActuals)
      (packRows 0 repeatedActuals) = true ∧
    (arguments repeatedHeap repeatedActuals).Pairwise Vesper.StrongUpdate.Graph.Compatible := by
  have frameTyped : FrameOK [repeatedCallee] [] 0 repeatedFrame repeatedPcg := by
    refine ⟨repeated_frame_ok.vals, repeated_frame_ok.slots, repeatedPcg, .nil _, ?_⟩
    intro sh mem
    simp [repeatedPcg] at mem
    subst sh
    simp [Sh.dropOK, repeatedTy, Ty.kind, Mode.join, Mode.Le]
  have fulls : ∀ a ∈ repeatedArgs, FullSlot repeatedPcg a.slot := by
    intro a mem
    simp [repeatedArgs] at mem
    rcases mem with rfl | rfl <;> exact ⟨repeatedTy, rfl⟩
  have fits : (repeatedArgs.flatMap fun a => pathWords a.path).length < UInt64.size := by
    decide
  have compatible : PayloadCompatible repeatedPcg repeatedFrame copyPayload (fun _ _ _ => True) := by
    intro _ _ _ _ _
    exact ⟨trivial, trivial⟩
  obtain ⟨xs, resolved, snapshot, cert, permissions, _⟩ :=
    canonical_typed_field_call copyPayload repeatedArgs frameTyped fulls
      (show [repeatedCallee][0]? = some repeatedCallee by rfl)
      rfl repeated_call_typed fits (fun _ _ _ => True) compatible
  change resolveFields (treeEnvironment repeatedTree) repeatedHeap repeatedArgs = some xs at resolved
  rw [repeated_resolved] at resolved
  cases resolved
  exact ⟨snapshot, cert, permissions⟩



theorem repeated_valid_pair_sources :
    Valid (fun parent _ _ => parent = -1) repeatedHeap := by
  apply canonical_valid
  intro key a b live shape
  simp [copyPayload]

/-- The constructed ownership tree does not bypass an incompatible refinement:
the root's real product child has payload -1. -/
theorem repeated_rejects_incompatible_relation :
    ¬ Valid (fun _ _ child => child ≠ -1) repeatedHeap := by
  intro checked
  have compatible := canonical_valid_iff.mp checked
  have shape : valueAt repeatedFrame (0, []) =
      .pair (.pair (.nat 11) (.nat 28)) (.pair (.nat 11) (.nat 28)) := by
    simp [valueAt, repeatedFrame, Frame.get, repeatedVal]
  have impossible := compatible (0, []) _ _ repeated_live shape
  simp [copyPayload] at impossible

/-- Returning the first snapshot node in place of the second is wrong even
when the two source products and their payloads are equal. -/
theorem repeated_wrong_snapshot_is_not_exchange :
    Vesper.UpdateCorrespondence.otherValue 0 (originals repeatedHeap repeatedActuals) ≠
      repeatedRightNode := by
  rw [repeated_actual_originals]
  change repeatedLeftNode ≠ repeatedRightNode
  intro same
  exact repeated_equal_payload_distinct_edges.2 (congrArg (fun n => n.field 0) same)


end Vesper.OccurrenceRepresentation

#print axioms Vesper.OccurrenceRepresentation.pathCode_positive
#print axioms Vesper.OccurrenceRepresentation.pathCode_inj
#print axioms Vesper.OccurrenceRepresentation.slotPath_inj
#print axioms Vesper.OccurrenceRepresentation.address_inj
#print axioms Vesper.OccurrenceRepresentation.occurs_append
#print axioms Vesper.OccurrenceRepresentation.child_occupied
#print axioms Vesper.OccurrenceRepresentation.child_value
#print axioms Vesper.OccurrenceRepresentation.child_distinct
#print axioms Vesper.OccurrenceRepresentation.keyAt_hit
#print axioms Vesper.OccurrenceRepresentation.keyAt_sound
#print axioms Vesper.OccurrenceRepresentation.store_at
#print axioms Vesper.OccurrenceRepresentation.canonical_rep
#print axioms Vesper.OccurrenceRepresentation.node_payload
#print axioms Vesper.OccurrenceRepresentation.parent_child
#print axioms Vesper.OccurrenceRepresentation.canonical_field
#print axioms Vesper.OccurrenceRepresentation.canonical_valid
#print axioms Vesper.OccurrenceRepresentation.canonical_resident
#print axioms Vesper.OccurrenceRepresentation.canonical_frame_resident
#print axioms Vesper.OccurrenceRepresentation.repeated_occurrence_resident
#print axioms Vesper.OccurrenceRepresentation.repeated_occurrence_valid
#print axioms Vesper.OccurrenceRepresentation.repeated_distinct_children
#print axioms Vesper.OccurrenceRepresentation.canonical_valid_iff
#print axioms Vesper.OccurrenceRepresentation.representsAt_root
#print axioms Vesper.OccurrenceRepresentation.representsAt_walk_exists
#print axioms Vesper.OccurrenceRepresentation.occurrence_represented_path
#print axioms Vesper.OccurrenceRepresentation.resolve_fields_at
#print axioms Vesper.OccurrenceRepresentation.typed_field_call_at
#print axioms Vesper.OccurrenceRepresentation.canonical_typed_field_call
#print axioms Vesper.OccurrenceRepresentation.occurrence_leaf_view
#print axioms Vesper.OccurrenceRepresentation.occurrence_exchange
#print axioms Vesper.OccurrenceRepresentation.repeated_live
#print axioms Vesper.OccurrenceRepresentation.repeated_root
#print axioms Vesper.OccurrenceRepresentation.repeated_rep
#print axioms Vesper.OccurrenceRepresentation.repeated_root_hit
#print axioms Vesper.OccurrenceRepresentation.repeated_left_hit
#print axioms Vesper.OccurrenceRepresentation.repeated_right_hit
#print axioms Vesper.OccurrenceRepresentation.repeated_equal_payload_distinct_edges
#print axioms Vesper.OccurrenceRepresentation.repeated_left_walk
#print axioms Vesper.OccurrenceRepresentation.repeated_right_walk
#print axioms Vesper.OccurrenceRepresentation.repeated_swap_typed
#print axioms Vesper.OccurrenceRepresentation.repeated_physical_exchange
#print axioms Vesper.OccurrenceRepresentation.repeated_call_typed
#print axioms Vesper.OccurrenceRepresentation.repeated_resolved
#print axioms Vesper.OccurrenceRepresentation.repeated_actual_originals
#print axioms Vesper.OccurrenceRepresentation.repeated_actual_arguments
#print axioms Vesper.OccurrenceRepresentation.repeated_call_certified
#print axioms Vesper.OccurrenceRepresentation.repeated_valid_pair_sources
#print axioms Vesper.OccurrenceRepresentation.repeated_rejects_incompatible_relation
#print axioms Vesper.OccurrenceRepresentation.repeated_wrong_snapshot_is_not_exchange

namespace Vesper.PartialOccurrenceRepresentation
open Vesper.Metatheory.Places
open Vesper.OccurrenceRepresentation (Key address address_inj childKey child_distinct parentFor
  parent_child RepresentsAt leafNode pairNode binaryFields representsAt_root)
open Vesper.StrongUpdate.Graph (Node OwnedTree Valid StoreWalk)
open Vesper.TypedPlaceRefinements (pathIndices)
open Vesper.UpdateCorrespondence (verifyPath treeEnvironment pathWords owned_path)

/-- A finite root table for physical owner-frame/local pairs. No separate
owner roots for borrow slots. The producer must provide a representable
injective table for the actual finite stack. -/
structure RootTable (st : List Frame) where
  encode : Nat → Nat → UInt64
  decode : UInt64 → Option (Nat × Nat)
  inverse : ∀ slot pos x, decode slot = some (pos,x) → encode pos x = slot
  complete : ∀ pos fr x v, st[pos]? = some fr → fr.own[x]? = some v →
    decode (encode pos x) = some (pos,x)

def rootValue {st : List Frame} (table : RootTable st) (slot : UInt64) : Val :=
  match table.decode slot with
  | some (pos,x) => stGet st pos x
  | none => .undef

def partialValue {st : List Frame} (table : RootTable st) (key : Key) : Val :=
  (rootValue table key.1).at key.2

/-- An uninitialized cell has no graph node or incoming field edge. A
partially initialized product can still be a structural parent, but that
does not make its whole value readable through the PCG. -/
def Live {st : List Frame} (table : RootTable st) (key : Key) : Prop :=
  partialValue table key ≠ .undef

def optionalChild (key : Key) (bit : Bool) (v : Val) : Option Nat :=
  if v = .undef then none else some (address (childKey key bit))

def partialNode (payload : Val → Int) (key : Key) (v : Val) : Node :=
  match v with
  | .pair a b =>
    ⟨payload (.pair a b), fun k =>
      if k = 0 then optionalChild key false a
      else if k = 1 then optionalChild key true b else none⟩
  | v => leafNode (payload v)

theorem child_value_at {st : List Frame} {table : RootTable st} {key : Key} {a b : Val}
    (shape : partialValue table key = .pair a b) :
    partialValue table (childKey key false) = a ∧ partialValue table (childKey key true) = b := by
  constructor <;> simp [partialValue, childKey, at_append] <;>
    rw [show (rootValue table key.1).at key.2 = .pair a b from shape] <;> simp [Val.at]

theorem partial_node_payload (payload : Val → Int) (key : Key) (v : Val) :
    (partialNode payload key v).payload = payload v := by cases v <;> rfl

noncomputable def partialKeyAt {st : List Frame} (table : RootTable st) (addr : Nat) : Option Key := by
  classical
  exact if h : ∃ key : Key, Live table key ∧ address key = addr then
    some (Classical.choose h) else none

theorem partial_key_hit {st : List Frame} {table : RootTable st} {key : Key}
    (live : Live table key) : partialKeyAt table (address key) = some key := by
  classical
  unfold partialKeyAt
  split
  · rename_i h
    have same := address_inj (Classical.choose_spec h).2
    rw [same]
  · rename_i no
    exact False.elim (no ⟨key, live, rfl⟩)

theorem partial_key_sound {st : List Frame} {table : RootTable st} {addr : Nat} {key : Key}
    (hit : partialKeyAt table addr = some key) :
    Live table key ∧ address key = addr := by
  classical
  unfold partialKeyAt at hit
  split at hit
  · rename_i h
    have eq := Option.some.inj hit
    rw [← eq]
    exact Classical.choose_spec h
  · simp at hit

noncomputable def partialStore {st : List Frame} (table : RootTable st) (payload : Val → Int) :
    Vesper.StrongUpdate.Graph.Store :=
  fun i => (partialKeyAt table i).map (fun key => partialNode payload key (partialValue table key))

theorem partial_store_at {st : List Frame} {table : RootTable st} {payload : Val → Int} {key : Key}
    (live : Live table key) :
    partialStore table payload (address key) = some (partialNode payload key (partialValue table key)) := by
  simp [partialStore, partial_key_hit live]

theorem partial_store_absent {st : List Frame} {table : RootTable st} {payload : Val → Int} {key : Key}
    (absent : partialValue table key = .undef) :
    partialStore table payload (address key) = none := by
  classical
  unfold partialStore partialKeyAt
  split
  · rename_i h
    have eq := address_inj (Classical.choose_spec h).2
    have live := (Classical.choose_spec h).1
    exact False.elim (live (by rwa [eq]))
  · rfl

noncomputable def partialParent {st : List Frame} (table : RootTable st) :
    Nat → Option (Sum UInt64 (Nat × Nat)) :=
  fun i => (partialKeyAt table i).map parentFor

noncomputable def partialRoot {st : List Frame} (table : RootTable st) (slot : UInt64) : Option Nat := by
  classical
  exact if Live table (slot,[]) then some (address (slot,[])) else none

theorem partial_field {st : List Frame} {table : RootTable st} {payload : Val → Int}
    {i : Nat} {n : Node} {k j : Nat}
    (hit : partialStore table payload i = some n) (edge : n.field k = some j) :
    ∃ key a b bit, Live table key ∧ address key = i ∧
      partialValue table key = .pair a b ∧ n.payload = payload (.pair a b) ∧
      Live table (childKey key bit) ∧ k = (if bit then 1 else 0) ∧
      j = address (childKey key bit) := by
  cases keys : partialKeyAt table i with
  | none => simp [partialStore, keys] at hit
  | some key =>
    have facts := partial_key_sound keys
    have eq : partialNode payload key (partialValue table key) = n := by
      simpa [partialStore, keys] using hit
    subst n
    cases shape : partialValue table key with
    | nat _ => simp [partialNode, shape, leafNode] at edge
    | buf => simp [partialNode, shape, leafNode] at edge
    | hdl _ => simp [partialNode, shape, leafNode] at edge
    | undef => simp [partialNode, shape, leafNode] at edge
    | pair a b =>
      by_cases zero : k = 0
      · by_cases present : a = .undef
        · simp [partialNode, shape, optionalChild, zero, present] at edge
        · have next : Live table (childKey key false) := by
            simpa [Live, (child_value_at shape).1] using present
          exact ⟨key,a,b,false,facts.1,facts.2,shape,by simp [partial_node_payload],next,
            zero,by simpa [partialNode, shape, optionalChild, zero, present] using edge.symm⟩
      · by_cases one : k = 1
        · by_cases present : b = .undef
          · simp [partialNode, shape, optionalChild, one, present] at edge
          · have next : Live table (childKey key true) := by
              simpa [Live, (child_value_at shape).2] using present
            exact ⟨key,a,b,true,facts.1,facts.2,shape,by simp [partial_node_payload],next,
              one,by simpa [partialNode, shape, optionalChild, zero, one, present] using edge.symm⟩
        · simp [partialNode, shape, zero, one] at edge

noncomputable def partialTree {st : List Frame} (table : RootTable st) (payload : Val → Int) :
    OwnedTree UInt64 (partialStore table payload) := by
  classical
  refine ⟨partialRoot table, partialParent table, ?_, ?_⟩
  · intro slot i hit
    unfold partialRoot at hit
    split at hit
    · rename_i live
      have eq := Option.some.inj hit
      subst i
      exact ⟨⟨_, partial_store_at live⟩,
        by simp [partialParent, partial_key_hit live, parentFor]⟩
    · simp at hit
  · intro i n k j _ hit edge
    obtain ⟨key,a,b,bit,live,here,shape,_,next,rfl,rfl⟩ := partial_field hit edge
    exact ⟨⟨_, partial_store_at next⟩,
      by simp [partialParent, partial_key_hit next, parent_child, here]⟩

/-- Graph validity is genuinely about present physical edges, not merely
the PCG. Moved holes do not demand a relation to a fabricated value. -/
def PartialCompatible {st : List Frame} (table : RootTable st) (payload : Val → Int)
    (rel : Vesper.StrongUpdate.Graph.Relation) : Prop :=
  ∀ key a b, Live table key → partialValue table key = .pair a b →
    (a ≠ .undef → rel (payload (.pair a b)) 0 (payload a)) ∧
    (b ≠ .undef → rel (payload (.pair a b)) 1 (payload b))

theorem partial_valid {st : List Frame} {table : RootTable st} {payload : Val → Int}
    {rel : Vesper.StrongUpdate.Graph.Relation}
    (compatible : PartialCompatible table payload rel) :
    Valid rel (partialStore table payload) := by
  intro i n hit k j edge
  obtain ⟨key,a,b,bit,live,_,shape,pay,next,rfl,rfl⟩ := partial_field hit edge
  refine ⟨_, partial_store_at next, ?_⟩
  have ok := compatible key a b live shape
  rw [pay, partial_node_payload]
  cases bit
  · rw [(child_value_at shape).1]
    exact ok.1 (by simpa [Live, (child_value_at shape).1] using next)
  · rw [(child_value_at shape).2]
    exact ok.2 (by simpa [Live, (child_value_at shape).2] using next)

/-- Every genuinely initialized subtree has the complete occurrence
representation of #12464, even when an unrelated ancestor/sibling is
partially moved. -/
theorem initialized_rep {st : List Frame} {table : RootTable st} {payload : Val → Int}
    {key : Key} {v : Val} {ty : Ty}
    (shape : partialValue table key = v) (typed : VT v ty) :
    RepresentsAt payload (partialStore table payload) (address key) v := by
  have live : Live table key := by
    rw [Live, shape]
    intro empty
    rw [empty] at typed
    exact vt_not_undef typed
  induction v generalizing key ty with
  | nat n => simpa [RepresentsAt, partialNode, shape] using (partial_store_at (payload := payload) live)
  | buf => simpa [RepresentsAt, partialNode, shape] using (partial_store_at (payload := payload) live)
  | hdl r => simpa [RepresentsAt, partialNode, shape] using (partial_store_at (payload := payload) live)
  | undef => exact False.elim (vt_not_undef typed)
  | pair a b ihA ihB =>
    cases ty <;> simp [VT] at typed
    rename_i ta tb
    have aPresent : a ≠ .undef := by
      intro empty
      rw [empty] at typed
      exact vt_not_undef typed.1
    have bPresent : b ≠ .undef := by
      intro empty
      rw [empty] at typed
      exact vt_not_undef typed.2
    refine ⟨address (childKey key false), address (childKey key true), ?_, child_distinct key,
      ihA (child_value_at shape).1 typed.1 (by simpa [Live, (child_value_at shape).1] using aPresent),
      ihB (child_value_at shape).2 typed.2 (by simpa [Live, (child_value_at shape).2] using bPresent)⟩
    have hit := partial_store_at (payload := payload) live
    rw [shape] at hit
    have same : partialNode payload key (.pair a b) =
        pairNode (payload (.pair a b)) (address (childKey key false)) (address (childKey key true)) := by
      unfold partialNode pairNode Vesper.OccurrenceRepresentation.binaryFields
      simp [optionalChild, aPresent, bPresent]
    rw [same] at hit
    exact hit

/-- Root-to-target walk needs only a typed subvalue. The whole ancestor
does not need to be fully initialized. -/
theorem initialized_walk {st : List Frame} {table : RootTable st} {payload : Val → Int}
    (key : Key) (path : Path) {ty : Ty}
    (typed : VT ((partialValue table key).at path) ty) :
    StoreWalk (partialStore table payload) (address key) (pathIndices path)
      (address (key.1, key.2 ++ path)) := by
  induction path generalizing key with
  | nil =>
    cases key
    simpa [pathIndices] using (StoreWalk.refl (h := partialStore table payload))
  | cons bit path ih =>
    have live : Live table key := by
      intro empty
      rw [empty, undef_at] at typed
      exact vt_not_undef typed
    cases shape : partialValue table key with
    | nat n => cases bit <;> simp [shape, Val.at] at typed <;> exact False.elim (vt_not_undef typed)
    | buf => cases bit <;> simp [shape, Val.at] at typed <;> exact False.elim (vt_not_undef typed)
    | hdl r => cases bit <;> simp [shape, Val.at] at typed <;> exact False.elim (vt_not_undef typed)
    | undef => exact False.elim (live shape)
    | pair a b =>
      have hit := partial_store_at (payload := payload) live
      rw [shape] at hit
      cases bit
      · have t : VT ((partialValue table (childKey key false)).at path) ty := by
          simpa [shape, Val.at, (child_value_at shape).1] using typed
        have present : a ≠ .undef := by
          intro empty
          rw [(child_value_at shape).1, empty, undef_at] at t
          exact vt_not_undef t
        have edge : (partialNode payload key (.pair a b)).field 0 =
            some (address (childKey key false)) := by simp [partialNode, optionalChild, present]
        simpa [pathIndices, childKey, List.append_assoc] using
          (StoreWalk.step hit edge (ih (childKey key false) t))
      · have t : VT ((partialValue table (childKey key true)).at path) ty := by
          simpa [shape, Val.at, (child_value_at shape).2] using typed
        have present : b ≠ .undef := by
          intro empty
          rw [(child_value_at shape).2, empty, undef_at] at t
          exact vt_not_undef t
        have edge : (partialNode payload key (.pair a b)).field 1 =
            some (address (childKey key true)) := by simp [partialNode, optionalChild, present]
        simpa [pathIndices, childKey, List.append_assoc] using
          (StoreWalk.step hit edge (ih (childKey key true) t))

theorem partial_root_path {st : List Frame} {table : RootTable st}
    (payload : Val → Int) {slot : UInt64} {path : Path} {ty : Ty}
    (typed : VT ((rootValue table slot).at path) ty) :
    verifyPath (treeEnvironment (partialTree table payload))
      (partialStore table payload) ⟨slot, pathWords path⟩ = some (address (slot,path), true) ∧
    RepresentsAt payload (partialStore table payload) (address (slot,path)) ((rootValue table slot).at path) := by
  have live : Live table (slot,[]) := by
    intro empty
    have gone : rootValue table slot = .undef := by simpa [partialValue] using empty
    rw [gone, undef_at] at typed
    exact vt_not_undef typed
  have root : (partialTree table payload).root slot = some (address (slot,[])) := by
    change partialRoot table slot = _
    simp [partialRoot, live]
  have walk := initialized_walk (table := table) (payload := payload) (slot,[]) path
    (by simpa [partialValue] using typed)
  exact ⟨owned_path (partialTree table payload) root path (by simpa using walk),
    initialized_rep rfl typed⟩


theorem physical_root_value {st : List Frame} (table : RootTable st) {loc : Loc} {ty : Ty}
    (typed : VT ((stGet st loc.pos loc.x).at loc.path) ty) :
    rootValue table (table.encode loc.pos loc.x) = stGet st loc.pos loc.x := by
  have pos := stGet_lt typed
  let fr := st[loc.pos]
  have frameHit : st[loc.pos]? = some fr := List.getElem?_eq_getElem pos
  have valEq : stGet st loc.pos loc.x = fr.get loc.x := by simp [stGet, frameHit]
  have initialized : VT ((fr.get loc.x).at loc.path) ty := by rwa [valEq] at typed
  have ix := get_lt initialized
  let v := fr.own[loc.x]
  have valHit : fr.own[loc.x]? = some v := List.getElem?_eq_getElem ix
  simp [rootValue, table.complete _ _ _ _ frameHit valHit]

/-- Resolve the actual caller location directly from the existing model.
A borrowed source root names its original owned frame/local and full
path, not a fresh graph owner. This theorem covers partial local roots
and reborrows independently of the separate capability-recovery module. -/
theorem resolved_graph_path {P : Prog} {pre : List Frame} {fr : Frame} {G : Pcg}
    {q : Vesper.Metatheory.Places.Place} {mu : Mu} {ty : Ty}
    (stack : StackOK P (pre ++ [fr]))
    (frame : FrameOK P pre pre.length fr G)
    (read : G.read q = some ty) (writable : mu = .mut → G.Writable q)
    (table : RootTable (pre ++ [fr])) (payload : Val → Int) :
    let loc := resolve pre.length fr (q,(mu,ty))
    let slot := table.encode loc.pos loc.x
    let key : Key := (slot,loc.path)
    (∃ owner H, (pre ++ [fr])[loc.pos]? = some owner ∧
      FrameOK P (pre ++ [fr]) loc.pos owner H ∧
      (owner.get loc.x).at loc.path = rd pre fr q) ∧
    verifyPath (treeEnvironment (partialTree table payload))
      (partialStore table payload) ⟨slot, pathWords loc.path⟩ = some (address key,true) ∧
    RepresentsAt payload (partialStore table payload) (address key) (rd pre fr q) ∧
    loc.mu = mu ∧
    (match q.root with
      | .own _ => loc.pos = pre.length
      | .bor b => ∃ original, fr.slots[b]? = some original ∧
          loc.pos = original.pos ∧ loc.x = original.x ∧
          loc.path = original.path ++ q.path ∧
          (mu = .mut → original.mu = .mut)) := by
  let loc := resolve pre.length fr (q,(mu,ty))
  have sound : SlotOK (pre ++ [fr]) (pre.length+1) loc (mu,ty) :=
    arg_slot_ok (ss := []) (fr1 := fr) frame.vals frame.slots read
      (fun _ => ⟨rfl,rfl⟩)
  have actual : (stGet (pre ++ [fr]) loc.pos loc.x).at loc.path = rd pre fr q := by
    rcases q with ⟨x | b, p⟩
    · simp [loc, resolve, stGet, rd]
    · obtain ⟨original, _, slot, _, older, _, _⟩ := read_bor frame.slots read
      have value : stGet (pre ++ [fr]) original.pos original.x =
          stGet pre original.pos original.x := stGet_congr (getElem_opt_append_lt older)
      simp [loc, resolve, slot, rd, value]
  have pos := stGet_lt sound.2.2
  let owner := (pre ++ [fr])[loc.pos]
  have hit : (pre ++ [fr])[loc.pos]? = some owner := List.getElem?_eq_getElem pos
  obtain ⟨H, ok⟩ := stack.frames _ _ hit
  have value : stGet (pre ++ [fr]) loc.pos loc.x = owner.get loc.x := by simp [stGet, hit]
  have root := physical_root_value table sound.2.2
  have initialized : VT ((rootValue table (table.encode loc.pos loc.x)).at loc.path) ty := by
    rw [root]
    exact sound.2.2
  obtain ⟨verified, rep⟩ := partial_root_path payload initialized
  rw [root, actual] at rep
  refine ⟨⟨owner,H,hit,ok,by rwa [value] at actual⟩, verified, rep, resolve_mu _ _ _, ?_⟩
  rcases q with ⟨x | b,p⟩
  · rfl
  · obtain ⟨original, t0, slot, mode, _, _, _⟩ := read_bor frame.slots read
    have sameMode : mu = .mut → original.mu = .mut := by
      intro hmut
      obtain ⟨t1, cap⟩ := writable hmut
      rw [mode] at cap
      simp at cap
      exact cap.1
    simpa [loc, resolve, slot] using sameMode

/-- The concrete source-model graph after a left field has been moved.
Only the right field remains a live value; the root is a structural
partial parent, not a fully initialized value. -/
def partialExample : Frame := ⟨[.pair .undef (.nat 28)],[],[]⟩
def reborrowExample : Frame := ⟨[],[⟨.mut,0,0,[true]⟩],[]⟩
def partialExampleStack : List Frame := [partialExample,reborrowExample]

def exampleTable : RootTable partialExampleStack := by
  refine ⟨fun _ _ => 0, fun slot => if slot = 0 then some (0,0) else none, ?_, ?_⟩
  · intro slot pos x hit
    by_cases zero : slot = 0
    · exact zero.symm
    · simp [zero] at hit
  · intro pos fr x v hit value
    cases pos with
    | zero =>
      simp [partialExampleStack] at hit
      subst fr
      cases x with
      | zero => rfl
      | succ x => simp [partialExample] at value
    | succ pos =>
      cases pos with
      | zero =>
        simp [partialExampleStack] at hit
        subst fr
        simp [reborrowExample] at value
      | succ pos => simp [partialExampleStack] at hit

def partialPayload : Val → Int
  | .nat n => Int.ofNat n
  | .pair _ _ => -1
  | _ => -2

theorem example_root_shape :
    rootValue exampleTable 0 = .pair .undef (.nat 28) := by rfl

theorem example_moved_node_absent :
    partialStore exampleTable partialPayload (address (0,[false])) = none :=
  partial_store_absent rfl

theorem example_partial_right_path :
    verifyPath (treeEnvironment (partialTree exampleTable partialPayload))
      (partialStore exampleTable partialPayload) ⟨0,pathWords [true]⟩ =
      some (address (0,[true]),true) ∧
    RepresentsAt partialPayload (partialStore exampleTable partialPayload)
      (address (0,[true])) (.nat 28) := by
  exact partial_root_path partialPayload (ty := .nat) (slot := 0) (path := [true]) trivial

theorem example_moved_field_absent :
    let h := partialStore exampleTable partialPayload
    ∃ n, h (address (0,[])) = some n ∧ n.field 0 = none ∧
      n.field 1 = some (address (0,[true])) := by
  have live : Live exampleTable (0,[]) := by
    change Val.pair .undef (.nat 28) ≠ .undef
    intro empty
    cases empty
  refine ⟨_, partial_store_at live, ?_, ?_⟩
  · rfl
  · rfl

theorem example_moved_path_rejected :
    verifyPath (treeEnvironment (partialTree exampleTable partialPayload))
      (partialStore exampleTable partialPayload) ⟨0,pathWords [false]⟩ = none := by
  have live : Live exampleTable (0,[]) := by
    change Val.pair .undef (.nat 28) ≠ .undef
    intro empty
    cases empty
  have root : (partialTree exampleTable partialPayload).root 0 = some (address (0,[])) := by
    change partialRoot exampleTable 0 = _
    simp [partialRoot, live]
  obtain ⟨_, parent⟩ := (partialTree exampleTable partialPayload).root_live _ _ root
  obtain ⟨n, atRoot, absent, _⟩ := example_moved_field_absent
  simp [verifyPath, pathWords, Vesper.UpdateCorrespondence.firstCursor,
    Vesper.UpdateCorrespondence.advance, treeEnvironment, root, parent, atRoot, absent]

theorem example_only_present_edge_valid :
    Valid (fun parent key child => parent = -1 ∧ key = 1 ∧ child = 28)
      (partialStore exampleTable partialPayload) := by
  apply partial_valid
  intro key a b live shape
  -- Keep this control concrete: the only non-leaf is the partial root.
  rcases key with ⟨slot,path⟩
  have slotZero : slot = 0 := by
    by_cases eq : slot = 0
    · exact eq
    · have ne := eq
      have undef : rootValue exampleTable slot = .undef := by simp [rootValue, exampleTable, ne]
      simp [partialValue, Live, undef, undef_at] at live
  subst slot
  cases path with
  | nil =>
    change Val.pair .undef (.nat 28) = .pair a b at shape
    cases shape
    simp [partialPayload]
  | cons bit path =>
    cases bit <;>
      simp [partialValue, example_root_shape, Val.at, undef_at] at shape
    cases path <;> simp [Val.at] at shape


def partialExamplePcg : Pcg := ⟨[.pair (.moved .nat) (.full .nat)],[]⟩
def reborrowExamplePcg : Pcg := ⟨[],[(.mut,.nat)]⟩

theorem example_partial_owner_frame : FrameOK [] [] 0 partialExample partialExamplePcg := by
  refine ⟨?_,trivial,partialExamplePcg,.nil _,?_⟩
  · simp [partialExample, partialExamplePcg, VSL, VS, VT]
  · simp [partialExamplePcg, Done, Sh.dropOK, Ty.kind, Mode.Le]

theorem example_reborrow_frame :
    FrameOK [] [partialExample] 1 reborrowExample reborrowExamplePcg := by
  refine ⟨trivial,?_,reborrowExamplePcg,.nil _,?_⟩
  · simp [reborrowExample, reborrowExamplePcg, SlotsOK, SlotOK, stGet,
      partialExample, Frame.get, Val.at, VT]
  · simp [reborrowExamplePcg, Done]

private theorem example_only_slot {i a : Nat} {l : Loc}
    (hit : slotAt partialExampleStack i a = some l) : i = 1 ∧ a = 0 := by
  cases i with
  | zero => simp [slotAt, partialExampleStack, partialExample] at hit
  | succ i =>
    cases i with
    | zero =>
      cases a with
      | zero => exact ⟨rfl,rfl⟩
      | succ a => simp [slotAt, partialExampleStack, reborrowExample] at hit
    | succ i => simp [slotAt, partialExampleStack] at hit

theorem example_stack_ok : StackOK [] partialExampleStack := by
  constructor
  · change PreOK [] ([partialExample] ++ [reborrowExample])
    apply preOK_snoc.mpr
    refine ⟨?_,reborrowExamplePcg,example_reborrow_frame⟩
    change PreOK [] ([] ++ [partialExample])
    apply preOK_snoc.mpr
    refine ⟨?_,partialExamplePcg,example_partial_owner_frame⟩
    intro i f hit
    simp at hit
  · intro i a j b la lb first second distinct _ _
    obtain ⟨rfl,rfl⟩ := example_only_slot first
    obtain ⟨rfl,rfl⟩ := example_only_slot second
    exact False.elim (distinct.elim (fun h => h rfl) (fun h => h rfl))

theorem example_reborrow_graph_path :
    let loc := resolve 1 reborrowExample (⟨.bor 0,[]⟩,(.mut,.nat))
    loc = ⟨.mut,0,0,[true]⟩ ∧
    verifyPath (treeEnvironment (partialTree exampleTable partialPayload))
      (partialStore exampleTable partialPayload)
      ⟨exampleTable.encode loc.pos loc.x, pathWords loc.path⟩ = some (address (0,[true]),true) ∧
    RepresentsAt partialPayload (partialStore exampleTable partialPayload)
      (address (0,[true])) (.nat 28) := by
  have path := resolved_graph_path (pre := [partialExample]) (fr := reborrowExample)
    (G := reborrowExamplePcg) (q := ⟨.bor 0,[]⟩) (mu := .mut) (ty := .nat)
    example_stack_ok example_reborrow_frame rfl (fun _ => ⟨.nat,rfl⟩)
    exampleTable partialPayload
  exact ⟨rfl,path.2.1,path.2.2.1⟩

theorem example_no_root_capability :
    partialExamplePcg.read ⟨.own 0,[]⟩ = none ∧
      partialExamplePcg.read ⟨.own 0,[false]⟩ = none ∧
      partialExamplePcg.read ⟨.own 0,[true]⟩ = some .nat := by
  exact ⟨rfl,rfl,rfl⟩

end Vesper.PartialOccurrenceRepresentation

#print axioms Vesper.PartialOccurrenceRepresentation.child_value_at
#print axioms Vesper.PartialOccurrenceRepresentation.partial_node_payload
#print axioms Vesper.PartialOccurrenceRepresentation.partial_key_hit
#print axioms Vesper.PartialOccurrenceRepresentation.partial_key_sound
#print axioms Vesper.PartialOccurrenceRepresentation.partial_store_at
#print axioms Vesper.PartialOccurrenceRepresentation.partial_store_absent
#print axioms Vesper.PartialOccurrenceRepresentation.partial_field
#print axioms Vesper.PartialOccurrenceRepresentation.partial_valid
#print axioms Vesper.PartialOccurrenceRepresentation.initialized_rep
#print axioms Vesper.PartialOccurrenceRepresentation.initialized_walk
#print axioms Vesper.PartialOccurrenceRepresentation.partial_root_path
#print axioms Vesper.PartialOccurrenceRepresentation.physical_root_value
#print axioms Vesper.PartialOccurrenceRepresentation.resolved_graph_path
#print axioms Vesper.PartialOccurrenceRepresentation.example_root_shape
#print axioms Vesper.PartialOccurrenceRepresentation.example_moved_node_absent
#print axioms Vesper.PartialOccurrenceRepresentation.example_partial_right_path
#print axioms Vesper.PartialOccurrenceRepresentation.example_moved_field_absent
#print axioms Vesper.PartialOccurrenceRepresentation.example_moved_path_rejected
#print axioms Vesper.PartialOccurrenceRepresentation.example_only_present_edge_valid
#print axioms Vesper.PartialOccurrenceRepresentation.example_partial_owner_frame
#print axioms Vesper.PartialOccurrenceRepresentation.example_reborrow_frame
#print axioms Vesper.PartialOccurrenceRepresentation.example_stack_ok
#print axioms Vesper.PartialOccurrenceRepresentation.example_reborrow_graph_path
#print axioms Vesper.PartialOccurrenceRepresentation.example_no_root_capability
