import MetatheoryPlaces

/-!
A bounded executable certificate for initialized binary product values from
checked raw Place IR Constant/Data rows. This is not a compiler theorem:
the observation must retain the actual SSA IDs, types, nominal constructors,
field names, and Bind roots. Source schema resolution is checked separately.
Only u64, recursively binary ordinary records, and an explicitly abstracted
single-field linear Ticket are admitted. Ticket identity is its observed
construction occurrence, not a physical address.
-/
namespace Vesper.Item7.Initializer
open Vesper.Metatheory.Places

inductive Schema where
  | word
  | token (nominal member : String)
  | product (nominal leftLabel : String) (left : Schema)
      (rightLabel : String) (right : Schema)
  deriving DecidableEq, Repr

def Schema.tag : Schema → String
  | .word => "u64"
  | .token n _ => n
  | .product n _ _ _ _ => n

def Schema.model : Schema → Ty
  | .word => .nat
  | .token _ _ => .hdl
  | .product _ _ l _ r => .pair l.model r.model

inductive RawOp where
  | constant (value : Nat)
  | data (nominal : String) (fields : List (String × Nat))
  deriving DecidableEq, Repr

structure RawRow where
  id : Nat
  tag : String
  op : RawOp
  deriving DecidableEq, Repr

def rowAt (rows : List RawRow) (id : Nat) : Option RawRow :=
  match rows.filter (fun r => r.id == id) with
  | [row] => some row
  | _ => none

-- The wire holds initializer order; the model uses declared field order.
def pairFields (left right : String) : List (String × Nat) → Option (Nat × Nat)
  | [(a,x),(b,y)] =>
    if left == right then none
    else if a == left && b == right then some (x,y)
    else if a == right && b == left then some (y,x)
    else none
  | _ => none

def evalInit (rows : List RawRow) : Nat → Schema → Nat → Option Val
  | 0, _, _ => none
  | fuel+1, schema, id =>
    match rowAt rows id with
    | none => none
    | some r =>
      if r.tag = schema.tag then
        match schema, r.op with
        | .word, .constant n => if n < 2^64 then some (.nat n) else none
        | .token nominal member, .data ctor [(field, child)] =>
          if nominal = ctor ∧ member = field then
            match evalInit rows fuel .word child with
            | some _ => some (.hdl id)
            | none => none
          else none
        | .product nominal leftLabel left rightLabel right, .data ctor fields =>
          if nominal = ctor then
            match pairFields leftLabel rightLabel fields with
            | none => none
            | some (a,b) =>
              match evalInit rows fuel left a, evalInit rows fuel right b with
              | some x, some y => some (.pair x y)
              | _, _ => none
          else none
        | _, _ => none
      else none

theorem evalInit_typed (rows : List RawRow) (fuel : Nat) (schema : Schema) (id : Nat)
    (v : Val) (h : evalInit rows fuel schema id = some v) :
    VT v schema.model := by
  induction fuel generalizing schema id v with
  | zero => simp [evalInit] at h
  | succ fuel ih =>
    cases hr : rowAt rows id with
    | none => simp [evalInit,hr] at h
    | some r =>
      by_cases ht : r.tag = schema.tag
      · cases schema with
        | word =>
          cases ho : r.op with
          | constant n =>
            by_cases hn : n < 2^64
            · simp [evalInit,hr,ht,ho,hn] at h
              subst v
              trivial
            · simp [evalInit,hr,ht,ho,hn] at h
          | data ctor fs => simp [evalInit,hr,ht,ho] at h
        | token nominal member =>
          cases ho : r.op with
          | constant n => simp [evalInit,hr,ht,ho] at h
          | data ctor fs =>
            cases fs with
            | nil => simp [evalInit,hr,ht,ho] at h
            | cons field rest =>
              cases rest with
              | nil =>
                rcases field with ⟨label,child⟩
                by_cases he : nominal = ctor ∧ member = label
                · cases hv : evalInit rows fuel .word child with
                  | none => simp [evalInit,hr,ht,ho,he,hv] at h
                  | some x =>
                    simp [evalInit,hr,ht,ho,he,hv] at h
                    subst v
                    trivial
                · simp [evalInit,hr,ht,ho,he] at h
              | cons next tail => simp [evalInit,hr,ht,ho] at h
        | product nominal leftLabel left rightLabel right =>
          cases ho : r.op with
          | constant n => simp [evalInit,hr,ht,ho] at h
          | data ctor fs =>
            by_cases he : nominal = ctor
            · cases hp : pairFields leftLabel rightLabel fs with
              | none => simp [evalInit,hr,ht,ho,he,hp] at h
              | some ab =>
                rcases ab with ⟨a,b⟩
                cases hx : evalInit rows fuel left a with
                | none => simp [evalInit,hr,ht,ho,he,hp,hx] at h
                | some x =>
                  cases hy : evalInit rows fuel right b with
                  | none => simp [evalInit,hr,ht,ho,he,hp,hx,hy] at h
                  | some y =>
                    simp [evalInit,hr,ht,ho,he,hp,hx,hy] at h
                    subst v
                    exact ⟨ih left a x hx, ih right b y hy⟩
            · simp [evalInit,hr,ht,ho,he] at h
      · simp [evalInit,hr,ht] at h

structure RootBind where
  slot : String
  tag : String
  value : Nat
  schema : Schema
  deriving DecidableEq, Repr

def evalBinds (rows : List RawRow) (fuel : Nat) :
    List RootBind → Option (List Val × List Sh)
  | [] => some ([], [])
  | b :: bs =>
    if b.tag = b.schema.tag then
      match evalInit rows fuel b.schema b.value, evalBinds rows fuel bs with
      | some v, some (vs,ss) => some (v::vs, .full b.schema.model :: ss)
      | _, _ => none
    else none

theorem evalBinds_typed (rows : List RawRow) (fuel : Nat) (bs : List RootBind)
    (vs : List Val) (ss : List Sh)
    (h : evalBinds rows fuel bs = some (vs,ss)) : VSL vs ss := by
  induction bs generalizing vs ss with
  | nil => simp [evalBinds] at h; rcases h with ⟨rfl,rfl⟩; trivial
  | cons b bs ih =>
    by_cases tag : b.tag = b.schema.tag
    · cases hv : evalInit rows fuel b.schema b.value with
      | none => simp [evalBinds,tag,hv] at h
      | some v =>
        cases ht : evalBinds rows fuel bs with
        | none => simp [evalBinds,tag,hv,ht] at h
        | some tails =>
          rcases tails with ⟨tailV,tailS⟩
          simp [evalBinds,tag,hv,ht] at h
          rcases h with ⟨rfl,rfl⟩
          exact ⟨by simpa using evalInit_typed rows fuel b.schema b.value v hv,
            ih tailV tailS ht⟩
    · simp [evalBinds,tag] at h

-- The full capabilities are a result of certificate acceptance, not a
-- separately assumed property of the incoming PCG.
theorem evalBinds_shapes (rows : List RawRow) (fuel : Nat) (bs : List RootBind)
    (vs : List Val) (ss : List Sh) (h : evalBinds rows fuel bs = some (vs,ss)) :
    ss = bs.map (fun b => .full b.schema.model) := by
  induction bs generalizing vs ss with
  | nil => simp [evalBinds] at h; rcases h with ⟨rfl,rfl⟩; rfl
  | cons b bs ih =>
    by_cases tag : b.tag = b.schema.tag
    · cases hv : evalInit rows fuel b.schema b.value with
      | none => simp [evalBinds,tag,hv] at h
      | some v =>
        cases ht : evalBinds rows fuel bs with
        | none => simp [evalBinds,tag,hv,ht] at h
        | some tails =>
          rcases tails with ⟨tailV,tailS⟩
          simp [evalBinds,tag,hv,ht] at h
          rcases h with ⟨rfl,rfl⟩
          simp [ih tailV tailS ht]
    · simp [evalBinds,tag] at h

theorem full_path (p : Path) (t : Ty) :
    (Sh.full t).at p = (t.at p).map Sh.full := by
  induction p generalizing t with
  | nil => simp
  | cons b p ih =>
    cases b <;> cases t <;> simp [Sh.at,Ty.at,ih]

theorem certified_root_read (rows : List RawRow) (fuel : Nat) (bs : List RootBind)
    (vs : List Val) (ss : List Sh) (h : evalBinds rows fuel bs = some (vs,ss))
    (b : RootBind) (x : Nat) (p : Path) (t : Ty) (slots : List (Mu × Ty))
    (binding : bs[x]? = some b) (path : b.schema.model.at p = some t) :
    (Pcg.mk ss slots).read ⟨.own x,p⟩ = some t := by
  rw [evalBinds_shapes rows fuel bs vs ss h]
  simp [Pcg.read,List.getElem?_map,binding,full_path,path,Sh.full?]

theorem certified_runtime_read (rows : List RawRow) (fuel : Nat) (bs : List RootBind)
    (vs : List Val) (ss : List Sh) (h : evalBinds rows fuel bs = some (vs,ss))
    (b : RootBind) (x : Nat) (p : Path) (t : Ty) (slots : List (Mu × Ty))
    (binding : bs[x]? = some b) (path : b.schema.model.at p = some t) :
    VT ((Frame.mk vs [] []).get x |>.at p) t :=
  (read_own (fr := ⟨vs,[],[]⟩) (G := ⟨ss,slots⟩)
    (evalBinds_typed rows fuel bs vs ss h)
    (certified_root_read rows fuel bs vs ss h b x p t slots binding path)).1

-- The exact observedRows/observedBinds and Ticket construction SSA id are
-- inserted from a checked unoptimized IR observation, not guessed.
def pairSchema : Schema := .product "Pair" "a" .word "b" .word
def rootSchema : Schema := .product "Root" "left" pairSchema "right" pairSchema
def ticketSchema : Schema := .token "Ticket" "value"

def observedRows : List RawRow := [
  ⟨0, "u64", .constant 42⟩,
  ⟨1, "u64", .constant 21⟩,
  ⟨2, "Pair", .data "Pair" [("b",0),("a",1)]⟩,
  ⟨3, "u64", .constant 7⟩,
  ⟨4, "u64", .constant 11⟩,
  ⟨5, "Pair", .data "Pair" [("b",3),("a",4)]⟩,
  ⟨6, "Root", .data "Root" [("right",2),("left",5)]⟩,
  ⟨9, "u64", .constant 99⟩,
  ⟨10, "Ticket", .data "Ticket" [("value",9)]⟩]
def observedBinds : List RootBind := [
  ⟨"$slot7_root","Root",6,rootSchema⟩,
  ⟨"$slot11_ticket","Ticket",10,ticketSchema⟩]
def tokenId : Nat := 10

def rootTy : Ty := rootSchema.model
def rootVal : Val := .pair (.pair (.nat 11) (.nat 7)) (.pair (.nat 21) (.nat 42))
def rootPlace : Place := ⟨.own 0,[]⟩
def ticketPlace : Place := ⟨.own 1,[]⟩
def relayTicket : Place := ⟨.own 0,[]⟩
def leftPath : Place := ⟨.bor 0,[false,false]⟩
def rightPath : Place := ⟨.bor 0,[true,true]⟩
def leftParam : Place := ⟨.bor 0,[]⟩
def rightParam : Place := ⟨.bor 1,[]⟩

def finishFn : Fn := ⟨[.hdl],[],[],[.consume (.move relayTicket)]⟩
def copyFn : Fn := ⟨[],[(.mut,.nat),(.mut,.nat)],[],[.assign leftParam (.copy rightParam)]⟩
def relayFn : Fn := ⟨[.hdl],[(.mut,rootTy)],[],[.call 1 [] [leftPath,rightPath],.call 0 [relayTicket] []]⟩
def program : Prog := [finishFn,copyFn,relayFn]

def mainPCG : Pcg := ⟨[.full rootTy,.full .hdl],[]⟩
def mainFrame : Frame := ⟨[rootVal,.hdl tokenId],[],[.call 2 [ticketPlace] [rootPlace]]⟩

theorem admitted_initializers : evalBinds observedRows 8 observedBinds =
    some (mainFrame.own,mainPCG.own) := by decide

theorem observed_VSL : VSL mainFrame.own mainPCG.own :=
  evalBinds_typed observedRows 8 observedBinds _ _ admitted_initializers

theorem main_sinks : SinksOK mainPCG [ticketPlace] relayFn.sinks := by
  simp [SinksOK,mainPCG,ticketPlace,relayFn,Pcg.read,Sh.at,Sh.full?]

theorem main_bors : BorsOK mainPCG [rootPlace] relayFn.bors := by
  simp [BorsOK,mainPCG,rootPlace,relayFn,Pcg.read,Pcg.Writable,Sh.at,Sh.full?]

theorem main_compat : AllCompat (argList [ticketPlace] [rootPlace] relayFn.bors) := by
  simp [argList,AllCompat,Compat,Place.Disj,rootPlace,ticketPlace,relayFn]

theorem main_call : TyS program mainPCG (.call 2 [ticketPlace] [rootPlace])
    (moveSinks mainPCG [ticketPlace] relayFn.sinks) :=
  TyS.call (by rfl) main_sinks main_bors main_compat

theorem main_done : Done (moveSinks mainPCG [ticketPlace] relayFn.sinks) := by
  simp [Done,moveSinks,mainPCG,ticketPlace,relayFn,Pcg.setOwn,Sh.set,Sh.dropOK,rootTy,
    rootSchema,pairSchema,Schema.model,Ty.kind,Mode.join,Mode.Le,Mode.rank]

theorem observed_main_frame : FrameOK program [] 0 mainFrame mainPCG := by
  refine ⟨observed_VSL,by trivial,?_⟩
  exact ⟨_, TyB.cons main_call (TyB.nil _), main_done⟩

theorem relay_bors : BorsOK relayFn.init [leftPath,rightPath] copyFn.bors := by
  simp [BorsOK,relayFn,copyFn,Fn.init,leftPath,rightPath,Pcg.read,Pcg.Writable,
    rootTy,rootSchema,pairSchema,Schema.model,Ty.at]

theorem relay_compat : AllCompat (argList [] [leftPath,rightPath] copyFn.bors) := by
  simp [argList,AllCompat,Compat,Place.Disj,Ovl,Pre,leftPath,rightPath,copyFn]

theorem relay_reborrow_call : TyS program relayFn.init (.call 1 [] [leftPath,rightPath]) relayFn.init := by
  have step := TyS.call (P := program) (G := relayFn.init) (f := 1) (F := copyFn)
    (ss := []) (bs := [leftPath,rightPath]) (by rfl)
    (by simp [SinksOK,copyFn]) relay_bors relay_compat
  simpa [moveSinks] using step

theorem relay_sink_call : TyS program relayFn.init (.call 0 [relayTicket] [])
    (moveSinks relayFn.init [relayTicket] finishFn.sinks) := by
  apply TyS.call (F := finishFn)
  · rfl
  · simp [SinksOK,relayFn,finishFn,relayTicket,Fn.init,Pcg.read,Sh.at,Sh.full?]
  · simp [BorsOK,finishFn]
  · simp [argList,AllCompat,finishFn]

theorem relay_body : TyB program relayFn.init relayFn.body
    (moveSinks relayFn.init [relayTicket] finishFn.sinks) :=
  TyB.cons relay_reborrow_call (TyB.cons relay_sink_call (TyB.nil _))

theorem relay_done : Done (moveSinks relayFn.init [relayTicket] finishFn.sinks) := by
  simp [Done,moveSinks,relayFn,finishFn,relayTicket,Fn.init,Pcg.setOwn,Sh.set,Sh.dropOK]

def parkedMain : Frame := { clearSinks mainFrame [ticketPlace] with code := [] }
def relayFrame : Frame := calleeFrame [] mainFrame relayFn [ticketPlace] [rootPlace]

theorem observed_relay_frame : FrameOK program [parkedMain] 1 relayFrame relayFn.init := by
  refine ⟨?_,?_,_,relay_body,relay_done⟩
  · simp [VSL,VS,VT,relayFrame,calleeFrame,relayFn,mainFrame,ticketPlace,rd,Frame.get,Fn.init]
  · simp [SlotsOK,SlotOK,relayFrame,calleeFrame,relayFn,rootPlace,resolve,parkedMain,clearSinks,
      mainFrame,ticketPlace,Frame.wr,Frame.get,stGet,Fn.init,rootVal,rootTy,rootSchema,pairSchema,
      Schema.model,VT,Val.set]

theorem copy_statement : TyS program copyFn.init (.assign leftParam (.copy rightParam)) copyFn.init := by
  exact TyS.assign
    (TyO.copy (by rfl) (by rfl))
    (TyAsg.bor (by rfl) (by rfl) (by decide))

theorem copy_body : TyB program copyFn.init copyFn.body copyFn.init :=
  TyB.cons copy_statement (TyB.nil _)

def parkedRelay : Frame := { relayFrame with code := [.call 0 [relayTicket] []] }
def copyFrame : Frame := calleeFrame [parkedMain] relayFrame copyFn [] [leftPath,rightPath]

theorem observed_copy_frame : FrameOK program [parkedMain,parkedRelay] 2 copyFrame copyFn.init := by
  refine ⟨?_,?_,_,copy_body,?_⟩
  · simp [VSL,copyFrame,calleeFrame,copyFn,Fn.init]
  · simp [SlotsOK,SlotOK,copyFrame,calleeFrame,copyFn,leftPath,rightPath,resolve,relayFrame,relayFn,
      mainFrame,rootPlace,parkedMain,clearSinks,ticketPlace,Frame.wr,Frame.get,stGet,Fn.init,
      rootVal,rootTy,rootSchema,pairSchema,Schema.model,VT,Val.at,Val.set]
  · simp [Done,copyFn,Fn.init]

theorem finish_body : TyB program finishFn.init finishFn.body
    (finishFn.init.setOwn 0 [] (.moved .hdl)) := by
  apply TyB.cons
  · apply TyS.consume
    exact TyO.move (by rfl)
  · exact TyB.nil _

theorem observed_program_ok : ProgOK program := by
  intro F mem
  simp [program] at mem
  rcases mem with rfl | rfl | rfl
  · refine ⟨_, finish_body, ?_⟩
    simp [Done,finishFn,Fn.init,Pcg.setOwn,Sh.set,Sh.dropOK]
  · exact ⟨_, copy_body, by simp [Done,copyFn,Fn.init]⟩
  · exact ⟨_, relay_body, relay_done⟩

theorem observed_main_stack : StackOK program [mainFrame] := by
  constructor
  · exact (preOK_snoc (pre := [])).mpr ⟨by intro i f h; simp at h, mainPCG, observed_main_frame⟩
  · intro i a j b la lb h
    cases i <;> simp [slotAt,mainFrame] at h

-- Instantiate the actual model's call transition without a postulated
-- source root, frame, or program well-typedness premise.
theorem observed_call_step (S : Store) :
    Post program S [mainFrame] S [parkedMain,relayFrame] [] :=
  call_ok (pre := []) (F := relayFn) (rest := []) observed_program_ok
    observed_main_stack (by rfl) (by rfl)

theorem observed_reborrow_step (S : Store) :
    Post program S [parkedMain,relayFrame] S [parkedMain,parkedRelay,copyFrame] [] :=
  call_ok (pre := [parkedMain]) (F := copyFn) (rest := [.call 0 [relayTicket] []])
    observed_program_ok (observed_call_step S).stack (by rfl) (by rfl)

-- The certificate rejects malformed row evidence, rather than interpreting
-- an absent child or an unrelated constructor as a fully initialized root.
theorem missing_row_refused :
    evalBinds (observedRows.filter (fun r => r.id != 4)) 8 observedBinds = none := by decide
theorem duplicate_row_refused :
    evalBinds (⟨4,"u64",.constant 11⟩ :: observedRows) 8 observedBinds = none := by decide
theorem wrong_type_refused :
    evalBinds (observedRows.map (fun r => if r.id == 4 then {r with tag := "Ticket"} else r))
      8 observedBinds = none := by decide
theorem wrong_constructor_refused :
    evalBinds (observedRows.map (fun r => if r.id == 5 then
      {r with op := .data "Root" [("b",3),("a",4)]} else r)) 8 observedBinds = none := by decide
theorem duplicate_field_refused :
    evalBinds (observedRows.map (fun r => if r.id == 5 then
      {r with op := .data "Pair" [("b",3),("b",4)]} else r)) 8 observedBinds = none := by decide
theorem missing_field_refused :
    evalBinds (observedRows.map (fun r => if r.id == 5 then
      {r with op := .data "Pair" [("b",3)]} else r)) 8 observedBinds = none := by decide
theorem wrong_binding_refused :
    evalBinds observedRows 8 (observedBinds.map (fun b => if b.tag == "Root" then
      {b with tag := "Pair"} else b)) = none := by decide
theorem budget_refused : evalBinds observedRows 2 observedBinds = none := by decide

theorem changed_literal_changes_certified_value :
    evalBinds (observedRows.map (fun r => if r.id == 4 then {r with op := .constant 12} else r))
      8 observedBinds ≠ some (mainFrame.own,mainPCG.own) := by decide

theorem declaration_order_independent :
    evalBinds (observedRows.map (fun r => match r.op with
      | .data ctor fs => {r with op := .data ctor fs.reverse}
      | _ => r)) 8 observedBinds = some (mainFrame.own,mainPCG.own) := by decide

-- Only the particular single observed source Ticket is represented by this
-- abstract handle. The runtime identity of general allocations isn't asserted.
theorem one_observed_token : cntVals tokenId mainFrame.own = 1 := by decide

theorem borrowed_read_only_refuses_mut :
    ¬ BorsOK ⟨[],[(.shr,rootTy)]⟩ [leftPath,rightPath] copyFn.bors := by
  simp [BorsOK,leftPath,rightPath,copyFn,Pcg.Writable]

theorem overlapping_reborrow_refused :
    ¬ AllCompat (argList [] [leftPath,leftPath] copyFn.bors) := by
  simp [argList,AllCompat,Compat,Place.Disj,Ovl,Pre,leftPath,copyFn]

end Vesper.Item7.Initializer
#print axioms Vesper.Item7.Initializer.evalInit_typed
#print axioms Vesper.Item7.Initializer.evalBinds_typed
#print axioms Vesper.Item7.Initializer.evalBinds_shapes
#print axioms Vesper.Item7.Initializer.full_path
#print axioms Vesper.Item7.Initializer.certified_root_read
#print axioms Vesper.Item7.Initializer.certified_runtime_read
#print axioms Vesper.Item7.Initializer.admitted_initializers
#print axioms Vesper.Item7.Initializer.observed_VSL
#print axioms Vesper.Item7.Initializer.main_sinks
#print axioms Vesper.Item7.Initializer.main_bors
#print axioms Vesper.Item7.Initializer.main_compat
#print axioms Vesper.Item7.Initializer.main_call
#print axioms Vesper.Item7.Initializer.main_done
#print axioms Vesper.Item7.Initializer.observed_main_frame
#print axioms Vesper.Item7.Initializer.relay_bors
#print axioms Vesper.Item7.Initializer.relay_compat
#print axioms Vesper.Item7.Initializer.relay_reborrow_call
#print axioms Vesper.Item7.Initializer.relay_sink_call
#print axioms Vesper.Item7.Initializer.relay_body
#print axioms Vesper.Item7.Initializer.relay_done
#print axioms Vesper.Item7.Initializer.observed_relay_frame
#print axioms Vesper.Item7.Initializer.copy_statement
#print axioms Vesper.Item7.Initializer.copy_body
#print axioms Vesper.Item7.Initializer.observed_copy_frame
#print axioms Vesper.Item7.Initializer.finish_body
#print axioms Vesper.Item7.Initializer.observed_program_ok
#print axioms Vesper.Item7.Initializer.observed_main_stack
#print axioms Vesper.Item7.Initializer.observed_call_step
#print axioms Vesper.Item7.Initializer.observed_reborrow_step
#print axioms Vesper.Item7.Initializer.missing_row_refused
#print axioms Vesper.Item7.Initializer.duplicate_row_refused
#print axioms Vesper.Item7.Initializer.wrong_type_refused
#print axioms Vesper.Item7.Initializer.wrong_constructor_refused
#print axioms Vesper.Item7.Initializer.duplicate_field_refused
#print axioms Vesper.Item7.Initializer.missing_field_refused
#print axioms Vesper.Item7.Initializer.wrong_binding_refused
#print axioms Vesper.Item7.Initializer.budget_refused
#print axioms Vesper.Item7.Initializer.changed_literal_changes_certified_value
#print axioms Vesper.Item7.Initializer.declaration_order_independent
#print axioms Vesper.Item7.Initializer.one_observed_token
#print axioms Vesper.Item7.Initializer.borrowed_read_only_refuses_mut
#print axioms Vesper.Item7.Initializer.overlapping_reborrow_refused
