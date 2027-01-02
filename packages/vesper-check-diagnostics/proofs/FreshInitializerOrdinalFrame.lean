import OrdinalPlaces
namespace Vesper.OrdinalPlaces

-- A capability-bearing local value. Products retain their direct arity
-- even when a complete subtree is moved. No physical graph address is
-- assigned to a local path.
inductive Cell where
  | full (v : Val)
  | empty
  | prod (n : Nat) (fields : Fin n → Cell)

inductive CellOK : Cell → Ty → Prop where
  | nat (n) : CellOK (.full (.nat n)) .nat
  | buf : CellOK (.full .buf) .buf
  | hdl (r) : CellOK (.full (.hdl r)) .hdl
  | emptyNat : CellOK .empty .nat
  | emptyBuf : CellOK .empty .buf
  | emptyHdl : CellOK .empty .hdl
  | prod {n cs ts} (h : ∀ i : Fin n, CellOK (cs i) (ts i)) :
      CellOK (.prod n cs) (.prod n ts)

def emptyCell : (t : Ty) → Cell
  | .nat => .empty
  | .buf => .empty
  | .hdl => .empty
  | .prod n fs => .prod n (fun i => emptyCell (fs i))

def fullCell : (v : Val) → Cell
  | .prod n fs => .prod n (fun i => fullCell (fs i))
  | .undef => .empty
  | v => .full v

theorem empty_cell_ok (t : Ty) : CellOK (emptyCell t) t := by
  induction t with
  | nat => exact .emptyNat
  | buf => exact .emptyBuf
  | hdl => exact .emptyHdl
  | prod n fs ih => exact .prod ih
#print axioms empty_cell_ok

theorem full_cell_ok {v t} (h : VT v t) : CellOK (fullCell v) t := by
  induction h with
  | nat n => exact .nat n
  | buf => exact .buf
  | hdl r => exact .hdl r
  | prod h ih => exact .prod ih
#print axioms full_cell_ok

inductive CellRead : Cell → Val → Prop where
  | nat (n) : CellRead (.full (.nat n)) (.nat n)
  | buf : CellRead (.full .buf) .buf
  | hdl (r) : CellRead (.full (.hdl r)) (.hdl r)
  | prod {n cs vs} (h : ∀ i : Fin n, CellRead (cs i) (vs i)) :
      CellRead (.prod n cs) (.prod n vs)

theorem cell_read_typed {c t v} (ok : CellOK c t) (r : CellRead c v) : VT v t := by
  induction ok generalizing v with
  | nat n => cases r; exact .nat n
  | buf => cases r; exact .buf
  | hdl n => cases r; exact .hdl n
  | emptyNat => cases r
  | emptyBuf => cases r
  | emptyHdl => cases r
  | prod h ih =>
    cases r with
    | prod rs => exact .prod (fun i => ih i (rs i))
#print axioms cell_read_typed

theorem full_cell_read {v t} (h : VT v t) : CellRead (fullCell v) v := by
  induction h with
  | nat n => exact .nat n
  | buf => exact .buf
  | hdl r => exact .hdl r
  | prod h ih => exact .prod ih
#print axioms full_cell_read

def Cell.at (c : Cell) : Path → Option Cell
  | [] => some c
  | i::rest => match c with
    | .prod n fs => if h : i<n then (fs ⟨i,h⟩).at rest else none
    | _ => none

def Cell.set (c : Cell) (p : Path) (w : Cell) : Cell :=
  match p with
  | [] => w
  | i::rest => match c with
    | .prod n fs =>
      if _h : i<n then .prod n (fun j => if j.val=i then (fs j).set rest w else fs j)
      else c
    | _ => c
termination_by p.length

theorem cell_at_typed {c t p leaf} (h : CellOK c t) (hp : t.at p=some leaf) :
    ∃ d, c.at p=some d ∧ CellOK d leaf := by
  induction p generalizing c t with
  | nil =>
    have e : t=leaf := Option.some.inj (by simpa [Ty.at] using hp)
    subst t
    exact ⟨c,by simp [Cell.at],h⟩
  | cons i rest ih =>
    cases h with
    | nat n => simp [Ty.at] at hp
    | buf => simp [Ty.at] at hp
    | hdl r => simp [Ty.at] at hp
    | emptyNat => simp [Ty.at] at hp
    | emptyBuf => simp [Ty.at] at hp
    | emptyHdl => simp [Ty.at] at hp
    | @prod n cs ts h =>
      by_cases hi : i<n
      · simp only [Ty.at,dite_eq_left hi] at hp
        obtain ⟨d,hd,hdt⟩ := ih (h ⟨i,hi⟩) hp
        exact ⟨d,by simpa [Cell.at,hi] using hd,hdt⟩
      · simp [Ty.at,hi] at hp
#print axioms cell_at_typed

theorem cell_write_typed {c t p leaf w}
    (h : CellOK c t) (hp : t.at p=some leaf) (hw : CellOK w leaf) :
    CellOK (c.set p w) t := by
  induction p generalizing c t with
  | nil =>
    have e : t=leaf := Option.some.inj (by simpa [Ty.at] using hp)
    subst t
    simpa [Cell.set] using hw
  | cons i rest ih =>
    cases h with
    | nat n => simp [Ty.at] at hp
    | buf => simp [Ty.at] at hp
    | hdl r => simp [Ty.at] at hp
    | emptyNat => simp [Ty.at] at hp
    | emptyBuf => simp [Ty.at] at hp
    | emptyHdl => simp [Ty.at] at hp
    | @prod n cs ts h =>
      by_cases hi : i<n
      · simp only [Ty.at,dite_eq_left hi] at hp
        rw [Cell.set,dite_eq_left hi]
        apply CellOK.prod
        intro j
        by_cases he : j.val=i
        · have e : j=⟨i,hi⟩ := Fin.ext he
          subst j
          simp only [ite_true]
          exact ih (h ⟨i,hi⟩) hp
        · simp only [he,ite_false]
          exact h j
      · simp [Ty.at,hi] at hp
#print axioms cell_write_typed

theorem cell_read_after_write {c t p leaf w}
    (h : CellOK c t) (hp : t.at p=some leaf) :
    (c.set p w).at p=some w := by
  induction p generalizing c t with
  | nil => simp [Cell.set,Cell.at]
  | cons i rest ih =>
    cases h with
    | nat n => simp [Ty.at] at hp
    | buf => simp [Ty.at] at hp
    | hdl r => simp [Ty.at] at hp
    | emptyNat => simp [Ty.at] at hp
    | emptyBuf => simp [Ty.at] at hp
    | emptyHdl => simp [Ty.at] at hp
    | @prod n cs ts h =>
      by_cases hi : i<n
      · simp only [Ty.at,dite_eq_left hi] at hp
        simp only [Cell.set,dite_eq_left hi,Cell.at,ite_true]
        exact ih (h ⟨i,hi⟩) hp
      · simp [Ty.at,hi] at hp
#print axioms cell_read_after_write

theorem cell_disjoint_read (c w : Cell) (p q : Path) (h : ¬ Ovl p q) :
    (c.set p w).at q=c.at q := by
  induction p generalizing c q with
  | nil => simp [Ovl,Pre] at h
  | cons i rest ih =>
    cases q with
    | nil => simp [Ovl,Pre] at h
    | cons j qs =>
      cases c with
      | full v => simp [Cell.at,Cell.set]
      | empty => simp [Cell.at,Cell.set]
      | prod n fs =>
        by_cases hi : i<n
        · by_cases hj : j<n
          · by_cases he : j=i
            · subst j
              simp only [Cell.set,dite_eq_left hi,Cell.at,ite_true]
              exact ih (fs ⟨i,hi⟩) qs (disjoint_tails h)
            · simp [Cell.set,Cell.at,hi,hj,he]
          · simp [Cell.set,Cell.at,hi,hj]
        · simp [Cell.set,hi]
#print axioms cell_disjoint_read

structure LocalPlace where
  root : Nat
  path : Path

def Apart (p q : LocalPlace) : Prop := p.root≠q.root ∨ ¬ Ovl p.path q.path

abbrev Typing := Nat → Option Ty
abbrev Frame := Nat → Cell

def FrameOK (g : Typing) (f : Frame) : Prop :=
  ∀ r t, g r=some t → CellOK (f r) t

def LocalTy (g : Typing) (p : LocalPlace) (t : Ty) : Prop :=
  ∃ rootTy, g p.root=some rootTy ∧ rootTy.at p.path=some t

def Frame.get (f : Frame) (p : LocalPlace) : Option Cell := (f p.root).at p.path

def Frame.put (f : Frame) (p : LocalPlace) (c : Cell) : Frame :=
  fun r => if r=p.root then (f r).set p.path c else f r

theorem frame_read_typed {g f p t}
    (ok : FrameOK g f) (pt : LocalTy g p t) :
    ∃ c, Frame.get f p=some c ∧ CellOK c t := by
  obtain ⟨rt,hr,hp⟩ := pt
  exact cell_at_typed (ok p.root rt hr) hp
#print axioms frame_read_typed

theorem frame_write_typed {g f p t c} (ok : FrameOK g f)
    (pt : LocalTy g p t) (hc : CellOK c t) : FrameOK g (Frame.put f p c) := by
  obtain ⟨rt,hr,hp⟩ := pt
  intro r ty hty
  by_cases he : r=p.root
  · subst r
    have e : rt=ty := Option.some.inj (hr.symm.trans hty)
    subst ty
    simpa [Frame.put] using cell_write_typed (ok p.root rt hr) hp hc
  · simpa [Frame.put,he] using ok r ty hty
#print axioms frame_write_typed

theorem frame_read_after_write {g f p t c} (ok : FrameOK g f)
    (pt : LocalTy g p t) : Frame.get (Frame.put f p c) p=some c := by
  obtain ⟨rt,hr,hp⟩ := pt
  simpa [Frame.get,Frame.put] using cell_read_after_write (w:=c) (ok p.root rt hr) hp
#print axioms frame_read_after_write

theorem frame_disjoint {f p q c} (h : Apart p q) :
    Frame.get (Frame.put f p c) q=Frame.get f q := by
  rcases h with h | h
  · simp [Frame.get,Frame.put,Ne.symm h]
  · by_cases he : q.root=p.root
    · simpa [Frame.get,Frame.put,he] using cell_disjoint_read (f q.root) c p.path q.path h
    · simp [Frame.get,Frame.put,he]
#print axioms frame_disjoint

inductive Mode where | shared | inout | sink | out
  deriving DecidableEq

structure Arg where
  place : LocalPlace
  ty : Ty
  mode : Mode

def Compatible (a b : Arg) : Prop :=
  (a.mode=.shared ∧ b.mode=.shared) ∨ Apart a.place b.place

-- A closed typed call boundary. Actual source loan admission and physical
-- address association are separate premises; the local frame uses only
-- source root plus direct ordinal path. The callee receives an initialized
-- shared/inout/sink value, or a vacant out shape. Exclusive custody is
-- parked in the caller even for inout/out until return.
inductive EnterArg (g : Typing) : Frame → Arg → Cell → Frame → Prop where
  | shared {f p t v c} (pt : LocalTy g p t) (ct : Frame.get f p=some c)
      (r : CellRead c v) :
      EnterArg g f ⟨p,t,.shared⟩ (fullCell v) f
  | inout {f p t v c} (pt : LocalTy g p t) (ct : Frame.get f p=some c)
      (r : CellRead c v) :
      EnterArg g f ⟨p,t,.inout⟩ (fullCell v) (Frame.put f p (emptyCell t))
  | sink {f p t v c} (pt : LocalTy g p t) (ct : Frame.get f p=some c)
      (r : CellRead c v) :
      EnterArg g f ⟨p,t,.sink⟩ (fullCell v) (Frame.put f p (emptyCell t))
  | out {f p t} (pt : LocalTy g p t) (old : Frame.get f p=some (emptyCell t)) :
      EnterArg g f ⟨p,t,.out⟩ (emptyCell t) f

theorem enter_preserves {g f a localCell f'} (ok : FrameOK g f)
    (e : EnterArg g f a localCell f') : FrameOK g f' ∧ CellOK localCell a.ty := by
  cases e with
  | shared pt ct r =>
    obtain ⟨d,hd,hdt⟩ := frame_read_typed ok pt
    have he := Option.some.inj (hd.symm.trans ct)
    subst d
    exact ⟨ok,full_cell_ok (cell_read_typed hdt r)⟩
  | inout pt ct r =>
    obtain ⟨d,hd,hdt⟩ := frame_read_typed ok pt
    have he := Option.some.inj (hd.symm.trans ct)
    subst d
    exact ⟨frame_write_typed ok pt (empty_cell_ok _),full_cell_ok (cell_read_typed hdt r)⟩
  | sink pt ct r =>
    obtain ⟨d,hd,hdt⟩ := frame_read_typed ok pt
    have he := Option.some.inj (hd.symm.trans ct)
    subst d
    exact ⟨frame_write_typed ok pt (empty_cell_ok _),full_cell_ok (cell_read_typed hdt r)⟩
  | out pt old => exact ⟨ok,empty_cell_ok _⟩
#print axioms enter_preserves

theorem enter_unrelated {g f a localCell f' q} (e : EnterArg g f a localCell f')
    (h : Apart a.place q) : Frame.get f' q=Frame.get f q := by
  cases e with
  | shared => rfl
  | out => rfl
  | inout => exact frame_disjoint h
  | sink => exact frame_disjoint h
#print axioms enter_unrelated

-- Return checks local typing separately; shared cells are unchanged and
-- sink is discharged/vacant. Inout/out require a fully initialized value
-- and exact parked destination (not a second live owner).
inductive ReturnArg (g : Typing) : Frame → Arg → Cell → Cell → Frame → Prop where
  | shared {f p t c} (pt : LocalTy g p t) :
      ReturnArg g f ⟨p,t,.shared⟩ c c f
  | sink {f p t c} (pt : LocalTy g p t) :
      ReturnArg g f ⟨p,t,.sink⟩ c (emptyCell t) f
  | inout {f p t c last v} (pt : LocalTy g p t)
      (parked : Frame.get f p=some (emptyCell t)) (r : CellRead last v) :
      ReturnArg g f ⟨p,t,.inout⟩ c last (Frame.put f p (fullCell v))
  | out {f p t c last v} (pt : LocalTy g p t)
      (parked : Frame.get f p=some (emptyCell t)) (r : CellRead last v) :
      ReturnArg g f ⟨p,t,.out⟩ c last (Frame.put f p (fullCell v))

theorem return_preserves {g f a start last f'} (ok : FrameOK g f)
    (h : CellOK last a.ty) (r : ReturnArg g f a start last f') :
    FrameOK g f' := by
  cases r with
  | shared => exact ok
  | sink => exact ok
  | inout pt park read => exact frame_write_typed ok pt (full_cell_ok (cell_read_typed h read))
  | out pt park read => exact frame_write_typed ok pt (full_cell_ok (cell_read_typed h read))
#print axioms return_preserves

theorem return_unrelated {g f a start last f' q} (r : ReturnArg g f a start last f')
    (h : Apart a.place q) : Frame.get f' q=Frame.get f q := by
  cases r with
  | shared => rfl
  | sink => rfl
  | inout => exact frame_disjoint h
  | out => exact frame_disjoint h
#print axioms return_unrelated

inductive EnterRows (g : Typing) : Frame → List Arg → List Cell → Frame → Prop where
  | nil (f) : EnterRows g f [] [] f
  | cons {f a c mid as cs last} (one : EnterArg g f a c mid)
      (tail : EnterRows g mid as cs last) :
      EnterRows g f (a::as) (c::cs) last

inductive LocalsOK : List Arg → List Cell → Prop where
  | nil : LocalsOK [] []
  | cons {a c as cs} (h : CellOK c a.ty) (tail : LocalsOK as cs) :
      LocalsOK (a::as) (c::cs)

theorem enter_rows_preserves {g f args locals f'} (ok : FrameOK g f)
    (e : EnterRows g f args locals f') : FrameOK g f' ∧ LocalsOK args locals := by
  induction e with
  | nil => exact ⟨ok,.nil⟩
  | cons one tail ih =>
    obtain ⟨midok,cellok⟩ := enter_preserves ok one
    obtain ⟨lastok,localsok⟩ := ih midok
    exact ⟨lastok,.cons cellok localsok⟩
#print axioms enter_rows_preserves

inductive ReturnRows (g : Typing) : Frame → List Arg → List Cell → List Cell → Frame → Prop where
  | nil (f) : ReturnRows g f [] [] [] f
  | cons {f a start last mid as starts lasts endF}
      (one : ReturnArg g f a start last mid)
      (tail : ReturnRows g mid as starts lasts endF) :
      ReturnRows g f (a::as) (start::starts) (last::lasts) endF

theorem return_rows_preserves {g f args starts lasts endF}
    (ok : FrameOK g f) (locals : LocalsOK args lasts)
    (e : ReturnRows g f args starts lasts endF) : FrameOK g endF := by
  induction e with
  | nil => exact ok
  | cons one tail ih =>
    cases locals with
    | cons h hs => exact ih (return_preserves ok h one) hs
#print axioms return_rows_preserves

-- Extensional check for no unrelated update across arbitrary order.
theorem enter_rows_unrelated {g f args locals f' q}
    (e : EnterRows g f args locals f') (h : ∀ a∈args, Apart a.place q) :
    Frame.get f' q=Frame.get f q := by
  induction e with
  | nil => rfl
  | cons one tail ih =>
    exact (ih (fun a ha => h a (List.mem_cons_of_mem _ ha))).trans
      (enter_unrelated one (h _ List.mem_cons_self))
#print axioms enter_rows_unrelated

theorem return_rows_unrelated {g f args starts lasts endF q}
    (e : ReturnRows g f args starts lasts endF) (h : ∀ a∈args, Apart a.place q) :
    Frame.get endF q=Frame.get f q := by
  induction e with
  | nil => rfl
  | cons one tail ih =>
    exact (ih (fun a ha => h a (List.mem_cons_of_mem _ ha))).trans
      (return_unrelated one (h _ List.mem_cons_self))
#print axioms return_rows_unrelated


-- Parameter roots are declaration ordinals; no sorting by actual caller
-- root or path. A nested call can reborrow a field of one such root.
def paramTypes (args : List Arg) : Typing :=
  fun i => (args[i]?).map Arg.ty

def paramFrame (locals : List Cell) : Frame :=
  fun i => (locals[i]?).getD Cell.empty

theorem locals_frame_ok {args locals} (h : LocalsOK args locals) :
    FrameOK (paramTypes args) (paramFrame locals) := by
  induction h with
  | nil =>
    intro i t ht
    simp [paramTypes] at ht
  | @cons a c as cs hc hs ih =>
    intro i t ht
    cases i with
    | zero =>
      have e : a.ty=t := Option.some.inj (by simpa [paramTypes] using ht)
      subst t
      simpa [paramFrame] using hc
    | succ i =>
      have hp : paramTypes as i=some t := by simpa [paramTypes] using ht
      simpa [paramFrame] using ih i t hp
#print axioms locals_frame_ok

theorem locals_count {args locals} (h : LocalsOK args locals) :
    args.length=locals.length := by
  induction h with
  | nil => rfl
  | cons h hs ih => simpa using ih
#print axioms locals_count

def FrameRows (f : Frame) : Nat → List Cell
  | 0 => []
  | n+1 => f 0 :: FrameRows (fun i => f (i+1)) n

theorem active_parameter_rows {args f} (ok : FrameOK (paramTypes args) f) :
    LocalsOK args (FrameRows f args.length) := by
  induction args generalizing f with
  | nil => exact .nil
  | cons a as ih =>
    refine .cons (ok 0 a.ty rfl) ?_
    apply ih
    intro i t ht
    exact ok (i+1) t (by simpa [paramTypes] using ht)
#print axioms active_parameter_rows

-- The caller is parked with the actual ordered argument record and initial
-- callee cells. Stack typing never claims the graph is physically free.
-- Compatible is a separate caller-side admission predicate; nested loans
-- are against the active frame, never the suspended ancestor.
structure Suspended where
  g : Typing
  caller : Frame
  args : List Arg
  initial : List Cell

def SuspendOK (s : Suspended) : Prop :=
  FrameOK s.g s.caller ∧ LocalsOK s.args s.initial ∧ s.args.Pairwise Compatible

structure Machine where
  g : Typing
  active : Frame
  stack : List Suspended

def MachineOK (m : Machine) : Prop :=
  FrameOK m.g m.active ∧ ∀ s∈m.stack, SuspendOK s

def CanWrite (m : Machine) (p : LocalPlace) : Prop :=
  match m.stack with
  | [] => True
  | s::_ => ∃ a, s.args[p.root]?=some a ∧ a.mode≠.shared

def ReborrowOK (m : Machine) (args : List Arg) : Prop :=
  ∀ a∈args, a.mode≠.shared → CanWrite m a.place

inductive Push : Machine → List Arg → Machine → Prop where
  | call {m args locals parked}
      (admit : args.Pairwise Compatible) (reborrow : ReborrowOK m args)
      (rows : EnterRows m.g m.active args locals parked) :
      Push m args ⟨paramTypes args,paramFrame locals,
        ⟨m.g,parked,args,locals⟩::m.stack⟩

-- Returning from the active frame reads exactly the finite declaration
-- ordinals. The active frame typing derives the observed row typing;
-- this does not execute or typecheck an arbitrary external callee.
inductive Pop : Machine → Machine → Prop where
  | done {s rest active ends caller}
      (observed : ends=FrameRows active s.args.length)
      (rows : ReturnRows s.g s.caller s.args s.initial ends caller) :
      Pop ⟨paramTypes s.args,active,s::rest⟩ ⟨s.g,caller,rest⟩

theorem push_preserves {m args m'} (ok : MachineOK m) (step : Push m args m') :
    MachineOK m' := by
  cases step with
  | call admit reborrow rows =>
    obtain ⟨parkedok,localsok⟩ := enter_rows_preserves ok.1 rows
    refine ⟨locals_frame_ok localsok,?_⟩
    intro s hs
    rcases List.mem_cons.mp hs with he|he
    · subst s
      exact ⟨parkedok,localsok,admit⟩
    · exact ok.2 s he
#print axioms push_preserves

theorem pop_preserves {m m'} (ok : MachineOK m) (step : Pop m m') :
    MachineOK m' := by
  cases step with
  | done observed rows =>
    have h := ok.2 _ List.mem_cons_self
    have typed := active_parameter_rows ok.1
    rw [← observed] at typed
    exact ⟨return_rows_preserves h.1 typed rows,
      fun s hs => ok.2 s (List.mem_cons_of_mem _ hs)⟩
#print axioms pop_preserves

inductive MachineStep : Machine → Machine → Prop where
  | push {m m' args} (h : Push m args m') : MachineStep m m'
  | pop {m m'} (h : Pop m m') : MachineStep m m'
  | replace {m p t value} (permission : CanWrite m p)
      (pt : LocalTy m.g p t) (hv : VT value t)
      (admit : t=.nat ∨ Frame.get m.active p=some (emptyCell t)) :
      MachineStep m ⟨m.g,Frame.put m.active p (fullCell value),m.stack⟩
  -- The moved value is observed and typed, but its external destination
  -- / consumption is not modeled by this local stack fragment.
  | move {m p t c v} (permission : CanWrite m p)
      (pt : LocalTy m.g p t) (present : Frame.get m.active p=some c)
      (read : CellRead c v) :
      MachineStep m ⟨m.g,Frame.put m.active p (emptyCell t),m.stack⟩

inductive MachineTrace : Machine → Machine → Prop where
  | nil (m) : MachineTrace m m
  | cons {a b c} (h : MachineStep a b) (tail : MachineTrace b c) :
      MachineTrace a c

theorem step_preserves {m m'} (ok : MachineOK m) (h : MachineStep m m') :
    MachineOK m' := by
  cases h with
  | push h => exact push_preserves ok h
  | pop h => exact pop_preserves ok h
  | replace permission pt hv admit => exact ⟨frame_write_typed ok.1 pt (full_cell_ok hv),ok.2⟩
  | move permission pt present read => exact ⟨frame_write_typed ok.1 pt (empty_cell_ok _),ok.2⟩
#print axioms step_preserves

theorem trace_preserves {m m'} (ok : MachineOK m) (h : MachineTrace m m') :
    MachineOK m' := by
  induction h with
  | nil => exact ok
  | cons step tail ih => exact ih (step_preserves ok step)
#print axioms trace_preserves

-- An actual nested push preserves every already suspended frame literally,
-- including the original root/path and parameter custody. Pop restores the
-- first caller as declared by its own local rows; it never addresses an
-- arbitrary ancestor.
theorem push_stack_prefix {m args m'} (h : Push m args m') :
    ∃ suspended, m'.stack=suspended::m.stack ∧ suspended.g=m.g ∧
      suspended.args=args := by
  cases h
  exact ⟨_,rfl,rfl,rfl⟩
#print axioms push_stack_prefix

theorem pop_stack_head {m m'} (h : Pop m m') :
    ∃ suspended, m.stack=suspended::m'.stack ∧ m'.g=suspended.g := by
  cases h
  exact ⟨_,rfl,rfl⟩
#print axioms pop_stack_head


-- Compatibility has a direct preservation consequence: a nonshared
-- parameter's selected caller subtree cannot be touched by later admitted
-- parameter rows. The type-only model does not establish actual physical
-- disjointness; that is the separate graph-admission obligation.
theorem exclusive_compatible_apart {a b} (h : Compatible a b)
    (ex : a.mode≠.shared) : Apart b.place a.place := by
  rcases h with h|h
  · exact False.elim (ex h.1)
  · rcases h with h|h
    · exact Or.inl (Ne.symm h)
    · exact Or.inr (fun e => h (e.elim Or.inr Or.inl))
#print axioms exclusive_compatible_apart

theorem enter_arg_parked {g f a c f'} (ok : FrameOK g f) (e : EnterArg g f a c f')
    (ex : a.mode≠.shared) : Frame.get f' a.place=some (emptyCell a.ty) := by
  cases e with
  | shared => exact False.elim (ex rfl)
  | inout pt ct read => exact frame_read_after_write ok pt
  | sink pt ct read => exact frame_read_after_write ok pt
  | out pt old => exact old
#print axioms enter_arg_parked

theorem enter_rows_head_parked {g f a c mid args cs last}
    (ok : FrameOK g f) (one : EnterArg g f a c mid)
    (tail : EnterRows g mid args cs last) (admit : (a::args).Pairwise Compatible)
    (ex : a.mode≠.shared) :
    Frame.get last a.place=some (emptyCell a.ty) := by
  have h := List.pairwise_cons.mp admit
  exact (enter_rows_unrelated tail (fun b hb => exclusive_compatible_apart (h.1 b hb) ex)).trans
    (enter_arg_parked ok one ex)
#print axioms enter_rows_head_parked

theorem return_arg_written {g f a start last f'} (ok : FrameOK g f)
    (r : ReturnArg g f a start last f') (writes : a.mode=.inout ∨ a.mode=.out) :
    ∃ v, CellRead last v ∧ Frame.get f' a.place=some (fullCell v) := by
  cases r with
  | shared => simp at writes
  | sink => simp at writes
  | inout pt parked read => exact ⟨_,read,frame_read_after_write ok pt⟩
  | out pt parked read => exact ⟨_,read,frame_read_after_write ok pt⟩
#print axioms return_arg_written

theorem return_rows_head_written {g f a start last mid args starts lasts endF}
    (ok : FrameOK g f) (one : ReturnArg g f a start last mid)
    (tail : ReturnRows g mid args starts lasts endF)
    (admit : (a::args).Pairwise Compatible)
    (writes : a.mode=.inout ∨ a.mode=.out) :
    ∃ v, CellRead last v ∧ Frame.get endF a.place=some (fullCell v) := by
  obtain ⟨v,read,hv⟩ := return_arg_written ok one writes
  have ex : a.mode≠.shared := by
    rcases writes with h|h <;> simp [h]
  have h := List.pairwise_cons.mp admit
  exact ⟨v,read,(return_rows_unrelated tail
    (fun b hb => exclusive_compatible_apart (h.1 b hb) ex)).trans hv⟩
#print axioms return_rows_head_written

end Vesper.OrdinalPlaces
