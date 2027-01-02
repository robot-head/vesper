import EqWords
import EqEncode
namespace Vesper.EqActual
open Vesper
set_option maxRecDepth 16000
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false

-- Observation-only callback: the actual encoded term and held wire
-- are logged, not a fabricated solver verdict. This is the finite
-- replay boundary of the production exit_check source.
def observedPost (q : Prover) (g : Builder) (pred : Pred) (value : Val)
    (reach wire : UInt64) : Prover :=
  let updated := {q.ctx with g := g}
  {q with ctx := updated, observations := q.observations.push ⟨pred.binder,value,reach,wire⟩}

theorem actual_observe_encoded_post {a : Ast} {p q : Prover} {reach wire : UInt64}
    {pred : Pred} {value : Val} {old : Array Local} {start stop : UInt32} {t : Term} {ctx : Context}
    (n : Nat)
    (encoded : «encode_pred$fuel» (m:=Option) (n+4) a p pred value old=some (some t,q))
    (held : «holds$fuel» (m:=Option) (n+2) q.ctx t=some (some wire,ctx)) :
    «check$fuel» (m:=Option) (n+6) a p reach pred value old start stop=
      some (true,observedPost q ctx.g pred value reach wire) := by
  simp [«check$fuel»,encoded,held,observedPost]
#print axioms actual_observe_encoded_post

noncomputable def postLoop (a : Ast) (fr : Frame) (entry : Array Local) (result : Val)
    (start stop : UInt32) (i bound : UInt64) (p : Prover) (fuel : Nat) :=
  «$block_exit_check_8$fuel» (m:=Option) fuel i bound a stop entry fr p result start

theorem actual_post_step {a : Ast} {fr : Frame} {entry : Array Local} {result : Val}
    {start stop : UInt32} {i bound : UInt64} {p q : Prover} {post : Post} {holderLocal : Local}
    (n : Nat) (inside : i<bound) (postRead : p.posts[i.toNat]?=some post)
    (holder : fr.locals[post.slot.toNat]?=some holderLocal)
    (checkRead : «check$fuel» (m:=Option) (n+3) a p fr.reach post.pred holderLocal.val entry start stop=some (true,q)) :
    postLoop a fr entry result start stop i bound p (n+9)=
      postLoop a fr entry result start stop (i+1) bound q n := by
  simp only [postLoop,«$block_exit_check_8$fuel»,inside,decide_true,ite_true,
    «$block_exit_check_9$fuel»,postRead,«$block_exit_check_12$fuel»,«$block_exit_check_11$fuel»,
    holder,«$block_exit_check_16$fuel»,«$block_exit_check_15$fuel»,checkRead,Bind.bind,Option.bind,
    Bool.not_true,Bool.false_eq_true,ite_false,«$block_exit_check_20$fuel»,«$block_exit_check_21$fuel»,
    «$block_exit_check_23$fuel»]
#print axioms actual_post_step

theorem actual_post_missing_holder {a : Ast} {fr : Frame} {entry : Array Local} {result : Val}
    {start stop : UInt32} {i bound : UInt64} {p : Prover} {post : Post}
    (n : Nat) (inside : i<bound) (postRead : p.posts[i.toNat]?=some post)
    (holder : fr.locals[post.slot.toNat]?=Option.none) :
    postLoop a fr entry result start stop i bound p (n+5)=some (false,{p with declined:=true}) := by
  simp [postLoop,«$block_exit_check_8$fuel»,inside,«$block_exit_check_9$fuel»,postRead,
    «$block_exit_check_12$fuel»,«$block_exit_check_11$fuel»,holder]
#print axioms actual_post_missing_holder

theorem actual_post_exit {a : Ast} {fr : Frame} {entry : Array Local} {result : Val}
    {start stop : UInt32} {i bound : UInt64} {p : Prover}
    (n : Nat) (outside : ¬i<bound) (noResult : p.result_pred.state≠1) :
    postLoop a fr entry result start stop i bound p (n+4)=some (true,p) := by
  simp [postLoop,«$block_exit_check_8$fuel»,outside,noResult]
#print axioms actual_post_exit

theorem actual_post_init {a : Ast} {fr : Frame} {entry : Array Local} {result : Val}
    {start stop : UInt32} {p : Prover} (n : Nat) :
    «exit_check$fuel» (m:=Option) (n+6) a p fr entry result start stop=
      postLoop a fr entry result start stop 0 p.posts.size.toUInt64 p n := by rfl
#print axioms actual_post_init

inductive PostTrace (a : Ast) (fr : Frame) (entry : Array Local) (result : Val)
    (start stop : UInt32) (bound : UInt64) : UInt64→Prover→Prover→Nat→Prop
| done {i : UInt64} {p : Prover} (outside : ¬i<bound)
    (noResult : p.result_pred.state≠1) (n : Nat) :
    PostTrace a fr entry result start stop bound i p p (n+4)
| next {i : UInt64} {p q out : Prover} {post : Post} {holderLocal : Local} {n : Nat}
    (inside : i<bound) (postRead : p.posts[i.toNat]?=some post)
    (holder : fr.locals[post.slot.toNat]?=some holderLocal)
    (checkRead : «check$fuel» (m:=Option) (n+3) a p fr.reach post.pred holderLocal.val entry start stop=some (true,q))
    (rest : PostTrace a fr entry result start stop bound (i+1) q out n) :
    PostTrace a fr entry result start stop bound i p out (n+9)

theorem actual_post_trace {a fr entry result start stop bound i p out fuel}
    (trace : PostTrace a fr entry result start stop bound i p out fuel) :
    postLoop a fr entry result start stop i bound p fuel=some (true,out) := by
  induction trace with
  | done outside noResult n=>exact actual_post_exit n outside noResult
  | next inside postRead holder checkRead rest ih=>
    rw [actual_post_step _ inside postRead holder checkRead]
    exact ih
#print axioms actual_post_trace

theorem actual_exit_trace {a fr entry result start stop p out fuel}
    (trace : PostTrace a fr entry result start stop p.posts.size.toUInt64 0 p out fuel) :
    «exit_check$fuel» (m:=Option) (fuel+6) a p fr entry result start stop=some (true,out) := by
  rw [actual_post_init fuel]
  exact actual_post_trace trace
#print axioms actual_exit_trace

end Vesper.EqActual
