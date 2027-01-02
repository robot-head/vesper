import Full
namespace Vesper
set_option maxRecDepth 16000
def sourceAst : Ast := ⟨#[⟨2,0,0,10,0,0,0,0⟩],#[]⟩
def sourceFrame : Frame := ⟨#[⟨10,leaf 28⟩],0⟩
def sourceBase : Prover := ⟨#[999],#[],#[],#[],#[],20,false⟩
def sourceAfter : Prover := {sourceBase with loan_path:=#[]}
theorem stale_guard_mutant_accepts :
    «call_places$fuel» (m:=Option) 80 sourceAst sourceBase sourceFrame #[⟨1,true,0,0⟩]
      #[⟨100,leaf 27⟩] #[true]=some (true,sourceAfter) := by rfl
#print axioms stale_guard_mutant_accepts
end Vesper
