module

public import LateReachedMarkedPost
public import ReachedProductMeanDraft

@[expose] public section

/-! Astra 6.2. Price the public return on the original law, integrating
only the solver word selected by the actual pivot work. -/
noncomputable section
namespace ReachedPivotMass
open PrivateVirtualUniform ReachedProductMeanDraft LatePublicContinuation
open MainPrivatePostQuota MainPrivateEpochProbability MainInternalChildLoop
open PublicPivotFinishLaw (Pivots afterCoins after)
open scoped Classical BigOperators
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000

variable {N : ℕ} {W F C : Type} [Fintype W] [Nonempty W]
variable (get : W→Outcome N (Pivots F))
variable (S : Pivots F→Type) [∀w,Fintype (S w)] [∀w,Nonempty (S w)]
variable (solve : (w : Pivots F)→S w→Reply N C)

def rate : Outcome N (Pivots F)→ℝ
  | .failed => 0
  | .factor _ _ => 1
  | .row ws => prob (fun z : S ws=>ReplySuccess (solve ws z))

private theorem change_instance {A : Type*} {a b : Fintype A} (p : A→Prop) :
    @prob A a p = @prob A b p := by cases Subsingleton.elim a b; rfl

theorem original :
    prob (fun z=>ReplySuccess (LatePublicContinuation.finish get S solve z)) =
      avg (fun w : W=>rate S solve (get w)) := by
  let B := MatrixBook get S
  let stage (w : W) (b : B) := ReplySuccess (after S solve (get w) (b w))
  change prob (fun z : W×B=>stage z.1 z.2) = _
  rw [prob_prod stage]
  change avg (fun w=>prob (stage w))=_
  apply congrArg avg
  funext w
  let p (z : afterCoins S (get w)) := ReplySuccess (after S solve (get w) z)
  have coord := prob_pi_at (A:=fun a : W=>afterCoins S (get a)) w p
  change prob (fun b : B=>p (b w)) = _
  calc
    _ = prob p := (change_instance _).trans coord
    _ = _ := by
      dsimp only [p]
      generalize get w = x
      cases x with
      | failed => simp [rate,after,ReplySuccess,Reply.divisor,Reply.output,prob,indicator]
      | factor d hd => simp [rate,after,ReplySuccess,Reply.divisor,Reply.output,prob,indicator]
      | row ws =>
        exact change_instance (fun z : S ws=>ReplySuccess (solve ws z))

theorem half_avg {A : Type*} [Fintype A] (p : A→ℝ) :
    (1:ℝ)/2*avg p=avg (fun a=>(1:ℝ)/2*p a) := by
  unfold avg
  rw [←Finset.mul_sum]
  ring

end ReachedPivotMass
set_option linter.hashCommand false in
#print axioms ReachedPivotMass.original
