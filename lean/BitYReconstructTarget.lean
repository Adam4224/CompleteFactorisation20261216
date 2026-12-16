module

public import BitYReconstructDerivativePaid
public import BitYReconstructMultiply

@[expose] public section

/-! Share the derivative, then its square. Only the stated two
products are evaluated, and their debits are returned in order. -/
namespace BitYReconstruct
open BitXCode BitYCost BitYPre
open LiteralPublicOrder (Word)
open LiteralPublicSquare (derivativeWord bound)
open BitPublicOrderClock (multiplyRun)
open BitPublicLiftClock (targetRun)
open BitArchiveProductCost (mass)
set_option maxRecDepth 18000
set_option maxHeartbeats 3600000
variable {M L P ρ : T} {low p : Word} {A B i j k : ℕ}

def targetAfter := billThree.lam.app ((multiplyCode T.arg.snd.snd.fst T.arg.snd.snd.snd.fst
  T.arg.fst.fst T.arg.snd.snd.snd.snd).mk (T.arg.fst.snd.mk T.arg.snd.fst))
def targetSquare := targetAfter.lam.app
  ((multiplyCode T.outer.fst.fst T.outer.fst.snd.fst T.arg.fst T.arg.fst).mk
    (T.arg.snd.mk T.outer.fst))
def targetStart := targetSquare.lam.app (derivativePaid T.arg.fst T.arg.snd.fst)
def targetCode (M L P : T) := targetStart.lam.app (M.mk (L.mk P))
def targetWork (B : ℕ) := feeBook B+multiplyWork B+160*B+1400

theorem target_counted (m : Within M ρ (num A) i) (lo : Within L ρ (wordTree low) j)
    (x : Within P ρ (wordTree p) k) (fit : (targetRun A low p).2.size≤B) :
    Within (targetCode M L P) ρ (runTree wordTree (targetRun A low p))
      (i+j+k+targetWork B*(targetRun A low p).2) := by
  let d := derivativeWord low
  let u := derivativeFee A low
  let sq := multiplyRun A low d d
  let prod := multiplyRun A low sq.1 p
  let total := sq.2+prod.2+u
  have sm {r : ℕ} (h : r≤total) : r.size≤B := (Nat.size_le_size h).trans fit
  have lt : 0<u := (Nat.succ_pos _).trans_le (derivative_price_bounds A low).1
  have tt : 0<total := by unfold total; omega
  let init := (num A).pair ((wordTree low).pair (wordTree p))
  let e := push init targetStart ρ
  have arg : Within T.arg e init 2 := Within.arg
  have der := derivative_paid_counted arg.left arg.right.left (sm (r:=u) (by unfold total; omega))
  let f := push ((wordTree d).pair (num u)) targetSquare e
  have dc : Within T.arg f ((wordTree d).pair (num u)) 2 := Within.arg
  have env : Within T.outer.fst f init 4 := Within.outer.left
  have square := multiply_counted env.left env.right.left dc.left dc.left
    (sm (r:=sq.2) (by unfold total; omega))
  let g := push ((runTree wordTree sq).pair ((num u).pair init)) targetAfter f
  have row : Within T.arg g ((runTree wordTree sq).pair ((num u).pair init)) 2 := Within.arg
  have vars := row.right.right
  have mul := multiply_counted vars.left vars.right.left row.left.left vars.right.right
    (sm (r:=prod.2) (by unfold total; omega))
  have bill := bill_three (wordTree prod.1) g (a:=sq.2) (b:=prod.2) (c:=u) (B:=B)
    (sm (by unfold total; omega)) (sm (by unfold total; omega))
    (sm (by unfold total; omega)) (sm (by unfold total; omega))
  have a := Within.app Within.lam (Within.mk mul (Within.mk row.left.right row.right.left)) bill
  have b := Within.app Within.lam (Within.mk square (Within.mk dc.right env)) a
  have c := Within.app Within.lam der b
  have y := Within.app Within.lam (Within.mk m (Within.mk lo x)) c
  have budget : (feeBook B+1000)*u + multiplyWork B*sq.2 + multiplyWork B*prod.2 +
      160*B+350 ≤ targetWork B*total := by
    unfold targetWork
    have h₁ := Nat.mul_le_mul_left (feeBook B+1000) (show u≤total by unfold total; omega)
    have h₂ := Nat.mul_le_mul_left (multiplyWork B) (show sq.2+prod.2≤total by unfold total; omega)
    have h₃ := Nat.le_mul_of_pos_right (160*B+400) tt
    rw [Nat.mul_add] at h₂
    rw [show feeBook B+multiplyWork B+160*B+1400 =
      (feeBook B+1000)+multiplyWork B+(160*B+400) by omega,Nat.add_mul _ _ total,Nat.add_mul _ _ total]
    omega
  refine y.mono ?_
  change _ ≤ i+j+k+targetWork B*total
  dsimp only [prod,sq,u,d] at budget ⊢
  omega

end BitYReconstruct
#print axioms BitYReconstruct.target_counted
