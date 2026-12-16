module

public import BitYCarriedInsert

@[expose] public section

/-! The two emitted folds computing all prime powers and the
coefficient itself. Each intermediate power fits in the final width. -/
noncomputable section
namespace BitYCarried
open KalaiLocalRootCRT (PrimePower moduli modulus_positive carriedWeight)
open KalaiCarriedFactors (addPrime merge merged_product coefficientFactors coefficient_product)
open KalaiPhysicalFilter (modulus)
open KalaiPrimePowerRoots (weight)
open KalaiDyadicProposal (bandUpper)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000
variable {n m k q p W : ℕ} {xs d u v : List ℕ} {f : PrimePower} {fs : List PrimePower}
open BitXCode BitYCost
open BitXCode (index)
open BitYDelayed (delay)
open BitYDelayCost (head closure)
open BitYPre (indexed eq_apply add_apply mul_apply pow_apply)
variable {a b c d' x y z t g r u' e ρ η : T} {i j l : ℕ}

open BitYArithmetic (powCost powStepCost)
noncomputable def moduliCode := YPrograms.code.KalaiLocalRootCRT.moduli
noncomputable def moduliStep := YPrograms.code.KalaiLocalRootCRT.moduli._f
noncomputable def moduliBody := moduliStep.right.right
noncomputable def modulusCode := YPrograms.code.KalaiPhysicalFilter.modulus
noncomputable def modulusStep := YPrograms.code.KalaiPhysicalFilter.modulus._f
noncomputable def modulusBody := modulusStep.right.right

def powerFee (W : ℕ) := W * powStepCost (W+1) + 500
def productFee (W : ℕ) := W * (64*W+60) + 420

theorem power_bound (h : Fits W (f::fs)) : powCost f.p f.e + 350 ≤ powerFee W := by
  have z : max 1 (f.p^f.e).size ≤ W+1 := max_le (by omega) (Nat.le.step h.head)
  have len := h.exp_size
  unfold powCost powerFee powStepCost
  rw [Nat.add_assoc]
  gcongr <;> omega

theorem moduli_loop (h : Fits W fs) (ρ η : T) :
    Call (delay BitYDelayed.tail (pack fs) (.pair moduliStep.right ρ) η) .nil
      (vec (moduli fs)) (fs.length*powerFee W+200) := by
  induction fs with
  | nil =>
    let e := push .nil moduliBody (push .nil moduliBody.lam ρ)
    have t := within_eval% moduliBody at e using []
    exact (head (BitYDelayCost.stop BitYDelayed.tail (.pair moduliStep.right ρ) η)
      (Call.body Within.lam) (Call.body t)).mono (by simp)
  | cons f fs ih =>
    let worker := T.pair moduliStep.right ρ
    let e := push (delay BitYDelayed.tail (pack fs) worker η) moduliBody
      (push (pack (f::fs)) moduliBody.lam ρ)
    have w := within_eval% moduliBody at e using [pow_apply,previous (ih h.tail)]
    have t := head (BitYDelayCost.list (pp f) (pack fs) worker η)
      (Call.body Within.lam) (Call.body w)
    have bound := power_bound h
    exact t.mono (by rw [List.length_cons,Nat.succ_mul fs.length]; omega)

theorem moduli_run (ok : Fits W fs) {a ρ : T} {i : ℕ} (h : Within a ρ (pack fs) i) :
    Within (.app moduliCode a) ρ (vec (moduli fs)) (i+W*powerFee W+230) := by
  let e := push (pack fs) moduliCode.right ρ
  have r := moduli_loop ok e (closure BitYDelayed.tail (pack fs) e)
  have t := enter r (indexed 0 (x:=pack fs) (ρ:=e) rfl) (Within.lam (p:=moduliStep.right))
  have le := Nat.mul_le_mul_right (powerFee W) ok.length
  exact (Within.app .lam h t).mono (by omega)

theorem modulus_loop (h : Fits W fs) (ρ η : T) :
    Call (delay BitYDelayed.tail (vec (moduli fs)) (.pair modulusStep.right ρ) η) .nil
      (num (modulus (moduli fs))) (fs.length*productFee W+200) := by
  induction fs with
  | nil =>
    let e := push .nil modulusBody (push .nil modulusBody.lam ρ)
    have t := within_eval% modulusBody at e using []
    exact (head (BitYDelayCost.stop BitYDelayed.tail (.pair modulusStep.right ρ) η)
      (Call.body Within.lam) (Call.body t)).mono (by simp)
  | cons f fs ih =>
    let worker := T.pair modulusStep.right ρ
    let e := push (delay BitYDelayed.tail (vec (moduli fs)) worker η) modulusBody
      (push (vec (moduli (f::fs))) modulusBody.lam ρ)
    have w := within_eval% modulusBody at e using [mul_apply,previous (ih h.tail)]
    have t := head (BitYDelayCost.list (num (f.p^f.e)) (vec (moduli fs)) worker η)
      (Call.body Within.lam) (Call.body w)
    have q := h.head
    have s := h.tail.width
    have bound : (f.p ^ f.e).size*(64*(modulus (moduli fs)).size+60) ≤ W*(64*W+60) := by gcongr
    exact t.mono (by rw [List.length_cons,Nat.succ_mul fs.length]; unfold productFee; omega)

theorem modulus_run (ok : Fits W fs) {a ρ : T} {i : ℕ} (h : Within a ρ (vec (moduli fs)) i) :
    Within (.app modulusCode a) ρ (num (modulus (moduli fs))) (i+W*productFee W+230) := by
  let e := push (vec (moduli fs)) modulusCode.right ρ
  have r := modulus_loop ok e (closure BitYDelayed.tail (vec (moduli fs)) e)
  have t := enter r (indexed 0 (x:=vec (moduli fs)) (ρ:=e) rfl) (Within.lam (p:=modulusStep.right))
  have le := Nat.mul_le_mul_right (productFee W) ok.length
  exact (Within.app .lam h t).mono (by omega)

end BitYCarried
#print axioms BitYCarried.moduli_run
#print axioms BitYCarried.modulus_run
