module

public import BitYCarriedModuli
public import BitYCarriedWidths

@[expose] public section

/-! Price the actual delayed two-step recursion for the local
weight. The recursive arm requests the predecessor's predecessor
without evaluating the intermediate result. -/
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

noncomputable def weightCode := YPrograms.code.KalaiPrimePowerRoots.weight
noncomputable def weightStep := YPrograms.code.KalaiPrimePowerRoots.weight._f
noncomputable def weightBody := weightStep.right.right.right
noncomputable def weightEnv (p : ℕ) (ρ : T) := push (num p) weightStep.right ρ
noncomputable def weightFn (p : ℕ) (ρ : T) := T.pair weightStep.right.right (weightEnv p ρ)
noncomputable def entry (p e : ℕ) (ρ η : T) :=
  delay BitYDelayed.smaller (num e) (weightFn p ρ) η

theorem pred {p : ℕ} (h : Within a ρ (num p) i) :
    Within (.app predCode a) ρ (num (p-1)) (i+15*p.size+6) := by
  obtain ⟨u,l,z⟩ := h
  obtain ⟨v,hv,c⟩ := BitYArithmetic.pred_counted z
  exact ⟨v,by omega,c⟩

theorem high {n i j k : ℕ} {a b c x y z e ρ : T}
    (r : Within a ρ (num (n+1)) i) (s : Within b ρ x j) (t : Within c ρ (.pair y e) k)
    {l : ℕ} (next : Within y (push (num n) y e) z l) :
    Within (.app (.app (.app BitYChoices.natCases a) b) c) ρ z
      (i+j+k+l+15*(n+1).size+40) := by
  let u := push (.pair y e) BitYChoices.natCases.right.right.right
    (push x BitYChoices.natCases.right.right (push (num (n+1)) BitYChoices.natCases.right ρ))
  have p := indexed 2 (x:=num (n+1)) (ρ:=u) rfl
  have f := pred p
  rw [Nat.add_sub_cancel] at f
  exact (Within.app (.app (.app .lam r .lam) s .lam) t
    (p.positive (Nat.succ_pos n) (.app .arg f next))).mono (by omega)

theorem skip (h : Call (entry p n ρ η) .nil y i)
    {a δ : T} {j : ℕ} (w : Within a δ (entry p (n+1) ρ η) j) :
    Within (.app (.lam (.app .arg (.literal .nil)))
      (.app (.lam (.app .arg (.literal (.bit true)))) a)) δ y (i+j+15*(n+1).size+45) := by
  have r := BitYDelayCost.skip w (BitYDelayCost.number n (weightFn p ρ) η)
  exact (Within.app .lam r (h.run .arg .literal)).mono (by omega)

def weightFee (W : ℕ) := 300*W+W*(64*(2*W)+60)+1050
def weightPrice (W n : ℕ) := n*weightFee W+230

theorem pricedAdd {x y ρ : T} {i j n p : ℕ}
    (a : Within x ρ (num (n+3)) i) (b : Within y ρ (num (p*weight p n)) j) :
    Within (.app (.app BitXCode.addCode x) y) ρ (num (n+3+p*weight p n))
      (i+j+15*(n+3).size+64*(p*weight p n).size+24) :=
  BitYPre.add_apply a b

theorem weight_loop (hp : p.Prime) (a : p.size ≤ W) (n : ℕ) (b : n ≤ W)
    (w : (p^n).size ≤ W) (ρ η : T) :
    Call (entry p n ρ η) .nil (num (weight p n)) (weightPrice W n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      let e := push .nil weightBody (push (num 0) weightStep.right.right (weightEnv p ρ))
      have t := within_eval% weightBody at e using []
      exact (head (BitYDelayCost.stop BitYDelayed.smaller (weightFn p ρ) η)
        (Call.body Within.lam) (Call.body t)).mono (by unfold weightPrice; simp)
    | 1 =>
      let e := push (entry p 0 ρ η) weightBody (push (num 1) weightStep.right.right (weightEnv p ρ))
      have t := within_eval% weightBody at e using [high (n:=0)]
      have f := head (BitYDelayCost.number 0 (weightFn p ρ) η) (Call.body Within.lam) (Call.body t)
      exact f.mono (by unfold weightPrice weightFee; rw [show Nat.size (0+1)=1 from rfl]; omega)
    | n+2 =>
      have small : (p^n).size ≤ W :=
        (Nat.size_le_size (Nat.pow_le_pow_right hp.pos (by omega : n≤n+2))).trans w
      let e := push (entry p (n+1) ρ η) weightBody (push (num (n+2)) weightStep.right.right (weightEnv p ρ))
      have rec' := ih n (by omega) (by omega) small
      have t := within_eval% weightBody at e using
        [high (n:=n+1),high (n:=n),skip rec',pricedAdd (n:=n) (p:=p),BitYPre.add_apply,BitYPre.mul_apply]
      have r := head (BitYDelayCost.number (n+1) (weightFn p ρ) η)
        (Call.body Within.lam) (Call.body t)
      rw [weight]
      have s := weight_size hp small
      have u := BitYArithmetic.size_mul p (weight p n)
      have cost : p.size*(64*(weight p n).size+60) ≤ W*(64*(2*W)+60) := by gcongr
      have z := size_self n
      have z1 := size_self (n+1)
      have z2 := size_self (n+1+1)
      have z3 := size_self (n+3)
      exact r.mono (by
        unfold weightPrice
        rw [Nat.add_mul n 2,show Nat.size 3=2 from rfl]
        unfold weightFee
        omega)

theorem weight_run (hp : p.Prime) (a : p.size ≤ W) (b : n ≤ W) (w : (p^n).size ≤ W)
    {x y ρ : T} {i j : ℕ} (u : Within x ρ (num p) i) (v : Within y ρ (num n) j) :
    Within (.app (.app weightCode x) y) ρ (num (weight p n)) (i+j+weightPrice W W+40) := by
  let e := push (num n) weightCode.right.right (push (num p) weightCode.right ρ)
  have h := weight_loop hp a n b w e (closure BitYDelayed.smaller (num n) e)
  have step : Within (.app weightStep (index 1)) e (weightFn p e) 7 :=
    Within.app .lam (indexed 1 rfl) .lam
  have r := h.run (Within.app .lam Within.outer.left .lam) .literal
  have t := Nat.mul_le_mul_right (weightFee W) b
  exact (Within.app (.app .lam u .lam) v (.app (.app .lam (indexed 0 rfl) .lam)
    step r)).mono (by unfold weightPrice; omega)

end BitYCarried
#print axioms BitYCarried.weight_run

/-! Envelope for the thinning coin denominator. No square-divisor
search is performed by this calculation. -/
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

noncomputable def totalCode := YPrograms.code.KalaiLocalRootCRT.carriedWeight
noncomputable def totalStep := YPrograms.code.KalaiLocalRootCRT.carriedWeight._f
noncomputable def totalBody := totalStep.right.right

def totalFee (W : ℕ) := weightPrice W W + (2*W)*(64*(2*W)+60)+400

theorem total_loop (h : Fits W fs) (ρ η : T) :
    Call (delay BitYDelayed.tail (pack fs) (.pair totalStep.right ρ) η) .nil
      (num (carriedWeight fs)) (fs.length*totalFee W+200) := by
  induction fs with
  | nil =>
    let e := push .nil totalBody (push .nil totalBody.lam ρ)
    have t := within_eval% totalBody at e using []
    exact (head (BitYDelayCost.stop BitYDelayed.tail (.pair totalStep.right ρ) η)
      (Call.body Within.lam) (Call.body t)).mono (by simp)
  | cons f fs ih =>
    let worker := T.pair totalStep.right ρ
    let e := push (delay BitYDelayed.tail (pack fs) worker η) totalBody
      (push (pack (f::fs)) totalBody.lam ρ)
    have w := within_eval% totalBody at e using [BitYPre.mul_apply,
      weight_run f.prime h.prime h.exponent h.head,previous (ih h.tail)]
    have t := head (BitYDelayCost.list (pp f) (pack fs) worker η)
      (Call.body Within.lam) (Call.body w)
    have q := weight_size f.prime h.head
    have s := h.tail.total
    have bound : (weight f.p f.e).size*(64*(carriedWeight fs).size+60) ≤ (2*W)*(64*(2*W)+60) :=
      Nat.mul_le_mul q (Nat.add_le_add_right (Nat.mul_le_mul_left _ s) _)
    exact t.mono (by rw [List.length_cons,Nat.succ_mul fs.length]; unfold totalFee; omega)

theorem total_run (ok : Fits W fs) {a ρ : T} {i : ℕ} (h : Within a ρ (pack fs) i) :
    Within (.app totalCode a) ρ (num (carriedWeight fs)) (i+W*totalFee W+230) := by
  let e := push (pack fs) totalCode.right ρ
  have r := total_loop ok e (closure BitYDelayed.tail (pack fs) e)
  have t := enter r (indexed 0 (x:=pack fs) (ρ:=e) rfl) (Within.lam (p:=totalStep.right))
  have le := Nat.mul_le_mul_right (totalFee W) ok.length
  exact (Within.app .lam h t).mono (by omega)

end BitYCarried
#print axioms BitYCarried.total_run
