module

public import PhysicalSmoothShift
public import PrimeHarmonic

@[expose] public section

/-! Astra 6.2. Uniform correction of every small-prime product in the
physical scalar score formula, including saturated score primes. -/
noncomputable section
namespace SaddleEulerCorrection
open Finset Real SmoothSieveTransfer SaddleFormula PrimeHarmonic
open scoped Classical BigOperators

theorem productLoss {α : Type*} (S : Finset α) (v : α→ℝ) (range : ∀p∈S,0≤v p ∧ v p≤1) :
    (∏p∈S,v p)≤1 ∧ 1-(∏p∈S,v p)≤∑p∈S,(1-v p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S fresh ih =>
    obtain ⟨hi,loss⟩ := ih (fun p ps => range p (mem_insert_of_mem ps))
    have h := range x (mem_insert_self _ _)
    rw [prod_insert fresh,sum_insert fresh]
    refine ⟨(mul_le_mul_of_nonneg_left hi h.1).trans ((mul_one _).le.trans h.2),?_⟩
    have gain := mul_le_of_le_one_left (sub_nonneg.mpr hi) h.2
    linarith only [loss,gain,show v x*(1-∏p∈S,v p)=v x-v x*(∏p∈S,v p) by ring]

def factor (β : ℝ) (p : ℕ) := (1-(p:ℝ)^(-β))/(1-1/(p:ℝ))

theorem factorRange {p : ℕ} (pr : p.Prime) {β : ℝ} (bp : 0<β) (bo : β≤1) :
    0≤factor β p ∧ factor β p≤1 := by
  have p1 : 1<(p:ℝ) := by exact_mod_cast pr.one_lt
  have pp := zero_lt_one.trans p1
  have den : 0<1-1/(p:ℝ) := sub_pos.mpr ((div_lt_one pp).mpr p1)
  have a := Real.rpow_le_rpow_of_exponent_le p1.le (neg_le_neg bo)
  rw [Real.rpow_neg_one] at a
  refine ⟨div_nonneg (SmoothEuler.localPositive pr (neg_lt_zero.mpr bp)).le den.le,(div_le_one den).mpr ?_⟩
  simpa only [one_div] using sub_le_sub_left a 1

theorem loss {p : ℕ} (pr : p.Prime) {β : ℝ} (bo : β≤1) (small : (1-β)*Real.log p≤1) :
    1-factor β p≤4*(1-β)*(Real.log p/(p:ℝ)) := by
  let v : ℝ := p
  have p2 : 2≤v := by dsimp only [v];exact_mod_cast pr.two_le
  have pp : 0<v := by linarith only [p2]
  have p1 : 1≤v := by linarith only [p2]
  have den : (1/2:ℝ)≤1-1/v := by
    have inv := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) p2
    linarith only [inv]
  have dp : 0<1-1/v := by linarith only [den]
  let b := (1-β)*Real.log v
  have bz : 0≤b := mul_nonneg (sub_nonneg.mpr bo) (Real.log_nonneg p1)
  have exp := (le_abs_self (Real.exp b-1)).trans (Real.abs_exp_sub_one_le ((abs_of_nonneg bz).le.trans small))
  rw [abs_of_nonneg bz] at exp
  have val : v^(-β)=Real.exp b/v := by
    rw [Real.rpow_def_of_pos pp,←Real.exp_log pp,←Real.exp_sub];dsimp only [b];rw [Real.log_exp];congr 1;ring
  have id : 1-factor β p=((Real.exp b-1)/v)/(1-1/v) := by
    change 1-(1-v^(-β))/(1-1/v)=_;rw [val,one_sub_div dp.ne'];congr 1;ring
  rw [id]
  have H : (Real.exp b-1)/v≤2*b/v := div_le_div_of_nonneg_right exp pp.le
  have gain := mul_le_mul_of_nonneg_left den (show 0≤4*b/v by positivity)
  apply (div_le_iff₀ dp).mpr
  change _≤4*(1-β)*(Real.log v/v)*(1-1/v)
  calc
    _ ≤ 2*b/v := H
    _ = (4*b/v)*(1/2) := by ring
    _ ≤ (4*b/v)*(1-1/v) := gain
    _ = _ := by dsimp only [b];ring

theorem productRatio (S : Finset ℕ) (β : ℝ) :
    signed S β/ProgressionSieve.density S=∏p∈S,factor β p := by
  simp only [factor,signed,ProgressionSieve.density,prod_div_distrib]

theorem correction (z : ℕ) (zp : 0<z) (S : Finset ℕ) (sub : S⊆(z+1).primesBelow)
    {β : ℝ} (bp : 0<β) (bo : β≤1) (tiny : (1-β)*Real.log z≤1) :
    signed S β/ProgressionSieve.density S≤1 ∧
    1-signed S β/ProgressionSieve.density S≤4*(1-β)*(Real.log z+Real.log 4) := by
  rw [productRatio]
  have pr (p) (h : p∈S) := Nat.prime_of_mem_primesBelow (sub h)
  have each (p) (h : p∈S) : 1-factor β p≤4*(1-β)*(Real.log p/(p:ℝ)) := by
    have le := Nat.le_of_lt_succ (Nat.lt_of_mem_primesBelow (sub h))
    exact loss (pr p h) bo ((mul_le_mul_of_nonneg_left (Real.log_le_log (Nat.cast_pos.mpr (pr p h).pos) (Nat.cast_le.mpr le))
      (sub_nonneg.mpr bo)).trans tiny)
  have H := productLoss S (factor β) (fun p ph => factorRange (pr p ph) bp bo)
  have sumlow : (∑p∈S,Real.log p/(p:ℝ))≤PrimeHarmonic.H z := sum_le_sum_of_subset_of_nonneg sub
    (fun p _ _ => div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))
  refine ⟨H.1,H.2.trans ((sum_le_sum each).trans ?_)⟩
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left (sumlow.trans (upper z zp)) (mul_nonneg (by norm_num) (sub_nonneg.mpr bo))

theorem shapeUpper {s : ℕ} (E : Finset ℕ) (β c : ℝ) (cz : 0≤c) (bp : 0<β) (bo : β≤1)
    (pr : ∀p∈E,p.Prime) :
    c*(s:ℝ)^(1-β)*signed E β/ProgressionSieve.density E≤c*(s:ℝ)^(1-β) := by
  rw [mul_div_assoc,productRatio]
  exact mul_le_of_le_one_right (mul_nonneg cz (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    (productLoss E (factor β) (fun p ph => factorRange (pr p ph) bp bo)).1

end SaddleEulerCorrection
#print axioms SaddleEulerCorrection.correction
#print axioms SaddleEulerCorrection.shapeUpper
