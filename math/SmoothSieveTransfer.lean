module

public import SmoothPatternCounts

@[expose] public section

/-! Astra 6.2. Quantitative transfer from ordinary smooth intervals to the
exact physical numerator. Absolute errors of all signed divisors are
summed before the denominator of a rare pattern is used. -/
namespace SmoothSieveTransfer
open Finset SmoothPatternCounts ScalarPopulations SmoothIntervals
open scoped Classical BigOperators

noncomputable def signed (s : Finset ℕ) (β : ℝ) := ∏ p∈s,(1-(p:ℝ)^(-β))
noncomputable def positive (s : Finset ℕ) (r : ℝ) := ∏ p∈s,(1+(p:ℝ)^r)
def divisor (s : Finset ℕ) := ∏ p∈s,p

theorem powerProduct (s : Finset ℕ) (r : ℝ) : ((divisor s:ℕ):ℝ)^r=∏ p∈s,(p:ℝ)^r := by
  rw [divisor,Nat.cast_prod,← Real.finsetProd_rpow _ _ (fun p _ => Nat.cast_nonneg p) r]

theorem unsigned (s : Finset ℕ) (r : ℝ) :
    (∑ v∈s.powerset,((divisor v:ℕ):ℝ)^r)=positive s r := by
  simp only [powerProduct,positive,productExpansion]

theorem expansion (s : Finset ℕ) (β : ℝ) :
    signed s β = ∑ v∈s.powerset,(-1:ℝ)^v.card*((divisor v:ℕ):ℝ)^(-β) := by
  simp only [signed,signedProduct,powerProduct]

theorem tiltedTerm {d cut : ℕ} (cp : 0<cut) (large : cut<d) (β τ : ℝ) (tp : 0<τ) :
    (d:ℝ)^(-β) ≤ (cut:ℝ)^(-τ)*(d:ℝ)^(-β+τ) := by
  have cp' : 0<(cut:ℝ) := by exact_mod_cast cp
  have cd : (cut:ℝ)≤d := by exact_mod_cast large.le
  calc
    _ = (d:ℝ)^(-τ)*(d:ℝ)^(-β+τ) := by
      rw [← Real.rpow_add (cp'.trans_le cd)]; congr 1;ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos cp' cd (by linarith))
      (Real.rpow_nonneg (Nat.cast_nonneg d) _)

noncomputable def envelope (E : Finset ℕ) (κ ε B β τ : ℝ) (cut : ℕ) :=
  κ*ε*positive E (-β) + κ*(B+1)*(cut:ℝ)^(-τ)*positive E (-β+τ)

/-- Only ordinary counts at the divided intervals occur in the hypotheses.
The cutoff may be much smaller than the largest divisor of the sieve. -/
theorem numeratorError (y x len h Q s cut : ℕ) (κ ε B β τ : ℝ)
    (hp : 0<h) (qp : 0<Q) (sq : s∣Q) (cs : s.Coprime h) (qs : smooth y Q)
    (cp : 0<cut) (tp : 0<τ) (kz : 0≤κ) (ez : 0≤ε) (bz : 0≤B) :
    let E := forbidden y h Q s
    let A (v : Finset ℕ) := ((segment y x len (s*divisor v)).card:ℝ)
    (∀ v∈E.powerset, divisor v≤cut →
      |A v-κ*((divisor v:ℕ):ℝ)^(-β)| ≤ κ*ε*((divisor v:ℕ):ℝ)^(-β)) →
    (∀ v∈E.powerset, cut<divisor v → A v≤B*κ*((divisor v:ℕ):ℝ)^(-β)) →
    |((numerator y x len h Q s).card:ℝ)-κ*signed E β| ≤ envelope E κ ε B β τ cut := by
  intro E A short longCount
  classical
  let v0 (v : Finset ℕ) := ((divisor v:ℕ):ℝ)^(-β)
  let v1 (v : Finset ℕ) := ((divisor v:ℕ):ℝ)^(-β+τ)
  let tilt := (cut:ℝ)^(-τ)
  have t0 : 0≤tilt := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have v0z (v) : 0≤v0 v := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have v1z (v) : 0≤v1 v := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have point (v) (hv : v∈E.powerset) : |A v-κ*v0 v| ≤ κ*ε*v0 v + κ*(B+1)*tilt*v1 v := by
    by_cases low : divisor v≤cut
    · exact (short v hv low).trans (le_add_of_nonneg_right (mul_nonneg
        (mul_nonneg (mul_nonneg kz (by linarith)) t0) (v1z v)))
    · have gt := Nat.lt_of_not_ge low
      have pfx := longCount v hv gt
      have pos : 0≤A v := Nat.cast_nonneg _
      have budget : |A v-κ*v0 v| ≤ κ*(B+1)*v0 v := by
        rw [abs_le]
        change A v≤B*κ*v0 v at pfx
        constructor <;> nlinarith only [pfx,pos,mul_nonneg (mul_nonneg kz bz) (v0z v),mul_nonneg kz (v0z v)]
      have increase := mul_le_mul_of_nonneg_left (tiltedTerm cp gt β τ tp)
        (mul_nonneg kz (show 0≤B+1 by linarith))
      change κ*(B+1)*v0 v ≤ κ*(B+1)*(tilt*v1 v) at increase
      exact budget.trans (by linarith [mul_nonneg (mul_nonneg kz ez) (v0z v),mul_assoc (κ*(B+1)) tilt (v1 v)])
  have expanded := exactNumerator y x len h Q s hp qp sq cs qs
  change ((numerator y x len h Q s).card:ℝ)=∑ v∈E.powerset,(-1:ℝ)^v.card*A v at expanded
  rw [expanded,expansion,mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ v∈E.powerset,(κ*ε*v0 v+κ*(B+1)*tilt*v1 v) := by
      apply sum_le_sum
      intro v hv
      rw [show (-1:ℝ)^v.card*A v-κ*((-1:ℝ)^v.card*((divisor v:ℕ):ℝ)^(-β)) =
        (-1:ℝ)^v.card*(A v-κ*v0 v) by dsimp only [v0];ring,
        abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
      exact point v hv
    _ = _ := by
      rw [sum_add_distrib,← mul_sum,← mul_sum]
      dsimp only [v0,v1,tilt,envelope];rw [unsigned,unsigned]

end SmoothSieveTransfer
#print axioms SmoothSieveTransfer.numeratorError
