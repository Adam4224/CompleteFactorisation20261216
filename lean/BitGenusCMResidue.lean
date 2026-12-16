module

public import BitGenusCMIntegral

@[expose] public section

/-! Reduction on the valuation ring. The auxiliary function is zero off
the ring. All algebraic identities below require integral arguments. -/
noncomputable section
namespace BitGenusCM
open Module
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8500
open Real Periods

open IsLocalRing
abbrev κ (O : ValuationSubring ℂ) := ResidueField O
variable {O : ValuationSubring ℂ}

def red (O : ValuationSubring ℂ) (z : ℂ) : κ O :=
  if h : z ∈ O then residue O ⟨z,h⟩ else 0

theorem reduce (x : O) : red O x.val = residue O x := by simp [red,x.property]

theorem red_eq_zero {x : ℂ} (hx : O.valuation x ≤ 1) :
    red O x = 0 ↔ O.valuation x < 1 := by
  let z : O := ⟨x,(O.valuation_le_one_iff _).mp hx⟩
  exact (congrArg (· = 0) (reduce z)).to_iff.trans
    ((residue_eq_zero_iff z).trans (O.valuation_lt_one_iff z))

theorem red_ne {x : ℂ} (hx : O.valuation x = 1) : red O x ≠ 0 :=
  fun h => ((red_eq_zero hx.le).mp h).ne hx

@[simp] theorem red_zero (O : ValuationSubring ℂ) : red O 0 = 0 :=
  (reduce (0:O)).trans (map_zero _)

@[simp] theorem red_one (O : ValuationSubring ℂ) : red O 1 = 1 :=
  (reduce (1:O)).trans (map_one _)

@[simp] theorem red_nat (O : ValuationSubring ℂ) (n : ℕ) : red O n = n := by
  simpa using (reduce (n:O)).trans (map_natCast _ n)

theorem red_mul {x y : ℂ} (hx : O.valuation x ≤ 1) (hy : O.valuation y ≤ 1) :
    red O (x*y) = red O x * red O y := by
  let a : O := ⟨x,(O.valuation_le_one_iff _).mp hx⟩
  let b : O := ⟨y,(O.valuation_le_one_iff _).mp hy⟩
  exact (reduce (a*b)).trans ((map_mul _ a b).trans (congrArg₂ (· * ·) (reduce a).symm (reduce b).symm))

theorem red_pow {x : ℂ} (hx : O.valuation x ≤ 1) (n : ℕ) :
    red O (x^n) = red O x ^ n := by
  let a : O := ⟨x,(O.valuation_le_one_iff _).mp hx⟩
  exact (reduce (a^n)).trans ((map_pow _ a n).trans (congrArg (· ^ n) (reduce a).symm))

theorem red_add {x y : ℂ} (hx : O.valuation x ≤ 1) (hy : O.valuation y ≤ 1) :
    red O (x+y) = red O x + red O y := by
  let a : O := ⟨x,(O.valuation_le_one_iff _).mp hx⟩
  let b : O := ⟨y,(O.valuation_le_one_iff _).mp hy⟩
  exact (reduce (a+b)).trans ((map_add _ a b).trans (congrArg₂ (· + ·) (reduce a).symm (reduce b).symm))

theorem red_sum {ι : Type} (s : Finset ι) {f : ι → ℂ} (h : ∀ i, O.valuation (f i) ≤ 1) :
    red O (∑ i ∈ s, f i) = ∑ i ∈ s, red O (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,red_add (h i) (O.valuation.map_sum_le (fun j _ => h j)),ih,
      Finset.sum_insert hi]

theorem val_prod {ι : Type} (s : Finset ι) {f : ι → ℂ} (h : ∀ i, O.valuation (f i) ≤ 1) :
    O.valuation (∏ i ∈ s, f i) ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi,map_mul]
    exact (mul_le_mul_of_nonneg_right (h i) zero_le).trans (by rw [one_mul]; exact ih)

theorem red_prod {ι : Type} (s : Finset ι) {f : ι → ℂ} (h : ∀ i, O.valuation (f i) ≤ 1) :
    red O (∏ i ∈ s, f i) = ∏ i ∈ s, red O (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi,red_mul (h i) (val_prod _ h),ih,Finset.prod_insert hi]

theorem val_nat (O : ValuationSubring ℂ) (n : ℕ) : O.valuation n ≤ 1 := by
  simp

theorem val_two_iff (O : ValuationSubring ℂ) : O.valuation 2 = 1 ↔ (2 : κ O) ≠ 0 := by
  have eq := (red_eq_zero (val_nat O 2)).not
  norm_num only [Nat.cast_ofNat,not_lt] at eq
  have h := red_nat O 2
  norm_num only [Nat.cast_ofNat] at h
  rw [← h,ne_eq,eq]
  exact ⟨fun e => e.ge,fun h => le_antisymm (by simpa only [Nat.cast_ofNat] using val_nat O 2) h⟩

theorem val_c {c : ℂ} (h₂ : O.valuation 2 = 1) (e : c^2 = 16) :
    O.valuation c = 1 := by
  apply (pow_left_inj₀ zero_le zero_le (by decide : 2 ≠ (0:ℕ))).mp
  rw [← map_pow,e,show (16:ℂ) = 2^4 by norm_num,map_pow,h₂,one_pow,one_pow]

end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.red_prod
