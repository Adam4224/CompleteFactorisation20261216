module

public import BitGenusQuarticZeroStripEuler
public import BitGenusIdealZeta

@[expose] public section

/-! Astra 6.2. The complex Dedekind series and its actual local factors. -/
noncomputable section
namespace BitGenusQuarticZeroStripIdeal

open BitGenusQuarticZeroStripBoundary BitGenusQuarticZeroStripEuler
open scoped NumberField

variable (K : Type*) [Field K] [NumberField K]
local notation "Ideals" => {I : Ideal (𝓞 K) // I ≠ ⊥}
local notation "Primes" => {P : Ideal (𝓞 K) // Prime P}

def term (z : ℂ) (I : Ideals) : ℂ := ((Ideal.absNorm I.val : ℝ) : ℂ)^(-z)

def value (z : ℂ) : ℂ := ∑' I : Ideals, term K z I

theorem summable_norm {z : ℂ} (hz : 1<z.re) : Summable (fun I : Ideals => ‖term K z I‖) := by
  apply (BitGenusIdealZeta.summable K hz).congr
  intro I
  have n : (0:ℝ)<Ideal.absNorm I.val := Nat.cast_pos.mpr
    (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr I.property))
  rw [term,Complex.norm_cpow_eq_rpow_re_of_pos n,Complex.neg_re]

theorem summable {z : ℂ} (hz : 1<z.re) : Summable (term K z) :=
  (summable_norm K hz).of_norm

theorem ofReal (s : ℝ) : value K (s:ℂ) = (BitGenusIdealZeta.value K s : ℂ) := by
  unfold value BitGenusIdealZeta.value
  rw [Complex.ofReal_tsum]
  apply tsum_congr
  intro I
  rw [term,Complex.ofReal_cpow (Nat.cast_nonneg _),Complex.ofReal_neg]

theorem prime_norm_gt_one (P : Primes) : (1:ℝ)<Ideal.absNorm P.val := by
  let D := ProbePrimeSlots.actualSlots (K := K)
  rw [D.normPrime P.val P.property]
  exact_mod_cast one_lt_pow₀ (D.prime P.val P.property).one_lt
    (Nat.ne_of_gt (D.degreePos P.val P.property))

theorem local_factor {N : ℝ} (hN : 0<N) (s t : ℝ) :
    factor (N^(-s)) (-t*Real.log N) = (1-(N:ℂ)^(-vertical s t))⁻¹ := by
  have nz : (N:ℂ)≠0 := by exact_mod_cast hN.ne'
  unfold factor argument
  rw [Real.rpow_def_of_pos hN,Complex.ofReal_exp,←Complex.exp_add,
    Complex.cpow_def_of_ne_zero nz,←Complex.ofReal_log hN.le]
  congr 3
  simp only [vertical,Complex.ofReal_mul,Complex.ofReal_neg]
  ring

theorem three_four_one (Z : ℂ→ℂ)
    (euler : ∀ z : ℂ, 1<z.re → HasProd
      (fun P : Primes => (1-((Ideal.absNorm P.val : ℝ):ℂ)^(-z))⁻¹) (Z z))
    (s t : ℝ) (hs : 1<s) :
    1≤‖Z (s:ℂ)‖^3 * ‖Z (vertical s t)‖^4 * ‖Z (vertical s (2*t))‖ := by
  apply threeFourOne_of_euler (fun P : Primes => (Ideal.absNorm P.val : ℝ))
    (prime_norm_gt_one K) Z _ s t hs
  intro x y hx
  have e : (vertical x y).re=x := by
    simp [vertical,Complex.add_re,Complex.mul_re]
  convert euler (vertical x y) (e.symm ▸ hx) using 1
  funext P
  exact local_factor (zero_lt_one.trans (prime_norm_gt_one K P)) x y

end BitGenusQuarticZeroStripIdeal

set_option linter.hashCommand false in
#print axioms BitGenusQuarticZeroStripIdeal.three_four_one
