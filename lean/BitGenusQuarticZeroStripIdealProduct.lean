module

public import BitGenusQuarticZeroStripIdeal
public import BitGenusQuarticZeroStripIdealSupport
public import BitGenusQuarticZeroStripExhaustion

@[expose] public section

/-! Astra 6.2. Euler product for the complex ideal Dirichlet series
on its half-plane of absolute convergence. -/
noncomputable section
namespace BitGenusQuarticZeroStripIdealProduct

open BitGenusQuarticZeroStripIdeal BitGenusQuarticZeroStripIdealSupport
open BitGenusQuarticZeroStripExhaustion
open scoped NumberField BigOperators Classical

variable (K : Type*) [Field K] [NumberField K]
local notation "Ideals" => {I : Ideal (𝓞 K) // I ≠ ⊥}
local notation "Primes" => {P : Ideal (𝓞 K) // Prime P}

private def normPower (z : ℂ) : ℕ →* ℂ where
  toFun n := (n:ℂ)^(-z)
  map_one' := by simp
  map_mul' m n := by
    change ((m*n:ℕ):ℂ)^(-z) = (m:ℂ)^(-z) * (n:ℂ)^(-z)
    rw [Nat.cast_mul]
    exact Complex.natCast_mul_natCast_cpow m n (-z)

private theorem finite_product (z : ℂ) (hz : 1<z.re) (S : Finset Primes) :
    (∑' I : {I : Ideals // support K I ⊆ S}, term K z I.val) =
      ∏ P ∈ S, (1-((Ideal.absNorm P.val : ℝ):ℂ)^(-z))⁻¹ := by
  let E := equivalence K S
  let q (P : {P : Primes // P∈S}) := normPower z (Ideal.absNorm P.val.val)
  have pieces (e : {P : Primes // P∈S}→ℕ) :
      term K z (E e).val = ∏ P, q P ^ e P := by
    simp only [term, Complex.ofReal_natCast]
    change normPower z (Ideal.absNorm (equivalence K S e).val.val) = _
    rw [equivalence_val, map_prod, map_prod]
    simp only [map_pow, q]
  have absSum := BitGenusQuarticZeroStripIdeal.summable K hz
  have tupleSum : Summable (fun e : {P : Primes // P∈S}→ℕ => ∏ P, q P ^ e P) := by
    have h := absSum.comp_injective (Subtype.val_injective.comp E.injective)
    exact h.congr pieces
  have small (P : {P : Primes // P∈S}) : ‖q P‖ < 1 := by
    have gt := prime_norm_gt_one K P.val
    change ‖(Ideal.absNorm P.val.val:ℂ)^(-z)‖<1
    rw [←Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans gt),Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg gt (neg_lt_zero.mpr (zero_lt_one.trans hz))
  calc
    _ = ∑' e : {P : Primes // P∈S}→ℕ, term K z (E e).val :=
      (E.tsum_eq (fun I => term K z I.val)).symm
    _ = ∑' e : {P : Primes // P∈S}→ℕ, ∏ P, q P ^ e P := tsum_congr pieces
    _ = ∏ P, (1-q P)⁻¹ := sum_geometric_box q small tupleSum
    _ = _ := by
      simp only [q, normPower, MonoidHom.coe_mk, OneHom.coe_mk, Complex.ofReal_natCast]
      exact Finset.prod_coe_sort S (fun P : Primes => (1-(Ideal.absNorm P.val:ℂ)^(-z))⁻¹)

theorem hasProd (z : ℂ) (hz : 1<z.re) : HasProd
    (fun P : Primes => (1-((Ideal.absNorm P.val : ℝ):ℂ)^(-z))⁻¹) (value K z) := by
  have limit := tendsto_supported (support K) (term K z) (summable_norm K hz)
  change Filter.Tendsto (fun S : Finset Primes =>
    ∏ P ∈ S, (1-((Ideal.absNorm P.val : ℝ):ℂ)^(-z))⁻¹) Filter.atTop
    (nhds (∑' I : NonzeroIdeals K, term K z I))
  convert limit using 1
  funext S
  exact (finite_product K z hz S).symm

end BitGenusQuarticZeroStripIdealProduct

set_option linter.hashCommand false in
#print axioms BitGenusQuarticZeroStripIdealProduct.hasProd
