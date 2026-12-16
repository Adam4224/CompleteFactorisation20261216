module

public import BitGenusTraceMonotone
public import Mathlib.Analysis.Normed.Group.InfiniteSum

@[expose] public section

/-! Astra 6.2. The summable zero-height weight controls paired and regularized terms. -/
noncomputable section
namespace BitGenusHadamardSummability

open Filter BitGenusTraceMonotone BitGenusHadamardComparison
open scoped Topology ComplexConjugate

def weight (ρ : ℂ) : ℝ := 1/(1+ρ.im^2)

private theorem high_eventually {ι : Type*} (ρ : ι → ℂ)
    (summ : Summable (fun i => weight (ρ i))) :
    ∀ᶠ i in cofinite, 1 < (ρ i).im^2 := by
  have ht := (tendsto_order.mp summ.tendsto_cofinite_zero).2 (1/2)
    (by norm_num : (0:ℝ)<1/2)
  filter_upwards [ht] with i hi
  change 1/(1+(ρ i).im^2) < 1/2 at hi
  have hc := (div_lt_iff₀ (by positivity)).mp hi
  linarith only [hc]

private theorem paired_im (s : ℝ) (ρ : ℂ) : (paired s ρ).im = 0 := by
  rw [paired, Complex.im_ofReal_mul, Complex.add_im, Complex.inv_im, Complex.inv_im]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.conj_re, Complex.conj_im, zero_sub, neg_neg, neg_mul_neg]
  ring

private theorem paired_norm {s : ℝ} {ρ : ℂ} (hs : 1 ≤ s) (hr : ρ.re < 1) :
    ‖paired s ρ‖ = kernel s ρ := by
  have e : paired s ρ = (↑(kernel s ρ) : ℂ) :=
    Complex.ext (by rw [paired_re, Complex.ofReal_re])
      (by rw [paired_im, Complex.ofReal_im])
  rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
  unfold kernel
  exact div_nonneg (sub_nonneg.mpr (hr.le.trans hs)) (add_nonneg (sq_nonneg _) (sq_nonneg _))

private theorem tail_bound {A y : ℝ} (ha : 0 ≤ A) (hy : 1 < y^2) :
    A/(y^2) ≤ (2*A)*(1/(1+y^2)) := by
  have q : (2*A)*(1/(1+y^2)) = A/((1+y^2)/2) := by
    field_simp [show (1+y^2) ≠ 0 by positivity]
  rw [q]
  exact div_le_div_of_nonneg_left ha (by positivity) (by linarith only [hy])

theorem paired_summable {ι : Type*} (ρ : ι → ℂ)
    (strip : ∀ i, 0 < (ρ i).re ∧ (ρ i).re < 1)
    (summ : Summable (fun i => 1/(1+(ρ i).im^2))) :
    ∀ s : ℝ, 1 ≤ s → Summable (fun i => paired s (ρ i)) := by
  intro s hs
  apply (summ.mul_left (2*s)).of_norm_bounded_eventually _
  filter_upwards [high_eventually ρ summ] with i hi
  have hn : 0 ≤ s := zero_le_one.trans hs
  rw [paired_norm hs (strip i).2]
  calc
    kernel s (ρ i) ≤ s/((s-(ρ i).re)^2+(ρ i).im^2) :=
      div_le_div_of_nonneg_right (sub_le_self _ (strip i).1.le) (by positivity)
    _ ≤ s/((ρ i).im^2) :=
      div_le_div_of_nonneg_left hn (by linarith only [hi])
        (le_add_of_nonneg_left (sq_nonneg _))
    _ ≤ _ := tail_bound hn hi

/-- Absolute summability of the regularized simple poles. The finitely many
low-height terms can have arbitrary finite values. -/
theorem regularized_norm_summable {ι : Type*} (ρ : ι → ℂ)
    (summ : Summable (fun i => 1/(1+(ρ i).im^2))) (s : ℝ) :
    Summable (fun i => ‖((s:ℂ)-ρ i)⁻¹+(ρ i)⁻¹‖) := by
  apply (summ.mul_left (2*|s|)).of_norm_bounded_eventually _
  filter_upwards [high_eventually ρ summ] with i hi
  let z := ρ i
  have hY : 0 < z.im^2 := zero_lt_one.trans hi
  have z0 : z ≠ 0 := by
    intro e
    simp [e] at hY
  have h0 : (s:ℂ)-z ≠ 0 := by
    intro e
    have he := congrArg Complex.im e
    simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, Complex.zero_im, neg_eq_zero] at he
    simp [he] at hY
  have form : ((s:ℂ)-z)⁻¹+z⁻¹ = (s:ℂ)/(z*((s:ℂ)-z)) := by
    rw [inv_eq_one_div, inv_eq_one_div, div_add_div _ _ h0 z0, mul_comm z]
    congr 1
    ring
  have one : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
  have two : |z.im| ≤ ‖(s:ℂ)-z‖ := by
    simpa only [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg] using
      (Complex.abs_im_le_norm ((s:ℂ)-z) : |((s:ℂ)-z).im| ≤ ‖(s:ℂ)-z‖)
  have prod : z.im^2 ≤ ‖z‖*‖(s:ℂ)-z‖ := by
    simpa only [← pow_two, sq_abs] using
      mul_le_mul one two (abs_nonneg _) (norm_nonneg z)
  change ‖‖((s:ℂ)-z)⁻¹+z⁻¹‖‖ ≤ (2*|s|)*(1/(1+z.im^2))
  rw [norm_norm, form, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact (div_le_div_of_nonneg_left (abs_nonneg _) hY prod).trans (tail_bound (abs_nonneg _) hi)

theorem regularized_summable {ι : Type*} (ρ : ι → ℂ)
    (summ : Summable (fun i => 1/(1+(ρ i).im^2))) (s : ℝ) :
    Summable (fun i => ((s:ℂ)-ρ i)⁻¹+(ρ i)⁻¹) :=
  (regularized_norm_summable ρ summ s).of_norm

end BitGenusHadamardSummability

set_option linter.hashCommand false in
#print axioms BitGenusHadamardSummability.paired_summable
set_option linter.hashCommand false in
#print axioms BitGenusHadamardSummability.regularized_norm_summable
