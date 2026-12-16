module

public import BitGenusRealSample
public import BitGenusIdealZetaDerivative
public import BitGenusHadamardComparison
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Algebra.InfiniteSum.Module

@[expose] public section

/-! Astra 6.2. Positivity of the physical real quadratic completion and monotonicity
from the paired Hadamard logarithmic derivative in LPP II, Lemma 4.1(b). -/
noncomputable section
namespace BitGenusTraceMonotone

open NumberField LPPActualPicard LPPCMMajorOrder LPPTraceField BitGenusRealZetaBound
open scoped BigOperators Polynomial ComplexConjugate

def paired (s : ℝ) (ρ : ℂ) : ℂ :=
  ((1/2:ℝ):ℂ)*(((s:ℂ)-ρ)⁻¹+((s:ℂ)-conj ρ)⁻¹)

theorem paired_re (s : ℝ) (ρ : ℂ) :
    (paired s ρ).re=BitGenusHadamardComparison.kernel s ρ := by
  rw [paired,BitGenusHadamardComparison.kernel,Complex.re_ofReal_mul,Complex.add_re,Complex.inv_re,Complex.inv_re]
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.conj_re,Complex.conj_im,zero_sub,neg_neg,neg_mul_neg,pow_two]
  ring

theorem paired_tsum_nonneg {ι : Type*} (ρ : ι → ℂ) {s : ℝ} (hs : 1<s)
    (strip : ∀ i, (ρ i).re<1) (summable : Summable (fun i => paired s (ρ i))) :
    0≤(∑' i,paired s (ρ i)).re := by
  have hm := Complex.reCLM.map_tsum summable
  change (∑' i,paired s (ρ i)).re=(∑' i,(paired s (ρ i)).re) at hm
  rw [hm]
  apply tsum_nonneg
  intro i
  rw [paired_re]
  unfold BitGenusHadamardComparison.kernel
  exact div_nonneg (sub_nonneg.mpr ((strip i).trans hs).le)
    (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem monotone_of_paired {ι : Type*} (ρ : ι→ℂ) (f : ℝ→ℝ)
    (strip : ∀ i, 0<(ρ i).re ∧ (ρ i).re<1)
    (positive : ∀ s, 1<s → 0<f s)
    (diff : ∀ s, 1<s → DifferentiableAt ℝ f s)
    (sumAt : ∀ s, 1<s → Summable (fun i => paired s (ρ i)))
    (identity : ∀ s, 1<s → deriv f s/f s=(∑' i,paired s (ρ i)).re) :
    MonotoneOn f (Set.Ioi 1) := by
  have differentiable : DifferentiableOn ℝ f (Set.Ioi 1) :=
    fun s hs => (diff s hs).differentiableWithinAt
  apply monotoneOn_of_deriv_nonneg (convex_Ioi _) differentiable.continuousOn
  · simpa only [interior_Ioi] using differentiable
  · intro s hs
    rw [interior_Ioi] at hs
    have hn : 0≤deriv f s/f s := by
      rw [identity s hs]
      exact paired_tsum_nonneg ρ hs (fun i => (strip i).2) (sumAt s hs)
    simpa only [zero_mul] using (le_div_iff₀ (positive s hs)).mp hn

section Actual
variable {p : ℕ} {a b : ℤ} [Fact (Irreducible (TracePolynomial a b))]
variable (R : Regular p a b)

theorem positive {s : ℝ} (hs : 1<s) : 0<traceComplete R s := by
  have d : (1:ℝ)<realDisc a b R.regular := by
    exact_mod_cast (LPPActualIndexData.actual R).deltaReal_gt_one
  have z : 1≤BitGenusIdealZeta.value (TraceOrder a b) s :=
    BitGenusAnalyticTestValue.one_le_ideal_series _ _ (BitGenusIdealZeta.summable _ hs)
  unfold traceComplete complete
  exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (zero_lt_one.trans hs) (sub_pos.mpr hs))
    (Real.rpow_pos_of_pos (zero_lt_one.trans d) _)) (Real.rpow_pos_of_pos Real.pi_pos _))
    (pow_pos (div_pos (Real.Gamma_pos_of_pos (by linarith only [hs])) (by norm_num)) _))
    (zero_lt_one.trans_le z)

theorem differentiable {s : ℝ} (hs : 1<s) : DifferentiableAt ℝ (traceComplete R) s := by
  let D : ℝ := realDisc a b R.regular
  let k := Real.log D/2-Real.log Real.pi
  have d : 0<D := by
    have e : (1:ℝ)<D := by
      change (1:ℝ)<realDisc a b R.regular
      exact_mod_cast (LPPActualIndexData.actual R).deltaReal_gt_one
    exact zero_lt_one.trans e
  have p : 0<s/2 := by linarith only [hs]
  have gp : DifferentiableAt ℝ Real.Gamma (s/2) :=
    Real.differentiableAt_Gamma fun m => ((neg_nonpos.mpr (Nat.cast_nonneg m)).trans_lt p).ne'
  have hId : HasDerivAt (fun x : ℝ => x) 1 s := hasDerivAt_id s
  have g := gp.comp s (hId.div_const (2:ℝ)).differentiableAt
  have expo := (hId.const_mul k).exp.differentiableAt
  have z := (BitGenusIdealZeta.hasDerivAt_value (TraceOrder a b) hs).differentiableAt
  have eq (x : ℝ) : traceComplete R x =
      x*(x-1)*Real.exp (k*x)*(Real.Gamma (x/2)/2)^2*BitGenusIdealZeta.value (TraceOrder a b) x := by
    change complete D x (BitGenusIdealZeta.value (TraceOrder a b) x)=_
    unfold complete
    rw [mul_assoc (x*(x-1)),Real.rpow_def_of_pos d,Real.rpow_def_of_pos Real.pi_pos,←Real.exp_add]
    rw [show Real.log D*(x/2)+Real.log Real.pi*(-x)=k*x by dsimp [k]; ring]
  have hf : traceComplete R = fun x : ℝ =>
      x*(x-1)*Real.exp (k*x)*(Real.Gamma (x/2)/2)^2*BitGenusIdealZeta.value (TraceOrder a b) x :=
    funext eq
  rw [hf]
  exact (((hId.mul (hId.sub_const (1:ℝ))).differentiableAt.mul expo).mul
    ((g.div_const (2:ℝ)).pow 2)).mul z

theorem actual {ι : Type*} (ρ : ι→ℂ)
    (strip : ∀ i, 0<(ρ i).re ∧ (ρ i).re<1)
    (sumAt : ∀ s, 1<s → Summable (fun i => paired s (ρ i)))
    (identity : ∀ s, 1<s → deriv (traceComplete R) s/traceComplete R s=
      (∑' i,paired s (ρ i)).re) :
    MonotoneOn (traceComplete R) (Set.Ioc 1 (comparisonPoint (realDisc a b R.regular))) := by
  have hm := monotone_of_paired ρ (traceComplete R) strip (fun _ hs => positive R hs)
    (fun _ hs => differentiable R hs) sumAt identity
  exact hm.mono (fun _ hs => hs.1)

theorem inverse_sample {ι : Type*} (ρ : ι→ℂ)
    (strip : ∀ i, 0<(ρ i).re ∧ (ρ i).re<1)
    (sumAt : ∀ s, 1<s → Summable (fun i => paired s (ρ i)))
    (identity : ∀ s, 1<s → deriv (traceComplete R) s/traceComplete R s=
      (∑' i,paired s (ρ i)).re) :
    8/(Real.exp 1*Real.log (realDisc a b R.regular)*Real.sqrt (realDisc a b R.regular))≤
      (traceComplete R (BitGenusAnalyticTestValue.sample (fullDisc R)))⁻¹ :=
  BitGenusRealSample.actual R (actual R ρ strip sumAt identity)

end Actual
end BitGenusTraceMonotone

set_option linter.hashCommand false in
#print axioms BitGenusTraceMonotone.inverse_sample
set_option linter.hashCommand false in
#print axioms BitGenusTraceMonotone.positive
