module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

/-! Holomorphic dependence of averages over compact groups. The
Cauchy formula for continuous-map-valued functions follows by evaluation.
We also record the uniqueness lemma for a holomorphic function whose
complex conjugate is holomorphic. -/
noncomputable section
namespace BitGenusCM
open MeasureTheory Complex Metric Filter
open scoped ComplexConjugate Topology Real
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {X : Type} [TopologicalSpace X] [CompactSpace X]

theorem continuousMap_entire (f : ℂ → C(X,ℂ)) (hc : Continuous f)
    (h : ∀ x, Differentiable ℂ (fun z => f z x)) : Differentiable ℂ f := by
  intro c
  have hi : CircleIntegrable f c 1 := ContinuousOn.circleIntegrable zero_le_one hc.continuousOn
  have hd := (hasFPowerSeriesOn_cauchy_integral (R := 1) hi zero_lt_one).analyticAt.differentiableAt
  apply hd.congr_of_eventuallyEq
  filter_upwards [Metric.ball_mem_nhds c zero_lt_one] with w hw
  have int : CircleIntegrable (fun z => (z-w)⁻¹ • f z) c 1 := by
    apply ContinuousOn.circleIntegrable zero_le_one
    refine (continuousOn_id.sub continuousOn_const).inv₀ ?_ |>.smul hc.continuousOn
    intro z hz
    exact sub_ne_zero.mpr (fun e => (Metric.mem_ball.mp hw).ne ((show z = w from e) ▸ Metric.mem_sphere.mp hz))
  ext x
  let ev : C(X,ℂ) →L[ℂ] ℂ := ContinuousMap.evalCLM ℂ x
  have exch : ev (∮ z in C(c,1), (z-w)⁻¹ • f z) =
      ∮ z in C(c,1), (z-w)⁻¹ • f z x := by
    unfold circleIntegral
    rw [← ev.intervalIntegral_comp_comm int.out]
    simp only [map_smul]
    rfl
  change f w x = ev ((2 * π * I : ℂ)⁻¹ • ∮ z in C(c,1), (z-w)⁻¹ • f z)
  rw [map_smul,exch]
  exact ((h x).differentiableOn.diffContOnCl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hw).symm

theorem constant_of_conjugate {f : ℂ → ℂ} (h : Differentiable ℂ f)
    (g : Differentiable ℂ (fun z => conj (f z))) (x y : ℂ) : f x = f y := by
  apply is_const_of_deriv_eq_zero h _ x y
  intro z
  have a := ((h z).hasDerivAt.hasFDerivAt.restrictScalars ℝ)
  have b := ((g z).hasDerivAt.hasFDerivAt.restrictScalars ℝ)
  have e := b.unique (conjCLE.toContinuousLinearMap.hasFDerivAt.comp z a)
  let t := deriv (fun z => conj (f z)) z
  have eq (w : ℂ) : w * t = conj (w * deriv f z) := DFunLike.congr_fun e w
  have one : t = conj (deriv f z) := by simpa only [one_mul] using eq 1
  have im := eq I
  rw [one,map_mul,Complex.conj_I,neg_mul] at im
  have ne := eq_neg_iff_add_eq_zero.mp im
  rw [← two_mul,mul_eq_zero] at ne
  have zero := (mul_eq_zero.mp (ne.resolve_left (by norm_num))).resolve_left I_ne_zero
  exact (map_eq_zero_iff _ (starRingEnd ℂ).injective).mp zero

section
variable [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]

theorem map_integrable (g : C(X,ℂ)) : Integrable g μ :=
  g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def average : C(X,ℂ) →L[ℂ] ℂ :=
  let l : C(X,ℂ) →ₗ[ℂ] ℂ := {
    toFun f := ∫ x, f x ∂μ
    map_add' f g := integral_add (map_integrable μ f) (map_integrable μ g)
    map_smul' r f := integral_smul r f }
  l.mkContinuous (μ.real Set.univ) (by
    intro f
    rw [mul_comm]
    exact norm_integral_le_of_norm_le_const (Eventually.of_forall f.norm_coe_le_norm))

theorem average_apply (g : C(X,ℂ)) : average μ g = ∫ x, g x ∂μ := rfl

theorem average_entire (f : ℂ → C(X,ℂ)) (hc : Continuous f)
    (h : ∀ x, Differentiable ℂ (fun z => f z x)) :
    Differentiable ℂ (fun z => average μ (f z)) :=
  (average μ).differentiable.comp (continuousMap_entire f hc h)

end
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.average_entire
