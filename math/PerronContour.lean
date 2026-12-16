module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import PerronKernel

@[expose] public section

/-! Astra 6.2. Moving the two-endpoint Perron integral across a strip.
The horizontal sides are bounded uniformly and both infinite vertical
integrals are the limits of the actual sides of Cauchy's rectangle. -/
noncomputable section
namespace PerronContour
open Complex Set Filter MeasureTheory
open scoped Topology

def line (x y : ℝ) : ℂ := (x:ℂ)+(y:ℂ)*I

theorem horizontal {F : ℂ→ℂ} {a b : ℝ} (ab : a≤b) (sign : ℝ→ℝ) {g : ℝ→ℝ}
    (vanish : Tendsto g atTop (𝓝 0)) (bd : ∀ᶠ T in atTop,∀x∈Icc a b,‖F (line x (sign T))‖≤g T) :
    Tendsto (fun T => ∫ x in a..b,F (line x (sign T))) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) _
    (show Tendsto (fun T => g T*|b-a|) atTop (𝓝 0) by simpa using vanish.mul_const (|b-a|))
  filter_upwards [bd] with T h
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  rw [uIoc_of_le ab] at hx
  exact h x ⟨hx.1.le,hx.2⟩

theorem shift {F : ℂ→ℂ} {a b : ℝ} (ab : a≤b)
    (hol : ∀z:ℂ,z.re∈Icc a b → DifferentiableAt ℂ F z)
    (left : Integrable (fun y => F (line a y))) (right : Integrable (fun y => F (line b y)))
    {g : ℝ→ℝ} (vanish : Tendsto g atTop (𝓝 0))
    (sides : ∀ᶠ T in atTop,∀x∈Icc a b,‖F (line x (-T))‖≤g T ∧ ‖F (line x T)‖≤g T) :
    (∫ y,F (line b y))=∫ y,F (line a y) := by
  let h (y : ℝ) := ∫ x in a..b,F (line x y)
  let v (x T : ℝ) := ∫ y in (-T)..T,F (line x y)
  have rectangle (T : ℝ) : h (-T)-h T+I*v b T-I*v a T=0 := by
    let z : ℂ := ⟨a,-T⟩
    let w : ℂ := ⟨b,T⟩
    have diff : DifferentiableOn ℂ F (uIcc z.re w.re ×ℂ uIcc z.im w.im) := by
      intro p hp;apply (hol p _).differentiableWithinAt
      exact (uIcc_of_le ab) ▸ (Complex.mem_reProdIm.mp hp).1
    exact integral_boundary_rect_eq_zero_of_differentiableOn F z w diff
  have hm : Tendsto (fun T => h (-T)) atTop (𝓝 0) := horizontal ab (fun T => -T) vanish
    (sides.mono (fun T hx x h => (hx x h).1))
  have hp : Tendsto (fun T => h T) atTop (𝓝 0) := horizontal ab id vanish
    (sides.mono (fun T hx x h => (hx x h).2))
  have negLimit : Tendsto (fun T : ℝ => -T) atTop atBot := tendsto_neg_atTop_atBot
  have l := intervalIntegral_tendsto_integral left negLimit tendsto_id
  have r := intervalIntegral_tendsto_integral right negLimit tendsto_id
  have both := (((hm.sub hp).add (r.const_mul I)).sub (l.const_mul I))
  have result : 0-0+I*(∫ y,F (line b y))-I*(∫ y,F (line a y))=0 := by
    apply tendsto_nhds_unique both
    exact tendsto_const_nhds.congr' (Filter.Eventually.of_forall (fun T => (rectangle T).symm))
  simp only [sub_zero,zero_add,sub_eq_zero] at result
  exact mul_left_cancel₀ I_ne_zero result

end PerronContour
#print axioms PerronContour.shift
