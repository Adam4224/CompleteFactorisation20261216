module

public import BitGenusAbsoluteZetaReduction
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

/-! Astra 6.2. A single regularized Hadamard sum already gives the
zero-density summability needed to pass to the conjugate-paired sums. -/
noncomputable section
namespace BitGenusHadamardDensity

theorem lower {z : ℂ} (pos : 0 < z.re) (strip : z.re < 1) :
    1/(1+z.im^2) ≤ ‖((2:ℂ)-z)⁻¹+z⁻¹‖ := by
  have h0 : z ≠ 0 := fun h => by simp [h] at pos
  have h2 : (2:ℂ)-z ≠ 0 := by
    intro e
    have h := congrArg Complex.re (sub_eq_zero.mp e)
    norm_num at h
    linarith
  have regular : ((2:ℂ)-z)⁻¹+z⁻¹ = 2/(((2:ℂ)-z)*z) := by
    field_simp [h2,h0]
    ring
  rw [regular,norm_div,norm_mul]
  have wp : 0 < 1+z.im^2 := by positivity
  let w := Real.sqrt (1+z.im^2)
  have ww : w^2=1+z.im^2 := Real.sq_sqrt wp.le
  have wnonneg : 0 ≤ w := Real.sqrt_nonneg _
  have left : ‖z‖ ≤ w := by
    have sq := Complex.sq_norm_sub_sq_re z
    nlinarith only [sq,ww,wnonneg,mul_nonneg (sub_nonneg.mpr strip.le) (show 0≤1+z.re by linarith)]
  have right : ‖(2:ℂ)-z‖ ≤ 2*w := by
    have sq := Complex.sq_norm_sub_sq_re ((2:ℂ)-z)
    norm_num [Complex.sub_re,Complex.sub_im] at sq
    nlinarith only [sq,ww,wnonneg,sq_nonneg z.im,
      mul_nonneg pos.le (show 0≤4-z.re by linarith)]
  have both := mul_le_mul right left (norm_nonneg _) (by linarith only [wnonneg])
  have dp := mul_pos (norm_pos_iff.mpr h2) (norm_pos_iff.mpr h0)
  apply (div_le_div_iff₀ wp dp).mpr
  norm_num
  nlinarith only [both,ww]

theorem weight {ι : Type*} (ρ : ι → ℂ) (strip : ∀ i, 0 < (ρ i).re ∧ (ρ i).re < 1)
    (atTwo : Summable (fun i => ((2:ℂ)-ρ i)⁻¹+(ρ i)⁻¹)) :
    Summable (fun i => 1/(1+(ρ i).im^2)) :=
  Summable.of_nonneg_of_le (fun i => by positivity)
    (fun i => lower (strip i).1 (strip i).2) atTwo.norm

end BitGenusHadamardDensity
set_option linter.hashCommand false in
#print axioms BitGenusHadamardDensity.weight
