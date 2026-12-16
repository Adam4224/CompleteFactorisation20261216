module

public import TiltedExpansion
public import TiltedDamping

@[expose] public section

/-! Astra 6.2. Central Fourier comparison after recentering by a physical
sieve shift. The imaginary cubic term contributes quadratically. -/
noncomputable section
namespace TiltedCentre
open TiltedExpansion TiltedMoments TiltedEuler RoundedPrimePhases
open scoped Classical BigOperators

def integrand (y : ℕ) (β t z h v : ℝ) :=
  (wave (v*(z-t))*characteristic y β v).re*Real.exp (-(h*v)^2/2)

theorem complexError {R : ℂ} {E θ : ℝ} (bound : ‖R‖≤E) (small : E≤1) :
    |(wave θ*Complex.exp R).re-1|≤2*E+θ^2/2 := by
  have h := Complex.norm_exp_sub_one_le (x:=R) (bound.trans small)
  have dist := Complex.abs_re_le_norm (wave θ*(Complex.exp R-1))
  rw [norm_mul,waveNorm,one_mul] at dist
  have one : (wave θ*(Complex.exp R-1)).re=(wave θ*Complex.exp R).re-Real.cos θ := by
    rw [mul_sub,mul_one,Complex.sub_re,TiltedDamping.realWave]
  rw [one] at dist
  have cc := Real.one_sub_sq_div_two_le_cos (x:=θ)
  have cz := Real.cos_le_one θ
  have wc : |Real.cos θ-1|≤θ^2/2 := by rw [abs_of_nonpos (sub_nonpos.mpr cz)];linarith only [cc]
  have add := abs_add_le ((wave θ*Complex.exp R).re-Real.cos θ) (Real.cos θ-1)
  rw [sub_add_sub_cancel] at add
  exact add.trans (add_le_add (dist.trans (h.trans (mul_le_mul_of_nonneg_left bound (by norm_num)))) wc)

theorem point (y : ℕ) {β : ℝ} (bp : 0<β) (z h v : ℝ) :
    let t := DyadicSaddle.pressure y β
    let S := DyadicSaddle.curvature y β
    let E := cumulant y 3 β*|v|^4/24
    let θ := z*v-cumulant y 2 β*v^3/6
    E≤1 → |integrand y β t z h v-Real.exp (-S*v^2/2)|≤
      Real.exp (-S*v^2/2)*(2*E+θ^2/2+(h*v)^2/2) := by
  intro t S E θ small
  let P := cubic t S (cumulant y 2 β) v
  let R := exponent y β v-P
  have rem : ‖R‖≤E := global y bp v
  have phase : wave (v*(z-t))*characteristic y β v =
      (Real.exp (-S*v^2/2):ℂ)*(wave θ*Complex.exp R) := by
    rw [←logProduct y bp v,wave,wave,Complex.ofReal_exp,←Complex.exp_add,←Complex.exp_add,←Complex.exp_add]
    apply congrArg Complex.exp
    dsimp only [R,P,exponent,cubic,θ]
    push_cast;ring
  let w := Real.exp (-(h*v)^2/2)
  have wp : 0<w := Real.exp_pos _
  have wo : w≤1 := Real.exp_le_one_iff.mpr (by nlinarith only [sq_nonneg (h*v)])
  have diff : |w-1|≤(h*v)^2/2 := by
    rw [abs_of_nonpos (sub_nonpos.mpr wo)]
    have e := Real.one_sub_le_exp_neg ((h*v)^2/2)
    dsimp only [w];rw [neg_div];linarith only [e]
  let b := (wave θ*Complex.exp R).re
  let A := Real.exp (-S*v^2/2)
  have bd : |b-1|≤2*E+θ^2/2 := complexError rem small
  have prod : |b*w-1|≤2*E+θ^2/2+(h*v)^2/2 := by
    rw [show b*w-1=(b-1)*w+(w-1) by ring]
    apply (abs_add_le _ _).trans (add_le_add _ diff)
    rw [abs_mul,abs_of_pos wp];exact (mul_le_of_le_one_right (abs_nonneg _) wo).trans bd
  unfold integrand;rw [phase,Complex.re_ofReal_mul]
  change |A*b*w-A|≤A*_
  rw [show A*b*w-A=A*(b*w-1) by ring,abs_mul,abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left prod (Real.exp_pos _).le

end TiltedCentre
#print axioms TiltedCentre.point
