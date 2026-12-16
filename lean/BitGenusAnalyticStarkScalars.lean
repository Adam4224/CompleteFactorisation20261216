module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.NumberTheory.Harmonic.GammaDeriv
public import Mathlib.Tactic

@[expose] public section

/-! Astra 6.2. The nonexceptional zero kernel and the exceptional-zero
factor in LPP II, Proposition 4.2, for the quartic case. -/

noncomputable section
namespace BitGenusAnalyticStarkScalars

private theorem kernel_shift {a h t : ℝ} (ha : 0 < a) (hh : 0 ≤ h)
    (outer : h ≤ a ∨ h ≤ |t|) :
    a/(a^2+t^2) ≤ 2*(a+h)/((a+h)^2+t^2) := by
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rcases outer with side | side
  · have hs := sub_nonneg.mpr (pow_le_pow_left₀ hh side 2)
    have nonneg : 0 ≤ a*(a^2-h^2)+(a+2*h)*t^2 :=
      add_nonneg (mul_nonneg ha.le hs) (mul_nonneg (by linarith only [ha,hh]) (sq_nonneg _))
    linarith only [nonneg]
  · have hs : 0 ≤ t^2-h^2 := by
      have hsq := pow_le_pow_left₀ hh side 2
      rw [sq_abs] at hsq
      exact sub_nonneg.mpr hsq
    have nonneg : 0 ≤ a*a^2+a*(t^2-h^2)+2*h*t^2 :=
      add_nonneg (add_nonneg (by positivity) (mul_nonneg ha.le hs)) (by positivity)
    linarith only [nonneg]

/-- The real part of the paired zero kernel stays within a factor two
of its value at the right endpoint, outside the exceptional rectangle. -/
theorem nonexceptional {x t s d : ℝ} (hx : x < 1) (left : 1 ≤ s)
    (right : s ≤ 1+d) (outer : x ≤ 1-d ∨ d ≤ |t|) :
    (s-x)/((s-x)^2+t^2) ≤
      2*(1+d-x)/((1+d-x)^2+t^2) := by
  have h := kernel_shift (a:=s-x) (h:=1+d-s) (t:=t)
    (by linarith only [hx,left]) (sub_nonneg.mpr right)
    (outer.imp (fun h => by linarith only [h,left]) (fun h => by linarith only [h,left]))
  rwa [show s - x + (1 + d - s) = 1+d-x by ring] at h

private def exceptionalShape (u : ℝ) := u*Real.exp (2*(1-u))

private theorem exceptional_deriv (u : ℝ) :
    HasDerivAt exceptionalShape (Real.exp (2*(1-u))*(1-2*u)) u := by
  have hd := (hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_id u)
  have he : HasDerivAt (fun x : ℝ => Real.exp (2*(1-x)))
      (Real.exp (2*(1-u)) * (2*(0-1))) u := (hd.const_mul (2:ℝ)).exp
  have h := (hasDerivAt_id u).mul he
  change HasDerivAt exceptionalShape
    (1 * Real.exp (2*(1-u)) + u * (Real.exp (2*(1-u)) * (2*(0-1)))) u at h
  convert h using 1 <;> ring

private theorem exceptional_mono : MonotoneOn exceptionalShape (Set.Icc 0 (1/2)) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (f':=fun u => Real.exp (2*(1-u))*(1-2*u))
    (convex_Icc _ _)
  · exact fun u _ => (exceptional_deriv u).continuousAt.continuousWithinAt
  · exact fun u _ => (exceptional_deriv u).hasDerivWithinAt
  · intro u hu
    have upper := (Set.mem_Icc.mp (interior_subset hu)).2
    exact mul_nonneg (Real.exp_pos _).le (by linarith only [upper])

/-- Stark's separation at distance d/4 from one gives the factor
used by LPP for one exceptional zero, with m=4. -/
theorem exceptional {b d : ℝ} (pd : 0 < d) (low : 1-d ≤ b) (hi : b ≤ 1-d/4) :
    Real.exp (8/5:ℝ) / 5 ≤
      (1-b)/(1+d-b) * Real.exp (2*d/(1+d-b)) := by
  let u := (1-b)/(1+d-b)
  have pos : 0 < 1+d-b := by linarith only [pd,hi]
  have uLow : (1/5:ℝ) ≤ u := by
    apply (le_div_iff₀ pos).mpr
    linarith only [hi]
  have uHi : u ≤ (1/2:ℝ) := by
    apply (div_le_iff₀ pos).mpr
    linarith only [low]
  have h := exceptional_mono (show (1/5:ℝ) ∈ Set.Icc 0 (1/2) by
    exact ⟨by norm_num,by norm_num⟩) ⟨by linarith only [uLow],uHi⟩ uLow
  unfold exceptionalShape at h
  rw [show (2:ℝ)*(1-1/5) = 8/5 by norm_num] at h
  have slope : (2:ℝ)*(1-u) = 2*d/(1+d-b) := by
    dsimp [u]
    field_simp [pos.ne'] <;> ring
  rw [slope] at h
  simpa only [u, one_div_mul_eq_div] using h

theorem empty_exceptional : Real.exp (8/5:ℝ)/5 ≤ 1 := by
  have tail := Real.exp_bound' (x:=3/5) (by norm_num) (by norm_num) (n:=8) (by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at tail
  have eTail : Real.exp (3/5:ℝ) ≤ 183/100 := by linarith only [tail]
  have exp := mul_le_mul Real.exp_one_lt_d9.le eTail (Real.exp_pos _).le
    (by norm_num : (0:ℝ) ≤ 2.7182818286)
  rw [show (8/5:ℝ)=1+3/5 by norm_num, Real.exp_add]
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 5)).mpr
  exact exp.trans (by norm_num)

private theorem gamma_diff {s : ℝ} (hs : 0 < s) : DifferentiableAt ℝ Real.Gamma s :=
  Real.differentiableAt_Gamma fun m =>
    ((neg_nonpos.mpr (Nat.cast_nonneg m)).trans_lt hs).ne'

theorem gamma_lower {s : ℝ} (hs : 1 ≤ s) :
    Real.exp (-(Real.log 2)*(s-1)) ≤ Real.Gamma s := by
  rcases eq_or_lt_of_le hs with rfl | strict
  · simp [Real.Gamma_one]
  have p : 0 < s := by linarith only [strict]
  have atOne : HasDerivAt (Real.log ∘ Real.Gamma) (-Real.eulerMascheroniConstant) 1 := by
    simpa [Real.Gamma_one, Function.comp_def] using
      Real.hasDerivAt_Gamma_one.log (by simp [Real.Gamma_one])
  have h := Real.convexOn_log_Gamma.deriv_le_slope (by norm_num : (1:ℝ) ∈ Set.Ioi 0)
    (Set.mem_Ioi.mpr p) strict atOne.differentiableAt
  rw [atOne.deriv, slope_def_field] at h
  change -Real.eulerMascheroniConstant ≤ (Real.log (Real.Gamma s)-Real.log (Real.Gamma 1))/(s-1) at h
  rw [Real.Gamma_one, Real.log_one, sub_zero] at h
  have lower := (le_div_iff₀ (sub_pos.mpr strict)).mp h
  have cmp : Real.eulerMascheroniConstant ≤ Real.log 2 :=
    Real.eulerMascheroniConstant_lt_two_thirds.le.trans
      ((by norm_num : (2/3:ℝ) ≤ 0.6931471803).trans Real.log_two_gt_d9.le)
  have hcmp := mul_le_mul_of_nonneg_right (neg_le_neg cmp) (sub_nonneg.mpr hs)
  apply (Real.exp_le_exp.mpr (hcmp.trans lower)).trans_eq
  exact Real.exp_log (Real.Gamma_pos_of_pos p)

theorem gamma_deriv_nonpos {s : ℝ} (hs : 1 ≤ s) (upper : s ≤ 7/6) :
    deriv Real.Gamma s / Real.Gamma s ≤ 0 := by
  have p : 0 < s := by linarith only [hs]
  have tangent : (8/9:ℝ) ≤ Real.Gamma s := by
    rcases eq_or_lt_of_le hs with rfl | strict
    · norm_num [Real.Gamma_one]
    have h := Real.convexOn_Gamma.deriv_le_slope (by norm_num : (1:ℝ) ∈ Set.Ioi 0)
      (Set.mem_Ioi.mpr p) strict (gamma_diff (by norm_num))
    rw [Real.hasDerivAt_Gamma_one.deriv, slope_def_field, Real.Gamma_one] at h
    have low := (le_div_iff₀ (sub_pos.mpr strict)).mp h
    have cmp := mul_le_mul_of_nonneg_right Real.eulerMascheroniConstant_lt_two_thirds.le
      (sub_nonneg.mpr hs)
    linarith only [low,cmp,upper]
  have ref : Real.Gamma (3/2:ℝ) < 8/9 := by
    rw [show (3/2:ℝ) = 1/2+1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    have sq := Real.sq_sqrt Real.pi_pos.le
    have small := Real.pi_lt_d4
    by_contra! large
    have ge : (16/9:ℝ) ≤ Real.sqrt Real.pi := by linarith only [large]
    have compare := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 16/9) ge 2
    rw [sq] at compare
    norm_num at compare
    exact (not_lt_of_ge compare) (small.trans (by norm_num))
  have lt : s < (3/2:ℝ) := by linarith only [upper]
  have bound := Real.convexOn_Gamma.deriv_le_slope (Set.mem_Ioi.mpr p)
    (by norm_num : (3/2:ℝ) ∈ Set.Ioi 0) lt (gamma_diff p)
  rw [slope_def_field] at bound
  have nd : deriv Real.Gamma s ≤ 0 :=
    bound.trans (div_nonpos_of_nonpos_of_nonneg (by linarith only [ref,tangent]) (sub_nonneg.mpr lt.le))
  exact div_nonpos_of_nonpos_of_nonneg nd (Real.Gamma_pos_of_pos p).le

theorem four_factors {x y u v q a b c e r : ℝ} (hx : 0 ≤ x)
    (hy : 0 < y) (hu : 0 < u) (hv : 0 < v) (hq : 0 < q)
    (ha : Real.exp (-1/4:ℝ)*q ≤ a)
    (hb : x/(4*(2*Real.pi)^2*u*Real.exp (15/8:ℝ)*q) ≤ b)
    (hc : 8/(Real.exp 1*v*y) ≤ c)
    (he : Real.exp (8/5:ℝ)/5 ≤ e)
    (product : a*b*c*e ≤ r) :
    (x/y)/(10*Real.pi^2*Real.exp (61/40:ℝ)*(v*u)) ≤ r := by
  have A : 0 ≤ Real.exp (-1/4:ℝ)*q := mul_nonneg (Real.exp_pos _).le hq.le
  have B : 0 ≤ x/(4*(2*Real.pi)^2*u*Real.exp (15/8:ℝ)*q) := div_nonneg hx (by positivity)
  have C : (0:ℝ) ≤ 8/(Real.exp 1*v*y) := by positivity
  have E : 0 ≤ Real.exp (8/5:ℝ)/5 := by positivity
  have first := mul_le_mul ha hb B (A.trans ha)
  have firstPos := (mul_nonneg A B).trans first
  have next := mul_le_mul first hc C firstPos
  have nextPos := (mul_nonneg (mul_nonneg A B) C).trans next
  have whole := mul_le_mul next he E nextPos
  have exp_rat : Real.exp (-1/4:ℝ)*Real.exp (8/5:ℝ)/(Real.exp (15/8:ℝ)*Real.exp 1) =
      1/Real.exp (61/40:ℝ) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_sub, one_div, ← Real.exp_neg]
    congr 1
    norm_num
  calc
    _ = ((x/y)/(10*Real.pi^2*(v*u))) * (1/Real.exp (61/40:ℝ)) := by
      rw [mul_one_div, ← div_mul_eq_div_div (x/y) (10*Real.pi^2*(v*u))]
      congr 1
      ring
    _ = ((x/y)/(10*Real.pi^2*(v*u))) *
        (Real.exp (-1/4:ℝ)*Real.exp (8/5:ℝ)/(Real.exp (15/8:ℝ)*Real.exp 1)) := by
      rw [exp_rat]
    _ = (Real.exp (-1/4:ℝ)*q) *
        (x/(4*(2*Real.pi)^2*u*Real.exp (15/8:ℝ)*q)) *
        (8/(Real.exp 1*v*y)) * (Real.exp (8/5:ℝ)/5) := by
      field_simp [hy.ne', hu.ne', hv.ne', hq.ne', Real.pi_pos.ne',
        (Real.exp_pos (15/8:ℝ)).ne', (Real.exp_pos 1).ne']
      all_goals ring
    _ ≤ r := whole.trans product


end BitGenusAnalyticStarkScalars

set_option linter.hashCommand false in
#print axioms BitGenusAnalyticStarkScalars.nonexceptional
set_option linter.hashCommand false in
#print axioms BitGenusAnalyticStarkScalars.exceptional
set_option linter.hashCommand false in
#print axioms BitGenusAnalyticStarkScalars.gamma_lower
set_option linter.hashCommand false in
#print axioms BitGenusAnalyticStarkScalars.gamma_deriv_nonpos
set_option linter.hashCommand false in
#print axioms BitGenusAnalyticStarkScalars.four_factors
