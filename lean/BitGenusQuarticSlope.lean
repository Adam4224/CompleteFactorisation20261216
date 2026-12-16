module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import BitGenusAnalyticTestValue
public import BitGenusQuarticDiscriminant
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section

/-! Astra 6.2. The logarithmic slope of the completed quartic ideal series. -/
noncomputable section
namespace BitGenusQuarticSlope

open Filter BitGenusAnalyticTestValue BitGenusAnalyticStarkScalars
open LPPActualPicard LPPCMMajorOrder LPPWeilFieldModel LPPQuarticRealSubfield
open scoped Topology Polynomial

private theorem deriv_nonpos {Z : ℝ → ℝ} {s : ℝ} (hs : 1 < s)
    (anti : AntitoneOn Z (Set.Ioi 1)) (diff : DifferentiableAt ℝ Z s) :
    deriv Z s ≤ 0 := by
  have ht := diff.hasDerivAt.tendsto_slope_zero_right
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with t ht
  have hpos : 0 < t := ht
  have hZ := anti hs (show s+t ∈ Set.Ioi 1 by
    change 1 < s+t
    linarith only [hs,hpos]) (by linarith only [hpos] : s ≤ s+t)
  rw [smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hpos.le) (sub_nonpos.mpr hZ)

private theorem logarithmic_derivative {D s : ℝ} {Z : ℝ → ℝ}
    (hD : 0 < D) (hs : 1 < s) (hz : 0 < Z s) (diff : DifferentiableAt ℝ Z s) :
    deriv (fun x => complete D x (Z x)) s / complete D s (Z s) =
      1/s + 1/(s-1) + (Real.log D/2-2*Real.log (2*Real.pi)) +
      2*(deriv Real.Gamma s / Real.Gamma s) + deriv Z s/Z s := by
  let k := Real.log D/2-2*Real.log (2*Real.pi)
  let E := fun x : ℝ => Real.exp (k*x)
  change _ = 1/s + 1/(s-1) + k + 2*(deriv Real.Gamma s / Real.Gamma s) + deriv Z s/Z s
  have cp : 0 < 2*Real.pi := by positivity
  have powE (x : ℝ) : D^(x/2)*(2*Real.pi)^(-2*x) = E x := by
    rw [Real.rpow_def_of_pos hD, Real.rpow_def_of_pos cp, ← Real.exp_add]
    dsimp only [E, k]
    congr 1
    ring
  have heq (x : ℝ) : complete D x (Z x) = x*(x-1)*E x*Real.Gamma x^2*Z x := by
    unfold complete
    rw [mul_assoc (x*(x-1)), powE x]
  have p : 0 < s := zero_lt_one.trans hs
  have gp : 0 < Real.Gamma s := Real.Gamma_pos_of_pos p
  have gd : DifferentiableAt ℝ Real.Gamma s :=
    Real.differentiableAt_Gamma fun m => ((neg_nonpos.mpr (Nat.cast_nonneg m)).trans_lt p).ne'
  have idD : HasDerivAt (fun x : ℝ => x) 1 s := hasDerivAt_id s
  have hA := idD.mul (idD.sub_const (1 : ℝ))
  have hE : HasDerivAt E (E s*k) s := by
    simpa [E] using (idD.const_mul k).exp
  have hG := gd.hasDerivAt.pow 2
  have h := (((hA.mul hE).mul hG).mul diff.hasDerivAt).deriv
  simp only [Pi.mul_apply, Pi.pow_apply, Nat.reduceSub, pow_one, Nat.cast_ofNat,
    one_mul, mul_one] at h
  have derivative : deriv (fun x => x*(x-1)*E x*Real.Gamma x^2*Z x) s = _ := h
  rw [show (fun x => complete D x (Z x)) = (fun x => x*(x-1)*E x*Real.Gamma x^2*Z x)
    from funext heq, heq, derivative]
  have ep : E s ≠ 0 := (Real.exp_pos _).ne'
  have den : s*(s-1)*E s*Real.Gamma s^2*Z s ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero p.ne' (sub_pos.mpr hs).ne') ep)
      (pow_ne_zero _ gp.ne')) hz.ne'
  apply (div_eq_iff den).mpr 
  field_simp [p.ne', (sub_pos.mpr hs).ne', gp.ne', hz.ne']

def slopeBound (D : ℝ) : ℝ :=
  sample D / cut D + Real.log D/2 - 2*Real.log (2*Real.pi)

theorem slope_le {D : ℝ} {Z : ℝ → ℝ} (hD : 1 < D) (large : 2 < Real.log D)
    (positive : 0 < Z (sample D)) (anti : AntitoneOn Z (Set.Ioi 1))
    (diff : DifferentiableAt ℝ Z (sample D)) :
    deriv (fun s => complete D s (Z s)) (sample D) / complete D (sample D) (Z (sample D)) ≤
      slopeBound D := by
  have dl : 0 < Real.log D := by linarith only [large]
  have tpos : 0 < cut D := one_div_pos.mpr (mul_pos (by norm_num) dl)
  have sgt : 1 < sample D := by unfold sample; linarith only [tpos]
  have small : cut D ≤ 1/8 := by
    unfold cut
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [large]
  have sup : sample D ≤ 7/6 := by unfold sample; linarith only [small]
  have hg := gamma_deriv_nonpos sgt.le sup
  have hz := div_nonpos_of_nonpos_of_nonneg (deriv_nonpos sgt anti diff) positive.le
  rw [logarithmic_derivative (zero_lt_one.trans hD) sgt positive diff]
  have q : sample D - 1 = cut D := by unfold sample; ring
  rw [q]
  have cmp : (1 : ℝ)/sample D ≤ 1 :=
    (div_le_one (zero_lt_one.trans sgt)).mpr sgt.le
  have hs : sample D / cut D = 1 + 1/cut D := by
    rw [sample, add_div, div_self tpos.ne', add_comm]
  unfold slopeBound
  rw [hs]
  linarith only [hg,hz,cmp]

theorem slope_scale_eq {D : ℝ} (large : 2 < Real.log D) :
    Real.exp (-2*(sample D-1)*slopeBound D) = Real.exp (-1/4:ℝ)*slopeScale D := by
  have dl : 0 < Real.log D := by linarith only [large]
  have tpos : 0 < cut D := one_div_pos.mpr (mul_pos (by norm_num) dl)
  have q : sample D - 1 = cut D := by unfold sample; ring
  have rc : cut D * Real.log D = 1/4 := by
    unfold cut
    field_simp [dl.ne']
  rw [q, slopeBound, slopeScale, ← Real.exp_add]
  congr 1
  calc
    _ = -2*sample D-cut D*Real.log D+4*cut D*Real.log (2*Real.pi) := by
      field_simp [tpos.ne']
      ring
    _ = _ := by rw [rc]; ring

theorem actual {p : ℕ} {a b : ℤ} (R : Regular p a b) (Z : ℝ → ℝ)
    (positive : 0 < Z (sample (fullDisc R))) (anti : AntitoneOn Z (Set.Ioi 1))
    (diff : DifferentiableAt ℝ Z (sample (fullDisc R))) :
    Real.exp (-1/4:ℝ)*slopeScale (fullDisc R) ≤
      Real.exp (-2*(sample (fullDisc R)-1) *
        (deriv (fun s => complete (fullDisc R) s (Z s)) (sample (fullDisc R)) /
          complete (fullDisc R) (sample (fullDisc R)) (Z (sample (fullDisc R))))) := by
  let D : ℝ := fullDisc R
  have large : 2 < Real.log D := BitGenusQuarticDiscriminant.log_fullDisc_gt_two R
  have dl : 0 < Real.log D := by linarith only [large]
  have hp : 0 < cut D := one_div_pos.mpr (mul_pos (by norm_num) dl)
  have hs : 0 ≤ sample D-1 := by unfold sample; linarith only [hp]
  have hD : (1:ℝ) < D := (by norm_num : (1:ℝ) < 36).trans_le (BitGenusQuarticDiscriminant.fullDisc_ge R)
  have h := slope_le hD large positive anti diff
  rw [← slope_scale_eq large]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h (by linarith only [hs]))

end BitGenusQuarticSlope

set_option linter.hashCommand false in
#print axioms BitGenusQuarticSlope.actual
