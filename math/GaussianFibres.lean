module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
public import Mathlib.Tactic

@[expose] public section

/-! Astra 6.2. Uniform translated Gaussian sums used for coefficient fibres. -/

noncomputable section
open Filter Asymptotics
open scoped Real FourierTransform
namespace GaussianFibres

def gaussian (s x : ℝ) : ℝ := Real.exp (-Real.pi * (x / s)^2)

private def tailMajorant (r : ℝ) (n : ℤ) : ℝ :=
  if n = 0 then 0 else r ^ n.natAbs

private theorem majorantSum {r : ℝ} (hr : 0 ≤ r) (hlt : r < 1) :
    HasSum (tailMajorant r) (2 * (r / (1-r))) := by
  have hp : HasSum (fun j : ℕ => r^(j+1)) (r / (1-r)) := by
    simpa only [pow_succ, div_eq_mul_inv, mul_comm] using
      (hasSum_geometric_of_lt_one hr hlt).mul_right r
  have pos : HasSum (fun n : ℕ => tailMajorant r n) (r / (1-r)) := by
    have hh := (hasSum_nat_add_iff (f := fun n : ℕ => tailMajorant r n) 1).mp
      (by
        convert hp using 1
        funext n
        have nz : (↑(n + 1 : ℕ) : ℤ) ≠ 0 := by omega
        simp only [tailMajorant, if_neg nz, Int.natAbs_natCast] :
        HasSum (fun n : ℕ => tailMajorant r (↑(n+1 : ℕ))) _)
    simpa [tailMajorant] using hh
  have neg : HasSum (fun n : ℕ => tailMajorant r (-(↑n+1))) (r / (1-r)) := by
    exact hp
  simpa [two_mul] using (HasSum.of_nat_of_neg_add_one (f := tailMajorant r) pos neg)

private theorem fourierNorm (n : ℤ) (x : ℝ) : ‖fourier n (x : UnitAddCircle)‖ = 1 := by
  rw [fourier_apply]
  exact mem_sphere_zero_iff_norm.mp (AddCircle.toCircle (n • (x : UnitAddCircle))).property

private theorem gaussianFourier {s : ℝ} (hs : 0 < s) :
    𝓕 (fun x : ℝ => (gaussian s x : ℂ)) =
      fun t : ℝ => ((s * Real.exp (-Real.pi * s^2 * t^2) : ℝ) : ℂ) := by
  let a : ℝ := (s^2)⁻¹
  have ha : 0 < a := inv_pos.mpr (sq_pos_of_pos hs)
  have hf := fourier_gaussian_pi (b := (a : ℂ)) (by simpa using ha)
  have e1 : (fun x : ℝ => (gaussian s x : ℂ)) =
      fun x : ℝ => Complex.exp (-↑Real.pi * (a : ℂ) * (x : ℂ)^2) := by
    funext x
    rw [gaussian, Complex.ofReal_exp]
    congr 1
    push_cast
    dsimp [a]
    push_cast
    ring
  have es : (1 : ℂ) / (a : ℂ) ^ (1 / 2 : ℂ) = (s : ℂ) := by
    have es' : 1 / Real.sqrt a = s := by
      rw [show a = (s^2)⁻¹ from rfl, Real.sqrt_inv, Real.sqrt_sq hs.le, one_div, inv_inv]
    rw [← es']
    norm_cast
    rw [Real.sqrt_eq_rpow]
    push_cast [Complex.ofReal_cpow ha.le]
    rfl
  rw [e1, hf]
  funext t
  rw [es, Complex.ofReal_mul, Complex.ofReal_exp]
  congr 2
  push_cast
  dsimp [a]
  push_cast
  simp only [div_inv_eq_mul]

private theorem gaussianDecay {s : ℝ} (hs : 0 < s) :
    (fun x : ℝ => (gaussian s x : ℂ)) =O[cocompact ℝ] fun x : ℝ => |x| ^ (-(2:ℝ)) := by
  let a : ℝ := Real.pi / s^2
  have ha : 0 < a := div_pos Real.pi_pos (sq_pos_of_pos hs)
  convert (isLittleO_exp_neg_mul_sq_cocompact (a := (a : ℂ)) (by simpa using ha) (-2)).isBigO using 2 with x
  rw [gaussian, Complex.ofReal_exp]
  congr 1
  dsimp [a]
  push_cast
  ring

private def fourierTerm (s x : ℝ) (n : ℤ) : ℂ :=
  (Real.exp (-Real.pi*s^2*(n:ℝ)^2) : ℂ) * fourier n (x : UnitAddCircle)

private theorem dualTail {s : ℝ} (hs : 0 < s) (x : ℝ) :
    ‖(∑' n : ℤ, fourierTerm s x n) - 1‖ ≤
      2 * (Real.exp (-Real.pi*s^2) / (1-Real.exp (-Real.pi*s^2))) := by
  let r := Real.exp (-Real.pi*s^2)
  let spike : ℤ → ℂ := fun n => if n = 0 then 1 else 0
  have hr : 0 < r := Real.exp_pos _
  have hlt : r < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) (sq_pos_of_pos hs))
  have hsp : HasSum spike 1 := hasSum_ite_eq 0 1
  have bound (n : ℤ) : ‖fourierTerm s x n - spike n‖ ≤ tailMajorant r n := by
    by_cases hn : n = 0
    · subst n
      rw [fourierTerm, fourier_zero]
      simp [spike, tailMajorant]
    rw [show spike n=0 by simp [spike,hn], sub_zero, fourierTerm, norm_mul, fourierNorm, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), tailMajorant, if_neg hn,
      ← Real.exp_nat_mul, Real.exp_le_exp]
    have hnat : (n.natAbs : ℝ) ≤ (n.natAbs : ℝ)^2 := by
      exact_mod_cast Nat.le_self_pow (by omega : 2 ≠ 0) n.natAbs
    have heq : (n.natAbs : ℝ)^2 = (n:ℝ)^2 := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, sq_abs]
    rw [heq] at hnat
    nlinarith [mul_le_mul_of_nonneg_left hnat (mul_nonneg Real.pi_pos.le (sq_nonneg s))]
  have hmaj := majorantSum hr.le hlt
  have ht := hmaj.summable.of_norm_bounded bound
  have hsum : HasSum (fourierTerm s x) ((∑' n : ℤ, (fourierTerm s x n-spike n)) + 1) := by
    simpa only [sub_add_cancel] using ht.hasSum.add hsp
  rw [hsum.tsum_eq, add_sub_cancel_right]
  calc
    _ ≤ ∑' n : ℤ, ‖fourierTerm s x n-spike n‖ := norm_tsum_le_tsum_norm (summable_norm_iff.mpr ht)
    _ ≤ ∑' n : ℤ, tailMajorant r n := (summable_norm_iff.mpr ht).tsum_le_tsum bound hmaj.summable
    _ = _ := hmaj.tsum_eq

/-- Uniform relative error, valid at every real translate and every positive width. -/
theorem shiftedGaussian {s : ℝ} (hs : 0 < s) (x : ℝ) :
    |(∑' n : ℤ, gaussian s (x+n)) / s - 1| ≤
      2 * (Real.exp (-Real.pi*s^2) / (1-Real.exp (-Real.pi*s^2))) := by
  have hF := gaussianFourier hs
  have hd : (𝓕 (fun t : ℝ => (gaussian s t : ℂ))) =O[cocompact ℝ] fun t : ℝ => |t| ^ (-(2:ℝ)) := by
    rw [hF]
    convert (gaussianDecay (s := s⁻¹) (inv_pos.mpr hs)).const_mul_left (s : ℂ) using 2 with t
    rw [Complex.ofReal_mul, gaussian, Complex.ofReal_exp, Complex.ofReal_exp]
    congr 2
    push_cast
    simp only [div_inv_eq_mul]
    ring
  have hc : Continuous (fun t : ℝ => (gaussian s t : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul ((continuous_id.div_const s).pow 2)))
  have hp := Real.tsum_eq_tsum_fourier_of_rpow_decay hc one_lt_two (gaussianDecay hs) hd x
  have key : ((∑' n : ℤ, gaussian s (x+n) : ℝ) : ℂ) =
      (s:ℂ) * ∑' n : ℤ, fourierTerm s x n := by
    rw [Complex.ofReal_tsum, hp, hF, ← tsum_mul_left]
    apply tsum_congr
    intro n
    simp [fourierTerm, mul_assoc]
  have key' : (((∑' n : ℤ, gaussian s (x+n))/s-1 : ℝ) : ℂ) =
      (∑' n : ℤ, fourierTerm s x n) - 1 := by
    rw [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one, key, mul_div_cancel_left₀ _ (by exact_mod_cast hs.ne' : (s:ℂ) ≠ 0)]
  have h := dualTail hs x
  rwa [← key', Complex.norm_real, Real.norm_eq_abs] at h


def thetaError (s : ℝ) : ℝ := 2 * (Real.exp (-Real.pi*s^2) / (1-Real.exp (-Real.pi*s^2)))

theorem thetaErrorNonneg {s : ℝ} (hs : 0 < s) : 0 ≤ thetaError s := by
  have hr : Real.exp (-Real.pi*s^2) < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) (sq_pos_of_pos hs))
  exact mul_nonneg (by norm_num) (div_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hr.le))

theorem thetaErrorAntitone {a s : ℝ} (ha : 0 < a) (h : a ≤ s) : thetaError s ≤ thetaError a := by
  have hsa := sq_le_sq' (by linarith : -s ≤ a) h
  have h' : Real.exp (-Real.pi*s^2) ≤ Real.exp (-Real.pi*a^2) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hsa Real.pi_pos.le]
  have h1 : Real.exp (-Real.pi*a^2) < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) (sq_pos_of_pos ha))
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith

theorem scalarBounds {s : ℝ} (hs : 0 < s) (x : ℝ) :
    s * (1-thetaError s) ≤ ∑' n : ℤ, gaussian s (x+n) ∧
    (∑' n : ℤ, gaussian s (x+n)) ≤ s * (1+thetaError s) := by
  obtain ⟨l,u⟩ := abs_le.mp (show |(∑' n : ℤ, gaussian s (x+n))/s-1| ≤ thetaError s from shiftedGaussian hs x)
  constructor
  · have t : 1-thetaError s ≤ (∑' n : ℤ, gaussian s (x+n))/s := by linarith
    simpa only [mul_comm] using (le_div_iff₀ hs).mp t
  · have t : (∑' n : ℤ, gaussian s (x+n))/s ≤ 1+thetaError s := by linarith
    simpa only [mul_comm] using (div_le_iff₀ hs).mp t

/-- Actual mass on the integers in a progression with spacing h and arbitrary phase a. -/
theorem progression {s h : ℝ} (hs : 0 < s) (hh : 0 < h) (a center : ℝ) :
    |(∑' n : ℤ, gaussian s (a+h*n-center)) / (s/h)-1| ≤ thetaError (s/h) := by
  have e (n : ℤ) : gaussian s (a+h*n-center) = gaussian (s/h) ((a-center)/h+n) := by
    unfold gaussian
    congr 2
    field_simp [hh.ne', hs.ne']
    ring
  simp_rw [e]
  exact shiftedGaussian (div_pos hs hh) _

/-- The lower bound forces convergence in every width range used for kernel smoothing. -/
theorem summableShift {s : ℝ} (hs : 0 < s) (he : thetaError s < 1) (x : ℝ) :
    Summable (fun n : ℤ => gaussian s (x+n)) := by
  by_contra hn
  have l := (scalarBounds hs x).1
  rw [tsum_eq_zero_of_not_summable hn] at l
  exact (not_lt_of_ge l) (mul_pos hs (sub_pos.mpr he))

#print axioms progression
#print axioms shiftedGaussian
end GaussianFibres
