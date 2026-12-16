module

public import BoundedGaussian

@[expose] public section

/-! Astra 6.2. On a specified full coefficient residue the probability
of a second coprime linear residue is controlled even when its prime
modulus exceeds the Gaussian width. -/
noncomputable section
namespace RootConditionedSetupResidue
open Real BoundedGaussian GaussianFibres RootLikelihood
open scoped Classical

private theorem theta (x : ℝ) (one : 1≤x) : thetaError x≤2/3 := by
  have r : exp (-Real.pi)≤1/4 := by
    rw [Real.exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [Real.pi_gt_three,Real.add_one_le_exp Real.pi])
  apply (thetaErrorAntitone (by norm_num : (0:ℝ)<1) one).trans
  unfold thetaError
  simp only [one_pow,mul_one]
  rw [←mul_div_assoc]
  apply (div_le_iff₀ (by linarith only [r])).mpr
  linarith only [r]

private theorem wide {m : ℕ} (hm : 0<m) {σ : ℝ} (hs : (m:ℝ)≤σ) (a : ZMod m) :
    (σ/(m:ℝ))/3≤part σ a ∧ part σ a≤2*(σ/(m:ℝ)) := by
  have mp : 0<(m:ℝ) := by exact_mod_cast hm
  have sp := mp.trans_le hs
  have pos := div_pos sp mp
  have th := theta (σ/m) ((one_le_div mp).mpr hs)
  have est := abs_le.mp (residueNormalizer hm a sp)
  constructor
  · have lo : 1/3≤part σ a/(σ/m) := by linarith only [est.1,th]
    have raw := (le_div_iff₀ pos).mp lo
    linarith only [raw]
  · exact (div_le_iff₀ pos).mp (by linarith only [est.2,th])

private theorem monotone {m : ℕ} (a : ZMod m) {s t : ℝ} (lo : 1≤s) (st : s≤t) :
    part s a≤part t a := by
  have sp : 0<s := by linarith only [lo]
  apply ((summableGaussian lo).subtype _).tsum_le_tsum _ ((summableGaussian (lo.trans st)).subtype _)
  intro z
  unfold gaussian
  apply exp_le_exp.mpr
  rw [div_pow,div_pow]
  exact mul_le_mul_of_nonpos_left (div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos sp)
    (pow_le_pow_left₀ sp.le st 2)) (neg_nonpos.mpr Real.pi_pos.le)

theorem coarse {m : ℕ} (hm : 0<m) {σ : ℝ} (hs : 1≤σ) (a : ZMod m) :
    part σ a≤2*(1+σ/m) := by
  have mp : 0<(m:ℝ) := by exact_mod_cast hm
  by_cases covers : (m:ℝ)≤σ
  · linarith only [(wide hm covers a).2]
  · have smaller : σ≤(m:ℝ) := (lt_of_not_ge covers).le
    have hi := (monotone a hs smaller).trans (wide hm (le_refl (m:ℝ)) a).2
    rw [div_self mp.ne'] at hi
    linarith only [hi,div_nonneg ((by norm_num : (0:ℝ)≤1).trans hs) mp.le]

theorem conditional {m p : ℕ} (m0 : 0<m) (p0 : 0<p) {σ : ℝ} (ms : (m:ℝ)≤σ)
    (a : ZMod m) (joint : ZMod (m*p)) :
    part σ joint / part σ a ≤ 6*(1/(p:ℝ)+(m:ℝ)/σ) := by
  have mp : 0<(m:ℝ) := by exact_mod_cast m0
  have sp := mp.trans_le ms
  have lo := (wide m0 ms a).1
  have pos := (div_pos (div_pos sp mp) (by norm_num : (0:ℝ)<3)).trans_le lo
  have s1 : (1:ℝ)≤σ := (Nat.one_le_cast.mpr m0).trans ms
  have hi := coarse (Nat.mul_pos m0 p0) s1 joint
  rw [Nat.cast_mul] at hi
  apply (div_le_iff₀ pos).mpr
  calc
    _ ≤ 2*(1+σ/(m*p)) := hi
    _ = 6*(1/(p:ℝ)+(m:ℝ)/σ)*(σ/m/3) := by field_simp;ring
    _ ≤ _ := mul_le_mul_of_nonneg_left lo (by positivity)
end RootConditionedSetupResidue
