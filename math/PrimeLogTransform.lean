module

public import PrimeAbel
public import PrimeIntervalSupply
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

/-! Astra 6.2. The continuous main term of the shifted prime formula.
Comparison with the discrete weighted sum is uniform in the twist. -/
noncomputable section
namespace PrimeLogTransform
open Finset Complex RoundedPrimePhases PrimeIntervalSupply
open scoped BigOperators Classical

def slope (ξ : ℝ) : ℂ := (ξ:ℂ)*I
def phase (ξ x : ℝ) := wave (ξ*Real.log x)
def main (ξ x : ℝ) := (x:ℂ)*phase ξ x/(1+slope ξ)
def harmonic (ξ x : ℝ) : ℂ := if ξ=0 then (Real.log x:ℂ) else phase ξ x/slope ξ

@[simp] theorem phaseNorm (ξ x : ℝ) : ‖phase ξ x‖=1 := waveNorm _

theorem phaseDeriv (ξ : ℝ) {x : ℝ} (pos : 0<x) :
    HasDerivAt (phase ξ) (phase ξ x*slope ξ/(x:ℂ)) x := by
  have h := (((Real.hasDerivAt_log pos.ne').const_mul ξ).ofReal_comp.mul_const I).cexp
  convert h using 1
  · funext y
    simp only [phase,wave,Complex.ofReal_mul]
  · simp only [phase,wave,slope,Complex.ofReal_mul,Complex.ofReal_inv,div_eq_mul_inv]
    ring

theorem slopeNonzero {ξ : ℝ} (ne : ξ≠0) : slope ξ≠0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr ne) I_ne_zero
theorem oneSlope (ξ : ℝ) : 1+slope ξ≠0 := by
  intro h
  have q := congrArg Complex.re h
  simp [slope] at q

theorem mainDeriv (ξ : ℝ) {x : ℝ} (pos : 0<x) : HasDerivAt (main ξ) (phase ξ x) x := by
  have h := (((hasDerivAt_id x).ofReal_comp).mul (phaseDeriv ξ pos)).div_const (1+slope ξ)
  convert h using 1
  · funext y
    rfl
  · change phase ξ x=((1:ℂ)*(phase ξ x)+(x:ℂ)*(phase ξ x*slope ξ/(x:ℂ)))/(1+slope ξ)
    field_simp [oneSlope ξ,Complex.ofReal_ne_zero.mpr pos.ne'] <;> ring

theorem harmonicDeriv (ξ : ℝ) {x : ℝ} (pos : 0<x) : HasDerivAt (harmonic ξ) (phase ξ x/(x:ℂ)) x := by
  by_cases z : ξ=0
  · subst ξ
    rw [show harmonic 0=(fun y : ℝ => (Real.log y:ℂ)) by funext y;simp [harmonic]]
    simpa only [phase,zero_mul,wave,Complex.ofReal_zero,Complex.exp_zero,one_div,
      Complex.ofReal_inv] using (Real.hasDerivAt_log pos.ne').ofReal_comp
  · have h := (phaseDeriv ξ pos).div_const (slope ξ)
    rw [show harmonic ξ=(fun y => phase ξ y/slope ξ) by funext y;simp [harmonic,z]]
    convert h using 1
    field_simp [slopeNonzero z,Complex.ofReal_ne_zero.mpr pos.ne'] <;> ring

theorem interval {a b : ℝ} (ap : 0<a) (ab : a≤b) (ξ : ℝ) :
    ‖(main ξ b-main ξ a)/(b:ℂ)-(harmonic ξ b-harmonic ξ a)‖≤(1/a-1/b)*(b-a) := by
  let f := fun t : ℝ => main ξ t/(b:ℂ)-harmonic ξ t
  let df := fun t : ℝ => phase ξ t/(b:ℂ)-phase ξ t/(t:ℂ)
  have d (t) (ht : t∈Set.Icc a b) : HasDerivWithinAt f (df t) (Set.Icc a b) t :=
    (((mainDeriv ξ (ap.trans_le ht.1)).div_const _).sub (harmonicDeriv ξ (ap.trans_le ht.1))).hasDerivWithinAt
  have cap (t) (ht : t∈Set.Ico a b) : ‖df t‖≤1/a-1/b := by
    have tp := ap.trans_le ht.1
    have lo := one_div_le_one_div_of_le ap ht.1
    have hi := one_div_le_one_div_of_le tp ht.2.le
    have eq : df t=phase ξ t*((1/b-1/t:ℝ):ℂ) := by dsimp only [df];push_cast;ring
    rw [eq,norm_mul,phaseNorm,one_mul,Complex.norm_real,Real.norm_eq_abs,
      _root_.abs_of_nonpos (sub_nonpos.mpr hi)]
    linarith only [lo]
  have h := norm_image_sub_le_of_norm_deriv_le_segment' d cap b ⟨ab,le_rfl⟩
  dsimp only [f] at h
  convert h using 1
  congr 1;ring

theorem discrete (ξ : ℝ) {a b : ℕ} (ap : 0<a) (ab : a≤b) :
    ‖PrimeAbel.weighted (fun n => main ξ n) a b-(harmonic ξ b-harmonic ξ a)‖≤1/(a:ℝ)-1/(b:ℝ) := by
  induction b,ab using Nat.le_induction with
  | base => simp [PrimeAbel.weighted]
  | succ j aj ih =>
    have jp : (0:ℝ)<j := Nat.cast_pos.mpr (ap.trans_le aj)
    have le : (j:ℝ)≤((j+1:ℕ):ℝ) := by exact_mod_cast Nat.le_succ j
    have h := interval jp le ξ
    have dif : ((j+1:ℕ):ℝ)-(j:ℝ)=1 := by push_cast;ring
    rw [dif,mul_one] at h
    unfold PrimeAbel.weighted at ih ⊢
    rw [sum_Ico_succ_top aj]
    have add := (norm_add_le _ _).trans (add_le_add ih h)
    rw [show 1/(a:ℝ)-1/(j:ℝ)+(1/(j:ℝ)-1/((j+1:ℕ):ℝ))=1/(a:ℝ)-1/((j+1:ℕ):ℝ) by ring] at add
    rw [Complex.ofReal_natCast] at add
    convert add using 1
    congr 1;ring

theorem harmonicShift (ξ : ℝ) {a b : ℝ} (ap : 0<a) (ab : a≤b) :
    ‖harmonic ξ b-harmonic ξ a‖≤(1/a)*(b-a) := by
  apply norm_image_sub_le_of_norm_deriv_le_segment' (f' := fun t => phase ξ t/(t:ℂ))
    (fun t ht => (harmonicDeriv ξ (ap.trans_le ht.1)).hasDerivWithinAt) _ b ⟨ab,le_rfl⟩
  intro t ht
  rw [norm_div,phaseNorm,Complex.norm_real,Real.norm_eq_abs,_root_.abs_of_pos (ap.trans_le ht.1)]
  exact one_div_le_one_div_of_le ap ht.1

theorem oddWave (t : ℝ) : wave t-wave (-t)=2*(Real.sin t:ℂ)*I := by
  simp only [wave,Complex.ofReal_neg,Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg,Complex.ofReal_sin];ring

theorem centered (ξ b w : ℝ) :
    wave (-ξ*b)*(harmonic ξ (Real.exp (b+w))-harmonic ξ (Real.exp (b-w)))=
    (2*w:ℝ)*(sinc (w*ξ):ℂ) := by
  by_cases zero : ξ=0
  · subst ξ
    simp [harmonic,wave,sinc,Real.log_exp];ring
  · simp only [harmonic,if_neg zero,phase,Real.log_exp,←sub_div,mul_div_assoc',mul_sub]
    rw [←waveAdd,←waveAdd,show -ξ*b+ξ*(b+w)=ξ*w by ring,
      show -ξ*b+(ξ*b-ξ*w)= -(ξ*w) by ring,oddWave]
    by_cases wz : w=0
    · subst w;simp
    · rw [sinc,if_neg (mul_ne_zero wz zero),mul_comm w ξ]
      unfold slope
      push_cast;field_simp [Complex.ofReal_ne_zero.mpr zero,Complex.ofReal_ne_zero.mpr wz,I_ne_zero] <;> ring

end PrimeLogTransform
#print axioms PrimeLogTransform.discrete
#print axioms PrimeLogTransform.centered
