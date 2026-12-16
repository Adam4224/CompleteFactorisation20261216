module

public import AbelStairs
public import DiscStripSource
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Analytic.Uniqueness

@[expose] public section

/-! Astra 6.2. The Abel continuation of the pole-cleared principal function
agrees with Mathlib's Riemann zeta, including its residue at one. -/
noncomputable section
namespace ZetaAbel
open Set Filter Complex Finset MeasureTheory AbelKernel AbelStairs
open scoped Topology Classical BigOperators LSeries.notation

def frac (x : ℝ) : ℂ := (x:ℂ)-(⌊x⌋₊:ℂ)
def continued (s : ℂ) := s-s*(s-1)*transform frac s
def cleared := Function.update (fun s : ℂ => (s-1)*riemannZeta s) 1 1

theorem fracMeas : Measurable frac := Complex.measurable_ofReal.sub
  ((measurable_of_countable (fun n : ℕ => (n:ℂ))).comp Nat.measurable_floor)

theorem fracNorm (x : ℝ) (hx : 1<x) : ‖frac x‖≤1 := by
  have xz : 0≤x := by linarith only [hx]
  have eq : frac x=Complex.ofReal (x-(⌊x⌋₊:ℝ)) := by simp [frac]
  rw [eq]
  change ‖((x-(⌊x⌋₊:ℝ):ℝ):ℂ)‖≤1
  rw [Complex.norm_real,Real.norm_eq_abs,_root_.abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le xz))]
  linarith only [Nat.lt_floor_add_one x]

theorem regular {s : ℂ} (hs : 0<s.re) : DifferentiableAt ℂ continued s :=
  differentiableAt_id.sub ((differentiableAt_id.mul (differentiableAt_id.sub_const 1)).mul
    (AbelKernel.differentiable zero_le_one fracMeas fracNorm hs))

theorem right {s : ℂ} (hs : 1<s.re) : continued s=(s-1)*riemannZeta s := by
  let k := fun x : ℝ => (x:ℂ)^(-s-1)
  let f := fun x : ℝ => (x:ℂ)^(-s)
  have sl : (-s).re < -1 := by simp;linarith only [hs]
  have nz : s-1≠0 := sub_ne_zero.mpr (fun h => by simp [h] at hs)
  have fi := integrableOn_Ioi_cpow_of_lt sl (zero_lt_one : (0:ℝ)<1)
  have fracInt := AbelKernel.integrable fracMeas fracNorm (zero_lt_one.trans hs)
  have identity {x : ℝ} (hx : x∈Set.Ioi (1:ℝ)) : k x*(x:ℂ)=f x := by
    have xp := zero_lt_one.trans (show 1<x from hx)
    have xnz := Complex.ofReal_ne_zero.mpr xp.ne'
    simp only [k,f,Complex.cpow_sub _ _ xnz,Complex.cpow_one,div_mul_cancel₀ _ xnz]
  have floor : transform (stairs (1:ℕ→ℂ)) s=(∫x in Set.Ioi (1:ℝ),f x)-transform frac s := by
    unfold transform
    rw [←integral_sub fi fracInt]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have id := identity hx
    change k x*stairs (1:ℕ→ℂ) x=f x-k x*frac x
    simp only [stairs,Pi.one_apply,sum_const,card_range,nsmul_eq_mul,mul_one,frac]
    rw [←id];ring
  have linear : (∫x in Set.Ioi (1:ℝ),f x)=1/(s-1) := by
    rw [show (∫x in Set.Ioi (1:ℝ),f x)=_ from integral_Ioi_cpow_of_lt sl zero_lt_one]
    simp only [Complex.ofReal_one,Complex.one_cpow]
    rw [show -s+1= -(s-1) by ring,div_neg]
    ring
  rw [linear] at floor
  have z := AbelStairs.right (1:ℕ→ℂ) hs (LSeriesSummable_one_iff.mpr hs)
  rw [LSeries_one_eq_riemannZeta hs,floor] at z
  rw [←z,continued];field_simp [nz] <;> ring

theorem away {s : ℂ} (hs : s≠1) :
    cleared =ᶠ[𝓝 s] (fun t => (t-1)*riemannZeta t) := by
  filter_upwards [isOpen_ne.mem_nhds hs] with z hz
  exact Function.update_of_ne hz _ _

theorem regularCleared (s : ℂ) : DifferentiableAt ℂ cleared s := by
  have off (z : ℂ) (hz : z≠1) : DifferentiableAt ℂ cleared z :=
    (((differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hz))).congr_of_eventuallyEq (away hz)
  by_cases h : s=1
  · subst s
    have diff : ∀ᶠ z in 𝓝[≠] (1:ℂ),DifferentiableAt ℂ cleared z := by
      filter_upwards [self_mem_nhdsWithin (s := ({1}ᶜ : Set ℂ))] with z hz
      exact off z hz
    exact (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt diff
      (continuousAt_update_same.mpr riemannZeta_residue_one)).differentiableAt
  · exact off s h

theorem identifies {s : ℂ} (hs : 0<s.re) : continued s=cleared s := by
  let T := {z : ℂ | 0<z.re}
  have op : IsOpen T := isOpen_lt continuous_const Complex.continuous_re
  have cv : Convex ℝ T := (convex_Ioi (0:ℝ)).linear_preimage Complex.reCLM.toLinearMap
  have r : DifferentiableOn ℂ continued T := fun _ hm => (regular hm).differentiableWithinAt
  have c : DifferentiableOn ℂ cleared T := fun z _ => (regularCleared z).differentiableWithinAt
  have rightOpen : IsOpen {z : ℂ | (1:ℝ)<z.re} := isOpen_lt continuous_const Complex.continuous_re
  have at2 : continued =ᶠ[𝓝 (2:ℂ)] cleared := by
    have hr : (2:ℂ)∈{z : ℂ | (1:ℝ)<z.re} := by norm_num
    filter_upwards [rightOpen.mem_nhds hr] with z hz
    have zn : z≠1 := fun h => by simp [h] at hz
    exact (right hz).trans (away zn).self_of_nhds.symm
  exact (r.analyticOnNhd op).eqOn_of_preconnected_of_eventuallyEq (c.analyticOnNhd op) cv.isPreconnected
    (z₀ := (2:ℂ)) (by dsimp [T];norm_num) at2 hs

theorem nonzero (rh : RiemannHypothesis) {s : ℂ} (hs : 1/2<s.re) : continued s≠0 := by
  have sp : 0<s.re := by linarith only [hs]
  rw [identifies sp]
  by_cases h : s=1
  · rw [h,cleared,Function.update_self];exact one_ne_zero
  rw [(away h).self_of_nhds]
  apply mul_ne_zero (sub_ne_zero.mpr h)
  intro zero
  have nt : ¬∃n : ℕ,s=-2*((n:ℂ)+1) := by
    rintro ⟨n,eq⟩
    have re := congrArg Complex.re eq
    simp at re
    linarith [Nat.cast_nonneg (α := ℝ) n]
  exact hs.ne' (rh s zero nt h)

theorem logAtRight {s : ℂ} (hs : 1<s.re) :
    DiscStripSource.negativeLogDer continued s=MangoldtPerron.logDer (1:CharacterPhases.Character 1) s-1/(s-1) := by
  let χ : CharacterPhases.Character 1 := 1
  have rightOpen : IsOpen {z : ℂ | (1:ℝ)<z.re} := isOpen_lt continuous_const Complex.continuous_re
  have near : {z : ℂ | (1:ℝ)<z.re}∈𝓝 s := rightOpen.mem_nhds hs
  have F : continued =ᶠ[𝓝 s] (fun z => (z-1)*riemannZeta z) := by
    filter_upwards [near] with z hz
    exact right hz
  have ch : LSeries ↗χ =ᶠ[𝓝 s] riemannZeta := by
    rw [DirichletCharacter.LSeries_modOne_eq]
    filter_upwards [near] with z hz
    exact LSeries_one_eq_riemannZeta hz
  have n : s≠1 := fun h => by simp [h] at hs
  have linear : HasDerivAt (fun z : ℂ => z-1) 1 s := (hasDerivAt_id s).sub_const 1
  have d : HasDerivAt (fun z : ℂ => (z-1)*riemannZeta z)
      (riemannZeta s+(s-1)*deriv riemannZeta s) s := by
    simpa only [one_mul] using linear.fun_mul (differentiableAt_riemannZeta n).hasDerivAt
  change -(deriv continued s/continued s)= -deriv (LSeries ↗χ) s/LSeries ↗χ s-1/(s-1)
  rw [F.deriv_eq,F.self_of_nhds,ch.deriv_eq,ch.self_of_nhds]
  rw [d.deriv]
  field_simp [sub_ne_zero.mpr n,riemannZeta_ne_zero_of_one_lt_re hs] <;> ring

end ZetaAbel
#print axioms ZetaAbel.identifies
#print axioms ZetaAbel.nonzero
#print axioms ZetaAbel.logAtRight
