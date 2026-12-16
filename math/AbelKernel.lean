module

public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Tactic

@[expose] public section

/-! Astra 6.2. A bounded measurable primitive counting function gives a
holomorphic Abel integral throughout Re(s)>0, with a uniform growth bound. -/
noncomputable section
namespace AbelKernel
open Complex MeasureTheory Set Filter Asymptotics
open scoped Topology Classical

def transform (A : ℝ→ℂ) (s : ℂ) := ∫ x : ℝ in Ioi 1,(x:ℂ)^(-s-1)*A x
def cut (A : ℝ→ℂ) := (Ioi (1:ℝ)).indicator A

theorem mellinForm (A : ℝ→ℂ) (s : ℂ) : mellin (cut A) (-s)=transform A s := by
  unfold mellin cut transform
  have eq (x : ℝ) : (x:ℂ)^(-s-1) • (Ioi (1:ℝ)).indicator A x =
      (Ioi (1:ℝ)).indicator (fun t : ℝ => (t:ℂ)^(-s-1)*A t) x := by
    by_cases h : x∈Ioi (1:ℝ) <;> simp [Set.indicator,h,smul_eq_mul]
  simp_rw [eq,setIntegral_indicator measurableSet_Ioi]
  rw [inter_eq_right.mpr (Ioi_subset_Ioi (by norm_num : (0:ℝ)≤1))]

theorem differentiable {A : ℝ→ℂ} {C : ℝ} (cz : 0≤C) (meas : Measurable A)
    (bounded : ∀x : ℝ,1<x → ‖A x‖≤C) {s : ℂ} (hs : 0<s.re) :
    DifferentiableAt ℂ (transform A) s := by
  let f := cut A
  have fm : Measurable f := meas.indicator measurableSet_Ioi
  have cf (x : ℝ) : ‖f x‖≤C := by
    by_cases h : 1<x
    · simpa [f,cut,h] using bounded x h
    · simp [f,cut,h,cz]
  have loc : LocallyIntegrableOn f (Ioi (0:ℝ)) :=
    (((continuous_const : Continuous (fun _ : ℝ => C)).locallyIntegrable).locallyIntegrableOn (Ioi (0:ℝ))).mono
      fm.aestronglyMeasurable (ae_of_all _ (fun x => by simpa [Real.norm_eq_abs, _root_.abs_of_nonneg cz] using cf x))
  have top : f =O[atTop] (fun x : ℝ => x^(-(0:ℝ))) := by
    refine isBigO_iff.mpr ⟨C,Eventually.of_forall (fun x => ?_)⟩
    simpa using cf x
  let b := -s.re-1
  have bot : f =O[𝓝[>] 0] (fun x : ℝ => x^(-b)) := by
    refine isBigO_iff.mpr ⟨0,?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one : (0:ℝ)<1))] with x hx
    have h : ¬1<x := not_lt_of_ge (le_of_lt hx)
    simp [f,cut,h]
  have d := mellin_differentiableAt_of_isBigO_rpow loc top (s := -s) (by simpa using hs) bot
    (by dsimp [b];simp)
  have identity : (fun x : ℂ => mellin f (-x))=transform A := funext (mellinForm A)
  rw [←identity];exact d.comp s differentiableAt_id.neg

theorem integrable {A : ℝ→ℂ} {C : ℝ} (meas : Measurable A)
    (bounded : ∀x : ℝ,1<x → ‖A x‖≤C) {s : ℂ} (hs : 0<s.re) :
    IntegrableOn (fun x : ℝ => (x:ℂ)^(-s-1)*A x) (Ioi 1) := by
  have kl : -s.re-1 < -1 := by linarith only [hs]
  have kr : (-s-1).re < -1 := by simpa only [sub_re,neg_re,one_re] using kl
  apply ((integrableOn_Ioi_rpow_of_lt kl zero_lt_one).const_mul C).mono'
    ((integrableOn_Ioi_cpow_of_lt kr zero_lt_one).aestronglyMeasurable.mul meas.aestronglyMeasurable)
  apply (ae_restrict_iff' measurableSet_Ioi).mpr
  apply ae_of_all;intro x hx
  have xx := zero_lt_one.trans (show 1<x from hx)
  change ‖(x:ℂ)^(-s-1)*A x‖≤C*x^(-s.re-1)
  rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos xx,sub_re,neg_re,one_re,mul_comm C]
  exact mul_le_mul_of_nonneg_left (bounded x hx) (Real.rpow_nonneg xx.le _)

theorem bound {A : ℝ→ℂ} {C : ℝ} (meas : Measurable A)
    (bounded : ∀x : ℝ,1<x → ‖A x‖≤C) {s : ℂ} (hs : 0<s.re) :
    ‖transform A s‖≤C/s.re := by
  let k : ℝ := -s.re-1
  have kl : k < -1 := by dsimp [k];linarith
  have integrable := (integrableOn_Ioi_rpow_of_lt kl (zero_lt_one : (0:ℝ)<1)).const_mul C
  have normB (x : ℝ) (hx : x∈Ioi (1:ℝ)) : ‖(x:ℂ)^(-s-1)*A x‖≤C*x^k := by
    have xx : 0<x := zero_lt_one.trans hx
    rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos xx]
    simp only [sub_re,neg_re,one_re]
    exact (mul_le_mul_of_nonneg_left (bounded x hx) (Real.rpow_nonneg xx.le _)).trans_eq (mul_comm _ _)
  have fi := AbelKernel.integrable meas bounded hs
  apply (norm_integral_le_integral_norm _).trans
  apply (integral_mono_ae fi.norm integrable ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ normB))).trans_eq
  rw [integral_const_mul,integral_Ioi_rpow_of_lt kl zero_lt_one,Real.one_rpow]
  dsimp [k];ring

end AbelKernel
#print axioms AbelKernel.differentiable
#print axioms AbelKernel.bound
