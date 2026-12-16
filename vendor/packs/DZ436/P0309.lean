-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0290
public import DZ436.P0283
public import DZ436.P0300
public import DZ436.P0294
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Data.Set.Finite.List
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.NumberTheory.LSeries.AbstractFuncEq
public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.Positive

@[expose] public section

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.Complex.ComplexHarmonicEigenvaluesAndSmoothness
section









section

namespace DedekindZetaZeroFree.KPCplxHarmonicIntertwinerSpectrum

open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts MeasureTheory

theorem positive_intertwiner_infinityCoordinate_contDiff (β : ℂˣ)
    (f : PrincipalSeries positiveParameter) :
    ContDiff ℝ (⊤ : ℕ∞) (infinityCoordinate (fun g : ComplexGL2 =>
      ∫ x : ℂ, f (weyl * upperUnipotent x * g) ∂characterHaar β)) := by
  have hweyl (y : ℂ) : weyl * upperUnipotent y * weyl = lowerUnipotent y := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [weyl, upperUnipotent, lowerUnipotent, Matrix.mul_apply, Fin.sum_univ_two]
  have hchart :
      infinityCoordinate (fun g : ComplexGL2 =>
        ∫ x : ℂ, f (weyl * upperUnipotent x * g) ∂characterHaar β) =
      openCoordinate (fun g : ComplexGL2 =>
        ∫ x : ℂ, rightTranslate positiveParameter weyl f
          (weyl * upperUnipotent x * g) ∂characterHaar β) := by
    funext y
    change (∫ x : ℂ, f (weyl * upperUnipotent x * lowerUnipotent y)
        ∂characterHaar β) =
      ∫ x : ℂ, f ((weyl * upperUnipotent x * (weyl * upperUnipotent y)) * weyl)
        ∂characterHaar β
    simp only [mul_assoc, hweyl]
  rw [hchart]
  exact positive_intertwiner_openCoordinate_contDiff β
    (rightTranslate positiveParameter weyl f)

end DedekindZetaZeroFree.KPCplxHarmonicIntertwinerSpectrum

end

section
namespace DedekindZetaZeroFree.KPCplxHarmonicIntertwinerSpectrum
open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts MeasureTheory
open scoped NNReal

private theorem weyl_upper_weyl (u : ℂ) :
    weyl * upperUnipotent u * weyl = lowerUnipotent u := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [weyl, upperUnipotent, lowerUnipotent, Matrix.mul_apply, Fin.sum_univ_two]

private theorem lower_weyl (u : ℂ) :
    lowerUnipotent u * weyl = weyl * upperUnipotent u := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [weyl, upperUnipotent, lowerUnipotent, Matrix.mul_apply, Fin.sum_univ_two]

private theorem weyl_translate_chartSeminorm (s : ℝ) (n : ℕ)
    (f : PrincipalSeries s) :
    chartSeminorm s n (rightTranslate s weyl f) = chartSeminorm s n f := by
  have hO : openCoordinate (rightTranslate s weyl f) = infinityCoordinate f := by
    funext u
    change f (weyl * upperUnipotent u * weyl) = f (lowerUnipotent u)
    rw [weyl_upper_weyl]
  have hI : infinityCoordinate (rightTranslate s weyl f) = openCoordinate f := by
    funext u
    change f (lowerUnipotent u * weyl) = f (weyl * upperUnipotent u)
    rw [lower_weyl]
  change chartSeminormValue s n (rightTranslate s weyl f) = chartSeminormValue s n f
  simp only [chartSeminormValue, hO, hI, max_comm]

theorem positive_intertwiner_infinity_chart_bounds (β : ℂˣ)
    (T : PrincipalSeries positiveParameter →ₗ[ℂ] PrincipalSeries negativeParameter)
    (hT : ∀ (f : PrincipalSeries positiveParameter) (g : ComplexGL2),
      T f g = ∫ x : ℂ, f (weyl * upperUnipotent x * g) ∂characterHaar β) :
    ∀ n : ℕ, ∃ (orders : Finset ℕ) (C : ℝ≥0),
      ∀ (f : PrincipalSeries positiveParameter) (u : ℂ),
        u ∈ Metric.closedBall (0 : ℂ) 1 →
          ‖iteratedFDeriv ℝ n (infinityCoordinate (T f)) u‖ ≤
            (C • orders.sup (chartSeminorm positiveParameter)) f := by
  intro n
  obtain ⟨orders, C, hbound⟩ := positive_intertwiner_open_chart_bounds β T hT n
  refine ⟨orders, C, ?_⟩
  intro f u hu
  have hcharts : infinityCoordinate (T f) =
      openCoordinate (T (rightTranslate positiveParameter weyl f)) := by
    funext v
    change T f (lowerUnipotent v) =
      T (rightTranslate positiveParameter weyl f) (weyl * upperUnipotent v)
    rw [hT, hT]
    apply integral_congr_ae
    filter_upwards [] with x
    change f (weyl * upperUnipotent x * lowerUnipotent v) =
      f ((weyl * upperUnipotent x * (weyl * upperUnipotent v)) * weyl)
    rw [mul_assoc (weyl * upperUnipotent x) (weyl * upperUnipotent v) weyl,
      weyl_upper_weyl]
  have hsup : orders.sup (chartSeminorm positiveParameter)
      (rightTranslate positiveParameter weyl f) =
      orders.sup (chartSeminorm positiveParameter) f := by
    classical
    clear hbound
    induction orders using Finset.induction_on with
    | empty => simp
    | @insert a orders ha ih =>
      simp only [Finset.sup_insert, Seminorm.sup_apply, weyl_translate_chartSeminorm, ih]
  rw [hcharts]
  have h := hbound (rightTranslate positiveParameter weyl f) u hu
  simpa only [Seminorm.smul_apply, hsup] using h

end DedekindZetaZeroFree.KPCplxHarmonicIntertwinerSpectrum

end

section
namespace DedekindZetaZeroFree.KPCplxHarmonicIntertwinerSpectrum
open KPCplxPrincipalSeriesCharts
open scoped NNReal

private theorem sSup_closedBall_le {F : ℂ → ℝ} {M : ℝ}
    (h : ∀ x ∈ Metric.closedBall (0 : ℂ) 1, F x ≤ M) :
    sSup (F '' Metric.closedBall (0 : ℂ) 1) ≤ M := by
  refine csSup_le ⟨F 0, 0, Metric.mem_closedBall_self (by norm_num), rfl⟩ ?_
  rintro y ⟨x, hx, rfl⟩
  exact h x hx

theorem linearMap_isBounded_of_two_chart_derivative_bounds (s t : ℝ)
    (T : PrincipalSeries s →ₗ[ℂ] PrincipalSeries t)
    (hopen : ∀ n : ℕ, ∃ (orders : Finset ℕ) (C : ℝ≥0),
      ∀ (f : PrincipalSeries s) (x : ℂ),
        x ∈ Metric.closedBall (0 : ℂ) 1 →
          ‖iteratedFDeriv ℝ n (openCoordinate (T f)) x‖ ≤
            (C • orders.sup (chartSeminorm s)) f)
    (hinfinity : ∀ n : ℕ, ∃ (orders : Finset ℕ) (C : ℝ≥0),
      ∀ (f : PrincipalSeries s) (u : ℂ),
        u ∈ Metric.closedBall (0 : ℂ) 1 →
          ‖iteratedFDeriv ℝ n (infinityCoordinate (T f)) u‖ ≤
            (C • orders.sup (chartSeminorm s)) f) :
    Seminorm.IsBounded (chartSeminorm s) (chartSeminorm t) T := by
  rw [Seminorm.IsBounded]
  intro n
  obtain ⟨ordersO, CO, hO⟩ := hopen n
  obtain ⟨ordersI, CI, hI⟩ := hinfinity n
  refine ⟨ordersO ∪ ordersI, max CO CI, ?_⟩
  rw [Seminorm.le_def]
  intro f
  set S : ℝ := ((ordersO ∪ ordersI).sup (chartSeminorm s)) f with hS
  have hSnn : 0 ≤ S := by
    rw [hS]
    exact apply_nonneg _ _
  have hsupO : (ordersO.sup (chartSeminorm s)) f ≤ S := by
    rw [hS]
    exact (Seminorm.le_def.mp (Finset.sup_mono (f := chartSeminorm s)
      (Finset.subset_union_left : ordersO ⊆ ordersO ∪ ordersI))) f
  have hsupI : (ordersI.sup (chartSeminorm s)) f ≤ S := by
    rw [hS]
    exact (Seminorm.le_def.mp (Finset.sup_mono (f := chartSeminorm s)
      (Finset.subset_union_right : ordersI ⊆ ordersO ∪ ordersI))) f
  have hCO : (CO : ℝ) ≤ (max CO CI : ℝ) := by
    exact_mod_cast le_max_left CO CI
  have hCI : (CI : ℝ) ≤ (max CO CI : ℝ) := by
    exact_mod_cast le_max_right CO CI
  have hbound : ∀ x ∈ Metric.closedBall (0 : ℂ) 1,
      ‖iteratedFDeriv ℝ n (openCoordinate (T f)) x‖ ≤ (max CO CI : ℝ) * S := by
    intro x hx
    have h1 := hO f x hx
    rw [Seminorm.smul_apply, NNReal.smul_def, smul_eq_mul] at h1
    refine h1.trans ?_
    calc (CO : ℝ) * (ordersO.sup (chartSeminorm s)) f
        ≤ (CO : ℝ) * S := mul_le_mul_of_nonneg_left hsupO (by positivity)
      _ ≤ (max CO CI : ℝ) * S := mul_le_mul_of_nonneg_right hCO hSnn
  have hbound' : ∀ x ∈ Metric.closedBall (0 : ℂ) 1,
      ‖iteratedFDeriv ℝ n (infinityCoordinate (T f)) x‖ ≤ (max CO CI : ℝ) * S := by
    intro x hx
    have h1 := hI f x hx
    rw [Seminorm.smul_apply, NNReal.smul_def, smul_eq_mul] at h1
    refine h1.trans ?_
    calc (CI : ℝ) * (ordersI.sup (chartSeminorm s)) f
        ≤ (CI : ℝ) * S := mul_le_mul_of_nonneg_left hsupI (by positivity)
      _ ≤ (max CO CI : ℝ) * S := mul_le_mul_of_nonneg_right hCI hSnn
  have hA := sSup_closedBall_le
    (F := fun x : ℂ => ‖iteratedFDeriv ℝ n (openCoordinate (T f)) x‖) hbound
  have hB := sSup_closedBall_le
    (F := fun x : ℂ => ‖iteratedFDeriv ℝ n (infinityCoordinate (T f)) x‖) hbound'
  rw [Seminorm.comp_apply, Seminorm.smul_apply, NNReal.smul_def, smul_eq_mul]
  change chartSeminormValue t n (T f) ≤ (max CO CI : ℝ) * S
  rw [chartSeminormValue]
  exact max_le hA hB

end DedekindZetaZeroFree.KPCplxHarmonicIntertwinerSpectrum

end

section
namespace DedekindZetaZeroFree.KPCplxHarmonicIntertwinerSpectrum
open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts MeasureTheory
open scoped BigOperators Matrix

private lemma complex_integral_mul (F : ℂ → ℂ) (c : ℂ) (hc : c ≠ 0) :
    (∫ x : ℂ, F (c * x)) = (‖c‖ ^ 2)⁻¹ • ∫ x : ℂ, F x := by
  let u : Circle := ⟨c / (‖c‖ : ℂ), by
    apply mem_sphere_zero_iff_norm.mpr
    simp [norm_div, Complex.norm_real, abs_of_nonneg (norm_nonneg _), hc]⟩
  have hcx (x : ℂ) : c * x = ‖c‖ • (rotation u x) := by
    change c * x = (‖c‖ : ℂ) * ((c / (‖c‖ : ℂ)) * x)
    field_simp [Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc)]
  simp_rw [hcx]
  rw [MeasureTheory.integral_comp (rotation u) (fun y => F (‖c‖ • y))]
  simpa only [Complex.finrank_real_complex] using
    Measure.integral_comp_smul_of_nonneg (volume : Measure ℂ) F ‖c‖
      (hR := norm_nonneg _)

lemma character_integral_mul (β : ℂˣ) (F : ℂ → ℂ) (c : ℂ) (hc : c ≠ 0) :
    (∫ x : ℂ, F (c * x) ∂characterHaar β) =
      (‖c‖ ^ 2)⁻¹ • ∫ x : ℂ, F x ∂characterHaar β := by
  unfold characterHaar
  rw [integral_smul_measure, integral_smul_measure]
  change _ • (∫ x : ℂ, F (c * x)) = (‖c‖ ^ 2)⁻¹ • _ • (∫ x : ℂ, F x)
  rw [complex_integral_mul F c hc, smul_comm]
private lemma positive_intertwiner_triangular_identity (a d : ℂˣ) (b x : ℂ) :
    weyl * upperUnipotent x * upperTriangular a d b =
      upperTriangular d a 0 * (weyl * upperUnipotent ((b + x * (d : ℂ)) / (a : ℂ))) := by
  apply Units.ext
  have h1 : (upperTriangular a d b : Matrix (Fin 2) (Fin 2) ℂ) =
      !![(a : ℂ), b; 0, (d : ℂ)] := rfl
  have h2 : (upperTriangular d a 0 : Matrix (Fin 2) (Fin 2) ℂ) =
      !![(d : ℂ), 0; 0, (a : ℂ)] := rfl
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [weyl, upperUnipotent, Matrix.mul_apply, Fin.sum_univ_two, h1, h2,
      mul_assoc, mul_comm, mul_left_comm, a.ne_zero]
  all_goals field_simp
private lemma positive_intertwiner_weight (a d : ℂˣ) :
    inductionWeight positiveParameter d a * (‖(d : ℂ) / (a : ℂ)‖ ^ 2)⁻¹ =
      inductionWeight negativeParameter a d := by
  have hpos : 0 < ‖(d : ℂ) / (a : ℂ)‖ ^ 2 :=
    pow_pos (norm_pos_iff.mpr (div_ne_zero d.ne_zero a.ne_zero)) 2
  have hinv : ‖(a : ℂ) / (d : ℂ)‖ ^ 2 = (‖(d : ℂ) / (a : ℂ)‖ ^ 2)⁻¹ := by
    rw [← inv_div, norm_inv, inv_pow]
  simp only [inductionWeight, complexAbs, positiveParameter, negativeParameter, hinv]
  simp only [Real.rpow_eq_pow]
  have hneg : (‖(d : ℂ) / (a : ℂ)‖ ^ 2)⁻¹ =
      (‖(d : ℂ) / (a : ℂ)‖ ^ 2) ^ (-1 : ℝ) := by
    rw [Real.rpow_neg hpos.le, Real.rpow_one]
  rw [← Real.rpow_neg_eq_inv_rpow]
  conv_lhs => arg 2; rw [hneg]
  rw [← Real.rpow_add hpos]
  congr 1
  norm_num

lemma positive_intertwiner_covariance (β : ℂˣ) (f : PrincipalSeries positiveParameter) :
    HasCovariance negativeParameter (fun g : ComplexGL2 =>
      ∫ x : ℂ, f (weyl * upperUnipotent x * g) ∂characterHaar β) := by
  intro a d b g
  letI : (characterHaar β).IsAddHaarMeasure := characterHaar_isAddHaarMeasure β
  have hf := f.property.1
  change HasCovariance positiveParameter (f : ComplexGL2 → ℂ) at hf
  simp_rw [← mul_assoc, positive_intertwiner_triangular_identity, mul_assoc,
    hf d a 0]
  rw [integral_const_mul]
  have heq (x : ℂ) : (b + x * (d : ℂ)) / (a : ℂ) =
      (d : ℂ) / (a : ℂ) * x + b / (a : ℂ) := by ring
  simp_rw [heq, ← mul_assoc]
  rw [character_integral_mul β (fun x => f (weyl * upperUnipotent (x + b / (a : ℂ)) * g))
    ((d : ℂ) / (a : ℂ)) (div_ne_zero d.ne_zero a.ne_zero)]
  rw [integral_add_right_eq_self (fun x => f (weyl * upperUnipotent x * g)) (b / (a : ℂ)),
    Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, positive_intertwiner_weight]

theorem positive_intertwiner_section (β : ℂˣ)
    (f : PrincipalSeries positiveParameter) :
    (fun g : ComplexGL2 =>
      ∫ x : ℂ, f (weyl * upperUnipotent x * g) ∂characterHaar β) ∈
      principalSeriesSubmodule negativeParameter := by
  exact ⟨positive_intertwiner_covariance β f,
    positive_intertwiner_openCoordinate_contDiff β f,
    positive_intertwiner_infinityCoordinate_contDiff β f⟩

end DedekindZetaZeroFree.KPCplxHarmonicIntertwinerSpectrum

end

section
namespace DedekindZetaZeroFree.KPCplxHarmonicIntertwinerSpectrum
open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts MeasureTheory
open scoped BigOperators NNReal

theorem positive_intertwiner_seminorm_bounds (β : ℂˣ)
    (T : PrincipalSeries positiveParameter →ₗ[ℂ] PrincipalSeries negativeParameter)
    (hT : ∀ (f : PrincipalSeries positiveParameter) (g : ComplexGL2),
      T f g = ∫ x : ℂ, f (weyl * upperUnipotent x * g) ∂characterHaar β) :
    Seminorm.IsBounded (chartSeminorm positiveParameter)
      (chartSeminorm negativeParameter) T := by
  exact linearMap_isBounded_of_two_chart_derivative_bounds
    positiveParameter negativeParameter T
    (positive_intertwiner_open_chart_bounds β T hT)
    (positive_intertwiner_infinity_chart_bounds β T hT)

theorem positive_intertwiner_continuous (β : ℂˣ)
    (T : PrincipalSeries positiveParameter →ₗ[ℂ] PrincipalSeries negativeParameter)
    (hT : ∀ (f : PrincipalSeries positiveParameter) (g : ComplexGL2),
      T f g = ∫ x : ℂ, f (weyl * upperUnipotent x * g) ∂characterHaar β) :
    Continuous T := by
  have hp : WithSeminorms (chartSeminorm positiveParameter) := ⟨rfl⟩
  have hq : WithSeminorms (chartSeminorm negativeParameter) := ⟨rfl⟩
  exact WithSeminorms.continuous_of_isBounded hp hq T
    (positive_intertwiner_seminorm_bounds β T hT)

end DedekindZetaZeroFree.KPCplxHarmonicIntertwinerSpectrum

end

section

namespace DedekindZetaZeroFree.KPCplxIntertwinerEigenvalues

open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts MeasureTheory
open scoped BigOperators

noncomputable def compactSphereCoordinate (k : ComplexSU2) : Fin 3 → ℂ :=
  let m : Matrix (Fin 2) (Fin 2) ℂ := k
  ![(2 * (m 1 0 * star (m 1 1)).re : ℝ),
    (2 * (m 1 0 * star (m 1 1)).im : ℝ),
    (‖m 1 0‖ ^ 2 - ‖m 1 1‖ ^ 2 : ℝ)]

noncomputable def polynomialLaplacian :
    MvPolynomial (Fin 3) ℂ →ₗ[ℂ] MvPolynomial (Fin 3) ℂ :=
  ∑ i : Fin 3, (MvPolynomial.pderiv i).toLinearMap.comp
    (MvPolynomial.pderiv i).toLinearMap

noncomputable def harmonicPolynomials (ℓ : ℕ) : Submodule ℂ (MvPolynomial (Fin 3) ℂ) :=
  MvPolynomial.homogeneousSubmodule (Fin 3) ℂ ℓ ⊓ polynomialLaplacian.ker

noncomputable def compactRestriction (s : ℝ) : PrincipalSeries s →ₗ[ℂ] (ComplexSU2 → ℂ) where
  toFun f k := f (complexSU2Embedding k)
  map_add' f h := rfl
  map_smul' c f := rfl

noncomputable def polynomialCompactRestriction :
    MvPolynomial (Fin 3) ℂ →ₗ[ℂ] (ComplexSU2 → ℂ) where
  toFun p k := MvPolynomial.eval (compactSphereCoordinate k) p
  map_add' p q := by ext k; simp
  map_smul' c p := by ext k; simp

noncomputable def harmonicKType (s : ℝ) (ℓ : ℕ) : Submodule ℂ (PrincipalSeries s) :=
  ((harmonicPolynomials ℓ).map polynomialCompactRestriction).comap (compactRestriction s)

def IsKInvariant (s : ℝ) (U : Submodule ℂ (PrincipalSeries s)) : Prop :=
  ∀ (k : compactSubgroup) (f : PrincipalSeries s), f ∈ U → KPCplxPrincipalSeriesCharts.pi s k f ∈ U

def KEquivalent (s : ℝ) (U V : Submodule ℂ (PrincipalSeries s)) : Prop :=
  ∃ e : U ≃ₗ[ℂ] V, ∀ (k : compactSubgroup) (u v : U),
    (v : PrincipalSeries s) = KPCplxPrincipalSeriesCharts.pi s k u →
      (e v : PrincipalSeries s) = KPCplxPrincipalSeriesCharts.pi s k (e u)

theorem harmonicKType_multiplicity_one (s : ℝ) (ℓ : ℕ) :
    IsKInvariant s (harmonicKType s ℓ) ∧
    Module.finrank ℂ (harmonicKType s ℓ) = 2 * ℓ + 1 ∧
    (∀ U : Submodule ℂ (PrincipalSeries s), U ≤ harmonicKType s ℓ →
      IsKInvariant s U → U = ⊥ ∨ U = harmonicKType s ℓ) ∧
    (∀ U : Submodule ℂ (PrincipalSeries s), IsKInvariant s U →
      KEquivalent s U (harmonicKType s ℓ) → U = harmonicKType s ℓ) := by
  have hs := KPCplxHarmonicIntertwinerSpectrum.harmonicKType_structure s ℓ
  refine ⟨hs.1, hs.2.1, hs.2.2, ?_⟩
  intro U hU he
  exact KPCplxHarmonicIntertwinerSpectrum.harmonicKType_unique_copy s ℓ U hU he

noncomputable def intertwinerIntegral (β : ℂˣ) (f : PrincipalSeries positiveParameter)
    (g : ComplexGL2) : ℂ :=
  ∫ x : ℂ, f (weyl * upperUnipotent x * g) ∂characterHaar β

theorem intertwinerIntegral_exists (β : ℂˣ) (f : PrincipalSeries positiveParameter) :
    (∀ g : ComplexGL2, Integrable
      (fun x : ℂ => f (weyl * upperUnipotent x * g)) (characterHaar β)) ∧
    intertwinerIntegral β f ∈ principalSeriesSubmodule negativeParameter := by
  exact ⟨fun g => KPCplxHarmonicIntertwinerSpectrum.positive_intertwiner_integrable β f g,
    KPCplxHarmonicIntertwinerSpectrum.positive_intertwiner_section β f⟩

noncomputable def intertwinerLinearMap (β : ℂˣ) :
    PrincipalSeries positiveParameter →ₗ[ℂ] PrincipalSeries negativeParameter where
  toFun f := ⟨intertwinerIntegral β f, (intertwinerIntegral_exists β f).2⟩
  map_add' f h := by
    apply Subtype.ext
    funext g
    exact integral_add ((intertwinerIntegral_exists β f).1 g)
      ((intertwinerIntegral_exists β h).1 g)
  map_smul' c f := by
    apply Subtype.ext
    funext g
    exact integral_smul c (fun x : ℂ => f (weyl * upperUnipotent x * g))

theorem intertwinerLinearMap_continuous (β : ℂˣ) :
    Continuous (intertwinerLinearMap β) := by
  exact KPCplxHarmonicIntertwinerSpectrum.positive_intertwiner_continuous β
    (intertwinerLinearMap β) (fun _ _ => rfl)

noncomputable def standardIntertwiner (β : ℂˣ) :
    PrincipalSeries positiveParameter →L[ℂ] PrincipalSeries negativeParameter :=
  ⟨intertwinerLinearMap β, intertwinerLinearMap_continuous β⟩

theorem standardIntertwiner_apply (β : ℂˣ) (f : PrincipalSeries positiveParameter)
    (g : ComplexGL2) :
    standardIntertwiner β f g =
      ∫ x : ℂ, f (weyl * upperUnipotent x * g) ∂characterHaar β := rfl

theorem standardIntertwiner_equivariant (β : ℂˣ) (g : ComplexPGL2)
    (f : PrincipalSeries positiveParameter) :
    standardIntertwiner β (KPCplxPrincipalSeriesCharts.pi positiveParameter g f) =
      KPCplxPrincipalSeriesCharts.pi negativeParameter g (standardIntertwiner β f) := by
  induction g using Quotient.inductionOn with
  | h g =>
    change standardIntertwiner β (KPCplxPrincipalSeriesCharts.pi positiveParameter (Matrix.ProjGenLinGroup.mk g) f) =
      KPCplxPrincipalSeriesCharts.pi negativeParameter (Matrix.ProjGenLinGroup.mk g) (standardIntertwiner β f)
    rw [pi_mk, pi_mk]
    apply Subtype.ext
    funext h
    change (∫ x : ℂ, f ((weyl * upperUnipotent x * h) * g) ∂characterHaar β) =
      ∫ x : ℂ, f (weyl * upperUnipotent x * (h * g)) ∂characterHaar β
    simp only [mul_assoc]

noncomputable def eigenvalue (β : ℂˣ) (ℓ : ℕ) : ℝ :=
  (3 * characterScale β / 2) *
    ∏ j ∈ Finset.Icc 1 ℓ, (((j : ℝ) - 1 / 3) / ((j : ℝ) + 1 / 3))

lemma su2_matrix (a b : ℂ) (h : Complex.normSq a + Complex.normSq b = 1) :
    (!![star b, -star a; a, b] : Matrix (Fin 2) (Fin 2) ℂ) ∈ ComplexSU2 := by
  have hc : a * star a + b * star b = 1 := by
    rw [show a * star a = (Complex.normSq a : ℂ) from Complex.mul_conj a,
      show b * star b = (Complex.normSq b : ℂ) from Complex.mul_conj b,
      ← Complex.ofReal_add, h, Complex.ofReal_one]
  change a * (starRingEnd ℂ) a + b * (starRingEnd ℂ) b = 1 at hc
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]
    · convert hc using 1 <;> ring
    · ring
    · ring
    · exact hc
  · simp [Matrix.det_fin_two]
    convert hc using 1 <;> ring
noncomputable def openSU2 (x : ℂ) : ComplexSU2 := by
  let r : ℝ := Real.sqrt (1 + Complex.normSq x)
  have hn := Complex.normSq_nonneg x
  have hr : r ^ 2 = 1 + Complex.normSq x := Real.sq_sqrt (by linarith)
  refine ⟨!![(star x) / r, -(1 / r); 1 / r, x / r], ?_⟩
  convert su2_matrix (1 / (r : ℂ)) (x / (r : ℂ)) ?_ using 1
  · simp [map_div₀]
  · simp only [Complex.normSq_div, Complex.normSq_one, Complex.normSq_ofReal]
    rw [← pow_two, hr]
    field_simp [show 1 + Complex.normSq x ≠ 0 by linarith]

private lemma openSU2_factor (x : ℂ) :
    ∃ (a d : ℂˣ) (b : ℂ), weyl * upperUnipotent x =
      upperTriangular a d b * complexSU2Embedding (openSU2 x) := by
  let r : ℝ := Real.sqrt (1 + Complex.normSq x)
  have hn := Complex.normSq_nonneg x
  have hrpos : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hn := Complex.normSq_nonneg x
  have hr : r ^ 2 = 1 + Complex.normSq x := Real.sq_sqrt (by linarith)
  have hrne : (r : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hrpos
  have hrc : (r : ℂ) ^ 2 = 1 + x * (starRingEnd ℂ) x := by
    rw [Complex.mul_conj, ← Complex.ofReal_one, ← Complex.ofReal_add, ← hr,
      Complex.ofReal_pow]
  refine ⟨Units.mk0 (-(1 / (r : ℂ))) (by simp [hrne]),
    Units.mk0 (r : ℂ) hrne, (star x) / r, ?_⟩
  apply Units.ext
  change (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) * !![1, x; 0, 1] =
    !![-(1 / (r : ℂ)), star x / r; 0, (r : ℂ)] *
      !![star x / r, -(1 / (r : ℂ)); 1 / (r : ℂ), x / r]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  · field_simp
    ring
  · change (1 : ℂ) = (r : ℂ)⁻¹ * (r : ℂ)⁻¹ + (starRingEnd ℂ) x / r * (x / r)
    field_simp
    linear_combination hrc
  · change (1 : ℂ) = (r : ℂ) * (r : ℂ)⁻¹
    simp [hrne]
  · change x = (r : ℂ) * (x / r)
    field_simp

theorem compactRestriction_injective (s : ℝ) : Function.Injective (compactRestriction s) := by
  intro f h hfh
  apply openCoordinate_injective s
  funext x
  obtain ⟨a, d, b, hx⟩ := openSU2_factor x
  change f (weyl * upperUnipotent x) = h (weyl * upperUnipotent x)
  rw [hx, f.property.1, h.property.1]
  congr 1
  exact congrFun hfh (openSU2 x)
private lemma spherical_compact (s : ℝ) (k : ComplexSU2) :
    sphericalSection s (complexSU2Embedding k) = 1 := by
  have hd := (Matrix.mem_specialUnitaryGroup_iff.mp k.property).2
  have hrow := congrArg (fun B : Matrix (Fin 2) (Fin 2) ℂ => (B 1 1).re)
    (Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp k.property).1)
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply,
    Matrix.one_apply_eq] at hrow
  change (((k : Matrix (Fin 2) (Fin 2) ℂ) 1 0 *
    (starRingEnd ℂ) ((k : Matrix (Fin 2) (Fin 2) ℂ) 1 0)) +
    ((k : Matrix (Fin 2) (Fin 2) ℂ) 1 1 *
    (starRingEnd ℂ) ((k : Matrix (Fin 2) (Fin 2) ℂ) 1 1))).re = 1 at hrow
  simp only [Complex.mul_conj', Complex.add_re, ← Complex.ofReal_pow,
    Complex.ofReal_re] at hrow
  change (Real.rpow (‖(k : Matrix (Fin 2) (Fin 2) ℂ).det‖ /
    (‖(k : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖ ^ 2 +
      ‖(k : Matrix (Fin 2) (Fin 2) ℂ) 1 1‖ ^ 2)) (1 + 2 * s) : ℂ) = 1
  rw [hd, hrow]
  simp

lemma inductionWeight_product (s u : ℝ) (a d : ℂˣ) :
    inductionWeight s a d * inductionWeight u a d = inductionWeight (s + u + 1 / 2) a d := by
  have hn : 0 < complexAbs ((a : ℂ) / (d : ℂ)) := by
    unfold complexAbs
    exact pow_pos (norm_pos_iff.mpr (div_ne_zero a.ne_zero d.ne_zero)) _
  unfold inductionWeight
  rw [show 1 / 2 + (s + u + 1 / 2) = (1 / 2 + s) + (1 / 2 + u) by ring]
  exact (Real.rpow_add hn (1 / 2 + s) (1 / 2 + u)).symm

noncomputable def changeParameter (s t : ℝ) (f : PrincipalSeries s) : PrincipalSeries t := by
  let h := sphericalSection (t - s - 1 / 2)
  refine ⟨fun g => f g * h g, ?_⟩
  change HasCovariance t (fun g => f g * h g) ∧ _ ∧ _
  refine ⟨?_, ?_, ?_⟩
  · intro a d b g
    dsimp only
    rw [f.property.1, h.property.1]
    have hw := inductionWeight_product s (t - s - 1 / 2) a d
    have he : s + (t - s - 1 / 2) + 1 / 2 = t := by ring
    rw [he] at hw
    push_cast
    rw [← hw]
    push_cast
    ring
  · exact f.property.2.1.mul h.property.2.1
  · exact f.property.2.2.mul h.property.2.2

private lemma changeParameter_restriction (s t : ℝ) (f : PrincipalSeries s) :
    compactRestriction t (changeParameter s t f) = compactRestriction s f := by
  ext k
  change f (complexSU2Embedding k) * sphericalSection _ (complexSU2Embedding k) = _
  rw [spherical_compact, mul_one]
  rfl

theorem harmonicKType_compact_identification (s t : ℝ) (ℓ : ℕ) :
    Function.Injective (compactRestriction s) ∧
    (harmonicKType s ℓ).map (compactRestriction s) =
      (harmonicKType t ℓ).map (compactRestriction t) := by
  refine ⟨compactRestriction_injective s, ?_⟩
  apply le_antisymm
  · rintro u ⟨f, hf, rfl⟩
    refine ⟨changeParameter s t f, ?_, changeParameter_restriction s t f⟩
    change compactRestriction t (changeParameter s t f) ∈ (harmonicPolynomials ℓ).map polynomialCompactRestriction
    rw [changeParameter_restriction]
    exact hf
  · rintro u ⟨f, hf, rfl⟩
    refine ⟨changeParameter t s f, ?_, changeParameter_restriction t s f⟩
    change compactRestriction s (changeParameter t s f) ∈ (harmonicPolynomials ℓ).map polynomialCompactRestriction
    rw [changeParameter_restriction]
    exact hf

theorem standardIntertwiner_harmonic_eigenvalue (β : ℂˣ) (ℓ : ℕ)
    (f : PrincipalSeries positiveParameter) (hf : f ∈ harmonicKType positiveParameter ℓ) :
    standardIntertwiner β f ∈ harmonicKType negativeParameter ℓ ∧
    compactRestriction negativeParameter (standardIntertwiner β f) =
      (eigenvalue β ℓ : ℂ) • compactRestriction positiveParameter f := by
  have hcompact : compactRestriction positiveParameter f ∈
      (harmonicPolynomials ℓ).map polynomialCompactRestriction := hf
  obtain ⟨p, hp, hpf⟩ := hcompact
  have hscalar : compactRestriction negativeParameter (standardIntertwiner β f) =
      (eigenvalue β ℓ : ℂ) • compactRestriction positiveParameter f := by
    ext k
    change (∫ x : ℂ, f (weyl * upperUnipotent x * complexSU2Embedding k) ∂characterHaar β) =
      (eigenvalue β ℓ : ℂ) * f (complexSU2Embedding k)
    have hfk : ∀ k : ComplexSU2, f (complexSU2Embedding k) =
        MvPolynomial.eval (compactSphereCoordinate k) p :=
      fun k => (congrFun hpf k).symm
    rw [hfk k]
    exact KPCplxHarmonicIntertwinerSpectrum.positive_intertwiner_harmonic_integral
      β ℓ p hp f hfk k
  refine ⟨?_, hscalar⟩
  change compactRestriction negativeParameter (standardIntertwiner β f) ∈
    (harmonicPolynomials ℓ).map polynomialCompactRestriction
  rw [hscalar]
  exact Submodule.smul_mem _ _ hf

private lemma characterScale_pos' (β : ℂˣ) : 0 < characterScale β := by
  rw [characterScale]
  exact norm_pos_iff.mpr (Units.ne_zero β)

private lemma eigenvalue_pos (β : ℂˣ) (ℓ : ℕ) : 0 < eigenvalue β ℓ := by
  have hc := characterScale_pos' β
  rw [eigenvalue]
  apply mul_pos
  · positivity
  · apply Finset.prod_pos
    intro j hj
    have hj1 : (1:ℝ) ≤ (j:ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
    apply div_pos <;> linarith

theorem eigenvalue_zero (β : ℂˣ) :
    eigenvalue β 0 = 3 * characterScale β / 2 ∧ 0 < eigenvalue β 0 := by
  constructor
  · rw [eigenvalue]; simp
  · exact eigenvalue_pos β 0

theorem eigenvalue_ne_zero (β : ℂˣ) (ℓ : ℕ) : eigenvalue β ℓ ≠ 0 :=
  ne_of_gt (eigenvalue_pos β ℓ)

private lemma one_harmonic : (1 : MvPolynomial (Fin 3) ℂ) ∈ harmonicPolynomials 0 := by
  constructor
  · exact MvPolynomial.isHomogeneous_one (Fin 3) ℂ
  · simp [LinearMap.mem_ker, polynomialLaplacian, LinearMap.sum_apply,
      LinearMap.comp_apply]

private lemma spherical_harmonic_zero (s : ℝ) :
    sphericalSection s ∈ harmonicKType s 0 := by
  change compactRestriction s (sphericalSection s) ∈
    (harmonicPolynomials 0).map polynomialCompactRestriction
  refine ⟨1, one_harmonic, ?_⟩
  ext k
  change MvPolynomial.eval (compactSphereCoordinate k) 1 =
    sphericalSection s (complexSU2Embedding k)
  rw [spherical_compact]; simp

theorem standardIntertwiner_spherical (β : ℂˣ) :
    standardIntertwiner β (sphericalSection positiveParameter) =
      (3 * characterScale β / 2 : ℂ) • sphericalSection negativeParameter := by
  apply (harmonicKType_compact_identification negativeParameter negativeParameter 0).1
  rw [map_smul]
  have he := (standardIntertwiner_harmonic_eigenvalue β 0
    (sphericalSection positiveParameter) (spherical_harmonic_zero positiveParameter)).2
  rw [(eigenvalue_zero β).1] at he
  rw [he]
  congr 1
  · push_cast; rfl
  · funext k
    exact (spherical_compact positiveParameter k).trans (spherical_compact negativeParameter k).symm

end DedekindZetaZeroFree.KPCplxIntertwinerEigenvalues

end

section

namespace DedekindZetaZeroFree.KPCplxIntertwinerEigenvalues

open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts MeasureTheory
open scoped BigOperators

theorem harmonicKType_zero_scalar (s : ℝ) (f : PrincipalSeries s) (hf : f ∈ harmonicKType s 0) :
    f = (f 1) • sphericalSection s := by
  obtain ⟨p, hp, he⟩ := hf
  have hp0 : p.IsHomogeneous 0 := hp.1
  have hc : p = MvPolynomial.C (p.coeff 0) := by
    rw [← MvPolynomial.homogeneousComponent_zero p]
    exact (MvPolynomial.homogeneousComponent_eq_self hp0).symm
  apply compactRestriction_injective s
  ext k
  have hek := congrFun he k
  change MvPolynomial.eval (compactSphereCoordinate k) p = f (complexSU2Embedding k) at hek
  rw [hc, MvPolynomial.eval_C] at hek
  have hek1 := congrFun he 1
  change MvPolynomial.eval (compactSphereCoordinate 1) p = f (complexSU2Embedding 1) at hek1
  rw [hc, MvPolynomial.eval_C, map_one] at hek1
  change f (complexSU2Embedding k) = f 1 * sphericalSection s (complexSU2Embedding k)
  rw [← hek, ← hek1]
  rw [spherical_compact, mul_one]

theorem harmonicKType_zero_eq_span (s : ℝ) :
    harmonicKType s 0 = Submodule.span ℂ {sphericalSection s} := by
  apply le_antisymm
  · intro f hf
    rw [harmonicKType_zero_scalar s f hf]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · apply Submodule.span_le.mpr
    intro f hf
    obtain rfl := Set.mem_singleton_iff.mp hf
    change compactRestriction s (sphericalSection s) ∈
      (harmonicPolynomials 0).map polynomialCompactRestriction
    refine ⟨1, ?_, ?_⟩
    · constructor
      · exact MvPolynomial.isHomogeneous_one (Fin 3) ℂ
      · simp [LinearMap.mem_ker, polynomialLaplacian, LinearMap.sum_apply,
          LinearMap.comp_apply]
    · ext k
      change MvPolynomial.eval (compactSphereCoordinate k) 1 =
        sphericalSection s (complexSU2Embedding k)
      rw [spherical_compact]; simp

end DedekindZetaZeroFree.KPCplxIntertwinerEigenvalues

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.Complex.CoordinateBoosts
section







noncomputable section
namespace DedekindZetaZeroFree.KPCplxLoweringCoordinateBoost
open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts KPCplxIntertwinerEigenvalues
open MvPolynomial
open scoped Matrix Matrix.Norms.Elementwise BigOperators
namespace Geometry
def noncompactMatrix (j : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / (Real.sqrt 2 : ℂ)) •
    (![!![1, 0; 0, -1], !![0, 1; 1, 0],
      !![0, Complex.I; -Complex.I, 0]] j)

def compactMatrix (j : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  Complex.I • noncompactMatrix j

abbrev LocalBasis := Bool × Fin 3

def cartanMatrix (b : LocalBasis) : Matrix (Fin 2) (Fin 2) ℂ :=
  if b.1 then compactMatrix b.2 else noncompactMatrix b.2

open scoped Matrix.Norms.Operator in
def matrixExponential (M : Matrix (Fin 2) (Fin 2) ℂ) : ComplexGL2 :=
  (NormedSpace.isUnit_exp M).unit
def rawRowNormSq (m : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  ‖m 1 0‖ ^ 2 + ‖m 1 1‖ ^ 2

def rawNormalizedSphereCoordinate (m : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin 3) : ℂ :=
  (![ (2 * (m 1 0 * star (m 1 1)).re : ℝ),
    (2 * (m 1 0 * star (m 1 1)).im : ℝ),
    (‖m 1 0‖ ^ 2 - ‖m 1 1‖ ^ 2 : ℝ)] i : ℂ) / (rawRowNormSq m : ℂ)

def rawNoncompactPath (j : Fin 3) (k : ComplexSU2) (t : ℝ) : ComplexGL2 :=
  complexSU2Embedding k *
    matrixExponential ((t : ℂ) • cartanMatrix (false, j))

def rawAxis (j : Fin 3) : Fin 3 := ![2, 0, 1] j

def rawCoefficient (j : Fin 3) : ℂ :=
  ![(Real.sqrt 2 : ℂ), (Real.sqrt 2 : ℂ), -(Real.sqrt 2 : ℂ)] j

theorem rawRowNormSq_pos (g : ComplexGL2) : 0 < rawRowNormSq g := by
  have hn : 0 ≤ rawRowNormSq g := by unfold rawRowNormSq; positivity
  by_contra hp
  have hz : rawRowNormSq g = 0 := le_antisymm (le_of_not_gt hp) hn
  have h0 : (g : (Matrix (Fin 2) (Fin 2) ℂ)) 1 0 = 0 := by
    have : ‖(g : (Matrix (Fin 2) (Fin 2) ℂ)) 1 0‖ ^ 2 = 0 := by
      unfold rawRowNormSq at hz; nlinarith [sq_nonneg ‖(g : (Matrix (Fin 2) (Fin 2) ℂ)) 1 1‖]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
  have h1 : (g : (Matrix (Fin 2) (Fin 2) ℂ)) 1 1 = 0 := by
    have : ‖(g : (Matrix (Fin 2) (Fin 2) ℂ)) 1 1‖ ^ 2 = 0 := by
      unfold rawRowNormSq at hz; nlinarith [sq_nonneg ‖(g : (Matrix (Fin 2) (Fin 2) ℂ)) 1 0‖]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
  have hd := Matrix.GeneralLinearGroup.det_ne_zero g
  exact hd (by simp [Matrix.det_fin_two, h0, h1])
def liftRowSU2 (a b : ℂ) (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) : ComplexSU2 :=
  ⟨!![star b, -star a; a, b], by
    have h' : ‖b‖ ^ 2 + ‖a‖ ^ 2 = 1 := by linarith
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply,
          Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
          ← Complex.ofReal_add, h, h', mul_comm]
    · simp [Matrix.det_fin_two, Complex.star_def, Complex.mul_conj',
        mul_comm, ← Complex.ofReal_pow, ← Complex.ofReal_add, h, h']⟩
def liftSU2 (g : ComplexGL2) : ComplexSU2 :=
  liftRowSU2 ((g : (Matrix (Fin 2) (Fin 2) ℂ)) 1 0 / Real.sqrt (rawRowNormSq g))
    ((g : (Matrix (Fin 2) (Fin 2) ℂ)) 1 1 / Real.sqrt (rawRowNormSq g)) (by
      have hp := rawRowNormSq_pos g
      simp only [norm_div, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow]
      rw [Real.sq_sqrt hp.le, ← add_div]
      exact div_self hp.ne')
private theorem liftSU2_coordinate (g : ComplexGL2) :
    compactSphereCoordinate (liftSU2 g) = rawNormalizedSphereCoordinate g := by
  have hp := rawRowNormSq_pos g
  have hr : (Real.sqrt (rawRowNormSq g) : ℂ) ^ 2 = (rawRowNormSq g : ℂ) := by
    exact_mod_cast Real.sq_sqrt hp.le
  ext i
  fin_cases i <;>
    simp [compactSphereCoordinate, rawNormalizedSphereCoordinate, liftSU2,
      liftRowSU2, map_div₀, Complex.star_def, Complex.mul_re, Complex.mul_im, norm_div,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt hp.le]
  all_goals push_cast
  all_goals field_simp [Complex.ofReal_ne_zero.mpr hp.ne', Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne']
  all_goals rw [hr]
  all_goals ring

open scoped Matrix.Norms.Operator in
private theorem exp_components (M : Matrix (Fin 2) (Fin 2) ℂ) (t : ℝ) (i j : Fin 2) :
    HasDerivAt (fun u : ℝ => (NormedSpace.exp ((u : ℂ) • M)) i j)
      ((NormedSpace.exp ((t : ℂ) • M) * M) i j) t := by
  have h := ((hasDerivAt_exp_smul_const (𝕂 := ℂ) M (t : ℂ)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt (f := fun u : ℝ => (u : ℂ)) t Complex.ofRealCLM.hasDerivAt
  have hi := (ContinuousLinearMap.proj i : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] Fin 2 → ℂ).hasFDerivAt.comp_hasDerivAt t h
  have hj := (ContinuousLinearMap.proj j : (Fin 2 → ℂ) →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt t hi
  change HasDerivAt (fun u : ℝ => NormedSpace.exp ((u : ℂ) • M) i j)
    (((ContinuousLinearMap.restrictScalars ℝ (ContinuousLinearMap.toSpanSingleton ℂ
      (NormedSpace.exp ((t : ℂ) • M) * M))) 1) i j) t at hj
  simpa using hj
open scoped Matrix.Norms.Operator in
private theorem pauli_exp_det (j : Fin 3) (t : ℝ) :
    (NormedSpace.exp ((t : ℂ) • noncompactMatrix j)).det = 1 := by
  let m := fun u : ℝ => NormedSpace.exp ((u : ℂ) • noncompactMatrix j)
  have hd : ∀ u, HasDerivAt (fun u => (m u).det) 0 u := by
    intro u
    have h := ((exp_components (noncompactMatrix j) u 0 0).mul
      (exp_components (noncompactMatrix j) u 1 1)).sub
      ((exp_components (noncompactMatrix j) u 0 1).mul
      (exp_components (noncompactMatrix j) u 1 0))
    convert h using 1
    · funext u; simp [m, Matrix.det_fin_two]
    · fin_cases j <;> simp [noncompactMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hc := is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt) (fun u => (hd u).deriv) t 0
  simpa [m] using hc

open KPCplxPrincipalSeriesCharts
private theorem lift_section (g : ComplexGL2) (hdet : (g : Matrix (Fin 2) (Fin 2) ℂ).det = 1)
    (s : ℝ) (f : KPCplxPrincipalSeriesCharts.PrincipalSeries s) :
    f g = ((rawRowNormSq g).rpow (-(1 + 2 * s)) : ℂ) * f (complexSU2Embedding (liftSU2 g)) := by
  let r : ℝ := Real.sqrt (rawRowNormSq g)
  have hr : 0 < r := Real.sqrt_pos.mpr (rawRowNormSq_pos g)
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hr2 : (r : ℂ)^2 = (g : (Matrix (Fin 2) (Fin 2) ℂ)) 1 0 * star ((g : (Matrix (Fin 2) (Fin 2) ℂ)) 1 0) +
      (g : (Matrix (Fin 2) (Fin 2) ℂ)) 1 1 * star ((g : (Matrix (Fin 2) (Fin 2) ℂ)) 1 1) := by
    simp only [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_add]
    congr 1
    exact Real.sq_sqrt (rawRowNormSq_pos g).le
  let d : ℂˣ := Units.mk0 (r : ℂ) hrc
  let a : ℂˣ := Matrix.GeneralLinearGroup.det g / d
  let b := ((g : (Matrix (Fin 2) (Fin 2) ℂ)) 0 0 * star ((g : (Matrix (Fin 2) (Fin 2) ℂ)) 1 0) + (g : (Matrix (Fin 2) (Fin 2) ℂ)) 0 1 * star ((g : (Matrix (Fin 2) (Fin 2) ℂ)) 1 1)) / r
  have hf : g = upperTriangular a d b * complexSU2Embedding (liftSU2 g) := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    change (g : (Matrix (Fin 2) (Fin 2) ℂ)) i j = ((!![(a : ℂ), b; 0, (d : ℂ)] : (Matrix (Fin 2) (Fin 2) ℂ)) * (liftSU2 g : (Matrix (Fin 2) (Fin 2) ℂ))) i j
    fin_cases i <;> fin_cases j <;>
      simp [liftSU2, liftRowSU2,
        Matrix.mul_apply, Fin.sum_univ_two, a, d, b,
        Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, map_div₀, r]
    all_goals rw [show Real.sqrt (rawRowNormSq g) = r from rfl]
    all_goals field_simp [hrc]
    all_goals simp only [Complex.star_def] at hr2
    · linear_combination (g : (Matrix (Fin 2) (Fin 2) ℂ)) 0 0 * hr2
    · linear_combination (g : (Matrix (Fin 2) (Fin 2) ℂ)) 0 1 * hr2
  calc
    f g = (inductionWeight s a d : ℂ) * f (complexSU2Embedding (liftSU2 g)) := by
      conv_lhs => rw [hf, f.property.1]
    _ = _ := ?_
  congr 1
  apply congrArg Complex.ofReal
  unfold inductionWeight complexAbs
  have ha : (a : ℂ) = 1 / (r : ℂ) := by
    simp [a, d, Matrix.GeneralLinearGroup.val_det_apply, hdet]
  rw [ha]
  simp only [d, Units.val_mk0, norm_div, norm_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hr]
  have hr2 : r ^ 2 = rawRowNormSq g := Real.sq_sqrt (rawRowNormSq_pos g).le
  rw [div_div, ← pow_two, hr2]
  change ((1 / rawRowNormSq g) ^ 2) ^ (1 / 2 + s) = (rawRowNormSq g) ^ (-(1 + 2 * s))
  rw [← Real.rpow_natCast_mul (one_div_nonneg.mpr (rawRowNormSq_pos g).le) 2]
  simp only [one_div]
  rw [← Real.rpow_neg_eq_inv_rpow]
  congr 1
  ring

private theorem actual_noncompact_normalized_compact_lift (j : Fin 3) (k : ComplexSU2) :
    ∃ c : ℝ → ComplexSU2,
      c 0 = k ∧
      (∀ t i, compactSphereCoordinate (c t) i =
        rawNormalizedSphereCoordinate (rawNoncompactPath j k t) i) ∧
      (∀ (s : ℝ) (f : KPCplxPrincipalSeriesCharts.PrincipalSeries s) (t : ℝ),
        f (rawNoncompactPath j k t) =
          ((rawRowNormSq (rawNoncompactPath j k t)).rpow (-(1 + 2 * s)) : ℂ) *
            f (complexSU2Embedding (c t))) := by
  have hzero : rawNoncompactPath j k 0 = complexSU2Embedding k := by
    apply Units.ext
    change (k : Matrix (Fin 2) (Fin 2) ℂ) *
      NormedSpace.exp (((0 : ℝ) : ℂ) • cartanMatrix (false, j)) = _
    simp only [Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero, mul_one]
    rfl
  have hnorm : rawRowNormSq (complexSU2Embedding k) = 1 := by
    have h := (Matrix.mem_specialUnitaryGroup_iff.mp k.property).1
    rw [Matrix.mem_unitaryGroup_iff] at h
    have hh := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℂ => (m 1 1).re) h
    simpa [rawRowNormSq, complexSU2Embedding, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.star_apply, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow] using hh
  refine ⟨fun t => if t = 0 then k else liftSU2 (rawNoncompactPath j k t), by simp, ?_, ?_⟩
  · intro t i
    dsimp only
    split_ifs with ht
    · subst t
      rw [hzero]
      simp only [rawNormalizedSphereCoordinate, hnorm, Complex.ofReal_one, div_one]
      fin_cases i <;> rfl
    · exact congrFun (liftSU2_coordinate (rawNoncompactPath j k t)) i
  · intro s f t
    dsimp only
    split_ifs with ht
    · subst t
      rw [hzero, hnorm]
      change f (complexSU2Embedding k) = (((1 : ℝ) ^ (-(1 + 2 * s)) : ℝ) : ℂ) * f (complexSU2Embedding k)
      simp
    · apply lift_section
      change ((k : Matrix (Fin 2) (Fin 2) ℂ) *
        NormedSpace.exp ((t : ℂ) • cartanMatrix (false, j))).det = 1
      rw [Matrix.det_mul, (Matrix.mem_specialUnitaryGroup_iff.mp k.property).2, one_mul]
      exact pauli_exp_det j t

private theorem polynomial_profile_curve_derivative
    (A : Fin 3 → MvPolynomial (Fin 3) ℂ) (x : Fin 3 → ℂ)
    (c : ℝ → Fin 3 → ℂ) (hc : c 0 = x)
    (hd : ∀ i, HasDerivAt (fun t => c t i) (MvPolynomial.eval x (A i)) 0)
    (p : MvPolynomial (Fin 3) ℂ) :
    HasDerivAt (fun t => MvPolynomial.eval (c t) p)
      (MvPolynomial.eval x (∑ i : Fin 3, A i * MvPolynomial.pderiv i p)) 0 := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const (0 : ℝ) a
  | add p q hp hq =>
    convert hp.add hq using 1
    · simp only [map_add]; rfl
    · simp only [map_add, mul_add, Finset.sum_add_distrib]
  | mul_X p i hp =>
    convert hp.mul (hd i) using 1
    · simp only [map_mul, MvPolynomial.eval_X]; rfl
    · simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, map_add,
        map_mul, MvPolynomial.eval_X, Finset.mul_sum, Finset.sum_mul, mul_add,
        Finset.sum_add_distrib, hc]
      simp only [map_sum, map_mul, MvPolynomial.eval_X, Pi.single_apply,
        apply_ite, map_one, map_zero, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [Finset.sum_mul]
      simp only [mul_comm, mul_left_comm, mul_assoc, add_comm]

def noncompactAxis (j : Fin 3) : Fin 3 := ![2, 0, 1] j

def noncompactCoefficient (j : Fin 3) : ℂ :=
  ![(Real.sqrt 2 : ℂ), (Real.sqrt 2 : ℂ), -(Real.sqrt 2 : ℂ)] j

def noncompactVectorPolynomial (j i : Fin 3) : MvPolynomial (Fin 3) ℂ :=
  MvPolynomial.C (noncompactCoefficient j) *
    (MvPolynomial.C (if i = noncompactAxis j then 1 else 0) -
      MvPolynomial.X (noncompactAxis j) * MvPolynomial.X i)

def noncompactWeightPolynomial (s : ℝ) (j : Fin 3) : MvPolynomial (Fin 3) ℂ :=
  MvPolynomial.C (-noncompactCoefficient j * (1 + 2 * (s : ℂ))) *
    MvPolynomial.X (noncompactAxis j)

private theorem weighted_polynomial_profile_curve_derivative
    (A : Fin 3 → MvPolynomial (Fin 3) ℂ) (B : MvPolynomial (Fin 3) ℂ)
    (x : Fin 3 → ℂ) (c : ℝ → Fin 3 → ℂ) (hc : c 0 = x)
    (hd : ∀ i, HasDerivAt (fun t => c t i) (MvPolynomial.eval x (A i)) 0)
    (w : ℝ → ℂ) (hw : w 0 = 1)
    (hwd : HasDerivAt w (MvPolynomial.eval x B) 0)
    (p : MvPolynomial (Fin 3) ℂ) :
    HasDerivAt (fun t => w t * MvPolynomial.eval (c t) p)
      (MvPolynomial.eval x (B * p + ∑ i : Fin 3, A i * MvPolynomial.pderiv i p)) 0 := by
  convert hwd.mul (polynomial_profile_curve_derivative A x c hc hd p) using 1
  simp only [hw, hc, one_mul, map_add, map_mul]

def normalizedNoncompactRowNormSq (m : (Matrix (Fin 2) (Fin 2) ℂ)) : ℝ := ‖m 1 0‖ ^ 2 + ‖m 1 1‖ ^ 2
def normalizedNoncompactSphereCoordinate (m : (Matrix (Fin 2) (Fin 2) ℂ)) (i : Fin 3) : ℂ :=
  (![ (2 * (m 1 0 * star (m 1 1)).re : ℝ),
    (2 * (m 1 0 * star (m 1 1)).im : ℝ),
    (‖m 1 0‖ ^ 2 - ‖m 1 1‖ ^ 2 : ℝ)] i : ℂ) / (normalizedNoncompactRowNormSq m : ℂ)
private theorem normalizedNoncompactRowNormSq_compact (k : ComplexSU2) : normalizedNoncompactRowNormSq k = 1 := by
  have hrow := congrArg (fun B : (Matrix (Fin 2) (Fin 2) ℂ) => (B 1 1).re)
    (Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp k.property).1)
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply,
    Matrix.one_apply_eq] at hrow
  change (((k : (Matrix (Fin 2) (Fin 2) ℂ)) 1 0 * (starRingEnd ℂ) ((k : (Matrix (Fin 2) (Fin 2) ℂ)) 1 0)) +
    ((k : (Matrix (Fin 2) (Fin 2) ℂ)) 1 1 * (starRingEnd ℂ) ((k : (Matrix (Fin 2) (Fin 2) ℂ)) 1 1))).re = 1 at hrow
  simpa only [normalizedNoncompactRowNormSq, Complex.mul_conj', Complex.add_re, ← Complex.ofReal_pow,
    Complex.ofReal_re] using hrow

private theorem noncompact_hopf_derivative_of_matrix_tangent (j : Fin 3) (k : ComplexSU2) (c : ℝ → (Matrix (Fin 2) (Fin 2) ℂ))
    (hc : c 0 = k)
    (hd : ∀ a b, HasDerivAt (fun t => c t a b) (((k : (Matrix (Fin 2) (Fin 2) ℂ)) * noncompactMatrix j) a b) 0) :
    ∀ i, HasDerivAt (fun t => normalizedNoncompactSphereCoordinate (c t) i)
      (MvPolynomial.eval (compactSphereCoordinate k) (noncompactVectorPolynomial j i)) 0 := by
  have ha := hd 1 0
  have hb := hd 1 1
  have hab := ha.mul hb.star
  have habr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hab
  have habi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hab
  have haar := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (ha.mul ha.star)
  have hbbr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (hb.mul hb.star)
  have hnorm : ∀ z : ℂ, ‖z‖ ^ 2 = (z * star z).re := by
    intro z
    simp [Complex.mul_re, Complex.sq_norm, Complex.normSq_apply, Complex.star_def]
  have hB : HasDerivAt (fun t => normalizedNoncompactRowNormSq (c t))
      (((((k : (Matrix (Fin 2) (Fin 2) ℂ)) * noncompactMatrix j) 1 0) * star ((k : (Matrix (Fin 2) (Fin 2) ℂ)) 1 0) +
        (k : (Matrix (Fin 2) (Fin 2) ℂ)) 1 0 * star (((k : (Matrix (Fin 2) (Fin 2) ℂ)) * noncompactMatrix j) 1 0)).re +
       ((((k : (Matrix (Fin 2) (Fin 2) ℂ)) * noncompactMatrix j) 1 1) * star ((k : (Matrix (Fin 2) (Fin 2) ℂ)) 1 1) +
        (k : (Matrix (Fin 2) (Fin 2) ℂ)) 1 1 * star (((k : (Matrix (Fin 2) (Fin 2) ℂ)) * noncompactMatrix j) 1 1)).re) 0 := by
    convert haar.add hbbr using 1
    · simp [normalizedNoncompactRowNormSq, hnorm, Function.comp_def]; rfl
    · simp [hc]
  have hne : (normalizedNoncompactRowNormSq (c 0) : ℂ) ≠ 0 := by rw [hc, normalizedNoncompactRowNormSq_compact]; simp
  have hr : ((‖(k : (Matrix (Fin 2) (Fin 2) ℂ)) 1 0‖ ^ 2 + ‖(k : (Matrix (Fin 2) (Fin 2) ℂ)) 1 1‖ ^ 2 : ℝ) : ℂ) = 1 := by
    exact_mod_cast normalizedNoncompactRowNormSq_compact k
  simp only [hnorm, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im] at hr
  push_cast at hr
  intro i
  fin_cases i
  · convert ((habr.const_mul 2).ofReal_comp.div hB.ofReal_comp hne) using 1
    · simp [normalizedNoncompactSphereCoordinate, Function.comp_def, hnorm]; rfl
    · simp only [hc, normalizedNoncompactRowNormSq_compact, Complex.ofReal_one, one_pow, div_one]
      fin_cases j <;>
        simp [hc, noncompactVectorPolynomial, noncompactCoefficient, noncompactAxis,
          noncompactMatrix, Matrix.mul_apply, Fin.sum_univ_two,
          compactSphereCoordinate, hnorm, Complex.star_def, Complex.mul_re, Complex.mul_im]
      all_goals push_cast
      all_goals first | ring1 | linear_combination -(Real.sqrt 2 : ℂ) * hr | linear_combination (Real.sqrt 2 : ℂ) * hr
      all_goals first | ring1 | linear_combination -(Real.sqrt 2 : ℂ) * hr | linear_combination (Real.sqrt 2 : ℂ) * hr
  · convert ((habi.const_mul 2).ofReal_comp.div hB.ofReal_comp hne) using 1
    · simp [normalizedNoncompactSphereCoordinate, Function.comp_def, hnorm]; rfl
    · simp only [hc, normalizedNoncompactRowNormSq_compact, Complex.ofReal_one, one_pow, div_one]
      fin_cases j <;>
        simp [hc, noncompactVectorPolynomial, noncompactCoefficient, noncompactAxis,
          noncompactMatrix, Matrix.mul_apply, Fin.sum_univ_two,
          compactSphereCoordinate, hnorm, Complex.star_def, Complex.mul_re, Complex.mul_im]
      all_goals push_cast
      all_goals first | ring1 | linear_combination -(Real.sqrt 2 : ℂ) * hr | linear_combination (Real.sqrt 2 : ℂ) * hr
      all_goals first | ring1 | linear_combination -(Real.sqrt 2 : ℂ) * hr | linear_combination (Real.sqrt 2 : ℂ) * hr
  · convert ((haar.sub hbbr).ofReal_comp.div hB.ofReal_comp hne) using 1
    · simp [normalizedNoncompactSphereCoordinate, Function.comp_def, hnorm]; rfl
    · simp only [hc, normalizedNoncompactRowNormSq_compact, Complex.ofReal_one, one_pow, div_one]
      fin_cases j <;>
        simp [hc, noncompactVectorPolynomial, noncompactCoefficient, noncompactAxis,
          noncompactMatrix, Matrix.mul_apply, Fin.sum_univ_two,
          compactSphereCoordinate, hnorm, Complex.star_def, Complex.mul_re, Complex.mul_im]
      all_goals push_cast
      all_goals first | ring1 | linear_combination -(Real.sqrt 2 : ℂ) * hr | linear_combination (Real.sqrt 2 : ℂ) * hr

open scoped Matrix.Norms.Operator in

private theorem actual_noncompact_matrix_path_tangent (j : Fin 3) (k : ComplexSU2) :
    (rawNoncompactPath j k 0 : Matrix (Fin 2) (Fin 2) ℂ) = k ∧
      ∀ a b, HasDerivAt
        (fun t : ℝ => (rawNoncompactPath j k t : Matrix (Fin 2) (Fin 2) ℂ) a b)
        (((k : Matrix (Fin 2) (Fin 2) ℂ) * noncompactMatrix j) a b) 0 := by
  constructor
  · simp [rawNoncompactPath, matrixExponential, complexSU2Embedding,
      IsUnit.unit_spec, cartanMatrix]
  · intro a b
    have hpoint : ∀ t : ℝ, (rawNoncompactPath j k t : Matrix (Fin 2) (Fin 2) ℂ) =
        (k : Matrix (Fin 2) (Fin 2) ℂ) * NormedSpace.exp ((t : ℂ) • noncompactMatrix j) := by
      intro t
      have h1 : ((matrixExponential ((t : ℂ) • cartanMatrix (false, j)) :
          Matrix (Fin 2) (Fin 2) ℂ)) = NormedSpace.exp ((t : ℂ) • cartanMatrix (false, j)) :=
        IsUnit.unit_spec _
      have hk : ((complexSU2Embedding k : ComplexGL2) : Matrix (Fin 2) (Fin 2) ℂ) =
          (k : Matrix (Fin 2) (Fin 2) ℂ) := by simp [complexSU2Embedding]
      change (((complexSU2Embedding k : ComplexGL2) *
        matrixExponential ((t : ℂ) • cartanMatrix (false, j))) :
          Matrix (Fin 2) (Fin 2) ℂ) = _
      rw [h1, hk]
      simp [cartanMatrix]
    have hgoal : (fun t : ℝ => (rawNoncompactPath j k t : Matrix (Fin 2) (Fin 2) ℂ) a b)
        = fun t : ℝ => ((k : Matrix (Fin 2) (Fin 2) ℂ) *
            NormedSpace.exp ((t : ℂ) • noncompactMatrix j)) a b := by
      funext t
      rw [hpoint t]
    rw [hgoal]
    have h := ((hasDerivAt_exp_smul_const (𝕂 := ℂ) (noncompactMatrix j) ((0 : ℝ) : ℂ)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt (f := fun t : ℝ => (t : ℂ)) 0 Complex.ofRealCLM.hasDerivAt
    have hmat := h.const_mul (k : Matrix (Fin 2) (Fin 2) ℂ)
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, ContinuousLinearMap.coe_restrictScalars,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul, zero_smul, NormedSpace.exp_zero,
      mul_one, one_mul] at hmat
    have hi := (ContinuousLinearMap.proj a : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] Fin 2 → ℂ).hasFDerivAt.comp_hasDerivAt 0 hmat
    have hj := (ContinuousLinearMap.proj b : (Fin 2 → ℂ) →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt 0 hi
    change HasDerivAt (fun t : ℝ => ((k : Matrix (Fin 2) (Fin 2) ℂ) *
      NormedSpace.exp ((t : ℂ) • noncompactMatrix j)) a b)
      (((k : Matrix (Fin 2) (Fin 2) ℂ) *
        (ContinuousLinearMap.restrictScalars ℝ (ContinuousLinearMap.toSpanSingleton ℂ
          (NormedSpace.exp (((0 : ℝ) : ℂ) • noncompactMatrix j) * noncompactMatrix j))) 1) a b) 0 at hj
    simpa using hj

private theorem normalized_induction_weight_tangent
    (s : ℝ) (j : Fin 3) (k : ComplexSU2)
    (m : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (hm : m 0 = k)
    (hd : ∀ a b, HasDerivAt (fun t => m t a b)
      (((k : Matrix (Fin 2) (Fin 2) ℂ) * noncompactMatrix j) a b) 0) :
    ((rawRowNormSq (m 0)).rpow (-(1 + 2 * s)) : ℂ) = 1 ∧
      HasDerivAt (fun t => ((rawRowNormSq (m t)).rpow (-(1 + 2 * s)) : ℂ))
        (-rawCoefficient j * (1 + 2 * (s : ℂ)) *
          compactSphereCoordinate k (rawAxis j)) 0 := by
  have hrow : rawRowNormSq (k : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
    have hh := congrArg (fun B : Matrix (Fin 2) (Fin 2) ℂ => (B 1 1).re)
      (Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp k.property).1)
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply,
      Matrix.one_apply_eq] at hh
    change (((k : Matrix (Fin 2) (Fin 2) ℂ) 1 0 *
      (starRingEnd ℂ) ((k : Matrix (Fin 2) (Fin 2) ℂ) 1 0)) +
      ((k : Matrix (Fin 2) (Fin 2) ℂ) 1 1 *
      (starRingEnd ℂ) ((k : Matrix (Fin 2) (Fin 2) ℂ) 1 1))).re = 1 at hh
    simpa only [rawRowNormSq, Complex.mul_conj', Complex.add_re,
      ← Complex.ofReal_pow, Complex.ofReal_re] using hh
  have hB : rawRowNormSq (m 0) = 1 := by rw [hm, hrow]
  have hnorm : ∀ z : ℂ, ‖z‖ ^ 2 = (z * star z).re := by
    intro z
    simp [Complex.mul_re, Complex.sq_norm, Complex.normSq_apply, Complex.star_def]
  have ha := hd 1 0
  have hb := hd 1 1
  have haar := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (ha.mul ha.star)
  have hbbr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (hb.mul hb.star)
  have hderiv : HasDerivAt (fun t => rawRowNormSq (m t))
      (rawCoefficient j * compactSphereCoordinate k (rawAxis j)).re 0 := by
    convert haar.add hbbr using 1
    · simp [rawRowNormSq, hnorm, Function.comp_def]; rfl
    · fin_cases j <;>
        simp [hm, rawCoefficient, rawAxis, noncompactMatrix, Matrix.mul_apply,
          Fin.sum_univ_two, compactSphereCoordinate, hnorm, Complex.star_def,
          Complex.mul_re, Complex.mul_im] <;> ring
  refine ⟨by simp [hB], ?_⟩
  have ht := (hderiv.rpow_const (p := -(1 + 2 * s))
    (Or.inl (by rw [hB]; norm_num))).ofReal_comp
  convert ht using 1
  simp only [hB, Real.one_rpow, mul_one]
  fin_cases j <;> simp [rawCoefficient, rawAxis, compactSphereCoordinate,
    Complex.mul_re, Complex.mul_im, ← Complex.ofReal_pow] <;> ring

private theorem euler_gradient (j : Fin 3) (s : ℝ) (m : ℕ)
    (p : MvPolynomial (Fin 3) ℂ) (hp : p.IsHomogeneous m) :
    noncompactWeightPolynomial s j * p +
      ∑ i : Fin 3, noncompactVectorPolynomial j i * pderiv i p =
      noncompactCoefficient j •
        (pderiv (noncompactAxis j) p - ((m : ℂ) + 1 + 2 * (s : ℂ)) • (X (noncompactAxis j) * p)) := by
  have he := hp.sum_X_mul_pderiv
  simp only [noncompactWeightPolynomial, noncompactVectorPolynomial,
    sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, smul_eq_C_mul]
  have ht : (∑ i : Fin 3, C (noncompactCoefficient j) * C (if i = noncompactAxis j then 1 else 0) * pderiv i p) =
      C (noncompactCoefficient j) * pderiv (noncompactAxis j) p := by
    simp [mul_ite]
  rw [ht]
  have hu : (∑ i : Fin 3, C (noncompactCoefficient j) * (X (noncompactAxis j) * X i) * pderiv i p) =
      C (noncompactCoefficient j) * X (noncompactAxis j) * (∑ i : Fin 3, X i * pderiv i p) := by
    simp only [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i hi; ring
  rw [hu, he]
  simp only [nsmul_eq_mul]
  simp only [map_mul, map_add, map_neg, map_one]
  have hm : C (m : ℂ) = (m : MvPolynomial (Fin 3) ℂ) := by simp
  rw [hm]
  ring

 theorem raw_derivative (j : Fin 3) (s : ℝ) (m : ℕ)
    (p : MvPolynomial (Fin 3) ℂ) (f : PrincipalSeries s)
    (hp : p.IsHomogeneous m) (hf : compactRestriction s f = polynomialCompactRestriction p)
    (k : ComplexSU2) :
    HasDerivAt (fun t : ℝ => f (rawNoncompactPath j k t))
      (noncompactCoefficient j * polynomialCompactRestriction
        (pderiv (noncompactAxis j) p - ((m : ℂ) + 1 + 2 * (s : ℂ)) • (X (noncompactAxis j) * p)) k) 0 := by
  obtain ⟨c, hc, hcoord, hfactor⟩ := actual_noncompact_normalized_compact_lift j k
  obtain ⟨hm, hd⟩ := actual_noncompact_matrix_path_tangent j k
  obtain ⟨hw, hwd⟩ := normalized_induction_weight_tangent s j k
    (fun t => (rawNoncompactPath j k t : Matrix (Fin 2) (Fin 2) ℂ)) hm hd
  have hcd : ∀ i, HasDerivAt (fun t => compactSphereCoordinate (c t) i)
      (MvPolynomial.eval (compactSphereCoordinate k) (noncompactVectorPolynomial j i)) 0 := by
    intro i
    have ht := noncompact_hopf_derivative_of_matrix_tangent j k
      (fun t => (rawNoncompactPath j k t : Matrix (Fin 2) (Fin 2) ℂ)) hm hd i
    have he : (fun t => compactSphereCoordinate (c t) i) =
        (fun t => normalizedNoncompactSphereCoordinate (rawNoncompactPath j k t) i) := by
      funext t; exact hcoord t i
    rw [he]
    simpa only [noncompactVectorPolynomial, map_mul, map_sub, MvPolynomial.eval_C,
      MvPolynomial.eval_X] using ht
  have hdw : HasDerivAt (fun t => ((rawRowNormSq (rawNoncompactPath j k t)).rpow (-(1 + 2*s)) : ℂ))
      (MvPolynomial.eval (compactSphereCoordinate k) (noncompactWeightPolynomial s j)) 0 := by
    simpa [rawCoefficient, rawAxis, noncompactCoefficient, noncompactAxis,
      noncompactWeightPolynomial] using hwd
  have ht := weighted_polynomial_profile_curve_derivative
    (noncompactVectorPolynomial j) (noncompactWeightPolynomial s j)
    (compactSphereCoordinate k) (fun t => compactSphereCoordinate (c t))
    (congrArg compactSphereCoordinate hc) hcd
    (fun t => ((rawRowNormSq (rawNoncompactPath j k t)).rpow (-(1 + 2*s)) : ℂ)) hw hdw p
  have he : (fun t => f (rawNoncompactPath j k t)) =
      (fun t => ((rawRowNormSq (rawNoncompactPath j k t)).rpow (-(1+2*s)) : ℂ) * MvPolynomial.eval (compactSphereCoordinate (c t)) p) := by
    funext t; rw [hfactor s f t]; congr 1; exact congrFun hf (c t)
  rw [he]
  rw [euler_gradient j s m p hp] at ht
  simpa only [polynomialCompactRestriction, LinearMap.coe_mk, AddHom.coe_mk,
    smul_eq_C_mul, map_mul, eval_C] using ht

open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts KPCplxIntertwinerEigenvalues
open MvPolynomial
open scoped Matrix.Norms.Elementwise BigOperators
noncomputable def speed (j : Fin 3) : ℝ :=
  if j = 2 then -(1 / Real.sqrt 2) else 1 / Real.sqrt 2
private theorem speed_coeff (j : Fin 3) : (speed j : ℂ) * noncompactCoefficient j = 1 := by
  have h : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  fin_cases j <;> simp [speed, noncompactCoefficient] <;> push_cast <;> field_simp

open scoped Matrix.Norms.Operator in
private theorem exp_smooth (j : Fin 3) (a b : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ =>
      (matrixExponential (((speed j * t : ℝ) : ℂ) • cartanMatrix (false, j)) : Matrix (Fin 2) (Fin 2) ℂ) a b) := by
  have he : ContDiff ℝ (⊤ : ℕ∞) (NormedSpace.exp : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    exact (NormedSpace.exp_analytic (𝕂 := ℝ) x).contDiffAt
  have hs : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => (((speed j * t : ℝ) : ℂ) • cartanMatrix (false, j))) := by
    exact (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).smul contDiff_const
  let L : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] ℂ :=
    (LinearMap.proj b : (Fin 2 → ℂ) →ₗ[ℝ] ℂ).comp
      (LinearMap.proj a : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] (Fin 2 → ℂ))
  have hp : ContDiff ℝ (⊤ : ℕ∞) (fun M : Matrix (Fin 2) (Fin 2) ℂ => M a b) :=
    L.toContinuousLinearMap.contDiff
  convert hp.comp (he.comp hs) using 1
  funext t
  exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M a b) (IsUnit.unit_spec _)

end Geometry
open Geometry

theorem exists_coordinate_boost (i : Fin 3) :
      ∃ γ : ℝ → ComplexGL2,
        ContDiff ℝ (⊤ : ℕ∞) (fun t => (γ t : Matrix (Fin 2) (Fin 2) ℂ)) ∧
        γ 0 = 1 ∧
        ∀ (s : ℝ) (m : ℕ) (p : MvPolynomial (Fin 3) ℂ)
          (f : PrincipalSeries s),
          p.IsHomogeneous m →
          compactRestriction s f = polynomialCompactRestriction p →
          ∀ k : ComplexSU2,
            HasDerivAt (fun t : ℝ => f (complexSU2Embedding k * γ t))
              (polynomialCompactRestriction
                (pderiv i p - ((m : ℂ) + 1 + 2 * (s : ℂ)) • (X i * p)) k) 0 := by
  let j : Fin 3 := ![1, 2, 0] i
  have ha : noncompactAxis j = i := by fin_cases i <;> rfl
  let γ : ℝ → ComplexGL2 := fun t =>
    matrixExponential (((speed j * t : ℝ) : ℂ) • cartanMatrix (false, j))
  refine ⟨γ, ?_, ?_, ?_⟩
  · apply contDiff_pi.mpr
    intro a
    apply contDiff_pi.mpr
    intro b
    exact exp_smooth j a b
  · apply Units.ext
    change NormedSpace.exp (((speed j * 0 : ℝ) : ℂ) • cartanMatrix (false, j)) = 1
    simp
  · intro s m p f hp hf k
    have hr := raw_derivative j s m p f hp hf k
    have hr' : HasDerivAt (fun t : ℝ => f (rawNoncompactPath j k t))
        (noncompactCoefficient j * polynomialCompactRestriction
          (pderiv (noncompactAxis j) p - ((m : ℂ) + 1 + 2 * (s : ℂ)) • (X (noncompactAxis j) * p)) k)
        (speed j * id (0 : ℝ)) := by simpa using hr
    have ht := hr'.scomp (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).const_mul (speed j))
    change HasDerivAt (fun t : ℝ => f (complexSU2Embedding k * γ t)) _ 0 at ht
    rw [ha] at ht
    convert ht using 1
    simp only [mul_one, Complex.real_smul, ← mul_assoc, speed_coeff, one_mul]

end DedekindZetaZeroFree.KPCplxLoweringCoordinateBoost

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.Complex.HarmonicRaising
section






namespace DedekindZetaZeroFree.KPCplxHarmonicPropagation

open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts KPCplxIntertwinerEigenvalues

open Filter Topology
open scoped Matrix.Norms.Elementwise

namespace RaisingTopology
private theorem joint_spatial_jets {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : ℝ × E → V) (hF : ContDiff ℝ (⊤ : ℕ∞) F) (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × E =>
      iteratedFDeriv ℝ n (fun x => F (p.1, x)) p.2) := by
  induction n with
  | zero =>
    simpa [iteratedFDeriv_zero_eq_comp, Function.comp_def] using
      (continuousMultilinearCurryFin0 ℝ E V).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp hF
  | succ n ih =>
    simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
    have hd : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × E =>
        fderiv ℝ (iteratedFDeriv ℝ n (fun x => F (p.1, x))) p.2) := by
      exact (ih.comp (contDiff_fst.fst.prodMk contDiff_snd)).fderiv
        contDiff_snd (by simp)
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E) V).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp hd

namespace SmoothQuotient
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
noncomputable def partialT (F : ℝ × E → V) (p : ℝ × E) : V :=
  fderiv ℝ (fun t => F (t,p.2)) p.1 1
lemma partialT_smooth (F : ℝ × E → V) (hF : ContDiff ℝ (⊤ : ℕ∞) F) :
    ContDiff ℝ (⊤ : ℕ∞) (partialT F) := by
  have h : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × E =>
      fderiv ℝ (fun t => F (t,p.2)) p.1) :=
    (hF.comp (contDiff_snd.prodMk contDiff_fst.snd)).fderiv contDiff_fst (by simp)
  exact h.clm_apply contDiff_const
lemma partialT_deriv (F : ℝ × E → V) (hF : ContDiff ℝ (⊤ : ℕ∞) F) (t : ℝ) (x : E) :
    HasDerivAt (fun s => F (s,x)) (partialT F (t,x)) t := by
  exact ((hF.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) t).hasDerivAt
noncomputable def extSlope (F : ℝ × E → V) (p : ℝ × E) : V :=
  ∫ s : ℝ in 0..1, partialT F (s * p.1, p.2)
lemma extSlope_continuous (F : ℝ × E → V) (hF : ContDiff ℝ (⊤ : ℕ∞) F) :
    Continuous (extSlope F) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact (partialT_smooth F hF).continuous.comp
    ((continuous_snd.mul continuous_fst.fst).prodMk continuous_fst.snd)
lemma extSlope_zero (F : ℝ × E → V) (x : E) :
    extSlope F (0,x) = partialT F (0,x) := by
  simp [extSlope, intervalIntegral.integral_const]
lemma extSlope_ne (F : ℝ × E → V) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (t : ℝ) (ht : t ≠ 0) (x : E) :
    extSlope F (t,x) = t⁻¹ • (F (t,x) - F (0,x)) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := 1) (f := fun s : ℝ => F (s*t,x))
    (f' := fun s : ℝ => t • partialT F (s*t,x))
    (fun s _ => by simpa [Function.comp_def] using
      (partialT_deriv F hF (s*t) x).scomp s ((hasDerivAt_id s).mul_const t))
    (((partialT_smooth F hF).continuous.comp
      ((continuous_id.mul continuous_const).prodMk continuous_const)).const_smul t |>.intervalIntegrable 0 1)
  simp only [one_mul, zero_mul, intervalIntegral.integral_smul_const] at h
  change extSlope F (t,x) = _
  rw [← h, intervalIntegral.integral_smul, smul_smul, inv_mul_cancel₀ ht, one_smul]
  rfl
lemma slope_locally_uniform (F : ℝ × E → V) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    [WeaklyLocallyCompactSpace E] :
    TendstoLocallyUniformlyOn (fun t x => t⁻¹ • (F (t,x) - F (0,x)))
      (fun x => partialT F (0,x)) (𝓝[≠] (0:ℝ)) Set.univ := by
  let G : ℝ → C(E,V) := fun t => ⟨fun x => extSlope F (t,x),
    (extSlope_continuous F hF).comp (continuous_const.prodMk continuous_id)⟩
  have hG : Continuous G := ContinuousMap.continuous_of_continuous_uncurry G
    (extSlope_continuous F hF)
  have h : TendstoLocallyUniformlyOn (fun t x => (G t) x) (G 0) (𝓝[≠] (0:ℝ)) Set.univ :=
    (ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp
      ((hG.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds)).tendstoLocallyUniformlyOn
  have heq : (fun t x => (G t) x) =ᶠ[𝓝[≠] (0:ℝ)]
      (fun t x => t⁻¹ • (F (t,x) - F (0,x))) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    funext x
    exact extSlope_ne F hF t ht x
  have h' := h.congr_inseparable (heq.mono (fun t ht x _ => Inseparable.of_eq (congrFun ht x)))
  simpa only [G, ContinuousMap.coe_mk, extSlope_zero] using h'
lemma slice_smooth (F : ℝ × E → V) (hF : ContDiff ℝ (⊤ : ℕ∞) F) (t : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => F (t,x)) :=
  hF.comp (contDiff_const.prodMk contDiff_id)

lemma jets_partialT (F : ℝ × E → V) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    [WeaklyLocallyCompactSpace E] (n : ℕ) :
    iteratedFDeriv ℝ n (fun x => partialT F (0,x)) =
      (fun x => partialT (fun p => iteratedFDeriv ℝ n (fun x => F (p.1,x)) p.2) (0,x)) := by
  induction n with
  | zero =>
    funext x
    let L := (continuousMultilinearCurryFin0 ℝ E V).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hd := L.hasFDerivAt.comp_hasDerivAt 0 (partialT_deriv F hF 0 x)
    simpa [L, partialT, iteratedFDeriv_zero_eq_comp, Function.comp_def] using hd.deriv.symm
  | succ n ih =>
    let J : ℝ × E → ContinuousMultilinearMap ℝ (fun _ : Fin n => E) V :=
      fun p => iteratedFDeriv ℝ n (fun x => F (p.1,x)) p.2
    have hJ : ContDiff ℝ (⊤ : ℕ∞) J := joint_spatial_jets F hF n
    let K : ℝ × E → E →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin n => E) V :=
      fun p => fderiv ℝ (fun x => J (p.1,x)) p.2
    have hK : ContDiff ℝ (⊤ : ℕ∞) K :=
      (hJ.comp (contDiff_fst.fst.prodMk contDiff_snd)).fderiv contDiff_snd (by simp)
    have hlimK := slope_locally_uniform K hK
    have hlimJ := slope_locally_uniform J hJ
    have hd (x : E) : HasFDerivAt (fun x => partialT J (0,x)) (partialT K (0,x)) x := by
      apply hasFDerivAt_of_tendstoLocallyUniformlyOn isOpen_univ hlimK
        (fun t x _ => ?_) (fun x _ => hlimJ.tendsto_at (Set.mem_univ x)) (Set.mem_univ x)
      exact (((slice_smooth J hJ t).differentiable (by simp) x).hasFDerivAt.sub
        ((slice_smooth J hJ 0).differentiable (by simp) x).hasFDerivAt).const_smul t⁻¹
    funext x
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, ih]
    change (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E) V).symm
      (fderiv ℝ (fun x => partialT J (0,x)) x) = _
    rw [(hd x).fderiv]
    let L := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E) V).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have ht := L.hasFDerivAt.comp_hasDerivAt 0 (partialT_deriv K hK 0 x)
    change L (partialT K (0,x)) = deriv (fun t => L (K (t,x))) 0
    exact ht.deriv.symm
lemma quotient_jets_uniform (F : ℝ × E → V) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    [WeaklyLocallyCompactSpace E] (n : ℕ) (S : Set E) (hS : IsCompact S) :
    TendstoUniformlyOn (fun t x => iteratedFDeriv ℝ n
      (fun x => t⁻¹ • (F (t,x) - F (0,x))) x)
      (iteratedFDeriv ℝ n (fun x => partialT F (0,x))) (𝓝[≠] (0:ℝ)) S := by
  have h := slope_locally_uniform (fun p => iteratedFDeriv ℝ n (fun x => F (p.1,x)) p.2)
    (joint_spatial_jets F hF n)
  rw [jets_partialT F hF n]
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hS).mp
  apply (h.mono (Set.subset_univ S)).congr
  intro t x _
  dsimp only
  symm
  rw [iteratedFDeriv_const_smul_apply' (((slice_smooth F hF t).sub
    (slice_smooth F hF 0)).of_le (by simp)).contDiffAt,
    fun_iteratedFDeriv_sub_apply ((slice_smooth F hF t).of_le (by simp)).contDiffAt
      ((slice_smooth F hF 0).of_le (by simp)).contDiffAt]

lemma sup_jet_error_tendsto (F : ℝ × E → V) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    [WeaklyLocallyCompactSpace E] (n : ℕ) (S : Set E) (hS : IsCompact S) (hne : S.Nonempty) :
    Tendsto (fun t => sSup ((fun x => ‖iteratedFDeriv ℝ n
      (fun x => t⁻¹ • (F (t,x) - F (0,x)) - partialT F (0,x)) x‖) '' S))
      (𝓝[≠] (0:ℝ)) (𝓝 (0:ℝ)) := by
  let Q := fun t x => t⁻¹ • (F (t,x) - F (0,x))
  let P := fun x => partialT F (0,x)
  have hP : ContDiff ℝ (⊤ : ℕ∞) P := slice_smooth (partialT F) (partialT_smooth F hF) 0
  have hQ (t : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (Q t) :=
    ((slice_smooth F hF t).sub (slice_smooth F hF 0)).const_smul _
  have hj := quotient_jets_uniform F hF n S hS
  have heq (t : ℝ) (x : E) : iteratedFDeriv ℝ n (fun x => Q t x - P x) x =
      iteratedFDeriv ℝ n (Q t) x - iteratedFDeriv ℝ n P x :=
    iteratedFDeriv_sub_apply ((hQ t).of_le (by simp)).contDiffAt
      (hP.of_le (by simp)).contDiffAt
  have hb (t : ℝ) : BddAbove ((fun x => ‖iteratedFDeriv ℝ n (fun x => Q t x - P x) x‖) '' S) :=
    (hS.image (((hQ t).sub hP).continuous_iteratedFDeriv (by simp)).norm).bddAbove
  apply tendsto_order.2
  constructor
  · intro a ha
    apply Filter.Eventually.of_forall
    intro t
    apply lt_of_lt_of_le ha
    obtain ⟨x,hx⟩ := hne
    exact le_trans (norm_nonneg _) (le_csSup (hb t) ⟨x,hx,rfl⟩)
  · intro b hb'
    have hε : 0 < b / 2 := by linarith
    have hu := (Metric.tendstoUniformlyOn_iff.mp hj) (b / 2) hε
    filter_upwards [hu] with t ht
    apply lt_of_le_of_lt (csSup_le (hne.image _) ?_) (by linarith : b/2 < b)
    rintro _ ⟨x,hx,rfl⟩
    change ‖iteratedFDeriv ℝ n (fun x => Q t x - P x) x‖ ≤ b / 2
    rw [heq]
    exact le_of_lt (by simpa [dist_eq_norm, norm_sub_rev, Q, P] using ht x hx)
end SmoothQuotient
end RaisingTopology

namespace RaisingCalculation
open MvPolynomial
open scoped Matrix Matrix.Norms.Elementwise

noncomputable def transverse : MvPolynomial (Fin 3) ℂ := X 0 + C Complex.I * X 1
theorem transverse_homogeneous (ℓ : ℕ) :
    (transverse ^ ℓ).IsHomogeneous ℓ := by
  simpa [transverse] using ((isHomogeneous_X ℂ (0 : Fin 3)).add
    ((isHomogeneous_X ℂ (1 : Fin 3)).C_mul Complex.I)).pow ℓ
theorem lap_mul_transverse (p : MvPolynomial (Fin 3) ℂ) :
    polynomialLaplacian (transverse * p) = transverse * polynomialLaplacian p +
      2 * (pderiv 0 p + C Complex.I * pderiv 1 p) := by
  simp [polynomialLaplacian, LinearMap.sum_apply, LinearMap.comp_apply,
    Fin.sum_univ_succ, transverse, pderiv_mul, pderiv_C_mul]
  ring
theorem transverse_direction (ℓ : ℕ) :
    pderiv 0 (transverse ^ ℓ) + C Complex.I * pderiv 1 (transverse ^ ℓ) = 0 := by
  simp only [pderiv_pow]
  simp [transverse, pderiv_C_mul, Pi.single_apply]
  have hI : (C Complex.I : MvPolynomial (Fin 3) ℂ) ^ 2 = -1 := by
    rw [← map_pow]; norm_num
  linear_combination (ℓ : MvPolynomial (Fin 3) ℂ) *
    (X 0 + C Complex.I * X 1) ^ (ℓ - 1) * hI
theorem transverse_harmonic (ℓ : ℕ) : transverse ^ ℓ ∈ harmonicPolynomials ℓ := by
  refine ⟨transverse_homogeneous ℓ, ?_⟩
  change polynomialLaplacian (transverse ^ ℓ) = 0
  induction ℓ with
  | zero => simp [polynomialLaplacian, LinearMap.sum_apply, LinearMap.comp_apply]
  | succ n ih =>
    rw [pow_succ', lap_mul_transverse, ih, transverse_direction]
    simp
theorem lap_mul_height (p : MvPolynomial (Fin 3) ℂ) :
    polynomialLaplacian (X 2 * p) = X 2 * polynomialLaplacian p + 2 * pderiv 2 p := by
  simp [polynomialLaplacian, LinearMap.sum_apply, LinearMap.comp_apply,
    Fin.sum_univ_succ, pderiv_mul]
  ring
theorem height_transverse_harmonic (ℓ : ℕ) :
    X 2 * transverse ^ ℓ ∈ harmonicPolynomials (ℓ + 1) := by
  constructor
  · simpa [Nat.add_comm] using (isHomogeneous_X ℂ (2 : Fin 3)).mul (transverse_homogeneous ℓ)
  · change polynomialLaplacian (X 2 * transverse ^ ℓ) = 0
    rw [lap_mul_height, (transverse_harmonic ℓ).2]
    simp [pderiv_pow, transverse, pderiv_C_mul, Pi.single_apply]

noncomputable def rowB (m : Matrix (Fin 2) (Fin 2) ℂ) : ℝ := ‖m 1 0‖ ^ 2 + ‖m 1 1‖ ^ 2
noncomputable def rowW (m : Matrix (Fin 2) (Fin 2) ℂ) : ℂ := 2 * m 1 0 * star (m 1 1) / (rowB m : ℂ)
theorem rowB_pos (g : ComplexGL2) : 0 < rowB g :=
  KPCplxRotatedKernelEstimates.bottomRowNormSq_pos g
theorem rowW_smooth : ContDiffOn ℝ (⊤ : ℕ∞) rowW {m | m.det ≠ 0} := by
  have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun m : Matrix (Fin 2) (Fin 2) ℂ => m 1 0) := by fun_prop
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun m : Matrix (Fin 2) (Fin 2) ℂ => m 1 1) := by fun_prop
  have hb : ContDiff ℝ (⊤ : ℕ∞) rowB := (h0.norm_sq (𝕜 := ℂ)).add (h1.norm_sq (𝕜 := ℂ))
  unfold rowW
  simp only [div_eq_mul_inv]
  apply ContDiffOn.mul
  · exact ((contDiff_const.mul h0).mul (Complex.conjCLE.contDiff.comp h1)).contDiffOn
  · apply ContDiffOn.inv (Complex.ofRealCLM.contDiff.comp hb |>.contDiffOn)
    intro m hm
    exact Complex.ofReal_ne_zero.mpr (rowB_pos (Matrix.GeneralLinearGroup.mkOfDetNeZero m hm)).ne'
theorem rowW_left (a d : ℂˣ) (b : ℂ) (g : ComplexGL2) :
    rowW (upperTriangular a d b * g) = rowW g := by
  have hup : (upperTriangular a d b : Matrix (Fin 2) (Fin 2) ℂ) = !![(a : ℂ), b; 0, (d : ℂ)] := rfl
  have he : rowB (upperTriangular a d b * g) = ‖(d : ℂ)‖ ^ 2 * rowB g := by
    change rowB ((upperTriangular a d b : Matrix (Fin 2) (Fin 2) ℂ) * (g : Matrix (Fin 2) (Fin 2) ℂ)) = _
    rw [hup]
    simp [rowB, Matrix.mul_apply, Fin.sum_univ_two, norm_mul, mul_pow, mul_add]
  unfold rowW
  rw [he]
  change 2 * ((!![(a : ℂ), b; 0, (d : ℂ)] * (g : Matrix (Fin 2) (Fin 2) ℂ)) 1 0) *
    star ((!![(a : ℂ), b; 0, (d : ℂ)] * (g : Matrix (Fin 2) (Fin 2) ℂ)) 1 1) /
    (‖(d : ℂ)‖ ^ 2 * rowB g : ℝ) = _
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  change 2 * ((0 : ℂ) * (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 + (d : ℂ) * (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0) *
    star ((0 : ℂ) * (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1 + (d : ℂ) * (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1) / _ = _
  simp only [zero_mul, zero_add, star_mul]
  rw [show 2 * ((d : ℂ) * (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0) * (star ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 1) * star (d : ℂ)) =
    ((d : ℂ) * star (d : ℂ)) * (2 * (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * star ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 1)) by ring]
  simp only [Complex.star_def, Complex.mul_conj']
  push_cast
  exact mul_div_mul_left _ _ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr d.ne_zero)))
noncomputable def harmonicFunction (s : ℝ) (ℓ : ℕ) (g : ComplexGL2) : ℂ :=
  sphericalSection s g * rowW g ^ ℓ
theorem harmonicFunction_mem (s : ℝ) (ℓ : ℕ) :
    harmonicFunction s ℓ ∈ principalSeriesSubmodule s := by
  apply (principalSeries_mem_iff s _).mpr
  constructor
  · intro a d b g
    have hc := (sphericalSection s).property.1 a d b g
    unfold harmonicFunction
    rw [hc]
    change _ * _ * rowW ((upperTriangular a d b : Matrix (Fin 2) (Fin 2) ℂ) * (g : Matrix (Fin 2) (Fin 2) ℂ)) ^ ℓ = _
    rw [rowW_left]
    ring
  · have hs := ((principalSeries_mem_iff s _).mp (sphericalSection s).property).2
    have hh := hs.mul (rowW_smooth.pow ℓ)
    apply hh.congr
    intro m hm
    change m.det ≠ 0 at hm
    simp only [matrixFunction, dif_pos hm, harmonicFunction]
    rfl
noncomputable def harmonicSection (s : ℝ) (ℓ : ℕ) : PrincipalSeries s :=
  ⟨harmonicFunction s ℓ, harmonicFunction_mem s ℓ⟩

noncomputable def rowZ (m : Matrix (Fin 2) (Fin 2) ℂ) : ℂ := ((‖m 1 0‖ ^ 2 - ‖m 1 1‖ ^ 2 : ℝ) : ℂ) / (rowB m : ℂ)
theorem rowB_compact (k : ComplexSU2) : rowB k = 1 := by
  have hrow := congrArg (fun B : Matrix (Fin 2) (Fin 2) ℂ => (B 1 1).re)
    (Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp k.property).1)
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply,
    Matrix.one_apply_eq] at hrow
  change (((k : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * (starRingEnd ℂ) ((k : Matrix (Fin 2) (Fin 2) ℂ) 1 0)) +
    ((k : Matrix (Fin 2) (Fin 2) ℂ) 1 1 * (starRingEnd ℂ) ((k : Matrix (Fin 2) (Fin 2) ℂ) 1 1))).re = 1 at hrow
  simpa only [rowB, Complex.mul_conj', Complex.add_re, ← Complex.ofReal_pow,
    Complex.ofReal_re] using hrow
theorem spherical_compact (s : ℝ) (k : ComplexSU2) :
    sphericalSection s (complexSU2Embedding k) = 1 := by
  have hd := (Matrix.mem_specialUnitaryGroup_iff.mp k.property).2
  change (Real.rpow (‖(k : Matrix (Fin 2) (Fin 2) ℂ).det‖ / rowB k) (1 + 2 * s) : ℂ) = 1
  rw [hd, rowB_compact]; simp
theorem rowW_compact (k : ComplexSU2) :
    rowW k = compactSphereCoordinate k 0 + Complex.I * compactSphereCoordinate k 1 := by
  simp only [rowW, rowB_compact, Complex.ofReal_one, div_one, compactSphereCoordinate,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have hr := Complex.re_add_im ((k : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * star ((k : Matrix (Fin 2) (Fin 2) ℂ) 1 1))
  push_cast
  linear_combination 2 * hr.symm
theorem rowZ_compact (k : ComplexSU2) : rowZ k = compactSphereCoordinate k 2 := by
  simp [rowZ, rowB_compact, compactSphereCoordinate]

theorem harmonicSection_compact (s : ℝ) (ℓ : ℕ) :
    compactRestriction s (harmonicSection s ℓ) = polynomialCompactRestriction (transverse ^ ℓ) := by
  ext k
  change sphericalSection s (complexSU2Embedding k) * rowW k ^ ℓ =
    MvPolynomial.eval (compactSphereCoordinate k) (transverse ^ ℓ)
  rw [spherical_compact, rowW_compact]
  simp [transverse]

theorem harmonicSection_harmonic (s : ℝ) (ℓ : ℕ) :
    harmonicSection s ℓ ∈ harmonicKType s ℓ := by
  exact ⟨transverse ^ ℓ, transverse_harmonic ℓ, (harmonicSection_compact s ℓ).symm⟩

theorem height_harmonic_of_formula (s : ℝ) (ℓ : ℕ) (c : ℂ)
    (v : PrincipalSeries s)
    (hv : ∀ g, v g = c * rowZ g * harmonicSection s ℓ g) :
    v ∈ harmonicKType s (ℓ + 1) := by
  refine ⟨c • (X 2 * transverse ^ ℓ),
    (harmonicPolynomials (ℓ + 1)).smul_mem c (height_transverse_harmonic ℓ), ?_⟩
  ext k
  change MvPolynomial.eval (compactSphereCoordinate k) (c • (X 2 * transverse ^ ℓ)) =
    v (complexSU2Embedding k)
  rw [hv]
  change _ = c * rowZ k * (sphericalSection s (complexSU2Embedding k) * rowW k ^ ℓ)
  rw [spherical_compact, rowZ_compact, rowW_compact]
  simp [transverse, mul_assoc]

theorem height_ne_zero_of_formula (s : ℝ) (ℓ : ℕ) (c : ℂ) (hc : c ≠ 0)
    (v : PrincipalSeries s)
    (hv : ∀ g, v g = c * rowZ g * harmonicSection s ℓ g) : v ≠ 0 := by
  let g : ComplexGL2 := Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 0; 1, 2] (by
    norm_num [Matrix.det_fin_two])
  have hZ : rowZ g = -(3 / 5 : ℂ) := by
    norm_num [rowZ, rowB, g]
  have hW : rowW g = (4 / 5 : ℂ) := by
    norm_num [rowW, rowB, g]
  have hS : sphericalSection s g ≠ 0 := by
    change (Real.rpow _ (1 + 2 * s) : ℂ) ≠ 0
    apply Complex.ofReal_ne_zero.mpr
    apply ne_of_gt
    apply Real.rpow_pos_of_pos
    apply div_pos
    · exact norm_pos_iff.mpr (Matrix.GeneralLinearGroup.det g).ne_zero
    · exact rowB_pos g
  intro he
  have hz := congrArg (fun f : PrincipalSeries s => f g) he
  change v g = 0 at hz
  rw [hv] at hz
  change c * rowZ g * (sphericalSection s g * rowW g ^ ℓ) = 0 at hz
  rw [hZ, hW] at hz
  exact (mul_ne_zero (mul_ne_zero hc (by norm_num))
    (mul_ne_zero hS (pow_ne_zero ℓ (by norm_num)))) hz

noncomputable def boostUnit (t : ℝ) : ℂˣ := Units.mk0 (Real.exp t : ℂ) (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero t))
noncomputable def boost (t : ℝ) : ComplexGL2 := diagonal (boostUnit t)

theorem boost_zero : boost 0 = 1 := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [boost, diagonal, boostUnit, Matrix.one_apply]
theorem boost_bottom (g : ComplexGL2) (t : ℝ) :
    rowB (g * boost t) = ‖(g : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖ ^ 2 * Real.exp t ^ 2 + ‖(g : Matrix (Fin 2) (Fin 2) ℂ) 1 1‖ ^ 2 := by
  have hb : (boost t : Matrix (Fin 2) (Fin 2) ℂ) = !![(Real.exp t : ℂ), 0; 0, 1] := rfl
  change rowB ((g : Matrix (Fin 2) (Fin 2) ℂ) * (boost t : Matrix (Fin 2) (Fin 2) ℂ)) = _
  rw [hb]
  simp [rowB, Matrix.mul_apply, Fin.sum_univ_two, norm_mul, mul_pow, le_of_lt (Real.exp_pos t)]
theorem boost_transverse (g : ComplexGL2) (t : ℝ) :
    rowW (g * boost t) =
      (2 * (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * star ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 1)) * (Real.exp t : ℂ) / (rowB (g * boost t) : ℂ) := by
  have hb : (boost t : Matrix (Fin 2) (Fin 2) ℂ) = !![(Real.exp t : ℂ), 0; 0, 1] := rfl
  unfold rowW
  change 2 * (((g : Matrix (Fin 2) (Fin 2) ℂ) * (boost t : Matrix (Fin 2) (Fin 2) ℂ)) 1 0) *
    star (((g : Matrix (Fin 2) (Fin 2) ℂ) * (boost t : Matrix (Fin 2) (Fin 2) ℂ)) 1 1) / _ = _
  rw [hb]
  simp [Matrix.mul_apply, Fin.sum_univ_two, mul_assoc, mul_comm, mul_left_comm]
theorem boost_det_norm (g : ComplexGL2) (t : ℝ) :
    ‖((Matrix.GeneralLinearGroup.det (g * boost t) : ℂˣ) : ℂ)‖ =
      ‖((Matrix.GeneralLinearGroup.det g : ℂˣ) : ℂ)‖ * Real.exp t := by
  simp [map_mul, boost, diagonal, boostUnit, Matrix.det_fin_two, norm_mul, le_of_lt (Real.exp_pos t)]
theorem boost_bottom_hasDerivAt (g : ComplexGL2) :
    HasDerivAt (fun t : ℝ => rowB (g * boost t)) (2 * ‖(g : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖ ^ 2) 0 := by
  simp_rw [boost_bottom]
  convert ((Real.hasDerivAt_exp (0 : ℝ)).pow 2).const_mul (‖(g : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖ ^ 2) |>.add_const
    (‖(g : Matrix (Fin 2) (Fin 2) ℂ) 1 1‖ ^ 2) using 1 <;> simp <;> ring
theorem boost_transverse_hasDerivAt (g : ComplexGL2) :
    HasDerivAt (fun t : ℝ => rowW (g * boost t)) (-rowZ g * rowW g) 0 := by
  let A := ‖(g : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖ ^ 2
  let B := rowB g
  let W := 2 * (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * star ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 1)
  have hB : B ≠ 0 := (rowB_pos g).ne'
  have hh := ((Real.hasDerivAt_exp (0 : ℝ)).ofReal_comp.const_mul W).div
    (boost_bottom_hasDerivAt g).ofReal_comp (by simpa [boost_zero] using Complex.ofReal_ne_zero.mpr hB)
  simp only [Real.exp_zero, Complex.ofReal_one, mul_one, boost_zero, mul_one] at hh
  simp_rw [boost_transverse]
  convert hh using 1
  dsimp [rowZ, rowW, W, B, A, rowB]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hB]
  ring

theorem boost_spherical_hasDerivAt (s : ℝ) (g : ComplexGL2) :
    HasDerivAt (fun t : ℝ => sphericalSection s (g * boost t))
      (-((1 + 2 * s : ℝ) : ℂ) * rowZ g * sphericalSection s g) 0 := by
  let a := ‖((Matrix.GeneralLinearGroup.det g : ℂˣ) : ℂ)‖
  let B := rowB g
  let A := ‖(g : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖ ^ 2
  let e := 1 + 2 * s
  have ha : 0 < a := norm_pos_iff.mpr (Matrix.GeneralLinearGroup.det g).ne_zero
  have hB : 0 < B := rowB_pos g
  have hz : rowB (g * boost 0) = B := by simp [boost_zero, B]
  have hq := ((Real.hasDerivAt_exp (0 : ℝ)).const_mul a).div
    (boost_bottom_hasDerivAt g) (by rw [hz]; exact hB.ne')
  have hp := hq.rpow_const (p := e) (Or.inl (by change a * Real.exp 0 / rowB (g * boost 0) ≠ 0; rw [hz]; positivity))
  have hh := hp.ofReal_comp
  have he : (fun t : ℝ => sphericalSection s (g * boost t)) =
      fun t : ℝ => (((a * Real.exp t / rowB (g * boost t)) ^ e : ℝ) : ℂ) := by
    funext t
    change (Real.rpow _ _ : ℂ) = _
    rw [boost_det_norm]
    rfl
  rw [he]
  convert hh using 1
  simp only [Real.exp_zero, mul_one, hz, Pi.div_apply]
  change -((e : ℝ) : ℂ) * rowZ g * ((a / B) ^ e : ℝ) = _
  have hepow : (a / B) ^ e = (a / B) ^ (e - 1) * (a / B) := by
    conv_rhs => rhs; rw [← Real.rpow_one (a / B)]
    rw [← Real.rpow_add (div_pos ha hB)]
    congr 1; ring
  rw [hepow]
  dsimp [rowZ, B, A, rowB]
  push_cast
  field_simp
  ring

theorem harmonic_boost_hasDerivAt (s : ℝ) (ℓ : ℕ) (g : ComplexGL2) :
    HasDerivAt (fun t : ℝ => harmonicSection s ℓ (g * boost t))
      (-(((ℓ : ℝ) + 1 + 2 * s : ℝ) : ℂ) * rowZ g * harmonicSection s ℓ g) 0 := by
  have hh := (boost_spherical_hasDerivAt s g).mul ((boost_transverse_hasDerivAt g).pow ℓ)
  simp only [boost_zero, mul_one] at hh
  change HasDerivAt (fun t : ℝ => sphericalSection s (g * boost t) * rowW (g * boost t) ^ ℓ) _ 0
  convert hh using 1
  change -(((ℓ : ℝ) + 1 + 2 * s : ℝ) : ℂ) * rowZ g *
    (sphericalSection s g * rowW g ^ ℓ) = _
  push_cast
  cases ℓ with
  | zero => simp
  | succ n =>
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, Pi.pow_apply,
      boost_zero, Units.val_one, Matrix.mul_one, pow_succ]
    ring
theorem rowZ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) rowZ {m | m.det ≠ 0} := by
  have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun m : Matrix (Fin 2) (Fin 2) ℂ => m 1 0) := by fun_prop
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun m : Matrix (Fin 2) (Fin 2) ℂ => m 1 1) := by fun_prop
  have hb : ContDiff ℝ (⊤ : ℕ∞) rowB := (h0.norm_sq (𝕜 := ℂ)).add (h1.norm_sq (𝕜 := ℂ))
  unfold rowZ
  simp only [div_eq_mul_inv]
  apply ContDiffOn.mul
  · exact (Complex.ofRealCLM.contDiff.comp ((h0.norm_sq (𝕜 := ℂ)).sub (h1.norm_sq (𝕜 := ℂ)))).contDiffOn
  · apply ContDiffOn.inv (Complex.ofRealCLM.contDiff.comp hb).contDiffOn
    intro m hm
    exact Complex.ofReal_ne_zero.mpr (rowB_pos (Matrix.GeneralLinearGroup.mkOfDetNeZero m hm)).ne'

theorem rowZ_left (a d : ℂˣ) (b : ℂ) (g : ComplexGL2) :
    rowZ (upperTriangular a d b * g) = rowZ g := by
  have hup : (upperTriangular a d b : Matrix (Fin 2) (Fin 2) ℂ) = !![(a : ℂ), b; 0, (d : ℂ)] := rfl
  change rowZ ((upperTriangular a d b : Matrix (Fin 2) (Fin 2) ℂ) * (g : Matrix (Fin 2) (Fin 2) ℂ)) = _
  rw [hup]
  simp [rowZ, rowB, Matrix.mul_apply, Fin.sum_univ_two, norm_mul, mul_pow]
  push_cast
  have hd : (‖(d : ℂ)‖ ^ 2 : ℂ) ≠ 0 := by
    exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr d.ne_zero))
  rw [← mul_sub, ← mul_add, mul_div_mul_left _ _ hd]

noncomputable def raisedSection (s : ℝ) (ℓ : ℕ) : PrincipalSeries s :=
  ⟨fun g => -(((ℓ : ℂ) + 1 + 2 * (s : ℂ))) * rowZ g * harmonicSection s ℓ g, by
    apply (principalSeries_mem_iff s _).mpr
    constructor
    · intro a d b g
      dsimp only
      rw [Matrix.GeneralLinearGroup.coe_mul, rowZ_left,
        (harmonicSection s ℓ).property.1]
      ring
    · have hs := ((principalSeries_mem_iff s _).mp (harmonicSection s ℓ).property).2
      have hh := ((contDiffOn_const (c := -((ℓ : ℂ) + 1 + 2 * (s : ℂ)))).mul rowZ_smooth).mul hs
      apply hh.congr
      intro m hm
      change m.det ≠ 0 at hm
      simp only [matrixFunction, dif_pos hm]
      rfl⟩

end RaisingCalculation

private theorem matrixFunction_gl (f : ComplexGL2 → ℂ) (g : ComplexGL2) :
    matrixFunction f (g : Matrix (Fin 2) (Fin 2) ℂ) = f g := by
  unfold matrixFunction
  rw [dif_pos (Matrix.GeneralLinearGroup.det_ne_zero g)]
  congr 1
  apply Units.ext
  rfl

set_option maxHeartbeats 1500000 in
private theorem boost_quotient_tendsto (s : ℝ) (u D : PrincipalSeries s)
    (hd : ∀ g : ComplexGL2, HasDerivAt (fun t : ℝ => u (g * RaisingCalculation.boost t)) (D g) 0) :
    Tendsto (fun t : ℝ => (t⁻¹ : ℂ) • (rightTranslate s (RaisingCalculation.boost t) u - u))
      (𝓝[≠] (0 : ℝ)) (𝓝 D) := by
  let F : ℝ × ℂ → ℂ := fun p => u (weyl * upperUnipotent p.2 * RaisingCalculation.boost p.1)
  let H : ℝ × ℂ → ℂ := fun p => u (lowerUnipotent p.2 * RaisingCalculation.boost p.1)
  have hs := ((principalSeries_mem_iff s (u : ComplexGL2 → ℂ)).mp u.property).2
  have hF : ContDiff ℝ (⊤ : ℕ∞) F := by
    let M : ℝ × ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun p =>
      (weyl * upperUnipotent p.2 * RaisingCalculation.boost p.1 : ComplexGL2)
    have he : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℂ => (Real.exp p.1 : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp contDiff_fst)
    have hM : ContDiff ℝ (⊤ : ℕ∞) M := by
      apply contDiff_pi.mpr
      intro i
      apply contDiff_pi.mpr
      intro j
      fin_cases i <;> fin_cases j <;>
        simp [-Complex.ofReal_exp, M, RaisingCalculation.boost, RaisingCalculation.boostUnit, diagonal,
          weyl, upperUnipotent, Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] <;> fun_prop (disch := assumption)
    have h := hs.comp_contDiff hM (fun p => Matrix.GeneralLinearGroup.det_ne_zero _)
    convert h using 1
    funext p
    exact (matrixFunction_gl u _).symm
  have hH : ContDiff ℝ (⊤ : ℕ∞) H := by
    let M : ℝ × ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun p =>
      (lowerUnipotent p.2 * RaisingCalculation.boost p.1 : ComplexGL2)
    have he : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℂ => (Real.exp p.1 : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp contDiff_fst)
    have hM : ContDiff ℝ (⊤ : ℕ∞) M := by
      apply contDiff_pi.mpr
      intro i
      apply contDiff_pi.mpr
      intro j
      fin_cases i <;> fin_cases j <;>
        simp [-Complex.ofReal_exp, M, RaisingCalculation.boost, RaisingCalculation.boostUnit, diagonal,
          lowerUnipotent, Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] <;> fun_prop (disch := assumption)
    have h := hs.comp_contDiff hM (fun p => Matrix.GeneralLinearGroup.det_ne_zero _)
    convert h using 1
    funext p
    exact (matrixFunction_gl u _).symm
  have hPF : (fun x => RaisingTopology.SmoothQuotient.partialT F (0,x)) = openCoordinate D := by
    funext x
    exact (RaisingTopology.SmoothQuotient.partialT_deriv F hF 0 x).unique (hd (weyl * upperUnipotent x))
  have hPH : (fun x => RaisingTopology.SmoothQuotient.partialT H (0,x)) = infinityCoordinate D := by
    funext x
    exact (RaisingTopology.SmoothQuotient.partialT_deriv H hH 0 x).unique (hd (lowerUnipotent x))
  have hzero : ∀ x, F (0,x) = openCoordinate u x ∧ H (0,x) = infinityCoordinate u x := by
    intro x
    simp [F, H, RaisingCalculation.boost_zero, openCoordinate, infinityCoordinate]
  have ht : WithSeminorms (chartSeminorm s) := ⟨rfl⟩
  rw [ht.tendsto_nhds]
  intro n ε hε
  have hS : IsCompact (Metric.closedBall (0 : ℂ) 1) := isCompact_closedBall _ _
  have hne : (Metric.closedBall (0 : ℂ) 1).Nonempty := ⟨0, by simp⟩
  have hf := RaisingTopology.SmoothQuotient.sup_jet_error_tendsto F hF n _ hS hne
  have hh := RaisingTopology.SmoothQuotient.sup_jet_error_tendsto H hH n _ hS hne
  simp only [show ∀ x, RaisingTopology.SmoothQuotient.partialT F (0,x) = openCoordinate D x
    from fun x => congrFun hPF x] at hf
  simp only [show ∀ x, RaisingTopology.SmoothQuotient.partialT H (0,x) = infinityCoordinate D x
    from fun x => congrFun hPH x] at hh
  have heF (t : ℝ) : openCoordinate ((t⁻¹ : ℂ) • (rightTranslate s (RaisingCalculation.boost t) u - u) - D) =
      fun x => t⁻¹ • (F (t,x) - F (0,x)) - openCoordinate D x := by
    funext x
    simp only [openCoordinate, Submodule.coe_sub, Submodule.coe_smul_of_tower, Pi.sub_apply, Pi.smul_apply]
    rw [(hzero x).1]
    simp [F, rightTranslate, openCoordinate, Complex.real_smul, Complex.ofReal_inv]
  have heH (t : ℝ) : infinityCoordinate ((t⁻¹ : ℂ) • (rightTranslate s (RaisingCalculation.boost t) u - u) - D) =
      fun x => t⁻¹ • (H (t,x) - H (0,x)) - infinityCoordinate D x := by
    funext x
    simp only [infinityCoordinate, Submodule.coe_sub, Submodule.coe_smul_of_tower, Pi.sub_apply, Pi.smul_apply]
    rw [(hzero x).2]
    simp [H, rightTranslate, infinityCoordinate, Complex.real_smul, Complex.ofReal_inv]
  have hlim : Tendsto (fun t : ℝ => chartSeminorm s n
      ((t⁻¹ : ℂ) • (rightTranslate s (RaisingCalculation.boost t) u - u) - D))
        (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    change Tendsto (fun t => max (sSup ((fun x => ‖iteratedFDeriv ℝ n (openCoordinate _) x‖)
      '' Metric.closedBall (0 : ℂ) 1)) (sSup ((fun x => ‖iteratedFDeriv ℝ n (infinityCoordinate _) x‖)
      '' Metric.closedBall (0 : ℂ) 1))) _ _
    simp only [Submodule.coe_sub, Submodule.coe_smul_of_tower, heF, heH]
    convert hf.max hh using 1 <;> simp
  exact (tendsto_order.mp hlim).2 ε hε

theorem nonzero_adjacent_raising (s : ℝ) (n : ℕ)
    (hcoeff : ((n : ℂ) + 1 + 2 * (s : ℂ)) ≠ 0)
    (U : Submodule ℂ (PrincipalSeries s))
    (hclosed : IsClosed (U : Set (PrincipalSeries s)))
    (hinv : ∀ (g : ComplexPGL2) (f : PrincipalSeries s), f ∈ U → KPCplxPrincipalSeriesCharts.pi s g f ∈ U)
    (hn : harmonicKType s n ≤ U) :
    ∃ v : PrincipalSeries s, v ∈ U ∧ v ∈ harmonicKType s (n + 1) ∧ v ≠ 0 := by
  let u := RaisingCalculation.harmonicSection s n
  let v := RaisingCalculation.raisedSection s n
  have hv (g : ComplexGL2) : v g = -((n : ℂ) + 1 + 2 * (s : ℂ)) *
      RaisingCalculation.rowZ g * RaisingCalculation.harmonicSection s n g := rfl
  have hder (g : ComplexGL2) : HasDerivAt (fun t : ℝ => u (g * RaisingCalculation.boost t)) (v g) 0 := by
    convert RaisingCalculation.harmonic_boost_hasDerivAt s n g using 1 <;> push_cast
    rfl
  have hu : u ∈ U := hn (RaisingCalculation.harmonicSection_harmonic s n)
  have hlim := boost_quotient_tendsto s u v hder
  have hmem : ∀ t : ℝ, (t⁻¹ : ℂ) • (rightTranslate s (RaisingCalculation.boost t) u - u) ∈ U := by
    intro t
    apply U.smul_mem
    apply U.sub_mem _ hu
    simpa only [pi_mk] using hinv (Matrix.ProjGenLinGroup.mk (RaisingCalculation.boost t)) u hu
  have hvU : v ∈ U := hclosed.mem_of_tendsto hlim (Filter.Eventually.of_forall hmem)
  exact ⟨v, hvU, RaisingCalculation.height_harmonic_of_formula s n _ v hv,
    RaisingCalculation.height_ne_zero_of_formula s n _ (neg_ne_zero.mpr hcoeff) v hv⟩

end DedekindZetaZeroFree.KPCplxHarmonicPropagation

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Sphere.FractionalIntegrals.NormalizedKernel
section






namespace DedekindZetaZeroFree.ComplexFractionalInverse
open MeasureTheory Set
open scoped RealInnerProductSpace

abbrev Ambient := EuclideanSpace ℝ (Fin 3)
abbrev Sphere := ↥(Metric.sphere (0 : Ambient) 1)

noncomputable def sphereArea : Measure Sphere :=
  ((volume : Measure Ambient).toSphere Set.univ)⁻¹ •
    (volume : Measure Ambient).toSphere

noncomputable def fractionalKernel (α : ℝ) (x y : Sphere) : ℝ :=
  α * Real.rpow ((1 - inner ℝ (x : Ambient) (y : Ambient)) / 2) (α - 1)

noncomputable def fractionalIntegral (α : ℝ) (F : Sphere → ℂ) (x : Sphere) : ℂ :=
  ∫ y : Sphere, (fractionalKernel α x y : ℂ) * F y ∂sphereArea

noncomputable def sphericalScalar (β : ℂˣ) : ℝ :=
  3 * KPCplxCharacterHaar.characterScale β / 2

theorem sphericalScalar_eq_eigenvalue_zero (β : ℂˣ) :
    sphericalScalar β = KPCplxIntertwinerEigenvalues.eigenvalue β 0 :=
  (KPCplxIntertwinerEigenvalues.eigenvalue_zero β).1.symm

theorem sphericalScalar_pos (β : ℂˣ) : 0 < sphericalScalar β := by
  rw [sphericalScalar_eq_eigenvalue_zero]
  exact (KPCplxIntertwinerEigenvalues.eigenvalue_zero β).2

theorem sphereArea_isProbabilityMeasure : IsProbabilityMeasure sphereArea := by
  constructor
  rw [sphereArea, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel
    (Measure.measure_univ_pos.mpr (Measure.toSphere_ne_zero volume)).ne'
    (measure_ne_top _ _)

theorem fractionalKernel_nonneg (α : ℝ) (hα : 0 < α) (x y : Sphere) :
    0 ≤ fractionalKernel α x y := by
  apply mul_nonneg hα.le
  apply Real.rpow_nonneg
  apply div_nonneg _ (by norm_num)
  have h : inner ℝ (x : Ambient) (y : Ambient) ≤ 1 := by
    calc
      _ ≤ ‖(x : Ambient)‖ * ‖(y : Ambient)‖ := real_inner_le_norm _ _
      _ = 1 := by simp [mem_sphere_zero_iff_norm.mp x.property,
        mem_sphere_zero_iff_norm.mp y.property]
  linarith

@[simp] theorem fractionalKernel_one (x y : Sphere) : fractionalKernel 1 x y = 1 := by
  simp [fractionalKernel]

private lemma interval_kernel_integrable (α : ℝ) (hα : 0 < α) :
    Integrable (fun t : ℝ => α * t ^ (α - 1)) (volume.restrict (Icc 0 1)) := by
  have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
    (r := α - 1) (by linarith)).const_mul α
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mp h

private lemma interval_kernel_mass (α : ℝ) (hα : 0 < α) :
    (∫ t : ℝ in Icc 0 1, α * t ^ (α - 1)) = 1 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
    intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith))]
  simp [Real.zero_rpow hα.ne', hα.ne']

theorem fractionalKernel_mass_of_projection (α : ℝ) (hα : 0 < α) (x : Sphere)
    (hprojection : Measure.map
      (fun y : Sphere => (1 - inner ℝ (x : Ambient) (y : Ambient)) / 2) sphereArea =
      (volume : Measure ℝ).restrict (Icc 0 1)) :
    Integrable (fractionalKernel α x) sphereArea ∧
    (∫ y : Sphere, fractionalKernel α x y ∂sphereArea) = 1 := by
  let p : Sphere → ℝ := fun y => (1 - inner ℝ (x : Ambient) (y : Ambient)) / 2
  have hp : Measurable p := by dsimp [p]; fun_prop
  have hi : Integrable (fun t : ℝ => α * t ^ (α - 1)) (Measure.map p sphereArea) := by
    rw [show Measure.map p sphereArea = _ from hprojection]
    exact interval_kernel_integrable α hα
  constructor
  · exact (integrable_map_measure hi.aestronglyMeasurable hp.aemeasurable).mp hi
  · have h := integral_map hp.aemeasurable hi.aestronglyMeasurable
    rw [show Measure.map p sphereArea = _ from hprojection] at h
    exact h.symm.trans (interval_kernel_mass α hα)

theorem fractionalKernel_mass (α : ℝ) (hα : 0 < α) :
    IsProbabilityMeasure sphereArea ∧
      ∀ x : Sphere, Integrable (fractionalKernel α x) sphereArea ∧
        (∀ y : Sphere, 0 ≤ fractionalKernel α x y) ∧
        (∫ y : Sphere, fractionalKernel α x y ∂sphereArea) = 1 := by
  refine ⟨sphereArea_isProbabilityMeasure, fun x => ?_⟩
  have hprojection : Measure.map
      (fun y : Sphere => (1 - inner ℝ (x : Ambient) (y : Ambient)) / 2) sphereArea =
      (volume : Measure ℝ).restrict (Icc 0 1) :=
    (KernelMass.normalized_area_projection_rotation 3 0 x).trans
      KernelMass.normalized_area_coordinate_projection
  obtain ⟨hi, hm⟩ := fractionalKernel_mass_of_projection α hα x hprojection
  exact ⟨hi, fractionalKernel_nonneg α hα x, hm⟩

end DedekindZetaZeroFree.ComplexFractionalInverse

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Fourier.SphericalFractionalIntegrals.Smoothness
section






namespace DedekindZetaZeroFree.ComplexFractionalInverse.RotationCalculus

noncomputable def rawRadialExtension (F : Sphere → ℂ) (x : Ambient) : ℂ :=
  if hx : x ≠ 0 then
    F ⟨‖x‖⁻¹ • x, by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩
  else 0

def RawSphereSmooth (F : Sphere → ℂ) : Prop :=
  ContDiffOn ℝ (⊤ : ℕ∞) (rawRadialExtension F) {x : Ambient | x ≠ 0}

open MeasureTheory Set Filter Metric
open scoped Topology
universe u
variable {P E : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
private lemma local_bound {s : Set P} (hs : IsOpen s) {x : P} (hx : x ∈ s)
    {g : P × Ambient → E} (hg : ContinuousOn g (s ×ˢ {y : Ambient | y ≠ 0})) :
    ∃ u ∈ 𝓝 x, u ⊆ s ∧ ∃ C : ℝ, ∀ z ∈ u, ∀ y : Sphere, ‖g (z,y)‖ ≤ C := by
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (hs.mem_nhds hx)
  let u := closedBall x (r / 2)
  have hu : u ⊆ s := fun z hz => hsub (by
    apply mem_ball.mpr
    exact lt_of_le_of_lt (mem_closedBall.mp hz) (by linarith))
  have hk : IsCompact (u ×ˢ Metric.sphere (0 : Ambient) 1) :=
    (isCompact_closedBall (x := x) (r := r / 2)).prod (isCompact_sphere _ _)
  have hgc : ContinuousOn g (u ×ˢ Metric.sphere (0 : Ambient) 1) := hg.mono (by
    rintro ⟨z,y⟩ ⟨hz,hy⟩
    refine ⟨hu hz, ?_⟩
    have hy' := mem_sphere_zero_iff_norm.mp hy
    intro he; change (y : Ambient) = 0 at he; simp [he] at hy')
  obtain ⟨C,hC⟩ := hk.bddAbove_image (hgc.norm)
  refine ⟨u, closedBall_mem_nhds x (by linarith), hu, C, ?_⟩
  intro z hz y
  exact hC (mem_image_of_mem _ ⟨hz,y.property⟩)

private lemma sphere_cont {s : Set P} {g : P × Ambient → E}
    (hg : ContinuousOn g (s ×ˢ {y : Ambient | y ≠ 0})) {x : P} (hx : x ∈ s) :
    Continuous (fun y : Sphere => g (x,y)) := by
  apply hg.comp_continuous (continuous_const.prodMk continuous_subtype_val)
  intro y
  refine ⟨hx, ?_⟩
  have hy := mem_sphere_zero_iff_norm.mp y.property
  intro he; change (y : Ambient) = 0 at he; simp [he] at hy

private lemma sphere_integrable {s : Set P} {g : P × Ambient → E}
    (hg : ContinuousOn g (s ×ˢ {y : Ambient | y ≠ 0})) {x : P} (hx : x ∈ s)
    {k : Sphere → ℝ} (hk : Integrable k sphereArea) :
    Integrable (fun y : Sphere => k y • g (x,y)) sphereArea := by
  have hc := sphere_cont hg hx
  have hb := isCompact_univ.bddAbove_image hc.norm.continuousOn
  obtain ⟨C,hC⟩ := hb
  exact hk.smul_bdd C hc.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun y => hC (mem_image_of_mem _ (mem_univ y))))

private lemma integral_continuous {s : Set P} (hs : IsOpen s)
    {g : P × Ambient → E} (hg : ContinuousOn g (s ×ˢ {y : Ambient | y ≠ 0}))
    {k : Sphere → ℝ} (hk : Integrable k sphereArea) :
    ContinuousOn (fun x => ∫ y : Sphere, k y • g (x,y) ∂sphereArea) s := by
  intro x hx
  obtain ⟨u, hu, hus, C, hC⟩ := local_bound hs hx hg
  apply ContinuousAt.continuousWithinAt
  apply tendsto_integral_filter_of_dominated_convergence (bound := fun y => ‖k y‖ * C)
  · filter_upwards [hu] with z hz
    exact (sphere_integrable hg (hus hz) hk).aestronglyMeasurable
  · filter_upwards [hu] with z hz
    exact Eventually.of_forall (fun y => by
      rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hC z hz y) (norm_nonneg _))
  · exact hk.norm.mul_const C
  · apply Eventually.of_forall
    intro y
    change Tendsto (fun z : P => k y • g (z,(y : Ambient))) (𝓝 x) (𝓝 (k y • g (x,y)))
    apply (continuousAt_const.smul _)
    have hn : (y : Ambient) ≠ 0 := by
      have hn := mem_sphere_zero_iff_norm.mp y.property
      intro he; simp [he] at hn
    have hc : ContinuousAt (fun z : P => g (z,(y : Ambient))) x :=
      (hg.continuousAt ((hs.prod isOpen_ne).mem_nhds (show (x,(y : Ambient)) ∈ s ×ˢ {y : Ambient | y ≠ 0} from ⟨hx,hn⟩))).comp (f := fun z : P => (z,(y : Ambient)))
        (show ContinuousAt (fun z : P => (z,(y : Ambient))) x from continuousAt_id.prodMk continuousAt_const)
    exact hc

private lemma integral_hasFDerivAt {s : Set P} (hs : IsOpen s)
    {g : P × Ambient → E} (hg : ContDiffOn ℝ 1 g (s ×ˢ {y : Ambient | y ≠ 0}))
    {k : Sphere → ℝ} (hk : Integrable k sphereArea) {x : P} (hx : x ∈ s) :
    HasFDerivAt (fun x => ∫ y : Sphere, k y • g (x,y) ∂sphereArea)
      (∫ y : Sphere, k y • (fderiv ℝ g (x,y)).comp (ContinuousLinearMap.inl ℝ P Ambient)
        ∂sphereArea) x := by
  let g' : P × Ambient → P →L[ℝ] E := fun q =>
    (fderiv ℝ g q).comp (ContinuousLinearMap.inl ℝ P Ambient)
  have hgc : ContinuousOn g' (s ×ˢ {y : Ambient | y ≠ 0}) := by
    exact (hg.continuousOn_fderiv_of_isOpen (hs.prod isOpen_ne) le_rfl).clm_comp
      continuousOn_const
  obtain ⟨u, hu, hus, C, hC⟩ := local_bound hs hx hgc
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le (s := u)
    (F' := fun z y => k y • g' (z,y)) (bound := fun y => ‖k y‖ * C) hu
  · filter_upwards [hu] with z hz
    exact (sphere_integrable hg.continuousOn (hus hz) hk).aestronglyMeasurable
  · exact sphere_integrable hg.continuousOn hx hk
  · exact (sphere_integrable hgc hx hk).aestronglyMeasurable
  · exact Eventually.of_forall (fun y z hz => by
      rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hC z hz y) (norm_nonneg _))
  · exact hk.norm.mul_const C
  · apply Eventually.of_forall
    intro y z hz
    have hn : (y : Ambient) ≠ 0 := by
      have hn := mem_sphere_zero_iff_norm.mp y.property
      intro he; simp [he] at hn
    have hd := (hg.contDiffAt ((hs.prod isOpen_ne).mem_nhds (show (z,(y : Ambient)) ∈ s ×ˢ {y : Ambient | y ≠ 0} from ⟨hus hz,hn⟩))).differentiableAt
      (by norm_num)
    exact (hd.hasFDerivAt.comp z
      ((hasFDerivAt_id z).prodMk (hasFDerivAt_const (y : Ambient) z))).const_smul (k y)

theorem weighted_sphere_integral_contDiff {s : Set P} (hs : IsOpen s)
    {g : P × Ambient → E} {n : ℕ∞}
    (hg : ContDiffOn ℝ n g (s ×ˢ {y : Ambient | y ≠ 0}))
    {k : Sphere → ℝ} (hk : Integrable k sphereArea) :
    ContDiffOn ℝ n (fun x => ∫ y : Sphere, k y • g (x,y) ∂sphereArea) s := by
  induction n using ENat.nat_induction generalizing E with
  | zero => exact contDiffOn_zero.mpr (integral_continuous hs hg.continuousOn hk)
  | succ n ih =>
    let g' : P × Ambient → P →L[ℝ] E := fun q =>
      (fderiv ℝ g q).comp (ContinuousLinearMap.inl ℝ P Ambient)
    have hg' : ContDiffOn ℝ (n : ℕ∞) g' (s ×ˢ {y : Ambient | y ≠ 0}) := by
      exact ((ContinuousLinearMap.compL ℝ P (P × Ambient) E).contDiff.comp_contDiffOn
        (hg.fderiv_of_isOpen (m := (n : ℕ∞)) (hs.prod isOpen_ne) (by simp))).clm_apply contDiffOn_const
    have hd : ∀ x ∈ s, HasFDerivAt
        (fun x => ∫ y : Sphere, k y • g (x,y) ∂sphereArea)
        (∫ y : Sphere, k y • g' (x,y) ∂sphereArea) x :=
      fun x hx => integral_hasFDerivAt hs (hg.of_le (by exact_mod_cast Nat.succ_pos n)) hk hx
    change ContDiffOn ℝ (((n : ℕ∞) : WithTop ℕ∞) + 1)
      (fun x => ∫ y : Sphere, k y • g (x,y) ∂sphereArea) s
    rw [contDiffOn_succ_iff_fderiv_of_isOpen hs]
    refine ⟨fun x hx => (hd x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact (ih (E := P →L[ℝ] E) (g := g') hg').congr (fun x hx => (hd x hx).fderiv)
  | top ih =>
    rw [contDiffOn_infty] at hg ⊢
    exact fun n => ih n (hg n)

open MeasureTheory Set Filter Metric
open scoped Topology Pointwise RealInnerProductSpace
private theorem sphere_norm (x : Sphere) : ‖(x : Ambient)‖ = 1 :=
  mem_sphere_zero_iff_norm.mp x.property
private theorem sphere_ne (x : Sphere) : (x : Ambient) ≠ 0 := by
  intro h; have := sphere_norm x; simp [h] at this
private theorem radial_sphere (F : Sphere → ℂ) (x : Sphere) : rawRadialExtension F x = F x := by
  simp only [rawRadialExtension, dif_pos (sphere_ne x), sphere_norm, inv_one, one_smul]
noncomputable def ortho (e : Ambient ≃ₗᵢ[ℝ] Ambient) : Sphere ≃ₜ Sphere :=
  e.toHomeomorph.subtype (fun x => by
    change ‖x - 0‖ = 1 ↔ ‖e x - 0‖ = 1
    simp only [sub_zero, e.norm_map])
private theorem ortho_mp (e : Ambient ≃ₗᵢ[ℝ] Ambient) :
    MeasurePreserving (ortho e) sphereArea sphereArea := by
  have hraw : MeasurePreserving (ortho e) volume.toSphere volume.toSphere := by
    refine ⟨(ortho e).measurable, Measure.ext fun s hs => ?_⟩
    rw [(ortho e).measurableEmbedding.map_apply,
      Measure.toSphere_apply' _ ((ortho e).measurable hs), Measure.toSphere_apply' _ hs]
    congr 1
    have hset : Ioo (0 : ℝ) 1 • (Subtype.val '' ((ortho e) ⁻¹' s)) =
        e ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
      ext z
      constructor
      · rintro ⟨t, ht, _, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨t, ht, e y, ⟨ortho e y, hy, rfl⟩, by simp⟩
      · rintro ⟨t, ht, _, ⟨y, hy, rfl⟩, heq⟩
        refine ⟨t, ht, e.symm y, ⟨(ortho e).symm y, ?_, rfl⟩, ?_⟩
        · simpa using hy
        · have := congrArg e.symm heq
          simpa using this
    rw [hset]
    exact e.measurePreserving.measure_preimage_emb e.toHomeomorph.measurableEmbedding _
  exact hraw.smul_measure _
private theorem integral_ortho (α : ℝ) (e : Ambient ≃ₗᵢ[ℝ] Ambient)
    (F : Sphere → ℂ) (x : Sphere) :
    fractionalIntegral α F (ortho e x) =
      fractionalIntegral α (fun y => F (ortho e y)) x := by
  unfold fractionalIntegral
  rw [← (ortho_mp e).integral_comp (ortho e).measurableEmbedding]
  congr 1
  funext y
  change (fractionalKernel α (ortho e x) (ortho e y) : ℂ) * _ = _
  have hk : fractionalKernel α (ortho e x) (ortho e y) = fractionalKernel α x y := by
    simp only [fractionalKernel]
    change α * Real.rpow ((1 - inner ℝ (e x) (e y)) / 2) (α - 1) = _
    rw [e.inner_map_map]
  rw [hk]
noncomputable def normalize (x : Ambient) : Ambient := ‖x‖⁻¹ • x
private theorem normalize_smooth :
    ContDiffOn ℝ (⊤ : ℕ∞) normalize {x : Ambient | x ≠ 0} := by
  intro x hx
  exact (((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id).contDiffWithinAt
private theorem normalize_norm {x : Ambient} (hx : x ≠ 0) : ‖normalize x‖ = 1 := by
  simp only [normalize, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
noncomputable def localOrthogonal (z : Sphere) (x : Ambient) : Ambient ≃ₗᵢ[ℝ] Ambient :=
  (ℝ ∙ ((z : Ambient) - normalize x))ᗮ.reflection
def sectionDomain (z : Sphere) : Set Ambient :=
  {x | x ≠ 0 ∧ (z : Ambient) - normalize x ≠ 0}
private theorem section_smooth (z : Sphere) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun q : Ambient × Ambient => localOrthogonal z q.1 q.2)
      (sectionDomain z ×ˢ {y : Ambient | y ≠ 0}) := by
  have hn : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : Ambient × Ambient => normalize q.1)
      (sectionDomain z ×ˢ {y : Ambient | y ≠ 0}) :=
    normalize_smooth.comp contDiffOn_fst (fun q hq => hq.1.1)
  have hv : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : Ambient × Ambient => (z : Ambient) - normalize q.1)
      (sectionDomain z ×ˢ {y : Ambient | y ≠ 0}) := contDiffOn_const.sub hn
  have hnv : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : Ambient × Ambient => ‖(z : Ambient) - normalize q.1‖)
      (sectionDomain z ×ˢ {y : Ambient | y ≠ 0}) := by
    intro q hq
    exact (contDiffAt_norm ℝ hq.1.2).comp_contDiffWithinAt q (hv q hq)
  have hh := hv.inner ℝ contDiffOn_snd
  have hi := (hnv.pow 2).inv (fun q hq => pow_ne_zero 2 (norm_ne_zero_iff.mpr hq.1.2))
  have H := contDiffOn_snd.sub (((hh.mul hi).smul hv).const_smul (2 : ℝ))
  apply H.congr
  intro q hq
  simp only [localOrthogonal, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  change -(2 • ((inner ℝ ((z : Ambient) - normalize q.1) q.2 / ‖(z : Ambient) - normalize q.1‖ ^ 2) • ((z : Ambient) - normalize q.1)) - q.2) =
    q.2 - 2 • ((inner ℝ ((z : Ambient) - normalize q.1) q.2 * (‖(z : Ambient) - normalize q.1‖ ^ 2)⁻¹) • ((z : Ambient) - normalize q.1))
  simp only [div_eq_mul_inv]
  module
private theorem section_open (z : Sphere) : IsOpen (sectionDomain z) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨hx, hv⟩ := hx
  have hn : ContinuousAt normalize x :=
    (normalize_smooth.contDiffAt (isOpen_ne.mem_nhds hx)).continuousAt
  have ht : (fun x : Ambient => (z : Ambient) - normalize x) x ≠ 0 := hv
  have h := (continuousAt_const.sub hn).eventually_ne ht
  filter_upwards [isOpen_ne.mem_nhds hx, h] with x hx hv
  exact ⟨hx, hv⟩
private theorem section_maps (z : Sphere) (x : Ambient) (hx : x ∈ sectionDomain z) :
    localOrthogonal z x z = normalize x := by
  exact Submodule.reflection_sub (by rw [sphere_norm, normalize_norm hx.1])

theorem fractionalIntegral_raw_smooth (α : ℝ) (hα : 0 < α)
    (F : Sphere → ℂ) (hF : RawSphereSmooth F) :
    RawSphereSmooth (fractionalIntegral α F) := by
  intro x hx
  let z : Sphere := ⟨-normalize x, by
    rw [mem_sphere_zero_iff_norm, norm_neg, normalize_norm hx]⟩
  have hxD : x ∈ sectionDomain z := by
    refine ⟨hx, ?_⟩
    change -normalize x - normalize x ≠ 0
    intro h
    have he : normalize x = 0 := by
      have h2 : (2 : ℝ) • normalize x = 0 := by
        have hh : normalize x + normalize x = 0 := by
          have := congrArg Neg.neg h
          simpa using this
        simpa [two_smul ℝ] using hh
      exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
    have hn := normalize_norm hx
    simp [he] at hn
  let g : Ambient × Ambient → ℂ := fun q => rawRadialExtension F (localOrthogonal z q.1 q.2)
  have hg : ContDiffOn ℝ (⊤ : ℕ∞) g (sectionDomain z ×ˢ {y : Ambient | y ≠ 0}) := by
    apply hF.comp (section_smooth z)
    intro q hq
    change localOrthogonal z q.1 q.2 ≠ 0
    intro he
    have := congrArg (localOrthogonal z q.1).symm he
    exact hq.2 (by simpa using this)
  have hi := weighted_sphere_integral_contDiff (section_open z) hg
    ((fractionalKernel_mass α hα).2 z).1
  have heq : ∀ w ∈ sectionDomain z,
      rawRadialExtension (fractionalIntegral α F) w =
        ∫ y : Sphere, fractionalKernel α z y • g (w,y) ∂sphereArea := by
    intro w hw
    have hs : rawRadialExtension (fractionalIntegral α F) w =
        fractionalIntegral α F (ortho (localOrthogonal z w) z) := by
      simp only [rawRadialExtension, dif_pos hw.1]
      congr 1
      apply Subtype.ext
      exact (section_maps z w hw).symm
    rw [hs, integral_ortho]
    unfold fractionalIntegral
    apply integral_congr_ae
    exact Eventually.of_forall (fun y => by
      have hf : g (w,y) = F (ortho (localOrthogonal z w) y) :=
        radial_sphere F (ortho (localOrthogonal z w) y)
      dsimp only
      rw [hf]
      rfl)
  have ht := hi.congr heq
  exact (ht.contDiffAt ((section_open z).mem_nhds hxD)).contDiffWithinAt

end DedekindZetaZeroFree.ComplexFractionalInverse.RotationCalculus

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Sphere.ZonalApproximation
section






namespace DedekindZetaZeroFree.ComplexFractionalInverse
open MeasureTheory
open scoped RealInnerProductSpace

noncomputable def rawZonalIntegral (N : ℕ) (F : Sphere → ℂ) (x : Sphere) : ℂ :=
  ∫ y : Sphere, ((N + 1 : ℂ) / 2^N) *
    ((1 + inner ℝ (x : Ambient) (y : Ambient)) : ℂ)^N * F y ∂sphereArea

theorem positiveKernel_uniform_approximation
    [IsProbabilityMeasure sphereArea]
    (K : ℕ → Sphere → Sphere → ℝ) (b : ℝ → ℕ → ℝ)
    (hKcont : ∀ N x, Continuous (K N x))
    (hKnonneg : ∀ N x y, 0 ≤ K N x y)
    (hKmass : ∀ N x, (∫ y : Sphere, K N x y ∂sphereArea) = 1)
    (hbnonneg : ∀ δ, 0 < δ → δ ≤ 1 → ∀ N, 0 ≤ b δ N)
    (hfar : ∀ δ, 0 < δ → δ ≤ 1 → ∀ N x y,
      δ ≤ dist x y → K N x y ≤ b δ N)
    (hconcentration : ∀ δ, 0 < δ → δ ≤ 1 →
      Filter.Tendsto (b δ) Filter.atTop (nhds 0))
    (F : Sphere → ℂ) (hF : Continuous F) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in Filter.atTop, ∀ x : Sphere,
      ‖F x - ∫ y : Sphere, (K N x y : ℂ) * F y ∂sphereArea‖ ≤ ε := by
  intro ε hε
  obtain ⟨C₀, hC₀⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  let C : ℝ := max C₀ 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hbound : ∀ x, ‖F x‖ ≤ C := fun x =>
    (hC₀ x (Set.mem_univ x)).trans (le_max_left _ _)
  obtain ⟨δ₀, hδ₀, hclose⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hF) (ε / 2) (by linarith)
  let δ : ℝ := min δ₀ 1
  have hδ : 0 < δ := lt_min hδ₀ zero_lt_one
  have hδone : δ ≤ 1 := min_le_right _ _
  have htail := (hconcentration δ hδ hδone).eventually_le_const
    (show 0 < ε / (4 * C) from div_pos hε (by positivity))
  filter_upwards [htail] with N hN
  intro x
  have hKi : Integrable (K N x) sphereArea :=
    (hKcont N x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hKc : Continuous (fun y => (K N x y : ℂ)) := by fun_prop
  have hleft : Integrable (fun y => (K N x y : ℂ) * F x) sphereArea :=
    (hKc.mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hright : Integrable (fun y => (K N x y : ℂ) * F y) sphereArea :=
    (hKc.mul hF).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hid : F x - ∫ y, (K N x y : ℂ) * F y ∂sphereArea =
      ∫ y, (K N x y : ℂ) * (F x - F y) ∂sphereArea := by
    simp_rw [mul_sub]
    rw [integral_sub hleft hright, integral_mul_const, integral_complex_ofReal,
      hKmass N x]
    simp
  rw [hid]
  calc
    ‖∫ y, (K N x y : ℂ) * (F x - F y) ∂sphereArea‖ ≤
        ∫ y, (ε / 2) * K N x y + b δ N * (2 * C) ∂sphereArea := by
      apply norm_integral_le_of_norm_le
        ((hKi.const_mul (ε / 2)).add (integrable_const _))
      apply Filter.Eventually.of_forall
      intro y
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hKnonneg N x y)]
      by_cases hnear : dist x y < δ
      · have he : ‖F x - F y‖ ≤ ε / 2 := by
          simpa only [dist_eq_norm] using (show dist (F x) (F y) < ε / 2 from
            hclose (hnear.trans_le (min_le_left _ _))).le
        calc
          K N x y * ‖F x - F y‖ ≤ K N x y * (ε / 2) :=
            mul_le_mul_of_nonneg_left he (hKnonneg N x y)
          _ ≤ (ε / 2) * K N x y + b δ N * (2 * C) := by
            have := mul_nonneg (hbnonneg δ hδ hδone N) (show 0 ≤ 2 * C by positivity)
            nlinarith
      · have he : ‖F x - F y‖ ≤ 2 * C :=
          (norm_sub_le _ _).trans (by have := hbound x; have := hbound y; linarith)
        have hk := hfar δ hδ hδone N x y (le_of_not_gt hnear)
        calc
          K N x y * ‖F x - F y‖ ≤ K N x y * (2 * C) :=
            mul_le_mul_of_nonneg_left he (hKnonneg N x y)
          _ ≤ b δ N * (2 * C) := mul_le_mul_of_nonneg_right hk (by positivity)
          _ ≤ (ε / 2) * K N x y + b δ N * (2 * C) := by
            have := mul_nonneg (show 0 ≤ ε / 2 by positivity) (hKnonneg N x y)
            linarith
    _ = ε / 2 + b δ N * (2 * C) := by
      rw [integral_add (hKi.const_mul _) (integrable_const _), integral_const_mul,
        hKmass N x]
      simp
    _ ≤ ε := by
      have ht := mul_le_mul_of_nonneg_right hN (show 0 ≤ 2 * C by positivity)
      have hcancel : (ε / (4 * C)) * (2 * C) = ε / 2 := by
        field_simp
        <;> ring
      rw [hcancel] at ht
      linarith

end DedekindZetaZeroFree.ComplexFractionalInverse

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Sphere.LatitudeDisintegration
section






namespace DedekindZetaZeroFree.ComplexFractionalInverse.FunkHecke
open MeasureTheory
open scoped RealInnerProductSpace BoundedContinuousFunction

noncomputable def north : Ambient := EuclideanSpace.single 0 1

@[simp] theorem north_norm : ‖north‖ = 1 := by
  simp [north, PiLp.norm_single]

theorem exists_north_rotation (x : Sphere) :
    ∃ g : Ambient ≃ₗᵢ[ℝ] Ambient, g north = (x : Ambient) := by
  let g := (ℝ ∙ (north - (x : Ambient)))ᗮ.reflection
  refine ⟨g, ?_⟩
  exact Submodule.reflection_sub (by
    rw [north_norm, mem_sphere_zero_iff_norm.mp x.property])

noncomputable def latitudeAmbient (g : Ambient ≃ₗᵢ[ℝ] Ambient) (u θ : ℝ) : Ambient :=
  g (WithLp.toLp 2 ![1 - 2*u,
    Real.sqrt (4*u*(1-u)) * Real.cos θ,
    Real.sqrt (4*u*(1-u)) * Real.sin θ])

theorem latitudeAmbient_norm (g : Ambient ≃ₗᵢ[ℝ] Ambient) (u θ : ℝ)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) : ‖latitudeAmbient g u θ‖ = 1 := by
  have hs : 0 ≤ 4*u*(1-u) := by nlinarith [hu.1, hu.2]
  have hsq := Real.sq_sqrt hs
  have ht := Real.cos_sq_add_sin_sq θ
  have hn : ‖latitudeAmbient g u θ‖ ^ 2 = 1 := by
    rw [latitudeAmbient, g.norm_map, EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_succ, Fin.val_zero, Matrix.cons_val_zero,
      Fin.val_succ, Matrix.cons_val_succ, Fin.sum_univ_zero, add_zero]
    nlinarith [sq_nonneg (Real.sqrt (4*u*(1-u)))]
  nlinarith [norm_nonneg (latitudeAmbient g u θ)]

noncomputable def latitudePoint (g : Ambient ≃ₗᵢ[ℝ] Ambient) (u θ : ℝ) : Sphere :=
  if hu : u ∈ Set.Icc (0 : ℝ) 1 then
    ⟨latitudeAmbient g u θ, mem_sphere_zero_iff_norm.mpr (latitudeAmbient_norm g u θ hu)⟩
  else ⟨g north, mem_sphere_zero_iff_norm.mpr (by rw [g.norm_map, north_norm])⟩

theorem latitudePoint_val (g : Ambient ≃ₗᵢ[ℝ] Ambient) (u θ : ℝ)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    (latitudePoint g u θ : Ambient) = latitudeAmbient g u θ := by
  simp [latitudePoint, hu]

theorem latitudePoint_projection (x : Sphere) (g : Ambient ≃ₗᵢ[ℝ] Ambient)
    (hg : g north = (x : Ambient)) (u θ : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    (1 - inner ℝ (x : Ambient) (latitudePoint g u θ : Ambient)) / 2 = u := by
  rw [latitudePoint_val g u θ hu, ← hg, latitudeAmbient, g.inner_map_map]
  simp [north, EuclideanSpace.inner_single_left]

noncomputable def angleMeasure : Measure ℝ :=
  (ENNReal.ofReal (2 * Real.pi))⁻¹ • volume.restrict (Set.Icc 0 (2 * Real.pi))

instance angleMeasure_isFiniteMeasure : IsFiniteMeasure angleMeasure := by
  exact (volume.restrict (Set.Icc (0 : ℝ) (2 * Real.pi))).smul_finite
    (ENNReal.inv_ne_top.mpr (ne_of_gt (ENNReal.ofReal_pos.mpr
      (mul_pos (by norm_num) Real.pi_pos))))

noncomputable def spinMap (θ : ℝ) : Ambient →ₗ[ℝ] Ambient :=
  (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap.comp
    (LinearMap.pi ![LinearMap.proj 0,
      Real.cos θ • LinearMap.proj 1 - Real.sin θ • LinearMap.proj 2,
      Real.sin θ • LinearMap.proj 1 + Real.cos θ • LinearMap.proj 2])
    |>.comp (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap

private lemma spinMap_apply (θ : ℝ) (v : Ambient) :
    spinMap θ v = WithLp.toLp 2 ![v 0, Real.cos θ * v 1 - Real.sin θ * v 2,
      Real.sin θ * v 1 + Real.cos θ * v 2] := by
  ext i
  fin_cases i <;> simp [spinMap, WithLp.linearEquiv]

lemma spinMap_norm (θ : ℝ) (v : Ambient) : ‖spinMap θ v‖ = ‖v‖ := by
  have ht := Real.cos_sq_add_sin_sq θ
  have he : ‖spinMap θ v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [spinMap_apply]
    simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.sum_univ_zero, add_zero]
    simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    have h := congrArg (fun t : ℝ => t * (v 1 ^ 2 + v 2 ^ 2)) ht
    nlinarith [h]
  nlinarith [norm_nonneg (spinMap θ v), norm_nonneg v]

noncomputable def spin (θ : ℝ) : Ambient ≃ₗᵢ[ℝ] Ambient :=
  LinearIsometryEquiv.ofSurjective
    ({spinMap θ with norm_map' := spinMap_norm θ} : Ambient →ₗᵢ[ℝ] Ambient)
    ((LinearMap.injective_iff_surjective).mp
      ({spinMap θ with norm_map' := spinMap_norm θ} : Ambient →ₗᵢ[ℝ] Ambient).injective)

private lemma spin_apply (θ : ℝ) (v : Ambient) :
    spin θ v = WithLp.toLp 2 ![v 0, Real.cos θ * v 1 - Real.sin θ * v 2,
      Real.sin θ * v 1 + Real.cos θ * v 2] := spinMap_apply θ v

private lemma latitudePoint_measurable (g : Ambient ≃ₗᵢ[ℝ] Ambient) :
    Measurable (fun z : ℝ × ℝ => latitudePoint g z.1 z.2) := by
  classical
  suffices hm : Measurable (fun z : ℝ × ℝ => (latitudePoint g z.1 z.2 : Ambient)) from
    hm.subtype_mk
  change Measurable (fun z : ℝ × ℝ => (latitudePoint g z.1 z.2 : Ambient))
  have h : Measurable (fun z : ℝ × ℝ => latitudeAmbient g z.1 z.2) := by
    unfold latitudeAmbient
    fun_prop
  have he : (fun z : ℝ × ℝ => (latitudePoint g z.1 z.2 : Ambient)) =
      (Set.Icc (0 : ℝ) 1 |> fun s => (Prod.fst ⁻¹' s).piecewise
        (fun z => latitudeAmbient g z.1 z.2) (fun _ => g north)) := by
    funext z
    by_cases hz : z.1 ∈ Set.Icc (0 : ℝ) 1 <;> simp [latitudePoint, hz, Set.piecewise]
  rw [he]
  exact h.piecewise (measurableSet_Icc.preimage measurable_fst) measurable_const

private lemma latitude_spin (u θ t : ℝ) :
    RawSphereProjection.rotation (spin t) (latitudePoint (.refl ℝ Ambient) u θ) =
      latitudePoint (.refl ℝ Ambient) u (θ + t) := by
  apply Subtype.ext
  by_cases hu : u ∈ Set.Icc (0 : ℝ) 1
  · simp only [RawSphereProjection.rotation, latitudePoint_val _ _ _ hu,
      latitudeAmbient, spin_apply]
    ext i
    fin_cases i <;> simp [Real.cos_add, Real.sin_add] <;> ring
  · simp only [RawSphereProjection.rotation, latitudePoint, dif_neg hu]
    rw [spin_apply]
    ext i
    fin_cases i <;> simp [north]

private lemma latitude_periodic (u : ℝ) :
    Function.Periodic (latitudePoint (.refl ℝ Ambient) u) (2 * Real.pi) := by
  intro θ
  apply Subtype.ext
  by_cases hu : u ∈ Set.Icc (0 : ℝ) 1
  · simp [latitudePoint_val _ _ _ hu, latitudeAmbient, Real.cos_add_two_pi,
      Real.sin_add_two_pi]
  · simp [latitudePoint, hu]

private lemma angle_shift (f : ℝ → ℝ) (hf : Function.Periodic f (2 * Real.pi))
    (θ : ℝ) :
    (∫ t, f (θ + t) ∂angleMeasure) = ∫ t, f t ∂angleMeasure := by
  rw [angleMeasure, integral_smul_measure, integral_smul_measure]
  congr 1
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by positivity),
    ← intervalIntegral.integral_of_le (by positivity)]
  simp_rw [add_comm θ]
  rw [intervalIntegral.integral_comp_add_right]
  simpa only [zero_add, add_comm θ] using hf.intervalIntegral_add_eq θ 0

private lemma latitude_surjective (y : Sphere) :
    ∃ θ : ℝ, latitudePoint (.refl ℝ Ambient)
      ((1 - (y : Ambient) 0) / 2) θ = y := by
  let u := (1 - (y : Ambient) 0) / 2
  have hu : u ∈ Set.Icc (0 : ℝ) 1 := by
    obtain ⟨hlo, hhi⟩ := RawSphereProjection.coordinate_bound y 0
    constructor <;> dsimp [u] <;> linarith
  let z : ℂ := ⟨(y : Ambient) 1, (y : Ambient) 2⟩
  have hn : ‖z‖ = Real.sqrt (4*u*(1-u)) := by
    have hy := mem_sphere_zero_iff_norm.mp y.property
    have hs : (y : Ambient) 0 ^ 2 + ((y : Ambient) 1 ^ 2 + (y : Ambient) 2 ^ 2) = 1 := by
      have h := congrArg (fun t : ℝ => t ^ 2) hy
      rw [EuclideanSpace.real_norm_sq_eq] at h
      simpa [Fin.sum_univ_succ] using h
    rw [Complex.norm_def]
    congr 1
    simp only [Complex.normSq, z]
    dsimp [u]
    ring_nf at hs ⊢
    nlinarith
  refine ⟨z.arg, ?_⟩
  apply Subtype.ext
  rw [latitudePoint_val _ _ _ hu]
  ext i
  fin_cases i
  · simp [latitudeAmbient, u]
    ring
  · simpa [latitudeAmbient, ← hn, z] using Complex.norm_mul_cos_arg z
  · simpa [latitudeAmbient, ← hn, z] using Complex.norm_mul_sin_arg z

private lemma spin_preserving (t : ℝ) :
    MeasurePreserving (RawSphereProjection.rotation (spin t)) sphereArea sphereArea := by
  exact (RawSphereProjection.rotation_preserving (spin t)).smul_measure _

private lemma spin_rotation_measurable :
    Measurable (fun z : Sphere × ℝ => RawSphereProjection.rotation (spin z.2) z.1) := by
  suffices hm : Measurable (fun z : Sphere × ℝ =>
      (RawSphereProjection.rotation (spin z.2) z.1 : Ambient)) from hm.subtype_mk
  simp only [RawSphereProjection.rotation, spin_apply]
  fun_prop

private lemma bounded_integrable {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (f : Sphere →ᵇ ℝ) (p : X → Sphere) (hp : Measurable p) :
    Integrable (fun x => f (p x)) μ := by
  apply Integrable.mono' (integrable_const ‖f‖)
    (f.continuous.measurable.comp hp).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => f.norm_coe_le_norm (p x)

private lemma angle_mass : angleMeasure Set.univ = 1 := by
  rw [angleMeasure, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    Real.volume_Icc, sub_zero]
  exact ENNReal.inv_mul_cancel (by positivity) (by finiteness)

private lemma latitude_integral (f : Sphere →ᵇ ℝ) :
    (∫ z : ℝ × ℝ, f (latitudePoint (.refl ℝ Ambient) z.1 z.2)
      ∂((volume.restrict (Set.Icc (0 : ℝ) 1)).prod angleMeasure)) =
      ∫ y : Sphere, f y ∂sphereArea := by
  letI := sphereArea_isProbabilityMeasure
  let p : Sphere → ℝ := fun y => (1 - (y : Ambient) 0) / 2
  let A : ℝ → ℝ := fun u => ∫ t, f (latitudePoint (.refl ℝ Ambient) u t) ∂angleMeasure
  have hlat : Measurable (fun z : ℝ × ℝ => f (latitudePoint (.refl ℝ Ambient) z.1 z.2)) :=
    f.continuous.measurable.comp (latitudePoint_measurable _)
  have hA : StronglyMeasurable A := hlat.stronglyMeasurable.integral_prod_right'
  have hp : Measurable p := by dsimp [p]; fun_prop
  have hmap : Measure.map p sphereArea = volume.restrict (Set.Icc (0 : ℝ) 1) :=
    RawSphereProjection.normalized_coordinate_projection
  rw [integral_prod _ (bounded_integrable _ f _ (latitudePoint_measurable _))]
  change (∫ u, A u ∂volume.restrict (Set.Icc 0 1)) = _
  rw [← hmap, integral_map hp.aemeasurable hA.aestronglyMeasurable]
  have havg (y : Sphere) : A (p y) =
      ∫ t, f (RawSphereProjection.rotation (spin t) y) ∂angleMeasure := by
    obtain ⟨θ, hθ⟩ := latitude_surjective y
    conv_rhs => rw [← hθ]
    simp_rw [latitude_spin]
    exact (angle_shift (fun t => f (latitudePoint (.refl ℝ Ambient) (p y) t))
      ((latitude_periodic (p y)).comp f) θ).symm
  simp_rw [havg]
  have hi : Integrable (fun z : Sphere × ℝ =>
      f (RawSphereProjection.rotation (spin z.2) z.1)) (sphereArea.prod angleMeasure) :=
    bounded_integrable _ f _ spin_rotation_measurable
  rw [integral_integral_swap hi]
  have he (t : ℝ) : (∫ y : Sphere, f (RawSphereProjection.rotation (spin t) y) ∂sphereArea) =
      ∫ y : Sphere, f y ∂sphereArea :=
    by
      have h := integral_map (spin_preserving t).measurable.aemeasurable
        (f.continuous.aestronglyMeasurable (μ := Measure.map
          (RawSphereProjection.rotation (spin t)) sphereArea))
      rw [(spin_preserving t).map_eq] at h
      exact h.symm
  simp_rw [he]
  rw [integral_const, Measure.real, angle_mass]
  simp

private lemma latitude_disintegration_identity :
    MeasurePreserving (fun z : ℝ × ℝ => latitudePoint (.refl ℝ Ambient) z.1 z.2)
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod angleMeasure) sphereArea := by
  letI := sphereArea_isProbabilityMeasure
  refine ⟨latitudePoint_measurable _, ?_⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map (latitudePoint_measurable _).aemeasurable
    f.continuous.aestronglyMeasurable]
  exact latitude_integral f

theorem latitude_disintegration (g : Ambient ≃ₗᵢ[ℝ] Ambient) :
    MeasurePreserving (fun z : ℝ × ℝ => latitudePoint g z.1 z.2)
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod angleMeasure) sphereArea := by
  have hg : MeasurePreserving (RawSphereProjection.rotation g) sphereArea sphereArea :=
    (RawSphereProjection.rotation_preserving g).smul_measure _
  convert hg.comp latitude_disintegration_identity using 1
  funext z
  apply Subtype.ext
  by_cases hu : z.1 ∈ Set.Icc (0 : ℝ) 1
  · simp [latitudePoint_val _ _ _ hu, RawSphereProjection.rotation, latitudeAmbient]
  · change (latitudePoint g z.1 z.2 : Ambient) =
      g (latitudePoint (.refl ℝ Ambient) z.1 z.2 : Ambient)
    simp only [latitudePoint, dif_neg hu]
    rfl

end DedekindZetaZeroFree.ComplexFractionalInverse.FunkHecke

end

-- Begin source: DedekindZetaZeroFree.MeasureTheory.SphereCoordinateDistribution
section






section

namespace DedekindZetaZeroFree.ComplexFractionalInverse.SphereProjection

open MeasureTheory Set
open scoped ENNReal

private lemma coordinate_bounds (y : Sphere) :
    -1 ≤ (y : Ambient) 0 ∧ (y : Ambient) 0 ≤ 1 := by
  have h : ‖(y : Ambient) 0‖ ≤ 1 := by
    calc
      _ ≤ ‖(y : Ambient)‖ := PiLp.norm_apply_le _ _
      _ = 1 := mem_sphere_zero_iff_norm.mp y.property
  simpa [Real.norm_eq_abs, abs_le] using h

theorem projection_of_raw_caps
    (hmass : (volume : Measure Ambient).toSphere univ = ENNReal.ofReal (4 * Real.pi))
    (hcap : ∀ t : ℝ, -1 ≤ t → t ≤ 1 →
      (volume : Measure Ambient).toSphere {y : Sphere | (y : Ambient) 0 ≤ t} =
        ENNReal.ofReal (2 * Real.pi * (t + 1))) :
    Measure.map (fun y : Sphere => (1 - (y : Ambient) 0) / 2) sphereArea =
      (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1) := by
  letI := sphereArea_isProbabilityMeasure
  have hp : Measurable (fun y : Sphere => (1 - (y : Ambient) 0) / 2) := by fun_prop
  apply Measure.ext_of_Ici
  intro a
  rw [Measure.map_apply hp measurableSet_Ici,
    Measure.restrict_apply measurableSet_Ici]
  by_cases ha : a ≤ 0
  · have hpre : (fun y : Sphere => (1 - (y : Ambient) 0) / 2) ⁻¹' Ici a = univ := by
      ext y
      simp only [mem_preimage, mem_Ici, mem_univ, iff_true]
      have := (coordinate_bounds y).2
      linarith
    have hinter : Ici a ∩ Icc (0 : ℝ) 1 = Icc 0 1 := by
      ext z
      simp only [mem_inter_iff, mem_Ici, mem_Icc]
      constructor
      · exact fun h => h.2
      · intro h
        exact ⟨ha.trans h.1, h⟩
    rw [hpre, hinter]
    simp
  · by_cases ha1 : 1 < a
    · have hpre : (fun y : Sphere => (1 - (y : Ambient) 0) / 2) ⁻¹' Ici a = ∅ := by
        ext y
        simp only [mem_preimage, mem_Ici, mem_empty_iff_false, iff_false]
        have := (coordinate_bounds y).1
        linarith
      have hinter : Ici a ∩ Icc (0 : ℝ) 1 = ∅ := by
        ext z
        simp only [mem_inter_iff, mem_Ici, mem_Icc, mem_empty_iff_false, iff_false]
        rintro ⟨hz, -, hz1⟩
        linarith
      simp [hpre, hinter]
    · have ha0 : 0 ≤ a := le_of_lt (lt_of_not_ge ha)
      have ha1' : a ≤ 1 := le_of_not_gt ha1
      have hpre : (fun y : Sphere => (1 - (y : Ambient) 0) / 2) ⁻¹' Ici a =
          {y : Sphere | (y : Ambient) 0 ≤ 1 - 2 * a} := by
        ext y
        simp only [mem_preimage, mem_Ici, mem_setOf_eq]
        constructor <;> intro h <;> linarith
      have hinter : Ici a ∩ Icc (0 : ℝ) 1 = Icc a 1 := by
        ext z
        simp only [mem_inter_iff, mem_Ici, mem_Icc]
        constructor
        · exact fun h => ⟨h.1, h.2.2⟩
        · exact fun h => ⟨h.1, ha0.trans h.1, h.2⟩
      rw [hpre, hinter, sphereArea, Measure.smul_apply, smul_eq_mul, hmass,
        hcap (1 - 2 * a) (by linarith) (by linarith), Real.volume_Icc]
      rw [show 2 * Real.pi * (1 - 2 * a + 1) = (4 * Real.pi) * (1 - a) by ring]
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * Real.pi)]
      rw [← mul_assoc, ENNReal.inv_mul_cancel (by positivity) (by finiteness), one_mul]

end DedekindZetaZeroFree.ComplexFractionalInverse.SphereProjection

end

section

namespace DedekindZetaZeroFree.ComplexFractionalInverse.SphereProjection
open MeasureTheory Set Filter
open scoped ENNReal Topology

theorem open_north_cap_of_closed
    (μ : Measure Sphere)
    (hcap : ∀ t : ℝ, 0 < t → t ≤ 1 →
      μ {y : Sphere | t ≤ (y : Ambient) 0} = ENNReal.ofReal (2 * Real.pi * (1 - t)))
    (t : ℝ) (ht : 0 ≤ t) (ht1 : t < 1) :
    μ {y : Sphere | t < (y : Ambient) 0} = ENNReal.ofReal (2 * Real.pi * (1 - t)) := by
  let r : ℕ → ℝ := fun n => t + (1 - t) / ((n : ℝ) + 1)
  have hrpos (n : ℕ) : 0 < r n := by
    have : 0 < (1 - t) / ((n : ℝ) + 1) := div_pos (by linarith) (by positivity)
    dsimp [r]
    linarith
  have hrle (n : ℕ) : r n ≤ 1 := by
    have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by exact le_add_of_nonneg_left (Nat.cast_nonneg n)
    have : (1 - t) / ((n : ℝ) + 1) ≤ 1 - t := by
      apply (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mpr
      nlinarith
    dsimp [r]
    linarith
  have hrmono : Antitone r := by
    intro n m hnm
    dsimp [r]
    apply add_le_add_right
    apply div_le_div_of_nonneg_left (by linarith) (by positivity)
    exact_mod_cast Nat.add_le_add_right hnm 1
  have hrt : Tendsto r atTop (𝓝 t) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 - t)
    simpa [r, div_eq_mul_inv] using tendsto_const_nhds.add h
  have hsets : (⋃ n, {y : Sphere | r n ≤ (y : Ambient) 0}) =
      {y : Sphere | t < (y : Ambient) 0} := by
    ext y
    simp only [mem_iUnion, mem_setOf_eq]
    constructor
    · rintro ⟨n, hn⟩
      have hrt' : t < r n := by
        dsimp [r]
        exact lt_add_of_pos_right _ (div_pos (by linarith) (by positivity))
      exact hrt'.trans_le hn
    · intro hy
      have he := hrt.eventually (gt_mem_nhds hy)
      obtain ⟨n, hn⟩ := he.exists
      exact ⟨n, hn.le⟩
  have hmono : Monotone (fun n => {y : Sphere | r n ≤ (y : Ambient) 0}) := by
    intro n m hnm y hy
    exact (hrmono hnm).trans hy
  have hmeasure := tendsto_measure_iUnion_atTop (μ := μ) hmono
  rw [hsets] at hmeasure
  have hvalue : Tendsto (fun n => μ {y : Sphere | r n ≤ (y : Ambient) 0}) atTop
      (𝓝 (ENNReal.ofReal (2 * Real.pi * (1 - t)))) := by
    simp_rw [hcap _ (hrpos _) (hrle _)]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_const_nhds.mul (tendsto_const_nhds.sub hrt))
  exact tendsto_nhds_unique hmeasure hvalue

theorem raw_lower_caps_of_positive_north
    (μ : Measure Sphere) [IsFiniteMeasure μ]
    (hmass : μ univ = ENNReal.ofReal (4 * Real.pi))
    (hsym : ∀ t : ℝ, μ {y : Sphere | (y : Ambient) 0 ≤ t} =
      μ {y : Sphere | -t ≤ (y : Ambient) 0})
    (hcap : ∀ t : ℝ, 0 < t → t ≤ 1 →
      μ {y : Sphere | t ≤ (y : Ambient) 0} = ENNReal.ofReal (2 * Real.pi * (1 - t))) :
    ∀ t : ℝ, -1 ≤ t → t ≤ 1 →
      μ {y : Sphere | (y : Ambient) 0 ≤ t} = ENNReal.ofReal (2 * Real.pi * (t + 1)) := by
  intro t ht ht1
  by_cases ht0 : t < 0
  · rw [hsym t, hcap (-t) (by linarith) (by linarith)]
    congr 1
    ring
  · have ht0' : 0 ≤ t := le_of_not_gt ht0
    by_cases htend : t = 1
    · subst t
      have hset : {y : Sphere | (y : Ambient) 0 ≤ (1 : ℝ)} = univ := by
        ext y
        simp only [mem_setOf_eq, mem_univ, iff_true]
        have h : ‖(y : Ambient) 0‖ ≤ 1 := by
          calc
            _ ≤ ‖(y : Ambient)‖ := PiLp.norm_apply_le _ _
            _ = 1 := mem_sphere_zero_iff_norm.mp y.property
        exact (abs_le.mp (by simpa [Real.norm_eq_abs] using h)).2
      rw [hset, hmass]
      congr 1
      ring
    · have htlt : t < 1 := lt_of_le_of_ne ht1 htend
      have hc : {y : Sphere | (y : Ambient) 0 ≤ t} =
          {y : Sphere | t < (y : Ambient) 0}ᶜ := by
        ext y
        simp only [mem_setOf_eq, mem_compl_iff, not_lt]
      rw [hc, measure_compl (by measurability) (measure_ne_top _ _), hmass,
        open_north_cap_of_closed μ hcap t ht0' htlt,
        ← ENNReal.ofReal_sub (4 * Real.pi) (by positivity : 0 ≤ 2 * Real.pi * (1 - t))]
      congr 1
      ring

end DedekindZetaZeroFree.ComplexFractionalInverse.SphereProjection

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Fourier.SphericalFractionalIntegrals.RotationDerivatives
section







namespace DedekindZetaZeroFree.ComplexFractionalInverse.RotationCalculus
open MeasureTheory Set
open scoped RealInnerProductSpace Pointwise

noncomputable def rawRotationVector (i : Fin 3) (x : Ambient) : Ambient :=
  WithLp.toLp 2 (fun j : Fin 3 =>
    if j = i + 1 then -x (i + 2) else if j = i + 2 then x (i + 1) else 0)

noncomputable def rawRotationDeriv (i : Fin 3) (F : Sphere → ℂ) (x : Sphere) : ℂ :=
  fderiv ℝ (rawRadialExtension F) (x : Ambient) (rawRotationVector i x)

private theorem rawSphere_norm (x : Sphere) : ‖(x : Ambient)‖ = 1 := by
  simpa only [Metric.mem_sphere, dist_zero_right] using x.property

private theorem rawSphere_ne_zero (x : Sphere) : (x : Ambient) ≠ 0 := by
  intro h
  have := rawSphere_norm x
  simp [h] at this

theorem rawRadialExtension_sphere (F : Sphere → ℂ) (x : Sphere) :
    rawRadialExtension F x = F x := by
  simp only [rawRadialExtension, dif_pos (rawSphere_ne_zero x), rawSphere_norm, inv_one, one_smul]

private theorem rawPuncture_open : IsOpen {x : Ambient | x ≠ 0} := isOpen_ne

private theorem rawNormalize_smooth :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Ambient => ‖x‖⁻¹ • x) {x | x ≠ 0} := by
  intro x hx
  exact (((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id).contDiffWithinAt

private theorem restrict_raw_smooth (G : Ambient → ℂ)
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) G {x | x ≠ 0}) :
    RawSphereSmooth (fun x : Sphere => G x) := by
  have h := hG.comp rawNormalize_smooth (fun x hx => by
    exact smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hx)) hx)
  apply h.congr
  intro x hx
  simp only [rawRadialExtension, dif_pos (show x ≠ 0 from hx), Function.comp_apply]

private theorem rawRotationVector_smooth (i : Fin 3) :
    ContDiff ℝ (⊤ : ℕ∞) (rawRotationVector i) := by
  unfold rawRotationVector
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff.comp
  apply contDiff_pi.mpr
  intro j
  simp only [rawRotationVector]
  split_ifs
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (i + 2)).contDiff.neg
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (i + 1)).contDiff
  · exact contDiff_const

private theorem rawRotationDeriv_smooth (i : Fin 3) {F : Sphere → ℂ} (hF : RawSphereSmooth F) :
    RawSphereSmooth (rawRotationDeriv i F) := by
  unfold rawRotationDeriv
  apply restrict_raw_smooth
    (fun x : Ambient => fderiv ℝ (rawRadialExtension F) x (rawRotationVector i x))
  exact (hF.fderiv_of_isOpen rawPuncture_open (by simp)).clm_apply
    (rawRotationVector_smooth i).contDiffOn

theorem RawSphereSmooth.continuous {F : Sphere → ℂ} (hF : RawSphereSmooth F) :
    Continuous F := by
  have h : Continuous (fun x : Sphere => rawRadialExtension F x) :=
    hF.continuousOn.comp_continuous continuous_subtype_val (fun x => rawSphere_ne_zero x)
  simpa only [rawRadialExtension_sphere] using h

noncomputable def rawSphereOrthogonal (e : Ambient ≃ₗᵢ[ℝ] Ambient) : Sphere ≃ₜ Sphere :=
  e.toHomeomorph.subtype (fun x => by
    change ‖x - 0‖ = 1 ↔ ‖e x - 0‖ = 1
    simp only [sub_zero, e.norm_map])

@[simp] theorem rawSphereOrthogonal_coe (e : Ambient ≃ₗᵢ[ℝ] Ambient) (x : Sphere) :
    (rawSphereOrthogonal e x : Ambient) = e x := rfl

theorem rawSphereOrthogonal_measurePreserving (e : Ambient ≃ₗᵢ[ℝ] Ambient) :
    MeasurePreserving (rawSphereOrthogonal e) sphereArea sphereArea := by
  have hraw : MeasurePreserving (rawSphereOrthogonal e) volume.toSphere volume.toSphere := by
    refine ⟨(rawSphereOrthogonal e).measurable, Measure.ext fun s hs => ?_⟩
    rw [(rawSphereOrthogonal e).measurableEmbedding.map_apply,
      Measure.toSphere_apply' _ ((rawSphereOrthogonal e).measurable hs),
      Measure.toSphere_apply' _ hs]
    congr 1
    have hset : Ioo (0 : ℝ) 1 • (Subtype.val '' ((rawSphereOrthogonal e) ⁻¹' s)) =
        e ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
      ext z
      constructor
      · rintro ⟨t, ht, _, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨t, ht, e y, ⟨rawSphereOrthogonal e y, hy, rfl⟩, by simp⟩
      · rintro ⟨t, ht, _, ⟨y, hy, rfl⟩, heq⟩
        refine ⟨t, ht, e.symm y, ⟨(rawSphereOrthogonal e).symm y, ?_, rfl⟩, ?_⟩
        · simpa using hy
        · have := congrArg e.symm heq
          simpa using this
    rw [hset]
    exact e.measurePreserving.measure_preimage_emb e.toHomeomorph.measurableEmbedding _
  exact hraw.smul_measure _

theorem fractionalKernel_rawSphereOrthogonal (α : ℝ) (e : Ambient ≃ₗᵢ[ℝ] Ambient)
    (x y : Sphere) :
    fractionalKernel α (rawSphereOrthogonal e x) (rawSphereOrthogonal e y) =
      fractionalKernel α x y := by
  simp only [fractionalKernel, rawSphereOrthogonal_coe, e.inner_map_map]

theorem fractionalIntegral_rawSphereOrthogonal (α : ℝ) (e : Ambient ≃ₗᵢ[ℝ] Ambient)
    (F : Sphere → ℂ) (x : Sphere) :
    fractionalIntegral α F (rawSphereOrthogonal e x) =
      fractionalIntegral α (fun y => F (rawSphereOrthogonal e y)) x := by
  unfold fractionalIntegral
  rw [← (rawSphereOrthogonal_measurePreserving e).integral_comp
    (rawSphereOrthogonal e).measurableEmbedding]
  simp only [fractionalKernel_rawSphereOrthogonal]

noncomputable def rawRotationFlowMap (i : Fin 3) (t : ℝ) : Ambient →ₗ[ℝ] Ambient where
  toFun x := WithLp.toLp 2 (fun j : Fin 3 =>
    if j = i then x i else if j = i + 1 then
      Real.cos t * x (i+1) - Real.sin t * x (i+2)
    else Real.sin t * x (i+1) + Real.cos t * x (i+2))
  map_add' x y := by
    ext j; simp only [PiLp.toLp_apply, PiLp.add_apply]; split_ifs <;> ring
  map_smul' c x := by
    ext j; simp only [PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

theorem rawRotationFlowMap_inverse (i : Fin 3) (t : ℝ) (x : Ambient) :
    rawRotationFlowMap i (-t) (rawRotationFlowMap i t x) = x := by
  have ht := Real.cos_sq_add_sin_sq t
  ext j
  fin_cases i <;> fin_cases j <;>
    simp [rawRotationFlowMap, Fin.reduceAdd, Real.sin_neg, Real.cos_neg] <;>
    nlinarith [congrArg (fun a : ℝ => a * x 0) ht,
      congrArg (fun a : ℝ => a * x 1) ht,
      congrArg (fun a : ℝ => a * x 2) ht]

theorem rawRotationFlowMap_norm (i : Fin 3) (t : ℝ) (x : Ambient) :
    ‖rawRotationFlowMap i t x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have ht := Real.cos_sq_add_sin_sq t
  fin_cases i <;> simp only [Fin.sum_univ_three, rawRotationFlowMap, LinearMap.coe_mk,
    AddHom.coe_mk, PiLp.toLp_apply, Fin.reduceAdd, Real.norm_eq_abs, sq_abs] <;>
    simp <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]

noncomputable def rawRotationFlow (i : Fin 3) (t : ℝ) : Ambient ≃ₗᵢ[ℝ] Ambient where
  toLinearEquiv :=
    { rawRotationFlowMap i t with
      invFun := rawRotationFlowMap i (-t)
      left_inv := rawRotationFlowMap_inverse i t
      right_inv := fun x => by
        change rawRotationFlowMap i t (rawRotationFlowMap i (-t) x) = x
        simpa only [neg_neg] using rawRotationFlowMap_inverse i (-t) x }
  norm_map' := rawRotationFlowMap_norm i t

@[simp] theorem rawRotationFlow_apply (i : Fin 3) (t : ℝ) (x : Ambient) :
    rawRotationFlow i t x = rawRotationFlowMap i t x := rfl

@[simp] theorem rawRotationFlow_zero (i : Fin 3) (x : Ambient) : rawRotationFlow i 0 x = x := by
  ext j
  fin_cases i <;> fin_cases j <;> simp [rawRotationFlowMap, rawRotationFlow, Fin.reduceAdd]

theorem rawRotationFlow_hasDerivAt (i : Fin 3) (x : Ambient) (t : ℝ) :
    HasDerivAt (fun t => rawRotationFlow i t x) (rawRotationVector i (rawRotationFlow i t x)) t := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm
  have hp : HasDerivAt (fun t => (rawRotationFlow i t x).ofLp)
      ((rawRotationVector i (rawRotationFlow i t x)).ofLp) t := by
    apply hasDerivAt_pi.mpr
    intro j
    fin_cases i <;> fin_cases j <;>
      simp [rawRotationFlow_apply, rawRotationFlowMap, rawRotationVector, Fin.reduceAdd]
    all_goals
      first
      | exact hasDerivAt_const t _
      | convert ((Real.hasDerivAt_cos t).mul_const _).sub
          ((Real.hasDerivAt_sin t).mul_const _) using 1 <;> ring
      | convert ((Real.hasDerivAt_sin t).mul_const _).add
          ((Real.hasDerivAt_cos t).mul_const _) using 1 <;> ring
  exact e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hp

theorem rawSphereOrthogonal_rawRotationFlow_hasDerivAt (i : Fin 3) {F : Sphere → ℂ}
    (hF : RawSphereSmooth F) (x : Sphere) (t : ℝ) :
    HasDerivAt (fun t => F (rawSphereOrthogonal (rawRotationFlow i t) x))
      (rawRotationDeriv i F (rawSphereOrthogonal (rawRotationFlow i t) x)) t := by
  have hn : (rawSphereOrthogonal (rawRotationFlow i t) x : Ambient) ≠ 0 := by
    intro hz
    have hs := (rawSphereOrthogonal (rawRotationFlow i t) x).property
    simp [Metric.mem_sphere, hz] at hs
  have hd := ((hF _ hn).contDiffAt (isOpen_ne.mem_nhds hn)).differentiableAt (by simp)
  have hc := hd.hasFDerivAt.comp_hasDerivAt t (rawRotationFlow_hasDerivAt i (x : Ambient) t)
  simpa only [Function.comp_def, ← rawSphereOrthogonal_coe, rawRadialExtension_sphere,
    rawRotationDeriv] using hc

theorem fractionalIntegral_rawRotationFlow_hasDerivAt (α : ℝ) (hα : 0 < α) (i : Fin 3)
    {F : Sphere → ℂ} (hF : RawSphereSmooth F) (x : Sphere) (t : ℝ) :
    HasDerivAt (fun t => fractionalIntegral α F (rawSphereOrthogonal (rawRotationFlow i t) x))
      (fractionalIntegral α (rawRotationDeriv i F)
        (rawSphereOrthogonal (rawRotationFlow i t) x)) t := by
  let K : Sphere → ℂ := fun y => fractionalKernel α x y
  let P : ℝ → Sphere → ℂ := fun t y => K y * F (rawSphereOrthogonal (rawRotationFlow i t) y)
  let P' : ℝ → Sphere → ℂ :=
    fun t y => K y * rawRotationDeriv i F (rawSphereOrthogonal (rawRotationFlow i t) y)
  have hK := (fractionalKernel_mass α hα).2 x
  have hKi : Integrable K sphereArea := hK.1.ofReal
  letI : CompactSpace Sphere :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Ambient) 1)
  obtain ⟨C0, hC0⟩ : ∃ C : ℝ, ∀ y : Sphere, ‖F y‖ ≤ C := by
    have hbdd : BddAbove ((fun y : Sphere => ‖F y‖) '' Set.univ) :=
      isCompact_univ.bddAbove_image hF.continuous.norm.continuousOn
    exact ⟨_, fun y => le_csSup hbdd ⟨y, Set.mem_univ y, rfl⟩⟩
  obtain ⟨C1, hC1⟩ : ∃ C : ℝ, ∀ y : Sphere, ‖rawRotationDeriv i F y‖ ≤ C := by
    have hbdd : BddAbove ((fun y : Sphere => ‖rawRotationDeriv i F y‖) '' Set.univ) :=
      isCompact_univ.bddAbove_image (rawRotationDeriv_smooth i hF).continuous.norm.continuousOn
    exact ⟨_, fun y => le_csSup hbdd ⟨y, Set.mem_univ y, rfl⟩⟩
  have hmeas : ∀ t, AEStronglyMeasurable (P t) sphereArea := by
    intro t
    exact hKi.aestronglyMeasurable.mul
      (hF.continuous.comp (rawSphereOrthogonal (rawRotationFlow i t)).continuous).aestronglyMeasurable
  have hmeas' : ∀ t, AEStronglyMeasurable (P' t) sphereArea := by
    intro t
    exact hKi.aestronglyMeasurable.mul
      ((rawRotationDeriv_smooth i hF).continuous.comp
        (rawSphereOrthogonal (rawRotationFlow i t)).continuous).aestronglyMeasurable
  have hPi : Integrable (P t) sphereArea := by
    apply hKi.mul_bdd
      (hF.continuous.comp (rawSphereOrthogonal (rawRotationFlow i t)).continuous).aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun y => by
      simpa only [Function.comp_apply] using
        hC0 (rawSphereOrthogonal (rawRotationFlow i t) y))
  have hb : ∀ y t, ‖P' t y‖ ≤ fractionalKernel α x y * C1 := by
    intro y t
    dsimp only [P', K]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hK.2.1 y)]
    exact mul_le_mul_of_nonneg_left (hC1 _) (hK.2.1 y)
  have hder : ∀ y t, HasDerivAt (fun t => P t y) (P' t y) t := by
    intro y t
    exact (rawSphereOrthogonal_rawRotationFlow_hasDerivAt i hF y t).const_mul (K y)
  have hi := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := sphereArea) (s := univ) (F := P) (F' := P')
    (bound := fun y => fractionalKernel α x y * C1)
    (x₀ := t) (Filter.univ_mem) (Filter.Eventually.of_forall hmeas) hPi (hmeas' t)
    (Filter.Eventually.of_forall (fun y x _ => hb y x)) (hK.1.mul_const _)
    (Filter.Eventually.of_forall (fun y x _ => hder y x))
  have heq (u : ℝ) : (∫ y, P u y ∂sphereArea) =
      fractionalIntegral α F (rawSphereOrthogonal (rawRotationFlow i u) x) :=
    (fractionalIntegral_rawSphereOrthogonal α (rawRotationFlow i u) F x).symm
  have heq' : (∫ y, P' t y ∂sphereArea) =
      fractionalIntegral α (rawRotationDeriv i F)
        (rawSphereOrthogonal (rawRotationFlow i t) x) :=
    (fractionalIntegral_rawSphereOrthogonal α (rawRotationFlow i t)
      (rawRotationDeriv i F) x).symm
  simpa only [heq, heq'] using hi.2

theorem fractionalIntegral_raw_rotationDeriv (α : ℝ) (hα : 0 < α)
    (i : Fin 3) (F : Sphere → ℂ) (hF : RawSphereSmooth F) :
    rawRotationDeriv i (fractionalIntegral α F) =
      fractionalIntegral α (rawRotationDeriv i F) := by
  funext x
  have hsm : RawSphereSmooth (fractionalIntegral α F) :=
    fractionalIntegral_raw_smooth α hα F hF
  have hdiff : DifferentiableAt ℝ (rawRadialExtension (fractionalIntegral α F)) (x : Ambient) :=
    ((hsm x (rawSphere_ne_zero x)).contDiffAt
      (rawPuncture_open.mem_nhds (rawSphere_ne_zero x))).differentiableAt (by simp)
  have hf : HasFDerivAt (rawRadialExtension (fractionalIntegral α F))
      (fderiv ℝ (rawRadialExtension (fractionalIntegral α F)) (x : Ambient))
      (rawRotationFlow i 0 (x : Ambient)) := by
    simpa only [rawRotationFlow_zero] using hdiff.hasFDerivAt
  have hd := hf.comp_hasDerivAt 0 (rawRotationFlow_hasDerivAt i (x : Ambient) 0)
  have he : rawSphereOrthogonal (rawRotationFlow i 0) x = x := by
    apply Subtype.ext
    exact rawRotationFlow_zero i x
  have hd' : HasDerivAt
      (fun t => fractionalIntegral α F (rawSphereOrthogonal (rawRotationFlow i t) x))
      (rawRotationDeriv i (fractionalIntegral α F) x) 0 := by
    simpa only [Function.comp_def, ← rawSphereOrthogonal_coe, rawRadialExtension_sphere,
      he, rawRotationFlow_zero, rawRotationDeriv] using hd
  have hc := fractionalIntegral_rawRotationFlow_hasDerivAt α hα i hF x 0
  rw [he] at hc
  exact hd'.unique hc

end DedekindZetaZeroFree.ComplexFractionalInverse.RotationCalculus

end

-- Begin source: DedekindZetaZeroFree.MeasureTheory.Sphere.UniformProjection
section






namespace DedekindZetaZeroFree.ComplexFractionalInverse

open MeasureTheory
open Set
open scoped Pointwise RealInnerProductSpace ENNReal

noncomputable def sphereRotation (g : Ambient ≃ₗᵢ[ℝ] Ambient) (x : Sphere) : Sphere :=
  ⟨g x, by simpa only [mem_sphere_zero_iff_norm, g.norm_map] using x.property⟩
lemma sphereRotation_continuous (g : Ambient ≃ₗᵢ[ℝ] Ambient) :
    Continuous (sphereRotation g) := by
  exact (g.continuous.comp continuous_subtype_val).subtype_mk _
lemma sphereRotation_cone_preimage (g : Ambient ≃ₗᵢ[ℝ] Ambient) (s : Set Sphere) :
    g ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' s)) =
    Ioo (0 : ℝ) 1 • (Subtype.val '' (sphereRotation g ⁻¹' s)) := by
  ext z
  constructor
  · rintro ⟨r, hr, w, ⟨y, hy, rfl⟩, hz⟩
    refine ⟨r, hr, g.symm y, ⟨sphereRotation g.symm y, ?_, rfl⟩, ?_⟩
    · simpa [sphereRotation] using hy
    · have := congrArg g.symm hz
      simpa using this
  · rintro ⟨r, hr, w, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨r, hr, g y, ⟨sphereRotation g y, hy, rfl⟩, by simp⟩
lemma sphereRotation_preserving (g : Ambient ≃ₗᵢ[ℝ] Ambient) :
    MeasurePreserving (sphereRotation g) (volume : Measure Ambient).toSphere
      (volume : Measure Ambient).toSphere := by
  refine ⟨(sphereRotation_continuous g).measurable, ?_⟩
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply (sphereRotation_continuous g).measurable hs,
    Measure.toSphere_apply' _ ((sphereRotation_continuous g).measurable hs),
    Measure.toSphere_apply' _ hs, ← sphereRotation_cone_preimage]
  rw [g.measurePreserving.measure_preimage_emb g.toHomeomorph.measurableEmbedding]
lemma sphereArea_rotation_preserving (g : Ambient ≃ₗᵢ[ℝ] Ambient) :
    MeasurePreserving (sphereRotation g) sphereArea sphereArea := by
  exact (sphereRotation_preserving g).smul_measure _
lemma sphereArea_projection_rotation (g : Ambient ≃ₗᵢ[ℝ] Ambient) (x : Sphere) :
    Measure.map (fun y : Sphere => (1 - inner ℝ (g x) (y : Ambient)) / 2) sphereArea =
    Measure.map (fun y : Sphere => (1 - inner ℝ (x : Ambient) (y : Ambient)) / 2) sphereArea := by
  have hp : Measurable (fun y : Sphere => (1 - inner ℝ (g x) (y : Ambient)) / 2) := by fun_prop
  calc
    _ = Measure.map (fun y : Sphere => (1 - inner ℝ (g x) (y : Ambient)) / 2)
        (Measure.map (sphereRotation g) sphereArea) := by
          rw [(sphereArea_rotation_preserving g).map_eq]
    _ = _ := by
      rw [Measure.map_map hp (sphereRotation_continuous g).measurable]
      congr 1
      ext y
      simp [Function.comp_def, sphereRotation, g.inner_map_map]
lemma sphereArea_projection_independent (x z : Sphere) :
    Measure.map (fun y : Sphere => (1 - inner ℝ (x : Ambient) (y : Ambient)) / 2) sphereArea =
    Measure.map (fun y : Sphere => (1 - inner ℝ (z : Ambient) (y : Ambient)) / 2) sphereArea := by
  let g := (ℝ ∙ ((z : Ambient) - (x : Ambient)))ᗮ.reflection
  have hg : g z = (x : Ambient) := Submodule.reflection_sub (by
    rw [mem_sphere_zero_iff_norm.mp z.property, mem_sphere_zero_iff_norm.mp x.property])
  simpa [hg] using sphereArea_projection_rotation g z

lemma sphereProjection_raw_mass :
    (volume : Measure Ambient).toSphere univ = ENNReal.ofReal (4 * Real.pi) := by
  rw [Measure.toSphere_apply_univ, EuclideanSpace.volume_ball_fin_three]
  have hd : Module.finrank ℝ Ambient = 3 := by simp [Ambient]
  simp only [hd, Nat.cast_ofNat, ENNReal.ofReal_one, one_pow, one_mul]
  rw [show (3 : ℝ≥0∞) = ENNReal.ofReal (3 : ℝ) by norm_num,
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

noncomputable def sphereProjection_split : Ambient ≃ᵐ ℝ × EuclideanSpace ℝ (Fin 2) :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm |>.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
        (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))))
lemma sphereProjection_split_preserving : MeasurePreserving sphereProjection_split := by
  exact (PiLp.volume_preserving_ofLp (Fin 3)).trans
    ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
      ((MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin 2))))
lemma sphereProjection_split_symm_apply (z : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    sphereProjection_split.symm (z,w) = WithLp.toLp 2 (Fin.cons z w.ofLp) := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;>
    simp [sphereProjection_split, MeasurableEquiv.prodCongr] <;> rfl
lemma sphereProjection_split_norm_sq (z : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    ‖sphereProjection_split.symm (z,w)‖ ^ 2 = z ^ 2 + ‖w‖ ^ 2 := by
  rw [sphereProjection_split_symm_apply]
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, Real.norm_eq_abs, sq_abs]

lemma sphereProjection_north_cone (t : ℝ) (i : Fin 3) :
    Ioo (0 : ℝ) 1 • (Subtype.val '' {y : Sphere | t ≤ (y : Ambient) i}) =
      {v : Ambient | 0 < ‖v‖ ∧ ‖v‖ < 1 ∧ t * ‖v‖ ≤ v i} := by
  ext v
  constructor
  · rintro ⟨r, hr, _, ⟨y, hy, rfl⟩, rfl⟩
    have hn : ‖r • (y : Ambient)‖ = r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr.1,
        mem_sphere_zero_iff_norm.mp y.property, mul_one]
    simp only [mem_setOf_eq, hn]
    refine ⟨hr.1, hr.2, ?_⟩
    change t * r ≤ r * (y : Ambient) i
    simpa only [mul_comm t r] using mul_le_mul_of_nonneg_left hy hr.1.le
  · rintro ⟨hp, hlt, hi⟩
    let y : Sphere := ⟨‖v‖⁻¹ • v, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']⟩
    refine ⟨‖v‖, ⟨hp, hlt⟩, y, ⟨y, ?_, rfl⟩, ?_⟩
    · change t ≤ ‖v‖⁻¹ * v i
      exact (le_inv_mul_iff₀ hp).mpr (by simpa only [mul_comm] using hi)
    · simp [y, smul_smul, hp.ne']
lemma sphereProjection_north_cone_Fubini (t : ℝ) :
    volume (Ioo (0 : ℝ) 1 • (Subtype.val '' {y : Sphere | t ≤ (y : Ambient) 0})) =
      ∫⁻ z : ℝ, volume {w : EuclideanSpace ℝ (Fin 2) |
        0 < ‖sphereProjection_split.symm (z,w)‖ ∧
        ‖sphereProjection_split.symm (z,w)‖ < 1 ∧
        t * ‖sphereProjection_split.symm (z,w)‖ ≤ z} := by
  rw [sphereProjection_north_cone]
  have hm : MeasurableSet {v : Ambient | 0 < ‖v‖ ∧ ‖v‖ < 1 ∧ t * ‖v‖ ≤ v 0} := by
    measurability
  rw [← sphereProjection_split_preserving.symm.measure_preimage hm.nullMeasurableSet]
  rw [Measure.volume_eq_prod, Measure.prod_apply (sphereProjection_split.symm.measurable hm)]
  congr 1
lemma sphereProjection_north_slice_lower {t z : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hz : 0 < z) (hzt : z < t) :
    {w : EuclideanSpace ℝ (Fin 2) |
        0 < ‖sphereProjection_split.symm (z,w)‖ ∧
        ‖sphereProjection_split.symm (z,w)‖ < 1 ∧
        t * ‖sphereProjection_split.symm (z,w)‖ ≤ z} =
      Metric.closedBall 0 (Real.sqrt ((z / t) ^ 2 - z ^ 2)) := by
  have hpos : 0 ≤ (z / t) ^ 2 - z ^ 2 := by
    have h : z ≤ z / t := (le_div_iff₀ ht).mpr (by nlinarith)
    nlinarith [div_pos hz ht]
  ext w
  have hn := sphereProjection_split_norm_sq z w
  have hn0 := norm_nonneg (sphereProjection_split.symm (z,w))
  have hw0 := norm_nonneg w
  have hs := Real.sq_sqrt hpos
  have hzdiv := div_pos hz ht
  have hdiv : z / t < 1 := (div_lt_one ht).mpr hzt
  rw [Metric.mem_closedBall, dist_zero_right]
  simp only [mem_setOf_eq]
  constructor
  · rintro ⟨_, _, hc⟩
    have hc' : ‖sphereProjection_split.symm (z,w)‖ ≤ z / t :=
      (le_div_iff₀ ht).mpr (by simpa only [mul_comm] using hc)
    have : ‖w‖ ^ 2 ≤ (Real.sqrt ((z / t) ^ 2 - z ^ 2)) ^ 2 := by
      nlinarith
    exact (sq_le_sq₀ hw0 (Real.sqrt_nonneg _)).mp this
  · intro hw
    have hwsq : ‖w‖ ^ 2 ≤ (Real.sqrt ((z / t) ^ 2 - z ^ 2)) ^ 2 :=
      (sq_le_sq₀ hw0 (Real.sqrt_nonneg _)).mpr hw
    have hnle : ‖sphereProjection_split.symm (z,w)‖ ≤ z / t := by
      apply (sq_le_sq₀ hn0 hzdiv.le).mp
      nlinarith
    refine ⟨?_, lt_of_le_of_lt hnle hdiv, ?_⟩
    · nlinarith [sq_pos_of_pos hz]
    · have := (le_div_iff₀ ht).mp hnle
      simpa only [mul_comm] using this
lemma sphereProjection_north_slice_upper {t z : ℝ} (ht : 0 < t) (htz : t ≤ z)
    (hz1 : z < 1) :
    {w : EuclideanSpace ℝ (Fin 2) |
        0 < ‖sphereProjection_split.symm (z,w)‖ ∧
        ‖sphereProjection_split.symm (z,w)‖ < 1 ∧
        t * ‖sphereProjection_split.symm (z,w)‖ ≤ z} =
      Metric.ball 0 (Real.sqrt (1 - z ^ 2)) := by
  have hz : 0 < z := lt_of_lt_of_le ht htz
  have hpos : 0 < 1 - z ^ 2 := by nlinarith
  ext w
  have hn := sphereProjection_split_norm_sq z w
  have hn0 := norm_nonneg (sphereProjection_split.symm (z,w))
  have hw0 := norm_nonneg w
  have hs := Real.sq_sqrt hpos.le
  rw [Metric.mem_ball, dist_zero_right]
  simp only [mem_setOf_eq]
  constructor
  · rintro ⟨_, hnlt, _⟩
    apply (sq_lt_sq₀ hw0 (Real.sqrt_nonneg _)).mp
    nlinarith
  · intro hw
    have hwsq := (sq_lt_sq₀ hw0 (Real.sqrt_nonneg _)).mpr hw
    have hnlt : ‖sphereProjection_split.symm (z,w)‖ < 1 := by nlinarith
    refine ⟨?_, hnlt, ?_⟩
    · nlinarith [sq_pos_of_pos hz]
    · calc
        _ ≤ t * 1 := mul_le_mul_of_nonneg_left hnlt.le ht.le
        _ ≤ z := by simpa using htz
lemma sphereProjection_north_slice_empty {t z : ℝ} (ht : 0 < t)
    (hz : z ≤ 0 ∨ 1 ≤ z) :
    {w : EuclideanSpace ℝ (Fin 2) |
        0 < ‖sphereProjection_split.symm (z,w)‖ ∧
        ‖sphereProjection_split.symm (z,w)‖ < 1 ∧
        t * ‖sphereProjection_split.symm (z,w)‖ ≤ z} = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro w
  rintro ⟨hnpos, hnlt, hc⟩
  have hn := sphereProjection_split_norm_sq z w
  have hw := sq_nonneg ‖w‖
  have hn0 := norm_nonneg (sphereProjection_split.symm (z,w))
  rcases hz with hz | hz
  · nlinarith
  · nlinarith
lemma sphereProjection_north_slice_volume_lower {t z : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hz : 0 < z) (hzt : z < t) :
    volume {w : EuclideanSpace ℝ (Fin 2) |
        0 < ‖sphereProjection_split.symm (z,w)‖ ∧
        ‖sphereProjection_split.symm (z,w)‖ < 1 ∧
        t * ‖sphereProjection_split.symm (z,w)‖ ≤ z} =
      ENNReal.ofReal (Real.pi * ((z / t) ^ 2 - z ^ 2)) := by
  rw [sphereProjection_north_slice_lower ht ht1 hz hzt, EuclideanSpace.volume_closedBall_fin_two]
  have hpos : 0 ≤ (z / t) ^ 2 - z ^ 2 := by
    have h : z ≤ z / t := (le_div_iff₀ ht).mpr (by nlinarith)
    nlinarith [div_pos hz ht]
  rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hpos,
    ← ENNReal.ofReal_mul hpos, mul_comm]
lemma sphereProjection_north_slice_volume_upper {t z : ℝ} (ht : 0 < t) (htz : t ≤ z)
    (hz1 : z < 1) :
    volume {w : EuclideanSpace ℝ (Fin 2) |
        0 < ‖sphereProjection_split.symm (z,w)‖ ∧
        ‖sphereProjection_split.symm (z,w)‖ < 1 ∧
        t * ‖sphereProjection_split.symm (z,w)‖ ≤ z} =
      ENNReal.ofReal (Real.pi * (1 - z ^ 2)) := by
  rw [sphereProjection_north_slice_upper ht htz hz1, EuclideanSpace.volume_ball_fin_two]
  have hz : 0 < z := lt_of_lt_of_le ht htz
  have hpos : 0 ≤ 1 - z ^ 2 := by nlinarith
  rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hpos,
    ← ENNReal.ofReal_mul hpos, mul_comm]

lemma sphereProjection_north_cone_integrals {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    volume (Ioo (0 : ℝ) 1 • (Subtype.val '' {y : Sphere | t ≤ (y : Ambient) 0})) =
      (∫⁻ z in Ioo 0 t, ENNReal.ofReal (Real.pi * ((z / t) ^ 2 - z ^ 2))) +
      (∫⁻ z in Ico t 1, ENNReal.ofReal (Real.pi * (1 - z ^ 2))) := by
  rw [sphereProjection_north_cone_Fubini]
  have heq : (fun z : ℝ => volume {w : EuclideanSpace ℝ (Fin 2) |
        0 < ‖sphereProjection_split.symm (z,w)‖ ∧
        ‖sphereProjection_split.symm (z,w)‖ < 1 ∧
        t * ‖sphereProjection_split.symm (z,w)‖ ≤ z}) =
      (Ioo 0 t).indicator (fun z => ENNReal.ofReal (Real.pi * ((z / t) ^ 2 - z ^ 2))) +
      (Ico t 1).indicator (fun z => ENNReal.ofReal (Real.pi * (1 - z ^ 2))) := by
    ext z
    by_cases hz : 0 < z
    · by_cases hzt : z < t
      · simp only [Pi.add_apply, indicator_of_mem (show z ∈ Ioo 0 t from ⟨hz,hzt⟩)]
        rw [sphereProjection_north_slice_volume_lower ht ht1 hz hzt,
          indicator_of_notMem (show z ∉ Ico t 1 from fun h => (not_le.mpr hzt) h.1), add_zero]
      · by_cases hz1 : z < 1
        · rw [sphereProjection_north_slice_volume_upper ht (le_of_not_gt hzt) hz1]
          simp [indicator_of_notMem (show z ∉ Ioo 0 t from fun h => hzt h.2),
            indicator_of_mem (show z ∈ Ico t 1 from ⟨le_of_not_gt hzt,hz1⟩)]
        · rw [sphereProjection_north_slice_empty ht (Or.inr (le_of_not_gt hz1))]
          simp [indicator_of_notMem (show z ∉ Ioo 0 t from fun h => hzt h.2),
            indicator_of_notMem (show z ∉ Ico t 1 from fun h => hz1 h.2)]
    · rw [sphereProjection_north_slice_empty ht (Or.inl (le_of_not_gt hz))]
      simp [indicator_of_notMem (show z ∉ Ioo 0 t from fun h => hz h.1),
        indicator_of_notMem (show z ∉ Ico t 1 from fun h => hz (lt_of_lt_of_le ht h.1))]
  rw [heq]
  change (∫⁻ z, (Ioo 0 t).indicator (fun z => ENNReal.ofReal (Real.pi * ((z / t) ^ 2 - z ^ 2))) z +
    (Ico t 1).indicator (fun z => ENNReal.ofReal (Real.pi * (1 - z ^ 2))) z) = _
  rw [lintegral_add_left
    ((Measurable.ennreal_ofReal (by fun_prop)).indicator measurableSet_Ioo)
    ((Ico t 1).indicator _), lintegral_indicator measurableSet_Ioo,
    lintegral_indicator measurableSet_Ico]
lemma sphereProjection_north_cone_volume {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    volume (Ioo (0 : ℝ) 1 • (Subtype.val '' {y : Sphere | t ≤ (y : Ambient) 0})) =
      ENNReal.ofReal (2 * Real.pi / 3 * (1 - t)) := by
  rw [sphereProjection_north_cone_integrals ht ht1]
  have hlint : IntegrableOn (fun z : ℝ => Real.pi * ((z / t) ^ 2 - z ^ 2)) (Ioo 0 t) :=
    (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self
  have huint : IntegrableOn (fun z : ℝ => Real.pi * (1 - z ^ 2)) (Ico t 1) :=
    (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ico_subset_Icc_self
  have hln : 0 ≤ᵐ[volume.restrict (Ioo 0 t)] (fun z : ℝ => Real.pi * ((z / t) ^ 2 - z ^ 2)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    apply mul_nonneg Real.pi_pos.le
    have h : z ≤ z / t := (le_div_iff₀ ht).mpr (by nlinarith [hz.1,hz.2])
    exact sub_nonneg.mpr ((sq_le_sq₀ hz.1.le (div_pos hz.1 ht).le).mpr h)
  have hun : 0 ≤ᵐ[volume.restrict (Ico t 1)] (fun z : ℝ => Real.pi * (1 - z ^ 2)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with z hz
    apply mul_nonneg Real.pi_pos.le
    have hz0 := lt_of_lt_of_le ht hz.1
    nlinarith [hz.2]
  rw [← ofReal_integral_eq_lintegral_ofReal hlint hln,
    ← ofReal_integral_eq_lintegral_ofReal huint hun]
  rw [← ENNReal.ofReal_add (integral_nonneg_of_ae hln) (integral_nonneg_of_ae hun)]
  congr 1
  rw [← integral_Ioc_eq_integral_Ioo, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le ht.le, ← intervalIntegral.integral_of_le ht1]
  simp_rw [div_pow]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      ((intervalIntegral.intervalIntegrable_pow 2).div_const _) (intervalIntegral.intervalIntegrable_pow 2),
    intervalIntegral.integral_div, integral_pow,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      intervalIntegrable_const (intervalIntegral.intervalIntegrable_pow 2),
    intervalIntegral.integral_const, integral_pow]
  simp only [Nat.reduceAdd, Nat.cast_ofNat, zero_pow, sub_zero, one_pow, one_mul]
  field_simp
  <;> ring

lemma sphereArea_projection_eq_coordinate (x : Sphere) (i : Fin 3) :
    Measure.map (fun y : Sphere => (1 - inner ℝ (x : Ambient) (y : Ambient)) / 2)
      sphereArea =
    Measure.map (fun y : Sphere => (1 - (y : Ambient) i) / 2) sphereArea := by
  let z : Sphere := ⟨EuclideanSpace.single i (1 : ℝ), by
    simp [mem_sphere_zero_iff_norm, PiLp.norm_single]⟩
  simpa [z, EuclideanSpace.inner_single_left] using sphereArea_projection_independent x z

lemma sphereProjection_raw_north_cap {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    (volume : Measure Ambient).toSphere {y : Sphere | t ≤ (y : Ambient) 0} =
      ENNReal.ofReal (2 * Real.pi * (1-t)) := by
  rw [Measure.toSphere_apply' _ (by measurability), sphereProjection_north_cone_volume ht ht1]
  have hd : Module.finrank ℝ Ambient = 3 := by simp [Ambient]
  simp only [hd, Nat.cast_ofNat]
  rw [show (3 : ℝ≥0∞) = ENNReal.ofReal (3 : ℝ) by norm_num,
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

lemma sphereProjection_raw_antipodal (t : ℝ) :
    (volume : Measure Ambient).toSphere {y : Sphere | (y : Ambient) 0 ≤ t} =
      (volume : Measure Ambient).toSphere {y : Sphere | -t ≤ (y : Ambient) 0} := by
  let g : Ambient ≃ₗᵢ[ℝ] Ambient := LinearIsometryEquiv.neg ℝ
  have hm : MeasurableSet {y : Sphere | (y : Ambient) 0 ≤ t} := by measurability
  have h := (sphereRotation_preserving g).measure_preimage hm.nullMeasurableSet
  have heq : sphereRotation g ⁻¹' {y : Sphere | (y : Ambient) 0 ≤ t} =
      {y : Sphere | -t ≤ (y : Ambient) 0} := by
    ext y
    simp only [mem_preimage, mem_setOf_eq]
    change -(y : Ambient) 0 ≤ t ↔ -t ≤ (y : Ambient) 0
    constructor <;> intro hy <;> linarith
  rw [heq] at h
  exact h.symm

theorem sphereArea_uniform_projection (x : Sphere) :
    Measure.map (fun y : Sphere => (1 - inner ℝ (x : Ambient) (y : Ambient)) / 2)
      sphereArea = (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1) := by
  rw [sphereArea_projection_eq_coordinate x 0]
  apply SphereProjection.projection_of_raw_caps sphereProjection_raw_mass
  exact SphereProjection.raw_lower_caps_of_positive_north
    (volume : Measure Ambient).toSphere sphereProjection_raw_mass
    sphereProjection_raw_antipodal (fun _ ht ht1 => sphereProjection_raw_north_cap ht ht1)

end DedekindZetaZeroFree.ComplexFractionalInverse

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Schwartz.TranslationInvariantDistributions
section







section

namespace DedekindZetaZeroFree.KPCplxOpenCellDistributionsInfinitesimal

open scoped Topology

theorem compactly_supported_directional_quotient_tendstoUniformly
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (v : E) :
    TendstoUniformly (fun t : ℝ => fun x : E =>
      t⁻¹ • (f (x + t • v) - f x))
      (fun x : E => fderiv ℝ f x v) (𝓝[≠] 0) := by
  have hu : UniformContinuous (fderiv ℝ f) :=
    (hc.fderiv ℝ).uniformContinuous_of_continuous (hf.continuous_fderiv one_ne_zero)
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  let C : ℝ := ε / (‖v‖ + 1)
  have hC : 0 < C := div_pos hε (by positivity)
  obtain ⟨δ, hδ, hδbound⟩ := Metric.uniformContinuous_iff.mp hu C hC
  have htend : Filter.Tendsto (fun t : ℝ => ‖t • v‖) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (((continuous_id : Continuous (fun t : ℝ => t)).smul (continuous_const : Continuous (fun _ : ℝ => v))).norm.tendsto (0 : ℝ)).mono_left
      nhdsWithin_le_nhds
  filter_upwards [htend.eventually (gt_mem_nhds hδ), self_mem_nhdsWithin] with t ht htne
  have ht0 : t ≠ 0 := htne
  intro x
  have hb : ∀ y ∈ segment ℝ x (x + t • v), ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ C := by
    intro y hy
    apply le_of_lt
    rw [← dist_eq_norm]
    apply hδbound
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (norm_sub_le_of_mem_segment hy) (by simpa using ht)
  have hm := (convex_segment x (x + t • v)).norm_image_sub_le_of_norm_fderiv_le'
    (fun y _ => (hf.differentiable one_ne_zero).differentiableAt) hb
    (left_mem_segment ℝ x (x + t • v)) (right_mem_segment ℝ x (x + t • v))
  have heq : t⁻¹ • (f (x + t • v) - f x) - fderiv ℝ f x v =
      t⁻¹ • (f (x + t • v) - f x - fderiv ℝ f x (t • v)) := by
    simp [smul_sub, smul_smul, ht0]
  rw [dist_comm, dist_eq_norm, heq, norm_smul]
  calc
    ‖t⁻¹‖ * ‖f (x + t • v) - f x - fderiv ℝ f x (t • v)‖
        ≤ ‖t⁻¹‖ * (C * ‖t • v‖) := by
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          simpa using hm
    _ = C * ‖v‖ := by
      rw [norm_smul, norm_inv]
      have hn : ‖t‖ ≠ 0 := norm_ne_zero_iff.mpr ht0
      field_simp
    _ < ε := by
      dsimp [C]
      rw [div_mul_eq_mul_div]
      apply (div_lt_iff₀ (show 0 < ‖v‖ + 1 by positivity)).2
      nlinarith [norm_nonneg v]

end DedekindZetaZeroFree.KPCplxOpenCellDistributionsInfinitesimal

end

section

namespace DedekindZetaZeroFree.KPCplxOpenCellDistributionsInfinitesimal

theorem iteratedFDeriv_directional_derivative
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (v : E) (i : ℕ) (x : E) :
    iteratedFDeriv ℝ i (fun y => fderiv ℝ f y v) x =
      fderiv ℝ (iteratedFDeriv ℝ i f) x v := by
  induction i generalizing x with
  | zero =>
    ext m
    rw [← fderiv_continuousMultilinear_apply_const_apply
      ((hf.iteratedFDeriv_right (m := (⊤ : ℕ∞)) (i := 0) (by simp)).differentiable
        (by simp) x)]
    simp only [iteratedFDeriv_zero_apply]
  | succ i ih =>
    let J := iteratedFDeriv ℝ i f
    have hJ : ContDiff ℝ (⊤ : ℕ∞) J :=
      hf.iteratedFDeriv_right (by simp)
    have hdJ := (hJ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable
      (by simp) x
    have heq : iteratedFDeriv ℝ i (fun y => fderiv ℝ f y v) =
        (fun y => fderiv ℝ J y v) := funext ih
    ext m
    rw [iteratedFDeriv_succ_apply_left, heq]
    rw [← fderiv_continuousMultilinear_apply_const_apply
      ((hf.iteratedFDeriv_right (m := (⊤ : ℕ∞)) (i := i+1) (by simp)).differentiable
        (by simp) x)]
    have heq' : (fun y => iteratedFDeriv ℝ (i+1) f y m) =
        (fun y => fderiv ℝ J y (m 0) (Fin.tail m)) := rfl
    rw [heq', fderiv_continuousMultilinear_apply_const_apply
      (((hJ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply
        contDiff_const).differentiable (by simp) x)]
    rw [fderiv_clm_apply hdJ (differentiableAt_const v),
      fderiv_clm_apply hdJ (differentiableAt_const (m 0))]
    simpa using congrArg (fun c => c (Fin.tail m))
      (hJ.contDiffAt.isSymmSndFDerivAt (by simp) (m 0) v)

end DedekindZetaZeroFree.KPCplxOpenCellDistributionsInfinitesimal

end

section

namespace DedekindZetaZeroFree.KPCplxOpenCellTranslationInvariance

open scoped Distributions Topology
open Set Filter

noncomputable def translationForDifferenceQuotient (t : ℂ)
    (φ : 𝓓((⊤ : TopologicalSpace.Opens ℂ), ℂ)) :
    𝓓((⊤ : TopologicalSpace.Opens ℂ), ℂ) where
  toFun x := φ (x + t)
  contDiff' := φ.contDiff.comp (contDiff_id.add contDiff_const)
  hasCompactSupport' := φ.hasCompactSupport.comp_homeomorph (Homeomorph.addRight t)
  tsupport_subset' := by simp

theorem invariant_annihilates_translation_difference
    (D : 𝓓((⊤ : TopologicalSpace.Opens ℂ), ℂ) →L[ℂ] ℂ)
    (hD : ∀ (t : ℂ) (φ χ : 𝓓((⊤ : TopologicalSpace.Opens ℂ), ℂ)),
      (∀ x : ℂ, χ x = φ (x + t)) → D χ = D φ)
    (t : ℂ) (φ : 𝓓((⊤ : TopologicalSpace.Opens ℂ), ℂ)) :
    D (translationForDifferenceQuotient t φ - φ) = 0 := by
  have ht : D (translationForDifferenceQuotient t φ) = D φ := hD t φ (translationForDifferenceQuotient t φ) (fun _ => rfl)
  rw [map_sub, ht, sub_self]

noncomputable def translationDifferenceQuotient (t : ℝ) (v : ℂ)
    (φ : 𝓓((⊤ : TopologicalSpace.Opens ℂ), ℂ)) :
    𝓓((⊤ : TopologicalSpace.Opens ℂ), ℂ) :=
  (↑(t⁻¹) : ℂ) • (translationForDifferenceQuotient (t • v) φ - φ)

theorem invariant_annihilates_translation_difference_quotient
    (D : 𝓓((⊤ : TopologicalSpace.Opens ℂ), ℂ) →L[ℂ] ℂ)
    (hD : ∀ (t : ℂ) (φ χ : 𝓓((⊤ : TopologicalSpace.Opens ℂ), ℂ)),
      (∀ x : ℂ, χ x = φ (x + t)) → D χ = D φ)
    (t : ℝ) (v : ℂ) (φ : 𝓓((⊤ : TopologicalSpace.Opens ℂ), ℂ)) :
    D (translationDifferenceQuotient t v φ) = 0 := by
  simp only [translationDifferenceQuotient, map_smul]
  rw [invariant_annihilates_translation_difference D hD]
  simp

noncomputable def differenceQuotientCompact (v : ℂ)
    (φ : 𝓓((⊤ : TopologicalSpace.Opens ℂ), ℂ)) : TopologicalSpace.Compacts ℂ :=
  ⟨Metric.cthickening ‖v‖ (tsupport φ), φ.hasCompactSupport.cthickening⟩

lemma translation_support_subset_differenceQuotientCompact (t : ℝ) (v : ℂ)
    (φ : 𝓓((⊤ : TopologicalSpace.Opens ℂ), ℂ)) (ht : ‖t‖ ≤ 1) :
    tsupport (translationForDifferenceQuotient (t • v) φ) ⊆
      differenceQuotientCompact v φ := by
  apply closure_minimal _ Metric.isClosed_cthickening
  intro x hx
  have hy : x + t • v ∈ tsupport φ := subset_tsupport φ (by
    simpa [Function.mem_support, translationForDifferenceQuotient] using hx)
  apply Metric.mem_cthickening_of_dist_le x (x + t • v) ‖v‖ (tsupport φ) hy
  simpa [dist_eq_norm, norm_smul] using mul_le_of_le_one_left (norm_nonneg v) ht

lemma quotient_support_subset_differenceQuotientCompact (t : ℝ) (v : ℂ)
    (φ : 𝓓((⊤ : TopologicalSpace.Opens ℂ), ℂ)) (ht : ‖t‖ ≤ 1) :
    tsupport (translationDifferenceQuotient t v φ) ⊆ differenceQuotientCompact v φ := by
  apply closure_minimal _ Metric.isClosed_cthickening
  intro x hx
  have hdiff : (translationForDifferenceQuotient (t • v) φ - φ) x ≠ 0 := by
    intro h
    apply hx
    change (↑(t⁻¹) : ℂ) • ((translationForDifferenceQuotient (t • v) φ - φ) x) = 0
    rw [h, smul_zero]
  by_cases hφ : φ x = 0
  · apply translation_support_subset_differenceQuotientCompact t v φ ht
    apply subset_tsupport
    simpa [Function.mem_support, hφ] using hdiff
  · exact Metric.self_subset_cthickening (δ := ‖v‖) (tsupport φ) (subset_tsupport φ hφ)

lemma derivative_support_subset_differenceQuotientCompact (v : ℂ)
    (φ : 𝓓((⊤ : TopologicalSpace.Opens ℂ), ℂ)) :
    tsupport (TestFunction.lineDerivCLM ℂ v φ :
      𝓓((⊤ : TopologicalSpace.Opens ℂ), ℂ)) ⊆ differenceQuotientCompact v φ := by
  apply closure_minimal _ Metric.isClosed_cthickening
  intro x hx
  apply Metric.self_subset_cthickening (δ := ‖v‖) (tsupport φ)
  apply support_fderiv_subset ℝ
  intro hzero
  apply hx
  rw [TestFunction.lineDerivCLM_apply_of_le (by simp),
    (φ.contDiff.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv, hzero]
  rfl

noncomputable def supportedDifferenceQuotient (t : ℝ) (v : ℂ)
    (φ : 𝓓((⊤ : TopologicalSpace.Opens ℂ), ℂ)) (ht : ‖t‖ ≤ 1) :
    𝓓_{differenceQuotientCompact v φ}(ℂ, ℂ) :=
  ContDiffMapSupportedIn.of_support_subset
    (translationDifferenceQuotient t v φ).contDiff
    (subset_tsupport _ |>.trans (quotient_support_subset_differenceQuotientCompact t v φ ht))

noncomputable def supportedDirectionalDerivative (v : ℂ)
    (φ : 𝓓((⊤ : TopologicalSpace.Opens ℂ), ℂ)) :
    𝓓_{differenceQuotientCompact v φ}(ℂ, ℂ) :=
  ContDiffMapSupportedIn.of_support_subset
    (TestFunction.lineDerivCLM ℂ v φ : 𝓓((⊤ : TopologicalSpace.Opens ℂ), ℂ)).contDiff
    (subset_tsupport _ |>.trans (derivative_support_subset_differenceQuotientCompact v φ))

lemma supported_smooth_tendsto_of_all_jets
    {K : TopologicalSpace.Compacts ℂ} {ι : Type*} {l : Filter ι}
    (f : ι → 𝓓_{K}(ℂ, ℂ)) (g : 𝓓_{K}(ℂ, ℂ))
    (h : ∀ i : ℕ, TendstoUniformly (fun a => iteratedFDeriv ℝ i (f a))
      (iteratedFDeriv ℝ i g) l) : Tendsto f l (𝓝 g) := by
  change Tendsto f l (@nhds _ (⨅ i : ℕ,
    TopologicalSpace.induced (ContDiffMapSupportedIn.structureMapLM ℝ ⊤ i)
      inferInstance) g)
  rw [nhds_iInf]
  apply tendsto_iInf.mpr
  intro i
  rw [nhds_induced, tendsto_comap_iff]
  apply BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mpr
  simpa only [Function.comp_apply, ContDiffMapSupportedIn.structureMapLM_top_apply] using h i

noncomputable def supportedDifferenceQuotientFamily (v : ℂ)
    (φ : 𝓓((⊤ : TopologicalSpace.Opens ℂ), ℂ))
    (t : ℝ) : 𝓓_{differenceQuotientCompact v φ}(ℂ, ℂ) :=
  if ht : ‖t‖ ≤ 1 then supportedDifferenceQuotient t v φ ht else 0

lemma translationDifferenceQuotient_tendsto_of_all_jets (v : ℂ)
    (φ : 𝓓((⊤ : TopologicalSpace.Opens ℂ), ℂ))
    (h : ∀ i : ℕ, TendstoUniformly
      (fun t : ℝ => iteratedFDeriv ℝ i (supportedDifferenceQuotientFamily v φ t))
      (iteratedFDeriv ℝ i (supportedDirectionalDerivative v φ)) (𝓝[≠] 0)) :
    Tendsto (fun t : ℝ => translationDifferenceQuotient t v φ) (𝓝[≠] 0)
      (𝓝 (TestFunction.lineDerivCLM ℂ v φ :
        𝓓((⊤ : TopologicalSpace.Opens ℂ), ℂ))) := by
  have hs := supported_smooth_tendsto_of_all_jets
    (supportedDifferenceQuotientFamily v φ) (supportedDirectionalDerivative v φ) h
  have hi := (TestFunction.ofSupportedInCLM ℂ
    (show (differenceQuotientCompact v φ : Set ℂ) ⊆
      (⊤ : TopologicalSpace.Opens ℂ) from fun _ _ => Set.mem_univ _)).continuous.tendsto
    (supportedDirectionalDerivative v φ)
  have hlim := hi.comp hs
  have he : ∀ᶠ t : ℝ in 𝓝[≠] 0, ‖t‖ ≤ 1 := by
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    have := Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1)
    filter_upwards [this] with t ht
    exact (show ‖t‖ < 1 by simpa [Metric.mem_ball, dist_zero_right] using ht).le
  apply hlim.congr'
  filter_upwards [he] with t ht
  ext x
  change supportedDifferenceQuotientFamily v φ t x = translationDifferenceQuotient t v φ x
  rw [supportedDifferenceQuotientFamily, dif_pos ht]
  rfl

lemma invariant_annihilates_directional_derivatives_of_all_jets
    (D : 𝓓((⊤ : TopologicalSpace.Opens ℂ), ℂ) →L[ℂ] ℂ)
    (hD : ∀ (t : ℂ) (φ χ : 𝓓((⊤ : TopologicalSpace.Opens ℂ), ℂ)),
      (∀ x : ℂ, χ x = φ (x + t)) → D χ = D φ)
    (v : ℂ) (φ : 𝓓((⊤ : TopologicalSpace.Opens ℂ), ℂ))
    (h : ∀ i : ℕ, TendstoUniformly
      (fun t : ℝ => iteratedFDeriv ℝ i (supportedDifferenceQuotientFamily v φ t))
      (iteratedFDeriv ℝ i (supportedDirectionalDerivative v φ)) (𝓝[≠] 0)) :
    D (TestFunction.lineDerivCLM ℂ v φ :
      𝓓((⊤ : TopologicalSpace.Opens ℂ), ℂ)) = 0 := by
  have hl := D.continuous.tendsto _ |>.comp
    (translationDifferenceQuotient_tendsto_of_all_jets v φ h)
  have hz : (fun t : ℝ => D (translationDifferenceQuotient t v φ)) = fun _ => 0 :=
    funext fun t => invariant_annihilates_translation_difference_quotient D hD t v φ
  simp only [Function.comp_def] at hl
  rw [hz] at hl
  exact tendsto_nhds_unique hl tendsto_const_nhds

lemma translationDifferenceQuotient_iteratedFDeriv (t : ℝ) (v : ℂ)
    (φ : 𝓓((⊤ : TopologicalSpace.Opens ℂ), ℂ)) (i : ℕ) (x : ℂ) :
    iteratedFDeriv ℝ i (translationDifferenceQuotient t v φ) x =
      t⁻¹ • (iteratedFDeriv ℝ i φ (x + t • v) - iteratedFDeriv ℝ i φ x) := by
  have he : (translationDifferenceQuotient t v φ : ℂ → ℂ) =
      t⁻¹ • (fun y : ℂ => φ (y + t • v) - φ y) := by
    funext y
    simp [translationDifferenceQuotient, translationForDifferenceQuotient,
      Complex.real_smul]
  have hf : ContDiff ℝ (i : ℕ) (φ : ℂ → ℂ) := φ.contDiff.of_le (by simp)
  have htr : ContDiff ℝ (i : ℕ) (fun y : ℂ => φ (y + t • v)) :=
    hf.comp (contDiff_id.add contDiff_const)
  have hsub : ContDiff ℝ (i : ℕ) (fun y : ℂ => φ (y + t • v) - φ y) := htr.sub hf
  rw [he, iteratedFDeriv_const_smul_apply hsub.contDiffAt,
    fun_iteratedFDeriv_sub_apply htr.contDiffAt hf.contDiffAt,
    iteratedFDeriv_comp_add_right]

theorem invariant_annihilates_directional_derivatives
    (D : 𝓓((⊤ : TopologicalSpace.Opens ℂ), ℂ) →L[ℂ] ℂ)
    (hD : ∀ (t : ℂ) (φ χ : 𝓓((⊤ : TopologicalSpace.Opens ℂ), ℂ)),
      (∀ x : ℂ, χ x = φ (x + t)) → D χ = D φ)
    (v : ℂ) (φ : 𝓓((⊤ : TopologicalSpace.Opens ℂ), ℂ)) :
    D (TestFunction.lineDerivCLM ℂ v φ :
      𝓓((⊤ : TopologicalSpace.Opens ℂ), ℂ)) = 0 := by
  apply invariant_annihilates_directional_derivatives_of_all_jets D hD v φ
  intro i
  have hjet : ContDiff ℝ 1 (iteratedFDeriv ℝ i φ) :=
    φ.contDiff.iteratedFDeriv_right (by simp)
  have hlim := DedekindZetaZeroFree.KPCplxOpenCellDistributionsInfinitesimal.compactly_supported_directional_quotient_tendstoUniformly
      (iteratedFDeriv ℝ i φ) hjet (φ.hasCompactSupport.iteratedFDeriv i) v
  have hder : (supportedDirectionalDerivative v φ : ℂ → ℂ) =
      fun x => fderiv ℝ φ x v := by
    funext x
    change (TestFunction.lineDerivCLM ℂ v φ :
      𝓓((⊤ : TopologicalSpace.Opens ℂ), ℂ)) x = _
    rw [TestFunction.lineDerivCLM_apply_of_le (by simp),
      (φ.contDiff.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv]
  have hderjet : iteratedFDeriv ℝ i (supportedDirectionalDerivative v φ) =
      fun x => fderiv ℝ (iteratedFDeriv ℝ i φ) x v := by
    rw [hder]
    funext x
    exact DedekindZetaZeroFree.KPCplxOpenCellDistributionsInfinitesimal.iteratedFDeriv_directional_derivative φ φ.contDiff v i x
  rw [hderjet]
  apply (tendstoUniformly_congr (F := fun t : ℝ =>
    iteratedFDeriv ℝ i (supportedDifferenceQuotientFamily v φ t))
    (F' := fun t : ℝ => fun x : ℂ =>
      t⁻¹ • (iteratedFDeriv ℝ i φ (x + t • v) - iteratedFDeriv ℝ i φ x))
    (p := 𝓝[≠] 0) ?_).mpr hlim
  have he : ∀ᶠ t : ℝ in 𝓝[≠] 0, ‖t‖ ≤ 1 := by
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1)]
      with t ht
    exact (show ‖t‖ < 1 by
      simpa [Metric.mem_ball, dist_zero_right] using ht).le
  filter_upwards [he] with t ht
  have hquot : (supportedDifferenceQuotientFamily v φ t : ℂ → ℂ) =
      translationDifferenceQuotient t v φ := by
    rw [supportedDifferenceQuotientFamily, dif_pos ht]
    rfl
  rw [hquot]
  funext x
  exact translationDifferenceQuotient_iteratedFDeriv t v φ i x

end DedekindZetaZeroFree.KPCplxOpenCellTranslationInvariance

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.FiniteDimensional.CompatibleComplexNorm
section







namespace DedekindZetaZeroFree.CompatibleFiniteNorm

noncomputable section

variable {𝕜 V : Type*} [NormedField 𝕜] [AddCommGroup V] [Module 𝕜 V]

abbrev normedAddCommGroup (N : AddGroupNorm V) : NormedAddCommGroup V :=
  N.toNormedAddCommGroup

abbrev normedSpace (N : AddGroupNorm V)
    (hN : ∀ (c : 𝕜) (v : V), N (c • v) = ‖c‖ * N v) :
    @NormedSpace 𝕜 V _ (normedAddCommGroup N).toSeminormedAddCommGroup := by
  letI := normedAddCommGroup N
  exact { toModule := (inferInstance : Module 𝕜 V)
          norm_smul_le := fun c v => (hN c v).le }

abbrev topology (N : AddGroupNorm V) : TopologicalSpace V :=
  (normedAddCommGroup N).toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

theorem exists_compatible (V : Type*) [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V] :
    ∃ N : AddGroupNorm V, ∀ (c : ℂ) (v : V), N (c • v) = ‖c‖ * N v := by
  classical
  let E := (Module.finBasis ℂ V).equivFun
  let N : AddGroupNorm V := {
    toFun := fun v => ‖E v‖
    map_zero' := by simp
    add_le' := by intro x y; simp only [map_add]; exact norm_add_le _ _
    neg' := by intro x; simp
    eq_zero_of_map_eq_zero' := by
      intro x hx
      exact E.injective (by simpa using norm_eq_zero.mp hx)
  }
  refine ⟨N, ?_⟩
  intro c v
  change ‖E (c • v)‖ = ‖c‖ * ‖E v‖
  rw [map_smul, norm_smul]

end
end DedekindZetaZeroFree.CompatibleFiniteNorm

end

-- Begin source: DedekindZetaZeroFree.Analysis.HarmonicPolynomials.FiniteFischerDecomposition
section






namespace DedekindZetaZeroFree.ComplexFractionalInverse.FiniteFischerRaw
open KPCplxIntertwinerEigenvalues
open scoped BigOperators
open MvPolynomial

noncomputable def radiusQuadratic : MvPolynomial (Fin 3) ℂ :=
  ∑ i : Fin 3, MvPolynomial.X i ^ 2

private lemma deriv_radius (i : Fin 3) :
    pderiv i radiusQuadratic = 2 * X i := by
  classical
  simp only [radiusQuadratic, map_sum, pderiv_pow, pderiv_X, pow_one]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j hj hji; simp [Pi.single_eq_of_ne hji]
  · simp
private lemma radius_homogeneous : radiusQuadratic.IsHomogeneous 2 := by
  apply IsHomogeneous.sum
  intro i hi
  exact isHomogeneous_X_pow i 2
private lemma lap_radius_mul (q : MvPolynomial (Fin 3) ℂ) :
    polynomialLaplacian (radiusQuadratic * q) =
      radiusQuadratic * polynomialLaplacian q + 6 * q +
        4 * ∑ i : Fin 3, X i * pderiv i q := by
  change (∑ i : Fin 3, pderiv i (pderiv i (radiusQuadratic * q))) = _
  have hc (i : Fin 3) : pderiv i (2 : MvPolynomial (Fin 3) ℂ) = 0 := by
    simpa only [map_ofNat] using (pderiv_C (a := (2 : ℂ)) (i := i))
  simp only [pderiv_mul, deriv_radius, map_add, hc, pderiv_X_self]
  change _ = radiusQuadratic * (∑ i : Fin 3, pderiv i (pderiv i q)) + _ + _
  simp only [Fin.sum_univ_three]
  ring
private lemma lap_radius_hom {q : MvPolynomial (Fin 3) ℂ} {d : ℕ}
    (hq : q.IsHomogeneous d) :
    polynomialLaplacian (radiusQuadratic * q) =
      radiusQuadratic * polynomialLaplacian q +
        (2 * (2 * (d : ℂ) + 3)) • q := by
  rw [lap_radius_mul, hq.sum_X_mul_pderiv]
  simp only [nsmul_eq_mul, smul_eq_C_mul, map_mul, map_add, map_ofNat, map_one, C_eq_coe_nat]
  ring

theorem laplacian_radius_pow {q : MvPolynomial (Fin 3) ℂ} {degree : ℕ}
    (hq : q.IsHomogeneous degree) (k : ℕ) :
    polynomialLaplacian (radiusQuadratic ^ k * q) =
      radiusQuadratic ^ k * polynomialLaplacian q +
        (2 * (k : ℂ) * (2 * (degree : ℂ) + 2 * (k : ℂ) + 1)) •
          (radiusQuadratic ^ (k - 1) * q) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hh : (radiusQuadratic ^ k * q).IsHomogeneous (2 * k + degree) :=
      (radius_homogeneous.pow k).mul hq
    rw [pow_succ', mul_assoc, lap_radius_hom hh, ih]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_succ,
      Nat.add_sub_cancel, smul_eq_C_mul, map_mul, map_add, map_ofNat, map_one, C_eq_coe_nat]
    cases k with
    | zero => simp only [pow_zero, one_mul, Nat.cast_zero, mul_zero, zero_mul,
        zero_add, add_zero, map_zero, pow_one]; ring
    | succ k =>
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
      ring

private lemma lap_hom {p : MvPolynomial (Fin 3) ℂ} {n : ℕ}
    (hp : p.IsHomogeneous n) : (polynomialLaplacian p).IsHomogeneous (n - 2) := by
  change (∑ i : Fin 3, pderiv i (pderiv i p)).IsHomogeneous _
  apply IsHomogeneous.sum
  intro i hi
  simpa only [Nat.sub_sub] using hp.pderiv.pderiv (i := i)
private lemma lap_low {p : MvPolynomial (Fin 3) ℂ} {n : ℕ}
    (hp : p.IsHomogeneous n) (hn : n ≤ 1) : polynomialLaplacian p = 0 := by
  have hzero {q : MvPolynomial (Fin 3) ℂ} (hq : q.IsHomogeneous 0) (i : Fin 3) :
      pderiv i q = 0 := by
    rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hq
    rw [hq, pderiv_C]
  change (∑ i : Fin 3, pderiv i (pderiv i p)) = 0
  apply Finset.sum_eq_zero
  intro i hi
  apply hzero
  simpa only [Nat.sub_eq_zero_of_le hn] using hp.pderiv (i := i)
private lemma harmonic_smul {p : MvPolynomial (Fin 3) ℂ} {n : ℕ}
    (hp : p ∈ harmonicPolynomials n) (c : ℂ) : c • p ∈ harmonicPolynomials n :=
  (harmonicPolynomials n).smul_mem c hp
private lemma radial_inverse {p : MvPolynomial (Fin 3) ℂ} {n : ℕ}
    (hp : p ∈ harmonicPolynomials n) (k : ℕ) :
    polynomialLaplacian (radiusQuadratic ^ (k + 1) *
      ((2 * ((k + 1 : ℕ) : ℂ) * (2 * (n : ℂ) + 2 * ((k + 1 : ℕ) : ℂ) + 1))⁻¹ • p)) =
      radiusQuadratic ^ k * p := by
  let c : ℂ := 2 * ((k + 1 : ℕ) : ℂ) * (2 * (n : ℂ) + 2 * ((k + 1 : ℕ) : ℂ) + 1)
  have hc : c ≠ 0 := by
    dsimp [c]
    norm_cast
  have hh := harmonic_smul hp c⁻¹
  rw [laplacian_radius_pow hh.1]
  have hz : polynomialLaplacian (c⁻¹ • p) = 0 := hh.2
  change polynomialLaplacian (c⁻¹ • p) = 0 at hz
  change _ + c • (radiusQuadratic ^ (k + 1 - 1) * (c⁻¹ • p)) = _
  rw [hz]
  simp only [mul_zero, zero_add, Nat.add_sub_cancel, mul_smul_comm,
    smul_smul, mul_inv_cancel₀ hc, one_smul]

theorem homogeneous_fischer {p : MvPolynomial (Fin 3) ℂ} {degree : ℕ}
    (hp : p.IsHomogeneous degree) :
    ∃ h : ℕ → MvPolynomial (Fin 3) ℂ,
      (∀ k ≤ degree / 2, h k ∈ harmonicPolynomials (degree - 2 * k)) ∧
      p = ∑ k ∈ Finset.range (degree / 2 + 1), radiusQuadratic ^ k * h k := by
  classical
  induction degree using Nat.strongRecOn generalizing p with
  | ind d ih =>
    by_cases hd : d ≤ 1
    · refine ⟨fun _ => p, ?_, ?_⟩
      · intro k hk
        have hk0 : k = 0 := by omega
        subst k
        exact ⟨hp, lap_low hp hd⟩
      · have hd0 : d / 2 = 0 := by omega
        simp [hd0]
    · obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
      have hl : (polynomialLaplacian p).IsHomogeneous n := by
        simpa using lap_hom hp
      obtain ⟨h, hh, he⟩ := ih n (by omega) hl
      let c (k : ℕ) : ℂ :=
        2 * ((k + 1 : ℕ) : ℂ) * (2 * ((n - 2 * k : ℕ) : ℂ) + 2 * ((k + 1 : ℕ) : ℂ) + 1)
      let g (k : ℕ) : MvPolynomial (Fin 3) ℂ := (c k)⁻¹ • h k
      let r : MvPolynomial (Fin 3) ℂ :=
        ∑ k ∈ Finset.range (n / 2 + 1), radiusQuadratic ^ (k + 1) * g k
      have hg (k : ℕ) (hk : k ≤ n / 2) : g k ∈ harmonicPolynomials (n - 2 * k) :=
        harmonic_smul (hh k hk) _
      have hr : r.IsHomogeneous (n + 2) := by
        apply IsHomogeneous.sum
        intro k hk
        have hk' : k < n / 2 + 1 := Finset.mem_range.mp hk
        have hb : 2 * k ≤ n := by omega
        have hs := (radius_homogeneous.pow (k + 1)).mul (hg k (by omega)).1
        convert hs using 1 <;> omega
      have hrl : polynomialLaplacian r = polynomialLaplacian p := by
        dsimp [r]
        rw [map_sum]
        rw [he]
        apply Finset.sum_congr rfl
        intro k hk
        have hk' : k < n / 2 + 1 := Finset.mem_range.mp hk
        exact radial_inverse (hh k (by omega)) k
      have hediv : (n + 2) / 2 = n / 2 + 1 := by omega
      refine ⟨fun k => if k = 0 then p - r else g (k - 1), ?_, ?_⟩
      · intro k hk
        by_cases hk0 : k = 0
        · subst k
          simp only [ite_true, mul_zero, Nat.sub_zero]
          exact ⟨hp.sub hr, by change polynomialLaplacian (p - r) = 0; rw [map_sub, hrl, sub_self]⟩
        · simp only [hk0, ite_false]
          convert hg (k - 1) (by omega) using 1
          congr 1
          omega
      · have hediv : (n + 2) / 2 + 1 = (n / 2 + 1) + 1 := by omega
        rw [hediv, Finset.sum_range_succ']
        simp only [pow_zero, ite_true, one_mul, Nat.add_eq_zero_iff, Nat.one_ne_zero,
          and_false, ite_false, Nat.add_sub_cancel]
        change p = r + (p - r)
        ring

end DedekindZetaZeroFree.ComplexFractionalInverse.FiniteFischerRaw

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.SphericalHarmonics.FischerSpanning
section






namespace DedekindZetaZeroFree.ComplexFractionalInverse.FiniteFischerRaw
open KPCplxIntertwinerEigenvalues
open scoped BigOperators

theorem unit_radius_spanning (p : MvPolynomial (Fin 3) ℂ) :
    ∃ (I : Finset ℕ) (h : ℕ → MvPolynomial (Fin 3) ℂ),
      (∀ ℓ ∈ I, h ℓ ∈ harmonicPolynomials ℓ) ∧
      ∀ x : Fin 3 → ℝ, (∑ i : Fin 3, x i ^ 2) = 1 →
        MvPolynomial.eval (fun i => (x i : ℂ)) p =
          ∑ ℓ ∈ I, MvPolynomial.eval (fun i => (x i : ℂ)) (h ℓ) := by
  classical
  have H (d : ℕ) := homogeneous_fischer (MvPolynomial.homogeneousComponent_mem d p)
  choose h hh he using H
  let S : Finset (Σ _ : ℕ, ℕ) := (Finset.range (p.totalDegree + 1)).sigma
    (fun d => Finset.range (d / 2 + 1))
  let degree : (Σ _ : ℕ, ℕ) → ℕ := fun a => a.1 - 2 * a.2
  let I := S.image degree
  let q : ℕ → MvPolynomial (Fin 3) ℂ := fun ℓ =>
    ∑ a ∈ S with degree a = ℓ, h a.1 a.2
  refine ⟨I, q, ?_, ?_⟩
  · intro ℓ hℓ
    apply (harmonicPolynomials ℓ).sum_mem
    intro a ha
    obtain ⟨ha, hdeg⟩ := Finset.mem_filter.mp ha
    obtain ⟨hd, hk⟩ := Finset.mem_sigma.mp ha
    have hk' : a.2 ≤ a.1 / 2 := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have hh' := hh a.1 a.2 hk'
    simpa only [degree, hdeg] using hh'
  · intro x hx
    have hr : MvPolynomial.eval (fun i => (x i : ℂ)) radiusQuadratic = 1 := by
      simp only [radiusQuadratic, map_sum, map_pow, MvPolynomial.eval_X]
      exact_mod_cast hx
    have hs : MvPolynomial.eval (fun i => (x i : ℂ)) p =
        ∑ a ∈ S, MvPolynomial.eval (fun i => (x i : ℂ)) (h a.1 a.2) := by
      rw [← MvPolynomial.sum_homogeneousComponent p, map_sum]
      simp_rw [he, map_sum, map_mul, map_pow, hr, one_pow, one_mul]
      exact Finset.sum_sigma' _ _ _
    rw [hs]
    simp only [q, map_sum]
    exact (Finset.sum_fiberwise_of_maps_to (s := S) (t := I) (g := degree)
      (fun a ha => Finset.mem_image.mpr ⟨a, ha, rfl⟩)
      (fun a => MvPolynomial.eval (fun i => (x i : ℂ)) (h a.1 a.2))).symm

end DedekindZetaZeroFree.ComplexFractionalInverse.FiniteFischerRaw

end

-- Begin source: DedekindZetaZeroFree.Analysis.SmoothSubmoduleSeminormConvergence
section






noncomputable section

namespace DedekindZetaZeroFree.ThetaArchAngularChartSeminorms

open KPCplxPrincipalSeriesCharts Filter Topology

theorem tendsto_submodule_of_chartSeminorm
    {ι : Type*} (s : ℝ) (U : Submodule ℂ (PrincipalSeries s))
    (l : Filter ι) (f : ι → U) (e : U)
    (h : ∀ n : ℕ, Tendsto
      (fun a => chartSeminorm s n ((f a : PrincipalSeries s) - (e : PrincipalSeries s)))
      l (𝓝 (0 : ℝ))) :
    Tendsto f l (𝓝 e) := by
  have hp : WithSeminorms (chartSeminorm s) := ⟨rfl⟩
  rw [tendsto_subtype_rng]
  rw [hp.tendsto_nhds]
  intro n ε hε
  have := h n
  rw [tendsto_order] at this
  exact this.2 ε hε

end DedekindZetaZeroFree.ThetaArchAngularChartSeminorms

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.StretchedExponentialDecay
section






namespace DedekindZetaZeroFree

theorem thetaStretchedExponentialPower (p B : ℝ) (hp : 0 < p) (hB : 0 < B)
    (r : ℝ) :
    Asymptotics.IsLittleO Filter.atTop
      (fun t : ℝ => Real.exp (-B * Real.rpow t p))
      (fun t : ℝ => Real.rpow t r) := by
  have h1 : Asymptotics.IsLittleO Filter.atTop
      (fun x : ℝ => Real.exp (-B * x)) (fun x : ℝ => Real.rpow x (r / p)) :=
    isLittleO_exp_neg_mul_rpow_atTop hB (r / p)
  have h2 : Asymptotics.IsLittleO Filter.atTop
      (fun t : ℝ => Real.exp (-B * Real.rpow t p))
      (fun t : ℝ => Real.rpow (Real.rpow t p) (r / p)) :=
    h1.comp_tendsto (tendsto_rpow_atTop hp)
  refine h2.congr' (Filter.EventuallyEq.refl _ _) ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
  simp only [Real.rpow_eq_pow]
  rw [← Real.rpow_mul ht p (r / p), mul_comm p (r / p), div_mul_cancel₀ r hp.ne']

theorem thetaStretchedExponentialPower_bound (p B : ℝ) (hp : 0 < p) (hB : 0 < B)
    (F : ℝ → ℂ) (A : ℝ) (hA : 0 ≤ A)
    (hF : ∀ t : ℝ, 1 ≤ t → ‖F t‖ ≤ A * Real.exp (-B * Real.rpow t p)) :
    ∀ r : ℝ, Asymptotics.IsBigO Filter.atTop F (fun t : ℝ => Real.rpow t r) := by
  intro r
  have hbig : Asymptotics.IsBigO Filter.atTop F
      (fun t : ℝ => A * Real.exp (-B * Real.rpow t p)) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht
    rw [one_mul, norm_mul, Real.norm_of_nonneg hA,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hF t ht
  have hlit : Asymptotics.IsLittleO Filter.atTop
      (fun t : ℝ => A * Real.exp (-B * Real.rpow t p))
      (fun t : ℝ => Real.rpow t r) :=
    (thetaStretchedExponentialPower p B hp hB r).const_mul_left A
  exact hbig.trans hlit.isBigO

end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Mellin.WeightOneFunctionalEquationPairs
section







namespace DedekindZetaZeroFree.Hecke

open MeasureTheory

theorem existsWeakFEPair_weight_one
    (f g : ℝ → ℂ) (a b w : ℂ) (C B p : ℝ)
    (hf : LocallyIntegrableOn f (Set.Ioi 0))
    (hg : LocallyIntegrableOn g (Set.Ioi 0))
    (hw : w ≠ 0) (hC : 0 ≤ C) (hB : 0 < B) (hp : 0 < p)
    (hfe : ∀ t : ℝ, 0 < t → f (1 / t) = w * (t : ℂ) * g t)
    (hdecay : ∀ t : ℝ, 1 ≤ t →
      ‖f t - a‖ ≤ C * Real.exp (-B * Real.rpow t p) ∧
      ‖g t - b‖ ≤ C * Real.exp (-B * Real.rpow t p)) :
    ∃ P : WeakFEPair ℂ,
      P.f = f ∧ P.g = g ∧ P.k = 1 ∧ P.ε = w ∧ P.f₀ = a ∧ P.g₀ = b := by
  let P : WeakFEPair ℂ :=
    { f := f
      g := g
      k := 1
      ε := w
      f₀ := a
      g₀ := b
      hf_int := hf
      hg_int := hg
      hk := by norm_num
      hε := hw
      h_feq := by
        intro t ht
        simpa only [Real.rpow_one, smul_eq_mul] using hfe t ht
      hf_top := DedekindZetaZeroFree.thetaStretchedExponentialPower_bound
        p B hp hB (fun t => f t - a) C hC (fun t ht => (hdecay t ht).1)
      hg_top := DedekindZetaZeroFree.thetaStretchedExponentialPower_bound
        p B hp hB (fun t => g t - b) C hC (fun t ht => (hdecay t ht).2) }
  exact ⟨P, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem existsStrongFEPair_weight_one
    (f g : ℝ → ℂ) (w : ℂ) (C B p : ℝ)
    (hf : LocallyIntegrableOn f (Set.Ioi 0))
    (hg : LocallyIntegrableOn g (Set.Ioi 0))
    (hw : w ≠ 0) (hC : 0 ≤ C) (hB : 0 < B) (hp : 0 < p)
    (hfe : ∀ t : ℝ, 0 < t → f (1 / t) = w * (t : ℂ) * g t)
    (hdecay : ∀ t : ℝ, 1 ≤ t →
      ‖f t‖ ≤ C * Real.exp (-B * Real.rpow t p) ∧
      ‖g t‖ ≤ C * Real.exp (-B * Real.rpow t p)) :
    ∃ P : WeakFEPair ℂ,
      P.f = f ∧ P.g = g ∧ P.k = 1 ∧ P.ε = w ∧
        P.f₀ = 0 ∧ P.g₀ = 0 ∧ IsStrongFEPair P := by
  obtain ⟨P, hfP, hgP, hkP, hwP, haP, hbP⟩ :=
    existsWeakFEPair_weight_one f g 0 0 w C B p hf hg hw hC hB hp hfe
      (by simpa only [sub_zero] using hdecay)
  exact ⟨P, hfP, hgP, hkP, hwP, haP, hbP, ⟨haP, hbP⟩⟩

end DedekindZetaZeroFree.Hecke

end

-- Begin source: DedekindZetaZeroFree.Analysis.Decay.PowerStretchedExponentialEnvelope
section






namespace DedekindZetaZeroFree.Hecke

theorem power_mul_stretchedExp_le (a p : ℝ) (ha : 0 < a) (hp : 0 < p)
    (R : ℝ) (hR : 0 ≤ R) (t : ℝ) (ht : 1 ≤ t) :
    let L : ℝ := 2 + 2 * R / (a * p)
    Real.rpow t R * Real.exp (-a * Real.rpow t p) ≤
      Real.exp ((R / p) * Real.log L) * Real.exp (-(a / 2) * Real.rpow t p) := by
  dsimp only
  let L : ℝ := 2 + 2 * R / (a * p)
  let q : ℝ := R / p
  let y : ℝ := Real.rpow t p
  have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hy : 0 < y := Real.rpow_pos_of_pos htpos p
  have hq : 0 ≤ q := div_nonneg hR hp.le
  have hL : 0 < L := by
    dsimp [L]
    positivity
  have hidentity : (a / 2) * L = a + q := by
    dsimp [L, q]
    field_simp
    <;> ring
  have hqL : q / L ≤ a / 2 := by
    apply (div_le_iff₀ hL).2
    rw [hidentity]
    linarith
  have hlog := Real.log_le_sub_one_of_pos (div_pos hy hL)
  rw [Real.log_div (ne_of_gt hy) (ne_of_gt hL)] at hlog
  have hlogq := mul_le_mul_of_nonneg_left hlog hq
  have hdecay := mul_le_mul_of_nonneg_right hqL hy.le
  have hexponent : q * Real.log y - (a / 2) * y ≤ q * Real.log L := by
    have heq : q * (y / L) = (q / L) * y := by ring
    rw [← heq] at hdecay
    nlinarith
  have hlogy : Real.log y = p * Real.log t := Real.log_rpow htpos p
  have hqlog : q * Real.log y = Real.log t * R := by
    rw [hlogy]
    dsimp [q]
    field_simp
  change Real.rpow t R * Real.exp (-a * y) ≤
    Real.exp (q * Real.log L) * Real.exp (-(a / 2) * y)
  have hpow : Real.rpow t R = Real.exp (Real.log t * R) :=
    Real.rpow_def_of_pos htpos R
  rw [hpow, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  rw [hqlog] at hexponent
  linarith

end DedekindZetaZeroFree.Hecke

end

-- Begin source: DedekindZetaZeroFree.Analysis.EntireFunctions.OrderOneFromLogarithmicGrowth
section






namespace DedekindZetaZeroFree.Hecke

theorem rlogr_le_rpow_add_const (K : ℝ) (hK : 0 ≤ K) (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ R : ℝ, 0 ≤ R →
      K * (1 + R) * Real.log (2 + R) ≤ Real.rpow R (1 + ε) + B := by
  have hc : 0 < 1 / (4 * (K + 1)) := by positivity
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((isLittleO_log_rpow_atTop hε).bound hc)
  let M := max 3 N
  have hM : 3 ≤ M := le_max_left _ _
  have hM0 : 0 ≤ M := by linarith
  have hB : 0 ≤ K * (1 + M) * Real.log (2 + M) :=
    mul_nonneg (mul_nonneg hK (by linarith)) (Real.log_nonneg (by linarith))
  refine ⟨K * (1 + M) * Real.log (2 + M), hB, ?_⟩
  intro R hR
  by_cases hRM : R ≤ M
  · have hlog : Real.log (2 + R) ≤ Real.log (2 + M) :=
      Real.log_le_log (by linarith) (by linarith)
    have hsmall : K * (1 + R) * Real.log (2 + R) ≤
        K * (1 + M) * Real.log (2 + M) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hK) hlog
        (Real.log_nonneg (by linarith)) (mul_nonneg hK (by linarith))
    exact le_trans hsmall (le_add_of_nonneg_left (Real.rpow_nonneg hR _))
  · have hMR : M ≤ R := le_of_lt (lt_of_not_ge hRM)
    have h3 : 3 ≤ R := le_trans hM hMR
    have hRpos : 0 < R := by linarith
    have hbound := hN R (le_trans (le_max_right _ _) hMR)
    have hlogR : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
    have hpow : 0 ≤ R ^ ε := Real.rpow_nonneg hR ε
    have hbound' : Real.log R ≤ (1 / (4 * (K + 1))) * R ^ ε := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg hlogR, abs_of_nonneg hpow] using hbound
    have hlog : Real.log (2 + R) ≤ 2 * Real.log R := by
      calc
        Real.log (2 + R) ≤ Real.log (3 * R) :=
          Real.log_le_log (by linarith) (by linarith)
        _ = Real.log 3 + Real.log R := Real.log_mul (by norm_num) (ne_of_gt hRpos)
        _ ≤ 2 * Real.log R := by
          have := Real.log_le_log (by norm_num : (0 : ℝ) < 3) h3
          linarith
    have hprod : K * (1 + R) * Real.log (2 + R) ≤
        (4 * K * (1 / (4 * (K + 1)))) * (R * R ^ ε) := by
      calc
        K * (1 + R) * Real.log (2 + R) ≤ (K * (2 * R)) * (2 * Real.log R) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hK) hlog
            (Real.log_nonneg (by linarith)) (by positivity)
        _ = (4 * K * R) * Real.log R := by ring
        _ ≤ (4 * K * R) * ((1 / (4 * (K + 1))) * R ^ ε) :=
          mul_le_mul_of_nonneg_left hbound' (by positivity)
        _ = _ := by ring
    have hcoef : 4 * K * (1 / (4 * (K + 1))) ≤ 1 := by
      have hden : 0 < 4 * (K + 1) := by positivity
      rw [mul_one_div]
      apply (div_le_iff₀ hden).2
      nlinarith
    have hlarge : K * (1 + R) * Real.log (2 + R) ≤ R ^ (1 + ε) := by
      calc
        _ ≤ (4 * K * (1 / (4 * (K + 1)))) * (R * R ^ ε) := hprod
        _ ≤ 1 * (R * R ^ ε) := mul_le_mul_of_nonneg_right hcoef (by positivity)
        _ = R ^ (1 + ε) := by rw [Real.rpow_add hRpos, Real.rpow_one, one_mul]
    exact le_trans hlarge (le_add_of_nonneg_right hB)

theorem orderOneBound_of_rlogr (H : ℂ → ℂ) (C K : ℝ) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hH : ∀ s : ℂ, ‖H s‖ ≤
      C * Real.exp (K * (1 + ‖s‖) * Real.log (2 + ‖s‖))) :
    ∀ ε : ℝ, 0 < ε → ∃ Cε : ℝ, ∀ s : ℂ,
      ‖H s‖ ≤ Cε * Real.exp (‖s‖ ^ (1 + ε)) := by
  intro ε hε
  obtain ⟨B, _, hB⟩ := rlogr_le_rpow_add_const K hK ε hε
  refine ⟨C * Real.exp B, ?_⟩
  intro s
  calc
    ‖H s‖ ≤ C * Real.exp (K * (1 + ‖s‖) * Real.log (2 + ‖s‖)) := hH s
    _ ≤ C * Real.exp (‖s‖ ^ (1 + ε) + B) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hB ‖s‖ (norm_nonneg s))) hC
    _ = (C * Real.exp B) * Real.exp (‖s‖ ^ (1 + ε)) := by
      rw [Real.exp_add]
      ring

end DedekindZetaZeroFree.Hecke

end

-- Begin source: DedekindZetaZeroFree.Analysis.DyadicLength
section






/-
https://github.com/openai/math
Revision: adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: lean/OAI/NumberTheory/DirichletL/QuadraticSieve/DyadicColumns.lean.
-/

namespace DedekindZetaZeroFree.LargeSieve.Vendor

noncomputable def dyadicLength (X : ℝ) : ℕ := ⌈Real.log X / Real.log 2⌉₊

end DedekindZetaZeroFree.LargeSieve.Vendor

end

-- Begin source: DedekindZetaZeroFree.Analysis.OperatorTheory.SelfAdjointOperators.RecoveryFromBoundedInverse
section






noncomputable section

namespace DedekindZetaZeroFree
namespace ResolventOperator

def resolventSet {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →ₗ.[ℂ] H) : Set ℂ :=
  {z | ∃ R : H →L[ℂ] H,
    (∀ f : H, ∃ hf : R f ∈ A.domain, A ⟨R f, hf⟩ - z • R f = f) ∧
    (∀ u : A.domain, R (A u - z • (u : H)) = (u : H))}

def fromBoundedInverse {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (B : H →L[ℂ] H) (hB : Function.Injective B) : H →ₗ.[ℂ] H where
  domain := LinearMap.range B.toLinearMap
  toFun := (LinearEquiv.ofInjective B.toLinearMap hB).symm.toLinearMap -
    (LinearMap.range B.toLinearMap).subtype

theorem fromBoundedInverse_domain {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (B : H →L[ℂ] H) (hB : Function.Injective B) :
    (fromBoundedInverse B hB).domain = LinearMap.range B.toLinearMap := rfl

theorem fromBoundedInverse_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (B : H →L[ℂ] H) (hB : Function.Injective B) (f : H) :
    fromBoundedInverse B hB ⟨B f, ⟨f, rfl⟩⟩ = f - B f := by
  change (LinearEquiv.ofInjective B.toLinearMap hB).symm
    ((LinearEquiv.ofInjective B.toLinearMap hB) f) - B f = f - B f
  rw [LinearEquiv.symm_apply_apply]

end ResolventOperator

theorem kp_cont_resolvent_selfadjoint_operator
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B : H →L[ℂ] H) (hsa : IsSelfAdjoint B) (hinj : Function.Injective B)
    (hdense : DenseRange B) (hquad : ∀ f : H, ‖B f‖ ^ 2 ≤ (inner ℂ f (B f)).re) :
    let Δ := ResolventOperator.fromBoundedInverse B hinj
    IsSelfAdjoint Δ ∧ Δ.IsClosed ∧
      (∀ u : Δ.domain, 0 ≤ (inner ℂ (u : H) (Δ u)).re) ∧
      (∀ f : H, ∃ hf : B f ∈ Δ.domain, (B f : H) + Δ ⟨B f, hf⟩ = f) ∧
      (∀ u : Δ.domain, B ((u : H) + Δ u) = (u : H)) ∧
      (-1 : ℂ) ∈ ResolventOperator.resolventSet Δ := by
  let Δ := ResolventOperator.fromBoundedInverse B hinj
  change IsSelfAdjoint Δ ∧ _
  have hD : Dense (Δ.domain : Set H) := by
    change Dense (LinearMap.range B.toLinearMap : Set H)
    simpa only [LinearMap.coe_range, ContinuousLinearMap.coe_coe, DenseRange] using hdense
  have hsym (f g : H) : inner ℂ (B f) g = inner ℂ f (B g) := hsa.isSymmetric f g
  have hform : Δ.IsFormalAdjoint Δ := by
    rintro ⟨u, hu⟩ ⟨v, hv⟩
    rcases hu with ⟨f, rfl⟩
    rcases hv with ⟨g, rfl⟩
    dsimp only [Δ]
    erw [ResolventOperator.fromBoundedInverse_apply,
      ResolventOperator.fromBoundedInverse_apply, inner_sub_left, inner_sub_right]
    exact congrArg (fun t : ℂ => t - inner ℂ (B f) (B g)) (hsym f g).symm
  have hforward : Δ ≤ Δ.adjoint := hform.le_adjoint hD
  have hback : Δ.adjoint ≤ Δ := by
    have hrecover (z : Δ.adjoint.domain) : (z : H) = B ((z : H) + Δ.adjoint z) := by
      apply ext_inner_right ℂ
      intro f
      have hh := LinearPMap.adjoint_isFormalAdjoint hD z ⟨B f, ⟨f, rfl⟩⟩
      erw [ResolventOperator.fromBoundedInverse_apply, inner_sub_right] at hh
      calc
        inner ℂ (z : H) f = inner ℂ (z : H) (B f) + inner ℂ (Δ.adjoint z) (B f) := by
          rw [hh]
          abel
        _ = inner ℂ (B ((z : H) + Δ.adjoint z)) f := by
          rw [map_add, inner_add_left, hsym (z : H) f, hsym (Δ.adjoint z) f]
    refine ⟨?_, ?_⟩
    · intro z hz
      exact ⟨z + Δ.adjoint ⟨z, hz⟩, (hrecover ⟨z, hz⟩).symm⟩
    · intro z u hzu
      have hu : u = ⟨B ((z : H) + Δ.adjoint z), ⟨(z : H) + Δ.adjoint z, rfl⟩⟩ :=
        Subtype.ext (hzu.symm.trans (hrecover z))
      rw [hu, ResolventOperator.fromBoundedInverse_apply, ← hrecover z]
      abel
  have hself : IsSelfAdjoint Δ := by
    exact (LinearPMap.isSelfAdjoint_def).mpr (le_antisymm hback hforward)
  have hpositive : ∀ u : Δ.domain, 0 ≤ (inner ℂ (u : H) (Δ u)).re := by
    rintro ⟨u, hu⟩
    rcases hu with ⟨f, rfl⟩
    dsimp only [Δ]
    erw [ResolventOperator.fromBoundedInverse_apply, inner_sub_right, Complex.sub_re]
    change 0 ≤ (inner ℂ (B f) f).re - (inner ℂ (B f) (B f)).re
    rw [hsym f f, inner_self_eq_norm_sq_to_K]
    norm_cast
    exact sub_nonneg.mpr (hquad f)
  have hleft : ∀ f : H, ∃ hf : B f ∈ Δ.domain, (B f : H) + Δ ⟨B f, hf⟩ = f := by
    intro f
    refine ⟨⟨f, rfl⟩, ?_⟩
    erw [ResolventOperator.fromBoundedInverse_apply]
    abel
  have hright : ∀ u : Δ.domain, B ((u : H) + Δ u) = (u : H) := by
    rintro ⟨u, hu⟩
    rcases hu with ⟨f, rfl⟩
    erw [ResolventOperator.fromBoundedInverse_apply]
    change B (B f + (f - B f)) = B f
    congr 1
    abel
  refine ⟨hself, hself.isClosed, hpositive, hleft, hright, ?_⟩
  refine ⟨B, ?_, ?_⟩
  · intro f
    obtain ⟨hf, heq⟩ := hleft f
    refine ⟨hf, ?_⟩
    simpa only [neg_smul, one_smul, sub_neg_eq_add, add_comm] using heq
  · intro u
    simpa only [neg_smul, one_smul, sub_neg_eq_add, add_comm] using hright u

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.QuadraticForms.ClosedGradientForm
section






noncomputable section
namespace DedekindZetaZeroFree

def closedGradientGraph
    {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (D : H →ₗ.[ℂ] V) : Submodule ℂ (WithLp 2 (H × V)) :=
  D.closure.graph.comap (WithLp.linearEquiv 2 ℂ (H × V)).toLinearMap

abbrev ClosedGradientSpace
    {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (D : H →ₗ.[ℂ] V) := ↥(closedGradientGraph D)

def closedGradientEmbedding
    {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (D : H →ₗ.[ℂ] V) : ClosedGradientSpace D →L[ℂ] H :=
  (WithLp.fstL 2 ℂ H V).comp (closedGradientGraph D).subtypeL

def closedGradientCoordinate
    {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (D : H →ₗ.[ℂ] V) : ClosedGradientSpace D →L[ℂ] V :=
  (WithLp.sndL 2 ℂ H V).comp (closedGradientGraph D).subtypeL

def closedGradientForm
    {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (D : H →ₗ.[ℂ] V) (u v : D.closure.domain) : ℂ :=
  inner ℂ (D.closure u) (D.closure v)

def closedGradientEnergy
    {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (D : H →ₗ.[ℂ] V) (u : D.closure.domain) : ℝ := ‖D.closure u‖ ^ 2

def closedGradientEnergyNorm
    {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (D : H →ₗ.[ℂ] V) (u : D.closure.domain) : ℝ :=
  Real.sqrt (‖(u : H)‖ ^ 2 + closedGradientEnergy D u)

theorem closedGradientGraph_isClosed
    {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (D : H →ₗ.[ℂ] V) (hclosable : D.IsClosable) :
    IsClosed (closedGradientGraph D : Set (WithLp 2 (H × V))) := by
  exact hclosable.closure_isClosed.preimage (WithLp.prod_continuous_ofLp 2 H V)

theorem closedGradientSpace_complete
    {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (D : H →ₗ.[ℂ] V) (hclosable : D.IsClosable) :
    CompleteSpace (ClosedGradientSpace D) := by
  exact (closedGradientGraph_isClosed D hclosable).completeSpace_coe

theorem closedGradientEmbedding_properties
    {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (D : H →ₗ.[ℂ] V) (hdense : Dense (D.domain : Set H))
    (hclosable : D.IsClosable) :
    ‖closedGradientEmbedding D‖ ≤ 1 ∧
      Function.Injective (closedGradientEmbedding D) ∧
      DenseRange (closedGradientEmbedding D) ∧
      Set.range (closedGradientEmbedding D) = (D.closure.domain : Set H) := by
  have hrange : Set.range (closedGradientEmbedding D) = (D.closure.domain : Set H) := by
    ext x
    constructor
    · rintro ⟨w, rfl⟩
      exact D.closure.mem_domain_of_mem_graph w.property
    · intro hx
      refine ⟨⟨WithLp.toLp 2 (x, D.closure ⟨x, hx⟩), D.closure.mem_graph ⟨x, hx⟩⟩, rfl⟩
  refine ⟨ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun w => ?_), ?_, ?_, hrange⟩
  · change ‖(w.val).fst‖ ≤ 1 * ‖w.val‖
    simpa using WithLp.norm_fst_le H (w : WithLp 2 (H × V))
  · intro w z hwz
    apply Subtype.ext
    apply (WithLp.linearEquiv 2 ℂ (H × V)).injective
    apply Prod.ext hwz
    exact D.closure.mem_graph_snd_inj' w.property z.property hwz
  · change Dense (Set.range (closedGradientEmbedding D))
    rw [hrange]
    exact hdense.mono D.le_closure.1

theorem closedGradientSpace_inner
    {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (D : H →ₗ.[ℂ] V) (w z : ClosedGradientSpace D) :
    inner ℂ w z =
      inner ℂ (closedGradientEmbedding D w) (closedGradientEmbedding D z) +
      inner ℂ (closedGradientCoordinate D w) (closedGradientCoordinate D z) := by
  exact WithLp.prod_inner_apply (w : WithLp 2 (H × V)) (z : WithLp 2 (H × V))

theorem closedGradientEnergyNorm_eq_graphNorm
    {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (D : H →ₗ.[ℂ] V) (u : D.closure.domain) :
    closedGradientEnergyNorm D u = ‖WithLp.toLp 2 ((u : H), D.closure u)‖ := by
  exact (WithLp.prod_norm_eq_of_L2 (WithLp.toLp 2 ((u : H), D.closure u))).symm

theorem closedGradientForm_nonnegative_dense
    {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (D : H →ₗ.[ℂ] V) (hdense : Dense (D.domain : Set H))
    (hclosable : D.IsClosable) :
    Dense (D.closure.domain : Set H) ∧
      ∀ u : D.closure.domain,
        0 ≤ closedGradientEnergy D u ∧
        closedGradientForm D u u = (closedGradientEnergy D u : ℂ) := by
  refine ⟨hdense.mono D.le_closure.1, fun u => ⟨sq_nonneg _, ?_⟩⟩
  simpa [closedGradientForm, closedGradientEnergy] using
    (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (D.closure u))

theorem closedGradientForm_closed
    {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (D : H →ₗ.[ℂ] V) (hclosable : D.IsClosable)
    (u : ℕ → D.closure.domain)
    (hcauchy : CauchySeq (fun n => WithLp.toLp 2 ((u n : H), D.closure (u n)))) :
    ∃ v : D.closure.domain,
      Filter.Tendsto (fun n => closedGradientEnergyNorm D (u n - v))
        Filter.atTop (nhds 0) := by
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hwmem : w ∈ closedGradientGraph D := by
    apply (closedGradientGraph_isClosed D hclosable).mem_of_tendsto hw
    exact Filter.Eventually.of_forall fun n => D.closure.mem_graph (u n)
  obtain ⟨v, hvH, hvV⟩ := D.closure.mem_graph_iff.mp hwmem
  have heq : WithLp.toLp 2 ((v : H), D.closure v) = w := by
    apply (WithLp.linearEquiv 2 ℂ (H × V)).injective
    exact Prod.ext hvH hvV
  refine ⟨v, ?_⟩
  have hn := (hw.sub_const w).norm
  simpa only [sub_self, norm_zero, ← heq, closedGradientEnergyNorm_eq_graphNorm,
    Submodule.coe_sub, LinearPMap.map_sub, ← WithLp.toLp_sub, Prod.mk_sub_mk] using hn

theorem closedGradientForm_core
    {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (D : H →ₗ.[ℂ] V) (hclosable : D.IsClosable) (u : D.closure.domain) :
    ∃ s : ℕ → D.domain,
      Filter.Tendsto (fun n => (s n : H)) Filter.atTop (nhds (u : H)) ∧
      Filter.Tendsto (fun n => D (s n)) Filter.atTop (nhds (D.closure u)) ∧
      Filter.Tendsto (fun n => ‖D (s n)‖ ^ 2) Filter.atTop
        (nhds (closedGradientEnergy D u)) := by
  have hu : ((u : H), D.closure u) ∈ closure (D.graph : Set (H × V)) := by
    change ((u : H), D.closure u) ∈ D.graph.topologicalClosure
    rw [hclosable.graph_closure_eq_closure_graph]
    exact D.closure.mem_graph u
  obtain ⟨a, ha, hlim⟩ := mem_closure_iff_seq_limit.mp hu
  choose s hs using fun n => (D.mem_graph_iff.mp (ha n))
  have hH : Filter.Tendsto (fun n => (s n : H)) Filter.atTop (nhds (u : H)) := by
    simpa only [Function.comp_def, funext (fun n => (hs n).1)] using ((continuous_fst.tendsto _).comp hlim)
  have hV : Filter.Tendsto (fun n => D (s n)) Filter.atTop (nhds (D.closure u)) := by
    simpa only [Function.comp_def, funext (fun n => (hs n).2)] using ((continuous_snd.tendsto _).comp hlim)
  exact ⟨s, hH, hV, hV.norm.pow 2⟩

theorem closedGradientForm_extends
    {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (D : H →ₗ.[ℂ] V) (s t : D.domain) :
    closedGradientForm D ⟨(s : H), D.le_closure.1 s.property⟩
      ⟨(t : H), D.le_closure.1 t.property⟩ = inner ℂ (D s) (D t) := by
  unfold closedGradientForm
  congr 1
  · exact (D.le_closure.2 (rfl : (s : H) = (⟨(s : H), D.le_closure.1 s.property⟩ : D.closure.domain))).symm
  · exact (D.le_closure.2 (rfl : (t : H) = (⟨(t : H), D.le_closure.1 t.property⟩ : D.closure.domain))).symm

theorem closedGradientForm_closure_characterization
    {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (D : H →ₗ.[ℂ] V) (hclosable : D.IsClosable) (s : ℕ → D.domain) (u : H)
    (hlimit : Filter.Tendsto (fun n => (s n : H)) Filter.atTop (nhds u))
    (hcauchy : CauchySeq (fun n => D (s n))) :
    ∃ hu : u ∈ D.closure.domain,
      Filter.Tendsto (fun n => D (s n)) Filter.atTop (nhds (D.closure ⟨u, hu⟩)) ∧
      Filter.Tendsto (fun n => ‖D (s n)‖ ^ 2) Filter.atTop
        (nhds (closedGradientEnergy D ⟨u, hu⟩)) := by
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hgraph : (u, v) ∈ D.closure.graph := by
    apply hclosable.closure_isClosed.mem_of_tendsto (hlimit.prodMk_nhds hv)
    exact Filter.Eventually.of_forall fun n =>
      LinearPMap.le_graph_of_le D.le_closure (D.mem_graph (s n))
  obtain ⟨u', hu', hv'⟩ := D.closure.mem_graph_iff.mp hgraph
  have hu : u ∈ D.closure.domain := by simpa only [hu'] using u'.property
  have heq : D.closure ⟨u, hu⟩ = v := by
    have he : (⟨u, hu⟩ : D.closure.domain) = u' := Subtype.ext hu'.symm
    simpa only [he] using hv'
  refine ⟨hu, ?_, ?_⟩
  · simpa only [heq] using hv
  · simpa only [closedGradientEnergy, heq] using hv.norm.pow 2

theorem gradientQuadraticForm_closable
    {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (D : H →ₗ.[ℂ] V) (hclosable : D.IsClosable) (s : ℕ → D.domain)
    (hzero : Filter.Tendsto (fun n => (s n : H)) Filter.atTop (nhds 0))
    (hcauchy : CauchySeq (fun n => D (s n))) :
    Filter.Tendsto (fun n => D (s n)) Filter.atTop (nhds 0) := by
  obtain ⟨hu, hgrad, _⟩ := closedGradientForm_closure_characterization D hclosable s 0 hzero hcauchy
  have hz : (⟨0, hu⟩ : D.closure.domain) = 0 := Subtype.ext rfl
  simpa only [hz, LinearPMap.map_zero] using hgrad

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.QuadraticForms.EnergyRieszResolvent
section






noncomputable section
namespace DedekindZetaZeroFree

def energyRieszResolvent
    {W H : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (j : W →L[ℂ] H) : H →L[ℂ] H :=
  j.comp j.adjoint

theorem energyRieszResolvent_properties
    {W H : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (j : W →L[ℂ] H) (hinj : Function.Injective j) (hdense : DenseRange j)
    (hcontract : ‖j‖ ≤ 1) :
    IsSelfAdjoint (energyRieszResolvent j) ∧
      (energyRieszResolvent j).IsPositive ∧
      Function.Injective (energyRieszResolvent j) ∧
      DenseRange (energyRieszResolvent j) ∧ ‖energyRieszResolvent j‖ ≤ 1 := by

  have hBsa : IsSelfAdjoint (energyRieszResolvent j) := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff']
    simp [energyRieszResolvent]

  have hBpos : (energyRieszResolvent j).IsPositive := by
    simpa [energyRieszResolvent] using ContinuousLinearMap.isPositive_self_comp_adjoint j

  have hker_adj : j.adjoint.ker = ⊥ := by
    have hd : Dense (j.range : Set H) := hdense
    have hcl : j.range.topologicalClosure = ⊤ :=
      Submodule.dense_iff_topologicalClosure_eq_top.mp hd
    have horth : j.rangeᗮ = ⊥ := Submodule.topologicalClosure_eq_top_iff.mp hcl
    rw [← ContinuousLinearMap.orthogonal_range j]
    exact horth
  have hBker : (energyRieszResolvent j).ker = ⊥ := by
    rw [energyRieszResolvent, ContinuousLinearMap.ker_self_comp_adjoint, hker_adj]
  have hBinj : Function.Injective (energyRieszResolvent j) :=
    (LinearMap.ker_eq_bot (f := (energyRieszResolvent j : H →ₗ[ℂ] H))).mp hBker

  have hBdense : DenseRange (energyRieszResolvent j) := by
    have horth : (energyRieszResolvent j).rangeᗮ = ⊥ := by
      rw [ContinuousLinearMap.orthogonal_range, ContinuousLinearMap.isSelfAdjoint_iff'.mp hBsa]
      exact hBker
    have hcl : (energyRieszResolvent j).range.topologicalClosure = ⊤ :=
      Submodule.topologicalClosure_eq_top_iff.mpr horth
    have hd : Dense (((energyRieszResolvent j).range : Submodule ℂ H) : Set H) :=
      Submodule.dense_iff_topologicalClosure_eq_top.mpr hcl
    exact hd

  have hnorm : ‖energyRieszResolvent j‖ ≤ 1 := by
    rw [energyRieszResolvent]
    calc ‖j ∘L j.adjoint‖ ≤ ‖j‖ * ‖j.adjoint‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ = ‖j‖ * ‖j‖ := by rw [LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint j]
      _ ≤ 1 := by nlinarith [norm_nonneg j, hcontract]
  exact ⟨hBsa, hBpos, hBinj, hBdense, hnorm⟩

theorem energyRieszResolvent_variational
    {W H : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (j : W →L[ℂ] H) (f : H) :
    (∀ z : W, inner ℂ (j.adjoint f) z = inner ℂ f (j z)) ∧
      (∀ w : W, (∀ z : W, inner ℂ w z = inner ℂ f (j z)) → w = j.adjoint f) ∧
      energyRieszResolvent j f = j (j.adjoint f) := by
  refine ⟨fun z => j.adjoint_inner_left z f, fun w hw => ?_, rfl⟩

  refine ext_inner_right ℂ fun z => ?_
  rw [hw z, ← j.adjoint_inner_left z f]

theorem energyRieszResolvent_estimates
    {W H : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (j : W →L[ℂ] H) (hcontract : ‖j‖ ≤ 1) (f : H) :
    ‖energyRieszResolvent j f‖ ^ 2 ≤ (inner ℂ f (energyRieszResolvent j f)).re ∧
      (inner ℂ f (energyRieszResolvent j f)).re = ‖j.adjoint f‖ ^ 2 ∧
      ‖j.adjoint f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  have hBf : energyRieszResolvent j f = j (j.adjoint f) := rfl

  have h1 : (inner ℂ f (energyRieszResolvent j f)).re = ‖j.adjoint f‖ ^ 2 := by
    rw [hBf, ← j.adjoint_inner_left (j.adjoint f) f]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) (j.adjoint f)
  have h2 : ‖energyRieszResolvent j f‖ ≤ ‖j.adjoint f‖ := by
    rw [hBf]
    calc ‖j (j.adjoint f)‖ ≤ ‖j‖ * ‖j.adjoint f‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖j.adjoint f‖ := by gcongr
      _ = ‖j.adjoint f‖ := one_mul _
  have h3 : ‖j.adjoint f‖ ≤ ‖f‖ := by
    calc ‖j.adjoint f‖ ≤ ‖j.adjoint‖ * ‖f‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖j‖ * ‖f‖ := by rw [LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint j]
      _ ≤ 1 * ‖f‖ := by gcongr
      _ = ‖f‖ := one_mul _
  exact ⟨by rw [h1]; exact pow_le_pow_left₀ (norm_nonneg _) h2 2, h1,
    pow_le_pow_left₀ (norm_nonneg _) h3 2⟩

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.QuadraticForms.FriedrichsVariationalDomain
section








noncomputable section
namespace DedekindZetaZeroFree

def closedGradientResolvent
    {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (D : H →ₗ.[ℂ] V) (hclosable : D.IsClosable) : H →L[ℂ] H :=
  letI : CompleteSpace (ClosedGradientSpace D) := closedGradientSpace_complete D hclosable
  energyRieszResolvent (closedGradientEmbedding D)

def closedGradientFriedrichsOperator
    {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (D : H →ₗ.[ℂ] V) (hdense : Dense (D.domain : Set H))
    (hclosable : D.IsClosable) : H →ₗ.[ℂ] H :=
  letI : CompleteSpace (ClosedGradientSpace D) := closedGradientSpace_complete D hclosable
  let hj := closedGradientEmbedding_properties D hdense hclosable
  ResolventOperator.fromBoundedInverse (closedGradientResolvent D hclosable)
    (energyRieszResolvent_properties (closedGradientEmbedding D)
      hj.2.1 hj.2.2.1 hj.1).2.2.1

def ClosedGradientVariationalAssociation
    {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (D : H →ₗ.[ℂ] V) (T : H →ₗ.[ℂ] H) : Prop :=
  ∀ (u h : H),
    (∃ hu : u ∈ T.domain, T ⟨u, hu⟩ = h) ↔
      ∃ hu : u ∈ D.closure.domain,
        ∀ v : D.closure.domain, closedGradientForm D ⟨u, hu⟩ v = inner ℂ h (v : H)

 def graphElem
    {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (D : H →ₗ.[ℂ] V) (u : D.closure.domain) : ClosedGradientSpace D :=
  ⟨WithLp.toLp 2 ((u : H), D.closure u), by
    rw [closedGradientGraph, Submodule.mem_comap]
    simpa using LinearPMap.mem_graph D.closure u⟩

private lemma fromBoundedInverse_eq_of_eq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (B : H →L[ℂ] H) (hB : Function.Injective B) {u : H}
    (hu : u ∈ (ResolventOperator.fromBoundedInverse B hB).domain) {f : H} (hf : B f = u) :
    (ResolventOperator.fromBoundedInverse B hB) ⟨u, hu⟩ = f - u := by
  have heq : (⟨u, hu⟩ : (ResolventOperator.fromBoundedInverse B hB).domain) =
      ⟨B f, ⟨f, rfl⟩⟩ := Subtype.ext hf.symm
  rw [heq, ResolventOperator.fromBoundedInverse_apply, hf]

private lemma graphElem_embedding
    {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (D : H →ₗ.[ℂ] V) (u : D.closure.domain) :
    closedGradientEmbedding D (graphElem D u) = (u : H) := by
  simp only [closedGradientEmbedding, graphElem, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply, WithLp.fstL_apply, WithLp.toLp_fst]

private lemma graphElem_coordinate
    {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (D : H →ₗ.[ℂ] V) (u : D.closure.domain) :
    closedGradientCoordinate D (graphElem D u) = D.closure u := by
  simp only [closedGradientCoordinate, graphElem, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply, WithLp.sndL_apply, WithLp.toLp_snd]

private lemma graphElem_inner
    {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (D : H →ₗ.[ℂ] V) (u : D.closure.domain) (z : ClosedGradientSpace D) :
    inner ℂ (graphElem D u) z =
      inner ℂ (u : H) (closedGradientEmbedding D z) +
        inner ℂ (D.closure u) (closedGradientCoordinate D z) := by
  rw [closedGradientSpace_inner, graphElem_embedding, graphElem_coordinate]

private lemma exists_domain_of_graph
    {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (D : H →ₗ.[ℂ] V) (z : ClosedGradientSpace D) :
    ∃ u : D.closure.domain, (u : H) = closedGradientEmbedding D z ∧
      D.closure u = closedGradientCoordinate D z := by
  have hmem : ((WithLp.linearEquiv 2 ℂ (H × V)) z.1) ∈ D.closure.graph := z.2
  have hval : ((WithLp.linearEquiv 2 ℂ (H × V)) z.1) =
      (closedGradientEmbedding D z, closedGradientCoordinate D z) := by
    simp only [closedGradientEmbedding, closedGradientCoordinate, ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply, WithLp.coe_linearEquiv, WithLp.fstL_apply, WithLp.sndL_apply]
    rfl
  rw [hval, LinearPMap.mem_graph_iff] at hmem
  exact hmem

private lemma closure_eq_coordinate
    {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (D : H →ₗ.[ℂ] V) {z : ClosedGradientSpace D} {v : D.closure.domain}
    (hz : (v : H) = closedGradientEmbedding D z) :
    D.closure v = closedGradientCoordinate D z := by
  obtain ⟨u, hu1, hu2⟩ := exists_domain_of_graph D z
  have huv : u = v := Subtype.ext (hu1.trans hz.symm)
  rw [← huv, hu2]

theorem closedGradientFriedrichsOperator_domain_subset
    {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (D : H →ₗ.[ℂ] V) (hdense : Dense (D.domain : Set H))
    (hclosable : D.IsClosable) :
    (closedGradientFriedrichsOperator D hdense hclosable).domain ≤ D.closure.domain := by
  letI : CompleteSpace (ClosedGradientSpace D) := closedGradientSpace_complete D hclosable
  have hj := closedGradientEmbedding_properties D hdense hclosable
  have hBd : (closedGradientFriedrichsOperator D hdense hclosable).domain
      = LinearMap.range (closedGradientResolvent D hclosable).toLinearMap := by
    unfold closedGradientFriedrichsOperator
    exact ResolventOperator.fromBoundedInverse_domain _ _
  intro u hu
  rw [hBd, LinearMap.mem_range] at hu
  change u ∈ (D.closure.domain : Set H)
  rw [← hj.2.2.2, Set.mem_range]
  obtain ⟨f, hf⟩ := hu
  exact ⟨(closedGradientEmbedding D).adjoint f, by
    rw [← hf]
    simp only [closedGradientResolvent, energyRieszResolvent]
    rfl⟩

theorem closedGradientFriedrichsOperator_variational
    {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (D : H →ₗ.[ℂ] V) (hdense : Dense (D.domain : Set H))
    (hclosable : D.IsClosable) (u : D.closure.domain) (h : H) :
    (∃ hu : (u : H) ∈ (closedGradientFriedrichsOperator D hdense hclosable).domain,
      closedGradientFriedrichsOperator D hdense hclosable ⟨(u : H), hu⟩ = h) ↔
    ∀ v : D.closure.domain, inner ℂ (D.closure u) (D.closure v) = inner ℂ h (v : H) := by
  letI : CompleteSpace (ClosedGradientSpace D) := closedGradientSpace_complete D hclosable
  let B := closedGradientResolvent D hclosable
  let hB : Function.Injective B :=
    (energyRieszResolvent_properties (closedGradientEmbedding D)
      (closedGradientEmbedding_properties D hdense hclosable).2.1
      (closedGradientEmbedding_properties D hdense hclosable).2.2.1
      (closedGradientEmbedding_properties D hdense hclosable).1).2.2.1
  have hΔ : closedGradientFriedrichsOperator D hdense hclosable
      = ResolventOperator.fromBoundedInverse B hB := rfl
  have hj := closedGradientEmbedding_properties D hdense hclosable
  have hL : (∃ hu : (u : H) ∈ (closedGradientFriedrichsOperator D hdense hclosable).domain,
      closedGradientFriedrichsOperator D hdense hclosable ⟨(u : H), hu⟩ = h) ↔ B ((u : H) + h) = u := by
    constructor
    · rintro ⟨hu, hval⟩
      have huB : (u : H) ∈ (ResolventOperator.fromBoundedInverse B hB).domain := hu
      rw [ResolventOperator.fromBoundedInverse_domain, LinearMap.mem_range] at huB
      obtain ⟨f, hf⟩ := huB
      have hfeq : (ResolventOperator.fromBoundedInverse B hB) ⟨(u : H), hu⟩ = f - u :=
        fromBoundedInverse_eq_of_eq B hB hu hf
      have hval' : (ResolventOperator.fromBoundedInverse B hB) ⟨(u : H), hu⟩ = h := hval
      have hfu : f = (u : H) + h := by
        have h1 : f - u = h := by rw [← hfeq]; exact hval'
        have h2 : f = h + u := sub_eq_iff_eq_add.mp h1
        rw [h2, add_comm]
      have h1 : B ((u : H) + h) = ↑u := by
        rw [hfu] at hf
        exact hf
      exact h1
    · intro hBuh
      have huB : (u : H) ∈ (ResolventOperator.fromBoundedInverse B hB).domain := by
        rw [ResolventOperator.fromBoundedInverse_domain, LinearMap.mem_range]
        exact ⟨(u : H) + h, hBuh⟩
      refine ⟨huB, ?_⟩
      have hfeq : (ResolventOperator.fromBoundedInverse B hB) ⟨(u : H), huB⟩ = ((u : H) + h) - u :=
        fromBoundedInverse_eq_of_eq B hB huB hBuh
      change (ResolventOperator.fromBoundedInverse B hB) ⟨(u : H), huB⟩ = h
      rw [hfeq]
      abel
  have hR : (∀ v : D.closure.domain, inner ℂ (D.closure u) (D.closure v) = inner ℂ h (v : H)) ↔
      B ((u : H) + h) = u := by
    constructor
    · intro hRHS
      let wu := graphElem D u
      have hinner : ∀ z : ClosedGradientSpace D,
          inner ℂ wu z = inner ℂ ((u : H) + h) (closedGradientEmbedding D z) := by
        intro z
        rw [graphElem_inner D u z, inner_add_left]
        congr 1
        obtain ⟨v, hv1, hv2⟩ := exists_domain_of_graph D z
        rw [← hv2, ← hv1]
        exact hRHS v
      have huniq := (energyRieszResolvent_variational (closedGradientEmbedding D) ((u : H) + h)).2.1 wu hinner
      have h2 : closedGradientEmbedding D ((closedGradientEmbedding D).adjoint ((u : H) + h)) =
          closedGradientEmbedding D wu := by rw [huniq]
      have h3 : closedGradientEmbedding D ((closedGradientEmbedding D).adjoint ((u : H) + h)) =
          B ((u : H) + h) := rfl
      rw [h3] at h2
      rw [h2, graphElem_embedding D u]
    · intro hBuh v
      let wu := graphElem D u
      have hjstar : (closedGradientEmbedding D).adjoint ((u : H) + h) = wu := by
        apply hj.2.1
        have h3 : closedGradientEmbedding D ((closedGradientEmbedding D).adjoint ((u : H) + h)) =
            B ((u : H) + h) := rfl
        rw [h3, hBuh, graphElem_embedding D u]
      obtain ⟨z, hz⟩ : ∃ z, closedGradientEmbedding D z = (v : H) := by
        have : (v : H) ∈ Set.range (closedGradientEmbedding D) := by
          rw [hj.2.2.2]; exact v.property
        simpa using this
      have hkz : D.closure v = closedGradientCoordinate D z := closure_eq_coordinate D hz.symm
      have hRiesz := (energyRieszResolvent_variational (closedGradientEmbedding D) ((u : H) + h)).1 z
      rw [hjstar] at hRiesz
      rw [graphElem_inner D u z, inner_add_left] at hRiesz
      have hcancel : inner ℂ (D.closure u) (closedGradientCoordinate D z) = inner ℂ h (closedGradientEmbedding D z) :=
        (add_left_cancel_iff).mp hRiesz
      rw [hkz, ← hz]
      exact hcancel
  rw [hL, hR]

theorem closedGradientFriedrichsOperator_energy
    {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (D : H →ₗ.[ℂ] V) (hdense : Dense (D.domain : Set H))
    (hclosable : D.IsClosable)
    (u : (closedGradientFriedrichsOperator D hdense hclosable).domain) :
    let uForm : D.closure.domain :=
      ⟨(u : H), closedGradientFriedrichsOperator_domain_subset D hdense hclosable u.property⟩
    inner ℂ (u : H) (closedGradientFriedrichsOperator D hdense hclosable u) =
        closedGradientForm D uForm uForm ∧
      closedGradientForm D uForm uForm = (closedGradientEnergy D uForm : ℂ) ∧
      0 ≤ closedGradientEnergy D uForm := by
  letI : CompleteSpace (ClosedGradientSpace D) := closedGradientSpace_complete D hclosable
  let uForm : D.closure.domain :=
    ⟨(u : H), closedGradientFriedrichsOperator_domain_subset D hdense hclosable u.property⟩
  have hL : ∃ hu : (uForm : H) ∈ (closedGradientFriedrichsOperator D hdense hclosable).domain,
      closedGradientFriedrichsOperator D hdense hclosable ⟨(uForm : H), hu⟩ =
        closedGradientFriedrichsOperator D hdense hclosable u :=
    ⟨u.property, congrArg (closedGradientFriedrichsOperator D hdense hclosable)
      (Subtype.ext rfl)⟩
  have hvar := (closedGradientFriedrichsOperator_variational D hdense hclosable uForm
    (closedGradientFriedrichsOperator D hdense hclosable u)).mp hL
  have hform := (closedGradientForm_nonnegative_dense D hdense hclosable).2 uForm
  have h1 : closedGradientForm D uForm uForm =
      inner ℂ (closedGradientFriedrichsOperator D hdense hclosable u) (u : H) := by
    rw [show closedGradientForm D uForm uForm =
        inner ℂ (D.closure uForm) (D.closure uForm) from rfl]
    exact hvar uForm
  refine ⟨?_, hform.2, hform.1⟩
  rw [← inner_conj_symm, ← h1, hform.2, Complex.conj_ofReal]

theorem kp_cont_friedrichs_variational_domain
    {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (D : H →ₗ.[ℂ] V) (hdense : Dense (D.domain : Set H))
    (hclosable : D.IsClosable) :
    let Δ := closedGradientFriedrichsOperator D hdense hclosable
    IsSelfAdjoint Δ ∧
      (∀ u : Δ.domain, 0 ≤ (inner ℂ (u : H) (Δ u)).re) ∧
      ClosedGradientVariationalAssociation D Δ ∧
      (∀ T : H →ₗ.[ℂ] H, ClosedGradientVariationalAssociation D T → T = Δ) := by
  letI : CompleteSpace (ClosedGradientSpace D) := closedGradientSpace_complete D hclosable
  let j := closedGradientEmbedding D
  let hj := closedGradientEmbedding_properties D hdense hclosable
  have hB := energyRieszResolvent_properties j hj.2.1 hj.2.2.1 hj.1
  have hΔ := kp_cont_resolvent_selfadjoint_operator (closedGradientResolvent D hclosable)
    hB.1 hB.2.2.1 hB.2.2.2.1
    (fun f => (energyRieszResolvent_estimates j hj.1 f).1)
  let Δ := closedGradientFriedrichsOperator D hdense hclosable
  have hassoc : ClosedGradientVariationalAssociation D Δ := by
    intro u h
    constructor
    · rintro ⟨hu, heq⟩
      let uForm : D.closure.domain :=
        ⟨u, closedGradientFriedrichsOperator_domain_subset D hdense hclosable hu⟩
      exact ⟨uForm.property,
        (closedGradientFriedrichsOperator_variational D hdense hclosable uForm h).mp
          ⟨hu, heq⟩⟩
    · rintro ⟨hu, hv⟩
      exact (closedGradientFriedrichsOperator_variational D hdense hclosable ⟨u, hu⟩ h).mpr hv
  refine ⟨hΔ.1, hΔ.2.2.1, hassoc, ?_⟩
  intro T hT
  have hequiv (u h : H) :
      (∃ hu : u ∈ T.domain, T ⟨u, hu⟩ = h) ↔
        ∃ hu : u ∈ Δ.domain, Δ ⟨u, hu⟩ = h :=
    (hT u h).trans (hassoc u h).symm
  apply LinearPMap.ext
  · apply le_antisymm
    · intro u hu
      exact ((hequiv u (T ⟨u, hu⟩)).mp ⟨hu, rfl⟩).choose
    · intro u hu
      exact ((hequiv u (Δ ⟨u, hu⟩)).mpr ⟨hu, rfl⟩).choose
  · intro u huT huΔ
    obtain ⟨hu, heq⟩ := (hequiv u (T ⟨u, huT⟩)).mp ⟨huT, rfl⟩
    exact heq.symm

theorem closedGradientFriedrichsOperator_riesz_estimate
    {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (D : H →ₗ.[ℂ] V) (hdense : Dense (D.domain : Set H))
    (hclosable : D.IsClosable) (f : H) :
    letI : CompleteSpace (ClosedGradientSpace D) := closedGradientSpace_complete D hclosable
    ‖(closedGradientEmbedding D).adjoint f‖ ≤ ‖f‖ := by
  letI : CompleteSpace (ClosedGradientSpace D) := closedGradientSpace_complete D hclosable
  have hj := closedGradientEmbedding_properties D hdense hclosable
  have hnorm : ‖(closedGradientEmbedding D).adjoint‖ = ‖closedGradientEmbedding D‖ :=
    LinearIsometryEquiv.norm_map (ContinuousLinearMap.adjoint (𝕜 := ℂ)
      (E := ClosedGradientSpace D) (F := H)) (closedGradientEmbedding D)
  calc ‖(closedGradientEmbedding D).adjoint f‖
      ≤ ‖(closedGradientEmbedding D).adjoint‖ * ‖f‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖closedGradientEmbedding D‖ * ‖f‖ := by rw [hnorm]
    _ ≤ 1 * ‖f‖ := by gcongr; exact hj.1
    _ = ‖f‖ := one_mul _

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.UnboundedOperators.FormalAdjointClosability
section






namespace DedekindZetaZeroFree

theorem formalAdjoint_gradient_closable
    {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (D : H →ₗ.[ℂ] V) (δ : V →ₗ.[ℂ] H)
    (hδ : Dense (δ.domain : Set V)) (hformal : D.IsFormalAdjoint δ) :
    D ≤ δ.adjoint ∧ D.IsClosable ∧ D.closure.IsClosed := by
  have hle : D ≤ δ.adjoint := hformal.symm.le_adjoint hδ
  have hcl : D.IsClosable := (LinearPMap.adjoint_isClosed hδ).isClosable.leIsClosable hle
  exact ⟨hle, hcl, hcl.closure_isClosed⟩

end DedekindZetaZeroFree

end
