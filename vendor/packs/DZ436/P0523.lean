-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0512
public import DZ436.P0484
public import DZ436.P0515
public import DZ436.P0505
public import DZ436.P0386
public import DZ436.P0287
public import DZ436.P0460
public import DZ436.P0395
public import DZ436.P0244
public import DZ436.P0489
public import DZ436.P0506
public import DZ436.P0519
public import DZ436.P0534
public import DZ436.P0356
public import DZ436.P0394
public import DZ436.P0302
public import DZ436.P0299
public import DZ436.P0362
public import DZ436.P0481
public import DZ436.P0370
public import DZ436.P0385
public import DZ436.P0468
public import DZ436.P0470
public import DZ436.P0416
public import DZ436.P0442
public import DZ436.P0457
public import DZ436.P0219
public import DZ436.P0430
public import DZ436.P0444
public import DZ436.P0501
public import DZ436.P0422

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.ArchimedeanCompactAverageIntegrability
section








noncomputable section
namespace DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel
open MeasureTheory Set Topology
open scoped NumberField Classical Topology Matrix.Norms.Elementwise

theorem pgl_t2 : T2Space PGLComplex.Group := by
  have hc : IsClosed (Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) ℂ) :
      Set (Matrix.GeneralLinearGroup (Fin 2) ℂ)) := by
    have he : (Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) ℂ) :
        Set (Matrix.GeneralLinearGroup (Fin 2) ℂ)) =
        ⋂ g : Matrix.GeneralLinearGroup (Fin 2) ℂ, {x | x * g = g * x} := by
      ext x
      simp [Subgroup.mem_center_iff]
      exact ⟨fun h g => (h g).symm, fun h g => (h g).symm⟩
    rw [he]
    exact isClosed_iInter fun g => isClosed_eq (continuous_mul_const g) (continuous_const_mul g)
  letI : IsClosed (Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) ℂ) :
      Set (Matrix.GeneralLinearGroup (Fin 2) ℂ)) := hc
  change T2Space (Matrix.GeneralLinearGroup (Fin 2) ℂ ⧸ Subgroup.center _)
  infer_instance

theorem pgl_locallyCompact : LocallyCompactSpace PGLComplex.Group := by
  letI : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) ℂ) := by
    change LocallyCompactSpace (Fin 2 → Fin 2 → ℂ)
    infer_instance
  change LocallyCompactSpace (Matrix.GeneralLinearGroup (Fin 2) ℂ ⧸ Subgroup.center _)
  infer_instance

theorem pgl_secondCountable : SecondCountableTopology PGLComplex.Group := by
  letI : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℂ) := by
    change SecondCountableTopology (Fin 2 → Fin 2 → ℂ)
    infer_instance
  letI : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℂ)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.secondCountableTopology
  letI : SecondCountableTopology (Matrix.GeneralLinearGroup (Fin 2) ℂ) :=
    Units.isEmbedding_embedProduct.secondCountableTopology
  change SecondCountableTopology (Matrix.GeneralLinearGroup (Fin 2) ℂ ⧸ Subgroup.center _)
  infer_instance

end DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.Complex.SU2ActionAndReconstruction
section






section

namespace DedekindZetaZeroFree.RepresentationTheory.KPComplexStandardIntertwinerGermProve
open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts
open DedekindZetaZeroFree.KPComplexIntertwinerParameterMajorant MeasureTheory Set
open scoped ContDiff Matrix.Norms.Elementwise

lemma rowRatio_mul_su2 (g : ComplexGL2) (k : ComplexSU2) :
    rowRatio (g * complexSU2Embedding k) = rowRatio g := by
  have hk : (k : Matrix (Fin 2) (Fin 2) ℂ) *
      star (k : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (Matrix.specialUnitaryGroup_le_unitaryGroup k.property)
  have hrow (A : Matrix (Fin 2) (Fin 2) ℂ) :
      ‖(A * (k : Matrix (Fin 2) (Fin 2) ℂ)) 1 0‖ ^ 2 +
        ‖(A * (k : Matrix (Fin 2) (Fin 2) ℂ)) 1 1‖ ^ 2 =
      ‖A 1 0‖ ^ 2 + ‖A 1 1‖ ^ 2 := by
    have h : ((A * (k : Matrix (Fin 2) (Fin 2) ℂ)) *
        star (A * (k : Matrix (Fin 2) (Fin 2) ℂ))) 1 1 = (A * star A) 1 1 := by
      rw [star_mul, ← mul_assoc, mul_assoc A, hk, mul_one]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Complex.star_def] at h
    simp_rw [Complex.mul_conj'] at h
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    exact_mod_cast h
  have hdet : Matrix.GeneralLinearGroup.det (complexSU2Embedding k) = 1 := by
    apply Units.ext
    change Matrix.det (k : Matrix (Fin 2) (Fin 2) ℂ) = 1
    exact (Matrix.mem_specialUnitaryGroup_iff.mp k.property).2
  unfold rowRatio bottomRowNormSq
  simp only [map_mul, hdet, mul_one, Matrix.GeneralLinearGroup.coe_mul]
  exact congrArg (fun r : ℝ => ‖((Matrix.GeneralLinearGroup.det g : ℂˣ) : ℂ)‖ / r)
    (hrow (g : Matrix (Fin 2) (Fin 2) ℂ))

lemma rowRatio_su2 (k : ComplexSU2) : rowRatio (complexSU2Embedding k) = 1 := by
  simpa [rowRatio, bottomRowNormSq] using rowRatio_mul_su2 1 k

lemma rowRatio_upper_mul (a d : ℂˣ) (b : ℂ) (g : ComplexGL2) :
    rowRatio (upperTriangular a d b * g) = ‖(a : ℂ) / (d : ℂ)‖ * rowRatio g := by
  have hdet : ((Matrix.GeneralLinearGroup.det (upperTriangular a d b) : ℂˣ) : ℂ) =
      (a : ℂ) * (d : ℂ) := by
    change Matrix.det !![(a : ℂ), b; 0, (d : ℂ)] = _
    simp [Matrix.det_fin_two]
  have hrow : bottomRowNormSq (upperTriangular a d b * g) =
      ‖(d : ℂ)‖ ^ 2 * bottomRowNormSq g := by
    unfold bottomRowNormSq
    change ‖(!![(a : ℂ), b; 0, (d : ℂ)] * (g : Matrix (Fin 2) (Fin 2) ℂ)) 1 0‖ ^ 2 +
      ‖(!![(a : ℂ), b; 0, (d : ℂ)] * (g : Matrix (Fin 2) (Fin 2) ℂ)) 1 1‖ ^ 2 = _
    simp [Matrix.mul_apply, Fin.sum_univ_two, norm_mul, mul_pow, mul_add]
  unfold rowRatio
  rw [hrow]
  simp only [map_mul, Units.val_mul, hdet, norm_mul, norm_div]
  field_simp
  <;> ring

lemma rowRatio_positive (g : ComplexGL2) : 0 < rowRatio g := by
  have hr : 0 < bottomRowNormSq g := by
    unfold bottomRowNormSq
    by_contra hn
    have he : ‖(g : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖ ^ 2 +
        ‖(g : Matrix (Fin 2) (Fin 2) ℂ) 1 1‖ ^ 2 = 0 :=
      le_antisymm (le_of_not_gt hn) (by positivity)
    have h0 : (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by
      apply norm_eq_zero.mp
      nlinarith [sq_nonneg ‖(g : Matrix (Fin 2) (Fin 2) ℂ) 1 1‖]
    have h1 : (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 0 := by
      apply norm_eq_zero.mp
      nlinarith [sq_nonneg ‖(g : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖]
    have hdet := (Matrix.GeneralLinearGroup.det g).ne_zero
    change Matrix.det (g : Matrix (Fin 2) (Fin 2) ℂ) ≠ 0 at hdet
    exact hdet (by simp [Matrix.det_fin_two, h0, h1])
  exact div_pos (norm_pos_iff.mpr (Matrix.GeneralLinearGroup.det g).ne_zero) hr

lemma bottomRow_nonzero (g : ComplexGL2) :
    (fun j : Fin 2 => (g : Matrix (Fin 2) (Fin 2) ℂ) 1 j) ≠ 0 := by
  intro he
  have h0 := congrFun he 0
  have h1 := congrFun he 1
  have hd := (Matrix.GeneralLinearGroup.det g).ne_zero
  change Matrix.det (g : Matrix (Fin 2) (Fin 2) ℂ) ≠ 0 at hd
  apply hd
  simp [Matrix.det_fin_two, h0, h1]

lemma bottomRowLine_eq_mk (g : ComplexGL2) :
    bottomRowLine g = Projectivization.mk ℂ
      (fun j : Fin 2 => (g : Matrix (Fin 2) (Fin 2) ℂ) 1 j) (bottomRow_nonzero g) := by
  unfold bottomRowLine
  split_ifs with h0
  · unfold projectiveInfinity
    apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
    refine ⟨((g : Matrix (Fin 2) (Fin 2) ℂ) 1 1)⁻¹, ?_⟩
    have h1 : (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 ≠ 0 := by
      intro he
      apply bottomRow_nonzero g
      funext j
      fin_cases j <;> simp [h0, he]
    funext j
    fin_cases j <;> simp [h0, h1]
  · unfold projectiveOpen
    apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
    refine ⟨((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0)⁻¹, ?_⟩
    funext j
    fin_cases j <;> simp [h0, div_eq_mul_inv, mul_comm]

lemma same_line_upper (g h : ComplexGL2) (he : bottomRowLine g = bottomRowLine h) :
    ∃ (a d : ℂˣ) (b : ℂ), g = upperTriangular a d b * h := by
  rw [bottomRowLine_eq_mk, bottomRowLine_eq_mk] at he
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp he
  let m := g * h⁻¹
  have hm10 : (m : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by
    have hh : h * h⁻¹ = 1 := mul_inv_cancel h
    have hr := congrArg (fun k : ComplexGL2 => (k : Matrix (Fin 2) (Fin 2) ℂ) 1 0) hh
    simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] at hr
    have hc0 := congrFun hc 0
    have hc1 := congrFun hc 1
    change c * (h : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = _ at hc0
    change c * (h : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = _ at hc1
    change ((g * h⁻¹ : ComplexGL2) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0
    simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    rw [← hc0, ← hc1, mul_assoc, mul_assoc, ← mul_add, hr]
    simp
  have hdet : (m : Matrix (Fin 2) (Fin 2) ℂ) 0 0 *
      (m : Matrix (Fin 2) (Fin 2) ℂ) 1 1 ≠ 0 := by
    have hd := (Matrix.GeneralLinearGroup.det m).ne_zero
    change Matrix.det (m : Matrix (Fin 2) (Fin 2) ℂ) ≠ 0 at hd
    simpa [Matrix.det_fin_two, hm10] using hd
  let a := Units.mk0 ((m : Matrix (Fin 2) (Fin 2) ℂ) 0 0) (left_ne_zero_of_mul hdet)
  let d := Units.mk0 ((m : Matrix (Fin 2) (Fin 2) ℂ) 1 1) (right_ne_zero_of_mul hdet)
  refine ⟨a, d, (m : Matrix (Fin 2) (Fin 2) ℂ) 0 1, ?_⟩
  have hm : m = upperTriangular a d ((m : Matrix (Fin 2) (Fin 2) ℂ) 0 1) := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [upperTriangular, a, d, hm10]
  rw [← hm]
  simp [m, mul_assoc]

end DedekindZetaZeroFree.RepresentationTheory.KPComplexStandardIntertwinerGermProve

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.ComplexStandardIntertwinerGerm
section







section

namespace DedekindZetaZeroFree.KPComplexStandardIntertwinerGerm

open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts
open KPComplexIntertwinerParameterMajorant KPCplxIntertwinerEigenvalues
open MeasureTheory Set
open scoped ContDiff Matrix.Norms.Elementwise

def suMatrix (a b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![star b, -star a; a, b]
private lemma suMatrix_mem (a b : ℂ) (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) :
    suMatrix a b ∈ ComplexSU2 := by
  have h' : a * star a + b * star b = 1 := by
    change a * (starRingEnd ℂ) a + b * (starRingEnd ℂ) b = 1
    rw [Complex.mul_conj, Complex.mul_conj]
    norm_cast
    simpa [Complex.normSq_eq_norm_sq] using h
  rw [Matrix.mem_specialUnitaryGroup_iff]
  constructor
  · rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [suMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, star_star]
    · change star b * b + star a * a = 1
      calc star b * b + star a * a = a * star a + b * star b := by ring
           _ = 1 := h'
    · ring
    · ring
    · exact h'
  · simp only [suMatrix, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    calc star b * b - -star a * a = a * star a + b * star b := by ring
      _ = 1 := h'
private lemma rep_open (z : ℂ) : ∃ k : ComplexSU2,
    bottomRowLine (complexSU2Embedding k) = projectiveOpen z := by
  let r : ℝ := Real.sqrt (1 + ‖z‖ ^ 2)
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr2 : r ^ 2 = 1 + ‖z‖ ^ 2 := Real.sq_sqrt (by positivity)
  let a : ℂ := ((r : ℂ))⁻¹
  let b : ℂ := z / (r : ℂ)
  have hn : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 := by
    dsimp [a, b]
    rw [norm_inv, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    field_simp
    nlinarith
  let k : ComplexSU2 := ⟨suMatrix a b, suMatrix_mem a b hn⟩
  refine ⟨k, ?_⟩
  have ha : a ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne')
  have hrat : b / a = z := by
    dsimp [a, b]
    field_simp [Complex.ofReal_ne_zero.mpr hr.ne']
  change bottomRowLine (Matrix.GeneralLinearGroup.mkOfDetNeZero (suMatrix a b) _) = _
  simp [bottomRowLine, suMatrix, ha, hrat]

theorem compact_representative_exists (p : ComplexProjectiveLine) :
    ∃ k : ComplexSU2, bottomRowLine (complexSU2Embedding k) = p := by
  rcases projective_chart_cover p with ⟨z, rfl⟩ | ⟨u, rfl⟩
  · exact rep_open z
  · by_cases hu : u = 0
    · subst u
      refine ⟨1, ?_⟩
      simp [bottomRowLine]
    · rw [projective_chart_transition u hu]
      exact rep_open u⁻¹

noncomputable def compactRepresentative (p : ComplexProjectiveLine) : ComplexSU2 :=
  Classical.choose (compact_representative_exists p)

public theorem bottomRowLine_compactRepresentative (p : ComplexProjectiveLine) :
    bottomRowLine (complexSU2Embedding (compactRepresentative p)) = p :=
  Classical.choose_spec (compact_representative_exists p)

end DedekindZetaZeroFree.KPComplexStandardIntertwinerGerm

end

section

namespace DedekindZetaZeroFree.KPComplexStandardIntertwinerGerm

open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts
open KPComplexIntertwinerParameterMajorant KPCplxIntertwinerEigenvalues
open MeasureTheory Set
open scoped ContDiff Matrix.Norms.Elementwise

def halfPlane : Set ℂ := {s | -(1 / 6 : ℝ) < s.re}

theorem halfPlane_open_connected : IsOpen halfPlane ∧ IsConnected halfPlane := by
  constructor
  · exact isOpen_lt continuous_const Complex.continuous_re
  · exact (convex_halfSpace_re_gt (-(1 / 6 : ℝ))).isConnected ⟨0, by norm_num [halfPlane]⟩

def smoothFunctions : Submodule ℂ (ComplexProjectiveLine → ℂ) where
  carrier := {f | ContDiff ℝ ∞ (f ∘ projectiveOpen) ∧
    ContDiff ℝ ∞ (f ∘ projectiveInfinity)}
  zero_mem' := ⟨contDiff_const, contDiff_const⟩
  add_mem' hf hg := ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  smul_mem' c f hf := ⟨hf.1.const_smul c, hf.2.const_smul c⟩

def compactEquiv : CompactPicture ≃ smoothFunctions where
  toFun φ := ⟨φ.toFun, φ.open_smooth, φ.infinity_smooth⟩
  invFun f := ⟨f.val, f.property.1, f.property.2⟩
  left_inv φ := rfl
  right_inv f := rfl

instance compactAddCommGroup : AddCommGroup CompactPicture := compactEquiv.addCommGroup

def compactAddEquiv : CompactPicture ≃+ smoothFunctions where
  toEquiv := compactEquiv
  map_add' φ ψ := rfl

instance compactModule : Module ℂ CompactPicture := compactAddEquiv.module ℂ

private def vals (j : ℕ) (φ : CompactPicture) : Set ℝ :=
  {0} ∪ {r : ℝ | ∃ q : ℕ, q ≤ j ∧ ∃ z : ℂ,
    z ∈ Metric.closedBall (0 : ℂ) 1 ∧
      (r = ‖iteratedFDeriv ℝ q (φ ∘ projectiveOpen) z‖ ∨
       r = ‖iteratedFDeriv ℝ q (φ ∘ projectiveInfinity) z‖)}
private lemma vals_bdd (j : ℕ) (φ : CompactPicture) : BddAbove (vals j φ) := by
  have hb (q : ℕ) : ∃ C : ℝ, ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      ‖iteratedFDeriv ℝ q (φ ∘ projectiveOpen) z‖ ≤ C ∧
      ‖iteratedFDeriv ℝ q (φ ∘ projectiveInfinity) z‖ ≤ C := by
    have ho := (isCompact_closedBall (0 : ℂ) 1).image
      ((φ.open_smooth.continuous_iteratedFDeriv (m := q) (by simp)).norm)
    have hi := (isCompact_closedBall (0 : ℂ) 1).image
      ((φ.infinity_smooth.continuous_iteratedFDeriv (m := q) (by simp)).norm)
    rcases ho.bddAbove with ⟨a, ha⟩
    rcases hi.bddAbove with ⟨b, hb⟩
    refine ⟨max a b, fun z hz => ⟨?_, ?_⟩⟩
    · exact (ha ⟨z, hz, rfl⟩).trans (le_max_left _ _)
    · exact (hb ⟨z, hz, rfl⟩).trans (le_max_right _ _)
  induction j with
  | zero =>
    rcases hb 0 with ⟨C, hC⟩
    refine ⟨max 0 C, ?_⟩
    rintro r (hr | ⟨q, hq, z, hz, hr⟩)
    · simpa only [mem_singleton_iff.mp hr] using le_max_left (0 : ℝ) C
    · have hq0 : q = 0 := by omega
      subst q
      rcases hr with rfl | rfl
      · exact (hC z hz).1.trans (le_max_right _ _)
      · exact (hC z hz).2.trans (le_max_right _ _)
  | succ j ih =>
    rcases ih with ⟨A, hA⟩
    rcases hb (j+1) with ⟨C, hC⟩
    refine ⟨max A C, ?_⟩
    rintro r (hr | ⟨q, hq, z, hz, hr⟩)
    · exact (hA (Or.inl hr)).trans (le_max_left _ _)
    · by_cases hqj : q ≤ j
      · exact (hA (Or.inr ⟨q, hqj, z, hz, hr⟩)).trans (le_max_left _ _)
      · have heq : q = j + 1 := by omega
        subst q
        rcases hr with rfl | rfl
        · exact (hC z hz).1.trans (le_max_right _ _)
        · exact (hC z hz).2.trans (le_max_right _ _)
private lemma p_nonneg (j : ℕ) (φ : CompactPicture) : 0 ≤ sourceSeminorm j φ :=
  le_csSup (vals_bdd j φ) (Or.inl rfl)
private lemma p_le {j : ℕ} {φ : CompactPicture} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ q ≤ j, ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      ‖iteratedFDeriv ℝ q (φ ∘ projectiveOpen) z‖ ≤ C ∧
      ‖iteratedFDeriv ℝ q (φ ∘ projectiveInfinity) z‖ ≤ C) : sourceSeminorm j φ ≤ C := by
  apply csSup_le (show (vals j φ).Nonempty from ⟨0, Or.inl rfl⟩)
  rintro r (hr | ⟨q, hq, z, hz, hr⟩)
  · simpa only [mem_singleton_iff.mp hr] using hC
  · rcases hr with rfl | rfl
    · exact (h q hq z hz).1
    · exact (h q hq z hz).2
private lemma p_bounds (j : ℕ) (φ : CompactPicture) (q : ℕ) (hq : q ≤ j)
    (z : ℂ) (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
      ‖iteratedFDeriv ℝ q (φ ∘ projectiveOpen) z‖ ≤ sourceSeminorm j φ ∧
      ‖iteratedFDeriv ℝ q (φ ∘ projectiveInfinity) z‖ ≤ sourceSeminorm j φ := by
  constructor
  · exact le_csSup (vals_bdd j φ) (Or.inr ⟨q, hq, z, hz, Or.inl rfl⟩)
  · exact le_csSup (vals_bdd j φ) (Or.inr ⟨q, hq, z, hz, Or.inr rfl⟩)
private lemma deriv_add (q : ℕ) (φ ψ : CompactPicture) (chart : ℂ → ComplexProjectiveLine)
    (hφ : ContDiff ℝ ∞ (φ ∘ chart)) (hψ : ContDiff ℝ ∞ (ψ ∘ chart)) (z : ℂ) :
    iteratedFDeriv ℝ q ((φ + ψ) ∘ chart) z =
      iteratedFDeriv ℝ q (φ ∘ chart) z + iteratedFDeriv ℝ q (ψ ∘ chart) z := by
  exact iteratedFDeriv_add_apply ((hφ.of_le (by simp)).contDiffAt)
    ((hψ.of_le (by simp)).contDiffAt)
private lemma deriv_smul (q : ℕ) (c : ℂ) (φ : CompactPicture) (chart : ℂ → ComplexProjectiveLine)
    (hφ : ContDiff ℝ ∞ (φ ∘ chart)) (z : ℂ) :
    iteratedFDeriv ℝ q ((c • φ) ∘ chart) z = c • iteratedFDeriv ℝ q (φ ∘ chart) z := by
  exact iteratedFDeriv_const_smul_apply ((hφ.of_le (by simp)).contDiffAt)
private lemma p_zero (j : ℕ) : sourceSeminorm j 0 = 0 := by
  apply le_antisymm _ (p_nonneg j 0)
  apply p_le le_rfl
  intro q hq z hz
  constructor <;> change ‖iteratedFDeriv ℝ q (fun _ : ℂ => (0 : ℂ)) z‖ ≤ 0 <;> simp
private lemma p_add (j : ℕ) (φ ψ : CompactPicture) :
    sourceSeminorm j (φ + ψ) ≤ sourceSeminorm j φ + sourceSeminorm j ψ := by
  apply p_le (add_nonneg (p_nonneg j φ) (p_nonneg j ψ))
  intro q hq z hz
  constructor
  · rw [deriv_add q φ ψ projectiveOpen φ.open_smooth ψ.open_smooth]
    exact (norm_add_le _ _).trans (add_le_add (p_bounds j φ q hq z hz).1
      (p_bounds j ψ q hq z hz).1)
  · rw [deriv_add q φ ψ projectiveInfinity φ.infinity_smooth ψ.infinity_smooth]
    exact (norm_add_le _ _).trans (add_le_add (p_bounds j φ q hq z hz).2
      (p_bounds j ψ q hq z hz).2)
private lemma p_smul_le (j : ℕ) (c : ℂ) (φ : CompactPicture) :
    sourceSeminorm j (c • φ) ≤ ‖c‖ * sourceSeminorm j φ := by
  apply p_le (mul_nonneg (norm_nonneg _) (p_nonneg j φ))
  intro q hq z hz
  constructor
  · rw [deriv_smul q c φ projectiveOpen φ.open_smooth, norm_smul]
    exact mul_le_mul_of_nonneg_left (p_bounds j φ q hq z hz).1 (norm_nonneg _)
  · rw [deriv_smul q c φ projectiveInfinity φ.infinity_smooth, norm_smul]
    exact mul_le_mul_of_nonneg_left (p_bounds j φ q hq z hz).2 (norm_nonneg _)
private lemma p_smul (j : ℕ) (c : ℂ) (φ : CompactPicture) :
    sourceSeminorm j (c • φ) = ‖c‖ * sourceSeminorm j φ := by
  by_cases hc : c = 0
  · subst c
    simp [p_zero]
  · apply le_antisymm (p_smul_le j c φ)
    have h := mul_le_mul_of_nonneg_left (p_smul_le j c⁻¹ (c • φ)) (norm_nonneg c)
    simpa [smul_smul, hc, norm_inv, ← mul_assoc] using h
private lemma p_neg (j : ℕ) (φ : CompactPicture) :
    sourceSeminorm j (-φ) = sourceSeminorm j φ := by
  simpa using p_smul j (-1) φ

theorem sourceSeminorm_laws (j : ℕ) :
    sourceSeminorm j 0 = 0 ∧
    (∀ φ ψ : CompactPicture, sourceSeminorm j (φ + ψ) ≤
      sourceSeminorm j φ + sourceSeminorm j ψ) ∧
    (∀ φ : CompactPicture, sourceSeminorm j (-φ) = sourceSeminorm j φ) ∧
    (∀ (c : ℂ) (φ : CompactPicture), sourceSeminorm j (c • φ) =
      ‖c‖ * sourceSeminorm j φ) := by
  exact ⟨p_zero j, p_add j, p_neg j, p_smul j⟩

noncomputable def compactSeminorm (j : ℕ) : Seminorm ℂ CompactPicture where
  toFun := sourceSeminorm j
  map_zero' := (sourceSeminorm_laws j).1
  add_le' := (sourceSeminorm_laws j).2.1
  neg' := (sourceSeminorm_laws j).2.2.1
  smul' := (sourceSeminorm_laws j).2.2.2

noncomputable instance compactTopology : TopologicalSpace CompactPicture :=
  (SeminormFamily.moduleFilterBasis compactSeminorm).topology

private theorem compact_withSeminorms : WithSeminorms compactSeminorm := ⟨rfl⟩

noncomputable instance compactTopologicalAddGroup : IsTopologicalAddGroup CompactPicture :=
  compact_withSeminorms.isTopologicalAddGroup

noncomputable instance compactContinuousSMul : ContinuousSMul ℂ CompactPicture :=
  compact_withSeminorms.continuousSMul

private theorem compact_pointwise :
    (∀ (φ ψ : CompactPicture) z, (φ + ψ) z = φ z + ψ z) ∧
    (∀ (c : ℂ) (φ : CompactPicture) z, (c • φ) z = c * φ z) := ⟨by intros; rfl, by intros; rfl⟩

noncomputable def backwardSection (s : ℂ) (φ : CompactPicture) (g : ComplexGL2) : ℂ :=
  Complex.exp (((2 / 3 : ℂ) - 2 * s) * (Real.log (rowRatio g) : ℂ)) *
    φ (bottomRowLine g)

private lemma rowRatio_pos (g : ComplexGL2) : 0 < rowRatio g := by
  have hdet : Matrix.det (g : Matrix (Fin 2) (Fin 2) ℂ) ≠ 0 :=
    (Matrix.GeneralLinearGroup.det g).ne_zero
  have hr : 0 < bottomRowNormSq g := by
    unfold bottomRowNormSq
    by_contra hn
    have he : ‖(g : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖ ^ 2 +
        ‖(g : Matrix (Fin 2) (Fin 2) ℂ) 1 1‖ ^ 2 = 0 :=
      le_antisymm (le_of_not_gt hn) (by positivity)
    have h0 : (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by
      apply norm_eq_zero.mp
      nlinarith [sq_nonneg ‖(g : Matrix (Fin 2) (Fin 2) ℂ) 1 1‖]
    have h1 : (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 0 := by
      apply norm_eq_zero.mp
      nlinarith [sq_nonneg ‖(g : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖]
    apply hdet
    simp [Matrix.det_fin_two, h0, h1]
  exact div_pos (norm_pos_iff.mpr (Matrix.GeneralLinearGroup.det g).ne_zero) hr

private theorem compactRepresentative_line (p : ComplexProjectiveLine) :
    bottomRowLine (complexSU2Embedding (compactRepresentative p)) = p :=
  Classical.choose_spec (compact_representative_exists p)

noncomputable def haarIntegral (β : ℂˣ) (s : ℂ) (φ : CompactPicture)
    (g : ComplexGL2) : ℂ :=
  ∫ x : ℂ, forwardSection s φ (weyl * upperUnipotent x * g) ∂characterHaar β

private lemma wn_matrix_continuous (g : ComplexGL2) :
    Continuous (fun x : ℂ => (weyl * upperUnipotent x * g : Matrix (Fin 2) (Fin 2) ℂ)) := by
  change Continuous (fun x : ℂ =>
    (!![0, 1; 1, 0] * !![1, x; 0, 1]) * (g : Matrix (Fin 2) (Fin 2) ℂ))
  fun_prop

private lemma wn_ratio_continuous (g : ComplexGL2) :
    Continuous (fun x : ℂ => rowRatio (weyl * upperUnipotent x * g)) := by
  have hm := wn_matrix_continuous g
  have hd : Continuous (fun x : ℂ =>
      ‖Matrix.det (weyl * upperUnipotent x * g : Matrix (Fin 2) (Fin 2) ℂ)‖) := by
    simp only [Matrix.det_fin_two]
    fun_prop
  have hb : Continuous (fun x : ℂ => bottomRowNormSq (weyl * upperUnipotent x * g)) := by
    unfold bottomRowNormSq
    exact ((hm.matrix_elem 1 0).norm.pow 2).add ((hm.matrix_elem 1 1).norm.pow 2)
  exact hd.div hb (fun x h => by
    have hp := rowRatio_pos (weyl * upperUnipotent x * g)
    simp [rowRatio, h] at hp)

private lemma wn_forward_continuous (s : ℂ) (φ : CompactPicture) (g : ComplexGL2) :
    Continuous (fun x : ℂ => forwardSection s φ (weyl * upperUnipotent x * g)) := by
  have hreal := (principalSeries_mem_iff positiveParameter (forwardSection 0 φ)).mp
    (by simpa using forwardSection_real_mem 0 φ)
  have hcont : Continuous (fun x : ℂ => forwardSection 0 φ (weyl * upperUnipotent x * g)) := by
    have hc := hreal.2.continuousOn.comp_continuous (wn_matrix_continuous g)
      (fun x => (Matrix.GeneralLinearGroup.det (weyl * upperUnipotent x * g)).ne_zero)
    convert hc using 1
    funext x
    dsimp [Function.comp_def, matrixFunction]
    have hn : Matrix.det (weyl * upperUnipotent x * g : Matrix (Fin 2) (Fin 2) ℂ) ≠ 0 :=
      (Matrix.GeneralLinearGroup.det (weyl * upperUnipotent x * g)).ne_zero
    rw [dif_pos hn]
    congr 1
    apply Units.ext
    rfl
  have hr := wn_ratio_continuous g
  have hl : Continuous (fun x : ℂ => (Real.log (rowRatio (weyl * upperUnipotent x * g)) : ℂ)) := by
    exact Complex.continuous_ofReal.comp (hr.log (fun x => (rowRatio_pos _).ne'))
  have heq : (fun x : ℂ => forwardSection s φ (weyl * upperUnipotent x * g)) =
      fun x => Complex.exp ((2 * s) * (Real.log (rowRatio (weyl * upperUnipotent x * g)) : ℂ)) *
        forwardSection 0 φ (weyl * upperUnipotent x * g) := by
    funext x
    unfold forwardSection
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  rw [heq]
  exact (Complex.continuous_exp.comp (continuous_const.mul hl)).mul hcont

private def pointMatrixChart (g : ComplexGL2) : CompactMatrixChart 0 where
  domain := univ
  domain_open := isOpen_univ
  closedSet := {0}
  closedSet_compact := isCompact_singleton
  closedSet_subset := subset_univ _
  lift := fun _ => g
  lift_smooth := contDiffOn_const

private def pointDifferential : ChartDifferentialOperator 0 0 (univ : Set (Fin 0 → ℝ)) where
  coefficient := fun _ _ _ => 1
  coefficient_smooth := fun _ _ => contDiffOn_const

private lemma pointDerivative (m : ℕ) (s : ℂ) (φ : CompactPicture) (x : ℂ) (g : ComplexGL2) :
    mixedReconstructedDerivative (pointMatrixChart g) pointDifferential m s φ x 0 =
      iteratedDeriv m (fun t : ℂ => forwardSection t φ (weyl * upperUnipotent x * g)) s := by
  simp [mixedReconstructedDerivative, ChartDifferentialOperator.apply,
    pointDifferential, pointMatrixChart, iteratedFDeriv_zero_apply]

theorem haarIntegral_integrable (β : ℂˣ) (s : ℂ) (hs : s ∈ halfPlane)
    (φ : CompactPicture) (g : ComplexGL2) :
    Integrable (fun x : ℂ => forwardSection s φ (weyl * upperUnipotent x * g))
      (characterHaar β) := by
  obtain ⟨ε, δ, hε, hδ, hball, hmajor⟩ := compact_g_local_halfPlane_majorant s hs
  obtain ⟨C, N, hC, hbound⟩ := hmajor 0 0 (pointMatrixChart g) pointDifferential 0
  have henv : Integrable (planarEnvelope (1 + δ)) (characterHaar β) :=
    planarEnvelope_integrable (characterScale β / (2 * Real.pi)) (1 + δ)
      (div_pos (characterScale_pos β) (by positivity)) (by linarith)
  apply (henv.const_mul (C * sourceSeminorm N φ)).mono'
    (wn_forward_continuous s φ g).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro x
  have h := hbound s φ x 0 (Metric.mem_ball_self hε) (by simp [pointMatrixChart])
  simpa only [pointDerivative, iteratedDeriv_zero] using h

theorem haarIntegral_holomorphic (β : ℂˣ) (φ : CompactPicture) (g : ComplexGL2) :
    DifferentiableOn ℂ (fun s => haarIntegral β s φ g) halfPlane := by
  intro s hs
  obtain ⟨ε, δ, hε, hδ, hball, hmajor⟩ := compact_g_local_halfPlane_majorant s hs
  obtain ⟨C, N, hC, hbound⟩ := hmajor 0 0 (pointMatrixChart g) pointDifferential 1
  let F' : ℂ → ℂ → ℂ := fun t x =>
    (2 * (Real.log (rowRatio (weyl * upperUnipotent x * g)) : ℂ)) *
      forwardSection t φ (weyl * upperUnipotent x * g)
  have hderiv (t x : ℂ) :
      HasDerivAt (fun t => forwardSection t φ (weyl * upperUnipotent x * g)) (F' t x) t := by
    have H := (((hasDerivAt_const t (4 / 3 : ℂ)).add
      ((hasDerivAt_id t).const_mul 2)).mul_const
      (Real.log (rowRatio (weyl * upperUnipotent x * g)) : ℂ)).cexp.mul_const
        (φ (bottomRowLine (weyl * upperUnipotent x * g)))
    convert H using 1
    · funext y
      dsimp [forwardSection]
    · dsimp [F', forwardSection]
      ring_nf
  have hformula (t x : ℂ) :
      iteratedDeriv 1 (fun t => forwardSection t φ (weyl * upperUnipotent x * g)) t = F' t x := by
    simpa only [iteratedDeriv_one] using (hderiv t x).deriv
  have hmeas (t : ℂ) : AEStronglyMeasurable (F' t) (characterHaar β) := by
    have hl : Continuous (fun x : ℂ => (Real.log (rowRatio (weyl * upperUnipotent x * g)) : ℂ)) :=
      Complex.continuous_ofReal.comp ((wn_ratio_continuous g).log (fun x => (rowRatio_pos _).ne'))
    exact ((continuous_const.mul hl).mul (wn_forward_continuous t φ g)).aestronglyMeasurable
  have henv : Integrable (planarEnvelope (1 + δ)) (characterHaar β) :=
    planarEnvelope_integrable (characterScale β / (2 * Real.pi)) (1 + δ)
      (div_pos (characterScale_pos β) (by positivity)) (by linarith)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds s hε)
    (Filter.Eventually.of_forall (fun t => (wn_forward_continuous t φ g).aestronglyMeasurable))
    (haarIntegral_integrable β s hs φ g) (hmeas s)
    (Filter.Eventually.of_forall (fun x t ht => by
      have hb := hbound t φ x 0 ht (by simp [pointMatrixChart])
      simpa only [pointDerivative, hformula] using hb))
    (henv.const_mul (C * sourceSeminorm N φ))
    (Filter.Eventually.of_forall (fun x t _ => hderiv t x))
  exact h.2.differentiableAt.differentiableWithinAt

noncomputable def compactRestrictionMap : CompactPicture →ₗ[ℂ] (ComplexSU2 → ℂ) where
  toFun φ k := φ (bottomRowLine (complexSU2Embedding k))
  map_add' φ ψ := rfl
  map_smul' c φ := rfl

noncomputable def compactHarmonic (ℓ : ℕ) : Submodule ℂ CompactPicture :=
  ((harmonicPolynomials ℓ).map polynomialCompactRestriction).comap compactRestrictionMap

theorem backwardSection_real_mem (t : ℝ) (φ : CompactPicture) :
    backwardSection (t : ℂ) φ ∈ principalSeriesSubmodule (negativeParameter - t) := by
  have hsection : backwardSection (t : ℂ) φ = forwardSection ((-(1 / 3 : ℝ) - t : ℝ) : ℂ) φ := by
    funext g
    unfold backwardSection forwardSection
    congr 2
    push_cast
    ring
  rw [hsection]
  convert forwardSection_real_mem (-(1 / 3 : ℝ) - t) φ using 1
  unfold positiveParameter negativeParameter
  ring

private theorem rowRatio_su2 (k : ComplexSU2) : rowRatio (complexSU2Embedding k) = 1 := by
  have hd : Matrix.det (k : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
    (Matrix.mem_specialUnitaryGroup_iff.mp k.property).2
  have hu := (Matrix.mem_specialUnitaryGroup_iff.mp k.property).1
  have hrow := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℂ => m 1 1)
    (Matrix.mem_unitaryGroup_iff.mp hu)
  have hn : ‖(k : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖ ^ 2 +
      ‖(k : Matrix (Fin 2) (Fin 2) ℂ) 1 1‖ ^ 2 = 1 := by
    have hr := congrArg Complex.re hrow
    simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow] using hr
  unfold rowRatio bottomRowNormSq complexSU2Embedding
  simp [hn, hd]

noncomputable def zeroForward (φ : CompactPicture) : PrincipalSeries positiveParameter :=
  ⟨forwardSection 0 φ, by simpa using forwardSection_real_mem 0 φ⟩

noncomputable def zeroBackward (φ : CompactPicture) : PrincipalSeries negativeParameter :=
  ⟨backwardSection 0 φ, by simpa using backwardSection_real_mem 0 φ⟩

private theorem restriction_zeroForward (φ : CompactPicture) :
    compactRestriction positiveParameter (zeroForward φ) = compactRestrictionMap φ := by
  funext k
  change forwardSection 0 φ (complexSU2Embedding k) = φ _
  simp [forwardSection, rowRatio_su2]

private theorem restriction_zeroBackward (φ : CompactPicture) :
    compactRestriction negativeParameter (zeroBackward φ) = compactRestrictionMap φ := by
  funext k
  change backwardSection 0 φ (complexSU2Embedding k) = φ _
  simp [backwardSection, rowRatio_su2]

theorem zero_model_identifications :
    Function.Bijective zeroForward ∧ Function.Bijective zeroBackward ∧
    Continuous zeroForward ∧ Continuous zeroBackward ∧
    (∀ (φ : CompactPicture) (ℓ : ℕ),
      zeroForward φ ∈ harmonicKType positiveParameter ℓ ↔ φ ∈ compactHarmonic ℓ) ∧
    (∀ (φ : CompactPicture) (ℓ : ℕ),
      zeroBackward φ ∈ harmonicKType negativeParameter ℓ ↔ φ ∈ compactHarmonic ℓ) := by
  have hf := RepresentationTheory.KPComplexStandardIntertwinerGermProve.real_reconstruction_identification
    compactSeminorm compact_withSeminorms compact_pointwise (fun _ _ => rfl)
    positiveParameter zeroForward (by
      intro φ g
      change forwardSection 0 φ g = _
      unfold forwardSection positiveParameter
      congr 2 <;> norm_num)
  have hb := RepresentationTheory.KPComplexStandardIntertwinerGermProve.real_reconstruction_identification
    compactSeminorm compact_withSeminorms compact_pointwise (fun _ _ => rfl)
    negativeParameter zeroBackward (by
      intro φ g
      change backwardSection 0 φ g = _
      unfold backwardSection negativeParameter
      congr 2 <;> norm_num)
  refine ⟨hf.1, hb.1, hf.2, hb.2, ?_, ?_⟩
  · intro φ ℓ
    simp only [harmonicKType, compactHarmonic, Submodule.mem_comap,
      restriction_zeroForward]
  · intro φ ℓ
    simp only [harmonicKType, compactHarmonic, Submodule.mem_comap,
      restriction_zeroBackward]

def compactSpherical : CompactPicture := ⟨fun _ => 1, contDiff_const, contDiff_const⟩

noncomputable def ownedCore (t : ℝ) : Submodule ℂ (PrincipalSeries t) :=
  ⨆ ℓ : ℕ, harmonicKType t ℓ

noncomputable def thetaCore (β : ℂˣ) : Submodule ℂ (PrincipalSeries negativeParameter) :=
  KPCplxActualImage.imageSubmodule β ⊓ ownedCore negativeParameter

private theorem harmonic_image (β : ℂˣ) (ℓ : ℕ) :
    (harmonicKType positiveParameter ℓ).map (standardIntertwiner β).toLinearMap =
      harmonicKType negativeParameter ℓ := by
  apply le_antisymm
  · rintro f ⟨h, hh, rfl⟩
    exact (standardIntertwiner_harmonic_eigenvalue β ℓ h hh).1
  · intro f hf
    have hident := (harmonicKType_compact_identification positiveParameter negativeParameter ℓ).2
    have hmem : compactRestriction negativeParameter f ∈
        (harmonicKType positiveParameter ℓ).map (compactRestriction positiveParameter) := by
      rw [hident]
      exact ⟨f, hf, rfl⟩
    rcases hmem with ⟨h, hh, heq⟩
    have heigen := (standardIntertwiner_harmonic_eigenvalue β ℓ h hh).2
    have hne : (eigenvalue β ℓ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (eigenvalue_ne_zero β ℓ)
    refine ⟨(eigenvalue β ℓ : ℂ)⁻¹ • h,
      (harmonicKType positiveParameter ℓ).smul_mem _ hh, ?_⟩
    apply (harmonicKType_compact_identification negativeParameter positiveParameter ℓ).1
    change compactRestriction negativeParameter
      (standardIntertwiner β ((eigenvalue β ℓ : ℂ)⁻¹ • h)) = _
    rw [map_smul, map_smul, heigen, smul_smul, inv_mul_cancel₀ hne, one_smul, heq]

theorem actual_harishChandra_image (β : ℂˣ) :
    (ownedCore positiveParameter).map (standardIntertwiner β).toLinearMap = thetaCore β := by
  unfold ownedCore thetaCore
  rw [KPCplxActualImage.imageSubmodule_eq_top, top_inf_eq, Submodule.map_iSup]
  congr 1
  funext ℓ
  exact harmonic_image β ℓ

end DedekindZetaZeroFree.KPComplexStandardIntertwinerGerm

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.LocalProductAnalyticClearing
section








noncomputable section
open scoped Classical NumberField Topology BigOperators
open MeasureTheory ValuativeRel
namespace DedekindZetaZeroFree.KPGlobalResidualKernel.ActualLocalProduct
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneShellContinuation KPRankOneShellRepair
open _root_.DedekindZetaZeroFree.KPRankOneTranslatedMeromorphy renaming actual_coordinate_regular → actual_coordinate_regular

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

theorem finite_coordinate_analytic
    (q : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
    (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
    (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1)
    (φ : compactPicture S.borel P S.iwasawa .plus)
    (k : S.iwasawa.compact.toOpenSubgroup) (t : actualTorus F ζ hζ q) :
    AnalyticOnNhd ℂ
      (fun s => ((actualCanonicalContinued F q ζ hζ S P μ hμ .plus s φ).val k).val t)
      KPContinuation.spectralDomain := by
  have hd : DifferentiableOn ℂ
      (fun s => ((actualCanonicalContinued F q ζ hζ S P μ hμ .plus s φ).val k).val t)
      KPContinuation.spectralDomain := by
    intro s hs
    have hc := actual_coordinate_regular F ζ hζ q S P μ hμ
      (actualFamilyUniformizer F q) (actualFamilyUniformizer_spec F q) .plus φ k t
    have hs' : convergenceHalfPlane .plus s := by
      simpa [convergenceHalfPlane, KPContinuation.spectralDomain, neg_div] using hs
    exact (hc.2 s (denominator_ne_zero_of_convergence (LocalField F q) .plus s hs')).differentiableWithinAt
  exact hd.analyticOnNhd KPContinuation.spectralDomain_isOpen

variable (E : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
variable (S : ∀ q : E, CanonicalFiniteInducingData F ζ hζ q.val)
variable (P : ∀ q : E, Polarization (S q).heisenberg)
variable (μ : ∀ q : E, Measure (LocalField F q.val))
variable [hHaar : ∀ q : E, (μ q).IsAddHaarMeasure]
variable (hμ : ∀ q : E, μ q ((valuation (LocalField F q.val)).integer : Set (LocalField F q.val)) = 1)
variable (φ : ∀ q : E, compactPicture (S q).borel (P q) (S q).iwasawa .plus)
variable (k : ∀ q : E, (S q).iwasawa.compact.toOpenSubgroup)
variable (t : ∀ q : E, actualTorus F ζ hζ q.val)
variable (β : NumberField.InfinitePlace F → ℂˣ)
variable (ψ : NumberField.InfinitePlace F → KPComplexIntertwinerParameterMajorant.CompactPicture)
variable (g : NumberField.InfinitePlace F → KPCplxCharacterHaar.ComplexGL2)

end DedekindZetaZeroFree.KPGlobalResidualKernel.ActualLocalProduct

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.TensorRealization.LocalRangeQuotients
section







noncomputable section
open scoped NumberField Classical
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.KPLiteralTensor
open KPCplxPrincipalSeriesCharts KPCplxIntertwinerEigenvalues KPCplxActualImage
open KPLocalPrincipalSeries

noncomputable def harmonicQuotient :
    harmonicPlus →ₗ[ℂ] KPGlobalResidualConstruction.complexCore :=
  ((standardIntertwiner (1 : ℂˣ)).toLinearMap.domRestrict harmonicPlus).codRestrict
    KPGlobalResidualConstruction.complexCore (by
      intro x
      show (standardIntertwiner (1 : ℂˣ)) (x : PrincipalSeries positiveParameter) ∈
        KPComplexStandardIntertwinerGerm.thetaCore (1 : ℂˣ)
      have hx : (x : PrincipalSeries positiveParameter) ∈
          KPComplexStandardIntertwinerGerm.ownedCore positiveParameter := x.property
      have himg := KPComplexStandardIntertwinerGerm.actual_harishChandra_image (1 : ℂˣ)
      have hmem : (standardIntertwiner (1 : ℂˣ)) (x : PrincipalSeries positiveParameter) ∈
          (KPComplexStandardIntertwinerGerm.ownedCore positiveParameter).map
            (standardIntertwiner (1 : ℂˣ)).toLinearMap := ⟨x, hx, rfl⟩
      rw [himg] at hmem
      exact hmem)

theorem harmonicQuotient_surjective : Function.Surjective harmonicQuotient := by
  intro y
  have himg := KPComplexStandardIntertwinerGerm.actual_harishChandra_image (1 : ℂˣ)
  have hy : (y : PrincipalSeries negativeParameter) ∈
      (KPComplexStandardIntertwinerGerm.ownedCore positiveParameter).map
        (standardIntertwiner (1 : ℂˣ)).toLinearMap := by
    rw [himg]
    exact y.property
  obtain ⟨f, hf, hfeq⟩ := hy
  exact ⟨⟨f, hf⟩, Subtype.ext hfeq⟩

theorem harmonicQuotient_val (x : harmonicPlus) :
    (harmonicQuotient x).val = standardIntertwiner (1 : ℂˣ) x.val := rfl

end DedekindZetaZeroFree.KPLiteralTensor

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Archimedean.MatrixInsertion
section







noncomputable section
open scoped NumberField Classical NNReal
open NumberField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open _root_.DedekindZetaZeroFree.KPLiteralChamber renaming complexSectionHom → complexSectionHom
open _root_.DedekindZetaZeroFree.KPLiteralChamber renaming tuple_prod → tuple_prod
open _root_.DedekindZetaZeroFree.KPLiteralChamber renaming sectionTuple_insertion → sectionTuple_insertion

namespace DedekindZetaZeroFree.KPLiteralScalarHCCompactOrbit
open KPLiteralRaw KPAdelicCoverRestrictedProduct KPLiteralChamber KPCplxCharacterHaar
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

def archMatrixInsertion : (InfinitePlace F → ComplexGL2) →* G F ζ hζ where
  toFun a := scalarQuotient F ζ hζ (amalgamation F ζ hζ (sectionTuple F ζ hζ a))
  map_one' := by
    have he : sectionTuple F ζ hζ (1 : InfinitePlace F → ComplexGL2) = 1 := by
      apply RestrictedProduct.ext
      intro v
      cases v with
      | inl w => exact (complexSectionHom F ζ hζ w).map_one
      | inr q => rfl
    rw [he, map_one, map_one]
  map_mul' a b := by
    have he : sectionTuple F ζ hζ (a * b) = sectionTuple F ζ hζ a * sectionTuple F ζ hζ b := by
      apply RestrictedProduct.ext
      intro v
      cases v with
      | inl w => exact (complexSectionHom F ζ hζ w).map_mul (a w) (b w)
      | inr q => change (1 : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr q)) = 1 * 1; simp
    rw [he, map_mul, map_mul]

theorem archMatrixInsertion_compact_mem (K : Subgroup (G F ζ hζ))
    (hK : IwasawaCompact F ζ hζ K) (k : InfinitePlace F → ComplexSU2) :
    archMatrixInsertion F ζ hζ (fun w => complexSU2Embedding (k w)) ∈ K := by
  change scalarQuotient F ζ hζ (amalgamation F ζ hζ
    (sectionTuple F ζ hζ (fun w => complexSU2Embedding (k w)))) ∈ K
  rw [tuple_prod F ζ hζ (sectionTuple F ζ hζ (fun w => complexSU2Embedding (k w)))
    (by intro q; rfl), map_list_prod, map_list_prod, List.map_map, List.map_map]
  apply Subgroup.list_prod_mem
  intro g hg
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hg
  exact hK.2.2 w (k w)

end DedekindZetaZeroFree.KPLiteralScalarHCCompactOrbit

namespace DedekindZetaZeroFree.KPLiteralScalarHCSliceCharts
open KPLiteralRaw KPAdelicCoverRestrictedProduct KPLiteralChamber
open KPLiteralScalarHCCompactOrbit KPCplxCharacterHaar
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

theorem archMatrixInsertion_commutes_finite (a : InfinitePlace F → ComplexGL2)
    (b : KPGlobalTorusFunctionData.finitePart F ζ hζ) :
    Commute (archMatrixInsertion F ζ hζ a) b.val := by
  obtain ⟨r, hr, he⟩ := Subgroup.mem_map.mp b.property
  have hcomm : Commute (sectionTuple F ζ hζ a) r := by
    change sectionTuple F ζ hζ a * r = r * sectionTuple F ζ hζ a
    apply RestrictedProduct.ext
    intro v
    cases v with
    | inl w =>
      have hw : r (Sum.inl w) = 1 :=
        (Subgroup.mem_iInf.mp hr w)
      change _ * r (Sum.inl w) = r (Sum.inl w) * _
      rw [hw, mul_one, one_mul]
    | inr q => change 1 * r (Sum.inr q) = r (Sum.inr q) * 1; simp
  exact he ▸ hcomm.map ((scalarQuotient F ζ hζ).comp (amalgamation F ζ hζ))

end DedekindZetaZeroFree.KPLiteralScalarHCSliceCharts

namespace DedekindZetaZeroFree.KPLiteralScalarHCLocalCovariance
open KPLiteralRaw KPAdelicCoverRestrictedProduct KPLiteralChamber
open KPLiteralScalarHCCompactOrbit KPCplxCharacterHaar
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

def archRootAdele (u : InfinitePlace F → ℂ) : KPGlobalTorusFunctionData.Adeles F :=
  ⟨fun w => (InfinitePlace.Completion.ringEquivComplexOfIsComplex
    (KPHilbert.infinite_isComplex F ζ hζ w)).symm (u w), 0⟩

theorem archMatrixInsertion_upper (u : InfinitePlace F → ℂ) :
    archMatrixInsertion F ζ hζ (fun w => upperUnipotent (u w)) =
      KPGlobalTorusFunctionData.N F ζ hζ (archRootAdele F ζ hζ u) := by
  change scalarQuotient F ζ hζ (amalgamation F ζ hζ _) =
    scalarQuotient F ζ hζ (amalgamation F ζ hζ _)
  congr 2
  apply RestrictedProduct.ext
  intro v
  cases v with
  | inl w =>
    change complexSectionHom F ζ hζ w (upperUnipotent (u w)) =
      KPStandardLocalRootLifts.N F ζ hζ (Sum.inl w)
        ((InfinitePlace.Completion.ringEquivComplexOfIsComplex
          (KPHilbert.infinite_isComplex F ζ hζ w)).symm (u w))
    change KPLocalCover.CubicGL2Raw.mk _ 1 = KPLocalCover.CubicGL2Raw.mk _ 1
    congr 1
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.map,
      upperUnipotent]
  | inr q =>
    change 1 = KPStandardLocalRootLifts.N F ζ hζ (Sum.inr q) 0
    exact (KPStandardLocalRootLifts.N_zero F ζ hζ (Sum.inr q)).symm

theorem archMatrixInsertion_projective_congr
    (a b : InfinitePlace F → ComplexGL2)
    (h : ∀ w, Matrix.ProjGenLinGroup.mk (a w) = Matrix.ProjGenLinGroup.mk (b w)) :
    archMatrixInsertion F ζ hζ a = archMatrixInsertion F ζ hζ b := by
  change scalarQuotient F ζ hζ (amalgamation F ζ hζ (sectionTuple F ζ hζ a)) =
    scalarQuotient F ζ hζ (amalgamation F ζ hζ (sectionTuple F ζ hζ b))
  rw [sectionTuple_insertion, sectionTuple_insertion]
  congr 1
  exact funext h

theorem archMatrixInsertion_diagonal (z : InfinitePlace F → ℂˣ) :
    archMatrixInsertion F ζ hζ (fun w => KubotaRankTwo.d ℂ (z w) 1) =
      (KPGlobalTorusFunctionData.torusArchChart F ζ hζ (fun w => (z w : ℂ))).val := by
  change scalarQuotient F ζ hζ (amalgamation F ζ hζ _) =
    scalarQuotient F ζ hζ (amalgamation F ζ hζ _)
  congr 2
  apply RestrictedProduct.ext
  intro v
  cases v with
  | inr q => rfl
  | inl w =>
    change complexSectionHom F ζ hζ w (KubotaRankTwo.d ℂ (z w) 1) = _
    simp only [KPGlobalTorusFunctionData.archDiagonalTuple]
    change KPLocalCover.CubicGL2Raw.mk _ 1 = KPLocalCover.CubicGL2Raw.mk _ 1
    congr 1
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.map]

private theorem upper_projective (a d : ℂˣ) (b : ℂ) :
    Matrix.ProjGenLinGroup.mk (KPCplxPrincipalSeriesCharts.upperTriangular a d b) =
      Matrix.ProjGenLinGroup.mk (KubotaRankTwo.d ℂ (a / d) 1 * upperUnipotent (b / a)) := by
  apply (Matrix.ProjGenLinGroup.mk_eq_mk_iff).mpr
  refine ⟨Units.mk0 ((d : ℂ)⁻¹) (inv_ne_zero d.ne_zero), ?_⟩
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [KPCplxPrincipalSeriesCharts.upperTriangular, upperUnipotent,
      Matrix.mul_apply, Fin.sum_univ_two, div_eq_mul_inv]
  field_simp

end DedekindZetaZeroFree.KPLiteralScalarHCLocalCovariance

namespace DedekindZetaZeroFree.KPLiteralScalarHCCompactAction
open KPAdelicCoverRestrictedProduct KPLiteralChamber
open KPLiteralScalarHCCompactOrbit KPCplxCharacterHaar
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

theorem archMatrixInsertion_compact_single (w : InfinitePlace F) (k : ComplexSU2) :
    archMatrixInsertion F ζ hζ (Function.update 1 w (complexSU2Embedding k)) =
      KPGlobalResidualConstruction.complexCompactLift F ζ hζ w k := by
  change scalarQuotient F ζ hζ (amalgamation F ζ hζ _) = _
  change scalarQuotient F ζ hζ (amalgamation F ζ hζ _) =
    scalarQuotient F ζ hζ (amalgamation F ζ hζ _)
  congr 2
  apply RestrictedProduct.ext
  intro v
  cases v with
  | inl j =>
    by_cases hj : j = w
    · subst j
      change complexSectionHom F ζ hζ w
        ((Function.update (1 : InfinitePlace F → ComplexGL2) w (complexSU2Embedding k)) w) = _
      rw [Function.update_self]
      simp [localToRestricted, RestrictedProduct.coe_mulSingle_apply, complexSectionHom]
    · change complexSectionHom F ζ hζ j
        ((Function.update (1 : InfinitePlace F → ComplexGL2) w (complexSU2Embedding k)) j) = _
      rw [Function.update_of_ne hj]
      simp [localToRestricted, RestrictedProduct.coe_mulSingle_apply, hj]
  | inr q =>
    change (1 : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr q)) = _
    simp [localToRestricted, RestrictedProduct.coe_mulSingle_apply]

end DedekindZetaZeroFree.KPLiteralScalarHCCompactAction

namespace DedekindZetaZeroFree.SheetRescaling.ArchMatrixGeometry
open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts
open KPLiteralScalarHCCompactOrbit KPLiteralScalarHCLocalCovariance KPLiteralScalarHCSliceCharts
open RepresentationTheory.KPComplexStandardIntertwinerGermProve
open DedekindZetaZeroFree.KPComplexIntertwinerParameterMajorant
open KPComplexStandardIntertwinerGerm
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

def chosenCompact (g : InfinitePlace F → ComplexGL2) : InfinitePlace F → ComplexSU2 :=
  fun w => KPComplexStandardIntertwinerGerm.compactRepresentative (bottomRowLine (g w))

theorem chosen_factorization (g : InfinitePlace F → ComplexGL2) :
    ∃ (a d : InfinitePlace F → ℂˣ) (b : InfinitePlace F → ℂ),
    (∀ w, g w = upperTriangular (a w) (d w) (b w) * complexSU2Embedding (chosenCompact F g w)) ∧
    (∀ w, rowRatio (g w) = ‖(a w : ℂ) / (d w : ℂ)‖) := by
  choose a d b h using fun w => same_line_upper (g w)
    (complexSU2Embedding (chosenCompact F g w)) (by dsimp [chosenCompact]; rw [bottomRowLine_compactRepresentative])
  refine ⟨a, d, b, h, ?_⟩
  intro w
  rw [h w, rowRatio_upper_mul, RepresentationTheory.KPComplexStandardIntertwinerGermProve.rowRatio_su2, mul_one]

theorem inserted_factorization
    (a d : InfinitePlace F → ℂˣ) (u : InfinitePlace F → ℂ)
    (k : InfinitePlace F → ComplexSU2)
    (c : KPGlobalTorusFunctionData.finitePart F ζ hζ) :
    c.val * archMatrixInsertion F ζ hζ
      (fun w => upperTriangular (a w) (d w) (u w) * complexSU2Embedding (k w)) =
    (((KPGlobalTorusFunctionData.torusArchChart F ζ hζ
       (fun w => ((a w / d w : ℂˣ) : ℂ))).val *
      KPGlobalTorusFunctionData.N F ζ hζ (archRootAdele F ζ hζ (fun w => u w / a w))) * c.val) *
      archMatrixInsertion F ζ hζ (fun w => complexSU2Embedding (k w)) := by
  have he := archMatrixInsertion_projective_congr F ζ hζ
    (fun w => upperTriangular (a w) (d w) (u w) * complexSU2Embedding (k w))
    (fun w => (KubotaRankTwo.d ℂ (a w / d w) 1 * upperUnipotent (u w / a w)) * complexSU2Embedding (k w))
    (fun w => by simp only [map_mul, upper_projective])
  rw [he]
  change c.val * archMatrixInsertion F ζ hζ
    (((fun w => KubotaRankTwo.d ℂ (a w / d w) 1) * (fun w => upperUnipotent (u w / a w))) *
      (fun w => complexSU2Embedding (k w))) = _
  rw [map_mul, map_mul]
  rw [← mul_assoc, ← mul_assoc,
    ← (archMatrixInsertion_commutes_finite F ζ hζ (fun w => KubotaRankTwo.d ℂ (a w / d w) 1) c).eq,
    mul_assoc, mul_assoc, ← mul_assoc c.val,
    ← (archMatrixInsertion_commutes_finite F ζ hζ (fun w => upperUnipotent (u w / a w)) c).eq,
    mul_assoc, ← mul_assoc, archMatrixInsertion_diagonal, archMatrixInsertion_upper]
  exact (mul_assoc _ _ _).symm

end DedekindZetaZeroFree.SheetRescaling.ArchMatrixGeometry

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Induction.LocalSectionProductEvaluation
section







noncomputable section
open scoped Classical NumberField NNReal
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.KPActualReflectionData.LiteralProductEvaluator
open KPGlobalResidualConstruction KPCplxPrincipalSeriesCharts

variable {F : Type} [Field F] [NumberField F]
variable (A : SArithmeticData F)

def complexMatrix (w : NumberField.InfinitePlace F)
    (g : KPLocalCover.CubicGL2Raw F A.zeta12 A.primitive_zeta12 (Sum.inl w)) :
    KPCplxCharacterHaar.ComplexGL2 :=
  Matrix.GeneralLinearGroup.map
    (NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (KPHilbert.infinite_isComplex F A.zeta12 A.primitive_zeta12 w)).toRingHom g.g

end DedekindZetaZeroFree.KPActualReflectionData.LiteralProductEvaluator

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.CompactMatrixEvaluation
section






noncomputable section
open scoped Classical NumberField NNReal
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.KPActualReflectionData.LiteralProductPointBound
open KPGlobalResidualConstruction KPLiteralTensor KPCplxPrincipalSeriesCharts
open LiteralProductEvaluator

local instance : AddCommGroup harmonicPlus := Submodule.addCommGroup harmonicPlus
local instance : Module ℂ harmonicPlus := Submodule.module harmonicPlus
local instance : TopologicalSpace harmonicPlus := instTopologicalSpaceSubtype

theorem principalSeries_matrix_evaluation_joint (a : ℝ) :
    Continuous (fun p : PrincipalSeries a × KPCplxCharacterHaar.ComplexGL2 => p.1 p.2) := by
  have h := (KPCplxHarmonicExtraction.principalSeries_evaluation_continuous a 1).comp
    ((pi_continuous a).comp
      (((QuotientGroup.continuous_mk).comp continuous_snd).prodMk continuous_fst))
  exact h.congr (fun p => by change p.1 (1 * p.2) = p.1 p.2; rw [one_mul])

def compactMatrixEvaluation (a : ℝ) (K : Set KPCplxCharacterHaar.ComplexGL2)
    (hK : IsCompact K) : PrincipalSeries a →ₗ[ℂ] C(K, ℂ) where
  toFun f := ⟨fun k => f k.val,
    ((principalSeries_matrix_evaluation_joint a).comp
      (continuous_const.prodMk continuous_subtype_val))⟩
  map_add' := by intros; ext k; rfl
  map_smul' := by intros; ext k; rfl

theorem compactMatrixEvaluation_continuous (a : ℝ)
    (K : Set KPCplxCharacterHaar.ComplexGL2) (hK : IsCompact K) :
    Continuous (compactMatrixEvaluation a K hK) := by
  exact ContinuousMap.continuous_of_continuous_uncurry _
    ((principalSeries_matrix_evaluation_joint a).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))

end DedekindZetaZeroFree.KPActualReflectionData.LiteralProductPointBound

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Kubota.Cusps.FiniteKernelLevel
section









noncomputable section
open scoped Classical NumberField Topology MatrixGroups
open NumberField

namespace DedekindZetaZeroFree.KPContinuation.ChamberOutgoingSource

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open KPMsResidualTailRestoration.SharpConstantTerm.FiberStability

private theorem finiteBase_finiteRoot_principal (r : F) : KPCuspGenuineMonodromy.finiteBase F ζ hζ
 (finiteRoot F ζ hζ (algebraMap F (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F) r)) =
 KPFiniteComponents.diagonal F (KPChamberBruhatTwoCells.rationalUnipotent F r) := by
 let x := finiteParameter F (algebraMap F (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F) r)
 change Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map (RingHom.snd _ _)
   (KPAdelicCoverRestrictedProduct.projection F ζ hζ (KPRationalAdelicSplitting.N F ζ hζ x))) = _
 rw [KPFiniteComponents.diagonal, KPChamberBruhatTwoCells.rationalUnipotent,
   Matrix.ProjGenLinGroup.map_mk]
 congr 1
 apply Units.ext
 apply Matrix.ext
 intro i j
 apply Subtype.ext
 funext q
 have h := congrArg (fun M : KPLocalCover.LocalGL2 F (Sum.inr q) => M i j)
   (KPRationalAdelicSplitting.projection_N F ζ hζ x (Sum.inr q))
 convert h using 1
 · rfl
 · fin_cases i <;> fin_cases j <;> rfl
private theorem rationalUnipotent_fixes_infinity (r : F) : KPChamberBruhatTwoCells.rationalUnipotent F r • KPCuspArithmetic.infinity F = KPCuspArithmetic.infinity F := by
 unfold KPChamberBruhatTwoCells.rationalUnipotent KPCuspArithmetic.infinity
 rw [Projectivization.PGL.mk_smul_mk]
 congr 1
 ext i
 fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
variable (a : KPContFlatCuspIncomingEvaluation.Cusps F ζ hζ C R P H U)

open KPContFlatCuspIncomingEvaluation

private theorem rational_parameter_mem_actual_parabolic (r:F)
 (hr : (finiteRepresentative F ζ hζ C R P H U a 1)⁻¹ *
 finiteRoot F ζ hζ (algebraMap F (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F) r) *
 finiteRepresentative F ζ hζ C R P H U a 1 ∈ (atlasLevel F ζ hζ C R P H U).toOpenSubgroup) :
 r ∈ (parabolic F ζ hζ C R P H U a).L := by
 let σ := sigma F ζ hζ C R P H U a
 let γ := σ * KPChamberBruhatTwoCells.rationalUnipotent F r * σ⁻¹
 let g := (atlas F ζ hζ C R P H U).representative a.1
 let u := (finiteRepresentative F ζ hζ C R P H U a 1)⁻¹ *
   finiteRoot F ζ hζ (algebraMap F (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F) r) *
   finiteRepresentative F ζ hζ C R P H U a 1
 have hdiag (δ : KPCuspArithmetic.PGL2 F) :
     KPCuspGenuineMonodromy.finiteBase F ζ hζ (KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ δ) =
       KPFiniteComponents.diagonal F δ :=
   DFunLike.congr_fun (KPCuspGenuineMonodromy.finite_cover_exact F ζ hζ).2.2.2.1 δ
 have hc : finiteRepresentative F ζ hζ C R P H U a 1 =
   (KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ σ)⁻¹ * g := by
   simp [finiteRepresentative, σ, g, map_inv]
 have hγ : γ ∈ component F ζ hζ C R P H U a := by
   change KPFiniteComponents.diagonal F γ ∈
     (((atlasLevel F ζ hζ C R P H U).toOpenSubgroup.toSubgroup.map (KPCuspGenuineMonodromy.finiteBase F ζ hζ)).map
       (MulAut.conj (KPCuspGenuineMonodromy.finiteBase F ζ hζ g)).toMonoidHom)
   refine ⟨KPCuspGenuineMonodromy.finiteBase F ζ hζ u, ⟨u, hr, rfl⟩, ?_⟩
   change KPCuspGenuineMonodromy.finiteBase F ζ hζ g * KPCuspGenuineMonodromy.finiteBase F ζ hζ u *
      (KPCuspGenuineMonodromy.finiteBase F ζ hζ g)⁻¹ = _
   dsimp [u, γ]
   rw [hc]
   simp only [map_mul, map_inv, hdiag, finiteBase_finiteRoot_principal]
   group
 have hq : γ ∈ MulAction.stabilizer (KPCuspArithmetic.PGL2 F)
   (((atlas F ζ hζ C R P H U).cuspAtlas a.1).cusp a.2) := by
   change γ • _ = _
   rw [← ((atlas F ζ hζ C R P H U).cuspAtlas a.1).representative_formula a.2]
   change (σ * KPChamberBruhatTwoCells.rationalUnipotent F r * σ⁻¹) • (σ • KPCuspArithmetic.infinity F) = σ • KPCuspArithmetic.infinity F
   rw [mul_smul, mul_smul, inv_smul_smul, rationalUnipotent_fixes_infinity]
 apply mem_parabolicL_of_rationalUnipotent_mem
 change KPChamberBruhatTwoCells.rationalUnipotent F r ∈
   (component F ζ hζ C R P H U a ⊓ MulAction.stabilizer (KPCuspArithmetic.PGL2 F)
      (((atlas F ζ hζ C R P H U).cuspAtlas a.1).cusp a.2)).map (MulAut.conj σ⁻¹).toMonoidHom
 refine ⟨γ, ⟨hγ,hq⟩, ?_⟩
 simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply, inv_inv]
 dsimp [γ]
 group

theorem actual_cusp_finite_kernel_level :
    ∃ K : AddSubgroup (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F),
      IsCompact (K : Set (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F)) ∧
      IsOpen (K : Set (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F)) ∧
      (∀ x : IsDedekindDomain.FiniteAdeleRing (𝓞 F) F, x ∈ K →
        (KPContFlatCuspIncomingEvaluation.finiteRepresentative F ζ hζ C R P H U a 1)⁻¹ *
          KPMsResidualTailRestoration.SharpConstantTerm.FiberStability.finiteRoot F ζ hζ x *
          KPContFlatCuspIncomingEvaluation.finiteRepresentative F ζ hζ C R P H U a 1 ∈
            (KPContFlatCuspIncomingEvaluation.atlasLevel F ζ hζ C R P H U).toOpenSubgroup) ∧
      (∀ r : F, algebraMap F (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F) r ∈ K →
        r ∈ KPCuspGenuineMonodromy.kernelLattice
          (KPContFlatCuspIncomingEvaluation.stabilizer F ζ hζ C R P H U a)
          (KPContFlatCuspIncomingEvaluation.parabolic F ζ hζ C R P H U a)
          (KPContFlatCuspIncomingEvaluation.rho F ζ hζ C R P H U a)) := by
  obtain ⟨K₀, hc₀, ho₀, hroot₀⟩ := small_conjugated_finite_root_level F ζ hζ
    (atlasLevel F ζ hζ C R P H U) (finiteRepresentative F ζ hζ C R P H U a 1)
  obtain ⟨hc, ho, hle, hdivide⟩ := triple_finite_level F K₀ hc₀ ho₀
  refine ⟨K₀.map (nsmulAddMonoidHom 3), hc, ho, ?_, ?_⟩
  · intro x hx
    exact hroot₀ x (hle hx)
  · intro r hr
    obtain ⟨r₀, hr₀, he⟩ := hdivide r hr
    have hL : r₀ ∈ (parabolic F ζ hζ C R P H U a).L :=
      rational_parameter_mem_actual_parabolic F ζ hζ C R P H U a r₀
        (hroot₀ _ hr₀)
    rw [← he]
    exact triple_mem_kernelLattice _ _ _ ⟨r₀, hL⟩

end DedekindZetaZeroFree.KPContinuation.ChamberOutgoingSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.ConstantTerms.UnipotentOrbit.ArchimedeanCoordinates
section








noncomputable section
open scoped Classical NumberField Topology
open NumberField
namespace DedekindZetaZeroFree.KPContinuation.ChamberOutgoingSource
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open KPContFlatCuspIncomingEvaluation
open KPMsResidualTailRestoration.SharpConstantTerm.FiberStability
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
variable (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
variable (f : ℂ → S) (hι : Function.Injective ι)
variable (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
variable (s : ℂ) (hs : s ∈ KPContActualChamberNormalSeries.V)
variable (a : Cusps F ζ hζ C R P H U) (t : ℝ) (b : KPCuspCharts.Shape F) (ε : rootsOfUnity 3 F)
include hι hf hs in

theorem actual_arch_root_orbit_coordinate (x : InfiniteAdeleRing F) :
 KPContActualChamberNormalSeries.E F ζ hζ U ι f s
   (KPGlobalTorusFunctionData.N F ζ hζ (x,0) * localGroup F ζ hζ C R P H U a t 0 b ε) =
 KPContActualChamberNormalSeries.E F ζ hζ U ι f s
   (localGroup F ζ hζ C R P H U a t
     (mixedToHorizontal F (InfiniteAdeleRing.ringEquiv_mixedSpace F x)) b ε) := by
 obtain ⟨e,he,-,-⟩ := KPContActualChamberNormalSeries.descent_series F ζ hζ C R P H U ι f hι hf
 rw [root_arch_insertion, localGroup, localGroup, ← mul_assoc,
   ← (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.1]
 rw [← he s hs, ← he s hs, KPContSectorScalarLineAlgebra.group_lift_formula,
   KPContSectorScalarLineAlgebra.group_lift_formula]
 congr 2
 rw [archBasepoint_mul, KPContSectorArchSphericalFibers.archBasepoint_iwasawaSection,
   KPContSectorArchSphericalFibers.archBasepoint_iwasawaSection]
 apply congrArg _
 apply Prod.ext
 · funext i
   change KPArch.action (Matrix.ProjGenLinGroup.mk (KubotaRankTwo.n ℂ _)).out _ = _
   rw [projective_action_mk, upper_root_action]
   apply Prod.ext
   · change 0 + complexParameter F ζ hζ x (KPCusp.complexPlace F i) = _
     rw [zero_add]
     rfl
   · rfl
 · rfl
end DedekindZetaZeroFree.KPContinuation.ChamberOutgoingSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.ConstantTerms.UnipotentOrbit.AdelicDescent
section







noncomputable section
open scoped Classical NumberField Topology
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.KPContinuation.ChamberOutgoingSource
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open KPContFlatCuspIncomingEvaluation
open KPMsResidualTailRestoration.SharpConstantTerm.FiberStability
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
variable (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
variable (f : ℂ → S) (hι : Function.Injective ι)
variable (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
variable (s : ℂ) (hs : s ∈ KPContActualChamberNormalSeries.V)
variable (g : KPGlobalTorusFunctionData.G F ζ hζ)
include hι hf hs in
theorem actual_upper_orbit_rational (r:F) (x:KPGlobalTorusFunctionData.Adeles F) :
 KPContActualChamberNormalSeries.E F ζ hζ U ι f s (KPGlobalTorusFunctionData.N F ζ hζ (algebraMap F _ r + x) * g) =
 KPContActualChamberNormalSeries.E F ζ hζ U ι f s (KPGlobalTorusFunctionData.N F ζ hζ x * g) := by
 rw [KPGlobalTorusFunctionData.N_add, mul_assoc]
 have hn : KPGlobalTorusFunctionData.N F ζ hζ (algebraMap F _ r) =
   KPContFlatRationalCosetCovariance.matrixRationalHom F ζ hζ (KPChamberBruhatTwoCells.rationalUnipotent F r) := by
   change KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ (KPRationalAdelicSplitting.N F ζ hζ (algebraMap F _ r)) = _
   rw [KPRationalAdelicSplitting.N_rational]
   rfl
 rw [hn, (KPContActualChamberNormalSeries.covariance F ζ hζ U ι f hι hf s hs).1]
include hι hf hs in
theorem actual_upper_orbit_mk (x:KPGlobalTorusFunctionData.Adeles F) :
 KPContActualChamberNormalSeries.E F ζ hζ U ι f s (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out (QuotientAddGroup.mk x : KPCompactFourier.AdditiveQuotient F)) * g) =
 KPContActualChamberNormalSeries.E F ζ hζ U ι f s (KPGlobalTorusFunctionData.N F ζ hζ x * g) := by
 obtain ⟨r,hr⟩ := QuotientAddGroup.mk_out_eq_add (AdeleRing.principalSubgroup (𝓞 F) F) x
 obtain ⟨r0,hr0⟩ := r.property
 rw [hr, ← hr0, add_comm]
 exact actual_upper_orbit_rational F ζ hζ U ι f hι hf s hs g r0 x
include hι hf hs in

theorem actual_upper_orbit_continuous : Continuous (fun q : KPCompactFourier.AdditiveQuotient F =>
 KPContActualChamberNormalSeries.E F ζ hζ U ι f s (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out q) * g)) := by
 apply (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr
 change Continuous (fun x : KPGlobalTorusFunctionData.Adeles F =>
   KPContActualChamberNormalSeries.E F ζ hζ U ι f s (KPGlobalTorusFunctionData.N F ζ hζ
     (Quotient.out (QuotientAddGroup.mk x : KPCompactFourier.AdditiveQuotient F)) * g))
 simp_rw [actual_upper_orbit_mk F ζ hζ U ι f hι hf s hs g]
 exact (KPContActualChamberNormalSeries.smooth F ζ hζ U ι f hι hf s hs).1.comp
   ((KPWildIndependentGenericity.NonzeroPeriod.actual_upper_root_continuous F ζ hζ).mul continuous_const)
end DedekindZetaZeroFree.KPContinuation.ChamberOutgoingSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.ConstantTerms.UnipotentOrbit.FiniteRootInvariance
section






noncomputable section
open scoped Classical NumberField Topology
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.KPContinuation.ChamberOutgoingSource
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open KPContFlatCuspIncomingEvaluation
open KPMsResidualTailRestoration.SharpConstantTerm.FiberStability
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
variable (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
variable (f : ℂ → S) (hι : Function.Injective ι)
variable (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
variable (s : ℂ) (hs : s ∈ KPContActualChamberNormalSeries.V)
variable (a : Cusps F ζ hζ C R P H U) (t : ℝ) (b : KPCuspCharts.Shape F) (ε : rootsOfUnity 3 F)
include hι hf hs in

theorem actual_upper_orbit_finite_root_invariant (z : IsDedekindDomain.FiniteAdeleRing (𝓞 F) F)
 (hz : (finiteRepresentative F ζ hζ C R P H U a 1)⁻¹ * finiteRoot F ζ hζ z *
   finiteRepresentative F ζ hζ C R P H U a 1 ∈ (atlasLevel F ζ hζ C R P H U).toOpenSubgroup)
 (x : KPGlobalTorusFunctionData.Adeles F) :
 KPContActualChamberNormalSeries.E F ζ hζ U ι f s
   (KPGlobalTorusFunctionData.N F ζ hζ (x + finiteParameter F z) * localGroup F ζ hζ C R P H U a t 0 b ε) =
 KPContActualChamberNormalSeries.E F ζ hζ U ι f s
   (KPGlobalTorusFunctionData.N F ζ hζ x * localGroup F ζ hζ C R P H U a t 0 b ε) := by
 let c := finiteRepresentative F ζ hζ C R P H U a 1
 let u := c⁻¹ * finiteRoot F ζ hζ z * c
 have hcε : finiteRepresentative F ζ hζ C R P H U a ε = KPCuspGenuineMonodromy.central F ζ hζ ε * c := by
   simp [c,finiteRepresentative,mul_assoc]
 have hcomm : Commute (KPCuspGenuineMonodromy.central F ζ hζ ε) (finiteRoot F ζ hζ z) := by
   apply Commute.symm
   change finiteRoot F ζ hζ z * KPCuspGenuineMonodromy.central F ζ hζ ε =
     KPCuspGenuineMonodromy.central F ζ hζ ε * finiteRoot F ζ hζ z
   apply Subtype.ext
   exact Subgroup.mem_center_iff.mp
     (KPAdelicCoverRestrictedProduct.pglCentralInjection_central F ζ hζ ⟨ε,rfl⟩) _
 have hcu : finiteRoot F ζ hζ z * finiteRepresentative F ζ hζ C R P H U a ε =
   finiteRepresentative F ζ hζ C R P H U a ε * u := by
   rw [hcε]
   dsimp [u]
   rw [← mul_assoc,hcomm.symm.eq]
   group
 have hu : u.val ∈ KPGlobalTorusFunctionData.globalLevel F ζ hζ U := by
   rw [EisensteinSmoothGerms.ScalarSource.level_matching F ζ hζ U]
   exact ⟨u,hz,rfl⟩
 have hg : KPGlobalTorusFunctionData.N F ζ hζ (finiteParameter F z) * localGroup F ζ hζ C R P H U a t 0 b ε =
    localGroup F ζ hζ C R P H U a t 0 b ε * u.val := by
   unfold localGroup
   change (finiteRoot F ζ hζ z).val * (_ * _) = _
   rw [← mul_assoc, (insertion_commutes_cover F ζ hζ _ (finiteRoot F ζ hζ z)).symm.eq,mul_assoc]
   rw [show (finiteRoot F ζ hζ z).val * (finiteRepresentative F ζ hζ C R P H U a ε).val =
      (finiteRepresentative F ζ hζ C R P H U a ε).val * u.val from congrArg Subtype.val hcu]
   simp [mul_assoc]
 rw [KPGlobalTorusFunctionData.N_add,mul_assoc,hg,← mul_assoc]
 exact (KPContActualChamberNormalSeries.covariance F ζ hζ U ι f hι hf s hs).2.2.1 _ ⟨u.val,hu⟩
end DedekindZetaZeroFree.KPContinuation.ChamberOutgoingSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.ConstantTerms.KernelTorus.AdelicPeriodIdentity
section







noncomputable section
open scoped Classical NumberField Topology
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.KPContinuation.ChamberOutgoingSource
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
open KPContFlatCuspIncomingEvaluation
open KPMsResidualTailRestoration.SharpConstantTerm.FiberStability
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
variable (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
variable (f : ℂ → S) (hι : Function.Injective ι)
variable (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
variable (s : ℂ) (hs : s ∈ KPContActualChamberNormalSeries.V)
variable (a : Cusps F ζ hζ C R P H U) (t : ℝ) (b : KPCuspCharts.Shape F)
include hι hf hs in
private theorem kernel_period_sheet_eq (ε : rootsOfUnity 3 F) :
 (∫ z : KernelTorus F ζ hζ C R P H U a,
   KPContActualChamberNormalSeries.E F ζ hζ U ι f s (cuspGroup F ζ hζ C R P H U a t (Quotient.out z) b ε)
   ∂KPContActualChamberOutgoingAdapter.fiberMeasure F ζ hζ C R P H U a) =
 (∫ q : KPCompactFourier.AdditiveQuotient F,
   KPContActualChamberNormalSeries.E F ζ hζ U ι f s
     (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out q) * localGroup F ζ hζ C R P H U a t 0 b ε)
   ∂KPWildKernelUpperBound.quotientHaar F) := by
 obtain ⟨K,hc,ho,hroot,hkernel⟩ := actual_cusp_finite_kernel_level F ζ hζ C R P H U a
 let g := localGroup F ζ hζ C R P H U a t 0 b ε
 let G : KPCompactFourier.AdditiveQuotient F → ℂ := fun q =>
   KPContActualChamberNormalSeries.E F ζ hζ U ι f s (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out q) * g)
 have hG : Continuous G := actual_upper_orbit_continuous F ζ hζ U ι f hι hf s hs g
 have hinv : ∀q h, h ∈ finiteLevelImage K → G (q + h) = G q := by
   intro q h hh
   obtain ⟨z,hz,rfl⟩ := hh
   induction q using Quotient.inductionOn with | h x =>
     change G (QuotientAddGroup.mk x + QuotientAddGroup.mk (finiteParameter F z)) = G (QuotientAddGroup.mk x)
     rw [← QuotientAddGroup.mk_add]
     dsimp only [G]
     rw [actual_upper_orbit_mk F ζ hζ U ι f hι hf s hs g,
       actual_upper_orbit_mk F ζ hζ U ι f hι hf s hs g]
     exact actual_upper_orbit_finite_root_invariant F ζ hζ C R P H U ι f hι hf s hs a t b ε z (hroot z hz) x
 letI := KPAdditiveHaar.finiteMeasure_isAddHaarMeasure F
 obtain ⟨D,hD,hfd⟩ := additiveProductHaar_exists_fundamentalDomain F (KPAdditiveHaar.finiteMeasure F)
 have hnorm : KPAdditiveHaar.finiteMeasure F (integralFiniteAdeles F : Set _) =
   ENNReal.ofReal (1 / Real.sqrt |(NumberField.discr F : ℝ)|) :=
   (KPAdditiveHaar.finiteMeasure_integral_mass F).trans (KPAdditiveHaar.finiteMass_eq_discriminant F).1
 obtain ⟨GK,hGK,hformula,hint⟩ := finiteLevel_quotient_integral_torus_probability F
   (KPAdditiveHaar.finiteMeasure F) hnorm D hD hfd K hc ho G hG hinv
 obtain ⟨ν,hν,hprob⟩ := finiteLevel_torus_exists_haar_probability K hc ho
 letI := hν
 letI := hprob
 have hQ : additiveQuotientMeasureFromDomain F (KPAdditiveHaar.finiteMeasure F) D =
   KPWildKernelUpperBound.quotientHaar F := by
   obtain ⟨hhaar,hp,-⟩ := additiveQuotientMeasureFromDomain_haar_probability F (KPAdditiveHaar.finiteMeasure F) hnorm D hD hfd
   letI := hhaar
   letI := hp
   exact Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure _ _
 have hGI : (∫q, G q ∂KPWildKernelUpperBound.quotientHaar F) = ∫x,GK x ∂ν := by
   rw [← hQ]
   exact hint ν hν hprob
 let L := KPCuspGenuineMonodromy.kernelLattice (stabilizer F ζ hζ C R P H U a)
   (parabolic F ζ hζ C R P H U a) (rho F ζ hζ C R P H U a)
 have hle := finiteLevelLattice_le_horizontal_of_rational_kernel F K L hkernel
 let p := mixedHorizontalQuotientMap F K L hle
 let φ : KernelTorus F ζ hζ C R P H U a → ℂ := fun z =>
   KPContActualChamberNormalSeries.E F ζ hζ U ι f s (cuspGroup F ζ hζ C R P H U a t (Quotient.out z) b ε)
 have hφ : Continuous φ := by
   simpa only [φ, KPContActualChamberCasimirJets.cuspSheet, KPContActualChamberCasimirJets.jet,
     iteratedDerivWithin_zero] using
     KPContinuation.ChamberModerateGrowth.actualCuspSheet_kernel_continuous F ζ hζ C R P H U ι hι f hf a s hs t b ε
 have heq : GK = φ ∘ p := by
   funext q
   induction q using Quotient.inductionOn with | h x =>
     rw [hformula]
     dsimp only [Function.comp_def,p]
     rw [mixedHorizontalQuotientMap_mk]
     dsimp only [G,φ,g]
     change KPContActualChamberNormalSeries.E F ζ hζ U ι f s
       (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out (QuotientAddGroup.mk
         (((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm x,0) : KPGlobalTorusFunctionData.Adeles F) : KPCompactFourier.AdditiveQuotient F)) *
         localGroup F ζ hζ C R P H U a t 0 b ε) = _
     rw [actual_upper_orbit_mk F ζ hζ U ι f hι hf s hs,
       actual_arch_root_orbit_coordinate F ζ hζ C R P H U ι f hι hf s hs]
     rw [RingEquiv.apply_symm_apply]
     rw [cuspGroup, (KPContActualChamberNormalSeries.covariance F ζ hζ U ι f hι hf s hs).1]
     have hrep := KPContinuation.ChamberModerateGrowth.actualCuspSheet_kernel_representative F ζ hζ C R P H U ι hι f hf a s hs t
       (Quotient.out (QuotientAddGroup.mk (mixedToHorizontal F x) : KernelTorus F ζ hζ C R P H U a))
       (mixedToHorizontal F x) b ε (Quotient.out_eq _)
     simpa only [KPContActualChamberCasimirJets.cuspSheet, KPContActualChamberCasimirJets.jet,
       iteratedDerivWithin_zero, cuspGroup,
       (KPContActualChamberNormalSeries.covariance F ζ hζ U ι f hι hf s hs).1] using hrep.symm
 rw [hGI,heq]
 have hm := actual_kernelTorus_probabilityHaar_transport F ζ hζ C R P H U a K hc ho hle ν
 letI := finiteLevelLattice_discrete K hc ho
 letI : DiscreteTopology (finiteLevelLattice K).toAddSubgroup := inferInstanceAs (DiscreteTopology (finiteLevelLattice K))
 letI : IsClosed ((finiteLevelLattice K).toAddSubgroup : Set (mixedEmbedding.mixedSpace F)) := AddSubgroup.isClosed_of_discrete
 letI : BorelSpace (mixedEmbedding.mixedSpace F ⧸ (finiteLevelLattice K).toAddSubgroup) := AddCosetSpace.borelSpace
 letI := KPContActualChamberOutgoingAdapter.kernelTorus_borelSpace F ζ hζ C R P H U a
 change (∫ z, φ z ∂KPContActualChamberOutgoingAdapter.fiberMeasure F ζ hζ C R P H U a) = ∫x, φ (p x) ∂ν
 rw [← hm]
 exact integral_map (mixedHorizontalQuotientMap_continuous F K L hle).measurable.aemeasurable hφ.measurable.aestronglyMeasurable

theorem actual_projected_kernel_period_eq
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
    (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
    (f : ℂ → S) (hι : Function.Injective ι)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    (s : ℂ) (hs : s ∈ KPContActualChamberNormalSeries.V)
    (a : KPContFlatCuspIncomingEvaluation.Cusps F ζ hζ C R P H U)
    (t : ℝ) (b : KPCuspCharts.Shape F) :
    KPContFlatCuspIncomingEvaluation.zeroProjection F ζ hζ C R P H U a
      (fun ε => ∫ z : KPContFlatCuspIncomingEvaluation.KernelTorus F ζ hζ C R P H U a,
        KPContActualChamberNormalSeries.E F ζ hζ U ι f s
          (KPContFlatCuspIncomingEvaluation.cuspGroup F ζ hζ C R P H U a
            t (Quotient.out z) b ε)
        ∂KPContActualChamberOutgoingAdapter.fiberMeasure F ζ hζ C R P H U a) =
    KPContFlatCuspIncomingEvaluation.zeroProjection F ζ hζ C R P H U a
      (fun ε => ∫ q : KPCompactFourier.AdditiveQuotient F,
        KPContActualChamberNormalSeries.E F ζ hζ U ι f s
          (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out q) *
            KPContFlatCuspIncomingEvaluation.localGroup F ζ hζ C R P H U a
              t 0 b ε)
        ∂KPWildKernelUpperBound.quotientHaar F) := by
  have heq := funext (kernel_period_sheet_eq F ζ hζ C R P H U ι f hι hf s hs a t b)
  rw [heq]

end DedekindZetaZeroFree.KPContinuation.ChamberOutgoingSource

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Torus.FiniteTensorPolarizationComparison
section







noncomputable section
open scoped NumberField Classical
open IsDedekindDomain

namespace DedekindZetaZeroFree
namespace KPGlobalResidualConstruction
namespace TorusCoreComparison

open KPGlobalTorusFiniteStages

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

theorem finiteTensorCore_lift_exists
    (P : KPGlobalTorusFiniteStages.CompatibleModelData F ζ hζ)
    (C : KPGlobalTorusFiniteStages.LocalFiberData F ζ hζ P) :
    ∃ φ : RestrictedTensorSimple.Core (KPGlobalTorusFiniteStages.LocalFiber F ζ hζ P C)
        (KPGlobalTorusFiniteStages.localReference F ζ hζ P C) C.exceptional →ₗ[ℂ]
        KPGlobalTorusFunctionData.TorusSmoothUnion F ζ hζ
          (KPGlobalTorusFiniteStages.productModel F ζ hζ P),
      Function.Injective φ ∧ φ.range = ⊤ ∧
      ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (hS : C.exceptional ⊆ S)
        (x : RestrictedTensorSimple.Stage
          (KPGlobalTorusFiniteStages.LocalFiber F ζ hζ P C) S),
        φ (RestrictedTensorSimple.stageInclusion
          (KPGlobalTorusFiniteStages.LocalFiber F ζ hζ P C)
          (KPGlobalTorusFiniteStages.localReference F ζ hζ P C) C.exceptional
          ⟨S, hS⟩ x) =
        KPGlobalTorusFiniteStages.finiteTensorRealization F ζ hζ P C S hS x := by
  let g : ∀ s : RestrictedTensorSimple.Level C.exceptional,
      RestrictedTensorSimple.Stage (KPGlobalTorusFiniteStages.LocalFiber F ζ hζ P C) s.1 →ₗ[ℂ]
        KPGlobalTorusFunctionData.TorusSmoothUnion F ζ hζ
          (KPGlobalTorusFiniteStages.productModel F ζ hζ P) :=
    fun s => KPGlobalTorusFiniteStages.finiteTensorRealization F ζ hζ P C s.1 s.2
  have Hg : ∀ i j (hij : i ≤ j) x,
      g j (RestrictedTensorSimple.transition (KPGlobalTorusFiniteStages.LocalFiber F ζ hζ P C)
        (KPGlobalTorusFiniteStages.localReference F ζ hζ P C) C.exceptional i j hij x) = g i x :=
    fun i j hij x => congrFun (congrArg DFunLike.coe
      (KPGlobalTorusFiniteStages.tensor_insertion_compatible F ζ hζ P C i.1 j.1 i.2 hij)) x
  refine ⟨Module.DirectLimit.lift ℂ (RestrictedTensorSimple.Level C.exceptional)
    (fun s : RestrictedTensorSimple.Level C.exceptional =>
      RestrictedTensorSimple.Stage (KPGlobalTorusFiniteStages.LocalFiber F ζ hζ P C) s.1)
    (RestrictedTensorSimple.transition (KPGlobalTorusFiniteStages.LocalFiber F ζ hζ P C)
      (KPGlobalTorusFiniteStages.localReference F ζ hζ P C) C.exceptional) g Hg, ?_, ?_, ?_⟩
  · exact Module.DirectLimit.lift_injective (g := g) (Hg := Hg) (fun s =>
      KPGlobalTorusFiniteStages.finiteTensorRealization_injective F ζ hζ P C s.1 s.2)
  · rw [LinearMap.range_eq_top]
    intro f
    obtain ⟨S, hS, x, hx⟩ :=
      KPGlobalTorusFiniteStages.product_core_finite_modifications F ζ hζ P C f
    refine ⟨RestrictedTensorSimple.stageInclusion _ _ _ ⟨S, hS⟩ x, ?_⟩
    simp only [RestrictedTensorSimple.stageInclusion]
    rw [Module.DirectLimit.lift_of]
    exact hx
  · intro S hS x
    simp only [RestrictedTensorSimple.stageInclusion]
    rw [Module.DirectLimit.lift_of]

attribute [local instance] KPGlobalTorusPeriodizationInverse.modelTopology

end TorusCoreComparison
end KPGlobalResidualConstruction
end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.Convolution.CompactAveragedKernels
section









noncomputable section

namespace DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel

open MeasureTheory Filter Set Topology
open scoped NumberField Classical Topology Matrix.Norms.Elementwise

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

open _root_.DedekindZetaZeroFree.RepresentationTheory.ArchFiniteSplitting renaming projective_t2 → projective_t2
local instance : T2Space (Matrix.ProjGenLinGroup (Fin 2) ℂ) := projective_t2

local instance : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) ℂ) := by
  change LocallyCompactSpace (Fin 2 → Fin 2 → ℂ)
  infer_instance

local instance : LocallyCompactSpace (Matrix.ProjGenLinGroup (Fin 2) ℂ) := by
  change LocallyCompactSpace (Matrix.GeneralLinearGroup (Fin 2) ℂ ⧸ Subgroup.center _)
  infer_instance
local instance : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℂ) := by
  change SecondCountableTopology (Fin 2 → Fin 2 → ℂ)
  infer_instance
local instance : SecondCountableTopology ((Matrix (Fin 2) (Fin 2) ℂ)ᵐᵒᵖ) :=
  MulOpposite.opHomeomorph.symm.secondCountableTopology
local instance : SecondCountableTopology (Matrix.GeneralLinearGroup (Fin 2) ℂ) :=
  Units.isEmbedding_embedProduct.secondCountableTopology
local instance : SecondCountableTopology (Matrix.ProjGenLinGroup (Fin 2) ℂ) := by
  change SecondCountableTopology (Matrix.GeneralLinearGroup (Fin 2) ℂ ⧸ Subgroup.center _)
  infer_instance
local instance : LocallyCompactSpace (L F) :=
  @Pi.locallyCompactSpace_of_finite (NumberField.InfinitePlace F)
    (fun _ => Matrix.ProjGenLinGroup (Fin 2) ℂ) (fun _ => inferInstance)
    (fun _ => inferInstance) inferInstance
local instance : T2Space (L F) :=
  @Pi.t2Space (NumberField.InfinitePlace F)
    (fun _ => Matrix.ProjGenLinGroup (Fin 2) ℂ) (fun _ => inferInstance)
    (fun _ => inferInstance)
local instance : SecondCountableTopology (L F) :=
  @TopologicalSpace.instSecondCountableTopologyForallOfCountable (NumberField.InfinitePlace F)
    (fun _ => Matrix.ProjGenLinGroup (Fin 2) ℂ) inferInstance
    (fun _ => inferInstance) (fun _ => inferInstance)

open _root_.DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel renaming averaged_kernel_smooth → averaged_kernel_smooth

open _root_.DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel renaming averaged_support_subset → averaged_support_subset
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel renaming averaged_hasCompactSupport → averaged_hasCompactSupport
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel renaming averaged_continuous → averaged_continuous
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel renaming conjugation_saturation_shrinks → conjugation_saturation_shrinks
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel renaming averaged_integrable_parameter → averaged_integrable_parameter
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel renaming averaged_conjugation_invariant → averaged_conjugation_invariant
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel renaming averaged_mass → averaged_mass

def kappa (D : KPMsRationalCompactCrossPairing.Iwasawa F ζ hζ)
    (μL : Measure (L F)) (μK : Measure D.K)
    (b : ContDiffBump (e0 F)) (a : L F) : ℝ :=
  ∫ k : D.K, eta F μL b
    ((PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ k.val)⁻¹ * a *
      PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ k.val) ∂μK

theorem actual_compact_averaged_kernels
    (F : Type) [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (D : KPMsRationalCompactCrossPairing.Iwasawa F ζ hζ)
    (μL : Measure (L F)) [μL.IsHaarMeasure]
    (μK : Measure D.K) [μK.IsHaarMeasure] [IsProbabilityMeasure μK]
    (b : ℕ → ContDiffBump (e0 F)) (hb : BumpSequence F μL b) :
  (∀ k : D.K, Measure.map
    (fun a : L F =>
      (PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ k.val)⁻¹ * a *
        PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ k.val) μL = μL) ∧
  (∀ m a, Integrable (fun k : D.K => eta F μL (b m)
    ((PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ k.val)⁻¹ * a *
      PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ k.val)) μK) ∧
  (∀ m, Continuous (kappa F ζ hζ D μL μK (b m)) ∧
    KernelSmooth F (kappa F ζ hζ D μL μK (b m)) ∧
    HasCompactSupport (kappa F ζ hζ D μL μK (b m)) ∧
    (∀ a, 0 ≤ kappa F ζ hζ D μL μK (b m) a) ∧
    (∫ a, kappa F ζ hζ D μL μK (b m) a ∂μL) = 1 ∧
    (∀ (k : D.K) (a : L F), kappa F ζ hζ D μL μK (b m)
      ((PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ k.val)⁻¹ * a *
        PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ k.val) =
      kappa F ζ hζ D μL μK (b m) a)) ∧
  (∀ O ∈ 𝓝 (1 : L F), ∀ᶠ m in atTop,
    tsupport (kappa F ζ hζ D μL μK (b m)) ⊆ O) := by
  letI : CompactSpace D.K := isCompact_iff_compactSpace.mp D.compact
  letI : T2Space (G F ζ hζ) := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).1
  letI : IsTopologicalGroup (G F ζ hζ) :=
    (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).2.2
  let π : D.K →* L F :=
    (PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ).comp D.K.subtype
  have hπ : Continuous π :=
    (RepresentationTheory.ArchFiniteSplitting.splitting_maps_continuous F ζ hζ).2.comp continuous_subtype_val
  have hmap : ∀ k : D.K, Measure.map (fun a : L F => (π k)⁻¹ * a * π k) μL = μL :=
    CompactHaar.map_conjugation_compact π hπ μL
  refine ⟨hmap, ?_, ?_, ?_⟩
  · intro m a
    exact averaged_integrable_parameter π hπ μK (hb.2.2.2.1 m).1 a
  · intro m
    obtain ⟨hc, hd, hs, hn, hi⟩ := hb.2.2.2.1 m
    refine ⟨averaged_continuous π hπ μK hc, ?_,
      averaged_hasCompactSupport π hπ μK hs, ?_, ?_, ?_⟩
    · exact averaged_kernel_smooth F μK π hπ (eta F μL (b m)) hd
    · intro a
      exact integral_nonneg (fun k => hn _)
    · change (∫ a, (∫ k, eta F μL (b m) ((π k)⁻¹ * a * π k) ∂μK) ∂μL) = 1
      rw [averaged_mass π hπ μL μK hmap hc hs, hi]
    · intro k a
      exact averaged_conjugation_invariant π μK (eta F μL (b m)) k a
  · intro O hO
    obtain ⟨U, hU, hsat⟩ := conjugation_saturation_shrinks π hπ hO
    filter_upwards [hb.2.2.2.2 U hU] with m hm
    intro a ha
    obtain ⟨⟨k, x⟩, hx, rfl⟩ :=
      averaged_support_subset π hπ μK (hb.2.2.2.1 m).2.2.1 ha
    exact hsat k x (hm hx.2)

end DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.RightConvolution.PointwiseApproximation
section








noncomputable section
namespace DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel
open MeasureTheory Filter Set Topology
open scoped NumberField Classical Topology Matrix.Norms.Elementwise

open _root_.DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel renaming pgl_locallyCompact → pgl_locallyCompact
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel renaming pgl_secondCountable → pgl_secondCountable

private theorem integrable_compact_weight
    {A : Type*} [TopologicalSpace A] [MeasurableSpace A] [OpensMeasurableSpace A]
    (μ : Measure A) [IsFiniteMeasureOnCompacts μ]
    (k : A → ℝ) (f : A → ℂ) (hk : Continuous k)
    (hs : HasCompactSupport k) (hf : Continuous f) :
    Integrable (fun a => (k a : ℂ) * f a) μ := by
  have hc : Continuous (fun a => (k a : ℂ) * f a) :=
    (Complex.continuous_ofReal.comp hk).mul hf
  have hcs : HasCompactSupport (fun a => (k a : ℂ)) :=
    hs.comp_left Complex.ofReal_zero
  have hprod : HasCompactSupport (fun a => (k a : ℂ) * f a) :=
    HasCompactSupport.mul_right (f := fun a => (k a : ℂ)) (f' := f) hcs
  exact hc.integrable_of_hasCompactSupport hprod

private theorem compact_weight_error_le
    {A : Type*} [TopologicalSpace A] [MeasurableSpace A] [OpensMeasurableSpace A]
    (μ : Measure A) [IsFiniteMeasureOnCompacts μ]
    (k : A → ℝ) (f : A → ℂ) (hk : Continuous k)
    (hs : HasCompactSupport k) (hf : Continuous f)
    (hn : ∀ a, 0 ≤ k a) (hm : (∫ a, k a ∂μ) = 1)
    (c : ℂ) (ε : ℝ) (_hε : 0 ≤ ε)
    (hbound : ∀ a ∈ tsupport k, ‖f a - c‖ ≤ ε) :
    ‖(∫ a, (k a : ℂ) * f a ∂μ) - c‖ ≤ ε := by
  have hki := hk.integrable_of_hasCompactSupport hs (μ := μ)
  have hfi := integrable_compact_weight μ k f hk hs hf
  have hci := integrable_compact_weight μ k (fun _ => c) hk hs continuous_const
  have hmass : (∫ a, (k a : ℂ) * c ∂μ) = c := by
    rw [integral_mul_const, integral_complex_ofReal, hm]
    simp
  rw [← hmass, ← integral_sub hfi hci]
  have hb : ∀ a, ‖(k a : ℂ) * f a - (k a : ℂ) * c‖ ≤ k a * ε := by
    intro a
    by_cases ha : a ∈ tsupport k
    · rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hn a)]
      exact mul_le_mul_of_nonneg_left (hbound a ha) (hn a)
    · rw [image_eq_zero_of_notMem_tsupport ha]
      simp
  apply (norm_integral_le_of_norm_le (hki.mul_const ε) (Eventually.of_forall hb)).trans_eq
  rw [integral_mul_const, hm, one_mul]

private theorem compact_weights_tendsto
    {A : Type*} [TopologicalSpace A] [MeasurableSpace A] [OpensMeasurableSpace A]
    (μ : Measure A) [IsFiniteMeasureOnCompacts μ]
    (k : ℕ → A → ℝ) (f : A → ℂ) (x : A)
    (hk : ∀ m, Continuous (k m)) (hs : ∀ m, HasCompactSupport (k m))
    (hn : ∀ m a, 0 ≤ k m a) (hm : ∀ m, (∫ a, k m a ∂μ) = 1)
    (hshrink : ∀ O ∈ 𝓝 x, ∀ᶠ m in atTop, tsupport (k m) ⊆ O)
    (hf : Continuous f) :
    Tendsto (fun m => ∫ a, (k m a : ℂ) * f a ∂μ) atTop (𝓝 (f x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ho : {a | ‖f a - f x‖ < ε / 2} ∈ 𝓝 x := by
    have h := (hf.continuousAt.tendsto : Tendsto f (𝓝 x) (𝓝 (f x)))
    have hpre : f ⁻¹' Metric.ball (f x) (ε / 2) ∈ 𝓝 x :=
      h (Metric.ball_mem_nhds (f x) (half_pos hε))
    simpa only [Metric.ball, dist_eq_norm, Set.preimage_ofPred_eq] using hpre
  filter_upwards [hshrink _ ho] with m hsub
  rw [dist_eq_norm]
  exact lt_of_le_of_lt
    (compact_weight_error_le μ (k m) f (hk m) (hs m) hf (hn m) (hm m)
      (f x) (ε / 2) (half_pos hε).le (fun a ha => (hsub ha).le))
    (half_lt_self hε)

theorem actual_kernel_pointwise_approximation
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (D : KPMsRationalCompactCrossPairing.Iwasawa F ζ hζ)
    (μL : Measure (L F)) [μL.IsHaarMeasure]
    (μK : Measure D.K) [μK.IsHaarMeasure] [IsProbabilityMeasure μK]
    (b : ℕ → ContDiffBump (e0 F)) (hb : BumpSequence F μL b)
    (v : G F ζ hζ → ℂ) (hv : Continuous v) (g : G F ζ hζ) :
    Tendsto (fun m => ∫ a : L F, (kappa F ζ hζ D μL μK (b m) a : ℂ) *
      v (g * PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ a) ∂μL)
      atTop (𝓝 (v g)) := by
  let : IsTopologicalGroup (G F ζ hζ) :=
    (KPCubicCoverConstruction.adelic_topological_covers F ζ hζ).2.2.2.1
  let : CompactSpace D.K := isCompact_iff_compactSpace.mp D.compact
  let : T2Space (G F ζ hζ) := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).1
  let : LocallyCompactSpace (L F) :=
    @Pi.locallyCompactSpace_of_finite (NumberField.InfinitePlace F)
      (fun _ => PGLComplex.Group) (fun _ => PGLComplex.instTopologicalSpaceGroup)
      (fun _ => pgl_locallyCompact) inferInstance
  let : SecondCountableTopology (L F) :=
    @TopologicalSpace.instSecondCountableTopologyForallOfCountable
      (NumberField.InfinitePlace F) (fun _ => PGLComplex.Group) inferInstance
      (fun _ => PGLComplex.instTopologicalSpaceGroup) (fun _ => pgl_secondCountable)
  let π := (PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ).comp D.K.subtype
  have hπ : Continuous π :=
    (RepresentationTheory.ArchFiniteSplitting.splitting_maps_continuous F ζ hζ).2.comp
      continuous_subtype_val
  have hc m : Continuous (kappa F ζ hζ D μL μK (b m)) :=
    AverageBasic.continuous_average π hπ μK _ (hb.2.2.2.1 m).1
  have hs m : HasCompactSupport (kappa F ζ hζ D μL μK (b m)) :=
    AverageBasic.compact_support_average π hπ μK _ (hb.2.2.2.1 m).2.2.1
  have hn m : ∀ a, 0 ≤ kappa F ζ hζ D μL μK (b m) a :=
    AverageBasic.average_nonneg π μK _ (hb.2.2.2.1 m).2.2.2.1
  have hm m : (∫ a, kappa F ζ hζ D μL μK (b m) a ∂μL) = 1 := by
    rw [show kappa F ζ hζ D μL μK (b m) =
      AverageBasic.average π μK (eta F μL (b m)) from rfl,
      AverageBasic.integral_average π hπ μL μK _ (hb.2.2.2.1 m).1
        (hb.2.2.2.1 m).2.2.1]
    exact (hb.2.2.2.1 m).2.2.2.2
  have hshrink : ∀ O ∈ 𝓝 (1 : L F), ∀ᶠ m in atTop,
      tsupport (kappa F ζ hζ D μL μK (b m)) ⊆ O :=
    AverageBasic.average_support_shrinks π hπ μK _
      (fun m => (hb.2.2.2.1 m).2.2.1) hb.2.2.2.2
  have hi : Continuous (PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ) :=
    (RepresentationTheory.ArchFiniteSplitting.splitting_maps_continuous F ζ hζ).1
  have ho : PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ (1 : L F) = 1 := by
    obtain ⟨s, hs⟩ := RepresentationTheory.ArchFiniteSplitting.insertion_hom F ζ hζ
    have he : s (1 : L F) = PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ 1 := hs 1
    rw [← he, map_one]
  simpa only [ho, mul_one] using compact_weights_tendsto μL
    (fun m => kappa F ζ hζ D μL μK (b m))
    (fun a => v (g * PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ a))
    (1 : L F) hc hs hn hm hshrink (hv.comp (continuous_const.mul hi))

end DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.Convolution.RightConvolutionApproximation
section










noncomputable section

namespace DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel

open MeasureTheory Filter Set Topology
open scoped NumberField Classical Topology Matrix.Norms.Elementwise

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

open _root_.DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel renaming actual_kernel_pointwise_approximation → actual_kernel_pointwise_approximation

def rightConv (D : KPMsRationalCompactCrossPairing.Iwasawa F ζ hζ)
    (μL : Measure (L F)) (μK : Measure D.K)
    (b : ContDiffBump (e0 F)) (v : G F ζ hζ → ℂ) (g : G F ζ hζ) : ℂ :=
  ∫ a : L F, (kappa F ζ hζ D μL μK b a : ℂ) *
    v (g * PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ a) ∂μL

open _root_.DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel renaming actual_kernel_pointwise_approximation → actual_kernel_pointwise_approximation

 theorem arch_insertion_continuous :
    Continuous (PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ) := by
  obtain ⟨e, he, _⟩ := PGLComplex.AdelicSlicesRaw.actualArchFiniteSplitting F ζ hζ
  have h : (fun a : L F => e (a, 1)) =
      PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ := by
    funext a
    simpa using he a 1
  rw [← h]
  exact e.continuous.comp (continuous_id.prodMk continuous_const)

 theorem rightConv_integrable
    (D : KPMsRationalCompactCrossPairing.Iwasawa F ζ hζ)
    (μL : Measure (L F)) [μL.IsHaarMeasure] (μK : Measure D.K)
    (b : ContDiffBump (e0 F)) (v : G F ζ hζ → ℂ)
    (hv : Continuous v)
    (hc : Continuous (kappa F ζ hζ D μL μK b))
    (hs : HasCompactSupport (kappa F ζ hζ D μL μK b)) (g : G F ζ hζ) :
    Integrable (fun a : L F => (kappa F ζ hζ D μL μK b a : ℂ) *
      v (g * PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ a)) μL := by
  let : IsTopologicalGroup (G F ζ hζ) :=
    (KPCubicCoverConstruction.adelic_topological_covers F ζ hζ).2.2.2.1
  have hk : Continuous (fun a => (kappa F ζ hζ D μL μK b a : ℂ)) :=
    Complex.continuous_ofReal.comp hc
  have hk' : HasCompactSupport (fun a => (kappa F ζ hζ D μL μK b a : ℂ)) :=
    hs.comp_left Complex.ofReal_zero
  exact (hk.mul (hv.comp (continuous_const.mul
    (arch_insertion_continuous F ζ hζ)))).integrable_of_hasCompactSupport hk'.mul_right

 theorem rightConv_linear
    (D : KPMsRationalCompactCrossPairing.Iwasawa F ζ hζ)
    (μL : Measure (L F)) [μL.IsHaarMeasure] (μK : Measure D.K)
    (b : ContDiffBump (e0 F))
    (hc : Continuous (kappa F ζ hζ D μL μK b))
    (hs : HasCompactSupport (kappa F ζ hζ D μL μK b))
    (u v : G F ζ hζ → ℂ) (c : ℂ) (hu : Continuous u) (hv : Continuous v) :
    rightConv F ζ hζ D μL μK b (u + v) =
      rightConv F ζ hζ D μL μK b u + rightConv F ζ hζ D μL μK b v ∧
    rightConv F ζ hζ D μL μK b (c • v) =
      c • rightConv F ζ hζ D μL μK b v := by
  constructor
  · funext g
    simp only [rightConv, Pi.add_apply, mul_add]
    exact integral_add (rightConv_integrable F ζ hζ D μL μK b u hu hc hs g)
      (rightConv_integrable F ζ hζ D μL μK b v hv hc hs g)
  · funext g
    simp only [rightConv, Pi.smul_apply, smul_eq_mul]
    simp_rw [mul_left_comm (kappa F ζ hζ D μL μK b _ : ℂ) c]
    exact integral_const_mul c _

 theorem rightConv_continuous
    (D : KPMsRationalCompactCrossPairing.Iwasawa F ζ hζ)
    (μL : Measure (L F)) [μL.IsHaarMeasure] (μK : Measure D.K)
    (b : ContDiffBump (e0 F)) (v : G F ζ hζ → ℂ)
    (hv : Continuous v)
    (hc : Continuous (kappa F ζ hζ D μL μK b))
    (hs : HasCompactSupport (kappa F ζ hζ D μL μK b)) :
    Continuous (rightConv F ζ hζ D μL μK b v) := by
  let : IsTopologicalGroup (G F ζ hζ) :=
    (KPCubicCoverConstruction.adelic_topological_covers F ζ hζ).2.2.2.1
  rw [← continuousOn_univ]
  apply continuousOn_integral_of_compact_support hs
  · exact ((Complex.continuous_ofReal.comp (hc.comp continuous_snd)).mul
      (hv.comp (continuous_fst.mul
        ((arch_insertion_continuous F ζ hζ).comp continuous_snd)))).continuousOn
  · intro g a _ ha
    simp [image_eq_zero_of_notMem_tsupport ha]

 theorem globalLevel_le_finite
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) :
    KPGlobalTorusFunctionData.globalLevel F ζ hζ J ≤
      PGLComplex.AdelicSlicesRaw.finiteSubgroup F ζ hζ := by
  rintro g ⟨j, hj, rfl⟩
  change j.val ∈ PGLComplex.AdelicSlicesRaw.finiteSubgroup F ζ hζ
  rcases j.property with ⟨x, hx, heq⟩
  rw [← heq]
  refine ⟨x, ?_, rfl⟩
  intro w
  exact Subgroup.mem_iInf.mp hx w

 theorem arch_commutes_finite (a : L F)
    (j : PGLComplex.AdelicSlicesRaw.finiteSubgroup F ζ hζ) :
    PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ a * j.val =
      j.val * PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ a := by
  obtain ⟨e, he, _⟩ := PGLComplex.AdelicSlicesRaw.actualArchFiniteSplitting F ζ hζ
  have h : (a, (1 : PGLComplex.AdelicSlicesRaw.finiteSubgroup F ζ hζ)) * (1, j) =
      (1, j) * (a, 1) := by simp
  have hm : e (a, 1) * e (1, j) = e (1, j) * e (a, 1) := by
    exact (map_mul e (a, 1) (1, j)).symm.trans
      ((congrArg e h).trans (map_mul e (1, j) (a, 1)))
  simp only [he] at hm
  have he1 : PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ 1 = 1 := by
    have ho : e (1, 1) = 1 := e.map_one
    rw [he] at ho
    simpa only [Subgroup.coe_one, mul_one] using ho
  simpa only [he1, Subgroup.coe_one, mul_one, one_mul] using hm

end DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.BigCellSectionSmoothness
section






noncomputable section
open scoped NumberField Classical
namespace DedekindZetaZeroFree.KPLiteralChamber
open KPLiteralRaw
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

theorem literal_raw_group_chart_contDiffOn_source (h : Functions F ζ hζ) (hh : Smooth F ζ hζ h)
    (g : G F ζ hζ) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z => h (KPGlobalTorusBorelTwistCompatibility.groupArchChart F ζ hζ z * g))
      (KPGlobalTorusBorelTwistCompatibility.groupArchDomain F) := by
  apply contDiffOn_of_locally_contDiffOn
  intro z₀ hz₀
  obtain ⟨O, q, hO, hzO, hq, hqO, heq⟩ :=
    literal_group_chart_local_transition F ζ hζ g z₀ hz₀
  refine ⟨O, hO, hzO, ?_⟩
  have H := (hh.2.1
    (KPGlobalTorusBorelTwistCompatibility.groupArchChart F ζ hζ z₀ * g)).comp hq hqO
  apply (H.congr (fun z hz => congrArg h (heq z hz))).mono
  exact Set.inter_subset_right

end DedekindZetaZeroFree.KPLiteralChamber

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.ParameterizedArchimedeanJets
section








noncomputable section
open scoped NumberField Classical Topology
open NumberField
namespace DedekindZetaZeroFree.KPLiteralPeriod.HCCoreDensity.FiniteStageApproximation.ArchRegularity
open KPLiteralRaw

open Set Filter Topology
open scoped Matrix.Norms.Elementwise
open KPSpatialSmoothing.ArchKernel hiding G
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel renaming matrixClass → matrixClass
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel renaming matrixDomain → matrixDomain
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel renaming matrixDomain_open → matrixDomain_open
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel renaming matrixClass_mul → matrixClass_mul
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel renaming matrix_pullback_smooth → matrix_pullback_smooth
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel renaming joint_spatial_jets_on → joint_spatial_jets_on
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel renaming localMatrixLift → localMatrixLift
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel renaming localMatrixLift_continuousAt → localMatrixLift_continuousAt
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel renaming localMatrixLift_reconstruct → localMatrixLift_reconstruct
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel renaming localMatrixLift_eventually → localMatrixLift_eventually
set_option maxHeartbeats 400000
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel renaming actualSmoothBridge → actualSmoothBridge
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel renaming affineTarget_one → affineTarget_one

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

 abbrev Mat := InfinitePlace F → Matrix (Fin 2) (Fin 2) ℂ

local instance : NormedAddCommGroup (Matrix (Fin 2) (Fin 2) ℂ) :=
  inferInstanceAs (NormedAddCommGroup (Fin 2 → Fin 2 → ℂ))

local instance : SeminormedAddCommGroup (Matrix (Fin 2) (Fin 2) ℂ) :=
  inferInstanceAs (SeminormedAddCommGroup (Fin 2 → Fin 2 → ℂ))

local instance : NormedSpace ℝ (Matrix (Fin 2) (Fin 2) ℂ) :=
  inferInstanceAs (NormedSpace ℝ (Fin 2 → Fin 2 → ℂ))

local instance : @NormedSpace ℝ (Mat F) _
    (inferInstance : NormedAddCommGroup (Mat F)).toSeminormedAddCommGroup :=
  inferInstanceAs (NormedSpace ℝ (InfinitePlace F → Fin 2 → Fin 2 → ℂ))

def rightPolynomial (x : KPGlobalResidualConstruction.ArchCoordinates F) : Mat F :=
  fun w => !![x w 1 + x w 0 * x w 2, x w 0; x w 2, 1]

theorem rightPolynomial_smooth :
    ContDiff ℝ (⊤ : ℕ∞) (rightPolynomial F) := by
  apply contDiff_pi.mpr
  intro w
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  fin_cases i <;> fin_cases j
  · change ContDiff ℝ (⊤ : ℕ∞) (fun x : KPGlobalResidualConstruction.ArchCoordinates F => x w 1 + x w 0 * x w 2)
    fun_prop
  · change ContDiff ℝ (⊤ : ℕ∞) (fun x : KPGlobalResidualConstruction.ArchCoordinates F => x w 0)
    fun_prop
  · change ContDiff ℝ (⊤ : ℕ∞) (fun x : KPGlobalResidualConstruction.ArchCoordinates F => x w 2)
    fun_prop
  · change ContDiff ℝ (⊤ : ℕ∞) (fun _ => (1 : ℂ))
    fun_prop

omit [NumberField F] in
theorem rightPolynomial_det (x : KPGlobalResidualConstruction.ArchCoordinates F)
    (w : InfinitePlace F) : (rightPolynomial F x w).det = x w 1 := by
  simp [rightPolynomial, Matrix.det_fin_two]

theorem archDomain_open : IsOpen (KPGlobalResidualConstruction.archDomain F) := by
  have he : KPGlobalResidualConstruction.archDomain F =
      ⋂ w, {x : KPGlobalResidualConstruction.ArchCoordinates F | x w 1 ≠ 0} := by
    ext x
    simp [KPGlobalResidualConstruction.archDomain]
  rw [he]
  apply isOpen_iInter_of_finite
  intro w
  exact isOpen_ne_fun ((continuous_apply 1).comp (continuous_apply w)) continuous_const

omit [NumberField F] in
theorem rightPolynomial_class (x : KPGlobalResidualConstruction.ArchCoordinates F)
    (hx : x ∈ KPGlobalResidualConstruction.archDomain F) :
    matrixClass F (rightPolynomial F x) =
      fun w => Matrix.ProjGenLinGroup.mk (KPLiteralChamber.rightMatrix (x w)) := by
  funext w
  have hd : (rightPolynomial F x w).det ≠ 0 := by
    rw [rightPolynomial_det]
    exact hx w
  simp only [matrixClass, dite_eq_left hd]
  congr 1
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  change rightPolynomial F x w i j = _
  rw [KPLiteralChamber.rightMatrix_val _ (hx w)]
  rfl

end DedekindZetaZeroFree.KPLiteralPeriod.HCCoreDensity.FiniteStageApproximation.ArchRegularity

end

section

noncomputable section
open scoped NumberField Classical Topology
open NumberField
namespace DedekindZetaZeroFree.KPLiteralPeriod.HCCoreDensity.FiniteStageApproximation.ArchRegularity
open KPLiteralRaw

open Set Filter Topology
open scoped Matrix.Norms.Elementwise
open KPSpatialSmoothing.ArchKernel hiding G
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel renaming matrixClass → matrixClass
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel renaming matrixDomain → matrixDomain
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel renaming matrixDomain_open → matrixDomain_open
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel renaming matrixClass_mul → matrixClass_mul
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel renaming matrix_pullback_smooth → matrix_pullback_smooth
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel renaming joint_spatial_jets_on → joint_spatial_jets_on
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel renaming localMatrixLift → localMatrixLift
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel renaming localMatrixLift_continuousAt → localMatrixLift_continuousAt
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel renaming localMatrixLift_reconstruct → localMatrixLift_reconstruct
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel renaming localMatrixLift_eventually → localMatrixLift_eventually
set_option maxHeartbeats 400000
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel renaming actualSmoothBridge → actualSmoothBridge
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel renaming affineTarget_one → affineTarget_one

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

set_option backward.isDefEq.respectTransparency false in
private theorem right_parameter_jets {P : Type*} [TopologicalSpace P]
    (f : L F → ℂ) (hf : AffineSmooth F f) (b : P → L F) (hb : Continuous b) (n : ℕ) :
    ContinuousOn (fun p : KPGlobalResidualConstruction.ArchCoordinates F × P =>
      iteratedFDeriv ℝ n (fun x => f
        ((fun w => Matrix.ProjGenLinGroup.mk (KPLiteralChamber.rightMatrix (x w))) * b p.2)) p.1)
      (KPGlobalResidualConstruction.archDomain F ×ˢ univ) := by
  let T : Mat F × KPGlobalResidualConstruction.ArchCoordinates F → Mat F :=
    fun p w => rightPolynomial F p.2 w * p.1 w
  have hT : ContDiff ℝ (⊤ : ℕ∞) T := by
    apply contDiff_pi.mpr
    intro w
    apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro j
    have hc (i j : Fin 2) : ContDiff ℝ (⊤ : ℕ∞)
        (fun p : Mat F × KPGlobalResidualConstruction.ArchCoordinates F =>
          rightPolynomial F p.2 w i j) :=
      ((contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp
        (rightPolynomial_smooth F) w) i) j).comp contDiff_snd)
    simp only [T, Matrix.mul_apply, Fin.sum_univ_two]
    fun_prop (disch := exact hc _ _)
  let W := matrixDomain F ×ˢ KPGlobalResidualConstruction.archDomain F
  have hW : IsOpen W := (matrixDomain_open F).prod (archDomain_open F)
  have hTW : MapsTo T W (matrixDomain F) := by
    intro p hp w
    change (rightPolynomial F p.2 w * p.1 w).det ≠ 0
    rw [Matrix.det_mul, rightPolynomial_det]
    exact mul_ne_zero (hp.2 w) (hp.1 w)
  have hs := (matrix_pullback_smooth F f hf).comp hT.contDiffOn hTW
  have hj := joint_spatial_jets_on W hW (fun p => f (matrixClass F (T p))) hs n
  intro p hp
  let M := localMatrixLift F (b p.2)
  have hM := localMatrixLift_reconstruct F (b p.2) (b p.2)
    (show (b p.2)⁻¹ * b p.2 ∈ gaussTarget F by simpa using affineTarget_one F)
  have hMc : ContinuousAt (fun q : KPGlobalResidualConstruction.ArchCoordinates F × P =>
      M (b q.2)) p :=
    (localMatrixLift_continuousAt F (b p.2)).comp_of_eq
      (hb.comp continuous_snd).continuousAt rfl
  have hjet : ContinuousAt (fun q : Mat F × KPGlobalResidualConstruction.ArchCoordinates F =>
      iteratedFDeriv ℝ n (fun x => f (matrixClass F (T (q.1, x)))) q.2)
      (M (b p.2), p.1) :=
    ((hj (M (b p.2), p.1) ⟨hM.1, hp.1⟩).contDiffAt
      (hW.mem_nhds (show (M (b p.2), p.1) ∈ W from ⟨hM.1, hp.1⟩))).continuousAt
  have hc := hjet.comp_of_eq (hMc.prodMk continuousAt_fst) rfl
  have heM : ∀ᶠ q : KPGlobalResidualConstruction.ArchCoordinates F × P in 𝓝 p,
      M (b q.2) ∈ matrixDomain F ∧ matrixClass F (M (b q.2)) = b q.2 :=
    (hb.comp continuous_snd).continuousAt (localMatrixLift_eventually F (b p.2))
  have heD : ∀ᶠ q : KPGlobalResidualConstruction.ArchCoordinates F × P in 𝓝 p,
      q.1 ∈ KPGlobalResidualConstruction.archDomain F :=
    continuousAt_fst.preimage_mem_nhds ((archDomain_open F).mem_nhds hp.1)
  apply (hc.congr_of_eventuallyEq ?_).continuousWithinAt
  filter_upwards [heM, heD] with q hqM hqD
  apply Filter.EventuallyEq.eq_of_nhds
  apply Filter.EventuallyEq.iteratedFDeriv
  filter_upwards [(archDomain_open F).mem_nhds hqD] with x hx
  change f ((fun w => Matrix.ProjGenLinGroup.mk (KPLiteralChamber.rightMatrix (x w))) * b q.2) =
    f (matrixClass F (T (M (b q.2), x)))
  rw [show T (M (b q.2), x) = fun w => rightPolynomial F x w * M (b q.2) w from rfl,
    matrixClass_mul F _ _ (fun w => by rw [rightPolynomial_det]; exact hx w) hqM.1,
    rightPolynomial_class F x hx, hqM.2]

theorem continuous_parameter_arch_spatial_jets
    {P : Type*} [TopologicalSpace P]
    (u : Functions F ζ hζ) (hu : Smooth F ζ hζ u)
    (g : G F ζ hζ) (a : P → G F ζ hζ) (ha : Continuous a) (n : ℕ) :
    ContinuousOn
      (fun p : KPGlobalResidualConstruction.ArchCoordinates F × P =>
        iteratedFDeriv ℝ n
          (fun x => u ((g * KPGlobalResidualConstruction.archChart F ζ hζ x) * a p.2))
          p.1)
      (KPGlobalResidualConstruction.archDomain F ×ˢ Set.univ) := by
  rcases hu.2.2 with ⟨U, hU⟩
  obtain ⟨e, he, _⟩ := PGLComplex.AdelicSlicesRaw.actualArchFiniteSplitting F ζ hζ
  let S := PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ
  have hfinite : PGLComplex.AdelicSlicesRaw.finiteSubgroup F ζ hζ =
      KPGlobalTorusFunctionData.finitePart F ζ hζ := by
    rw [KPGlobalTorusFiniteStagesCofinality.finitePart_eq_closure,
      ActualFiniteFactor.finiteSubgroup_eq_tupleFactor]
  let b : P → L F := fun p => (e.symm (a p)).1
  let c : P → KPGlobalTorusFunctionData.finitePart F ζ hζ := fun p =>
    ⟨(e.symm (a p)).2.val, by rw [← hfinite]; exact (e.symm (a p)).2.property⟩
  have hb : Continuous b := continuous_fst.comp (e.symm.continuous.comp ha)
  have hc : Continuous c := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp (continuous_snd.comp (e.symm.continuous.comp ha))
  have haeq (p : P) : a p = S (b p) * (c p).val :=
    (e.apply_symm_apply (a p)).symm.trans (he _ _)
  have hS (d t : L F) : S (d * t) = S d * S t := by
    have hd : e (d, 1) = S d := by simpa using he d 1
    have ht : e (t, 1) = S t := by simpa using he t 1
    rw [← hd, ← ht, ← map_mul]
    simpa using (he (d * t) 1).symm
  let v : Functions F ζ hζ := fun t => u (g * t)
  have hv : Smooth F ζ hζ v := by
    refine ⟨hu.1.comp (continuous_const.mul continuous_id), ?_, U, ?_⟩
    · intro t
      simpa only [v, mul_assoc] using hu.2.1 (g * t)
    · intro t k hk
      simpa only [v, mul_assoc] using hU (g * t) k hk
  intro p hp
  let f : L F → ℂ := fun d => v (S d * (c p.2).val)
  have hfK : KernelSmooth F f := by
    intro d
    have H := KPLiteralChamber.literal_raw_group_chart_contDiffOn_source
      F ζ hζ v hv (S d * (c p.2).val)
    apply H.congr
    intro z hz
    change v (S (ell F z * d) * (c p.2).val) = _
    rw [hS, mul_assoc]
    congr 2
    exact (KPLiteralChamber.left_insertion F ζ hζ z).symm
  have hfA : AffineSmooth F f := (actualSmoothBridge F f).mp hfK
  have hj := right_parameter_jets F f hfA b hb n
  have hcont := hj p hp
  have hnear : ∀ᶠ q : KPGlobalResidualConstruction.ArchCoordinates F × P in 𝓝 p,
      (c p.2)⁻¹ * c q.2 ∈ U.toOpenSubgroup := by
    have hN : (U.toOpenSubgroup : Set _) ∈ 𝓝 (1 : KPGlobalTorusFunctionData.finitePart F ζ hζ) :=
      U.toOpenSubgroup.isOpen.mem_nhds U.toOpenSubgroup.one_mem
    exact ((continuous_const.mul (hc.comp continuous_snd)).continuousAt).preimage_mem_nhds
      (by simpa using hN)
  apply hcont.congr_of_eventuallyEq_of_mem ?_ hp
  filter_upwards [hnear.filter_mono nhdsWithin_le_nhds] with q hq
  apply congrArg (fun t => iteratedFDeriv ℝ n t q.1)
  funext x
  let r : L F := fun w => Matrix.ProjGenLinGroup.mk (KPLiteralChamber.rightMatrix (x w))
  have hxS : KPGlobalResidualConstruction.archChart F ζ hζ x = S r :=
    KPLiteralChamber.right_insertion F ζ hζ x
  have hlevel : ((c p.2)⁻¹ * c q.2).val ∈ KPGlobalTorusFunctionData.globalLevel F ζ hζ U :=
    Subgroup.mem_map.mpr ⟨(c p.2)⁻¹ * c q.2, hq, rfl⟩
  change u ((g * KPGlobalResidualConstruction.archChart F ζ hζ x) * a q.2) =
    u (g * (S (r * b q.2) * (c p.2).val))
  rw [hxS, haeq]
  have He := hU (g * (S (r * b q.2) * (c p.2).val))
    ((c p.2)⁻¹ * c q.2).val hlevel
  simpa only [hS, Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc,
    mul_inv_cancel_left] using He

end DedekindZetaZeroFree.KPLiteralPeriod.HCCoreDensity.FiniteStageApproximation.ArchRegularity

end
end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.AdelicAction.TwoSidedJets
section






noncomputable section
open scoped NumberField Classical Topology Matrix.Norms.Elementwise
open NumberField Filter Set Topology
namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.CanonicalComplexSmoothAction.TranslatedGenerators.NativeApproximation
open KPSpatialSmoothing.ArchKernel hiding G
open KPLiteralRaw
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel renaming matrixClass → matrixClass
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel renaming matrixDomain → matrixDomain
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel renaming matrixDomain_open → matrixDomain_open
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel renaming matrixClass_mul → matrixClass_mul
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel renaming matrix_pullback_smooth → matrix_pullback_smooth
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel renaming joint_spatial_jets_on → joint_spatial_jets_on
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel renaming localMatrixLift → localMatrixLift
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel renaming localMatrixLift_continuousAt → localMatrixLift_continuousAt
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel renaming localMatrixLift_reconstruct → localMatrixLift_reconstruct
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel renaming localMatrixLift_eventually → localMatrixLift_eventually
open _root_.DedekindZetaZeroFree.KPLiteralPeriod.HCCoreDensity.FiniteStageApproximation.ArchRegularity renaming rightPolynomial → rightPolynomial
open _root_.DedekindZetaZeroFree.KPLiteralPeriod.HCCoreDensity.FiniteStageApproximation.ArchRegularity renaming rightPolynomial_smooth → rightPolynomial_smooth
open _root_.DedekindZetaZeroFree.KPLiteralPeriod.HCCoreDensity.FiniteStageApproximation.ArchRegularity renaming rightPolynomial_det → rightPolynomial_det
open _root_.DedekindZetaZeroFree.KPLiteralPeriod.HCCoreDensity.FiniteStageApproximation.ArchRegularity renaming rightPolynomial_class → rightPolynomial_class
open _root_.DedekindZetaZeroFree.KPLiteralPeriod.HCCoreDensity.FiniteStageApproximation.ArchRegularity renaming archDomain_open → archDomain_open
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel renaming actualSmoothBridge → actualSmoothBridge
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel renaming affineTarget_one → affineTarget_one
set_option maxHeartbeats 1600000
variable (F : Type) [Field F] [NumberField F]
 abbrev Mat := InfinitePlace F → Matrix (Fin 2) (Fin 2) ℂ

local instance : NormedAddCommGroup (Matrix (Fin 2) (Fin 2) ℂ) :=
  inferInstanceAs (NormedAddCommGroup (Fin 2 → Fin 2 → ℂ))

local instance : SeminormedAddCommGroup (Matrix (Fin 2) (Fin 2) ℂ) :=
  inferInstanceAs (SeminormedAddCommGroup (Fin 2 → Fin 2 → ℂ))

local instance : NormedSpace ℝ (Matrix (Fin 2) (Fin 2) ℂ) :=
  inferInstanceAs (NormedSpace ℝ (Fin 2 → Fin 2 → ℂ))

local instance : @NormedSpace ℝ (Mat F) _
    (inferInstance : NormedAddCommGroup (Mat F)).toSeminormedAddCommGroup :=
  inferInstanceAs (NormedSpace ℝ (InfinitePlace F → Fin 2 → Fin 2 → ℂ))

 def twoSidedMatrix (p : (Mat F × Mat F) × ArchCoordinates F) : Mat F :=
  fun w => p.1.1 w * rightPolynomial F p.2 w * p.1.2 w

private theorem twoSidedMatrix_smooth : ContDiff ℝ (⊤ : ℕ∞) (twoSidedMatrix F) := by
  apply contDiff_pi.mpr
  intro w
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  have hp (i j : Fin 2) : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (Mat F × Mat F) × ArchCoordinates F => rightPolynomial F p.2 w i j) :=
    ((contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp (rightPolynomial_smooth F) w) i) j).comp contDiff_snd)
  simp only [twoSidedMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  fun_prop (disch := exact hp _ _)

private theorem twoSidedMatrix_mem (l r : Mat F) (hl : l ∈ matrixDomain F)
    (hr : r ∈ matrixDomain F) (x : ArchCoordinates F) (hx : x ∈ archDomain F) :
    twoSidedMatrix F ((l,r),x) ∈ matrixDomain F := by
  intro w
  change (l w * rightPolynomial F x w * r w).det ≠ 0
  rw [Matrix.det_mul, Matrix.det_mul, rightPolynomial_det]
  exact mul_ne_zero (mul_ne_zero (hl w) (hx w)) (hr w)

private theorem twoSidedMatrix_class (l r : Mat F) (hl : l ∈ matrixDomain F)
    (hr : r ∈ matrixDomain F) (x : ArchCoordinates F) (hx : x ∈ archDomain F) :
    matrixClass F (twoSidedMatrix F ((l,r),x)) = matrixClass F l *
      (fun w => Matrix.ProjGenLinGroup.mk (KPLiteralChamber.rightMatrix (x w))) * matrixClass F r := by
  change matrixClass F (fun w => l w * rightPolynomial F x w * r w) = _
  rw [matrixClass_mul F _ _ (fun w => by rw [Matrix.det_mul, rightPolynomial_det]; exact mul_ne_zero (hl w) (hx w)) hr,
    matrixClass_mul F _ _ hl (fun w => by rw [rightPolynomial_det]; exact hx w), rightPolynomial_class F x hx]

private theorem twoSidedMatrix_jets (f : L F → ℂ) (hf : AffineSmooth F f)
    (l r : Mat F) (hl : l ∈ matrixDomain F) (hr : r ∈ matrixDomain F)
    (x : ArchCoordinates F) (hx : x ∈ archDomain F) (n : ℕ) :
    ContinuousAt (fun p : (Mat F × Mat F) × ArchCoordinates F => iteratedFDeriv ℝ n
      (fun y => f (matrixClass F p.1.1 *
        (fun w => Matrix.ProjGenLinGroup.mk (KPLiteralChamber.rightMatrix (y w))) * matrixClass F p.1.2)) p.2)
      ((l,r),x) := by
  let W := (matrixDomain F ×ˢ matrixDomain F) ×ˢ archDomain F
  have hW : IsOpen W := ((matrixDomain_open F).prod (matrixDomain_open F)).prod (archDomain_open F)
  have hp : ((l,r),x) ∈ W := ⟨⟨hl,hr⟩,hx⟩
  have hs : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (Mat F × Mat F) × ArchCoordinates F => f (matrixClass F (twoSidedMatrix F p))) W :=
    (matrix_pullback_smooth F f hf).comp (twoSidedMatrix_smooth F).contDiffOn
      (fun p (hp : p ∈ W) => twoSidedMatrix_mem F _ _ hp.1.1 hp.1.2 _ hp.2)
  have hs' : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (Mat F × Mat F) × ArchCoordinates F => f (matrixClass F p.1.1 *
        (fun w => Matrix.ProjGenLinGroup.mk (KPLiteralChamber.rightMatrix (p.2 w))) * matrixClass F p.1.2)) W := by
    apply hs.congr
    intro p hp
    rw [twoSidedMatrix_class F _ _ hp.1.1 hp.1.2 _ hp.2]
  exact ((joint_spatial_jets_on W hW _ hs' n).contDiffAt (hW.mem_nhds hp)).continuousAt

theorem two_sided_parameter_jets {P : Type*} [TopologicalSpace P]
    (f : L F → ℂ) (hf : AffineSmooth F f)
    (l r : P → L F) (hl : Continuous l) (hr : Continuous r) (n : ℕ) :
    ContinuousOn (fun p : ArchCoordinates F × P => iteratedFDeriv ℝ n
      (fun x => f (l p.2 *
        (fun w => Matrix.ProjGenLinGroup.mk (KPLiteralChamber.rightMatrix (x w))) * r p.2)) p.1)
      (archDomain F ×ˢ univ) := by
  intro p hp
  let ML := localMatrixLift F (l p.2)
  let MR := localMatrixLift F (r p.2)
  have hL := localMatrixLift_reconstruct F (l p.2) (l p.2)
    (show (l p.2)⁻¹ * l p.2 ∈ gaussTarget F by simpa using affineTarget_one F)
  have hR := localMatrixLift_reconstruct F (r p.2) (r p.2)
    (show (r p.2)⁻¹ * r p.2 ∈ gaussTarget F by simpa using affineTarget_one F)
  have hML : ContinuousAt (fun q : ArchCoordinates F × P => ML (l q.2)) p :=
    (localMatrixLift_continuousAt F (l p.2)).comp_of_eq (hl.comp continuous_snd).continuousAt rfl
  have hMR : ContinuousAt (fun q : ArchCoordinates F × P => MR (r q.2)) p :=
    (localMatrixLift_continuousAt F (r p.2)).comp_of_eq (hr.comp continuous_snd).continuousAt rfl
  have hc := (twoSidedMatrix_jets F f hf _ _ hL.1 hR.1 _ hp.1 n).comp_of_eq
    ((hML.prodMk hMR).prodMk continuousAt_fst) rfl
  have heL : ∀ᶠ q : ArchCoordinates F × P in 𝓝 p,
      ML (l q.2) ∈ matrixDomain F ∧ matrixClass F (ML (l q.2)) = l q.2 :=
    (hl.comp continuous_snd).continuousAt (localMatrixLift_eventually F (l p.2))
  have heR : ∀ᶠ q : ArchCoordinates F × P in 𝓝 p,
      MR (r q.2) ∈ matrixDomain F ∧ matrixClass F (MR (r q.2)) = r q.2 :=
    (hr.comp continuous_snd).continuousAt (localMatrixLift_eventually F (r p.2))
  have hEq : (fun q : ArchCoordinates F × P => iteratedFDeriv ℝ n
      (fun x => f (l q.2 * (fun w => Matrix.ProjGenLinGroup.mk (KPLiteralChamber.rightMatrix (x w))) * r q.2)) q.1)
      =ᶠ[𝓝 p] (fun q => iteratedFDeriv ℝ n (fun x => f (matrixClass F (ML (l q.2)) *
        (fun w => Matrix.ProjGenLinGroup.mk (KPLiteralChamber.rightMatrix (x w))) * matrixClass F (MR (r q.2)))) q.1) := by
    filter_upwards [heL, heR] with q hqL hqR
    rw [hqL.2, hqR.2]
  exact (hc.congr_of_eventuallyEq hEq).continuousWithinAt

variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

theorem two_sided_adelic_spatial_jets
    {P : Type*} [TopologicalSpace P]
    (u : G F ζ hζ → ℂ) (hu : Smooth F ζ hζ u)
    (l r : P → G F ζ hζ) (hl : Continuous l) (hr : Continuous r) (n : ℕ) :
    ContinuousOn
      (fun p : ArchCoordinates F × P => iteratedFDeriv ℝ n
        (fun x => u ((l p.2 * archChart F ζ hζ x) * r p.2)) p.1)
      (archDomain F ×ˢ univ) := by
  letI : IsTopologicalGroup (G F ζ hζ) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
  rcases hu.2.2 with ⟨U, hU⟩
  obtain ⟨e, he, _⟩ := PGLComplex.AdelicSlicesRaw.actualArchFiniteSplitting F ζ hζ
  let S := PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ
  have hfinite : PGLComplex.AdelicSlicesRaw.finiteSubgroup F ζ hζ =
      KPGlobalTorusFunctionData.finitePart F ζ hζ := by
    rw [KPGlobalTorusFiniteStagesCofinality.finitePart_eq_closure,
      ActualFiniteFactor.finiteSubgroup_eq_tupleFactor]
  let bL : P → L F := fun p => (e.symm (l p)).1
  let bR : P → L F := fun p => (e.symm (r p)).1
  let cL : P → KPGlobalTorusFunctionData.finitePart F ζ hζ := fun p =>
    ⟨(e.symm (l p)).2.val, by rw [← hfinite]; exact (e.symm (l p)).2.property⟩
  let cR : P → KPGlobalTorusFunctionData.finitePart F ζ hζ := fun p =>
    ⟨(e.symm (r p)).2.val, by rw [← hfinite]; exact (e.symm (r p)).2.property⟩
  let c : P → KPGlobalTorusFunctionData.finitePart F ζ hζ := fun p => cL p * cR p
  have hbL : Continuous bL := continuous_fst.comp (e.symm.continuous.comp hl)
  have hbR : Continuous bR := continuous_fst.comp (e.symm.continuous.comp hr)
  have hcL : Continuous cL := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp (continuous_snd.comp (e.symm.continuous.comp hl))
  have hcR : Continuous cR := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp (continuous_snd.comp (e.symm.continuous.comp hr))
  have hc : Continuous c := hcL.mul hcR
  have hS (d t : L F) : S (d * t) = S d * S t := by
    have hd : e (d, 1) = S d := by simpa using he d 1
    have ht : e (t, 1) = S t := by simpa using he t 1
    rw [← hd, ← ht, ← map_mul]
    simpa using (he (d * t) 1).symm
  have hsplit (p : P) (x : ArchCoordinates F) :
      (l p * archChart F ζ hζ x) * r p =
        S (bL p * (fun w => Matrix.ProjGenLinGroup.mk (KPLiteralChamber.rightMatrix (x w))) * bR p) * (c p).val := by
    let rx : L F := fun w => Matrix.ProjGenLinGroup.mk (KPLiteralChamber.rightMatrix (x w))
    have hchart : e (rx,1) = archChart F ζ hζ x := by
      rw [he, Subgroup.coe_one, mul_one]
      exact (KPLiteralChamber.right_insertion F ζ hζ x).symm
    rw [← e.apply_symm_apply (l p), ← e.apply_symm_apply (r p), ← hchart, ← map_mul, ← map_mul]
    change e ((e.symm (l p)).1 * rx * (e.symm (r p)).1,
      (e.symm (l p)).2 * 1 * (e.symm (r p)).2) = _
    rw [he]
    simp only [mul_one]
    rfl
  intro p hp
  let f : L F → ℂ := fun d => u (S d * (c p.2).val)
  have hfK : KernelSmooth F f := by
    intro d
    have H := KPLiteralChamber.literal_raw_group_chart_contDiffOn_source
      F ζ hζ u hu (S d * (c p.2).val)
    apply H.congr
    intro z hz
    change u (S (ell F z * d) * (c p.2).val) = _
    rw [hS, mul_assoc]
    congr 2
    exact (KPLiteralChamber.left_insertion F ζ hζ z).symm
  have hfA : AffineSmooth F f := (actualSmoothBridge F f).mp hfK
  have hj := two_sided_parameter_jets F f hfA bL bR hbL hbR n
  have hcont := hj p hp
  have hnear : ∀ᶠ q : ArchCoordinates F × P in 𝓝 p,
      (c p.2)⁻¹ * c q.2 ∈ U.toOpenSubgroup := by
    have hN : (U.toOpenSubgroup : Set _) ∈ 𝓝 (1 : KPGlobalTorusFunctionData.finitePart F ζ hζ) :=
      U.toOpenSubgroup.isOpen.mem_nhds U.toOpenSubgroup.one_mem
    exact ((continuous_const.mul (hc.comp continuous_snd)).continuousAt).preimage_mem_nhds
      (by simpa using hN)
  apply hcont.congr_of_eventuallyEq_of_mem ?_ hp
  filter_upwards [hnear.filter_mono nhdsWithin_le_nhds] with q hq
  apply congrArg (fun t => iteratedFDeriv ℝ n t q.1)
  funext x
  have hlevel : ((c p.2)⁻¹ * c q.2).val ∈ KPGlobalTorusFunctionData.globalLevel F ζ hζ U :=
    Subgroup.mem_map.mpr ⟨(c p.2)⁻¹ * c q.2, hq, rfl⟩
  rw [hsplit]
  dsimp only [f]
  have He := hU (S (bL q.2 * (fun w => Matrix.ProjGenLinGroup.mk (KPLiteralChamber.rightMatrix (x w))) * bR q.2) * (c p.2).val)
    ((c p.2)⁻¹ * c q.2).val hlevel
  simpa only [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc, mul_inv_cancel_left] using He

end DedekindZetaZeroFree.KPGlobalResidualConstruction.CanonicalComplexSmoothAction.TranslatedGenerators.NativeApproximation

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.Convolution.ArchimedeanRegularity
section








section

noncomputable section
open scoped NumberField Classical Topology
open NumberField
namespace DedekindZetaZeroFree.KPLiteralPeriod.HCCoreDensity.FiniteStageApproximation.ArchRegularity
open KPLiteralRaw

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

theorem right_translate_arch_slice_smooth
    (u : Functions F ζ hζ) (hu : Smooth F ζ hζ u)
    (g a : G F ζ hζ) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => u ((g * KPGlobalResidualConstruction.archChart F ζ hζ x) * a))
      (KPGlobalResidualConstruction.archDomain F) := by
  have hleft (b : G F ζ hζ) : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z => u (KPGlobalTorusBorelTwistCompatibility.groupArchChart F ζ hζ z * b))
      (KPGlobalTorusBorelTwistCompatibility.groupArchDomain F) := by
    apply contDiffOn_of_locally_contDiffOn
    intro z₀ hz₀
    obtain ⟨O, q, hO, hzO, hq, hqO, heq⟩ :=
      KPLiteralChamber.literal_group_chart_local_transition F ζ hζ b z₀ hz₀
    refine ⟨O, hO, hzO, ?_⟩
    have hc := (hu.2.1
      (KPGlobalTorusBorelTwistCompatibility.groupArchChart F ζ hζ z₀ * b)).comp hq hqO
    exact (hc.congr (fun z hz => congrArg u (heq z hz))).mono
      Set.inter_subset_right
  apply contDiffOn_of_locally_contDiffOn
  intro x₀ hx₀
  obtain ⟨O, q, hO, hxO, hq, hqO, heq⟩ :=
    KPLiteralChamber.literal_right_to_left_chart_local_transition F ζ hζ g x₀ hx₀
  refine ⟨O, hO, hxO, ?_⟩
  have hc := (hleft ((g * KPGlobalResidualConstruction.archChart F ζ hζ x₀) * a)).comp
    hq hqO
  apply (hc.congr (fun x hx => ?_)).mono Set.inter_subset_right
  rw [heq x hx, mul_assoc]
  rfl

end DedekindZetaZeroFree.KPLiteralPeriod.HCCoreDensity.FiniteStageApproximation.ArchRegularity

end

end

section

noncomputable section
open scoped NumberField Classical Topology
open NumberField MeasureTheory ValuativeRel
namespace DedekindZetaZeroFree.KPLiteralPeriod.HCCoreDensity.FiniteStageApproximation
open KPLiteralRaw

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

local instance convolutionArchBorelMeasurable (K : Subgroup (G F ζ hζ)) :
    MeasurableSpace K := borel K
local instance convolutionArchBorelSpace (K : Subgroup (G F ζ hζ)) :
    BorelSpace K := ⟨rfl⟩

theorem compact_convolution_arch_regular
    (K : Subgroup (G F ζ hζ)) (hK : IsCompact (K : Set (G F ζ hζ)))
    (μ : Measure K) [IsFiniteMeasure μ] (h : C(K, ℂ))
    (u : Functions F ζ hζ) (hu : Smooth F ζ hζ u) :
    ∀ g, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => compactConvolution F ζ hζ K μ h u
        (g * KPGlobalResidualConstruction.archChart F ζ hζ x))
      (KPGlobalResidualConstruction.archDomain F) := by
  letI : IsTopologicalGroup (G F ζ hζ) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  intro g
  let D := KPGlobalResidualConstruction.archDomain F
  have hD : IsOpen D := KPGlobalTorusBorelTwistCompatibility.groupArchDomain_open F
  let f : KPGlobalResidualConstruction.ArchCoordinates F → K → ℂ :=
    fun x k => h k * u ((g * KPGlobalResidualConstruction.archChart F ζ hζ x) * k.val)
  have hs (k : K) : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => u ((g * KPGlobalResidualConstruction.archChart F ζ hζ x) * k.val)) D :=
    ArchRegularity.right_translate_arch_slice_smooth F ζ hζ u hu g k.val
  have hf (k : K) : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => f x k) D :=
    contDiffOn_const.mul (hs k)
  change ContDiffOn ℝ (⊤ : ℕ∞) (fun x => ∫ k, f x k ∂μ) D
  apply KPSpatialSmoothing.ArchKernel.CompactJets.contDiffOn_average_of_taylor μ D hD f
    (fun x k => ftaylorSeriesWithin ℝ (fun x => f x k) D x)
  · intro k
    exact (hf k).ftaylorSeriesWithin hD.uniqueDiffOn
  · intro n
    have hj := ArchRegularity.continuous_parameter_arch_spatial_jets
      F ζ hζ u hu g (fun k : K => k.val) continuous_subtype_val n
    have hw := (h.continuous.comp continuous_snd).continuousOn.smul hj
    apply hw.congr
    intro p hp
    change iteratedFDerivWithin ℝ n (fun x => f x p.2) D p.1 = _
    rw [iteratedFDerivWithin_of_isOpen n hD hp.1]
    change iteratedFDeriv ℝ n (fun x => f x p.2) p.1 = h p.2 •
      iteratedFDeriv ℝ n
        (fun x => u ((g * KPGlobalResidualConstruction.archChart F ζ hζ x) * p.2.val)) p.1
    simpa only [f, smul_eq_mul] using
      (iteratedFDeriv_const_smul_apply'
        (((hs p.2).contDiffAt (hD.mem_nhds hp.1)).of_le (by simp))
        (a := h p.2))

end DedekindZetaZeroFree.KPLiteralPeriod.HCCoreDensity.FiniteStageApproximation

end

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.Convolution.AutomorphicKFiniteVectors
section







noncomputable section
open scoped NumberField Classical Topology
open NumberField MeasureTheory ValuativeRel
namespace DedekindZetaZeroFree.KPLiteralPeriod.HCCoreDensity.FiniteStageApproximation
open KPLiteralRaw

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

local instance finiteStageTopologicalGroup : IsTopologicalGroup (G F ζ hζ) :=
  (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
local instance finiteStageT2Space : T2Space (G F ζ hζ) :=
  (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).1

local instance finite_stage_approximation_borel_measurable (K : Subgroup (G F ζ hζ)) : MeasurableSpace K := borel K
local instance finiteStageApproximationBorelSpace (K : Subgroup (G F ζ hζ)) : BorelSpace K := ⟨rfl⟩

 theorem convolution_integrable
    (K : Subgroup (G F ζ hζ)) (hK : IsCompact (K : Set (G F ζ hζ)))
    (μ : Measure K) [IsFiniteMeasure μ] (h : C(K, ℂ))
    (u : Functions F ζ hζ) (hu : Continuous u) (g : G F ζ hζ) :
    Integrable (fun k : K => h k * u (g * k.val)) μ := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hc : Continuous (fun k : K => h k * u (g * k.val)) :=
    h.continuous.mul (hu.comp (continuous_const.mul continuous_subtype_val))
  simpa only [IntegrableOn, Measure.restrict_univ] using
    hc.continuousOn.integrableOn_compact (μ := μ) isCompact_univ

 def convolutionLinearMap
    (K : Subgroup (G F ζ hζ)) (hK : IsCompact (K : Set (G F ζ hζ)))
    (μ : Measure K) [IsFiniteMeasure μ]
    (u : Functions F ζ hζ) (hu : Continuous u) :
    C(K, ℂ) →ₗ[ℂ] Functions F ζ hζ where
  toFun h := compactConvolution F ζ hζ K μ h u
  map_add' h₁ h₂ := by
    ext g
    simp only [compactConvolution, ContinuousMap.add_apply, add_mul, Pi.add_apply]
    exact integral_add (convolution_integrable F ζ hζ K hK μ h₁ u hu g)
      (convolution_integrable F ζ hζ K hK μ h₂ u hu g)
  map_smul' c h := by
    ext g
    simp only [compactConvolution, ContinuousMap.smul_apply, smul_eq_mul,
      Pi.smul_apply, mul_assoc]
    exact integral_const_mul c _

private theorem convolution_rational_invariant
    (K : Subgroup (G F ζ hζ)) (μ : Measure K)
    (h : C(K, ℂ)) (u : Functions F ζ hζ)
    (hu : ∀ γ g, u (rationalLift F ζ hζ γ * g) = u g) :
    ∀ γ g, compactConvolution F ζ hζ K μ h u (rationalLift F ζ hζ γ * g) =
      compactConvolution F ζ hζ K μ h u g := by
  intro γ g
  apply integral_congr_ae
  filter_upwards with k
  simp only [mul_assoc, hu]

private theorem convolution_central_character
    (K : Subgroup (G F ζ hζ)) (μ : Measure K)
    (h : C(K, ℂ)) (u : Functions F ζ hζ)
    (hu : ∀ ε g, u (KPAdelicCoverRestrictedProduct.pglCentralInjection F ζ hζ ε * g) =
      (KPGlobalTorusFunctionData.iota F ζ hζ ε : ℂ) * u g) :
    ∀ ε g, compactConvolution F ζ hζ K μ h u
      (KPAdelicCoverRestrictedProduct.pglCentralInjection F ζ hζ ε * g) =
      (KPGlobalTorusFunctionData.iota F ζ hζ ε : ℂ) *
        compactConvolution F ζ hζ K μ h u g := by
  intro ε g
  simp only [compactConvolution, mul_assoc, hu]
  simp_rw [← mul_assoc, mul_comm (h _) (KPGlobalTorusFunctionData.iota F ζ hζ ε : ℂ),
    mul_assoc]
  exact integral_const_mul _ _

private theorem convolution_continuous
    (K : Subgroup (G F ζ hζ)) (hK : IsCompact (K : Set (G F ζ hζ)))
    (μ : Measure K) [IsFiniteMeasure μ] (h : C(K, ℂ))
    (u : Functions F ζ hζ) (hu : Continuous u) :
    Continuous (compactConvolution F ζ hζ K μ h u) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hc : Continuous (fun p : G F ζ hζ × K => h p.2 * u (p.1 * p.2.val)) :=
    (h.continuous.comp continuous_snd).mul
      (hu.comp (continuous_fst.mul (continuous_subtype_val.comp continuous_snd)))
  rw [← continuousOn_univ]
  exact continuousOn_integral_of_compact_support (μ := μ) isCompact_univ
    hc.continuousOn (fun _ _ _ hk => (hk (Set.mem_univ _)).elim)

private theorem kfinite_add
    (K : Subgroup (G F ζ hζ)) (f v : Functions F ζ hζ)
    (hf : KFinite F ζ hζ K f) (hv : KFinite F ζ hζ K v) :
    KFinite F ζ hζ K (f + v) := by
  obtain ⟨S, hS, hfS, hSinv⟩ := hf
  obtain ⟨T, hT, hvT, hTinv⟩ := hv
  let := hS
  let := hT
  refine ⟨S ⊔ T, inferInstance, Submodule.add_mem_sup hfS hvT, ?_⟩
  intro k w hw
  obtain ⟨s, hs, t, ht, rfl⟩ := Submodule.mem_sup.mp hw
  exact Submodule.add_mem_sup (hSinv k s hs) (hTinv k t ht)

private theorem kfinite_smul
    (K : Subgroup (G F ζ hζ)) (f : Functions F ζ hζ)
    (hf : KFinite F ζ hζ K f) (c : ℂ) :
    KFinite F ζ hζ K (c • f) := by
  obtain ⟨S, hS, hfS, hSinv⟩ := hf
  exact ⟨S, hS, S.smul_mem c hfS, hSinv⟩

private theorem matrix_coefficient_convolution_kfinite
    (K : Subgroup (G F ζ hζ)) (hK : IsCompact (K : Set (G F ζ hζ)))
    (μ : Measure K) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    (u : Functions F ζ hζ) (hu : Continuous u)
    (n : ℕ) (π : ContRepresentation ℂ K (EuclideanSpace ℂ (Fin n)))
    (hπ : Continuous π) (v w : EuclideanSpace ℂ (Fin n)) :
    KFinite F ζ hζ K (compactConvolution F ζ hζ K μ
      (TauCeti.ContRepresentation.matrixCoeff π hπ v w) u) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let L := (convolutionLinearMap F ζ hζ K hK μ u hu).comp
    (TauCeti.ContRepresentation.matrixCoeffₛₗ π hπ v)
  refine ⟨L.range, Module.Finite.range L, ⟨w, rfl⟩, ?_⟩
  intro a f hf
  obtain ⟨w', rfl⟩ := hf
  refine ⟨(π a⁻¹).adjoint w', ?_⟩
  ext g
  change (∫ k : K, TauCeti.ContRepresentation.matrixCoeff π hπ v
    ((π a⁻¹).adjoint w') k * u (g * k.val) ∂μ) =
    ∫ k : K, TauCeti.ContRepresentation.matrixCoeff π hπ v w' k *
      u ((g * a.val) * k.val) ∂μ
  rw [← integral_mul_left_eq_self (fun k : K =>
    TauCeti.ContRepresentation.matrixCoeff π hπ v ((π a⁻¹).adjoint w') k *
      u (g * k.val)) a]
  apply integral_congr_ae
  filter_upwards with k
  have heq : TauCeti.ContRepresentation.matrixCoeff π hπ v ((π a⁻¹).adjoint w')
      (a * k) = TauCeti.ContRepresentation.matrixCoeff π hπ v w' k := by
    simp only [TauCeti.ContRepresentation.matrixCoeff_apply,
      ContinuousLinearMap.adjoint_inner_right]
    congr 1
    rw [← mul_apply_eq_comp, ← map_mul]
    simp
  rw [heq]
  simp only [Subgroup.coe_mul, mul_assoc]

private theorem representative_convolution_kfinite
    (K : Subgroup (G F ζ hζ)) (hK : IsCompact (K : Set (G F ζ hζ)))
    (μ : Measure K) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    (h : C(K, ℂ)) (hh : h ∈ TauCeti.representativeSubmodule ℂ K)
    (u : Functions F ζ hζ) (hu : Continuous u) :
    KFinite F ζ hζ K (compactConvolution F ζ hζ K μ h u) := by
  rw [TauCeti.representativeSubmodule_eq_span] at hh
  induction hh using Submodule.span_induction with
  | mem h hh =>
      obtain ⟨n, π, hπ, v, w, rfl⟩ := TauCeti.isRepresentative_iff.mp hh
      exact matrix_coefficient_convolution_kfinite F ζ hζ K hK μ u hu n π hπ v w
  | zero =>
      refine ⟨⊥, inferInstance, ?_, ?_⟩
      · rw [Submodule.mem_bot]
        ext g
        simp [compactConvolution]
      · intro k v hv
        rw [Submodule.mem_bot] at hv ⊢
        rw [hv, map_zero]
  | add h₁ h₂ _ _ ih₁ ih₂ =>
      change KFinite F ζ hζ K ((convolutionLinearMap F ζ hζ K hK μ u hu) (h₁ + h₂))
      rw [map_add]
      exact kfinite_add F ζ hζ K _ _ ih₁ ih₂
  | smul c h _ ih =>
      change KFinite F ζ hζ K ((convolutionLinearMap F ζ hζ K hK μ u hu) (c • h))
      rw [map_smul]
      exact kfinite_smul F ζ hζ K _ ih c

theorem representative_convolution_automorphic_kfinite
    (K : Subgroup (G F ζ hζ)) (hK : IsCompact (K : Set (G F ζ hζ)))
    (μ : Measure K) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    (h : C(K, ℂ)) (hh : h ∈ TauCeti.representativeSubmodule ℂ K)
    (u : Functions F ζ hζ) (hu : Automorphic F ζ hζ u) :
    Automorphic F ζ hζ (compactConvolution F ζ hζ K μ h u) ∧
      KFinite F ζ hζ K (compactConvolution F ζ hζ K μ h u) := by
  refine ⟨⟨?_, convolution_rational_invariant F ζ hζ K μ h u hu.2.1,
    convolution_central_character F ζ hζ K μ h u hu.2.2⟩,
    representative_convolution_kfinite F ζ hζ K hK μ h hh u hu.1.1⟩
  refine ⟨convolution_continuous F ζ hζ K hK μ h u hu.1.1,
    compact_convolution_arch_regular F ζ hζ K hK μ h u hu.1, ?_⟩
  obtain ⟨U, hU⟩ := hu.1.2.2
  obtain ⟨V, hV⟩ := compact_uniform_conjugated_finite_level F ζ hζ
    (K : Set (G F ζ hζ)) hK U
  refine ⟨V, ?_⟩
  intro g a ha
  apply integral_congr_ae
  filter_upwards with k
  have hk := hV k.val k.property a ha
  have heq : (g * a) * k.val =
      (g * k.val) * (k.val⁻¹ * a * k.val) := by group
  rw [heq, hU (g * k.val) (k.val⁻¹ * a * k.val) hk]

end DedekindZetaZeroFree.KPLiteralPeriod.HCCoreDensity.FiniteStageApproximation

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.Residual.SmoothAutomorphicAveraging
section







noncomputable section
open scoped Classical NumberField Topology
open MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.ResidualRawAverage
open KPLiteralRaw KPLiteralPeriod.HCCoreDensity.FiniteStageApproximation
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
local instance : IsTopologicalGroup (G F ζ hζ) :=
  (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
local instance (K : Subgroup (G F ζ hζ)) : MeasurableSpace K := borel K
local instance (K : Subgroup (G F ζ hζ)) : BorelSpace K := ⟨rfl⟩

def average (K : Subgroup (G F ζ hζ)) (μ : Measure K) (f : G F ζ hζ → ℂ) : G F ζ hζ → ℂ :=
  fun g => ∫ k : K, f (g*k.val) ∂μ

theorem average_continuous (K : Subgroup (G F ζ hζ))
    (hK : IsCompact (K : Set (G F ζ hζ))) (μ : Measure K) [IsFiniteMeasure μ]
    (f : G F ζ hζ → ℂ) (hf : Continuous f) : Continuous (average F ζ hζ K μ f) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hc : Continuous (fun p : G F ζ hζ × K => f (p.1*p.2.val)) :=
    hf.comp (continuous_fst.mul (continuous_subtype_val.comp continuous_snd))
  rw [← continuousOn_univ]
  exact continuousOn_integral_of_compact_support (μ := μ) isCompact_univ
    hc.continuousOn (fun _ _ _ hk => (hk (Set.mem_univ _)).elim)

theorem average_smooth (K : Subgroup (G F ζ hζ))
    (hK : IsCompact (K : Set (G F ζ hζ))) (μ : Measure K) [IsFiniteMeasure μ]
    (f : G F ζ hζ → ℂ) (hf : Smooth F ζ hζ f) : Smooth F ζ hζ (average F ζ hζ K μ f) := by
  obtain ⟨U,hU⟩ := hf.2.2
  obtain ⟨V,hV⟩ := compact_uniform_conjugated_finite_level F ζ hζ (K : Set _) hK U
  refine ⟨average_continuous F ζ hζ K hK μ f hf.1, ?_, V, ?_⟩
  · have hs := compact_convolution_arch_regular F ζ hζ K hK μ (1 : C(K,ℂ)) f hf
    simpa only [compactConvolution, ContinuousMap.one_apply, one_mul, average] using hs
  · intro g u hu
    apply integral_congr_ae
    filter_upwards with k
    have he : (g*u)*k.val = (g*k.val)*(k.val⁻¹*u*k.val) := by group
    rw [he,hU _ _ (hV k.val k.property u hu)]

theorem average_automorphic (K : Subgroup (G F ζ hζ))
    (hK : IsCompact (K : Set (G F ζ hζ))) (μ : Measure K) [IsFiniteMeasure μ]
    (f : G F ζ hζ → ℂ) (hf : Automorphic F ζ hζ f) :
    Automorphic F ζ hζ (average F ζ hζ K μ f) := by
  refine ⟨average_smooth F ζ hζ K hK μ f hf.1, ?_, ?_⟩
  · intro γ g
    apply integral_congr_ae
    filter_upwards with k
    rw [mul_assoc,hf.2.1]
  · intro ε g
    unfold average
    simp_rw [mul_assoc,hf.2.2]
    exact integral_const_mul _ _

theorem average_fixed (K : Subgroup (G F ζ hζ)) (μ : Measure K)
    [μ.IsMulLeftInvariant] (f : G F ζ hζ → ℂ) (g : G F ζ hζ) (k : K) :
    average F ζ hζ K μ f (g*k.val) = average F ζ hζ K μ f g := by
  unfold average
  simp_rw [mul_assoc]
  exact integral_mul_left_eq_self (μ := μ) (fun a : K => f (g*a.val)) k
end DedekindZetaZeroFree.FourierContinuation.ResidualRawAverage

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.CompactConvolution.ArchimedeanJets
section







noncomputable section
open scoped Classical NumberField Topology
open MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.ResidualConvolutionJets
open KPLiteralRaw KPLiteralPeriod.HCCoreDensity.FiniteStageApproximation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
local instance (K : Subgroup (G F ζ hζ)) : MeasurableSpace K := borel K
local instance (K : Subgroup (G F ζ hζ)) : BorelSpace K := ⟨rfl⟩
theorem compact_convolution_arch_jets
    (K : Subgroup (G F ζ hζ)) (hK : IsCompact (K : Set (G F ζ hζ)))
    (μ : Measure K) [IsFiniteMeasure μ] (h : C(K, ℂ))
    (u : Functions F ζ hζ) (hu : Smooth F ζ hζ u) :
    ∀ g n x, x ∈ KPGlobalResidualConstruction.archDomain F →
      iteratedFDerivWithin ℝ n
        (fun x => compactConvolution F ζ hζ K μ h u
          (g * KPGlobalResidualConstruction.archChart F ζ hζ x))
        (KPGlobalResidualConstruction.archDomain F) x =
      ∫ k : K, iteratedFDerivWithin ℝ n
        (fun x => h k * u ((g * KPGlobalResidualConstruction.archChart F ζ hζ x) * k.val))
        (KPGlobalResidualConstruction.archDomain F) x ∂μ := by
  letI : IsTopologicalGroup (G F ζ hζ) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  intro g n x hx
  let D := KPGlobalResidualConstruction.archDomain F
  have hD : IsOpen D := KPGlobalTorusBorelTwistCompatibility.groupArchDomain_open F
  let f : KPGlobalResidualConstruction.ArchCoordinates F → K → ℂ :=
    fun x k => h k * u ((g * KPGlobalResidualConstruction.archChart F ζ hζ x) * k.val)
  have hs (k : K) : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => u ((g * KPGlobalResidualConstruction.archChart F ζ hζ x) * k.val)) D :=
    ArchRegularity.right_translate_arch_slice_smooth F ζ hζ u hu g k.val
  have hf (k : K) : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => f x k) D :=
    contDiffOn_const.mul (hs k)
  have ht : HasFTaylorSeriesUpToOn (⊤ : ℕ∞) (fun x => ∫ k, f x k ∂μ)
      (fun x m => ∫ k, ftaylorSeriesWithin ℝ (fun x => f x k) D x m ∂μ) D := by
    apply ResidualAverageJets.hasTaylor_average μ D hD f
      (fun x k => ftaylorSeriesWithin ℝ (fun x => f x k) D x)
    · intro k
      exact (hf k).ftaylorSeriesWithin hD.uniqueDiffOn
    · intro n
      have hj := ArchRegularity.continuous_parameter_arch_spatial_jets
        F ζ hζ u hu g (fun k : K => k.val) continuous_subtype_val n
      have hw := (h.continuous.comp continuous_snd).continuousOn.smul hj
      apply hw.congr
      intro p hp
      change iteratedFDerivWithin ℝ n (fun x => f x p.2) D p.1 = _
      rw [iteratedFDerivWithin_of_isOpen n hD hp.1]
      change iteratedFDeriv ℝ n (fun x => f x p.2) p.1 = h p.2 •
        iteratedFDeriv ℝ n
          (fun x => u ((g * KPGlobalResidualConstruction.archChart F ζ hζ x) * p.2.val)) p.1
      simpa only [f, smul_eq_mul] using
        (iteratedFDeriv_const_smul_apply'
          (((hs p.2).contDiffAt (hD.mem_nhds hp.1)).of_le (by simp))
          (a := h p.2))
  exact (ht.eq_iteratedFDerivWithin_of_uniqueDiffOn (by simp) hD.uniqueDiffOn hx).symm

end DedekindZetaZeroFree.FourierContinuation.ResidualConvolutionJets

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.HarishChandraHeckeCore.FiniteDimensionalCompactOrbits
section






noncomputable section
open MeasureTheory
open scoped Classical NumberField ENNReal NNReal Topology BigOperators
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.KPGlobalResidualKernel.ScatteringResidue.SourceCoreCompactOrbit
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {D : KPMsRationalCompactCrossPairing.Iwasawa F ζ hζ}

private theorem source_raw_compact_orbit_finiteDimensional
    (f : KPMsRationalCompactCrossPairing.Vplus F ζ hζ D) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range
      (fun k : D.K => fun g => f.val.val (g * k.val)))) := by
  let i := (KPGlobalTorusFunctionData.BorelFunctions F ζ hζ
    (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0)).subtype
  let orbit := fun v : KPMsRationalCompactCrossPairing.Source F ζ hζ 0 =>
    Submodule.span ℂ (Set.range (fun k : D.K => fun g => v.val (g * k.val)))
  change FiniteDimensional ℂ (orbit f.val)
  apply Submodule.iSup_induction _ (motive := fun v => FiniteDimensional ℂ (orbit v)) f.property
  · intro U v hv
    apply Submodule.iSup_induction _ (motive := fun v => FiniteDimensional ℂ (orbit v)) hv
    · intro τ v hv
      letI := τ.finiteDimensional
      have hle : orbit v ≤ τ.space.map i := by
        apply Submodule.span_le.mpr
        rintro _ ⟨k, rfl⟩
        refine Submodule.mem_map.mpr ⟨_, τ.invariant k _ (show v ∈ τ.space from hv.2), rfl⟩
      exact Submodule.finiteDimensional_of_le hle
    · have hle : orbit 0 ≤ (⊥ : Submodule ℂ (KPMsRationalCompactCrossPairing.G F ζ hζ → ℂ)) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨k, rfl⟩
        exact Submodule.zero_mem _
      exact Submodule.finiteDimensional_of_le hle
    · intro v w hv hw
      letI := hv
      letI := hw
      have hle : orbit (v + w) ≤ orbit v ⊔ orbit w := by
        apply Submodule.span_le.mpr
        rintro _ ⟨k, rfl⟩
        exact Submodule.add_mem _
          (Submodule.mem_sup_left (Submodule.subset_span ⟨k, rfl⟩))
          (Submodule.mem_sup_right (Submodule.subset_span ⟨k, rfl⟩))
      exact Submodule.finiteDimensional_of_le hle
  · have hle : orbit 0 ≤ (⊥ : Submodule ℂ (KPMsRationalCompactCrossPairing.G F ζ hζ → ℂ)) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨k, rfl⟩
      exact Submodule.zero_mem _
    exact Submodule.finiteDimensional_of_le hle
  · intro v w hv hw
    letI := hv
    letI := hw
    have hle : orbit (v + w) ≤ orbit v ⊔ orbit w := by
      apply Submodule.span_le.mpr
      rintro _ ⟨k, rfl⟩
      exact Submodule.add_mem _
        (Submodule.mem_sup_left (Submodule.subset_span ⟨k, rfl⟩))
        (Submodule.mem_sup_right (Submodule.subset_span ⟨k, rfl⟩))
    exact Submodule.finiteDimensional_of_le hle

theorem source_finiteDimensional
    (f : KPMsRationalCompactCrossPairing.Vplus F ζ hζ D) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range
      (fun k : D.K => fun g => f.val.val (g * k.val)))) :=
  source_raw_compact_orbit_finiteDimensional f

end DedekindZetaZeroFree.KPGlobalResidualKernel.ScatteringResidue.SourceCoreCompactOrbit

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.CompactOrbits.FiniteDimensionality
section






noncomputable section
open MeasureTheory
open scoped Classical NumberField ENNReal NNReal Topology BigOperators
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.KPGlobalResidualKernel.ScatteringResidue
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {T : KPMsRationalCompactCrossPairing.ModelData F ζ hζ}
variable {D : KPMsRationalCompactCrossPairing.Iwasawa F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}
variable (A : KPMsRationalCompactCrossPairing.RawCompactComparison F ζ hζ T D R P H)

variable {S : Submodule ℂ (KPMsFixedHaarDisintegration.X F ζ hζ → ℂ)}

theorem source_raw_compact_orbit_finiteDimensional_public
    (f : KPMsRationalCompactCrossPairing.Vplus F ζ hζ D) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range
      (fun k : D.K => fun g => f.val.val (g * k.val)))) :=
  SourceCoreCompactOrbit.source_finiteDimensional f

end DedekindZetaZeroFree.KPGlobalResidualKernel.ScatteringResidue

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.RankOne.HarmonicPolynomials.CompactGenerator
section






noncomputable section
namespace DedekindZetaZeroFree.HarmonicVendor
open KPCplxCharacterHaar KPCplxHarmonicIntertwinerSpectrum MvPolynomial
open scoped BigOperators

abbrev compactMatrix := RepresentationTheory.KPSmoothCoreCasimirEnergy.InfinitesimalAction.compactMatrix

def L (i : Fin 3) (p : Polynomial) : Polynomial :=
  X (i + 1) * pderiv (i + 2) p - X (i + 2) * pderiv (i + 1) p
 def E (p : Polynomial) : Polynomial := ∑ i : Fin 3, X i * pderiv i p

def polynomialCasimir (p : Polynomial) : Polynomial := -(∑ i : Fin 3, L i (L i p))

private theorem polynomialCasimir_eq (p : Polynomial) :
    polynomialCasimir p = E (E p) + E p -
      (∑ i : Fin 3, X i ^ 2) * polynomialLaplacian p := by
  simp only [polynomialCasimir, L, E, polynomialLaplacian, Fin.sum_univ_three,
    LinearMap.add_apply, LinearMap.comp_apply, Derivation.coeFn_coe,
    map_add, map_sub, pderiv_mul, Fin.reduceAdd, pderiv_X, Pi.single_apply]
  norm_num
  ring

theorem polynomialCasimir_harmonic (ℓ : ℕ) (p : Polynomial)
    (hp : p ∈ harmonicPolynomials ℓ) :
    polynomialCasimir p = ((ℓ : ℂ) * ((ℓ : ℂ) + 1)) • p := by
  have he : E p = ℓ • p :=
    (MvPolynomial.mem_homogeneousSubmodule ℓ p).mp hp.1 |>.sum_X_mul_pderiv
  have hee : E (E p) = ℓ • (ℓ • p) := by
    calc
      E (E p) = E (ℓ • p) := by rw [he]
      _ = ℓ • E p := by
        simp only [E, Fin.sum_univ_three, map_nsmul]
        simp only [nsmul_eq_mul]
        ring
      _ = ℓ • (ℓ • p) := by rw [he]
  have hl : polynomialLaplacian p = 0 := hp.2
  rw [polynomialCasimir_eq, hee, he, hl, mul_zero, sub_zero]
  simp only [nsmul_eq_mul, smul_eq_C_mul, map_mul, map_add, map_natCast, map_one]
  ring

private theorem L_smul (i : Fin 3) (c : ℂ) (p : Polynomial) :
    L i (c • p) = c • L i p := by
  simp only [L, smul_eq_C_mul, pderiv_C_mul]
  ring

def compactAxis (j : Fin 3) : Fin 3 := ![2, 0, 1] j
def compactCoefficient (j : Fin 3) : ℂ :=
  ![(Real.sqrt 2 : ℂ), (Real.sqrt 2 : ℂ), -(Real.sqrt 2 : ℂ)] j

def A (j : Fin 3) (p : Polynomial) : Polynomial :=
  compactCoefficient j • L (compactAxis j) p

theorem A_casimir (p : Polynomial) :
    -(∑ j : Fin 3, A j (A j p)) = (2 : ℂ) • polynomialCasimir p := by
  have hs : (Real.sqrt 2 : ℂ)^2 = 2 := by
    norm_cast
    norm_num
  have hc (j : Fin 3) : compactCoefficient j * compactCoefficient j = 2 := by
    fin_cases j <;> norm_num [compactCoefficient, ← pow_two, hs]
  simp only [A, L_smul, smul_smul, hc]
  simp [compactAxis, polynomialCasimir, Fin.sum_univ_three, smul_add, smul_neg,
    add_comm, add_left_comm, add_assoc]

theorem A_casimir_harmonic (ℓ : ℕ) (p : Harmonic ℓ) :
    -(∑ j : Fin 3, A j (A j p)) = (2 * (ℓ : ℂ) * ((ℓ : ℂ) + 1)) • (p : Polynomial) := by
  rw [A_casimir, polynomialCasimir_harmonic ℓ p p.property, smul_smul]
  congr 1
  ring

end DedekindZetaZeroFree.HarmonicVendor

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.Complex.CompactProjectorWords
section









noncomputable section

namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualRaisingLocal

open MeasureTheory

namespace CompactInterpolation

set_option backward.isDefEq.respectTransparency false

open KPCplxCharacterHaar KPCplxHarmonicIntertwinerSpectrum
open KPCplxHarmonicExtraction
open scoped BigOperators

private theorem restriction_bridge : polynomialCompactRestriction =
    KPCplxIntertwinerEigenvalues.polynomialCompactRestriction := rfl

def eigenvalue (m : ℕ) : ℂ := 2 * (m : ℂ) * ((m : ℂ) + 1)

private theorem eigenvalue_injective : Function.Injective eigenvalue := by
  intro m n he
  have hr := congrArg Complex.re he
  norm_num [eigenvalue, Complex.mul_re, Complex.mul_im] at hr
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have heq : (m : ℝ) = n := by nlinarith
  exact_mod_cast heq

def projectorPolynomial (N ℓ : ℕ) : Polynomial ℂ :=
  if ℓ ≤ N then Lagrange.basis (Finset.range (N + 1)) eigenvalue ℓ else 0

theorem projectorPolynomial_eval (N ℓ m : ℕ) (hm : m ≤ N) :
    (projectorPolynomial N ℓ).eval (eigenvalue m) = if m = ℓ then 1 else 0 := by
  classical
  by_cases hℓ : ℓ ≤ N
  · simp only [projectorPolynomial, if_pos hℓ]
    by_cases he : m = ℓ
    · subst m
      rw [Lagrange.eval_basis_self eigenvalue_injective.injOn
        (Finset.mem_range.mpr (by omega)), if_pos rfl]
    · rw [Lagrange.eval_basis_of_ne (Ne.symm he) (Finset.mem_range.mpr (by omega)),
        if_neg he]
  · have he : m ≠ ℓ := by omega
    simp [projectorPolynomial, hℓ, he]

def compactGeneratorEnd (j : Fin 3) : Module.End ℂ HarmonicVendor.Polynomial where
  toFun := HarmonicVendor.A j
  map_add' := by
    intro p q
    simp only [HarmonicVendor.A, HarmonicVendor.L, map_add, MvPolynomial.smul_eq_C_mul]
    ring
  map_smul' := by
    intro c p
    simp only [HarmonicVendor.A, HarmonicVendor.L, MvPolynomial.smul_eq_C_mul,
      MvPolynomial.pderiv_C_mul, RingHom.id_apply]
    ring

def pauliCasimir : Module.End ℂ HarmonicVendor.Polynomial :=
  -(∑ j : Fin 3, compactGeneratorEnd j * compactGeneratorEnd j)

private theorem pauliCasimir_apply (p : HarmonicVendor.Polynomial) :
    pauliCasimir p = -(∑ j : Fin 3, HarmonicVendor.A j (HarmonicVendor.A j p)) := by
  simp [pauliCasimir, compactGeneratorEnd, Module.End.mul_apply]

theorem projector_harmonic (N ℓ m : ℕ) (hm : m ≤ N)
    (p : HarmonicVendor.Polynomial) (hp : p ∈ harmonicPolynomials m) :
    (Polynomial.aeval pauliCasimir (projectorPolynomial N ℓ)) p =
      if m = ℓ then p else 0 := by
  have he : pauliCasimir p = eigenvalue m • p := by
    rw [pauliCasimir_apply]
    exact HarmonicVendor.A_casimir_harmonic m ⟨p, hp⟩
  rw [Module.End.aeval_apply_of_mem_apply_eq_smul he,
    projectorPolynomial_eval N ℓ m hm]
  split <;> simp_all

theorem character_eq_interpolation_harmonic
    (μ : Measure ComplexSU2) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    (N ℓ m : ℕ) (hm : m ≤ N) (p : HarmonicVendor.Polynomial)
    (hp : p ∈ harmonicPolynomials m) (k : ComplexSU2) :
    (2 * ℓ + 1 : ℂ) *
      (∫ t : ComplexSU2, star (su2HarmonicCharacter ℓ t) *
        polynomialCompactRestriction p (k * t) ∂μ) =
      polynomialCompactRestriction
        ((Polynomial.aeval pauliCasimir (projectorPolynomial N ℓ)) p) k := by
  rw [projector_harmonic N ℓ m hm p hp]
  simp_rw [restriction_bridge]
  by_cases he : m = ℓ
  · subst m
    simpa using CompactPolynomial.harmonic_character_projection_diagonal
      μ inferInstance inferInstance ℓ p hp k
  · rw [if_neg he, map_zero, Pi.zero_apply,
      CompactPolynomial.harmonic_character_projection_off_diagonal
        μ inferInstance inferInstance ℓ m he p hp k, mul_zero]

section FixedWords

variable {A : Type*} [Ring A] [Algebra ℂ A]

def compactWord (D : Fin 3 → A) (u : List (Fin 3)) : A :=
  u.foldr (fun j T => D j * T) 1

private theorem compactWord_append (D : Fin 3 → A)
    (u v : List (Fin 3)) : compactWord D (u ++ v) = compactWord D u * compactWord D v := by
  induction u with
  | nil => simp [compactWord]
  | cons j u ih =>
      simp only [compactWord, List.cons_append, List.foldr_cons] at *
      rw [ih, mul_assoc]

 def wordSpan (D : Fin 3 → A) : Submodule ℂ (A) :=
  Submodule.span ℂ (Set.range (compactWord D))

private theorem wordSpan_word (D : Fin 3 → A) (u : List (Fin 3)) :
    compactWord D u ∈ wordSpan D := Submodule.subset_span ⟨u, rfl⟩

private theorem wordSpan_mul (D : Fin 3 → A)
    {x y : A} (hx : x ∈ wordSpan D) (hy : y ∈ wordSpan D) :
    x * y ∈ wordSpan D := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨u, rfl⟩ := hx
      induction hy using Submodule.span_induction with
      | mem y hy =>
          obtain ⟨v, rfl⟩ := hy
          rw [← compactWord_append]
          exact wordSpan_word D _
      | zero => simpa using (wordSpan D).zero_mem
      | add x y hx hy ihx ihy =>
          rw [mul_add]
          exact (wordSpan D).add_mem ihx ihy
      | smul c x hx ih =>
          rw [mul_smul_comm]
          exact (wordSpan D).smul_mem c ih
  | zero => simpa using (wordSpan D).zero_mem
  | add x y hx hy ihx ihy =>
      rw [add_mul]
      exact (wordSpan D).add_mem ihx ihy
  | smul c x hx ih =>
      rw [smul_mul_assoc]
      exact (wordSpan D).smul_mem c ih

private theorem casimir_mem_wordSpan (D : Fin 3 → A) :
    -(∑ j : Fin 3, D j * D j) ∈ wordSpan D := by
  apply (wordSpan D).neg_mem
  apply (wordSpan D).sum_mem
  intro j hj
  simpa [compactWord] using wordSpan_word D [j, j]

theorem polynomial_compact_words (D : Fin 3 → A) (p : Polynomial ℂ) :
    ∃ (n : ℕ) (u : Fin n → List (Fin 3)) (c : Fin n → ℂ),
      Polynomial.aeval (-(∑ j : Fin 3, D j * D j)) p =
        ∑ j, c j • compactWord D (u j) := by
  classical
  let C := -(∑ j : Fin 3, D j * D j)
  have hC : C ∈ wordSpan D := casimir_mem_wordSpan D
  have hpow (a : ℕ) : C ^ a ∈ wordSpan D := by
    induction a with
    | zero => simpa [compactWord] using wordSpan_word D []
    | succ a ih => rw [pow_succ]; exact wordSpan_mul D ih hC
  have hp : Polynomial.aeval C p ∈ wordSpan D := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
        rw [map_add]
        exact (wordSpan D).add_mem hp hq
    | monomial a c =>
        rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
          smul_mul_assoc, one_mul]
        exact (wordSpan D).smul_mem c (hpow a)
  obtain ⟨b, hb⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hp
  let e := b.support.equivFin.symm
  refine ⟨b.support.card, fun j => (e j).val, fun j => b (e j).val, ?_⟩
  rw [← hb]
  change (∑ a ∈ b.support, b a • compactWord D a) = _
  rw [← Finset.sum_coe_sort b.support, ← e.sum_comp]

theorem universal_polynomial_compact_words (p : Polynomial ℂ) :
    ∃ (n : ℕ) (u : Fin n → List (Fin 3)) (c : Fin n → ℂ),
      ∀ {A : Type*} [Ring A] [Algebra ℂ A] (D : Fin 3 → A),
        Polynomial.aeval (-(∑ j : Fin 3, D j * D j)) p =
          ∑ j, c j • compactWord D (u j) := by
  obtain ⟨n, u, c, he⟩ := polynomial_compact_words (FreeAlgebra.ι ℂ : Fin 3 → FreeAlgebra ℂ (Fin 3)) p
  refine ⟨n, u, c, fun {A} _ _ D => ?_⟩
  let φ := FreeAlgebra.lift ℂ D
  have hι (j : Fin 3) : φ (FreeAlgebra.ι ℂ j) = D j := FreeAlgebra.lift_ι_apply D j
  have hword (v : List (Fin 3)) :
      φ (compactWord (FreeAlgebra.ι ℂ) v) = compactWord D v := by
    induction v with
    | nil => simp [compactWord]
    | cons j v ih =>
        simp only [compactWord, List.foldr_cons, map_mul, FreeAlgebra.lift_ι_apply] at *
        rw [ih, hι]
  have hh := congrArg φ he
  rw [← Polynomial.aeval_algHom_apply] at hh
  simpa only [map_neg, map_sum, map_mul, hι, map_smul, hword] using hh

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

variable {α : Type*}

end FixedWords

section ActualRealWords

open KPCplxPrincipalSeriesCharts KPContHolomorphicKGeneration

end ActualRealWords

end CompactInterpolation

namespace CompactOrbitProof
open KPCplxPrincipalSeriesCharts KPCplxCharacterHaar KPContHolomorphicKGeneration
open KPCplxIntertwinerEigenvalues
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false

private theorem entire_eq_of_real {f h : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f Set.univ) (hh : AnalyticOnNhd ℂ h Set.univ)
    (he : ∀ t : ℝ, f t = h t) : f = h := by
  have hc : (0 : ℂ) ∈ closure ({z | f z = h z} \ {0}) := by
    apply mem_closure_of_tendsto
      (Complex.continuous_ofReal.tendsto 0 |>.comp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
    apply Filter.Eventually.of_forall
    intro n
    refine ⟨he _, ?_⟩
    simp only [Set.mem_singleton_iff, Function.comp_apply, Complex.ofReal_eq_zero]
    positivity
  exact funext (fun z => hf.eqOn_of_preconnected_of_mem_closure hh
    isPreconnected_univ (Set.mem_univ 0) hc (Set.mem_univ z))

private theorem ratio_pos (g : ComplexGL2) : 0 < sphericalRatio g := by
  have hm := bottomRowMass_eq (g : Mat)
  have hb : 0 < bottomRowNormSq g := by
    by_contra h
    have hn : bottomRowNormSq g = 0 := le_antisymm (not_lt.mp h) (by
      unfold bottomRowNormSq; positivity)
    have h10 : (g : Mat) 1 0 = 0 := norm_eq_zero.mp (by
      dsimp [bottomRowNormSq] at hn
      nlinarith [norm_nonneg ((g : Mat) 1 0), norm_nonneg ((g : Mat) 1 1)])
    have h11 : (g : Mat) 1 1 = 0 := norm_eq_zero.mp (by
      dsimp [bottomRowNormSq] at hn
      nlinarith [norm_nonneg ((g : Mat) 1 0), norm_nonneg ((g : Mat) 1 1)])
    exact Matrix.GeneralLinearGroup.det_ne_zero g (by rw [Matrix.det_fin_two, h10, h11]; ring)
  exact div_pos (norm_pos_iff.mpr (Units.ne_zero _)) hb

private theorem spherical_real (t : ℝ) (g : ComplexGL2) :
    complexSpherical t g = sphericalSection (positiveParameter + t) g := by
  change Complex.exp (_ * (Real.log (sphericalRatio g) : ℂ)) =
    ((sphericalRatio g ^ (1 + 2 * (positiveParameter + t)) : ℝ) : ℂ)
  rw [Real.rpow_def_of_pos (ratio_pos g), Complex.ofReal_exp]
  congr 1
  push_cast
  ring

private theorem word_real (w : RealLieWord) (t : ℝ) (g : ComplexGL2) :
    complexSphericalWord w t g =
      rightWord (positiveParameter + t) w (sphericalSection (positiveParameter + t)) g := by
  have hw (f : PrincipalSeries (positiveParameter + t)) :
      (rightWord (positiveParameter + t) w f : ComplexGL2 → ℂ) =
        w.foldr (fun X h => rightLieFunction X h) (f : ComplexGL2 → ℂ) := by
    induction w with
    | nil => rfl
    | cons X w ih =>
        change rightLieFunction X ↑(rightWord (positiveParameter + t) w f) = _
        rw [ih]; rfl
  unfold complexSphericalWord
  rw [show complexSpherical (t : ℂ) =
    (sphericalSection (positiveParameter + t) : ComplexGL2 → ℂ) from funext (spherical_real t)]
  exact congrFun (hw _).symm g

private theorem word_factor (w : RealLieWord) (s : ℂ) (g : ComplexGL2)
    (a d : ℂˣ) (b : ℂ) (k : ComplexSU2)
    (hg : g = upperTriangular a d b * complexSU2Embedding k) :
    complexSphericalWord w s g = complexSpherical s g *
      complexSphericalWord w s (complexSU2Embedding k) := by
  have hr : ∀ t : ℝ, complexSphericalWord w t g = complexSpherical t g *
      complexSphericalWord w t (complexSU2Embedding k) := by
    intro t
    rw [word_real, word_real, hg,
      (rightWord (positiveParameter + t) w (sphericalSection (positiveParameter + t))).property.1]
    rw [spherical_real, (sphericalSection (positiveParameter + t)).property.1]
    have hs := RepresentationTheory.KPContHolomorphicKGenerationProve.RaisingCalculation.spherical_compact
      (positiveParameter + t) k
    rw [hs, mul_one]
  have hs : AnalyticOnNhd ℂ (fun z => complexSpherical z g) Set.univ :=
    complexSphericalWord_holomorphic [] g
  exact congrFun (entire_eq_of_real (complexSphericalWord_holomorphic w g)
    (hs.mul (complexSphericalWord_holomorphic w (complexSU2Embedding k))) hr) s

private theorem band_polynomial (N : ℕ) (f : PrincipalSeries positiveParameter)
    (hf : f ∈ (Finset.range (N + 1)).sup (harmonicKType positiveParameter)) :
    ∃ p : HarmonicVendor.Polynomial,
      p ∈ (Finset.range (N + 1)).sup KPCplxHarmonicIntertwinerSpectrum.harmonicPolynomials ∧
      compactRestriction positiveParameter f = polynomialCompactRestriction p := by
  let I := Finset.range (N + 1)
  have ha : ∀ f ∈ I.sup (harmonicKType positiveParameter), ∃ p : HarmonicVendor.Polynomial,
      p ∈ I.sup KPCplxHarmonicIntertwinerSpectrum.harmonicPolynomials ∧
      compactRestriction positiveParameter f = polynomialCompactRestriction p := by
    apply Finset.sup_induction (p := fun S : Submodule ℂ (PrincipalSeries positiveParameter) =>
      ∀ f ∈ S, ∃ p : HarmonicVendor.Polynomial,
        p ∈ I.sup KPCplxHarmonicIntertwinerSpectrum.harmonicPolynomials ∧
        compactRestriction positiveParameter f = polynomialCompactRestriction p)
    · intro f hf
      have he : f = 0 := by simpa using hf
      subst f
      exact ⟨0, Submodule.zero_mem _, by simp⟩
    · intro S hS T hT f hf
      obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hf
      obtain ⟨p, hp, he⟩ := hS x hx
      obtain ⟨q, hq, hqe⟩ := hT y hy
      exact ⟨p + q, Submodule.add_mem _ hp hq, by rw [map_add, he, hqe, map_add]⟩
    · intro m hm f hf
      obtain ⟨p, hp, he⟩ := KPCplxHarmonicIntertwinerSpectrum.harmonicKType_mem_iff
        positiveParameter m f |>.mp hf
      refine ⟨p, (show KPCplxHarmonicIntertwinerSpectrum.harmonicPolynomials m ≤
        I.sup KPCplxHarmonicIntertwinerSpectrum.harmonicPolynomials from Finset.le_sup hm) hp, ?_⟩
      exact funext he
  exact ha f hf

private theorem interpolation_mem_band (μ : Measure ComplexSU2) [μ.IsHaarMeasure]
    [IsProbabilityMeasure μ] (N ℓ : ℕ) (p : HarmonicVendor.Polynomial)
    (hp : p ∈ (Finset.range (N + 1)).sup KPCplxHarmonicIntertwinerSpectrum.harmonicPolynomials)
    (k : ComplexSU2) :
    (2 * ℓ + 1 : ℂ) * (∫ t, star (KPCplxHarmonicExtraction.su2HarmonicCharacter ℓ t) *
      KPCplxHarmonicIntertwinerSpectrum.polynomialCompactRestriction p (k * t) ∂μ) =
      KPCplxHarmonicIntertwinerSpectrum.polynomialCompactRestriction
        ((Polynomial.aeval CompactInterpolation.pauliCasimir (CompactInterpolation.projectorPolynomial N ℓ)) p) k := by
  have hi (q : HarmonicVendor.Polynomial) : Integrable (fun t =>
      star (KPCplxHarmonicExtraction.su2HarmonicCharacter ℓ t) *
      KPCplxHarmonicIntertwinerSpectrum.polynomialCompactRestriction q (k * t)) μ := by
    exact KPCplxHarmonicExtraction.CompactPolynomial.polynomial_character_integrand_integrable
      μ inferInstance ℓ q k |>.congr (Filter.Eventually.of_forall (fun t => rfl))
  have hall : ∀ p ∈ (Finset.range (N + 1)).sup KPCplxHarmonicIntertwinerSpectrum.harmonicPolynomials,
      (2 * ℓ + 1 : ℂ) * (∫ t, star (KPCplxHarmonicExtraction.su2HarmonicCharacter ℓ t) *
        KPCplxHarmonicIntertwinerSpectrum.polynomialCompactRestriction p (k * t) ∂μ) =
      KPCplxHarmonicIntertwinerSpectrum.polynomialCompactRestriction
        ((Polynomial.aeval CompactInterpolation.pauliCasimir (CompactInterpolation.projectorPolynomial N ℓ)) p) k := by
    apply Finset.sup_induction (p := fun S : Submodule ℂ HarmonicVendor.Polynomial => ∀ p ∈ S,
      (2 * ℓ + 1 : ℂ) * (∫ t, star (KPCplxHarmonicExtraction.su2HarmonicCharacter ℓ t) *
        KPCplxHarmonicIntertwinerSpectrum.polynomialCompactRestriction p (k * t) ∂μ) =
      KPCplxHarmonicIntertwinerSpectrum.polynomialCompactRestriction
        ((Polynomial.aeval CompactInterpolation.pauliCasimir (CompactInterpolation.projectorPolynomial N ℓ)) p) k)
    · intro p hp
      have he : p = 0 := by simpa using hp
      subst p
      simp
    · intro S hS T hT p hp
      obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hp
      simp only [map_add, Pi.add_apply, mul_add]
      rw [integral_add (hi x) (hi y), mul_add, hS x hx, hT y hy]
    · intro m hm p hp
      exact CompactInterpolation.character_eq_interpolation_harmonic μ N ℓ m
        (by simpa only [Finset.mem_range] using Nat.le_of_lt_succ (Finset.mem_range.mp hm)) p hp k
  exact hall p hp

private theorem compact_derivative_polynomial (r : ℝ) (j : Fin 3)
    (f : PrincipalSeries r) (p : HarmonicVendor.Polynomial)
    (he : KPCplxHarmonicIntertwinerSpectrum.compactRestriction r f =
      KPCplxHarmonicIntertwinerSpectrum.polynomialCompactRestriction p) :
    KPCplxHarmonicIntertwinerSpectrum.compactRestriction r
      (rightLieDerivative r (HarmonicVendor.compactMatrix j) f) =
      KPCplxHarmonicIntertwinerSpectrum.polynomialCompactRestriction (HarmonicVendor.A j p) := by
  have ht := RepresentationTheory.KPSmoothCoreCasimirEnergy.CompactDerivativeTransport.compact_derivative_transport_of_curves r
    (by
      intro j k
      obtain ⟨c, hc, hd⟩ := RepresentationTheory.KPSmoothCoreCasimirEnergy.CompactDerivativeTransport.compact_trig_curve_exists j k
      exact ⟨c, hc, hd, RepresentationTheory.KPSmoothCoreCasimirEnergy.CompactDerivativeTransport.hopf_derivative_of_matrix_tangent j k c hc hd⟩)
    j p f he
  have hD : rightLieDerivative r (HarmonicVendor.compactMatrix j) f =
      RepresentationTheory.KPSmoothCoreCasimirEnergy.InfinitesimalAction.localDerivative r (true, j) f := by
    apply Subtype.ext
    funext g
    change rightLieFunction (HarmonicVendor.compactMatrix j) f g = _
    unfold rightLieFunction
    symm
    exact RepresentationTheory.KPSmoothCoreCasimirEnergy.CasimirHessian.rightDerivative_fderiv r f g _
  rw [hD]
  exact ht

private theorem compact_word_polynomial (r : ℝ) (u : List (Fin 3))
    (f : PrincipalSeries r) (p : HarmonicVendor.Polynomial)
    (he : KPCplxHarmonicIntertwinerSpectrum.compactRestriction r f =
      KPCplxHarmonicIntertwinerSpectrum.polynomialCompactRestriction p) :
    KPCplxHarmonicIntertwinerSpectrum.compactRestriction r
      (rightWord r (u.map HarmonicVendor.compactMatrix) f) =
      KPCplxHarmonicIntertwinerSpectrum.polynomialCompactRestriction
        ((CompactInterpolation.compactWord CompactInterpolation.compactGeneratorEnd u) p) := by
  induction u with
  | nil => exact he
  | cons j u ih =>
      exact compact_derivative_polynomial r j _ _ ih

private theorem compact_prefix_profile
    (w : RealLieWord) (u : List (Fin 3)) (n : ℕ)
    (p : Fin n → HarmonicVendor.Polynomial) (a : Fin n → Polynomial ℂ)
    (he : ∀ (s : ℂ) (k : ComplexSU2), complexSphericalWord w s (complexSU2Embedding k) =
      KPCplxHarmonicIntertwinerSpectrum.polynomialCompactRestriction
        (∑ j, (a j).eval s • p j) k) :
    ∀ (s : ℂ) (k : ComplexSU2),
      complexSphericalWord (u.map HarmonicVendor.compactMatrix ++ w) s (complexSU2Embedding k) =
        KPCplxHarmonicIntertwinerSpectrum.polynomialCompactRestriction
          ((CompactInterpolation.compactWord CompactInterpolation.compactGeneratorEnd u)
            (∑ j, (a j).eval s • p j)) k := by
  intro s k
  have hr : ∀ t : ℝ,
      complexSphericalWord (u.map HarmonicVendor.compactMatrix ++ w) t (complexSU2Embedding k) =
        KPCplxHarmonicIntertwinerSpectrum.polynomialCompactRestriction
          ((CompactInterpolation.compactWord CompactInterpolation.compactGeneratorEnd u)
            (∑ j, (a j).eval (t : ℂ) • p j)) k := by
    intro t
    let f := rightWord (positiveParameter + t) w (sphericalSection (positiveParameter + t))
    have hpf : KPCplxHarmonicIntertwinerSpectrum.compactRestriction (positiveParameter + t) f =
        KPCplxHarmonicIntertwinerSpectrum.polynomialCompactRestriction (∑ j, (a j).eval (t : ℂ) • p j) := by
      funext l
      exact (word_real w t (complexSU2Embedding l)).symm.trans (he t l)
    have ht := compact_word_polynomial (positiveParameter + t) u f _ hpf
    have hw : rightWord (positiveParameter + t) (u.map HarmonicVendor.compactMatrix ++ w)
        (sphericalSection (positiveParameter + t)) =
        rightWord (positiveParameter + t) (u.map HarmonicVendor.compactMatrix) f := by
      exact List.foldr_append
    rw [word_real, hw]
    exact congrFun ht k
  have hR : AnalyticOnNhd ℂ (fun z =>
      KPCplxHarmonicIntertwinerSpectrum.polynomialCompactRestriction
        ((CompactInterpolation.compactWord CompactInterpolation.compactGeneratorEnd u)
          (∑ j, (a j).eval z • p j)) k) Set.univ := by
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    apply Finset.analyticOnNhd_fun_sum
    intro j hj
    exact (AnalyticOnNhd.eval_polynomial (a j)).mul analyticOnNhd_const
  exact congrFun (entire_eq_of_real (complexSphericalWord_holomorphic _ _) hR hr) s

private theorem band_profile (w : RealLieWord) :
    ∃ (N n : ℕ) (p : Fin n → HarmonicVendor.Polynomial) (a : Fin n → Polynomial ℂ),
      (∀ j, p j ∈ (Finset.range (N + 1)).sup KPCplxHarmonicIntertwinerSpectrum.harmonicPolynomials) ∧
      ∀ (s : ℂ) (k : ComplexSU2), complexSphericalWord w s (complexSU2Embedding k) =
        KPCplxHarmonicIntertwinerSpectrum.polynomialCompactRestriction (∑ j, (a j).eval s • p j) k := by
  classical
  obtain ⟨N, n, h, a, hh, he⟩ := sphericalWord_polynomial_harmonic_band w
  have hp := fun j => band_polynomial N (h j) (hh j)
  choose p hband hrestrict using hp
  refine ⟨N, n, p, a, hband, fun s k => ?_⟩
  rw [he]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j hj
  exact congrArg ((a j).eval s * ·) (congrFun (hrestrict j) k)

end CompactOrbitProof

theorem sphericalWord_character_projector_words
    (μ : Measure KPCplxCharacterHaar.ComplexSU2) [μ.IsHaarMeasure]
    (hμ : μ Set.univ = 1) :
    ∀ (ℓ : ℕ) (w : KPContHolomorphicKGeneration.RealLieWord),
      ∃ (n : ℕ) (v : Fin n → KPContHolomorphicKGeneration.RealLieWord)
        (c : Fin n → ℂ),
        ∀ (s : ℂ) (g : KPCplxCharacterHaar.ComplexGL2),
          (2 * ℓ + 1 : ℂ) *
            (∫ k : KPCplxCharacterHaar.ComplexSU2,
              star (KPCplxHarmonicExtraction.su2HarmonicCharacter ℓ k) *
                KPContHolomorphicKGeneration.complexSphericalWord w s
                  (g * KPCplxCharacterHaar.complexSU2Embedding k) ∂μ) =
            ∑ j, c j * KPContHolomorphicKGeneration.complexSphericalWord (v j) s g := by
  letI : IsProbabilityMeasure μ := isProbabilityMeasure_iff.mpr hμ
  letI : IsFiniteMeasure μ := inferInstance
  classical
  intro ℓ w
  obtain ⟨N, m, p, a, hp, he⟩ := CompactOrbitProof.band_profile w
  obtain ⟨n, u, c, hu⟩ := CompactInterpolation.universal_polynomial_compact_words
    (CompactInterpolation.projectorPolynomial N ℓ)
  refine ⟨n, fun j => (u j).map HarmonicVendor.compactMatrix ++ w, c, fun s g => ?_⟩
  obtain ⟨A, D, B, hg⟩ :=
    RepresentationTheory.KPSmoothCoreCasimirEnergy.NoncompactAction.PolynomialDerivatives.noncompactNormalizedSU2_factor g
  let k₀ := RepresentationTheory.KPSmoothCoreCasimirEnergy.NoncompactAction.PolynomialDerivatives.noncompactNormalizedSU2 g
  let q := ∑ j, (a j).eval s • p j
  have hq : q ∈ (Finset.range (N + 1)).sup KPCplxHarmonicIntertwinerSpectrum.harmonicPolynomials :=
    Submodule.sum_mem _ (fun j hj => Submodule.smul_mem _ _ (hp j))
  have hright (k : KPCplxCharacterHaar.ComplexSU2) :
      KPContHolomorphicKGeneration.complexSphericalWord w s
        (g * KPCplxCharacterHaar.complexSU2Embedding k) =
      KPContHolomorphicKGeneration.complexSpherical s g *
        KPCplxHarmonicIntertwinerSpectrum.polynomialCompactRestriction q (k₀ * k) := by
    have hfactor : g * KPCplxCharacterHaar.complexSU2Embedding k =
        KPCplxPrincipalSeriesCharts.upperTriangular A D B *
          KPCplxCharacterHaar.complexSU2Embedding (k₀ * k) := by
      rw [map_mul, ← mul_assoc, ← hg]
    rw [CompactOrbitProof.word_factor w s _ A D B (k₀ * k) hfactor, he]
    have hS : KPContHolomorphicKGeneration.complexSpherical s
        (g * KPCplxCharacterHaar.complexSU2Embedding k) =
        KPContHolomorphicKGeneration.complexSpherical s g := by
      unfold KPContHolomorphicKGeneration.complexSpherical
      change Complex.exp (_ * (Real.log (sphericalRatio (g * KPCplxCharacterHaar.complexSU2Embedding k)) : ℂ)) = _
      rw [sphericalRatio_right_su2]
      rfl
    rw [hS]
  simp_rw [hright]
  have hi : (∫ k : KPCplxCharacterHaar.ComplexSU2,
      star (KPCplxHarmonicExtraction.su2HarmonicCharacter ℓ k) *
        (KPContHolomorphicKGeneration.complexSpherical s g *
          KPCplxHarmonicIntertwinerSpectrum.polynomialCompactRestriction q (k₀ * k)) ∂μ) =
      KPContHolomorphicKGeneration.complexSpherical s g *
        (∫ k : KPCplxCharacterHaar.ComplexSU2,
          star (KPCplxHarmonicExtraction.su2HarmonicCharacter ℓ k) *
            KPCplxHarmonicIntertwinerSpectrum.polynomialCompactRestriction q (k₀ * k) ∂μ) := by
    simp_rw [mul_left_comm (star _) (KPContHolomorphicKGeneration.complexSpherical s g)]
    exact integral_const_mul _ _
  rw [hi, mul_left_comm (2 * ℓ + 1 : ℂ),
    CompactOrbitProof.interpolation_mem_band μ N ℓ q hq k₀]
  have hh := hu CompactInterpolation.compactGeneratorEnd
  change (Polynomial.aeval CompactInterpolation.pauliCasimir
    (CompactInterpolation.projectorPolynomial N ℓ)) = _ at hh
  rw [hh]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [CompactOrbitProof.word_factor _ s g A D B k₀ hg,
    CompactOrbitProof.compact_prefix_profile w (u j) m p a he]
  dsimp only [q]
  ring

end DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualRaisingLocal

end

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.EntireRegularizations
section







namespace DedekindZetaZeroFree

noncomputable section
open scoped NumberField

def heckeConductorScale (F : Type*) [Field F] [NumberField F]
    (𝔪 : Ideal (𝓞 F)) : ℝ :=
  (|NumberField.discr F| : ℤ) * (Ideal.absNorm 𝔪 : ℝ)

theorem one_le_heckeConductorScale (F : Type*) [Field F] [NumberField F]
    (𝔪 : Ideal (𝓞 F)) (hm : 𝔪 ≠ ⊥) :
    1 ≤ heckeConductorScale F 𝔪 := by
  unfold heckeConductorScale
  have hd : (1 : ℝ) ≤ ((|NumberField.discr F| : ℤ) : ℝ) := by
    have h : (0 : ℤ) < |NumberField.discr F| := by
      rw [abs_pos]
      exact NumberField.discr_ne_zero F
    exact_mod_cast h
  have hm' : (1 : ℝ) ≤ (Ideal.absNorm 𝔪 : ℝ) := by
    have h : 1 ≤ Ideal.absNorm 𝔪 := by
      rw [Nat.one_le_iff_ne_zero]
      exact fun h0 => hm (Ideal.absNorm_eq_zero_iff.mp h0)
    exact_mod_cast h
  calc (1 : ℝ) = 1 * 1 := by ring
    _ ≤ ((|NumberField.discr F| : ℤ) : ℝ) * (Ideal.absNorm 𝔪 : ℝ) := by gcongr

theorem one_le_nrComplexPlaces_of_totallyComplex
    (F : Type*) [Field F] [NumberField F] (hF : NumberField.IsTotallyComplex F) :
    1 ≤ NumberField.InfinitePlace.nrComplexPlaces F := by
  haveI := hF
  have hrank := NumberField.IsTotallyComplex.finrank F
  have hpos : 0 < Module.finrank ℚ F := Module.finrank_pos
  omega

def heckeReciprocalCompletionFactor (F : Type*) [Field F] [NumberField F]
    (𝔪 : Ideal (𝓞 F)) (s : ℂ) : ℂ :=
  (heckeConductorScale F 𝔪 : ℂ) ^ (-s / 2) *
    ((Complex.Gammaℂ s)⁻¹) ^ NumberField.InfinitePlace.nrComplexPlaces F

section Helpers

private lemma heckeConductorScale_cast_eq (F : Type*) [Field F] [NumberField F]
    (𝔪 : Ideal (𝓞 F)) :
    (heckeConductorScale F 𝔪 : ℂ) =
      ((|NumberField.discr F| : ℤ) : ℂ) * (Ideal.absNorm 𝔪 : ℂ) := by
  unfold heckeConductorScale
  rw [Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_natCast]

private lemma heckeConductorScale_ne_zero (F : Type*) [Field F] [NumberField F]
    (𝔪 : Ideal (𝓞 F)) (hm : 𝔪 ≠ ⊥) : (heckeConductorScale F 𝔪 : ℂ) ≠ 0 := by
  have h0 : 0 < heckeConductorScale F 𝔪 :=
    lt_of_lt_of_le zero_lt_one (one_le_heckeConductorScale F 𝔪 hm)
  exact Complex.ofReal_ne_zero.mpr (ne_of_gt h0)

private lemma Gammaℂ_ne_zero_of_re_pos {s : ℂ} (hs : 0 < s.re) : Complex.Gammaℂ s ≠ 0 := by
  rw [Complex.Gammaℂ_def]
  refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) (Complex.Gamma_ne_zero_of_re_pos hs)
  exact Complex.cpow_ne_zero_iff.mpr
    (Or.inl (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))

private lemma heckeCompletionFactor_eq_scale (F : Type*) [Field F] [NumberField F]
    (𝔪 : Ideal (𝓞 F)) (s : ℂ) :
    heckeCompletionFactor F 𝔪 s =
      (heckeConductorScale F 𝔪 : ℂ) ^ (s / 2) *
        Complex.Gammaℂ s ^ NumberField.InfinitePlace.nrComplexPlaces F := by
  rw [heckeCompletionFactor, heckeConductorScale_cast_eq F 𝔪]

private lemma reciprocalCompletion_mul_completion (F : Type*) [Field F] [NumberField F]
    (𝔪 : Ideal (𝓞 F)) (hm : 𝔪 ≠ ⊥) (s : ℂ) (hs : 0 < s.re) :
    heckeReciprocalCompletionFactor F 𝔪 s * heckeCompletionFactor F 𝔪 s = 1 := by
  have hQ : (heckeConductorScale F 𝔪 : ℂ) ≠ 0 := heckeConductorScale_ne_zero F 𝔪 hm
  have hG : Complex.Gammaℂ s ≠ 0 := Gammaℂ_ne_zero_of_re_pos hs
  rw [heckeReciprocalCompletionFactor, heckeCompletionFactor_eq_scale F 𝔪 s]
  have hpow : (heckeConductorScale F 𝔪 : ℂ) ^ (-s / 2) *
      (heckeConductorScale F 𝔪 : ℂ) ^ (s / 2) = 1 := by
    rw [← Complex.cpow_add (-s / 2) (s / 2) hQ,
      show -s / 2 + s / 2 = 0 by ring_nf, Complex.cpow_zero]
  have hgam : ((Complex.Gammaℂ s)⁻¹) ^ NumberField.InfinitePlace.nrComplexPlaces F *
      Complex.Gammaℂ s ^ NumberField.InfinitePlace.nrComplexPlaces F = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hG, one_pow]
  calc (heckeConductorScale F 𝔪 : ℂ) ^ (-s / 2) *
        ((Complex.Gammaℂ s)⁻¹) ^ NumberField.InfinitePlace.nrComplexPlaces F *
        ((heckeConductorScale F 𝔪 : ℂ) ^ (s / 2) *
          Complex.Gammaℂ s ^ NumberField.InfinitePlace.nrComplexPlaces F)
      = ((heckeConductorScale F 𝔪 : ℂ) ^ (-s / 2) *
          (heckeConductorScale F 𝔪 : ℂ) ^ (s / 2)) *
        (((Complex.Gammaℂ s)⁻¹) ^ NumberField.InfinitePlace.nrComplexPlaces F *
          Complex.Gammaℂ s ^ NumberField.InfinitePlace.nrComplexPlaces F) := by ring
    _ = 1 := by rw [hpow, hgam, mul_one]

private lemma inv_pow_mul_pow_sub_one (r : ℕ) (hr : 1 ≤ r) {g : ℂ} (hg : g ≠ 0) :
    (g⁻¹) ^ (r - 1) * g ^ r = g := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  simp only [Nat.succ_eq_add_one, add_tsub_cancel_right]
  rw [pow_succ, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hg, one_pow, one_mul]

private lemma gamma_shift_inv_mul {s : ℂ} (hs : 0 < s.re) :
    s * (((2 * Real.pi : ℝ) : ℂ))⁻¹ * (Complex.Gammaℂ (s + 1))⁻¹ * Complex.Gammaℂ s = 1 := by
  have hs0 : s ≠ 0 := fun h => by rw [h] at hs; simp at hs
  have hG : Complex.Gammaℂ s ≠ 0 := Gammaℂ_ne_zero_of_re_pos hs
  have hc : (((2 * Real.pi : ℝ) : ℂ)) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    positivity
  have hrec : Complex.Gammaℂ (s + 1) = Complex.Gammaℂ s * s * (((2 * Real.pi : ℝ) : ℂ))⁻¹ := by
    rw [Complex.Gammaℂ_add_one hs0, div_eq_mul_inv, div_eq_mul_inv, Complex.ofReal_mul, mul_inv]
    norm_num
    ring
  rw [hrec, mul_inv, mul_inv, inv_inv]
  field_simp

private lemma principal_prefactor_mul (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.IsTotallyComplex F) (𝔪 : Ideal (𝓞 F)) (hm : 𝔪 ≠ ⊥)
    (s : ℂ) (hs : 0 < s.re) :
    (heckeConductorScale F 𝔪 : ℂ) ^ (-s / 2) * (((2 * Real.pi : ℝ) : ℂ))⁻¹ *
      (Complex.Gammaℂ (s + 1))⁻¹ *
      ((Complex.Gammaℂ s)⁻¹) ^ (NumberField.InfinitePlace.nrComplexPlaces F - 1) *
      (s * heckeCompletionFactor F 𝔪 s) = 1 := by
  rw [heckeCompletionFactor_eq_scale F 𝔪 s]
  have hQ : (heckeConductorScale F 𝔪 : ℂ) ≠ 0 := heckeConductorScale_ne_zero F 𝔪 hm
  have hG : Complex.Gammaℂ s ≠ 0 := Gammaℂ_ne_zero_of_re_pos hs
  have hr : 1 ≤ NumberField.InfinitePlace.nrComplexPlaces F :=
    one_le_nrComplexPlaces_of_totallyComplex F hF
  have hpow : (heckeConductorScale F 𝔪 : ℂ) ^ (-s / 2) *
      (heckeConductorScale F 𝔪 : ℂ) ^ (s / 2) = 1 := by
    rw [← Complex.cpow_add (-s / 2) (s / 2) hQ,
      show -s / 2 + s / 2 = 0 by ring_nf, Complex.cpow_zero]
  have hgam := inv_pow_mul_pow_sub_one (NumberField.InfinitePlace.nrComplexPlaces F) hr hG
  have hshift : s * (((2 * Real.pi : ℝ) : ℂ))⁻¹ * (Complex.Gammaℂ (s + 1))⁻¹ *
      Complex.Gammaℂ s = 1 := gamma_shift_inv_mul hs
  have hshift' : Complex.Gammaℂ s *
      ((((2 * Real.pi : ℝ) : ℂ))⁻¹ * (Complex.Gammaℂ (s + 1))⁻¹ * s) = 1 := by
    calc Complex.Gammaℂ s * ((((2 * Real.pi : ℝ) : ℂ))⁻¹ * (Complex.Gammaℂ (s + 1))⁻¹ * s)
        = s * (((2 * Real.pi : ℝ) : ℂ))⁻¹ * (Complex.Gammaℂ (s + 1))⁻¹ *
            Complex.Gammaℂ s := by ac_rfl
      _ = 1 := hshift
  calc (heckeConductorScale F 𝔪 : ℂ) ^ (-s / 2) * (((2 * Real.pi : ℝ) : ℂ))⁻¹ *
        (Complex.Gammaℂ (s + 1))⁻¹ *
        ((Complex.Gammaℂ s)⁻¹) ^ (NumberField.InfinitePlace.nrComplexPlaces F - 1) *
        (s * ((heckeConductorScale F 𝔪 : ℂ) ^ (s / 2) *
          Complex.Gammaℂ s ^ NumberField.InfinitePlace.nrComplexPlaces F))
      = ((heckeConductorScale F 𝔪 : ℂ) ^ (-s / 2) *
          (heckeConductorScale F 𝔪 : ℂ) ^ (s / 2)) *
        (((Complex.Gammaℂ s)⁻¹) ^ (NumberField.InfinitePlace.nrComplexPlaces F - 1) *
          Complex.Gammaℂ s ^ NumberField.InfinitePlace.nrComplexPlaces F) *
        ((((2 * Real.pi : ℝ) : ℂ))⁻¹ * (Complex.Gammaℂ (s + 1))⁻¹ * s) := by ac_rfl
    _ = 1 := by rw [hpow, hgam, one_mul, hshift']

end Helpers

theorem heckeReciprocalCompletionFactor_differentiable
    (F : Type*) [Field F] [NumberField F] (𝔪 : Ideal (𝓞 F)) (hm : 𝔪 ≠ ⊥) :
    Differentiable ℂ (heckeReciprocalCompletionFactor F 𝔪) := by
  have hQ : (heckeConductorScale F 𝔪 : ℂ) ≠ 0 := heckeConductorScale_ne_zero F 𝔪 hm
  unfold heckeReciprocalCompletionFactor
  refine Differentiable.mul ?_ ?_
  · exact ((differentiable_id (𝕜 := ℂ)).neg.div_const (2 : ℂ)).const_cpow (Or.inl hQ)
  · exact Complex.differentiable_Gammaℂ_inv.pow _

def nonprincipalHeckeEntireContinuation
    (F : Type) [Field F] [NumberField F] (𝔪 : Ideal (𝓞 F))
    (η : RayClassCharacter F 𝔪) (D : NonprincipalRayHeckeData F 𝔪 η)
    (s : ℂ) : ℂ :=
  heckeReciprocalCompletionFactor F 𝔪 s * D.Λ s

theorem nonprincipalHeckeEntireContinuation_differentiable
    (F : Type) [Field F] [NumberField F] (hF : NumberField.IsTotallyComplex F)
    (𝔪 : Ideal (𝓞 F)) (hm : 𝔪 ≠ ⊥) (η : RayClassCharacter F 𝔪)
    (D : NonprincipalRayHeckeData F 𝔪 η) :
    Differentiable ℂ (nonprincipalHeckeEntireContinuation F 𝔪 η D) := by
  refine (heckeReciprocalCompletionFactor_differentiable F 𝔪 hm).mul D.Λ_entire

theorem nonprincipalHeckeEntireContinuation_eq
    (F : Type) [Field F] [NumberField F] (hF : NumberField.IsTotallyComplex F)
    (𝔪 : Ideal (𝓞 F)) (hm : 𝔪 ≠ ⊥) (η : RayClassCharacter F 𝔪)
    (D : NonprincipalRayHeckeData F 𝔪 η) (s : ℂ) (hs : 0 < s.re) :
    nonprincipalHeckeEntireContinuation F 𝔪 η D s = D.L s := by
  rw [nonprincipalHeckeEntireContinuation, D.completed s hs, ← mul_assoc,
    reciprocalCompletion_mul_completion F 𝔪 hm s hs, one_mul]

def principalHeckeEntireRegularization
    (F : Type) [Field F] [NumberField F] (𝔪 : Ideal (𝓞 F))
    (η : RayClassCharacter F 𝔪) (D : PrincipalRayHeckeData F 𝔪 η)
    (s : ℂ) : ℂ :=
  (heckeConductorScale F 𝔪 : ℂ) ^ (-s / 2) *
    (((2 * Real.pi : ℝ) : ℂ))⁻¹ * (Complex.Gammaℂ (s + 1))⁻¹ *
    ((Complex.Gammaℂ s)⁻¹) ^ (NumberField.InfinitePlace.nrComplexPlaces F - 1) * D.E s

theorem principalHeckeEntireRegularization_differentiable
    (F : Type) [Field F] [NumberField F] (hF : NumberField.IsTotallyComplex F)
    (𝔪 : Ideal (𝓞 F)) (hm : 𝔪 ≠ ⊥) (η : RayClassCharacter F 𝔪)
    (D : PrincipalRayHeckeData F 𝔪 η) :
    Differentiable ℂ (principalHeckeEntireRegularization F 𝔪 η D) := by
  have hQ : (heckeConductorScale F 𝔪 : ℂ) ≠ 0 := heckeConductorScale_ne_zero F 𝔪 hm
  have hA : Differentiable ℂ
      (fun s : ℂ => (heckeConductorScale F 𝔪 : ℂ) ^ (-s / 2)) :=
    ((differentiable_id (𝕜 := ℂ)).neg.div_const (2 : ℂ)).const_cpow (Or.inl hQ)
  have hC : Differentiable ℂ (fun s : ℂ => (Complex.Gammaℂ (s + 1))⁻¹) :=
    Complex.differentiable_Gammaℂ_inv.comp ((differentiable_id (𝕜 := ℂ)).add_const 1)
  have hD : Differentiable ℂ
      (fun s : ℂ => ((Complex.Gammaℂ s)⁻¹) ^
        (NumberField.InfinitePlace.nrComplexPlaces F - 1)) :=
    Complex.differentiable_Gammaℂ_inv.pow _
  have hpre : Differentiable ℂ (fun s : ℂ =>
      (heckeConductorScale F 𝔪 : ℂ) ^ (-s / 2) * (((2 * Real.pi : ℝ) : ℂ))⁻¹ *
        (Complex.Gammaℂ (s + 1))⁻¹ *
        ((Complex.Gammaℂ s)⁻¹) ^ (NumberField.InfinitePlace.nrComplexPlaces F - 1)) :=
    ((hA.mul (differentiable_const _)).mul hC).mul hD
  unfold principalHeckeEntireRegularization
  exact hpre.mul D.E_entire

theorem principalHeckeEntireRegularization_eq
    (F : Type) [Field F] [NumberField F] (hF : NumberField.IsTotallyComplex F)
    (𝔪 : Ideal (𝓞 F)) (hm : 𝔪 ≠ ⊥) (η : RayClassCharacter F 𝔪)
    (D : PrincipalRayHeckeData F 𝔪 η) (s : ℂ) (hs : 0 < s.re) (hs1 : s ≠ 1) :
    principalHeckeEntireRegularization F 𝔪 η D s = (s - 1) * D.L s := by
  rw [principalHeckeEntireRegularization, D.E_eq s hs, D.regularized s hs hs1]
  have hpre := principal_prefactor_mul F hF 𝔪 hm s hs
  calc (heckeConductorScale F 𝔪 : ℂ) ^ (-s / 2) * (((2 * Real.pi : ℝ) : ℂ))⁻¹ *
        (Complex.Gammaℂ (s + 1))⁻¹ *
        ((Complex.Gammaℂ s)⁻¹) ^ (NumberField.InfinitePlace.nrComplexPlaces F - 1) *
        (s * heckeCompletionFactor F 𝔪 s * ((s - 1) * D.L s))
      = ((heckeConductorScale F 𝔪 : ℂ) ^ (-s / 2) * (((2 * Real.pi : ℝ) : ℂ))⁻¹ *
          (Complex.Gammaℂ (s + 1))⁻¹ *
          ((Complex.Gammaℂ s)⁻¹) ^ (NumberField.InfinitePlace.nrComplexPlaces F - 1) *
          (s * heckeCompletionFactor F 𝔪 s)) * ((s - 1) * D.L s) := by ac_rfl
    _ = (s - 1) * D.L s := by rw [hpre, one_mul]

theorem principalHeckeEntireRegularization_eq_bridge
    (F : Type) [Field F] [NumberField F] (hF : NumberField.IsTotallyComplex F)
    (𝔪 : Ideal (𝓞 F)) (hm : 𝔪 ≠ ⊥) (η : RayClassCharacter F 𝔪)
    (D : PrincipalRayHeckeData F 𝔪 η) (s : ℂ) (hs : 0 < s.re) :
    principalHeckeEntireRegularization F 𝔪 η D s = D.R s := by
  rw [principalHeckeEntireRegularization, D.E_eq s hs]
  have hpre := principal_prefactor_mul F hF 𝔪 hm s hs
  calc (heckeConductorScale F 𝔪 : ℂ) ^ (-s / 2) * (((2 * Real.pi : ℝ) : ℂ))⁻¹ *
        (Complex.Gammaℂ (s + 1))⁻¹ *
        ((Complex.Gammaℂ s)⁻¹) ^ (NumberField.InfinitePlace.nrComplexPlaces F - 1) *
        (s * heckeCompletionFactor F 𝔪 s * D.R s)
      = ((heckeConductorScale F 𝔪 : ℂ) ^ (-s / 2) * (((2 * Real.pi : ℝ) : ℂ))⁻¹ *
          (Complex.Gammaℂ (s + 1))⁻¹ *
          ((Complex.Gammaℂ s)⁻¹) ^ (NumberField.InfinitePlace.nrComplexPlaces F - 1) *
          (s * heckeCompletionFactor F 𝔪 s)) * D.R s := by ac_rfl
    _ = D.R s := by rw [hpre, one_mul]

end
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.FiniteLevelCompactTypeFactorization
section













noncomputable section

set_option maxHeartbeats 4000000

set_option synthInstance.maxHeartbeats 1000000

set_option backward.isDefEq.respectTransparency false

open scoped Classical NumberField

open NumberField IsDedekindDomain

noncomputable section

open scoped Classical NumberField

open DedekindZetaZeroFree

open _root_.DedekindZetaZeroFree.ScalarRationalProductTransport renaming scalar_injective → scalar_injective

namespace DedekindZetaZeroFree.KPGlobalResidualKernel.IntertwinerRegularization.FactorizationSources.NormalizedCoordinateAnalyticity

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

local notation "Q" => KPGlobalTorusBorelTwistCompatibility.rationalModel F ζ hζ

local notation "V" => KPGlobalTorusBorelTwistCompatibility.Induced F ζ hζ Q

theorem zero_pol : (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0) = Q := by
  unfold KPMsRationalCompactCrossPairing.sourcePolarization KPGlobalTorusBorelTwistCompatibility.twist
  congr 1
  ext h
  change ((KPGlobalTorusBorelTwistCompatibility.rationalModel F ζ hζ).character h : ℂ) * KPGlobalTorusBorelTwistCompatibility.normPower F ζ hζ 0 h.val = ((KPGlobalTorusBorelTwistCompatibility.rationalModel F ζ hζ).character h : ℂ)
  simp [KPGlobalTorusBorelTwistCompatibility.normPower]

def castScalar (P P' : KPGlobalTorusFunctionData.Polarization F ζ hζ) (h : P = P') :
    KPGlobalTorusFunctionData.BorelFunctions F ζ hζ P →ₗ[ℂ]
      KPGlobalTorusFunctionData.BorelFunctions F ζ hζ P' := by
  subst P'
  exact LinearMap.id

private theorem castScalar_apply (P P' : KPGlobalTorusFunctionData.Polarization F ζ hζ) (h : P = P')
    (v : KPGlobalTorusFunctionData.BorelFunctions F ζ hζ P) (g : KPGlobalTorusFunctionData.G F ζ hζ) :
    (castScalar F ζ hζ P P' h v).val g = v.val g := by
  subst P'; rfl

def scalarZero : V →ₗ[ℂ] KPMsRationalCompactCrossPairing.Source F ζ hζ 0 :=
  (castScalar F ζ hζ Q (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0) (zero_pol F ζ hζ).symm).comp
    (KPGlobalTorusBorelTwistCompatibility.scalarSection F ζ hζ Q)

private theorem scalarZero_value (v : V) (g : KPGlobalTorusFunctionData.G F ζ hζ) :
    (scalarZero F ζ hζ v).val g = (v.val.val g).val.val 1 := by
  exact castScalar_apply F ζ hζ _ _ _ _ _

private theorem scalarZero_injective : Function.Injective (scalarZero F ζ hζ) := by
  intro v w h
  apply scalar_injective F ζ hζ Q
  funext g
  exact (scalarZero_value F ζ hζ v g).symm.trans ((congrArg (fun t => t.val g) h).trans (scalarZero_value F ζ hζ w g))

local instance scalarStageInducedAdd : AddCommGroup V := KPGlobalTorusBorelTwistCompatibility.inducedAddGroup F ζ hζ Q

variable (D : KPMsRationalCompactCrossPairing.Iwasawa F ζ hζ)

variable (typStage : KPGlobalEisensteinData.CompactTypeStage
    ((KPGlobalTorusFunctionData.borelRightTranslation F ζ hζ (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0)).comp D.K.subtype))

set_option maxHeartbeats 4000000

set_option backward.isDefEq.respectTransparency false

abbrev scalarLiftStage (D : KPMsRationalCompactCrossPairing.Iwasawa F ζ hζ)
    (typStage : KPGlobalEisensteinData.CompactTypeStage
      ((KPGlobalTorusFunctionData.borelRightTranslation F ζ hζ (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0)).comp D.K.subtype)) : Submodule ℂ V :=
  typStage.space.comap (scalarZero F ζ hζ)

def stageScalar : scalarLiftStage F ζ hζ D typStage →ₗ[ℂ] typStage.space :=
  ((scalarZero F ζ hζ).comp (scalarLiftStage F ζ hζ D typStage).subtype).codRestrict typStage.space (fun v => v.property)

theorem stageScalar_injective : Function.Injective (stageScalar F ζ hζ D typStage) := by
  intro v w h
  apply Subtype.ext
  apply scalarZero_injective F ζ hζ
  exact congrArg Subtype.val h

instance stageFinite : FiniteDimensional ℂ (scalarLiftStage F ζ hζ D typStage) := by
  let := typStage.finiteDimensional
  exact @FiniteDimensional.of_injective ℂ (scalarLiftStage F ζ hζ D typStage) _
    (scalarLiftStage F ζ hζ D typStage).addCommGroup (scalarLiftStage F ζ hζ D typStage).module
    typStage.space typStage.space.addCommGroup typStage.space.module
    (stageScalar F ζ hζ D typStage) (stageScalar_injective F ζ hζ D typStage) typStage.finiteDimensional

end DedekindZetaZeroFree.KPGlobalResidualKernel.IntertwinerRegularization.FactorizationSources.NormalizedCoordinateAnalyticity

end

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.SpatialSmoothingAndCovariantClosure
section












section

noncomputable section
open scoped Topology
namespace DedekindZetaZeroFree.KPSpatialSamplingClosure
open CovariantSampling
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

theorem covariant_smooth_approximation_closed
    {G X W : Type*} [Group G]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (C K J : Subgroup G) (chi : C →* ℂ) (n : ℕ) (r : Fin n → G)
    (hcover : ∀ g : G, ∃ (i : Fin n) (c : C) (k : K) (j : J),
      g = c.val * r i * k.val * j.val)
    (hnormalize : ∀ (k : K) (j : J), k.val⁻¹ * j.val * k.val ∈ J)
    (tau : Representation ℂ K W) (chart : X → G) (O : Set X)
    (i : tau.IntertwiningMap (rho_J C K J chi hnormalize))
    (t : ℕ → tau.IntertwiningMap (rho_J C K J chi hnormalize))
    (ht : ∀ m w g, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z => (t m w).val (chart z * g)) O)
    (w : W) (hlim : ∀ g, Filter.Tendsto (fun m => (t m w).val g)
      Filter.atTop (𝓝 ((i w).val g))) :
    ∀ g, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => (i w).val (chart z * g)) O := by
  let A := tau.IntertwiningMap (rho_J C K J chi hnormalize)
  letI : AddCommGroup A := inferInstance
  let B : Submodule ℂ A := {
    carrier := {t | ∀ w g, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z => (t w).val (chart z * g)) O}
    zero_mem' := by intro w g; exact contDiffOn_const
    add_mem' := by
      intro t u ht hu w g
      exact (ht w g).add (hu w g)
    smul_mem' := by
      intro a t ht w g
      exact contDiffOn_const.mul (ht w g) }
  let ev : A →ₗ[ℂ] (G → ℂ) := {
    toFun := fun t => (t w).val
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  let U := B.map ev
  let : FiniteDimensional ℂ A :=
    intertwiningMap_finiteDimensional C K J chi n r hcover hnormalize tau
  let : FiniteDimensional ℂ B := inferInstance
  let : FiniteDimensional ℂ U := inferInstance
  have hu : (i w).val ∈ U := by
    apply U.closed_of_finiteDimensional.mem_of_tendsto
      (tendsto_pi_nhds.mpr hlim)
    exact Filter.Eventually.of_forall (fun m => Submodule.mem_map.mpr
      ⟨t m, ht m, rfl⟩)
  obtain ⟨a, ha, he⟩ := Submodule.mem_map.mp hu
  intro g
  have hs := ha w g
  change ev a = (i w).val at he
  rw [← he]
  exact hs

end DedekindZetaZeroFree.KPSpatialSamplingClosure

end

end

section

noncomputable section
open scoped Topology
namespace DedekindZetaZeroFree.KPSpatialCovariantOrbit
open CovariantSampling
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {G : Type*} [Group G]
variable (C K J : Subgroup G) (chi : C →* ℂ)
variable (hn : ∀ (k : K) (j : J), k.val⁻¹ * j.val * k.val ∈ J)
variable (v : V_J C J chi)

theorem orbit_finiteDimensional
    (hfin : FiniteDimensional ℂ (Submodule.span ℂ (Set.range
      (fun k : K => fun g => v.val (g * k.val))))) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range
      (fun k : K => rho_J C K J chi hn k v))) := by
  let W := Submodule.span ℂ (Set.range (fun k : K => rho_J C K J chi hn k v))
  let i := (V_J C J chi).subtype
  have he : W.map i = Submodule.span ℂ (Set.range
      (fun k : K => fun g => v.val (g * k.val))) := by
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  let : FiniteDimensional ℂ (W.map i) := by rw [he]; exact hfin
  exact FiniteDimensional.of_injective
    ((i.comp W.subtype).codRestrict (W.map i)
      (fun w => Submodule.mem_map.mpr ⟨w.val, w.property, rfl⟩))
    (by
      intro x y h
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun z : W.map i => z.val) h)

theorem orbit_stable :
    ∀ k : K, (Submodule.span ℂ (Set.range
      (fun l : K => rho_J C K J chi hn l v))) ≤
      (Submodule.span ℂ (Set.range
        (fun l : K => rho_J C K J chi hn l v))).comap (rho_J C K J chi hn k) := by
  intro k w hw
  let rho := rho_J C K J chi hn
  let W := Submodule.span ℂ (Set.range (fun l : K => rho l v))
  change rho k w ∈ W
  apply Submodule.span_induction (p := fun w _ => rho k w ∈ W) ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨l, rfl⟩
    have he : rho k (rho l v) = rho (k * l) v := by rw [map_mul]; rfl
    rw [he]
    exact Submodule.subset_span ⟨k * l, rfl⟩
  · simpa using W.zero_mem
  · intro x y hx hy hxm hym
    simpa only [map_add] using W.add_mem hxm hym
  · intro c x hx hxm
    simpa only [map_smul] using W.smul_mem c hxm

theorem orbit_continuous [TopologicalSpace G] [IsTopologicalGroup G]
    (hv : Continuous v.val)
    (w : Submodule.span ℂ (Set.range (fun l : K => rho_J C K J chi hn l v))) :
    Continuous w.val.val := by
  apply Submodule.span_induction (p := fun w _ => Continuous w.val) ?_ ?_ ?_ ?_ w.property
  · rintro _ ⟨k, rfl⟩
    exact hv.comp (continuous_id.mul continuous_const)
  · exact continuous_const
  · intro x y hx hy hxc hyc
    exact hxc.add hyc
  · intro c x hx hxc
    exact continuous_const.mul hxc

end DedekindZetaZeroFree.KPSpatialCovariantOrbit

end

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.ScatteringChamberAndSmoothTorusFibers
section










section

noncomputable section
open scoped NumberField Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 2500
namespace DedekindZetaZeroFree.KPLiteralChamber
open KPLiteralRaw
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

theorem literal_raw_group_chart_contDiffOn (h : Functions F ζ hζ) (hh : Smooth F ζ hζ h)
    (g : G F ζ hζ) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z => h (KPGlobalTorusBorelTwistCompatibility.groupArchChart F ζ hζ z * g))
      (KPGlobalTorusBorelTwistCompatibility.groupArchDomain F) := by
  exact literal_raw_group_chart_contDiffOn_source F ζ hζ h hh g

end DedekindZetaZeroFree.KPLiteralChamber

end

end

section

noncomputable section
open scoped NumberField Classical BigOperators
namespace DedekindZetaZeroFree.KPLiteralChamber
open KPLiteralRaw
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

private def diagonalCoordinates (z : KPGlobalTorusFunctionData.TorusArch F) :
    KPGlobalTorusBorelTwistCompatibility.GroupArch F :=
  fun w i => if i = 1 then z w else 0

private theorem diagonalCoordinates_smooth :
    ContDiff ℝ (⊤ : ℕ∞) (diagonalCoordinates F) := by
  apply contDiff_pi.mpr
  intro w
  apply contDiff_pi.mpr
  intro i
  by_cases hi : i = 1
  · simp only [diagonalCoordinates, hi, ↓reduceIte]
    fun_prop
  · simp only [diagonalCoordinates, hi, ↓reduceIte]
    exact contDiff_const

private theorem diagonal_chart (z : KPGlobalTorusFunctionData.TorusArch F) :
    KPGlobalTorusBorelTwistCompatibility.groupArchChart F ζ hζ (diagonalCoordinates F z) =
      (KPGlobalTorusFunctionData.torusArchChart F ζ hζ z).val := by
  unfold KPGlobalTorusBorelTwistCompatibility.groupArchChart
    KPGlobalTorusFunctionData.torusArchChart KPGlobalTorusFunctionData.archDiagonalLift
  congr 2
  apply RestrictedProduct.ext
  intro v
  cases v with
  | inr q => rfl
  | inl w =>
    simp [KPGlobalTorusBorelTwistCompatibility.groupArchTuple,
      KPGlobalTorusFunctionData.archDiagonalTuple, diagonalCoordinates]

private theorem half_smooth : ContDiffOn ℝ (⊤ : ℕ∞)
    (fun z => KPGlobalTorusFunctionData.deltaHalf F ζ hζ
      (KPGlobalTorusFunctionData.torusArchChart F ζ hζ z))
    (KPGlobalTorusFunctionData.torusArchDomain F) := by
  have hd : ContDiff ℝ (⊤ : ℕ∞)
      (fun z : KPGlobalTorusFunctionData.TorusArch F => ∏ w, ‖z w‖ ^ 2) := by
    apply contDiff_prod
    intro w _
    have he : ContDiff ℝ (⊤ : ℕ∞)
        (fun z : KPGlobalTorusFunctionData.TorusArch F => z w) := by fun_prop
    exact he.norm_sq ℝ
  have hn (z : KPGlobalTorusFunctionData.TorusArch F)
      (hz : z ∈ KPGlobalTorusFunctionData.torusArchDomain F) :
      (∏ w, ‖z w‖ ^ 2) ≠ 0 := by
    exact Finset.prod_ne_zero_iff.mpr
      (fun w _ => pow_ne_zero _ (norm_ne_zero_iff.mpr (hz w)))
  have hc := Complex.ofRealCLM.contDiff.comp_contDiffOn (hd.contDiffOn.sqrt hn)
  apply hc.congr
  intro z hz
  simp only [KPGlobalTorusFunctionData.deltaHalf,
    KPGlobalTorusBorelNormTwistTransport.AnalyticInputs.delta_chart_formula F ζ hζ z hz]
  rfl

theorem literal_raw_torus_fiber_contDiffOn_source (h : Functions F ζ hζ) (hh : Smooth F ζ hζ h)
    (g : G F ζ hζ) (t : KPGlobalTorusFunctionData.E F ζ hζ) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z => (KPGlobalTorusFunctionData.deltaHalf F ζ hζ
          (KPGlobalTorusFunctionData.torusArchChart F ζ hζ z * t))⁻¹ *
        h ((KPGlobalTorusFunctionData.torusArchChart F ζ hζ z * t).val * g))
      (KPGlobalTorusFunctionData.torusArchDomain F) := by
  have hmap : Set.MapsTo (diagonalCoordinates F) (KPGlobalTorusFunctionData.torusArchDomain F)
      (KPGlobalTorusBorelTwistCompatibility.groupArchDomain F) := by
    intro z hz w
    exact hz w
  have hv := (literal_raw_group_chart_contDiffOn_source F ζ hζ h hh (t.val * g)).comp
    (diagonalCoordinates_smooth F).contDiffOn hmap
  have hv' : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z => h ((KPGlobalTorusFunctionData.torusArchChart F ζ hζ z).val * (t.val * g)))
      (KPGlobalTorusFunctionData.torusArchDomain F) := by
    simpa only [Function.comp_def, diagonal_chart] using hv
  have hm := ((half_smooth F ζ hζ).mul contDiffOn_const).inv (by
    intro z hz
    have hp (a : KPGlobalTorusFunctionData.E F ζ hζ) :
        KPGlobalTorusFunctionData.deltaHalf F ζ hζ a ≠ 0 := by
      have hn : 0 < (((KPGlobalTorusFunctionData.delta F ζ hζ a : NNReal) : ℝ)) := by
        exact_mod_cast (pos_iff_ne_zero.mpr (Units.ne_zero _))
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hn))
    exact mul_ne_zero (hp _) (hp t))
  convert hm.mul hv' using 1
  funext z
  simp [KPGlobalTorusFunctionData.deltaHalf, map_mul, Real.sqrt_mul, mul_assoc]

end DedekindZetaZeroFree.KPLiteralChamber

end
end

section

noncomputable section
open scoped NumberField Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 2500
namespace DedekindZetaZeroFree.KPLiteralChamber
open KPLiteralRaw
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

private theorem half_mul (a b : KPGlobalTorusFunctionData.E F ζ hζ) :
    KPGlobalTorusFunctionData.deltaHalf F ζ hζ (a*b) =
    KPGlobalTorusFunctionData.deltaHalf F ζ hζ a * KPGlobalTorusFunctionData.deltaHalf F ζ hζ b := by
  simp [KPGlobalTorusFunctionData.deltaHalf, map_mul, Real.sqrt_mul]
private theorem half_ne (a : KPGlobalTorusFunctionData.E F ζ hζ) : KPGlobalTorusFunctionData.deltaHalf F ζ hζ a ≠ 0 := by
  have hp : 0 < (((KPGlobalTorusFunctionData.delta F ζ hζ a : NNReal) : ℝ)) := by
    exact_mod_cast (pos_iff_ne_zero.mpr (Units.ne_zero _))
  exact Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hp))
private def fiber (K : Subgroup (G F ζ hζ)) (f : Flat F ζ hζ K) (g : G F ζ hζ) :
    KPGlobalTorusFunctionData.TorusFunctions F ζ hζ (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0) := by
  refine ⟨fun t => (KPGlobalTorusFunctionData.deltaHalf F ζ hζ t)⁻¹ * f.val 0 (t.val * g), ?_⟩
  intro r t
  have h := (literalSource F ζ hζ K f 0).property r 0 (t.val * g)
  have hn : KPGlobalTorusFunctionData.N F ζ hζ 0 = 1 := by
    unfold KPGlobalTorusFunctionData.N
    have ht : KPGlobalTorusFunctionData.rootTuple F ζ hζ 0 = 1 := by
      apply Subtype.ext
      funext v
      change KPStandardLocalRootLifts.N F ζ hζ v (KPAdelicCoverRestrictedProduct.adeleEval F v 0) = 1
      simp [KPAdelicCoverRestrictedProduct.adeleEval]
    rw [ht, map_one, map_one]
  simp only [hn, mul_one] at h
  change f.val 0 (r.val.val * (t.val * g)) = _ at h
  change (KPGlobalTorusFunctionData.deltaHalf F ζ hζ (r.val * t))⁻¹ * f.val 0 ((r.val.val * t.val) * g) = _
  rw [half_mul, mul_assoc, h]
  field_simp [half_ne F ζ hζ r.val, half_ne F ζ hζ t]
  <;> rfl

private theorem fiber_borel_cov (K : Subgroup (G F ζ hζ)) (f : Flat F ζ hζ K)
    (a t : KPGlobalTorusFunctionData.E F ζ hζ) (x : KPAdeles F) (g : G F ζ hζ) :
    (fiber F ζ hζ K f ((a.val * KPGlobalTorusFunctionData.N F ζ hζ x) * g)).val t =
      KPGlobalTorusFunctionData.deltaHalf F ζ hζ a * (fiber F ζ hζ K f g).val (t * a) := by
  change (KPGlobalTorusFunctionData.deltaHalf F ζ hζ t)⁻¹ *
    f.val 0 (t.val * ((a.val * KPGlobalTorusFunctionData.N F ζ hζ x) * g)) = _
  have he : t.val * ((a.val * KPGlobalTorusFunctionData.N F ζ hζ x) * g) =
      KPGlobalTorusFunctionData.N F ζ hζ ((KPGlobalTorusFunctionData.p F ζ hζ (t*a) : KPAdeles F) * x) * ((t*a).val * g) := by
    rw [← mul_assoc, ← mul_assoc]
    change (t*a).val * KPGlobalTorusFunctionData.N F ζ hζ x * g = _
    rw [coveredTorus_normalizes_upperRoot]
    simp [mul_assoc]
  rw [he, literal_unipotent_invariance]
  change _ = KPGlobalTorusFunctionData.deltaHalf F ζ hζ a *
    ((KPGlobalTorusFunctionData.deltaHalf F ζ hζ (t*a))⁻¹ * f.val 0 ((t*a).val*g))
  rw [half_mul]
  field_simp [half_ne F ζ hζ t, half_ne F ζ hζ a]

private theorem fiber_level (K : Subgroup (G F ζ hζ)) (f : Flat F ζ hζ K) (g : G F ζ hζ) :
    ∃ U : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ,
      fiber F ζ hζ K f g ∈ KPGlobalTorusFunctionData.RightLevel
        (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0).H
        (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0).character.toMonoidHom
        ((KPGlobalTorusFunctionData.globalLevel F ζ hζ U).comap (KPGlobalTorusFunctionData.torus F ζ hζ).subtype) := by
  obtain ⟨J, hJ⟩ := (f.property.1 0).1.2.2
  obtain ⟨U, hc, hU⟩ := KPGlobalTorusBorelTwistCompatibilityBorelInduction.UniformFiberLevel.exists_compact_conjugate_torus_level F ζ hζ J g
  refine ⟨U, ?_⟩
  intro u
  apply Subtype.ext
  funext t
  change (KPGlobalTorusFunctionData.deltaHalf F ζ hζ (t*u.val))⁻¹ * f.val 0 ((t*u.val).val*g) =
    (KPGlobalTorusFunctionData.deltaHalf F ζ hζ t)⁻¹ * f.val 0 (t.val*g)
  have hd := KPGlobalTorusBorelNormTwistTransport.delta_compact_subgroup F ζ hζ
    ((KPGlobalTorusFunctionData.globalLevel F ζ hζ U).comap (KPGlobalTorusFunctionData.torus F ζ hζ).subtype) hc u
  have hh : KPGlobalTorusFunctionData.deltaHalf F ζ hζ u.val = 1 := by
    simp [KPGlobalTorusFunctionData.deltaHalf, hd]
  rw [half_mul, hh, mul_one]
  congr 1
  have he : (t*u.val).val*g = (t.val*g)*(g⁻¹*u.val.val*g) := by simp; group
  rw [he]
  exact hJ _ _ (hU u)

theorem literal_raw_torus_fiber_contDiffOn (h : Functions F ζ hζ) (hh : Smooth F ζ hζ h)
    (g : G F ζ hζ) (t : KPGlobalTorusFunctionData.E F ζ hζ) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z => (KPGlobalTorusFunctionData.deltaHalf F ζ hζ
          (KPGlobalTorusFunctionData.torusArchChart F ζ hζ z * t))⁻¹ *
        h ((KPGlobalTorusFunctionData.torusArchChart F ζ hζ z * t).val * g))
      (KPGlobalTorusFunctionData.torusArchDomain F) := by
  exact literal_raw_torus_fiber_contDiffOn_source F ζ hζ h hh g t

theorem literal_zero_induced_lift (K : Subgroup (G F ζ hζ))
    (hK : IwasawaCompact F ζ hζ K) (f : Flat F ζ hζ K) :
    ∃ p : KPGlobalTorusBorelTwistCompatibility.Induced F ζ hζ
        (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0),
      ∀ (g : G F ζ hζ) (t : KPGlobalTorusFunctionData.E F ζ hζ),
        (p.val.val g).val.val t =
          (KPGlobalTorusFunctionData.deltaHalf F ζ hζ t)⁻¹ * f.val 0 (t.val * g) := by
  have hs (g : G F ζ hζ) : fiber F ζ hζ K f g ∈
      KPGlobalTorusFunctionData.TorusSmoothUnion F ζ hζ
        (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0) := by
    obtain ⟨U, hU⟩ := fiber_level F ζ hζ K f g
    apply Submodule.mem_iSup_of_mem U
    refine ⟨?_, hU⟩
    intro t
    exact literal_raw_torus_fiber_contDiffOn F ζ hζ (f.val 0) (f.property.1 0).1 g t
  let p : KPGlobalTorusBorelTwistCompatibility.InducedFunctions F ζ hζ
      (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0) :=
    ⟨fun g => ⟨fiber F ζ hζ K f g, hs g⟩, by
      intro a x g
      apply Subtype.ext
      apply Subtype.ext
      funext t
      exact fiber_borel_cov F ζ hζ K f a t x g⟩
  obtain ⟨J, hJ⟩ := (f.property.1 0).1.2.2
  have hp : p ∈ KPGlobalTorusBorelTwistCompatibility.Induced F ζ hζ
      (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0) := by
    apply Submodule.mem_iSup_of_mem J
    constructor
    · intro g
      simpa [p, fiber, KPGlobalTorusFunctionData.deltaHalf] using
        literal_raw_group_chart_contDiffOn F ζ hζ (f.val 0) (f.property.1 0).1 g
    · intro g j
      apply Subtype.ext
      apply Subtype.ext
      funext t
      change (KPGlobalTorusFunctionData.deltaHalf F ζ hζ t)⁻¹ * f.val 0 (t.val*(g*j.val)) =
        (KPGlobalTorusFunctionData.deltaHalf F ζ hζ t)⁻¹ * f.val 0 (t.val*g)
      rw [← mul_assoc, hJ _ _ j.property]
  exact ⟨⟨p, hp⟩, fun _ _ => rfl⟩

end DedekindZetaZeroFree.KPLiteralChamber

end
end

section

noncomputable section
open scoped NumberField Classical
namespace DedekindZetaZeroFree.KPLiteralChamber
open KPLiteralRaw
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

theorem literal_zero_finite_stage (K : Subgroup (G F ζ hζ))
    (f : Flat F ζ hζ K) :
    ∃ (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
      (T : KPGlobalEisensteinData.CompactTypeStage
        ((KPGlobalTorusFunctionData.borelRightTranslation F ζ hζ
          (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0)).comp K.subtype)),
      literalSource F ζ hζ K f 0 ∈
        fixedSubmodule
          ((KPGlobalTorusFunctionData.borelRightTranslation F ζ hζ
            (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0)).comp
              (KPGlobalTorusFunctionData.finitePart F ζ hζ).subtype)
          U.toOpenSubgroup.toSubgroup ∧
      literalSource F ζ hζ K f 0 ∈ T.space := by
  let e : KPMsRationalCompactCrossPairing.Source F ζ hζ 0 →ₗ[ℂ]
      Functions F ζ hζ :=
    { toFun := fun v => v.val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have he : Function.Injective e := by
    intro v w h
    exact Subtype.ext h
  obtain ⟨S, hS, hfS, hstable⟩ := f.property.2.2
  letI : Module.Finite ℂ S := hS
  let T : KPGlobalEisensteinData.CompactTypeStage
      ((KPGlobalTorusFunctionData.borelRightTranslation F ζ hζ
        (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0)).comp K.subtype) :=
    { space := S.comap e
      finiteDimensional := by
        exact FiniteDimensional.of_injective
          (e.restrict (fun _ hv => hv : ∀ v ∈ S.comap e, e v ∈ S))
          (by
            intro v w h
            apply Subtype.ext
            apply he
            exact congrArg (fun x : S => (x : Functions F ζ hζ)) h)
      invariant := by
        intro k v hv
        exact hstable k (e v) hv }
  obtain ⟨U, hU⟩ := (f.property.1 0).1.2.2
  refine ⟨U, T, ?_, hfS⟩
  intro u
  apply Subtype.ext
  funext g
  exact hU g u.val.val (Subgroup.mem_map.mpr ⟨u.val, u.property, rfl⟩)

theorem literal_zero_mem_sourceCore (K : Subgroup (G F ζ hζ))
    (hK : IwasawaCompact F ζ hζ K) (f : Flat F ζ hζ K) :
    literalSource F ζ hζ K f 0 ∈
      KPMsRationalCompactCrossPairing.sourceCore F ζ hζ
        (literalIwasawa F ζ hζ K hK) := by
  obtain ⟨p, hp⟩ := literal_zero_induced_lift F ζ hζ K hK f
  have hs : literalSource F ζ hζ K f 0 ∈
      KPMsRationalCompactCrossPairing.scalarSmooth F ζ hζ
        (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0) := by
    refine ⟨p, ?_⟩
    apply Subtype.ext
    funext g
    rw [KPGlobalTorusBorelTwistCompatibility.scalarSection_formula, hp]
    simp [KPGlobalTorusFunctionData.deltaHalf, literalSource]
  obtain ⟨U, T, hU, hT⟩ := literal_zero_finite_stage F ζ hζ K f
  exact Submodule.mem_iSup_of_mem U
    (Submodule.mem_iSup_of_mem T ⟨⟨hs, hU⟩, hT⟩)

def literalCore (K : Subgroup (G F ζ hζ))
    (hK : IwasawaCompact F ζ hζ K) (f : Flat F ζ hζ K) :
    KPMsRationalCompactCrossPairing.Vplus F ζ hζ (literalIwasawa F ζ hζ K hK) :=
  ⟨literalSource F ζ hζ K f 0, literal_zero_mem_sourceCore F ζ hζ K hK f⟩
end DedekindZetaZeroFree.KPLiteralChamber

end
end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.ScatteringChamberAnalyticity
section






noncomputable section
open scoped NumberField Classical Topology
open NumberField MeasureTheory Filter Complex

namespace DedekindZetaZeroFree.KPLiteralScatteringGlobalContinuation
open KPLiteralRaw

private lemma exp_derivative_bound (x y l r : ℝ) (hr : 0 < r)
    (hxy : |x - y| < r) :
    |l| * Real.exp (x * l) ≤ r⁻¹ *
      (Real.exp ((y + 2 * r) * l) + Real.exp ((y - 2 * r) * l)) := by
  have hi : 0 ≤ r⁻¹ := le_of_lt (inv_pos.mpr hr)
  have hb : |l| * Real.exp (x * l) ≤ r⁻¹ * Real.exp (x * l + r * |l|) := by
    have hl : |l| ≤ r⁻¹ * Real.exp (r * |l|) := by
      have h := Real.add_one_le_exp (r * |l|)
      have h' : r * |l| ≤ Real.exp (r * |l|) := by linarith
      have h'' : |l| ≤ Real.exp (r * |l|) / r :=
        (le_div_iff₀ hr).2 (by simpa [mul_comm] using h')
      simpa [div_eq_mul_inv, mul_comm] using h''
    calc
      _ ≤ (r⁻¹ * Real.exp (r * |l|)) * Real.exp (x * l) :=
        mul_le_mul_of_nonneg_right hl (Real.exp_pos _).le
      _ = r⁻¹ * Real.exp (x * l + r * |l|) := by rw [Real.exp_add]; ring
  rcases le_total 0 l with hl | hl
  · rw [abs_of_nonneg hl] at hb ⊢
    have hx : x ≤ y + r := by have := (abs_lt.mp hxy).2; linarith
    calc
      _ ≤ r⁻¹ * Real.exp (x * l + r * l) := hb
      _ ≤ r⁻¹ * Real.exp ((y + 2 * r) * l) := by
        gcongr
        nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.exp_pos _).le) hi
  · rw [abs_of_nonpos hl] at hb ⊢
    have hx : y - r ≤ x := by have := (abs_lt.mp hxy).1; linarith
    calc
      _ ≤ r⁻¹ * Real.exp (x * l + r * -l) := hb
      _ ≤ r⁻¹ * Real.exp ((y - 2 * r) * l) := by
        gcongr
        nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.exp_pos _).le) hi

lemma exponential_integral_differentiable
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (l : X → ℝ) (c : X → ℂ)
    (b : ℝ) (hint : ∀ s : ℂ, b < s.re →
      Integrable (fun a => Complex.exp (s * (l a : ℂ)) * c a) μ) :
    DifferentiableOn ℂ (fun s => ∫ a, Complex.exp (s * (l a : ℂ)) * c a ∂μ)
      {s : ℂ | b < s.re} := by
  intro z hz
  change b < z.re at hz
  let F : ℂ → X → ℂ := fun s a => Complex.exp (s * (l a : ℂ)) * c a
  let F' : ℂ → X → ℂ := fun s a => (l a : ℂ) * F s a
  have hd (s : ℂ) (a : X) : HasDerivAt (fun t => F t a) (F' s a) s := by
    dsimp [F, F']
    convert ((Complex.hasDerivAt_exp (s * (l a : ℂ))).comp s
      ((hasDerivAt_id s).mul_const (l a : ℂ))).mul_const (c a) using 1
    · ext t; simp [mul_comm]
    · ring
  have hm : AEStronglyMeasurable (F' z) μ := by
    let q : ℕ → ℂ := fun n => 1 / ((n : ℂ) + 1)
    have hq : Tendsto q atTop (𝓝[≠] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall ?_⟩
      intro n
      simp only [q, Set.mem_compl_iff, Set.mem_singleton_iff, one_div, inv_eq_zero]
      have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      exact_mod_cast hn
    apply aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n a => (q n)⁻¹ • (F (z + q n) a - F z a))
    · intro n
      change AEStronglyMeasurable ((q n)⁻¹ • (fun a => F (z + q n) a - F z a)) μ
      apply AEStronglyMeasurable.const_smul
      apply AEStronglyMeasurable.sub _ (hint z hz).aestronglyMeasurable
      apply (hint (z + q n) ?_).aestronglyMeasurable
      have hqpos : 0 < (q n).re := by
        simp [q, Complex.normSq]
        positivity
      simp only [Complex.add_re]
      linarith
    · exact ae_of_all μ fun a => (hd z a).tendsto_slope_zero.comp hq
  let r : ℝ := (z.re - b) / 4
  have hr : 0 < r := by dsimp [r]; linarith
  have hp : b < (z + (2 * r : ℝ)).re := by simp only [add_re, ofReal_re]; linarith
  have hn : b < (z - (2 * r : ℝ)).re := by simp only [sub_re, ofReal_re]; dsimp [r]; linarith
  let B : X → ℝ := fun a => r⁻¹ * (‖F (z + (2 * r : ℝ)) a‖ + ‖F (z - (2 * r : ℝ)) a‖)
  have hB : Integrable B μ :=
    (((hint _ hp).norm).add ((hint _ hn).norm)).const_mul _
  have hball : ∀ s ∈ Metric.ball z r, b < s.re := by
    intro s hs
    have hnorm : |s.re - z.re| < r :=
      (abs_re_le_norm (s - z)).trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hs)
    have := (abs_lt.mp hnorm).1
    dsimp [r] at this
    linarith
  have hbnd : ∀ a s, s ∈ Metric.ball z r → ‖F' s a‖ ≤ B a := by
    intro a s hs
    have hnorm : |s.re - z.re| < r :=
      (abs_re_le_norm (s - z)).trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hs)
    have he := mul_le_mul_of_nonneg_right
      (exp_derivative_bound s.re z.re (l a) r hr hnorm) (norm_nonneg (c a))
    simpa [F', F, B, norm_mul, Complex.norm_exp, Complex.mul_re,
      mul_add, add_mul, mul_assoc, Real.norm_eq_abs] using he
  have hder := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (bound := B) (Metric.ball_mem_nhds z hr)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds z hr)
      (fun s hs => (hint s (hball s hs)).aestronglyMeasurable))
    (hint z hz) hm (ae_of_all μ fun a s hs => hbnd a s hs) hB
    (ae_of_all μ fun a s _ => hd s a)).2
  exact hder.differentiableAt.differentiableWithinAt

end DedekindZetaZeroFree.KPLiteralScatteringGlobalContinuation

end

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Dedekind.PositiveExteriorZetaResidue
section






namespace DedekindZetaZeroFree.PositiveZetaResidue

noncomputable section
open scoped NumberField Topology
open Filter IsDedekindDomain

def exteriorEulerFactor (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (s : ℂ) : ℂ :=
  ∏ p ∈ S, (1 - (Ideal.absNorm p.asIdeal : ℂ) ^ (-s))

def exteriorResidue (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) : ℝ :=
  NumberField.dedekindZeta_residue F *
    ∏ p ∈ S, (1 - (Ideal.absNorm p.asIdeal : ℝ)⁻¹)

def exteriorRegularization (F : Type) [Field F] [NumberField F]
    {η : RayClassCharacter F (⊤ : Ideal (𝓞 F))}
    (P : PrincipalRayHeckeData F ⊤ η)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (s : ℂ) : ℂ :=
  P.R s * exteriorEulerFactor F S s

theorem principal_continuation_eq_dedekindZeta
    (F : Type) [Field F] [NumberField F]
    (η : RayClassCharacter F (⊤ : Ideal (𝓞 F))) (hη : η.IsPrincipal)
    (P : PrincipalRayHeckeData F ⊤ η) (s : ℂ) (hs : 1 < s.re) :
    P.L s = NumberField.dedekindZeta F s := by
  have hsum := (P.series s hs).summable
  have hgroup := hsum.hasSum.tsum_fiberwise (fun I : Ideal (𝓞 F) => Ideal.absNorm I)
  have hfiber (n : ℕ) :
      (∑' I : {I : Ideal (𝓞 F) // Ideal.absNorm I = n},
        η I.val * (Ideal.absNorm I.val : ℂ) ^ (-s)) =
      LSeries.term (fun n => (Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = n} : ℂ)) s n := by
    by_cases hn : n = 0
    · subst n
      have hz (I : {I : Ideal (𝓞 F) // Ideal.absNorm I = 0}) :
          η I.val * (Ideal.absNorm I.val : ℂ) ^ (-s) = 0 := by
        have hI : I.val = ⊥ := Ideal.absNorm_eq_zero_iff.mp I.property
        rw [hI, (η.eq_zero_iff' ⊥).mpr (Or.inl rfl), zero_mul]
      simp [hz, LSeries.term]
    · have hterm (I : {I : Ideal (𝓞 F) // Ideal.absNorm I = n}) :
          η I.val * (Ideal.absNorm I.val : ℂ) ^ (-s) = (n : ℂ) ^ (-s) := by
        have hI : I.val ≠ ⊥ := by
          intro h
          exact hn (by simpa [h] using I.property.symm)
        rw [hη I.val hI (by simp), one_mul, I.property]
      simp_rw [hterm]
      rw [tsum_const, nsmul_eq_mul, LSeries.term_of_ne_zero hn]
      simp [Complex.cpow_neg, div_eq_mul_inv]
  have heq : (fun n => ∑' I : {I : Ideal (𝓞 F) // Ideal.absNorm I = n},
      η I.val * (Ideal.absNorm I.val : ℂ) ^ (-s)) =
      LSeries.term (fun n => (Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = n} : ℂ)) s :=
    funext hfiber
  change HasSum (fun n => ∑' I : {I : Ideal (𝓞 F) // Ideal.absNorm I = n},
    η I.val * (Ideal.absNorm I.val : ℂ) ^ (-s)) _ at hgroup
  rw [heq] at hgroup
  exact (P.series s hs).tsum_eq.symm.trans hgroup.tsum_eq.symm

theorem principal_regularization_at_one
    (F : Type) [Field F] [NumberField F]
    (η : RayClassCharacter F (⊤ : Ideal (𝓞 F))) (hη : η.IsPrincipal)
    (P : PrincipalRayHeckeData F ⊤ η) :
    P.R 1 = (NumberField.dedekindZeta_residue F : ℂ) := by
  have hopen : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hcont : ContinuousAt P.R 1 :=
    (P.R_holo.differentiableAt (hopen.mem_nhds (by norm_num))).continuousAt
  have hlim : Tendsto (fun x : ℝ => P.R (x : ℂ)) (𝓝[>] 1) (𝓝 (P.R 1)) :=
    hcont.tendsto.comp (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  apply tendsto_nhds_unique hlim
  apply (NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT F).congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : 1 < (x : ℂ).re := by simpa using hx
  rw [P.regularized _ (zero_lt_one.trans hx') (by intro h; rw [h] at hx'; norm_num at hx'),
    principal_continuation_eq_dedekindZeta F η hη P _ hx']

theorem exterior_residue_pos
    (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    0 < exteriorResidue F S := by
  classical
  apply mul_pos (NumberField.dedekindZeta_residue_pos F)
  apply Finset.prod_pos
  intro p hp
  have hn : (1 : ℝ) < Ideal.absNorm p.asIdeal := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm p
  exact sub_pos.mpr ((inv_lt_one₀ (zero_lt_one.trans hn)).mpr hn)

theorem exterior_regularization_at_one
    (F : Type) [Field F] [NumberField F]
    (η : RayClassCharacter F (⊤ : Ideal (𝓞 F))) (hη : η.IsPrincipal)
    (P : PrincipalRayHeckeData F ⊤ η)
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    exteriorRegularization F P S 1 = (exteriorResidue F S : ℂ) := by
  simp [exteriorRegularization, exteriorEulerFactor, exteriorResidue,
    principal_regularization_at_one F η hη P, Complex.cpow_neg,
    Complex.cpow_one, Complex.ofReal_prod]

end
end DedekindZetaZeroFree.PositiveZetaResidue

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Dedekind.ExceptionalEulerNormalizer
section









namespace DedekindZetaZeroFree.GlobalZetaNormalizer

noncomputable section
open scoped NumberField Topology
open Filter IsDedekindDomain

 def principalCharacter (F : Type) [Field F] [NumberField F] :
    RayClassCharacter F (⊤ : Ideal (𝓞 F)) :=
  Classical.choose (PrincipalMu12Pointwise.principal_primitive_top_character_exists F)

 theorem principalCharacter_principal (F : Type) [Field F] [NumberField F] :
    (principalCharacter F).IsPrincipal :=
  (Classical.choose_spec
    (PrincipalMu12Pointwise.principal_primitive_top_character_exists F)).1

 theorem principalCharacter_primitive (F : Type) [Field F] [NumberField F] :
    (principalCharacter F).IsPrimitive :=
  (Classical.choose_spec
    (PrincipalMu12Pointwise.principal_primitive_top_character_exists F)).2

def principalData
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12) :
    PrincipalRayHeckeData F ⊤ (principalCharacter F) :=
  principalRayHeckeData  F (primitive12_totallyComplex F ζ hζ) ⊤ top_ne_bot
    (principalCharacter F) (principalCharacter_primitive F) (principalCharacter_principal F)

def zetaRegularization
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (z : ℂ) : ℂ :=
  principalHeckeEntireRegularization F ⊤ (principalCharacter F)
    (principalData  F ζ hζ) z

def zeta
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (z : ℂ) : ℂ :=
  zetaRegularization  F ζ hζ z / (z - 1)

def exteriorZeta
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (z : ℂ) : ℂ :=
  zeta  F ζ hζ z * PositiveZetaResidue.exteriorEulerFactor F S z

def exteriorRegularization
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (z : ℂ) : ℂ :=
  zetaRegularization  F ζ hζ z * PositiveZetaResidue.exteriorEulerFactor F S z

def exceptionalNormalizer
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (s : ℂ) : ℂ :=
  exteriorZeta  F ζ hζ S (1 + 6 * s) /
    exteriorZeta  F ζ hζ S (2 + 6 * s)

def exceptionalRegularization
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (s : ℂ) : ℂ :=
  exteriorRegularization  F ζ hζ S (1 + 6 * s) /
    (6 * exteriorZeta  F ζ hζ S (2 + 6 * s))

theorem actual_principal_continuation

    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12) :
    let Z := zeta  F ζ hζ
    let R := zetaRegularization  F ζ hζ
    let P := principalData  F ζ hζ
    MeromorphicOn Z Set.univ ∧ DifferentiableOn ℂ Z {1}ᶜ ∧
    Differentiable ℂ R ∧
    (∀ z : ℂ, z ≠ 1 → R z = (z - 1) * Z z) ∧
    (∀ z : ℂ, 0 < z.re → R z = P.R z) ∧
    (∀ z : ℂ, 0 < z.re → z ≠ 1 → Z z = P.L z) ∧
    (∀ z : ℂ, 1 < z.re → Z z = NumberField.dedekindZeta F z) ∧
    (∀ z : ℂ, 1 < z.re →
      HasSum (fun I : Ideal (𝓞 F) => (Ideal.absNorm I : ℂ) ^ (-z)) (Z z)) := by
  dsimp only
  let P := principalData  F ζ hζ
  let R := zetaRegularization  F ζ hζ
  have hR : Differentiable ℂ R :=
    principalHeckeEntireRegularization_differentiable F
      (primitive12_totallyComplex F ζ hζ) ⊤ top_ne_bot (principalCharacter F) P
  have hbridge : ∀ z : ℂ, 0 < z.re → R z = P.R z := fun z hz =>
    principalHeckeEntireRegularization_eq_bridge F
      (primitive12_totallyComplex F ζ hζ) ⊤ top_ne_bot (principalCharacter F) P z hz
  have hL : ∀ z : ℂ, 0 < z.re → z ≠ 1 → zeta  F ζ hζ z = P.L z := by
    intro z hz hz1
    change R z / (z - 1) = P.L z
    rw [hbridge z hz, P.regularized z hz hz1, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hz1)]
  have hZ : MeromorphicOn (zeta  F ζ hζ) Set.univ := by
    exact (hR.differentiableOn.analyticOnNhd isOpen_univ).meromorphicOn.div
      ((analyticOnNhd_id.sub analyticOnNhd_const).meromorphicOn)
  refine ⟨hZ, ?_, hR, ?_, hbridge, hL, ?_, ?_⟩
  · intro z hz
    exact ((hR z).div (differentiableAt_id.sub_const 1)
      (sub_ne_zero.mpr (by simpa using hz))).differentiableWithinAt
  · intro z hz
    change R z = (z - 1) * (R z / (z - 1))
    field_simp
  · intro z hz
    rw [hL z (zero_lt_one.trans hz) (by intro h; rw [h] at hz; norm_num at hz)]
    exact PositiveZetaResidue.principal_continuation_eq_dedekindZeta F
      (principalCharacter F) (principalCharacter_principal F) P z hz
  · intro z hz
    rw [hL z (zero_lt_one.trans hz) (by intro h; rw [h] at hz; norm_num at hz)]
    convert P.series z hz using 1
    ext I
    by_cases hI : I = ⊥
    · subst I
      simp [(principalCharacter F).eq_zero_iff', Complex.zero_cpow
        (show -z ≠ 0 by intro h; have := congrArg Complex.re h; simp at this; linarith)]
    · rw [principalCharacter_principal F I hI (by simp), one_mul]

theorem exterior_zeta_at_two_pos

    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    (exteriorZeta  F ζ hζ S 2).im = 0 ∧
    0 < (exteriorZeta  F ζ hζ S 2).re := by
  have hs := (actual_principal_continuation  F ζ hζ).2.2.2.2.2.2.2 2 (by norm_num)
  have hterm (I : Ideal (𝓞 F)) :
      (Ideal.absNorm I : ℂ) ^ (-(2 : ℂ)) = (((Ideal.absNorm I : ℝ) ^ 2)⁻¹ : ℝ) := by
    simp [Complex.cpow_neg, Complex.cpow_two]
  have hre := Complex.hasSum_re hs
  have him := Complex.hasSum_im hs
  simp_rw [hterm, Complex.ofReal_re] at hre
  simp_rw [hterm, Complex.ofReal_im] at him
  have hZi : (zeta  F ζ hζ 2).im = 0 := by simpa using him.tsum_eq.symm
  have hZp : 0 < (zeta  F ζ hζ 2).re := by
    rw [← hre.tsum_eq]
    apply hre.summable.tsum_pos (i := (⊤ : Ideal (𝓞 F)))
    · intro I; positivity
    · simp
  have he : PositiveZetaResidue.exteriorEulerFactor F S 2 =
      ((∏ p ∈ S, (1 - ((Ideal.absNorm p.asIdeal : ℝ) ^ 2)⁻¹) : ℝ) : ℂ) := by
    simp [PositiveZetaResidue.exteriorEulerFactor, hterm, Complex.ofReal_prod]
  have hep : 0 < ∏ p ∈ S, (1 - ((Ideal.absNorm p.asIdeal : ℝ) ^ 2)⁻¹) := by
    apply Finset.prod_pos
    intro p hp
    have hn : (1 : ℝ) < Ideal.absNorm p.asIdeal := by
      exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm p
    have hn2 : (1 : ℝ) < (Ideal.absNorm p.asIdeal : ℝ) ^ 2 := by nlinarith
    exact sub_pos.mpr ((inv_lt_one₀ (by positivity)).mpr hn2)
  simp only [exteriorZeta, he, Complex.mul_im, Complex.mul_re, Complex.ofReal_im,
    Complex.ofReal_re, hZi, mul_zero, zero_mul, add_zero, sub_zero]
  exact ⟨trivial, mul_pos hZp hep⟩

private theorem euler_differentiable (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    Differentiable ℂ (PositiveZetaResidue.exteriorEulerFactor F S) := by
  intro s
  apply DifferentiableAt.fun_finsetProd
  intro p hp
  apply (differentiableAt_const (1 : ℂ)).sub
  apply differentiableAt_id.neg.const_cpow
  left
  exact_mod_cast (zero_lt_one.trans
    (NumberField.HeightOneSpectrum.one_lt_absNorm p)).ne'

theorem exterior_positive_simple_residue

    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    let ZS := exteriorZeta  F ζ hζ S
    let RS := exteriorRegularization  F ζ hζ S
    let rS := PositiveZetaResidue.exteriorResidue F S
    MeromorphicOn ZS Set.univ ∧
    0 < rS ∧ RS 1 = (rS : ℂ) ∧
    (∃ V : Set ℂ, IsOpen V ∧ (1 : ℂ) ∈ V ∧ DifferentiableOn ℂ RS V ∧
      (∀ z ∈ V, z ≠ 1 → RS z = (z - 1) * ZS z)) ∧
    meromorphicOrderAt ZS 1 = (-1 : WithTop ℤ) ∧
    Tendsto (fun z : ℂ => (z - 1) * ZS z) (𝓝[≠] 1) (𝓝 (rS : ℂ)) := by
  dsimp only
  let ZS := exteriorZeta  F ζ hζ S
  let RS := exteriorRegularization  F ζ hζ S
  have hc := actual_principal_continuation  F ζ hζ
  have hg : Differentiable ℂ RS := hc.2.2.1.mul (euler_differentiable F S)
  have hm : MeromorphicOn ZS Set.univ := hc.1.mul
    (((euler_differentiable F S).differentiableOn.analyticOnNhd isOpen_univ).meromorphicOn)
  have hv : RS 1 = (PositiveZetaResidue.exteriorResidue F S : ℂ) := by
    change zetaRegularization  F ζ hζ 1 * _ = _
    rw [hc.2.2.2.2.1 1 (by norm_num)]
    exact PositiveZetaResidue.exterior_regularization_at_one F (principalCharacter F)
      (principalCharacter_principal F) (principalData  F ζ hζ) S
  have hp := PositiveZetaResidue.exterior_residue_pos F S
  have heq : ∀ z : ℂ, z ≠ 1 → RS z = (z - 1) * ZS z := by
    intro z hz
    dsimp [RS, ZS, exteriorRegularization, exteriorZeta]
    rw [hc.2.2.2.1 z hz, mul_assoc]
  have hev : ∀ᶠ z in 𝓝[≠] (1 : ℂ), ZS z = (z - 1) ^ (-1 : ℤ) • RS z := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hn : z - 1 ≠ 0 := sub_ne_zero.mpr (by simpa using hz)
    rw [heq z (by simpa using hz), zpow_neg_one, smul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hn, one_mul]
  have han : AnalyticAt ℂ RS 1 := hg.differentiableOn.analyticOnNhd isOpen_univ 1 trivial
  have hne : RS 1 ≠ 0 := by rw [hv]; exact_mod_cast hp.ne'
  refine ⟨hm, hp, hv, ⟨Set.univ, isOpen_univ, trivial, hg.differentiableOn,
    fun z _ hz => heq z hz⟩, ?_, ?_⟩
  · exact (meromorphicOrderAt_eq_int_iff (hm 1 trivial)).mpr ⟨RS, han, hne, hev⟩
  · rw [← hv]
    apply (hg.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact heq z (by simpa using hz)

theorem positive_simple_exceptional_normalizer

    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    let ZS := exteriorZeta  F ζ hζ S
    let rS := PositiveZetaResidue.exteriorResidue F S
    let cS := exceptionalNormalizer  F ζ hζ S
    let gS := exceptionalRegularization  F ζ hζ S
    ∃ ε : ℝ, 0 < ε ∧
      (∀ s ∈ Metric.ball (0 : ℂ) ε, ZS (2 + 6 * s) ≠ 0) ∧
      MeromorphicOn cS (Metric.ball (0 : ℂ) ε) ∧
      DifferentiableOn ℂ gS (Metric.ball (0 : ℂ) ε) ∧
      (∀ s ∈ Metric.ball (0 : ℂ) ε, s ≠ 0 → gS s = s * cS s) ∧
      gS 0 = (rS : ℂ) / (6 * ZS 2) ∧
      (gS 0).im = 0 ∧ 0 < (gS 0).re ∧
      meromorphicOrderAt cS 0 = (-1 : WithTop ℤ) ∧
      Tendsto (fun s : ℂ => s * cS s) (𝓝[≠] 0)
        (𝓝 ((rS : ℂ) / (6 * ZS 2))) := by
  dsimp only
  let ZS := exteriorZeta  F ζ hζ S
  let RS := exteriorRegularization  F ζ hζ S
  let rS := PositiveZetaResidue.exteriorResidue F S
  let cS := exceptionalNormalizer  F ζ hζ S
  let gS := exceptionalRegularization  F ζ hζ S
  let A : ℂ → ℂ := fun s => 1 + 6 * s
  let B : ℂ → ℂ := fun s => 2 + 6 * s
  have hA : Differentiable ℂ A := (differentiable_const (1 : ℂ)).add
    ((differentiable_const (6 : ℂ)).mul differentiable_id)
  have hB : Differentiable ℂ B := (differentiable_const (2 : ℂ)).add
    ((differentiable_const (6 : ℂ)).mul differentiable_id)
  have hc := actual_principal_continuation  F ζ hζ
  have hr := exterior_positive_simple_residue  F ζ hζ S
  have hR : Differentiable ℂ RS := hc.2.2.1.mul (euler_differentiable F S)
  have hZ : DifferentiableOn ℂ ZS {1}ᶜ := hc.2.1.mul (euler_differentiable F S).differentiableOn
  have htwo := exterior_zeta_at_two_pos  F ζ hζ S
  have htwo_ne : ZS 2 ≠ 0 := by
    intro h
    have he : (ZS 2).re = 0 := congrArg Complex.re h
    exact (ne_of_gt htwo.2) he
  let U : Set ℂ := {s | B s ≠ 1}
  have hU : IsOpen U := isOpen_ne.preimage hB.continuous
  have h0U : (0 : ℂ) ∈ U := by norm_num [U, B]
  have hD : DifferentiableOn ℂ (ZS ∘ B) U :=
    hZ.comp hB.differentiableOn (fun s hs => by simpa [U] using hs)
  have hD0 : ContinuousAt (ZS ∘ B) 0 :=
    (hD.differentiableAt (hU.mem_nhds h0U)).continuousAt
  have hDne : ∀ᶠ s in 𝓝 (0 : ℂ), ZS (B s) ≠ 0 :=
    hD0.eventually_ne (by simpa [B] using htwo_ne)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hDne.and (hU.mem_nhds h0U))
  have hg : DifferentiableOn ℂ gS (Metric.ball 0 ε) := by
    apply (hR.comp hA).differentiableOn.div
      ((differentiable_const (6 : ℂ)).differentiableOn.mul
        (hD.mono (fun s hs => (hball s hs).2)))
    intro s hs
    exact mul_ne_zero (by norm_num) (hball s hs).1
  have hm : MeromorphicOn cS (Metric.ball 0 ε) :=
    (hr.1.comp_analyticOnNhd (hA.differentiableOn.analyticOnNhd Metric.isOpen_ball)
      (fun _ _ => trivial)).div
    (hr.1.comp_analyticOnNhd (hB.differentiableOn.analyticOnNhd Metric.isOpen_ball)
      (fun _ _ => trivial))
  have heq : ∀ s : ℂ, s ≠ 0 → gS s = s * cS s := by
    intro s hs
    dsimp [gS, cS, exceptionalRegularization, exceptionalNormalizer,
      exteriorRegularization, exteriorZeta, zeta]
    have h6 : (6 : ℂ) * s ≠ 0 := mul_ne_zero (by norm_num) hs
    simp only [add_sub_cancel_left]
    field_simp
  have hv : gS 0 = (rS : ℂ) / (6 * ZS 2) := by
    simpa [gS, exceptionalRegularization, rS] using
      congrArg (fun w : ℂ => w / (6 * ZS 2)) hr.2.2.1
  have hreal : ZS 2 = ((ZS 2).re : ℂ) := by
    apply Complex.ext
    · simp
    · simpa using htwo.1
  have hp : 0 < rS / (6 * (ZS 2).re) := div_pos hr.2.1 (mul_pos (by norm_num) htwo.2)
  have hvreal : gS 0 = ((rS / (6 * (ZS 2).re) : ℝ) : ℂ) := by
    rw [hv, hreal]
    push_cast
    rfl
  have hg0 : AnalyticAt ℂ gS 0 := hg.analyticAt (Metric.ball_mem_nhds 0 hε)
  have hgne : gS 0 ≠ 0 := by rw [hvreal]; exact_mod_cast hp.ne'
  have hev : ∀ᶠ s in 𝓝[≠] (0 : ℂ), cS s = (s - 0) ^ (-1 : ℤ) • gS s := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hn : s ≠ 0 := by simpa using hs
    rw [heq s hn, sub_zero, zpow_neg_one, smul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hn, one_mul]
  have horder : meromorphicOrderAt cS 0 = (-1 : WithTop ℤ) :=
    (meromorphicOrderAt_eq_int_iff (hm 0 (Metric.mem_ball_self hε))).mpr
      ⟨gS, hg0, hgne, hev⟩
  have ht : Tendsto (fun s : ℂ => s * cS s) (𝓝[≠] 0)
      (𝓝 ((rS : ℂ) / (6 * ZS 2))) := by
    rw [← hv]
    apply (hg0.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact heq s (by simpa using hs)
  refine ⟨ε, hε, fun s hs => ?_, hm, hg, fun s _ hs => heq s hs, hv, ?_, ?_, horder, ht⟩
  · exact (hball s hs).1
  · change (gS 0).im = 0
    rw [hvreal]
    exact Complex.ofReal_im _
  · change 0 < (gS 0).re
    rw [hvreal]; exact hp

end
end DedekindZetaZeroFree.GlobalZetaNormalizer

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.LocalComponentUniqueness
section







open scoped UniqueFactorizationMonoid

open scoped NumberField
open IsDedekindDomain

namespace DedekindZetaZeroFree.Detector.Conductor.LocalTwistSteps

open UniqueFactorizationMonoid Topology

private theorem away_coprime (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (I : Ideal (𝓞 F)) :
    v.asIdeal ⊔ Raw.idealAwayPrimePart F v I = ⊤ := by
  classical
  unfold Raw.idealAwayPrimePart
  apply v.asIdeal.sup_multiset_prod_eq_top
  intro p hp
  have hprime : Prime p := prime_of_normalized_factor p
    (Multiset.filter_subset _ _ hp)
  exact v.isMaximal.coprime_of_ne ((Ideal.isPrime_of_prime hprime).isMaximal hprime.ne_zero)
    (Multiset.mem_filter.mp hp).2.symm

private theorem coset_dense (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (b : 𝓞 F) (hb : b ∉ v.asIdeal) :
    DenseRange (fun a : 𝓞 F =>
      algebraMap (𝓞 F) (v.adicCompletionIntegers F) (1 + b * a)) := by
  let b' : v.adicCompletionIntegers F := algebraMap _ _ b
  have hb' : IsUnit b' := by
    rw [HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one]
    change Valued.v (algebraMap (𝓞 F) (v.adicCompletion F) b) = 1
    rw [IsScalarTower.algebraMap_apply (𝓞 F) F (v.adicCompletion F)]
    exact (v.valuedAdicCompletion_eq_valuation' (K := F) (b : F)).trans
      (v.valuation_eq_one_iff_notMem.mpr hb)
  let e := (ContinuousAddEquiv.mulLeft hb'.unit).toHomeomorph
  have hd := (denseRange_ringOfIntegers_adicCompletionIntegers F v)
  have h := (Homeomorph.addLeft (1 : v.adicCompletionIntegers F)).surjective.denseRange.comp
    (e.surjective.denseRange.comp hd e.continuous)
    (Homeomorph.addLeft (1 : v.adicCompletionIntegers F)).continuous
  change DenseRange (fun a : 𝓞 F =>
    1 + (hb'.unit : v.adicCompletionIntegers F) * algebraMap _ _ a) at h
  simpa only [hb'.unit_spec, b', map_add, map_one, map_mul] using h

theorem raw_local_component_unique
    (F : Type) [Field F] [NumberField F]
    (χ : PrimitiveFrequencyCharacter F) (v : HeightOneSpectrum (𝓞 F))
    (δ δ' : (v.adicCompletion F)ˣ →ₜ* ℂˣ)
    (hδ : Raw.IsFrequencyLocalComponent F χ v δ)
    (hδ' : Raw.IsFrequencyLocalComponent F χ v δ') :
    δ = δ' := by
  classical
  let I := Raw.idealAwayPrimePart F v χ.conductor
  have hcop : v.asIdeal ⊔ I = ⊤ := away_coprime F v χ.conductor
  obtain ⟨c, hc, b, hb, hcb⟩ := Submodule.mem_sup.mp
    (show (1 : 𝓞 F) ∈ v.asIdeal ⊔ I by rw [hcop]; trivial)
  have hbp : b ∉ v.asIdeal := by
    intro h
    exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr
      (hcb ▸ v.asIdeal.add_mem hc h))
  let s : Set (v.adicCompletion F)ˣ :=
    {u | ∃ (a : 𝓞 F) (ha : a ≠ 0), a - 1 ∈ I ∧
      u = Raw.integralElementLocalUnit F v a ha}
  have heq : Set.EqOn δ δ' s := by
    rintro u ⟨a, ha, haI, rfl⟩
    apply Units.ext
    exact (hδ a ha haI).trans (hδ' a ha haI).symm
  have hlocal : ∀ u : (v.adicCompletion F)ˣ,
      (u : v.adicCompletion F) ∈ v.adicCompletionIntegers F → δ u = δ' u := by
    intro u hu
    let x : v.adicCompletionIntegers F := ⟨u, hu⟩
    have hd := coset_dense F v b hbp
    have hcl : (u : v.adicCompletion F) ∈ closure
        (Set.range (fun a : 𝓞 F => algebraMap (𝓞 F) (v.adicCompletion F) (1 + b * a))) := by
      have h := mem_closure_image
        (continuous_subtype_val : Continuous (Subtype.val : v.adicCompletionIntegers F →
          v.adicCompletion F)).continuousAt (hd x)
      convert h using 1
      congr 1
      ext y
      simp only [Set.mem_image, Set.mem_range]
      constructor
      · rintro ⟨a, rfl⟩
        exact ⟨algebraMap _ _ (1 + b * a), ⟨a, rfl⟩,
          rfl⟩
      · rintro ⟨z, ⟨a, rfl⟩, rfl⟩
        exact ⟨a, rfl⟩
    have hcl' : (u : v.adicCompletion F) ∈ closure
        (Set.range (fun a : 𝓞 F => algebraMap (𝓞 F) (v.adicCompletion F) (1 + b * a)) \ {0}) := by
      apply closure_sdiff
      exact ⟨hcl, by simpa using u.ne_zero⟩
    have hs : Set.range (fun a : 𝓞 F =>
        algebraMap (𝓞 F) (v.adicCompletion F) (1 + b * a)) \ {0} ⊆
        Units.val '' s := by
      rintro y ⟨⟨a, rfl⟩, hy⟩
      have ha : (1 + b * a : 𝓞 F) ≠ 0 := by
        intro h
        exact hy (by simp [h])
      refine ⟨Raw.integralElementLocalUnit F v (1 + b * a) ha,
        ⟨1 + b * a, ha, ?_, rfl⟩, ?_⟩
      · simpa using I.mul_mem_right a hb
      · rfl
    have hucl : u ∈ closure s := by
      rw [Units.isEmbedding_val₀.closure_eq_preimage_closure_image]
      exact closure_mono hs hcl'
    exact heq.closure δ.continuous δ'.continuous hucl
  apply ContinuousMonoidHom.ext
  intro u
  rcases (v.adicCompletionIntegers F).mem_or_inv_mem (u : v.adicCompletion F) with h | h
  · exact hlocal u h
  · have hi := hlocal u⁻¹ (by simpa only [Units.val_inv_eq_inv_val] using h)
    simpa only [map_inv, inv_inj] using hi

end DedekindZetaZeroFree.Detector.Conductor.LocalTwistSteps

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.PrimitiveTwists.LocalComponents
section







open scoped NumberField
open IsDedekindDomain

namespace DedekindZetaZeroFree.Detector.Conductor

namespace LocalCertification

theorem idealAwayPrimePart_coprime (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (I : Ideal (𝓞 F)) :
    v.asIdeal ⊔ Raw.idealAwayPrimePart F v I = ⊤ := by
  classical
  apply Ideal.sup_multiset_prod_eq_top
  intro p hp
  obtain ⟨hpf, hpv⟩ := Multiset.mem_filter.mp hp
  have hpprime := UniqueFactorizationMonoid.prime_of_normalized_factor p hpf
  exact v.isMaximal.coprime_of_ne
    ((Ideal.isPrime_of_prime hpprime).isMaximal hpprime.ne_zero) hpv.symm

private theorem exists_sub_mem_pair {R : Type*} [CommRing R] (I J : Ideal R) (h : I ⊔ J = ⊤) (b : R) :
    ∃ a : R, a - b ∈ I ∧ a - 1 ∈ J := by
  obtain ⟨i, hi, j, hj, hij⟩ := (Ideal.isCoprime_iff_sup_eq.mpr h).exists
  refine ⟨b * j + i, ?_, ?_⟩
  · have heq : b * j + i - b = (1 - b) * i := by linear_combination b * hij
    rw [heq]
    exact I.mul_mem_left _ hi
  · have heq : b * j + i - 1 = (b - 1) * j := by linear_combination hij
    rw [heq]
    exact J.mul_mem_left _ hj

theorem exists_integral_away_congruent
    (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (I : Ideal (𝓞 F)) (n : ℕ)
    (b : 𝓞 F) : ∃ a : 𝓞 F,
      a - b ∈ v.asIdeal ^ n ∧ a - 1 ∈ Raw.idealAwayPrimePart F v I := by
  have h : v.asIdeal ^ n ⊔ Raw.idealAwayPrimePart F v I = ⊤ :=
    Ideal.pow_sup_eq_top (idealAwayPrimePart_coprime F v I)
  exact exists_sub_mem_pair (v.asIdeal ^ n) (Raw.idealAwayPrimePart F v I) h b

end LocalCertification

private theorem idelic_hom_ext_at_modulus
    {F : Type} [Field F] [NumberField F] (m : RayClass.Modulus F)
    (f g : IdeleClassGroup F →* ℂˣ)
    (hf : m.congruenceSubgroup ≤ f.ker) (hg : m.congruenceSubgroup ≤ g.ker)
    (hp : ∀ (v : HeightOneSpectrum (𝓞 F)) (hv : v ∉ m.finitePart.support),
      f (QuotientGroup.mk' (IdeleGroup.principalSubgroup F) (IdeleGroup.finitePrimeIdele v)) =
      g (QuotientGroup.mk' (IdeleGroup.principalSubgroup F) (IdeleGroup.finitePrimeIdele v))) : f = g := by
  let fl := QuotientGroup.lift m.congruenceSubgroup f hf
  let gl := QuotientGroup.lift m.congruenceSubgroup g hg
  have hl : fl = gl := by
    apply GlobalClassFieldTheory.GlobalClassFields.rayClassGroup_hom_ext_finitePrime m
    intro v hv
    exact hp v hv
  apply MonoidHom.ext
  intro c
  exact DFunLike.congr_fun hl (QuotientGroup.mk' m.congruenceSubgroup c)

theorem canonical_idelic_primitive_twist
    (F : Type) [Field F] [NumberField F] (hc : NumberField.IsTotallyComplex F)
    (η χ ψ : PrimitiveFrequencyCharacter F)
    (htw : IsPrimitiveFrequencyTwist F η χ ψ)
    (c : IdeleClassGroup F) :
    RayClassBridge.ideleClassCharacter F hc ψ.conductor ψ.conductor_ne_zero
        ψ.character c =
      RayClassBridge.ideleClassCharacter F hc η.conductor η.conductor_ne_zero
          η.character c /
        RayClassBridge.ideleClassCharacter F hc χ.conductor χ.conductor_ne_zero
          χ.character c := by
  classical
  let me := RayClassBridge.narrowIdealModulus F η.conductor η.conductor_ne_zero
  let mx := RayClassBridge.narrowIdealModulus F χ.conductor χ.conductor_ne_zero
  let mp := RayClassBridge.narrowIdealModulus F ψ.conductor ψ.conductor_ne_zero
  let orig := ClassFieldTheory.GlobalClassFieldComparison.rayClassModulusToOriginal F
  let M : RayClass.Modulus F :=
    { finitePart := me.finitePart + mx.finitePart + mp.finitePart
      infinitePart := Finset.univ }
  have he : orig me ≤ M := ⟨by intro v; change me.finitePart v ≤ me.finitePart v + mx.finitePart v + mp.finitePart v; omega, by simp [M]⟩
  have hx : orig mx ≤ M := ⟨by intro v; change mx.finitePart v ≤ me.finitePart v + mx.finitePart v + mp.finitePart v; omega, by simp [M]⟩
  have hp : orig mp ≤ M := ⟨by intro v; change mp.finitePart v ≤ me.finitePart v + mx.finitePart v + mp.finitePart v; omega, by simp [M]⟩
  let E := RayClassBridge.ideleClassCharacter F hc η.conductor η.conductor_ne_zero η.character
  let X := RayClassBridge.ideleClassCharacter F hc χ.conductor χ.conductor_ne_zero χ.character
  let P := RayClassBridge.ideleClassCharacter F hc ψ.conductor ψ.conductor_ne_zero ψ.character
  have hE : M.congruenceSubgroup ≤ E.ker :=
    (RayClass.Modulus.congruenceSubgroup_antitone he).trans
      (RayClassBridge.ideleClassCharacter_congruenceSubgroup_le_ker F hc η.conductor η.conductor_ne_zero η.character)
  have hX : M.congruenceSubgroup ≤ X.ker :=
    (RayClass.Modulus.congruenceSubgroup_antitone hx).trans
      (RayClassBridge.ideleClassCharacter_congruenceSubgroup_le_ker F hc χ.conductor χ.conductor_ne_zero χ.character)
  have hP : M.congruenceSubgroup ≤ P.ker :=
    (RayClass.Modulus.congruenceSubgroup_antitone hp).trans
      (RayClassBridge.ideleClassCharacter_congruenceSubgroup_le_ker F hc ψ.conductor ψ.conductor_ne_zero ψ.character)
  have hEX : M.congruenceSubgroup ≤ (E / X).ker := by
    intro z hz
    change E z / X z = 1
    rw [MonoidHom.mem_ker.mp (hE hz), MonoidHom.mem_ker.mp (hX hz), one_div, inv_one]
  have hall : P = E / X := by
    apply idelic_hom_ext_at_modulus M P (E / X) hP hEX
    intro v hv
    have hve : v ∉ me.finitePart.support := by
      intro h
      apply hv
      simp only [Finsupp.mem_support_iff] at h ⊢
      change me.finitePart v + mx.finitePart v + mp.finitePart v ≠ 0
      omega
    have hvx : v ∉ mx.finitePart.support := by
      intro h
      apply hv
      simp only [Finsupp.mem_support_iff] at h ⊢
      change me.finitePart v + mx.finitePart v + mp.finitePart v ≠ 0
      omega
    have hvp : v ∉ mp.finitePart.support := by
      intro h
      apply hv
      simp only [Finsupp.mem_support_iff] at h ⊢
      change me.finitePart v + mx.finitePart v + mp.finitePart v ≠ 0
      omega
    have coprime (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
        (hv : v ∉ (RayClassBridge.narrowIdealModulus F m hm).finitePart.support) : v.asIdeal ⊔ m = ⊤ := by
      have hn : ¬ m ≤ v.asIdeal := by
        intro h
        apply hv
        change v ∈ (↑(RayClassBridge.narrowIdealModulus F m hm).finitePart.support : Set _)
        rw [RayClassBridge.narrowIdealModulus_support F m hm]
        exact h
      exact (Ideal.isMaximal_def.mp v.isMaximal).2 _
        (lt_of_le_of_ne le_sup_left (fun he => hn (he ▸ le_sup_right)))
    have hce := coprime η.conductor η.conductor_ne_zero hve
    have hcx := coprime χ.conductor χ.conductor_ne_zero hvx
    have hcp := coprime ψ.conductor ψ.conductor_ne_zero hvp
    have hcommon : v.asIdeal ⊔ (η.conductor * χ.conductor * ψ.conductor) = ⊤ := by
      rw [Ideal.sup_mul_eq_of_coprime_left ((Ideal.sup_mul_eq_of_coprime_left hce).trans hcx), hcp]
    apply Units.ext
    simp only [MonoidHom.div_apply, Units.val_div_eq_div_val]
    change (P _ : ℂ) = (E _ : ℂ) / (X _ : ℂ)
    rw [RayClassBridge.ideleClassCharacter_finitePrimeIdele F hc ψ.conductor ψ.conductor_ne_zero ψ.character v hvp,
      RayClassBridge.ideleClassCharacter_finitePrimeIdele F hc η.conductor η.conductor_ne_zero η.character v hve,
      RayClassBridge.ideleClassCharacter_finitePrimeIdele F hc χ.conductor χ.conductor_ne_zero χ.character v hvx]
    rw [htw v.asIdeal v.ne_bot hcommon, div_eq_mul_inv,
      Complex.inv_eq_conj (RayClassBridge.rayClassCharacter_norm_of_primeTo F hc χ.conductor χ.conductor_ne_zero χ.character v.asIdeal v.ne_bot hcx)]
  exact DFunLike.congr_fun hall c

end DedekindZetaZeroFree.Detector.Conductor

end

-- Begin source: DedekindZetaZeroFree.ZeroDetection.Conductors.FrequencyTwistsAndLocalCharacters
section











section

open scoped NumberField
open IsDedekindDomain
namespace DedekindZetaZeroFree.Detector.Conductor

theorem numerator_exterior_ramified_valuation_lt_one
    (F : Type) [Field F] [NumberField F]
    (ζ12 : F) (ι : F →+* ℂ)
    (S : Set (HeightOneSpectrum (𝓞 F)))
    (U : FrequencyRepresentatives F S) (K : KummerFrequencyFamily F ζ12 ι S U)
    (u : U.carrier) (v : HeightOneSpectrum (𝓞 F)) (hv : v ∉ S)
    (hRam : (K.numerator u).conductor ≤ v.asIdeal) :
    v.valuation F (u.val : F) < 1 := by
  have hle : v.valuation F (u.val : F) ≤ 1 := (U.power_free u.val u.property).1 v hv
  refine lt_of_le_of_ne hle ?_
  intro heq
  have hcop := (K.kummer u v hv heq).1
  have htop : (⊤ : Ideal (𝓞 F)) ≤ v.asIdeal := by
    rw [← hcop]
    exact sup_le le_rfl hRam
  exact v.isPrime.ne_top (top_unique htop)

theorem numerator_radical_estimate
    (F : Type) [Field F] [NumberField F]
    (ζ12 : F) (hζ12 : IsPrimitiveRoot ζ12 12) (ι : F →+* ℂ)
    (S : Set (HeightOneSpectrum (𝓞 F))) (hS : S.Finite)
    (hSix : ∀ v : HeightOneSpectrum (𝓞 F), ¬ (Ideal.absNorm v.asIdeal).Coprime 6 → v ∈ S)
    [IsPrincipalIdealRing (S.integer F)] :
    ∃ C : ℝ, 0 < C ∧
      ∀ (U : FrequencyRepresentatives F S) (K : KummerFrequencyFamily F ζ12 ι S U)
        (u : U.carrier),
        (Ideal.absNorm (K.numerator u).conductor : ℝ) ≤
          C * (Raw.frequencyRadicalSNorm F S U u : ℝ) := by
  classical
  obtain ⟨b, hbTame, hb⟩ := LocalExponent.sextic_conductor_exponent_bounds F
  obtain ⟨C, hC, hNorm⟩ :=
    NormFactorization.norm_le_exterior_prime_product F S hS b
  refine ⟨C, hC, ?_⟩
  intro U K u
  let I := (K.numerator u).conductor
  have hI : I ≠ ⊥ := (K.numerator u).conductor_ne_zero
  have hFinite : {v : HeightOneSpectrum (𝓞 F) | I ≤ v.asIdeal}.Finite := by
    simpa only [Ideal.dvd_iff_le] using (Ideal.finite_factors hI)
  let T := hFinite.toFinset.filter (fun v => v ∉ S)
  have hT : ∀ v, v ∈ T ↔ I ≤ v.asIdeal ∧ v ∉ S := by
    intro v
    simp only [T, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
  have hExp : ∀ v : HeightOneSpectrum (𝓞 F),
      (UniqueFactorizationMonoid.normalizedFactors I).count v.asIdeal ≤ b v :=
    hb (K.numerator u)
      (global_kummer_sixth_power F ζ12 hζ12 ι S hS u.val (K.numerator u) (K.kummer u))
  have hNormI : (Ideal.absNorm I : ℝ) ≤
      C * (∏ v ∈ T, (Ideal.absNorm v.asIdeal : ℝ)) := by
    apply hNorm I hI T
    · intro v _
      exact hExp v
    · intro v hv
      have hCop : (Ideal.absNorm v.asIdeal).Coprime 6 := by
        by_contra hn
        exact hv (hSix v hn)
      simpa only [hbTame v hCop] using hExp v
    · intro v hv hRam
      exact (hT v).mpr ⟨hRam, hv⟩
  have ha : Raw.frequencySInteger F S U u ≠ 0 := by
    intro hz
    have hzF := congrArg (fun a : S.integer F => (a : F)) hz
    exact u.val.ne_zero hzF
  have hRad : (∏ v ∈ T, (Ideal.absNorm v.asIdeal : ℝ)) ≤
      (Raw.frequencyRadicalSNorm F S U u : ℝ) := by
    apply RadicalQuotient.exterior_prime_product_le_radical_index F S hS
      (Raw.frequencySInteger F S U u) ha T
    intro v hv
    obtain ⟨hRam, hvS⟩ := (hT v).mp hv
    exact ⟨hvS,
      numerator_exterior_ramified_valuation_lt_one F ζ12 ι S U K u v hvS hRam⟩
  exact hNormI.trans (mul_le_mul_of_nonneg_left hRad (le_of_lt hC))

end DedekindZetaZeroFree.Detector.Conductor

end

section

open scoped NumberField
open IsDedekindDomain

namespace DedekindZetaZeroFree.Detector.Conductor.LocalTwistSteps

theorem primitive_twist_idelic_restriction
    (F : Type) [Field F] [NumberField F] (hc : NumberField.IsTotallyComplex F)
    (η χ ψ : PrimitiveFrequencyCharacter F)
    (htw : IsPrimitiveFrequencyTwist F η χ ψ)
    (v : HeightOneSpectrum (𝓞 F)) (u : (v.adicCompletion F)ˣ) :
    RayClassBridge.ideleClassCharacter F hc
        ψ.conductor ψ.conductor_ne_zero ψ.character
        (IdeleGroup.finitePlaceIdeleClass v u) =
      RayClassBridge.ideleClassCharacter F hc
        η.conductor η.conductor_ne_zero η.character
        (IdeleGroup.finitePlaceIdeleClass v u) /
      RayClassBridge.ideleClassCharacter F hc
        χ.conductor χ.conductor_ne_zero χ.character
        (IdeleGroup.finitePlaceIdeleClass v u) := by
  exact Conductor.canonical_idelic_primitive_twist F hc η χ ψ htw
    (IdeleGroup.finitePlaceIdeleClass v u)

end DedekindZetaZeroFree.Detector.Conductor.LocalTwistSteps

end

section

open scoped NumberField
open IsDedekindDomain
namespace DedekindZetaZeroFree.Detector.Conductor

noncomputable def canonicalFrequencyLocalHom
    (F : Type) [Field F] [NumberField F] (hc : NumberField.IsTotallyComplex F)
    (χ : PrimitiveFrequencyCharacter F) (v : HeightOneSpectrum (𝓞 F)) :
    (v.adicCompletion F)ˣ →* ℂˣ :=
  (RayClassBridge.ideleClassCharacter F hc χ.conductor χ.conductor_ne_zero χ.character).comp
    (IdeleGroup.finitePlaceIdeleClass v)

theorem canonicalFrequencyLocalHom_continuous
    (F : Type) [Field F] [NumberField F] (hc : NumberField.IsTotallyComplex F)
    (χ : PrimitiveFrequencyCharacter F) (v : HeightOneSpectrum (𝓞 F)) :
    Continuous (canonicalFrequencyLocalHom F hc χ v) := by
  apply continuous_of_continuousAt_one
  apply Filter.EventuallyEq.continuousAt (y := (1 : ℂˣ))
  let n := (RayClassBridge.narrowIdealModulus F χ.conductor χ.conductor_ne_zero).finitePart v
  have hnhds := (ClassFieldTheory.isOpen_rayLocalHigherUnitGroup v n).mem_nhds
    (ClassFieldTheory.rayLocalHigherUnitGroup v n).one_mem
  filter_upwards [hnhds] with u hu
  exact RayClassBridge.ideleClassCharacter_finitePlaceIdeleClass_higherUnit F hc
    χ.conductor χ.conductor_ne_zero χ.character v u hu

noncomputable def canonicalFrequencyLocalCharacter
    (F : Type) [Field F] [NumberField F] (hc : NumberField.IsTotallyComplex F)
    (χ : PrimitiveFrequencyCharacter F) (v : HeightOneSpectrum (𝓞 F)) :
    (v.adicCompletion F)ˣ →ₜ* ℂˣ where
  __ := canonicalFrequencyLocalHom F hc χ v
  continuous_toFun := canonicalFrequencyLocalHom_continuous F hc χ v

theorem canonicalFrequencyLocalCharacter_pow_card
    (F : Type) [Field F] [NumberField F] (hc : NumberField.IsTotallyComplex F)
    (χ : PrimitiveFrequencyCharacter F) (v : HeightOneSpectrum (𝓞 F))
    (u : (v.adicCompletion F)ˣ) :
    canonicalFrequencyLocalCharacter F hc χ v u ^
      Nat.card (ClassFieldTheory.RayClassGroup
        (RayClassBridge.narrowIdealModulus F χ.conductor χ.conductor_ne_zero)) = 1 := by
  exact RayClassBridge.ideleClassCharacter_pow_card F hc χ.conductor
    χ.conductor_ne_zero χ.character (IdeleGroup.finitePlaceIdeleClass v u)

theorem primitive_twist_local_range_finite_of_local_compatibility
    (F : Type) [Field F] [NumberField F]
    (η : PrimitiveFrequencyCharacter F) (v : HeightOneSpectrum (𝓞 F))
    (ε : (v.adicCompletion F)ˣ →ₜ* ℂˣ)
    (hcompat : ∀ (χ ψ : PrimitiveFrequencyCharacter F),
      IsPrimitiveFrequencyTwist F η χ ψ →
      ∀ δ : (v.adicCompletion F)ˣ →ₜ* ℂˣ,
        Raw.IsFrequencyLocalComponent F χ v δ →
        Raw.IsFrequencyLocalComponent F ψ v (ε / δ))
    (A : Set ((v.adicCompletion F)ˣ →ₜ* ℂˣ)) (hA : A.Finite) :
    ∃ B : Set ((v.adicCompletion F)ˣ →ₜ* ℂˣ), B.Finite ∧
      ∀ (χ ψ : PrimitiveFrequencyCharacter F),
        IsPrimitiveFrequencyTwist F η χ ψ →
        (∃ δ ∈ A, Raw.IsFrequencyLocalComponent F χ v δ) →
        ∃ δ ∈ B, Raw.IsFrequencyLocalComponent F ψ v δ := by
  refine ⟨(fun δ => ε / δ) '' A, hA.image _, ?_⟩
  intro χ ψ htw hχ
  obtain ⟨δ, hδA, hδχ⟩ := hχ
  exact ⟨ε / δ, ⟨δ, hδA, rfl⟩, hcompat χ ψ htw δ hδχ⟩

theorem primitive_twist_local_range_finite
    (F : Type) [Field F] [NumberField F]
    (ζ12 : F) (hζ12 : IsPrimitiveRoot ζ12 12)
    (η : PrimitiveFrequencyCharacter F) (v : HeightOneSpectrum (𝓞 F))
    (A : Set ((v.adicCompletion F)ˣ →ₜ* ℂˣ)) (hA : A.Finite) :
    ∃ B : Set ((v.adicCompletion F)ˣ →ₜ* ℂˣ), B.Finite ∧
      ∀ (χ ψ : PrimitiveFrequencyCharacter F),
        IsPrimitiveFrequencyTwist F η χ ψ →
        (∃ δ ∈ A, Raw.IsFrequencyLocalComponent F χ v δ) →
        ∃ δ ∈ B, Raw.IsFrequencyLocalComponent F ψ v δ := by
  let hc : NumberField.IsTotallyComplex F := primitive12_totallyComplex F ζ12 hζ12
  let ε := canonicalFrequencyLocalCharacter F hc η v
  apply primitive_twist_local_range_finite_of_local_compatibility F η v ε ?_ A hA
  intro χ ψ htw δ hδ
  have hχ : Raw.IsFrequencyLocalComponent F χ v
      (canonicalFrequencyLocalCharacter F hc χ v) :=
    LocalTwistSteps.idelic_restriction_is_raw_local_component F hc χ v _
      (by intro u; rfl)
  have hψ : Raw.IsFrequencyLocalComponent F ψ v
      (canonicalFrequencyLocalCharacter F hc ψ v) :=
    LocalTwistSteps.idelic_restriction_is_raw_local_component F hc ψ v _
      (by intro u; rfl)
  have hδ : δ = canonicalFrequencyLocalCharacter F hc χ v :=
    LocalTwistSteps.raw_local_component_unique F χ v δ _ hδ hχ
  have htw' : canonicalFrequencyLocalCharacter F hc ψ v =
      ε / canonicalFrequencyLocalCharacter F hc χ v := by
    ext u
    exact congrArg (fun z : ℂˣ => (z : ℂ))
      (LocalTwistSteps.primitive_twist_idelic_restriction F hc η χ ψ htw v u)
  rw [hδ, ← htw']
  exact hψ

end DedekindZetaZeroFree.Detector.Conductor

end

section

open scoped NumberField
open IsDedekindDomain
namespace DedekindZetaZeroFree.Detector.Conductor

theorem finite_order_characters_of_finite_power_quotient
    (G : Type*) [CommGroup G] [TopologicalSpace G]
    (n : ℕ) [NeZero n] [Finite (G ⧸ (powMonoidHom (α := G) n).range)] :
    {δ : G →ₜ* ℂˣ | ∀ x, δ x ^ n = 1}.Finite := by
  classical
  let Q := G ⧸ (powMonoidHom (α := G) n).range
  let lift (δ : {δ : G →ₜ* ℂˣ | ∀ x, δ x ^ n = 1}) : Q →* ℂˣ :=
    QuotientGroup.lift _ δ.val.toMonoidHom (by
      rintro x ⟨y, rfl⟩
      change δ.val (y ^ n) = 1
      rw [map_pow, δ.property])
  let encode (δ : {δ : G →ₜ* ℂˣ | ∀ x, δ x ^ n = 1}) : Q → rootsOfUnity n ℂ :=
    fun q => ⟨lift δ q, by
      induction q using QuotientGroup.induction_on with
      | H x =>
        change δ.val x ∈ rootsOfUnity n ℂ
        exact (mem_rootsOfUnity _ _).mpr (δ.property x)⟩
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective encode
  intro δ ε h
  apply Subtype.ext
  apply ContinuousMonoidHom.ext
  intro x
  have hx := congrFun h (QuotientGroup.mk x : Q)
  exact congrArg Subtype.val hx

theorem finite_sextic_continuous_local_characters
    (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) :
    {δ : (v.adicCompletion F)ˣ →ₜ* ℂˣ | ∀ x, δ x ^ (6 : ℕ) = 1}.Finite := by
  letI : ValuativeRel (v.adicCompletion F) :=
    ClassFieldTheory.finitePlaceCompletionValuativeRel F v
  letI : IsNonarchimedeanLocalField (v.adicCompletion F) :=
    ClassFieldTheory.finitePlaceCompletionIsNonarchimedeanLocalField F v
  letI : CharZero (v.adicCompletion F) :=
    charZero_of_injective_ringHom (NumberField.FinitePlace.embedding (K := F) v).injective
  letI : Finite ((v.adicCompletion F)ˣ ⧸
      (powMonoidHom (α := (v.adicCompletion F)ˣ) 6).range) := by
    change Finite (ClassFieldTheory.PowerClassGroup (v.adicCompletion F) ⟨6, by decide⟩)
    exact ClassFieldTheory.powerClassGroup_finite _ _ (by norm_num)
  exact finite_order_characters_of_finite_power_quotient _ 6

theorem sextic_local_components_finite_of_exists
    (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F))
    (hExists : ∀ χ : PrimitiveFrequencyCharacter F,
      (∀ n : Ideal (𝓞 F), n ≠ ⊥ → n ⊔ χ.conductor = ⊤ →
        χ.character n ^ (6 : ℕ) = 1) →
      ∃ δ : (v.adicCompletion F)ˣ →ₜ* ℂˣ,
        (∀ x, δ x ^ (6 : ℕ) = 1) ∧ Raw.IsFrequencyLocalComponent F χ v δ) :
    ∃ A : Set ((v.adicCompletion F)ˣ →ₜ* ℂˣ), A.Finite ∧
      ∀ χ : PrimitiveFrequencyCharacter F,
        (∀ n : Ideal (𝓞 F), n ≠ ⊥ → n ⊔ χ.conductor = ⊤ →
          χ.character n ^ (6 : ℕ) = 1) →
        ∃ δ ∈ A, Raw.IsFrequencyLocalComponent F χ v δ := by
  refine ⟨{δ | ∀ x, δ x ^ (6 : ℕ) = 1},
    finite_sextic_continuous_local_characters F v, ?_⟩
  intro χ hχ
  obtain ⟨δ, hδ, hlocal⟩ := hExists χ hχ
  exact ⟨δ, hδ, hlocal⟩

 def rayPower
    (F : Type) [Field F] [NumberField F]
    (m : Ideal (𝓞 F)) (η : RayClassCharacter F m) (n : ℕ) (hn : 0 < n) :
    RayClassCharacter F m where
  toFun I := η I ^ n
  map_mul' I J := by rw [η.map_mul', mul_pow]
  map_top' := by rw [η.map_top', one_pow]
  eq_zero_iff' I := by rw [pow_eq_zero_iff (Nat.ne_of_gt hn), η.eq_zero_iff']
  map_span' a ha hm hpos := by rw [η.map_span' a ha hm hpos, one_pow]

theorem fractional_character_power
    (F : Type) [Field F] [NumberField F]
    (m : Ideal (𝓞 F)) (hm : m ≠ ⊥) (η : RayClassCharacter F m)
    (n : ℕ) (hn : 0 < n)
    (hη : ∀ I : Ideal (𝓞 F), I ≠ ⊥ → I ⊔ m = ⊤ → η I ^ n = 1) :
    ∀ c, RayClassBridge.fractionalCharacter F m hm η c ^ n = 1 := by
  classical
  let ηn := rayPower F m η n hn
  have hpow : (RayClassBridge.fractionalCharacter F m hm η) ^ n =
      RayClassBridge.fractionalCharacter F m hm ηn := by
    apply RayClassBridge.fractionalCharacter_unique
    intro I hI hcop
    change ((RayClassBridge.fractionalCharacter F m hm η
      (RayClassBridge.integralPrimeTo F m hm I hI hcop)) ^ n : ℂˣ).val = η I ^ n
    rw [Units.val_pow_eq_pow_val, RayClassBridge.fractionalCharacter_integral]
  have hone : (1 : ClassFieldTheory.rayClassPrimeToIdeals
        (RayClassBridge.narrowIdealModulus F m hm) →* ℂˣ) =
      RayClassBridge.fractionalCharacter F m hm ηn := by
    apply RayClassBridge.fractionalCharacter_unique
    intro I hI hcop
    change (1 : ℂ) = η I ^ n
    exact (hη I hI hcop).symm
  intro c
  have hc := DFunLike.congr_fun (hpow.trans hone.symm) c
  exact hc

theorem idelic_character_power
    (F : Type) [Field F] [NumberField F] (hcomplex : NumberField.IsTotallyComplex F)
    (m : Ideal (𝓞 F)) (hm : m ≠ ⊥) (η : RayClassCharacter F m)
    (n : ℕ) (hn : 0 < n)
    (hη : ∀ I : Ideal (𝓞 F), I ≠ ⊥ → I ⊔ m = ⊤ → η I ^ n = 1) :
    ∀ c, RayClassBridge.ideleClassCharacter F hcomplex m hm η c ^ n = 1 := by
  have hray : ∀ q, RayClassBridge.rayCharacter F hcomplex m hm η q ^ n = 1 := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H x =>
      exact fractional_character_power F m hm η n hn hη x
  intro c
  exact hray _

theorem canonicalFrequencyLocalCharacter_power
    (F : Type) [Field F] [NumberField F] (hc : NumberField.IsTotallyComplex F)
    (χ : PrimitiveFrequencyCharacter F) (v : HeightOneSpectrum (𝓞 F))
    (n : ℕ) (hn : 0 < n)
    (hχ : ∀ I : Ideal (𝓞 F), I ≠ ⊥ → I ⊔ χ.conductor = ⊤ →
      χ.character I ^ n = 1) :
    ∀ x, canonicalFrequencyLocalCharacter F hc χ v x ^ n = 1 := by
  intro x
  exact idelic_character_power F hc χ.conductor χ.conductor_ne_zero
    χ.character n hn hχ (IdeleGroup.finitePlaceIdeleClass v x)

theorem sextic_local_components_finite
    (F : Type) [Field F] [NumberField F]
    (ζ12 : F) (hζ12 : IsPrimitiveRoot ζ12 12)
    (v : HeightOneSpectrum (𝓞 F)) :
    ∃ A : Set ((v.adicCompletion F)ˣ →ₜ* ℂˣ), A.Finite ∧
      ∀ χ : PrimitiveFrequencyCharacter F,
        (∀ n : Ideal (𝓞 F), n ≠ ⊥ → n ⊔ χ.conductor = ⊤ →
          χ.character n ^ (6 : ℕ) = 1) →
        ∃ δ ∈ A, Raw.IsFrequencyLocalComponent F χ v δ := by
  let hc := primitive12_totallyComplex F ζ12 hζ12
  apply sextic_local_components_finite_of_exists F v
  intro χ hχ
  refine ⟨canonicalFrequencyLocalCharacter F hc χ v,
    canonicalFrequencyLocalCharacter_power F hc χ v 6 (by norm_num) hχ, ?_⟩
  exact LocalTwistSteps.idelic_restriction_is_raw_local_component F hc χ v
    (canonicalFrequencyLocalCharacter F hc χ v) (fun _ => rfl)

end DedekindZetaZeroFree.Detector.Conductor

end

section

open scoped NumberField
open IsDedekindDomain UniqueFactorizationMonoid

namespace DedekindZetaZeroFree.Detector

noncomputable section

def frequencySInteger (F : Type) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (U : FrequencyRepresentatives F S)
    (u : U.carrier) : S.integer F :=
  ⟨(u.val : F), (U.power_free u.val u.property).1⟩

def frequencySNorm (F : Type) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (U : FrequencyRepresentatives F S)
    (u : U.carrier) : ℕ :=
  Nat.card ((S.integer F) ⧸ Ideal.span {frequencySInteger F S U u})

def frequencyRadicalSNorm (F : Type) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (U : FrequencyRepresentatives F S)
    (u : U.carrier) : ℕ :=
  Nat.card ((S.integer F) ⧸ (Ideal.span {frequencySInteger F S U u}).radical)

def idealAwayPrimePart (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (I : Ideal (𝓞 F)) : Ideal (𝓞 F) :=
  ((normalizedFactors I).filter (fun p => p ≠ v.asIdeal)).prod

def integralElementLocalUnit (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (a : 𝓞 F) (ha : a ≠ 0) : (v.adicCompletion F)ˣ :=
  Units.mk0 (NumberField.FinitePlace.embedding v (a : F))
    ((NumberField.FinitePlace.embedding v).injective.ne
      (NumberField.RingOfIntegers.coe_ne_zero_iff.mpr ha))

def IsFrequencyLocalComponent (F : Type) [Field F] [NumberField F]
    (χ : PrimitiveFrequencyCharacter F) (v : HeightOneSpectrum (𝓞 F))
    (δ : (v.adicCompletion F)ˣ →ₜ* ℂˣ) : Prop :=
  ∀ (a : 𝓞 F) (ha : a ≠ 0), a - 1 ∈ idealAwayPrimePart F v χ.conductor →
    (δ (integralElementLocalUnit F v a ha) : ℂ) =
      (χ.character (idealAwayPrimePart F v (Ideal.span {a})))⁻¹

def conductorSupportedOn (F : Type) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (η : PrimitiveFrequencyCharacter F) : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 F), η.conductor ≤ v.asIdeal → v ∈ S

theorem frequency_S_norms_finite
    (F : Type) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (hS : S.Finite)
    (U : FrequencyRepresentatives F S) (u : U.carrier) :
    Finite ((S.integer F) ⧸ Ideal.span {frequencySInteger F S U u}) ∧
      Finite ((S.integer F) ⧸ (Ideal.span {frequencySInteger F S U u}).radical) ∧
      0 < frequencyRadicalSNorm F S U u ∧
      frequencyRadicalSNorm F S U u ≤ frequencySNorm F S U u := by
  classical
  obtain ⟨Sf, rfl⟩ := hS.exists_finset_coe
  have hu : frequencySInteger F (Sf : Set (HeightOneSpectrum (𝓞 F))) U u ≠ 0 := by
    intro h
    have h' := congrArg (fun a : (Sf : Set (HeightOneSpectrum (𝓞 F))).integer F => (a : F)) h
    exact u.val.ne_zero h'
  have hfinite :=
    (sProductModulus_eq_principalIdeal_index F Sf
      (frequencySInteger F (Sf : Set (HeightOneSpectrum (𝓞 F))) U u) hu).1
  letI := hfinite
  have hsurj := Ideal.Quotient.factor_surjective
    (Ideal.le_radical (I := Ideal.span {frequencySInteger F (Sf : Set (HeightOneSpectrum (𝓞 F))) U u}))
  have hrad : Finite (((Sf : Set (HeightOneSpectrum (𝓞 F))).integer F) ⧸
      (Ideal.span {frequencySInteger F (Sf : Set (HeightOneSpectrum (𝓞 F))) U u}).radical) :=
    Finite.of_surjective _ hsurj
  letI := hrad
  exact ⟨hfinite, hrad, Nat.card_pos,
    Nat.card_le_card_of_surjective _ hsurj⟩

theorem frequency_numerator_conductor_bound
    (F : Type) [Field F] [NumberField F]
    (ζ12 : F) (hζ12 : IsPrimitiveRoot ζ12 12) (ι : F →+* ℂ)
    (S : Set (HeightOneSpectrum (𝓞 F))) (hS : S.Finite)
    (hSix : ∀ v : HeightOneSpectrum (𝓞 F), ¬ (Ideal.absNorm v.asIdeal).Coprime 6 → v ∈ S)
    [IsPrincipalIdealRing (S.integer F)] :
    ∃ C : ℝ, 0 < C ∧
      ∀ (U : FrequencyRepresentatives F S) (K : KummerFrequencyFamily F ζ12 ι S U)
        (u : U.carrier),
        (Ideal.absNorm (K.numerator u).conductor : ℝ) ≤
          C * (frequencyRadicalSNorm F S U u : ℝ) ∧
        C * (frequencyRadicalSNorm F S U u : ℝ) ≤
          C * (frequencySNorm F S U u : ℝ) := by

  suffices hconductor : ∃ C : ℝ, 0 < C ∧
      ∀ (U : FrequencyRepresentatives F S) (K : KummerFrequencyFamily F ζ12 ι S U)
        (u : U.carrier),
        (Ideal.absNorm (K.numerator u).conductor : ℝ) ≤
          C * (frequencyRadicalSNorm F S U u : ℝ) by
    obtain ⟨C, hC, hbound⟩ := hconductor
    refine ⟨C, hC, ?_⟩
    intro U K u
    refine ⟨hbound U K u, ?_⟩
    exact mul_le_mul_of_nonneg_left
      (by exact_mod_cast (frequency_S_norms_finite F S hS U u).2.2.2) hC.le
  exact Conductor.numerator_radical_estimate F ζ12 hζ12 ι S hS hSix

private theorem no_real_of_mu12 (F : Type) [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12) : IsEmpty (F →+* ℝ) := by
  constructor
  intro φ
  have h : IsPrimitiveRoot (φ ζ) 12 := hζ.map_of_injective φ.injective
  have he : (φ ζ) ^ 12 = 1 := h.pow_eq_one
  have hs : (φ ζ) ^ 2 = 1 := by
    have he' : ((φ ζ)^2)^6 = 1^6 := by simpa [← pow_mul] using he
    exact (pow_left_inj₀ (sq_nonneg _) (by norm_num) (by norm_num : (6:ℕ) ≠ 0)).mp he'
  have hd := h.dvd_of_pow_eq_one 2 hs
  norm_num at hd

private theorem coprime_of_sub_one_mem {R : Type*} [CommRing R]
    (m : Ideal R) (a : R) (h : a - 1 ∈ m) : Ideal.span {a} ⊔ m = ⊤ := by
  apply (Ideal.eq_top_iff_one _).mpr
  have ha : a ∈ Ideal.span {a} ⊔ m := Ideal.mem_sup_left (Ideal.mem_span_singleton_self a)
  have hb : a - 1 ∈ Ideal.span {a} ⊔ m := Ideal.mem_sup_right h
  simpa using (Ideal.span {a} ⊔ m).sub_mem ha hb

private theorem nonzero_of_sub_one_mem {R : Type*} [CommRing R]
    (m : Ideal R) (hm : m ≠ ⊤) (a : R) (h : a - 1 ∈ m) : a ≠ 0 := by
  intro ha
  subst a
  apply hm
  apply (Ideal.eq_top_iff_one _).mpr
  simpa using m.neg_mem h

private theorem ray_congruent
    (F : Type) [Field F] [NumberField F] [IsEmpty (F →+* ℝ)]
    (m : Ideal (𝓞 F)) (hm : m ≠ ⊤) (χ : RayClassCharacter F m)
    (a b : 𝓞 F) (ha : a ≠ 0) (hb : b ≠ 0)
    (hcop : Ideal.span {a} ⊔ m = ⊤) (hab : a - b ∈ m) :
    χ (Ideal.span {a}) = χ (Ideal.span {b}) := by
  have hone : (1 : 𝓞 F) ∈ Ideal.span {a} ⊔ m := by rw [hcop]; trivial
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp hone
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hx
  have hac : a * c - 1 ∈ m := by
    have heq : a * c - 1 = -y := by linear_combination hxy
    rw [heq]
    exact m.neg_mem hy
  have hbc : b * c - 1 ∈ m := by
    have hh := m.mul_mem_right c hab
    have heq : b * c - 1 = (a * c - 1) - (a - b) * c := by ring
    rw [heq]
    exact m.sub_mem hac hh
  have hac0 := nonzero_of_sub_one_mem m hm (a*c) hac
  have hbc0 := nonzero_of_sub_one_mem m hm (b*c) hbc
  have hc0 : c ≠ 0 := (mul_ne_zero_iff.mp hac0).2
  have hca : χ (Ideal.span {a}) * χ (Ideal.span {c}) = 1 := by
    rw [← χ.map_mul', Ideal.span_singleton_mul_span_singleton]
    exact χ.map_span' (a*c) hac0 hac (fun φ => isEmptyElim φ)
  have hcb : χ (Ideal.span {b}) * χ (Ideal.span {c}) = 1 := by
    rw [← χ.map_mul', Ideal.span_singleton_mul_span_singleton]
    exact χ.map_span' (b*c) hbc0 hbc (fun φ => isEmptyElim φ)
  exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one hca) (hca.trans hcb.symm)

private theorem primitive_twist_conductor_le
    (F : Type) [Field F] [NumberField F] [IsEmpty (F →+* ℝ)]
    (η χ ψ : PrimitiveFrequencyCharacter F)
    (hTwist : IsPrimitiveFrequencyTwist F η χ ψ) :
    η.conductor * χ.conductor ≤ ψ.conductor := by
  by_cases hf : ψ.conductor = ⊤
  · simp [hf]
  by_contra hle
  have hlt : ψ.conductor < ψ.conductor ⊔ (η.conductor * χ.conductor) :=
    lt_of_le_of_ne le_sup_left (fun heq => hle (le_sup_right.trans_eq heq.symm))
  obtain ⟨a, ha, ham, hpos, hcop, hne⟩ := ψ.primitive _ hlt
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp ham
  let b : 𝓞 F := 1 + y
  have hab : a - b ∈ ψ.conductor := by
    have heq : a - b = x := by dsimp [b]; linear_combination -hxy
    rw [heq]; exact hx
  have hbm : b - 1 ∈ η.conductor * χ.conductor := by simpa [b] using hy
  have hbcop : Ideal.span {b} ⊔ ψ.conductor = ⊤ := by
    apply (Ideal.eq_top_iff_one _).mpr
    have hba : a ∈ Ideal.span {b} ⊔ ψ.conductor := by
      have hb := Ideal.mem_sup_left (T := ψ.conductor) (Ideal.mem_span_singleton_self b)
      have hd := Ideal.mem_sup_right (S := Ideal.span {b}) hab
      simpa using (Ideal.span {b} ⊔ ψ.conductor).add_mem hb hd
    have hle' : Ideal.span {a} ⊔ ψ.conductor ≤ Ideal.span {b} ⊔ ψ.conductor :=
      sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hba) le_sup_right
    rw [hcop] at hle'
    exact hle' (by trivial)
  have hb0 : b ≠ 0 := by
    intro hb0
    simp [hb0] at hbcop
    exact hf hbcop
  have hcopm := coprime_of_sub_one_mem (η.conductor * χ.conductor) b hbm
  have hcopall : Ideal.span {b} ⊔ (η.conductor * χ.conductor * ψ.conductor) = ⊤ := by
    apply IsCoprime.sup_eq
    exact (Ideal.isCoprime_iff_sup_eq.mpr hcopm).mul_right
      (Ideal.isCoprime_iff_sup_eq.mpr hbcop)
  have hη : η.character (Ideal.span {b}) = 1 :=
    η.character.map_span' b hb0 (Ideal.mul_le_left hbm) (fun φ => isEmptyElim φ)
  have hχ : χ.character (Ideal.span {b}) = 1 :=
    χ.character.map_span' b hb0 (Ideal.mul_le_right hbm) (fun φ => isEmptyElim φ)
  have hψ := hTwist (Ideal.span {b}) (by simpa using hb0) hcopall
  have heq := ray_congruent F ψ.conductor hf ψ.character a b ha hb0 hcop hab
  apply hne
  rw [heq, hψ, hη, hχ, map_one, mul_one]

theorem frequency_denominator_conductor_bound
    (F : Type) [Field F] [NumberField F]
    (ζ12 : F) (hζ12 : IsPrimitiveRoot ζ12 12) (ι : F →+* ℂ)
    (S : Set (HeightOneSpectrum (𝓞 F))) (hS : S.Finite)
    (hSix : ∀ v : HeightOneSpectrum (𝓞 F), ¬ (Ideal.absNorm v.asIdeal).Coprime 6 → v ∈ S)
    [IsPrincipalIdealRing (S.integer F)]
    (η : PrimitiveFrequencyCharacter F) (hηS : conductorSupportedOn F S η) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (U : FrequencyRepresentatives F S) (K : KummerFrequencyFamily F ζ12 ι S U)
        (T : TwistedFrequencyFamily F ζ12 ι S U K η) (u : U.carrier),
        (Ideal.absNorm (T.denominator u).conductor : ℝ) ≤
          C * (frequencySNorm F S U u : ℝ) := by
  letI := no_real_of_mu12 F ζ12 hζ12
  obtain ⟨C, hC, hbound⟩ :=
    frequency_numerator_conductor_bound F ζ12 hζ12 ι S hS hSix
  have hη : 0 < (Ideal.absNorm η.conductor : ℝ) := by
    exact_mod_cast (Nat.pos_of_ne_zero ((Ideal.absNorm_eq_zero_iff).not.mpr η.conductor_ne_zero))
  refine ⟨(Ideal.absNorm η.conductor : ℝ) * C, mul_pos hη hC, ?_⟩
  intro U K T u
  have hle := primitive_twist_conductor_le F η (K.numerator u) (T.denominator u) (T.induces u)
  have hn : Ideal.absNorm (T.denominator u).conductor ≤
      Ideal.absNorm (η.conductor * (K.numerator u).conductor) := by
    apply Nat.le_of_dvd
    · apply Nat.pos_of_ne_zero
      apply (Ideal.absNorm_eq_zero_iff).not.mpr
      exact mul_ne_zero η.conductor_ne_zero (K.numerator u).conductor_ne_zero
    · exact Ideal.absNorm_dvd_absNorm_of_le hle
  calc
    (Ideal.absNorm (T.denominator u).conductor : ℝ) ≤
        (Ideal.absNorm η.conductor : ℝ) * (Ideal.absNorm (K.numerator u).conductor : ℝ) := by
      exact_mod_cast (by simpa using hn)
    _ ≤ (Ideal.absNorm η.conductor : ℝ) *
        (C * (frequencySNorm F S U u : ℝ)) :=
      mul_le_mul_of_nonneg_left ((hbound U K u).1.trans (hbound U K u).2) hη.le
    _ = _ := by ring

theorem frequency_rows_finite_ramified_local_types
    (F : Type) [Field F] [NumberField F]
    (ζ12 : F) (hζ12 : IsPrimitiveRoot ζ12 12) (ι : F →+* ℂ)
    (S : Set (HeightOneSpectrum (𝓞 F))) (hS : S.Finite)
    (hSix : ∀ v : HeightOneSpectrum (𝓞 F), ¬ (Ideal.absNorm v.asIdeal).Coprime 6 → v ∈ S)
    [IsPrincipalIdealRing (S.integer F)]
    (η : PrimitiveFrequencyCharacter F) (hηS : conductorSupportedOn F S η) :
    ∃ (A B : (v : S) → Set ((v.val.adicCompletion F)ˣ →ₜ* ℂˣ)),
      (∀ v : S, (A v).Finite ∧ (B v).Finite) ∧
      ∀ (U : FrequencyRepresentatives F S) (K : KummerFrequencyFamily F ζ12 ι S U)
        (T : TwistedFrequencyFamily F ζ12 ι S U K η) (u : U.carrier) (v : S),
        (∃ δ ∈ A v, IsFrequencyLocalComponent F (K.numerator u) v.val δ) ∧
        (∃ δ ∈ B v, IsFrequencyLocalComponent F (T.denominator u) v.val δ) := by
  classical
  have hA := fun v : S => Conductor.sextic_local_components_finite F ζ12 hζ12 v.val
  choose A hAfin hAlocal using hA
  have hB := fun v : S => Conductor.primitive_twist_local_range_finite
    F ζ12 hζ12 η v.val (A v) (hAfin v)
  choose B hBfin hBlocal using hB
  refine ⟨A, B, fun v => ⟨hAfin v, hBfin v⟩, ?_⟩
  intro U K T u v
  have hnum := Conductor.global_kummer_sixth_power
    F ζ12 hζ12 ι S hS u.val (K.numerator u) (K.kummer u)
  have hlocal := hAlocal v (K.numerator u) hnum
  exact ⟨hlocal, hBlocal v (K.numerator u) (T.denominator u) (T.induces u) hlocal⟩

end

end DedekindZetaZeroFree.Detector

end

end
