-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0242
public import DZ436.P0219
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.RingTheory.Localization.Finiteness
public import Mathlib.Topology.Algebra.IsUniformGroup.DiscreteSubgroup
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import DZ436.P0284
public import DZ436.P0311

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Arithmetic.PGL.Cusps.StabilizerUnitRatios
section









section

noncomputable section
open scoped Classical Matrix MatrixGroups LinearAlgebra.Projectivization

namespace DedekindZetaZeroFree.KPCuspParabolicLattices.RatioUnits

 def preservingMatrices {F : Type*} [Field F] [NumberField F]
    (M : Submodule (IntegralOrder F) (Plane F)) :
    Subgroup (Matrix.GeneralLinearGroup (Fin 2) F) where
  carrier := {A | ∀ v, v ∈ M ↔ (A : Matrix (Fin 2) (Fin 2) F) *ᵥ v ∈ M}
  one_mem' := by simp
  mul_mem' := by
    intro A B hA hB v
    rw [Units.val_mul, ← Matrix.mulVec_mulVec]
    exact (hB v).trans (hA _)
  inv_mem' := by
    intro A hA v
    have h := hA ((↑A⁻¹ : Matrix (Fin 2) (Fin 2) F) *ᵥ v)
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.one_mulVec] at h
    exact h.symm

private theorem genuine_representative {F : Type*} [Field F] [NumberField F]
    (M : Submodule (IntegralOrder F) (Plane F)) (g : ProjectiveGroup F)
    (hg : g ∈ LatticeAutomorphisms F M) :
    ∃ C : Matrix.GeneralLinearGroup (Fin 2) F,
      Matrix.ProjGenLinGroup.mk C = g ∧
      ∀ v, v ∈ M ↔ (C : Matrix (Fin 2) (Fin 2) F) *ᵥ v ∈ M := by
  have he : {g : ProjectiveGroup F | ∃ A : Matrix.GeneralLinearGroup (Fin 2) F,
      Matrix.ProjGenLinGroup.mk A = g ∧ ∀ v, v ∈ M ↔
        (A : Matrix (Fin 2) (Fin 2) F) *ᵥ v ∈ M} =
      ((preservingMatrices M).map Matrix.ProjGenLinGroup.mk : Set (ProjectiveGroup F)) := by
    ext g
    simp only [Set.mem_setOf_eq, Subgroup.mem_map]
    constructor
    · rintro ⟨A, rfl, hA⟩; exact ⟨A, hA, rfl⟩
    · rintro ⟨A, hA, rfl⟩; exact ⟨A, rfl, hA⟩
  unfold LatticeAutomorphisms at hg
  rw [he, Subgroup.closure_eq, Subgroup.mem_map] at hg
  obtain ⟨C, hC, rfl⟩ := hg
  exact ⟨C, rfl, hC⟩

theorem conjugated_ratio_has_lattice_representative
    (F : Type*) [Field F] [NumberField F]
    (M : Submodule (IntegralOrder F) (Plane F)) (hM : FullLattice F M)
    (σ : ProjectiveGroup F) (u : Fˣ)
    (hu : RatioParameter
      ((LatticeAutomorphisms F M).map (MulAut.conj σ⁻¹).toMonoidHom) u) :
    ∃ (N : Submodule (IntegralOrder F) (Plane F))
      (A : Matrix.GeneralLinearGroup (Fin 2) F),
      FullLattice F N ∧ A 1 0 = 0 ∧
      (∀ v : Plane F, v ∈ N ↔ (A : Matrix (Fin 2) (Fin 2) F) *ᵥ v ∈ N) ∧
      A 0 0 = (u : F) * A 1 1 := by
  obtain ⟨A, hA, h10, hd⟩ := hu
  obtain ⟨g, hg, he⟩ := Subgroup.mem_map.mp hA
  obtain ⟨C, hC, hCM⟩ := genuine_representative M g hg
  obtain ⟨B, hB⟩ := Matrix.ProjGenLinGroup.mk_surjective σ
  let D := B⁻¹ * C * B
  let f : Plane F →ₗ[F] Plane F := Matrix.mulVecLin (↑B⁻¹ : Matrix (Fin 2) (Fin 2) F)
  let N := M.map (f.restrictScalars (IntegralOrder F))
  have hinv (v : Plane F) :
      (↑B : Matrix (Fin 2) (Fin 2) F) *ᵥ ((↑B⁻¹ : Matrix (Fin 2) (Fin 2) F) *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.one_mulVec]
  have hinv' (v : Plane F) :
      (↑B⁻¹ : Matrix (Fin 2) (Fin 2) F) *ᵥ ((↑B : Matrix (Fin 2) (Fin 2) F) *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.one_mulVec]
  have hN (v : Plane F) : v ∈ N ↔ (↑B : Matrix (Fin 2) (Fin 2) F) *ᵥ v ∈ M := by
    constructor
    · rintro ⟨w, hw, rfl⟩
      change (↑B : Matrix (Fin 2) (Fin 2) F) *ᵥ
        ((↑B⁻¹ : Matrix (Fin 2) (Fin 2) F) *ᵥ w) ∈ M
      rwa [hinv]
    · intro hv
      refine ⟨(↑B : Matrix (Fin 2) (Fin 2) F) *ᵥ v, hv, ?_⟩
      exact hinv' v
  have hNfull : FullLattice F N := by
    refine ⟨?_, ?_⟩
    · letI := hM.1
      exact Module.Finite.map M (f.restrictScalars (IntegralOrder F))
    · have hset : (N : Set (Plane F)) = f '' (M : Set (Plane F)) := rfl
      rw [hset, Submodule.span_image, hM.2, Submodule.map_top]
      apply LinearMap.range_eq_top.mpr
      intro v
      exact ⟨(↑B : Matrix (Fin 2) (Fin 2) F) *ᵥ v, hinv' v⟩
  have hp : Matrix.ProjGenLinGroup.mk D = Matrix.ProjGenLinGroup.mk A := by
    simp only [D, map_mul, map_inv]
    rw [hB, hC]
    simpa only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv] using he
  obtain ⟨z, hz⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp hp
  have entries (i j : Fin 2) : A i j = D i j * (z : F) := by
    rw [← hz]
    simp [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.scalar, Matrix.diagonal_apply]
  refine ⟨N, D, hNfull, ?_, ?_, ?_⟩
  · apply (mul_eq_zero.mp (by simpa only [entries] using h10)).resolve_right (Units.ne_zero z)
  · intro v
    rw [hN, hN]
    have hv : (↑B : Matrix (Fin 2) (Fin 2) F) *ᵥ
        ((↑D : Matrix (Fin 2) (Fin 2) F) *ᵥ v) =
        (↑C : Matrix (Fin 2) (Fin 2) F) *ᵥ ((↑B : Matrix (Fin 2) (Fin 2) F) *ᵥ v) := by
      simp only [D, Units.val_mul, ← Matrix.mulVec_mulVec, hinv]
    rw [hv]
    exact hCM _
  · apply mul_right_cancel₀ (Units.ne_zero z)
    simpa only [entries, mul_assoc] using hd

end DedekindZetaZeroFree.KPCuspParabolicLattices.RatioUnits

end

end

section

noncomputable section
open scoped Classical Matrix MatrixGroups

namespace DedekindZetaZeroFree.KPCuspParabolicLattices.RatioUnits

 theorem diagonal_ne_zero {F : Type*} [Field F]
    (A : Matrix.GeneralLinearGroup (Fin 2) F) (h : A 1 0 = 0) :
    A 0 0 ≠ 0 ∧ A 1 1 ≠ 0 := by
  constructor <;> intro hz <;> exact A.det_ne_zero (by simp [Matrix.det_fin_two, h, hz])
private theorem ratio_eq {F : Type*} [Field F]
    (A B : Matrix.GeneralLinearGroup (Fin 2) F)
    (h : Matrix.ProjGenLinGroup.mk A = Matrix.ProjGenLinGroup.mk B) :
    A 0 0 / A 1 1 = B 0 0 / B 1 1 := by
  obtain ⟨u, rfl⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp h
  simp only [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.scalar, Matrix.diagonal_apply]
  simp
  rw [mul_div_mul_right _ _ (Units.ne_zero u)]
 def representative {F : Type*} [Field F]
    (S : Subgroup (ProjectiveGroup F))
    (hS : ∀ g ∈ S, Upper g) (g : S) :=
  Classical.choose (hS g g.property)
private theorem representative_mk {F : Type*} [Field F]
    (S : Subgroup (ProjectiveGroup F))
    (hS : ∀ g ∈ S, Upper g) (g : S) :
    Matrix.ProjGenLinGroup.mk (representative S hS g) = g :=
  (Classical.choose_spec (hS g g.property)).1
 theorem representative_upper {F : Type*} [Field F]
    (S : Subgroup (ProjectiveGroup F))
    (hS : ∀ g ∈ S, Upper g) (g : S) :
    representative S hS g 1 0 = 0 :=
  (Classical.choose_spec (hS g g.property)).2
 def ratioValue {F : Type*} [Field F]
    (S : Subgroup (ProjectiveGroup F))
    (hS : ∀ g ∈ S, Upper g) (g : S) : F :=
  representative S hS g 0 0 / representative S hS g 1 1
private theorem ratioValue_formula {F : Type*} [Field F]
    (S : Subgroup (ProjectiveGroup F))
    (hS : ∀ g ∈ S, Upper g) (g : S)
    (A : Matrix.GeneralLinearGroup (Fin 2) F) (hA : Matrix.ProjGenLinGroup.mk A = g) :
    ratioValue S hS g = A 0 0 / A 1 1 :=
  ratio_eq _ _ ((representative_mk S hS g).trans hA.symm)
 theorem ratioValue_one {F : Type*} [Field F]
    (S : Subgroup (ProjectiveGroup F))
    (hS : ∀ g ∈ S, Upper g) :
    ratioValue S hS 1 = 1 := by
  rw [ratioValue_formula S hS 1 1 (by simp)]
  simp
 theorem ratioValue_mul {F : Type*} [Field F]
    (S : Subgroup (ProjectiveGroup F))
    (hS : ∀ g ∈ S, Upper g) (g h : S) :
    ratioValue S hS (g*h) = ratioValue S hS g * ratioValue S hS h := by
  let A := representative S hS g
  let B := representative S hS h
  have hA : A 1 0 = 0 := representative_upper S hS g
  have hB : B 1 0 = 0 := representative_upper S hS h
  rw [ratioValue_formula S hS (g*h) (A*B) (by
    rw [map_mul, representative_mk, representative_mk]; rfl)]
  change (A*B) 0 0 / (A*B) 1 1 = (A 0 0 / A 1 1) * (B 0 0 / B 1 1)
  simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hA, hB,
    mul_zero, zero_mul, add_zero, zero_add]
  exact mul_div_mul_comm _ _ _ _

 def upperRatio {F : Type*} [Field F]
    (S : Subgroup (ProjectiveGroup F))
    (hS : ∀ g ∈ S, Upper g) : S →* Fˣ where
  toFun g := Units.mk0 (ratioValue S hS g) (by
    exact div_ne_zero (diagonal_ne_zero _ (representative_upper S hS g)).1
      (diagonal_ne_zero _ (representative_upper S hS g)).2)
  map_one' := by apply Units.ext; exact ratioValue_one S hS
  map_mul' g h := by apply Units.ext; exact ratioValue_mul S hS g h

private theorem upperRatio_formula {F : Type*} [Field F]
    (S : Subgroup (ProjectiveGroup F))
    (hS : ∀ g ∈ S, Upper g) (g : S)
    (A : Matrix.GeneralLinearGroup (Fin 2) F) (hA : Matrix.ProjGenLinGroup.mk A = g)
    (hu : A 1 0 = 0) : A 0 0 = (upperRatio S hS g : F) * A 1 1 := by
  change A 0 0 = ratioValue S hS g * A 1 1
  rw [ratioValue_formula S hS g A hA]
  exact (div_mul_cancel₀ _ (diagonal_ne_zero A hu).2).symm

private theorem upperRatio_agree {F : Type*} [Field F]
    (S T : Subgroup (ProjectiveGroup F))
    (hS : ∀ g ∈ S, Upper g) (hT : ∀ g ∈ T, Upper g)
    (s : S) (t : T) (hst : (s : ProjectiveGroup F) = t) :
    upperRatio S hS s = upperRatio T hT t := by
  obtain ⟨A, hA, hu⟩ := hS s s.property
  have hzero : A 1 1 ≠ 0 := (diagonal_ne_zero A hu).2
  apply Units.ext
  apply mul_right_cancel₀ hzero
  rw [← upperRatio_formula S hS s A hA hu,
    ← upperRatio_formula T hT t A (hA.trans hst) hu]

private theorem mem_range_iff {F : Type*} [Field F]
    (S : Subgroup (ProjectiveGroup F))
    (hS : ∀ g ∈ S, Upper g) (u : Fˣ) :
    u ∈ (upperRatio S hS).range ↔ RatioParameter S u := by
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨representative S hS g,
      by rw [representative_mk]; exact g.property,
      representative_upper S hS g,
      upperRatio_formula S hS g _ (representative_mk S hS g) (representative_upper S hS g)⟩
  · rintro ⟨A, hA, hupper, hratio⟩
    refine ⟨⟨Matrix.ProjGenLinGroup.mk A, hA⟩, ?_⟩
    apply Units.ext
    have hzero : A 1 1 ≠ 0 := (diagonal_ne_zero A hupper).2
    have hf := upperRatio_formula S hS ⟨Matrix.ProjGenLinGroup.mk A, hA⟩ A rfl hupper
    apply mul_right_cancel₀ hzero
    rw [← hf, hratio]

theorem ratio_image_finite_relIndex
    {F : Type*} [Field F]
    (S T : Subgroup (ProjectiveGroup F)) (hST : S ≤ T)
    (hindex : S.IsFiniteRelIndex T) (hT : ∀ g ∈ T, Upper g)
    (E U : Subgroup Fˣ)
    (hE : ∀ u : Fˣ, u ∈ E ↔ RatioParameter S u)
    (hU : ∀ u : Fˣ, u ∈ U → RatioParameter T u) :
    E.IsFiniteRelIndex U := by
  have hS : ∀ g ∈ S, Upper g := fun g hg => hT g (hST hg)
  have hEeq : E = (upperRatio S hS).range := by
    ext u
    rw [hE u, mem_range_iff]
  have hUle : U ≤ (upperRatio T hT).range :=
    fun u hu => (mem_range_iff T hT u).mpr (hU u hu)
  haveI : (S.subgroupOf T).FiniteIndex := Subgroup.isFiniteRelIndex_iff_finiteIndex.mp hindex
  have hSTi : (S.subgroupOf T).IsFiniteRelIndex ⊤ := Subgroup.isFiniteRelIndex_of_finiteIndex
  have hmap := Subgroup.IsFiniteRelIndex.map (upperRatio T hT) hSTi
  have hmaprange : (S.subgroupOf T).map (upperRatio T hT) = (upperRatio S hS).range := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨(t : ProjectiveGroup F), ht⟩, upperRatio_agree S T hS hT _ t rfl⟩
    · rintro ⟨s, rfl⟩
      exact ⟨⟨(s : ProjectiveGroup F), hST s.property⟩, s.property,
        (upperRatio_agree S T hS hT s _ rfl).symm⟩
  have hmap' : (upperRatio S hS).range.IsFiniteRelIndex (upperRatio T hT).range := by
    rw [← hmaprange, MonoidHom.range_eq_map]
    exact hmap
  have hErange : E.relIndex (upperRatio T hT).range ≠ 0 := by
    rw [hEeq]
    exact Subgroup.isFiniteRelIndex_iff_relIndex_ne_zero.mp hmap'
  have hne := Subgroup.relIndex_inter_ne_zero hErange U
  rw [inf_eq_right.mpr hUle, inf_comm, Subgroup.inf_relIndex_left] at hne
  exact Subgroup.isFiniteRelIndex_iff_relIndex_ne_zero.mpr hne

end DedekindZetaZeroFree.KPCuspParabolicLattices.RatioUnits

end

end

section

noncomputable section
open scoped Classical Matrix MatrixGroups LinearAlgebra.Projectivization

namespace DedekindZetaZeroFree.KPCuspParabolicLattices.RatioUnits

private theorem plane_splitting
    {F : Type*} [Field F] [NumberField F]
    (M : Submodule (IntegralOrder F) (Plane F)) (hM : FullLattice F M)
    (v : Plane F) (hv : v ≠ 0) :
    ∃ (I J : FractionalIdeal (nonZeroDivisors (IntegralOrder F)) F) (w : Plane F),
      v 0 * w 1 - v 1 * w 0 ≠ 0 ∧
      ∀ x : Plane F, x ∈ M ↔ ∃ s ∈ I, ∃ t ∈ J, x = s • v + t • w := by
  let e := LinearEquiv.finTwoArrow F F
  let N := M.map (e.toLinearMap.restrictScalars (IntegralOrder F))
  have hfg : N.FG := (Module.Finite.iff_fg.mp hM.1).map _
  have hspan : Submodule.span F (N : Set (F × F)) = ⊤ := by
    have hc : (N : Set (F × F)) = e '' (M : Set (Plane F)) := by
      ext x
      simp only [N, Submodule.mem_map, Set.mem_image]
      rfl
    rw [hc]
    change Submodule.span F (e.toLinearMap '' (M : Set (Plane F))) = ⊤
    rw [← Submodule.map_span, hM.2, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr e.surjective
  have : Submodule.IsLattice F N := Submodule.IsLattice.of_fg F hfg
  let L : DedekindZetaZeroFree.FullLattice (IntegralOrder F) F := ⟨N, ⟨hspan⟩⟩
  obtain ⟨I, J, w, _, _, _, hd, hm, _⟩ :=
    kp_cusp_line_adapted_ideal_splitting (IntegralOrder F) F L (e v)
      (fun hz => hv (e.injective (hz.trans (e.map_zero).symm)))
  refine ⟨I, J, e.symm w, ?_, ?_⟩
  · simpa [det₂, e, LinearEquiv.finTwoArrow, finTwoArrowEquiv] using hd
  · intro x
    have hmem : e x ∈ N ↔ x ∈ M := by
      simp only [N, Submodule.mem_map]
      exact ⟨fun ⟨y, hy, he⟩ => e.injective he ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
    rw [← hmem, hm]
    constructor
    · rintro ⟨s, hs, t, ht, hx⟩
      refine ⟨s, hs, t, ht, ?_⟩
      apply e.injective
      simpa only [map_add, map_smul, e.apply_symm_apply] using hx
    · rintro ⟨s, hs, t, ht, rfl⟩
      exact ⟨s, hs, t, ht, by simp⟩

theorem integral_unit_is_full_cusp_ratio
    (F : Type*) [Field F] [NumberField F]
    (M : Submodule (IntegralOrder F) (Plane F)) (hM : FullLattice F M)
    (q : Projectivization F (Plane F))
    (σ : ProjectiveGroup F) (hσ : σ • StandardCusp F = q)
    (u : Fˣ) (hu : u ∈ IntegralUnits F) :
    RatioParameter (CuspSubgroup F (LatticeAutomorphisms F M) q σ) u := by
  obtain ⟨r, hr⟩ := hu
  have hur : algebraMap (IntegralOrder F) F (r : IntegralOrder F) = (u : F) :=
    congrArg Units.val hr
  obtain ⟨B, hB⟩ := Matrix.ProjGenLinGroup.mk_surjective σ
  let e₀ : Plane F := ![1, 0]
  let e₁ : Plane F := ![0, 1]
  have he₀ : e₀ ≠ 0 := by simp [e₀, Matrix.cons_val_zero]
  let v : Plane F := B • e₀
  obtain ⟨I, J, w, hd, hm⟩ := plane_splitting M hM v
    ((smul_ne_zero_iff_ne B).mpr he₀)
  let T : Matrix.GeneralLinearGroup (Fin 2) F :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero !![v 0, w 0; v 1, w 1]
      (by simpa [Matrix.det_fin_two, mul_comm] using hd)
  let D : Matrix.GeneralLinearGroup (Fin 2) F :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero !![(u : F), 0; 0, 1]
      (by simpa [Matrix.det_fin_two] using Units.ne_zero u)
  let A := T * D * T⁻¹
  have ht₀ : T • e₀ = v := by
    change (↑T : Matrix (Fin 2) (Fin 2) F) *ᵥ e₀ = v
    ext i; fin_cases i <;> simp [T, e₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have ht₁ : T • e₁ = w := by
    change (↑T : Matrix (Fin 2) (Fin 2) F) *ᵥ e₁ = w
    ext i; fin_cases i <;> simp [T, e₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hd₀ : D • e₀ = (u : F) • e₀ := by
    change (↑D : Matrix (Fin 2) (Fin 2) F) *ᵥ e₀ = (u : F) • e₀
    ext i; fin_cases i <;> simp [D, e₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hd₁ : D • e₁ = e₁ := by
    change (↑D : Matrix (Fin 2) (Fin 2) F) *ᵥ e₁ = e₁
    ext i; fin_cases i <;> simp [D, e₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hav : A • v = (u : F) • v := by
    rw [← ht₀]
    simp only [A, mul_smul, inv_smul_smul, hd₀, smul_comm T (u : F)]
  have haw : A • w = w := by
    rw [← ht₁]
    simp only [A, mul_smul, inv_smul_smul, hd₁]
  have haf (s t : F) : A • (s • v + t • w) = ((u : F) * s) • v + t • w := by
    rw [smul_add, smul_comm A s, smul_comm A t, hav, haw, smul_smul, mul_comm s]
  have hi (s : F) (hs : s ∈ I) : (u : F) * s ∈ I := by
    rw [← hur]
    exact I.val.smul_mem (r : IntegralOrder F) hs
  have hii (s : F) (hs : s ∈ I) : ((u⁻¹ : Fˣ) : F) * s ∈ I := by
    have hur' : algebraMap (IntegralOrder F) F (↑r⁻¹ : IntegralOrder F) = (↑u⁻¹ : F) :=
      congrArg Units.val (show (Units.map (algebraMap (IntegralOrder F) F).toMonoidHom) r⁻¹ = u⁻¹ from
        (map_inv _ r).trans (congrArg Inv.inv hr))
    rw [← hur']
    exact I.val.smul_mem (↑r⁻¹ : IntegralOrder F) hs
  have hpres : ∀ x : Plane F, x ∈ M ↔ A • x ∈ M := by
    intro x
    constructor
    · intro hx
      obtain ⟨s, hs, t, ht, rfl⟩ := (hm x).mp hx
      rw [haf]
      exact (hm _).mpr ⟨_, hi s hs, t, ht, rfl⟩
    · intro hx
      obtain ⟨s, hs, t, ht, he⟩ := (hm _).mp hx
      have hz : ((↑u⁻¹ : F) * s) • v + t • w ∈ M :=
        (hm _).mpr ⟨_, hii s hs, t, ht, rfl⟩
      have he' : A • (((↑u⁻¹ : F) * s) • v + t • w) = A • x := by
        rw [haf, he]
        simp [← mul_assoc]
      exact (MulAction.injective A he') ▸ hz
  have haq : Matrix.ProjGenLinGroup.mk A • q = q := by
    have hq : q = Projectivization.mk F v ((smul_ne_zero_iff_ne B).mpr he₀) := by
      rw [← hσ, ← hB]
      exact Projectivization.PGL.mk_smul_mk B he₀
    rw [hq, Projectivization.PGL.mk_smul_mk]
    apply (Projectivization.mk_eq_mk_iff F _ _ _ _).mpr
    exact ⟨u, hav.symm⟩
  let C := B⁻¹ * A * B
  have hc : C • e₀ = (u : F) • e₀ := by
    simp only [C, mul_smul]
    change B⁻¹ • (A • v) = _
    rw [hav, smul_comm B⁻¹ (u : F)]
    simp [v]
  change (↑C : Matrix (Fin 2) (Fin 2) F) *ᵥ e₀ = (u : F) • e₀ at hc
  have hc10 : C 1 0 = 0 := by
    simpa [e₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hc 1
  have hc00 : C 0 0 = (u : F) := by
    simpa [e₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hc 0
  have hdet : (↑C : Matrix (Fin 2) (Fin 2) F).det = (u : F) := by
    have hh : Matrix.GeneralLinearGroup.det C = Matrix.GeneralLinearGroup.det D := by
      simp only [C, A, map_mul, map_inv]
      exact by
        let b := Matrix.GeneralLinearGroup.det B
        let t := Matrix.GeneralLinearGroup.det T
        let d := Matrix.GeneralLinearGroup.det D
        change b⁻¹ * (t * d * t⁻¹) * b = d
        calc
          _ = d * (b⁻¹ * b) * (t * t⁻¹) := by ac_rfl
          _ = d := by rw [inv_mul_cancel, mul_inv_cancel, mul_one, mul_one]
    have hh' := congrArg Units.val hh
    simpa [Matrix.GeneralLinearGroup.det, D, Matrix.det_fin_two] using hh'
  have hc11 : C 1 1 = 1 := by
    have hh : (u : F) * C 1 1 = (u : F) * 1 := by
      simpa [Matrix.det_fin_two, hc10, hc00] using hdet
    exact mul_left_cancel₀ (Units.ne_zero u) hh
  refine ⟨C, ?_, hc10, ?_⟩
  · apply Subgroup.mem_map.mpr
    refine ⟨Matrix.ProjGenLinGroup.mk A, ⟨?_, haq⟩, ?_⟩
    · apply Subgroup.subset_closure
      exact ⟨A, rfl, hpres⟩
    · simp [C, ← hB, MulAut.conj_apply]
  · rw [hc00, hc11, mul_one]

end DedekindZetaZeroFree.KPCuspParabolicLattices.RatioUnits

end

end

section

noncomputable section
open scoped Classical Matrix MatrixGroups LinearAlgebra.Projectivization

namespace DedekindZetaZeroFree.KPCuspParabolicLattices.RatioUnits

private theorem upper_of_fixes_standardCusp
    (F : Type*) [Field F] [NumberField F] (g : ProjectiveGroup F)
    (hg : g • StandardCusp F = StandardCusp F) : Upper g := by
  obtain ⟨A, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective g
  refine ⟨A, rfl, ?_⟩
  have hv : (![1,0] : Plane F) ≠ 0 := by simp [Matrix.cons_val_zero]
  have hg' : (Matrix.ProjGenLinGroup.mk A : ProjectiveGroup F) •
      Projectivization.mk F (![1,0] : Plane F) hv =
      Projectivization.mk F (![1,0] : Plane F) hv := by
    simpa [StandardCusp] using hg
  have h : Projectivization.mk F (A • (![1,0] : Plane F)) (smul_ne_zero_iff_ne A |>.2 hv) =
      Projectivization.mk F (![1,0] : Plane F) hv := by
    rw [← Projectivization.PGL.mk_smul_mk (g := A) hv]
    exact hg'
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff F _ _ _ _).mp h
  have h1 : (A • (![1,0] : Plane F)) 1 = (A : Matrix (Fin 2) (Fin 2) F) 1 0 := by
    rw [show A • (![1,0] : Plane F) = (A : Matrix (Fin 2) (Fin 2) F) *ᵥ ![1,0] from rfl]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h2 : (a • (![1,0] : Plane F)) 1 = 0 := by
    simp [Matrix.cons_val_one, Matrix.cons_val_zero]
  have := congrFun ha 1
  rw [h1, h2] at this
  exact this.symm

theorem cusp_subgroup_upper
    (F : Type*) [Field F] [NumberField F]
    (Γ : Subgroup (ProjectiveGroup F))
    (q : Projectivization F (Plane F))
    (σ : ProjectiveGroup F) (hσ : σ • StandardCusp F = q) :
    ∀ g ∈ CuspSubgroup F Γ q σ, Upper g := by
  intro g hg
  rw [CuspSubgroup, Subgroup.mem_map] at hg
  obtain ⟨h, hh, rfl⟩ := hg
  have hq : h • q = q := hh.2
  refine upper_of_fixes_standardCusp F _ ?_
  rw [show (MulAut.conj σ⁻¹).toMonoidHom h = σ⁻¹ * h * σ by simp [MulAut.conj_apply]]
  rw [mul_smul, mul_smul, hσ, hq, ← hσ, ← mul_smul, inv_mul_cancel, one_smul]

end DedekindZetaZeroFree.KPCuspParabolicLattices.RatioUnits

end

end

section

noncomputable section
open scoped Classical Matrix MatrixGroups LinearAlgebra.Projectivization nonZeroDivisors

namespace DedekindZetaZeroFree.KPCuspParabolicLattices

theorem scalar_integral_unit
    (F : Type*) [Field F] [NumberField F]
    (u : Fˣ) (N P : Submodule (IntegralOrder F) F)
    (hN : N ≠ ⊥) (hP : P ≠ ⊥) (hNfg : N.FG) (hPfg : P.FG)
    (hu : ∀ x ∈ N, (u : F) * x ∈ N)
    (hui : ∀ x ∈ P, ((u⁻¹ : Fˣ) : F) * x ∈ P) :
    u ∈ IntegralUnits F := by
  have hint : IsIntegral (IntegralOrder F) (u : F) :=
    isIntegral_of_smul_mem_submodule N hN hNfg (u : F) hu
  have hiint : IsIntegral (IntegralOrder F) ((u⁻¹ : Fˣ) : F) :=
    isIntegral_of_smul_mem_submodule P hP hPfg ((u⁻¹ : Fˣ) : F) hui
  obtain ⟨x, hx⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hiint
  have hxy : x * y = 1 := by
    apply NumberField.RingOfIntegers.coe_injective
    simp only [map_mul, map_one, hx, hy, Units.mul_inv]
  have hyx : y * x = 1 := by simpa only [mul_comm] using hxy
  refine ⟨⟨x, y, hxy, hyx⟩, ?_⟩
  apply Units.ext
  exact hx

theorem upper_diagonal_integral
    (F : Type*) [Field F] [NumberField F]
    (M : Submodule (IntegralOrder F) (Plane F)) (hM : FullLattice F M)
    (A : Matrix.GeneralLinearGroup (Fin 2) F) (hupper : A 1 0 = 0)
    (hA : ∀ v : Plane F, v ∈ M ↔ (A : Matrix (Fin 2) (Fin 2) F) *ᵥ v ∈ M) :
    IsIntegral (IntegralOrder F) (A 0 0) ∧
      IsIntegral (IntegralOrder F) (A 1 1) := by
  have hfg : M.FG := Module.Finite.iff_fg.mp hM.1
  have : Submodule.IsLattice F M := Submodule.IsLattice.of_fg F hfg
  letI : Submodule.IsFullLattice F M := ⟨hM.2⟩
  let e : F →ₗ[IntegralOrder F] Plane F :=
    (LinearMap.toSpanSingleton F (Plane F) ![1, 0]).restrictScalars _
  have heinj : Function.Injective e := by
    intro x y h
    simpa [e] using congrFun h 0
  let N := M.comap e
  have hNfg : N.FG := by
    apply Submodule.fg_of_fg_map_injective e heinj
    exact Submodule.FG.of_le hfg (Submodule.map_comap_le e M)
  have hN : N ≠ ⊥ := by
    obtain ⟨r, hr, hm⟩ := kp_cusp_full_lattice_clear_denominators
      (IntegralOrder F) F (Plane F) M ![1, 0]
    intro hn
    have hx : algebraMap (IntegralOrder F) F r ∈ N := hm
    rw [hn, Submodule.mem_bot] at hx
    exact hr (NumberField.RingOfIntegers.coe_injective (by simpa using hx))
  let p : Plane F →ₗ[IntegralOrder F] F := LinearMap.proj 1
  let P := M.map p
  have hPfg : P.FG := hfg.map p
  have hP : P ≠ ⊥ := by
    obtain ⟨r, hr, hm⟩ := kp_cusp_full_lattice_clear_denominators
      (IntegralOrder F) F (Plane F) M ![0, 1]
    intro hp
    have hx : algebraMap (IntegralOrder F) F r ∈ P := by
      refine ⟨_, hm, ?_⟩
      change algebraMap (IntegralOrder F) F r * 1 = _
      exact mul_one _
    rw [hp, Submodule.mem_bot] at hx
    exact hr (NumberField.RingOfIntegers.coe_injective (by simpa using hx))
  constructor
  · apply isIntegral_of_smul_mem_submodule N hN hNfg
    intro x hx
    change e (A 0 0 * x) ∈ M
    have hh := (hA (e x)).mp hx
    convert hh using 1
    ext i
    fin_cases i <;>
      simp [e, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hupper]
  · apply isIntegral_of_smul_mem_submodule P hP hPfg
    rintro x ⟨v, hv, rfl⟩
    refine ⟨(A : Matrix (Fin 2) (Fin 2) F) *ᵥ v, (hA v).mp hv, ?_⟩
    simp [p, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hupper]

theorem upper_ratio_integral_unit
    (F : Type*) [Field F] [NumberField F]
    (M : Submodule (IntegralOrder F) (Plane F)) (hM : FullLattice F M)
    (A : Matrix.GeneralLinearGroup (Fin 2) F) (hupper : A 1 0 = 0)
    (hA : ∀ v : Plane F, v ∈ M ↔ (A : Matrix (Fin 2) (Fin 2) F) *ᵥ v ∈ M)
    (u : Fˣ) (hu : A 0 0 = (u : F) * A 1 1) :
    u ∈ IntegralUnits F := by
  have hn : A 0 0 ≠ 0 ∧ A 1 1 ≠ 0 := by
    constructor <;> intro hz <;>
      exact A.det_ne_zero (by simp [Matrix.det_fin_two, hupper, hz])
  have hmul := congrArg (fun B : Matrix (Fin 2) (Fin 2) F => B 1 0)
    (show (A : Matrix (Fin 2) (Fin 2) F) * (↑A⁻¹ : Matrix (Fin 2) (Fin 2) F) = 1 by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one])
  have hiupper : (↑A⁻¹ : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 := by
    have hh : A 1 1 * (↑A⁻¹ : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two, hupper] using hmul
    exact (mul_eq_zero.mp hh).resolve_left hn.2
  have hiA : ∀ v : Plane F, v ∈ M ↔ (↑A⁻¹ : Matrix (Fin 2) (Fin 2) F) *ᵥ v ∈ M := by
    intro v
    have hh := hA ((↑A⁻¹ : Matrix (Fin 2) (Fin 2) F) *ᵥ v)
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.one_mulVec] at hh
    exact hh.symm
  obtain ⟨ha, hd⟩ := upper_diagonal_integral F M hM A hupper hA
  obtain ⟨hia, hid⟩ := upper_diagonal_integral F M hM A⁻¹ hiupper hiA
  have hdiag (i : Fin 2) :
      A i i * (↑A⁻¹ : Matrix (Fin 2) (Fin 2) F) i i = 1 := by
    have hh := congrArg (fun B : Matrix (Fin 2) (Fin 2) F => B i i)
      (show (A : Matrix (Fin 2) (Fin 2) F) * (↑A⁻¹ : Matrix (Fin 2) (Fin 2) F) = 1 by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one])
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq] at hh
    fin_cases i
    · change A 0 0 * (↑A⁻¹ : Matrix (Fin 2) (Fin 2) F) 0 0 = 1
      change A 0 0 * (↑A⁻¹ : Matrix (Fin 2) (Fin 2) F) 0 0 +
        A 0 1 * (↑A⁻¹ : Matrix (Fin 2) (Fin 2) F) 1 0 = 1 at hh
      simpa only [hiupper, mul_zero, add_zero] using hh
    · change A 1 1 * (↑A⁻¹ : Matrix (Fin 2) (Fin 2) F) 1 1 = 1
      change A 1 0 * (↑A⁻¹ : Matrix (Fin 2) (Fin 2) F) 0 1 +
        A 1 1 * (↑A⁻¹ : Matrix (Fin 2) (Fin 2) F) 1 1 = 1 at hh
      simpa only [hupper, zero_mul, zero_add] using hh
  have hv : (u : F) = A 0 0 * (↑A⁻¹ : Matrix (Fin 2) (Fin 2) F) 1 1 := by
    rw [hu, mul_assoc, hdiag 1, mul_one]
  have hiv : ((u⁻¹ : Fˣ) : F) = A 1 1 * (↑A⁻¹ : Matrix (Fin 2) (Fin 2) F) 0 0 := by
    apply mul_left_cancel₀ (Units.ne_zero u)
    rw [Units.mul_inv]
    rw [← mul_assoc, ← hu, hdiag 0]
  obtain ⟨x, hx⟩ := IsIntegrallyClosed.isIntegral_iff.mp (hv ▸ ha.mul hid)
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp (hiv ▸ hd.mul hia)
  have hxy : x * y = 1 := by
    apply NumberField.RingOfIntegers.coe_injective
    simp only [map_mul, map_one, hx, hy, Units.mul_inv]
  refine ⟨⟨x, y, hxy, by simpa only [mul_comm] using hxy⟩, ?_⟩
  apply Units.ext
  exact hx

theorem cuspSubgroup_mono
    {F : Type*} [Field F] [NumberField F]
    {Γ Δ : Subgroup (ProjectiveGroup F)} (h : Γ ≤ Δ)
    (q : Projectivization F (Plane F)) (σ : ProjectiveGroup F) :
    CuspSubgroup F Γ q σ ≤ CuspSubgroup F Δ q σ := by
  exact Subgroup.map_mono (inf_le_inf_right _ h)

theorem cuspSubgroup_commensurable
    {F : Type*} [Field F] [NumberField F]
    {Γ Δ : Subgroup (ProjectiveGroup F)} (h : Γ.Commensurable Δ)
    (q : Projectivization F (Plane F)) (σ : ProjectiveGroup F) :
    (CuspSubgroup F Γ q σ).Commensurable (CuspSubgroup F Δ q σ) := by
  let P := MulAction.stabilizer (ProjectiveGroup F) q
  have h1 : (Γ ⊓ P).IsFiniteRelIndex (Δ ⊓ P) := by
    haveI := h.1
    haveI : Γ.IsFiniteRelIndex (Δ ⊓ P) := Subgroup.isFiniteRelIndex_of_le_right Γ inf_le_left
    exact Subgroup.IsFiniteRelIndex.inf inferInstance
      (Subgroup.isFiniteRelIndex_of_le_right (H := P) (K := Δ ⊓ P) (L := P) inf_le_right)
  have h2 : (Δ ⊓ P).IsFiniteRelIndex (Γ ⊓ P) := by
    haveI := h.2
    haveI : Δ.IsFiniteRelIndex (Γ ⊓ P) := Subgroup.isFiniteRelIndex_of_le_right Δ inf_le_left
    exact Subgroup.IsFiniteRelIndex.inf inferInstance
      (Subgroup.isFiniteRelIndex_of_le_right (H := P) (K := Γ ⊓ P) (L := P) inf_le_right)
  exact (show (Γ ⊓ P).Commensurable (Δ ⊓ P) from ⟨h1,h2⟩).map _

theorem mem_integralUnits_iff
    {F : Type*} [Field F] [NumberField F] (u : Fˣ) :
    u ∈ IntegralUnits F ↔ IsIntegral ℤ (u : F) ∧ IsIntegral ℤ (↑u⁻¹ : F) := by
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨(v : IntegralOrder F).property, (↑v⁻¹ : IntegralOrder F).property⟩
  · rintro ⟨hu, hi⟩
    let v : (IntegralOrder F)ˣ :=
      { val := ⟨(u : F), hu⟩
        inv := ⟨(↑u⁻¹ : F), hi⟩
        val_inv := by apply NumberField.RingOfIntegers.ext; change (u : F) * (↑u⁻¹ : F) = 1; simp
        inv_val := by apply NumberField.RingOfIntegers.ext; change (↑u⁻¹ : F) * (u : F) = 1; simp }
    exact ⟨v, by ext; rfl⟩

theorem eigenvalue_integral_of_fullLattice
    {F : Type*} [Field F] [NumberField F]
    (M : Submodule (IntegralOrder F) (Plane F)) (hM : FullLattice F M)
    (f : Module.End F (Plane F)) (hf : ∀ v ∈ M, f v ∈ M)
    (μ : F) (hμ : f.HasEigenvalue μ) : IsIntegral ℤ μ := by
  haveI : Module.Finite (IntegralOrder F) M := hM.1
  let N := M ⊓ (f.eigenspace μ).restrictScalars (IntegralOrder F)
  have hNfg : N.FG := Submodule.FG.of_le (Module.Finite.iff_fg.mp inferInstance) inf_le_left
  have hN : N ≠ ⊥ := by
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    obtain ⟨t, ht⟩ := multiple_mem_span_of_mem_localization_span
      (nonZeroDivisors (IntegralOrder F)) F (M : Set (Plane F)) v
      (by rw [hM.2]; trivial)
    rw [Submodule.span_eq] at ht
    intro hn
    have hvN : t • v ∈ N := by
      refine ⟨ht, ?_⟩
      exact (f.eigenspace μ).smul_mem (algebraMap (IntegralOrder F) F t) hv.1
    rw [hn] at hvN
    have hz : t • v = 0 := hvN
    have ht0 : (t : IntegralOrder F) ≠ 0 := nonZeroDivisors.ne_zero t.property
    have htF : algebraMap (IntegralOrder F) F t ≠ 0 := by
      intro htF
      exact ht0 ((IsFractionRing.injective (IntegralOrder F) F) (by simpa using htF))
    exact (smul_ne_zero htF hv.2) hz
  apply isIntegral_trans (A := IntegralOrder F)
  apply isIntegral_of_smul_mem_submodule N hN hNfg μ
  intro v hv
  have he : f v = μ • v := Module.End.mem_eigenspace_iff.mp hv.2
  exact ⟨he ▸ hf v hv.1, (f.eigenspace μ).smul_mem μ hv.2⟩

theorem eigen_unit_integral_of_fullLattice
    {F : Type*} [Field F] [NumberField F]
    (M : Submodule (IntegralOrder F) (Plane F)) (hM : FullLattice F M)
    (f : Plane F ≃ₗ[F] Plane F) (hf : ∀ v, v ∈ M ↔ f v ∈ M)
    (u : Fˣ) (hu : Module.End.HasEigenvalue f.toLinearMap (u : F)) :
    u ∈ IntegralUnits F := by
  apply (mem_integralUnits_iff u).mpr
  refine ⟨eigenvalue_integral_of_fullLattice M hM f.toLinearMap
    (fun v hv => (hf v).mp hv) u hu, ?_⟩
  apply eigenvalue_integral_of_fullLattice M hM f.symm.toLinearMap
    (fun v hv => (hf (f.symm v)).mpr (by simpa using hv)) (↑u⁻¹ : F)
  obtain ⟨v, hv⟩ := hu.exists_hasEigenvector
  apply Module.End.hasEigenvalue_of_hasEigenvector
  refine ⟨?_, hv.2⟩
  apply Module.End.mem_eigenspace_iff.mpr
  apply f.injective
  change f (f.symm v) = f ((↑u⁻¹ : F) • v)
  have he : f v = (u : F) • v := Module.End.mem_eigenspace_iff.mp hv.1
  rw [f.apply_symm_apply, map_smul, he, smul_smul]
  simp

end DedekindZetaZeroFree.KPCuspParabolicLattices

namespace DedekindZetaZeroFree.KPCuspParabolicLattices.CuspRatios
variable {F : Type*} [Field F] [NumberField F]
 def matrixAut (M : Submodule (IntegralOrder F) (Plane F)) : Subgroup (Matrix.GeneralLinearGroup (Fin 2) F) where
  carrier := {A | ∀ v : Plane F, v ∈ M ↔ (A : Matrix (Fin 2) (Fin 2) F) *ᵥ v ∈ M}
  one_mem' := by simp
  mul_mem' := by
    intro A B hA hB v
    rw [Units.val_mul, ← Matrix.mulVec_mulVec]
    exact (hB v).trans (hA _)
  inv_mem' := by
    intro A hA v
    have h := hA ((↑A⁻¹ : Matrix (Fin 2) (Fin 2) F) *ᵥ v)
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.one_mulVec] at h
    exact h.symm

end DedekindZetaZeroFree.KPCuspParabolicLattices.CuspRatios
namespace DedekindZetaZeroFree.KPCuspParabolicLattices.CuspRatios
variable {F : Type*} [Field F] [NumberField F]

end DedekindZetaZeroFree.KPCuspParabolicLattices.CuspRatios

namespace DedekindZetaZeroFree.KPCuspParabolicLattices.CuspRatios
variable {F : Type*} [Field F]

end DedekindZetaZeroFree.KPCuspParabolicLattices.CuspRatios

namespace DedekindZetaZeroFree.KPCuspParabolicLattices

theorem ratio_integral_units
    (F : Type*) [Field F] [NumberField F]
    (M : Submodule (IntegralOrder F) (Plane F)) (hM : FullLattice F M)
    (Γ : Subgroup (ProjectiveGroup F))
    (hΓ : Γ ≤ LatticeAutomorphisms F M)
    (hcomm : Γ.Commensurable (LatticeAutomorphisms F M))
    (q : Projectivization F (Plane F))
    (σ : ProjectiveGroup F) (hσ : σ • StandardCusp F = q)
    (E : Subgroup Fˣ)
    (hE : ∀ u : Fˣ, u ∈ E ↔ RatioParameter (CuspSubgroup F Γ q σ) u) :
    E ≤ IntegralUnits F ∧ (E.subgroupOf (IntegralUnits F)).FiniteIndex := by
  have hfull : CuspSubgroup F Γ q σ ≤
      (LatticeAutomorphisms F M).map (MulAut.conj σ⁻¹).toMonoidHom :=
    Subgroup.map_mono (le_trans inf_le_left hΓ)
  have hle : E ≤ IntegralUnits F := by
    intro u hu
    obtain ⟨A, hA, hupper, hratio⟩ := (hE u).mp hu
    obtain ⟨N, B, hN, hBupper, hB, hBratio⟩ :=
      RatioUnits.conjugated_ratio_has_lattice_representative F M hM σ u
        ⟨A, hfull hA, hupper, hratio⟩
    exact upper_ratio_integral_unit F N hN B hBupper hB u hBratio
  have hindex : E.IsFiniteRelIndex (IntegralUnits F) :=
    RatioUnits.ratio_image_finite_relIndex
      (CuspSubgroup F Γ q σ)
      (CuspSubgroup F (LatticeAutomorphisms F M) q σ)
      (cuspSubgroup_mono hΓ q σ)
      (cuspSubgroup_commensurable hcomm q σ).1
      (RatioUnits.cusp_subgroup_upper F (LatticeAutomorphisms F M) q σ hσ)
      E (IntegralUnits F) hE
      (RatioUnits.integral_unit_is_full_cusp_ratio F M hM q σ hσ)
  letI := hindex
  exact ⟨hle, inferInstance⟩

end DedekindZetaZeroFree.KPCuspParabolicLattices

end

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.PGL2CuspParabolicStabilizers
section







section

noncomputable section

open scoped Classical Matrix MatrixGroups LinearAlgebra.Projectivization nonZeroDivisors

namespace DedekindZetaZeroFree

namespace KPCuspArithmetic

variable (F : Type*) [Field F] [NumberField F]

abbrev PGL2 := Matrix.ProjGenLinGroup (Fin 2) F

end KPCuspArithmetic

end DedekindZetaZeroFree

end

end

section

noncomputable section
open scoped Classical Matrix MatrixGroups LinearAlgebra.Projectivization nonZeroDivisors

namespace DedekindZetaZeroFree.KPCuspParabolicLattices.Translations
variable {F : Type*} [Field F]
def unipotent (x : F) : Matrix.GeneralLinearGroup (Fin 2) F :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, x; 0, 1] (by simp [Matrix.det_fin_two])
@[simp] theorem unipotent_coe (x : F) :
    (↑(unipotent x) : Matrix (Fin 2) (Fin 2) F) = !![1, x; 0, 1] := rfl
@[simp] theorem unipotent_zero : unipotent (0 : F) = 1 := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp
@[simp] theorem unipotent_add (x y : F) : unipotent (x + y) = unipotent x * unipotent y := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]
def translationHom : Multiplicative F →* ProjectiveGroup F where
  toFun x := Matrix.ProjGenLinGroup.mk (unipotent (Multiplicative.toAdd x))
  map_one' := by simp
  map_mul' x y := by
    change Matrix.ProjGenLinGroup.mk (unipotent (Multiplicative.toAdd x + Multiplicative.toAdd y)) = _
    rw [unipotent_add, map_mul]
theorem parameter_iff (S : Subgroup (ProjectiveGroup F)) (x : F) :
    TranslationParameter S x ↔ translationHom (Multiplicative.ofAdd x) ∈ S := by
  constructor
  · rintro ⟨A, hA, h10, he, h01⟩
    have hn : A 0 0 ≠ 0 := by
      intro hz
      exact A.det_ne_zero (by simp [Matrix.det_fin_two, h10, hz])
    have hmatrix : A = unipotent x * Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 (A 0 0) hn) := by
      apply Units.ext
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_apply, Fin.sum_univ_two, h10, he, h01]
    have hp : Matrix.ProjGenLinGroup.mk (unipotent x) = Matrix.ProjGenLinGroup.mk A :=
      Matrix.ProjGenLinGroup.mk_eq_mk_iff.mpr ⟨_, hmatrix.symm⟩
    change Matrix.ProjGenLinGroup.mk (unipotent x) ∈ S
    rwa [hp]
  · intro hx
    exact ⟨unipotent x, hx, by simp, by simp, by simp⟩
theorem unipotent_fixes [NumberField F] (x : F) :
    translationHom (Multiplicative.ofAdd x) • StandardCusp F = StandardCusp F := by
  unfold StandardCusp
  change Matrix.ProjGenLinGroup.mk (unipotent x) • _ = _
  rw [Projectivization.PGL.mk_smul_mk]
  congr 1
  change (↑(unipotent x) : Matrix (Fin 2) (Fin 2) F) *ᵥ ![1, 0] = ![1, 0]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
variable [NumberField F]
theorem cusp_translation_iff (Γ : Subgroup (ProjectiveGroup F))
    (q : Projectivization F (Plane F)) (σ : ProjectiveGroup F)
    (hσ : σ • StandardCusp F = q) (x : F) :
    TranslationParameter (CuspSubgroup F Γ q σ) x ↔
      (MulAut.conj σ).toMonoidHom (translationHom (Multiplicative.ofAdd x)) ∈ Γ := by
  rw [parameter_iff, CuspSubgroup, Subgroup.mem_map_equiv]
  simp only [MulAut.conj_symm_apply, inv_inv, Subgroup.mem_inf]
  have hf : σ * translationHom (Multiplicative.ofAdd x) * σ⁻¹ ∈
      MulAction.stabilizer (ProjectiveGroup F) q := by
    rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, ← hσ, inv_smul_smul,
      unipotent_fixes]
  exact and_iff_left hf

theorem translation_finite_index_of_full_ideal
    (M : Submodule (IntegralOrder F) (Plane F))
    (Γ : Subgroup (ProjectiveGroup F))
    (hΓ : Γ ≤ LatticeAutomorphisms F M)
    (hcomm : Γ.Commensurable (LatticeAutomorphisms F M))
    (q : Projectivization F (Plane F)) (σ : ProjectiveGroup F)
    (hσ : σ • StandardCusp F = q)
    (L : AddSubgroup F)
    (hL : ∀ x : F, x ∈ L ↔ TranslationParameter (CuspSubgroup F Γ q σ) x)
    (J : FractionalIdeal (IntegralOrder F)⁰ F)
    (hJ : ∀ x : F, x ∈ J ↔
      TranslationParameter (CuspSubgroup F (LatticeAutomorphisms F M) q σ) x) :
    L ≤ (J : Submodule (IntegralOrder F) F).toAddSubgroup ∧
      L.IsFiniteRelIndex (J : Submodule (IntegralOrder F) F).toAddSubgroup := by
  let f : Multiplicative F →* ProjectiveGroup F :=
    (MulAut.conj σ).toMonoidHom.comp translationHom
  have heL : L.toSubgroup = Γ.comap f := by
    ext x
    exact (hL (Multiplicative.toAdd x)).trans
      (cusp_translation_iff Γ q σ hσ (Multiplicative.toAdd x))
  have heJ : (J : Submodule (IntegralOrder F) F).toAddSubgroup.toSubgroup =
      (LatticeAutomorphisms F M).comap f := by
    ext x
    exact (hJ (Multiplicative.toAdd x)).trans
      (cusp_translation_iff (LatticeAutomorphisms F M) q σ hσ (Multiplicative.toAdd x))
  constructor
  · intro x hx
    apply (hJ x).mpr
    rw [cusp_translation_iff _ q σ hσ]
    apply hΓ
    exact (cusp_translation_iff Γ q σ hσ x).mp ((hL x).mp hx)
  · rw [AddSubgroup.isFiniteRelIndex_iff_relIndex_ne_zero,
      ← AddSubgroup.relIndex_toSubgroup, heL, heJ]
    exact Subgroup.isFiniteRelIndex_iff_relIndex_ne_zero.mp (hcomm.1.comap f)
end DedekindZetaZeroFree.KPCuspParabolicLattices.Translations

namespace DedekindZetaZeroFree.KPCuspParabolicLattices.Multipliers
variable {F : Type*} [Field F] [NumberField F]
local notation "R" => IntegralOrder F
def multiplier (M : Submodule R (Plane F)) (f : Module.End F (Plane F)) : Submodule R F where
  carrier := {x | ∀ m ∈ M, x • f m ∈ M}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy m hm; simpa [add_smul] using M.add_mem (hx m hm) (hy m hm)
  smul_mem' := by intro r x hx m hm; simpa [smul_assoc] using M.smul_mem r (hx m hm)
theorem multiplier_nonzero (M : Submodule R (Plane F)) (hM : FullLattice F M)
    (f : Module.End F (Plane F)) : multiplier M f ≠ ⊥ := by
  obtain ⟨s, hs⟩ := Module.Finite.iff_fg.mp hM.1
  have hm : ∀ m : ↥s, ∃ r : R, r ≠ 0 ∧ r • f (m : Plane F) ∈ M := by
    intro m
    obtain ⟨r, hr⟩ := multiple_mem_span_of_mem_localization_span
      (nonZeroDivisors R) F (M : Set (Plane F)) (f m)
      (by rw [hM.2]; trivial)
    rw [Submodule.span_eq] at hr
    exact ⟨r, nonZeroDivisors.ne_zero r.property, hr⟩
  choose r hr hrf using hm
  let p : R := ∏ m : ↥s, r m
  have hp : p ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun m _ => hr m)
  have hpM : algebraMap R F p ∈ multiplier M f := by
    intro m hm
    have ht : ∀ m ∈ s, p • f m ∈ M := by
      intro m hm
      let i : ↥s := ⟨m, hm⟩
      have he : p = (∏ j ∈ Finset.univ.erase i, r j) * r i :=
        (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).symm
      rw [he, mul_smul]
      exact M.smul_mem _ (hrf i)
    rw [← hs] at hm
    induction hm using Submodule.span_induction with
    | mem m hm => simpa only [algebraMap_smul] using ht m hm
    | zero => simp
    | add x y _ _ hx hy => simpa [map_add, smul_add] using M.add_mem hx hy
    | smul a x _ hx =>
      rw [f.map_smul_of_tower a x, smul_comm]
      exact M.smul_mem a hx
  intro hz
  rw [hz] at hpM
  have h0 : algebraMap R F p = 0 := hpM
  exact hp ((IsFractionRing.injective R F) (by simpa using h0))
theorem multiplier_fractional (M : Submodule R (Plane F)) (hM : FullLattice F M)
    (f : Module.End F (Plane F)) (hf : f ≠ 0) :
    IsFractional (nonZeroDivisors R) (multiplier M f) := by
  have hm : ∃ m ∈ M, f m ≠ 0 := by
    by_contra hn
    push Not at hn
    apply hf
    apply LinearMap.ext
    intro v
    change f v = 0
    have hv : v ∈ Submodule.span F (M : Set (Plane F)) := by rw [hM.2]; trivial
    induction hv using Submodule.span_induction with
    | mem m hm => exact hn m hm
    | zero => simp
    | add x y _ _ hx hy => simp [map_add, hx, hy]
    | smul a x _ hx => simp [map_smul, hx]
  obtain ⟨m, hm, hfm⟩ := hm
  obtain ⟨i, hi⟩ : ∃ i : Fin 2, f m i ≠ 0 := by
    by_contra hn
    push Not at hn
    exact hfm (funext hn)
  let ev : Plane F →ₗ[R] F := (LinearMap.proj i : Plane F →ₗ[F] F).restrictScalars R
  let I : FractionalIdeal (nonZeroDivisors R) F :=
    ⟨M.map ev, FractionalIdeal.isFractional_of_fg ((Module.Finite.iff_fg.mp hM.1).map ev)⟩
  apply FractionalIdeal.isFractional_of_le
    (J := FractionalIdeal.spanSingleton (nonZeroDivisors R) (f m i)⁻¹ * I)
  intro x hx
  apply FractionalIdeal.mem_singleton_mul.mpr
  refine ⟨x * f m i, ?_, ?_⟩
  · exact ⟨x • f m, hx m hm, rfl⟩
  · field_simp
theorem shear_preserves_iff (M : Submodule R (Plane F))
    (f : Module.End F (Plane F)) (hff : ∀ v, f (f v) = 0) (x : F) :
    (∀ v, v ∈ M ↔ v + x • f v ∈ M) ↔ x ∈ multiplier M f := by
  constructor
  · intro h v hv
    simpa using M.sub_mem ((h v).mp hv) hv
  · intro hx v
    constructor
    · intro hv
      exact M.add_mem hv (hx v hv)
    · intro hv
      have hm := hx (v + x • f v) hv
      have he : f (v + x • f v) = f v := by simp [map_add, map_smul, hff]
      rw [he] at hm
      simpa using M.sub_mem hv hm
end DedekindZetaZeroFree.KPCuspParabolicLattices.Multipliers

namespace DedekindZetaZeroFree.KPCuspParabolicLattices.LatticeConjugation
variable {F : Type*} [Field F] [NumberField F]
local notation "R" => IntegralOrder F
def matrixAut (M : Submodule R (Plane F)) : Subgroup (Matrix.GeneralLinearGroup (Fin 2) F) where
  carrier := {A | ∀ v, v ∈ M ↔ (A : Matrix (Fin 2) (Fin 2) F) *ᵥ v ∈ M}
  one_mem' := by simp
  mul_mem' := by
    intro A B hA hB v
    rw [Units.val_mul, ← Matrix.mulVec_mulVec]
    exact (hB v).trans (hA _)
  inv_mem' := by
    intro A hA v
    have h := hA ((↑A⁻¹ : Matrix (Fin 2) (Fin 2) F) *ᵥ v)
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.one_mulVec] at h
    exact h.symm
theorem latticeAut_eq (M : Submodule R (Plane F)) :
    LatticeAutomorphisms F M = (matrixAut M).map Matrix.ProjGenLinGroup.mk := by
  have he : {g : ProjectiveGroup F | ∃ A : Matrix.GeneralLinearGroup (Fin 2) F,
      Matrix.ProjGenLinGroup.mk A = g ∧ ∀ v, v ∈ M ↔ (A : Matrix (Fin 2) (Fin 2) F) *ᵥ v ∈ M} =
      ((matrixAut M).map Matrix.ProjGenLinGroup.mk : Set (ProjectiveGroup F)) := by
    ext g
    simp only [Set.mem_setOf_eq, Subgroup.mem_map]
    constructor
    · rintro ⟨A, rfl, hA⟩; exact ⟨A, hA, rfl⟩
    · rintro ⟨A, hA, rfl⟩; exact ⟨A, rfl, hA⟩
  unfold LatticeAutomorphisms
  rw [he, Subgroup.closure_eq]
theorem scalar_preserves (M : Submodule R (Plane F)) (u : Fˣ)
    (hu : u ∈ IntegralUnits F) (v : Plane F) : v ∈ M ↔ (u : F) • v ∈ M := by
  obtain ⟨r, hr⟩ := hu
  have he : (u : F) = algebraMap R F (r : R) := congrArg Units.val hr.symm
  have hei : (↑u⁻¹ : F) = algebraMap R F (↑r⁻¹ : R) := by
    have h := congrArg (fun z : Fˣ => (↑z⁻¹ : F)) hr.symm
    exact h
  constructor
  · intro hv
    rw [he, algebraMap_smul]
    exact M.smul_mem r hv
  · intro hv
    have hm := M.smul_mem (↑r⁻¹ : R) hv
    rw [← algebraMap_smul F, ← hei, smul_smul] at hm
    simpa using hm
theorem projective_preserves_of_eigen_one
    (M : Submodule R (Plane F)) (hM : FullLattice F M)
    (A : Matrix.GeneralLinearGroup (Fin 2) F)
    (hv : ∃ v : Plane F, v ≠ 0 ∧ (A : Matrix (Fin 2) (Fin 2) F) *ᵥ v = v) :
    Matrix.ProjGenLinGroup.mk A ∈ LatticeAutomorphisms F M ↔ A ∈ matrixAut M := by
  constructor
  · intro hA
    rw [latticeAut_eq, Subgroup.mem_map] at hA
    obtain ⟨C, hC, hp⟩ := hA
    obtain ⟨u, hu⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp hp.symm
    have hCv (v : Plane F) : (C : Matrix (Fin 2) (Fin 2) F) *ᵥ v =
        (u : F) • ((A : Matrix (Fin 2) (Fin 2) F) *ᵥ v) := by
      rw [← hu, Units.val_mul, ← Matrix.mulVec_mulVec]
      have hs : (↑(Matrix.GeneralLinearGroup.scalar (Fin 2) u) : Matrix (Fin 2) (Fin 2) F) *ᵥ v = (u : F) • v := by
        ext i
        simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.mulVec, dotProduct, Matrix.scalar, Matrix.diagonal]
      rw [hs, Matrix.mulVec_smul]
    have hui : u ∈ IntegralUnits F := by
      apply eigen_unit_integral_of_fullLattice M hM (Matrix.GeneralLinearGroup.toLin C).toLinearEquiv
      · exact hC
      · obtain ⟨v, hv0, hAv⟩ := hv
        apply Module.End.hasEigenvalue_of_hasEigenvector
        refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, hv0⟩
        change (C : Matrix (Fin 2) (Fin 2) F) *ᵥ v = (u : F) • v
        rw [hCv, hAv]
    intro v
    have hc := hC v
    rw [hCv, ← scalar_preserves M u hui] at hc
    exact hc
  · intro hA
    rw [latticeAut_eq, Subgroup.mem_map]
    exact ⟨A, hA, rfl⟩
end DedekindZetaZeroFree.KPCuspParabolicLattices.LatticeConjugation

namespace DedekindZetaZeroFree.KPCuspParabolicLattices.LatticeConjugation
variable {F : Type*} [Field F] [NumberField F]
local notation "R" => IntegralOrder F
open Translations Multipliers
def rootEnd : Module.End F (Plane F) := Matrix.mulVecLin !![0, 1; 0, 0]
def conjEnd (B : Matrix.GeneralLinearGroup (Fin 2) F) : Module.End F (Plane F) :=
  (Matrix.GeneralLinearGroup.toLin B : Module.End F (Plane F)).comp
    (rootEnd.comp (Matrix.GeneralLinearGroup.toLin B⁻¹ : Module.End F (Plane F)))
theorem rootEnd_formula (v : Plane F) : rootEnd v = ![v 1, 0] := by
  ext i
  fin_cases i <;> simp [rootEnd, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
theorem rootEnd_square (v : Plane F) : rootEnd (rootEnd v) = 0 := by
  simp [rootEnd_formula]
theorem inv_mulVec (B : Matrix.GeneralLinearGroup (Fin 2) F) (v : Plane F) :
    (↑B⁻¹ : Matrix (Fin 2) (Fin 2) F) *ᵥ ((↑B : Matrix (Fin 2) (Fin 2) F) *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
theorem mul_invVec (B : Matrix.GeneralLinearGroup (Fin 2) F) (v : Plane F) :
    (↑B : Matrix (Fin 2) (Fin 2) F) *ᵥ ((↑B⁻¹ : Matrix (Fin 2) (Fin 2) F) *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
theorem conjEnd_formula (B : Matrix.GeneralLinearGroup (Fin 2) F) (v : Plane F) :
    conjEnd B v = (↑B : Matrix (Fin 2) (Fin 2) F) *ᵥ rootEnd ((↑B⁻¹ : Matrix (Fin 2) (Fin 2) F) *ᵥ v) := rfl
theorem conjEnd_square (B : Matrix.GeneralLinearGroup (Fin 2) F) (v : Plane F) :
    conjEnd B (conjEnd B v) = 0 := by
  simp only [conjEnd_formula, inv_mulVec, rootEnd_square, Matrix.mulVec_zero]
theorem conjEnd_ne (B : Matrix.GeneralLinearGroup (Fin 2) F) : conjEnd B ≠ 0 := by
  intro hz
  have he := congrArg (fun f : Module.End F (Plane F) => f ((↑B : Matrix (Fin 2) (Fin 2) F) *ᵥ ![0, 1])) hz
  simp only [conjEnd_formula, inv_mulVec, rootEnd_formula, Matrix.cons_val_one,
    Matrix.cons_val_zero, LinearMap.zero_apply] at he
  have he' := congrArg (fun v => (↑B⁻¹ : Matrix (Fin 2) (Fin 2) F) *ᵥ v) he
  simp only [inv_mulVec, Matrix.mulVec_zero] at he'
  have h := congrFun he' 0
  simpa using h
theorem unipotent_vec (x : F) (v : Plane F) :
    (↑(unipotent x) : Matrix (Fin 2) (Fin 2) F) *ᵥ v = v + x • rootEnd v := by
  ext i
  fin_cases i <;> simp [rootEnd_formula, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
theorem conj_unipotent_vec (B : Matrix.GeneralLinearGroup (Fin 2) F) (x : F) (v : Plane F) :
    (↑(B * unipotent x * B⁻¹) : Matrix (Fin 2) (Fin 2) F) *ᵥ v = v + x • conjEnd B v := by
  rw [Units.val_mul, Units.val_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    unipotent_vec, Matrix.mulVec_add, Matrix.mulVec_smul, mul_invVec, conjEnd_formula]
theorem conj_unipotent_eigen (B : Matrix.GeneralLinearGroup (Fin 2) F) (x : F) :
    ∃ v : Plane F, v ≠ 0 ∧ (↑(B * unipotent x * B⁻¹) : Matrix (Fin 2) (Fin 2) F) *ᵥ v = v := by
  refine ⟨(↑B : Matrix (Fin 2) (Fin 2) F) *ᵥ ![1, 0], ?_, ?_⟩
  · intro hz
    have he := congrArg (fun v => (↑B⁻¹ : Matrix (Fin 2) (Fin 2) F) *ᵥ v) hz
    simp only [inv_mulVec, Matrix.mulVec_zero] at he
    have h := congrFun he 0
    simpa using h
  · rw [conj_unipotent_vec]
    have he : conjEnd B ((↑B : Matrix (Fin 2) (Fin 2) F) *ᵥ ![1, 0]) = 0 := by
      rw [conjEnd_formula, inv_mulVec, rootEnd_formula]
      change (↑B : Matrix (Fin 2) (Fin 2) F) *ᵥ (0 : Plane F) = 0
      exact Matrix.mulVec_zero _
    rw [he, smul_zero, add_zero]
theorem full_translation_ideal (M : Submodule R (Plane F)) (hM : FullLattice F M)
    (q : Projectivization F (Plane F)) (σ : ProjectiveGroup F)
    (hσ : σ • StandardCusp F = q) :
    ∃ J : FractionalIdeal R⁰ F, J ≠ 0 ∧ ∀ x : F,
      x ∈ J ↔ TranslationParameter (CuspSubgroup F (LatticeAutomorphisms F M) q σ) x := by
  obtain ⟨B, hB⟩ := Matrix.ProjGenLinGroup.mk_surjective σ
  let J : FractionalIdeal R⁰ F := ⟨multiplier M (conjEnd B), multiplier_fractional M hM _ (conjEnd_ne B)⟩
  refine ⟨J, ?_, ?_⟩
  · intro hz
    apply multiplier_nonzero M hM (conjEnd B)
    have he := congrArg (fun I : FractionalIdeal R⁰ F => (I : Submodule R F)) hz
    rw [FractionalIdeal.coe_zero] at he
    exact he
  · intro x
    rw [cusp_translation_iff _ _ _ hσ]
    change x ∈ multiplier M (conjEnd B) ↔ σ * Matrix.ProjGenLinGroup.mk (unipotent x) * σ⁻¹ ∈ LatticeAutomorphisms F M
    rw [← hB, ← map_inv, ← map_mul, ← map_mul]
    rw [projective_preserves_of_eigen_one M hM _ (conj_unipotent_eigen B x)]
    change x ∈ multiplier M (conjEnd B) ↔ ∀ v, v ∈ M ↔ _
    simp only [conj_unipotent_vec]
    exact (shear_preserves_iff M (conjEnd B) (conjEnd_square B) x).symm
end DedekindZetaZeroFree.KPCuspParabolicLattices.LatticeConjugation

namespace DedekindZetaZeroFree.KPCuspParabolicLattices

theorem translation_fractional_ideal
    (F : Type*) [Field F] [NumberField F]
    (M : Submodule (IntegralOrder F) (Plane F)) (hM : FullLattice F M)
    (Γ : Subgroup (ProjectiveGroup F))
    (hΓ : Γ ≤ LatticeAutomorphisms F M)
    (hcomm : Γ.Commensurable (LatticeAutomorphisms F M))
    (q : Projectivization F (Plane F))
    (σ : ProjectiveGroup F) (hσ : σ • StandardCusp F = q)
    (L : AddSubgroup F)
    (hL : ∀ x : F, x ∈ L ↔ TranslationParameter (CuspSubgroup F Γ q σ) x) :
    ∃ J : FractionalIdeal (IntegralOrder F)⁰ F,
      J ≠ 0 ∧ L ≤ (J : Submodule (IntegralOrder F) F).toAddSubgroup ∧
      L.IsFiniteRelIndex (J : Submodule (IntegralOrder F) F).toAddSubgroup := by
  obtain ⟨J, hJ, hm⟩ := LatticeConjugation.full_translation_ideal M hM q σ hσ
  obtain ⟨hle, hfinite⟩ := Translations.translation_finite_index_of_full_ideal M Γ hΓ hcomm q σ hσ L hL J hm
  exact ⟨J, hJ, hle, hfinite⟩

end DedekindZetaZeroFree.KPCuspParabolicLattices

end
end

section

noncomputable section
open scoped Classical nonZeroDivisors

namespace DedekindZetaZeroFree.KPCuspParabolicLattices

private theorem isZLattice_of_commensurable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L J : AddSubgroup V) (h : L.Commensurable J)
    [DiscreteTopology J.toIntSubmodule] [IsZLattice ℝ J.toIntSubmodule] :
    ∃ hd : DiscreteTopology L.toIntSubmodule, letI := hd; IsZLattice ℝ L.toIntSubmodule := by
  haveI : DiscreteTopology J := by
    change DiscreteTopology {x : V // x ∈ (J : Set V)}
    rw [← AddSubgroup.coe_toIntSubmodule]
    exact (inferInstance : DiscreteTopology J.toIntSubmodule)
  haveI : DiscreteTopology L := h.discreteTopology_iff.mpr inferInstance
  have hd : DiscreteTopology L.toIntSubmodule := by
    change DiscreteTopology {x : V // x ∈ (L.toIntSubmodule : Set V)}
    rw [AddSubgroup.coe_toIntSubmodule]
    exact (inferInstance : DiscreteTopology L)
  letI := hd
  refine ⟨hd, ?_⟩
  constructor
  apply top_unique
  rw [← IsZLattice.span_top (K := ℝ) (L := J.toIntSubmodule)]
  apply Submodule.span_le.mpr
  intro x hx
  change x ∈ J at hx
  obtain ⟨n, hn, _, hm⟩ := AddSubgroup.exists_nsmul_mem_of_relIndex_ne_zero
    h.1.relIndex_ne_zero hx
  have hs : (n : ℝ) • x ∈ Submodule.span ℝ (L.toIntSubmodule : Set V) := by
    rw [Nat.cast_smul_eq_nsmul]
    exact Submodule.subset_span hm.1
  have hh := (Submodule.span ℝ (L.toIntSubmodule : Set V)).smul_mem (n : ℝ)⁻¹ hs
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  rw [smul_smul, inv_mul_cancel₀ hn', one_smul] at hh
  exact hh

theorem finite_index_ideal_isZLattice
    (F : Type*) [Field F] [NumberField F]
    (J : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F) (hJ : J ≠ 0)
    (L : AddSubgroup F)
    (hL : L ≤ (J : Submodule (NumberField.RingOfIntegers F) F).toAddSubgroup)
    (hindex : L.IsFiniteRelIndex
      (J : Submodule (NumberField.RingOfIntegers F) F).toAddSubgroup) :
    ∃ hdisc : DiscreteTopology
        ((L.map (NumberField.mixedEmbedding F).toAddMonoidHom).toIntSubmodule),
      letI := hdisc
      IsZLattice ℝ ((L.map (NumberField.mixedEmbedding F).toAddMonoidHom).toIntSubmodule) := by
  let f := (NumberField.mixedEmbedding F).toAddMonoidHom
  let I : (FractionalIdeal (NumberField.RingOfIntegers F)⁰ F)ˣ := Units.mk0 J hJ
  have hI : (↑I : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F) = J := rfl
  let J' : AddSubgroup (NumberField.mixedEmbedding.mixedSpace F) :=
    (J : Submodule (NumberField.RingOfIntegers F) F).toAddSubgroup.map f

  have hcomm : (L.map f).Commensurable J' := by
    have hc : L.Commensurable (J : Submodule (NumberField.RingOfIntegers F) F).toAddSubgroup :=
      ⟨hindex, AddSubgroup.isFiniteRelIndex_of_le_right
        (H := (J : Submodule (NumberField.RingOfIntegers F) F).toAddSubgroup) (K := L)
        (L := (J : Submodule (NumberField.RingOfIntegers F) F).toAddSubgroup) hL⟩
    exact ⟨AddSubgroup.IsFiniteRelIndex.map f hc.1, AddSubgroup.IsFiniteRelIndex.map f hc.2⟩

  have hJ' : J'.toIntSubmodule = NumberField.mixedEmbedding.idealLattice F I := by
    ext x
    rw [NumberField.mixedEmbedding.mem_idealLattice, hI]
    constructor
    · intro hx
      change x ∈ J' at hx
      change x ∈ (J : Submodule (NumberField.RingOfIntegers F) F).toAddSubgroup.map f at hx
      rw [AddSubgroup.mem_map] at hx
      obtain ⟨y, hy, hyx⟩ := hx
      exact ⟨y, by simpa using hy, hyx⟩
    · rintro ⟨y, hy, rfl⟩
      change (NumberField.mixedEmbedding F) y ∈ J'
      change (NumberField.mixedEmbedding F) y ∈
        (J : Submodule (NumberField.RingOfIntegers F) F).toAddSubgroup.map f
      rw [AddSubgroup.mem_map]
      exact ⟨y, by simpa using hy, rfl⟩
  haveI hd : DiscreteTopology J'.toIntSubmodule := by
    rw [hJ']; infer_instance
  haveI hz : IsZLattice ℝ J'.toIntSubmodule :=
    { span_top := by
        have hset : (J'.toIntSubmodule : Set (NumberField.mixedEmbedding.mixedSpace F)) =
            (NumberField.mixedEmbedding.idealLattice F I :
              Set (NumberField.mixedEmbedding.mixedSpace F)) := by rw [hJ']
        rw [hset]
        exact (inferInstance : IsZLattice ℝ
          (NumberField.mixedEmbedding.idealLattice F I)).span_top }
  exact isZLattice_of_commensurable (L.map f) J' hcomm

end DedekindZetaZeroFree.KPCuspParabolicLattices

end
end

section

noncomputable section
open scoped Classical Matrix MatrixGroups LinearAlgebra.Projectivization nonZeroDivisors

namespace DedekindZetaZeroFree
namespace KPCuspArithmetic

variable (F : Type*) [Field F] [NumberField F]

abbrev Vec := Fin 2 → F

abbrev Cusp := Projectivization F (Vec F)
abbrev Order := NumberField.RingOfIntegers F

def IsRankTwoLattice (M : Submodule (Order F) (Vec F)) : Prop :=
  Module.Finite (Order F) M ∧ Submodule.span F (M : Set (Vec F)) = ⊤

def projectiveAutomorphisms (M : Submodule (Order F) (Vec F)) : Subgroup (PGL2 F) :=
  Subgroup.closure {g | ∃ A : Matrix.GeneralLinearGroup (Fin 2) F,
    Matrix.ProjGenLinGroup.mk A = g ∧
      ∀ v : Vec F, v ∈ M ↔ (A : Matrix (Fin 2) (Fin 2) F) *ᵥ v ∈ M}

def PreservesUpToHomothety (M : Submodule (Order F) (Vec F)) (g : PGL2 F) : Prop :=
  ∃ (A : Matrix.GeneralLinearGroup (Fin 2) F) (a : Fˣ),
    Matrix.ProjGenLinGroup.mk A = g ∧
    Set.image (fun v : Vec F => (A : Matrix (Fin 2) (Fin 2) F) *ᵥ v) (M : Set (Vec F)) =
      Set.image (fun v : Vec F => (a : F) • v) (M : Set (Vec F))

def infinity : Cusp F :=
  Projectivization.mk F ![1, 0] (by simp [Matrix.cons_val_zero])

def conjugatedStabilizer (Γ : Subgroup (PGL2 F)) (q : Cusp F) (σ : PGL2 F) :
    Subgroup (PGL2 F) :=
  (Γ ⊓ MulAction.stabilizer (PGL2 F) q).map (MulAut.conj σ⁻¹).toMonoidHom

def IsUpperTriangular (g : PGL2 F) : Prop :=
  ∃ A : Matrix.GeneralLinearGroup (Fin 2) F,
    Matrix.ProjGenLinGroup.mk A = g ∧ (A : Matrix (Fin 2) (Fin 2) F) 1 0 = 0

def rationalUnits : Subgroup Fˣ :=
  (Units.map (algebraMap (Order F) F).toMonoidHom).range

private def integralMatrixAutomorphisms (M : Submodule (Order F) (Vec F)) :
    Subgroup (Matrix.GeneralLinearGroup (Fin 2) F) where
  carrier := {A | ∀ v : Vec F, v ∈ M ↔ (A : Matrix (Fin 2) (Fin 2) F) *ᵥ v ∈ M}
  one_mem' := by simp
  mul_mem' := by
    intro A B hA hB v
    rw [Units.val_mul, ← Matrix.mulVec_mulVec]
    exact (hB v).trans (hA _)
  inv_mem' := by
    intro A hA v
    have h := hA ((↑A⁻¹ : Matrix (Fin 2) (Fin 2) F) *ᵥ v)
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.one_mulVec] at h
    exact h.symm

theorem mem_projectiveAutomorphisms_iff (M : Submodule (Order F) (Vec F)) (g : PGL2 F) :
    g ∈ projectiveAutomorphisms F M ↔
      ∃ A : Matrix.GeneralLinearGroup (Fin 2) F,
        Matrix.ProjGenLinGroup.mk A = g ∧
          ∀ v : Vec F, v ∈ M ↔ (A : Matrix (Fin 2) (Fin 2) F) *ᵥ v ∈ M := by
  have hset : {g : PGL2 F | ∃ A : Matrix.GeneralLinearGroup (Fin 2) F,
      Matrix.ProjGenLinGroup.mk A = g ∧
        ∀ v : Vec F, v ∈ M ↔ (A : Matrix (Fin 2) (Fin 2) F) *ᵥ v ∈ M} =
      ((integralMatrixAutomorphisms F M).map Matrix.ProjGenLinGroup.mk : Set (PGL2 F)) := by
    ext g
    simp only [Set.mem_setOf_eq, Subgroup.mem_map]
    constructor
    · rintro ⟨A, rfl, hA⟩; exact ⟨A, hA, rfl⟩
    · rintro ⟨A, hA, rfl⟩; exact ⟨A, rfl, hA⟩
  unfold projectiveAutomorphisms
  rw [hset, Subgroup.closure_eq]
  change g ∈ (((integralMatrixAutomorphisms F M).map Matrix.ProjGenLinGroup.mk) : Set (PGL2 F)) ↔ _
  rw [← hset]
  rfl

private theorem inv_mulVec_mulVec (A : Matrix.GeneralLinearGroup (Fin 2) F) (v : Vec F) :
    (↑A⁻¹ : Matrix (Fin 2) (Fin 2) F) *ᵥ ((↑A : Matrix (Fin 2) (Fin 2) F) *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    Matrix.one_mulVec]

private theorem scalar_mulVec (a : Fˣ) (v : Vec F) :
    (↑(Matrix.GeneralLinearGroup.scalar (Fin 2) a) : Matrix (Fin 2) (Fin 2) F) *ᵥ v = (a : F) • v := by
  ext i
  simp [Matrix.mulVec, dotProduct, Matrix.scalar, Matrix.diagonal, Pi.smul_apply]

theorem preservesUpToHomothety_iff_mem_projectiveAutomorphisms
    (M : Submodule (Order F) (Vec F)) (g : PGL2 F) :
    PreservesUpToHomothety F M g ↔ g ∈ projectiveAutomorphisms F M := by
  rw [mem_projectiveAutomorphisms_iff]
  constructor
  · rintro ⟨A, a, hA, him⟩
    let B := Matrix.GeneralLinearGroup.scalar (Fin 2) a⁻¹ * A
    have hBv (v : Vec F) : (↑B : Matrix (Fin 2) (Fin 2) F) *ᵥ v =
        ((a⁻¹ : Fˣ) : F) • ((↑A : Matrix (Fin 2) (Fin 2) F) *ᵥ v) := by
      rw [Units.val_mul, ← Matrix.mulVec_mulVec, scalar_mulVec]
    refine ⟨B, ?_, ?_⟩
    · simp [B, map_mul, hA]
    · intro v
      constructor
      · intro hv
        have hm : (↑A : Matrix (Fin 2) (Fin 2) F) *ᵥ v ∈
            Set.image (fun v : Vec F => (a : F) • v) (M : Set (Vec F)) := by
          rw [← him]; exact ⟨v, hv, rfl⟩
        obtain ⟨w, hw, he⟩ := hm
        rw [hBv, ← he, smul_smul, Units.inv_mul, one_smul]
        exact hw
      · intro hv
        have hm : (↑A : Matrix (Fin 2) (Fin 2) F) *ᵥ v ∈
            Set.image (fun v : Vec F => (a : F) • v) (M : Set (Vec F)) := by
          refine ⟨(↑B : Matrix (Fin 2) (Fin 2) F) *ᵥ v, hv, ?_⟩
          change (a : F) • ((↑B : Matrix (Fin 2) (Fin 2) F) *ᵥ v) = _
          rw [hBv, smul_smul, Units.mul_inv, one_smul]
        rw [← him] at hm
        obtain ⟨w, hw, he⟩ := hm
        have he' := congrArg (fun z => (↑A⁻¹ : Matrix (Fin 2) (Fin 2) F) *ᵥ z) he
        rw [inv_mulVec_mulVec, inv_mulVec_mulVec] at he'
        exact he' ▸ hw
  · rintro ⟨A, hA, hp⟩
    refine ⟨A, 1, hA, ?_⟩
    simp only [Units.val_one, one_smul, Set.image_id']
    apply Set.Subset.antisymm
    · rintro _ ⟨v, hv, rfl⟩; exact (hp v).mp hv
    · intro v hv
      refine ⟨(↑A⁻¹ : Matrix (Fin 2) (Fin 2) F) *ᵥ v, ?_, ?_⟩
      · apply (hp _).mpr
        simpa [Matrix.mulVec_mulVec, ← Units.val_mul] using hv
      · simp [Matrix.mulVec_mulVec, ← Units.val_mul]

theorem subgroup_le_projectiveAutomorphisms
    (M : Submodule (Order F) (Vec F)) (Γ : Subgroup (PGL2 F))
    (hΓ : ∀ g ∈ Γ, PreservesUpToHomothety F M g) :
    Γ ≤ projectiveAutomorphisms F M := by
  intro g hg
  exact (preservesUpToHomothety_iff_mem_projectiveAutomorphisms F M g).mp (hΓ g hg)

def rationalMatrixLinearEquiv (A : Matrix.GeneralLinearGroup (Fin 2) F) :
    Vec F ≃ₗ[Order F] Vec F :=
  (Matrix.GeneralLinearGroup.toLin A).toLinearEquiv.restrictScalars (Order F)

private theorem gl_mulVec_mul (A B : Matrix.GeneralLinearGroup (Fin 2) F) (v : Vec F) :
    (↑(A * B) : Matrix (Fin 2) (Fin 2) F) *ᵥ v =
      (↑A : Matrix (Fin 2) (Fin 2) F) *ᵥ ((↑B : Matrix (Fin 2) (Fin 2) F) *ᵥ v) := by
  rw [Units.val_mul, Matrix.mulVec_mulVec]

private theorem gl_inv_mulVec (A : Matrix.GeneralLinearGroup (Fin 2) F) (v : Vec F) :
    (↑A⁻¹ : Matrix (Fin 2) (Fin 2) F) *ᵥ ((↑A : Matrix (Fin 2) (Fin 2) F) *ᵥ v) = v := by
  rw [← gl_mulVec_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]

theorem projectiveAutomorphisms_conjugate
    (M : Submodule (Order F) (Vec F)) (A : Matrix.GeneralLinearGroup (Fin 2) F) :
    (projectiveAutomorphisms F M).map
        (MulAut.conj (Matrix.ProjGenLinGroup.mk A)).toMonoidHom =
      projectiveAutomorphisms F (M.map (rationalMatrixLinearEquiv F A).toLinearMap) := by
  ext g
  constructor
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨B, hB, hp⟩ := (mem_projectiveAutomorphisms_iff F M k).mp hk
    rw [mem_projectiveAutomorphisms_iff]
    refine ⟨A * B * A⁻¹, ?_, ?_⟩
    · simp [map_mul, map_inv, hB, MulAut.conj_apply]
    · intro v
      have hmem (v : Vec F) : v ∈ M.map (rationalMatrixLinearEquiv F A).toLinearMap ↔
          (↑A⁻¹ : Matrix (Fin 2) (Fin 2) F) *ᵥ v ∈ M := by
        constructor
        · rintro ⟨w, hw, rfl⟩
          change (↑A⁻¹ : Matrix (Fin 2) (Fin 2) F) *ᵥ ((↑A : Matrix (Fin 2) (Fin 2) F) *ᵥ w) ∈ M
          rw [gl_inv_mulVec]
          exact hw
        · intro hv
          refine ⟨(↑A⁻¹ : Matrix (Fin 2) (Fin 2) F) *ᵥ v, hv, ?_⟩
          change (↑A : Matrix (Fin 2) (Fin 2) F) *ᵥ ((↑A⁻¹ : Matrix (Fin 2) (Fin 2) F) *ᵥ v) = v
          simpa using gl_inv_mulVec F A⁻¹ v
      rw [hmem, hmem, gl_mulVec_mul, gl_mulVec_mul, gl_inv_mulVec]
      exact hp _
  · intro hg
    obtain ⟨B, hB, hp⟩ := (mem_projectiveAutomorphisms_iff F _ g).mp hg
    apply Subgroup.mem_map.mpr
    refine ⟨Matrix.ProjGenLinGroup.mk (A⁻¹ * B * A), ?_, ?_⟩
    · rw [mem_projectiveAutomorphisms_iff]
      refine ⟨A⁻¹ * B * A, rfl, ?_⟩
      intro v
      have hmem (w : Vec F) : (↑A : Matrix (Fin 2) (Fin 2) F) *ᵥ w ∈
          M.map (rationalMatrixLinearEquiv F A).toLinearMap ↔ w ∈ M := by
        constructor
        · rintro ⟨z, hz, he⟩
          have he' := congrArg (fun t => (↑A⁻¹ : Matrix (Fin 2) (Fin 2) F) *ᵥ t) he
          change (↑A⁻¹ : Matrix (Fin 2) (Fin 2) F) *ᵥ ((↑A : Matrix (Fin 2) (Fin 2) F) *ᵥ z) =
            (↑A⁻¹ : Matrix (Fin 2) (Fin 2) F) *ᵥ ((↑A : Matrix (Fin 2) (Fin 2) F) *ᵥ w) at he'
          rw [gl_inv_mulVec, gl_inv_mulVec] at he'
          exact he' ▸ hz
        · intro hw; exact ⟨w, hw, rfl⟩
      rw [← hmem v, ← hmem ((↑(A⁻¹ * B * A) : Matrix (Fin 2) (Fin 2) F) *ᵥ v)]
      rw [gl_mulVec_mul, gl_mulVec_mul]
      have hinv (w : Vec F) : (↑A : Matrix (Fin 2) (Fin 2) F) *ᵥ
          ((↑A⁻¹ : Matrix (Fin 2) (Fin 2) F) *ᵥ w) = w := by
        simpa using gl_inv_mulVec F A⁻¹ w
      rw [hinv]
      exact hp _
    · simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply]
      simp only [map_mul, map_inv]
      simp [mul_assoc, hB]

theorem isRankTwoLattice_map (M : Submodule (Order F) (Vec F))
    (hM : IsRankTwoLattice F M) (A : Matrix.GeneralLinearGroup (Fin 2) F) :
    IsRankTwoLattice F (M.map (rationalMatrixLinearEquiv F A).toLinearMap) := by
  constructor
  · letI := hM.1
    exact Module.Finite.of_surjective _
      ((rationalMatrixLinearEquiv F A).toLinearMap.submoduleMap_surjective M)
  · have hmap : Submodule.span F (M.map (rationalMatrixLinearEquiv F A).toLinearMap : Set (Vec F)) =
        (Submodule.span F (M : Set (Vec F))).map
          (Matrix.GeneralLinearGroup.toLin A).toLinearEquiv.toLinearMap := by
      rw [Submodule.map_span]
      rfl
    rw [hmap, hM.2]
    rw [Submodule.map_top]
    exact LinearMap.range_eq_top.mpr (Matrix.GeneralLinearGroup.toLin A).toLinearEquiv.surjective

 theorem fixes_infinity_upper (g : PGL2 F) (hg : g • infinity F = infinity F) :
    IsUpperTriangular F g := by
  obtain ⟨A, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective g
  refine ⟨A, rfl, ?_⟩
  unfold infinity at hg
  rw [Projectivization.PGL.mk_smul_mk, Projectivization.mk_eq_mk_iff] at hg
  obtain ⟨a, ha⟩ := hg
  have h := congrFun ha 1
  have hzero : (a • ![1, 0]) 1 = (0 : F) := by simp
  rw [hzero] at h
  change 0 = ((A : Matrix (Fin 2) (Fin 2) F) *ᵥ ![1, 0]) 1 at h
  simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h.symm
private theorem conjugated_upper (Γ : Subgroup (PGL2 F)) (q : Cusp F) (σ : PGL2 F)
    (hσ : σ • infinity F = q) :
    ∀ g ∈ conjugatedStabilizer F Γ q σ, IsUpperTriangular F g := by
  intro g hg
  obtain ⟨k, hk, rfl⟩ := Subgroup.mem_map.mp hg
  apply fixes_infinity_upper
  have hkq : k • q = q := hk.2
  simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply, inv_inv]
  change (σ⁻¹ * k * σ) • infinity F = infinity F
  rw [mul_smul, mul_smul, hσ, hkq, ← hσ, inv_smul_smul]

end KPCuspArithmetic

theorem kp_cusp_arithmetic_parabolic_stabilizers
    (F : Type*) [Field F] [NumberField F]
    (M : Submodule (KPCuspArithmetic.Order F) (KPCuspArithmetic.Vec F))
    (hM : KPCuspArithmetic.IsRankTwoLattice F M)
    (Γ : Subgroup (KPCuspArithmetic.PGL2 F))
    (hΓ : ∀ g ∈ Γ, KPCuspArithmetic.PreservesUpToHomothety F M g)
    (hcomm : Γ.Commensurable (KPCuspArithmetic.projectiveAutomorphisms F M))
    (q : KPCuspArithmetic.Cusp F)
    (σ : KPCuspArithmetic.PGL2 F) (hσ : σ • KPCuspArithmetic.infinity F = q) :
    let S := KPCuspArithmetic.conjugatedStabilizer F Γ q σ
    (∀ g ∈ S, KPCuspArithmetic.IsUpperTriangular F g) ∧
    ∃ (J : FractionalIdeal (KPCuspArithmetic.Order F)⁰ F) (L : AddSubgroup F)
      (E : Subgroup Fˣ) (ι : Multiplicative L →* S) (ρ : S →* E),
      J ≠ 0 ∧
      L ≤ (J : Submodule (KPCuspArithmetic.Order F) F).toAddSubgroup ∧
      L.IsFiniteRelIndex (J : Submodule (KPCuspArithmetic.Order F) F).toAddSubgroup ∧
      (∃ hdisc : DiscreteTopology ((L.map (NumberField.mixedEmbedding F).toAddMonoidHom).toIntSubmodule),
        letI := hdisc
        IsZLattice ℝ ((L.map (NumberField.mixedEmbedding F).toAddMonoidHom).toIntSubmodule)) ∧
      E ≤ KPCuspArithmetic.rationalUnits F ∧
      (E.subgroupOf (KPCuspArithmetic.rationalUnits F)).FiniteIndex ∧
      Function.Injective ι ∧ Function.Surjective ρ ∧ ι.range = ρ.ker ∧
      (∀ x : L, ∀ A : Matrix.GeneralLinearGroup (Fin 2) F,
        Matrix.ProjGenLinGroup.mk A = (ι (Multiplicative.ofAdd x) : KPCuspArithmetic.PGL2 F) →
        (A : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 ∧
        (A : Matrix (Fin 2) (Fin 2) F) 0 0 = (A : Matrix (Fin 2) (Fin 2) F) 1 1 ∧
        (A : Matrix (Fin 2) (Fin 2) F) 0 1 = (x : F) * (A : Matrix (Fin 2) (Fin 2) F) 0 0) ∧
      (∀ g : S, ∀ A : Matrix.GeneralLinearGroup (Fin 2) F,
        Matrix.ProjGenLinGroup.mk A = (g : KPCuspArithmetic.PGL2 F) →
        (A : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 →
        (A : Matrix (Fin 2) (Fin 2) F) 0 0 = ((ρ g : Fˣ) : F) *
          (A : Matrix (Fin 2) (Fin 2) F) 1 1) := by
  let S := KPCuspArithmetic.conjugatedStabilizer F Γ q σ
  have hS : ∀ g ∈ S, KPCuspArithmetic.IsUpperTriangular F g :=
    KPCuspArithmetic.conjugated_upper F Γ q σ hσ
  refine ⟨hS, ?_⟩
  obtain ⟨L, E, ι, ρ, hL, hE, hι, hρ, hexact, htranslation, hratio⟩ :=
    KPCuspParabolicLattices.parabolic_exact_sequence S hS
  have hΓle := KPCuspArithmetic.subgroup_le_projectiveAutomorphisms F M Γ hΓ
  obtain ⟨J, hJ, hLle, hLindex⟩ :=
    KPCuspParabolicLattices.translation_fractional_ideal F M hM Γ hΓle hcomm q σ hσ L hL
  have hunit :=
    KPCuspParabolicLattices.ratio_integral_units F M hM Γ hΓle hcomm q σ hσ E hE
  have hlattice :=
    KPCuspParabolicLattices.finite_index_ideal_isZLattice F J hJ L hLle hLindex
  exact ⟨J, L, E, ι, ρ, hJ, hLle, hLindex, hlattice, hunit.1, hunit.2,
    hι, hρ, hexact, htranslation, hratio⟩

end DedekindZetaZeroFree

end
end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Ideals.FractionalResidues.CoprimeGeneratorLifts
section






namespace DedekindZetaZeroFree.Hecke

noncomputable section

open scoped nonZeroDivisors

variable {R K : Type*} [CommRing R] [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K]

def fractionalResidueLiftIdeal (I : FractionalIdeal R⁰ K) (β : K) :
    FractionalIdeal R⁰ K :=
  FractionalIdeal.spanSingleton R⁰ β * I⁻¹

theorem fractionalResidueGenerator_lift_properties (m : Ideal R)
    (I : FractionalIdeal R⁰ K) (hm : m ≠ ⊥) (hm1 : m ≠ ⊤) (hI : I ≠ 0)
    (z : fractionalResidueModule m I)
    (hz : Function.Surjective (fun k : R ⧸ m => k • z))
    (β : K) (hβ : β ∈ I)
    (hlift : Submodule.Quotient.mk (p := fractionalResidueDenominator m I)
      ⟨β, hβ⟩ = z) :
    β ≠ 0 ∧
      (m : FractionalIdeal R⁰ K) * I + FractionalIdeal.spanSingleton R⁰ β = I ∧
      fractionalResidueLiftIdeal I β ≠ 0 ∧
      fractionalResidueLiftIdeal I β ≤ 1 ∧
      (m : FractionalIdeal R⁰ K) + fractionalResidueLiftIdeal I β = 1 := by
  have hspan : FractionalIdeal.spanSingleton R⁰ β ≤ I :=
    FractionalIdeal.spanSingleton_le_iff_mem.mpr hβ
  have heq : (m : FractionalIdeal R⁰ K) * I +
      FractionalIdeal.spanSingleton R⁰ β = I := by
    apply le_antisymm
    · exact add_le (fractionalResidue_mul_le m I) hspan
    · intro x hx
      obtain ⟨k, hk⟩ := hz (Submodule.Quotient.mk
        (p := fractionalResidueDenominator m I) ⟨x, hx⟩)
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective k
      dsimp only at hk
      rw [← hlift, fractionalResidueModule_mk_smul_mk] at hk
      have hd := (Submodule.Quotient.eq (fractionalResidueDenominator m I)).mp hk.symm
      have hd' : x - r • β ∈ (m : FractionalIdeal R⁰ K) * I := hd
      apply (FractionalIdeal.mem_add _ _ _).mpr
      exact ⟨x - r • β, hd', r • β,
        (FractionalIdeal.mem_spanSingleton R⁰).mpr ⟨r, rfl⟩, sub_add_cancel _ _⟩
  have hsum : (m : FractionalIdeal R⁰ K) + fractionalResidueLiftIdeal I β = 1 := by
    have h := congrArg (fun J : FractionalIdeal R⁰ K => J * I⁻¹) heq
    simpa [add_mul, mul_assoc, mul_inv_cancel₀ hI, fractionalResidueLiftIdeal] using h
  have hne : β ≠ 0 := by
    intro hzero
    have hm' : (m : FractionalIdeal R⁰ K) = 1 := by
      simpa [fractionalResidueLiftIdeal, hzero] using hsum
    apply hm1
    apply FractionalIdeal.coeIdeal_injective (K := K)
    simpa using hm'
  refine ⟨hne, heq, ?_, ?_, hsum⟩
  · exact mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hne) (inv_ne_zero hI)
  · change FractionalIdeal.spanSingleton R⁰ β * I⁻¹ ≤ 1
    calc
      FractionalIdeal.spanSingleton R⁰ β * I⁻¹ ≤ I * I⁻¹ := mul_le_mul_of_nonneg_right hspan (FractionalIdeal.zero_le _)
      _ = 1 := mul_inv_cancel₀ hI

theorem fractionalResidueGenerator_lift_coprime_ideal (m : Ideal R)
    (I : FractionalIdeal R⁰ K) (hm : m ≠ ⊥) (hm1 : m ≠ ⊤) (hI : I ≠ 0)
    (z : fractionalResidueModule m I)
    (hz : Function.Surjective (fun k : R ⧸ m => k • z))
    (β : K) (hβ : β ∈ I)
    (hlift : Submodule.Quotient.mk (p := fractionalResidueDenominator m I)
      ⟨β, hβ⟩ = z) :
    ∃ b : Ideal R,
      (b : FractionalIdeal R⁰ K) = fractionalResidueLiftIdeal I β ∧
      b ≠ ⊥ ∧ m ⊔ b = ⊤ ∧
      FractionalIdeal.spanSingleton R⁰ β = (b : FractionalIdeal R⁰ K) * I := by
  obtain ⟨_, _, hbne, hble, hsum⟩ :=
    fractionalResidueGenerator_lift_properties m I hm hm1 hI z hz β hβ hlift
  obtain ⟨b, hb⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp hble
  refine ⟨b, hb, ?_, ?_, ?_⟩
  · intro hzero
    apply hbne
    rw [← hb, hzero, FractionalIdeal.coeIdeal_bot]
  · apply FractionalIdeal.coeIdeal_injective (K := K)
    simpa only [FractionalIdeal.coeIdeal_sup, FractionalIdeal.coeIdeal_top, hb] using hsum
  · rw [hb, fractionalResidueLiftIdeal, mul_assoc, inv_mul_cancel₀ hI, mul_one]

end

end DedekindZetaZeroFree.Hecke

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Ideals.FractionalResidues.RankOne
section






namespace DedekindZetaZeroFree.Hecke

noncomputable section

open scoped nonZeroDivisors

variable {R K : Type*} [CommRing R] [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K]

def oneEquiv : R ≃ₗ[R] ((1 : FractionalIdeal R⁰ K) : Submodule R K) :=
  LinearEquiv.ofBijective
    ((Algebra.linearMap R K).codRestrict _ (fun r =>
      (FractionalIdeal.mem_one_iff R⁰).mpr ⟨r, rfl⟩)) (by
      constructor
      · intro x y h
        exact IsFractionRing.injective R K (congrArg Subtype.val h)
      · intro x
        obtain ⟨r, hr⟩ := (FractionalIdeal.mem_one_iff R⁰).mp x.property
        exact ⟨r, Subtype.ext hr⟩)

theorem oneEquiv_map (m : Ideal R) :
    Submodule.map (oneEquiv (R := R) (K := K)).toLinearMap (m : Submodule R R) =
      fractionalResidueDenominator m (1 : FractionalIdeal R⁰ K) := by
  ext x
  constructor
  · rintro ⟨r, hr, rfl⟩
    change algebraMap R K r ∈ (((m : FractionalIdeal R⁰ K) * 1) : FractionalIdeal R⁰ K)
    simpa using (FractionalIdeal.mem_coeIdeal_of_mem R⁰ hr : algebraMap R K r ∈ (m : FractionalIdeal R⁰ K))
  · intro hx
    change (x : K) ∈ (((m : FractionalIdeal R⁰ K) * 1) : FractionalIdeal R⁰ K) at hx
    rw [mul_one] at hx
    obtain ⟨r, hr, he⟩ := (FractionalIdeal.mem_coeIdeal R⁰).mp hx
    exact ⟨r, hr, Subtype.ext he⟩

def rankEquivR (m : Ideal R) (I : FractionalIdeal R⁰ K)
    (hm : m ≠ ⊥) (hI : I ≠ 0) : (R ⧸ m) ≃ₗ[R] fractionalResidueModule m I := by
  let e := Submodule.Quotient.equiv m (fractionalResidueDenominator m (1 : FractionalIdeal R⁰ K))
    (oneEquiv (R := R) (K := K)) (oneEquiv_map m)
  let e' : fractionalResidueModule m (1 : FractionalIdeal R⁰ K) ≃ₗ[R]
      fractionalResidueModule m I := by
    unfold fractionalResidueModule fractionalResidueDenominator
    rw [mul_one]
    exact (FractionalIdeal.quotientEquiv 1 m I (m * I)
        (by simp [mul_comm]) FractionalIdeal.coeIdeal_le_one
        (fractionalResidue_mul_le m I)
        (mul_ne_zero (fun h => hm (FractionalIdeal.coeIdeal_eq_zero.mp h)) hI) one_ne_zero)
  exact e.trans e'

theorem residue_smul (m : Ideal R) (I : FractionalIdeal R⁰ K)
    (r : R) (x : fractionalResidueModule m I) :
    Ideal.Quotient.mk m r • x = r • x := by
  induction x using Submodule.Quotient.induction_on
  rename_i x
  rw [fractionalResidueModule_mk_smul_mk, Submodule.Quotient.mk_smul]

noncomputable def fractionalResidueEquiv (m : Ideal R) (I : FractionalIdeal R⁰ K)
    (hm : m ≠ ⊥) (hI : I ≠ 0) :
    (R ⧸ m) ≃ₗ[R ⧸ m] fractionalResidueModule m I := by
  let e := rankEquivR m I hm hI
  refine LinearEquiv.ofBijective
    { toFun := e
      map_add' := e.map_add
      map_smul' := ?_ } e.bijective
  intro q x
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
  change e ((Ideal.Quotient.mk m) r • x) = (Ideal.Quotient.mk m) r • e x
  rw [residue_smul]
  rw [← e.map_smul]
  congr 1

end

end DedekindZetaZeroFree.Hecke

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Characters.RationalTracePhase
section






noncomputable section

namespace DedekindZetaZeroFree.Hecke

def rationalTracePhase : AddChar ℚ ℂ where
  toFun q := Complex.exp ((2 * (Real.pi : ℂ) * Complex.I) * (q : ℂ))
  map_zero_eq_one' := by simp
  map_add_eq_mul' := by
    intro q r
    simp only [Rat.cast_add, mul_add, Complex.exp_add]

@[simp] theorem rationalTracePhase_apply (q : ℚ) :
    rationalTracePhase q = Complex.exp ((2 * (Real.pi : ℂ) * Complex.I) * (q : ℂ)) :=
  rfl

theorem rationalTracePhase_apply_real (q : ℚ) :
    rationalTracePhase q =
      Complex.exp ((2 * (Real.pi : ℂ) * Complex.I) * ((q : ℝ) : ℂ)) := by
  simp

theorem rationalTracePhase_eq_one_iff (q : ℚ) :
    rationalTracePhase q = 1 ↔ ∃ n : ℤ, (n : ℚ) = q := by
  rw [rationalTracePhase_apply, Complex.exp_eq_one_iff]
  have hc : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
      Complex.I_ne_zero
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h : (q : ℂ) = (n : ℂ) := by
      apply mul_left_cancel₀ hc
      simpa only [mul_comm] using hn
    exact_mod_cast h.symm
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h : (n : ℂ) = (q : ℂ) := by exact_mod_cast hn
    rw [← h, mul_comm]

@[simp] theorem norm_rationalTracePhase (q : ℚ) :
    ‖rationalTracePhase q‖ = 1 := by
  rw [rationalTracePhase_apply, Complex.norm_exp]
  simp

theorem rationalTracePhase_ne_zero (q : ℚ) :
    rationalTracePhase q ≠ 0 := by
  exact Complex.exp_ne_zero _

end DedekindZetaZeroFree.Hecke

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Ideals.SSupportedDenominators
section







noncomputable section

namespace DedekindZetaZeroFree

open NumberField IsDedekindDomain
open scoped nonZeroDivisors

private theorem denominator_prime_generator
    (F : Type*) [Field F] [NumberField F]
    (v : HeightOneSpectrum (RingOfIntegers F)) :
    ∃ d : RingOfIntegers F, d ≠ 0 ∧
      Ideal.span ({d} : Set (RingOfIntegers F)) =
        v.asIdeal ^ Fintype.card (ClassGroup (RingOfIntegers F)) := by
  let h := Fintype.card (ClassGroup (RingOfIntegers F))
  have hn : v.asIdeal ^ h ≠ 0 := pow_ne_zero _ v.prime.ne_zero
  have hp : (v.asIdeal ^ h).IsPrincipal := by
    apply (ClassGroup.mk0_eq_one_iff (mem_nonZeroDivisors_of_ne_zero hn)).mp
    have hmem : v.asIdeal ∈ (Ideal (RingOfIntegers F))⁰ :=
      mem_nonZeroDivisors_of_ne_zero v.prime.ne_zero
    rw [← SubmonoidClass.mk_pow v.asIdeal hmem, map_pow]
    exact pow_card_eq_one
  obtain ⟨d, hd⟩ := (Submodule.isPrincipal_iff _).mp hp
  refine ⟨d, ?_, hd.symm⟩
  intro hz
  simp [hz] at hd
  exact hn hd

private theorem denominator_prime_order
    {F : Type*} [Field F] [NumberField F]
    (v w : HeightOneSpectrum (RingOfIntegers F)) (h : ℕ) [DecidableEq (HeightOneSpectrum (RingOfIntegers F))] :
    multiplicity w.asIdeal (v.asIdeal ^ h) = if w = v then h else 0 := by
  classical
  split_ifs with hw
  · subst w
    exact multiplicity_pow_self_of_prime v.prime h
  · apply multiplicity_eq_zero_of_not_dvd
    intro hd
    have he : w.asIdeal = v.asIdeal := associated_iff_eq.mp
      ((w.irreducible.dvd_irreducible_iff_associated v.irreducible).mp
        (w.prime.dvd_of_dvd_pow hd))
    exact hw (HeightOneSpectrum.asIdeal_injective he)

private theorem denominator_product_order
    {F : Type*} [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F)))
    (a : HeightOneSpectrum (RingOfIntegers F) → RingOfIntegers F)
    (ha : ∀ v, a v ≠ 0) (w : HeightOneSpectrum (RingOfIntegers F)) :
    multiplicity w.asIdeal (Ideal.span ({∏ v ∈ S, a v} : Set (RingOfIntegers F))) =
      ∑ v ∈ S, multiplicity w.asIdeal (Ideal.span ({a v} : Set (RingOfIntegers F))) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (multiplicity_one_right (a := w.asIdeal))
  | @insert v S hv ih =>
    rw [Finset.prod_insert hv, ← Ideal.span_singleton_mul_span_singleton,
      multiplicity_mul w.prime, Finset.sum_insert hv, ih]
    apply FiniteMultiplicity.of_prime_left w.prime
    rw [Ideal.span_singleton_mul_span_singleton]
    exact fun hz => (mul_ne_zero (ha v) (Finset.prod_ne_zero_iff.mpr fun x _ => ha x))
      (Ideal.span_singleton_eq_bot.mp hz)

private theorem denominator_clears
    {F : Type*} [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F)))
    (d : RingOfIntegers F) (hd : d ≠ 0)
    (hp : ∀ v ∈ S, 0 < multiplicity v.asIdeal (Ideal.span ({d} : Set (RingOfIntegers F))))
    (b : (v : S) → v.val.adicCompletion F) (k : S → ℤ) :
    ∃ t : ℕ, ∀ v : S,
      (algebraMap F (v.val.adicCompletion F) (d : F)) ^ t * b v ∈
        v.val.adicCompletionIntegers F ∧
      0 ≤ k v + (t : ℤ) *
        (multiplicity v.val.asIdeal (Ideal.span ({d} : Set (RingOfIntegers F))) : ℤ) := by
  classical
  let bound : S → ℕ := fun v => (Valued.v (b v)).log.natAbs + (k v).natAbs
  let t := ∑ v : S, bound v
  refine ⟨t, fun v => ?_⟩
  have hbt : bound v ≤ t := Finset.single_le_sum (fun i _ => Nat.zero_le (bound i))
    (Finset.mem_univ v)
  have hlog : (Valued.v (b v)).log ≤ (t : ℤ) :=
    Int.le_natAbs.trans (by exact_mod_cast (Nat.le_add_right _ _).trans hbt)
  have hk : -(k v) ≤ (t : ℤ) := by
    have habs : (k v).natAbs ≤ t := (Nat.le_add_left _ _).trans hbt
    have hneg : -(k v) ≤ ((k v).natAbs : ℤ) := by
      simpa using (Int.le_natAbs (a := -(k v)))
    exact hneg.trans (by exact_mod_cast habs)
  have hm : (1 : ℤ) ≤ multiplicity v.val.asIdeal (Ideal.span ({d} : Set (RingOfIntegers F))) :=
    by exact_mod_cast hp v.val v.property
  have ht : (0 : ℤ) ≤ t := Nat.cast_nonneg _
  have htm : (t : ℤ) ≤ (t : ℤ) *
      (multiplicity v.val.asIdeal (Ideal.span ({d} : Set (RingOfIntegers F))) : ℤ) := by
    nlinarith
  refine ⟨?_, by omega⟩
  rw [HeightOneSpectrum.mem_adicCompletionIntegers]
  by_cases hb : b v = 0
  · simp [hb]
  have hvd : Valued.v (algebraMap F (v.val.adicCompletion F) (d : F)) =
      WithZero.exp (-(multiplicity v.val.asIdeal (Ideal.span ({d} : Set (RingOfIntegers F))) : ℤ)) := by
    rw [HeightOneSpectrum.algebraMap_adicCompletion]
    change Valued.v (d : v.val.adicCompletion F) = _
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    exact (v.val.valuation_of_algebraMap d).trans
      (v.val.intValuation_eq_exp_neg_multiplicity hd)
  have hbval : Valued.v (b v) ≠ 0 := (Valued.v.ne_zero_iff).mpr hb
  rw [map_mul, map_pow, hvd, ← WithZero.exp_log hbval,
    ← WithZero.exp_nsmul, ← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_le_exp]
  simp only [nsmul_eq_mul]
  nlinarith

theorem sSupported_denominator
    (F : Type*) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F))) :
    ∃ d : RingOfIntegers F, d ≠ 0 ∧
      (S = ∅ → d = 1) ∧
      (∀ w : HeightOneSpectrum (RingOfIntegers F), w ∉ S →
        multiplicity w.asIdeal (Ideal.span ({d} : Set (RingOfIntegers F))) = 0) ∧
      (∀ v ∈ S, 0 < multiplicity v.asIdeal (Ideal.span ({d} : Set (RingOfIntegers F)))) ∧
      (∀ (b : (v : S) → v.val.adicCompletion F) (k : S → ℤ), ∃ t : ℕ, ∀ v : S,
        (algebraMap F (v.val.adicCompletion F) (d : F)) ^ t * b v ∈
          v.val.adicCompletionIntegers F ∧
        0 ≤ k v + (t : ℤ) *
          (multiplicity v.val.asIdeal (Ideal.span ({d} : Set (RingOfIntegers F))) : ℤ)) := by
  classical
  choose a ha hspan using denominator_prime_generator F
  let h := Fintype.card (ClassGroup (RingOfIntegers F))
  let d := ∏ v ∈ S, a v
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun v _ => ha v
  have horder (w : HeightOneSpectrum (RingOfIntegers F)) :
      multiplicity w.asIdeal (Ideal.span ({d} : Set (RingOfIntegers F))) =
        if w ∈ S then h else 0 := by
    rw [denominator_product_order S a ha]
    simp_rw [hspan, denominator_prime_order]
    simpa only [eq_comm] using (Finset.sum_ite_eq' S w (fun _ => h))
  have hp : ∀ v ∈ S, 0 < multiplicity v.asIdeal (Ideal.span ({d} : Set (RingOfIntegers F))) := by
    intro v hv
    rw [horder, if_pos hv]
    exact Fintype.card_pos
  refine ⟨d, hd, ?_, ?_, hp, denominator_clears S d hd hp⟩
  · intro hs
    simp [d, hs]
  · intro w hw
    rw [horder, if_neg hw]

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Approximation.SIntegerFiniteStrongApproximation
section








noncomputable section

open NumberField IsDedekindDomain Topology
open scoped Classical

namespace DedekindZetaZeroFree.PoissonSFiniteDensity

variable (F : Type*) [Field F] [NumberField F]

abbrev Space (S : Finset (HeightOneSpectrum (𝓞 F))) :=
  (v : S) → v.val.adicCompletion F

def diagonal (S : Finset (HeightOneSpectrum (𝓞 F))) :
    sIntegerRing F S →+* Space F S :=
  (RingHom.snd (InfiniteAdeleRing F) (Space F S)).comp (sIntegerDiagonal F S)

@[simp] theorem diagonal_apply (S : Finset (HeightOneSpectrum (𝓞 F)))
    (m : sIntegerRing F S) (v : S) :
    diagonal F S m v = algebraMap F (v.val.adicCompletion F) (m : F) := rfl

theorem local_congruence_approximation (S : Finset (HeightOneSpectrum (𝓞 F)))
    (k : S → ℤ) (b : Space F S) :
    ∃ m : sIntegerRing F S, ∀ v : S,
      algebraMap F (v.val.adicCompletion F) (m : F) - b v ∈
        PoissonSLocalBalls.ball F v.val (k v) := by
  obtain ⟨d, hd, -, hout, -, hclear⟩ :=
    DedekindZetaZeroFree.sSupported_denominator F S
  obtain ⟨t, ht⟩ := hclear b k
  have hdF : (d : F) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 F) F)).mpr hd
  let y (v : S) : v.val.adicCompletionIntegers F :=
    ⟨algebraMap F (v.val.adicCompletion F) (d : F) ^ t * b v, (ht v).1⟩
  let n (v : S) : ℕ :=
    (k v + (t : ℤ) * (multiplicity v.val.asIdeal (Ideal.span {d}) : ℤ)).toNat
  obtain ⟨a, ha⟩ := DedekindZetaZeroFree.sIntegral_crt F S y n
  have hquot : (a : F) / (d : F) ^ t ∈ sIntegerRing F S := by
    rw [DedekindZetaZeroFree.mem_sIntegerRing_iff]
    intro w hw
    rw [HeightOneSpectrum.mem_adicCompletionIntegers]
    change Valued.v (↑((a : F) / (d : F) ^ t) : w.adicCompletion F) ≤ 1
    rw [HeightOneSpectrum.adicCompletion.valued_coe, Valuation.map_div, Valuation.map_pow,
      w.valuation_of_algebraMap (K := F), w.valuation_of_algebraMap (K := F)]
    have hval : w.intValuation d = 1 := by
      rw [w.intValuation_eq_exp_neg_multiplicity hd, hout w hw, Nat.cast_zero,
        neg_zero, WithZero.exp_zero]
    rw [hval, one_pow, div_one]
    exact w.intValuation_le_one a
  refine ⟨⟨(a : F) / (d : F) ^ t, hquot⟩, ?_⟩
  intro v
  rw [PoissonSLocalBalls.mem_ball]
  have hv : (0 : ℤ) ≤ k v + (t : ℤ) *
      (multiplicity v.val.asIdeal (Ideal.span {d}) : ℤ) := (ht v).2
  have hn : ((n v : ℕ) : ℤ) = k v + (t : ℤ) *
      (multiplicity v.val.asIdeal (Ideal.span {d}) : ℤ) := Int.toNat_of_nonneg hv
  have hdlocal : (Valued.v (algebraMap F (v.val.adicCompletion F) (d : F)) :
      WithZero (Multiplicative ℤ)) =
      WithZero.exp (-(multiplicity v.val.asIdeal (Ideal.span {d}) : ℤ)) := by
    change Valued.v (FinitePlace.embedding v.val (d : F)) = _
    rw [FinitePlace.embedding_apply, HeightOneSpectrum.adicCompletion.valued_coe,
      v.val.valuation_of_algebraMap (K := F), v.val.intValuation_eq_exp_neg_multiplicity hd]
  have hcr : (Valued.v ((y v : v.val.adicCompletion F) -
      algebraMap F (v.val.adicCompletion F) (a : F)) : WithZero (Multiplicative ℤ)) ≤
      WithZero.exp (-(n v : ℤ)) := ha v
  have hm : algebraMap F (v.val.adicCompletion F) (d : F) ^ t *
      (algebraMap F (v.val.adicCompletion F) ((a : F) / (d : F) ^ t) - b v) =
      algebraMap F (v.val.adicCompletion F) (a : F) - (y v : v.val.adicCompletion F) := by
    dsimp only [y]
    rw [map_div₀ (algebraMap F (v.val.adicCompletion F)), map_pow]
    field_simp [(map_ne_zero (algebraMap F (v.val.adicCompletion F))).mpr hdF]
  have hval := congrArg (fun z : v.val.adicCompletion F =>
      (Valued.v z : WithZero (Multiplicative ℤ))) hm
  rw [map_mul, map_pow, hdlocal] at hval
  rw [← Valuation.map_sub_swap] at hcr
  rw [hn] at hcr
  have hexp : WithZero.exp (-(k v + (t : ℤ) *
      (multiplicity v.val.asIdeal (Ideal.span {d}) : ℤ))) =
      WithZero.exp (-(multiplicity v.val.asIdeal (Ideal.span {d}) : ℤ)) ^ t *
        WithZero.exp (-k v) := by
    rw [← WithZero.exp_nsmul, ← WithZero.exp_add]
    congr 1
    simp only [nsmul_eq_mul]
    ring
  rw [hexp, ← hval] at hcr
  exact (mul_le_mul_iff_right₀
    (pow_pos (bot_lt_iff_ne_bot.mpr WithZero.exp_ne_zero) t)).mp hcr

theorem diagonal_denseRange (S : Finset (HeightOneSpectrum (𝓞 F))) :
    DenseRange (diagonal F S) := by
  apply dense_iff_inter_open.mpr
  intro U hU hUne
  obtain ⟨b, hb⟩ := hUne
  obtain ⟨u, hu, huU⟩ := isOpen_pi_iff'.mp hU b hb
  have hn : ∀ v : S, ∃ k : ℤ,
      (PoissonSLocalBalls.ball F v.val k : Set (v.val.adicCompletion F)) ⊆
        {x | x + b v ∈ u v} := by
    intro v
    apply PoissonSLocalBalls.exists_ball_subset
    apply ((hu v).1.preimage (continuous_id.add continuous_const)).mem_nhds
    simpa using (hu v).2
  choose k hk using hn
  obtain ⟨m, hm⟩ := local_congruence_approximation F S k b
  refine ⟨diagonal F S m, ?_, ⟨m, rfl⟩⟩
  apply huU
  intro v _
  have hv := hk v (hm v)
  simpa only [Set.mem_setOf_eq, sub_add_cancel, diagonal_apply] using hv

end DedekindZetaZeroFree.PoissonSFiniteDensity

end

end
