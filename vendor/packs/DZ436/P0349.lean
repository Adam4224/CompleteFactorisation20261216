-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0343
public import DZ436.P0336
public import DZ436.P0242
public import DZ436.P0313
public import DZ436.P0248
public import DZ436.P0302
public import DZ436.P0294
public import DZ436.P0255
public import DZ436.P0342
public import DZ436.P0338
public import DZ436.P0700
public import DZ436.P0246
public import DZ436.P0331
public import DZ436.P0292
public import DZ436.P0252

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Adeles.Lattices.Cusps.ParabolicExtension
section








noncomputable section
open scoped Matrix Pointwise
namespace DedekindZetaZeroFree.KPCuspFiniteArithmetic

theorem rationalUnits_of_pow_mem (F : Type*) [Field F] [NumberField F]
    (u : Fˣ) (n : ℕ) (hn : 0 < n)
    (hu : u ^ n ∈ KPCuspArithmetic.rationalUnits F) :
    u ∈ KPCuspArithmetic.rationalUnits F := by
  change ∃ v : (NumberField.RingOfIntegers F)ˣ,
    Units.map (algebraMap (NumberField.RingOfIntegers F) F).toMonoidHom v = u ^ n at hu
  obtain ⟨v, hv⟩ := hu
  have hvval : algebraMap (NumberField.RingOfIntegers F) F (v : NumberField.RingOfIntegers F) =
      (u : F) ^ n := by
    exact congrArg Units.val hv
  have hvival : algebraMap (NumberField.RingOfIntegers F) F
      ((v⁻¹ : (NumberField.RingOfIntegers F)ˣ) : NumberField.RingOfIntegers F) =
      ((u⁻¹ : Fˣ) : F) ^ n := by
    have h : Units.map (algebraMap (NumberField.RingOfIntegers F) F).toMonoidHom v⁻¹ =
        (u⁻¹ : Fˣ) ^ n := by rw [map_inv, hv, inv_pow]
    exact congrArg Units.val h
  obtain ⟨x, hx⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow hn
    (hvval ▸ isIntegral_algebraMap)
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow hn
    (hvival ▸ isIntegral_algebraMap)
  have hxy : x * y = 1 := by
    apply NumberField.RingOfIntegers.coe_injective
    simp only [map_mul, map_one, hx, hy, Units.mul_inv]
  have hyx : y * x = 1 := by simpa only [mul_comm] using hxy
  refine ⟨⟨x, y, hxy, hyx⟩, ?_⟩
  apply Units.ext
  exact hx

theorem integral_ratio_of_commensurable (F : Type*) [Field F] [NumberField F]
    (E : Subgroup Fˣ) (hE : E.Commensurable (KPCuspArithmetic.rationalUnits F)) :
    E ≤ KPCuspArithmetic.rationalUnits F ∧
      (E.subgroupOf (KPCuspArithmetic.rationalUnits F)).FiniteIndex := by
  constructor
  · intro u hu
    obtain ⟨n, hn, _, hpow⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero
      hE.2.relIndex_ne_zero hu
    exact rationalUnits_of_pow_mem F u n hn hpow.1
  · exact Subgroup.isFiniteRelIndex_iff_finiteIndex.mp hE.1

theorem conjugatedStabilizer_commensurable (F : Type*) [Field F]
    (Γ Δ : Subgroup (KPCuspArithmetic.PGL2 F)) (h : Γ.Commensurable Δ)
    (q : KPCuspArithmetic.Cusp F) (σ : KPCuspArithmetic.PGL2 F) :
    (KPCuspArithmetic.conjugatedStabilizer F Γ q σ).Commensurable
      (KPCuspArithmetic.conjugatedStabilizer F Δ q σ) := by
  have hq : (Γ ⊓ MulAction.stabilizer (KPCuspArithmetic.PGL2 F) q).Commensurable
      (Δ ⊓ MulAction.stabilizer (KPCuspArithmetic.PGL2 F) q) := by
    simpa only [Subgroup.comap_subtype, Subgroup.subgroupOf_map_subtype] using
      (h.comap (MulAction.stabilizer (KPCuspArithmetic.PGL2 F) q).subtype).map
        (MulAction.stabilizer (KPCuspArithmetic.PGL2 F) q).subtype
  exact hq.map (MulAut.conj σ⁻¹).toMonoidHom

theorem conjugatedStabilizer_upper (F : Type*) [Field F] [NumberField F]
    (Γ : Subgroup (KPCuspArithmetic.PGL2 F)) (q : KPCuspArithmetic.Cusp F)
    (σ : KPCuspArithmetic.PGL2 F) (hσ : σ • KPCuspArithmetic.infinity F = q) :
    ∀ g ∈ KPCuspArithmetic.conjugatedStabilizer F Γ q σ,
      KPCuspArithmetic.IsUpperTriangular F g := by
  intro g hg
  obtain ⟨k, hk, rfl⟩ := Subgroup.mem_map.mp hg
  have hfix : (σ⁻¹ * k * σ) • KPCuspArithmetic.infinity F = KPCuspArithmetic.infinity F := by
    have hkq : k • q = q := hk.2
    rw [mul_smul, mul_smul, hσ, hkq, ← hσ, inv_smul_smul]
  obtain ⟨A, hA⟩ := Matrix.ProjGenLinGroup.mk_surjective
    ((MulAut.conj σ⁻¹).toMonoidHom k)
  refine ⟨A, hA, ?_⟩
  have hf : Matrix.ProjGenLinGroup.mk A • KPCuspArithmetic.infinity F =
      KPCuspArithmetic.infinity F := by
    rw [hA]
    simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply, inv_inv]
    change (σ⁻¹ * k * σ) • KPCuspArithmetic.infinity F = KPCuspArithmetic.infinity F
    exact hfix
  unfold KPCuspArithmetic.infinity at hf
  rw [Projectivization.PGL.mk_smul_mk, Projectivization.mk_eq_mk_iff] at hf
  obtain ⟨a, ha⟩ := hf
  have h := congrFun ha 1
  have hz : (a • ![1, 0]) 1 = (0 : F) := by simp
  rw [hz] at h
  change 0 = ((A : Matrix (Fin 2) (Fin 2) F) *ᵥ ![1, 0]) 1 at h
  simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h.symm

theorem isZLattice_of_commensurable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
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
    (S : Subgroup (KPCuspArithmetic.PGL2 F))
    (hS : ∀ g ∈ S, KPCuspArithmetic.IsUpperTriangular F g) (g : S) :=
  Classical.choose (hS g g.property)
private theorem representative_mk {F : Type*} [Field F]
    (S : Subgroup (KPCuspArithmetic.PGL2 F))
    (hS : ∀ g ∈ S, KPCuspArithmetic.IsUpperTriangular F g) (g : S) :
    Matrix.ProjGenLinGroup.mk (representative S hS g) = g :=
  (Classical.choose_spec (hS g g.property)).1
 theorem representative_upper {F : Type*} [Field F]
    (S : Subgroup (KPCuspArithmetic.PGL2 F))
    (hS : ∀ g ∈ S, KPCuspArithmetic.IsUpperTriangular F g) (g : S) :
    representative S hS g 1 0 = 0 :=
  (Classical.choose_spec (hS g g.property)).2
 def ratioValue {F : Type*} [Field F]
    (S : Subgroup (KPCuspArithmetic.PGL2 F))
    (hS : ∀ g ∈ S, KPCuspArithmetic.IsUpperTriangular F g) (g : S) : F :=
  representative S hS g 0 0 / representative S hS g 1 1
private theorem ratioValue_formula {F : Type*} [Field F]
    (S : Subgroup (KPCuspArithmetic.PGL2 F))
    (hS : ∀ g ∈ S, KPCuspArithmetic.IsUpperTriangular F g) (g : S)
    (A : Matrix.GeneralLinearGroup (Fin 2) F) (hA : Matrix.ProjGenLinGroup.mk A = g) :
    ratioValue S hS g = A 0 0 / A 1 1 :=
  ratio_eq _ _ ((representative_mk S hS g).trans hA.symm)
 theorem ratioValue_one {F : Type*} [Field F]
    (S : Subgroup (KPCuspArithmetic.PGL2 F))
    (hS : ∀ g ∈ S, KPCuspArithmetic.IsUpperTriangular F g) :
    ratioValue S hS 1 = 1 := by
  rw [ratioValue_formula S hS 1 1 (by simp)]
  simp
 theorem ratioValue_mul {F : Type*} [Field F]
    (S : Subgroup (KPCuspArithmetic.PGL2 F))
    (hS : ∀ g ∈ S, KPCuspArithmetic.IsUpperTriangular F g) (g h : S) :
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
    (S : Subgroup (KPCuspArithmetic.PGL2 F))
    (hS : ∀ g ∈ S, KPCuspArithmetic.IsUpperTriangular F g) : S →* Fˣ where
  toFun g := Units.mk0 (ratioValue S hS g) (by
    exact div_ne_zero (diagonal_ne_zero _ (representative_upper S hS g)).1
      (diagonal_ne_zero _ (representative_upper S hS g)).2)
  map_one' := by apply Units.ext; exact ratioValue_one S hS
  map_mul' g h := by apply Units.ext; exact ratioValue_mul S hS g h

theorem upperRatio_formula {F : Type*} [Field F]
    (S : Subgroup (KPCuspArithmetic.PGL2 F))
    (hS : ∀ g ∈ S, KPCuspArithmetic.IsUpperTriangular F g) (g : S)
    (A : Matrix.GeneralLinearGroup (Fin 2) F) (hA : Matrix.ProjGenLinGroup.mk A = g)
    (hu : A 1 0 = 0) : A 0 0 = (upperRatio S hS g : F) * A 1 1 := by
  change A 0 0 = ratioValue S hS g * A 1 1
  rw [ratioValue_formula S hS g A hA]
  exact (div_mul_cancel₀ _ (diagonal_ne_zero A hu).2).symm

theorem upperRatio_agree {F : Type*} [Field F]
    (S T : Subgroup (KPCuspArithmetic.PGL2 F))
    (hS : ∀ g ∈ S, KPCuspArithmetic.IsUpperTriangular F g)
    (hT : ∀ g ∈ T, KPCuspArithmetic.IsUpperTriangular F g)
    (s : S) (t : T) (hst : (s : KPCuspArithmetic.PGL2 F) = t) :
    upperRatio S hS s = upperRatio T hT t := by
  obtain ⟨A, hA, hu⟩ := hS s s.property
  have hzero : A 1 1 ≠ 0 := by
    intro hz
    exact A.det_ne_zero (by simp [Matrix.det_fin_two, hu, hz])
  apply Units.ext
  apply mul_right_cancel₀ hzero
  rw [← upperRatio_formula S hS s A hA hu,
    ← upperRatio_formula T hT t A (hA.trans hst) hu]

theorem ranges_commensurable_of_agree {G H : Type*} [Group G] [Group H]
    (S T : Subgroup G) (h : S.Commensurable T)
    (f : S →* H) (g : T →* H)
    (hfg : ∀ (s : S) (t : T), (s : G) = t → f s = g t) :
    f.range.Commensurable g.range := by
  have hs : (T.subgroupOf S).Commensurable (⊤ : Subgroup S) := by
    simpa only [Subgroup.comap_subtype, Subgroup.subgroupOf_self] using h.symm.comap S.subtype
  have ht : (S.subgroupOf T).Commensurable (⊤ : Subgroup T) := by
    simpa only [Subgroup.comap_subtype, Subgroup.subgroupOf_self] using h.comap T.subtype
  have heq : (T.subgroupOf S).map f = (S.subgroupOf T).map g := by
    ext x
    constructor
    · rintro ⟨s, hs, rfl⟩
      let t : T := ⟨s, hs⟩
      exact ⟨t, s.property, (hfg s t rfl).symm⟩
    · rintro ⟨t, ht, rfl⟩
      let s : S := ⟨t, ht⟩
      exact ⟨s, t.property, hfg s t rfl⟩
  have hs' : ((T.subgroupOf S).map f).Commensurable f.range := by
    simpa only [MonoidHom.range_eq_map] using hs.map f
  have ht' : ((S.subgroupOf T).map g).Commensurable g.range := by
    simpa only [MonoidHom.range_eq_map] using ht.map g
  exact hs'.symm.trans (heq ▸ ht')

theorem upperRatio_ranges_commensurable {F : Type*} [Field F]
    (S T : Subgroup (KPCuspArithmetic.PGL2 F))
    (hS : ∀ g ∈ S, KPCuspArithmetic.IsUpperTriangular F g)
    (hT : ∀ g ∈ T, KPCuspArithmetic.IsUpperTriangular F g)
    (h : S.Commensurable T) :
    (upperRatio S hS).range.Commensurable (upperRatio T hT).range :=
  ranges_commensurable_of_agree S T h _ _ (upperRatio_agree S T hS hT)

def cuspTranslationMatrix {F : Type*} [Field F] (x : F) : Matrix.GeneralLinearGroup (Fin 2) F :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, x; 0, 1] (by simp [Matrix.det_fin_two])
 theorem translationMatrix_mul {F : Type*} [Field F] (x y : F) :
    cuspTranslationMatrix (x+y) = cuspTranslationMatrix x * cuspTranslationMatrix y := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cuspTranslationMatrix, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

def cuspTranslation {F : Type*} [Field F] : Multiplicative F →* KPCuspArithmetic.PGL2 F where
  toFun x := Matrix.ProjGenLinGroup.mk (cuspTranslationMatrix x.toAdd)
  map_one' := by
    change Matrix.ProjGenLinGroup.mk (cuspTranslationMatrix 0) = 1
    have h : cuspTranslationMatrix (0 : F) = 1 := by
      apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [cuspTranslationMatrix]
    rw [h, map_one]
  map_mul' x y := by
    change Matrix.ProjGenLinGroup.mk (cuspTranslationMatrix (x.toAdd+y.toAdd)) = _
    rw [translationMatrix_mul, map_mul]

theorem cuspTranslation_injective {F : Type*} [Field F] :
    Function.Injective (cuspTranslation (F := F)) := by
  intro x y h
  obtain ⟨u, hu⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp h
  have h00 := congrArg (fun A : Matrix.GeneralLinearGroup (Fin 2) F => A 0 0) hu
  have h01 := congrArg (fun A : Matrix.GeneralLinearGroup (Fin 2) F => A 0 1) hu
  simp [cuspTranslationMatrix, Matrix.mul_apply, Fin.sum_univ_two] at h00 h01
  change x.toAdd = y.toAdd
  simpa only [h00, Units.val_one, mul_one] using h01

def cuspTranslationLattice {F : Type*} [Field F]
    (S : Subgroup (KPCuspArithmetic.PGL2 F)) : AddSubgroup F :=
  (S.comap cuspTranslation).toAddSubgroup

theorem cuspTranslationLattice_commensurable {F : Type*} [Field F]
    (S T : Subgroup (KPCuspArithmetic.PGL2 F)) (h : S.Commensurable T) :
    (cuspTranslationLattice S).Commensurable (cuspTranslationLattice T) := by
  have hc := h.comap cuspTranslation
  exact ⟨⟨hc.1.relIndex_ne_zero⟩, ⟨hc.2.relIndex_ne_zero⟩⟩

def cuspTranslationInclusion {F : Type*} [Field F]
    (S : Subgroup (KPCuspArithmetic.PGL2 F)) :
    Multiplicative (cuspTranslationLattice S) →* S where
  toFun x := ⟨cuspTranslation (Multiplicative.ofAdd (x.toAdd : F)), x.toAdd.property⟩
  map_one' := by apply Subtype.ext; exact map_one cuspTranslation
  map_mul' x y := by apply Subtype.ext; exact map_mul cuspTranslation _ _
theorem cuspTranslationInclusion_injective {F : Type*} [Field F]
    (S : Subgroup (KPCuspArithmetic.PGL2 F)) :
    Function.Injective (cuspTranslationInclusion S) := by
  intro x y h
  apply Multiplicative.toAdd.injective
  apply Subtype.ext
  exact cuspTranslation_injective (congrArg Subtype.val h)

theorem cuspTranslationInclusion_formula {F : Type*} [Field F]
    (S : Subgroup (KPCuspArithmetic.PGL2 F)) (x : cuspTranslationLattice S)
    (A : Matrix.GeneralLinearGroup (Fin 2) F)
    (h : Matrix.ProjGenLinGroup.mk A = cuspTranslationInclusion S (Multiplicative.ofAdd x)) :
    A 1 0 = 0 ∧ A 0 0 = A 1 1 ∧ A 0 1 = (x : F) * A 0 0 := by
  obtain ⟨u, hu⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp h.symm
  change cuspTranslationMatrix (x : F) * Matrix.GeneralLinearGroup.scalar (Fin 2) u = A at hu
  rw [← hu]
  simp [cuspTranslationMatrix, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
private theorem ratio_one_translation {F : Type*} [Field F]
    (S : Subgroup (KPCuspArithmetic.PGL2 F))
    (hS : ∀ g ∈ S, KPCuspArithmetic.IsUpperTriangular F g)
    (g : S) (hg : upperRatio S hS g = 1) :
    ∃ x : F, cuspTranslation (Multiplicative.ofAdd x) = g := by
  obtain ⟨A, hA, hu⟩ := hS g g.property
  have hn : A 1 1 ≠ 0 := by
    intro hz; exact A.det_ne_zero (by simp [Matrix.det_fin_two, hu, hz])
  have hd : A 0 0 = A 1 1 := by
    simpa only [hg, Units.val_one, one_mul] using upperRatio_formula S hS g A hA hu
  refine ⟨A 0 1 / A 1 1, ?_⟩
  change Matrix.ProjGenLinGroup.mk (cuspTranslationMatrix (A 0 1 / A 1 1)) = g
  rw [← hA, Matrix.ProjGenLinGroup.mk_eq_mk_iff]
  refine ⟨Units.mk0 (A 1 1) hn, ?_⟩
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cuspTranslationMatrix, Matrix.mul_apply, Fin.sum_univ_two, hd, hu, hn]

theorem cuspTranslationInclusion_range {F : Type*} [Field F]
    (S : Subgroup (KPCuspArithmetic.PGL2 F))
    (hS : ∀ g ∈ S, KPCuspArithmetic.IsUpperTriangular F g) :
    (cuspTranslationInclusion S).range = (upperRatio S hS).ker := by
  ext g
  constructor
  · rintro ⟨x, rfl⟩
    rw [MonoidHom.mem_ker]
    apply Units.ext
    have hf := upperRatio_formula S hS (cuspTranslationInclusion S x)
      (cuspTranslationMatrix (x.toAdd : F)) rfl (by simp [cuspTranslationMatrix])
    simpa [cuspTranslationMatrix] using hf.symm
  · intro hg
    obtain ⟨x, hx⟩ := ratio_one_translation S hS g hg
    have hxm : x ∈ cuspTranslationLattice S := by
      change cuspTranslation (Multiplicative.ofAdd x) ∈ S
      rw [hx]; exact g.property
    refine ⟨Multiplicative.ofAdd ⟨x, hxm⟩, ?_⟩
    apply Subtype.ext
    exact hx

def extensionDataOfRatio {F : Type*} [Field F] [NumberField F]
    (S : Subgroup (KPCuspArithmetic.PGL2 F))
    (hS : ∀ g ∈ S, KPCuspArithmetic.IsUpperTriangular F g)
    (hE : (upperRatio S hS).range.Commensurable (KPCuspArithmetic.rationalUnits F)) :
    KPCuspChart.ExtensionData F S where
  L := cuspTranslationLattice S
  E := (upperRatio S hS).range
  inclusion := cuspTranslationInclusion S
  ratio := (upperRatio S hS).rangeRestrict
  integralUnits := (integral_ratio_of_commensurable F _ hE).1
  unitIndex := (integral_ratio_of_commensurable F _ hE).2
  injective := cuspTranslationInclusion_injective S
  surjective := (upperRatio S hS).rangeRestrict_surjective
  exact := by
    rw [cuspTranslationInclusion_range S hS]
    ext g
    simp
  upper := hS
  unipotentFormula := cuspTranslationInclusion_formula S
  ratioFormula := upperRatio_formula S hS

theorem extension_lattice_of_parabolic_commensurable
    {F : Type*} [Field F] [NumberField F]
    (S T : Subgroup (KPCuspArithmetic.PGL2 F))
    (hS : ∀ g ∈ S, KPCuspArithmetic.IsUpperTriangular F g)
    (hT : ∀ g ∈ T, KPCuspArithmetic.IsUpperTriangular F g)
    (h : S.Commensurable T)
    (hE : (upperRatio T hT).range.Commensurable (KPCuspArithmetic.rationalUnits F))
    (hdisc : DiscreteTopology (KPCuspChart.translationLattice F (cuspTranslationLattice T)).toIntSubmodule)
    (hz : letI := hdisc; IsZLattice ℝ
      (KPCuspChart.translationLattice F (cuspTranslationLattice T)).toIntSubmodule) :
    ∃ D : KPCuspChart.ExtensionData F S,
      ∃ hd : DiscreteTopology (KPCuspChart.translationLattice F D.L).toIntSubmodule,
        letI := hd; IsZLattice ℝ (KPCuspChart.translationLattice F D.L).toIntSubmodule := by
  have he := (upperRatio_ranges_commensurable S T hS hT h).trans hE
  refine ⟨extensionDataOfRatio S hS he, ?_⟩
  letI := hdisc
  letI := hz
  have hc := cuspTranslationLattice_commensurable S T h
  exact isZLattice_of_commensurable
    (KPCuspChart.translationLattice F (cuspTranslationLattice S))
    (KPCuspChart.translationLattice F (cuspTranslationLattice T))
    ⟨hc.1.map (KPCuspChart.embedding F), hc.2.map (KPCuspChart.embedding F)⟩

def idealArithmeticModule (F : Type*) [Field F] [NumberField F]
    (I : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers F)) F) :
    Submodule (NumberField.RingOfIntegers F) (Fin 2 → F) :=
  ((1 : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers F)) F) : Submodule _ F).comap (LinearMap.proj 0) ⊓
  (I : Submodule _ F).comap (LinearMap.proj 1)
private theorem idealArithmeticModule_mem (F : Type*) [Field F] [NumberField F]
    (I : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers F)) F) (v : Fin 2 → F) :
    v ∈ idealArithmeticModule F I ↔ (∃ r : NumberField.RingOfIntegers F, algebraMap _ F r = v 0) ∧ v 1 ∈ I := by
  simp [idealArithmeticModule, FractionalIdeal.mem_one_iff]
 def pairVec (F : Type*) [Field F] [NumberField F] :
    (F × F) ≃ₗ[NumberField.RingOfIntegers F] (Fin 2 → F) where
  toFun x := ![x.1,x.2]
  invFun x := (x 0,x 1)
  left_inv x := rfl
  right_inv x := by ext i; fin_cases i <;> rfl
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' r x := by ext i; fin_cases i <;> rfl
theorem idealArithmeticModule_full (F : Type*) [Field F] [NumberField F]
    (I : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers F)) F) (hI : I ≠ 0) :
    KPCuspArithmetic.IsRankTwoLattice F (idealArithmeticModule F I) := by
  have hfg : (idealArithmeticModule F I).FG := by
    have hmap : idealArithmeticModule F I = (coordinateLattice (NumberField.RingOfIntegers F) F 1 I).map (pairVec F).toLinearMap := by
      ext v
      constructor
      · intro hv
        exact ⟨(v 0, v 1), hv, by ext i; fin_cases i <;> rfl⟩
      · rintro ⟨v, hv, rfl⟩; exact hv
    rw [hmap]
    exact ((FractionalIdeal.fg_of_isNoetherianRing le_rfl (1 : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers F)) F)).prod
      (FractionalIdeal.fg_of_isNoetherianRing le_rfl I)).map _
  refine ⟨Module.Finite.of_fg hfg, ?_⟩
  obtain ⟨b, hb, hb0⟩ := (I : Submodule (NumberField.RingOfIntegers F) F).ne_bot_iff.mp
    (FractionalIdeal.coeToSubmodule_ne_bot.mpr hI)
  apply top_unique
  intro x _
  have h1 : ![1,0] ∈ idealArithmeticModule F I := by simp [idealArithmeticModule]
  have h2 : ![0,b] ∈ idealArithmeticModule F I := by simp [idealArithmeticModule, hb]
  have hh := (Submodule.span F (idealArithmeticModule F I : Set (Fin 2 → F))).add_mem
    (Submodule.smul_mem _ (x 0) (Submodule.subset_span h1))
    (Submodule.smul_mem _ (x 1 / b) (Submodule.subset_span h2))
  convert hh using 1
  ext i
  fin_cases i <;> simp [div_mul_cancel₀, hb0]
private theorem ideal_stabilizer_iff (F : Type*) [Field F] [NumberField F]
    (I : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers F)) F)
    (A : Matrix.GeneralLinearGroup (Fin 2) F) :
    A ∈ MulAction.stabilizer (KPFiniteAdelicLatticeStabilizers.RationalGL F) (KPFiniteAdelicLatticeStabilizers.idealVectors F I) ↔
    ∀ v : Fin 2 → F, v ∈ idealArithmeticModule F I ↔ (A : Matrix (Fin 2) (Fin 2) F) *ᵥ v ∈ idealArithmeticModule F I := by
  rw [MulAction.mem_stabilizer_iff, Set.ext_iff]
  simp only [Set.mem_smul_set_iff_inv_smul_mem]
  constructor
  · intro h v
    let V : Matrix (Fin 2) (Fin 1) F := fun i _ => v i
    have hh := h (A • V)
    simp only [inv_smul_smul] at hh
    change (∃ r : NumberField.RingOfIntegers F, algebraMap _ F r = v 0) ∧ v 1 ∈ I ↔ _ at hh
    rw [idealArithmeticModule_mem, idealArithmeticModule_mem]
    change ((∃ r : NumberField.RingOfIntegers F, algebraMap _ F r = v 0) ∧ v 1 ∈ I ↔
      (∃ r : NumberField.RingOfIntegers F, algebraMap _ F r = ((A : Matrix (Fin 2) (Fin 2) F) * V) 0 0) ∧
        ((A : Matrix (Fin 2) (Fin 2) F) * V) 1 0 ∈ I) at hh
    have he : ∀ i : Fin 2, ((A : Matrix (Fin 2) (Fin 2) F) * V) i 0 =
        ((A : Matrix (Fin 2) (Fin 2) F) *ᵥ v) i := by
      intro i
      change (∑ j : Fin 2, A i j * V j 0) = ∑ j : Fin 2, A i j * v j
      rfl
    rw [he 0, he 1] at hh
    exact hh
  · intro h V
    have hh := (h (fun i => (A⁻¹ • V) i 0)).symm
    rw [idealArithmeticModule_mem, idealArithmeticModule_mem] at hh
    have he : (A : Matrix (Fin 2) (Fin 2) F) *ᵥ (fun i => (A⁻¹ • V) i 0) = fun i => V i 0 := by
      have hx := congrArg (fun M : Matrix (Fin 2) (Fin 1) F => fun i => M i 0) (smul_inv_smul A V)
      ext i
      simpa [Matrix.GeneralLinearGroup.smul_def, Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun hx i
    rw [he] at hh
    exact hh.symm
theorem idealProjectiveAut_eq_arithmeticAutomorphisms (F : Type*) [Field F] [NumberField F]
    (I : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers F)) F) :
    KPFiniteAdelicLatticeStabilizers.idealProjectiveAut F I = KPCuspArithmetic.projectiveAutomorphisms F (idealArithmeticModule F I) := by
  apply le_antisymm
  · intro g hg
    obtain ⟨A, hA, rfl⟩ := Subgroup.mem_map.mp hg
    apply Subgroup.subset_closure
    exact ⟨A, rfl, (ideal_stabilizer_iff F I A).mp hA⟩
  · apply (Subgroup.closure_le _).mpr
    rintro g ⟨A, hA, hp⟩
    exact ⟨A, (ideal_stabilizer_iff F I A).mpr hp, hA⟩

theorem extension_lattice_of_ideal_commensurable
    (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (I : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers F)) F)
    (hI : I ≠ 0) (a : KPFiniteAdelicLatticeStabilizers.RationalPG F)
    (Γ : Subgroup (KPCuspArithmetic.PGL2 F))
    (hcomm : Γ.Commensurable
      ((KPFiniteAdelicLatticeStabilizers.idealProjectiveAut F I).map (MulAut.conj a).toMonoidHom))
    (q : KPCuspArithmetic.Cusp F) (σ : KPCuspArithmetic.PGL2 F)
    (hσ : σ • KPCuspArithmetic.infinity F = q) :
    ∃ D : KPCuspChart.ExtensionData F
      (KPCuspArithmetic.conjugatedStabilizer F Γ q σ),
      ∃ hdisc : DiscreteTopology (KPCuspChart.translationLattice F D.L).toIntSubmodule,
        letI := hdisc
        IsZLattice ℝ (KPCuspChart.translationLattice F D.L).toIntSubmodule := by
  let Δ := (KPFiniteAdelicLatticeStabilizers.idealProjectiveAut F I).map
    (MulAut.conj a).toMonoidHom
  let S := KPCuspArithmetic.conjugatedStabilizer F Γ q σ
  let T := KPCuspArithmetic.conjugatedStabilizer F Δ q σ
  have hS : ∀ g ∈ S, KPCuspArithmetic.IsUpperTriangular F g :=
    conjugatedStabilizer_upper F Γ q σ hσ
  have hT : ∀ g ∈ T, KPCuspArithmetic.IsUpperTriangular F g :=
    conjugatedStabilizer_upper F Δ q σ hσ
  have hST : S.Commensurable T :=
    conjugatedStabilizer_commensurable F Γ Δ hcomm q σ
  have hE : (upperRatio T hT).range.Commensurable (KPCuspArithmetic.rationalUnits F) :=
    FiniteAdelicParabolicExtension.ideal_cusp_ratio_commensurable
      F I hI a q σ hσ (upperRatio T hT) (upperRatio_formula T hT)
  obtain ⟨J, hJ, htranslation⟩ :=
    FiniteAdelicParabolicExtension.ideal_cusp_translation_fractionalIdeal
      F I hI a q σ hσ
  have hL : cuspTranslationLattice T =
      (J : Submodule (NumberField.RingOfIntegers F) F).toAddSubgroup := by
    ext x
    exact htranslation x
  obtain ⟨hd, hz⟩ :=
    FiniteAdelicParabolicExtension.fractionalIdeal_complexPlace_lattice F hF J hJ
  have hlattice : ∃ hd' : DiscreteTopology
      (KPCuspChart.translationLattice F (cuspTranslationLattice T)).toIntSubmodule,
      letI := hd'; IsZLattice ℝ
        (KPCuspChart.translationLattice F (cuspTranslationLattice T)).toIntSubmodule := by
    rw [hL]
    exact ⟨hd, hz⟩
  obtain ⟨hd', hz'⟩ := hlattice
  exact extension_lattice_of_parabolic_commensurable S T hS hT hST hE hd' hz'

theorem finite_adelic_parabolic_extension_lattice
    (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (U : Subgroup (KPFiniteAdelicLatticeStabilizers.AdelicPG F))
    (hcompact : letI := KPFiniteAdelicLatticeStabilizers.projectiveTopology F;
      IsCompact (U : Set (KPFiniteAdelicLatticeStabilizers.AdelicPG F)))
    (hopen : letI := KPFiniteAdelicLatticeStabilizers.projectiveTopology F;
      IsOpen (U : Set (KPFiniteAdelicLatticeStabilizers.AdelicPG F)))
    (g : KPFiniteAdelicLatticeStabilizers.AdelicPG F)
    (q : KPCuspArithmetic.Cusp F) (σ : KPCuspArithmetic.PGL2 F)
    (hσ : σ • KPCuspArithmetic.infinity F = q) :
    ∃ D : KPCuspChart.ExtensionData F
      (KPCuspArithmetic.conjugatedStabilizer F
        (KPFiniteAdelicLatticeStabilizers.levelStabilizer F U g) q σ),
      ∃ hdisc : DiscreteTopology (KPCuspChart.translationLattice F D.L).toIntSubmodule,
        letI := hdisc
        IsZLattice ℝ (KPCuspChart.translationLattice F D.L).toIntSubmodule := by
  obtain ⟨I, a, hI, hstandard⟩ :=
    KPFiniteAdelicLatticeStabilizers.standard_stabilizer_class_obstruction F g
  obtain ⟨hlevel, _⟩ :=
    KPFiniteAdelicLatticeStabilizers.level_stabilizers_commensurable_standard F U hcompact hopen g
  exact extension_lattice_of_ideal_commensurable F hF I hI a
    (KPFiniteAdelicLatticeStabilizers.levelStabilizer F U g) (hlevel.trans hstandard) q σ hσ

end DedekindZetaZeroFree.KPCuspFiniteArithmetic

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.Cusps.ParabolicExtensionCharts
section







section
noncomputable section
namespace DedekindZetaZeroFree.KPCuspGenuineGeometry

theorem chartOutput_of_extension
    (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (S : Subgroup (KPCuspArithmetic.PGL2 F))
    (D₀ : KPCuspChart.ExtensionData F S)
    (hdisc : DiscreteTopology (KPCuspChart.translationLattice F D₀.L).toIntSubmodule)
    (hlattice : letI := hdisc; IsZLattice ℝ (KPCuspChart.translationLattice F D₀.L).toIntSubmodule) :
    ∃ (D : KPCuspCharts.ParabolicData F S), Nonempty (KPCuspCharts.ChartOutput F hF S D) := by
  obtain ⟨G⟩ := KPCuspChart.finite_affine_bundle_atlas F hF _ D₀ hdisc hlattice
  obtain ⟨V⟩ := KPCuspChart.normalized_finite_section F hF _ D₀ hdisc hlattice G
  obtain ⟨R⟩ := KPCuspChart.radial_quotient_disintegration F hF _ D₀ G V
  let D : KPCuspCharts.ParabolicData F
      S := {
    L := D₀.L
    E := D₀.E
    inclusion := D₀.inclusion
    ratio := D₀.ratio
    integralUnits := D₀.integralUnits
    unitIndex := D₀.unitIndex
    injective := D₀.injective
    surjective := D₀.surjective
    exact := D₀.exact
    upper := D₀.upper
    unipotentFormula := D₀.unipotentFormula
    ratioFormula := D₀.ratioFormula
  }
  let atlas : KPCuspCharts.BundleAtlas F hF _ D G.torusAction := {
    projection := G.atlas.projection
    continuous_projection := G.atlas.continuous_projection
    projection_formula := G.atlas.projection_formula
    lift := G.atlas.lift
    continuous_lift := G.atlas.continuous_lift
    lift_formula := G.atlas.lift_formula
    orbit_equivalence := G.atlas.orbit_equivalence
    chartCount := G.atlas.chartCount
    positive_chartCount := G.atlas.positive_chartCount
    shapeLift := G.atlas.shapeLift
    open_shapeLift := G.atlas.open_shapeLift
    nonempty_shapeLift := G.atlas.nonempty_shapeLift
    small_shapeLift := G.atlas.small_shapeLift
    baseOpen := G.atlas.baseOpen
    open_baseOpen := G.atlas.open_baseOpen
    baseOpen_formula := G.atlas.baseOpen_formula
    cover := G.atlas.cover
    baseChart := G.atlas.baseChart
    baseChart_formula := G.atlas.baseChart_formula
    coarseChart := G.atlas.coarseChart
    coarseChart_formula := G.atlas.coarseChart_formula
    transitions := G.atlas.transitions
  }
  let O : KPCuspCharts.ChartOutput F hF _ D := {
    positive_dimension := KPCuspCharts.positive_dimension F hF
    lattice := ⟨hdisc, hlattice⟩
    compact_torus := G.compact_torus
    compact_base := G.compact_base
    finite_isotropy := G.finite_isotropy
    torusAction := G.torusAction
    torusAction_formula := G.torusAction_formula
    compact_cross := G.compact_cross
    crossAction := G.crossAction
    crossAction_formula := G.crossAction_formula
    atlas := atlas
    actual_action := KPCuspCharts.actual_affine_action F hF _ D
    unipotent_action := KPCuspCharts.actual_unipotent_action F hF _ D
    metric_invariant := by
      intro g A _ _ p v
      exact KPCuspCharts.affine_metric_invariant F hF D.E D.integralUnits
        (D.ratio g) (A 0 1 / A 1 1) p v
    smooth_transitions := by
      intro g A _ _
      exact KPCuspCharts.affine_contDiff F hF D.E D.integralUnits
        (D.ratio g) (A 0 1 / A 1 1)
    density_formula := KPCuspCharts.volumeDensity_toArch F
    shapeMeasure := V.shapeMeasure
    haar_shapeMeasure := V.haar_shapeMeasure
    archVolume_formula := V.archVolume_formula
    measure_invariant := V.measure_invariant
    fundamentalDomain := V.fundamentalDomain
    measurable_fundamentalDomain := V.measurable_fundamentalDomain
    isFundamentalDomain := V.isFundamentalDomain
    sectionMeasure := V.sectionMeasure
    sectionMeasure_formula := V.sectionMeasure_formula
    finite_sectionMeasure := V.finite_sectionMeasure
    positive_sectionMeasure := V.positive_sectionMeasure
    radialPresentation := R.radialPresentation
    radialPresentation_formula := R.radialPresentation_formula
    quotientVolume_formula := R.quotientVolume_formula
    highPresentation := R.highPresentation
    highPresentation_formula := R.highPresentation_formula
    highVolume_formula := R.highVolume_formula
  }
  exact ⟨D, ⟨O⟩⟩

end DedekindZetaZeroFree.KPCuspGenuineGeometry

end

end

section

noncomputable section
namespace DedekindZetaZeroFree.KPCuspMonodromy

theorem finite_adelic_cusp_charts
    (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (U : Subgroup (KPFiniteComponents.FinitePGL2 F))
    (hcompact : IsCompact (U : Set (KPFiniteComponents.FinitePGL2 F)))
    (hopen : IsOpen (U : Set (KPFiniteComponents.FinitePGL2 F)))
    (g : KPFiniteComponents.FinitePGL2 F)
    (q : KPCuspArithmetic.Cusp F) (σ : KPCuspArithmetic.PGL2 F)
    (hσ : σ • KPCuspArithmetic.infinity F = q) :
    let Γ := KPFiniteComponents.arithmeticStabilizer F U g
    let S := KPCuspArithmetic.conjugatedStabilizer F Γ q σ
    ∃ (D : KPCuspCharts.ParabolicData F S),
      Nonempty (KPCuspCharts.ChartOutput F hF S D) := by
  obtain ⟨D, hdisc, hlattice⟩ :=
    KPCuspFiniteArithmetic.finite_adelic_parabolic_extension_lattice
      F hF U hcompact hopen g q σ hσ
  exact KPCuspGenuineGeometry.chartOutput_of_extension F hF _ D hdisc hlattice

end DedekindZetaZeroFree.KPCuspMonodromy

end

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Characters.CanonicalTraceCharacterSpecifications
section










noncomputable section

open scoped NumberField BigOperators Classical

open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree

instance instFactPrimeTraceCharacterSpecNatPrimes (p : Nat.Primes) : Fact p.1.Prime := ⟨p.2⟩

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.CompactOpenLevelTori
section







namespace DedekindZetaZeroFree
noncomputable section
open scoped NumberField Classical RestrictedProduct
open NumberField IsDedekindDomain NumberField.InfinitePlace

def finiteLevelFiniteInclusion (F : Type*) [Field F] [NumberField F] :
    FiniteAdeleRing (𝓞 F) F →+ AdeleRing (𝓞 F) F where
  toFun x := (0, x)
  map_zero' := rfl
  map_add' := by
    intro x y
    change (0, x + y) = (0 + 0, x + y)
    simp

def finiteLevelImage {F : Type*} [Field F] [NumberField F]
    (K : AddSubgroup (FiniteAdeleRing (𝓞 F) F)) :
    AddSubgroup (AdeleRing (𝓞 F) F ⧸ AdeleRing.principalSubgroup (𝓞 F) F) :=
  K.map ((QuotientAddGroup.mk' (AdeleRing.principalSubgroup (𝓞 F) F)).comp
    (finiteLevelFiniteInclusion F))

abbrev finiteLevelAdditiveQuotient {F : Type*} [Field F] [NumberField F]
    (K : AddSubgroup (FiniteAdeleRing (𝓞 F) F)) :=
  (AdeleRing (𝓞 F) F ⧸ AdeleRing.principalSubgroup (𝓞 F) F) ⧸ finiteLevelImage K

private theorem existsOpenDiagonalZero (F : Type*) [Field F] [NumberField F] :
    ∃ U : Set (AdeleRing (𝓞 F) F), IsOpen U ∧ (0 : AdeleRing (𝓞 F) F) ∈ U ∧
      (algebraMap F (AdeleRing (𝓞 F) F)) ⁻¹' U = ({0} : Set F) := by
  classical
  let L := mixedEmbedding.integerLattice F
  obtain ⟨W, hW, hWL⟩ :=
    (isOpen_induced_iff.mp (isOpen_discrete ({0} : Set L)))
  have hW0 : (0 : mixedEmbedding.mixedSpace F) ∈ W := by
    have h : (0 : L) ∈ Subtype.val ⁻¹' W := by
      rw [hWL]
      exact Set.mem_singleton 0
    exact h
  have hc : Continuous (InfiniteAdeleRing.ringEquiv_mixedSpace F) := by
    apply Continuous.prodMk
    · apply continuous_pi
      intro v
      exact (InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal v.2).continuous.comp
        (continuous_apply v.1)
    · apply continuous_pi
      intro v
      exact (InfinitePlace.Completion.isometry_extensionEmbedding v.1).continuous.comp
        (continuous_apply v.1)
  let U : Set (AdeleRing (𝓞 F) F) :=
    (InfiniteAdeleRing.ringEquiv_mixedSpace F ⁻¹' W) ×ˢ
      (integralFiniteAdeles F : Set (FiniteAdeleRing (𝓞 F) F))
  have hO : IsOpen (integralFiniteAdeles F : Set (FiniteAdeleRing (𝓞 F) F)) := by
    exact RestrictedProduct.isOpen_forall_mem
      (R := fun v : HeightOneSpectrum (𝓞 F) => v.adicCompletion F)
      (A := fun v => (v.adicCompletionIntegers F : Set _))
      (fun v => Valued.isOpen_valuationSubring _)
  refine ⟨U, (hW.preimage hc).prod hO, ?_, ?_⟩
  · constructor
    · change InfiniteAdeleRing.ringEquiv_mixedSpace F 0 ∈ W
      simpa only [map_zero] using hW0
    · exact (integralFiniteAdeles F).zero_mem
  · ext x
    constructor
    · intro hx
      have hfinite : ∀ v : IsDedekindDomain.HeightOneSpectrum (RingOfIntegers F),
          v.valuation F x ≤ 1 := by
        intro v
        have hv := hx.2 v
        change (x : v.adicCompletion F) ∈ v.adicCompletionIntegers F at hv
        simpa only [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers,
          IsDedekindDomain.HeightOneSpectrum.adicCompletion.valued_coe] using hv
      obtain ⟨r, hr⟩ :=
        IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one F x hfinite
      have hL : mixedEmbedding F x ∈ L := by
        exact ⟨r, congrArg (mixedEmbedding F) hr⟩
      have hsmall : mixedEmbedding F x ∈ W := by
        rw [InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp]
        exact hx.1
      have hz : (⟨mixedEmbedding F x, hL⟩ : L) = 0 := by
        have hm : (⟨mixedEmbedding F x, hL⟩ : L) ∈ Subtype.val ⁻¹' W := hsmall
        rwa [hWL, Set.mem_singleton_iff] at hm
      apply Set.mem_singleton_iff.mpr
      apply NumberField.mixedEmbedding_injective
      simpa using congrArg Subtype.val hz
    · intro hx
      rcases Set.mem_singleton_iff.mp hx with rfl
      simp only [Set.mem_preimage, map_zero]
      constructor
      · change InfiniteAdeleRing.ringEquiv_mixedSpace F 0 ∈ W
        simpa only [map_zero] using hW0
      · exact (integralFiniteAdeles F).zero_mem

theorem adelePrincipalSubgroup_discrete (F : Type*) [Field F] [NumberField F] :
    DiscreteTopology (AdeleRing.principalSubgroup (𝓞 F) F) := by
  obtain ⟨U, hU, hU0, hdiag⟩ := existsOpenDiagonalZero F
  apply discreteTopology_of_isOpen_singleton_zero
  have heq : (Subtype.val : AdeleRing.principalSubgroup (𝓞 F) F → AdeleRing (𝓞 F) F) ⁻¹' U = {0} := by
    ext a
    constructor
    · intro ha
      obtain ⟨x, hx⟩ := a.property
      have hx0 : x = 0 := by
        have hm : x ∈ (algebraMap F (AdeleRing (𝓞 F) F)) ⁻¹' U := by
          change algebraMap F (AdeleRing (𝓞 F) F) x ∈ U
          rwa [hx]
        rwa [hdiag, Set.mem_singleton_iff] at hm
      apply Set.mem_singleton_iff.mpr
      apply Subtype.ext
      change (a : AdeleRing (𝓞 F) F) = 0
      simpa only [hx0, map_zero] using hx.symm
    · intro ha
      rcases Set.mem_singleton_iff.mp ha with rfl
      exact hU0
  rw [← heq]
  exact hU.preimage continuous_subtype_val

theorem adelePrincipalSubgroup_isClosed (F : Type*) [Field F] [NumberField F] :
    IsClosed (AdeleRing.principalSubgroup (𝓞 F) F : Set (AdeleRing (𝓞 F) F)) := by
  haveI : DiscreteTopology (AdeleRing.principalSubgroup (𝓞 F) F) :=
    adelePrincipalSubgroup_discrete F
  haveI h1 : T2Space (InfiniteAdeleRing F) :=
    inferInstanceAs (T2Space ((v : InfinitePlace F) → v.Completion))
  haveI h2 : T2Space (FiniteAdeleRing (𝓞 F) F) :=
    inferInstanceAs (T2Space (Πʳ v : HeightOneSpectrum (𝓞 F),
      [v.adicCompletion F, v.adicCompletionIntegers F]))
  haveI : T2Space (AdeleRing (𝓞 F) F) :=
    inferInstanceAs (T2Space (InfiniteAdeleRing F × FiniteAdeleRing (𝓞 F) F))
  infer_instance

 def mixedHomeo (F : Type*) [Field F] [NumberField F] :
    InfiniteAdeleRing F ≃ₜ mixedEmbedding.mixedSpace F :=
  (Homeomorph.piEquivPiSubtypeProd (fun v : InfinitePlace F => IsReal v)
    (fun v => v.Completion)).trans
    ((Homeomorph.prodCongr
      (Homeomorph.piCongrRight (fun v =>
        (InfinitePlace.Completion.isometryEquivRealOfIsReal v.2).toHomeomorph))
      ((Homeomorph.piCongrRight (fun v =>
        (InfinitePlace.Completion.isometryEquivComplexOfIsComplex
          (not_isReal_iff_isComplex.mp v.2)).toHomeomorph)).trans
        (Homeomorph.piCongrLeft (Y := fun _ => ℂ)
          (Equiv.subtypeEquivRight (fun _ => not_isReal_iff_isComplex))))))
private theorem mixedHomeo_apply (F : Type*) [Field F] [NumberField F]
    (x : InfiniteAdeleRing F) : mixedHomeo F x = InfiniteAdeleRing.ringEquiv_mixedSpace F x := by
  rfl

theorem additiveAdeleQuotient_compactHausdorff (F : Type*) [Field F] [NumberField F] :
    CompactSpace (AdeleRing (𝓞 F) F ⧸ AdeleRing.principalSubgroup (𝓞 F) F) ∧
      T2Space (AdeleRing (𝓞 F) F ⧸ AdeleRing.principalSubgroup (𝓞 F) F) := by
  have hO : IsCompact (integralFiniteAdeles F : Set (FiniteAdeleRing (𝓞 F) F)) := by

    letI : ∀ v : HeightOneSpectrum (𝓞 F), CompactSpace (v.adicCompletionIntegers F) :=
      fun v => Valued.integer.properSpace_iff_compactSpace_integer.mp inferInstance
    change IsCompact {a : RestrictedProduct
      (fun v : HeightOneSpectrum (𝓞 F) => v.adicCompletion F)
      (fun v => (v.adicCompletionIntegers F : Set _)) Filter.cofinite | ∀ v, a.1 v ∈ v.adicCompletionIntegers F}
    have h := isCompact_range (RestrictedProduct.isEmbedding_structureMap
      (R := fun v : HeightOneSpectrum (𝓞 F) => v.adicCompletion F)
      (A := fun v => (v.adicCompletionIntegers F : Set _)) (𝓕 := Filter.cofinite)).continuous
    rw [RestrictedProduct.range_structureMap] at h
    convert h using 1 <;> rfl
  have hOpen : IsOpen (integralFiniteAdeles F : Set (FiniteAdeleRing (𝓞 F) F)) :=
    RestrictedProduct.isOpen_forall_mem (fun v => Valued.isOpen_valuationSubring _)
  let b := mixedEmbedding.latticeBasis F
  let e := mixedHomeo F
  let C := e ⁻¹' (b.parallelepiped : Set _)
  have hC : IsCompact C := e.isCompact_preimage.mpr b.parallelepiped.isCompact
  have hcover : (QuotientAddGroup.mk' (AdeleRing.principalSubgroup (𝓞 F) F)) ''
      (C ×ˢ (integralFiniteAdeles F : Set (FiniteAdeleRing (𝓞 F) F))) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro q
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective (AdeleRing.principalSubgroup (𝓞 F) F) q
    obtain ⟨r, k, hr⟩ := finiteAdele_strongApprox F (integralFiniteAdeles F) hOpen hO a.2
    have hrem : a.2 - algebraMap F (FiniteAdeleRing (𝓞 F) F) r ∈ integralFiniteAdeles F := by
      rw [hr, add_sub_cancel_left]
      exact k.property
    let y := e (a.1 - algebraMap F (InfiniteAdeleRing F) r)
    have hf : (ZSpan.floor b y : mixedEmbedding.mixedSpace F) ∈ mixedEmbedding.integerLattice F :=
      (mixedEmbedding.mem_span_latticeBasis F).mp (ZSpan.floor b y).property
    obtain ⟨s, hs⟩ := hf
    let z : F := r + (s : F)
    refine ⟨a - algebraMap F (AdeleRing (𝓞 F) F) z, ⟨?_, ?_⟩, ?_⟩
    · change e (a.1 - algebraMap F (InfiniteAdeleRing F) z) ∈ (b.parallelepiped : Set _)
      have hs' : mixedEmbedding F (s : F) = (ZSpan.floor b y : mixedEmbedding.mixedSpace F) := hs
      have hmap (x : InfiniteAdeleRing F) (t : F) :
          e (x - algebraMap F (InfiniteAdeleRing F) t) = e x - mixedEmbedding F t := by
        simp only [e, mixedHomeo_apply, map_sub, ← InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp]
      have hfrac : e (a.1 - algebraMap F (InfiniteAdeleRing F) z) = ZSpan.fract b y := by
        rw [ZSpan.fract_apply, ← hs']
        change e (a.1 - algebraMap F (InfiniteAdeleRing F) (r + (s : F))) =
          e (a.1 - algebraMap F (InfiniteAdeleRing F) r) - mixedEmbedding F (s : F)
        rw [hmap, hmap, map_add]
        abel
      rw [hfrac]
      exact ZSpan.fundamentalDomain_subset_parallelepiped b (ZSpan.fract_mem_fundamentalDomain b y)
    · change a.2 - algebraMap F (FiniteAdeleRing (𝓞 F) F) z ∈ integralFiniteAdeles F
      have hsfin : algebraMap F (FiniteAdeleRing (𝓞 F) F) (s : F) ∈ integralFiniteAdeles F := by
        intro v
        exact HeightOneSpectrum.coe_algebraMap_mem (RingOfIntegers F) F v s
      dsimp [z]
      rw [map_add, ← sub_sub]
      exact (integralFiniteAdeles F).sub_mem hrem hsfin
    · change QuotientAddGroup.mk (a - algebraMap F (AdeleRing (𝓞 F) F) z) = QuotientAddGroup.mk a
      apply QuotientAddGroup.eq_iff_sub_mem.mpr
      have hz : algebraMap F (AdeleRing (𝓞 F) F) z ∈ AdeleRing.principalSubgroup (𝓞 F) F := ⟨z, rfl⟩
      simpa only [sub_sub_cancel_left] using (AdeleRing.principalSubgroup (𝓞 F) F).neg_mem hz
  have hQ : CompactSpace (AdeleRing (𝓞 F) F ⧸ AdeleRing.principalSubgroup (𝓞 F) F) := by
    apply isCompact_univ_iff.mp
    rw [← hcover]
    exact (hC.prod hO).image QuotientAddGroup.continuous_mk
  haveI : IsClosed (AdeleRing.principalSubgroup (𝓞 F) F : Set (AdeleRing (𝓞 F) F)) :=
    adelePrincipalSubgroup_isClosed F
  exact ⟨hQ, inferInstance⟩

theorem finiteLevelImage_isCompact {F : Type*} [Field F] [NumberField F]
    (K : AddSubgroup (FiniteAdeleRing (𝓞 F) F))
    (hcompact : IsCompact (K : Set (FiniteAdeleRing (𝓞 F) F))) :
    IsCompact (finiteLevelImage K :
      Set (AdeleRing (𝓞 F) F ⧸ AdeleRing.principalSubgroup (𝓞 F) F)) := by
  rw [show (finiteLevelImage K : Set _) =
      ((QuotientAddGroup.mk' (AdeleRing.principalSubgroup (𝓞 F) F)).comp
        (finiteLevelFiniteInclusion F)) '' (K : Set (FiniteAdeleRing (𝓞 F) F)) from rfl]
  refine hcompact.image ?_
  exact (QuotientAddGroup.continuous_mk (N := AdeleRing.principalSubgroup (𝓞 F) F)).comp
    (by
      show Continuous (fun x : FiniteAdeleRing (𝓞 F) F => ((0, x) : AdeleRing (𝓞 F) F))
      fun_prop)

private theorem mixedHomeo_symm (F : Type*) [Field F] [NumberField F]
    (x : mixedEmbedding.mixedSpace F) : (mixedHomeo F).symm x =
      (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm x := by rfl

set_option backward.isDefEq.respectTransparency false in

theorem finiteLevel_torus_homeomorph {F : Type*} [Field F] [NumberField F]
    (K : AddSubgroup (FiniteAdeleRing (𝓞 F) F))
    (hcompact : IsCompact (K : Set (FiniteAdeleRing (𝓞 F) F)))
    (hopen : IsOpen (K : Set (FiniteAdeleRing (𝓞 F) F))) :
    ∃ e : (NumberField.mixedEmbedding.mixedSpace F ⧸
        (finiteLevelLattice K).toAddSubgroup) ≃ₜ+ finiteLevelAdditiveQuotient K,
      ∀ x : NumberField.mixedEmbedding.mixedSpace F,
        e (QuotientAddGroup.mk x) =
          (QuotientAddGroup.mk' (finiteLevelImage K))
            ((QuotientAddGroup.mk' (AdeleRing.principalSubgroup (𝓞 F) F))
              (((NumberField.InfiniteAdeleRing.ringEquiv_mixedSpace F).symm x, 0) :
                AdeleRing (𝓞 F) F)) := by
  unfold AdeleRing at *
  let P := AdeleRing.principalSubgroup (𝓞 F) F
  let q := QuotientAddGroup.mk' P
  let r := QuotientAddGroup.mk' (finiteLevelImage K)
  let i : mixedEmbedding.mixedSpace F →+ AdeleRing (𝓞 F) F :=
    { toFun := fun x => ((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm x, 0)
      map_zero' := by
        change ((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm 0, 0) = (0, 0)
        exact Prod.ext ((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm.map_zero) rfl
      map_add' := by
        intro x y
        change ((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm (x + y), 0) =
          ((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm x + (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm y, 0 + 0)
        exact Prod.ext ((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm.map_add x y) (zero_add _).symm }
  let f := r.comp (q.comp i)
  have hf : Continuous f := by
    apply QuotientAddGroup.continuous_mk.comp
    apply QuotientAddGroup.continuous_mk.comp
    have hi : Continuous (fun x : mixedEmbedding.mixedSpace F =>
        (((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm x, 0) : AdeleRing (𝓞 F) F)) := by
      exact ((mixedHomeo F).symm.continuous.congr (fun x => mixedHomeo_symm F x)).prodMk continuous_const
    exact hi
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨y', rfl⟩ := QuotientAddGroup.mk'_surjective (finiteLevelImage K) y
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective P y'
    obtain ⟨lam, k, hk⟩ := finiteAdele_strongApprox F K hopen hcompact a.2
    refine ⟨InfiniteAdeleRing.ringEquiv_mixedSpace F
      (a.1 - algebraMap F (InfiniteAdeleRing F) lam), ?_⟩
    change r (q (((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm
      (InfiniteAdeleRing.ringEquiv_mixedSpace F (a.1 - algebraMap F (InfiniteAdeleRing F) lam)), 0) : AdeleRing (𝓞 F) F)) = r (q a)
    rw [RingEquiv.symm_apply_apply]
    change r (q ((a.1 - algebraMap F (InfiniteAdeleRing F) lam, 0) : AdeleRing (𝓞 F) F)) = r (q a)
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    change q _ - q a ∈ finiteLevelImage K
    rw [← map_sub]
    have ha : (show AdeleRing (𝓞 F) F from (a.1 - algebraMap F (InfiniteAdeleRing F) lam, 0)) - a =
        - algebraMap F (AdeleRing (𝓞 F) F) lam + (show AdeleRing (𝓞 F) F from (0, -(k : FiniteAdeleRing (𝓞 F) F))) := by
      apply Prod.ext
      · change a.1 - algebraMap F (InfiniteAdeleRing F) lam - a.1 = -algebraMap F (InfiniteAdeleRing F) lam + 0
        abel
      · change 0 - a.2 = -algebraMap F (FiniteAdeleRing (𝓞 F) F) lam + -(k : FiniteAdeleRing (𝓞 F) F)
        rw [hk]
        abel
    rw [ha, map_add]
    have hlam : q (-algebraMap F (AdeleRing (𝓞 F) F) lam) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr (P.neg_mem ⟨lam, rfl⟩)
    rw [hlam, zero_add]
    exact ⟨-(k : FiniteAdeleRing (𝓞 F) F), K.neg_mem k.property, rfl⟩
  have hker : (finiteLevelLattice K).toAddSubgroup = f.ker := by
    ext x
    change x ∈ finiteLevelLattice K ↔ r (q (i x)) = 0
    change x ∈ finiteLevelLattice K ↔ (QuotientAddGroup.mk (q (i x)) : finiteLevelAdditiveQuotient K) = 0
    rw [QuotientAddGroup.eq_zero_iff]
    constructor
    · intro hx
      obtain ⟨lam, hlam, heq⟩ := (mem_finiteLevelLattice_iff K x).mp hx
      refine ⟨-algebraMap F (FiniteAdeleRing (𝓞 F) F) lam, K.neg_mem hlam, ?_⟩
      change q ((0, -algebraMap F (FiniteAdeleRing (𝓞 F) F) lam) : AdeleRing (𝓞 F) F) = q (i x)
      apply QuotientAddGroup.eq_iff_sub_mem.mpr
      have hdiff : (show AdeleRing (𝓞 F) F from (0, -algebraMap F (FiniteAdeleRing (𝓞 F) F) lam)) - i x =
          algebraMap F (AdeleRing (𝓞 F) F) (-lam) := by
        apply Prod.ext
        · change 0 - (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm x = algebraMap F (InfiniteAdeleRing F) (-lam)
          rw [← heq, InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp, RingEquiv.symm_apply_apply]
          simp
        · change -algebraMap F (FiniteAdeleRing (𝓞 F) F) lam - 0 = algebraMap F (FiniteAdeleRing (𝓞 F) F) (-lam)
          simp
      rw [hdiff]
      exact ⟨-lam, rfl⟩
    · rintro ⟨k, hk, heq⟩
      change q ((0, k) : AdeleRing (𝓞 F) F) = q (i x) at heq
      obtain ⟨lam, hlam⟩ := QuotientAddGroup.eq_iff_sub_mem.mp heq
      have harch : - (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm x = algebraMap F (InfiniteAdeleRing F) lam := by
        have h := (congrArg (fun a : AdeleRing (𝓞 F) F => a.1) hlam).symm
        change 0 - (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm x = algebraMap F (InfiniteAdeleRing F) lam at h
        simpa only [zero_sub] using h
      have hfin : algebraMap F (FiniteAdeleRing (𝓞 F) F) lam = k := by
        have h := congrArg (fun a : AdeleRing (𝓞 F) F => a.2) hlam
        change algebraMap F (FiniteAdeleRing (𝓞 F) F) lam = k - 0 at h
        simpa only [sub_zero] using h
      apply (mem_finiteLevelLattice_iff K x).mpr
      refine ⟨-lam, by rw [map_neg, hfin]; exact K.neg_mem hk, ?_⟩
      rw [map_neg, InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp, ← harch, map_neg,
        RingEquiv.apply_symm_apply, neg_neg]
  let e := QuotientAddGroup.liftEquiv (finiteLevelLattice K).toAddSubgroup hs hker
  have he : Continuous e :=
    (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr hf
  letI := finiteLevelLattice_discrete K hcompact hopen
  obtain ⟨hL, _⟩ := finiteLevelLattice_full_rank K hcompact hopen
  letI := hL
  letI : CompactSpace (mixedEmbedding.mixedSpace F ⧸ (finiteLevelLattice K).toAddSubgroup) := by
    apply isCompact_univ_iff.mp
    have hp := IsZLattice.isCompact_range_of_periodic (finiteLevelLattice K)
      (QuotientAddGroup.mk : mixedEmbedding.mixedSpace F → mixedEmbedding.mixedSpace F ⧸ (finiteLevelLattice K).toAddSubgroup)
      QuotientAddGroup.continuous_mk (by
        intro z w hw
        rw [QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff w).mpr hw, add_zero])
    simpa only [Set.range_eq_univ.mpr QuotientAddGroup.mk_surjective] using hp
  letI := (additiveAdeleQuotient_compactHausdorff F).2
  letI : IsClosed (finiteLevelImage K : Set (AdeleRing (𝓞 F) F ⧸ P)) :=
    (finiteLevelImage_isCompact K hcompact).isClosed
  letI : T2Space (finiteLevelAdditiveQuotient K) := inferInstance
  exact ⟨{ e with continuous_toFun := he
                  continuous_invFun := he.homeoOfEquivCompactToT2.continuous_invFun },
    fun x => QuotientAddGroup.liftEquiv_mk _ hs hker x⟩

private theorem latticeTorus {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℤ L) :
    Nonempty ((E ⧸ L.toAddSubgroup) ≃ₜ+ UnitAddTorus ι) := by
  let c := b.ofZLatticeBasis ℝ
  let f : E →+ UnitAddTorus ι :=
    { toFun := fun x i => (c.equivFun x i : UnitAddCircle)
      map_zero' := by ext i; simp
      map_add' := by intro x y; ext i; simp }
  have hf : Continuous f := by
    apply continuous_pi
    intro i
    exact QuotientAddGroup.continuous_mk.comp
      ((continuous_apply i).comp c.equivFun.toContinuousLinearEquiv.continuous)
  have hs : Function.Surjective f := by
    intro y
    have hy (i : ι) : ∃ r : ℝ, (r : UnitAddCircle) = y i :=
      QuotientAddGroup.mk_surjective (y i)
    choose r hr using hy
    refine ⟨c.equivFun.symm r, ?_⟩
    ext i
    change (c.equivFun (c.equivFun.symm r) i : UnitAddCircle) = y i
    rw [LinearEquiv.apply_symm_apply]
    exact hr i
  have hk : L.toAddSubgroup = f.ker := by
    ext x
    change x ∈ L ↔ f x = 0
    rw [← b.ofZLatticeBasis_span ℝ, c.mem_span_iff_repr_mem ℤ]
    constructor
    · intro hx
      ext i
      obtain ⟨n, hn⟩ := hx i
      apply (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr
      exact ⟨n, by simpa [c, f, Module.Basis.equivFun_apply] using hn⟩
    · intro hx i
      have hi : (c.equivFun x i : UnitAddCircle) = 0 := congrFun hx i
      obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hi
      exact ⟨n, by simpa [Module.Basis.equivFun_apply] using hn⟩
  let e := QuotientAddGroup.liftEquiv L.toAddSubgroup hs hk
  have he : Continuous e := by
    apply (QuotientAddGroup.isQuotientMap_mk L.toAddSubgroup).continuous_iff.mpr
    exact hf
  have hcomp : CompactSpace (E ⧸ L.toAddSubgroup) := by
    apply isCompact_univ_iff.mp
    have hp := IsZLattice.isCompact_range_of_periodic L
      (QuotientAddGroup.mk : E → E ⧸ L.toAddSubgroup)
      QuotientAddGroup.continuous_mk (by
        intro z w hw
        rw [QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff w).mpr hw, add_zero])
    simpa only [Set.range_eq_univ.mpr QuotientAddGroup.mk_surjective] using hp
  letI := hcomp
  exact ⟨{ e with continuous_toFun := he
                  continuous_invFun := he.homeoOfEquivCompactToT2.continuous_invFun }⟩

theorem finiteLevel_single_torus {F : Type*} [Field F] [NumberField F]
    (K : AddSubgroup (FiniteAdeleRing (𝓞 F) F))
    (hcompact : IsCompact (K : Set (FiniteAdeleRing (𝓞 F) F)))
    (hopen : IsOpen (K : Set (FiniteAdeleRing (𝓞 F) F))) :
    ConnectedSpace (finiteLevelAdditiveQuotient K) ∧
      CompactSpace (finiteLevelAdditiveQuotient K) ∧
      T2Space (finiteLevelAdditiveQuotient K) ∧
      Nonempty (finiteLevelAdditiveQuotient K ≃ₜ+
        UnitAddTorus (Fin (Module.finrank ℚ F))) := by
  letI := finiteLevelLattice_discrete K hcompact hopen
  obtain ⟨hL, hrank⟩ := finiteLevelLattice_full_rank K hcompact hopen
  letI := hL
  letI := ZLattice.module_finite ℝ (finiteLevelLattice K)
  letI := ZLattice.module_free ℝ (finiteLevelLattice K)
  obtain ⟨t⟩ := latticeTorus (finiteLevelLattice K)
    (Module.finBasisOfFinrankEq ℤ (finiteLevelLattice K) hrank)
  obtain ⟨e, he⟩ := finiteLevel_torus_homeomorph K hcompact hopen
  let g := e.symm.trans t
  letI : ConnectedSpace (finiteLevelAdditiveQuotient K) := g.symm.surjective.connectedSpace g.symm.continuous
  letI : CompactSpace (finiteLevelAdditiveQuotient K) := g.symm.toHomeomorph.compactSpace
  letI : T2Space (finiteLevelAdditiveQuotient K) := g.symm.toHomeomorph.t2Space
  exact ⟨inferInstance, inferInstance, inferInstance, ⟨g⟩⟩

end
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.Additive.FiniteLevelDetection
section







namespace DedekindZetaZeroFree.AdelicSeparation

open scoped NumberField
open NumberField IsDedekindDomain

theorem nonzero_survives_finiteLevel
    (F : Type) [Field F] [NumberField F]
    (q : AdeleRing (𝓞 F) F ⧸ AdeleRing.principalSubgroup (𝓞 F) F) (hq : q ≠ 0) :
    ∃ K : AddSubgroup (FiniteAdeleRing (𝓞 F) F),
      IsCompact (K : Set (FiniteAdeleRing (𝓞 F) F)) ∧
      IsOpen (K : Set (FiniteAdeleRing (𝓞 F) F)) ∧
      (QuotientAddGroup.mk' (finiteLevelImage K)) q ≠ 0 := by
  haveI := (additiveAdeleQuotient_compactHausdorff F).2
  let f := (QuotientAddGroup.mk' (AdeleRing.principalSubgroup (𝓞 F) F)).comp
    (finiteLevelFiniteInclusion F)
  have hf : Continuous f := by
    exact (QuotientAddGroup.continuous_mk (N := AdeleRing.principalSubgroup (𝓞 F) F)).comp
      (by
        show Continuous (fun x : FiniteAdeleRing (𝓞 F) F => ((0, x) : AdeleRing (𝓞 F) F))
        fun_prop)
  let U := f ⁻¹' ({q}ᶜ)
  have hU : U ∈ nhds (0 : FiniteAdeleRing (𝓞 F) F) := by
    apply (isClosed_singleton.isOpen_compl.preimage hf).mem_nhds
    change f 0 ≠ q
    simpa using hq.symm
  obtain ⟨K, hKc, hKo, hKU⟩ := finiteAdeles_compactOpen_basis_zero F U hU
  refine ⟨K, hKc, hKo, ?_⟩
  intro hzero
  have hmem : q ∈ finiteLevelImage K := (QuotientAddGroup.eq_zero_iff q).mp hzero
  obtain ⟨a, ha, heq⟩ := hmem
  have hne := hKU ha
  change f a ≠ q at hne
  exact hne heq

end DedekindZetaZeroFree.AdelicSeparation

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.UniformSmoothLevelFamilies
section






namespace DedekindZetaZeroFree
noncomputable section
open scoped NumberField Classical ContDiff
open NumberField IsDedekindDomain

abbrev SmoothAdeleQuotient (F : Type*) [Field F] [NumberField F] :=
  AdeleRing (𝓞 F) F ⧸ AdeleRing.principalSubgroup (𝓞 F) F

abbrev SmoothLevelTorus {F : Type*} [Field F] [NumberField F]
    (K : AddSubgroup (FiniteAdeleRing (𝓞 F) F)) :=
  mixedEmbedding.mixedSpace F ⧸ (finiteLevelLattice K).toAddSubgroup

def smoothArchInclusion (F : Type*) [Field F] [NumberField F]
    (x : mixedEmbedding.mixedSpace F) : SmoothAdeleQuotient F :=
  QuotientAddGroup.mk (((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm x, 0) :
    AdeleRing (𝓞 F) F)

def HasSmoothAdditiveLevel {F : Type*} [Field F] [NumberField F]
    (K : AddSubgroup (FiniteAdeleRing (𝓞 F) F))
    (f : SmoothAdeleQuotient F → ℂ) : Prop :=
  ∀ (q : SmoothAdeleQuotient F) (h : finiteLevelImage K), f (q + h) = f q

def smoothLevelPullback {F : Type*} [Field F] [NumberField F]
    (K : AddSubgroup (FiniteAdeleRing (𝓞 F) F))
    (f : SmoothAdeleQuotient F → ℂ) (t : SmoothLevelTorus K) : ℂ :=
  f (smoothArchInclusion F (Quotient.out t))

def smoothArchJet {F : Type*} [Field F] [NumberField F]
    (n : ℕ) (f : SmoothAdeleQuotient F → ℂ) (q : SmoothAdeleQuotient F) :=
  iteratedFDeriv ℝ n (fun x : mixedEmbedding.mixedSpace F =>
    f (q + smoothArchInclusion F x)) 0

def IsArchSmooth {F : Type*} [Field F] [NumberField F]
    (f : SmoothAdeleQuotient F → ℂ) : Prop :=
  Continuous f ∧
    (∀ q, ContDiff ℝ ∞ (fun x : mixedEmbedding.mixedSpace F =>
      f (q + smoothArchInclusion F x))) ∧
    ∀ n : ℕ, Continuous (smoothArchJet n f)

def IsLevelTorusSmooth {F : Type*} [Field F] [NumberField F]
    (K : AddSubgroup (FiniteAdeleRing (𝓞 F) F))
    (g : SmoothLevelTorus K → ℂ) : Prop :=
  ContDiff ℝ ∞ (fun x : mixedEmbedding.mixedSpace F => g (QuotientAddGroup.mk x))

private theorem smoothArchInclusion_add {F : Type*} [Field F] [NumberField F]
    (x y : mixedEmbedding.mixedSpace F) :
    smoothArchInclusion F (x + y) = smoothArchInclusion F x + smoothArchInclusion F y := by
  let i : mixedEmbedding.mixedSpace F →+ AdeleRing (𝓞 F) F :=
    { toFun := fun x => ((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm x, 0)
      map_zero' := by
        exact Prod.ext (map_zero (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm) rfl
      map_add' := by
        intros a b
        change ((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm (a + b),
          (0 : FiniteAdeleRing (𝓞 F) F)) =
          ((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm a +
            (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm b, 0 + 0)
        simp only [map_add, add_zero] }
  exact (((QuotientAddGroup.mk' (AdeleRing.principalSubgroup (𝓞 F) F)).comp i).map_add x y)

private theorem smoothArchInclusion_lattice {F : Type*} [Field F] [NumberField F]
    (K : AddSubgroup (FiniteAdeleRing (𝓞 F) F))
    (x : mixedEmbedding.mixedSpace F) (hx : x ∈ finiteLevelLattice K) :
    smoothArchInclusion F x ∈ finiteLevelImage K := by
  obtain ⟨a, ha, rfl⟩ := (mem_finiteLevelLattice_iff K x).mp hx
  refine ⟨-algebraMap F (FiniteAdeleRing (𝓞 F) F) a, K.neg_mem ha, ?_⟩
  change QuotientAddGroup.mk ((0, -algebraMap F (FiniteAdeleRing (𝓞 F) F) a) :
      AdeleRing (𝓞 F) F) = smoothArchInclusion F (mixedEmbedding F a)
  apply (QuotientAddGroup.eq_iff_sub_mem
    (G := AdeleRing (𝓞 F) F) (N := AdeleRing.principalSubgroup (𝓞 F) F)).mpr
  refine ⟨-a, ?_⟩
  change (algebraMap F (InfiniteAdeleRing F) (-a),
    algebraMap F (FiniteAdeleRing (𝓞 F) F) (-a)) =
    (0 - (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm (mixedEmbedding F a),
      -algebraMap F (FiniteAdeleRing (𝓞 F) F) a - 0)
  rw [InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp]
  simp only [map_neg, RingEquiv.symm_apply_apply, zero_sub, sub_zero]

private theorem smoothLevel_periodic {F : Type*} [Field F] [NumberField F]
    (K : AddSubgroup (FiniteAdeleRing (𝓞 F) F))
    (f : SmoothAdeleQuotient F → ℂ) (hf : HasSmoothAdditiveLevel K f)
    (x y : mixedEmbedding.mixedSpace F)
    (hxy : (QuotientAddGroup.mk x : SmoothLevelTorus K) = QuotientAddGroup.mk y) :
    f (smoothArchInclusion F x) = f (smoothArchInclusion F y) := by
  have hmem := smoothArchInclusion_lattice K (x - y)
    (QuotientAddGroup.eq_iff_sub_mem.mp hxy)
  have heq := hf (smoothArchInclusion F y) ⟨smoothArchInclusion F (x - y), hmem⟩
  simpa only [← smoothArchInclusion_add, add_sub_cancel] using heq

theorem smoothLevelPullback_mk {F : Type*} [Field F] [NumberField F]
    (K : AddSubgroup (FiniteAdeleRing (𝓞 F) F))
    (f : SmoothAdeleQuotient F → ℂ) (hf : HasSmoothAdditiveLevel K f)
    (x : mixedEmbedding.mixedSpace F) :
    smoothLevelPullback K f (QuotientAddGroup.mk x) = f (smoothArchInclusion F x) := by
  exact smoothLevel_periodic K f hf _ x (Quotient.out_eq _)

private theorem smooth_level_eq {F : Type*} [Field F] [NumberField F]
    (K : AddSubgroup (FiniteAdeleRing (𝓞 F) F)) {Y : Type*}
    (f : SmoothAdeleQuotient F → Y)
    (hf : ∀ q (h : finiteLevelImage K), f (q + h) = f q)
    {q r : SmoothAdeleQuotient F}
    (hqr : (QuotientAddGroup.mk q : finiteLevelAdditiveQuotient K) =
      QuotientAddGroup.mk r) : f q = f r := by
  have hm := QuotientAddGroup.eq_iff_sub_mem.mp hqr
  simpa only [add_sub_cancel] using hf r ⟨q - r, hm⟩

private theorem smooth_level_representative {F : Type*} [Field F] [NumberField F]
    (K : AddSubgroup (FiniteAdeleRing (𝓞 F) F))
    (hcompact : IsCompact (K : Set (FiniteAdeleRing (𝓞 F) F)))
    (hopen : IsOpen (K : Set (FiniteAdeleRing (𝓞 F) F)))
    (q : SmoothAdeleQuotient F) :
    ∃ x : mixedEmbedding.mixedSpace F,
      (QuotientAddGroup.mk q : finiteLevelAdditiveQuotient K) =
        QuotientAddGroup.mk (smoothArchInclusion F x) := by
  obtain ⟨e, he⟩ := finiteLevel_torus_homeomorph K hcompact hopen
  obtain ⟨t, ht⟩ := e.surjective (QuotientAddGroup.mk q)
  induction t using QuotientAddGroup.induction_on with
  | H x => exact ⟨x, ht.symm.trans (he x)⟩

private theorem smooth_archJet_level {F : Type*} [Field F] [NumberField F]
    (K : AddSubgroup (FiniteAdeleRing (𝓞 F) F))
    (f : SmoothAdeleQuotient F → ℂ) (hf : HasSmoothAdditiveLevel K f) (n : ℕ) :
    ∀ q (h : finiteLevelImage K), smoothArchJet n f (q + h) = smoothArchJet n f q := by
  intro q h
  unfold smoothArchJet
  congr 1
  funext x
  simpa only [add_assoc, add_comm (h : SmoothAdeleQuotient F) (smoothArchInclusion F x)] using
    hf (q + smoothArchInclusion F x) h

private theorem smooth_family_continuous_iff {F : Type*} [Field F] [NumberField F]
    (K : AddSubgroup (FiniteAdeleRing (𝓞 F) F))
    (hcompact : IsCompact (K : Set (FiniteAdeleRing (𝓞 F) F)))
    (hopen : IsOpen (K : Set (FiniteAdeleRing (𝓞 F) F)))
    {P Y : Type*} [TopologicalSpace P] [TopologicalSpace Y]
    (f : P × SmoothAdeleQuotient F → Y)
    (hf : ∀ p q (h : finiteLevelImage K), f (p, q + h) = f (p, q)) :
    Continuous f ↔ Continuous (fun z : P × mixedEmbedding.mixedSpace F =>
      f (z.1, smoothArchInclusion F z.2)) := by
  obtain ⟨e, he⟩ := finiteLevel_torus_homeomorph K hcompact hopen
  let d : P × finiteLevelAdditiveQuotient K → Y :=
    fun z => f (z.1, Quotient.out z.2)
  have hd (p : P) (q : SmoothAdeleQuotient F) :
      d (p, QuotientAddGroup.mk q) = f (p, q) :=
    smooth_level_eq K (fun q => f (p, q)) (hf p) (Quotient.out_eq _)
  have hdE (p : P) (x : mixedEmbedding.mixedSpace F) :
      d (p, e (QuotientAddGroup.mk x)) = f (p, smoothArchInclusion F x) := by
    rw [he x]; exact hd p _
  have hQ := (IsOpenQuotientMap.id (X := P)).prodMap
    (QuotientAddGroup.isOpenQuotientMap_mk (N := finiteLevelImage K))
  have hE := (IsOpenQuotientMap.id (X := P)).prodMap
    (e.toHomeomorph.isOpenQuotientMap.comp
      (QuotientAddGroup.isOpenQuotientMap_mk
        (N := (finiteLevelLattice K).toAddSubgroup)))
  have h1 : Continuous f ↔ Continuous d := by
    have heq : d ∘ Prod.map id QuotientAddGroup.mk = f :=
      funext (fun z => hd z.1 z.2)
    rw [← hQ.continuous_comp_iff, heq]
  have heq : d ∘ Prod.map id (e.toHomeomorph ∘ QuotientAddGroup.mk) =
      (fun z => f (z.1, smoothArchInclusion F z.2)) :=
    funext (fun z => hdE z.1 z.2)
  rw [h1, ← hE.continuous_comp_iff, heq]

private theorem smooth_continuous_iff {F : Type*} [Field F] [NumberField F]
    (K : AddSubgroup (FiniteAdeleRing (𝓞 F) F))
    (hcompact : IsCompact (K : Set (FiniteAdeleRing (𝓞 F) F)))
    (hopen : IsOpen (K : Set (FiniteAdeleRing (𝓞 F) F)))
    {Y : Type*} [TopologicalSpace Y] (f : SmoothAdeleQuotient F → Y)
    (hf : ∀ q (h : finiteLevelImage K), f (q + h) = f q) :
    Continuous f ↔ Continuous (fun x => f (smoothArchInclusion F x)) := by
  have h := smooth_family_continuous_iff K hcompact hopen
    (P := Unit) (fun z => f z.2) (fun _ => hf)
  constructor
  · intro hc
    exact (h.mp (hc.comp continuous_snd)).comp ((continuous_const (y := ())).prodMk continuous_id)
  · intro hc
    exact (h.mpr (hc.comp continuous_snd)).comp ((continuous_const (y := ())).prodMk continuous_id)

private theorem smooth_archJet_inclusion {F : Type*} [Field F] [NumberField F]
    (f : SmoothAdeleQuotient F → ℂ) (n : ℕ) (x : mixedEmbedding.mixedSpace F) :
    smoothArchJet n f (smoothArchInclusion F x) =
      iteratedFDeriv ℝ n (fun x => f (smoothArchInclusion F x)) x := by
  unfold smoothArchJet
  simp_rw [← smoothArchInclusion_add]
  simpa only [add_zero] using iteratedFDeriv_comp_add_left n x
    (0 : mixedEmbedding.mixedSpace F) (f := fun x => f (smoothArchInclusion F x))

theorem finiteLevel_smooth_iff {F : Type*} [Field F] [NumberField F]
    (K : AddSubgroup (FiniteAdeleRing (𝓞 F) F))
    (hcompact : IsCompact (K : Set (FiniteAdeleRing (𝓞 F) F)))
    (hopen : IsOpen (K : Set (FiniteAdeleRing (𝓞 F) F)))
    (f : SmoothAdeleQuotient F → ℂ) (hf : HasSmoothAdditiveLevel K f) :
    IsArchSmooth f ↔ IsLevelTorusSmooth K (smoothLevelPullback K f) := by
  have hfun : (fun x : mixedEmbedding.mixedSpace F =>
      smoothLevelPullback K f (QuotientAddGroup.mk x)) =
      (fun x => f (smoothArchInclusion F x)) :=
    funext (smoothLevelPullback_mk K f hf)
  unfold IsLevelTorusSmooth
  rw [hfun]
  constructor
  · intro hs
    have h := hs.2.1 0
    simpa only [smoothArchInclusion, map_zero, zero_add] using h
  · intro hs
    refine ⟨(smooth_continuous_iff K hcompact hopen f hf).mpr hs.continuous, ?_, ?_⟩
    · intro q
      obtain ⟨a, ha⟩ := smooth_level_representative K hcompact hopen q
      have heq : (fun x : mixedEmbedding.mixedSpace F => f (q + smoothArchInclusion F x)) =
          (fun x => f (smoothArchInclusion F (a + x))) := by
        funext x
        rw [smoothArchInclusion_add]
        apply smooth_level_eq K f hf
        exact congrArg (fun t : finiteLevelAdditiveQuotient K =>
          t + QuotientAddGroup.mk (smoothArchInclusion F x)) ha
      rw [heq]
      exact hs.comp (contDiff_const.add contDiff_id)
    · intro n
      apply (smooth_continuous_iff K hcompact hopen (smoothArchJet n f)
        (smooth_archJet_level K f hf n)).mpr
      simpa only [smooth_archJet_inclusion] using
        hs.continuous_iteratedFDeriv (m := n) (by simp)

def IsUniformArchSmoothFamily {F : Type*} [Field F] [NumberField F]
    {P : Type*} [TopologicalSpace P]
    (f : P × SmoothAdeleQuotient F → ℂ)
    (B : (n : ℕ) → (Fin n → mixedEmbedding.mixedSpace F) → ℝ) : Prop :=
  Continuous f ∧
    (∀ p : P, IsArchSmooth (fun q => f (p, q))) ∧
    (∀ n : ℕ, Continuous (fun z : P × SmoothAdeleQuotient F =>
      smoothArchJet n (fun q => f (z.1, q)) z.2)) ∧
    ∀ (n : ℕ) (v : Fin n → mixedEmbedding.mixedSpace F)
      (p : P) (q : SmoothAdeleQuotient F),
      ‖smoothArchJet n (fun q' => f (p, q')) q v‖ ≤ B n v

end
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Fourier.AdelicFiniteLevelTorus
section







noncomputable section
namespace DedekindZetaZeroFree.ThetaAdditiveFourier.FiniteLevelDescent
open NumberField IsDedekindDomain MeasureTheory
open scoped NumberField Classical

variable {F : Type*} [Field F] [NumberField F]
  (K : AddSubgroup (FiniteAdeleRing (𝓞 F) F))

def descend (f : SmoothAdeleQuotient F → ℂ) : finiteLevelAdditiveQuotient K → ℂ :=
  fun t => f (Quotient.out t)

theorem descend_mk (f : SmoothAdeleQuotient F → ℂ)
    (hf : HasSmoothAdditiveLevel K f) (q : SmoothAdeleQuotient F) :
    descend K f (QuotientAddGroup.mk q) = f q := by
  obtain ⟨r, hr⟩ := QuotientAddGroup.mk_out_eq_add (finiteLevelImage K) q
  unfold descend
  rw [hr]
  exact hf q r

theorem continuous_descend_family {P : Type*} [TopologicalSpace P]
    (f : P × SmoothAdeleQuotient F → ℂ)
    (hf : ∀ p, HasSmoothAdditiveLevel K (fun q => f (p, q)))
    (hc : Continuous f) :
    Continuous (fun z : P × finiteLevelAdditiveQuotient K =>
      descend K (fun q => f (z.1, q)) z.2) := by
  apply ((IsOpenQuotientMap.id (X := P)).prodMap
    (QuotientAddGroup.isOpenQuotientMap_mk (N := finiteLevelImage K))).continuous_comp_iff.mp
  convert hc using 1
  funext z
  exact descend_mk K (fun q => f (z.1, q)) (hf z.1) z.2

def torusFamily {d P : Type*} [TopologicalSpace P]
    (e : finiteLevelAdditiveQuotient K ≃ₜ+ UnitAddTorus d)
    (f : P × SmoothAdeleQuotient F → ℂ) : P → UnitAddTorus d → ℂ :=
  fun p t => descend K (fun q => f (p, q)) (e.symm t)

theorem torusFamily_mk {d P : Type*} [TopologicalSpace P]
    (e : finiteLevelAdditiveQuotient K ≃ₜ+ UnitAddTorus d)
    (f : P × SmoothAdeleQuotient F → ℂ)
    (hf : ∀ p, HasSmoothAdditiveLevel K (fun q => f (p, q)))
    (p : P) (q : SmoothAdeleQuotient F) :
    torusFamily K e f p (e (QuotientAddGroup.mk q)) = f (p, q) := by
  simp only [torusFamily, e.symm_apply_apply]
  exact descend_mk K _ (hf p) q

theorem continuous_torusFamily {d P : Type*} [TopologicalSpace P]
    (e : finiteLevelAdditiveQuotient K ≃ₜ+ UnitAddTorus d)
    (f : P × SmoothAdeleQuotient F → ℂ)
    (hf : ∀ p, HasSmoothAdditiveLevel K (fun q => f (p, q)))
    (hc : Continuous f) :
    Continuous (fun z : P × UnitAddTorus d => torusFamily K e f z.1 z.2) := by
  exact (continuous_descend_family K f hf hc).comp
    (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd))

section Haar
variable {d : Type*} [Fintype d]

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

def coordinateMap (e : finiteLevelAdditiveQuotient K ≃ₜ+ UnitAddTorus d) :
    SmoothAdeleQuotient F →+ UnitAddTorus d :=
  e.toAddEquiv.toAddMonoidHom.comp (QuotientAddGroup.mk' (finiteLevelImage K))

end Haar

end DedekindZetaZeroFree.ThetaAdditiveFourier.FiniteLevelDescent

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Haar.ReferenceMeasure
section








noncomputable section

open scoped NumberField Classical
open NumberField IsDedekindDomain MeasureTheory TopologicalSpace

namespace DedekindZetaZeroFree.KPAdelicHaarReference

variable (F : Type) [Field F] [NumberField F]

instance infiniteAdeles_measurableSpace : MeasurableSpace (InfiniteAdeleRing F) := borel _

instance infiniteAdeles_borelSpace : BorelSpace (InfiniteAdeleRing F) := ⟨rfl⟩

private theorem halfDifferentFactor_eq_one_of_not_mem
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hS : localDifferentSupport F ⊆ (S : Set (HeightOneSpectrum (𝓞 F))))
    (v : HeightOneSpectrum (𝓞 F)) (hv : v ∉ S) :
    localHalfDifferentFactor F v = 1 := by
  simp [localHalfDifferentFactor, localDifferentExponent_eq_zero_of_not_mem F S hS v hv]

def referenceMass : ℝ :=
  ∏ᶠ v : HeightOneSpectrum (𝓞 F), localHalfDifferentFactor F v

theorem referenceMass_eq_prod
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hS : localDifferentSupport F ⊆ (S : Set (HeightOneSpectrum (𝓞 F)))) :
    referenceMass F = ∏ v ∈ S, localHalfDifferentFactor F v := by
  classical
  apply finprod_eq_prod_of_mulSupport_subset
  intro v hv
  by_contra h
  exact hv (halfDifferentFactor_eq_one_of_not_mem F S hS v h)

theorem referenceMass_pos : 0 < referenceMass F := by
  rw [referenceMass_eq_prod F (finite_localDifferentSupport F).toFinset (by simp)]
  exact Finset.prod_pos (fun v _ => localHalfDifferentFactor_pos F v)

def integralPositiveCompacts : PositiveCompacts (KPAdelicTopology.FiniteAdeles F) :=
  ⟨⟨(KPAdelicTopology.integralAdeles F : Set (KPAdelicTopology.FiniteAdeles F)),
      KPAdelicTopology.integralAdeles_isCompact F⟩, by
    rw [(KPAdelicTopology.integralAdeles_isOpen F).interior_eq]
    exact ⟨0, (KPAdelicTopology.integralAdeles F).zero_mem⟩⟩

@[simp] theorem coe_integralPositiveCompacts :
    (integralPositiveCompacts F : Set (KPAdelicTopology.FiniteAdeles F)) =
      (KPAdelicTopology.integralAdeles F : Set (KPAdelicTopology.FiniteAdeles F)) := rfl

def finiteMeasure : Measure (KPAdelicTopology.FiniteAdeles F) :=
  ENNReal.ofReal (referenceMass F) • Measure.addHaarMeasure (integralPositiveCompacts F)

instance finiteMeasure_isAddHaarMeasure : (finiteMeasure F).IsAddHaarMeasure := by
  unfold finiteMeasure
  apply Measure.IsAddHaarMeasure.smul
  · exact ENNReal.ofReal_ne_zero_iff.mpr (referenceMass_pos F)
  · exact ENNReal.ofReal_ne_top

instance finiteMeasure_regular : (finiteMeasure F).Regular := by
  unfold finiteMeasure
  exact Measure.Regular.smul ENNReal.ofReal_ne_top

instance finiteMeasure_isFiniteMeasureOnCompacts :
    IsFiniteMeasureOnCompacts (finiteMeasure F) := by
  unfold finiteMeasure
  exact IsFiniteMeasureOnCompacts.smul _ ENNReal.ofReal_ne_top

instance finiteMeasure_sigmaFinite : SigmaFinite (finiteMeasure F) := by
  infer_instance

def infiniteMeasure : Measure (InfiniteAdeleRing F) :=
  Measure.map (PoissonArch.infiniteAdeleToSpace F).symm (PoissonArch.traceMeasure F)

instance infiniteMeasure_isAddHaarMeasure : (infiniteMeasure F).IsAddHaarMeasure := by
  haveI : (PoissonArch.traceMeasure F).IsAddHaarMeasure := by
    unfold PoissonArch.traceMeasure
    exact Measure.IsAddHaarMeasure.smul _
      (ENNReal.ofReal_ne_zero_iff.mpr (PoissonArch.haarScalar_pos F)) ENNReal.ofReal_ne_top
  exact (PoissonArch.infiniteAdeleToSpace F).symm.isAddHaarMeasure_map _

instance infiniteMeasure_regular : (infiniteMeasure F).Regular := by
  haveI : (PoissonArch.traceMeasure F).Regular := by
    unfold PoissonArch.traceMeasure
    exact Measure.Regular.smul ENNReal.ofReal_ne_top
  exact Measure.Regular.map (PoissonArch.infiniteAdeleToSpace F).symm.toHomeomorph

instance infiniteMeasure_isFiniteMeasureOnCompacts :
    IsFiniteMeasureOnCompacts (infiniteMeasure F) := by
  infer_instance

instance infiniteMeasure_sigmaFinite : SigmaFinite (infiniteMeasure F) := by
  haveI : SecondCountableTopology (InfiniteAdeleRing F) :=
    (PoissonArch.infiniteAdeleToSpace F).toHomeomorph.isEmbedding.secondCountableTopology
  infer_instance

def adelicMeasure : Measure (KPAdelicTopology.Adeles F) :=
  Measure.map
    (fun x : InfiniteAdeleRing F × KPAdelicTopology.FiniteAdeles F =>
      (x : KPAdelicTopology.Adeles F))
    ((infiniteMeasure F).prod (finiteMeasure F))

set_option backward.isDefEq.respectTransparency false in
instance adelicMeasure_isAddHaarMeasure : (adelicMeasure F).IsAddHaarMeasure := by
  haveI : SecondCountableTopology (InfiniteAdeleRing F) :=
    (PoissonArch.infiniteAdeleToSpace F).toHomeomorph.isEmbedding.secondCountableTopology
  let e : (InfiniteAdeleRing F × KPAdelicTopology.FiniteAdeles F) ≃+
      KPAdelicTopology.Adeles F := AddEquiv.refl _
  change (Measure.map e ((infiniteMeasure F).prod (finiteMeasure F))).IsAddHaarMeasure
  exact e.isAddHaarMeasure_map _ continuous_id continuous_id

instance adelicMeasure_regular : (adelicMeasure F).Regular := by
  infer_instance

instance adelicMeasure_isFiniteMeasureOnCompacts :
    IsFiniteMeasureOnCompacts (adelicMeasure F) := by
  infer_instance

instance adelicMeasure_sigmaFinite : SigmaFinite (adelicMeasure F) := by
  infer_instance

end DedekindZetaZeroFree.KPAdelicHaarReference

end

section

noncomputable section

open scoped NumberField Classical
open NumberField IsDedekindDomain MeasureTheory TopologicalSpace

namespace DedekindZetaZeroFree.KPAdelicHaarReference

variable (F : Type) [Field F] [NumberField F]

theorem referenceMass_ofReal_lt_top : ENNReal.ofReal (referenceMass F) < ⊤ :=
  ENNReal.ofReal_lt_top

theorem finiteMeasure_integralAdeles :
    finiteMeasure F
      (KPAdelicTopology.integralAdeles F : Set (KPAdelicTopology.FiniteAdeles F)) =
      ENNReal.ofReal (referenceMass F) := by
  rw [finiteMeasure, Measure.smul_apply, smul_eq_mul,
    ← coe_integralPositiveCompacts, Measure.addHaarMeasure_self, mul_one]

end DedekindZetaZeroFree.KPAdelicHaarReference

end
end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Haar.LocalProductCharts
section






noncomputable section

set_option backward.isDefEq.respectTransparency false

open scoped NumberField Classical
open NumberField IsDedekindDomain MeasureTheory TopologicalSpace

namespace DedekindZetaZeroFree.KPAdelicHaarLocalCharts

variable (F : Type) [Field F] [NumberField F]
variable (T : Finset (HeightOneSpectrum (𝓞 F)))

def chartSubgroup : AddSubgroup (KPAdelicTopology.FiniteAdeles F) where
  carrier := {a | ∀ v : HeightOneSpectrum (𝓞 F), v ∉ T →
    a v ∈ v.adicCompletionIntegers F}
  zero_mem' := by intro v _; exact (v.adicCompletionIntegers F).zero_mem
  add_mem' := by
    intro a b ha hb v hv
    exact (v.adicCompletionIntegers F).toSubring.add_mem (ha v hv) (hb v hv)
  neg_mem' := by
    intro a ha v hv
    exact (v.adicCompletionIntegers F).toSubring.neg_mem (ha v hv)

@[simp] theorem mem_chartSubgroup (a : KPAdelicTopology.FiniteAdeles F) :
    a ∈ chartSubgroup F T ↔ ∀ v : HeightOneSpectrum (𝓞 F), v ∉ T →
      a v ∈ v.adicCompletionIntegers F := Iff.rfl

theorem chartSubgroup_isOpen :
    IsOpen (chartSubgroup F T : Set (KPAdelicTopology.FiniteAdeles F)) := by
  exact RestrictedProduct.isOpen_forall_imp_mem
    (KPAdelicTopology.completionIntegers_isOpen F)

abbrev Head := (v : T) → (v : HeightOneSpectrum (𝓞 F)).adicCompletion F

abbrev Tail := (v : {v : HeightOneSpectrum (𝓞 F) // v ∉ T}) →
  (v : HeightOneSpectrum (𝓞 F)).adicCompletionIntegers F

abbrev Coordinates := Head F T × Tail F T

instance tail_compactSpace : CompactSpace (Tail F T) := by
  letI : ∀ v : {v : HeightOneSpectrum (𝓞 F) // v ∉ T},
      CompactSpace (v.1.adicCompletionIntegers F) := fun v =>
    isCompact_iff_compactSpace.mp (KPAdelicTopology.completionIntegers_isCompact F v)
  infer_instance

instance placesCountable : Countable (HeightOneSpectrum (𝓞 F)) := by
  letI : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  letI : Countable (𝓞 F) := Function.Injective.countable RingOfIntegers.coe_injective
  letI : Countable (Ideal (𝓞 F)) := by
    have h : Function.Surjective (fun s : Finset (𝓞 F) => Ideal.span (↑s : Set (𝓞 F))) :=
      fun I => IsNoetherian.noetherian I
    exact h.countable
  exact Function.Injective.countable (fun _ _ h => HeightOneSpectrum.ext h)

instance completionSecondCountable (v : HeightOneSpectrum (𝓞 F)) :
    SecondCountableTopology (v.adicCompletion F) := by
  letI : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  letI : SeparableSpace (v.adicCompletion F) :=
    ⟨⟨Set.range (algebraMap F (v.adicCompletion F)), Set.countable_range _,
      HeightOneSpectrum.denseRange_algebraMap F v⟩⟩
  infer_instance

instance tail_borelSpace : BorelSpace (Tail F T) := by
  infer_instance

instance tail_secondCountableTopology : SecondCountableTopology (Tail F T) := by
  infer_instance

def assemble (x : Coordinates F T) : KPAdelicTopology.FiniteAdeles F :=
  ⟨fun v => if hv : v ∈ T then x.1 ⟨v, hv⟩ else (x.2 ⟨v, hv⟩ : v.adicCompletion F),
    by
      apply Filter.eventually_cofinite.mpr
      apply T.finite_toSet.subset
      intro v hv
      by_contra h
      apply hv
      have h' : v ∉ T := h
      simp only [Set.mem_setOf_eq]
      rw [dif_neg h']
      exact (x.2 ⟨v, h'⟩).2⟩

private theorem assemble_apply (x : Coordinates F T) (v : HeightOneSpectrum (𝓞 F)) :
    assemble F T x v = if hv : v ∈ T then x.1 ⟨v, hv⟩ else
      (x.2 ⟨v, hv⟩ : v.adicCompletion F) := rfl

private theorem assemble_val_apply (x : Coordinates F T) (v : HeightOneSpectrum (𝓞 F)) :
    (assemble F T x).1 v = if hv : v ∈ T then x.1 ⟨v, hv⟩ else
      (x.2 ⟨v, hv⟩ : v.adicCompletion F) := rfl

theorem assemble_mem (x : Coordinates F T) : assemble F T x ∈ chartSubgroup F T := by
  intro v hv
  rw [assemble_apply, dif_neg hv]
  exact (x.2 ⟨v, hv⟩).2

theorem assemble_continuous : Continuous (assemble F T) := by
  let X := fun v : HeightOneSpectrum (𝓞 F) => v.adicCompletion F
  let A := fun v => (v.adicCompletionIntegers F : Set (X v))
  let g : Coordinates F T → RestrictedProduct X A (Filter.principal (T : Set _)ᶜ) :=
    fun x => ⟨(assemble F T x).1, assemble_mem F T x⟩
  have hg : Continuous g := by
    apply RestrictedProduct.continuous_rng_of_principal_iff_forall.mpr
    intro v
    by_cases hv : v ∈ T
    · have he : ((fun x => x v) ∘ g) = (fun x : Coordinates F T => x.1 ⟨v, hv⟩) := by
        funext x
        exact (assemble_val_apply F T x v).trans (dif_pos hv)
      rw [he]
      exact
        (show Continuous (fun x : Coordinates F T => x.1 ⟨v, hv⟩) from
          (continuous_apply _).comp continuous_fst)
    · have he : ((fun x => x v) ∘ g) = (fun x : Coordinates F T =>
          (x.2 ⟨v, hv⟩ : v.adicCompletion F)) := by
        funext x
        exact (assemble_val_apply F T x v).trans (dif_neg hv)
      rw [he]
      exact
        (show Continuous (fun x : Coordinates F T =>
            (x.2 ⟨v, hv⟩ : v.adicCompletion F)) from
          continuous_subtype_val.comp ((continuous_apply _).comp continuous_snd))
  exact (RestrictedProduct.continuous_inclusion
    (Filter.le_principal_iff.mpr T.finite_toSet.compl_mem_cofinite)).comp hg

def chartHomeomorph : chartSubgroup F T ≃ₜ Coordinates F T where
  toFun a := (fun v => a.1 v, fun v => ⟨a.1 v, a.2 v v.2⟩)
  invFun x := ⟨assemble F T x, assemble_mem F T x⟩
  left_inv := by
    intro a
    apply Subtype.ext
    apply RestrictedProduct.ext
    intro v
    by_cases hv : v ∈ T <;> simp [assemble, hv]
  right_inv := by
    intro x
    apply Prod.ext
    · funext v
      change (assemble F T x).1 v.1 = _
      simp [assemble, v.2]
    · funext v
      apply Subtype.ext
      change (assemble F T x).1 v.1 = _
      simp [assemble, v.2]
  continuous_toFun := by
    apply Continuous.prodMk
    · exact continuous_pi fun v =>
        (RestrictedProduct.continuous_eval v.1).comp continuous_subtype_val
    · exact continuous_pi fun v =>
        ((RestrictedProduct.continuous_eval v.1).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (assemble_continuous F T).subtype_mk _

@[simp] theorem chartHomeomorph_head (a : chartSubgroup F T) (v : T) :
    (chartHomeomorph F T a).1 v = a.1 v := rfl

@[simp] theorem chartHomeomorph_tail (a : chartSubgroup F T)
    (v : {v : HeightOneSpectrum (𝓞 F) // v ∉ T}) :
    ((chartHomeomorph F T a).2 v : (v : HeightOneSpectrum (𝓞 F)).adicCompletion F) =
      a.1 v := rfl

theorem chartHomeomorph_add (a b : chartSubgroup F T) :
    chartHomeomorph F T (a + b) = chartHomeomorph F T a + chartHomeomorph F T b := by
  apply Prod.ext
  · funext v; rfl
  · funext v; rfl

def tailPositiveCompacts : PositiveCompacts (Tail F T) :=
  ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩

def tailMeasure : Measure (Tail F T) := Measure.addHaarMeasure (tailPositiveCompacts F T)

instance tailMeasure_isProbabilityMeasure : IsProbabilityMeasure (tailMeasure F T) := by
  constructor
  exact Measure.addHaarMeasure_self (K₀ := tailPositiveCompacts F T)

instance tailMeasure_isAddHaarMeasure : (tailMeasure F T).IsAddHaarMeasure := by
  unfold tailMeasure
  infer_instance

def headMeasure : Measure (Head F T) :=
  Measure.pi (fun v : T => localNormalizedHaar F v)

def chartMeasure : Measure (Coordinates F T) :=
  (headMeasure F T).prod (tailMeasure F T)

def subgroupMeasure : Measure (chartSubgroup F T) :=
  Measure.comap Subtype.val (KPAdelicHaarReference.finiteMeasure F)

instance finiteAdeles_measurableAdd : MeasurableAdd (KPAdelicTopology.FiniteAdeles F) :=
  ContinuousAdd.measurableAdd

instance subgroupMeasure_isAddHaarMeasure : (subgroupMeasure F T).IsAddHaarMeasure := by
  exact Measure.IsAddHaarMeasure.comap (KPAdelicHaarReference.finiteMeasure F)
    (mH := finiteAdeles_measurableAdd F) (f := (chartSubgroup F T).subtype) (chartSubgroup_isOpen F T).isOpenEmbedding_subtypeVal

def chartAddEquiv : chartSubgroup F T ≃+ Coordinates F T where
  __ := (chartHomeomorph F T).toEquiv
  map_add' := chartHomeomorph_add F T

instance transported_isAddHaarMeasure :
    (Measure.map (chartHomeomorph F T) (subgroupMeasure F T)).IsAddHaarMeasure := by
  exact (chartAddEquiv F T).isAddHaarMeasure_map (subgroupMeasure F T)
    (chartHomeomorph F T).continuous (chartHomeomorph F T).symm.continuous

instance chartMeasure_isAddHaarMeasure : (chartMeasure F T).IsAddHaarMeasure := by
  unfold chartMeasure headMeasure
  infer_instance

def integerMeasure (v : HeightOneSpectrum (𝓞 F)) :
    Measure (v.adicCompletionIntegers F) := Measure.comap Subtype.val (localNormalizedHaar F v)

instance integerMeasure_isAddHaarMeasure (v : HeightOneSpectrum (𝓞 F)) :
    (integerMeasure F v).IsAddHaarMeasure := by
  exact Measure.IsAddHaarMeasure.comap (localNormalizedHaar F v)
    (mH := inferInstance) (f := (v.adicCompletionIntegers F).toAddSubgroup.subtype)
    (KPAdelicTopology.completionIntegers_isOpen F v).isOpenEmbedding_subtypeVal

instance coordinates_locallyCompactSpace : LocallyCompactSpace (Coordinates F T) := by
  infer_instance

instance chartMeasure_sigmaFinite : SigmaFinite (chartMeasure F T) := by
  unfold chartMeasure headMeasure
  infer_instance

end DedekindZetaZeroFree.KPAdelicHaarLocalCharts

end

section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open scoped NumberField Classical
open NumberField IsDedekindDomain MeasureTheory TopologicalSpace

namespace DedekindZetaZeroFree.KPAdelicHaarLocalCharts

variable (F : Type) [Field F] [NumberField F]
variable (T : Finset (HeightOneSpectrum (𝓞 F)))

def tailCylinder
    (U : Finset {v : HeightOneSpectrum (𝓞 F) // v ∉ T})
    (s : (v : {v : HeightOneSpectrum (𝓞 F) // v ∉ T}) →
      Set ((v : HeightOneSpectrum (𝓞 F)).adicCompletionIntegers F)) : Set (Tail F T) :=
  {x | ∀ v ∈ U, x v ∈ s v}

private theorem integerMeasure_apply (v : HeightOneSpectrum (𝓞 F))
    (s : Set (v.adicCompletionIntegers F)) :
    integerMeasure F v s = localNormalizedHaar F v (Subtype.val '' s) :=
  (MeasurableEmbedding.subtype_coe (KPAdelicTopology.completionIntegers_isOpen F v).measurableSet).comap_apply _ _

private theorem integerMeasure_probability
    (hT : localDifferentSupport F ⊆ (T : Set (HeightOneSpectrum (𝓞 F))))
    (v : {v : HeightOneSpectrum (𝓞 F) // v ∉ T}) :
    IsProbabilityMeasure (integerMeasure F v) := by
  constructor
  rw [integerMeasure_apply, Set.image_univ, Subtype.range_coe]
  exact localNormalizedHaar_integerRing_of_not_mem F T hT v v.2

private def tailProjection
    (U : Finset {v : HeightOneSpectrum (𝓞 F) // v ∉ T}) :
    Tail F T →+ ((v : U) → v.1.1.adicCompletionIntegers F) where
  toFun x v := x v.1
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem tailProjection_continuous
    (U : Finset {v : HeightOneSpectrum (𝓞 F) // v ∉ T}) :
    Continuous (tailProjection F T U) := continuous_pi fun v => continuous_apply v.1

private theorem tailProjection_surjective
    (U : Finset {v : HeightOneSpectrum (𝓞 F) // v ∉ T}) :
    Function.Surjective (tailProjection F T U) := by
  intro x
  refine ⟨fun v => if hv : v ∈ U then x ⟨v, hv⟩ else 0, ?_⟩
  funext v
  exact dif_pos v.2

theorem tailMeasure_cylinder
    (hT : localDifferentSupport F ⊆ (T : Set (HeightOneSpectrum (𝓞 F))))
    (U : Finset {v : HeightOneSpectrum (𝓞 F) // v ∉ T})
    (s : (v : {v : HeightOneSpectrum (𝓞 F) // v ∉ T}) →
      Set ((v : HeightOneSpectrum (𝓞 F)).adicCompletionIntegers F))
    (hs : ∀ v ∈ U, MeasurableSet (s v)) :
    tailMeasure F T (tailCylinder F T U s) =
      ∏ v ∈ U, localNormalizedHaar F v
        (Subtype.val '' s v) := by
  letI : ∀ v : U, IsProbabilityMeasure (integerMeasure F v.1) :=
    fun v => integerMeasure_probability F T hT v.1
  let μ := Measure.map (tailProjection F T U) (tailMeasure F T)
  let ν := Measure.pi (fun v : U => integerMeasure F v.1)
  haveI : μ.IsAddHaarMeasure := Measure.isAddHaarMeasure_map_of_isFiniteMeasure
    (tailMeasure F T) (tailProjection F T U) (tailProjection_continuous F T U)
    (tailProjection_surjective F T U)
  haveI : IsProbabilityMeasure μ := by
    constructor
    change Measure.map (tailProjection F T U) (tailMeasure F T) Set.univ = 1
    rw [Measure.map_apply (tailProjection_continuous F T U).measurable MeasurableSet.univ]
    simp
  haveI : IsProbabilityMeasure ν := by
    constructor
    simp [ν, Measure.pi_univ]
  haveI : ν.IsAddHaarMeasure := by unfold ν; infer_instance
  letI : ∀ v : U, CompactSpace (v.1.1.adicCompletionIntegers F) := fun v =>
    isCompact_iff_compactSpace.mp (KPAdelicTopology.completionIntegers_isCompact F v)
  have he : μ = ν := Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure μ ν
  have hc : (tailProjection F T U) ⁻¹' (Set.univ.pi fun v : U => s v.1) =
      tailCylinder F T U s := by
    ext x
    simp only [tailCylinder, Set.mem_preimage, Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ,
      forall_const]
    exact ⟨fun h v hv => h ⟨v, hv⟩, fun h v => h v.1 v.2⟩
  rw [← hc, ← Measure.map_apply (tailProjection_continuous F T U).measurable
    (MeasurableSet.univ_pi fun v : U => hs v.1 v.2)]
  change μ _ = _
  rw [he, Measure.pi_pi]
  simp only [integerMeasure_apply]
  exact Finset.prod_coe_sort U (fun v => localNormalizedHaar F v (Subtype.val '' s v))

private def normSet : Set (Coordinates F T) :=
  (Set.univ.pi fun v : T => (v.1.adicCompletionIntegers F : Set (v.1.adicCompletion F))) ×ˢ
    Set.univ

private theorem normSet_measurable : MeasurableSet (normSet F T) := by
  unfold normSet
  exact (MeasurableSet.univ_pi fun v : T =>
    (KPAdelicTopology.completionIntegers_isOpen F v).measurableSet).prod MeasurableSet.univ

private theorem normSet_chart_mass
    (hT : localDifferentSupport F ⊆ (T : Set (HeightOneSpectrum (𝓞 F)))) :
    chartMeasure F T (normSet F T) = ENNReal.ofReal (KPAdelicHaarReference.referenceMass F) := by
  rw [chartMeasure, normSet, Measure.prod_prod, measure_univ, mul_one,
    headMeasure, Measure.pi_pi]
  simp only [localNormalizedHaar_integerRing]
  rw [KPAdelicHaarReference.referenceMass_eq_prod F T hT, ENNReal.ofReal_prod_of_nonneg]
  · exact Finset.prod_coe_sort T (fun v => ENNReal.ofReal (localHalfDifferentFactor F v))
  · intro v hv
    exact (localHalfDifferentFactor_pos F v).le

private theorem normSet_inverse_image :
    Subtype.val '' ((chartHomeomorph F T) ⁻¹' normSet F T) =
      (KPAdelicTopology.integralAdeles F : Set _) := by
  ext a
  constructor
  · rintro ⟨b, hb, rfl⟩
    intro v
    by_cases hv : v ∈ T
    · exact hb.1 ⟨v, hv⟩ (Set.mem_univ _)
    · exact b.2 v hv
  · intro ha
    have hb : a ∈ chartSubgroup F T := fun v _ => ha v
    refine ⟨⟨a, hb⟩, ?_, rfl⟩
    exact ⟨fun v _ => ha v, Set.mem_univ _⟩

private theorem normSet_transported_mass :
    Measure.map (chartHomeomorph F T) (subgroupMeasure F T) (normSet F T) =
      ENNReal.ofReal (KPAdelicHaarReference.referenceMass F) := by
  rw [Measure.map_apply (chartHomeomorph F T).measurable (normSet_measurable F T),
    subgroupMeasure]
  exact ((MeasurableEmbedding.subtype_coe (chartSubgroup_isOpen F T).measurableSet).comap_apply
      (KPAdelicHaarReference.finiteMeasure F) ((chartHomeomorph F T) ⁻¹' normSet F T)).trans
    (by rw [normSet_inverse_image, KPAdelicHaarReference.finiteMeasure_integralAdeles])

theorem map_subgroupMeasure
    (hT : localDifferentSupport F ⊆ (T : Set (HeightOneSpectrum (𝓞 F)))) :
    Measure.map (chartHomeomorph F T) (subgroupMeasure F T) = chartMeasure F T := by
  let μ := Measure.map (chartHomeomorph F T) (subgroupMeasure F T)
  have h := Measure.isAddLeftInvariant_eq_smul μ (chartMeasure F T)
  have hh := congrArg (fun ν : Measure (Coordinates F T) => ν (normSet F T)) h
  rw [normSet_transported_mass, Measure.smul_apply, normSet_chart_mass F T hT,
    ENNReal.smul_def, smul_eq_mul] at hh
  have hc : Measure.addHaarScalarFactor μ (chartMeasure F T) = 1 := by
    apply ENNReal.coe_eq_one.mp
    apply (ENNReal.mul_eq_left
      (ne_of_gt (ENNReal.ofReal_pos.mpr (KPAdelicHaarReference.referenceMass_pos F)))
      (ne_of_lt (KPAdelicHaarReference.referenceMass_ofReal_lt_top F))).mp
    simpa only [mul_comm] using hh.symm
  simpa [hc] using h

theorem map_chartMeasure
    (hT : localDifferentSupport F ⊆ (T : Set (HeightOneSpectrum (𝓞 F)))) :
    Measure.map (assemble F T) (chartMeasure F T) =
      (KPAdelicHaarReference.finiteMeasure F).restrict
        (chartSubgroup F T : Set (KPAdelicTopology.FiniteAdeles F)) := by
  rw [← map_subgroupMeasure F T hT, Measure.map_map (assemble_continuous F T).measurable
    (chartHomeomorph F T).measurable]
  have he : assemble F T ∘ chartHomeomorph F T = Subtype.val := by
    funext a
    exact congrArg Subtype.val ((chartHomeomorph F T).symm_apply_apply a)
  rw [he, subgroupMeasure]
  exact map_comap_subtype_coe (chartSubgroup_isOpen F T).measurableSet _

end DedekindZetaZeroFree.KPAdelicHaarLocalCharts

end
end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.RotatedFirstRootRapidDecay
section







section

namespace DedekindZetaZeroFree.KPCplxRotatedJacquetIntegralBounds

open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts KPCplxRotatedKernelEstimates MeasureTheory

instance instIsAddHaarMeasureRotatedKernelEuclideanArea : euclideanArea.IsAddHaarMeasure := by unfold euclideanArea; infer_instance

end DedekindZetaZeroFree.KPCplxRotatedJacquetIntegralBounds

end

section

namespace DedekindZetaZeroFree.KPCplxRotatedRapidDecay

open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts KPCplxActualImage
  KPCplxJacquetFunctional KPCplxRotatedKernelEstimates

open MeasureTheory

open scoped ContDiff Matrix.Norms.Elementwise

theorem radial_min_bound_of_power_bounds {ι : Type*} (F : ι → ℂˣ → ℂ)
    (A : ℝ) (hA : 0 < A)
    (hb : ∀ h : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i y,
      ‖F i y‖ ≤ C * ‖(y : ℂ)‖ ^ ((2 / 3 : ℝ) - (h : ℝ))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i y,
      ‖F i y‖ ≤ C * min ((complexAbs (y : ℂ)) ^ (1 / 3 : ℝ))
        ((complexAbs (y : ℂ)) ^ (-A)) := by
  obtain ⟨h, hh⟩ := exists_nat_ge (2 * A + (2 / 3 : ℝ))
  obtain ⟨C₀, hC₀, hb₀⟩ := hb 0
  obtain ⟨C₁, hC₁, hb₁⟩ := hb h
  refine ⟨max C₀ C₁, le_trans hC₀ (le_max_left _ _), ?_⟩
  intro i y
  have hr : 0 < ‖(y : ℂ)‖ := norm_pos_iff.mpr y.ne_zero
  have he (a : ℝ) : (complexAbs (y : ℂ)) ^ a = ‖(y : ℂ)‖ ^ (2 * a) := by
    rw [complexAbs, ← Real.rpow_natCast_mul hr.le]
    rfl
  rw [he, he]
  norm_num only [show (2 : ℝ) * (1 / 3) = 2 / 3 by norm_num,
    show (2 : ℝ) * -A = -2 * A by ring]
  rw [mul_min_of_nonneg _ _ (le_trans hC₀ (le_max_left _ _))]
  apply le_min
  · have hz := hb₀ i y
    simp only [Nat.cast_zero, sub_zero] at hz
    exact hz.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hr.le _))
  · by_cases hr₁ : ‖(y : ℂ)‖ ≤ 1
    · have hz := hb₀ i y
      simp only [Nat.cast_zero, sub_zero] at hz
      have hp : ‖(y : ℂ)‖ ^ (2 / 3 : ℝ) ≤ ‖(y : ℂ)‖ ^ (-2 * A) :=
        Real.rpow_le_rpow_of_exponent_ge hr hr₁ (by linarith)
      exact hz.trans ((mul_le_mul_of_nonneg_left hp hC₀).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hr.le _)))
    · have hp : ‖(y : ℂ)‖ ^ ((2 / 3 : ℝ) - (h : ℝ)) ≤ ‖(y : ℂ)‖ ^ (-2 * A) :=
        Real.rpow_le_rpow_of_exponent_le (le_of_lt (lt_of_not_ge hr₁)) (by linarith)
      exact (hb₁ i y).trans ((mul_le_mul_of_nonneg_left hp hC₁).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hr.le _)))

end DedekindZetaZeroFree.KPCplxRotatedRapidDecay

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.HolomorphicSectionsAndResidueGerms
section








noncomputable section

namespace DedekindZetaZeroFree.KPGlobalEisensteinData

open MeasureTheory
open scoped Topology NNReal

section Core

variable {K Gfin H : Type*} [Group K] [Group Gfin] [TopologicalSpace Gfin]
    [AddCommGroup H] [Module ℂ H]

structure CompactTypeStage (ρK : Representation ℂ K H) where
  space : Submodule ℂ H
  finiteDimensional : FiniteDimensional ℂ space
  invariant : CompactProjectors.IsStable ρK space

def finiteLevelTypeStage (ρK : Representation ℂ K H)
    (ρfin : Representation ℂ Gfin H) (smoothSpace : Submodule ℂ H)
    (U : CompactOpenLevel Gfin) (T : CompactTypeStage ρK) : Submodule ℂ H :=
  smoothSpace ⊓ fixedSubmodule ρfin U.toOpenSubgroup.toSubgroup ⊓ T.space

def hcHeckeCore (ρK : Representation ℂ K H) (ρfin : Representation ℂ Gfin H)
    (smoothSpace : Submodule ℂ H) : Submodule ℂ H :=
  ⨆ U : CompactOpenLevel Gfin, ⨆ T : CompactTypeStage ρK,
    finiteLevelTypeStage ρK ρfin smoothSpace U T

end Core

section ScalarOperators

variable {G Q A Y : Type*} [Group G] [MeasurableSpace A] [MeasurableSpace Y]

def EisensteinSummable (rationalLift : Q → G) (fR : G → ℂ) (g : G) : Prop :=
  Summable (fun γ : Q => ‖fR (rationalLift γ * g)‖)

def eisenstein (rationalLift : Q → G) (fR : G → ℂ) (g : G)
    (_h : EisensteinSummable rationalLift fR g) : ℂ :=
  ∑' γ : Q, fR (rationalLift γ * g)

end ScalarOperators

section SmoothTopology

variable {G H : Type*} [TopologicalSpace G] [AddCommGroup H] [Module ℂ H]

structure DifferentialCompact (G J : Type*) [TopologicalSpace G] where
  compact : Set G
  isCompact : IsCompact compact
  operator : J

instance {J : Type*} (i : DifferentialCompact G J) : CompactSpace i.compact :=
  isCompact_iff_compactSpace.mp i.isCompact

def derivativeRestriction {J : Type*} (D : J → H →ₗ[ℂ] C(G, ℂ))
    (i : DifferentialCompact G J) : H →ₗ[ℂ] C(i.compact, ℂ) where
  toFun h := (D i.operator h).restrict i.compact
  map_add' := by intro x y; ext g; simp
  map_smul' := by intro c x; ext g; simp

def smoothSeminorm {J : Type*} (D : J → H →ₗ[ℂ] C(G, ℂ))
    (i : DifferentialCompact G J) : Seminorm ℂ H :=
  (normSeminorm ℂ C(i.compact, ℂ)).comp (derivativeRestriction D i)

def SmoothPowerSeriesOn {J : Type*} (D : J → H →ₗ[ℂ] C(G, ℂ))
    (z₀ : ℂ) (ρ : ℝ) (a : ℕ → H) (f : ℂ → H) : Prop :=
  ∀ i : DifferentialCompact G J, ∀ r : ℝ, 0 ≤ r → r < ρ →
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ M ≥ N, ∀ z ∈ Metric.closedBall z₀ r,
      smoothSeminorm D i ((∑ q ∈ Finset.range M, (z - z₀) ^ q • a q) - f z) < ε

def SmoothHolomorphicOn {J : Type*} (D : J → H →ₗ[ℂ] C(G, ℂ))
    (f : ℂ → H) (O : Set ℂ) : Prop :=
  ∀ z₀ ∈ O, ∃ ρ : ℝ, 0 < ρ ∧ Metric.ball z₀ ρ ⊆ O ∧
    ∃ a : ℕ → H, SmoothPowerSeriesOn D z₀ ρ a f

structure SimplePoleGerm {J : Type*} (D : J → H →ₗ[ℂ] C(G, ℂ)) (f : ℂ → H) where
  radius : ℝ
  radius_pos : 0 < radius
  cleared : ℂ → H
  holomorphic : SmoothHolomorphicOn D cleared (Metric.ball 0 radius)
  clears : ∀ s ∈ Metric.ball 0 radius, s ≠ 0 → cleared s = s • f s

end SmoothTopology

end DedekindZetaZeroFree.KPGlobalEisensteinData

end

section

noncomputable section

namespace DedekindZetaZeroFree.KPGlobalEisensteinData

open MeasureTheory
open scoped Topology NNReal

section Induction

variable {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [Module ℂ V]

def modularTwist (B : Subgroup G) (δ : B →* (ℝ≥0)ˣ) (s : ℂ) : B →* ℂ where
  toFun b := Complex.exp (s * (Real.log ((δ b : ℝ≥0) : ℝ) : ℂ))
  map_one' := by simp
  map_mul' a b := by
    have ha : ((δ a : ℝ≥0) : ℝ) ≠ 0 := by exact_mod_cast (δ a).ne_zero
    have hb : ((δ b : ℝ≥0) : ℝ) ≠ 0 := by exact_mod_cast (δ b).ne_zero
    simp only [map_mul, Units.val_mul, NNReal.coe_mul, Real.log_mul ha hb,
      Complex.ofReal_add, mul_add, Complex.exp_add]

def tau (B : Subgroup G) (τ₀ : Representation ℂ B V)
    (δ : B →* (ℝ≥0)ˣ) (s : ℂ) : Representation ℂ B V where
  toFun b := modularTwist B δ s b • τ₀ b
  map_one' := by simp [modularTwist]
  map_mul' a b := by
    ext v
    simp only [map_mul, LinearMap.smul_apply, Module.End.mul_apply,
      map_smul, smul_smul, mul_comm]

def induction (B : Subgroup G) (τ₀ : Representation ℂ B V)
    (δ δhalf : B →* (ℝ≥0)ˣ) (s : ℂ) : Submodule ℂ (G → V) :=
  EqSections B (tau B τ₀ δ s) δhalf

def weylBorel (B : Subgroup G) (w : G) : Subgroup G :=
  B.comap (MulAut.conj w).toMonoidHom

def weylToBorel (B : Subgroup G) (w : G) : weylBorel B w →* B :=
  (((MulAut.conj w).toMonoidHom.comp (Subgroup.subtype (weylBorel B w))).codRestrict B
    (by intro b; exact b.property))

def weylInduction (B : Subgroup G) (τ₀ : Representation ℂ B V)
    (δ δhalf : B →* (ℝ≥0)ˣ) (w : G) (s : ℂ) : Submodule ℂ (G → V) :=
  EqSections (weylBorel B w) ((tau B τ₀ δ s).comp (weylToBorel B w))
    (δhalf.comp (weylToBorel B w))

def compactRestriction (B K : Subgroup G) (τ₀ : Representation ℂ B V)
    (δ δhalf : B →* (ℝ≥0)ˣ) (s : ℂ) :
    induction B τ₀ δ δhalf s →ₗ[ℂ] (K → V) where
  toFun f k := f.val k
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def compactPicture (B K : Subgroup G) (τ₀ : Representation ℂ B V)
    (δ δhalf : B →* (ℝ≥0)ˣ) (s : ℂ) : Submodule ℂ (K → V) :=
  (compactRestriction B K τ₀ δ δhalf s).range

structure FlatSection (B K : Subgroup G) (τ₀ : Representation ℂ B V)
    (δ δhalf : B →* (ℝ≥0)ˣ) where
  profile : K → V
  sectionValue : ∀ s : ℂ, induction B τ₀ δ δhalf s
  flat : ∀ s : ℂ, compactRestriction B K τ₀ δ δhalf s (sectionValue s) = profile

end Induction

section Core

variable {K Gfin H : Type*} [Group K] [Group Gfin] [TopologicalSpace Gfin]
    [AddCommGroup H] [Module ℂ H]

end Core

section ScalarOperators

variable {G Q A Y : Type*} [Group G] [MeasurableSpace A] [MeasurableSpace Y]

def IntertwinerIntegrable (μ : Measure A) (w : G) (n : A → G)
    (fR : G → ℂ) (g : G) : Prop :=
  Integrable (fun x => fR (w * n x * g)) μ

def intertwiner (μ : Measure A) (w : G) (n : A → G)
    (fR : G → ℂ) (g : G) (_h : IntertwinerIntegrable μ w n fR g) : ℂ :=
  ∫ x, fR (w * n x * g) ∂μ

def ConstantTermIntegrable (μ : Measure Y) (orbit : Y → G → ℂ) (g : G) : Prop :=
  Integrable (fun x => orbit x g) μ

def constantTerm (μ : Measure Y) (orbit : Y → G → ℂ) (g : G)
    (_h : ConstantTermIntegrable μ orbit g) : ℂ := ∫ x, orbit x g ∂μ

end ScalarOperators

section SmoothTopology

variable {G H : Type*} [TopologicalSpace G] [AddCommGroup H] [Module ℂ H]

def smoothAutomorphicTopology {J : Type*} (D : J → H →ₗ[ℂ] C(G, ℂ)) :
    TopologicalSpace H := (SeminormFamily.moduleFilterBasis (smoothSeminorm D)).topology

structure HolomorphicCompactSection {J : Type*} (D : J → H →ₗ[ℂ] C(G, ℂ))
    (core : Submodule ℂ H) (O : Set ℂ) where
  profile : ℂ → H
  in_core : ∀ s ∈ O, profile s ∈ core
  holomorphic : SmoothHolomorphicOn D profile O

structure FlatHolomorphicCompactSection {J : Type*} (D : J → H →ₗ[ℂ] C(G, ℂ))
    (core : Submodule ℂ H) (O : Set ℂ) extends HolomorphicCompactSection D core O where
  fixedProfile : H
  flat : ∀ s ∈ O, profile s = fixedProfile

def residue {J : Type*} {D : J → H →ₗ[ℂ] C(G, ℂ)} {f : ℂ → H}
    (germ : SimplePoleGerm D f) : H := germ.cleared 0

end SmoothTopology

end DedekindZetaZeroFree.KPGlobalEisensteinData

end
end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Kubota.GenuineCuspLinesAndUnitaryMonodromy
section










noncomputable section

open scoped Classical NumberField

namespace DedekindZetaZeroFree

namespace KPCuspGenuineMonodromy

variable (F : Type) [Field F] [NumberField F]

variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

abbrev Cover := KPCubicCoverConstruction.AdelicPGL2Cover F ζ hζ

abbrev SymmetricSpace := KPArch.Space (KPCuspLogShape.dimension F)

def archProjection : Cover F ζ hζ →*
    (∀ w : NumberField.InfinitePlace F, Matrix.ProjGenLinGroup (Fin 2) w.Completion) :=
  QuotientGroup.lift (KPAdelicCoverRestrictedProduct.splitScalarSubgroup F ζ hζ)
    ((MonoidHom.pi (fun w => Matrix.ProjGenLinGroup.mk.comp
      (KPAdelicCoverRestrictedProduct.matrixEval F (Sum.inl w)))).comp
      (KPAdelicCoverRestrictedProduct.projection F ζ hζ)) (by
      intro c hc
      obtain ⟨z, rfl⟩ := hc
      change (fun w => Matrix.ProjGenLinGroup.mk
        (KPAdelicCoverRestrictedProduct.matrixEval F (Sum.inl w)
          (KPAdelicCoverRestrictedProduct.projection F ζ hζ
            (KPAdelicCoverRestrictedProduct.scalarHom F ζ hζ z)))) = 1
      rw [KPAdelicCoverRestrictedProduct.projection_scalarHom]
      funext w
      simp [KPAdelicCoverRestrictedProduct.matrixEval,
        Matrix.GeneralLinearGroup.map_scalar])

def finiteProjection : Cover F ζ hζ →* KPFiniteComponents.FinitePGL2 F :=
  QuotientGroup.lift (KPAdelicCoverRestrictedProduct.splitScalarSubgroup F ζ hζ)
    ((Matrix.ProjGenLinGroup.mk.comp
      (Matrix.GeneralLinearGroup.map (RingHom.snd _ _))).comp
        (KPAdelicCoverRestrictedProduct.projection F ζ hζ)) (by
      intro c hc
      obtain ⟨z, rfl⟩ := hc
      change Matrix.ProjGenLinGroup.mk
        (Matrix.GeneralLinearGroup.map (RingHom.snd _ _)
          (KPAdelicCoverRestrictedProduct.projection F ζ hζ
            (KPAdelicCoverRestrictedProduct.scalarHom F ζ hζ z))) = 1
      rw [KPAdelicCoverRestrictedProduct.projection_scalarHom]
      erw [Matrix.GeneralLinearGroup.map_scalar]
      exact Matrix.ProjGenLinGroup.mk_scalar _)

abbrev FiniteCover := (archProjection F ζ hζ).ker

def finiteBase : FiniteCover F ζ hζ →* KPFiniteComponents.FinitePGL2 F :=
  (finiteProjection F ζ hζ).comp (FiniteCover F ζ hζ).subtype

def central : rootsOfUnity 3 F →* FiniteCover F ζ hζ :=
  (KPAdelicCoverRestrictedProduct.pglCentralInjection F ζ hζ).codRestrict
    (FiniteCover F ζ hζ) (by
      intro ε
      rw [MonoidHom.mem_ker]
      have hmem : KPAdelicCoverRestrictedProduct.centralInjection F ζ hζ ε ∈
          (KPAdelicCoverRestrictedProduct.projection F ζ hζ).ker := by
        rw [← KPAdelicCoverRestrictedProduct.range_centralInjection_eq_ker F ζ hζ]
        exact ⟨ε, rfl⟩
      have hproj := MonoidHom.mem_ker.mp hmem
      rw [KPAdelicCoverRestrictedProduct.pglCentralInjection,
        KPAdelicCoverRestrictedProduct.scalarQuotient, archProjection]
      simp only [MonoidHom.comp_apply, QuotientGroup.mk'_apply]
      rw [QuotientGroup.lift_mk']
      simp [hproj])

def finiteRationalTuple (A : Matrix.GeneralLinearGroup (Fin 2) F) :
    KPAdelicCoverRestrictedProduct.RestrictedCover F ζ hζ :=
  ⟨(fun v => match v with
    | Sum.inl _ => 1
    | Sum.inr q => KPAdelicCoverRestrictedProduct.rationalCoordinates F ζ hζ A
        (Sum.inr q)), by
      filter_upwards [KPAdelicCoverRestrictedProduct.rationalCoordinates_restricted F ζ hζ A]
        with v hv
      cases v with
      | inl w => exact (KPAdelicCoverRestrictedProduct.compact F ζ hζ (Sum.inl w)).one_mem
      | inr q => exact hv⟩

def finiteErase : KPAdelicCoverRestrictedProduct.RestrictedCover F ζ hζ →*
    KPAdelicCoverRestrictedProduct.RestrictedCover F ζ hζ where
  toFun x := ⟨fun v => match v with
      | Sum.inl _ => 1
      | Sum.inr q => x (Sum.inr q), by
    filter_upwards [x.property] with v hv
    cases v with
    | inl w => exact (KPAdelicCoverRestrictedProduct.compact F ζ hζ (Sum.inl w)).one_mem
    | inr q => exact hv⟩
  map_one' := by ext v; cases v <;> rfl
  map_mul' x y := by
    apply Subtype.ext
    funext v
    cases v with
    | inl w => exact (one_mul _).symm
    | inr q => rfl

theorem infinite_section_mul (w : NumberField.InfinitePlace F)
    (A B : KPLocalCover.LocalGL2 F (Sum.inl w)) :
    KPLocalCover.sectionMap F ζ hζ (Sum.inl w) (A * B) =
      KPLocalCover.sectionMap F ζ hζ (Sum.inl w) A *
        KPLocalCover.sectionMap F ζ hζ (Sum.inl w) B := by
  have hσ : KPLocalCover.sigmaTwo F ζ hζ (Sum.inl w) A B = 1 := by
    simp [KPLocalCover.sigmaTwo, KubotaElementaryLastArgument.tau,
      KPHilbert.B3, KPHilbert.B6_infinite]
  change KPLocalCover.CubicGL2Raw.mk (A * B) 1 =
    KPLocalCover.CubicGL2Raw.mk (A * B) (1 * 1 * KPLocalCover.sigmaTwo F ζ hζ (Sum.inl w) A B)
  rw [one_mul, one_mul, hσ]

def finiteRationalGLHom : Matrix.GeneralLinearGroup (Fin 2) F →* Cover F ζ hζ where
  toFun A := KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
    (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ (finiteRationalTuple F ζ hζ A))
  map_one' := by
    have ht : finiteRationalTuple F ζ hζ 1 = 1 := by
      ext v
      cases v with
      | inl w => rfl
      | inr q =>
        simp [finiteRationalTuple, KPAdelicCoverRestrictedProduct.rationalCoordinates,
          KPLocalCover.sectionMap]
        rfl
    rw [ht]
    simp
  map_mul' A B := by
    let T := KPAdelicCoverRestrictedProduct.rationalTuple F ζ hζ
    let δ := T A * T B * (T (A * B))⁻¹
    have hδ : KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ δ = 1 := by
      dsimp [δ, T]
      rw [map_mul, map_mul, map_inv]
      change KPAdelicCoverRestrictedProduct.rationalSection F ζ hζ A *
        KPAdelicCoverRestrictedProduct.rationalSection F ζ hζ B *
          (KPAdelicCoverRestrictedProduct.rationalSection F ζ hζ (A * B))⁻¹ = 1
      rw [KPAdelicCoverRestrictedProduct.rationalSection_mul]
      exact mul_inv_cancel _
    have he : finiteErase F ζ hζ δ = δ := by
      ext v
      cases v with
      | inr q => rfl
      | inl w =>
        change 1 = (T A (Sum.inl w) * T B (Sum.inl w)) * (T (A * B) (Sum.inl w))⁻¹
        have ht : T (A * B) (Sum.inl w) = T A (Sum.inl w) * T B (Sum.inl w) := by
          dsimp [T, KPAdelicCoverRestrictedProduct.rationalTuple,
            KPAdelicCoverRestrictedProduct.rationalCoordinates]
          rw [map_mul, infinite_section_mul]
        rw [ht, mul_inv_cancel]
    have hf : KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ
        (finiteRationalTuple F ζ hζ A) *
          KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ (finiteRationalTuple F ζ hζ B) =
            KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ (finiteRationalTuple F ζ hζ (A * B)) := by
      apply mul_inv_eq_one.mp
      rw [← map_inv, ← map_mul, ← map_mul]
      have hmap : finiteErase F ζ hζ δ =
          finiteRationalTuple F ζ hζ A * finiteRationalTuple F ζ hζ B *
            (finiteRationalTuple F ζ hζ (A * B))⁻¹ := by
        dsimp [δ, T]
        rw [map_mul, map_mul, map_inv]
        rfl
      rw [← hmap, he, hδ]
    rw [← map_mul, hf]

def finiteRationalLift : KPCuspArithmetic.PGL2 F →* FiniteCover F ζ hζ :=
  (QuotientGroup.lift (Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) F))
    (finiteRationalGLHom F ζ hζ) (by
      intro A hA
      rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hA
      obtain ⟨z, rfl⟩ := hA
      let zf : KPAdelicCoverRestrictedProduct.Ideles F := MulEquiv.prodUnits.symm
        (1, Units.map (algebraMap F (KPFiniteComponents.FiniteAdeles F)) z)
      have ht : finiteRationalTuple F ζ hζ (Matrix.GeneralLinearGroup.scalar (Fin 2) z) =
          KPAdelicCoverRestrictedProduct.scalarTuple F ζ hζ zf := by
        apply Subtype.ext
        funext v
        cases v with
        | inl w =>
          change 1 = KPScalarSplitCentral.scalarHom F ζ hζ (Sum.inl w)
            (Units.map (KPAdelicCoverRestrictedProduct.adeleEval F (Sum.inl w)).toMonoidHom zf)
          have he : Units.map (KPAdelicCoverRestrictedProduct.adeleEval F (Sum.inl w)).toMonoidHom zf = 1 := by
            apply Units.ext
            rfl
          rw [he, map_one]
        | inr q =>
          change KPLocalCover.sectionMap F ζ hζ (Sum.inr q) _ =
            KPLocalCover.sectionMap F ζ hζ (Sum.inr q) _
          congr 1
          apply Matrix.GeneralLinearGroup.ext
          intro i j
          fin_cases i <;> fin_cases j <;>
            simp [Matrix.GeneralLinearGroup.map_apply, Matrix.GeneralLinearGroup.scalar,
              Matrix.scalar, KPScalarSplitCentral.scalarMatrix, Matrix.diagonal,
              KPAdelicCoverRestrictedProduct.adeleEval, zf] <;> rfl
      change KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
        (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ
          (finiteRationalTuple F ζ hζ (Matrix.GeneralLinearGroup.scalar (Fin 2) z))) = 1
      rw [ht]
      apply (QuotientGroup.eq_one_iff _).mpr
      exact ⟨zf, rfl⟩)).codRestrict (FiniteCover F ζ hζ) (by
      intro γ
      induction γ using Matrix.ProjGenLinGroup.induction_on with
      | mk A =>
        change archProjection F ζ hζ
          (KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
            (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ
              (finiteRationalTuple F ζ hζ A))) = 1
        change (fun w => Matrix.ProjGenLinGroup.mk
          (KPAdelicCoverRestrictedProduct.matrixEval F (Sum.inl w)
            (KPAdelicCoverRestrictedProduct.projection F ζ hζ
              (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ
                (finiteRationalTuple F ζ hζ A))))) = 1
        rw [KPAdelicCoverRestrictedProduct.projection_amalgamation]
        funext w
        rw [KPAdelicCoverRestrictedProduct.restrictedProjection_eval]
        change Matrix.ProjGenLinGroup.mk (KPLocalCover.projection F ζ hζ (Sum.inl w) 1) = 1
        simp)

end KPCuspGenuineMonodromy

end DedekindZetaZeroFree

end

section

noncomputable section
open scoped Classical NumberField

namespace DedekindZetaZeroFree
namespace KPCuspGenuineMonodromy

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

theorem finiteProjection_continuous : Continuous (finiteProjection F ζ hζ) := by
  apply (QuotientGroup.isQuotientMap_mk (KPAdelicCoverRestrictedProduct.splitScalarSubgroup F ζ hζ)).continuous_iff.mpr
  exact QuotientGroup.continuous_mk.comp ((continuous_snd.generalLinearGroup_map).comp
    (KPAdelicCoverRestrictedProduct.adelic_topological_cover F ζ hζ).2.2.2.continuous)
theorem finiteBase_continuous : Continuous (finiteBase F ζ hζ) :=
  (finiteProjection_continuous F ζ hζ).comp continuous_subtype_val
theorem finiteBase_level_compact (U : CompactOpenLevel (FiniteCover F ζ hζ)) :
    IsCompact (U.toOpenSubgroup.toSubgroup.map (finiteBase F ζ hζ) : Set (KPFiniteComponents.FinitePGL2 F)) := by
  exact U.isCompact.image (finiteBase_continuous F ζ hζ)

theorem finiteRationalLift_formula (A : Matrix.GeneralLinearGroup (Fin 2) F) :
    (finiteRationalLift F ζ hζ (Matrix.ProjGenLinGroup.mk A) : Cover F ζ hζ) =
      KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
        (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ (finiteRationalTuple F ζ hζ A)) := by
  rfl

theorem projection_formulas (A : KPAdelicCoverRestrictedProduct.AdelicGL2 F)
    (c : KPCubicCoverConstruction.AdelicGL2Cover F ζ hζ)
    (hc : KPAdelicCoverRestrictedProduct.projection F ζ hζ c = A) :
    finiteProjection F ζ hζ (KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ c) =
      Matrix.ProjGenLinGroup.mk
        (Matrix.GeneralLinearGroup.map (RingHom.snd _ _) A) ∧
    ∀ w : NumberField.InfinitePlace F,
      archProjection F ζ hζ (KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ c) w =
        Matrix.ProjGenLinGroup.mk
          (Matrix.GeneralLinearGroup.map
            (KPAdelicCoverRestrictedProduct.adeleEval F (Sum.inl w)) A) := by
  subst A
  exact ⟨rfl, fun _ => rfl⟩

private theorem adelicMatrix_ext
    (A B : KPAdelicCoverRestrictedProduct.AdelicGL2 F)
    (hf : Matrix.GeneralLinearGroup.map (RingHom.snd _ _) A =
      Matrix.GeneralLinearGroup.map (RingHom.snd _ _) B)
    (hinf : ∀ w : NumberField.InfinitePlace F,
      KPAdelicCoverRestrictedProduct.matrixEval F (Sum.inl w) A =
        KPAdelicCoverRestrictedProduct.matrixEval F (Sum.inl w) B) : A = B := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  apply Prod.ext
  · funext w
    exact congrArg (fun M : KPLocalCover.LocalGL2 F (Sum.inl w) => M i j) (hinf w)
  · exact congrArg (fun M : Matrix.GeneralLinearGroup (Fin 2) (KPFiniteComponents.FiniteAdeles F) =>
      M i j) hf

private def pairGL {R S : Type*} [CommRing R] [CommRing S]
    (A : Matrix.GeneralLinearGroup (Fin 2) R) (B : Matrix.GeneralLinearGroup (Fin 2) S) :
    Matrix.GeneralLinearGroup (Fin 2) (R × S) where
  val i j := (A i j, B i j)
  inv i j := (A⁻¹ i j, B⁻¹ i j)
  val_inv := by
    apply Matrix.ext
    intro i j
    erw [Matrix.mul_apply]
    simp only [Fin.sum_univ_two]
    apply Prod.ext
    · simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, apply_ite] using
        congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M i j) A.val_inv
    · simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, apply_ite] using
        congrArg (fun M : Matrix (Fin 2) (Fin 2) S => M i j) B.val_inv
  inv_val := by
    apply Matrix.ext
    intro i j
    erw [Matrix.mul_apply]
    simp only [Fin.sum_univ_two]
    apply Prod.ext
    · simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, apply_ite] using
        congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M i j) A.inv_val
    · simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, apply_ite] using
        congrArg (fun M : Matrix (Fin 2) (Fin 2) S => M i j) B.inv_val

private def finiteMatrix (A : Matrix.GeneralLinearGroup (Fin 2) (KPFiniteComponents.FiniteAdeles F)) :
    KPAdelicCoverRestrictedProduct.AdelicGL2 F :=
  pairGL (1 : Matrix.GeneralLinearGroup (Fin 2) (NumberField.InfiniteAdeleRing F)) A

private theorem finiteBase_surjective : Function.Surjective (finiteBase F ζ hζ) := by
  intro a
  obtain ⟨A, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective a
  obtain ⟨c, hc⟩ := KPAdelicCoverRestrictedProduct.projection_surjective F ζ hζ (finiteMatrix F A)
  let t := KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ c
  have ht : t ∈ FiniteCover F ζ hζ := by
    change archProjection F ζ hζ t = 1
    funext w
    rw [(projection_formulas F ζ hζ _ c hc).2 w]
    have hA : Matrix.GeneralLinearGroup.map
        (KPAdelicCoverRestrictedProduct.adeleEval F (Sum.inl w)) (finiteMatrix F A) = 1 := by
      apply Matrix.GeneralLinearGroup.ext
      intro i j
      fin_cases i <;> fin_cases j <;> rfl
    rw [hA, map_one]
    rfl
  refine ⟨⟨t, ht⟩, ?_⟩
  change finiteProjection F ζ hζ t = _
  rw [(projection_formulas F ζ hζ _ c hc).1]
  congr 1

private theorem finiteBase_diagonal : (finiteBase F ζ hζ).comp (finiteRationalLift F ζ hζ) =
    KPFiniteComponents.diagonal F := by
  ext γ
  induction γ using Matrix.ProjGenLinGroup.induction_on with
  | mk A =>
    change Matrix.ProjGenLinGroup.mk
      (Matrix.GeneralLinearGroup.map (RingHom.snd _ _)
        (KPAdelicCoverRestrictedProduct.restrictedProjection F ζ hζ
          (finiteRationalTuple F ζ hζ A))) =
            Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map
              (algebraMap F (KPFiniteComponents.FiniteAdeles F)) A)
    congr 1

private theorem joint_projection_kernel (c : Cover F ζ hζ)
    (hf : finiteProjection F ζ hζ c = 1) (hi : archProjection F ζ hζ c = 1) :
    c ∈ (KPAdelicCoverRestrictedProduct.pglCentralInjection F ζ hζ).range := by
  obtain ⟨d, rfl⟩ := QuotientGroup.mk'_surjective
    (KPAdelicCoverRestrictedProduct.splitScalarSubgroup F ζ hζ) c
  let A := KPAdelicCoverRestrictedProduct.projection F ζ hζ d
  have hAf : Matrix.GeneralLinearGroup.map (RingHom.snd _ _) A ∈ Subgroup.center _ := by
    apply Matrix.ProjGenLinGroup.mk_eq_one.mp
    exact hf
  have hAi : ∀ w : NumberField.InfinitePlace F,
      KPAdelicCoverRestrictedProduct.matrixEval F (Sum.inl w) A ∈ Subgroup.center _ := by
    intro w
    apply Matrix.ProjGenLinGroup.mk_eq_one.mp
    exact congrFun hi w
  have hA : A ∈ Subgroup.center _ := by
    apply Subgroup.mem_center_iff.mpr
    intro B
    apply adelicMatrix_ext F
    · rw [map_mul, map_mul]
      exact Subgroup.mem_center_iff.mp hAf _
    · intro w
      rw [map_mul, map_mul]
      exact Subgroup.mem_center_iff.mp (hAi w) _
  rw [KPAdelicCoverRestrictedProduct.pglCentralInjection_kernel]
  change QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F) A = 1
  apply (QuotientGroup.eq_one_iff _).mpr
  simpa only [KPAdelicCoverRestrictedProduct.scalarSubgroup,
    Matrix.GeneralLinearGroup.center_eq_range_scalar] using hA

private theorem finiteBase_kernel : (central F ζ hζ).range = (finiteBase F ζ hζ).ker := by
  ext c
  constructor
  · rintro ⟨ε, rfl⟩
    change finiteProjection F ζ hζ
      (KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
        (KPAdelicCoverRestrictedProduct.centralInjection F ζ hζ ε)) = 1
    have hc : KPAdelicCoverRestrictedProduct.projection F ζ hζ
        (KPAdelicCoverRestrictedProduct.centralInjection F ζ hζ ε) = 1 := by
      exact (KPAdelicCoverRestrictedProduct.range_centralInjection_eq_ker F ζ hζ ▸
        ⟨ε, rfl⟩ : KPAdelicCoverRestrictedProduct.centralInjection F ζ hζ ε ∈
          (KPAdelicCoverRestrictedProduct.projection F ζ hζ).ker)
    change Matrix.ProjGenLinGroup.mk
      (Matrix.GeneralLinearGroup.map
        (RingHom.snd (NumberField.InfiniteAdeleRing F) (KPFiniteComponents.FiniteAdeles F))
          (KPAdelicCoverRestrictedProduct.projection F ζ hζ
            (KPAdelicCoverRestrictedProduct.centralInjection F ζ hζ ε))) = 1
    rw [hc]
    erw [map_one]
    exact map_one _
  · intro hc
    obtain ⟨ε, he⟩ := joint_projection_kernel F ζ hζ c hc c.property
    refine ⟨ε, ?_⟩
    apply Subtype.ext
    exact he

theorem finite_cover_exact :
    Function.Injective (central F ζ hζ) ∧
    (central F ζ hζ).range = (finiteBase F ζ hζ).ker ∧
    Function.Surjective (finiteBase F ζ hζ) ∧
    (finiteBase F ζ hζ).comp (finiteRationalLift F ζ hζ) =
      KPFiniteComponents.diagonal F ∧
    ∀ ε : rootsOfUnity 3 F,
      (central F ζ hζ ε : Cover F ζ hζ) =
        KPAdelicCoverRestrictedProduct.pglCentralInjection F ζ hζ ε  := by
  refine ⟨?_, ?_, ?_, finiteBase_diagonal F ζ hζ, fun _ => rfl⟩
  · intro ε δ h
    apply KPAdelicCoverRestrictedProduct.pglCentralInjection_injective F ζ hζ
    exact congrArg (fun x : FiniteCover F ζ hζ => (x : Cover F ζ hζ)) h
  · exact finiteBase_kernel F ζ hζ
  · exact finiteBase_surjective F ζ hζ

def chi : rootsOfUnity 3 F →* ℂˣ :=
  (KPLocalCover.coefficientEmbedding F ζ hζ).comp (KPLocalCover.threeToSix F)

def scalarFiber (U : CompactOpenLevel (FiniteCover F ζ hζ)) : Submodule ℂ ℂ where
  carrier := {a | ∀ ε : rootsOfUnity 3 F,
    central F ζ hζ ε ∈ U.toOpenSubgroup → (chi F ζ hζ ε : ℂ) * a = a}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb ε hε
    rw [mul_add, ha ε hε, hb ε hε]
  smul_mem' := by
    intro c a ha ε hε
    show (chi F ζ hζ ε : ℂ) * (c * a) = c * a
    rw [← mul_assoc, mul_comm (chi F ζ hζ ε : ℂ) c, mul_assoc, ha ε hε]

private theorem scalarFiber_rank (U : CompactOpenLevel (FiniteCover F ζ hζ)) :
    scalarFiber F ζ hζ U = ⊥ ∨ scalarFiber F ζ hζ U = ⊤ := by
  by_cases h : ∀ ε : rootsOfUnity 3 F,
      central F ζ hζ ε ∈ U.toOpenSubgroup → chi F ζ hζ ε = 1
  · right
    apply top_unique
    intro a _
    change ∀ ε : rootsOfUnity 3 F,
      central F ζ hζ ε ∈ U.toOpenSubgroup → (chi F ζ hζ ε : ℂ) * a = a
    intro ε hε
    rw [h ε hε]
    simp
  · left
    push Not at h
    obtain ⟨ε, hε, hχ⟩ := h
    apply bot_unique
    intro a ha
    change a = 0
    have he : (chi F ζ hζ ε : ℂ) * a = a := ha ε hε
    have hn : (chi F ζ hζ ε : ℂ) ≠ 1 := by
      intro hc
      exact hχ (Units.ext hc)
    have hz : ((chi F ζ hζ ε : ℂ) - 1) * a = 0 := by
      linear_combination he
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hn)

private theorem scalarFiber_rank_zero (U : CompactOpenLevel (FiniteCover F ζ hζ))
    (h : ∃ ε : rootsOfUnity 3 F,
      central F ζ hζ ε ∈ U.toOpenSubgroup ∧ chi F ζ hζ ε ≠ 1) :
    scalarFiber F ζ hζ U = ⊥ := by
  obtain ⟨ε, hε, hχ⟩ := h
  apply bot_unique
  intro a ha
  change a = 0
  have he : (chi F ζ hζ ε : ℂ) * a = a := ha ε hε
  have hn : (chi F ζ hζ ε : ℂ) ≠ 1 := by
    intro hc
    exact hχ (Units.ext hc)
  have hz : ((chi F ζ hζ ε : ℂ) - 1) * a = 0 := by
    linear_combination he
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hn)

abbrev Component (U : CompactOpenLevel (FiniteCover F ζ hζ))
    (g : FiniteCover F ζ hζ) :=
  KPFiniteComponents.arithmeticStabilizer F
    (U.toOpenSubgroup.toSubgroup.map (finiteBase F ζ hζ)) (finiteBase F ζ hζ g)

private theorem central_comm (ε : rootsOfUnity 3 F) (c : FiniteCover F ζ hζ) :
    central F ζ hζ ε * c = c * central F ζ hζ ε := by
  apply Subtype.ext
  exact (Subgroup.mem_center_iff.mp
    (KPAdelicCoverRestrictedProduct.pglCentralInjection_central F ζ hζ
      ⟨ε, rfl⟩) c).symm

theorem finiteComparison_exists (U : CompactOpenLevel (FiniteCover F ζ hζ))
    (g : FiniteCover F ζ hζ) (γ : Component F ζ hζ U g) :
    ∃ (ε : rootsOfUnity 3 F) (u : U.toOpenSubgroup),
      finiteRationalLift F ζ hζ γ * g = central F ζ hζ ε * g * u := by
  have hγ := γ.property
  change KPFiniteComponents.diagonal F γ ∈
    (U.toOpenSubgroup.toSubgroup.map (finiteBase F ζ hζ)).map
      (MulAut.conj (finiteBase F ζ hζ g)).toMonoidHom at hγ
  obtain ⟨b, hb, he⟩ := hγ
  obtain ⟨u, hu, rfl⟩ := hb
  have hp : finiteBase F ζ hζ (finiteRationalLift F ζ hζ γ) =
      finiteBase F ζ hζ (g * u * g⁻¹) := by
    rw [← MonoidHom.comp_apply, (finite_cover_exact F ζ hζ).2.2.2.1]
    simpa [MulAut.conj_apply] using he.symm
  have hk : finiteRationalLift F ζ hζ γ * (g * u * g⁻¹)⁻¹ ∈
      (central F ζ hζ).range := by
    rw [(finite_cover_exact F ζ hζ).2.1]
    change finiteBase F ζ hζ _ = 1
    rw [map_mul, map_inv, hp, mul_inv_cancel]
  obtain ⟨ε, hε⟩ := hk
  refine ⟨ε, ⟨u, hu⟩, ?_⟩
  have heq := (mul_inv_eq_iff_eq_mul).mp hε.symm
  simpa [mul_assoc] using congrArg (fun c : FiniteCover F ζ hζ => c * g) heq

private def Comparison (U : CompactOpenLevel (FiniteCover F ζ hζ))
    (g : FiniteCover F ζ hζ) (γ : Component F ζ hζ U g) (ε : rootsOfUnity 3 F) : Prop :=
  ∃ u : U.toOpenSubgroup,
    finiteRationalLift F ζ hζ γ * g = central F ζ hζ ε * g * u

private theorem comparison_mul (U : CompactOpenLevel (FiniteCover F ζ hζ))
    (g : FiniteCover F ζ hζ) (γ δ : Component F ζ hζ U g) (ε η : rootsOfUnity 3 F)
    (hγ : Comparison F ζ hζ U g γ ε) (hδ : Comparison F ζ hζ U g δ η) :
    Comparison F ζ hζ U g (γ * δ) (ε * η) := by
  obtain ⟨u, hu⟩ := hγ
  obtain ⟨v, hv⟩ := hδ
  refine ⟨u * v, ?_⟩
  change finiteRationalLift F ζ hζ (γ * δ) * g =
    central F ζ hζ (ε * η) * g * ((u : FiniteCover F ζ hζ) * v)
  calc
    finiteRationalLift F ζ hζ (γ * δ) * g =
      finiteRationalLift F ζ hζ γ * (central F ζ hζ η * g * v) := by rw [map_mul, mul_assoc, hv]
    _ = central F ζ hζ η * (finiteRationalLift F ζ hζ γ * g) * v := by
      rw [← mul_assoc, ← mul_assoc, ← central_comm F ζ hζ η]
      group
    _ = central F ζ hζ η * (central F ζ hζ ε * g * u) * v := by rw [hu]
    _ = _ := by
      simp only [map_mul, ← mul_assoc]
      rw [central_comm F ζ hζ η (central F ζ hζ ε)]

private theorem comparison_unique (U : CompactOpenLevel (FiniteCover F ζ hζ))
    (g : FiniteCover F ζ hζ)
    (hU : U.toOpenSubgroup.toSubgroup.comap (central F ζ hζ) = ⊥)
    (γ : Component F ζ hζ U g) (ε η : rootsOfUnity 3 F)
    (hε : Comparison F ζ hζ U g γ ε) (hη : Comparison F ζ hζ U g γ η) : ε = η := by
  obtain ⟨u, hu⟩ := hε
  obtain ⟨v, hv⟩ := hη
  have he : central F ζ hζ (η⁻¹ * ε) = (v : FiniteCover F ζ hζ) * u⁻¹ := by
    have hc := hu.symm.trans hv
    rw [central_comm F ζ hζ ε g, central_comm F ζ hζ η g] at hc
    have hc' : central F ζ hζ ε * u = central F ζ hζ η * v := by
      apply mul_left_cancel (a := g)
      simpa [mul_assoc] using hc
    have heq := congrArg (fun x : FiniteCover F ζ hζ =>
      (central F ζ hζ η)⁻¹ * x * (u : FiniteCover F ζ hζ)⁻¹) hc'
    simpa [map_mul, map_inv, mul_assoc] using heq
  have hm : η⁻¹ * ε ∈ U.toOpenSubgroup.toSubgroup.comap (central F ζ hζ) := by
    change central F ζ hζ (η⁻¹ * ε) ∈ U.toOpenSubgroup
    rw [he]
    exact U.toOpenSubgroup.mul_mem v.property (U.toOpenSubgroup.inv_mem u.property)
  rw [hU, Subgroup.mem_bot] at hm
  exact (inv_mul_eq_one.mp hm).symm

theorem descentCharacter_exists (U : CompactOpenLevel (FiniteCover F ζ hζ))
    (g : FiniteCover F ζ hζ) :
    ∃ ρ : Component F ζ hζ U g →* rootsOfUnity 3 F,
      ∀ γ : Component F ζ hζ U g,
        ∃ u : U.toOpenSubgroup,
          finiteRationalLift F ζ hζ γ * g = central F ζ hζ (ρ γ)⁻¹ * g * u := by
  have hcard : Nat.card (rootsOfUnity 3 F) = 3 :=
    (hζ.pow (by decide) (by decide : 12 = 4 * 3)).card_rootsOfUnity
  letI : Fact (Nat.Prime (Nat.card (rootsOfUnity 3 F))) := ⟨by rw [hcard]; exact Nat.prime_three⟩
  rcases (U.toOpenSubgroup.toSubgroup.comap (central F ζ hζ)).eq_bot_or_eq_top_of_prime_card with hU | hU
  · let c (γ : Component F ζ hζ U g) : rootsOfUnity 3 F :=
      (finiteComparison_exists F ζ hζ U g γ).choose
    have hc : ∀ γ, Comparison F ζ hζ U g γ (c γ) := fun γ =>
      (finiteComparison_exists F ζ hζ U g γ).choose_spec
    let r : Component F ζ hζ U g →* rootsOfUnity 3 F := {
      toFun := c
      map_one' := comparison_unique F ζ hζ U g hU 1 (c 1) 1 (hc 1)
        ⟨1, by simp⟩
      map_mul' := fun γ δ => comparison_unique F ζ hζ U g hU (γ * δ)
        (c (γ * δ)) (c γ * c δ) (hc (γ * δ))
          (comparison_mul F ζ hζ U g γ δ (c γ) (c δ) (hc γ) (hc δ)) }
    refine ⟨(invMonoidHom : rootsOfUnity 3 F →* rootsOfUnity 3 F).comp r, ?_⟩
    intro γ
    change Comparison F ζ hζ U g γ (c γ)
    exact hc γ
  · refine ⟨1, ?_⟩
    intro γ
    obtain ⟨ε, u, hu⟩ := finiteComparison_exists F ζ hζ U g γ
    have hε : central F ζ hζ ε ∈ U.toOpenSubgroup := by
      change ε ∈ U.toOpenSubgroup.toSubgroup.comap (central F ζ hζ)
      rw [hU]
      trivial
    refine ⟨⟨central F ζ hζ ε * u, U.toOpenSubgroup.mul_mem hε u.property⟩, ?_⟩
    simpa [central_comm F ζ hζ ε g, mul_assoc] using hu

def sections (U : CompactOpenLevel (FiniteCover F ζ hζ))
    (g : FiniteCover F ζ hζ) (ρ : Component F ζ hζ U g →* rootsOfUnity 3 F) :
    Submodule ℂ (SymmetricSpace F → ℂ) where
  carrier := {f | (∀ x, f x ∈ scalarFiber F ζ hζ U) ∧
    ∀ (γ : Component F ζ hζ U g) x,
      f ((γ : KPCuspArithmetic.PGL2 F) • x) = (chi F ζ hζ (ρ γ) : ℂ) * f x}
  zero_mem' := ⟨fun x => (scalarFiber F ζ hζ U).zero_mem, by intro γ x; simp⟩
  add_mem' := by
    rintro f g ⟨hf1, hf2⟩ ⟨hg1, hg2⟩
    refine ⟨fun x => (scalarFiber F ζ hζ U).add_mem (hf1 x) (hg1 x), ?_⟩
    intro γ x
    simp only [Pi.add_apply]
    rw [hf2 γ x, hg2 γ x, mul_add]
  smul_mem' := by
    rintro c f ⟨hf1, hf2⟩
    refine ⟨fun x => (scalarFiber F ζ hζ U).smul_mem c (hf1 x), ?_⟩
    intro γ x
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hf2 γ x]
    ring

def flatLineRelation (U : CompactOpenLevel (FiniteCover F ζ hζ))
    (g : FiniteCover F ζ hζ) (ρ : Component F ζ hζ U g →* rootsOfUnity 3 F) :
    Setoid (SymmetricSpace F × scalarFiber F ζ hζ U) where
  r p p' := ∃ γ : Component F ζ hζ U g,
    p'.1 = (γ : KPCuspArithmetic.PGL2 F) • p.1 ∧
    (p'.2 : ℂ) = (chi F ζ hζ (ρ γ) : ℂ) * (p.2 : ℂ)
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro p
      exact ⟨1, by simp, by simp⟩
    · rintro p p' ⟨γ, h1, h2⟩
      refine ⟨γ⁻¹, ?_, ?_⟩
      · rw [h1, ← mul_smul, Subgroup.coe_inv, inv_mul_cancel, one_smul]
      · have hz : (chi F ζ hζ (ρ (γ⁻¹)) : ℂˣ) * (chi F ζ hζ (ρ γ) : ℂˣ) = 1 := by
          rw [map_inv, map_inv, inv_mul_cancel]
        have hz' : (chi F ζ hζ (ρ (γ⁻¹)) : ℂ) * (chi F ζ hζ (ρ γ) : ℂ) = 1 := by
          rw [← Units.val_mul, hz, Units.val_one]
        rw [h2, ← mul_assoc, hz', one_mul]
    · rintro p p' p'' ⟨γ, h1, h2⟩ ⟨δ, h3, h4⟩
      refine ⟨δ * γ, ?_, ?_⟩
      · rw [h3, h1, ← mul_smul, Subgroup.coe_mul]
      · rw [h4, h2, ← mul_assoc, ← Units.val_mul, ← map_mul, ← map_mul]

abbrev OrbifoldLine (U : CompactOpenLevel (FiniteCover F ζ hζ))
    (g : FiniteCover F ζ hζ) (ρ : Component F ζ hζ U g →* rootsOfUnity 3 F) :=
  Quotient (flatLineRelation F ζ hζ U g ρ)

def chartMultiplier (U : CompactOpenLevel (FiniteCover F ζ hζ))
    (g : FiniteCover F ζ hζ) (ρ : Component F ζ hζ U g →* rootsOfUnity 3 F)
    (b : SymmetricSpace F → rootsOfUnity 3 F)
    (γ : Component F ζ hζ U g) (x : SymmetricSpace F) : rootsOfUnity 3 F :=
  b ((γ : KPCuspArithmetic.PGL2 F) • x) * ρ γ * (b x)⁻¹

private theorem chi_norm (ε : rootsOfUnity 3 F) : ‖(chi F ζ hζ ε : ℂ)‖ = 1 := by
  apply IsOfFinOrder.norm_eq_one
  apply isOfFinOrder_iff_pow_eq_one.mpr
  refine ⟨3, by decide, ?_⟩
  have hp : ε ^ 3 = 1 := by
    apply Subtype.ext
    exact (mem_rootsOfUnity 3 _).mp ε.property
  simpa only [map_pow, map_one, Units.val_pow_eq_pow_val, Units.val_one] using
    congrArg (fun x => (chi F ζ hζ x : ℂ)) hp

theorem unitary_chart_cocycle (U : CompactOpenLevel (FiniteCover F ζ hζ))
    (g : FiniteCover F ζ hζ) (ρ : Component F ζ hζ U g →* rootsOfUnity 3 F)
    (b : SymmetricSpace F → rootsOfUnity 3 F) (hb : IsLocallyConstant b) :
    (∀ ε : rootsOfUnity 3 F, ‖(chi F ζ hζ ε : ℂ)‖ = 1) ∧
    (∀ γ : Component F ζ hζ U g,
      IsLocallyConstant (chartMultiplier F ζ hζ U g ρ b γ)) ∧
    (∀ (γ δ : Component F ζ hζ U g) x,
      chartMultiplier F ζ hζ U g ρ b (γ * δ) x =
        chartMultiplier F ζ hζ U g ρ b γ ((δ : KPCuspArithmetic.PGL2 F) • x) *
          chartMultiplier F ζ hζ U g ρ b δ x) ∧
    (∀ (γ : Component F ζ hζ U g) x,
      ‖(chi F ζ hζ (chartMultiplier F ζ hζ U g ρ b γ x) : ℂ)‖ = 1) := by
  refine ⟨chi_norm F ζ hζ, ?_, ?_, ?_⟩
  · intro γ
    exact ((hb.comp_continuous (KPCuspSiegel.continuous_action F γ)).mul
      (IsLocallyConstant.const (ρ γ))).mul (hb.comp Inv.inv)
  · intro γ δ x
    simp only [chartMultiplier, Subgroup.coe_mul, mul_smul, map_mul]
    group
  · intro γ x
    exact chi_norm F ζ hζ _

def finiteOrbit (U : CompactOpenLevel (FiniteCover F ζ hζ))
    (g : FiniteCover F ζ hζ) : Set (FiniteCover F ζ hζ) :=
  {c | ∃ (ε : rootsOfUnity 3 F) (u : U.toOpenSubgroup),
    c = central F ζ hζ ε * g * u}

def automorphicScalars (U : CompactOpenLevel (FiniteCover F ζ hζ))
    (g : FiniteCover F ζ hζ) :
    Submodule ℂ (SymmetricSpace F × FiniteCover F ζ hζ → ℂ) where
  carrier := {H |
    (∀ x c, c ∉ finiteOrbit F ζ hζ U g → H (x,c) = 0) ∧
    (∀ x c (ε : rootsOfUnity 3 F),
      H (x, central F ζ hζ ε * c) = (chi F ζ hζ ε : ℂ) * H (x,c)) ∧
    (∀ x c (u : U.toOpenSubgroup), H (x,c * u) = H (x,c)) ∧
    (∀ (γ : Component F ζ hζ U g) x c,
      H ((γ : KPCuspArithmetic.PGL2 F) • x,
        finiteRationalLift F ζ hζ γ * c) = H (x,c))}
  zero_mem' := ⟨by intro x c _; simp, by intro x c ε; simp,
    by intro x c u; simp, by intro γ x c; simp⟩
  add_mem' := by
    rintro f g ⟨hf1, hf2, hf3, hf4⟩ ⟨hg1, hg2, hg3, hg4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x c hc; simp only [Pi.add_apply]; rw [hf1 x c hc, hg1 x c hc, add_zero]
    · intro x c ε; simp only [Pi.add_apply]; rw [hf2 x c ε, hg2 x c ε, mul_add]
    · intro x c u; simp only [Pi.add_apply]; rw [hf3 x c u, hg3 x c u]
    · intro γ x c; simp only [Pi.add_apply]; rw [hf4 γ x c, hg4 γ x c]
  smul_mem' := by
    rintro a f ⟨hf1, hf2, hf3, hf4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x c hc; simp only [Pi.smul_apply]; rw [hf1 x c hc, smul_zero]
    · intro x c ε; simp only [Pi.smul_apply, smul_eq_mul]; rw [hf2 x c ε]; ring
    · intro x c u; simp only [Pi.smul_apply]; rw [hf3 x c u]
    · intro γ x c; simp only [Pi.smul_apply]; rw [hf4 γ x c]

def restriction (U : CompactOpenLevel (FiniteCover F ζ hζ)) (g : FiniteCover F ζ hζ)
    (ρ : Component F ζ hζ U g →* rootsOfUnity 3 F)
    (hρ : ∀ γ : Component F ζ hζ U g, ∃ u : U.toOpenSubgroup,
      finiteRationalLift F ζ hζ γ * g = central F ζ hζ (ρ γ)⁻¹ * g * u) :
    automorphicScalars F ζ hζ U g →ₗ[ℂ] sections F ζ hζ U g ρ where
  toFun H := ⟨fun x => H.val (x, g), by
    refine ⟨?_, ?_⟩
    · intro x ε hε
      have hr := H.property.2.2.1 x g (⟨central F ζ hζ ε, hε⟩ : U.toOpenSubgroup)
      have hg := H.property.2.1 x g ε
      rw [central_comm F ζ hζ ε g] at hg
      exact hg.symm.trans hr
    · intro γ x
      obtain ⟨u, hu⟩ := hρ γ
      have ha := H.property.2.2.2 γ x g
      rw [hu, H.property.2.2.1, H.property.2.1] at ha
      have hi : (chi F ζ hζ ((ρ γ)⁻¹) : ℂ) * (chi F ζ hζ (ρ γ) : ℂ) = 1 := by
        simp [map_inv]
      have he := congrArg (fun a : ℂ => (chi F ζ hζ (ρ γ) : ℂ) * a) ha
      simpa [map_inv, mul_assoc] using he⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem restriction_injective (U : CompactOpenLevel (FiniteCover F ζ hζ))
    (g : FiniteCover F ζ hζ) (ρ : Component F ζ hζ U g →* rootsOfUnity 3 F)
    (hρ : ∀ γ : Component F ζ hζ U g, ∃ u : U.toOpenSubgroup,
      finiteRationalLift F ζ hζ γ * g = central F ζ hζ (ρ γ)⁻¹ * g * u) :
    Function.Injective (restriction F ζ hζ U g ρ hρ) := by
  intro H J he
  apply Subtype.ext
  funext p
  rcases p with ⟨x, c⟩
  by_cases hc : c ∈ finiteOrbit F ζ hζ U g
  · obtain ⟨ε, u, rfl⟩ := hc
    rw [H.property.2.2.1, J.property.2.2.1, H.property.2.1, J.property.2.1]
    have hx := congrArg (fun f : sections F ζ hζ U g ρ => f.val x) he
    exact congrArg ((chi F ζ hζ ε : ℂ) * ·) hx
  · rw [H.property.1 x c hc, J.property.1 x c hc]

private theorem orbit_scalar_independent (U : CompactOpenLevel (FiniteCover F ζ hζ))
    (g : FiniteCover F ζ hζ) (ε η : rootsOfUnity 3 F) (u v : U.toOpenSubgroup)
    (he : central F ζ hζ ε * g * u = central F ζ hζ η * g * v)
    (a : scalarFiber F ζ hζ U) : (chi F ζ hζ ε : ℂ) * a = (chi F ζ hζ η : ℂ) * a := by
  rw [central_comm F ζ hζ ε g, central_comm F ζ hζ η g] at he
  have hc : central F ζ hζ ε * u = central F ζ hζ η * v := by
    apply mul_left_cancel (a := g)
    simpa [mul_assoc] using he
  have hh : central F ζ hζ (η⁻¹ * ε) = (v : FiniteCover F ζ hζ) * u⁻¹ := by
    have heq := congrArg (fun x : FiniteCover F ζ hζ =>
      (central F ζ hζ η)⁻¹ * x * (u : FiniteCover F ζ hζ)⁻¹) hc
    simpa [map_mul, map_inv, mul_assoc] using heq
  have hm : central F ζ hζ (η⁻¹ * ε) ∈ U.toOpenSubgroup := by
    rw [hh]
    exact U.toOpenSubgroup.mul_mem v.property (U.toOpenSubgroup.inv_mem u.property)
  have ha := a.property (η⁻¹ * ε) hm
  have heq := congrArg (fun z : ℂ => (chi F ζ hζ η : ℂ) * z) ha
  simpa [map_mul, map_inv, mul_assoc] using heq

def extensionValue (U : CompactOpenLevel (FiniteCover F ζ hζ))
    (g : FiniteCover F ζ hζ) (f : SymmetricSpace F → scalarFiber F ζ hζ U)
    (x : SymmetricSpace F) (c : FiniteCover F ζ hζ) : ℂ :=
  if hc : c ∈ finiteOrbit F ζ hζ U g then
    (chi F ζ hζ hc.choose : ℂ) * f x else 0

private theorem extensionValue_formula (U : CompactOpenLevel (FiniteCover F ζ hζ))
    (g : FiniteCover F ζ hζ) (f : SymmetricSpace F → scalarFiber F ζ hζ U)
    (x : SymmetricSpace F) (ε : rootsOfUnity 3 F) (u : U.toOpenSubgroup) :
    extensionValue F ζ hζ U g f x (central F ζ hζ ε * g * u) =
      (chi F ζ hζ ε : ℂ) * f x := by
  have hc : central F ζ hζ ε * g * u ∈ finiteOrbit F ζ hζ U g := ⟨ε, u, rfl⟩
  rw [extensionValue, dif_pos hc]
  exact orbit_scalar_independent F ζ hζ U g hc.choose ε hc.choose_spec.choose u
    hc.choose_spec.choose_spec.symm (f x)

private theorem finiteOrbit_central_iff (U : CompactOpenLevel (FiniteCover F ζ hζ))
    (g c : FiniteCover F ζ hζ) (ε : rootsOfUnity 3 F) :
    central F ζ hζ ε * c ∈ finiteOrbit F ζ hζ U g ↔ c ∈ finiteOrbit F ζ hζ U g := by
  constructor
  · rintro ⟨η, u, hu⟩
    refine ⟨ε⁻¹ * η, u, ?_⟩
    have he := congrArg (fun z => (central F ζ hζ ε)⁻¹ * z) hu
    simpa [map_mul, map_inv, mul_assoc] using he
  · rintro ⟨η, u, rfl⟩
    exact ⟨ε * η, u, by simp [map_mul, mul_assoc]⟩

private theorem finiteOrbit_right_iff (U : CompactOpenLevel (FiniteCover F ζ hζ))
    (g c : FiniteCover F ζ hζ) (u : U.toOpenSubgroup) :
    c * u ∈ finiteOrbit F ζ hζ U g ↔ c ∈ finiteOrbit F ζ hζ U g := by
  constructor
  · rintro ⟨ε, v, hv⟩
    refine ⟨ε, v * u⁻¹, ?_⟩
    have he := congrArg (fun z => z * (u : FiniteCover F ζ hζ)⁻¹) hv
    simpa [mul_assoc] using he
  · rintro ⟨ε, v, rfl⟩
    exact ⟨ε, v * u, by simp [mul_assoc]⟩

private theorem finiteOrbit_rational_iff (U : CompactOpenLevel (FiniteCover F ζ hζ))
    (g c : FiniteCover F ζ hζ) (ρ : Component F ζ hζ U g →* rootsOfUnity 3 F)
    (hρ : ∀ γ : Component F ζ hζ U g, ∃ u : U.toOpenSubgroup,
      finiteRationalLift F ζ hζ γ * g = central F ζ hζ (ρ γ)⁻¹ * g * u)
    (γ : Component F ζ hζ U g) :
    finiteRationalLift F ζ hζ γ * c ∈ finiteOrbit F ζ hζ U g ↔
      c ∈ finiteOrbit F ζ hζ U g := by
  have hp : ∀ (δ : Component F ζ hζ U g) (d : FiniteCover F ζ hζ),
      d ∈ finiteOrbit F ζ hζ U g → finiteRationalLift F ζ hζ δ * d ∈ finiteOrbit F ζ hζ U g := by
    intro δ d hd
    obtain ⟨ε, u, rfl⟩ := hd
    obtain ⟨v, hv⟩ := hρ δ
    refine ⟨ε * (ρ δ)⁻¹, v * u, ?_⟩
    calc
      finiteRationalLift F ζ hζ δ * (central F ζ hζ ε * g * u) =
        central F ζ hζ ε * (finiteRationalLift F ζ hζ δ * g) * u := by
          simp only [← mul_assoc]
          rw [← central_comm F ζ hζ ε]
      _ = _ := by rw [hv]; simp [map_mul, mul_assoc]
  constructor
  · intro hc
    have he := hp γ⁻¹ _ hc
    simpa [map_inv, mul_assoc] using he
  · exact hp γ c

def extension (U : CompactOpenLevel (FiniteCover F ζ hζ)) (g : FiniteCover F ζ hζ)
    (ρ : Component F ζ hζ U g →* rootsOfUnity 3 F)
    (hρ : ∀ γ : Component F ζ hζ U g, ∃ u : U.toOpenSubgroup,
      finiteRationalLift F ζ hζ γ * g = central F ζ hζ (ρ γ)⁻¹ * g * u) :
    sections F ζ hζ U g ρ →ₗ[ℂ] automorphicScalars F ζ hζ U g where
  toFun f := ⟨fun p => extensionValue F ζ hζ U g (fun x => ⟨f.val x, f.property.1 x⟩) p.1 p.2, by
    let fv : SymmetricSpace F → scalarFiber F ζ hζ U := fun x => ⟨f.val x, f.property.1 x⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x c hc
      exact dif_neg hc
    · intro x c ε
      by_cases hc : c ∈ finiteOrbit F ζ hζ U g
      · obtain ⟨η, u, rfl⟩ := hc
        have he : central F ζ hζ ε * (central F ζ hζ η * g * u) =
            central F ζ hζ (ε * η) * g * u := by simp [map_mul, mul_assoc]
        change extensionValue F ζ hζ U g fv x _ = _ * extensionValue F ζ hζ U g fv x _
        rw [he]
        dsimp only [Prod.fst, Prod.snd]
        rw [extensionValue_formula, extensionValue_formula]
        simp [map_mul, mul_assoc]
      · have hn := (finiteOrbit_central_iff F ζ hζ U g c ε).not.mpr hc
        simp only [extensionValue, dif_neg hc, dif_neg hn, mul_zero]
    · intro x c u
      by_cases hc : c ∈ finiteOrbit F ζ hζ U g
      · obtain ⟨ε, v, rfl⟩ := hc
        change extensionValue F ζ hζ U g fv x _ = extensionValue F ζ hζ U g fv x _
        have he : (central F ζ hζ ε * g * v) * u = central F ζ hζ ε * g * (v * u) := by
          simp [mul_assoc]
        rw [he]
        dsimp only [Prod.fst, Prod.snd]
        erw [extensionValue_formula F ζ hζ U g fv x ε (v * u)]
        rw [extensionValue_formula]
      · have hn := (finiteOrbit_right_iff F ζ hζ U g c u).not.mpr hc
        simp only [extensionValue, dif_neg hc, dif_neg hn]
    · intro γ x c
      by_cases hc : c ∈ finiteOrbit F ζ hζ U g
      · obtain ⟨ε, u, rfl⟩ := hc
        obtain ⟨v, hv⟩ := hρ γ
        have he : finiteRationalLift F ζ hζ γ * (central F ζ hζ ε * g * u) =
            central F ζ hζ (ε * (ρ γ)⁻¹) * g * (v * u) := by
          calc
            _ = central F ζ hζ ε * (finiteRationalLift F ζ hζ γ * g) * u := by
              simp only [← mul_assoc]; rw [← central_comm F ζ hζ ε]
            _ = _ := by rw [hv]; simp [map_mul, mul_assoc]
        change extensionValue F ζ hζ U g fv _ _ = extensionValue F ζ hζ U g fv x _
        rw [he]
        dsimp only [Prod.fst, Prod.snd]
        erw [extensionValue_formula F ζ hζ U g fv _ (ε * (ρ γ)⁻¹) (v * u)]
        rw [extensionValue_formula]
        change _ * f.val _ = _ * f.val x
        rw [f.property.2 γ x]
        simp [map_mul, map_inv, mul_assoc]
      · have hn := (finiteOrbit_rational_iff F ζ hζ U g c ρ hρ γ).not.mpr hc
        simp only [extensionValue, dif_neg hc, dif_neg hn]⟩
  map_add' f h := by
    apply Subtype.ext
    funext p
    change extensionValue F ζ hζ U g (fun x => ⟨f.val x + h.val x, _⟩) p.1 p.2 =
      extensionValue F ζ hζ U g (fun x => ⟨f.val x, _⟩) p.1 p.2 +
        extensionValue F ζ hζ U g (fun x => ⟨h.val x, _⟩) p.1 p.2
    by_cases hc : p.2 ∈ finiteOrbit F ζ hζ U g
    · simp only [extensionValue, dif_pos hc, mul_add]
    · simp only [extensionValue, dif_neg hc, add_zero]
  map_smul' a f := by
    apply Subtype.ext
    funext p
    change extensionValue F ζ hζ U g (fun x => ⟨a * f.val x, _⟩) p.1 p.2 =
      a * extensionValue F ζ hζ U g (fun x => ⟨f.val x, _⟩) p.1 p.2
    by_cases hc : p.2 ∈ finiteOrbit F ζ hζ U g
    · simp only [extensionValue, dif_pos hc]
      ring
    · simp only [extensionValue, dif_neg hc, mul_zero]

def sectionEquiv (U : CompactOpenLevel (FiniteCover F ζ hζ)) (g : FiniteCover F ζ hζ)
    (ρ : Component F ζ hζ U g →* rootsOfUnity 3 F)
    (hρ : ∀ γ : Component F ζ hζ U g, ∃ u : U.toOpenSubgroup,
      finiteRationalLift F ζ hζ γ * g = central F ζ hζ (ρ γ)⁻¹ * g * u) :
    automorphicScalars F ζ hζ U g ≃ₗ[ℂ] sections F ζ hζ U g ρ :=
  LinearEquiv.ofLinear (restriction F ζ hζ U g ρ hρ) (extension F ζ hζ U g ρ hρ)
    (by
      ext f x
      change extensionValue F ζ hζ U g (fun y => ⟨f.val y, f.property.1 y⟩) x g = f.val x
      have he : g = central F ζ hζ 1 * g * (1 : U.toOpenSubgroup) := by simp
      simpa using extensionValue_formula F ζ hζ U g
        (fun y => ⟨f.val y, f.property.1 y⟩) x 1 (1 : U.toOpenSubgroup))
    (by
      apply LinearMap.ext
      intro H
      apply restriction_injective F ζ hζ U g ρ hρ
      apply Subtype.ext
      funext x
      change extensionValue F ζ hζ U g
        (fun y => ⟨H.val (y,g), _⟩) x g = H.val (x,g)
      have he : g = central F ζ hζ 1 * g * (1 : U.toOpenSubgroup) := by simp
      simpa using extensionValue_formula F ζ hζ U g
        (fun y => ⟨H.val (y,g), _⟩) x 1 (1 : U.toOpenSubgroup))

structure LineOutput (U : CompactOpenLevel (FiniteCover F ζ hζ))
    (g : FiniteCover F ζ hζ) where
  rho : Component F ζ hζ U g →* rootsOfUnity 3 F
  finite_comparison : ∀ γ : Component F ζ hζ U g,
    ∃ u : U.toOpenSubgroup,
      finiteRationalLift F ζ hζ γ * g = central F ζ hζ (rho γ)⁻¹ * g * u
  unitary : ∀ ε : rootsOfUnity 3 F, ‖(chi F ζ hζ ε : ℂ)‖ = 1
  locally_constant : ∀ γ : Component F ζ hζ U g,
    IsLocallyConstant (fun _ : SymmetricSpace F => rho γ)
  hermitian : ∀ (γ : Component F ζ hζ U g) (a : scalarFiber F ζ hζ U),
    ‖(chi F ζ hζ (rho γ) : ℂ) * (a : ℂ)‖ = ‖(a : ℂ)‖
  rank : scalarFiber F ζ hζ U = ⊥ ∨ scalarFiber F ζ hζ U = ⊤
  rank_zero : (∃ ε : rootsOfUnity 3 F,
    central F ζ hζ ε ∈ U.toOpenSubgroup ∧ chi F ζ hζ ε ≠ 1) →
    scalarFiber F ζ hζ U = ⊥
  realization : automorphicScalars F ζ hζ U g ≃ₗ[ℂ] sections F ζ hζ U g rho
  realization_formula : ∀ (H : automorphicScalars F ζ hζ U g) x,
    (realization H).val x = H.val (x,g)

theorem lineOutput_exists (U : CompactOpenLevel (FiniteCover F ζ hζ))
    (g : FiniteCover F ζ hζ) : Nonempty (LineOutput F ζ hζ U g) := by
  obtain ⟨ρ, hρ⟩ := descentCharacter_exists F ζ hζ U g
  exact ⟨{
    rho := ρ
    finite_comparison := hρ
    unitary := chi_norm F ζ hζ
    locally_constant := fun γ => IsLocallyConstant.const (ρ γ)
    hermitian := fun γ a => by rw [norm_mul, chi_norm F ζ hζ, one_mul]
    rank := scalarFiber_rank F ζ hζ U
    rank_zero := scalarFiber_rank_zero F ζ hζ U
    realization := sectionEquiv F ζ hζ U g ρ hρ
    realization_formula := fun _ _ => rfl }⟩

def cuspInclusion (Γ : Subgroup (KPCuspArithmetic.PGL2 F))
    (q : KPCuspArithmetic.Cusp F) (σ : KPCuspArithmetic.PGL2 F) :
    KPCuspArithmetic.conjugatedStabilizer F Γ q σ →* Γ :=
  (((MulAut.conj σ).toMonoidHom).comp
    (KPCuspArithmetic.conjugatedStabilizer F Γ q σ).subtype).codRestrict Γ (by
      intro s
      obtain ⟨k, hk, hk_eq⟩ := Subgroup.mem_map.mp s.property
      have hconj : (MulAut.conj σ) (s : KPCuspArithmetic.PGL2 F) = k := by
        rw [← hk_eq]
        simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply]
        group
      change (MulAut.conj σ) (s : KPCuspArithmetic.PGL2 F) ∈ Γ
      rw [hconj]
      exact hk.1)

theorem cuspInclusion_formula (Γ : Subgroup (KPCuspArithmetic.PGL2 F))
    (q : KPCuspArithmetic.Cusp F) (σ : KPCuspArithmetic.PGL2 F)
    (s : KPCuspArithmetic.conjugatedStabilizer F Γ q σ) :
    (cuspInclusion F Γ q σ s : KPCuspArithmetic.PGL2 F) = σ * s * σ⁻¹ := by
  simp only [cuspInclusion, MonoidHom.codRestrict_apply, MonoidHom.comp_apply,
    Subgroup.subtype_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe,
    MulAut.conj_apply]

section Cusp
variable {F ζ hζ}
variable (S : Subgroup (KPCuspArithmetic.PGL2 F))
variable (D : KPCuspCharts.ParabolicData F S) (ρ : S →* rootsOfUnity 3 F)

def kernelLattice : AddSubgroup F where
  carrier := {x | x ∈ D.L ∧ ∀ hx : x ∈ D.L,
    ρ (D.inclusion (Multiplicative.ofAdd (⟨x,hx⟩ : D.L))) = 1}
  zero_mem' := by
    refine ⟨D.L.zero_mem, ?_⟩
    intro hx
    have h : (⟨(0 : F), hx⟩ : D.L) = 0 := Subtype.ext rfl
    rw [h]
    simp
  add_mem' := by
    rintro x y ⟨hxL, hx⟩ ⟨hyL, hy⟩
    refine ⟨D.L.add_mem hxL hyL, ?_⟩
    intro h
    have hxy : (⟨x + y, h⟩ : D.L) =
        (⟨x, hxL⟩ : D.L) + (⟨y, hyL⟩ : D.L) := Subtype.ext rfl
    rw [hxy, ofAdd_add, map_mul, map_mul, hx hxL, hy hyL, one_mul]
  neg_mem' := by
    rintro x ⟨hxL, hx⟩
    refine ⟨D.L.neg_mem hxL, ?_⟩
    intro h
    have hxy : (⟨-x, h⟩ : D.L) = -(⟨x, hxL⟩ : D.L) := Subtype.ext rfl
    rw [hxy, ofAdd_neg, map_inv, map_inv, hx hxL, inv_one]

private def translationCharacter : D.L →+ Additive (rootsOfUnity 3 F) where
  toFun x := Additive.ofMul (ρ (D.inclusion (Multiplicative.ofAdd x)))
  map_zero' := by
    change ρ (D.inclusion 1) = 1
    simp
  map_add' x y := by
    change ρ (D.inclusion (Multiplicative.ofAdd x * Multiplicative.ofAdd y)) =
      ρ (D.inclusion (Multiplicative.ofAdd x)) * ρ (D.inclusion (Multiplicative.ofAdd y))
    simp

private theorem kernelLattice_subgroupOf :
    (kernelLattice S D ρ).addSubgroupOf D.L = (translationCharacter S D ρ).ker := by
  ext x
  change (x.val ∈ D.L ∧ ∀ hx : x.val ∈ D.L,
    ρ (D.inclusion (Multiplicative.ofAdd (⟨x.val, hx⟩ : D.L))) = 1) ↔
      ρ (D.inclusion (Multiplicative.ofAdd x)) = 1
  exact ⟨fun h => h.2 x.property, fun h => ⟨x.property, fun _ => h⟩⟩

private theorem kernelLattice_index : ((kernelLattice S D ρ).addSubgroupOf D.L).index ≤ 3 := by
  rw [kernelLattice_subgroupOf, AddSubgroup.index_ker]
  exact (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans
    (card_rootsOfUnity F 3)

private theorem kernelLattice_finite_deck :
    Finite (D.L ⧸ (kernelLattice S D ρ).addSubgroupOf D.L) := by
  rw [kernelLattice_subgroupOf]
  exact Finite.of_equiv _ (QuotientAddGroup.quotientKerEquivRange
    (translationCharacter S D ρ)).symm.toEquiv

abbrev KernelTorus := KPCuspCharts.Torus F (kernelLattice S D ρ)

def torusSections (V : Submodule ℂ ℂ) : Submodule ℂ (KernelTorus S D ρ → ℂ) where
  carrier := {f | (∀ z, f z ∈ V) ∧ ∀ (x : D.L) (y : KPCuspCharts.Horizontal F),
    f (QuotientAddGroup.mk (y + KPCuspCharts.embedding F x)) =
      (chi F ζ hζ (ρ (D.inclusion (Multiplicative.ofAdd x))) : ℂ) *
        f (QuotientAddGroup.mk y)}
  zero_mem' := ⟨fun z => V.zero_mem, by intro x y; simp⟩
  add_mem' := by
    rintro f g ⟨hf1, hf2⟩ ⟨hg1, hg2⟩
    refine ⟨fun z => V.add_mem (hf1 z) (hg1 z), ?_⟩
    intro x y
    simp only [Pi.add_apply]
    rw [hf2 x y, hg2 x y, mul_add]
  smul_mem' := by
    rintro c f ⟨hf1, hf2⟩
    refine ⟨fun z => V.smul_mem c (hf1 z), ?_⟩
    intro x y
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hf2 x y]
    ring

def horizontalSections (V : Submodule ℂ ℂ) :
    Submodule ℂ (KPCuspCharts.Horizontal F → ℂ) where
  carrier := {f | (∀ y, f y ∈ V) ∧ ∀ (x : D.L) y,
    f (y + KPCuspCharts.embedding F x) =
      (chi F ζ hζ (ρ (D.inclusion (Multiplicative.ofAdd x))) : ℂ) * f y}
  zero_mem' := ⟨fun y => V.zero_mem, by intro x y; simp⟩
  add_mem' := by
    rintro f g ⟨hf1, hf2⟩ ⟨hg1, hg2⟩
    refine ⟨fun y => V.add_mem (hf1 y) (hg1 y), ?_⟩
    intro x y
    simp only [Pi.add_apply]
    rw [hf2 x y, hg2 x y, mul_add]
  smul_mem' := by
    rintro c f ⟨hf1, hf2⟩
    refine ⟨fun y => V.smul_mem c (hf1 y), ?_⟩
    intro x y
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hf2 x y]
    ring

theorem kernelLattice_stable (s : S) (x : kernelLattice S D ρ) :
    ((D.ratio s : Fˣ) : F) * x ∈ kernelLattice S D ρ := by
  obtain ⟨τ, hτ1, hτmul, hτformula⟩ := KPCuspLogShape.upper_translation_cocycle
    F S D.upper D.E D.ratio D.ratioFormula
  have hτi (y : D.L) : τ (D.inclusion (Multiplicative.ofAdd y)) = y := by
    obtain ⟨A, hA⟩ := Matrix.ProjGenLinGroup.mk_surjective
      (D.inclusion (Multiplicative.ofAdd y) : KPCuspArithmetic.PGL2 F)
    obtain ⟨hzero, hdiag, ht⟩ := D.unipotentFormula y A hA
    have hd : A 1 1 ≠ 0 := by
      intro hz
      exact A.det_ne_zero (by simp [Matrix.det_fin_two, hzero, hz])
    rw [hτformula _ _ hA, ht, hdiag, mul_div_cancel_right₀ _ hd]
  let xi : D.L := ⟨x.val, x.property.1⟩
  have hri : D.ratio (D.inclusion (Multiplicative.ofAdd xi)) = 1 := by
    apply MonoidHom.mem_ker.mp
    rw [← D.exact]
    exact ⟨Multiplicative.ofAdd xi, rfl⟩
  have hker : s * D.inclusion (Multiplicative.ofAdd xi) * s⁻¹ ∈ D.inclusion.range := by
    rw [D.exact, MonoidHom.mem_ker, map_mul, map_mul, hri, mul_one, map_inv, mul_inv_cancel]
  obtain ⟨y, hy⟩ := hker
  have hinv : ((D.ratio s : Fˣ) : F) * τ s⁻¹ + τ s = 0 := by
    rw [← hτmul, mul_inv_cancel, hτ1]
  have hconj : τ (s * D.inclusion (Multiplicative.ofAdd xi) * s⁻¹) =
      ((D.ratio s : Fˣ) : F) * x.val := by
    rw [hτmul, map_mul, hri, mul_one, hτmul, hτi]
    change ((D.ratio s : Fˣ) : F) * τ s⁻¹ +
      (((D.ratio s : Fˣ) : F) * x.val + τ s) = ((D.ratio s : Fˣ) : F) * x.val
    linear_combination hinv
  have hxy : (y.toAdd : F) = ((D.ratio s : Fˣ) : F) * x.val := by
    rw [← hτi y.toAdd]
    change τ (D.inclusion y) = _
    rw [hy, hconj]
  have hr : ρ (D.inclusion y) = 1 := by
    rw [hy, map_mul, map_mul, x.property.2 x.property.1, mul_one, map_inv, mul_inv_cancel]
  change ((D.ratio s : Fˣ) : F) * x.val ∈ kernelLattice S D ρ
  rw [← hxy]
  refine ⟨y.toAdd.property, ?_⟩
  intro h
  exact hr

private theorem horizontal_kernel_invariant (V : Submodule ℂ ℂ)
    (f : horizontalSections (ζ := ζ) (hζ := hζ) S D ρ V)
    (x : kernelLattice S D ρ) (y : KPCuspCharts.Horizontal F) :
    f.val (y + KPCuspCharts.embedding F x) = f.val y := by
  have he := f.property.2 (⟨x.val, x.property.1⟩ : D.L) y
  rw [x.property.2 x.property.1] at he
  simpa using he

def descendHorizontal (V : Submodule ℂ ℂ)
    (f : horizontalSections (ζ := ζ) (hζ := hζ) S D ρ V) : KernelTorus S D ρ → ℂ :=
  Quotient.lift f.val (by
    intro a b hab
    obtain ⟨x, hx, he⟩ := (QuotientAddGroup.leftRel_apply.mp hab)
    have hb : b = a + KPCuspCharts.embedding F x := by
      rw [he]
      abel
    rw [hb]
    exact (horizontal_kernel_invariant S D ρ V f ⟨x,hx⟩ a).symm)

def torusSectionEquiv (V : Submodule ℂ ℂ) :
    torusSections (ζ := ζ) (hζ := hζ) S D ρ V ≃ₗ[ℂ]
      horizontalSections (ζ := ζ) (hζ := hζ) S D ρ V where
  toFun f := ⟨fun y => f.val (QuotientAddGroup.mk y),
    ⟨fun y => f.property.1 _, f.property.2⟩⟩
  invFun f := ⟨descendHorizontal S D ρ V f, by
    refine ⟨?_, ?_⟩
    · intro z
      induction z using QuotientAddGroup.induction_on with
      | H y => exact f.property.1 y
    · intro x y
      exact f.property.2 x y⟩
  left_inv f := by
    apply Subtype.ext
    funext z
    induction z using QuotientAddGroup.induction_on with
    | H y => rfl
  right_inv f := rfl
  map_add' f g := rfl
  map_smul' a f := rfl

structure CuspOutput (V : Submodule ℂ ℂ) where
  kernel_le : kernelLattice S D ρ ≤ D.L
  index : ((kernelLattice S D ρ).addSubgroupOf D.L).index ≤ 3
  finite_deck : Finite (D.L ⧸ (kernelLattice S D ρ).addSubgroupOf D.L)
  deck_card : Nat.card (D.L ⧸ (kernelLattice S D ρ).addSubgroupOf D.L) ≤ 3
  compact : CompactSpace (KernelTorus S D ρ)
  stable : ∀ (s : S) (x : kernelLattice S D ρ),
    ((D.ratio s : Fˣ) : F) * x ∈ kernelLattice S D ρ
  monodromy : S →* (KernelTorus S D ρ ≃ₜ KernelTorus S D ρ)
  monodromy_formula : ∀ (s : S) (A : Matrix.GeneralLinearGroup (Fin 2) F)
      (y : KPCuspCharts.Horizontal F),
    Matrix.ProjGenLinGroup.mk A = (s : KPCuspArithmetic.PGL2 F) → A 1 0 = 0 →
    monodromy s (QuotientAddGroup.mk y) =
      QuotientAddGroup.mk (fun i => KPCuspCharts.embedding F ((D.ratio s : Fˣ) : F) i *
        y i + KPCuspCharts.embedding F (A 0 1 / A 1 1) i)
  preserves_sections : ∀ (s : S) (f : torusSections (ζ := ζ) (hζ := hζ) S D ρ V),
    (fun z => f.val (monodromy s z)) ∈ torusSections (ζ := ζ) (hζ := hζ) S D ρ V
  realization : torusSections (ζ := ζ) (hζ := hζ) S D ρ V ≃ₗ[ℂ]
    horizontalSections (ζ := ζ) (hζ := hζ) S D ρ V
  realization_formula : ∀ (f : torusSections (ζ := ζ) (hζ := hζ) S D ρ V) y,
    (realization f).val y = f.val (QuotientAddGroup.mk y)

private theorem triple_kernel (x : D.L) : (3 : ℤ) • (x : F) ∈ kernelLattice S D ρ := by
  refine ⟨D.L.zsmul_mem x.property 3, ?_⟩
  intro hx
  have he : (⟨(3 : ℤ) • (x : F), hx⟩ : D.L) = (3 : ℤ) • x := rfl
  rw [he]
  change ρ (D.inclusion ((Multiplicative.ofAdd x) ^ (3 : ℤ))) = 1
  rw [map_zpow, map_zpow]
  change ρ (D.inclusion (Multiplicative.ofAdd x)) ^ (3 : ℕ) = 1
  apply Subtype.ext
  exact (ρ (D.inclusion (Multiplicative.ofAdd x))).property
private theorem kernel_horiz_full (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (G : KPCuspCharts.ChartOutput F hF S D) :
    ∃ hd : DiscreteTopology (KPCuspCharts.translationLattice F (kernelLattice S D ρ)).toIntSubmodule,
    letI := hd; IsZLattice ℝ (KPCuspCharts.translationLattice F (kernelLattice S D ρ)).toIntSubmodule := by
  obtain ⟨hd, hf⟩ := G.lattice
  letI := hd
  letI := hf
  have hle : KPCuspCharts.translationLattice F (kernelLattice S D ρ) ≤
      KPCuspCharts.translationLattice F D.L := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨x, hx.1, rfl⟩
  letI : DiscreteTopology (KPCuspCharts.translationLattice F (kernelLattice S D ρ)).toIntSubmodule := DiscreteTopology.of_subset hd hle
  refine ⟨inferInstance, ⟨?_⟩⟩
  apply top_le_iff.mp
  rw [← IsZLattice.span_top (K := ℝ) (L := (KPCuspCharts.translationLattice F D.L).toIntSubmodule)]
  apply Submodule.span_le.mpr
  intro y hy
  obtain ⟨x, hx, rfl⟩ := hy
  have hm : (3 : ℤ) • KPCuspCharts.embedding F x ∈
      KPCuspCharts.translationLattice F (kernelLattice S D ρ) := by
    refine ⟨(3 : ℤ) • x, triple_kernel S D ρ ⟨x,hx⟩, ?_⟩
    exact map_zsmul _ _ _
  have hs := Submodule.subset_span (R := ℝ) hm
  have hh := Submodule.smul_mem (Submodule.span ℝ (KPCuspCharts.translationLattice F (kernelLattice S D ρ) : Set (KPCuspCharts.Horizontal F))) (1/3 : ℝ) hs
  rw [← Int.cast_smul_eq_zsmul ℝ, smul_smul] at hh
  norm_num at hh
  exact hh
private theorem conjugate_translation (s : S) (x : D.L) :
    ∃ (y : D.L), (y : F) = ((D.ratio s : Fˣ) : F) * x ∧
      D.inclusion (Multiplicative.ofAdd y) = s * D.inclusion (Multiplicative.ofAdd x) * s⁻¹ := by
  obtain ⟨τ, hτ1, hτmul, hτformula⟩ := KPCuspLogShape.upper_translation_cocycle F S D.upper D.E D.ratio D.ratioFormula
  have hτi (x : D.L) : τ (D.inclusion (Multiplicative.ofAdd x)) = x := by
    obtain ⟨A, hA⟩ := Matrix.ProjGenLinGroup.mk_surjective (D.inclusion (Multiplicative.ofAdd x) : KPCuspArithmetic.PGL2 F)
    obtain ⟨hzero, hdiag, ht⟩ := D.unipotentFormula x A hA
    have hd : A 1 1 ≠ 0 := by
      intro hz
      exact A.det_ne_zero (by simp [Matrix.det_fin_two, hzero, hz])
    rw [hτformula _ _ hA, ht, hdiag, mul_div_cancel_right₀ _ hd]
  have hri : D.ratio (D.inclusion (Multiplicative.ofAdd x)) = 1 := by
    apply MonoidHom.mem_ker.mp
    rw [← D.exact]
    exact ⟨_, rfl⟩
  have hk : s * D.inclusion (Multiplicative.ofAdd x) * s⁻¹ ∈ D.ratio.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_mul, hri, mul_one, map_inv, mul_inv_cancel]
  rw [← D.exact] at hk
  obtain ⟨y, hy⟩ := hk
  refine ⟨y.toAdd, ?_, hy⟩
  have hτinv : ((D.ratio s : Fˣ) : F) * τ s⁻¹ + τ s = 0 := by
    rw [← hτmul, mul_inv_cancel, hτ1]
  rw [← hτi y.toAdd]
  change τ (D.inclusion y) = _
  rw [hy, hτmul, map_mul, hri, mul_one, hτmul, hτi]
  change ((D.ratio s : Fˣ) : F) * τ s⁻¹ +
    (((D.ratio s : Fˣ) : F) * (x : F) + τ s) = ((D.ratio s : Fˣ) : F) * (x : F)
  linear_combination hτinv
private theorem kernel_stable (s : S) (x : kernelLattice S D ρ) :
    ((D.ratio s : Fˣ) : F) * x ∈ kernelLattice S D ρ := by
  obtain ⟨y, hy, hc⟩ := conjugate_translation S D s ⟨x, x.property.1⟩
  refine ⟨hy ▸ y.property, ?_⟩
  intro hx
  have he : (⟨((D.ratio s : Fˣ) : F) * x, hx⟩ : D.L) = y := Subtype.ext hy.symm
  rw [he, hc, map_mul, map_mul, x.property.2 x.property.1, mul_one, map_inv, mul_inv_cancel]
private def placeRing : F →+* KPCuspCharts.Horizontal F where
  toFun := KPCuspCharts.embedding F
  map_zero' := (KPCuspCharts.embedding F).map_zero
  map_add' := (KPCuspCharts.embedding F).map_add
  map_one' := by ext i; simp [KPCuspCharts.embedding]
  map_mul' := by intro x y; ext i; simp [KPCuspCharts.embedding]
private def scalarMap (s : S) : KernelTorus S D ρ →+ KernelTorus S D ρ :=
  QuotientAddGroup.map _ _ (AddMonoidHom.mulLeft (placeRing ((D.ratio s : Fˣ) : F))) (by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := hx
    exact ⟨((D.ratio s : Fˣ) : F) * a, kernel_stable S D ρ s ⟨a, ha⟩, (placeRing).map_mul _ _⟩)
private theorem scalarMap_mk (s : S) (x : KPCuspCharts.Horizontal F) :
    scalarMap S D ρ s (QuotientAddGroup.mk x) =
      QuotientAddGroup.mk (placeRing ((D.ratio s : Fˣ) : F) * x) := rfl
private theorem scalarMap_one : scalarMap S D ρ 1 = AddMonoidHom.id _ := by
  ext x
  simp [scalarMap_mk]
private theorem scalarMap_mul (s t : S) : scalarMap S D ρ (s * t) =
    (scalarMap S D ρ s).comp (scalarMap S D ρ t) := by
  ext x
  simp [scalarMap_mk, mul_assoc]
private theorem scalarMap_continuous (s : S) : Continuous (scalarMap S D ρ s) := by
  rw [← QuotientAddGroup.isOpenQuotientMap_mk.continuous_comp_iff]
  exact QuotientAddGroup.continuous_mk.comp (continuous_const.mul continuous_id)
private theorem kernel_monodromy :
    ∃ α : S →* (KernelTorus S D ρ ≃ₜ KernelTorus S D ρ),
      ∀ (s : S) (A : Matrix.GeneralLinearGroup (Fin 2) F) (x : KPCuspCharts.Horizontal F),
        Matrix.ProjGenLinGroup.mk A = (s : KPCuspArithmetic.PGL2 F) → A 1 0 = 0 →
        α s (QuotientAddGroup.mk x) = QuotientAddGroup.mk
          (fun i => KPCuspCharts.embedding F ((D.ratio s : Fˣ) : F) i * x i +
            KPCuspCharts.embedding F (A 0 1 / A 1 1) i) := by
  obtain ⟨τ, hτ1, hτmul, hτformula⟩ :=
    KPCuspLogShape.upper_translation_cocycle F S D.upper D.E D.ratio D.ratioFormula
  let b : S → KernelTorus S D ρ → KernelTorus S D ρ := fun s x =>
    scalarMap S D ρ s x + QuotientAddGroup.mk (placeRing (τ s))
  have hb1 (x : KernelTorus S D ρ) : b 1 x = x := by
    simp only [b, hτ1, map_zero, QuotientAddGroup.mk_zero, add_zero]
    exact DFunLike.congr_fun (scalarMap_one S D ρ) x
  have hbmul (s t : S) (x : KernelTorus S D ρ) : b (s * t) x = b s (b t x) := by
    simp only [b, hτmul, map_add, QuotientAddGroup.mk_add, map_mul]
    rw [scalarMap_mul]
    change scalarMap S D ρ s (scalarMap S D ρ t x) +
      (QuotientAddGroup.mk (placeRing ((D.ratio s : Fˣ) : F) * placeRing (τ t)) +
        QuotientAddGroup.mk (placeRing (τ s))) = _
    rw [scalarMap_mk]
    abel
  have hbcont (s : S) : Continuous (b s) := (scalarMap_continuous S D ρ s).add continuous_const
  let e : S → (KernelTorus S D ρ ≃ₜ KernelTorus S D ρ) := fun s => {
    toFun := b s
    invFun := b s⁻¹
    left_inv := fun x => by rw [← hbmul, inv_mul_cancel, hb1]
    right_inv := fun x => by rw [← hbmul, mul_inv_cancel, hb1]
    continuous_toFun := hbcont s
    continuous_invFun := hbcont s⁻¹ }
  let α : S →* (KernelTorus S D ρ ≃ₜ KernelTorus S D ρ) := {
    toFun := e
    map_one' := by apply Homeomorph.ext; exact hb1
    map_mul' := fun s t => by apply Homeomorph.ext; exact hbmul s t }
  refine ⟨α, ?_⟩
  intro s A x hA hc
  change b s (QuotientAddGroup.mk x) = _
  simp only [b, scalarMap_mk, ← QuotientAddGroup.mk_add, hτformula s A hA]
  rfl
private def pullback (V : Submodule ℂ ℂ) : torusSections (ζ := ζ) (hζ := hζ) S D ρ V →ₗ[ℂ] horizontalSections (ζ := ζ) (hζ := hζ) S D ρ V where
  toFun f := ⟨fun y => f.val (QuotientAddGroup.mk y),
    ⟨fun y => f.property.1 _, fun x y => f.property.2 x y⟩⟩
  map_add' f g := rfl
  map_smul' c f := rfl
private theorem pullback_injective (V : Submodule ℂ ℂ) : Function.Injective (pullback (ζ := ζ) (hζ := hζ) S D ρ V) := by
  intro f g h
  apply Subtype.ext
  funext z
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective z
  exact congrFun (congrArg Subtype.val h) y
private theorem horizontal_invariant (V : Submodule ℂ ℂ)
    (f : horizontalSections (ζ := ζ) (hζ := hζ) S D ρ V)
    (a b : KPCuspCharts.Horizontal F) (hab : (QuotientAddGroup.mk a : KernelTorus S D ρ) = QuotientAddGroup.mk b) : f.val a = f.val b := by
  have hx : -a + b ∈ KPCuspCharts.translationLattice F (kernelLattice S D ρ) := by
    simpa [sub_eq_add_neg, add_comm] using (QuotientAddGroup.eq_iff_sub_mem).mp hab.symm
  obtain ⟨x, hx, he⟩ := hx
  have hb : b = a + KPCuspCharts.embedding F x := by rw [he]; abel
  rw [hb, f.property.2 ⟨x, hx.1⟩ a, hx.2 hx.1, map_one, Units.val_one, one_mul]
private theorem pullback_surjective (V : Submodule ℂ ℂ) : Function.Surjective (pullback (ζ := ζ) (hζ := hζ) S D ρ V) := by
  intro f
  let H : KernelTorus S D ρ → ℂ := Quotient.lift f.val (fun a b h =>
    horizontal_invariant (ζ := ζ) (hζ := hζ) S D ρ V f a b (Quotient.sound h))
  have hH : H ∈ torusSections (ζ := ζ) (hζ := hζ) S D ρ V := by
    refine ⟨?_, ?_⟩
    · intro z
      obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective z
      exact f.property.1 y
    · intro x y
      exact f.property.2 x y
  exact ⟨⟨H, hH⟩, rfl⟩
private theorem monodromy_preserves (V : Submodule ℂ ℂ)
    (α : S →* (KernelTorus S D ρ ≃ₜ KernelTorus S D ρ))
    (hα : ∀ (s : S) (A : Matrix.GeneralLinearGroup (Fin 2) F) (y : KPCuspCharts.Horizontal F),
      Matrix.ProjGenLinGroup.mk A = (s : KPCuspArithmetic.PGL2 F) → A 1 0 = 0 →
      α s (QuotientAddGroup.mk y) = QuotientAddGroup.mk (fun i =>
        KPCuspCharts.embedding F ((D.ratio s : Fˣ) : F) i * y i + KPCuspCharts.embedding F (A 0 1 / A 1 1) i))
    (s : S) (f : torusSections (ζ := ζ) (hζ := hζ) S D ρ V) :
    (fun z => f.val (α s z)) ∈ torusSections (ζ := ζ) (hζ := hζ) S D ρ V := by
  refine ⟨fun z => f.property.1 _, ?_⟩
  intro x y
  obtain ⟨A, hA, hzero⟩ := D.upper s s.property
  dsimp only
  rw [hα s A _ hA hzero, hα s A _ hA hzero]
  obtain ⟨v, hv, hc⟩ := conjugate_translation S D s x
  have ht : (fun i => KPCuspCharts.embedding F ((D.ratio s : Fˣ) : F) i *
      (y + KPCuspCharts.embedding F x) i + KPCuspCharts.embedding F (A 0 1 / A 1 1) i) =
      (fun i => KPCuspCharts.embedding F ((D.ratio s : Fˣ) : F) i * y i +
        KPCuspCharts.embedding F (A 0 1 / A 1 1) i) + KPCuspCharts.embedding F v := by
    funext i
    change KPCuspCharts.embedding F ((D.ratio s : Fˣ) : F) i * (y i + KPCuspCharts.embedding F x i) +
      KPCuspCharts.embedding F (A 0 1 / A 1 1) i =
      KPCuspCharts.embedding F ((D.ratio s : Fˣ) : F) i * y i +
      KPCuspCharts.embedding F (A 0 1 / A 1 1) i + KPCuspCharts.embedding F v i
    rw [hv]
    have hm (a b : F) : KPCuspCharts.embedding F (a * b) i = KPCuspCharts.embedding F a i * KPCuspCharts.embedding F b i := map_mul (KPCusp.complexPlace F i).embedding a b
    rw [hm]
    ring
  rw [ht, f.property.2 v]
  have hr : ρ (D.inclusion (Multiplicative.ofAdd v)) = ρ (D.inclusion (Multiplicative.ofAdd x)) := by
    rw [hc, map_mul, map_mul, map_inv, mul_comm (ρ s), mul_assoc, mul_inv_cancel, mul_one]
  rw [hr]
theorem cuspOutput_exists (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (G : KPCuspCharts.ChartOutput F hF S D) (V : Submodule ℂ ℂ) :
    Nonempty (CuspOutput (ζ := ζ) (hζ := hζ) S D ρ V) := by
  obtain ⟨α, hα⟩ := kernel_monodromy S D ρ
  obtain ⟨hd, hl⟩ := kernel_horiz_full S D ρ hF G
  let e := LinearEquiv.ofBijective (pullback (ζ := ζ) (hζ := hζ) S D ρ V)
    ⟨pullback_injective S D ρ V, pullback_surjective S D ρ V⟩
  have hi : ((kernelLattice S D ρ).addSubgroupOf D.L).index ≤ 3 := kernelLattice_index S D ρ
  refine ⟨{
    kernel_le := fun x hx => hx.1
    index := hi
    finite_deck := kernelLattice_finite_deck S D ρ
    deck_card := hi
    compact := KPCuspChart.compact_torus_of_lattice F _ hd hl
    stable := kernel_stable S D ρ
    monodromy := α
    monodromy_formula := hα
    preserves_sections := monodromy_preserves S D ρ V α hα
    realization := e
    realization_formula := fun f y => rfl }⟩

end Cusp
end KPCuspGenuineMonodromy

theorem kp_cusp_genuine_hermitian_monodromy
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (U : CompactOpenLevel (KPCuspGenuineMonodromy.FiniteCover F ζ hζ))
    (g : KPCuspGenuineMonodromy.FiniteCover F ζ hζ) :
    ∃ O : KPCuspGenuineMonodromy.LineOutput F ζ hζ U g,
      ∀ (q : KPCuspArithmetic.Cusp F) (σ : KPCuspArithmetic.PGL2 F)
        (hσ : σ • KPCuspArithmetic.infinity F = q),
      let S := KPCuspArithmetic.conjugatedStabilizer F
        (KPCuspGenuineMonodromy.Component F ζ hζ U g) q σ
      let ρ := O.rho.comp (KPCuspGenuineMonodromy.cuspInclusion F
        (KPCuspGenuineMonodromy.Component F ζ hζ U g) q σ)
      ∃ (D : KPCuspCharts.ParabolicData F S)
        (_G : KPCuspCharts.ChartOutput F hF S D),
        Nonempty (KPCuspGenuineMonodromy.CuspOutput (ζ := ζ) (hζ := hζ) S D ρ
          (KPCuspGenuineMonodromy.scalarFiber F ζ hζ U)) := by
  obtain ⟨O⟩ := KPCuspGenuineMonodromy.lineOutput_exists F ζ hζ U g
  refine ⟨O, ?_⟩
  intro q σ hσ
  obtain ⟨hc, ho⟩ := KPCuspMonodromy.projected_finite_level_compact_open F ζ hζ U
  obtain ⟨D, ⟨G⟩⟩ := KPCuspMonodromy.finite_adelic_cusp_charts F hF
    (U.toOpenSubgroup.toSubgroup.map (KPCuspGenuineMonodromy.finiteBase F ζ hζ)) hc ho
    (KPCuspGenuineMonodromy.finiteBase F ζ hζ g) q σ hσ
  refine ⟨D, G, ?_⟩
  exact KPCuspGenuineMonodromy.cuspOutput_exists _ D _ hF G
    (KPCuspGenuineMonodromy.scalarFiber F ζ hζ U)

end DedekindZetaZeroFree

end
end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.ExponentialChartsAndRightLieFields
section








noncomputable section
namespace DedekindZetaZeroFree.LocalQuotientCharts.Raw

open MeasureTheory Topology
open scoped NumberField Classical Topology ENNReal Matrix.Norms.Operator

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

abbrev ActualCover := KPCubicCoverConstruction.AdelicPGL2Cover F ζ hζ

abbrev rationalSplit := KPRationalAdelicSplitting.rationalPGLHom F ζ hζ

abbrev rationalSubgroup : Subgroup (ActualCover F ζ hζ) :=
  (rationalSplit F ζ hζ).range

abbrev X := _root_.Quotient (QuotientGroup.rightRel (rationalSubgroup F ζ hζ))

instance : MeasurableSpace (ActualCover F ζ hζ) := borel _

instance : MeasurableSpace (X F ζ hζ) := borel _

def finiteTuples : Subgroup (KPAdelicCoverRestrictedProduct.RestrictedCover F ζ hζ) where
  carrier := {g | ∀ w : NumberField.InfinitePlace F, g (Sum.inl w) = 1}
  one_mem' := by simp
  mul_mem' := by intro g h hg hh w; simp [hg w, hh w]
  inv_mem' := by intro g hg w; simp [hg w]

def finiteSubgroup : Subgroup (ActualCover F ζ hζ) :=
  (finiteTuples F ζ hζ).map
    ((KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ).comp
      (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ))

abbrev FiniteLevel := CompactOpenLevel (finiteSubgroup F ζ hζ)

def levelSubgroup (U : FiniteLevel F ζ hζ) : Subgroup (ActualCover F ζ hζ) :=
  U.toOpenSubgroup.toSubgroup.map (finiteSubgroup F ζ hζ).subtype

abbrev centreMap := KPAdelicCoverRestrictedProduct.pglCentralInjection F ζ hζ

def rightSubgroup (U : FiniteLevel F ζ hζ) (geometric : Bool) :
    Subgroup (ActualCover F ζ hζ) :=
  if geometric then levelSubgroup F ζ hζ U ⊔ (centreMap F ζ hζ).range
  else levelSubgroup F ζ hζ U

abbrev LevelSpace (U : FiniteLevel F ζ hζ) (geometric : Bool) :=
  DoubleCoset.Quotient (rationalSubgroup F ζ hζ : Set (ActualCover F ζ hζ))
    (rightSubgroup F ζ hζ U geometric : Set (ActualCover F ζ hζ))

instance (U : FiniteLevel F ζ hζ) (geometric : Bool) :
    TopologicalSpace (LevelSpace F ζ hζ U geometric) :=
  inferInstanceAs (TopologicalSpace (_root_.Quotient _))

instance (U : FiniteLevel F ζ hζ) (geometric : Bool) :
    MeasurableSpace (LevelSpace F ζ hζ U geometric) := borel _

abbrev ArchGroup := NumberField.InfinitePlace F → Matrix.ProjGenLinGroup (Fin 2) ℂ

instance : TopologicalSpace (ArchGroup F) := Pi.topologicalSpace

instance : MeasurableSpace (ArchGroup F) := borel _

abbrev Coordinates := (NumberField.InfinitePlace F × Fin 3 × Fin 2) → ℝ

end DedekindZetaZeroFree.LocalQuotientCharts.Raw

end

section

noncomputable section
namespace DedekindZetaZeroFree.LocalQuotientCharts.Raw

open MeasureTheory Topology
open scoped NumberField Classical Topology ENNReal Matrix.Norms.Operator

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

def quotientMap : ActualCover F ζ hζ → X F ζ hζ :=
  _root_.Quotient.mk _

def levelMap (U : FiniteLevel F ζ hζ) (geometric : Bool) :
    ActualCover F ζ hζ → LevelSpace F ζ hζ U geometric :=
  DoubleCoset.mk (rationalSubgroup F ζ hζ) (rightSubgroup F ζ hζ U geometric)

def lieMatrix (x : Coordinates F) (w : NumberField.InfinitePlace F) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  let z : Fin 3 → ℂ := fun i => ⟨x (w, i, 0), x (w, i, 1)⟩
  !![z 0, z 1; z 2, -z 0]

def matrixExp (x : Coordinates F) : ArchGroup F := fun w =>
  Matrix.ProjGenLinGroup.mk
    ((NormedSpace.isUnit_exp (lieMatrix F x w)).unit)

def glArchProjection : KPAdelicCoverRestrictedProduct.AdelicGL2 F →* ArchGroup F where
  toFun g w := Matrix.ProjGenLinGroup.mk
    (Matrix.GeneralLinearGroup.map
      ((NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex
        (KPHilbert.infinite_isComplex F ζ hζ w)).toRingHom.comp
        (KPAdelicCoverRestrictedProduct.adeleEval F (Sum.inl w))) g)
  map_one' := by ext w; simp
  map_mul' := by intro g h; ext w; simp

theorem scalars_le_arch_kernel : KPAdelicCoverRestrictedProduct.scalarSubgroup F ≤
    (glArchProjection F ζ hζ).ker := by
  rintro g ⟨u, rfl⟩
  change glArchProjection F ζ hζ (Matrix.GeneralLinearGroup.scalar (Fin 2) u) = 1
  ext w
  change Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map _
    (Matrix.GeneralLinearGroup.scalar (Fin 2) u)) = 1
  rw [Matrix.GeneralLinearGroup.map_scalar, Matrix.ProjGenLinGroup.mk_scalar]

def archProjection : ActualCover F ζ hζ →* ArchGroup F :=
  (QuotientGroup.lift (KPAdelicCoverRestrictedProduct.scalarSubgroup F)
    (glArchProjection F ζ hζ) (scalars_le_arch_kernel F ζ hζ)).comp
      (KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ)

def ArchSupported (g : ActualCover F ζ hζ) : Prop :=
  ∀ q : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F),
    ∃ r : KPAdelicCoverRestrictedProduct.AdelicGL2 F,
      QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F) r =
        KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ g ∧
      Matrix.ProjGenLinGroup.mk
        (Matrix.GeneralLinearGroup.map
          (KPAdelicCoverRestrictedProduct.adeleEval F (Sum.inr q)) r) = 1

structure HaarRecipe where
  adelicHaar : Measure (ActualCover F ζ hζ)
  adelic_isHaar : adelicHaar.IsHaarMeasure
  archHaar : Measure (ArchGroup F)
  arch_isHaar : archHaar.IsHaarMeasure
  quotientHaar : Measure (X F ζ hζ)
  domain : Set (ActualCover F ζ hζ)
  domain_measurable : MeasurableSet domain
  domain_fundamental : IsFundamentalDomain (rationalSubgroup F ζ hζ) domain adelicHaar
  quotient_normalization :
    Measure.map (quotientMap F ζ hζ) (adelicHaar.restrict domain) = quotientHaar

def UFixedScalar (U : FiniteLevel F ζ hζ) (f : ActualCover F ζ hζ → ℂ) : Prop :=
  (∀ γ : rationalSubgroup F ζ hζ, ∀ g, f (γ * g) = f g) ∧
  (∀ u : levelSubgroup F ζ hζ U, ∀ g, f (g * u) = f g)

def ScalarAtLevel (U : FiniteLevel F ζ hζ) (χ : rootsOfUnity 3 F →* Circle)
    (f : ActualCover F ζ hζ → ℂ) : Prop :=
  (∀ γ : rationalSubgroup F ζ hζ, ∀ g, f (γ * g) = f g) ∧
  (∀ u : levelSubgroup F ζ hζ U, ∀ g, f (g * u) = f g) ∧
  (∀ ε : rootsOfUnity 3 F, ∀ g,
    f (g * centreMap F ζ hζ ε) = (χ ε : ℂ) * f g)

def ChartScalar (U : FiniteLevel F ζ hζ) (geometric : Bool)
    (χ : rootsOfUnity 3 F →* Circle) (f : ActualCover F ζ hζ → ℂ) : Prop :=
  if geometric then ScalarAtLevel F ζ hζ U χ f else UFixedScalar F ζ hζ U f

structure LiftedChart (U : FiniteLevel F ζ hζ) (geometric : Bool)
    (χ : rootsOfUnity 3 F →* Circle) where
  openSet : Set (ArchGroup F)
  openSet_open : IsOpen openSet
  stabilizer : Type
  stabilizer_group : Group stabilizer
  stabilizer_finite : Fintype stabilizer
  action : stabilizer →* (openSet ≃ₜ openSet)
  centralLabel : stabilizer →* rootsOfUnity 3 F
  lift : openSet → ActualCover F ζ hζ
  lift_continuous : Continuous lift

  finiteRepresentative : ActualCover F ζ hζ
  lift_arch_projection : ∀ x : openSet,
    archProjection F ζ hζ (lift x * finiteRepresentative⁻¹) = x.val
  lift_finite_support : ∀ x : openSet,
    ArchSupported F ζ hζ (lift x * finiteRepresentative⁻¹)
  chartMap : openSet → LevelSpace F ζ hζ U geometric
  chartMap_lift : ∀ x, chartMap x = levelMap F ζ hζ U geometric (lift x)
  neighborhood : Set (LevelSpace F ζ hζ U geometric)
  neighborhood_open : IsOpen neighborhood
  chartMap_range : Set.range chartMap = neighborhood
  chartMap_quotient : IsQuotientMap (fun x : openSet =>
    (⟨chartMap x, by rw [← chartMap_range]; exact Set.mem_range_self x⟩ : neighborhood))
  orbit_fibers : ∀ x y, chartMap x = chartMap y ↔
    ∃ s : stabilizer, action s x = y
  section_equivariance : ∀ f, ChartScalar F ζ hζ U geometric χ f →
    ∀ s : stabilizer, ∀ x, f (lift (action s x)) =
      (if geometric then (χ (centralLabel s) : ℂ) else 1) * f (lift x)

attribute [instance] LiftedChart.stabilizer_group LiftedChart.stabilizer_finite

structure SmallerChart {U : FiniteLevel F ζ hζ} {geometric : Bool}
    {χ : rootsOfUnity 3 F →* Circle} (C : LiftedChart F ζ hζ U geometric χ) where
  carrier : Set (ArchGroup F)
  isOpen : IsOpen carrier
  closure_compact : IsCompact (closure carrier)
  closure_subset : closure carrier ⊆ C.openSet

structure ExponentialChart (g : ArchGroup F) where
  chart : PartialHomeomorph (Coordinates F) (ArchGroup F)
  zero_mem : (0 : Coordinates F) ∈ chart.source
  exponential_formula : ∀ x ∈ chart.source, chart x = g * matrixExp F x

end DedekindZetaZeroFree.LocalQuotientCharts.Raw

end
end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.ExceptionalParameterExponents
section






noncomputable section

namespace DedekindZetaZeroFree.KPGlobalExceptionalParameter

open KPGlobalEisensteinData
open scoped NNReal

def realLogPower (r : ℝ) (u : ℂ) : ℂ :=
  Complex.exp (u * (Real.log r : ℂ))

end DedekindZetaZeroFree.KPGlobalExceptionalParameter

end

section

noncomputable section

namespace DedekindZetaZeroFree.KPGlobalExceptionalParameter

open KPGlobalEisensteinData
open scoped NNReal

def sourceExponent (s : ℂ) : ℂ := 2 / 3 + s

def weylExponent (s : ℂ) : ℂ := 1 / 3 - s

theorem source_multiplier (r : ℝ) (hr : 0 < r) (s : ℂ) :
    realLogPower r (1 / 2) * realLogPower r (1 / 6) * realLogPower r s =
      realLogPower r (sourceExponent s) := by
  unfold realLogPower sourceExponent
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  ring

end DedekindZetaZeroFree.KPGlobalExceptionalParameter

end
end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.ConvergenceChamberAndConstantTerms
section






noncomputable section
namespace DedekindZetaZeroFree.KPEisensteinChamber

open MeasureTheory KPGlobalEisensteinData

def chamber : Set ℂ := {s | (1 / 3 : ℝ) < s.re}

section AlgebraicHelpers

variable {G Q A Y : Type*} [Group G] [MeasurableSpace A] [MeasurableSpace Y]

end AlgebraicHelpers
end DedekindZetaZeroFree.KPEisensteinChamber

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.HarishChandraHeckeCore.DirectedFiniteTypeStages
section






noncomputable section
open scoped Classical NumberField
namespace DedekindZetaZeroFree.KPGlobalResidualKernel.CommonSourceStage

 def typeSum {K V : Type*} [Group K] [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ K V} (J J' : KPGlobalEisensteinData.CompactTypeStage ρ) :
    KPGlobalEisensteinData.CompactTypeStage ρ where
  space := J.space ⊔ J'.space
  finiteDimensional := by
    letI := J.finiteDimensional
    letI := J'.finiteDimensional
    infer_instance
  invariant := by
    intro k x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add]
    exact Submodule.add_mem_sup (J.invariant k a ha) (J'.invariant k b hb)

theorem finiteLevelTypeStage_common
    {K G V : Type*} [Group K] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ K V) (σ : Representation ℂ G V) (smooth : Submodule ℂ V)
    (U U' : CompactOpenLevel G) (J J' : KPGlobalEisensteinData.CompactTypeStage ρ) :
    ∃ W : CompactOpenLevel G, ∃ I : KPGlobalEisensteinData.CompactTypeStage ρ,
      KPGlobalEisensteinData.finiteLevelTypeStage ρ σ smooth U J ≤
        KPGlobalEisensteinData.finiteLevelTypeStage ρ σ smooth W I ∧
      KPGlobalEisensteinData.finiteLevelTypeStage ρ σ smooth U' J' ≤
        KPGlobalEisensteinData.finiteLevelTypeStage ρ σ smooth W I := by
  let W : CompactOpenLevel G :=
    ⟨U.toOpenSubgroup ⊓ U'.toOpenSubgroup,
      U.isCompact.inter_right U'.toOpenSubgroup.isClosed⟩
  refine ⟨W, typeSum J J', ?_, ?_⟩
  · intro x hx
    exact ⟨⟨hx.1.1, fun w => hx.1.2 ⟨w.val, w.property.1⟩⟩, (show J.space ≤ J.space ⊔ J'.space from le_sup_left) hx.2⟩
  · intro x hx
    exact ⟨⟨hx.1.1, fun w => hx.1.2 ⟨w.val, w.property.2⟩⟩, (show J'.space ≤ J.space ⊔ J'.space from le_sup_right) hx.2⟩

theorem hcHeckeCore_mem_stage
    {K G V : Type*} [Group K] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [AddCommGroup V] [Module ℂ V]
    [Nonempty (CompactOpenLevel G)]
    (ρ : Representation ℂ K V) (σ : Representation ℂ G V) (smooth : Submodule ℂ V)
    {x : V} (hx : x ∈ KPGlobalEisensteinData.hcHeckeCore ρ σ smooth) :
    ∃ U J, x ∈ KPGlobalEisensteinData.finiteLevelTypeStage ρ σ smooth U J := by
  letI : Nonempty (KPGlobalEisensteinData.CompactTypeStage ρ) :=
    ⟨⟨⊥, inferInstance, fun k x hx => by have h : x = 0 := hx; subst x; simp⟩⟩
  let stages := fun p : CompactOpenLevel G × KPGlobalEisensteinData.CompactTypeStage ρ =>
    KPGlobalEisensteinData.finiteLevelTypeStage ρ σ smooth p.1 p.2
  have hd : Directed (· ≤ ·) stages := by
    intro p q
    obtain ⟨W, I, hp, hq⟩ := finiteLevelTypeStage_common ρ σ smooth p.1 q.1 p.2 q.2
    exact ⟨(W, I), hp, hq⟩
  have hx' : x ∈ iSup stages := by
    simpa only [stages, iSup_prod, KPGlobalEisensteinData.hcHeckeCore] using hx
  obtain ⟨⟨U, J⟩, h⟩ := (Submodule.mem_iSup_of_directed stages hd).mp hx'
  exact ⟨U, J, h⟩

end DedekindZetaZeroFree.KPGlobalResidualKernel.CommonSourceStage

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.ConstantTerms.CompactUnipotentPeriods
section






noncomputable section
namespace DedekindZetaZeroFree.KPCompactPeriod

open MeasureTheory
open KPGlobalEisensteinData
open scoped Topology ContDiff

section CompactOrbit

variable {Q G X H J : Type*}
  [TopologicalSpace Q] [CompactSpace Q] [MeasurableSpace Q] [BorelSpace Q]
  [TopologicalSpace G] [TopologicalSpace X]
  [AddCommGroup H] [Module ℂ H]

theorem orbit_integrable (μ : Measure Q) [IsProbabilityMeasure μ]
    (orbit : Q × G → X) (ho : Continuous orbit) (h : C(X, ℂ)) (g : G) :
    Integrable (fun x => h (orbit (x, g))) μ := by
  have hc : Continuous (fun x => h (orbit (x, g))) :=
    h.continuous.comp (ho.comp (continuous_id.prodMk continuous_const))
  simpa using hc.continuousOn.integrableOn_compact' isCompact_univ MeasurableSet.univ

def period (μ : Measure Q) [IsProbabilityMeasure μ]
    (orbit : Q × G → X) (ho : Continuous orbit) : C(X, ℂ) →ₗ[ℂ] (G → ℂ) where
  toFun h g := ∫ x, h (orbit (x, g)) ∂μ
  map_add' := by
    intro h k
    ext g
    exact integral_add (orbit_integrable μ orbit ho h g) (orbit_integrable μ orbit ho k g)
  map_smul' := by
    intro c h
    ext g
    exact integral_smul c _

theorem period_continuous (μ : Measure Q) [IsProbabilityMeasure μ]
    (orbit : Q × G → X) (ho : Continuous orbit) (h : C(X, ℂ)) :
    Continuous (period μ orbit ho h) := by
  apply continuousOn_univ.mp
  exact continuousOn_integral_of_compact_support isCompact_univ
    (h.continuous.comp (ho.comp continuous_swap)).continuousOn
    (by simp)

def continuousPeriod (μ : Measure Q) [IsProbabilityMeasure μ]
    (orbit : Q × G → X) (ho : Continuous orbit) : C(X, ℂ) →ₗ[ℂ] C(G, ℂ) where
  toFun h := ⟨period μ orbit ho h, period_continuous μ orbit ho h⟩
  map_add' := by intro h k; ext g; exact congrFun (map_add (period μ orbit ho) h k) g
  map_smul' := by intro c h; ext g; exact congrFun (map_smul (period μ orbit ho) c h) g

end CompactOrbit

section ChartSmoothness

variable {Q E : Type*} [TopologicalSpace Q] [CompactSpace Q]
  [MeasurableSpace Q] [BorelSpace Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem compact_hasFDerivAt_integral {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (μ : Measure Q) [IsProbabilityMeasure μ]
    (f : E → Q → V) (f' : E → Q → E →L[ℝ] V)
    (hf : Continuous (Function.uncurry f)) (hf' : Continuous (Function.uncurry f'))
    (hd : ∀ g x, HasFDerivAt (fun g => f g x) (f' g x) g) (g : E) :
    HasFDerivAt (fun g => ∫ x, f g x ∂μ) (∫ x, f' g x ∂μ) g := by
  haveI : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨B, hB⟩ := ((isCompact_closedBall g 1).prod (isCompact_univ : IsCompact (Set.univ : Set Q))).exists_bound_of_continuousOn hf'.continuousOn
  have hfm : ∀ a, AEStronglyMeasurable (f a) μ := by
    intro a
    exact (hf.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable_of_compactSpace
  have hf'm : AEStronglyMeasurable (f' g) μ :=
    (hf'.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable_of_compactSpace
  have hfi : Integrable (f g) μ := by
    simpa [Function.uncurry, Function.comp_def] using
      (hf.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact'
        isCompact_univ MeasurableSet.univ
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (s := Metric.ball g 1) (bound := fun _ => B) (Metric.ball_mem_nhds g zero_lt_one)
    (Filter.Eventually.of_forall hfm) hfi hf'm
  · exact Filter.Eventually.of_forall fun x a ha => hB (a, x)
      ⟨Metric.ball_subset_closedBall ha, Set.mem_univ x⟩
  · exact integrable_const B
  · exact Filter.Eventually.of_forall fun x a _ => hd a x

set_option backward.isDefEq.respectTransparency false in

theorem compact_integral_smooth (μ : Measure Q) [IsProbabilityMeasure μ]
    (f : E → Q → ℂ)
    (hsmooth : ∀ x, ContDiff ℝ (⊤ : ℕ∞) (fun g => f g x))
    (hjets : ∀ n : ℕ,
      Continuous (fun p : E × Q => iteratedFDeriv ℝ n (fun g => f g p.2) p.1)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun g => ∫ x, f g x ∂μ) ∧
      ∀ n : ℕ, ∀ g : E,
        iteratedFDeriv ℝ n (fun g => ∫ x, f g x ∂μ) g =
          ∫ x, iteratedFDeriv ℝ n (fun g => f g x) g ∂μ := by
  let A (n : ℕ) (g : E) := ∫ x, iteratedFDeriv ℝ n (fun g => f g x) g ∂μ
  have hd (n : ℕ) (g : E) : HasFDerivAt (A n)
      ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) ℂ) (A (n + 1) g)) g := by
    let L := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) ℂ
    have hc : Continuous (fun p : E × Q =>
        fderiv ℝ (iteratedFDeriv ℝ n (fun g => f g p.2)) p.1) := by
      rw [show (fun p : E × Q => fderiv ℝ (iteratedFDeriv ℝ n (fun g => f g p.2)) p.1) =
        (fun p : E × Q => L (iteratedFDeriv ℝ (n + 1) (fun g => f g p.2) p.1)) from rfl]
      convert L.continuous.comp (hjets (n + 1)) using 1
      rfl
    have H := compact_hasFDerivAt_integral μ
      (fun g x => iteratedFDeriv ℝ n (fun g => f g x) g)
      (fun g x => fderiv ℝ (iteratedFDeriv ℝ n (fun g => f g x)) g)
      (hjets n) hc
      (fun g x => ((hsmooth x).differentiable_iteratedFDeriv (m := n)
        (WithTop.coe_lt_coe.mpr (ENat.coe_lt_top n)) g).hasFDerivAt) g
    letI : TopologicalSpace (E [×(n + 1)]→L[ℝ] ℂ) :=
      (inferInstance : NormedAddCommGroup (E [×(n + 1)]→L[ℝ] ℂ)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    letI : TopologicalSpace (E →L[ℝ] E [×n]→L[ℝ] ℂ) :=
      (inferInstance : NormedAddCommGroup (E →L[ℝ] E [×n]→L[ℝ] ℂ)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    let Lc : (E [×(n + 1)]→L[ℝ] ℂ) →L[ℝ] (E →L[ℝ] E [×n]→L[ℝ] ℂ) :=
      { toLinearMap := L.toLinearEquiv.toLinearMap
        cont := by convert L.continuous using 1 }
    have hi : Integrable (fun x => iteratedFDeriv ℝ (n + 1) (fun g => f g x) g) μ := by
      have hc := (hjets (n + 1)).comp ((continuous_const (y := g)).prodMk (continuous_id (X := Q)))
      simpa [Function.comp_def] using hc.continuousOn.integrableOn_compact'
        isCompact_univ MeasurableSet.univ
    have Hcomm := @ContinuousLinearMap.integral_comp_comm Q (E [×(n + 1)]→L[ℝ] ℂ)
      (E →L[ℝ] E [×n]→L[ℝ] ℂ) _ μ ℝ _ _ _ _ _ _ _ _ _ Lc _ hi
    convert H using 1
    convert Hcomm.symm using 1
    rfl
  have heq : ∀ n : ℕ, iteratedFDeriv ℝ n (fun g => ∫ x, f g x ∂μ) = A n := by
    intro n
    induction n with
    | zero =>
      funext g
      simpa [A, iteratedFDeriv_zero_eq_comp, Function.comp_apply] using
        ((continuousMultilinearCurryFin0 ℝ E ℂ).symm.toContinuousLinearEquiv.integral_comp_comm (μ := μ) (f g)).symm
    | succ n ih =>
      funext g
      rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, ih, (hd n g).fderiv]
      exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) ℂ).symm_apply_apply _
  refine ⟨contDiff_of_differentiable_iteratedFDeriv (fun n _ => ?_), fun n g => congrFun (heq n) g⟩
  rw [heq n]
  exact fun g => (hd n g).differentiableAt

end ChartSmoothness

section Symmetries

variable {Q G X : Type*} [MeasurableSpace Q]

end Symmetries
end DedekindZetaZeroFree.KPCompactPeriod

end

end

-- Begin source: DedekindZetaZeroFree.Geometry.ArithmeticQuotients.Cusps.SiegelCoverAndTruncation
section






noncomputable section
open scoped Classical Matrix
namespace DedekindZetaZeroFree

theorem kp_cusp_siegel_cover_and_truncation
    (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (M : Submodule (KPCuspArithmetic.Order F) (KPCuspArithmetic.Vec F))
    (hM : KPCuspArithmetic.IsRankTwoLattice F M)
    (Γ : Subgroup (KPCuspArithmetic.PGL2 F))
    (hΓ : ∀ g ∈ Γ, KPCuspArithmetic.PreservesUpToHomothety F M g)
    (hcomm : Γ.Commensurable (KPCuspArithmetic.projectiveAutomorphisms F M)) :
    ∃ (n : ℕ) (q : Fin n → KPCuspArithmetic.Cusp F)
      (σ : Fin n → KPCuspArithmetic.PGL2 F) (t₀ : ℝ)
      (P : Fin n → Set (Fin (KPCuspLogShape.dimension F) → ℂ))
      (B : Fin n → Set (KPCuspLogShape.hyperplane (KPCuspLogShape.dimension F))),
      0 < n ∧
      (∀ a, σ a • KPCuspArithmetic.infinity F = q a) ∧
      (∀ r : KPCuspArithmetic.Cusp F, ∃ (a : Fin n) (γ : Γ), γ • q a = r) ∧
      (∀ (a b : Fin n), a ≠ b → ∀ γ : Γ, γ • q a ≠ q b) ∧
      (∀ a, IsCompact (P a) ∧ (P a).Nonempty ∧ IsCompact (B a) ∧ (B a).Nonempty) ∧
      (∀ z : KPArch.Space (KPCuspLogShape.dimension F),
        ∃ (γ : Γ) (a : Fin n) (w : KPArch.Space (KPCuspLogShape.dimension F)),
          w ∈ KPCuspSiegel.box F (P a) (B a) (Set.Ici t₀) ∧
          z = KPCuspSiegel.action F (γ : KPCuspArithmetic.PGL2 F)
            (KPCuspSiegel.action F (σ a) w)) ∧
      (∀ (a : Fin n) (T : ℝ),
        KPCuspSiegel.projection F Γ '' KPCuspSiegel.highCusp F (σ a) T =
          KPCuspSiegel.projection F Γ ''
            (KPCuspSiegel.action F (σ a) ''
              KPCuspSiegel.box F (P a) (B a) (Set.Ioi T))) ∧
      (∀ T : ℝ, t₀ < T →
        IsCompact (KPCuspSiegel.projection F Γ ''
          (⋃ a : Fin n, KPCuspSiegel.action F (σ a) ''
            KPCuspSiegel.box F (P a) (B a) (Set.Icc t₀ T))) ∧
        IsCompact ((Set.univ : Set (KPCuspSiegel.OrbitQuotient F Γ)) \
          (⋃ a : Fin n, KPCuspSiegel.projection F Γ ''
            KPCuspSiegel.highCusp F (σ a) T))) ∧
      ∃ T₁ : ℝ, t₀ < T₁ ∧ ∀ T : ℝ, T₁ ≤ T →
        (Pairwise fun a b : Fin n =>
          Disjoint (KPCuspSiegel.projection F Γ '' KPCuspSiegel.highCusp F (σ a) T)
            (KPCuspSiegel.projection F Γ '' KPCuspSiegel.highCusp F (σ b) T)) ∧
        (∀ (a b : Fin n) (γ : Γ)
          (z : KPArch.Space (KPCuspLogShape.dimension F)),
          z ∈ KPCuspSiegel.highCusp F (σ a) T →
          KPCuspSiegel.action F (γ : KPCuspArithmetic.PGL2 F) z ∈
            KPCuspSiegel.highCusp F (σ b) T →
          a = b ∧ (γ : KPCuspArithmetic.PGL2 F) ∈ KPCuspSiegel.parabolic F Γ (q a)) ∧
        (∀ (a : Fin n) (g : KPCuspSiegel.parabolic F Γ (q a)),
          Set.MapsTo (KPCuspSiegel.action F (g : KPCuspArithmetic.PGL2 F))
            (KPCuspSiegel.highCusp F (σ a) T) (KPCuspSiegel.highCusp F (σ a) T)) ∧
        (∀ a : Fin n,
          ∃ e : KPCuspSiegel.CuspQuotient F Γ (q a) (KPCuspSiegel.highCusp F (σ a) T) →
            KPCuspSiegel.OrbitQuotient F Γ,
            Topology.IsEmbedding e ∧
            (∀ z : KPCuspSiegel.highCusp F (σ a) T,
              e (Quotient.mk _ z) = KPCuspSiegel.projection F Γ z)) := by
  exact kp_cusp_siegel_cover_and_truncation_proved F hF M hM Γ hΓ hcomm

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Geometry.ArithmeticQuotients.Cusps.ArithmeticHoroballIntersections
section






noncomputable section
open scoped Classical NumberField

namespace DedekindZetaZeroFree.KPFiniteCuspAtlasReduction

private theorem intersection_meanHeight_upper_frame
    (F : Type) [Field F] [NumberField F]
    (A : Matrix.GeneralLinearGroup (Fin 2) F) (hA : A 1 0 = 0)
    (z : KPArch.Space (KPCuspLogShape.dimension F)) :
    KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F)
        (KPCuspSiegel.action F (Matrix.ProjGenLinGroup.mk A) z) =
      KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F) z +
        (∑ i : Fin (KPCuspLogShape.dimension F),
          Real.log ‖(KPCusp.complexPlace F i).embedding (A 0 0 / A 1 1)‖) /
          KPCuspLogShape.dimension F := by
  have h00 : A 0 0 ≠ 0 := by
    intro h
    apply A.det_ne_zero
    simp [Matrix.det_fin_two, hA, h]
  have h11 : A 1 1 ≠ 0 := by
    intro h
    apply A.det_ne_zero
    simp [Matrix.det_fin_two, hA, h]
  rw [KPCuspSiegel.action_mk]
  have hs : ∀ i : Fin (KPCuspLogShape.dimension F),
      (KPCuspSiegel.glAction F A z i).2 = (z i).2 +
        Real.log ‖(KPCusp.complexPlace F i).embedding (A 0 0 / A 1 1)‖ := by
    intro i
    let ρ := (KPCusp.complexPlace F i).embedding
    apply KPCuspLogShape.upper_action_snd
    · change ρ (A 1 0) = 0
      simp [hA]
    · exact (map_ne_zero ρ).mpr (div_ne_zero h00 h11)
    · change ρ (A 0 0) = ρ (A 0 0 / A 1 1) * ρ (A 1 1)
      rw [← map_mul, div_mul_cancel₀ _ h11]
  simp only [KPCuspLogShape.meanHeight, hs, Finset.sum_add_distrib, add_div]

private theorem intersection_highCusp_upper_frame
    (F : Type) [Field F] [NumberField F]
    (σ : KPCuspArithmetic.PGL2 F)
    (A : Matrix.GeneralLinearGroup (Fin 2) F) (hA : A 1 0 = 0) (T : ℝ) :
    KPCuspSiegel.highCusp F (σ * Matrix.ProjGenLinGroup.mk A) T =
      KPCuspSiegel.highCusp F σ
        (T + (∑ i : Fin (KPCuspLogShape.dimension F),
          Real.log ‖(KPCusp.complexPlace F i).embedding (A 0 0 / A 1 1)‖) /
          KPCuspLogShape.dimension F) := by
  let c : ℝ := (∑ i : Fin (KPCuspLogShape.dimension F),
    Real.log ‖(KPCusp.complexPlace F i).embedding (A 0 0 / A 1 1)‖) /
      KPCuspLogShape.dimension F
  let u := Matrix.ProjGenLinGroup.mk A
  have hh (z : KPArch.Space (KPCuspLogShape.dimension F)) :
      KPCuspLogShape.meanHeight _ (u • z) = KPCuspLogShape.meanHeight _ z + c :=
    intersection_meanHeight_upper_frame F A hA z
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨u • w, ?_, ?_⟩
    · change T + c < KPCuspLogShape.meanHeight _ (u • w)
      rw [hh]
      simpa only [add_comm] using add_lt_add_right hw c
    · exact (mul_smul σ u w).symm
  · rintro ⟨w, hw, rfl⟩
    refine ⟨u⁻¹ • w, ?_, ?_⟩
    · have he := hh (u⁻¹ • w)
      rw [smul_inv_smul] at he
      change T < KPCuspLogShape.meanHeight _ (u⁻¹ • w)
      change T + c < KPCuspLogShape.meanHeight _ w at hw
      linarith
    · change (σ * u) • (u⁻¹ • w) = σ • w
      rw [mul_smul, smul_inv_smul]

private theorem intersection_highCusp_same_cusp_shift
    (F : Type) [Field F] [NumberField F]
    (σ τ : KPCuspArithmetic.PGL2 F)
    (h : σ • KPCuspArithmetic.infinity F = τ • KPCuspArithmetic.infinity F) :
    ∃ c : ℝ, ∀ T : ℝ,
      KPCuspSiegel.highCusp F τ T = KPCuspSiegel.highCusp F σ (T + c) := by
  obtain ⟨A, hA⟩ := Matrix.ProjGenLinGroup.mk_surjective (σ⁻¹ * τ)
  have hf : Matrix.ProjGenLinGroup.mk A • KPCuspArithmetic.infinity F =
      KPCuspArithmetic.infinity F := by
    rw [hA, mul_smul, ← h, inv_smul_smul]
  have hc : A 1 0 = 0 := by
    unfold KPCuspArithmetic.infinity at hf
    rw [Projectivization.PGL.mk_smul_mk, Projectivization.mk_eq_mk_iff] at hf
    obtain ⟨a, ha⟩ := hf
    have hh := congrFun ha 1
    have he : (a • ![1, 0]) 1 = (0 : F) := by simp
    rw [he] at hh
    change 0 = (Matrix.mulVec (A : Matrix (Fin 2) (Fin 2) F) ![1, 0]) 1 at hh
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hh.symm
  refine ⟨(∑ i : Fin (KPCuspLogShape.dimension F),
    Real.log ‖(KPCusp.complexPlace F i).embedding (A 0 0 / A 1 1)‖) /
      KPCuspLogShape.dimension F, fun T => ?_⟩
  have he : τ = σ * Matrix.ProjGenLinGroup.mk A := by rw [hA, mul_inv_cancel_left]
  rw [he]
  exact intersection_highCusp_upper_frame F σ A hc T

theorem commensurable_uniform_high_cusp_intersection
    (F : Type) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (M : Submodule (KPCuspArithmetic.Order F) (KPCuspArithmetic.Vec F))
    (hM : KPCuspArithmetic.IsRankTwoLattice F M)
    (Γ : Subgroup (KPCuspArithmetic.PGL2 F))
    (hcomm : Γ.Commensurable (KPCuspArithmetic.projectiveAutomorphisms F M))
    {ι : Type*} [Finite ι]
    (q : ι → KPCuspArithmetic.Cusp F)
    (σ : ι → KPCuspArithmetic.PGL2 F)
    (hσ : ∀ a, σ a • KPCuspArithmetic.infinity F = q a)
    (hdistinct : ∀ (a b : ι), a ≠ b → ∀ γ : Γ, γ • q a ≠ q b) :
    ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      ∀ (a b : ι) (γ : Γ) (z : KPArch.Space (KPCuspLogShape.dimension F)),
        z ∈ KPCuspSiegel.highCusp F (σ a) T →
        KPCuspSiegel.action F (γ : KPCuspArithmetic.PGL2 F) z ∈
          KPCuspSiegel.highCusp F (σ b) T →
        a = b ∧ (γ : KPCuspArithmetic.PGL2 F) ∈ KPCuspSiegel.parabolic F Γ (q a) := by
  classical
  let Δ := Γ ⊓ KPCuspArithmetic.projectiveAutomorphisms F M
  have hΔ : ∀ g ∈ Δ, KPCuspArithmetic.PreservesUpToHomothety F M g := by
    intro g hg
    exact (KPCuspArithmetic.preservesUpToHomothety_iff_mem_projectiveAutomorphisms
      F M g).mpr hg.2
  have hΔcomm : Δ.Commensurable (KPCuspArithmetic.projectiveAutomorphisms F M) :=
    hcomm.inf_left (.refl _)
  obtain ⟨n, Q, frame, t₀, P, B, hn, hframe, hcover, hsep, hPB,
    hboxes, hhigh, hcompact, t₁, ht₁, hends⟩ :=
    kp_cusp_siegel_cover_and_truncation F hF M hM Δ hΔ hΔcomm
  let H := (KPCuspArithmetic.projectiveAutomorphisms F M).subgroupOf Γ
  letI : H.FiniteIndex := Subgroup.isFiniteRelIndex_iff_finiteIndex.mp hcomm.2
  letI : Fintype ι := Fintype.ofFinite ι
  letI : Fintype (Γ ⧸ H) := Fintype.ofFinite (Γ ⧸ H)
  let r (t : Γ ⧸ H) : KPCuspArithmetic.PGL2 F := (t.out : KPCuspArithmetic.PGL2 F)⁻¹
  let J := ι ⊕ ((Γ ⧸ H) × ι)
  let τ : J → KPCuspArithmetic.PGL2 F := Sum.elim σ (fun p => r p.1 * σ p.2)
  choose j d hd using fun s : J => hcover (τ s • KPCuspArithmetic.infinity F)
  have hframe (s : J) :
      ((d s : KPCuspArithmetic.PGL2 F) * frame (j s)) • KPCuspArithmetic.infinity F =
        τ s • KPCuspArithmetic.infinity F := by
    rw [mul_smul, hframe]
    exact hd s
  choose c hc using fun s : J => intersection_highCusp_same_cusp_shift F
    ((d s : KPCuspArithmetic.PGL2 F) * frame (j s)) (τ s) (hframe s)
  let C : ℝ := ∑ s : J, |c s|
  have hC (s : J) : |c s| ≤ C :=
    Finset.single_le_sum (fun s _ => abs_nonneg (c s)) (Finset.mem_univ s)
  have htransport (s : J) (T : ℝ) (hT : t₁ + C ≤ T)
      (z : KPArch.Space (KPCuspLogShape.dimension F))
      (hz : z ∈ KPCuspSiegel.highCusp F (τ s) T) :
      KPCuspSiegel.action F (d s : KPCuspArithmetic.PGL2 F)⁻¹ z ∈
        KPCuspSiegel.highCusp F (frame (j s)) t₁ := by
    rw [hc s T] at hz
    obtain ⟨w, hw, he⟩ := hz
    refine ⟨w, ?_, ?_⟩
    · change t₁ < KPCuspLogShape.meanHeight _ w
      have hlo := neg_abs_le (c s)
      have hcs := hC s
      change T + c s < KPCuspLogShape.meanHeight _ w at hw
      linarith
    · rw [← he]
      change frame (j s) • w = (d s : KPCuspArithmetic.PGL2 F)⁻¹ •
        (((d s : KPCuspArithmetic.PGL2 F) * frame (j s)) • w)
      rw [mul_smul, inv_smul_smul]
  refine ⟨t₁ + C, ?_⟩
  intro T hT a b γ z hz hγz
  let t : Γ ⧸ H := QuotientGroup.mk γ⁻¹
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H γ⁻¹
  let δ : Δ := ⟨(h : Γ), ⟨(h : Γ).property, h.property⟩⟩
  have hγ : (γ : KPCuspArithmetic.PGL2 F) = (δ : KPCuspArithmetic.PGL2 F) * r t := by
    have he : (t.out : KPCuspArithmetic.PGL2 F) =
        (γ : KPCuspArithmetic.PGL2 F)⁻¹ * (h : Γ) := congrArg Subtype.val hh
    dsimp [r]
    rw [he, mul_inv_rev]
    simp [δ]
  let s : J := Sum.inr (t, a)
  let v : J := Sum.inl b
  let x := KPCuspSiegel.action F (r t) z
  have hx : x ∈ KPCuspSiegel.highCusp F (τ s) T := by
    obtain ⟨w, hw, he⟩ := hz
    refine ⟨w, hw, ?_⟩
    change (r t * σ a) • w = r t • z
    change σ a • w = z at he
    rw [mul_smul, he]
  have hy : (δ : KPCuspArithmetic.PGL2 F) • x ∈
      KPCuspSiegel.highCusp F (τ v) T := by
    change (δ : KPCuspArithmetic.PGL2 F) • (r t • z) ∈
      KPCuspSiegel.highCusp F (σ b) T
    rw [← mul_smul, ← hγ]
    exact hγz
  let η : Δ := (d v)⁻¹ * δ * d s
  let w := KPCuspSiegel.action F (d s : KPCuspArithmetic.PGL2 F)⁻¹ x
  have hw : w ∈ KPCuspSiegel.highCusp F (frame (j s)) t₁ :=
    htransport s T hT x hx
  have hηw : KPCuspSiegel.action F (η : KPCuspArithmetic.PGL2 F) w ∈
      KPCuspSiegel.highCusp F (frame (j v)) t₁ := by
    have hh := htransport v T hT ((δ : KPCuspArithmetic.PGL2 F) • x) hy
    change (η : KPCuspArithmetic.PGL2 F) • w ∈ _
    change (d v : KPCuspArithmetic.PGL2 F)⁻¹ • ((δ : KPCuspArithmetic.PGL2 F) • x) ∈ _ at hh
    simpa [η, w, show KPCuspSiegel.action F = (fun g z => g • z) from rfl, mul_smul] using hh
  have hi := (hends t₁ le_rfl).2.1 (j s) (j v) η w hw hηw
  have hηQ : (η : KPCuspArithmetic.PGL2 F) • Q (j s) = Q (j v) := by
    have hf := (MulAction.mem_stabilizer_iff.mp hi.2.2)
    simpa [hi.1] using hf
  have hγq : (γ : KPCuspArithmetic.PGL2 F) • q a = q b := by
    have he := congrArg (fun u => (d v : KPCuspArithmetic.PGL2 F) • u) hηQ
    have hs := hd s
    have hv := hd v
    change (d s : KPCuspArithmetic.PGL2 F) • Q (j s) =
      (r t * σ a) • KPCuspArithmetic.infinity F at hs
    change (d v : KPCuspArithmetic.PGL2 F) • Q (j v) =
      σ b • KPCuspArithmetic.infinity F at hv
    simp only [η, Subgroup.coe_mul, Subgroup.coe_inv, mul_smul,
      smul_inv_smul] at he
    rw [hs, hv, mul_smul, hσ, hσ, ← mul_smul, ← hγ] at he
    exact he
  have hab : a = b := by
    by_contra hab
    exact hdistinct a b hab γ hγq
  refine ⟨hab, γ.property, ?_⟩
  apply MulAction.mem_stabilizer_iff.mpr
  simpa [hab] using hγq

end DedekindZetaZeroFree.KPFiniteCuspAtlasReduction

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.HyperbolicComponents.MeasurableFundamentalDomains
section







section

noncomputable section
open scoped Classical NumberField
open MeasureTheory

namespace DedekindZetaZeroFree.KPFiniteAdelicCuspEnds.FundamentalDomainGeometry

private lemma fixed_height_eq (g : GL (Fin 2) ℂ) (z : KPArch.H3)
    (h : KPArch.action g z = z) :
    KPArch.actionDenominator g z = ‖(g : Matrix (Fin 2) (Fin 2) ℂ).det‖ := by
  have h2 := KPArch.action_height g z
  rw [h] at h2
  have h2' : KPArch.height z =
      ‖(g : Matrix (Fin 2) (Fin 2) ℂ).det‖ * KPArch.height z / KPArch.actionDenominator g z := by
    simpa [KPArch.actionDenominator] using h2
  have hy : KPArch.height z ≠ 0 := ne_of_gt (Real.exp_pos _)
  have hD := KPArch.actionDenominator_pos g z
  have h3 : KPArch.actionDenominator g z * KPArch.height z =
      ‖(g : Matrix (Fin 2) (Fin 2) ℂ).det‖ * KPArch.height z := by
    rw [mul_comm (KPArch.actionDenominator g z)]
    nth_rewrite 1 [h2']
    exact div_mul_cancel₀ _ hD.ne'
  exact mul_right_cancel₀ hy h3

private lemma mem_center_of_eq (g : GL (Fin 2) ℂ) (h10 : g 1 0 = 0) (h01 : g 0 1 = 0)
    (h11 : g 0 0 = g 1 1) : g ∈ Subgroup.center (GL (Fin 2) ℂ) := by
  rw [Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar]
  refine ⟨g 0 0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.scalar_apply, Matrix.diagonal_apply, h10, h01, h11]

private lemma fixed_first_coordinate (g : GL (Fin 2) ℂ) (hc : g 1 0 = 0) (z : KPArch.H3)
    (h : KPArch.action g z = z) :
    (g 0 0 - g 1 1) * z.1 = -g 0 1 := by
  have h1 : (KPArch.action g z).1 = z.1 := congrArg Prod.fst h
  have hd : (↑(‖g 1 1‖ ^ 2) : ℂ) = g 1 1 * star (g 1 1) := by
    rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self, Complex.star_def, mul_comm]
  have hden : KPArch.actionDenominator g z = ‖g 1 1‖ ^ 2 := by
    simp [KPArch.actionDenominator, hc]
  have h11ne : g 1 1 ≠ 0 := by
    intro hh
    have hdet := Matrix.GeneralLinearGroup.det_ne_zero g
    rw [Matrix.det_fin_two, hc, hh] at hdet
    simp at hdet
  have hsd : star (g 1 1) ≠ 0 := by
    intro hs; exact h11ne (star_eq_zero.mp hs)
  have hdne : (↑(‖g 1 1‖ ^ 2) : ℂ) ≠ 0 := by
    rw [hd]; exact mul_ne_zero h11ne hsd
  have h1' : ((g 0 0 * z.1 + g 0 1) * star (g 1 0 * z.1 + g 1 1)
      + g 0 0 * star (g 1 0) * (KPArch.height z ^ 2 : ℝ))
      / (KPArch.actionDenominator g z : ℂ) = z.1 := h1
  rw [hc, hden] at h1'
  simp only [mul_zero, zero_mul, add_zero, zero_add, star_zero] at h1'
  have hmul : (g 0 0 * z.1 + g 0 1) * star (g 1 1) = z.1 * (↑(‖g 1 1‖ ^ 2) : ℂ) :=
    (div_eq_iff hdne).mp h1'
  rw [hd] at hmul
  have h2 : g 0 0 * z.1 + g 0 1 = z.1 * g 1 1 := by
    refine mul_right_cancel₀ hsd ?_
    rw [hmul, mul_assoc]
  linear_combination h2

private lemma volume_fixed_action_H3 (g : GL (Fin 2) ℂ)
    (hg : g ∉ Subgroup.center (GL (Fin 2) ℂ)) :
    (volume : Measure KPArch.H3) {z | KPArch.action g z = z} = 0 := by
  by_cases hc : g 1 0 = 0
  ·

    by_cases hdd : ‖g 1 1‖ ^ 2 = ‖(g : Matrix (Fin 2) (Fin 2) ℂ).det‖
    · by_cases h00 : g 0 0 = g 1 1
      · have hempty : {z | KPArch.action g z = z} = ∅ := by
          ext z; constructor
          · intro hz
            have h := fixed_first_coordinate g hc z hz
            rw [h00] at h
            have hz1 : g 0 1 = 0 := by
              have h' : -g 0 1 = 0 := by simpa using h.symm
              simpa using h'
            exact absurd (mem_center_of_eq g hc hz1 h00) hg
          · intro h; exact h.elim
        rw [hempty, measure_empty]
      · have hsub : {z | KPArch.action g z = z} ⊆
            {z : KPArch.H3 | z.1 = -g 0 1 / (g 0 0 - g 1 1)} := by
          intro z hz
          have h := fixed_first_coordinate g hc z hz
          have hne : g 0 0 - g 1 1 ≠ 0 := sub_ne_zero.mpr h00
          show z.1 = -g 0 1 / (g 0 0 - g 1 1)
          field_simp
          linear_combination h
        have hline : {z : KPArch.H3 | z.1 = -g 0 1 / (g 0 0 - g 1 1)} =
            {-g 0 1 / (g 0 0 - g 1 1)} ×ˢ (Set.univ : Set ℝ) := by
          ext z; simp
        have hvol : (volume : Measure KPArch.H3)
            {z : KPArch.H3 | z.1 = -g 0 1 / (g 0 0 - g 1 1)} = 0 := by
          rw [hline, Measure.volume_eq_prod ℂ ℝ, Measure.prod_prod, measure_singleton,
            zero_mul]
        exact measure_mono_null hsub hvol
    · have hempty : {z | KPArch.action g z = z} = ∅ := by
        ext z; constructor
        · intro hz
          have hden := fixed_height_eq g z hz
          have h' : ‖g 1 1‖ ^ 2 = ‖(g : Matrix (Fin 2) (Fin 2) ℂ).det‖ := by
            rw [← hden]; simp [KPArch.actionDenominator, hc]
          exact absurd h' hdd
        · intro h; exact h.elim
      rw [hempty, measure_empty]
  ·

    set D : ℝ := ‖(g : Matrix (Fin 2) (Fin 2) ℂ).det‖ with hD
    set ψ : ℂ → ℝ := fun x => (1/2) * Real.log ((D - ‖g 1 0 * x + g 1 1‖ ^ 2) / ‖g 1 0‖ ^ 2)
      with hψ
    have hψm : Measurable ψ := by rw [hψ]; fun_prop
    have hgraph : MeasurableSet {z : KPArch.H3 | z.2 = ψ z.1} := measurableSet_graph hψm
    have hsub : {z | KPArch.action g z = z} ⊆ {z : KPArch.H3 | z.2 = ψ z.1} := by
      intro z hz
      have hden := fixed_height_eq g z hz
      have hden' : ‖g 1 0 * z.1 + g 1 1‖ ^ 2 + ‖g 1 0‖ ^ 2 * (KPArch.height z) ^ 2 = D := by
        rw [hD, ← hden]; rfl
      have hcpos : (0:ℝ) < ‖g 1 0‖ := norm_pos_iff.mpr hc
      have hc2 : (‖g 1 0‖ ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 (ne_of_gt hcpos)
      have hw : (KPArch.height z) ^ 2 = (D - ‖g 1 0 * z.1 + g 1 1‖ ^ 2) / ‖g 1 0‖ ^ 2 := by
        rw [eq_div_iff hc2]
        nlinarith [hden']
      have hlog : Real.log ((KPArch.height z) ^ 2) =
          Real.log ((D - ‖g 1 0 * z.1 + g 1 1‖ ^ 2) / ‖g 1 0‖ ^ 2) := by rw [hw]
      rw [KPArch.height, Real.log_pow, Real.log_exp] at hlog
      show z.2 = ψ z.1
      rw [hψ]
      simp only
      linarith [hlog]
    have hfiber : (fun x : ℂ => (volume : Measure ℝ) (Prod.mk x ⁻¹' {z : KPArch.H3 | z.2 = ψ z.1}))
        =ᵐ[(volume : Measure ℂ)] 0 := by
      apply Filter.Eventually.of_forall
      intro x
      have hset : Prod.mk x ⁻¹' {z : KPArch.H3 | z.2 = ψ z.1} = {ψ x} := by
        ext u; simp
      change (volume : Measure ℝ) (Prod.mk x ⁻¹' {z : KPArch.H3 | z.2 = ψ z.1}) = 0
      rw [hset, measure_singleton]
    have hprod : ((volume : Measure ℂ).prod (volume : Measure ℝ))
        {z : KPArch.H3 | z.2 = ψ z.1} = 0 :=
      Measure.measure_prod_null_of_ae_null hgraph hfiber
    have hvol : (volume : Measure KPArch.H3) {z : KPArch.H3 | z.2 = ψ z.1} = 0 := by
      rw [Measure.volume_eq_prod ℂ ℝ]; exact hprod
    exact measure_mono_null hsub hvol

private lemma map_not_mem_center {F : Type} [Field F] (e : F →+* ℂ) (he : Function.Injective e)
    (A : GL (Fin 2) F) (hA : A ∉ Subgroup.center (GL (Fin 2) F)) :
    Matrix.GeneralLinearGroup.map e A ∉ Subgroup.center (GL (Fin 2) ℂ) := by
  intro hc
  apply hA
  rw [Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar] at hc ⊢
  obtain ⟨z, hz⟩ := hc
  have hentry : ∀ i j : Fin 2, e (A i j) = Matrix.scalar (Fin 2) z i j := by
    intro i j
    rw [← Matrix.GeneralLinearGroup.map_apply, hz]
  have h01 : A 0 1 = 0 := by
    have h := hentry 0 1
    simp [Matrix.scalar_apply, Matrix.diagonal_apply] at h
    exact he (by simpa using h)
  have h10 : A 1 0 = 0 := by
    have h := hentry 1 0
    simp [Matrix.scalar_apply, Matrix.diagonal_apply] at h
    exact he (by simpa using h)
  have hdiag : A 0 0 = A 1 1 := by
    have h1 := hentry 0 0
    have h2 := hentry 1 1
    simp [Matrix.scalar_apply, Matrix.diagonal_apply] at h1 h2
    exact he (h1.trans h2.symm)
  refine ⟨A 0 0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.scalar_apply, Matrix.diagonal_apply, h01, h10, hdiag]

theorem rationalProjective_fixed_locus_volume_zero
    (F : Type) [Field F] [NumberField F]
    (hd : 0 < KPCuspLogShape.dimension F)
    (γ : KPCuspArithmetic.PGL2 F) (hγ : γ ≠ 1) :
    (volume : Measure (KPArch.Space (KPCuspLogShape.dimension F)))
      {x | γ • x = x} = 0 := by
  obtain ⟨A, hA⟩ := Matrix.ProjGenLinGroup.mk_surjective γ
  have hAne : A ∉ Subgroup.center (GL (Fin 2) F) := by
    intro hc
    exact hγ (by rw [← hA, Matrix.ProjGenLinGroup.mk_eq_one.mpr hc])
  let i0 : Fin (KPCuspLogShape.dimension F) := ⟨0, hd⟩
  have he : Function.Injective (KPCusp.complexPlace F i0).embedding := RingHom.injective _
  have hge : Matrix.GeneralLinearGroup.map (KPCusp.complexPlace F i0).embedding A ∉
      Subgroup.center (GL (Fin 2) ℂ) := map_not_mem_center _ he A hAne
  have hS : (volume : Measure KPArch.H3)
      {z | KPArch.action (Matrix.GeneralLinearGroup.map (KPCusp.complexPlace F i0).embedding A) z = z}
      = 0 :=
    volume_fixed_action_H3 _ hge
  have hsub : {x : KPArch.Space (KPCuspLogShape.dimension F) | γ • x = x} ⊆
      Function.eval i0 ⁻¹' {z : KPArch.H3 |
        KPArch.action (Matrix.GeneralLinearGroup.map (KPCusp.complexPlace F i0).embedding A) z
          = z} := by
    intro x hx
    have hx' : KPCuspSiegel.action F γ x = x := hx
    rw [← hA, KPCuspSiegel.action_mk] at hx'
    have h2 := congrFun hx' i0
    simpa [KPCuspSiegel.glAction, KPArch.productAction, Function.eval] using h2
  have hpi : (volume : Measure (KPArch.Space (KPCuspLogShape.dimension F)))
      (Function.eval i0 ⁻¹' {z : KPArch.H3 |
        KPArch.action (Matrix.GeneralLinearGroup.map (KPCusp.complexPlace F i0).embedding A) z
          = z}) = 0 := by
    rw [MeasureTheory.volume_pi]
    exact Measure.pi_eval_preimage_null
      (fun _ : Fin (KPCuspLogShape.dimension F) => (volume : Measure KPArch.H3)) hS
  exact measure_mono_null hsub hpi

end DedekindZetaZeroFree.KPFiniteAdelicCuspEnds.FundamentalDomainGeometry

end

end

section

noncomputable section
open scoped Classical NumberField Matrix Pointwise

namespace DedekindZetaZeroFree.KPFiniteAdelicCuspEnds.FundamentalDomainGeometry

theorem arithmeticStabilizer_finiteRelativeIndex_of_compact_open
    (F : Type) [Field F] [NumberField F]
    (U V : Subgroup (KPFiniteComponents.FinitePGL2 F))
    (hUc : IsCompact (U : Set (KPFiniteComponents.FinitePGL2 F)))
    (hVo : IsOpen (V : Set (KPFiniteComponents.FinitePGL2 F)))
    (g : KPFiniteComponents.FinitePGL2 F) :
    (KPFiniteComponents.arithmeticStabilizer F V g).IsFiniteRelIndex
      (KPFiniteComponents.arithmeticStabilizer F U g) := by
  letI : IsTopologicalGroup (KPFiniteComponents.FinitePGL2 F) :=
    KPFiniteAdelicLatticeStabilizers.projective_topological_group F
  have h := KPFiniteAdelicLatticeStabilizers.open_finite_relative_index_compact U V hUc hVo
  exact (h.map (MulAut.conj g).toMonoidHom).comap (KPFiniteComponents.diagonal F)

theorem arithmeticStabilizer_properlyDiscontinuous_of_compact_open_comparison
    (F : Type) [Field F] [NumberField F]
    (U V : Subgroup (KPFiniteComponents.FinitePGL2 F))
    (hUc : IsCompact (U : Set (KPFiniteComponents.FinitePGL2 F)))
    (hVo : IsOpen (V : Set (KPFiniteComponents.FinitePGL2 F)))
    (g : KPFiniteComponents.FinitePGL2 F)
    (hV : ProperlyDiscontinuousSMul (KPFiniteComponents.arithmeticStabilizer F V g)
      (KPArch.Space (KPCuspLogShape.dimension F))) :
    ProperlyDiscontinuousSMul (KPFiniteComponents.arithmeticStabilizer F U g)
      (KPArch.Space (KPCuspLogShape.dimension F)) := by
  letI : ContinuousConstSMul (KPCuspArithmetic.PGL2 F)
      (KPArch.Space (KPCuspLogShape.dimension F)) :=
    ⟨KPCuspSiegel.continuous_action F⟩
  letI := arithmeticStabilizer_finiteRelativeIndex_of_compact_open F U V hUc hVo g
  letI := hV
  exact ProperlyDiscontinuousSMul.ofFiniteRelIndex
    (KPFiniteComponents.arithmeticStabilizer F U g)
    (KPFiniteComponents.arithmeticStabilizer F V g)

theorem arithmeticStabilizer_properlyDiscontinuous_of_integral_lattice
    (F : Type) [Field F] [NumberField F]
    (U : Subgroup (KPFiniteComponents.FinitePGL2 F))
    (hUc : IsCompact (U : Set (KPFiniteComponents.FinitePGL2 F)))
    (g : KPFiniteComponents.FinitePGL2 F)
    (hL : ProperlyDiscontinuousSMul (KPFiniteComponents.projectiveIdealAut F 1)
      (KPArch.Space (KPCuspLogShape.dimension F))) :
    ProperlyDiscontinuousSMul (KPFiniteComponents.arithmeticStabilizer F U g)
      (KPArch.Space (KPCuspLogShape.dimension F)) := by
  letI : ContinuousConstSMul (KPCuspArithmetic.PGL2 F)
      (KPArch.Space (KPCuspLogShape.dimension F)) :=
    ⟨KPCuspSiegel.continuous_action F⟩
  have hI : ProperlyDiscontinuousSMul
      (KPFiniteComponents.arithmeticStabilizer F (KPFiniteComponents.integralCompact F) 1)
      (KPArch.Space (KPCuspLogShape.dimension F)) := by
    letI := KPFiniteAdelicLatticeStabilizers.StabilizerClassRaw.standard_stabilizer_identity_finite_index F
    letI : ProperlyDiscontinuousSMul (KPFiniteAdelicLatticeStabilizers.idealProjectiveAut F 1)
        (KPArch.Space (KPCuspLogShape.dimension F)) := hL
    exact ProperlyDiscontinuousSMul.ofFiniteRelIndex
      (KPFiniteAdelicLatticeStabilizers.levelStabilizer F (KPFiniteAdelicLatticeStabilizers.integralPG F) 1)
      (KPFiniteAdelicLatticeStabilizers.idealProjectiveAut F 1)
  have hK : ProperlyDiscontinuousSMul
      (KPFiniteComponents.arithmeticStabilizer F (KPFiniteComponents.integralCompact F) g)
      (KPArch.Space (KPCuspLogShape.dimension F)) :=
    (KPFiniteAdelicLatticeStabilizers.standard_stabilizers_commensurable_identity F g).properlyDiscontinuousSMul_iff.mpr hI
  exact arithmeticStabilizer_properlyDiscontinuous_of_compact_open_comparison F U
    (KPFiniteComponents.integralCompact F) hUc
    (KPFiniteAdelicLatticeStabilizers.integralPG_compact_open F).2 g hK

variable {F : Type} [Field F] [NumberField F]
def matrixCoefficients (A : GL (Fin 2) F) : Fin 2 → Fin 2 → Fin 2 → Fin 2 → F :=
  fun i j k l => A.val i j * A⁻¹.val k l
lemma matrixCoefficients_eq_of_mk_eq (A B : GL (Fin 2) F)
    (h : Matrix.ProjGenLinGroup.mk A = Matrix.ProjGenLinGroup.mk B) :
    matrixCoefficients A = matrixCoefficients B := by
  obtain ⟨u, rfl⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp h
  funext i j k l
  simp only [matrixCoefficients, mul_inv_rev, ← map_inv, Units.val_mul,
    Matrix.GeneralLinearGroup.coe_scalar]
  simp [Matrix.mul_apply, Matrix.scalar, Matrix.diagonal, mul_assoc]

def projectiveCoefficients (q : KPCuspArithmetic.PGL2 F) : Fin 2 → Fin 2 → Fin 2 → Fin 2 → F :=
  matrixCoefficients (Classical.choose (Matrix.ProjGenLinGroup.mk_surjective q))
lemma projectiveCoefficients_mk (A : GL (Fin 2) F) :
    projectiveCoefficients (Matrix.ProjGenLinGroup.mk A) = matrixCoefficients A :=
  matrixCoefficients_eq_of_mk_eq _ _ (Classical.choose_spec (Matrix.ProjGenLinGroup.mk_surjective _))
lemma projectiveCoefficients_injective : Function.Injective (projectiveCoefficients (F := F)) := by
  intro q r h
  obtain ⟨A, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective q
  obtain ⟨B, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective r
  rw [projectiveCoefficients_mk, projectiveCoefficients_mk] at h
  have hAB : ∀ i j k l, A.val i j * A⁻¹.val k l = B.val i j * B⁻¹.val k l :=
    fun i j k l => congrFun (congrFun (congrFun (congrFun h i) j) k) l
  have hn : ∃ k l, A⁻¹.val k l ≠ 0 := by
    by_contra hh
    have hz : A⁻¹.val = 0 := by ext k l; simpa using not_exists.mp (not_exists.mp hh k) l
    exact A⁻¹.det_ne_zero (by rw [hz]; simp)
  obtain ⟨k, l, hkl⟩ := hn
  have hnB : B⁻¹.val k l ≠ 0 := by
    intro hz
    have hzA : A.val = 0 := by
      ext i j
      exact (mul_eq_zero.mp (by simpa [hz] using hAB i j k l)).resolve_right hkl
    exact A.det_ne_zero (by rw [hzA]; simp)
  let u : Fˣ := Units.mk0 (A⁻¹.val k l / B⁻¹.val k l) (div_ne_zero hkl hnB)
  apply Matrix.ProjGenLinGroup.mk_eq_mk_iff.mpr
  refine ⟨u, ?_⟩
  apply Units.ext
  ext i j
  change (A.val * (Matrix.GeneralLinearGroup.scalar (Fin 2) u).val) i j = B.val i j
  simp only [Matrix.GeneralLinearGroup.coe_scalar]
  change ((A.val * Matrix.diagonal (fun _ : Fin 2 => (u : F))) : Matrix (Fin 2) (Fin 2) F) i j = B.val i j
  rw [Matrix.mul_diagonal]
  change A.val i j * (A⁻¹.val k l / B⁻¹.val k l) = B.val i j
  rw [← mul_div_assoc, div_eq_iff hnB]
  exact hAB i j k l
lemma projectiveCoefficients_integral (q : KPFiniteComponents.projectiveIdealAut F 1)
    (i j k l : Fin 2) : IsIntegral ℤ (projectiveCoefficients q.val i j k l) := by
  obtain ⟨A, hA, hq⟩ := Subgroup.mem_map.mp q.property
  rw [← hq, projectiveCoefficients_mk]
  obtain ⟨a, ha⟩ := KPFiniteAdelicLatticeStabilizers.rational_stabilizer_entries F A hA i j
  obtain ⟨b, hb⟩ := KPFiniteAdelicLatticeStabilizers.rational_stabilizer_entries F A⁻¹
    ((MulAction.stabilizer (KPFiniteAdelicLatticeStabilizers.RationalGL F)
      (KPFiniteAdelicLatticeStabilizers.idealVectors F 1)).inv_mem hA) k l
  change IsIntegral ℤ (A.val i j * A⁻¹.val k l)
  rw [← ha, ← hb]
  exact a.isIntegral_coe.mul b.isIntegral_coe

lemma finite_projectiveCoefficients_bounded (B : ℝ) :
    {q : KPFiniteComponents.projectiveIdealAut F 1 |
      ∀ (φ : F →+* ℂ) i j k l, ‖φ (projectiveCoefficients q.val i j k l)‖ ≤ B}.Finite := by
  let S : Set F := {a | IsIntegral ℤ a ∧ ∀ φ : F →+* ℂ, ‖φ a‖ ≤ B}
  have hS : S.Finite := NumberField.Embeddings.finite_of_norm_le F ℂ B
  have hfun : {f : Fin 2 → Fin 2 → Fin 2 → Fin 2 → F |
      ∀ i j k l, f i j k l ∈ S}.Finite := by
    convert (show _ from
      (Set.Finite.pi fun _ : Fin 2 => Set.Finite.pi fun _ : Fin 2 =>
        Set.Finite.pi fun _ : Fin 2 => Set.Finite.pi fun _ : Fin 2 => hS)) using 1
    ext f
    simp [Set.mem_pi]
  apply Set.Finite.of_finite_image (f := fun q => projectiveCoefficients q.val)
  · apply hfun.subset
    rintro _ ⟨q, hq, rfl⟩ i j k l
    exact ⟨projectiveCoefficients_integral q i j k l, fun φ => hq φ i j k l⟩
  · exact fun _ _ _ _ h => Subtype.ext (projectiveCoefficients_injective h)
lemma embeddings_bound_of_complexPlaces (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    {x : F} {B : ℝ}
    (hx : ∀ i, ‖(KPCusp.complexPlace F i).embedding x‖ ≤ B) :
    ∀ φ : F →+* ℂ, ‖φ x‖ ≤ B := by
  intro φ
  let w := NumberField.InfinitePlace.mk φ
  haveI : IsEmpty {v : NumberField.InfinitePlace F // v.IsReal} :=
    Fintype.card_eq_zero_iff.mp hF
  have hw : w.IsComplex := NumberField.InfinitePlace.not_isReal_iff_isComplex.mp
    (fun h => isEmptyElim (⟨w, h⟩ : {v : NumberField.InfinitePlace F // v.IsReal}))
  let i := Fintype.equivFin {v : NumberField.InfinitePlace F // v.IsComplex} ⟨w, hw⟩
  have hi : KPCusp.complexPlace F i = w :=
    congrArg Subtype.val ((Fintype.equivFin
      {v : NumberField.InfinitePlace F // v.IsComplex}).symm_apply_apply ⟨w, hw⟩)
  simpa [hi, NumberField.InfinitePlace.norm_embedding_eq, w] using hx i

lemma finite_projectiveCoefficients_complex_bounded
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0) (B : ℝ) :
    {q : KPFiniteComponents.projectiveIdealAut F 1 |
      ∀ v i j k l, ‖(KPCusp.complexPlace F v).embedding
        (projectiveCoefficients q.val i j k l)‖ ≤ B}.Finite := by
  apply (finite_projectiveCoefficients_bounded B).subset
  intro q hq φ i j k l
  exact embeddings_bound_of_complexPlaces hF (fun v => hq v i j k l) φ

lemma projectiveIdealAut_properlyDiscontinuous_of_coefficient_bound
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (hbound : ∀ (K L : Set (KPArch.Space (KPCuspLogShape.dimension F))),
      IsCompact K → IsCompact L → ∃ B : ℝ,
        ∀ q : KPFiniteComponents.projectiveIdealAut F 1,
          ((fun z => q • z) '' K ∩ L).Nonempty →
            ∀ v i j k l, ‖(KPCusp.complexPlace F v).embedding
              (projectiveCoefficients q.val i j k l)‖ ≤ B) :
    ProperlyDiscontinuousSMul (KPFiniteComponents.projectiveIdealAut F 1)
      (KPArch.Space (KPCuspLogShape.dimension F)) := by
  constructor
  intro K L hK hL
  obtain ⟨B, hB⟩ := hbound K L hK hL
  exact (finite_projectiveCoefficients_complex_bounded hF B).subset (fun q hq => hB q hq)

lemma bottom_left_entry_sq_bound (g : GL (Fin 2) ℂ) (z : KPArch.H3) :
    ‖g.val 1 0‖ ^ 2 ≤ ‖g.val.det‖ / (KPArch.height z * KPArch.height (KPArch.action g z)) := by
  have hz : 0 < KPArch.height z := Real.exp_pos _
  have hw : 0 < KPArch.height (KPArch.action g z) := Real.exp_pos _
  have hD := KPArch.actionDenominator_pos g z
  have he : KPArch.height (KPArch.action g z) * KPArch.actionDenominator g z =
      ‖g.val.det‖ * KPArch.height z := by
    rw [KPArch.action_height]
    exact div_mul_cancel₀ _ hD.ne'
  rw [le_div_iff₀ (mul_pos hz hw)]
  have h : ‖g.val 1 0‖ ^ 2 * KPArch.height z ^ 2 ≤ KPArch.actionDenominator g z := by
    unfold KPArch.actionDenominator
    exact le_add_of_nonneg_left (sq_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_right h hw.le]

lemma bottom_right_entry_sq_bound (g : GL (Fin 2) ℂ) (z : KPArch.H3) :
    ‖g.val 1 1‖ ^ 2 ≤
      (2 * KPArch.height z / KPArch.height (KPArch.action g z) +
        2 * ‖z.1‖ ^ 2 / (KPArch.height z * KPArch.height (KPArch.action g z))) * ‖g.val.det‖ := by
  have hz : 0 < KPArch.height z := Real.exp_pos _
  have hw : 0 < KPArch.height (KPArch.action g z) := Real.exp_pos _
  have hc := bottom_left_entry_sq_bound g z
  have hD := KPArch.actionDenominator_pos g z
  have he : KPArch.actionDenominator g z =
      ‖g.val.det‖ * KPArch.height z / KPArch.height (KPArch.action g z) := by
    apply (eq_div_iff hw.ne').mpr
    have ht := KPArch.action_height g z
    change KPArch.height (KPArch.action g z) = ‖g.val.det‖ * KPArch.height z / KPArch.actionDenominator g z at ht
    rw [eq_div_iff hD.ne'] at ht
    linarith
  have hnorm : ‖g.val 1 1‖ ≤ ‖g.val 1 0 * z.1 + g.val 1 1‖ + ‖g.val 1 0‖ * ‖z.1‖ := by
    calc
      ‖g.val 1 1‖ = ‖(g.val 1 0 * z.1 + g.val 1 1) - g.val 1 0 * z.1‖ := by congr 1; ring
      _ ≤ _ := by simpa [norm_mul] using norm_sub_le (g.val 1 0 * z.1 + g.val 1 1) (g.val 1 0 * z.1)
  have hsq : ‖g.val 1 1‖ ^ 2 ≤ 2 * ‖g.val 1 0 * z.1 + g.val 1 1‖ ^ 2 +
      2 * ‖g.val 1 0‖ ^ 2 * ‖z.1‖ ^ 2 := by
    have hs := mul_self_le_mul_self (norm_nonneg _) hnorm
    nlinarith [sq_nonneg (‖g.val 1 0 * z.1 + g.val 1 1‖ - ‖g.val 1 0‖ * ‖z.1‖)]
  have hden : ‖g.val 1 0 * z.1 + g.val 1 1‖ ^ 2 ≤ KPArch.actionDenominator g z := by
    unfold KPArch.actionDenominator
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  calc
    _ ≤ 2 * KPArch.actionDenominator g z +
        2 * (‖g.val.det‖ / (KPArch.height z * KPArch.height (KPArch.action g z))) * ‖z.1‖ ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hc (sq_nonneg ‖z.1‖)]
    _ = _ := by rw [he]; ring
def rowSwap : GL (Fin 2) ℂ :=
  ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply],
    by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply]⟩
lemma rowSwap_bottom (g : GL (Fin 2) ℂ) (j : Fin 2) :
    (rowSwap * g).val 1 j = g.val 0 j := by
  simp [rowSwap, Matrix.mul_apply]
lemma rowSwap_det_norm (g : GL (Fin 2) ℂ) :
    ‖(rowSwap * g).val.det‖ = ‖g.val.det‖ := by
  rw [Units.val_mul, Matrix.det_mul, norm_mul]
  simp [rowSwap, Matrix.det_fin_two]

def matrixEntryBound (z w : KPArch.H3) : ℝ :=
  let w' := KPArch.action rowSwap w
  max (1 / (KPArch.height z * KPArch.height w))
    (max (2 * KPArch.height z / KPArch.height w + 2 * ‖z.1‖ ^ 2 / (KPArch.height z * KPArch.height w))
    (max (1 / (KPArch.height z * KPArch.height w'))
    (2 * KPArch.height z / KPArch.height w' + 2 * ‖z.1‖ ^ 2 / (KPArch.height z * KPArch.height w'))))
lemma matrixEntryBound_nonneg (z w : KPArch.H3) : 0 ≤ matrixEntryBound z w := by
  exact le_trans (one_div_nonneg.mpr (mul_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _))) : 0 ≤ 1 / (KPArch.height z * KPArch.height w)) (le_max_left _ _)
lemma matrix_entry_sq_bound (g : GL (Fin 2) ℂ) (z : KPArch.H3) (i j : Fin 2) :
    ‖g.val i j‖ ^ 2 ≤ matrixEntryBound z (KPArch.action g z) * ‖g.val.det‖ := by
    let w := KPArch.action g z
    let w' := KPArch.action rowSwap w
    let C := matrixEntryBound z w
    have h0 := bottom_left_entry_sq_bound g z
    have h1 := bottom_right_entry_sq_bound g z
    have h2 := bottom_left_entry_sq_bound (rowSwap * g) z
    have h3 := bottom_right_entry_sq_bound (rowSwap * g) z
    rw [rowSwap_bottom, rowSwap_det_norm, (KPArch.action_laws rowSwap g z).2] at h2 h3
    have hd : 0 ≤ ‖g.val.det‖ := norm_nonneg _
    have c0 : 1 / (KPArch.height z * KPArch.height w) ≤ C := le_max_left _ _
    have c1 : 2 * KPArch.height z / KPArch.height w + 2 * ‖z.1‖ ^ 2 / (KPArch.height z * KPArch.height w) ≤ C :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    have c2 : 1 / (KPArch.height z * KPArch.height w') ≤ C :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have c3 : 2 * KPArch.height z / KPArch.height w' + 2 * ‖z.1‖ ^ 2 / (KPArch.height z * KPArch.height w') ≤ C :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    fin_cases i <;> fin_cases j
    · exact le_trans (by simpa [w', w, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h2) (mul_le_mul_of_nonneg_right c2 hd)
    · exact le_trans h3 (mul_le_mul_of_nonneg_right c3 hd)
    · exact le_trans (by simpa [w, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h0) (mul_le_mul_of_nonneg_right c0 hd)
    · exact le_trans h1 (mul_le_mul_of_nonneg_right c1 hd)
lemma continuous_matrixEntryBound : Continuous (fun p : KPArch.H3 × KPArch.H3 => matrixEntryBound p.1 p.2) := by
  have hz : Continuous (fun p : KPArch.H3 × KPArch.H3 => KPArch.height p.1) := Real.continuous_exp.comp (continuous_snd.comp continuous_fst)
  have hw : Continuous (fun p : KPArch.H3 × KPArch.H3 => KPArch.height p.2) := Real.continuous_exp.comp (continuous_snd.comp continuous_snd)
  have hw' : Continuous (fun p : KPArch.H3 × KPArch.H3 => KPArch.height (KPArch.action rowSwap p.2)) :=
    Real.continuous_exp.comp (continuous_snd.comp ((KPCuspSiegel.continuous_arch_action rowSwap).comp continuous_snd))
  have hn : Continuous (fun p : KPArch.H3 × KPArch.H3 => ‖p.1.1‖ ^ 2) := (continuous_fst.comp continuous_fst).norm.pow 2
  have hzw : ∀ p : KPArch.H3 × KPArch.H3, KPArch.height p.1 * KPArch.height p.2 ≠ 0 := fun p =>
    mul_ne_zero (Real.exp_pos _).ne' (Real.exp_pos _).ne'
  have hzw' : ∀ p : KPArch.H3 × KPArch.H3, KPArch.height p.1 * KPArch.height (KPArch.action rowSwap p.2) ≠ 0 := fun p =>
    mul_ne_zero (Real.exp_pos _).ne' (Real.exp_pos _).ne'
  exact (continuous_const.div (hz.mul hw) hzw).max
    ((((continuous_const.mul hz).div hw (fun _ => (Real.exp_pos _).ne')).add
      ((continuous_const.mul hn).div (hz.mul hw) hzw)).max
      ((continuous_const.div (hz.mul hw') hzw').max
        (((continuous_const.mul hz).div hw' (fun _ => (Real.exp_pos _).ne')).add
          ((continuous_const.mul hn).div (hz.mul hw') hzw'))))

lemma matrixCoefficients_complex_bound (g : GL (Fin 2) ℂ) (z : KPArch.H3) (i j k l : Fin 2) :
    ‖g.val i j * g⁻¹.val k l‖ ≤
      matrixEntryBound z (KPArch.action g z) * matrixEntryBound (KPArch.action g z) z + 1 := by
  let w := KPArch.action g z
  have hgz : KPArch.action g⁻¹ w = z := by
    rw [← (KPArch.action_laws g⁻¹ g z).2, inv_mul_cancel, (KPArch.action_laws g g z).1]
  have h0 := matrix_entry_sq_bound g z i j
  have h1 := matrix_entry_sq_bound g⁻¹ w k l
  rw [hgz] at h1
  have hd : ‖g.val.det‖ * ‖g⁻¹.val.det‖ = 1 := by
    rw [← norm_mul, ← Matrix.det_mul]
    change ‖(g * g⁻¹).val.det‖ = 1
    simp
  have hmul := mul_le_mul h0 h1 (sq_nonneg _) (mul_nonneg (matrixEntryBound_nonneg _ _) (norm_nonneg _))
  have hs : ‖g.val i j * g⁻¹.val k l‖ ^ 2 ≤ matrixEntryBound z w * matrixEntryBound w z := by
    calc
      _ = ‖g.val i j‖ ^ 2 * ‖g⁻¹.val k l‖ ^ 2 := by rw [norm_mul, mul_pow]
      _ ≤ _ := hmul.trans_eq (by calc
        _ = (matrixEntryBound z w * matrixEntryBound w z) * (‖g.val.det‖ * ‖g⁻¹.val.det‖) := by ring
        _ = _ := by rw [hd, mul_one])
  have hC : 0 ≤ matrixEntryBound z w * matrixEntryBound w z := mul_nonneg (matrixEntryBound_nonneg _ _) (matrixEntryBound_nonneg _ _)
  nlinarith [sq_nonneg (‖g.val i j * g⁻¹.val k l‖ - 1)]
lemma projectiveIdealAut_properlyDiscontinuous (F : Type) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0) :
    ProperlyDiscontinuousSMul (KPFiniteComponents.projectiveIdealAut F 1)
      (KPArch.Space (KPCuspLogShape.dimension F)) := by
  apply projectiveIdealAut_properlyDiscontinuous_of_coefficient_bound hF
  intro K L hK hL
  let f : (KPArch.Space (KPCuspLogShape.dimension F) × KPArch.Space (KPCuspLogShape.dimension F)) → ℝ :=
    fun p => ∑ v, (matrixEntryBound (p.1 v) (p.2 v) * matrixEntryBound (p.2 v) (p.1 v) + 1)
  have hf : Continuous f := by
    apply continuous_finsetSum
    intro v hv
    have hzw : Continuous (fun p : KPArch.Space (KPCuspLogShape.dimension F) × KPArch.Space (KPCuspLogShape.dimension F) => (p.1 v, p.2 v)) :=
      ((continuous_apply v).comp continuous_fst).prodMk ((continuous_apply v).comp continuous_snd)
    have hwz : Continuous (fun p : KPArch.Space (KPCuspLogShape.dimension F) × KPArch.Space (KPCuspLogShape.dimension F) => (p.2 v, p.1 v)) :=
      ((continuous_apply v).comp continuous_snd).prodMk ((continuous_apply v).comp continuous_fst)
    exact ((continuous_matrixEntryBound.comp hzw).mul (continuous_matrixEntryBound.comp hwz)).add continuous_const
  obtain ⟨B, hB⟩ := (hK.prod hL).bddAbove_image hf.continuousOn
  refine ⟨B, ?_⟩
  intro q hq v i j k l
  obtain ⟨w, ⟨⟨z, hz, rfl⟩, hw⟩⟩ := hq
  obtain ⟨A, hA, hqA⟩ := Subgroup.mem_map.mp q.property
  let Av := Matrix.GeneralLinearGroup.map (KPCusp.complexPlace F v).embedding A
  have hact : (q • z) v = KPArch.action Av (z v) := by
    change KPCuspSiegel.action F q.val z v = _
    rw [← hqA, KPCuspSiegel.action_mk]
    rfl
  have hcoeff : (KPCusp.complexPlace F v).embedding (projectiveCoefficients q.val i j k l) =
      Av.val i j * Av⁻¹.val k l := by
    rw [← hqA, projectiveCoefficients_mk]
    simp [matrixCoefficients, Av, ← map_inv]
  rw [hcoeff]
  calc
    _ ≤ matrixEntryBound (z v) ((q • z) v) * matrixEntryBound ((q • z) v) (z v) + 1 := by
      rw [hact]
      exact matrixCoefficients_complex_bound Av (z v) i j k l
    _ ≤ f (z, q • z) := by
      apply Finset.single_le_sum (fun v hv => ?_) (Finset.mem_univ v)
      exact add_nonneg (mul_nonneg (matrixEntryBound_nonneg _ _) (matrixEntryBound_nonneg _ _)) zero_le_one
    _ ≤ B := hB ⟨(z, q • z), ⟨hz, hw⟩, rfl⟩

theorem arithmeticStabilizer_properlyDiscontinuous_of_compact
    (F : Type) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (U : Subgroup (KPFiniteComponents.FinitePGL2 F))
    (hUc : IsCompact (U : Set (KPFiniteComponents.FinitePGL2 F)))
    (g : KPFiniteComponents.FinitePGL2 F) :
    ProperlyDiscontinuousSMul (KPFiniteComponents.arithmeticStabilizer F U g)
      (KPArch.Space (KPCuspLogShape.dimension F)) := by
  exact arithmeticStabilizer_properlyDiscontinuous_of_integral_lattice F U hUc g
    (projectiveIdealAut_properlyDiscontinuous F hF)

end DedekindZetaZeroFree.KPFiniteAdelicCuspEnds.FundamentalDomainGeometry

end

end

section

noncomputable section
open scoped Classical NumberField
open MeasureTheory

namespace DedekindZetaZeroFree.KPFiniteAdelicCuspEnds

theorem arithmeticStabilizer_countable
    (F : Type) [Field F] [NumberField F]
    (U : Subgroup (KPFiniteComponents.FinitePGL2 F)) (g : KPFiniteComponents.FinitePGL2 F) :
    Countable (KPFiniteComponents.arithmeticStabilizer F U g) := by
  letI : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ) (M := F)
  letI : Countable (Matrix (Fin 2) (Fin 2) F) := by
    change Countable (Fin 2 → Fin 2 → F); infer_instance
  letI : Countable (Matrix.GeneralLinearGroup (Fin 2) F) :=
    Function.Injective.countable Units.val_injective
  letI : Countable (KPCuspArithmetic.PGL2 F) :=
    Function.Surjective.countable Matrix.ProjGenLinGroup.mk_surjective
  infer_instance

theorem canonicalAction_continuousConstSMul (F : Type) [Field F] [NumberField F] :
    ContinuousConstSMul (KPCuspArithmetic.PGL2 F)
      (KPArch.Space (KPCuspLogShape.dimension F)) :=
  ⟨fun g => by
    obtain ⟨A, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective g
    have h : (fun z : KPArch.Space (KPCuspLogShape.dimension F) =>
        Matrix.ProjGenLinGroup.mk A • z) = fun z => KPArch.productAction _
          (fun i => Matrix.GeneralLinearGroup.map (KPCusp.complexPlace F i).embedding A) z := by
      funext z
      rw [show Matrix.ProjGenLinGroup.mk A • z =
        KPCuspSiegel.action F (Matrix.ProjGenLinGroup.mk A) z from rfl,
        KPCuspSiegel.action_mk]
      rfl
    rw [h]
    exact (KPArch.productAction_contDiff _
      (fun i => Matrix.GeneralLinearGroup.map (KPCusp.complexPlace F i).embedding A)).continuous⟩

theorem arithmeticStabilizer_continuousConstSMul
    (F : Type) [Field F] [NumberField F]
    (U : Subgroup (KPFiniteComponents.FinitePGL2 F)) (g : KPFiniteComponents.FinitePGL2 F) :
    ContinuousConstSMul (KPFiniteComponents.arithmeticStabilizer F U g)
      (KPArch.Space (KPCuspLogShape.dimension F)) := by
  letI := canonicalAction_continuousConstSMul F
  exact ⟨fun γ => continuous_const_smul (Γ := KPCuspArithmetic.PGL2 F) γ.val⟩

theorem arithmeticStabilizer_ae_free_of_null_fixed_loci
    (F : Type) [Field F] [NumberField F]
    (U : Subgroup (KPFiniteComponents.FinitePGL2 F)) (g : KPFiniteComponents.FinitePGL2 F)
    (hfixed : ∀ γ : KPFiniteComponents.arithmeticStabilizer F U g, γ ≠ 1 →
      (volume : Measure (KPArch.Space (KPCuspLogShape.dimension F)))
        {x | γ • x = x} = 0) :
    ∀ᵐ x ∂KPArch.hyperbolicVolume (KPCuspLogShape.dimension F),
      ∀ γ : KPFiniteComponents.arithmeticStabilizer F U g, γ • x = x → γ = 1 := by
  letI := arithmeticStabilizer_countable F U g
  apply ae_all_iff.mpr
  intro γ
  by_cases hγ : γ = 1
  · exact Filter.Eventually.of_forall fun _ _ => hγ
  · have hn : KPArch.hyperbolicVolume (KPCuspLogShape.dimension F)
        {x | γ • x = x} = 0 :=
      withDensity_absolutelyContinuous _ _ (hfixed γ hγ)
    filter_upwards [show ∀ᵐ x ∂KPArch.hyperbolicVolume (KPCuspLogShape.dimension F),
        ¬ γ • x = x from by simpa only [ae_iff, not_not] using hn] with x hx
    exact fun heq => (hx heq).elim

theorem finite_adelic_component_fundamental_domain_of_properlyDiscontinuous_ae_free
    (F : Type) [Field F] [NumberField F]
    (U : Subgroup (KPFiniteComponents.FinitePGL2 F)) (g : KPFiniteComponents.FinitePGL2 F)
    (hproper : ProperlyDiscontinuousSMul (KPFiniteComponents.arithmeticStabilizer F U g)
      (KPArch.Space (KPCuspLogShape.dimension F)))
    (hfree : ∀ᵐ x ∂KPArch.hyperbolicVolume (KPCuspLogShape.dimension F),
      ∀ γ : KPFiniteComponents.arithmeticStabilizer F U g, γ • x = x → γ = 1) :
    ∃ A : Set (KPArch.Space (KPCuspLogShape.dimension F)), MeasurableSet A ∧
      IsFundamentalDomain (KPFiniteComponents.arithmeticStabilizer F U g) A
        (KPArch.hyperbolicVolume (KPCuspLogShape.dimension F)) := by
  letI := arithmeticStabilizer_countable F U g
  letI := canonicalAction_continuousConstSMul F
  letI : ContinuousConstSMul (KPFiniteComponents.arithmeticStabilizer F U g)
      (KPArch.Space (KPCuspLogShape.dimension F)) :=
    ⟨fun γ => continuous_const_smul (γ : KPCuspArithmetic.PGL2 F)⟩
  letI := hproper
  exact KPCuspChart.SectionConstruction.measurable_fundamental_domain_of_properly_discontinuous_ae_free
    _ hfree

theorem finite_adelic_component_fundamental_domain
    (F : Type) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (U : Subgroup (KPFiniteComponents.FinitePGL2 F))
    (hUc : IsCompact (U : Set (KPFiniteComponents.FinitePGL2 F)))
    (hUo : IsOpen (U : Set (KPFiniteComponents.FinitePGL2 F)))
    (g : KPFiniteComponents.FinitePGL2 F) :
    ∃ A : Set (KPArch.Space (KPCuspLogShape.dimension F)),
      MeasurableSet A ∧
      IsFundamentalDomain (KPFiniteComponents.arithmeticStabilizer F U g) A
        (KPArch.hyperbolicVolume (KPCuspLogShape.dimension F)) := by
  apply finite_adelic_component_fundamental_domain_of_properlyDiscontinuous_ae_free F U g
  · exact FundamentalDomainGeometry.arithmeticStabilizer_properlyDiscontinuous_of_compact
      F hF U hUc g
  · apply arithmeticStabilizer_ae_free_of_null_fixed_loci F U g
    intro γ hγ
    have hγval : (γ : KPCuspArithmetic.PGL2 F) ≠ 1 := by
      intro heq
      apply hγ
      exact Subtype.ext heq
    exact FundamentalDomainGeometry.rationalProjective_fixed_locus_volume_zero
      F (KPCuspLogShape.dimension_pos F hF) γ.val hγval

end DedekindZetaZeroFree.KPFiniteAdelicCuspEnds

end

end

end

-- Begin source: DedekindZetaZeroFree.Geometry.ArithmeticQuotients.Cusps.DisjointHighEnds
section







section

noncomputable section
open scoped Classical Matrix

attribute [local instance] Fintype.ofFinite

namespace DedekindZetaZeroFree.KPFiniteCuspAtlasReduction

private theorem meanHeight_upper_frame
    (F : Type) [Field F] [NumberField F]
    (A : Matrix.GeneralLinearGroup (Fin 2) F) (hA : A 1 0 = 0)
    (z : KPArch.Space (KPCuspLogShape.dimension F)) :
    KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F)
        (KPCuspSiegel.action F (Matrix.ProjGenLinGroup.mk A) z) =
      KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F) z +
        (∑ i : Fin (KPCuspLogShape.dimension F),
          Real.log ‖(KPCusp.complexPlace F i).embedding (A 0 0 / A 1 1)‖) /
          KPCuspLogShape.dimension F := by
  have h00 : A 0 0 ≠ 0 := by
    intro h
    apply A.det_ne_zero
    simp [Matrix.det_fin_two, hA, h]
  have h11 : A 1 1 ≠ 0 := by
    intro h
    apply A.det_ne_zero
    simp [Matrix.det_fin_two, hA, h]
  rw [KPCuspSiegel.action_mk]
  have hs : ∀ i : Fin (KPCuspLogShape.dimension F),
      (KPCuspSiegel.glAction F A z i).2 = (z i).2 +
        Real.log ‖(KPCusp.complexPlace F i).embedding (A 0 0 / A 1 1)‖ := by
    intro i
    let ρ := (KPCusp.complexPlace F i).embedding
    apply KPCuspLogShape.upper_action_snd
    · change ρ (A 1 0) = 0
      simp [hA]
    · exact (map_ne_zero ρ).mpr (div_ne_zero h00 h11)
    · change ρ (A 0 0) = ρ (A 0 0 / A 1 1) * ρ (A 1 1)
      rw [← map_mul, div_mul_cancel₀ _ h11]
  simp only [KPCuspLogShape.meanHeight, hs, Finset.sum_add_distrib, add_div]

private theorem highCusp_frame_equivariant
    (F : Type) [Field F] [NumberField F]
    (γ σ : KPCuspArithmetic.PGL2 F) (T : ℝ) :
    KPCuspSiegel.action F γ '' KPCuspSiegel.highCusp F σ T =
      KPCuspSiegel.highCusp F (γ * σ) T := by
  unfold KPCuspSiegel.highCusp
  rw [Set.image_image]
  congr 1
  funext z
  exact (mul_smul γ σ z).symm

private theorem highCusp_upper_frame
    (F : Type) [Field F] [NumberField F]
    (σ : KPCuspArithmetic.PGL2 F)
    (A : Matrix.GeneralLinearGroup (Fin 2) F) (hA : A 1 0 = 0) (T : ℝ) :
    KPCuspSiegel.highCusp F (σ * Matrix.ProjGenLinGroup.mk A) T =
      KPCuspSiegel.highCusp F σ
        (T + (∑ i : Fin (KPCuspLogShape.dimension F),
          Real.log ‖(KPCusp.complexPlace F i).embedding (A 0 0 / A 1 1)‖) /
          KPCuspLogShape.dimension F) := by
  let c : ℝ := (∑ i : Fin (KPCuspLogShape.dimension F),
    Real.log ‖(KPCusp.complexPlace F i).embedding (A 0 0 / A 1 1)‖) /
      KPCuspLogShape.dimension F
  let u := Matrix.ProjGenLinGroup.mk A
  have hh (z : KPArch.Space (KPCuspLogShape.dimension F)) :
      KPCuspLogShape.meanHeight _ (u • z) = KPCuspLogShape.meanHeight _ z + c :=
    meanHeight_upper_frame F A hA z
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨u • w, ?_, ?_⟩
    · change T + c < KPCuspLogShape.meanHeight _ (u • w)
      rw [hh]
      simpa only [add_comm] using add_lt_add_right hw c
    · exact (mul_smul σ u w).symm
  · rintro ⟨w, hw, rfl⟩
    refine ⟨u⁻¹ • w, ?_, ?_⟩
    · have he := hh (u⁻¹ • w)
      rw [smul_inv_smul] at he
      change T < KPCuspLogShape.meanHeight _ (u⁻¹ • w)
      change T + c < KPCuspLogShape.meanHeight _ w at hw
      linarith
    · change (σ * u) • (u⁻¹ • w) = σ • w
      rw [mul_smul, smul_inv_smul]

private theorem highCusp_antitone
    (F : Type) [Field F] [NumberField F]
    (σ : KPCuspArithmetic.PGL2 F) {T S : ℝ} (h : T ≤ S) :
    KPCuspSiegel.highCusp F σ S ⊆ KPCuspSiegel.highCusp F σ T := by
  apply Set.image_mono
  intro z hz
  exact lt_of_le_of_lt h hz

private theorem projected_highCusp_frame_equivariant
    (F : Type) [Field F] [NumberField F]
    (Γ : Subgroup (KPCuspArithmetic.PGL2 F))
    (γ : Γ) (σ : KPCuspArithmetic.PGL2 F) (T : ℝ) :
    KPCuspSiegel.projection F Γ '' KPCuspSiegel.highCusp F (γ.val * σ) T =
      KPCuspSiegel.projection F Γ '' KPCuspSiegel.highCusp F σ T := by
  rw [← highCusp_frame_equivariant F γ.val σ T, Set.image_image]
  congr 1
  funext z
  exact KPCuspSiegel.projection_action F Γ γ z

private theorem projected_highCusp_equivalent_frame_shift
    (F : Type) [Field F] [NumberField F]
    (Γ : Subgroup (KPCuspArithmetic.PGL2 F))
    (γ : Γ) (σ τ : KPCuspArithmetic.PGL2 F)
    (h : γ • (σ • KPCuspArithmetic.infinity F) = τ • KPCuspArithmetic.infinity F) :
    ∃ c : ℝ, ∀ T : ℝ,
      KPCuspSiegel.projection F Γ '' KPCuspSiegel.highCusp F τ T =
        KPCuspSiegel.projection F Γ '' KPCuspSiegel.highCusp F σ (T + c) := by
  let u := σ⁻¹ * γ.val⁻¹ * τ
  have hu : u • KPCuspArithmetic.infinity F = KPCuspArithmetic.infinity F := by
    dsimp [u]
    rw [mul_smul, mul_smul, ← h]
    change σ⁻¹ • (γ.val⁻¹ • (γ.val • (σ • KPCuspArithmetic.infinity F))) =
      KPCuspArithmetic.infinity F
    rw [inv_smul_smul, inv_smul_smul]
  obtain ⟨A, hA⟩ := Matrix.ProjGenLinGroup.mk_surjective u
  have hupper : A 1 0 = 0 := by
    rw [← hA] at hu
    unfold KPCuspArithmetic.infinity at hu
    rw [Projectivization.PGL.mk_smul_mk, Projectivization.mk_eq_mk_iff] at hu
    obtain ⟨a, ha⟩ := hu
    have hh := congrFun ha 1
    have hz : (a • ![1, 0]) 1 = (0 : F) := by simp
    rw [hz] at hh
    change 0 = ((A : Matrix (Fin 2) (Fin 2) F) *ᵥ ![1, 0]) 1 at hh
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hh.symm
  refine ⟨(∑ i : Fin (KPCuspLogShape.dimension F),
    Real.log ‖(KPCusp.complexPlace F i).embedding (A 0 0 / A 1 1)‖) /
      KPCuspLogShape.dimension F, ?_⟩
  intro T
  have ht : τ = γ.val * (σ * Matrix.ProjGenLinGroup.mk A) := by
    rw [hA]
    dsimp [u]
    group
  rw [ht, projected_highCusp_frame_equivariant, highCusp_upper_frame F σ A hupper]

theorem finite_frame_high_end_absorption
    (F : Type) [Field F] [NumberField F]
    (Γ : Subgroup (KPCuspArithmetic.PGL2 F))
    {ι κ : Type*} [Finite ι]
    (τ : ι → KPCuspArithmetic.PGL2 F)
    (σ : κ → KPCuspArithmetic.PGL2 F)
    (hcover : ∀ b : ι, ∃ (a : κ) (γ : Γ),
      γ • (σ a • KPCuspArithmetic.infinity F) =
        τ b • KPCuspArithmetic.infinity F) :
    ∀ T : ℝ, ∃ S : ℝ,
      (⋃ b : ι, KPCuspSiegel.projection F Γ '' KPCuspSiegel.highCusp F (τ b) S) ⊆
        (⋃ a : κ, KPCuspSiegel.projection F Γ '' KPCuspSiegel.highCusp F (σ a) T) := by
  classical
  choose a γ hγ using hcover
  choose c hc using fun b =>
    projected_highCusp_equivalent_frame_shift F Γ (γ b) (σ (a b)) (τ b) (hγ b)
  intro T
  refine ⟨T + ∑ b : ι, |c b|, ?_⟩
  intro x hx
  obtain ⟨b, hxb⟩ := Set.mem_iUnion.mp hx
  rw [hc b (T + ∑ b : ι, |c b|)] at hxb
  obtain ⟨z, hz, rfl⟩ := hxb
  refine Set.mem_iUnion.mpr ⟨a b, z, ?_, rfl⟩
  refine highCusp_antitone F (σ (a b)) ?_ hz
  have hle : |c b| ≤ ∑ b : ι, |c b| :=
    Finset.single_le_sum (fun b _ => abs_nonneg (c b)) (Finset.mem_univ b)
  have hneg : -(c b) ≤ |c b| := neg_le_abs (c b)
  linarith

end DedekindZetaZeroFree.KPFiniteCuspAtlasReduction

end

end

section

noncomputable section
open scoped Classical

namespace DedekindZetaZeroFree.KPFiniteCuspAtlasReduction

 def subsetOrbitMap {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
    (S Γ : Subgroup G) (h : S ≤ Γ) (U : Set X) :
    Quotient (Setoid.comap (Subtype.val : U → X) (MulAction.orbitRel S X)) →
      Quotient (MulAction.orbitRel Γ X) :=
  Quotient.lift (fun x => Quotient.mk _ x.val) (by
    intro x y hxy
    apply Quotient.sound
    obtain ⟨s, hs⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hxy)
    exact MulAction.orbitRel_apply.mpr
      (MulAction.mem_orbit_iff.mpr ⟨⟨s.val, h s.property⟩, hs⟩))

private theorem isOpenEmbedding_subsetOrbitMap {G X : Type*} [Group G] [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X]
    (S Γ : Subgroup G) (h : S ≤ Γ) (U : Set X) (hU : IsOpen U)
    (hintersection : ∀ (γ : Γ) (x : X), x ∈ U → γ • x ∈ U → (γ : G) ∈ S) :
    Topology.IsOpenEmbedding (subsetOrbitMap S Γ h U) := by
  apply Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
  · apply isQuotientMap_quotient_mk'.continuous_iff.mpr
    exact continuous_quotient_mk'.comp continuous_subtype_val
  · intro a b hab
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective a
    obtain ⟨y, rfl⟩ := Quotient.mk_surjective b
    apply Quotient.sound
    obtain ⟨γ, hγ⟩ := MulAction.mem_orbit_iff.mp
      (MulAction.orbitRel_apply.mp (Quotient.exact hab))
    have hγS : (γ : G) ∈ S := hintersection γ y.val y.property (by rw [hγ]; exact x.property)
    exact MulAction.orbitRel_apply.mpr
      (MulAction.mem_orbit_iff.mpr ⟨⟨γ.val, hγS⟩, hγ⟩)
  · intro A hA
    let p : U → Quotient (Setoid.comap (Subtype.val : U → X) (MulAction.orbitRel S X)) :=
      Quotient.mk _
    have hp : IsOpen (p ⁻¹' A) := hA.preimage continuous_quotient_mk'
    have hv : IsOpen (Subtype.val '' (p ⁻¹' A)) := hU.isOpenMap_subtype_val _ hp
    have heq : subsetOrbitMap S Γ h U '' A =
        Quotient.mk (MulAction.orbitRel Γ X) '' (Subtype.val '' (p ⁻¹' A)) := by
      ext q
      constructor
      · rintro ⟨a, ha, rfl⟩
        obtain ⟨x, rfl⟩ := Quotient.mk_surjective a
        exact ⟨x.val, ⟨x, ha, rfl⟩, rfl⟩
      · rintro ⟨x, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨Quotient.mk _ y, hy, rfl⟩
    rw [heq]
    letI : ContinuousConstSMul Γ X := ⟨fun γ => continuous_const_smul (γ : G)⟩
    exact MulAction.isOpenQuotientMap_quotientMk.isOpenMap _ hv

theorem disjoint_embedded_high_ends_of_intersection
    (F : Type) [Field F] [NumberField F]
    (Γ : Subgroup (KPCuspArithmetic.PGL2 F))
    {ι : Type*}
    (q : ι → KPCuspArithmetic.Cusp F)
    (σ : ι → KPCuspArithmetic.PGL2 F) (T : ℝ)
    (hintersection : ∀ (a b : ι) (γ : Γ)
      (z : KPArch.Space (KPCuspLogShape.dimension F)),
      z ∈ KPCuspSiegel.highCusp F (σ a) T →
      KPCuspSiegel.action F (γ : KPCuspArithmetic.PGL2 F) z ∈
        KPCuspSiegel.highCusp F (σ b) T →
      a = b ∧ (γ : KPCuspArithmetic.PGL2 F) ∈ KPCuspSiegel.parabolic F Γ (q a)) :
    (Pairwise fun a b : ι =>
      Disjoint (KPCuspSiegel.projection F Γ '' KPCuspSiegel.highCusp F (σ a) T)
        (KPCuspSiegel.projection F Γ '' KPCuspSiegel.highCusp F (σ b) T)) ∧
    (∀ a : ι,
      ∃ j : KPCuspSiegel.CuspQuotient F Γ (q a) (KPCuspSiegel.highCusp F (σ a) T) →
        KPCuspSiegel.OrbitQuotient F Γ,
        Topology.IsEmbedding j ∧
        ∀ z : KPCuspSiegel.highCusp F (σ a) T,
          j (Quotient.mk _ z) = KPCuspSiegel.projection F Γ z) := by
  haveI : ContinuousConstSMul (KPCuspArithmetic.PGL2 F)
      (KPArch.Space (KPCuspLogShape.dimension F)) :=
    ⟨fun γ => KPCuspSiegel.continuous_action F γ⟩
  constructor
  · intro a b hab
    apply Set.disjoint_left.mpr
    rintro p ⟨x, hx, hxp⟩ ⟨y, hy, hyp⟩
    have hxy : Quotient.mk (MulAction.orbitRel Γ
        (KPArch.Space (KPCuspLogShape.dimension F))) x = Quotient.mk _ y :=
      hxp.trans hyp.symm
    obtain ⟨γ, hγ⟩ := MulAction.mem_orbit_iff.mp
      (MulAction.orbitRel_apply.mp (Quotient.exact hxy))
    have hγhigh : KPCuspSiegel.action F (γ : KPCuspArithmetic.PGL2 F) y ∈
        KPCuspSiegel.highCusp F (σ a) T := by
      change γ • y ∈ _
      rw [hγ]
      exact hx
    exact hab (hintersection b a γ y hy hγhigh).1.symm
  · intro a
    refine ⟨subsetOrbitMap (KPCuspSiegel.parabolic F Γ (q a)) Γ inf_le_left
      (KPCuspSiegel.highCusp F (σ a) T), ?_, fun _ => rfl⟩
    exact (isOpenEmbedding_subsetOrbitMap _ _ inf_le_left _
      (KPCuspSiegel.isOpen_highCusp F (σ a) T) (fun γ z hz hγz =>
        (hintersection a a γ z hz hγz).2)).isEmbedding

end DedekindZetaZeroFree.KPFiniteCuspAtlasReduction

end

end

section

noncomputable section
open scoped Classical NumberField Matrix

namespace DedekindZetaZeroFree.KPFiniteAdelicCuspEnds

theorem component_reduction_of_integral_lattice
    (F : Type) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (M : Submodule (KPCuspArithmetic.Order F) (KPCuspArithmetic.Vec F))
    (hM : KPCuspArithmetic.IsRankTwoLattice F M)
    (Γ : Subgroup (KPCuspArithmetic.PGL2 F))
    (hΓ : ∀ g ∈ Γ, KPCuspArithmetic.PreservesUpToHomothety F M g)
    (hcomm : Γ.Commensurable (KPCuspArithmetic.projectiveAutomorphisms F M)) :
    ∃ (n : ℕ) (q : Fin n → KPCuspArithmetic.Cusp F)
      (σ : Fin n → KPCuspArithmetic.PGL2 F) (T₀ : ℝ),
      0 < n ∧
      (∀ a, σ a • KPCuspArithmetic.infinity F = q a) ∧
      (∀ r : KPCuspArithmetic.Cusp F, ∃ (a : Fin n) (γ : Γ), γ • q a = r) ∧
      (∀ (a b : Fin n), a ≠ b → ∀ γ : Γ, γ • q a ≠ q b) ∧
      ∀ T : ℝ, T₀ ≤ T →
        (Pairwise fun a b : Fin n =>
          Disjoint (KPCuspSiegel.projection F Γ '' KPCuspSiegel.highCusp F (σ a) T)
            (KPCuspSiegel.projection F Γ '' KPCuspSiegel.highCusp F (σ b) T)) ∧
        IsCompact ((Set.univ : Set (KPCuspSiegel.OrbitQuotient F Γ)) \
          (⋃ a : Fin n, KPCuspSiegel.projection F Γ ''
            KPCuspSiegel.highCusp F (σ a) T)) ∧
        (∀ a : Fin n,
          ∃ j : KPCuspSiegel.CuspQuotient F Γ (q a) (KPCuspSiegel.highCusp F (σ a) T) →
            KPCuspSiegel.OrbitQuotient F Γ,
            Topology.IsEmbedding j ∧
            ∀ z : KPCuspSiegel.highCusp F (σ a) T,
              j (Quotient.mk _ z) = KPCuspSiegel.projection F Γ z) := by
  obtain ⟨n, q, σ, t₀, P, B, hn, hσ, hcover, hdistinct, hPB,
    hboxes, hhigh, hcompact, T₁, hT₁, hends⟩ :=
    kp_cusp_siegel_cover_and_truncation F hF M hM Γ hΓ hcomm
  refine ⟨n, q, σ, T₁, hn, hσ, hcover, hdistinct, ?_⟩
  intro T hT
  obtain ⟨hdisjoint, hintersection, hmaps, hembed⟩ := hends T hT
  exact ⟨hdisjoint, (hcompact T (lt_of_lt_of_le hT₁ hT)).2, hembed⟩

theorem finite_adelic_stabilizer_commensurable_lattice
    (F : Type) [Field F] [NumberField F]
    (U : Subgroup (KPFiniteComponents.FinitePGL2 F))
    (hUc : IsCompact (U : Set (KPFiniteComponents.FinitePGL2 F)))
    (hUo : IsOpen (U : Set (KPFiniteComponents.FinitePGL2 F)))
    (g : KPFiniteComponents.FinitePGL2 F) :
    ∃ M : Submodule (KPCuspArithmetic.Order F) (KPCuspArithmetic.Vec F),
      KPCuspArithmetic.IsRankTwoLattice F M ∧
      (KPFiniteComponents.arithmeticStabilizer F U g).Commensurable
        (KPCuspArithmetic.projectiveAutomorphisms F M) := by
  obtain ⟨I, a, hI, hcomm, _⟩ :=
    kp_cusp_finite_adelic_arithmetic_stabilizers F U hUc hUo g
  obtain ⟨A, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective a
  let M := KPCuspFiniteArithmetic.idealArithmeticModule F I
  refine ⟨M.map (KPCuspArithmetic.rationalMatrixLinearEquiv F A).toLinearMap,
    KPCuspArithmetic.isRankTwoLattice_map F M
      (KPCuspFiniteArithmetic.idealArithmeticModule_full F I hI) A, ?_⟩
  change (KPFiniteComponents.arithmeticStabilizer F U g).Commensurable
    ((KPFiniteAdelicLatticeStabilizers.idealProjectiveAut F I).map
      (MulAut.conj (Matrix.ProjGenLinGroup.mk A)).toMonoidHom) at hcomm
  rw [KPCuspFiniteArithmetic.idealProjectiveAut_eq_arithmeticAutomorphisms,
    KPCuspArithmetic.projectiveAutomorphisms_conjugate] at hcomm
  exact hcomm

theorem finite_adelic_cusp_orbits
    (F : Type) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (U : Subgroup (KPFiniteComponents.FinitePGL2 F))
    (hUc : IsCompact (U : Set (KPFiniteComponents.FinitePGL2 F)))
    (hUo : IsOpen (U : Set (KPFiniteComponents.FinitePGL2 F)))
    (g : KPFiniteComponents.FinitePGL2 F) :
    Finite (Quotient (MulAction.orbitRel
      (KPFiniteComponents.arithmeticStabilizer F U g) (KPCuspArithmetic.Cusp F))) := by
  let Γ := KPFiniteComponents.arithmeticStabilizer F U g
  obtain ⟨M, hM, hcomm⟩ := finite_adelic_stabilizer_commensurable_lattice F U hUc hUo g
  let Δ := Γ ⊓ KPCuspArithmetic.projectiveAutomorphisms F M
  have hΔ : ∀ k ∈ Δ, KPCuspArithmetic.PreservesUpToHomothety F M k := by
    intro k hk
    exact (KPCuspArithmetic.preservesUpToHomothety_iff_mem_projectiveAutomorphisms
      F M k).mpr hk.2
  have hΔcomm : Δ.Commensurable (KPCuspArithmetic.projectiveAutomorphisms F M) :=
    hcomm.inf_left (.refl _)
  obtain ⟨n, q, σ, T₀, hn, hσ, hcover, hdistinct, hends⟩ :=
    component_reduction_of_integral_lattice F hF M hM Δ hΔ hΔcomm
  apply Finite.of_surjective (fun a : Fin n =>
    Quotient.mk (MulAction.orbitRel Γ (KPCuspArithmetic.Cusp F)) (q a))
  intro c
  obtain ⟨r, rfl⟩ := Quotient.mk_surjective c
  obtain ⟨a, δ, hδ⟩ := hcover r
  refine ⟨a, Quotient.sound ?_⟩
  apply (MulAction.orbitRel Γ (KPCuspArithmetic.Cusp F)).symm
  exact MulAction.orbitRel_apply.mpr
    (MulAction.mem_orbit_iff.mpr ⟨⟨δ.val, δ.property.1⟩, hδ⟩)

theorem highCusp_frame_equivariant
    (F : Type) [Field F] [NumberField F]
    (γ σ : KPCuspArithmetic.PGL2 F) (T : ℝ) :
    KPCuspSiegel.action F γ '' KPCuspSiegel.highCusp F σ T =
      KPCuspSiegel.highCusp F (γ * σ) T := by
  unfold KPCuspSiegel.highCusp
  rw [Set.image_image]
  congr 1
  funext z
  exact (mul_smul γ σ z).symm

theorem projected_highCusp_frame_equivariant
    (F : Type) [Field F] [NumberField F]
    (Γ : Subgroup (KPCuspArithmetic.PGL2 F))
    (γ : Γ) (σ : KPCuspArithmetic.PGL2 F) (T : ℝ) :
    KPCuspSiegel.projection F Γ '' KPCuspSiegel.highCusp F (γ.val * σ) T =
      KPCuspSiegel.projection F Γ '' KPCuspSiegel.highCusp F σ T := by
  rw [← highCusp_frame_equivariant F γ.val σ T, Set.image_image]
  congr 1
  funext z
  exact KPCuspSiegel.projection_action F Γ γ z

theorem meanHeight_upper_frame
    (F : Type) [Field F] [NumberField F]
    (A : Matrix.GeneralLinearGroup (Fin 2) F) (hA : A 1 0 = 0)
    (z : KPArch.Space (KPCuspLogShape.dimension F)) :
    KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F)
        (KPCuspSiegel.action F (Matrix.ProjGenLinGroup.mk A) z) =
      KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F) z +
        (∑ i : Fin (KPCuspLogShape.dimension F),
          Real.log ‖(KPCusp.complexPlace F i).embedding (A 0 0 / A 1 1)‖) /
          KPCuspLogShape.dimension F := by
  have h00 : A 0 0 ≠ 0 := by
    intro h
    apply A.det_ne_zero
    simp [Matrix.det_fin_two, hA, h]
  have h11 : A 1 1 ≠ 0 := by
    intro h
    apply A.det_ne_zero
    simp [Matrix.det_fin_two, hA, h]
  rw [KPCuspSiegel.action_mk]
  have hs : ∀ i : Fin (KPCuspLogShape.dimension F),
      (KPCuspSiegel.glAction F A z i).2 = (z i).2 +
        Real.log ‖(KPCusp.complexPlace F i).embedding (A 0 0 / A 1 1)‖ := by
    intro i
    let ρ := (KPCusp.complexPlace F i).embedding
    apply KPCuspLogShape.upper_action_snd
    · change ρ (A 1 0) = 0
      simp [hA]
    · exact (map_ne_zero ρ).mpr (div_ne_zero h00 h11)
    · change ρ (A 0 0) = ρ (A 0 0 / A 1 1) * ρ (A 1 1)
      rw [← map_mul, div_mul_cancel₀ _ h11]
  simp only [KPCuspLogShape.meanHeight, hs, Finset.sum_add_distrib, add_div]

theorem highCusp_upper_frame
    (F : Type) [Field F] [NumberField F]
    (σ : KPCuspArithmetic.PGL2 F)
    (A : Matrix.GeneralLinearGroup (Fin 2) F) (hA : A 1 0 = 0) (T : ℝ) :
    KPCuspSiegel.highCusp F (σ * Matrix.ProjGenLinGroup.mk A) T =
      KPCuspSiegel.highCusp F σ
        (T + (∑ i : Fin (KPCuspLogShape.dimension F),
          Real.log ‖(KPCusp.complexPlace F i).embedding (A 0 0 / A 1 1)‖) /
          KPCuspLogShape.dimension F) := by
  let c : ℝ := (∑ i : Fin (KPCuspLogShape.dimension F),
    Real.log ‖(KPCusp.complexPlace F i).embedding (A 0 0 / A 1 1)‖) /
      KPCuspLogShape.dimension F
  let u := Matrix.ProjGenLinGroup.mk A
  have hh (z : KPArch.Space (KPCuspLogShape.dimension F)) :
      KPCuspLogShape.meanHeight _ (u • z) = KPCuspLogShape.meanHeight _ z + c :=
    meanHeight_upper_frame F A hA z
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨u • w, ?_, ?_⟩
    · change T + c < KPCuspLogShape.meanHeight _ (u • w)
      rw [hh]
      simpa only [add_comm] using add_lt_add_right hw c
    · exact (mul_smul σ u w).symm
  · rintro ⟨w, hw, rfl⟩
    refine ⟨u⁻¹ • w, ?_, ?_⟩
    · have he := hh (u⁻¹ • w)
      rw [smul_inv_smul] at he
      change T < KPCuspLogShape.meanHeight _ (u⁻¹ • w)
      change T + c < KPCuspLogShape.meanHeight _ w at hw
      linarith
    · change (σ * u) • (u⁻¹ • w) = σ • w
      rw [mul_smul, smul_inv_smul]

theorem highCusp_same_cusp_shift
    (F : Type) [Field F] [NumberField F]
    (σ τ : KPCuspArithmetic.PGL2 F)
    (h : σ • KPCuspArithmetic.infinity F = τ • KPCuspArithmetic.infinity F) :
    ∃ c : ℝ, ∀ T : ℝ,
      KPCuspSiegel.highCusp F τ T = KPCuspSiegel.highCusp F σ (T + c) := by
  obtain ⟨A, hA⟩ := Matrix.ProjGenLinGroup.mk_surjective (σ⁻¹ * τ)
  have hf : Matrix.ProjGenLinGroup.mk A • KPCuspArithmetic.infinity F =
      KPCuspArithmetic.infinity F := by
    rw [hA, mul_smul, ← h, inv_smul_smul]
  have hc : A 1 0 = 0 := by
    unfold KPCuspArithmetic.infinity at hf
    rw [Projectivization.PGL.mk_smul_mk, Projectivization.mk_eq_mk_iff] at hf
    obtain ⟨a, ha⟩ := hf
    have hh := congrFun ha 1
    have he : (a • ![1, 0]) 1 = (0 : F) := by simp
    rw [he] at hh
    change 0 = (Matrix.mulVec (A : Matrix (Fin 2) (Fin 2) F) ![1, 0]) 1 at hh
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hh.symm
  refine ⟨(∑ i : Fin (KPCuspLogShape.dimension F),
    Real.log ‖(KPCusp.complexPlace F i).embedding (A 0 0 / A 1 1)‖) /
      KPCuspLogShape.dimension F, fun T => ?_⟩
  have he : τ = σ * Matrix.ProjGenLinGroup.mk A := by rw [hA, mul_inv_cancel_left]
  rw [he]
  exact highCusp_upper_frame F σ A hc T

theorem highCusp_antitone
    (F : Type) [Field F] [NumberField F]
    (σ : KPCuspArithmetic.PGL2 F) {T S : ℝ} (h : T ≤ S) :
    KPCuspSiegel.highCusp F σ S ⊆ KPCuspSiegel.highCusp F σ T := by
  apply Set.image_mono
  intro z hz
  exact lt_of_le_of_lt h hz

theorem finite_same_cusp_common_height
    (F : Type) [Field F] [NumberField F]
    {ι : Type} [Fintype ι]
    (σ τ : ι → KPCuspArithmetic.PGL2 F)
    (h : ∀ a, σ a • KPCuspArithmetic.infinity F = τ a • KPCuspArithmetic.infinity F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : ι) (T : ℝ),
      KPCuspSiegel.highCusp F (τ a) (T + C) ⊆ KPCuspSiegel.highCusp F (σ a) T ∧
      KPCuspSiegel.highCusp F (σ a) (T + C) ⊆ KPCuspSiegel.highCusp F (τ a) T := by
  choose c hc using fun a => highCusp_same_cusp_shift F (σ a) (τ a) (h a)
  let C : ℝ := ∑ a, |c a|
  have hC : 0 ≤ C := Finset.sum_nonneg (fun a _ => abs_nonneg (c a))
  have hCa (a : ι) : |c a| ≤ C :=
    Finset.single_le_sum (fun b _ => abs_nonneg (c b)) (Finset.mem_univ a)
  refine ⟨C, hC, fun a T => ?_⟩
  constructor
  · rw [hc a]
    apply highCusp_antitone
    have hlo := neg_abs_le (c a)
    have hle := hCa a
    linarith
  · rw [hc a]
    apply highCusp_antitone
    have hhi := le_abs_self (c a)
    have hle := hCa a
    linarith

theorem finite_adelic_cusp_cover_with_compact_complement
    (F : Type) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (U : Subgroup (KPFiniteComponents.FinitePGL2 F))
    (hUc : IsCompact (U : Set (KPFiniteComponents.FinitePGL2 F)))
    (hUo : IsOpen (U : Set (KPFiniteComponents.FinitePGL2 F)))
    (g : KPFiniteComponents.FinitePGL2 F) :
    let Γ := KPFiniteComponents.arithmeticStabilizer F U g
    ∃ (n : ℕ) (q : Fin n → KPCuspArithmetic.Cusp F)
      (σ : Fin n → KPCuspArithmetic.PGL2 F),
      0 < n ∧
      (∀ a, σ a • KPCuspArithmetic.infinity F = q a) ∧
      (∀ r : KPCuspArithmetic.Cusp F, ∃ (a : Fin n) (γ : Γ), γ • q a = r) ∧
      ∀ T : ℝ, IsCompact ((Set.univ : Set (KPCuspSiegel.OrbitQuotient F Γ)) \
        (⋃ a : Fin n, KPCuspSiegel.projection F Γ '' KPCuspSiegel.highCusp F (σ a) T)) := by
  let Γ := KPFiniteComponents.arithmeticStabilizer F U g
  obtain ⟨M, hM, hcomm⟩ := finite_adelic_stabilizer_commensurable_lattice F U hUc hUo g
  let Δ := Γ ⊓ KPCuspArithmetic.projectiveAutomorphisms F M
  have hΔ : ∀ k ∈ Δ, KPCuspArithmetic.PreservesUpToHomothety F M k := by
    intro k hk
    exact (KPCuspArithmetic.preservesUpToHomothety_iff_mem_projectiveAutomorphisms
      F M k).mpr hk.2
  have hΔcomm : Δ.Commensurable (KPCuspArithmetic.projectiveAutomorphisms F M) :=
    hcomm.inf_left (.refl _)
  obtain ⟨n, q, σ, t₀, P, B, hn, hσ, hcover, hdistinct, hPB,
    hboxes, hhigh, hcompact, hends⟩ :=
    kp_cusp_siegel_cover_and_truncation F hF M hM Δ hΔ hΔcomm
  refine ⟨n, q, σ, hn, hσ, ?_, ?_⟩
  · intro r
    obtain ⟨a, δ, hδ⟩ := hcover r
    exact ⟨a, ⟨δ.val, δ.property.1⟩, hδ⟩
  · intro T
    apply KPCuspSiegel.isCompact_complement_of_cover F
      (KPCuspLogShape.dimension_pos F hF) Γ σ P B
      (fun a => (hPB a).1) (fun a => (hPB a).2.2.1) t₀ T
    intro z
    obtain ⟨δ, a, w, hw, hz⟩ := hboxes z
    exact ⟨⟨δ.val, δ.property.1⟩, a, w, hw, hz⟩

theorem finite_adelic_inequivalent_cusp_representatives
    (F : Type) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (U : Subgroup (KPFiniteComponents.FinitePGL2 F))
    (hUc : IsCompact (U : Set (KPFiniteComponents.FinitePGL2 F)))
    (hUo : IsOpen (U : Set (KPFiniteComponents.FinitePGL2 F)))
    (g : KPFiniteComponents.FinitePGL2 F) :
    let Γ := KPFiniteComponents.arithmeticStabilizer F U g
    ∃ (n : ℕ) (q : Fin n → KPCuspArithmetic.Cusp F)
      (σ : Fin n → KPCuspArithmetic.PGL2 F),
      0 < n ∧
      (∀ a, σ a • KPCuspArithmetic.infinity F = q a) ∧
      (∀ r : KPCuspArithmetic.Cusp F, ∃ (a : Fin n) (γ : Γ), γ • q a = r) ∧
      (∀ (a b : Fin n), a ≠ b → ∀ γ : Γ, γ • q a ≠ q b) := by
  let Γ := KPFiniteComponents.arithmeticStabilizer F U g
  let Q := Quotient (MulAction.orbitRel Γ (KPCuspArithmetic.Cusp F))
  letI : Finite Q := finite_adelic_cusp_orbits F hF U hUc hUo g
  letI : Fintype Q := Fintype.ofFinite Q
  letI : Nonempty Q := ⟨Quotient.mk _ (KPCuspArithmetic.infinity F)⟩
  let e : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  obtain ⟨n₀, q₀, σ₀, hn₀, hσ₀, hcover₀, _⟩ :=
    finite_adelic_cusp_cover_with_compact_complement F hF U hUc hUo g
  choose a γ hγ using fun c : Q => hcover₀ c.out
  let q : Fin (Fintype.card Q) → KPCuspArithmetic.Cusp F := fun i => (e.symm i).out
  let σ : Fin (Fintype.card Q) → KPCuspArithmetic.PGL2 F :=
    fun i => (γ (e.symm i)).val * σ₀ (a (e.symm i))
  refine ⟨Fintype.card Q, q, σ, Fintype.card_pos, ?_, ?_, ?_⟩
  · intro i
    change ((γ (e.symm i)).val * σ₀ (a (e.symm i))) • _ = _
    rw [mul_smul, hσ₀]
    exact hγ (e.symm i)
  · intro r
    let c : Q := Quotient.mk _ r
    have hr : Quotient.mk (MulAction.orbitRel Γ (KPCuspArithmetic.Cusp F))
        (q (e c)) = Quotient.mk _ r := by
      change Quotient.mk _ (e.symm (e c)).out = c
      rw [e.symm_apply_apply, Quotient.out_eq]
    obtain ⟨δ, hδ⟩ := MulAction.mem_orbit_iff.mp
      (MulAction.orbitRel_apply.mp (Quotient.exact hr.symm))
    exact ⟨e c, δ, hδ⟩
  · intro i j hij δ hδ
    have he : e.symm i = e.symm j := by
      rw [← Quotient.out_eq (e.symm i), ← Quotient.out_eq (e.symm j)]
      apply Quotient.sound
      apply (MulAction.orbitRel Γ (KPCuspArithmetic.Cusp F)).symm
      exact MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨δ, hδ⟩)
    exact hij (e.symm.injective he)

theorem compact_complement_of_cusp_representatives
    (F : Type) [Field F] [NumberField F]
    (Γ : Subgroup (KPCuspArithmetic.PGL2 F)) {n m : ℕ}
    (σ : Fin n → KPCuspArithmetic.PGL2 F)
    (q : Fin m → KPCuspArithmetic.Cusp F)
    (τ : Fin m → KPCuspArithmetic.PGL2 F)
    (hτ : ∀ b, τ b • KPCuspArithmetic.infinity F = q b)
    (hcover : ∀ r : KPCuspArithmetic.Cusp F,
      ∃ (b : Fin m) (γ : Γ), γ • q b = r)
    (hc : ∀ T : ℝ, IsCompact ((Set.univ : Set (KPCuspSiegel.OrbitQuotient F Γ)) \
      (⋃ a : Fin n, KPCuspSiegel.projection F Γ '' KPCuspSiegel.highCusp F (σ a) T)))
    (T : ℝ) :
    IsCompact ((Set.univ : Set (KPCuspSiegel.OrbitQuotient F Γ)) \
      (⋃ b : Fin m, KPCuspSiegel.projection F Γ '' KPCuspSiegel.highCusp F (τ b) T)) := by
  choose b γ hγ using fun a : Fin n => hcover (σ a • KPCuspArithmetic.infinity F)
  have he (a : Fin n) : ((γ a).val * τ (b a)) • KPCuspArithmetic.infinity F =
      σ a • KPCuspArithmetic.infinity F := by rw [mul_smul, hτ]; exact hγ a
  obtain ⟨C, hC, hbuffer⟩ := finite_same_cusp_common_height F
    (fun a => (γ a).val * τ (b a)) σ he
  apply (hc (T + C)).of_isClosed_subset
  · simpa only [← Set.compl_eq_univ_sdiff] using
      (KPCuspSiegel.isOpen_projected_highCusps F Γ τ T).isClosed_compl
  · intro z hz
    refine ⟨Set.mem_univ _, ?_⟩
    intro hold
    obtain ⟨a, w, hw, hwz⟩ := Set.mem_iUnion.mp hold
    apply hz.2
    apply Set.mem_iUnion.mpr
    refine ⟨b a, ?_⟩
    have hm : z ∈ KPCuspSiegel.projection F Γ ''
        KPCuspSiegel.highCusp F ((γ a).val * τ (b a)) T :=
      ⟨w, (hbuffer a T).1 hw, hwz⟩
    rwa [projected_highCusp_frame_equivariant F Γ (γ a) (τ (b a)) T] at hm

theorem finite_adelic_component_reduction
    (F : Type) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (U : Subgroup (KPFiniteComponents.FinitePGL2 F))
    (hUc : IsCompact (U : Set (KPFiniteComponents.FinitePGL2 F)))
    (hUo : IsOpen (U : Set (KPFiniteComponents.FinitePGL2 F)))
    (g : KPFiniteComponents.FinitePGL2 F) :
    let Γ := KPFiniteComponents.arithmeticStabilizer F U g
    ∃ (n : ℕ) (q : Fin n → KPCuspArithmetic.Cusp F)
      (σ : Fin n → KPCuspArithmetic.PGL2 F) (T₀ : ℝ),
      0 < n ∧
      (∀ a, σ a • KPCuspArithmetic.infinity F = q a) ∧
      (∀ r : KPCuspArithmetic.Cusp F, ∃ (a : Fin n) (γ : Γ), γ • q a = r) ∧
      (∀ (a b : Fin n), a ≠ b → ∀ γ : Γ, γ • q a ≠ q b) ∧
      ∀ T : ℝ, T₀ ≤ T →
        (Pairwise fun a b : Fin n =>
          Disjoint (KPCuspSiegel.projection F Γ '' KPCuspSiegel.highCusp F (σ a) T)
            (KPCuspSiegel.projection F Γ '' KPCuspSiegel.highCusp F (σ b) T)) ∧
        IsCompact ((Set.univ : Set (KPCuspSiegel.OrbitQuotient F Γ)) \
          (⋃ a : Fin n, KPCuspSiegel.projection F Γ ''
            KPCuspSiegel.highCusp F (σ a) T)) ∧
        (∀ a : Fin n,
          ∃ j : KPCuspSiegel.CuspQuotient F Γ (q a) (KPCuspSiegel.highCusp F (σ a) T) →
            KPCuspSiegel.OrbitQuotient F Γ,
            Topology.IsEmbedding j ∧
            ∀ z : KPCuspSiegel.highCusp F (σ a) T,
              j (Quotient.mk _ z) = KPCuspSiegel.projection F Γ z) := by
  let Γ := KPFiniteComponents.arithmeticStabilizer F U g
  obtain ⟨n, q, σ, hn, hσ, hcover, hdistinct⟩ :=
    finite_adelic_inequivalent_cusp_representatives F hF U hUc hUo g
  obtain ⟨M, hM, hcomm⟩ :=
    finite_adelic_stabilizer_commensurable_lattice F U hUc hUo g
  obtain ⟨T₀, hintersection⟩ :=
    KPFiniteCuspAtlasReduction.commensurable_uniform_high_cusp_intersection
      F hF M hM Γ hcomm q σ hσ hdistinct
  obtain ⟨m, r, τ, _, hτ, _, hcompact⟩ :=
    finite_adelic_cusp_cover_with_compact_complement F hF U hUc hUo g
  have habsorb :=
    KPFiniteCuspAtlasReduction.finite_frame_high_end_absorption F Γ τ σ
      (fun b => by
        obtain ⟨a, γ, hγ⟩ := hcover (r b)
        exact ⟨a, γ, by rw [hσ, hτ]; exact hγ⟩)
  refine ⟨n, q, σ, T₀, hn, hσ, hcover, hdistinct, ?_⟩
  intro T hT
  obtain ⟨hdisjoint, hembed⟩ :=
    KPFiniteCuspAtlasReduction.disjoint_embedded_high_ends_of_intersection
      F Γ q σ T (hintersection T hT)
  refine ⟨hdisjoint, ?_, hembed⟩
  obtain ⟨S, hS⟩ := habsorb T
  apply (hcompact S).of_isClosed_subset
  · simpa only [← Set.compl_eq_univ_sdiff] using
      (KPCuspSiegel.isOpen_projected_highCusps F Γ σ T).isClosed_compl
  · intro z hz
    exact ⟨hz.1, fun hp => hz.2 (hS hp)⟩

namespace ReductionTransfer
open scoped Classical
variable {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X]

def orbitCoarsening (Δ Γ : Subgroup G) (h : Δ ≤ Γ) :
    Quotient (MulAction.orbitRel Δ X) → Quotient (MulAction.orbitRel Γ X) :=
  Quotient.lift (Quotient.mk _) (by
    intro x y hxy
    apply Quotient.sound
    obtain ⟨δ, hδ⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hxy)
    exact MulAction.orbitRel_apply.mpr
      (MulAction.mem_orbit_iff.mpr ⟨⟨δ.val, h δ.property⟩, hδ⟩))

@[simp] theorem orbitCoarsening_mk (Δ Γ : Subgroup G) (h : Δ ≤ Γ) (x : X) :
    orbitCoarsening (X := X) Δ Γ h (Quotient.mk _ x) = Quotient.mk _ x := rfl

def subsetOrbitMap (S Γ : Subgroup G) (h : S ≤ Γ) (U : Set X) :
    Quotient (Setoid.comap (Subtype.val : U → X) (MulAction.orbitRel S X)) →
      Quotient (MulAction.orbitRel Γ X) :=
  Quotient.lift (fun x => Quotient.mk _ x.val) (by
    intro x y hxy
    apply Quotient.sound
    obtain ⟨s, hs⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hxy)
    exact MulAction.orbitRel_apply.mpr
      (MulAction.mem_orbit_iff.mpr ⟨⟨s.val, h s.property⟩, hs⟩))

@[simp] theorem subsetOrbitMap_mk (S Γ : Subgroup G) (h : S ≤ Γ) (U : Set X) (x : U) :
    subsetOrbitMap S Γ h U (Quotient.mk _ x) = Quotient.mk _ x.val := rfl

end ReductionTransfer

end DedekindZetaZeroFree.KPFiniteAdelicCuspEnds

end

end

end

-- Begin source: DedekindZetaZeroFree.Geometry.Cusps.FundamentalDomains.ExactRectangles
section






section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Pointwise

namespace DedekindZetaZeroFree.KPMeanZeroWeightedEnergy.GapCoercivity.CrossSection.OrbitMultiplicity

theorem sum_restrict_of_constant_multiplicity
    {X I : Type*} [MeasurableSpace X] [Countable I]
    (ν : Measure X) (s : Set X) (T : I → Set X)
    (hT : ∀ i, MeasurableSet (T i)) (c : ℝ≥0∞)
    (hc : ∀ᵐ x ∂ν.restrict s, (∑' i, (T i).indicator (fun _ => (1 : ℝ≥0∞)) x) = c) :
    (Measure.sum fun i => ν.restrict (T i ∩ s)) = c • ν.restrict s := by
  calc
    (Measure.sum fun i => ν.restrict (T i ∩ s)) =
        Measure.sum (fun i => (ν.restrict s).withDensity
          ((T i).indicator (fun _ => (1 : ℝ≥0∞)))) := by
      congr 1
      funext i
      rw [withDensity_indicator (hT i), withDensity_const, one_smul,
        Measure.restrict_restrict (hT i)]
    _ = (ν.restrict s).withDensity
        (fun x => ∑' i, (T i).indicator (fun _ => (1 : ℝ≥0∞)) x) := by
      rw [← withDensity_tsum (fun i => measurable_const.indicator (hT i))]
      congr 1
      funext x
      exact ENNReal.tsum_apply
    _ = (ν.restrict s).withDensity (fun _ => c) := withDensity_congr_ae hc
    _ = c • ν.restrict s := withDensity_const c

theorem integral_comparison
    {H X : Type*} [Group H] [Countable H] [MeasurableSpace X]
    [MulAction H X] [MeasurableConstSMul H X]
    (ν : Measure X) [SMulInvariantMeasure H X ν]
    {s t : Set X} (hs : IsFundamentalDomain H s ν)
    (ht : MeasurableSet t) (c : ℝ≥0∞) (hctop : c ≠ ⊤)
    (hcount : ∀ᵐ x ∂ν.restrict s,
      (∑' g : H, (g • t).indicator (fun _ => (1 : ℝ≥0∞)) x) = c)
    (f : X → ℝ) (hinv : ∀ (g : H) (x : X), f (g • x) = f x)
    (hfs : IntegrableOn f s ν) (hft : IntegrableOn f t ν) :
    (∫ x in t, f x ∂ν) = c.toReal * ∫ x in s, f x ∂ν := by
  have hm : (Measure.sum fun g : H => ν.restrict (g • t ∩ s)) =
      c • ν.restrict s :=
    sum_restrict_of_constant_multiplicity ν s (fun g : H => g • t)
      (fun g => ht.const_smul g) c hcount
  have hi : Integrable f (Measure.sum fun g : H => ν.restrict (g • t ∩ s)) := by
    rw [hm]
    exact hfs.smul_measure hctop
  calc
    (∫ x in t, f x ∂ν) = ∑' g : H, ∫ x in g • t ∩ s, f x ∂ν := by
      rw [hs.setIntegral_eq_tsum' hft]
      simp only [hinv]
    _ = ∫ x, f x ∂(Measure.sum fun g : H => ν.restrict (g • t ∩ s)) :=
      (integral_sum_measure hi).symm
    _ = c.toReal * ∫ x in s, f x ∂ν := by
      rw [hm, integral_smul_measure, smul_eq_mul]

theorem integral_eq_zero
    {H X : Type*} [Group H] [Countable H] [MeasurableSpace X]
    [MulAction H X] [MeasurableConstSMul H X]
    (ν : Measure X) [SMulInvariantMeasure H X ν]
    {s t : Set X} (hs : IsFundamentalDomain H s ν)
    (ht : MeasurableSet t) (c : ℝ≥0∞) (hc0 : c ≠ 0) (hctop : c ≠ ⊤)
    (hcount : ∀ᵐ x ∂ν.restrict s,
      (∑' g : H, (g • t).indicator (fun _ => (1 : ℝ≥0∞)) x) = c)
    (f : X → ℝ) (hinv : ∀ (g : H) (x : X), f (g • x) = f x)
    (hfs : IntegrableOn f s ν) (hft : IntegrableOn f t ν)
    (hzero : (∫ x in t, f x ∂ν) = 0) :
    (∫ x in s, f x ∂ν) = 0 := by
  have heq := integral_comparison ν hs ht c hctop hcount f hinv hfs hft
  rw [hzero] at heq
  exact (mul_eq_zero.mp heq.symm).resolve_left (ENNReal.toReal_ne_zero.mpr ⟨hc0, hctop⟩)

end DedekindZetaZeroFree.KPMeanZeroWeightedEnergy.GapCoercivity.CrossSection.OrbitMultiplicity

end

end

section

noncomputable section
open MeasureTheory
open scoped Classical ENNReal Pointwise
namespace DedekindZetaZeroFree.KPMeanZeroWeightedEnergy.GapCoercivity.CrossSection
variable {F : Type} [Field F] [NumberField F]
 {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
 {S : Subgroup (KPCuspArithmetic.PGL2 F)} {D : KPCuspCharts.ParabolicData F S}

private theorem actual_translation_action
    (G : KPCuspCharts.ChartOutput F hF S D)
    (l : D.L) (x : KPCuspCharts.Cross F) :
    G.crossAction (D.inclusion (Multiplicative.ofAdd l)) x =
      (x.1 + KPCuspCharts.embedding F l.val, x.2) := by
  let s := D.inclusion (Multiplicative.ofAdd l)
  obtain ⟨A, hA, hc⟩ := D.upper s.val s.property
  have h := G.actual_action s A hA hc (x, 0)
  rw [G.unipotent_action l (x, 0)] at h
  have hp := (KPCuspCharts.toArchHomeomorph F G.positive_dimension).injective h
  rw [G.crossAction_formula s A hA hc]
  exact (congrArg Prod.fst hp).symm

theorem existsUnique_ratio_horizontal_representative
    (G : KPCuspCharts.ChartOutput F hF S D)
    (A : Set (KPCuspCharts.Horizontal F))
    (hA : ∀ y : KPCuspCharts.Horizontal F, ∃! l : D.L,
      y + KPCuspCharts.embedding F l.val ∈ A)
    (u : D.E) (x : KPCuspCharts.Cross F) :
    ∃! s : S, D.ratio s = u ∧ (G.crossAction s x).1 ∈ A := by
  obtain ⟨t, ht⟩ := D.surjective u
  obtain ⟨l, hl, hlu⟩ := hA (G.crossAction t x).1
  refine ⟨D.inclusion (Multiplicative.ofAdd l) * t, ?_, ?_⟩
  · constructor
    · have hk : D.ratio (D.inclusion (Multiplicative.ofAdd l)) = 1 := by
        apply MonoidHom.mem_ker.mp
        rw [← D.exact]
        exact ⟨_, rfl⟩
      simp [hk, ht]
    · rw [map_mul, Homeomorph.mul_apply, actual_translation_action]
      exact hl
  · intro s hs
    have hk : s * t⁻¹ ∈ D.ratio.ker := by
      simp [MonoidHom.mem_ker, hs.1, ht]
    rw [← D.exact] at hk
    obtain ⟨m, hm⟩ := hk
    have hsform : s = D.inclusion m * t := by
      rw [hm, inv_mul_cancel_right]
    have he : Multiplicative.toAdd m = l := by
      apply hlu
      have hh := hs.2
      rw [hsform, map_mul, Homeomorph.mul_apply] at hh
      change (G.crossAction (D.inclusion (Multiplicative.ofAdd (Multiplicative.toAdd m)))
        (G.crossAction t x)).1 ∈ A at hh
      rw [actual_translation_action] at hh
      exact hh
    rw [hsform]
    congr 1
    exact congrArg D.inclusion (congrArg Multiplicative.ofAdd he)

theorem crossAction_shape (G : KPCuspCharts.ChartOutput F hF S D)
    (s : S) (x : KPCuspCharts.Cross F) :
    (G.crossAction s x).2 = x.2 +
      KPCuspLogShape.logarithm F hF D.E D.integralUnits (Additive.ofMul (D.ratio s)) := by
  obtain ⟨A, hA, hc⟩ := D.upper s.val s.property
  rw [G.crossAction_formula s A hA hc]
  rfl

def orbitRatioEquiv (G : KPCuspCharts.ChartOutput F hF S D)
 (A : Set (KPCuspCharts.Horizontal F))
 (hA : ∀ y : KPCuspCharts.Horizontal F, ∃! l : D.L,
   y + KPCuspCharts.embedding F l.val ∈ A)
 (B : Set (KPCuspCharts.Shape F)) (x : KPCuspCharts.Cross F) :
 {s : S // G.crossAction s x ∈ A ×ˢ B} ≃
 {u : D.E // x.2 + KPCuspLogShape.logarithm F hF D.E D.integralUnits (Additive.ofMul u) ∈ B} := by
 let P := fun u : D.E => existsUnique_ratio_horizontal_representative G A hA u x
 refine {
   toFun := fun s => ⟨D.ratio s.val, ?_⟩
   invFun := fun u => ⟨(P u.val).choose, ?_⟩
   left_inv := ?_
   right_inv := ?_ }
 · rw [← crossAction_shape G s.val x]
   exact s.property.2
 · constructor
   · exact (P u.val).choose_spec.1.2
   · rw [crossAction_shape, (P u.val).choose_spec.1.1]
     exact u.property
 · intro s
   apply Subtype.ext
   exact ((P (D.ratio s.val)).choose_spec.2 s.val ⟨rfl, s.property.1⟩).symm
 · intro u
   apply Subtype.ext
   exact (P u.val).choose_spec.1.1

def shapeUnitEquivKernel
 (B : Set (KPCuspCharts.Shape F))
 (hB : ∀ b : KPCuspCharts.Shape F, ∃! v : KPCuspLogShape.logLattice F hF D.E D.integralUnits,
   b + v.val ∈ B)
 (b : KPCuspCharts.Shape F) :
 {u : D.E // b + KPCuspLogShape.logarithm F hF D.E D.integralUnits (Additive.ofMul u) ∈ B} ≃
 KPCuspCharts.kernelUnits F hF D.E D.integralUnits := by
 let L := KPCuspLogShape.logarithm F hF D.E D.integralUnits
 let v := (hB b).choose
 have hv := (hB b).choose_spec.1
 have hvu := (hB b).choose_spec.2
 let w := v.property.choose
 have hw := v.property.choose_spec
 let t : D.E := Additive.toMul w
 have ht : L (Additive.ofMul t) = v.val := hw
 refine {
   toFun := fun u => ⟨u.val * t⁻¹, ?_⟩
   invFun := fun k => ⟨k.val * t, ?_⟩
   left_inv := ?_
   right_inv := ?_ }
 · change L (Additive.ofMul (u.val * t⁻¹)) = 0
   have hu : L (Additive.ofMul u.val) = v.val := by
     have hmem : L (Additive.ofMul u.val) ∈ KPCuspLogShape.logLattice F hF D.E D.integralUnits :=
       ⟨_, rfl⟩
     exact congrArg Subtype.val (hvu ⟨_, hmem⟩ u.property)
   change L (Additive.ofMul u.val - Additive.ofMul t) = 0
   rw [map_sub, hu, ht, sub_self]
 · change b + L (Additive.ofMul (k.val * t)) ∈ B
   change b + L (Additive.ofMul k.val + Additive.ofMul t) ∈ B
   rw [map_add, show L (Additive.ofMul k.val) = 0 from k.property, zero_add, ht]
   exact hv
 · intro u
   apply Subtype.ext
   exact inv_mul_cancel_right _ _
 · intro k
   apply Subtype.ext
   exact mul_inv_cancel_right _ _

theorem rectangle_orbit_multiplicity (G : KPCuspCharts.ChartOutput F hF S D)
 (A : Set (KPCuspCharts.Horizontal F))
 (hA : ∀ y : KPCuspCharts.Horizontal F, ∃! l : D.L,
   y + KPCuspCharts.embedding F l.val ∈ A)
 (B : Set (KPCuspCharts.Shape F))
 (hB : ∀ b : KPCuspCharts.Shape F, ∃! v : KPCuspLogShape.logLattice F hF D.E D.integralUnits,
   b + v.val ∈ B)
 (x : KPCuspCharts.Cross F) :
 letI := KPCuspCharts.homeomorphAction G.crossAction
 (∑' g : S, (g • (A ×ˢ B)).indicator (fun _ => (1 : ℝ≥0∞)) x) =
   (ENat.card (KPCuspCharts.kernelUnits F hF D.E D.integralUnits) : ℝ≥0∞) := by
 letI := KPCuspCharts.homeomorphAction G.crossAction
 let T : Set S := {s | G.crossAction s x ∈ A ×ˢ B}
 have hi : (∑' g : S, (g • (A ×ˢ B)).indicator (fun _ => (1 : ℝ≥0∞)) x) =
     ∑' s : S, T.indicator (fun _ => (1 : ℝ≥0∞)) s := by
   rw [← (Equiv.inv S).tsum_eq]
   apply tsum_congr
   intro s
   have hm : x ∈ s⁻¹ • (A ×ˢ B) ↔ s • x ∈ A ×ˢ B := Set.mem_inv_smul_set_iff
   simp only [Set.indicator, Equiv.inv_apply]
   have hm' : x ∈ s⁻¹ • (A ×ˢ B) ↔ s ∈ T := hm
   rw [hm']
   split <;> simp_all
 rw [hi, ← tsum_subtype]
 let e := (orbitRatioEquiv G A hA B x).trans (shapeUnitEquivKernel B hB x.2)
 change (∑' _ : T, (1 : ℝ≥0∞)) = _
 rw [ENNReal.tsum_one]
 exact congrArg (fun n : ℕ∞ => (n : ℝ≥0∞)) (ENat.card_congr e)

end DedekindZetaZeroFree.KPMeanZeroWeightedEnergy.GapCoercivity.CrossSection

end

end

section
noncomputable section
open MeasureTheory
open scoped Classical
namespace DedekindZetaZeroFree.KPMeanZeroWeightedEnergy.GapCoercivity.CrossSection

theorem lattice_exact_domain {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  (L : Submodule ℤ X) [DiscreteTopology L] [IsZLattice ℝ L] :
  ∃ A : Set X, MeasurableSet A ∧ Bornology.IsBounded A ∧
    ∀ x : X, ∃! l : L, x + l.val ∈ A := by
  let b := (Module.Free.chooseBasis ℤ L).ofZLatticeBasis ℝ
  have hb : Submodule.span ℤ (Set.range b) = L :=
    (Module.Free.chooseBasis ℤ L).ofZLatticeBasis_span ℝ
  refine ⟨ZSpan.fundamentalDomain b, ZSpan.fundamentalDomain_measurableSet b,
    ZSpan.fundamentalDomain_isBounded b, ?_⟩
  intro x
  have h := ZSpan.exist_unique_vadd_mem_fundamentalDomain b x
  rw [hb] at h
  simpa only [Submodule.vadd_def, vadd_eq_add, add_comm] using h

variable {F : Type} [Field F] [NumberField F]
 {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
 {S : Subgroup (KPCuspArithmetic.PGL2 F)} {D : KPCuspCharts.ParabolicData F S}

theorem actual_exact_comparison_rectangle (G : KPCuspCharts.ChartOutput F hF S D) :
 ∃ A : Set (KPCuspCharts.Horizontal F), ∃ B : Set (KPCuspCharts.Shape F),
 MeasurableSet A ∧ Bornology.IsBounded A ∧ MeasurableSet B ∧ Bornology.IsBounded B ∧
 (∀ y : KPCuspCharts.Horizontal F, ∃! l : D.L,
   y + KPCuspCharts.embedding F l.val ∈ A) ∧
 (∀ b : KPCuspCharts.Shape F, ∃! v : KPCuspLogShape.logLattice F hF D.E D.integralUnits,
   b + v.val ∈ B) := by
 obtain ⟨hd, hl⟩ := G.lattice
 letI := hd
 letI := hl
 obtain ⟨A, hAm, hAb, hA⟩ := lattice_exact_domain
   (KPCuspCharts.translationLattice F D.L).toIntSubmodule
 obtain ⟨hld, hll⟩ := (kp_cusp_log_unit_shape F hF D.E D.integralUnits D.unitIndex).1
 letI := hld
 letI := hll
 obtain ⟨B, hBm, hBb, hB⟩ := lattice_exact_domain
   (KPCuspLogShape.logLattice F hF D.E D.integralUnits)
 refine ⟨A, B, hAm, hAb, hBm, hBb, ?_, hB⟩
 have hinj : Function.Injective (KPCuspCharts.embedding F) := by
   intro a b hab
   have h0 := congrFun hab ⟨0, G.positive_dimension⟩
   exact (KPCusp.complexPlace F ⟨0, G.positive_dimension⟩).embedding.injective h0
 intro y
 obtain ⟨z, hz, hzu⟩ := hA y
 obtain ⟨a, ha, haz⟩ := z.property
 refine ⟨⟨a, ha⟩, ?_, ?_⟩
 · simpa only [haz] using hz
 · intro l hl
   have he : KPCuspCharts.embedding F l.val = z.val :=
     congrArg Subtype.val (hzu ⟨_, ⟨l.val, l.property, rfl⟩⟩ hl)
   apply Subtype.ext
   exact hinj (he.trans haz.symm)
end DedekindZetaZeroFree.KPMeanZeroWeightedEnergy.GapCoercivity.CrossSection

end

end

end
