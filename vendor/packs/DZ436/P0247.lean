-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import Mathlib
public import DZ436.P0240
public import DZ436.P0228
public import DZ436.P0219
public import DZ436.P0125
public import DZ436.P0239
public import DZ436.P0230
public import DZ436.P0238

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Arithmetic.LocalFields.FilteredCubicCharacterCounts
section






namespace DedekindZetaZeroFree
namespace CubicCharacters

abbrev Mu3 := rootsOfUnity 3 ℂ

abbrev Character (U : Type*) [CommGroup U] [TopologicalSpace U] := U →ₜ* Mu3

def cubes (U : Type*) [CommGroup U] : Subgroup U :=
  (powMonoidHom (α := U) 3).range

noncomputable def levelIndex {U : Type*} [CommGroup U] (V : ℕ → Subgroup U) (j : ℕ) : ℕ :=
  (cubes U ⊔ V j).index

noncomputable def conductor {U : Type*} [CommGroup U] [TopologicalSpace U]
    (V : ℕ → Subgroup U) (χ : Character U) : ℕ :=
  sInf {j | V j ≤ χ.toMonoidHom.ker}

private lemma cube (z : Mu3) : z ^ 3 = 1 := by
  apply Subtype.ext
  exact (mem_rootsOfUnity 3 _).mp z.property

private lemma homCard (Q : Type*) [CommGroup Q] [Finite Q]
    (hp : ∀ q : Q, q ^ 3 = 1) : Nat.card (Q →* Mu3) = Nat.card Q := by
  let e : (Q →* Mu3) ≃ (Q →* ℂˣ) :=
    { toFun := fun f => (rootsOfUnity 3 ℂ).subtype.comp f
      invFun := fun f => f.codRestrict (rootsOfUnity 3 ℂ) (fun q => by
        rw [mem_rootsOfUnity, ← map_pow, hp, map_one])
      left_inv := fun f => by ext q; rfl
      right_inv := fun f => by ext q; rfl }
  letI : HasEnoughRootsOfUnity ℂ (Monoid.exponent Q) :=
    HasEnoughRootsOfUnity.of_dvd ℂ (Monoid.exponent_dvd_of_forall_pow_eq_one hp)
  exact (Nat.card_congr e).trans (CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity Q ℂ)

lemma killsCube {U : Type*} [CommGroup U] (χ : U →* Mu3) :
    cubes U ≤ χ.ker := by
  rintro x ⟨y, rfl⟩
  change χ (y ^ 3) = 1
  rw [map_pow, cube]

noncomputable def levelEquiv {U : Type*} [CommGroup U] [TopologicalSpace U]
    [IsTopologicalGroup U] (V : Subgroup U) (hopen : IsOpen (V : Set U)) :
    {χ : Character U // V ≤ χ.toMonoidHom.ker} ≃ ((U ⧸ (cubes U ⊔ V)) →* Mu3) := by
  let H := cubes U ⊔ V
  letI : DiscreteTopology (U ⧸ H) := QuotientGroup.discreteTopology
    (Subgroup.isOpen_mono le_sup_right hopen)
  exact
    { toFun := fun χ => QuotientGroup.lift H χ.val.toMonoidHom
        (sup_le (killsCube _) χ.property)
      invFun := fun f => ⟨⟨f.comp (QuotientGroup.mk' H),
        (continuous_of_discreteTopology (f := f)).comp QuotientGroup.continuous_mk⟩,
        fun x hx => by
          change f (x : U ⧸ H) = 1
          rw [(QuotientGroup.eq_one_iff x).mpr ((show V ≤ H from le_sup_right) hx), map_one]⟩
      left_inv := fun χ => by apply Subtype.ext; ext x; rfl
      right_inv := fun f => by
        apply MonoidHom.ext
        intro q
        obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective H q
        rfl }

private lemma levelCount {U : Type*} [CommGroup U] [TopologicalSpace U]
    [IsTopologicalGroup U] (V : Subgroup U) (hopen : IsOpen (V : Set U))
    [hfin : (cubes U ⊔ V).FiniteIndex] :
    Finite {χ : Character U // V ≤ χ.toMonoidHom.ker} ∧
    Nat.card {χ : Character U // V ≤ χ.toMonoidHom.ker} = (cubes U ⊔ V).index := by
  let H := cubes U ⊔ V
  have hp : ∀ q : U ⧸ H, q ^ 3 = 1 := by
    intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective H q
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr ((show cubes U ≤ H from le_sup_left) ⟨x, rfl⟩)
  letI : Finite ((U ⧸ H) →* Mu3) := Finite.of_injective
    (fun f : (U ⧸ H) →* Mu3 => (f : (U ⧸ H) → Mu3)) DFunLike.coe_injective
  exact ⟨Finite.of_equiv _ (levelEquiv V hopen).symm,
    (Nat.card_congr (levelEquiv V hopen)).trans (homCard (U ⧸ H) hp)⟩

end CubicCharacters

open CubicCharacters Filter
open scoped Topology

theorem kp_filtered_cubic_character_count
    {U : Type*} [CommGroup U] [TopologicalSpace U] [IsTopologicalGroup U] [T2Space U]
    (V : ℕ → Subgroup U)
    (hzero : V 0 = ⊤)
    (hdescending : Antitone V)
    (hopen : ∀ j, IsOpen (V j : Set U))
    (hfinite : ∀ j, (V j).FiniteIndex)
    (hbasis : ∀ W ∈ 𝓝 (1 : U), ∃ j, (V j : Set U) ⊆ W)
    (hquotientFinite : ∀ j, (cubes U ⊔ V j).FiniteIndex)
    (N : ℕ)
    (hstable : ∀ j, N ≤ j → levelIndex V j = levelIndex V N) :
    Finite (Character U) ∧
    (∀ χ : Character U, ∃ j, V j ≤ χ.toMonoidHom.ker) ∧
    (∀ χ : Character U, V (conductor V χ) ≤ χ.toMonoidHom.ker) ∧
    (∀ χ : Character U, conductor V χ ≤ N) ∧
    (∀ j, Nat.card {χ : Character U // conductor V χ ≤ j} = levelIndex V j) ∧
    (∀ j, 1 ≤ j → Nat.card {χ : Character U // conductor V χ = j} =
      levelIndex V j - levelIndex V (j - 1)) ∧
    (∀ χ : Character U, conductor V χ = 0 ↔ χ = 1) ∧
    Nat.card {χ : Character U // conductor V χ = 0} = 1 := by
  classical
  have hex : ∀ χ : Character U, ∃ j, V j ≤ χ.toMonoidHom.ker := by
    intro χ
    have ho : IsOpen (χ.toMonoidHom.ker : Set U) :=
      (isOpen_discrete {1}).preimage χ.continuous
    exact hbasis _ (ho.mem_nhds (by simp))
  have hmin : ∀ χ : Character U, V (conductor V χ) ≤ χ.toMonoidHom.ker :=
    fun χ => Nat.sInf_mem (s := {j | V j ≤ χ.toMonoidHom.ker}) (hex χ)
  have hiff : ∀ (χ : Character U) (j : ℕ),
      conductor V χ ≤ j ↔ V j ≤ χ.toMonoidHom.ker := by
    intro χ j
    exact ⟨fun h => le_trans (hdescending h) (hmin χ), fun h => Nat.sInf_le (s := {j | V j ≤ χ.toMonoidHom.ker}) h⟩
  have hcount : ∀ j, Finite {χ : Character U // conductor V χ ≤ j} ∧
      Nat.card {χ : Character U // conductor V χ ≤ j} = levelIndex V j := by
    intro j
    letI := hquotientFinite j
    let e := Equiv.subtypeEquivRight (fun χ => hiff χ j)
    have hc := levelCount (V j) (hopen j)
    letI := hc.1
    exact ⟨Finite.of_equiv _ e.symm, (Nat.card_congr e).trans hc.2⟩
  have hbound : ∀ χ : Character U, conductor V χ ≤ N := by
    intro χ
    let k := max N (conductor V χ)
    letI := (hcount k).1
    letI := (hcount N).1
    let f : {χ : Character U // conductor V χ ≤ N} →
        {χ : Character U // conductor V χ ≤ k} :=
      fun χ => ⟨χ.val, le_trans χ.property (le_max_left _ _)⟩
    have hf : Function.Bijective f :=
      (Nat.bijective_iff_injective_and_card f).mpr
        ⟨fun a b h => Subtype.ext (congrArg
            (fun c : {χ : Character U // conductor V χ ≤ k} => c.val) h),
          (hcount N).2.trans ((hstable k (le_max_left _ _)).symm.trans (hcount k).2.symm)⟩
    obtain ⟨ψ, hψ⟩ := hf.2 ⟨χ, le_max_right _ _⟩
    have he : ψ.val = χ := congrArg Subtype.val hψ
    simpa [he] using ψ.property
  letI := (hcount N).1
  letI : Finite (Character U) := Finite.of_injective
    (fun χ : Character U => (⟨χ, hbound χ⟩ : {χ : Character U // conductor V χ ≤ N}))
    (fun a b h => congrArg Subtype.val h)
  have hdiff : ∀ j, 1 ≤ j → Nat.card {χ : Character U // conductor V χ = j} =
      levelIndex V j - levelIndex V (j - 1) := by
    intro j hj
    have hs : {χ : Character U | conductor V χ = j} =
        {χ | conductor V χ ≤ j} \ {χ | conductor V χ ≤ j - 1} := by
      ext χ
      simp only [Set.mem_setOf_eq, Set.mem_diff]
      omega
    change ({χ : Character U | conductor V χ = j}).ncard = _
    rw [hs, Set.ncard_sdiff]
    · exact congrArg₂ (· - ·) (hcount j).2 (hcount (j - 1)).2
    · intro χ hχ
      exact le_trans hχ (Nat.sub_le _ _)
  have hzerochar : ∀ χ : Character U, conductor V χ = 0 ↔ χ = 1 := by
    intro χ
    rw [← Nat.le_zero, hiff, hzero]
    constructor
    · intro h
      apply ContinuousMonoidHom.ext
      intro x
      exact h (show x ∈ (⊤ : Subgroup U) from trivial)
    · rintro rfl
      intro x hx
      rfl
  have hzcard : Nat.card {χ : Character U // conductor V χ = 0} = 1 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight hzerochar)]
    simp
  exact ⟨inferInstance, hex, hmin, hbound, fun j => (hcount j).2,
    hdiff, hzerochar, hzcard⟩

end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Torus.LocalCubicHeisenbergPairing
section








namespace DedekindZetaZeroFree.KPLocalTorus

open scoped Valued
open ValuativeRel

abbrev CubeClasses (K : Type*) [CommGroup K] := K ⧸ CubicCharacters.cubes K

noncomputable def inverseThreeModule (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] : ℕ :=
  (Nat.card 𝓀[K]) ^ (IsDiscreteValuationRing.addVal 𝒪[K] (3 : 𝒪[K])).toNat

theorem finite_cubeClasses (K : Type*) [Field K] [CharZero K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (ζ : K) (hζ : IsPrimitiveRoot ζ 3) : Finite (CubeClasses Kˣ) := by
  exact ClassFieldTheory.powerClassGroup_finite K 3 (by norm_num)

private theorem integral_root (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (ζ : K) (hζ : IsPrimitiveRoot ζ 3) :
    ∃ z : 𝒪[K], IsPrimitiveRoot z 3 := by
  have hv : valuation K ζ = 1 := by
    have hp : (valuation K ζ) ^ 3 = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
    exact (pow_eq_one_iff_of_nonneg zero_le (by decide)).mp hp
  let z : 𝒪[K] := ⟨ζ, hv.le⟩
  exact ⟨z, hζ.of_map_of_injective (f := (valuation K).integer.subtype)
    Subtype.val_injective⟩

open KPCubicUnitIndices

private theorem log_integer (K : Type*) [Field K] [CharZero K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (a : Integers K) (ha : a ≠ 0) :
    WithZero.log (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
      (valuation K (a : K))) = -((IsDiscreteValuationRing.addVal (Integers K) a).toNat : ℤ) := by
  let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
  obtain ⟨p, hp⟩ := valuation_surjective (e.symm (WithZero.exp (-1 : ℤ)))
  have hep : e (valuation K p) = WithZero.exp (-1 : ℤ) := by rw [hp, e.apply_symm_apply]
  have hpint : valuation K p ≤ 1 := by
    apply (map_le_map_iff e).mp
    rw [map_one, hep]
    change WithZero.exp (-1 : ℤ) ≤ WithZero.exp 0
    exact WithZero.exp_le_exp.mpr (by omega)
  let π : Integers K := ⟨p, hpint⟩
  have hm : IsLocalRing.maximalIdeal (Integers K) = Ideal.span {π} := by
    ext b
    change b ∈ IsLocalRing.maximalIdeal (valuation K).integer ↔ b ∈ Ideal.span {π}
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      (Valuation.integer.integers (valuation K)).isUnit_iff_valuation_eq_one,
      Ideal.mem_span_singleton, (Valuation.integer.integers (valuation K)).dvd_iff_le]
    change valuation K (b : K) ≠ 1 ↔ valuation K p ≥ valuation K (b : K)
    rw [ne_iff_lt_iff_le.mpr (show valuation K (b : K) ≤ 1 from b.property)]
    rw [← (map_lt_map_iff e (a := valuation K (b : K)) (b := 1))]
    change _ ↔ valuation K (b : K) ≤ valuation K p
    rw [← (map_le_map_iff e (a := valuation K (b : K)) (b := valuation K p)), map_one, hep]
    generalize e (valuation K (b : K)) = z
    cases z using WithZero.recZeroCoe with
    | zero => simp
    | coe z =>
      change (z : WithZero (Multiplicative ℤ)) < ↑(1 : Multiplicative ℤ) ↔
        (z : WithZero (Multiplicative ℤ)) ≤ ↑(Multiplicative.ofAdd (-1 : ℤ))
      rw [WithZero.coe_lt_coe, WithZero.coe_le_coe]
      change z.toAdd < 0 ↔ z.toAdd ≤ -1
      omega
  have hi : Irreducible π := (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mpr hm
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hi
  rw [hu, IsDiscreteValuationRing.addVal_def' u hi]
  simp only [ENat.toNat_coe]
  have hvu : valuation K ((u : Integers K) : K) = 1 :=
    (Valuation.integer.integers (valuation K)).one_of_isUnit u.isUnit
  change WithZero.log (e (valuation K
    (((u : Integers K) : K) * p^n))) = -(n : ℤ)
  rw [map_mul, map_pow, hvu, map_mul, map_pow, map_one, one_mul, hep]
  rw [← WithZero.exp_nsmul, WithZero.log_exp]
  simp [nsmul_eq_mul]

theorem card_cubeClasses (K : Type*) [Field K] [CharZero K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (ζ : K) (hζ : IsPrimitiveRoot ζ 3) :
    Nat.card (CubeClasses Kˣ) = 9 * inverseThreeModule K := by
  obtain ⟨z, hz⟩ := integral_root K ζ hζ
  have hlog := log_integer K (3 : 𝒪[K]) (by norm_num)
  have hmodule : KPCubicHaarTransport.abs K (3 : K) =
      ((inverseThreeModule K : ℕ) : ℝ)⁻¹ := by
    simp only [KPCubicHaarTransport.abs, if_neg (show (3 : K) ≠ 0 by norm_num)]
    rw [show (3 : K) = ((3 : 𝒪[K]) : K) from rfl, hlog]
    simp [inverseThreeModule, residueCard, zpow_neg, zpow_natCast]
  have hc := KPCubicHaarTransport.unit_cube_index K z hz
  rw [hmodule, div_inv_eq_mul] at hc
  have hnat : (cubeUnits K).index = 3 * inverseThreeModule K := by
    exact_mod_cast hc
  change (CubicCharacters.cubes Kˣ).index = _
  rw [CubicCharacters.cubes, KPCubicHaarTransport.field_cube_index K, hnat]
  omega

theorem inverseThreeModule_eq_one_of_tame (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (htame : (3 : 𝒪[K]) ∉ 𝓂[K]) : inverseThreeModule K = 1 := by
  have hunit : IsUnit (3 : 𝒪[K]) := by
    by_contra h
    exact htame ((IsLocalRing.mem_maximalIdeal (3 : 𝒪[K])).mpr (mem_nonunits_iff.mpr h))
  have hval : IsDiscreteValuationRing.addVal 𝒪[K] (3 : 𝒪[K]) = 0 :=
    IsDiscreteValuationRing.addVal_eq_zero_iff.mpr hunit
  simp [inverseThreeModule, hval]

theorem card_cubeClasses_tame (K : Type*) [Field K] [CharZero K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (ζ : K) (hζ : IsPrimitiveRoot ζ 3) (htame : (3 : 𝒪[K]) ∉ 𝓂[K]) :
    Nat.card (CubeClasses Kˣ) = 9 := by
  rw [card_cubeClasses K ζ hζ, inverseThreeModule_eq_one_of_tame K htame, mul_one]

end DedekindZetaZeroFree.KPLocalTorus

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.LocalFields.CubicConductorWeightedSums
section






namespace DedekindZetaZeroFree

theorem kp_cubic_conductor_geometric_sum (q r : ℕ) (hq : 2 ≤ q) :
    let t : ℝ := (q : ℝ)⁻¹
    1 + (∑ i ∈ Finset.range r, 2 * ((q : ℝ) - 1) * t ^ (i + 2)) +
      2 * t ^ (r + 1) = 1 + 2 * t := by
  dsimp
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ]
    simp only [Nat.succ_eq_add_one, pow_add, pow_one] at *
    field_simp at *
    nlinarith

theorem kp_cubic_conductor_weighted_sum (q r : ℕ) (hq : 2 ≤ q) :
    let t : ℝ := (q : ℝ)⁻¹
    (∑ i ∈ Finset.range r,
      (((q : ℝ) - 1) * (q : ℝ) ^ (2 * i) * t ^ (3 * i + 2) +
        ((q : ℝ) - 1) * (q : ℝ) ^ (2 * i + 1) * t ^ (3 * i + 3))) +
      2 * (q : ℝ) ^ (2 * r) * t ^ (3 * r + 1) = 2 / (q : ℝ) := by
  dsimp
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hp (n k : ℕ) :
      (q : ℝ) ^ n * (q : ℝ)⁻¹ ^ (n + k) = (q : ℝ)⁻¹ ^ k := by
    rw [pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hq0, one_pow, one_mul]
  have hterm (i : ℕ) :
      ((q : ℝ) - 1) * (q : ℝ) ^ (2 * i) * (q : ℝ)⁻¹ ^ (3 * i + 2) +
        ((q : ℝ) - 1) * (q : ℝ) ^ (2 * i + 1) * (q : ℝ)⁻¹ ^ (3 * i + 3) =
      2 * ((q : ℝ) - 1) * (q : ℝ)⁻¹ ^ (i + 2) := by
    rw [show 3 * i + 2 = 2 * i + (i + 2) by omega,
      show 3 * i + 3 = (2 * i + 1) + (i + 2) by omega]
    simp only [mul_assoc, hp]
    ring
  simp_rw [hterm]
  rw [show 3 * r + 1 = 2 * r + (r + 1) by omega, mul_assoc, hp]
  have h := kp_cubic_conductor_geometric_sum q r hq
  dsimp at h
  rw [div_eq_mul_inv]
  linarith

end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.LocalFields.CubicUnitCharacterConductors
section








namespace DedekindZetaZeroFree
namespace CubicUnitCharacters

open scoped ValuativeRel

noncomputable def unitFiltration (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (n : ℕ) : Subgroup (𝒪[K])ˣ :=
  if n = 0 then ⊤ else
    (Units.map (Ideal.Quotient.mk (𝓂[K] ^ n)).toMonoidHom).ker

abbrev Character (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] :=
  CubicCharacters.Character (𝒪[K])ˣ

noncomputable def residueCard (K : Type*) [Field K] [ValuativeRel K] : ℕ := Nat.card 𝓀[K]

noncomputable def conductor (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (χ : Character K) : ℕ :=
  CubicCharacters.conductor (unitFiltration K) χ

end CubicUnitCharacters

section LocalCountProof
open scoped ValuativeRel Topology
open CubicUnitCharacters
variable (K : Type*) [Field K] [CharZero K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
local instance : UniformSpace K := IsTopologicalAddGroup.rightUniformSpace K
local instance : IsUniformAddGroup K := isUniformAddGroup_of_addCommGroup
private lemma filtration_eq (j : ℕ) : unitFiltration K j = KPCubicUnitIndices.principalUnits K j := by
  unfold unitFiltration
  split_ifs with h
  · subst j
    unfold KPCubicUnitIndices.principalUnits
    symm
    apply top_unique
    intro u hu
    change Units.map _ u = 1
    rw [Units.ext_iff]
    change Ideal.Quotient.mk _ (u : 𝒪[K]) = 1
    rw [← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq]
    simp
  · rfl
private lemma filtration_mem (j : ℕ) (u : (𝒪[K])ˣ) :
    u ∈ unitFiltration K j ↔ (u : 𝒪[K]) - 1 ∈ 𝓂[K] ^ j := by
  rw [filtration_eq]
  change Units.map _ u = 1 ↔ _
  rw [Units.ext_iff]
  change Ideal.Quotient.mk _ (u : 𝒪[K]) = 1 ↔ _
  rw [← map_one (Ideal.Quotient.mk (𝓂[K] ^ j)), Ideal.Quotient.eq]
private lemma filtration_anti : Antitone (unitFiltration K) := by
  intro i j hij u hu
  rw [filtration_mem] at hu ⊢
  exact Ideal.pow_le_pow_right hij hu
private lemma filtration_open (j : ℕ) : IsOpen (unitFiltration K j : Set (𝒪[K])ˣ) := by
  have he : (unitFiltration K j : Set (𝒪[K])ˣ) =
      (fun u : (𝒪[K])ˣ => (u : 𝒪[K]) - 1) ⁻¹' ((𝓂[K] ^ j : Ideal (𝒪[K])) : Set (𝒪[K])) := by
    ext u
    exact filtration_mem K j u
  rw [he]
  exact (IsLocalRing.isOpen_maximalIdeal_pow (𝒪[K]) j).preimage (by fun_prop)
private lemma filtration_basis : ∀ W ∈ 𝓝 (1 : (𝒪[K])ˣ),
    ∃ j, (unitFiltration K j : Set (𝒪[K])ˣ) ⊆ W := by
  intro W hW
  have hi : (⋂ j, (unitFiltration K j : Set (𝒪[K])ˣ)) ⊆ {1} := by
    intro u hu
    have hm : (u : 𝒪[K]) - 1 ∈ ⨅ j : ℕ, 𝓂[K] ^ j := by
      simp only [Submodule.mem_iInf]
      intro j
      exact (filtration_mem K j u).mp (Set.mem_iInter.mp hu j)
    rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ Ideal.IsPrime.ne_top'] at hm
    apply Units.ext
    simpa only [Ideal.mem_bot, sub_eq_zero, Units.val_one] using hm
  exact exists_subset_nhds_of_compactSpace (filtration_anti K).directed_ge
    (fun j => (unitFiltration K j).isClosed_of_isOpen (filtration_open K j)) (by
      apply mem_nhdsSet_iff_forall.mpr
      intro x hx
      have : x = 1 := Set.mem_singleton_iff.mp (hi hx)
      simpa [this] using hW)
private lemma filtration_finite (j : ℕ) : (unitFiltration K j).FiniteIndex := by
  letI := (unitFiltration K j).quotient_finite_of_isOpen (filtration_open K j)
  exact Subgroup.finiteIndex_of_finite_quotient
private lemma root_lift (ζ : K) (hζ : IsPrimitiveRoot ζ 3) :
    ∃ z : KPCubicUnitIndices.Integers K, IsPrimitiveRoot z 3 := by
  have hv : (ValuativeRel.valuation K) ζ = 1 := by
    have hp := congrArg (ValuativeRel.valuation K) hζ.pow_eq_one
    rw [map_pow, map_one] at hp
    exact (pow_eq_one_iff_of_nonneg zero_le (by decide : 3 ≠ 0)).mp hp
  let z : KPCubicUnitIndices.Integers K := ⟨ζ, hv.le⟩
  exact ⟨z, hζ.of_map_of_injective (f := (KPCubicUnitIndices.Integers K).subtype)
    Subtype.val_injective⟩
private lemma local_counts (ζ : K) (hζ : IsPrimitiveRoot ζ 3) :
    ∃ r : ℕ, 2 ≤ residueCard K ∧
      Finite (Character K) ∧
      (∀ χ : Character K, ∃ j, unitFiltration K j ≤ χ.toMonoidHom.ker) ∧
      (∀ χ : Character K, unitFiltration K (conductor K χ) ≤ χ.toMonoidHom.ker) ∧
      (∀ χ : Character K, conductor K χ ≤ 3 * r + 1) ∧
      (∀ j, 1 ≤ j → Nat.card {χ : Character K // conductor K χ = j} =
        CubicCharacters.levelIndex (unitFiltration K) j -
          CubicCharacters.levelIndex (unitFiltration K) (j - 1)) ∧
      (∀ χ : Character K, conductor K χ = 0 ↔ χ = 1) ∧
      Nat.card {χ : Character K // conductor K χ = 0} = 1 ∧
      CubicCharacters.levelIndex (unitFiltration K) 0 = 1 ∧
      (∀ j, 1 ≤ j → j ≤ 3*r → CubicCharacters.levelIndex (unitFiltration K) j =
        residueCard K ^ (j - (j + 2) / 3)) ∧
      (∀ j, 3*r < j → CubicCharacters.levelIndex (unitFiltration K) j =
        3 * residueCard K ^ (2*r)) := by
  obtain ⟨z, hz⟩ := root_lift K ζ hζ
  have he (j : ℕ) : CubicCharacters.levelIndex (unitFiltration K) j =
      KPCubicUnitIndices.truncatedIndex K j := by
    simp only [CubicCharacters.levelIndex, KPCubicUnitIndices.truncatedIndex,
      CubicCharacters.cubes, KPCubicUnitIndices.cubeUnits, filtration_eq]
  have hi := kp_cubic_unit_truncated_indices K z hz
  dsimp only at hi
  have hq : KPCubicUnitIndices.residueCard K = residueCard K := rfl
  have hf := kp_filtered_cubic_character_count (unitFiltration K)
    (by simp [unitFiltration]) (filtration_anti K) (filtration_open K)
    (filtration_finite K) (filtration_basis K)
    (fun j => by
      letI := filtration_finite K j
      exact Subgroup.finiteIndex_of_le le_sup_right)
    (3 * KPCubicUnitIndices.rootDepth K z + 1)
    (by simpa only [he] using kp_cubic_unit_truncated_indices_stable K z hz)
  refine ⟨KPCubicUnitIndices.rootDepth K z, ?_, hf.1, hf.2.1, hf.2.2.1,
    hf.2.2.2.1, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2.1,
    hf.2.2.2.2.2.2.2, ?_, ?_, ?_⟩
  · simpa only [hq] using hi.1
  · simpa only [he] using hi.2.1
  · simpa only [he, hq] using hi.2.2.1
  · simpa only [he, hq] using hi.2.2.2
private lemma sum_by_conductor {X : Type*} [Finite X] (c : X → ℕ) (N : ℕ)
    (hb : ∀ x, c x ≤ N) (t : ℝ) :
    (∑ᶠ x : X, t ^ c x) = ∑ j ∈ Finset.range (N + 1),
      (Nat.card {x : X // c x = j} : ℝ) * t ^ j := by
  classical
  letI := Fintype.ofFinite X
  rw [finsum_eq_sum_of_fintype,
    ← Finset.sum_fiberwise_of_maps_to (g := c) (t := Finset.range (N + 1))
      (fun x _ => Finset.mem_range.mpr (by have := hb x; omega))]
  apply Finset.sum_congr rfl
  intro j hj
  have he : ∑ x ∈ Finset.univ.filter (fun x : X => c x = j), t ^ c x =
      ∑ x ∈ Finset.univ.filter (fun x : X => c x = j), t ^ j := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [(Finset.mem_filter.mp hx).2]
  rw [he, Finset.sum_const, nsmul_eq_mul, Nat.card_eq_fintype_card,
    Fintype.card_subtype]
private lemma sum_triples (g : ℕ → ℝ) (r : ℕ) :
    (∑ j ∈ Finset.range (3*r), g (j+1)) =
      ∑ i ∈ Finset.range r, (g (3*i+1) + g (3*i+2) + g (3*i+3)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show 3 * (r+1) = 3*r+3 by omega, Finset.sum_range_add, ih,
      Finset.sum_range_succ]
    simp [Finset.sum_range_succ, Nat.add_assoc]
private lemma sum_from_indices {X : Type*} [Finite X] (c : X → ℕ) (q r : ℕ)
    (hq : 2 ≤ q) (A : ℕ → ℕ)
    (hb : ∀ x, c x ≤ 3*r+1)
    (hzero : Nat.card {x : X // c x = 0} = 1)
    (hd : ∀ j, 1 ≤ j → Nat.card {x : X // c x = j} = A j - A (j-1))
    (ha0 : A 0 = 1)
    (has : ∀ j, 1 ≤ j → j ≤ 3*r → A j = q ^ (j-(j+2)/3))
    (hat : ∀ j, 3*r < j → A j = 3*q^(2*r)) :
    (∑ᶠ x : X, ((q : ℝ)⁻¹) ^ c x) = 1 + 2 * (q : ℝ)⁻¹ := by
  classical
  have hs (j : ℕ) (hj : j ≤ 3*r) : A j = q ^ (j-(j+2)/3) := by
    by_cases hz : j = 0
    · subst j; simp [ha0]
    · exact has j (by omega) hj
  have h1 (i : ℕ) (hi : i < r) : Nat.card {x : X // c x = 3*i+1} = 0 := by
    rw [hd _ (by omega), hs _ (by omega), hs _ (by omega)]
    rw [show 3*i+1-(3*i+1+2)/3 = 2*i by omega,
      show (3*i+1-1)-((3*i+1-1)+2)/3 = 2*i by omega, Nat.sub_self]
  have h2 (i : ℕ) (hi : i < r) : Nat.card {x : X // c x = 3*i+2} =
      (q-1)*q^(2*i) := by
    rw [hd _ (by omega), hs _ (by omega), hs _ (by omega)]
    rw [show 3*i+2-(3*i+2+2)/3 = 2*i+1 by omega,
      show (3*i+2-1)-((3*i+2-1)+2)/3 = 2*i by omega,
      pow_succ]
    simpa only [Nat.sub_mul, Nat.one_mul, mul_comm]
  have h3 (i : ℕ) (hi : i < r) : Nat.card {x : X // c x = 3*i+3} =
      (q-1)*q^(2*i+1) := by
    rw [hd _ (by omega), hs _ (by omega), hs _ (by omega)]
    rw [show 3*i+3-(3*i+3+2)/3 = (2*i+1)+1 by omega,
      show (3*i+3-1)-((3*i+3-1)+2)/3 = 2*i+1 by omega,
      pow_succ]
    simpa only [Nat.sub_mul, Nat.one_mul, mul_comm]
  have ht : Nat.card {x : X // c x = 3*r+1} = 2*q^(2*r) := by
    rw [hd _ (by omega), hat _ (by omega), hs _ (by omega)]
    rw [show (3*r+1-1)-((3*r+1-1)+2)/3 = 2*r by omega]
    omega
  rw [sum_by_conductor c (3*r+1) hb, Finset.sum_range_succ,
    Finset.sum_range_succ', hzero, ht]
  simp only [Nat.cast_one, pow_zero, mul_one, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
  rw [sum_triples (fun j => (Nat.card {x : X // c x = j} : ℝ) * (q : ℝ)⁻¹ ^ j) r]
  have hg : (∑ i ∈ Finset.range r,
      ((Nat.card {x : X // c x = 3*i+1} : ℝ) * (q : ℝ)⁻¹ ^ (3*i+1) +
       (Nat.card {x : X // c x = 3*i+2} : ℝ) * (q : ℝ)⁻¹ ^ (3*i+2) +
       (Nat.card {x : X // c x = 3*i+3} : ℝ) * (q : ℝ)⁻¹ ^ (3*i+3))) =
      ∑ i ∈ Finset.range r,
        (((q : ℝ)-1)*(q : ℝ)^(2*i)*(q : ℝ)⁻¹^(3*i+2) +
          ((q : ℝ)-1)*(q : ℝ)^(2*i+1)*(q : ℝ)⁻¹^(3*i+3)) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [h1 i (Finset.mem_range.mp hi), h2 i (Finset.mem_range.mp hi),
      h3 i (Finset.mem_range.mp hi)]
    simp [Nat.cast_sub (show 1 ≤ q by omega), mul_assoc]
  rw [hg]
  have hw := kp_cubic_conductor_weighted_sum q r hq
  dsimp at hw
  rw [div_eq_mul_inv] at hw
  linarith
end LocalCountProof

open scoped ValuativeRel
open ValuativeRel

namespace CubicUnitCharacters

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

theorem t2Space_of_isValuativeTopology [IsValuativeTopology K] [ValuativeRel.IsNontrivial K] :
    T2Space K := by
  refine IsTopologicalAddGroup.t2Space_of_zero_sep fun x hx => ?_
  refine ⟨{z : K | valuation K z < valuation K x}, ?_, by simp⟩
  rw [IsValuativeTopology.mem_nhds_iff]
  refine ⟨Units.mk0 (valuation K x) (by simpa using hx), ?_⟩
  intro z hz
  simpa using hz

theorem unitFiltration_mem_iff (j : ℕ) (u : (𝒪[K])ˣ) :
    u ∈ unitFiltration K j ↔ ((u : 𝒪[K]) - 1) ∈ 𝓂[K] ^ j := by
  by_cases hj : j = 0
  · rw [unitFiltration, if_pos hj, hj]
    simp
  · rw [unitFiltration, if_neg hj, MonoidHom.mem_ker, Units.ext_iff, Units.coe_map,
      Units.val_one]
    change (Ideal.Quotient.mk (𝓂[K] ^ j)) (u : 𝒪[K]) = 1 ↔ ((u : 𝒪[K]) - 1) ∈ 𝓂[K] ^ j
    rw [← map_one (Ideal.Quotient.mk (𝓂[K] ^ j)), Ideal.Quotient.mk_eq_mk_iff_sub_mem]

theorem unitFiltration_antitone : Antitone (unitFiltration K) := by
  intro a b hab u hu
  rw [unitFiltration_mem_iff K] at hu ⊢
  exact Ideal.pow_le_pow_right hab hu

theorem isOpen_unitFiltration (j : ℕ) : IsOpen (unitFiltration K j : Set (𝒪[K])ˣ) := by
  haveI : T2Space K := t2Space_of_isValuativeTopology K
  haveI : T2Space 𝒪[K] := inferInstance
  have hopen : IsOpen (((𝓂[K] ^ j : Ideal 𝒪[K]) : Set 𝒪[K])) :=
    IsLocalRing.isOpen_maximalIdeal_pow 𝒪[K] j
  have hcont : Continuous fun x : 𝒪[K] => x - 1 := continuous_id.sub continuous_const
  have hset : (unitFiltration K j : Set (𝒪[K])ˣ) =
      Units.val ⁻¹' ((fun x : 𝒪[K] => x - 1) ⁻¹' ((𝓂[K] ^ j : Ideal 𝒪[K]) : Set 𝒪[K])) := by
    ext u
    rw [Set.mem_preimage, Set.mem_preimage]
    exact unitFiltration_mem_iff K j u
  rw [hset]
  exact (hopen.preimage hcont).preimage Units.continuous_val

end CubicUnitCharacters

theorem kp_local_unramified_character_count
    (K : Type*) [Field K] [CharZero K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (ζ : K) (hζ : IsPrimitiveRoot ζ 3) :
    Finite (CubicUnitCharacters.Character K) ∧
    (∀ χ : CubicUnitCharacters.Character K,
      ∃ n, CubicUnitCharacters.unitFiltration K n ≤ χ.toMonoidHom.ker) ∧
    (∀ χ : CubicUnitCharacters.Character K,
      CubicUnitCharacters.unitFiltration K (CubicUnitCharacters.conductor K χ) ≤
        χ.toMonoidHom.ker) ∧
    (∀ χ : CubicUnitCharacters.Character K,
      CubicUnitCharacters.conductor K χ = 0 ↔ χ = 1) ∧
    (∑ᶠ χ : CubicUnitCharacters.Character K,
      ((CubicUnitCharacters.residueCard K : ℝ)⁻¹) ^
        CubicUnitCharacters.conductor K χ) =
      1 + 2 * (CubicUnitCharacters.residueCard K : ℝ)⁻¹ := by
  classical
  letI : UniformSpace K := IsTopologicalAddGroup.rightUniformSpace K
  letI : IsUniformAddGroup K := isUniformAddGroup_of_addCommGroup
  obtain ⟨r, hq, hfin, hex, hmin, hb, hd, hz, hzcard, ha0, has, hat⟩ :=
    local_counts K ζ hζ
  letI := hfin
  refine ⟨hfin, hex, hmin, hz, ?_⟩
  exact sum_from_indices (CubicUnitCharacters.conductor K)
    (CubicUnitCharacters.residueCard K) r hq
    (CubicCharacters.levelIndex (CubicUnitCharacters.unitFiltration K))
    hb hzcard hd ha0 has hat

end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.LocalFields.CubicUnitCharacterExtension
section






namespace DedekindZetaZeroFree.KPRamifiedBetaConductorSeries

open scoped Classical ValuativeRel Topology
open ValuativeRel WithZero

noncomputable def valuationExponent (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] : Kˣ →* Multiplicative ℤ where
  toFun x := Multiplicative.ofAdd
    (-log (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K (valuation K x)))
  map_one' := by simp
  map_mul' x y := by
    apply Multiplicative.toAdd.injective
    simp only [Units.val_mul, map_mul]
    rw [WithZero.log_mul (show (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K)
      (valuation K (x : K)) ≠ 0 by simp) (show (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K)
      (valuation K (y : K)) ≠ 0 by simp)]
    simp [add_comm]

private lemma valuationExponent_units (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (u : (𝒪[K])ˣ) :
    valuationExponent K (Units.map (𝒪[K]).subtype.toMonoidHom u) = 1 := by
  have hv : valuation K (u : K) = 1 :=
    (Valuation.Integers.isUnit_iff_valuation_eq_one
      (Valuation.integer.integers (valuation K))).mp u.isUnit
  simp [valuationExponent, hv]

private lemma valuationExponent_uniformizer (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (π : Kˣ)
    (hπ : valuation K (π : K) = uniformizer K) :
    valuationExponent K π = Multiplicative.ofAdd 1 := by
  let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
  have he : e (uniformizer K) = exp (-1) := by
    apply le_antisymm
    · have hlt : e (uniformizer K) < 1 := by
        simpa using e.strictMono (uniformizer_lt_one (R := K))
      have hlog : log (e (uniformizer K)) < (0 : ℤ) :=
        (WithZero.log_lt_iff_lt_exp (by simp [e, uniformizer_ne_zero])).mpr (by simpa using hlt)
      apply WithZero.le_exp_of_log_le
      omega
    · have hsmall : exp (-1 : ℤ) < (1 : ℤᵐ⁰) := by
        rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
        omega
      have hlt : e.symm (exp (-1 : ℤ)) < 1 := by
        simpa using e.symm.strictMono hsmall
      have hle := le_uniformizer_iff.mpr hlt
      simpa using e.strictMono.monotone hle
  change Multiplicative.ofAdd (-log (e (valuation K (π : K)))) = _
  rw [hπ, he, log_exp]
  rfl

theorem exists_character_extension
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (π : Kˣ) (hπ : ValuativeRel.valuation K (π : K) = ValuativeRel.uniformizer K)
    (ξ : CubicUnitCharacters.Character K) (b : ℂˣ) :
    ∃ χ : Kˣ →ₜ* ℂˣ,
      (∀ u : (𝒪[K])ˣ, χ (Units.map (𝒪[K]).subtype.toMonoidHom u) = (ξ u : ℂˣ)) ∧
      χ π = b := by
  classical
  let i : (𝒪[K])ˣ →* Kˣ := Units.map (𝒪[K]).subtype.toMonoidHom
  have hiind : Topology.IsInducing i :=
    (Topology.IsEmbedding.subtypeVal.units_map).isInducing
  have hi : Function.Injective i :=
    (Topology.IsEmbedding.subtypeVal.units_map).injective
  have hirange : Set.range i = ((𝒪[K]).toSubsemiring.toSubmonoid.units : Set Kˣ) := by
    ext x
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨u.val.2, u.inv.2⟩
    · rintro ⟨h, h'⟩
      refine ⟨⟨⟨x.val, h⟩, ⟨x.inv, h'⟩, ?_, ?_⟩, ?_⟩
      · apply Subtype.ext; exact x.val_inv
      · apply Subtype.ext; exact x.inv_val
      · apply Units.ext; rfl
  have hmem : Set.range i ∈ nhds (i 1) := by
    rw [hirange]
    apply IsOpen.mem_nhds
    · apply Submonoid.isOpen_units
      exact Valuation.isOpen_integer (v := ValuativeRel.valuation K)
    · exact ⟨(𝒪[K]).one_mem, (𝒪[K]).one_mem⟩
  letI : DivisibleBy (Additive ℂˣ) ℕ := divisibleByOfSMulRightSurj _ _ (by
    intro n hn a
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (a.toMul : ℂ) (Nat.pos_of_ne_zero hn)
    have hz0 : z ≠ 0 := by
      intro h
      rw [h, zero_pow (Nat.pos_of_ne_zero hn).ne'] at hz
      exact a.toMul.ne_zero hz.symm
    refine ⟨Additive.ofMul (Units.mk0 z hz0), ?_⟩
    change Additive.ofMul ((Units.mk0 z hz0) ^ n) = a
    apply congrArg Additive.ofMul
    apply Units.ext
    exact hz)
  letI : DivisibleBy (Additive ℂˣ) ℤ := AddGroup.divisibleByIntOfDivisibleByNat _
  let ω : (𝒪[K])ˣ →* ℂˣ := (rootsOfUnity 3 ℂ).subtype.comp ξ.toMonoidHom
  obtain ⟨f, hf⟩ := (Module.Baer.of_divisible (Additive ℂˣ)).extension_property_addMonoidHom
    i.toAdditive hi ω.toAdditive
  let fM : Kˣ →* ℂˣ :=
    { toFun := fun a => (f (Additive.ofMul a)).toMul
      map_one' := f.map_zero
      map_mul' := f.map_add }
  have hext : ∀ u, fM (i u) = (ξ u : ℂˣ) := by
    intro u
    exact congrArg Additive.toMul (DFunLike.congr_fun hf (Additive.ofMul u))
  let a : ℂˣ := b / fM π
  let h : Kˣ →* ℂˣ :=
    { toFun := fun x => a ^ (valuationExponent K x).toAdd
      map_one' := by simp
      map_mul' := by
        intro x y
        simp only [map_mul]
        exact zpow_add a _ _ }
  have hu : ∀ u, h (i u) = 1 := by
    intro u
    change a ^ (valuationExponent K (Units.map (𝒪[K]).subtype.toMonoidHom u)).toAdd = 1
    rw [valuationExponent_units]
    exact zpow_zero a
  let g : Kˣ →* ℂˣ := fM * h
  have hgext : ∀ u, g (i u) = (ξ u : ℂˣ) := by
    intro u
    simp [g, hext, hu]
  have hc : Continuous (g ∘ i) := by
    have heq : g ∘ i = fun u => (ξ u : ℂˣ) := funext hgext
    rw [heq]
    exact continuous_subtype_val.comp ξ.continuous
  have hgcont : Continuous g := by
    apply continuous_of_continuousAt_one g
    have hcat := (hiind.continuousAt_iff' hmem).mp (hc.continuousAt (x := 1))
    simpa only [map_one] using hcat
  refine ⟨⟨g, hgcont⟩, hgext, ?_⟩
  change g π = b
  change fM π * a ^ (valuationExponent K π).toAdd = b
  rw [valuationExponent_uniformizer K π hπ]
  change fM π * a ^ (1 : ℤ) = b
  rw [zpow_one]
  simp [a]

end DedekindZetaZeroFree.KPRamifiedBetaConductorSeries

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Units.SUnitStructureAndLogarithmicRank
section







section

namespace DedekindZetaZeroFree.SUnitStructureAdapter

noncomputable def finiteCoordinates {ι : Type*} [Finite ι] :
    Multiplicative (ι →₀ ℤ) ≃* Multiplicative (ι → ℤ) :=
  { Finsupp.equivFunOnFinite with
    map_mul' := fun x y => rfl }

end DedekindZetaZeroFree.SUnitStructureAdapter

end

section

open scoped NumberField
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.SUnitStructureAdapter

theorem logRank_totallyComplex {F : Type*} [Field F] [NumberField F]
    [IsTotallyComplex F] (S : Finset (HeightOneSpectrum (𝓞 F))) :
    SUnitGroup.logRank S = InfinitePlace.nrComplexPlaces F + S.card - 1 := by
  rw [SUnitGroup.logRank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
    IsTotallyComplex.nrRealPlaces_eq_zero, zero_add]

end DedekindZetaZeroFree.SUnitStructureAdapter

end

section

open scoped NumberField Classical
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree
namespace SArithmeticData

noncomputable section

variable {F : Type} [Field F] [NumberField F] (A : SArithmeticData F)

def sunitRank : ℕ := InfinitePlace.nrComplexPlaces F + A.Sf.card - 1

theorem infinitePlace_card (A : SArithmeticData F) : Fintype.card (InfinitePlace F) =
    InfinitePlace.nrComplexPlaces F := by
  letI : IsTotallyComplex F :=
    primitive12_totallyComplex F A.zeta12 A.primitive_zeta12
  rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
    IsTotallyComplex.nrRealPlaces_eq_zero, zero_add]

include A in

theorem complexPlace_pos : 0 < InfinitePlace.nrComplexPlaces F := by
  rw [← A.infinitePlace_card]
  exact Fintype.card_pos

theorem sunitRank_add_one (A : SArithmeticData F) : A.sunitRank + 1 =
    InfinitePlace.nrComplexPlaces F + A.Sf.card := by
  have h := A.complexPlace_pos
  dsimp [sunitRank]
  omega

def unitStructure : A.Rˣ ≃*
    NumberField.Units.torsion F × Multiplicative (Fin A.sunitRank → ℤ) := by
  letI : IsTotallyComplex F :=
    primitive12_totallyComplex F A.zeta12 A.primitive_zeta12
  have hrank : SUnitGroup.logRank A.Sf = A.sunitRank :=
    SUnitStructureAdapter.logRank_totallyComplex A.Sf
  let upstream := A.unitEquiv.symm.trans (SUnitGroup.decomposition A.Sf)
  let coordinates : Multiplicative (Fin (SUnitGroup.logRank A.Sf) →₀ ℤ) ≃*
      Multiplicative (Fin A.sunitRank → ℤ) := by
    rw [hrank]
    exact SUnitStructureAdapter.finiteCoordinates
  exact upstream.trans ((MulEquiv.refl (NumberField.Units.torsion F)).prodCongr coordinates)

theorem torsion_finite : Finite (NumberField.Units.torsion F) := inferInstance

def ordinaryTorsionInclusion : NumberField.Units.torsion F →* A.Rˣ :=
  (Units.map (algebraMap (𝓞 F) A.R)).comp
    (NumberField.Units.torsion F).subtype

end
end SArithmeticData
end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Units.TorsionPowerCoordinates
section







namespace DedekindZetaZeroFree.SArithmeticData

theorem primitive_roots_of_dvd_twelve {F : Type} [Field F] [NumberField F]
    (A : DedekindZetaZeroFree.SArithmeticData F) (n : ℕ+) (hn : (n : ℕ) ∣ 12) :
    (primitiveRoots (n : ℕ) F).Nonempty := by
  exact ⟨A.zeta12 ^ (12 / (n : ℕ)), (mem_primitiveRoots n.pos).2
    (A.primitive_zeta12.pow (by decide) (Nat.div_mul_cancel hn).symm)⟩

noncomputable def torsionPowerQuotientEquiv {F : Type} [Field F] [NumberField F]
    (A : DedekindZetaZeroFree.SArithmeticData F) (n : ℕ+) (hn : (n : ℕ) ∣ 12) :
    (NumberField.Units.torsion F ⧸
      (powMonoidHom (n : ℕ) :
        NumberField.Units.torsion F →* NumberField.Units.torsion F).range) ≃*
      Multiplicative (ZMod (n : ℕ)) := by
  exact KummerTheory.numberFieldTorsionNthPowerQuotientEquivZMod (K := F) n
    (A.primitive_roots_of_dvd_twelve n hn)

end DedekindZetaZeroFree.SArithmeticData

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Units.SUnitPowerQuotientCoordinates
section










open scoped NumberField

namespace DedekindZetaZeroFree.SArithmeticData

noncomputable section

variable (F : Type) [Field F] [NumberField F]
    (A : DedekindZetaZeroFree.SArithmeticData F)

 theorem inc_injective :
    Function.Injective A.ordinaryTorsionInclusion := by
  have hAlg : Function.Injective (algebraMap (𝓞 F) A.R) := by
    intro a b h
    have h' : ((algebraMap (𝓞 F) A.R a : A.R) : F) =
        ((algebraMap (𝓞 F) A.R b : A.R) : F) := congrArg Subtype.val h
    simpa using h'
  intro u v huv
  have huv' : (Units.map (algebraMap (𝓞 F) A.R : 𝓞 F →* A.R)) (u : (𝓞 F)ˣ) =
      (Units.map (algebraMap (𝓞 F) A.R : 𝓞 F →* A.R)) (v : (𝓞 F)ˣ) := huv
  exact Subtype.val_injective (Units.map_injective hAlg huv')

theorem sunitPowerQuotient_finite (n : ℕ+) :
    Finite (PowerQuotient A.Rˣ (n : ℕ)) := by
  let e := LocalFieldTheory.nthPowerQuotientEquivOfMulEquiv
    A.Rˣ (SUnitGroup (K := F) A.Sf) (n : ℕ) A.unitEquiv.symm
  exact Finite.of_equiv (PowerQuotient (SUnitGroup (K := F) A.Sf) (n : ℕ))
    e.symm.toEquiv

 def rawStructure : A.Rˣ ≃*
    NumberField.Units.torsion F × Multiplicative (Fin A.sunitRank →₀ ℤ) := by
  have hr : SUnitGroup.logRank (K := F) A.Sf = A.sunitRank := by
    simp [SUnitGroup.logRank, sunitRank, A.infinitePlace_card]
  exact A.unitEquiv.symm.trans (hr ▸ SUnitGroup.decomposition (K := F) A.Sf)
 theorem rawStructure_snd (u : NumberField.Units.torsion F) :
    (rawStructure F A (A.ordinaryTorsionInclusion u)).2 = 1 := by
  have hu := (rawStructure F A).toMonoidHom.isOfFinOrder
    (A.ordinaryTorsionInclusion.isOfFinOrder (isOfFinOrder_of_finite u))
  have hv := (MonoidHom.snd _ _).isOfFinOrder hu
  exact (isOfFinOrder_iff_eq_one _).mp hv
 def torsionChange : NumberField.Units.torsion F ≃* NumberField.Units.torsion F := by
  let f := (MonoidHom.fst _ _).comp
    ((rawStructure F A).toMonoidHom.comp A.ordinaryTorsionInclusion)
  have hf : Function.Injective f := by
    intro u v h
    have hprod : rawStructure F A (A.ordinaryTorsionInclusion u) =
        rawStructure F A (A.ordinaryTorsionInclusion v) := by
      apply Prod.ext
      · exact h
      · rw [rawStructure_snd, rawStructure_snd]
    have hinc := (rawStructure F A).injective hprod
    exact inc_injective F A hinc
  exact MulEquiv.ofBijective f ⟨hf, (Finite.injective_iff_surjective).mp hf⟩
 def normalizedStructure : A.Rˣ ≃*
    NumberField.Units.torsion F × Multiplicative (Fin A.sunitRank →₀ ℤ) :=
  (rawStructure F A).trans ((torsionChange F A).symm.prodCongr (MulEquiv.refl _))
set_option maxHeartbeats 800000 in
private theorem normalizedStructure_inc (u : NumberField.Units.torsion F) :
    normalizedStructure F A (A.ordinaryTorsionInclusion u) = (u, 1) := by
  apply Prod.ext
  · change (torsionChange F A).symm ((torsionChange F A) u) = u
    exact (torsionChange F A).symm_apply_apply u
  · exact rawStructure_snd F A u
 def coordinates (n : ℕ+) (hn : (n : ℕ) ∣ 12) :
    PowerQuotient A.Rˣ (n : ℕ) ≃*
      Multiplicative (ZMod (n : ℕ)) × Multiplicative (Fin A.sunitRank → ZMod (n : ℕ)) :=
  (LocalFieldTheory.nthPowerQuotientEquivOfMulEquiv _ _ n
    (normalizedStructure F A)).trans
    ((LocalFieldTheory.nthPowerProductQuotientEquiv _ _ n).trans
      ((A.torsionPowerQuotientEquiv n hn).prodCongr
        (KummerTheory.multiplicativeFinsuppNthPowerQuotientEquivPiZMod A.sunitRank n)))
private theorem coordinates_inc (n : ℕ+) (hn : (n : ℕ) ∣ 12)
    (u : NumberField.Units.torsion F) :
    coordinates F A n hn (QuotientGroup.mk (A.ordinaryTorsionInclusion u)) =
      (A.torsionPowerQuotientEquiv n hn (QuotientGroup.mk u), 1) := by
  simp only [coordinates, MulEquiv.trans_apply]
  change ((A.torsionPowerQuotientEquiv n hn).prodCongr
      (KummerTheory.multiplicativeFinsuppNthPowerQuotientEquivPiZMod A.sunitRank n))
    (LocalFieldTheory.nthPowerProductQuotientEquiv _ _ n
      (QuotientGroup.mk (normalizedStructure F A (A.ordinaryTorsionInclusion u)))) = _
  rw [normalizedStructure_inc]
  simp [LocalFieldTheory.nthPowerProductQuotientEquiv,
    LocalFieldTheory.nthPowerProductQuotientHom,
    QuotientGroup.quotientKerEquivOfSurjective,
    QuotientGroup.quotientKerEquivOfRightInverse,
    QuotientGroup.quotientMulEquivOfEq_mk, MulEquiv.trans_apply]
  change (A.torsionPowerQuotientEquiv n hn (QuotientGroup.mk u),
    KummerTheory.multiplicativeFinsuppNthPowerQuotientEquivPiZMod A.sunitRank n
      (QuotientGroup.mk (1 : Multiplicative (Fin A.sunitRank →₀ ℤ)))) = _
  simp

theorem sunitPowerCoordinates_exists (n : ℕ+) (hn : (n : ℕ) ∣ 12) :
    ∃ e : Additive (PowerQuotient A.Rˣ (n : ℕ)) ≃ₗ[ZMod (n : ℕ)]
      ZMod (n : ℕ) × (Fin A.sunitRank → ZMod (n : ℕ)),
      ∀ u : NumberField.Units.torsion F,
        e (Additive.ofMul (QuotientGroup.mk (A.ordinaryTorsionInclusion u))) =
          (Multiplicative.toAdd
            (A.torsionPowerQuotientEquiv n hn (QuotientGroup.mk u)), 0) := by
  let e := (coordinates F A n hn).trans
    (MulEquiv.prodMultiplicative (ZMod (n : ℕ))
      (Fin A.sunitRank → ZMod (n : ℕ))).symm
  let el := addEquivToZModLinearEquiv (n : ℕ) _ _ e.toAdditiveLeft
  refine ⟨el, ?_⟩
  intro u
  change ((coordinates F A n hn (QuotientGroup.mk (A.ordinaryTorsionInclusion u))).1.toAdd,
    (coordinates F A n hn (QuotientGroup.mk (A.ordinaryTorsionInclusion u))).2.toAdd) = _
  rw [coordinates_inc]
  rfl

theorem sunitPowerCoordinatesPi_nonempty (n : ℕ+) (hn : (n : ℕ) ∣ 12) :
    Nonempty (Additive (PowerQuotient A.Rˣ (n : ℕ)) ≃ₗ[ZMod (n : ℕ)]
      (Fin (NumberField.InfinitePlace.nrComplexPlaces F + A.Sf.card) →
        ZMod (n : ℕ))) := by
  obtain ⟨e, -⟩ := sunitPowerCoordinates_exists F A n hn
  have hdim := A.sunitRank_add_one
  rw [← hdim]
  exact ⟨e.trans (Fin.consLinearEquiv (ZMod (n : ℕ))
    (fun _ : Fin (A.sunitRank + 1) => ZMod (n : ℕ)))⟩

theorem finrank_sunitPowerQuotient (ℓ : ℕ) (hℓ : ℓ = 2 ∨ ℓ = 3)
    [Fact (Nat.Prime ℓ)] :
    Module.finrank (ZMod ℓ) (Additive (PowerQuotient A.Rˣ ℓ)) =
      NumberField.InfinitePlace.nrComplexPlaces F + A.Sf.card := by
  have hpos : 0 < ℓ := (Fact.out : Nat.Prime ℓ).pos
  have hdiv : ℓ ∣ 12 := by rcases hℓ with rfl | rfl <;> norm_num
  obtain ⟨e⟩ := sunitPowerCoordinatesPi_nonempty F A ⟨ℓ, hpos⟩ hdiv
  exact e.finrank_eq.trans
    ((Module.finrank_fintype_fun_eq_card (ZMod ℓ)).trans (Fintype.card_fin _))

theorem sunitSixthPowerQuotient_finite : Finite (PowerQuotient A.Rˣ 6) := by
  simpa using sunitPowerQuotient_finite F A (6 : ℕ+)

end
end DedekindZetaZeroFree.SArithmeticData

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Units.SUnitPowerQuotientDimensions
section






namespace DedekindZetaZeroFree.SArithmeticData

noncomputable section

variable {F : Type} [Field F] [NumberField F] (A : SArithmeticData F)

include A in

theorem finrank_torsionPowerQuotient (ℓ : ℕ) (hℓ : ℓ = 2 ∨ ℓ = 3)
    [Fact (Nat.Prime ℓ)] :
    Module.finrank (ZMod ℓ)
      (Additive (PowerQuotient (NumberField.Units.torsion F) ℓ)) = 1 := by
  have hpos : 0 < ℓ := by rcases hℓ with h | h <;> simp [h]
  have hdvd : ℓ ∣ 12 := by rcases hℓ with h | h <;> simp [h]
  let n : ℕ+ := ⟨ℓ, hpos⟩
  have em : PowerQuotient (NumberField.Units.torsion F) ℓ ≃*
      Multiplicative (ZMod ℓ) := A.torsionPowerQuotientEquiv n hdvd
  letI : AddCommGroup (ZMod ℓ) := (inferInstance : CommRing (ZMod ℓ)).toAddCommGroup
  let e := addEquivToZModLinearEquiv ℓ
    (Additive (PowerQuotient (NumberField.Units.torsion F) ℓ)) (ZMod ℓ)
    em.toAdditiveLeft
  exact e.finrank_eq.trans (Module.finrank_self (ZMod ℓ))

theorem sunit_structure_and_power_quotients :
    Nonempty (A.Rˣ ≃* NumberField.Units.torsion F ×
      Multiplicative (Fin (NumberField.InfinitePlace.nrComplexPlaces F +
        A.Sf.card - 1) → ℤ)) ∧
    Finite (NumberField.Units.torsion F) ∧
    (Module.finrank (ZMod 2)
      (Additive (PowerQuotient (NumberField.Units.torsion F) 2)) = 1 ∧
      Module.finrank (ZMod 2) (Additive (PowerQuotient A.Rˣ 2)) =
        NumberField.InfinitePlace.nrComplexPlaces F + A.Sf.card) ∧
    (Module.finrank (ZMod 3)
      (Additive (PowerQuotient (NumberField.Units.torsion F) 3)) = 1 ∧
      Module.finrank (ZMod 3) (Additive (PowerQuotient A.Rˣ 3)) =
        NumberField.InfinitePlace.nrComplexPlaces F + A.Sf.card) ∧
    Finite (PowerQuotient A.Rˣ 6) := by
  exact ⟨⟨A.unitStructure⟩, (torsion_finite (F := F)),
    ⟨A.finrank_torsionPowerQuotient 2 (Or.inl rfl),
      finrank_sunitPowerQuotient F A 2 (Or.inl rfl)⟩,
    ⟨A.finrank_torsionPowerQuotient 3 (Or.inr rfl),
      finrank_sunitPowerQuotient F A 3 (Or.inr rfl)⟩,
    sunitSixthPowerQuotient_finite F A⟩

end
end DedekindZetaZeroFree.SArithmeticData

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Kummer.DegreeOneSUnitRoots
section







set_option autoImplicit false

namespace DedekindZetaZeroFree

theorem sunit_root_of_simpleKummerExtension_finrank_one
    (F : Type) [Field F] [NumberField F] (A : SArithmeticData F)
    (n : ℕ+) (a : A.U) (hnF : ((n : ℕ) : F) ≠ 0)
    (hdegree : Module.finrank F
      (KummerTheory.chosenSimpleKummerExtension F n hnF (a : Fˣ)) = 1) :
    ∃ b : A.U, b ^ (n : ℕ) = a := by
  let E := KummerTheory.chosenSimpleKummerExtension F n hnF (a : Fˣ)
  let β := KummerTheory.chosenSimpleKummerRootUnit F n hnF (a : Fˣ)
  have hbij : Function.Bijective (algebraMap F E) :=
    Algebra.finrank_eq_one_iff_bijective_algebraMap.mp (by simpa only [E] using hdegree)
  obtain ⟨x, hx⟩ := hbij.2 (β : E)
  have hx0 : x ≠ 0 := by
    intro h
    have h0 : algebraMap F E x = 0 := by rw [h, map_zero]
    rw [hx] at h0
    exact β.ne_zero h0
  let b0 : Fˣ := Units.mk0 x hx0
  have hb0 : (b0 : F) = x := rfl
  have hmap : Units.map (algebraMap F E).toMonoidHom b0 = β := by
    apply Units.ext
    change algebraMap F E (b0 : F) = (β : E)
    rw [hb0, hx]
  have hpow : β ^ (n : ℕ) =
      Units.map (algebraMap F E).toMonoidHom (a : Fˣ) :=
    KummerTheory.chosenSimpleKummerRootUnit_pow F n hnF (a : Fˣ)
  have hpow2 : b0 ^ (n : ℕ) = (a : Fˣ) := by
    apply Units.map_injective hbij.1
    rw [map_pow, hmap, hpow]
  have hmem : b0 ∈ SUnitGroup (K := F) A.Sf := by
    apply KummerTheory.mem_sUnitGroup_of_pow_mem (K := F) A.Sf n b0
    rw [hpow2]
    exact a.property
  refine ⟨⟨b0, hmem⟩, ?_⟩
  exact Subtype.ext (by simpa using hpow2)

end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.LocalFields.SixthPowerChineseRemainder
section







namespace DedekindZetaZeroFree

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

 theorem cls_self (G : Type*) [CommGroup G] (n : ℕ) (g : G) :
    QuotientGroup.mk' (powMonoidHom (α := G) n).range (g ^ n) = 1 := by
  apply (QuotientGroup.eq_one_iff _).2
  exact ⟨g, rfl⟩
private theorem cls_congr (G : Type*) [CommGroup G] (n m k l : ℕ) (h : n*m=l*k)
    (a b : G) (hab : QuotientGroup.mk' (powMonoidHom (α := G) n).range a =
      QuotientGroup.mk' (powMonoidHom (α := G) n).range b) :
    QuotientGroup.mk' (powMonoidHom (α := G) k).range (a^m) =
      QuotientGroup.mk' (powMonoidHom (α := G) k).range (b^m) := by
  obtain ⟨z, hz, hab⟩ := (QuotientGroup.mk'_eq_mk' _).1 hab
  obtain ⟨t, rfl⟩ := hz
  rw [← hab, mul_pow, powMonoidHom_apply, ← pow_mul, h, pow_mul, map_mul, cls_self, mul_one]
 theorem cls_out (G : Type*) [CommGroup G] (n m k l : ℕ) (h : n*m=l*k) (a : G) :
    QuotientGroup.mk' (powMonoidHom (α := G) k).range
      ((Quotient.out (QuotientGroup.mk' (powMonoidHom (α := G) n).range a))^m) =
    QuotientGroup.mk' (powMonoidHom (α := G) k).range (a^m) := by
  apply cls_congr G n m k l h
  exact Quotient.out_eq _
 theorem cls_out_eq (G : Type*) [CommGroup G] (n : ℕ) (q : PowerQuotient G n) :
    QuotientGroup.mk' (powMonoidHom (α := G) n).range (Quotient.out q) = q :=
  Quotient.out_eq q

 theorem cls_ann (G : Type*) [CommGroup G] (n : ℕ)
    (q : PowerQuotient G n) : q ^ n = 1 := by
  induction q using Quotient.inductionOn with
  | h g =>
    change (QuotientGroup.mk' (powMonoidHom (α := G) n).range g)^n = 1
    rw [← map_pow]; exact cls_self G n g

 theorem crt_kernel (G : Type*) [CommGroup G] :
    (powMonoidHom (α := G) 6).range ≤
      (((QuotientGroup.mk' (powMonoidHom (α := G) 2).range).prod
        (QuotientGroup.mk' (powMonoidHom (α := G) 3).range))).ker := by
  rintro x ⟨g, rfl⟩
  apply Prod.ext
  · change QuotientGroup.mk' (powMonoidHom (α := G) 2).range (g^6) = 1
    convert cls_self G 2 (g^3) using 1 <;> rw [← pow_mul] <;> norm_num
  · change QuotientGroup.mk' (powMonoidHom (α := G) 3).range (g^6) = 1
    convert cls_self G 3 (g^2) using 1 <;> rw [← pow_mul] <;> norm_num

def sixthPowerCRT (G : Type*) [CommGroup G] :
    PowerQuotient G 6 ≃* PowerQuotient G 2 × PowerQuotient G 3 where
  toFun := QuotientGroup.lift (powMonoidHom (α := G) 6).range
    ((QuotientGroup.mk' (powMonoidHom (α := G) 2).range).prod
      (QuotientGroup.mk' (powMonoidHom (α := G) 3).range)) (crt_kernel G)
  invFun q := QuotientGroup.mk' (powMonoidHom (α := G) 6).range
    (Quotient.out q.1 ^ 3 * Quotient.out q.2 ^ 4)
  left_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | h g =>
      change QuotientGroup.mk' (powMonoidHom (α := G) 6).range
        (Quotient.out (QuotientGroup.mk' (powMonoidHom (α := G) 2).range g)^3 *
         Quotient.out (QuotientGroup.mk' (powMonoidHom (α := G) 3).range g)^4) = _
      rw [map_mul, cls_out G 2 3 6 1 (by decide), cls_out G 3 4 6 2 (by decide)]
      calc
        _ = QuotientGroup.mk' (powMonoidHom (α := G) 6).range (g * g^6) := by
          rw [← map_mul]; congr 1; group
        _ = _ := by rw [map_mul, cls_self, mul_one]; rfl
  right_inv := by
    rintro ⟨a, b⟩
    induction a using Quotient.inductionOn with
    | h a =>
      induction b using Quotient.inductionOn with
      | h b =>
        change (QuotientGroup.mk' (powMonoidHom (α := G) 2).range
          (Quotient.out (QuotientGroup.mk' (powMonoidHom (α := G) 2).range a)^3 *
           Quotient.out (QuotientGroup.mk' (powMonoidHom (α := G) 3).range b)^4),
          QuotientGroup.mk' (powMonoidHom (α := G) 3).range
          (Quotient.out (QuotientGroup.mk' (powMonoidHom (α := G) 2).range a)^3 *
           Quotient.out (QuotientGroup.mk' (powMonoidHom (α := G) 3).range b)^4)) = _
        apply Prod.ext
        · dsimp only [Prod.fst]
          rw [map_mul, map_pow, cls_out_eq]
          rw [show (3 : ℕ) = 1+2 from rfl, pow_add, cls_ann, mul_one, pow_one]
          rw [show (4 : ℕ) = 2*2 from rfl, pow_mul, map_pow, cls_self G 2, one_pow, mul_one]
          rfl
        · dsimp only [Prod.snd]
          rw [map_mul, cls_self G 3, one_mul, map_pow, cls_out_eq]
          rw [show (4 : ℕ) = 1+3 from rfl, pow_add, cls_ann, mul_one, pow_one]
          rfl
  map_mul' := by
    intro a b
    exact map_mul (QuotientGroup.lift (powMonoidHom (α := G) 6).range
      ((QuotientGroup.mk' (powMonoidHom (α := G) 2).range).prod
        (QuotientGroup.mk' (powMonoidHom (α := G) 3).range)) (crt_kernel G)) a b

 theorem pair_power_range (G H : Type*) [CommGroup G] [CommGroup H] (n : ℕ) :
    (powMonoidHom (α := G × H) n).range =
      ((powMonoidHom (α := G) n).range).prod ((powMonoidHom (α := H) n).range) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨⟨y.1, rfl⟩, ⟨y.2, rfl⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact ⟨(a,b), Prod.ext ha hb⟩
 def piPairPowerEquiv {I J : Type*} (G : I → Type*) (H : J → Type*)
    [∀ i, CommGroup (G i)] [∀ j, CommGroup (H j)] (n : ℕ) :
    PowerQuotient (((i : I) → G i) × ((j : J) → H j)) n ≃*
      (((i : I) → PowerQuotient (G i) n) × ((j : J) → PowerQuotient (H j) n)) :=
  (QuotientGroup.quotientMulEquivOfEq (pair_power_range _ _ n)).trans
    ((QuotientGroup.prodMulEquiv _ _).trans
      ((QuotientGroup.mulEquivPiModRangePowMonoidHom G n).prodCongr
       (QuotientGroup.mulEquivPiModRangePowMonoidHom H n)))
 theorem piPairPowerEquiv_apply {I J : Type*} (G : I → Type*) (H : J → Type*)
    [∀ i, CommGroup (G i)] [∀ j, CommGroup (H j)] (n : ℕ)
    (g : ((i : I) → G i) × ((j : J) → H j)) :
    piPairPowerEquiv G H n (QuotientGroup.mk' (powMonoidHom (α := (((i : I) → G i) × ((j : J) → H j))) n).range g) =
      (fun i => QuotientGroup.mk' (powMonoidHom (α := G i) n).range (g.1 i),
       fun j => QuotientGroup.mk' (powMonoidHom (α := H j) n).range (g.2 j)) := by
  rfl
namespace SArithmeticData

variable {F : Type} [Field F] [NumberField F]

abbrev LocalPowerClasses (A : SArithmeticData F) (n : ℕ) :=
  ((w : NumberField.InfinitePlace F) → PowerQuotient w.Completionˣ n) ×
  ((v : {v // v ∈ A.Sf}) → PowerQuotient (v.val.adicCompletion F)ˣ n)

abbrev V₂ (A : SArithmeticData F) := A.LocalPowerClasses 2

abbrev V₃ (A : SArithmeticData F) := A.LocalPowerClasses 3

def localPowerQuotientEquiv (A : SArithmeticData F) (n : ℕ) :
    PowerQuotient A.G n ≃* A.LocalPowerClasses n where
  toFun := QuotientGroup.lift (powMonoidHom (α := A.G) n).range
    { toFun := fun g =>
        ((fun w => QuotientGroup.mk' (powMonoidHom (α := w.Completionˣ) n).range (g.1 w)),
         (fun v => QuotientGroup.mk'
           (powMonoidHom (α := (v.val.adicCompletion F)ˣ) n).range (g.2 v)))
      map_one' := by ext <;> simp
      map_mul' := by intros; ext <;> simp }
    (by
      rintro g ⟨x, rfl⟩
      apply Prod.ext <;> funext i
      · change QuotientGroup.mk' (powMonoidHom (α := i.Completionˣ) n).range ((x.1 i)^n) = 1
        exact cls_self _ n _
      · change QuotientGroup.mk' (powMonoidHom (α := (i.val.adicCompletion F)ˣ) n).range ((x.2 i)^n) = 1
        exact cls_self _ n _)
  invFun q := QuotientGroup.mk' (powMonoidHom (α := A.G) n).range
    ((fun w => Quotient.out (q.1 w)), (fun v => Quotient.out (q.2 v)))
  left_inv := by
    intro q
    apply (piPairPowerEquiv (fun w : NumberField.InfinitePlace F => w.Completionˣ)
      (fun v : {v // v ∈ A.Sf} => (v.val.adicCompletion F)ˣ) n).injective
    induction q using Quotient.inductionOn with
    | h g =>
      rw [piPairPowerEquiv_apply]
      change (fun w => QuotientGroup.mk' (powMonoidHom (α := w.Completionˣ) n).range
          (Quotient.out (QuotientGroup.mk' (powMonoidHom (α := w.Completionˣ) n).range (g.1 w))),
        fun v => QuotientGroup.mk' (powMonoidHom (α := (v.val.adicCompletion F)ˣ) n).range
          (Quotient.out (QuotientGroup.mk' (powMonoidHom (α := (v.val.adicCompletion F)ˣ) n).range (g.2 v)))) = _
      change (fun w => QuotientGroup.mk' (powMonoidHom (α := w.Completionˣ) n).range
          (Quotient.out (QuotientGroup.mk' (powMonoidHom (α := w.Completionˣ) n).range (g.1 w))),
        fun v => QuotientGroup.mk' (powMonoidHom (α := (v.val.adicCompletion F)ˣ) n).range
          (Quotient.out (QuotientGroup.mk' (powMonoidHom (α := (v.val.adicCompletion F)ˣ) n).range (g.2 v)))) =
        (fun w => QuotientGroup.mk' (powMonoidHom (α := w.Completionˣ) n).range (g.1 w),
         fun v => QuotientGroup.mk' (powMonoidHom (α := (v.val.adicCompletion F)ˣ) n).range (g.2 v))
      apply Prod.ext <;> funext i <;> exact cls_out_eq _ n _
  right_inv := by
    intro q
    change (fun w => QuotientGroup.mk' (powMonoidHom (α := w.Completionˣ) n).range (Quotient.out (q.1 w)),
      fun v => QuotientGroup.mk' (powMonoidHom (α := (v.val.adicCompletion F)ˣ) n).range (Quotient.out (q.2 v))) = q
    apply Prod.ext <;> funext i <;> exact cls_out_eq _ n _
  map_mul' := by
    intro a b
    induction a using Quotient.inductionOn with
    | h a =>
      induction b using Quotient.inductionOn with
      | h b =>
        change (fun w => QuotientGroup.mk' (powMonoidHom (α := w.Completionˣ) n).range ((a*b).1 w),
          fun v => QuotientGroup.mk' (powMonoidHom (α := (v.val.adicCompletion F)ˣ) n).range ((a*b).2 v)) = _
        apply Prod.ext <;> funext i
        · change QuotientGroup.mk' (powMonoidHom (α := i.Completionˣ) n).range ((a.1 i)*(b.1 i)) =
            QuotientGroup.mk' (powMonoidHom (α := i.Completionˣ) n).range (a.1 i) *
            QuotientGroup.mk' (powMonoidHom (α := i.Completionˣ) n).range (b.1 i)
          exact map_mul _ _ _
        · change QuotientGroup.mk' (powMonoidHom (α := (i.val.adicCompletion F)ˣ) n).range ((a.2 i)*(b.2 i)) =
            QuotientGroup.mk' (powMonoidHom (α := (i.val.adicCompletion F)ˣ) n).range (a.2 i) *
            QuotientGroup.mk' (powMonoidHom (α := (i.val.adicCompletion F)ˣ) n).range (b.2 i)
          exact map_mul _ _ _

def localSixthPowerCRT (A : SArithmeticData F) : A.V ≃* A.V₂ × A.V₃ :=
  (sixthPowerCRT A.G).trans
    ((A.localPowerQuotientEquiv 2).prodCongr (A.localPowerQuotientEquiv 3))

theorem localSixthPowerCRT_apply (A : SArithmeticData F) (g : A.G) :
    A.localSixthPowerCRT (QuotientGroup.mk' A.sixthPowers g) =
      (((fun w => QuotientGroup.mk' (powMonoidHom (α := w.Completionˣ) 2).range (g.1 w)),
       (fun v => QuotientGroup.mk'
         (powMonoidHom (α := (v.val.adicCompletion F)ˣ) 2).range (g.2 v))),
       ((fun w => QuotientGroup.mk' (powMonoidHom (α := w.Completionˣ) 3).range (g.1 w)),
        (fun v => QuotientGroup.mk'
          (powMonoidHom (α := (v.val.adicCompletion F)ˣ) 3).range (g.2 v)))) := by
  rfl

end SArithmeticData
end
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.LocalFields.SexticHilbertPairing
section







open scoped NumberField Classical
namespace DedekindZetaZeroFree.SArithmeticData
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
variable {F : Type} [Field F] [NumberField F]

def VnLocalEquiv (A : SArithmeticData F) (n : ℕ) :
    Vn F A n ≃* A.LocalPowerClasses n where
  toFun x := (fun w => x (Sum.inl w), fun v => x (Sum.inr v))
  invFun x v := match v with
    | Sum.inl w => x.1 w
    | Sum.inr w => x.2 w
  left_inv := by intro x; funext v; cases v <;> rfl
  right_inv := by intro x; rfl
  map_mul' := by intro x y; rfl

def VnSixthCRT (A : SArithmeticData F) : A.V ≃* Vn F A 2 × Vn F A 3 :=
  A.localSixthPowerCRT.trans
    ((A.VnLocalEquiv 2).symm.prodCongr (A.VnLocalEquiv 3).symm)

def VnSixthEquiv (A : SArithmeticData F) : A.V ≃* Vn F A 6 :=
  (A.localPowerQuotientEquiv 6).trans (A.VnLocalEquiv 6).symm

def H_S6 (A : SArithmeticData F) : A.V →* A.V →* rootsOfUnity 6 F where
  toFun x := (A.H_Sn 6 (Or.inr (Or.inr rfl)) (A.VnSixthEquiv x)).comp
    A.VnSixthEquiv.toMonoidHom
  map_one' := by
    apply MonoidHom.ext
    intro y
    change A.H_Sn 6 (Or.inr (Or.inr rfl)) (A.VnSixthEquiv 1) (A.VnSixthEquiv y) = 1
    rw [map_one, map_one, MonoidHom.one_apply]
  map_mul' := by
    intro x z
    apply MonoidHom.ext
    intro y
    change A.H_Sn 6 (Or.inr (Or.inr rfl)) (A.VnSixthEquiv (x * z))
      (A.VnSixthEquiv y) = _
    rw [map_mul, H_Sn_mul_left]
    rfl

theorem H_S6_on_representatives (A : SArithmeticData F) (x y : A.G) :
    A.H_S6 (QuotientGroup.mk' A.sixthPowers x)
      (QuotientGroup.mk' A.sixthPowers y) = A.H_S x y := by
  rfl

theorem H_S6_cube_eq_quadratic (A : SArithmeticData F) (x y : A.V) :
    (A.H_S6 x y : Fˣ) ^ 3 =
      (A.H_Sn 2 (Or.inl rfl) (A.VnSixthCRT x).1 (A.VnSixthCRT y).1 : Fˣ) := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
  change (A.H_S6 (QuotientGroup.mk' A.sixthPowers x)
    (QuotientGroup.mk' A.sixthPowers y) : Fˣ) ^ 3 = _
  rw [H_S6_on_representatives]
  change (A.H_S x y : Fˣ) ^ 3 =
    (A.H_Sn 2 (Or.inl rfl)
      ((A.VnLocalEquiv 2).symm (A.localSixthPowerCRT (QuotientGroup.mk' A.sixthPowers x)).1)
      ((A.VnLocalEquiv 2).symm (A.localSixthPowerCRT (QuotientGroup.mk' A.sixthPowers y)).1) : Fˣ)
  rw [localSixthPowerCRT_apply, localSixthPowerCRT_apply]
  rw [H_Sn_apply]
  unfold H_S
  simp only [SubmonoidClass.coe_finsetProd]
  rw [← Finset.prod_pow]
  change (∏ v : {v // v ∈ A.Sf},
    (A.actualLocalSymbol v.val 6 (Or.inr (Or.inr rfl)) (x.2 v) (y.2 v) : Fˣ) ^ 3) =
    ∏ v : {v // v ∈ A.Sf},
    (A.actualLocalSymbol v.val 2 (Or.inl rfl) (x.2 v) (y.2 v) : Fˣ)
  apply Finset.prod_congr rfl
  intro v hv
  apply Units.ext
  apply (algebraMap F (v.val.adicCompletion F)).injective
  have h := congrArg Units.val (A.actualLocalSymbol_two_six v.val (x.2 v) (y.2 v))
  simpa only [Units.val_pow_eq_pow_val, A.finiteRootsEquiv_apply, map_pow] using h.symm

theorem H_S6_square_eq_cubic (A : SArithmeticData F) (x y : A.V) :
    (A.H_S6 x y : Fˣ) ^ 2 =
      (A.H_Sn 3 (Or.inr (Or.inl rfl)) (A.VnSixthCRT x).2
        (A.VnSixthCRT y).2 : Fˣ) := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
  change (A.H_S6 (QuotientGroup.mk' A.sixthPowers x)
    (QuotientGroup.mk' A.sixthPowers y) : Fˣ) ^ 2 = _
  rw [H_S6_on_representatives]
  change (A.H_S x y : Fˣ) ^ 2 =
    (A.H_Sn 3 (Or.inr (Or.inl rfl))
      ((A.VnLocalEquiv 3).symm (A.localSixthPowerCRT (QuotientGroup.mk' A.sixthPowers x)).2)
      ((A.VnLocalEquiv 3).symm (A.localSixthPowerCRT (QuotientGroup.mk' A.sixthPowers y)).2) : Fˣ)
  rw [localSixthPowerCRT_apply, localSixthPowerCRT_apply]
  rw [H_Sn_apply]
  unfold H_S
  simp only [SubmonoidClass.coe_finsetProd]
  rw [← Finset.prod_pow]
  change (∏ v : {v // v ∈ A.Sf},
    (A.actualLocalSymbol v.val 6 (Or.inr (Or.inr rfl)) (x.2 v) (y.2 v) : Fˣ) ^ 2) =
    ∏ v : {v // v ∈ A.Sf},
    (A.actualLocalSymbol v.val 3 (Or.inr (Or.inl rfl)) (x.2 v) (y.2 v) : Fˣ)
  apply Finset.prod_congr rfl
  intro v hv
  apply Units.ext
  apply (algebraMap F (v.val.adicCompletion F)).injective
  have h := congrArg Units.val (A.actualLocalSymbol_three_six v.val (x.2 v) (y.2 v))
  simpa only [Units.val_pow_eq_pow_val, A.finiteRootsEquiv_apply, map_pow] using h.symm

def hilbertRootsSixthCRT : rootsOfUnity 6 F ≃*
    rootsOfUnity 2 F × rootsOfUnity 3 F where
  toFun z :=
    (⟨z.val ^ 3, by
      apply (mem_rootsOfUnity 2 _).2
      rw [← pow_mul]
      exact (mem_rootsOfUnity 6 z.val).1 z.property⟩,
     ⟨z.val ^ 2, by
      apply (mem_rootsOfUnity 3 _).2
      rw [← pow_mul]
      exact (mem_rootsOfUnity 6 z.val).1 z.property⟩)
  invFun z := ⟨z.1.val * z.2.val⁻¹, by
    apply (mem_rootsOfUnity 6 _).2
    have h2 := (mem_rootsOfUnity 2 z.1.val).1 z.1.property
    have h3 := (mem_rootsOfUnity 3 z.2.val).1 z.2.property
    rw [mul_pow, inv_pow, show (6 : ℕ) = 2 * 3 from rfl, pow_mul, h2,
      one_pow, show (2 * 3 : ℕ) = 3 * 2 from rfl, pow_mul, h3]
    simp⟩
  left_inv := by
    intro z
    apply Subtype.ext
    change z.val ^ 3 * (z.val ^ 2)⁻¹ = z.val
    group
  right_inv := by
    intro z
    have h2 := (mem_rootsOfUnity 2 z.1.val).1 z.1.property
    have h3 := (mem_rootsOfUnity 3 z.2.val).1 z.2.property
    apply Prod.ext <;> apply Subtype.ext
    · change (z.1.val * z.2.val⁻¹) ^ 3 = z.1.val
      rw [mul_pow, inv_pow, h3, inv_one, mul_one, pow_succ, h2, one_mul]
    · change (z.1.val * z.2.val⁻¹) ^ 2 = z.2.val
      rw [mul_pow, h2, one_mul]
      have h : z.2.val ^ 2 * z.2.val = 1 := by rw [← pow_succ, h3]
      rw [inv_pow]
      exact inv_eq_of_mul_eq_one_right h
  map_mul' := by
    intro x y
    apply Prod.ext <;> apply Subtype.ext <;> simp [mul_pow]

theorem H_S6_coefficientCRT (A : SArithmeticData F) (x y : A.V) :
    hilbertRootsSixthCRT (A.H_S6 x y) =
      (A.H_Sn 2 (Or.inl rfl) (A.VnSixthCRT x).1 (A.VnSixthCRT y).1,
       A.H_Sn 3 (Or.inr (Or.inl rfl)) (A.VnSixthCRT x).2 (A.VnSixthCRT y).2) := by
  apply Prod.ext <;> apply Subtype.ext
  · exact A.H_S6_cube_eq_quadratic x y
  · exact A.H_S6_square_eq_cubic x y

theorem V_finite (A : SArithmeticData F) : Finite A.V := by
  haveI (v : A.Place) : Finite (PowerQuotient (A.Completion v)ˣ 6) := by
    cases v with
    | inl w =>
      letI := A.infinite_power_quotient_subsingleton w 6 (Or.inr (Or.inr rfl))
      infer_instance
    | inr v =>
      letI : ValuativeRel (v.val.adicCompletion F) :=
        ClassFieldTheory.finitePlaceCompletionValuativeRel F v.val
      letI : IsNonarchimedeanLocalField (v.val.adicCompletion F) :=
        ClassFieldTheory.finitePlaceCompletionIsNonarchimedeanLocalField F v.val
      exact ClassFieldTheory.powerClassGroup_finite _ 6
        (A.finite_natCast_ne_zero v.val 6 (Or.inr (Or.inr rfl)))
  exact Finite.of_equiv (Vn F A 6) A.VnSixthEquiv.toEquiv.symm

theorem H_S6_alternating (A : SArithmeticData F) (x : A.V) : A.H_S6 x x = 1 := by
  apply hilbertRootsSixthCRT.injective
  rw [H_S6_coefficientCRT, map_one]
  apply Prod.ext
  · exact A.H_Sn_alternating 2 (Or.inl rfl) _
  · exact A.H_Sn_alternating 3 (Or.inr rfl) _

theorem H_S6_perfect (A : SArithmeticData F) : Function.Bijective A.H_S6 := by
  letI := A.V_finite
  have hinj : Function.Injective A.H_S6 := by
    intro x y hxy
    apply A.VnSixthCRT.injective
    apply Prod.ext
    · apply (A.H_Sn_perfect 2 (Or.inl rfl)).1
      apply MonoidHom.ext
      intro z
      have h := congrArg (fun f => (hilbertRootsSixthCRT
        (f (A.VnSixthCRT.symm (z, 1)))).1) hxy
      simpa only [H_S6_coefficientCRT, MulEquiv.apply_symm_apply] using h
    · apply (A.H_Sn_perfect 3 (Or.inr rfl)).1
      apply MonoidHom.ext
      intro z
      have h := congrArg (fun f => (hilbertRootsSixthCRT
        (f (A.VnSixthCRT.symm (1, z)))).2) hxy
      simpa only [H_S6_coefficientCRT, MulEquiv.apply_symm_apply] using h
  letI : HasEnoughRootsOfUnity F 6 :=
    { prim := ⟨_, A.primitive_root 6 (Or.inr (Or.inr rfl))⟩
      cyc := inferInstance }
  have hexp : Monoid.exponent A.V ∣ 6 :=
    Monoid.exponent_dvd_of_forall_pow_eq_one (powerQuotient_pow_eq_one A.G 6)
  letI : HasEnoughRootsOfUnity F (Monoid.exponent A.V) :=
    HasEnoughRootsOfUnity.of_dvd F hexp
  let e : (A.V →* rootsOfUnity 6 F) ≃ (A.V →* Fˣ) :=
    { toFun := fun f => (rootsOfUnity 6 F).subtype.comp f
      invFun := fun f => f.codRestrict (rootsOfUnity 6 F) (by
        intro a
        apply (mem_rootsOfUnity 6 _).2
        rw [← map_pow, powerQuotient_pow_eq_one A.G 6, map_one])
      left_inv := by intro f; ext a; rfl
      right_inv := by intro f; ext a; rfl }
  have hcard : Nat.card A.V = Nat.card (A.V →* rootsOfUnity 6 F) := by
    calc
      Nat.card A.V = Nat.card (A.V →* Fˣ) :=
        (CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity A.V F).symm
      _ = Nat.card (A.V →* rootsOfUnity 6 F) := (Nat.card_congr e).symm
  letI : Finite (A.V →* rootsOfUnity 6 F) :=
    Nat.finite_of_card_ne_zero (by
      rw [← hcard]
      exact (Nat.card_pos (α := A.V)).ne')
  exact (Nat.bijective_iff_injective_and_card A.H_S6).2 ⟨hinj, hcard⟩

end
end DedekindZetaZeroFree.SArithmeticData

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Units.SUnitLagrangianComplements
section






namespace DedekindZetaZeroFree

namespace IsotropicComplement

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
  [FiniteDimensional K M]

private lemma extend_disjoint (E B : Submodule K M) (hd : Disjoint E B)
    (x : M) (hx : x ∉ E ⊔ B) : Disjoint E (B ⊔ K ∙ x) := by
  rw [Submodule.disjoint_def]
  intro v hvE hv
  obtain ⟨b, hb, z, hz, rfl⟩ := Submodule.mem_sup.mp hv
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz
  by_cases ha : a = 0
  · subst a
    simp only [zero_smul, add_zero] at hvE ⊢
    exact (Submodule.disjoint_def.mp hd) b hvE hb
  · exfalso
    apply hx
    have haz : a • x ∈ E ⊔ B := by
      have : b + a • x - b ∈ E ⊔ B :=
        (E ⊔ B).sub_mem (Submodule.mem_sup_left hvE) (Submodule.mem_sup_right hb)
      simpa only [add_sub_cancel_left] using this
    have := (E ⊔ B).smul_mem a⁻¹ haz
    simpa [smul_smul, ha] using this

private lemma extend_isotropic (H : LinearMap.BilinForm K M) (hAlt : H.IsAlt)
    (B : Submodule K M) (hB : B ≤ H.orthogonal B)
    (x : M) (hx : x ∈ H.orthogonal B) :
    B ⊔ K ∙ x ≤ H.orthogonal (B ⊔ K ∙ x) := by
  intro v hv w hw
  obtain ⟨b, hb, z, hz, rfl⟩ := Submodule.mem_sup.mp hv
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz
  obtain ⟨c, hc, z, hz, rfl⟩ := Submodule.mem_sup.mp hw
  obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hz
  have hcb : H c b = 0 := hB hb c hc
  have hcx : H c x = 0 := hx c hc
  have hxb : H x b = 0 := hAlt.isRefl _ _ (hx b hb)
  simp [map_add, map_smul, hcb, hcx, hxb, hAlt.self_eq_zero]

end IsotropicComplement

open Module

theorem exists_lagrangian_complement
    (K M : Type*) [Field K] [AddCommGroup M] [Module K M]
    [FiniteDimensional K M]
    (H : LinearMap.BilinForm K M) (hAlt : H.IsAlt)
    (hPerfect : H.Nondegenerate) (E : Submodule K M)
    (hLagrangian : H.orthogonal E = E) :
    ∃ B : Submodule K M,
      IsCompl E B ∧ H.orthogonal B = B ∧
      (∀ x ∈ B, ∀ y ∈ B, H x y = 0) ∧
      (∀ v : M, ∃! p : E × B, (p.1 : M) + (p.2 : M) = v) := by
  classical
  let S : Set (Submodule K M) := {B | Disjoint E B ∧ B ≤ H.orthogonal B}
  have hS : S.Nonempty := ⟨⊥, disjoint_bot_right, bot_le⟩
  obtain ⟨B, ⟨hEB, hB⟩, hmax⟩ :=
    (set_has_maximal_iff_noetherian.mpr (inferInstance : IsNoetherian K M)) S hS
  have hle : H.orthogonal B ≤ E ⊔ B := by
    intro x hx
    by_contra hx'
    have hC : B ⊔ K ∙ x ∈ S :=
      ⟨IsotropicComplement.extend_disjoint E B hEB x hx', IsotropicComplement.extend_isotropic H hAlt B hB x hx⟩
    apply hmax (B ⊔ K ∙ x) hC
    refine lt_of_le_of_ne le_sup_left ?_
    intro heq
    apply hx'
    have hxB : x ∈ B := by
      rw [heq]
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)
    exact Submodule.mem_sup_right hxB
  have horth : H.orthogonal (E ⊔ B) = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro x hx
    have hxE : x ∈ E := by
      rw [← hLagrangian]
      exact H.orthogonal_le le_sup_left hx
    have hxB : x ∈ B := by
      rw [← H.orthogonal_orthogonal hPerfect hAlt.isRefl B]
      exact H.orthogonal_le hle hx
    exact Submodule.disjoint_def.mp hEB x hxE hxB
  have htop : E ⊔ B = ⊤ := by
    have := H.orthogonal_orthogonal hPerfect hAlt.isRefl (E ⊔ B)
    rw [horth, H.orthogonal_bot] at this
    exact this.symm
  have hc : IsCompl E B := ⟨hEB, codisjoint_iff.mpr htop⟩
  have hdimE := H.finrank_orthogonal hPerfect E
  rw [hLagrangian] at hdimE
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq E B
  rw [htop, hEB.eq_bot] at hdim
  simp only [finrank_top, finrank_bot, add_zero] at hdim
  have hdimB := H.finrank_orthogonal hPerfect B
  have heq : H.orthogonal B = B := by
    symm
    apply Submodule.eq_of_le_of_finrank_le hB
    omega
  refine ⟨B, hc, heq, ?_, fun v => Submodule.existsUnique_add_of_isCompl_prod hc v⟩
  intro x hx y hy
  exact hB hy x hx

namespace SArithmeticData

variable {F : Type} [Field F] [NumberField F]

def IsSelfOrthogonal (A : SArithmeticData F) (H : A.V → A.V → Fˣ)
    (L : Subgroup A.V) : Prop :=
  ∀ x : A.V, x ∈ L ↔ ∀ y : A.V, y ∈ L → H y x = 1

def IsIsotropic (A : SArithmeticData F) (H : A.V → A.V → Fˣ)
    (L : Subgroup A.V) : Prop :=
  ∀ x : A.V, x ∈ L → ∀ y : A.V, y ∈ L → H x y = 1

def IsSUnitIsotropicComplement (A : SArithmeticData F)
    (H : A.V → A.V → Fˣ) (B : Subgroup A.V) : Prop :=
  IsCompl A.E B ∧ A.IsIsotropic H B ∧
    (∀ v : A.V, ∃! p : A.E × B, (p.1 : A.V) * (p.2 : A.V) = v)

noncomputable section

abbrev PrimarySpace (A : SArithmeticData F) (ℓ : ℕ) :=
  AddSubgroup.torsionBy (Additive A.V) (ℓ : ℤ)

instance primaryModule (A : SArithmeticData F) (ℓ : ℕ) :
    Module (ZMod ℓ) (A.PrimarySpace ℓ) :=
  AddSubgroup.torsionBy.zmodModule

def primarySubspace (A : SArithmeticData F) (ℓ : ℕ) (B : Subgroup A.V) :
    Submodule (ZMod ℓ) (A.PrimarySpace ℓ) :=
  AddSubgroup.toZModSubmodule ℓ
    (B.toAddSubgroup.comap (A.PrimarySpace ℓ).subtype)

def PrimaryLagrangianComplementSpec (A : SArithmeticData F)
    (H : A.V → A.V → Fˣ) (B : Subgroup A.V) (ℓ : ℕ) : Prop :=
  IsCompl (A.primarySubspace ℓ A.E) (A.primarySubspace ℓ B) ∧
    (∀ x : A.PrimarySpace ℓ,
      x ∈ A.primarySubspace ℓ A.E ↔
        ∀ y : A.PrimarySpace ℓ, y ∈ A.primarySubspace ℓ A.E →
          H (Additive.toMul y.val) (Additive.toMul x.val) = 1) ∧
    (∀ x : A.PrimarySpace ℓ,
      x ∈ A.primarySubspace ℓ B ↔
        ∀ y : A.PrimarySpace ℓ, y ∈ A.primarySubspace ℓ B →
          H (Additive.toMul y.val) (Additive.toMul x.val) = 1)

end
end SArithmeticData
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Weil.IsotropicComplementSignCharacter
section






noncomputable section

open scoped NumberField
open NumberField

namespace DedekindZetaZeroFree
namespace SArithmeticData

variable {F : Type} [Field F] [NumberField F]

def weilSProduct (A : SArithmeticData F)
    (wInf : (v : InfinitePlace F) → v.Completionˣ → ℂ)
    (wFin : (v : {v // v ∈ A.Sf}) → (v.val.adicCompletion F)ˣ → ℂ)
    (x : A.G) : ℂ :=
  (∏ v : InfinitePlace F, wInf v (x.1 v)) *
    ∏ v : {v // v ∈ A.Sf}, wFin v (x.2 v)

def weilSCorrection (A : SArithmeticData F)
    (wInf : (v : InfinitePlace F) → v.Completionˣ → ℂ)
    (wFin : (v : {v // v ∈ A.Sf}) → (v.val.adicCompletion F)ˣ → ℂ)
    (x : A.G) : ℂ :=
  (A.weilSProduct wInf wFin x⁻¹)⁻¹

def WeilSStructuralLaws (A : SArithmeticData F)
    (H : A.V → A.V → Fˣ) (σ : F →+* ℂ)
    (wInf : (v : InfinitePlace F) → v.Completionˣ → ℂ)
    (wFin : (v : {v // v ∈ A.Sf}) → (v.val.adicCompletion F)ˣ → ℂ) : Prop :=
  (∀ v, wInf v 1 = 1) ∧ (∀ v, wFin v 1 = 1) ∧
  (∀ v a t, wInf v (a * t ^ 2) = wInf v a) ∧
  (∀ v a t, wFin v (a * t ^ 2) = wFin v a) ∧
  (∀ x : A.V, H x x = 1) ∧
  (∀ x y : A.G,
    A.weilSProduct wInf wFin x * A.weilSProduct wInf wFin y =
      σ ((H (QuotientGroup.mk' A.sixthPowers x)
        (QuotientGroup.mk' A.sixthPowers y) : Fˣ) : F) ^ 3 *
        A.weilSProduct wInf wFin (x * y))

private theorem weilSProduct_one (A : SArithmeticData F)
    (wInf : (v : InfinitePlace F) → v.Completionˣ → ℂ)
    (wFin : (v : {v // v ∈ A.Sf}) → (v.val.adicCompletion F)ˣ → ℂ)
    (hInf : ∀ v, wInf v 1 = 1) (hFin : ∀ v, wFin v 1 = 1) :
    A.weilSProduct wInf wFin 1 = 1 := by
  simp [weilSProduct, hInf, hFin]

private theorem weilSProduct_mul_sq (A : SArithmeticData F)
    (wInf : (v : InfinitePlace F) → v.Completionˣ → ℂ)
    (wFin : (v : {v // v ∈ A.Sf}) → (v.val.adicCompletion F)ˣ → ℂ)
    (hInf : ∀ v a t, wInf v (a * t ^ 2) = wInf v a)
    (hFin : ∀ v a t, wFin v (a * t ^ 2) = wFin v a) (x t : A.G) :
    A.weilSProduct wInf wFin (x * t ^ 2) = A.weilSProduct wInf wFin x := by
  simp [weilSProduct, hInf, hFin]

theorem weilSProduct_sign_of_structural_laws (A : SArithmeticData F)
    (H : A.V → A.V → Fˣ) (σ : F →+* ℂ)
    (wInf : (v : InfinitePlace F) → v.Completionˣ → ℂ)
    (wFin : (v : {v // v ∈ A.Sf}) → (v.val.adicCompletion F)ˣ → ℂ)
    (h : A.WeilSStructuralLaws H σ wInf wFin) (x : A.G) :
    A.weilSProduct wInf wFin x = 1 ∨ A.weilSProduct wInf wFin x = -1 := by
  rcases h with ⟨hInf, hFin, hInfSq, hFinSq, hAlt, hMul⟩
  have hSq : A.weilSProduct wInf wFin (x * x) = 1 := by
    simpa only [one_mul, pow_two] using
      (weilSProduct_mul_sq A wInf wFin hInfSq hFinSq 1 x).trans
        (weilSProduct_one A wInf wFin hInf hFin)
  apply sq_eq_one_iff.mp
  simpa [pow_two, hAlt, hSq] using hMul x x

set_option maxHeartbeats 1000000 in
private theorem weilSProduct_eq_of_mk_eq (A : SArithmeticData F)
    (H : A.V → A.V → Fˣ) (σ : F →+* ℂ)
    (wInf : (v : InfinitePlace F) → v.Completionˣ → ℂ)
    (wFin : (v : {v // v ∈ A.Sf}) → (v.val.adicCompletion F)ˣ → ℂ)
    (h : A.WeilSStructuralLaws H σ wInf wFin) (x y : A.G)
    (heq : QuotientGroup.mk' A.sixthPowers x = QuotientGroup.mk' A.sixthPowers y) :
    A.weilSProduct wInf wFin x = A.weilSProduct wInf wFin y := by
  obtain ⟨z, hz, rfl⟩ := (QuotientGroup.mk'_eq_mk' A.sixthPowers).mp heq
  obtain ⟨t, rfl⟩ := hz
  change A.weilSProduct wInf wFin x = A.weilSProduct wInf wFin (x * t ^ 6)
  rw [show t ^ (6 : ℕ) = (t ^ 3) ^ 2 by rw [← pow_mul]]
  exact (weilSProduct_mul_sq A wInf wFin h.2.2.1 h.2.2.2.1 x (t ^ 3)).symm

set_option maxHeartbeats 1500000 in

theorem exists_weilBCharacter_of_structural_laws (A : SArithmeticData F)
    (H : A.V → A.V → Fˣ) (σ : F →+* ℂ)
    (B : Subgroup A.V) (hB : A.IsSUnitIsotropicComplement H B)
    (wInf : (v : InfinitePlace F) → v.Completionˣ → ℂ)
    (wFin : (v : {v // v ∈ A.Sf}) → (v.val.adicCompletion F)ˣ → ℂ)
    (h : A.WeilSStructuralLaws H σ wInf wFin) :
    ∃ c : B →* ℂ,
      (∀ b : B, c b = 1 ∨ c b = -1) ∧
      (∀ (x : A.G) (hx : QuotientGroup.mk' A.sixthPowers x ∈ B),
        c ⟨QuotientGroup.mk' A.sixthPowers x, hx⟩ =
          A.weilSCorrection wInf wFin x) := by
  classical
  let r : A.V → A.G := fun v => (QuotientGroup.mk'_surjective A.sixthPowers v).choose
  have hr (v : A.V) : QuotientGroup.mk' A.sixthPowers (r v) = v :=
    (QuotientGroup.mk'_surjective A.sixthPowers v).choose_spec
  let W : A.V → ℂ := fun v => A.weilSProduct wInf wFin (r v)
  have hW (x : A.G) : W (QuotientGroup.mk' A.sixthPowers x) =
      A.weilSProduct wInf wFin x :=
    weilSProduct_eq_of_mk_eq A H σ wInf wFin h _ _ (hr _)
  have hWone : W 1 = 1 := by
    simpa only [map_one] using (hW 1).trans (weilSProduct_one A wInf wFin h.1 h.2.1)
  have hWmul (b d : B) : W ((b : A.V) * (d : A.V)) = W b * W d := by
    have hm := h.2.2.2.2.2 (r b) (r d)
    rw [hr, hr, hB.2.1 _ b.property _ d.property] at hm
    have hrep : W ((b : A.V) * (d : A.V)) =
        A.weilSProduct wInf wFin (r b * r d) := by
      simpa only [map_mul, hr] using hW (r b * r d)
    simpa only [W, Units.val_one, map_one, one_pow, one_mul, ← hrep] using hm.symm
  let c : B →* ℂ := {
    toFun := fun b => (W ((b⁻¹ : B) : A.V))⁻¹
    map_one' := by simp [hWone]
    map_mul' := by
      intro b d
      change (W (((b * d)⁻¹ : B) : A.V))⁻¹ =
        (W ((b⁻¹ : B) : A.V))⁻¹ * (W ((d⁻¹ : B) : A.V))⁻¹
      rw [mul_inv_rev, Subgroup.coe_mul, hWmul]
      exact mul_inv_rev (W (d⁻¹ : B)) (W (b⁻¹ : B)) }
  refine ⟨c, ?_, ?_⟩
  · intro b
    rcases weilSProduct_sign_of_structural_laws A H σ wInf wFin h (r ((b⁻¹ : B) : A.V))
      with hb | hb
    · exact Or.inl (by
        change (A.weilSProduct wInf wFin (r ((b⁻¹ : B) : A.V)))⁻¹ = 1
        rw [hb, inv_one])
    · exact Or.inr (by
        change (A.weilSProduct wInf wFin (r ((b⁻¹ : B) : A.V)))⁻¹ = -1
        rw [hb, inv_neg, inv_one])
  · intro x hx
    change (W ((QuotientGroup.mk' A.sixthPowers x)⁻¹))⁻¹ =
      (A.weilSProduct wInf wFin x⁻¹)⁻¹
    rw [← map_inv, hW]

end SArithmeticData
end DedekindZetaZeroFree

end

end
