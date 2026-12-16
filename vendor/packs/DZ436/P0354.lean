-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0338
public import DZ436.P0292

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Metaplectic.Torus.FiniteTensorRealizations
section







open scoped NumberField Classical ComplexOrder
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.KPGlobalTorusFiniteStages
noncomputable section
set_option autoImplicit false

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

abbrev D := KPGlobalCubicIdelePairing.D F
abbrev E := KPGlobalTorusFunctionData.E F ζ hζ
abbrev A := KPGlobalPrincipalCubicLagrangian.A F
abbrev R := KPGlobalCenterRationalCharacter.R F ζ hζ
abbrev M (P : KPGlobalProductPolarizationCharacter.CompatibleLocalData F ζ hζ) :=
  KPGlobalProductPolarizationCharacter.M F ζ hζ P
abbrev B (P : KPGlobalProductPolarizationCharacter.CompatibleLocalData F ζ hζ) :=
  KPGlobalProductPolarizationCharacter.B F ζ hζ P
abbrev pD := KPGlobalProductPolarizationCharacter.pD F ζ hζ
abbrev J (P : KPGlobalProductPolarizationCharacter.CompatibleLocalData F ζ hζ) :=
  KPGlobalProductPolarizationCharacter.J F ζ hζ P

def rationalUnitValue (r : R F ζ hζ) : ℂˣ :=
  KPGlobalCenterRationalCharacter.lambdaR F ζ hζ r /
    KPGlobalCenterRationalCharacter.positiveComplex
      (KPGlobalCenterRationalCharacter.nu F ζ hζ r.val)

def productUnitValue (P : KPGlobalProductPolarizationCharacter.CompatibleLocalData F ζ hζ)
    (T : KPGlobalProductPolarizationCharacter.FiniteAdjustment F ζ hζ P)
    (b : B F ζ hζ P) : ℂˣ :=
  KPGlobalProductPolarizationCharacter.lambdaB F ζ hζ P T b /
    KPGlobalCenterRationalCharacter.positiveComplex
      (KPGlobalCenterRationalCharacter.nu F ζ hζ b.val)

def rationalUnitCharacter : R F ζ hζ →ₜ* ℂˣ where
  toFun := rationalUnitValue F ζ hζ
  map_one' := by simp [rationalUnitValue]
  map_mul' := by intros; simp [rationalUnitValue, map_mul, mul_div_mul_comm]
  continuous_toFun := by
    apply (KPGlobalCenterRationalCharacter.lambdaR F ζ hζ).continuous.mul
    apply Continuous.inv
    exact (Units.continuous_map (Complex.continuous_ofReal.comp NNReal.continuous_coe)).comp
      ((KPGlobalCenterRationalCharacter.nu_continuous F ζ hζ).comp continuous_subtype_val)

def productUnitCharacter (P : KPGlobalProductPolarizationCharacter.CompatibleLocalData F ζ hζ)
    (T : KPGlobalProductPolarizationCharacter.FiniteAdjustment F ζ hζ P) :
    B F ζ hζ P →ₜ* ℂˣ where
  toFun := productUnitValue F ζ hζ P T
  map_one' := by simp [productUnitValue]
  map_mul' := by intros; simp [productUnitValue, map_mul, mul_div_mul_comm]
  continuous_toFun := by
    apply (KPGlobalProductPolarizationCharacter.lambdaB F ζ hζ P T).continuous.mul
    apply Continuous.inv
    exact (Units.continuous_map (Complex.continuous_ofReal.comp NNReal.continuous_coe)).comp
      ((KPGlobalCenterRationalCharacter.nu_continuous F ζ hζ).comp continuous_subtype_val)

def annihilator (H : Subgroup (D F)) : Subgroup (D F) where
  carrier := {x | ∀ y ∈ H, KPGlobalCubicIdelePairing.beta3 F ζ hζ x y = 1}
  one_mem' := by
    intro y hy
    have h := (KPGlobalCubicIdelePairing.beta3_bilinear F ζ hζ).1 1 1 y
    simpa using (mul_left_cancel (show
      KPGlobalCubicIdelePairing.beta3 F ζ hζ 1 y * KPGlobalCubicIdelePairing.beta3 F ζ hζ 1 y =
      KPGlobalCubicIdelePairing.beta3 F ζ hζ 1 y * 1 by simpa using h.symm))
  mul_mem' := by
    intro x z hx hz y hy
    rw [(KPGlobalCubicIdelePairing.beta3_bilinear F ζ hζ).1, hx y hy, hz y hy, one_mul]
  inv_mem' := by
    intro x hx y hy
    have h := (KPGlobalCubicIdelePairing.beta3_bilinear F ζ hζ).1 x x⁻¹ y
    have h1 := (KPGlobalCubicIdelePairing.beta3_bilinear F ζ hζ).1 1 1 y
    have he : KPGlobalCubicIdelePairing.beta3 F ζ hζ 1 y = 1 := by
      exact mul_left_cancel (show KPGlobalCubicIdelePairing.beta3 F ζ hζ 1 y *
        KPGlobalCubicIdelePairing.beta3 F ζ hζ 1 y =
        KPGlobalCubicIdelePairing.beta3 F ζ hζ 1 y * 1 by simpa using h1.symm)
    simpa [hx y hy, he] using h.symm

structure Level (P : KPGlobalProductPolarizationCharacter.CompatibleLocalData F ζ hζ) where
  K : Subgroup (D F)
  inside : K ≤ M F ζ hζ P
  compact : IsCompact (K : Set (D F))
  open' : IsOpen (K : Set (D F))
  transverse : K ⊓ A F = ⊥

instance (P : KPGlobalProductPolarizationCharacter.CompatibleLocalData F ζ hζ) :
    LE (Level F ζ hζ P) := ⟨fun L L' => L'.K ≤ L.K⟩

 def pairingKernel (y : D F) : Subgroup (D F) where
  carrier := {x | KPGlobalCubicIdelePairing.beta3 F ζ hζ x y = 1}
  one_mem' := (annihilator F ζ hζ ⊤).one_mem y (by trivial)
  mul_mem' := by
    intro x z hx hz
    change KPGlobalCubicIdelePairing.beta3 F ζ hζ (x * z) y = 1
    change KPGlobalCubicIdelePairing.beta3 F ζ hζ x y = 1 at hx
    change KPGlobalCubicIdelePairing.beta3 F ζ hζ z y = 1 at hz
    rw [(KPGlobalCubicIdelePairing.beta3_bilinear F ζ hζ).1, hx, hz, one_mul]
  inv_mem' := by
    intro x hx
    change KPGlobalCubicIdelePairing.beta3 F ζ hζ x y = 1 at hx
    have h := (KPGlobalCubicIdelePairing.beta3_bilinear F ζ hζ).1 x x⁻¹ y
    have h1 := (annihilator F ζ hζ ⊤).one_mem y (by trivial)
    simpa [hx, h1] using h.symm

private theorem pairingKernel_open (y : D F) :
    IsOpen (pairingKernel F ζ hζ y : Set (D F)) := by
  letI : TopologicalSpace (rootsOfUnity 3 F) := ⊥
  letI : DiscreteTopology (rootsOfUnity 3 F) := ⟨rfl⟩
  exact (isOpen_discrete ({1} : Set (rootsOfUnity 3 F))).preimage
    ((KPGlobalCubicIdelePairing.beta3_continuous F ζ hζ).comp
      (continuous_id.prodMk continuous_const))

private theorem small_level_exists
    (P : KPGlobalProductPolarizationCharacter.CompatibleLocalData F ζ hζ)
    (U : Subgroup (D F)) (hU : U ≤ M F ζ hζ P)
    (hOpen : IsOpen (U : Set (D F))) :
    ∃ L : Level F ζ hζ P, L.K ≤ U := by
  letI : Finite (J F ζ hζ P) := KPGlobalProductPolarizationCharacter.J_finite F ζ hζ P
  have hsep : ∀ j : J F ζ hζ P, ∃ y : D F,
      j.val ≠ 1 → KPGlobalCubicIdelePairing.beta3 F ζ hζ j.val y ≠ 1 := by
    intro j
    by_cases hj : j.val = 1
    · exact ⟨1, fun h => (h hj).elim⟩
    · have hn : ¬ ∀ y : D F, KPGlobalCubicIdelePairing.beta3 F ζ hζ j.val y = 1 := by
        intro hh
        exact hj ((KPGlobalCubicIdelePairing.beta3_radical_zero F ζ hζ j.val).mp hh)
      obtain ⟨y, hy⟩ := not_forall.mp hn
      exact ⟨y, fun _ => hy⟩
  choose y hy using hsep
  let K : Subgroup (D F) := U ⊓ ⨅ j : J F ζ hζ P, pairingKernel F ζ hζ (y j)
  have hKO : IsOpen (K : Set (D F)) := by
    change IsOpen ((U : Set (D F)) ∩ ↑(⨅ j : J F ζ hζ P, pairingKernel F ζ hζ (y j)))
    rw [Subgroup.coe_iInf]
    exact hOpen.inter (isOpen_iInter_of_finite (fun j => pairingKernel_open F ζ hζ (y j)))
  have hKM : K ≤ M F ζ hζ P := inf_le_left.trans hU
  refine ⟨⟨K, hKM, ?_, hKO, ?_⟩, inf_le_left⟩
  · exact (KPGlobalProductPolarizationCharacter.M_compact_open F ζ hζ P).1.of_isClosed_subset
      (K.isClosed_of_isOpen hKO) hKM
  · apply le_antisymm _ bot_le
    intro x hx
    let j : J F ζ hζ P := ⟨x, hx.2, hKM hx.1⟩
    have he : KPGlobalCubicIdelePairing.beta3 F ζ hζ x (y j) = 1 :=
      (Subgroup.mem_iInf.mp hx.1.2) j
    exact by
      change x = 1
      by_contra hn
      exact hy j hn he

theorem levels_nonempty (P : KPGlobalProductPolarizationCharacter.CompatibleLocalData F ζ hζ) :
    Nonempty (Level F ζ hζ P) := by
  obtain ⟨L, _⟩ := small_level_exists F ζ hζ P (M F ζ hζ P) le_rfl
    (KPGlobalProductPolarizationCharacter.M_compact_open F ζ hζ P).2
  exact ⟨L⟩

theorem levels_directed (P : KPGlobalProductPolarizationCharacter.CompatibleLocalData F ζ hζ)
    (L L' : Level F ζ hζ P) :
    ∃ L'' : Level F ζ hζ P, L ≤ L'' ∧ L' ≤ L'' := by
  refine ⟨⟨L.K ⊓ L'.K, inf_le_left.trans L.inside, ?_,
    L.open'.inter L'.open', ?_⟩, (show L.K ⊓ L'.K ≤ L.K from inf_le_left),
    (show L.K ⊓ L'.K ≤ L'.K from inf_le_right)⟩
  · exact L.compact.inter_right (L'.K.isClosed_of_isOpen L'.open')
  · exact le_antisymm ((inf_le_inf_right (A F) inf_le_left).trans L.transverse.le) bot_le

theorem level_isotropic (P : KPGlobalProductPolarizationCharacter.CompatibleLocalData F ζ hζ)
    (L : Level F ζ hζ P) : L.K ≤ annihilator F ζ hζ L.K := by
  intro x hx y hy
  exact (KPGlobalProductPolarizationCharacter.M_maximal_isotropic F ζ hζ P).1
    x (L.inside hx) y (L.inside hy)

 def betaLeft (y : D F) : D F →* rootsOfUnity 3 F where
  toFun x := KPGlobalCubicIdelePairing.beta3 F ζ hζ x y
  map_one' := (annihilator F ζ hζ ⊤).one_mem y (by trivial)
  map_mul' x z := (KPGlobalCubicIdelePairing.beta3_bilinear F ζ hζ).1 x z y

 theorem beta_symmetric_one (x y : D F)
    (h : KPGlobalCubicIdelePairing.beta3 F ζ hζ x y = 1) :
    KPGlobalCubicIdelePairing.beta3 F ζ hζ y x = 1 := by
  have hb := KPGlobalCubicIdelePairing.beta3_bilinear F ζ hζ
  have hh := hb.2.2 (x * y)
  rw [hb.1, hb.2.1, hb.2.1, hb.2.2, hb.2.2, h] at hh
  simpa using hh

private theorem product_orthogonal_iff
    (P : KPGlobalProductPolarizationCharacter.CompatibleLocalData F ζ hζ) (x : D F) :
    (∀ y ∈ M F ζ hζ P, KPGlobalCubicIdelePairing.beta3 F ζ hζ x y = 1) ↔ x ∈ M F ζ hζ P := by
  constructor
  · intro hx
    have hb := KPGlobalCubicIdelePairing.beta3_bilinear F ζ hζ
    have hm := KPGlobalProductPolarizationCharacter.M_maximal_isotropic F ζ hζ P
    have hi : ∀ a ∈ M F ζ hζ P ⊔ Subgroup.zpowers x,
        ∀ b ∈ M F ζ hζ P ⊔ Subgroup.zpowers x,
          KPGlobalCubicIdelePairing.beta3 F ζ hζ a b = 1 := by
      intro a ha b hb'
      obtain ⟨m, hm', z, hz, rfl⟩ := Subgroup.mem_sup.mp ha
      obtain ⟨n, hn, w, hw, rfl⟩ := Subgroup.mem_sup.mp hb'
      obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
      obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hw
      have hxn : KPGlobalCubicIdelePairing.beta3 F ζ hζ (x ^ i) n = 1 := by
        change betaLeft F ζ hζ n (x ^ i) = 1
        rw [map_zpow]
        change KPGlobalCubicIdelePairing.beta3 F ζ hζ x n ^ i = 1
        rw [hx n hn, one_zpow]
      have hxm : KPGlobalCubicIdelePairing.beta3 F ζ hζ m (x ^ j) = 1 := by
        apply beta_symmetric_one F ζ hζ
        change betaLeft F ζ hζ m (x ^ j) = 1
        rw [map_zpow]
        change KPGlobalCubicIdelePairing.beta3 F ζ hζ x m ^ j = 1
        rw [hx m hm', one_zpow]
      have hxx : KPGlobalCubicIdelePairing.beta3 F ζ hζ (x ^ i) (x ^ j) = 1 := by
        have hxxj : KPGlobalCubicIdelePairing.beta3 F ζ hζ x (x ^ j) = 1 := by
          apply beta_symmetric_one F ζ hζ
          change betaLeft F ζ hζ x (x ^ j) = 1
          rw [map_zpow]
          change KPGlobalCubicIdelePairing.beta3 F ζ hζ x x ^ j = 1
          rw [hb.2.2, one_zpow]
        change betaLeft F ζ hζ (x ^ j) (x ^ i) = 1
        rw [map_zpow]
        change KPGlobalCubicIdelePairing.beta3 F ζ hζ x (x ^ j) ^ i = 1
        rw [hxxj, one_zpow]
      rw [hb.1, hb.2.1, hb.2.1, hm.1 m hm' n hn, hxn, hxm, hxx]
      simp
    have he := hm.2 (M F ζ hζ P ⊔ Subgroup.zpowers x) le_sup_left hi
    change x ∈ KPGlobalProductPolarizationCharacter.M F ζ hζ P
    rw [← he]
    exact (show Subgroup.zpowers x ≤ M F ζ hζ P ⊔ Subgroup.zpowers x from le_sup_right)
      (Subgroup.mem_zpowers x)
  · intro hx y hy
    exact (KPGlobalProductPolarizationCharacter.M_maximal_isotropic F ζ hζ P).1 x hx y hy

 def betaRight (x : D F) : D F →* rootsOfUnity 3 F where
  toFun y := KPGlobalCubicIdelePairing.beta3 F ζ hζ x y
  map_one' := by
    have h := beta_symmetric_one F ζ hζ 1 x ((betaLeft F ζ hζ x).map_one)
    exact h
  map_mul' y z := (KPGlobalCubicIdelePairing.beta3_bilinear F ζ hζ).2.1 x y z

private theorem product_in_annihilator
    (P : KPGlobalProductPolarizationCharacter.CompatibleLocalData F ζ hζ)
    (L : Level F ζ hζ P) : M F ζ hζ P ≤ annihilator F ζ hζ L.K := by
  intro x hx y hy
  exact (KPGlobalProductPolarizationCharacter.M_maximal_isotropic F ζ hζ P).1 x hx y (L.inside hy)

private theorem annihilator_quotient_product_finite
    (P : KPGlobalProductPolarizationCharacter.CompatibleLocalData F ζ hζ)
    (L : Level F ζ hζ P) :
    Finite ((annihilator F ζ hζ L.K) ⧸ ((M F ζ hζ P).comap (annihilator F ζ hζ L.K).subtype)) := by
  let N := annihilator F ζ hζ L.K
  let H := (M F ζ hζ P).comap N.subtype
  let KM := L.K.comap (M F ζ hζ P).subtype
  letI : CompactSpace (M F ζ hζ P) := isCompact_iff_compactSpace.mp
    (KPGlobalProductPolarizationCharacter.M_compact_open F ζ hζ P).1
  letI : Finite ((M F ζ hζ P) ⧸ KM) :=
    Subgroup.quotient_finite_of_isOpen KM (L.open'.preimage continuous_subtype_val)
  let value : N → ((M F ζ hζ P) ⧸ KM) → rootsOfUnity 3 F := fun x =>
    QuotientGroup.lift KM ((betaRight F ζ hζ x.val).comp (M F ζ hζ P).subtype)
      (by intro k hk; exact x.property k.val hk)
  let φ : N →* (((M F ζ hζ P) ⧸ KM) → rootsOfUnity 3 F) :=
    { toFun := value
      map_one' := by
        funext z
        induction z using QuotientGroup.induction_on with
        | H m => exact (betaLeft F ζ hζ m.val).map_one
      map_mul' := by
        intro x y
        funext z
        induction z using QuotientGroup.induction_on with
        | H m => exact (KPGlobalCubicIdelePairing.beta3_bilinear F ζ hζ).1 x.val y.val m.val }
  have hker : H ≤ φ.ker := by
    intro x hx
    funext z
    induction z using QuotientGroup.induction_on with
    | H m => exact (KPGlobalProductPolarizationCharacter.M_maximal_isotropic F ζ hζ P).1 x.val hx m.val m.property
  let ψ := QuotientGroup.lift H φ hker
  apply Finite.of_injective ψ
  apply (injective_iff_map_eq_one ψ).mpr
  intro z
  induction z using QuotientGroup.induction_on with
  | H x =>
    intro hx
    apply (QuotientGroup.eq_one_iff x).mpr
    apply (product_orthogonal_iff F ζ hζ P x.val).mp
    intro m hm
    exact congrFun hx (QuotientGroup.mk' KM ⟨m, hm⟩)

theorem annihilator_compact_open
    (P : KPGlobalProductPolarizationCharacter.CompatibleLocalData F ζ hζ)
    (L : Level F ζ hζ P) :
    IsCompact (annihilator F ζ hζ L.K : Set (D F)) ∧
      IsOpen (annihilator F ζ hζ L.K : Set (D F)) := by
  have hMN := product_in_annihilator F ζ hζ P L
  have hOpen : IsOpen (annihilator F ζ hζ L.K : Set (D F)) :=
    Subgroup.isOpen_mono hMN (KPGlobalProductPolarizationCharacter.M_compact_open F ζ hζ P).2
  refine ⟨?_, hOpen⟩
  let N := annihilator F ζ hζ L.K
  let H := (M F ζ hζ P).comap N.subtype
  letI : Finite (N ⧸ H) := annihilator_quotient_product_finite F ζ hζ P L
  have hs : ∀ z : N ⧸ H, ∃ x : N, QuotientGroup.mk' H x = z := QuotientGroup.mk'_surjective H
  choose reps hreps using hs
  have he : (N : Set (D F)) = ⋃ z : N ⧸ H,
      (fun m : D F => (reps z).val * m) '' (M F ζ hζ P : Set (D F)) := by
    ext x
    constructor
    · intro hx
      let n : N := ⟨x, hx⟩
      let z := QuotientGroup.mk' H n
      have hh : QuotientGroup.mk' H (reps z) = QuotientGroup.mk' H n := hreps z
      have hm : (reps z).val⁻¹ * x ∈ M F ζ hζ P :=
        (QuotientGroup.eq (a := reps z) (b := n)).mp hh
      exact Set.mem_iUnion.mpr ⟨z, (reps z).val⁻¹ * x, hm, mul_inv_cancel_left _ _⟩
    · intro hx
      obtain ⟨z, m, hm, rfl⟩ := Set.mem_iUnion.mp hx
      exact N.mul_mem (reps z).property (hMN hm)
  rw [he]
  exact isCompact_iUnion (fun z => (KPGlobalProductPolarizationCharacter.M_compact_open F ζ hζ P).1.image
    (continuous_const.mul continuous_id))

abbrev symplecticQuotient (P : KPGlobalProductPolarizationCharacter.CompatibleLocalData F ζ hζ)
    (L : Level F ζ hζ P) :=
  (annihilator F ζ hζ L.K) ⧸ (L.K.comap (annihilator F ζ hζ L.K).subtype)

def quotientClass (P : KPGlobalProductPolarizationCharacter.CompatibleLocalData F ζ hζ)
    (L : Level F ζ hζ P) (x : annihilator F ζ hζ L.K) :
    symplecticQuotient F ζ hζ P L :=
  QuotientGroup.mk' _ x

theorem quotient_finite (P : KPGlobalProductPolarizationCharacter.CompatibleLocalData F ζ hζ)
    (L : Level F ζ hζ P) : Finite (symplecticQuotient F ζ hζ P L) := by
  letI : CompactSpace (annihilator F ζ hζ L.K) :=
    isCompact_iff_compactSpace.mp (annihilator_compact_open F ζ hζ P L).1
  exact Subgroup.quotient_finite_of_isOpen _
    (L.open'.preimage continuous_subtype_val)

theorem product_inside_annihilator
    (P : KPGlobalProductPolarizationCharacter.CompatibleLocalData F ζ hζ)
    (L : Level F ζ hζ P) : M F ζ hζ P ≤ annihilator F ζ hζ L.K := by
  intro x hx y hy
  exact (KPGlobalProductPolarizationCharacter.M_maximal_isotropic F ζ hζ P).1
    x hx y (L.inside hy)

structure CompatibleModelData where
  localData : KPGlobalProductPolarizationCharacter.CompatibleLocalData F ζ hζ
  adjustment : KPGlobalProductPolarizationCharacter.FiniteAdjustment F ζ hζ localData
  agrees : ∀ (b : B F ζ hζ localData) (r : R F ζ hζ), b.val = r.val →
    KPGlobalProductPolarizationCharacter.lambdaB F ζ hζ localData adjustment b =
      KPGlobalCenterRationalCharacter.lambdaR F ζ hζ r

instance : Coe (CompatibleModelData F ζ hζ)
    (KPGlobalProductPolarizationCharacter.CompatibleLocalData F ζ hζ) := ⟨fun P => P.localData⟩

def compatibleAdjustment (P : CompatibleModelData F ζ hζ) := P.adjustment

def rationalModel : KPGlobalTorusFunctionData.Polarization F ζ hζ where
  H := R F ζ hζ
  closed := KPGlobalCenterRationalCharacter.R_closed F ζ hζ
  abelian := by
    intro h k
    apply Subtype.ext
    exact (KPGlobalCenterRationalCharacter.R_maximal_abelian F ζ hζ).1 h.val h.property k.val k.property
  contains_center := by
    exact le_sup_right
  character := rationalUnitCharacter F ζ hζ

def productModel
    (P : CompatibleModelData F ζ hζ) :
    KPGlobalTorusFunctionData.Polarization F ζ hζ where
  H := B F ζ hζ P
  closed := KPGlobalProductPolarizationCharacter.B_closed F ζ hζ P
  abelian := by
    intro h k
    apply Subtype.ext
    exact (KPGlobalProductPolarizationCharacter.B_maximal_abelian F ζ hζ P).1 h.val h.property k.val k.property
  contains_center := KPGlobalProductPolarizationCharacter.center_le_B F ζ hζ P
  character := productUnitCharacter F ζ hζ P (compatibleAdjustment F ζ hζ P)

def stageDomain
    (P : CompatibleModelData F ζ hζ)
    (L : Level F ζ hζ P) : Subgroup (E F ζ hζ) :=
  (annihilator F ζ hζ L.K).comap (pD F ζ hζ)

def phaseGroup
    (P : CompatibleModelData F ζ hζ)
    (L : Level F ζ hζ P) : Subgroup (E F ζ hζ) := L.K.comap (pD F ζ hζ)

theorem phase_inside_product
    (P : CompatibleModelData F ζ hζ)
    (L : Level F ζ hζ P) : phaseGroup F ζ hζ P L ≤ B F ζ hζ P := by
  intro g hg
  exact L.inside hg

theorem phase_inside_domain
    (P : CompatibleModelData F ζ hζ)
    (L : Level F ζ hζ P) : phaseGroup F ζ hζ P L ≤ stageDomain F ζ hζ P L := by
  intro g hg
  exact level_isotropic F ζ hζ P L hg

def phaseCharacter
    (P : CompatibleModelData F ζ hζ)
    (L : Level F ζ hζ P) : phaseGroup F ζ hζ P L →* ℂˣ :=
  (productUnitCharacter F ζ hζ P (compatibleAdjustment F ζ hζ P)).toMonoidHom.comp
    (Subgroup.inclusion (phase_inside_product F ζ hζ P L))

def phaseElement
    (P : CompatibleModelData F ζ hζ)
    (L : Level F ζ hζ P) (k : phaseGroup F ζ hζ P L) : stageDomain F ζ hζ P L :=
  ⟨k.val, phase_inside_domain F ζ hζ P L k.property⟩

def RestrictedSections
    (P : CompatibleModelData F ζ hζ)
    (L : Level F ζ hζ P) (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ) :
    Submodule ℂ (stageDomain F ζ hζ P L → ℂ) where
  carrier := {f |
    (∀ (h : Q.H.comap (stageDomain F ζ hζ P L).subtype)
        (x : stageDomain F ζ hζ P L),
      f (h.val * x) = (Q.character ⟨h.val.val, h.property⟩ : ℂ) * f x) ∧
    (∀ (k : phaseGroup F ζ hζ P L) (x : stageDomain F ζ hζ P L),
      f (x * phaseElement F ζ hζ P L k) =
        (phaseCharacter F ζ hζ P L k : ℂ) * f x)}
  zero_mem' := by constructor <;> intros <;> simp
  add_mem' := by
    intro f g hf hg
    constructor
    · intro h x; simp [hf.1 h x, hg.1 h x, mul_add]
    · intro k x; simp [hf.2 k x, hg.2 k x, mul_add]
  smul_mem' := by
    intro c f hf
    constructor
    · intro h x; simp only [Pi.smul_apply, smul_eq_mul, hf.1 h x]; ring
    · intro k x; simp only [Pi.smul_apply, smul_eq_mul, hf.2 k x]; ring

def saturatedDomain
    (P : CompatibleModelData F ζ hζ)
    (L : Level F ζ hζ P) (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ) :
    Set (E F ζ hζ) :=
  {g | ∃ (h : Q.H) (x : stageDomain F ζ hζ P L), g = h.val * x.val}

def Stage
    (P : CompatibleModelData F ζ hζ)
    (L : Level F ζ hζ P) (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ) :
    Submodule ℂ (KPGlobalTorusFunctionData.TorusFunctions F ζ hζ Q) where
  carrier := {f |
    (∀ g, g ∉ saturatedDomain F ζ hζ P L Q → f.val g = 0) ∧
    (∀ (k : phaseGroup F ζ hζ P L) (x : stageDomain F ζ hζ P L),
      f.val (x.val * k.val) = (phaseCharacter F ζ hζ P L k : ℂ) * f.val x.val)}
  zero_mem' := by constructor <;> intros <;> simp
  add_mem' := by
    intro f g hf hg
    constructor
    · intro x hx; simp [hf.1 x hx, hg.1 x hx]
    · intro k x; simp [hf.2 k x, hg.2 k x, mul_add]
  smul_mem' := by
    intro c f hf
    constructor
    · intro x hx; simp [hf.1 x hx]
    · intro k x; simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul,
        hf.2 k x]; ring

def restriction
    (P : CompatibleModelData F ζ hζ)
    (L : Level F ζ hζ P) (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ) :
    Stage F ζ hζ P L Q →ₗ[ℂ] RestrictedSections F ζ hζ P L Q where
  toFun f := ⟨fun x => f.val.val x.val, by
    constructor
    · intro h x
      exact f.val.property ⟨h.val.val, h.property⟩ x.val
    · intro k x
      exact f.property.2 k x⟩
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

 def covarianceExtension {G : Type*} [Group G] (H S : Subgroup G)
    (χ : H →* ℂˣ) (f : S → ℂ) (g : G) : ℂ :=
  if hg : ∃ (h : H) (x : S), g = h.val * x.val then
    (χ (Classical.choose hg) : ℂ) * f (Classical.choose (Classical.choose_spec hg))
  else 0

private theorem covarianceExtension_formula {G : Type*} [Group G] (H S : Subgroup G)
    (χ : H →* ℂˣ) (f : S → ℂ)
    (hf : ∀ (h : H.comap S.subtype) (x : S),
      f (h.val * x) = (χ ⟨h.val.val, h.property⟩ : ℂ) * f x)
    (h : H) (x : S) : covarianceExtension H S χ f (h.val * x.val) = (χ h : ℂ) * f x := by
  have hg : ∃ (a : H) (y : S), h.val * x.val = a.val * y.val := ⟨h, x, rfl⟩
  rw [covarianceExtension, dif_pos hg]
  let a := Classical.choose hg
  let y := Classical.choose (Classical.choose_spec hg)
  have he : h.val * x.val = a.val * y.val := Classical.choose_spec (Classical.choose_spec hg)
  have hk : a.val⁻¹ * h.val = y.val * x.val⁻¹ := by
    have hh := congrArg (fun g => a.val⁻¹ * g * x.val⁻¹) he
    simpa only [mul_assoc, mul_inv_cancel, mul_one, inv_mul_cancel_left] using hh
  let k : H.comap S.subtype := ⟨⟨a.val⁻¹ * h.val, hk ▸ S.mul_mem y.property (S.inv_mem x.property)⟩,
    H.mul_mem (H.inv_mem a.property) h.property⟩
  have hy : k.val * x = y := by
    apply Subtype.ext
    change (a.val⁻¹ * h.val) * x.val = y.val
    rw [hk, mul_assoc, inv_mul_cancel, mul_one]
  have hh : (⟨k.val.val, k.property⟩ : H) = a⁻¹ * h := rfl
  have hv := hf k x
  rw [hy, hh, map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val] at hv
  change (χ a : ℂ) * f y = (χ h : ℂ) * f x
  rw [hv]
  have hne : (χ a : ℂ) ≠ 0 := Units.ne_zero (χ a)
  field_simp

private theorem covarianceExtension_covariance {G : Type*} [Group G] (H S : Subgroup G)
    (χ : H →* ℂˣ) (f : S → ℂ)
    (hf : ∀ (h : H.comap S.subtype) (x : S),
      f (h.val * x) = (χ ⟨h.val.val, h.property⟩ : ℂ) * f x)
    (h : H) (g : G) : covarianceExtension H S χ f (h.val * g) =
      (χ h : ℂ) * covarianceExtension H S χ f g := by
  by_cases hg : ∃ (a : H) (x : S), g = a.val * x.val
  · obtain ⟨a, x, rfl⟩ := hg
    rw [← mul_assoc]
    change covarianceExtension H S χ f ((h * a).val * x.val) = _
    rw [covarianceExtension_formula H S χ f hf,
      covarianceExtension_formula H S χ f hf, map_mul, Units.val_mul, mul_assoc]
  · have hh : ¬ ∃ (a : H) (x : S), h.val * g = a.val * x.val := by
      rintro ⟨a, x, he⟩
      apply hg
      refine ⟨h⁻¹ * a, x, ?_⟩
      have hh := congrArg (fun z => h.val⁻¹ * z) he
      simpa only [mul_assoc, inv_mul_cancel_left, Subgroup.coe_mul, Subgroup.coe_inv] using hh
    simp only [covarianceExtension, dif_neg hg, dif_neg hh, mul_zero]

theorem restriction_bijective
    (P : CompatibleModelData F ζ hζ)
    (L : Level F ζ hζ P) (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (hQ : Q = rationalModel F ζ hζ ∨ Q = productModel F ζ hζ P) :
    Function.Bijective (restriction F ζ hζ P L Q) := by
  constructor
  · intro f g he
    apply Subtype.ext
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ saturatedDomain F ζ hζ P L Q
    · obtain ⟨h, y, rfl⟩ := hx
      rw [f.val.property h y.val, g.val.property h y.val]
      exact congrArg (fun t : RestrictedSections F ζ hζ P L Q => (Q.character h : ℂ) * t.val y) he
    · rw [f.property.1 x hx, g.property.1 x hx]
  · intro f
    let v := covarianceExtension Q.H (stageDomain F ζ hζ P L) Q.character.toMonoidHom f.val
    have hv : ∀ (h : Q.H) (x : stageDomain F ζ hζ P L),
        v (h.val * x.val) = (Q.character h : ℂ) * f.val x :=
      covarianceExtension_formula _ _ _ _ f.property.1
    let t : KPGlobalTorusFunctionData.TorusFunctions F ζ hζ Q :=
      ⟨v, covarianceExtension_covariance _ _ _ _ f.property.1⟩
    have ht : t ∈ Stage F ζ hζ P L Q := by
      constructor
      · intro g hg
        exact dif_neg hg
      · intro k x
        have hh := hv 1 (x * phaseElement F ζ hζ P L k)
        have hx := hv 1 x
        simp only [Subgroup.coe_one, one_mul, map_one, Units.val_one] at hh hx
        change v (x.val * k.val) = (phaseCharacter F ζ hζ P L k : ℂ) * v x.val
        change v (x.val * k.val) = f.val (x * phaseElement F ζ hζ P L k) at hh
        rw [hh, hx]
        exact f.property.2 k x
    refine ⟨⟨t, ht⟩, ?_⟩
    apply Subtype.ext
    funext x
    change v x.val = f.val x
    have hx := hv 1 x
    simpa only [Subgroup.coe_one, one_mul, map_one, Units.val_one] using hx

set_option maxHeartbeats 1000000 in
theorem stage_module_finite
    (P : CompatibleModelData F ζ hζ)
    (L : Level F ζ hζ P) (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (hQ : Q = rationalModel F ζ hζ ∨ Q = productModel F ζ hζ P) :
    Module.Finite ℂ (Stage F ζ hζ P L Q) := by
  letI : Finite (symplecticQuotient F ζ hζ P L) := quotient_finite F ζ hζ P L
  let c : stageDomain F ζ hζ P L → symplecticQuotient F ζ hζ P L := fun x =>
    quotientClass F ζ hζ P L ⟨pD F ζ hζ x.val, x.property⟩
  have hex : ∀ z : symplecticQuotient F ζ hζ P L,
      ∃ x : stageDomain F ζ hζ P L, (∃ y, c y = z) → c x = z := by
    intro z
    by_cases hz : ∃ y, c y = z
    · obtain ⟨y, hy⟩ := hz
      exact ⟨y, fun _ => hy⟩
    · exact ⟨1, fun h => (hz h).elim⟩
  choose reps hreps using hex
  let ev : Stage F ζ hζ P L Q →ₗ[ℂ] (symplecticQuotient F ζ hζ P L → ℂ) :=
    { toFun := fun f z => f.val.val (reps z).val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  apply Module.Finite.of_injective ev
  intro f g he
  apply (restriction_bijective F ζ hζ P L Q hQ).1
  apply Subtype.ext
  funext x
  let r := reps (c x)
  have hr : c r = c x := hreps (c x) ⟨x, rfl⟩
  have hk : pD F ζ hζ (r.val⁻¹ * x.val) ∈ L.K := by
    have hh := (QuotientGroup.eq
      (a := (⟨pD F ζ hζ r.val, r.property⟩ : annihilator F ζ hζ L.K))
      (b := (⟨pD F ζ hζ x.val, x.property⟩ : annihilator F ζ hζ L.K))).mp hr
    rw [map_mul, map_inv]
    exact hh
  let k : phaseGroup F ζ hζ P L := ⟨r.val⁻¹ * x.val, hk⟩
  have hx : r.val * k.val = x.val := mul_inv_cancel_left r.val x.val
  change f.val.val x.val = g.val.val x.val
  rw [← hx, f.property.2 k r, g.property.2 k r]
  exact congrArg (fun t : symplecticQuotient F ζ hζ P L → ℂ =>
    (phaseCharacter F ζ hζ P L k : ℂ) * t (c x)) he

theorem stages_monotone
    (P : CompatibleModelData F ζ hζ)
    (L L' : Level F ζ hζ P) (h : L ≤ L')
    (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (hQ : Q = rationalModel F ζ hζ ∨ Q = productModel F ζ hζ P) :
    Stage F ζ hζ P L Q ≤ Stage F ζ hζ P L' Q := by
  have hK : L'.K ≤ L.K := h
  have hD : stageDomain F ζ hζ P L ≤ stageDomain F ζ hζ P L' := by
    intro x hx y hy
    exact hx y (hK hy)
  have hS : saturatedDomain F ζ hζ P L Q ⊆ saturatedDomain F ζ hζ P L' Q := by
    rintro g ⟨a, x, rfl⟩
    exact ⟨a, ⟨x.val, hD x.property⟩, rfl⟩
  intro f hf
  constructor
  · intro g hg
    exact hf.1 g (fun hmem => hg (hS hmem))
  · intro k x
    let k0 : phaseGroup F ζ hζ P L := ⟨k.val, hK k.property⟩
    have hkD : k.val ∈ stageDomain F ζ hζ P L :=
      phase_inside_domain F ζ hζ P L k0.property
    by_cases hx : x.val ∈ saturatedDomain F ζ hζ P L Q
    · obtain ⟨a, z, he⟩ := hx
      rw [he, mul_assoc, f.property a (z.val * k.val), f.property a z.val]
      rw [hf.2 k0 z]
      change (Q.character a : ℂ) * ((phaseCharacter F ζ hζ P L' k : ℂ) * f.val z.val) =
        (phaseCharacter F ζ hζ P L' k : ℂ) * ((Q.character a : ℂ) * f.val z.val)
      ring
    · have hxk : x.val * k.val ∉ saturatedDomain F ζ hζ P L Q := by
        rintro ⟨a, z, he⟩
        apply hx
        refine ⟨a, ⟨z.val * k.val⁻¹, (stageDomain F ζ hζ P L).mul_mem z.property
          ((stageDomain F ζ hζ P L).inv_mem hkD)⟩, ?_⟩
        have hh := congrArg (fun t => t * k.val⁻¹) he
        simpa [mul_assoc] using hh
      rw [hf.1 _ hxk, hf.1 _ hx, mul_zero]

 def rawPhaseStage (P : CompatibleModelData F ζ hζ)
    (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ) (K : Subgroup (D F)) :
    Submodule ℂ (KPGlobalTorusFunctionData.TorusFunctions F ζ hζ Q) where
  carrier := {f | (∀ g, (¬ ∃ (h : Q.H) (x : KPGlobalTorusFunctionData.E F ζ hζ),
        g = h.val * x ∧ ∀ k ∈ K,
          KPGlobalCubicIdelePairing.beta3 F ζ hζ
            (KPGlobalProductPolarizationCharacter.pD F ζ hζ x) k = 1) → f.val g = 0) ∧
      (∀ (k : B F ζ hζ P),
        KPGlobalProductPolarizationCharacter.pD F ζ hζ k.val ∈ K →
        ∀ (x : KPGlobalTorusFunctionData.E F ζ hζ),
          (∀ y ∈ K, KPGlobalCubicIdelePairing.beta3 F ζ hζ
            (KPGlobalProductPolarizationCharacter.pD F ζ hζ x) y = 1) →
          f.val (x * k.val) =
            ((KPGlobalProductPolarizationCharacter.lambdaB F ζ hζ P.localData P.adjustment k /
              KPGlobalCenterRationalCharacter.positiveComplex
                (KPGlobalCenterRationalCharacter.nu F ζ hζ k.val) : ℂˣ) : ℂ) * f.val x)}
  zero_mem' := by constructor <;> intros <;> simp
  add_mem' := by
    intro f g hf hg
    constructor
    · intro x hx; simp [hf.1 x hx, hg.1 x hx]
    · intro k hk x hx; simp [hf.2 k hk x hx, hg.2 k hk x hx, mul_add]
  smul_mem' := by
    intro c f hf
    constructor
    · intro x hx; simp [hf.1 x hx]
    · intro k hk x hx
      simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, hf.2 k hk x hx]
      ring

private theorem rawPhaseStage_eq (P : CompatibleModelData F ζ hζ)
    (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ) (L : Level F ζ hζ P) :
    rawPhaseStage F ζ hζ P Q L.K = Stage F ζ hζ P L Q := by
  ext f
  have hsat : ∀ g : E F ζ hζ,
      (∃ (h : Q.H) (x : E F ζ hζ), g = h.val * x ∧
        ∀ k ∈ L.K, KPGlobalCubicIdelePairing.beta3 F ζ hζ (pD F ζ hζ x) k = 1) ↔
      g ∈ saturatedDomain F ζ hζ P L Q := by
    intro g
    constructor
    · rintro ⟨h, x, he, hx⟩; exact ⟨h, ⟨x, hx⟩, he⟩
    · rintro ⟨h, x, he⟩; exact ⟨h, x.val, he, x.property⟩
  change (_ ∧ _) ↔ (_ ∧ _)
  constructor
  · intro hf
    refine ⟨?_, ?_⟩
    · intro g hg; exact hf.1 g (fun h => hg ((hsat g).mp h))
    · intro k x
      exact hf.2 ⟨k.val, phase_inside_product F ζ hζ P L k.property⟩ k.property x.val x.property
  · intro hf
    refine ⟨?_, ?_⟩
    · intro g hg; exact hf.1 g (fun h => hg ((hsat g).mpr h))
    · intro k hk x hx
      exact hf.2 ⟨k.val, hk⟩ ⟨x, hx⟩

private theorem raw_model_formula (P : CompatibleModelData F ζ hζ)
    (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (hQ : Q = rationalModel F ζ hζ ∨ Q = productModel F ζ hζ P) :
    (Q.H = R F ζ hζ ∧ ∀ (r : Q.H) (s : R F ζ hζ), r.val = s.val →
      Q.character r = KPGlobalCenterRationalCharacter.lambdaR F ζ hζ s /
        KPGlobalCenterRationalCharacter.positiveComplex
          (KPGlobalCenterRationalCharacter.nu F ζ hζ s.val)) ∨
    KPGlobalTorusTensorFibers.IsUnitProductModel F ζ hζ P.localData P.adjustment Q := by
  rcases hQ with rfl | rfl
  · left; refine ⟨rfl, ?_⟩
    intro r s h
    have he : r = s := Subtype.ext h
    subst s; rfl
  · right; refine ⟨rfl, ?_⟩
    intro r s h
    have he : r = s := Subtype.ext h
    subst s; rfl

theorem stage_in_smooth_level
    (P : CompatibleModelData F ζ hζ)
    (L : Level F ζ hζ P) (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (hQ : Q = rationalModel F ζ hζ ∨ Q = productModel F ζ hζ P) :
    ∃ U : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ,
      Stage F ζ hζ P L Q ≤ KPGlobalTorusFunctionData.TorusSmoothLevel F ζ hζ Q U := by
  obtain ⟨U, hU⟩ := (KPGlobalTorusTensorFibers.scalar_phase_levels_cofinal
    F ζ hζ P.localData P.adjustment P.agrees Q (raw_model_formula F ζ hζ P Q hQ)
    (rawPhaseStage F ζ hζ P Q) (by intros; rfl)).1
      L.K L.inside L.compact L.open' L.transverse
  exact ⟨U, (rawPhaseStage_eq F ζ hζ P Q L) ▸ hU⟩

theorem smooth_level_in_stage
    (P : CompatibleModelData F ζ hζ)
    (U : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
    (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (hQ : Q = rationalModel F ζ hζ ∨ Q = productModel F ζ hζ P) :
    ∃ L : Level F ζ hζ P,
      KPGlobalTorusFunctionData.TorusSmoothLevel F ζ hζ Q U ≤ Stage F ζ hζ P L Q := by
  obtain ⟨K, hK, hc, ho, ht, hU⟩ := (KPGlobalTorusTensorFibers.scalar_phase_levels_cofinal
    F ζ hζ P.localData P.adjustment P.agrees Q (raw_model_formula F ζ hζ P Q hQ)
    (rawPhaseStage F ζ hζ P Q) (by intros; rfl)).2 U
  let L : Level F ζ hζ P := ⟨K, hK, hc, ho, ht⟩
  exact ⟨L, (rawPhaseStage_eq F ζ hζ P Q L) ▸ hU⟩

theorem stages_exhaust
    (P : CompatibleModelData F ζ hζ)
    (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (hQ : Q = rationalModel F ζ hζ ∨ Q = productModel F ζ hζ P) :
    (⨆ L : Level F ζ hζ P, Stage F ζ hζ P L Q) =
      KPGlobalTorusFunctionData.TorusSmoothUnion F ζ hζ Q := by
  apply le_antisymm
  · apply iSup_le
    intro L
    obtain ⟨U, hU⟩ := stage_in_smooth_level F ζ hζ P L Q hQ
    exact hU.trans (le_iSup (fun U => KPGlobalTorusFunctionData.TorusSmoothLevel F ζ hζ Q U) U)
  · apply iSup_le
    intro U
    obtain ⟨L, hL⟩ := smooth_level_in_stage F ζ hζ P U Q hQ
    exact hL.trans (le_iSup (fun L => Stage F ζ hζ P L Q) L)

theorem smooth_vector_in_stage
    (P : CompatibleModelData F ζ hζ)
    (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (hQ : Q = rationalModel F ζ hζ ∨ Q = productModel F ζ hζ P)
    (f : KPGlobalTorusFunctionData.TorusSmoothUnion F ζ hζ Q) :
    ∃ L : Level F ζ hζ P, f.val ∈ Stage F ζ hζ P L Q := by
  letI : Nonempty (Level F ζ hζ P) := levels_nonempty F ζ hζ P
  have hd : Directed (· ≤ ·) (fun L : Level F ζ hζ P => Stage F ζ hζ P L Q) := by
    intro L L'
    obtain ⟨L'', hL, hL'⟩ := levels_directed F ζ hζ P L L'
    exact ⟨L'', stages_monotone F ζ hζ P L L'' hL Q hQ,
      stages_monotone F ζ hζ P L' L'' hL' Q hQ⟩
  apply (Submodule.mem_iSup_of_directed _ hd).mp
  rw [stages_exhaust F ζ hζ P Q hQ]
  exact f.property

def stageTopology
    (P : CompatibleModelData F ζ hζ)
    (L : Level F ζ hζ P) (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (U : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
    (hU : Stage F ζ hζ P L Q ≤ KPGlobalTorusFunctionData.TorusSmoothLevel F ζ hζ Q U) :
    TopologicalSpace (Stage F ζ hζ P L Q) :=
  TopologicalSpace.induced (Submodule.inclusion hU)
    (KPGlobalTorusFunctionData.smoothLevelTopology Q.H Q.character.toMonoidHom
      (KPGlobalTorusFunctionData.torusArchChart F ζ hζ)
      (KPGlobalTorusFunctionData.torusArchDomain F)
      (KPGlobalTorusFunctionData.torusArchDomain_open F)
      ((KPGlobalTorusFunctionData.globalLevel F ζ hζ U).comap
        (KPGlobalTorusFunctionData.torus F ζ hζ).subtype))

 abbrev levelJets (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (U : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) :
    SeminormFamily ℂ (KPGlobalTorusFunctionData.TorusSmoothLevel F ζ hζ Q U)
      (E F ζ hζ × ℕ × KPGlobalTorusFunctionData.JetCompact (KPGlobalTorusFunctionData.torusArchDomain F)) :=
  fun i : E F ζ hζ × ℕ × KPGlobalTorusFunctionData.JetCompact (KPGlobalTorusFunctionData.torusArchDomain F) =>
    KPGlobalTorusFunctionData.jetSeminorm Q.H Q.character.toMonoidHom
      (KPGlobalTorusFunctionData.torusArchChart F ζ hζ)
      (KPGlobalTorusFunctionData.torusArchDomain F)
      (KPGlobalTorusFunctionData.torusArchDomain_open F)
      ((KPGlobalTorusFunctionData.globalLevel F ζ hζ U).comap
        (KPGlobalTorusFunctionData.torus F ζ hζ).subtype) i.1 i.2.1 i.2.2

set_option maxHeartbeats 1000000 in
private theorem stageJets_withSeminorms
    (P : CompatibleModelData F ζ hζ) (L : Level F ζ hζ P)
    (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (U : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
    (hU : Stage F ζ hζ P L Q ≤ KPGlobalTorusFunctionData.TorusSmoothLevel F ζ hζ Q U) :
    @WithSeminorms ℂ (Stage F ζ hζ P L Q) _ _ _ _
      ((fun i => (levelJets F ζ hζ Q U i).comp (Submodule.inclusion hU)))
      (stageTopology F ζ hζ P L Q U hU) := by
  letI := KPGlobalTorusFunctionData.smoothLevelTopology Q.H Q.character.toMonoidHom
      (KPGlobalTorusFunctionData.torusArchChart F ζ hζ)
      (KPGlobalTorusFunctionData.torusArchDomain F)
      (KPGlobalTorusFunctionData.torusArchDomain_open F)
      ((KPGlobalTorusFunctionData.globalLevel F ζ hζ U).comap
        (KPGlobalTorusFunctionData.torus F ζ hζ).subtype)
  have hp : WithSeminorms (levelJets F ζ hζ Q U) := ⟨rfl⟩
  have hh := LinearMap.withSeminorms_induced (E := Stage F ζ hζ P L Q)
    (σ₁₂ := RingHom.id ℂ) hp (Submodule.inclusion hU)
  exact hh

 abbrev smoothLevelTop (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (U : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) :=
  KPGlobalTorusFunctionData.smoothLevelTopology Q.H Q.character.toMonoidHom
      (KPGlobalTorusFunctionData.torusArchChart F ζ hζ)
      (KPGlobalTorusFunctionData.torusArchDomain F)
      (KPGlobalTorusFunctionData.torusArchDomain_open F)
      ((KPGlobalTorusFunctionData.globalLevel F ζ hζ U).comap
        (KPGlobalTorusFunctionData.torus F ζ hζ).subtype)

 abbrev unionSeminorms (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ) :=
  KPGlobalTorusFunctionData.finalSeminorms Q.H Q.character.toMonoidHom
      (KPGlobalTorusFunctionData.torusArchChart F ζ hζ)
      (KPGlobalTorusFunctionData.torusArchDomain F)
      (KPGlobalTorusFunctionData.torusArchDomain_open F)
      (fun U : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ =>
        (KPGlobalTorusFunctionData.globalLevel F ζ hζ U).comap
          (KPGlobalTorusFunctionData.torus F ζ hζ).subtype)

set_option maxHeartbeats 1000000 in
private theorem smooth_to_stage_continuous
    (P : CompatibleModelData F ζ hζ) (L : Level F ζ hζ P)
    (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (U W : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
    (hU : KPGlobalTorusFunctionData.TorusSmoothLevel F ζ hζ Q U ≤ Stage F ζ hζ P L Q)
    (hW : Stage F ζ hζ P L Q ≤ KPGlobalTorusFunctionData.TorusSmoothLevel F ζ hζ Q W) :
    @Continuous _ _ (smoothLevelTop F ζ hζ Q U)
      (stageTopology F ζ hζ P L Q W hW) (Submodule.inclusion hU) := by
  letI := smoothLevelTop F ζ hζ Q U
  letI := stageTopology F ζ hζ P L Q W hW
  have hp : WithSeminorms (levelJets F ζ hζ Q U) := ⟨rfl⟩
  letI := hp.isTopologicalAddGroup
  have hq := stageJets_withSeminorms F ζ hζ P L Q W hW
  have hc := hq.continuous_of_continuous_comp (E := KPGlobalTorusFunctionData.TorusSmoothLevel F ζ hζ Q U)
    (τ₁₂ := RingHom.id ℂ) (Submodule.inclusion hU)
  apply hc
  intro i
  have he : ((levelJets F ζ hζ Q W i).comp (σ₁₂ := RingHom.id ℂ) (E := Stage F ζ hζ P L Q)
      (Submodule.inclusion hW)).comp (σ₁₂ := RingHom.id ℂ) (Submodule.inclusion hU) =
      levelJets F ζ hζ Q U i := by
    apply Seminorm.ext
    intro f
    rfl
  rw [he]
  exact hp.continuous_seminorm i

set_option maxHeartbeats 1000000 in
private theorem stage_to_union_continuous
    (P : CompatibleModelData F ζ hζ) (L : Level F ζ hζ P)
    (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (U : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
    (hU : Stage F ζ hζ P L Q ≤ KPGlobalTorusFunctionData.TorusSmoothLevel F ζ hζ Q U) :
    @Continuous _ _ (stageTopology F ζ hζ P L Q U hU)
      (KPGlobalTorusFunctionData.torusSmoothTopology F ζ hζ Q)
      (Submodule.inclusion (hU.trans (le_iSup (fun W =>
        KPGlobalTorusFunctionData.TorusSmoothLevel F ζ hζ Q W) U))) := by
  have hc := KPGlobalTorusFunctionData.stageInclusion_continuous Q.H Q.character.toMonoidHom
      (KPGlobalTorusFunctionData.torusArchChart F ζ hζ)
      (KPGlobalTorusFunctionData.torusArchDomain F)
      (KPGlobalTorusFunctionData.torusArchDomain_open F)
      (fun U : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ =>
        (KPGlobalTorusFunctionData.globalLevel F ζ hζ U).comap
          (KPGlobalTorusFunctionData.torus F ζ hζ).subtype) U
  letI := smoothLevelTop F ζ hζ Q U
  letI := stageTopology F ζ hζ P L Q U hU
  letI := KPGlobalTorusFunctionData.torusSmoothTopology F ζ hζ Q
  have hd : Continuous (Submodule.inclusion hU) := continuous_induced_dom
  exact hc.comp hd

set_option maxHeartbeats 1000000 in

theorem levelwise_final_topology
    (P : CompatibleModelData F ζ hζ)
    (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (hQ : Q = rationalModel F ζ hζ ∨ Q = productModel F ζ hζ P)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    [Module ℝ V] [IsScalarTower ℝ ℂ V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℂ V] [ContinuousSMul ℝ V]
    [LocallyConvexSpace ℝ V]
    (T : KPGlobalTorusFunctionData.TorusSmoothUnion F ζ hζ Q →ₗ[ℂ] V) :
    @Continuous _ _ (KPGlobalTorusFunctionData.torusSmoothTopology F ζ hζ Q)
      inferInstance T ↔
    ∀ (L : Level F ζ hζ P) (U : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
      (hU : Stage F ζ hζ P L Q ≤ KPGlobalTorusFunctionData.TorusSmoothLevel F ζ hζ Q U),
      @Continuous _ _ (stageTopology F ζ hζ P L Q U hU) inferInstance
        (T.comp (Submodule.inclusion
          (hU.trans (le_iSup (fun W : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ =>
            KPGlobalTorusFunctionData.TorusSmoothLevel F ζ hζ Q W) U)))) := by
  letI := KPGlobalTorusFunctionData.torusSmoothTopology F ζ hζ Q
  have hp : WithSeminorms (fun q : unionSeminorms F ζ hζ Q => q.val) := ⟨rfl⟩
  letI := hp.isTopologicalAddGroup
  letI : LocallyConvexSpace ℂ V := LocallyConvexSpace.ofBasisZero ℂ V _ _
    (LocallyConvexSpace.convex_basis_zero ℝ V)
    (fun s hs => convex_RCLike_iff_convex_real.mpr hs.2)
  constructor
  · intro h L U hU
    letI := stageTopology F ζ hζ P L Q U hU
    exact h.comp (stage_to_union_continuous F ζ hζ P L Q U hU)
  · intro h
    have ht := (PolynormableSpace.withSeminorms ℂ V).continuous_of_continuous_comp
      (E := KPGlobalTorusFunctionData.TorusSmoothUnion F ζ hζ Q) (τ₁₂ := RingHom.id ℂ) T
    apply ht
    intro q
    have hlevels : ∀ U : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ,
        @Continuous (KPGlobalTorusFunctionData.TorusSmoothLevel F ζ hζ Q U) ℝ
          (smoothLevelTop F ζ hζ Q U) inferInstance
          ((q.val.comp T) ∘ Submodule.inclusion
            (le_iSup (fun W => KPGlobalTorusFunctionData.TorusSmoothLevel F ζ hζ Q W) U)) := by
      intro U
      obtain ⟨L, hL⟩ := smooth_level_in_stage F ζ hζ P U Q hQ
      obtain ⟨W, hW⟩ := stage_in_smooth_level F ζ hζ P L Q hQ
      letI := stageTopology F ζ hζ P L Q W hW
      letI := smoothLevelTop F ζ hζ Q U
      have hc := (q.property.comp (h L W hW)).comp
        (smooth_to_stage_continuous F ζ hζ P L Q U W hL hW)
      exact hc
    let p : unionSeminorms F ζ hζ Q := ⟨q.val.comp T, hlevels⟩
    exact hp.continuous_seminorm p

structure LocalFiberData (P : CompatibleModelData F ζ hζ) where
  canonical : ∀ q : HeightOneSpectrum (𝓞 F),
    KPLocalExceptionalConstruction.CanonicalFiniteInducingData F ζ hζ q
  polarization : ∀ q, KPLocalStoneVonNeumann.Polarization (canonical q).heisenberg
  subgroup_matches : ∀ q,
    ((polarization q).L.comap (canonical q).heisenberg.π).map
      (KPLocalExceptionalConstruction.actualTorus F ζ hζ q).subtype =
    (KPGlobalProductPolarizationCharacter.localPreimage F ζ hζ (Sum.inr q)
      (P.localData.localData (Sum.inr q)).L).map
      (KPGlobalProductPolarizationCharacter.localTorus F ζ hζ (Sum.inr q)).subtype
  character_matches : ∀ q
    (a : (polarization q).L.comap (canonical q).heisenberg.π)
    (b : KPGlobalProductPolarizationCharacter.localPreimage F ζ hζ (Sum.inr q)
      (P.localData.localData (Sum.inr q)).L),
    a.val.val = b.val.val → (polarization q).ωL a =
      KPGlobalProductPolarizationCharacter.adjustedLocalValue F ζ hζ
        P.localData P.adjustment (Sum.inr q) b
  exceptional : Finset (HeightOneSpectrum (𝓞 F))
  unramified : ∀ q, q ∉ exceptional →
    KPLocalGoodSphericalImage.UnramifiedCompactInducingData
      (canonical q).borel (polarization q) (canonical q).iwasawa
  actual_compact : ∀ q, q ∉ exceptional →
    ∃ ht : ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) ≠ 3,
      ((canonical q).iwasawa.compact.toOpenSubgroup :
        Subgroup (KPLocalExceptionalConstruction.ActualCover F ζ hζ q)) =
      (KPLocalExceptionalConstruction.actualGoodCompactSplit F ζ hζ q ht).range

abbrev LocalFiber (P : CompatibleModelData F ζ hζ) (C : LocalFiberData F ζ hζ P)
    (q : HeightOneSpectrum (𝓞 F)) :=
  ↥(KPLocalStoneVonNeumann.InducedModule (C.polarization q))

abbrev localTau (P : CompatibleModelData F ζ hζ) (C : LocalFiberData F ζ hζ P)
    (q : HeightOneSpectrum (𝓞 F)) := KPLocalStoneVonNeumann.tau (C.polarization q)

def localReference (P : CompatibleModelData F ζ hζ) (C : LocalFiberData F ζ hζ P)
    (q : HeightOneSpectrum (𝓞 F)) : LocalFiber F ζ hζ P C q :=
  ⟨fun t => if h : (C.canonical q).heisenberg.π t ∈ (C.polarization q).L then
    ((C.polarization q).ωL ⟨t, h⟩ : ℂ) else 0, by
    intro a x
    by_cases hx : (C.canonical q).heisenberg.π x ∈ (C.polarization q).L
    · have hax : (C.canonical q).heisenberg.π (a.val * x) ∈ (C.polarization q).L := by
        rw [map_mul]
        exact (C.polarization q).L.mul_mem a.property hx
      simp only [dif_pos hx, dif_pos hax]
      exact congrArg (fun u : ℂˣ => (u : ℂ)) ((C.polarization q).ωL.map_mul a ⟨x, hx⟩)
    · have hax : (C.canonical q).heisenberg.π (a.val * x) ∉ (C.polarization q).L := by
        rw [map_mul, (C.polarization q).L.mul_mem_cancel_left a.property]
        exact hx
      simp only [dif_neg hx, dif_neg hax, mul_zero]⟩

theorem referenceGoodSpherical (P : CompatibleModelData F ζ hζ)
    (C : LocalFiberData F ζ hζ P) (q : HeightOneSpectrum (𝓞 F))
    (hq : q ∉ C.exceptional) :
    localReference F ζ hζ P C q ∈ fixedSubmodule (localTau F ζ hζ P C q)
      (KPLocalGoodSphericalImage.compactTorus (C.canonical q).borel (C.canonical q).iwasawa) ∧
    (localReference F ζ hζ P C q).val 1 = 1 ∧
    ∀ v : LocalFiber F ζ hζ P C q,
      v ∈ fixedSubmodule (localTau F ζ hζ P C q)
        (KPLocalGoodSphericalImage.compactTorus (C.canonical q).borel (C.canonical q).iwasawa) →
      v.val 1 = 1 → v = localReference F ζ hζ P C q := by
  have hu := C.unramified q hq
  have hfixed : localReference F ζ hζ P C q ∈ fixedSubmodule (localTau F ζ hζ P C q)
      (KPLocalGoodSphericalImage.compactTorus (C.canonical q).borel (C.canonical q).iwasawa) := by
    intro j
    apply Subtype.ext
    funext x
    change (localReference F ζ hζ P C q).val (x * j.val) =
      (localReference F ζ hζ P C q).val x
    have hj : (C.canonical q).heisenberg.π j.val ∈ (C.polarization q).L := by
      rw [← hu.polarization_image]
      exact Subgroup.mem_map.mpr ⟨j, j.property, rfl⟩
    by_cases hx : (C.canonical q).heisenberg.π x ∈ (C.polarization q).L
    · have hxj : (C.canonical q).heisenberg.π (x * j.val) ∈ (C.polarization q).L := by
        rw [map_mul]; exact (C.polarization q).L.mul_mem hx hj
      simp only [localReference, dif_pos hx, dif_pos hxj]
      have hh := (C.polarization q).ωL.map_mul ⟨x, hx⟩ ⟨j, hj⟩
      change (C.polarization q).ωL ⟨x * j.val, hxj⟩ =
        (C.polarization q).ωL ⟨x, hx⟩ * (C.polarization q).ωL ⟨j, hj⟩ at hh
      rw [hh, hu.character_trivial j hj, mul_one]
    · have hxj : (C.canonical q).heisenberg.π (x * j.val) ∉ (C.polarization q).L := by
        rw [map_mul, (C.polarization q).L.mul_mem_cancel_right hj]; exact hx
      simp only [localReference, dif_neg hx, dif_neg hxj]
  have hone : (localReference F ζ hζ P C q).val 1 = 1 := by
    simp only [localReference, map_one]
    simp only [Subgroup.one_mem, dite_true]
    change (((C.polarization q).ωL 1 : ℂˣ) : ℂ) = 1
    rw [map_one, Units.val_one]
  refine ⟨hfixed, hone, ?_⟩
  obtain ⟨w, hw, huniq⟩ := KPLocalGoodSphericalImage.normalized_inducing_vector
    (C.canonical q).borel (C.polarization q) (C.canonical q).iwasawa hu
  intro v hv hn
  exact (huniq v ⟨hv, hn⟩).trans (huniq (localReference F ζ hζ P C q) ⟨hfixed, hone⟩).symm

def localUntwistedEvaluation (P : CompatibleModelData F ζ hζ)
    (C : LocalFiberData F ζ hζ P) (q : HeightOneSpectrum (𝓞 F))
    (f : LocalFiber F ζ hζ P C q)
    (t : KPLocalExceptionalConstruction.actualTorus F ζ hζ q) : ℂ :=
  f.val t / (Real.rpow
    (KPGlobalCenterRationalCharacter.localAbs F (Sum.inr q)
      ((C.canonical q).borel.coordinate t)) (1 / 6 : ℝ) : ℂ)

 def rawLocalScalarData (P : CompatibleModelData F ζ hζ)
    (C : LocalFiberData F ζ hζ P) :
    KPGlobalTorusTensorFibers.RawLocalScalarData F ζ hζ P.localData P.adjustment where
  canonical := C.canonical
  polarization := C.polarization
  subgroup_matches := C.subgroup_matches
  character_matches := C.character_matches
  exceptional := C.exceptional
  unramified := C.unramified
  actual_compact := C.actual_compact
  reference := localReference F ζ hζ P C
  reference_formula := by intros; rfl
  evaluation := localUntwistedEvaluation F ζ hζ P C
  evaluation_formula := by intros; rfl

private theorem product_model_raw (P : CompatibleModelData F ζ hζ) :
    KPGlobalTorusTensorFibers.IsUnitProductModel F ζ hζ
      P.localData P.adjustment (productModel F ζ hζ P) := by
  refine ⟨rfl, ?_⟩
  intro r s h
  have he : r = s := Subtype.ext h
  subst s
  rfl

theorem local_evaluation_finiteSupport (P : CompatibleModelData F ζ hζ)
    (C : LocalFiberData F ζ hζ P)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (hS : C.exceptional ⊆ S)
    (f : ∀ q : S, LocalFiber F ζ hζ P C q)
    (raw : KPAdelicCoverRestrictedProduct.RestrictedCover F ζ hζ)
    (t : ∀ q, KPLocalExceptionalConstruction.actualTorus F ζ hζ q)
    (ht : ∀ q, (t q).val =
      KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (raw (Sum.inr q))) :
    Function.HasFiniteMulSupport (fun q => localUntwistedEvaluation F ζ hζ P C q
      (if h : q ∈ S then f ⟨q, h⟩ else localReference F ζ hζ P C q) (t q)) := by
  exact KPGlobalTorusTensorFibers.restricted_local_evaluations_finite_support
    F ζ hζ P.localData P.adjustment (rawLocalScalarData F ζ hζ P C) S hS f raw t ht

abbrev TensorStage (P : CompatibleModelData F ζ hζ)
    (C : LocalFiberData F ζ hζ P) (S : Finset (HeightOneSpectrum (𝓞 F))) :=
  RestrictedTensorSimple.Stage (LocalFiber F ζ hζ P C) S

theorem finite_tensor_realization_exists (P : CompatibleModelData F ζ hζ)
    (C : LocalFiberData F ζ hζ P)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (hS : C.exceptional ⊆ S) :
    ∃ T : TensorStage F ζ hζ P C S →ₗ[ℂ]
        KPGlobalTorusFunctionData.TorusSmoothUnion F ζ hζ (productModel F ζ hζ P),
      ∀ (f : ∀ q : S, LocalFiber F ζ hζ P C q)
        (raw : KPAdelicCoverRestrictedProduct.RestrictedCover F ζ hζ)
        (t : ∀ q, KPLocalExceptionalConstruction.actualTorus F ζ hζ q)
        (g : E F ζ hζ),
        (∀ w : InfinitePlace F, raw (Sum.inl w) = 1) →
        (∀ q, (t q).val = KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (raw (Sum.inr q))) →
        KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
          (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ raw) = g.val →
        (T (PiTensorProduct.tprod ℂ f)).val.val g =
          ∏ᶠ q, localUntwistedEvaluation F ζ hζ P C q
            (if h : q ∈ S then f ⟨q, h⟩ else localReference F ζ hζ P C q) (t q) := by
  exact KPGlobalTorusTensorFibers.raw_finite_tensor_realization_exists
    F ζ hζ P.localData P.adjustment (rawLocalScalarData F ζ hζ P C)
    (productModel F ζ hζ P) (product_model_raw F ζ hζ P) S hS

def finiteTensorRealization (P : CompatibleModelData F ζ hζ)
    (C : LocalFiberData F ζ hζ P)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (hS : C.exceptional ⊆ S) :=
  Classical.choose (finite_tensor_realization_exists F ζ hζ P C S hS)

theorem finiteTensorRealization_formula (P : CompatibleModelData F ζ hζ)
    (C : LocalFiberData F ζ hζ P)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (hS : C.exceptional ⊆ S) :
    ∀ (f : ∀ q : S, LocalFiber F ζ hζ P C q)
        (raw : KPAdelicCoverRestrictedProduct.RestrictedCover F ζ hζ)
        (t : ∀ q, KPLocalExceptionalConstruction.actualTorus F ζ hζ q)
        (g : E F ζ hζ),
        (∀ w : InfinitePlace F, raw (Sum.inl w) = 1) →
        (∀ q, (t q).val = KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (raw (Sum.inr q))) →
        KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
          (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ raw) = g.val →
        (finiteTensorRealization F ζ hζ P C S hS (PiTensorProduct.tprod ℂ f)).val.val g =
          ∏ᶠ q, localUntwistedEvaluation F ζ hζ P C q
            (if h : q ∈ S then f ⟨q, h⟩ else localReference F ζ hζ P C q) (t q) :=
  Classical.choose_spec (finite_tensor_realization_exists F ζ hζ P C S hS)

theorem tensor_insertion_compatible (P : CompatibleModelData F ζ hζ)
    (C : LocalFiberData F ζ hζ P)
    (S T : Finset (HeightOneSpectrum (𝓞 F))) (hS : C.exceptional ⊆ S) (hST : S ⊆ T) :
    (finiteTensorRealization F ζ hζ P C T (hS.trans hST)).comp
      (RestrictedTensorSimple.insert (LocalFiber F ζ hζ P C)
        (localReference F ζ hζ P C) S T hST) =
      finiteTensorRealization F ζ hζ P C S hS := by
  exact (KPGlobalTorusTensorFibers.raw_tensor_family_identification
    F ζ hζ P.localData P.adjustment (rawLocalScalarData F ζ hζ P C)
    (productModel F ζ hζ P) (product_model_raw F ζ hζ P)
    (finiteTensorRealization F ζ hζ P C)
    (finiteTensorRealization_formula F ζ hζ P C)).2.2 S T hS hST

end
end DedekindZetaZeroFree.KPGlobalTorusFiniteStages

section

open scoped NumberField Classical ComplexOrder
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.KPGlobalTorusFiniteStages
noncomputable section
set_option autoImplicit false

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

theorem characters_agree (P : KPGlobalProductPolarizationCharacter.CompatibleLocalData F ζ hζ)
    (T : KPGlobalProductPolarizationCharacter.FiniteAdjustment F ζ hζ P)
    (hT : ∀ (b : B F ζ hζ P) (r : R F ζ hζ), b.val = r.val →
      KPGlobalProductPolarizationCharacter.lambdaB F ζ hζ P T b =
        KPGlobalCenterRationalCharacter.lambdaR F ζ hζ r)
    (r : R F ζ hζ) (b : B F ζ hζ P) (h : r.val = b.val) :
    rationalUnitCharacter F ζ hζ r = productUnitCharacter F ζ hζ P T b := by
  change rationalUnitValue F ζ hζ r = productUnitValue F ζ hζ P T b
  unfold rationalUnitValue productUnitValue
  rw [hT b r h.symm, h]

private theorem beta_swap (x y : D F) :
    KPGlobalCubicIdelePairing.beta3 F ζ hζ x y *
      KPGlobalCubicIdelePairing.beta3 F ζ hζ y x = 1 := by
  have hb := KPGlobalCubicIdelePairing.beta3_bilinear F ζ hζ
  have hh := hb.2.2 (x * y)
  rw [hb.1, hb.2.1, hb.2.1, hb.2.2, hb.2.2] at hh
  simpa using hh

private theorem beta_quotient_congr
    (P : KPGlobalProductPolarizationCharacter.CompatibleLocalData F ζ hζ)
    (L : Level F ζ hζ P) (x y x' y' : annihilator F ζ hζ L.K)
    (hx : quotientClass F ζ hζ P L x = quotientClass F ζ hζ P L x')
    (hy : quotientClass F ζ hζ P L y = quotientClass F ζ hζ P L y') :
    KPGlobalCubicIdelePairing.beta3 F ζ hζ x.val y.val =
      KPGlobalCubicIdelePairing.beta3 F ζ hζ x'.val y'.val := by
  obtain ⟨k, hk, he⟩ := (QuotientGroup.mk'_eq_mk' _).mp hx
  obtain ⟨l, hl, hf⟩ := (QuotientGroup.mk'_eq_mk' _).mp hy
  rw [← he, ← hf]
  change KPGlobalCubicIdelePairing.beta3 F ζ hζ x.val y.val =
    KPGlobalCubicIdelePairing.beta3 F ζ hζ (x.val * k.val) (y.val * l.val)
  have hb := KPGlobalCubicIdelePairing.beta3_bilinear F ζ hζ
  have hky : KPGlobalCubicIdelePairing.beta3 F ζ hζ k.val y.val = 1 := by
    have hs := beta_swap F ζ hζ k.val y.val
    rw [y.property k.val hk, mul_one] at hs
    exact hs
  rw [hb.1, hb.2.1, hb.2.1, x.property l.val hl, hky,
    k.property l.val hl]
  simp

theorem exists_stage_pairing
    (P : KPGlobalProductPolarizationCharacter.CompatibleLocalData F ζ hζ)
    (L : Level F ζ hζ P) :
    ∃ β : symplecticQuotient F ζ hζ P L →
        symplecticQuotient F ζ hζ P L → rootsOfUnity 3 F,
      ∀ x y : annihilator F ζ hζ L.K,
        β (quotientClass F ζ hζ P L x) (quotientClass F ζ hζ P L y) =
          KPGlobalCubicIdelePairing.beta3 F ζ hζ x.val y.val := by
  refine ⟨Quotient.lift₂
    (fun x y : annihilator F ζ hζ L.K => KPGlobalCubicIdelePairing.beta3 F ζ hζ x.val y.val)
    ?_, ?_⟩
  · intro x y x' y' hx hy
    exact beta_quotient_congr F ζ hζ P L x y x' y'
      (Quotient.sound hx) (Quotient.sound hy)
  · intro x y
    rfl

def stagePairing (P : KPGlobalProductPolarizationCharacter.CompatibleLocalData F ζ hζ)
    (L : Level F ζ hζ P) : symplecticQuotient F ζ hζ P L →
        symplecticQuotient F ζ hζ P L → rootsOfUnity 3 F :=
  Classical.choose (exists_stage_pairing F ζ hζ P L)

theorem stagePairing_formula (P : KPGlobalProductPolarizationCharacter.CompatibleLocalData F ζ hζ)
    (L : Level F ζ hζ P) (x y : annihilator F ζ hζ L.K) :
    stagePairing F ζ hζ P L (quotientClass F ζ hζ P L x)
      (quotientClass F ζ hζ P L y) = KPGlobalCubicIdelePairing.beta3 F ζ hζ x.val y.val :=
  (Classical.choose_spec (exists_stage_pairing F ζ hζ P L)) x y

private theorem class_cube (x : D F) : x ^ 3 = 1 := by
  induction x using QuotientGroup.induction_on with
  | H x =>
    change (QuotientGroup.mk' (CubicCharacters.cubes (KPGlobalCubicIdelePairing.Ideles F)) x) ^ 3 = 1
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr ⟨x, rfl⟩

private theorem compact_double_annihilator (K : Subgroup (D F))
    (hK : IsCompact (K : Set (D F))) (x : D F)
    (hx : ∀ y ∈ annihilator F ζ hζ K, KPGlobalCubicIdelePairing.beta3 F ζ hζ x y = 1) :
    x ∈ K := by
  letI : TopologicalSpace (rootsOfUnity 3 F) := ⊥
  letI : DiscreteTopology (rootsOfUnity 3 F) := ⟨rfl⟩
  by_contra hn
  let U : D F → Set (D F) := fun y =>
    {k | KPGlobalCubicIdelePairing.beta3 F ζ hζ k y ≠ KPGlobalCubicIdelePairing.beta3 F ζ hζ x y}
  have hU : ∀ y, IsOpen (U y) := by
    intro y
    exact (isOpen_discrete ({KPGlobalCubicIdelePairing.beta3 F ζ hζ x y}ᶜ)).preimage
      ((KPGlobalCubicIdelePairing.beta3_continuous F ζ hζ).comp
        (continuous_id.prodMk continuous_const))
  have hcover : (K : Set (D F)) ⊆ ⋃ y, U y := by
    intro k hk
    apply Set.mem_iUnion.mpr
    by_contra hh
    have he : ∀ y, KPGlobalCubicIdelePairing.beta3 F ζ hζ k y =
        KPGlobalCubicIdelePairing.beta3 F ζ hζ x y := by
      simpa only [not_exists, U, Set.mem_setOf_eq, not_not] using hh
    have hzero : k / x = 1 := by
      apply (KPGlobalCubicIdelePairing.beta3_radical_zero F ζ hζ _).mp
      intro y
      change betaLeft F ζ hζ y (k / x) = 1
      rw [map_div]
      change KPGlobalCubicIdelePairing.beta3 F ζ hζ k y /
        KPGlobalCubicIdelePairing.beta3 F ζ hζ x y = 1
      rw [he, div_self']
    exact hn ((div_eq_one.mp hzero) ▸ hk)
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U hU hcover
  let Y := Subgroup.closure (s : Set (D F))
  have hpow : ∀ y : Y, y ^ 3 = 1 := by
    intro y
    apply Subtype.ext
    exact class_cube F y.val
  letI : Finite Y := CommGroup.finite_of_fg_isMulTorsion Y
    (fun y => isOfFinOrder_iff_pow_eq_one.mpr ⟨3, by norm_num, hpow y⟩)
  letI : HasEnoughRootsOfUnity F 3 :=
    { prim := ⟨ζ ^ 4, hζ.pow (by norm_num : 0 < 12) (by norm_num : 12 = 4 * 3)⟩
      cyc := inferInstance }
  letI : HasEnoughRootsOfUnity F (Monoid.exponent Y) :=
    HasEnoughRootsOfUnity.of_dvd F (Monoid.exponent_dvd_of_forall_pow_eq_one hpow)
  let eval : D F →* (Y →* Fˣ) :=
    { toFun := fun k => (rootsOfUnity 3 F).subtype.comp ((betaRight F ζ hζ k).comp Y.subtype)
      map_one' := by
        apply MonoidHom.ext
        intro y
        exact congrArg Subtype.val ((betaLeft F ζ hζ y.val).map_one)
      map_mul' := by
        intro k l
        apply MonoidHom.ext
        intro y
        exact congrArg Subtype.val ((KPGlobalCubicIdelePairing.beta3_bilinear F ζ hζ).1 k l y.val) }
  letI : HasEnoughRootsOfUnity F (Monoid.exponent (Y →* Fˣ)) := by
    apply HasEnoughRootsOfUnity.of_dvd F (n := 3)
    apply Monoid.exponent_dvd_of_forall_pow_eq_one
    intro φ
    apply MonoidHom.ext
    intro y
    change φ y ^ 3 = 1
    rw [← map_pow, hpow, map_one]
  let H := K.map eval
  have hmember : eval x ∈ H := by
    apply (CommGroup.forall_monoidHom_apply_eq_one_iff F H (eval x)).mp
    intro φ hφ
    let y := CommGroup.monoidHomMonoidHomEquiv Y F φ
    have hy : y.val ∈ annihilator F ζ hζ K := by
      intro k hk
      apply beta_symmetric_one F ζ hζ
      apply Subtype.ext
      change (eval k) y = 1
      rw [CommGroup.apply_monoidHomMonoidHomEquiv]
      exact hφ (eval k) (Subgroup.mem_map.mpr ⟨k, hk, rfl⟩)
    have hxy := hx y.val hy
    have he := congrArg Subtype.val hxy
    change (eval x) y = 1 at he
    rw [CommGroup.apply_monoidHomMonoidHomEquiv] at he
    exact he
  obtain ⟨k, hk, he⟩ := Subgroup.mem_map.mp hmember
  obtain ⟨y, hyS, hky⟩ := Set.mem_iUnion₂.mp (hs hk)
  let y' : Y := ⟨y, Subgroup.subset_closure hyS⟩
  have hval := congrArg (fun f : Y →* Fˣ => f y') he
  apply hky
  exact Subtype.ext hval

theorem finite_symplectic (P : KPGlobalProductPolarizationCharacter.CompatibleLocalData F ζ hζ)
    (L : Level F ζ hζ P) :
    (∀ x y z, stagePairing F ζ hζ P L (x * y) z =
        stagePairing F ζ hζ P L x z * stagePairing F ζ hζ P L y z) ∧
    (∀ x y z, stagePairing F ζ hζ P L x (y * z) =
        stagePairing F ζ hζ P L x y * stagePairing F ζ hζ P L x z) ∧
    (∀ x, stagePairing F ζ hζ P L x x = 1) ∧
    (∀ x, (∀ y, stagePairing F ζ hζ P L x y = 1) → x = 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y z
    induction x using QuotientGroup.induction_on with
    | H x =>
      induction y using QuotientGroup.induction_on with
      | H y =>
        induction z using QuotientGroup.induction_on with
        | H z =>
          change stagePairing F ζ hζ P L (quotientClass F ζ hζ P L (x * y))
            (quotientClass F ζ hζ P L z) =
              stagePairing F ζ hζ P L (quotientClass F ζ hζ P L x) (quotientClass F ζ hζ P L z) *
              stagePairing F ζ hζ P L (quotientClass F ζ hζ P L y) (quotientClass F ζ hζ P L z)
          simp only [stagePairing_formula]
          exact (KPGlobalCubicIdelePairing.beta3_bilinear F ζ hζ).1 x.val y.val z.val
  · intro x y z
    induction x using QuotientGroup.induction_on with
    | H x =>
      induction y using QuotientGroup.induction_on with
      | H y =>
        induction z using QuotientGroup.induction_on with
        | H z =>
          change stagePairing F ζ hζ P L (quotientClass F ζ hζ P L x)
            (quotientClass F ζ hζ P L (y * z)) =
              stagePairing F ζ hζ P L (quotientClass F ζ hζ P L x) (quotientClass F ζ hζ P L y) *
              stagePairing F ζ hζ P L (quotientClass F ζ hζ P L x) (quotientClass F ζ hζ P L z)
          simp only [stagePairing_formula]
          exact (KPGlobalCubicIdelePairing.beta3_bilinear F ζ hζ).2.1 x.val y.val z.val
  · intro x
    induction x using QuotientGroup.induction_on with
    | H x =>
      change stagePairing F ζ hζ P L (quotientClass F ζ hζ P L x)
        (quotientClass F ζ hζ P L x) = 1
      rw [stagePairing_formula]
      exact (KPGlobalCubicIdelePairing.beta3_bilinear F ζ hζ).2.2 x.val
  · intro x
    induction x using QuotientGroup.induction_on with
    | H x =>
      intro hx
      apply (QuotientGroup.eq_one_iff x).mpr
      apply compact_double_annihilator F ζ hζ L.K L.compact x.val
      intro y hy
      have he := hx (quotientClass F ζ hζ P L ⟨y, hy⟩)
      change stagePairing F ζ hζ P L (quotientClass F ζ hζ P L x)
        (quotientClass F ζ hζ P L ⟨y, hy⟩) = 1 at he
      rw [stagePairing_formula] at he
      exact he

def rationalPolarization (P : KPGlobalProductPolarizationCharacter.CompatibleLocalData F ζ hζ)
    (L : Level F ζ hζ P) : Subgroup (symplecticQuotient F ζ hζ P L) :=
  ((A F ⊓ annihilator F ζ hζ L.K).comap
    (annihilator F ζ hζ L.K).subtype).map (QuotientGroup.mk' _)

def productPolarization (P : KPGlobalProductPolarizationCharacter.CompatibleLocalData F ζ hζ)
    (L : Level F ζ hζ P) : Subgroup (symplecticQuotient F ζ hζ P L) :=
  ((M F ζ hζ P).comap (annihilator F ζ hζ L.K).subtype).map (QuotientGroup.mk' _)

theorem rational_maximal_isotropic
    (P : KPGlobalProductPolarizationCharacter.CompatibleLocalData F ζ hζ)
    (L : Level F ζ hζ P) :
    KPGlobalProductPolarizationCharacter.IsMaximalIsotropic F
      (stagePairing F ζ hζ P L) (rationalPolarization F ζ hζ P L) := by
  constructor
  · intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := Subgroup.mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := Subgroup.mem_map.mp hy
    change stagePairing F ζ hζ P L (quotientClass F ζ hζ P L a)
      (quotientClass F ζ hζ P L b) = 1
    rw [stagePairing_formula]
    have hself := KPGlobalPrincipalCubicLagrangian.principal_self_annihilating F ζ hζ
    have horth : a.val ∈ KPGlobalPrincipalCubicLagrangian.annihilator F ζ hζ (A F) := by
      rw [hself]
      exact ha.1
    exact horth b.val hb.1
  · intro N hN hi
    apply le_antisymm _ hN
    intro x hx
    induction x using QuotientGroup.induction_on with
    | H x =>
      obtain ⟨a, ha, hak, k, hk, he⟩ :=
        (KPGlobalTorusTensorFibers.rational_compact_open_annihilator
          F ζ hζ L.K L.compact L.open'
          (fun x hx y hy => level_isotropic F ζ hζ P L hx y hy)) x.val x.property (by
            intro a ha hak
            let aa : annihilator F ζ hζ L.K := ⟨a, hak⟩
            have hh := hi (quotientClass F ζ hζ P L x) hx
              (quotientClass F ζ hζ P L aa)
              (hN (Subgroup.mem_map.mpr ⟨aa, ⟨ha, hak⟩, rfl⟩))
            exact (stagePairing_formula F ζ hζ P L x aa).symm.trans hh)
      apply Subgroup.mem_map.mpr
      refine ⟨⟨a, hak⟩, ⟨ha, hak⟩, ?_⟩
      apply (QuotientGroup.eq).mpr
      change a⁻¹ * x.val ∈ L.K
      rw [he, inv_mul_cancel_left]
      exact hk

theorem product_maximal_isotropic
    (P : KPGlobalProductPolarizationCharacter.CompatibleLocalData F ζ hζ)
    (L : Level F ζ hζ P) :
    KPGlobalProductPolarizationCharacter.IsMaximalIsotropic F
      (stagePairing F ζ hζ P L) (productPolarization F ζ hζ P L) := by
  let β := stagePairing F ζ hζ P L
  let π := QuotientGroup.mk' (L.K.comap (annihilator F ζ hζ L.K).subtype)
  constructor
  · intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := Subgroup.mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := Subgroup.mem_map.mp hy
    change stagePairing F ζ hζ P L (quotientClass F ζ hζ P L a)
      (quotientClass F ζ hζ P L b) = 1
    rw [stagePairing_formula]
    exact (KPGlobalProductPolarizationCharacter.M_maximal_isotropic F ζ hζ P).1
      a.val ha b.val hb
  · intro N hN hi
    let H := (N.comap π).map (annihilator F ζ hζ L.K).subtype
    have hMH : M F ζ hζ P ≤ H := by
      intro m hm
      let a : annihilator F ζ hζ L.K := ⟨m, product_inside_annihilator F ζ hζ P L hm⟩
      exact Subgroup.mem_map.mpr ⟨a, hN (Subgroup.mem_map.mpr ⟨a, hm, rfl⟩), rfl⟩
    have hHI : ∀ x ∈ H, ∀ y ∈ H, KPGlobalCubicIdelePairing.beta3 F ζ hζ x y = 1 := by
      intro x hx y hy
      obtain ⟨a, ha, rfl⟩ := Subgroup.mem_map.mp hx
      obtain ⟨b, hb, rfl⟩ := Subgroup.mem_map.mp hy
      change KPGlobalCubicIdelePairing.beta3 F ζ hζ a.val b.val = 1
      rw [← stagePairing_formula F ζ hζ P L a b]
      exact hi (π a) ha (π b) hb
    have hH : H = M F ζ hζ P :=
      (KPGlobalProductPolarizationCharacter.M_maximal_isotropic F ζ hζ P).2 H hMH hHI
    apply le_antisymm _ hN
    intro z hz
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (L.K.comap (annihilator F ζ hζ L.K).subtype) z
    have ha : a.val ∈ H := Subgroup.mem_map.mpr ⟨a, hz, rfl⟩
    rw [hH] at ha
    exact Subgroup.mem_map.mpr ⟨a, ha, rfl⟩

theorem compatibleModelData_exists
    (P : KPGlobalProductPolarizationCharacter.CompatibleLocalData F ζ hζ) :
    ∃ C : CompatibleModelData F ζ hζ, C.localData = P := by
  obtain ⟨T, hT⟩ := KPGlobalProductPolarizationCharacter.exists_finite_compatible_adjustment F ζ hζ P
  exact ⟨⟨P, T, hT⟩, rfl⟩

theorem compatibleAdjustment_agrees
    (P : CompatibleModelData F ζ hζ)
    (b : B F ζ hζ P) (r : R F ζ hζ) (h : b.val = r.val) :
    productUnitCharacter F ζ hζ P (compatibleAdjustment F ζ hζ P) b =
      rationalUnitCharacter F ζ hζ r := by
  exact (characters_agree F ζ hζ P P.adjustment P.agrees r b h.symm).symm

private theorem ordinaryPGLMap_injective (q : HeightOneSpectrum (𝓞 F)) :
    Function.Injective (KPLocalSmoothRepresentation.ordinaryPGLMap F q) := by
  letI : (KPPGLLocalCover.scalarSubgroup F (Sum.inr q)).Normal :=
    KPPGLLocalCover.scalarSubgroup_normal F (Sum.inr q)
  apply (injective_iff_map_eq_one _).mpr
  intro g
  induction g using QuotientGroup.induction_on with
  | H A =>
    intro h
    have hA : A ∈ Subgroup.center (KPRankOneInduction.GL2 F q) :=
      (QuotientGroup.eq_one_iff A).mp h
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hA
    obtain ⟨u, hu⟩ := hA
    apply (QuotientGroup.eq_one_iff A).mpr
    exact ⟨u, hu⟩

private theorem diagonal_matrix_normalize (q : HeightOneSpectrum (𝓞 F))
    (A : KPRankOneInduction.GL2 F q) (h10 : A 1 0 = 0) (h01 : A 0 1 = 0) :
    ∃ y : (q.adicCompletion F)ˣ, Matrix.ProjGenLinGroup.mk A =
      Matrix.ProjGenLinGroup.mk (KPGlobalProductPolarizationCharacter.diagonalHom F (Sum.inr q) y) := by
  have hprod : A 0 0 * A 1 1 ≠ 0 := by
    simpa [Matrix.det_fin_two, h10, h01] using Matrix.GeneralLinearGroup.det_ne_zero A
  have h00 := (mul_ne_zero_iff.mp hprod).1
  have h11 := (mul_ne_zero_iff.mp hprod).2
  let a : (q.adicCompletion F)ˣ := Units.mk0 (A 0 0) h00
  let d : (q.adicCompletion F)ˣ := Units.mk0 (A 1 1) h11
  refine ⟨a / d, ?_⟩
  have he : A = KPGlobalProductPolarizationCharacter.diagonalHom F (Sum.inr q) (a / d) *
      Matrix.GeneralLinearGroup.scalar (Fin 2) d := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [KPGlobalProductPolarizationCharacter.diagonalHom, KubotaRankTwo.d,
        Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.diagonal_apply,
        a, d, h10, h01, h11]
  rw [he, map_mul]
  have hs : Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.scalar (Fin 2) d) = 1 := by
    apply (QuotientGroup.eq_one_iff _).mpr
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar]
    exact ⟨d, rfl⟩
  rw [hs, mul_one]

theorem actual_local_torus_eq (q : HeightOneSpectrum (𝓞 F)) :
    KPLocalExceptionalConstruction.actualTorus F ζ hζ q =
      KPGlobalProductPolarizationCharacter.localTorus F ζ hζ (Sum.inr q) := by
  ext t
  change KPLocalSmoothRepresentation.ordinaryPGLMap F q
      (KPPGLLocalCover.projection F ζ hζ (Sum.inr q) t) ∈ KPRankOneInduction.diagonalTorus F q ↔
    KPPGLLocalCover.projection F ζ hζ (Sum.inr q) t ∈
      KPGlobalProductPolarizationCharacter.localOrdinaryTorus F (Sum.inr q)
  constructor
  · rintro ⟨A, hA, h10, h01⟩
    obtain ⟨y, hy⟩ := diagonal_matrix_normalize F q A h10 h01
    refine ⟨y, ?_⟩
    apply ordinaryPGLMap_injective F q
    exact hy.symm.trans hA
  · rintro ⟨y, hy⟩
    refine ⟨KPGlobalProductPolarizationCharacter.diagonalHom F (Sum.inr q) y, ?_, ?_, ?_⟩
    · exact congrArg (KPLocalSmoothRepresentation.ordinaryPGLMap F q) hy
    · simp [KPGlobalProductPolarizationCharacter.diagonalHom, KubotaRankTwo.d]
    · simp [KPGlobalProductPolarizationCharacter.diagonalHom, KubotaRankTwo.d]

theorem finiteTensorRealization_injective (P : CompatibleModelData F ζ hζ)
    (C : LocalFiberData F ζ hζ P)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (hS : C.exceptional ⊆ S) :
    Function.Injective (finiteTensorRealization F ζ hζ P C S hS) := by
  exact (KPGlobalTorusTensorFibers.raw_tensor_family_identification
    F ζ hζ P.localData P.adjustment (rawLocalScalarData F ζ hζ P C)
    (productModel F ζ hζ P) (product_model_raw F ζ hζ P)
    (finiteTensorRealization F ζ hζ P C)
    (finiteTensorRealization_formula F ζ hζ P C)).1 S hS

theorem product_core_finite_modifications (P : CompatibleModelData F ζ hζ)
    (C : LocalFiberData F ζ hζ P)
    (f : KPGlobalTorusFunctionData.TorusSmoothUnion F ζ hζ (productModel F ζ hζ P)) :
    ∃ (S : Finset (HeightOneSpectrum (𝓞 F))) (hS : C.exceptional ⊆ S)
      (x : TensorStage F ζ hζ P C S), finiteTensorRealization F ζ hζ P C S hS x = f := by
  exact (KPGlobalTorusTensorFibers.raw_tensor_family_identification
    F ζ hζ P.localData P.adjustment (rawLocalScalarData F ζ hζ P C)
    (productModel F ζ hζ P) (product_model_raw F ζ hζ P)
    (finiteTensorRealization F ζ hζ P C)
    (finiteTensorRealization_formula F ζ hζ P C)).2.1 f

end
end DedekindZetaZeroFree.KPGlobalTorusFiniteStages

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Torus.CubicPhaseCharacter
section






open scoped NumberField Classical NNReal

open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.TorusFiniteCenterQuotient

noncomputable section

private theorem local_class_cube
    (F : Type) [Field F] [NumberField F]
    (v : KPHilbert.Place F) (x : KPGlobalCubicIdelePairing.LocalD F v) :
    x ^ 3 = 1 := by
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective
    (CubicCharacters.cubes (KPHilbert.Completion F v)ˣ) x
  rw [← map_pow]
  exact (QuotientGroup.eq_one_iff _).mpr ⟨y, rfl⟩

private theorem adjustment_cube
    (F : Type) [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (P : KPGlobalProductPolarizationCharacter.CompatibleLocalData F ζ hζ)
    (T : KPGlobalProductPolarizationCharacter.FiniteAdjustment F ζ hζ P)
    (v : KPHilbert.Place F) (x : (P.localData v).L) :
    T.chi v x ^ 3 = 1 := by
  have hx : x ^ 3 = 1 := by
    apply Subtype.ext
    exact local_class_cube F v x.val
  rw [← map_pow, hx, map_one]

private theorem local_normal
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (v : KPHilbert.Place F)
    (b : KPGlobalProductPolarizationCharacter.LocalE F ζ hζ v) :
    ∃ ε : rootsOfUnity 3 F, ∃ y : (KPHilbert.Completion F v)ˣ,
      b.val = KPPGLLocalCover.centralInjection F ζ hζ v ε * KPPGLLocalCover.A F ζ hζ v y := by
  obtain ⟨y, hy⟩ := b.property
  have ha : KPPGLLocalCover.projection F ζ hζ v (KPPGLLocalCover.A F ζ hζ v y) =
      KPPGLLocalCover.baseQuotient F v (KPGlobalProductPolarizationCharacter.diagonalHom F v y) := by
    rfl
  have hk : b.val / KPPGLLocalCover.A F ζ hζ v y ∈
      (KPPGLLocalCover.projection F ζ hζ v).ker := by
    rw [MonoidHom.mem_ker, map_div, ha]
    change KPPGLLocalCover.projection F ζ hζ v b.val /
      KPPGLLocalCover.baseQuotient F v (KPGlobalProductPolarizationCharacter.diagonalHom F v y) = 1
    change KPPGLLocalCover.baseQuotient F v (KPGlobalProductPolarizationCharacter.diagonalHom F v y) =
      KPPGLLocalCover.projection F ζ hζ v b.val at hy
    rw [hy]
    exact div_self' _
  rw [← KPPGLLocalCover.range_centralInjection_eq_ker_projection] at hk
  obtain ⟨ε, hε⟩ := hk
  refine ⟨ε, y, ?_⟩
  rw [hε, div_mul_cancel]

private theorem local_A_cube
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (v : KPHilbert.Place F) (y : (KPHilbert.Completion F v)ˣ) :
    KPPGLLocalCover.A F ζ hζ v y ^ 3 = KPPGLLocalCover.A F ζ hζ v (y ^ 3) := by
  have hB := KPHilbert.B3_laws F ζ hζ v
  have hyy : KPHilbert.B3 F ζ hζ v y y = 1 := (hB.2.2.2.2.2 y).1
  have h2y : KPHilbert.B3 F ζ hζ v (y * y) y = 1 := by rw [hB.1, hyy, one_mul]
  change (KPPGLLocalCover.coverQuotient F ζ hζ v (KPStandardLocalRootLifts.A F ζ hζ v y)) ^ 3 = _
  rw [← map_pow]
  have hr : KPStandardLocalRootLifts.A F ζ hζ v y ^ 3 = KPStandardLocalRootLifts.A F ζ hζ v (y ^ 3) := by
    rw [pow_succ, pow_two, KPStandardLocalRootLifts.A_mul, hyy, one_pow, map_one, one_mul,
      KPStandardLocalRootLifts.A_mul, h2y, one_pow, map_one, one_mul]
    rw [pow_succ, pow_two]
  rw [hr]
  rfl

private theorem native_cube_positive
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (P : KPGlobalProductPolarizationCharacter.CompatibleLocalData F ζ hζ)
    (v : KPHilbert.Place F)
    (b : KPGlobalProductPolarizationCharacter.localPreimage F ζ hζ v (P.localData v).L) :
    ∃ u : (ℝ≥0)ˣ, (P.localData v).lambda b ^ 3 = KPGlobalCenterRationalCharacter.positiveComplex u := by
  obtain ⟨ε, y, hy⟩ := local_normal F ζ hζ v b.val
  have he : (KPPGLLocalCover.centralInjection F ζ hζ v ε) ^ 3 = 1 := by
    rw [← map_pow]
    have hε : ε ^ 3 = 1 := by apply Subtype.ext; exact ε.property
    rw [hε, map_one]
  have hc : Commute (KPPGLLocalCover.centralInjection F ζ hζ v ε) (KPPGLLocalCover.A F ζ hζ v y) := by
    have hr : Commute (KPLocalCover.centralInjection F ζ hζ v ε) (KPStandardLocalRootLifts.A F ζ hζ v y) :=
      (Subgroup.mem_center_iff.mp
        (KPLocalCover.centralInjection_range_le_center F ζ hζ v (show
          KPLocalCover.centralInjection F ζ hζ v ε ∈ (KPLocalCover.centralInjection F ζ hζ v).range from ⟨ε, rfl⟩))
        (KPStandardLocalRootLifts.A F ζ hζ v y)).symm
    exact hr.map (KPPGLLocalCover.coverQuotient F ζ hζ v)
  have hp : b.val.val ^ 3 = KPPGLLocalCover.A F ζ hζ v (y ^ 3) := by
    rw [hy, hc.mul_pow, he, one_mul, local_A_cube]
  let z : KPGlobalProductPolarizationCharacter.localCenter F ζ hζ v :=
    ⟨b.val ^ 3, by
      change KPGlobalProductPolarizationCharacter.localProjection F ζ hζ v (b.val ^ 3) = 1
      rw [map_pow]; exact local_class_cube F v _⟩
  have hz := (P.localData v).extends_center (b ^ 3) z rfl
  have hf := KPGlobalProductPolarizationCharacter.localOmega_raw_formula F ζ hζ v z
    (KPStandardLocalRootLifts.A F ζ hζ v (y ^ 3)) hp.symm
  have hv := ProductPolarizationCharacterDescent.raw_value_on_cube_normal_word F ζ hζ v
    1 (y ^ 3) (by
      change QuotientGroup.mk' _ (y ^ 3) = 1
      exact (QuotientGroup.eq_one_iff _).mpr ⟨y, rfl⟩)
    (KPStandardLocalRootLifts.A F ζ hζ v (y ^ 3)) (by rw [map_one, one_mul]; rfl)
  rw [map_pow, hf, hv, map_one, one_mul] at hz
  exact ⟨_, hz⟩

def normUnit : ℂˣ →* (ℝ≥0)ˣ := Units.map nnnormHom.toMonoidHom

private theorem normUnit_positive (u : (ℝ≥0)ˣ) :
    normUnit (KPGlobalCenterRationalCharacter.positiveComplex u) = u := by
  apply Units.ext
  change ‖((KPGlobalCenterRationalCharacter.positiveComplex u : ℂˣ) : ℂ)‖₊ = (u : ℝ≥0)
  apply NNReal.coe_injective
  change ‖(((u : ℝ≥0) : ℝ) : ℂ)‖ = ((u : ℝ≥0) : ℝ)
  exact Complex.norm_of_nonneg (NNReal.coe_nonneg _)

private theorem normalized_cube (a : ℂˣ)
    (ha : ∃ u : (ℝ≥0)ˣ, a ^ 3 = KPGlobalCenterRationalCharacter.positiveComplex u) :
    (a / KPGlobalCenterRationalCharacter.positiveComplex (normUnit a)) ^ 3 = 1 := by
  obtain ⟨u, hu⟩ := ha
  have hn := congrArg normUnit hu
  rw [map_pow, normUnit_positive] at hn
  rw [div_pow, ← map_pow, hu, hn, div_self']

private theorem adjusted_normalized_cube
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (P : KPGlobalProductPolarizationCharacter.CompatibleLocalData F ζ hζ)
    (T : KPGlobalProductPolarizationCharacter.FiniteAdjustment F ζ hζ P)
    (v : KPHilbert.Place F)
    (b : KPGlobalProductPolarizationCharacter.localPreimage F ζ hζ v (P.localData v).L) :
    (KPGlobalProductPolarizationCharacter.adjustedLocalValue F ζ hζ P T v b /
      KPGlobalCenterRationalCharacter.positiveComplex (normUnit
        (KPGlobalProductPolarizationCharacter.adjustedLocalValue F ζ hζ P T v b))) ^ 3 = 1 := by
  apply normalized_cube
  obtain ⟨u, hu⟩ := native_cube_positive F ζ hζ P v b
  refine ⟨u, ?_⟩
  rw [KPGlobalProductPolarizationCharacter.adjustedLocalValue, mul_pow, adjustment_cube, mul_one]
  exact hu

def normalizedHom : ℂˣ →* ℂˣ where
  toFun a := a / KPGlobalCenterRationalCharacter.positiveComplex (normUnit a)
  map_one' := by simp
  map_mul' a b := by simp only [map_mul]; exact mul_div_mul_comm _ _ _ _

private theorem product_normalized_cube
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (P : KPGlobalProductPolarizationCharacter.CompatibleLocalData F ζ hζ)
    (T : KPGlobalProductPolarizationCharacter.FiniteAdjustment F ζ hζ P)
    (b : KPGlobalProductPolarizationCharacter.B F ζ hζ P) :
    normalizedHom (KPGlobalProductPolarizationCharacter.lambdaB F ζ hζ P T b) ^ 3 = 1 := by
  obtain ⟨x, hx⟩ := KPGlobalProductPolarizationCharacter.B_has_raw_lift F ζ hζ P b
  rw [KPGlobalProductPolarizationCharacter.lambdaB_raw_formula F ζ hζ P T b x hx,
    normalizedHom.map_finprod (KPGlobalProductPolarizationCharacter.rawProduct_finiteSupport F ζ hζ P T x)]
  let pow3 : ℂˣ →* ℂˣ := powMonoidHom 3
  change pow3 (∏ᶠ v, normalizedHom
    (KPGlobalProductPolarizationCharacter.adjustedLocalValue F ζ hζ P T v
      (KPGlobalProductPolarizationCharacter.rawCoordinate F ζ hζ P x v))) = 1
  have hm := pow3.map_finprod ((KPGlobalProductPolarizationCharacter.rawProduct_finiteSupport F ζ hζ P T x).comp (normalizedHom.map_one))
  simp only [Function.comp_apply] at hm
  rw [hm]
  have he : (fun v => pow3 (normalizedHom
      (KPGlobalProductPolarizationCharacter.adjustedLocalValue F ζ hζ P T v
        (KPGlobalProductPolarizationCharacter.rawCoordinate F ζ hζ P x v)))) = fun _ => 1 := by
    funext v
    exact adjusted_normalized_cube F ζ hζ P T v _
  rw [he, finprod_one]

theorem phaseCharacter_cube
    (F : Type) [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (C : KPGlobalTorusFiniteStages.CompatibleModelData F ζ hζ)
    (L : KPGlobalTorusFiniteStages.Level F ζ hζ C)
    (k : KPGlobalTorusFiniteStages.phaseGroup F ζ hζ C L) :
    KPGlobalTorusFiniteStages.phaseCharacter F ζ hζ C L k ^ 3 = 1 := by
  let b : KPGlobalTorusFiniteStages.B F ζ hζ C :=
    ⟨k.val, KPGlobalTorusFiniteStages.phase_inside_product F ζ hζ C L k.property⟩
  have hn : normUnit (KPGlobalProductPolarizationCharacter.lambdaB F ζ hζ C C.adjustment b) =
      KPGlobalCenterRationalCharacter.nu F ζ hζ b.val := by
    apply Units.ext
    apply NNReal.coe_injective
    exact KPGlobalProductPolarizationCharacter.lambdaB_norm F ζ hζ C C.adjustment b
  have hc := product_normalized_cube F ζ hζ C C.adjustment b
  change (KPGlobalProductPolarizationCharacter.lambdaB F ζ hζ C C.adjustment b /
    KPGlobalCenterRationalCharacter.positiveComplex
      (normUnit (KPGlobalProductPolarizationCharacter.lambdaB F ζ hζ C C.adjustment b))) ^ 3 = 1 at hc
  rw [hn] at hc
  exact hc

end

end DedekindZetaZeroFree.TorusFiniteCenterQuotient

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Torus.FiniteHeisenberg.CubicCenterQuotient
section






open scoped NumberField Classical

open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.TorusFiniteCenterQuotient

noncomputable section

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

open KPGlobalTorusFiniteStages

variable (C : CompatibleModelData F ζ hζ) (L : Level F ζ hζ C)

theorem diagonal_formula (t : KPGlobalTorusFunctionData.ordinaryTorus F) :
    KPGlobalCubicIdelePairing.diagonalPGL F (KPGlobalTorusFunctionData.torusRatio F t) = t.val := by
  let A := Classical.choose t.property
  have hA : QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F) A = t.val ∧
      A 1 0 = 0 ∧ A 0 1 = 0 := Classical.choose_spec t.property
  let u := (KPGlobalTorusFunctionData.diagonal_entries_units F A hA.2.1 hA.2.2).1.unit
  let w := (KPGlobalTorusFunctionData.diagonal_entries_units F A hA.2.1 hA.2.2).2.unit
  have hu : (u : KPAdelicCoverRestrictedProduct.Adeles F) = A 0 0 := IsUnit.unit_spec _
  have hw : (w : KPAdelicCoverRestrictedProduct.Adeles F) = A 1 1 := IsUnit.unit_spec _
  have heq : A = KPGlobalCubicIdelePairing.diagonalHom F (u * w⁻¹) *
      Matrix.GeneralLinearGroup.scalar (Fin 2) w := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [KPGlobalCubicIdelePairing.diagonalHom, KPGlobalCubicIdelePairing.diagonalMatrix,
        Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_scalar,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar, hu, hA.2.1, hA.2.2]
    exact hw.symm
  change QuotientGroup.mk' _ (KPGlobalCubicIdelePairing.diagonalHom F (u * w⁻¹)) = t.val
  rw [← hA.1, heq]
  have hs : QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F)
      (Matrix.GeneralLinearGroup.scalar (Fin 2) w) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr ⟨w, rfl⟩
  rw [(QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F)).map_mul, hs, mul_one]

def torusPullbackBridge : KPGlobalTorusFunctionData.E F ζ hζ →* KPGlobalCubicIdelePairing.E F ζ hζ where
  toFun e := ⟨(e.val, KPGlobalTorusFunctionData.p F ζ hζ e),
    (diagonal_formula F ⟨_, e.property⟩).symm⟩
  map_one' := by apply Subtype.ext; exact Prod.ext rfl (map_one _)
  map_mul' x y := by apply Subtype.ext; exact Prod.ext rfl (map_mul _ _ _)

private theorem torusPullbackBridge_injective :
    Function.Injective (torusPullbackBridge F ζ hζ) := by
  intro x y h
  exact Subtype.ext (congrArg (fun t : KPGlobalCubicIdelePairing.E F ζ hζ => t.val.1) h)

private theorem commute_iff_beta (x y : KPGlobalTorusFunctionData.E F ζ hζ) :
    Commute x y ↔ KPGlobalCubicIdelePairing.beta3 F ζ hζ
      (KPGlobalProductPolarizationCharacter.pD F ζ hζ x) (KPGlobalProductPolarizationCharacter.pD F ζ hζ y) = 1 := by
  have h := KPGlobalCubicIdelePairing.commutator_annihilators F ζ hζ
    (torusPullbackBridge F ζ hζ x) (torusPullbackBridge F ζ hζ y)
  constructor
  · intro hc
    exact h.mp (hc.map (torusPullbackBridge F ζ hζ))
  · intro hb
    apply torusPullbackBridge_injective F ζ hζ
    simpa only [map_mul] using (h.mpr hb).eq

def phaseInclusion : phaseGroup F ζ hζ C L →* stageDomain F ζ hζ C L :=
  Subgroup.inclusion (phase_inside_domain F ζ hζ C L)

def phaseInDomain : Subgroup (stageDomain F ζ hζ C L) :=
  (phaseGroup F ζ hζ C L).comap (stageDomain F ζ hζ C L).subtype

def phaseKernel : Subgroup (stageDomain F ζ hζ C L) :=
  (phaseCharacter F ζ hζ C L).ker.map (phaseInclusion F ζ hζ C L)

theorem phaseKernel_le_phaseInDomain :
    phaseKernel F ζ hζ C L ≤ phaseInDomain F ζ hζ C L := by
  rintro x ⟨k, hk, rfl⟩
  exact k.property

def domainProjection : stageDomain F ζ hζ C L →* symplecticQuotient F ζ hζ C L :=
  (QuotientGroup.mk' _).comp ((pD F ζ hζ).restrict (fun _ hx => hx))

theorem domainProjection_kernel :
    (domainProjection F ζ hζ C L).ker = phaseInDomain F ζ hζ C L := by
  ext x
  change QuotientGroup.mk (⟨pD F ζ hζ x.val, x.property⟩ : annihilator F ζ hζ L.K) = 1 ↔
    pD F ζ hζ x.val ∈ L.K
  exact QuotientGroup.eq_one_iff _

theorem phaseInclusion_central (k : phaseGroup F ζ hζ C L) (x : stageDomain F ζ hζ C L) :
    Commute (phaseInclusion F ζ hζ C L k) x := by
  apply Subtype.ext
  exact ((commute_iff_beta F ζ hζ x.val k.val).mpr (x.property _ k.property)).symm.eq

theorem phaseInDomain_central : phaseInDomain F ζ hζ C L ≤ Subgroup.center (stageDomain F ζ hζ C L) := by
  intro x hx
  apply Subgroup.mem_center_iff.mpr
  intro y
  exact (phaseInclusion_central F ζ hζ C L ⟨x.val, hx⟩ y).symm.eq

theorem phaseKernel_central : phaseKernel F ζ hζ C L ≤ Subgroup.center (stageDomain F ζ hζ C L) :=
  (phaseKernel_le_phaseInDomain F ζ hζ C L).trans (phaseInDomain_central F ζ hζ C L)

instance phaseKernel_normal : (phaseKernel F ζ hζ C L).Normal :=
  Subgroup.normal_of_le_center (phaseKernel_central F ζ hζ C L)

abbrev H := stageDomain F ζ hζ C L ⧸ phaseKernel F ζ hζ C L

def center : Subgroup (H F ζ hζ C L) :=
  (phaseInDomain F ζ hζ C L).map (QuotientGroup.mk' _)

def projection : H F ζ hζ C L →* symplecticQuotient F ζ hζ C L :=
  QuotientGroup.lift _ (domainProjection F ζ hζ C L) (by
    rw [domainProjection_kernel]
    exact phaseKernel_le_phaseInDomain F ζ hζ C L)

theorem projection_kernel : (projection F ζ hζ C L).ker = center F ζ hζ C L := by
  ext h
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective h
  constructor
  · intro hx
    apply Subgroup.mem_map.mpr
    refine ⟨x, ?_, rfl⟩
    rw [← domainProjection_kernel]
    exact hx
  · rintro ⟨y, hy, he⟩
    have hy' : domainProjection F ζ hζ C L y = 1 := by
      change y ∈ (domainProjection F ζ hζ C L).ker
      rw [domainProjection_kernel]; exact hy
    have hh := congrArg (projection F ζ hζ C L) he
    change domainProjection F ζ hζ C L y = domainProjection F ζ hζ C L x at hh
    exact hh.symm.trans hy'

def phaseToCenter : phaseGroup F ζ hζ C L →* center F ζ hζ C L :=
  { toFun := fun k => ⟨QuotientGroup.mk (phaseInclusion F ζ hζ C L k),
      Subgroup.mem_map.mpr ⟨phaseInclusion F ζ hζ C L k, k.property, rfl⟩⟩
    map_one' := by apply Subtype.ext; exact map_one ((QuotientGroup.mk' _).comp (phaseInclusion F ζ hζ C L))
    map_mul' := by intro x y; apply Subtype.ext; exact map_mul ((QuotientGroup.mk' _).comp (phaseInclusion F ζ hζ C L)) x y }

theorem phaseToCenter_surjective : Function.Surjective (phaseToCenter F ζ hζ C L) := by
  rintro ⟨z, x, hx, rfl⟩
  exact ⟨⟨x.val, hx⟩, rfl⟩

theorem phaseToCenter_kernel :
    (phaseToCenter F ζ hζ C L).ker = (phaseCharacter F ζ hζ C L).ker := by
  ext k
  change (phaseToCenter F ζ hζ C L k = 1) ↔ phaseCharacter F ζ hζ C L k = 1
  rw [Subtype.ext_iff]
  change QuotientGroup.mk (phaseInclusion F ζ hζ C L k) = 1 ↔ _
  rw [QuotientGroup.eq_one_iff]
  constructor
  · rintro ⟨k', hk', he⟩
    have he' : k' = k := (Subgroup.inclusion_injective _) he
    rwa [he'] at hk'
  · intro hk
    exact Subgroup.mem_map.mpr ⟨k, hk, rfl⟩

def centerCharacter : center F ζ hζ C L →* ℂˣ :=
  (phaseToCenter F ζ hζ C L).liftOfSurjective (phaseToCenter_surjective F ζ hζ C L)
    ⟨phaseCharacter F ζ hζ C L, by rw [phaseToCenter_kernel]⟩

theorem centerCharacter_phase (k : phaseGroup F ζ hζ C L) :
    centerCharacter F ζ hζ C L (phaseToCenter F ζ hζ C L k) = phaseCharacter F ζ hζ C L k := by
  exact MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _

theorem centerCharacter_faithful : Function.Injective (centerCharacter F ζ hζ C L) := by
  intro x y he
  obtain ⟨k, rfl⟩ := phaseToCenter_surjective F ζ hζ C L x
  obtain ⟨k', rfl⟩ := phaseToCenter_surjective F ζ hζ C L y
  rw [centerCharacter_phase, centerCharacter_phase] at he
  apply Subtype.ext
  change QuotientGroup.mk (phaseInclusion F ζ hζ C L k) = QuotientGroup.mk (phaseInclusion F ζ hζ C L k')
  apply QuotientGroup.eq.mpr
  apply Subgroup.mem_map.mpr
  refine ⟨k⁻¹ * k', ?_, by simp only [map_mul, map_inv]⟩
  change phaseCharacter F ζ hζ C L (k⁻¹ * k') = 1
  rw [map_mul, map_inv, he, inv_mul_cancel]

def rootPhase (ε : rootsOfUnity 3 F) : phaseGroup F ζ hζ C L :=
  ⟨(KPGlobalCenterRationalCharacter.centralRoot F ζ hζ ε).val, by
    have hz := (KPGlobalCenterRationalCharacter.centralRoot F ζ hζ ε).property
    have hb := KPGlobalProductPolarizationCharacter.center_le_B F ζ hζ C hz
    have hr : (KPGlobalCenterRationalCharacter.centralRoot F ζ hζ ε).val ∈ R F ζ hζ :=
      Subgroup.mem_sup_right hz
    have hi : (KPGlobalCenterRationalCharacter.centralRoot F ζ hζ ε).val ∈ R F ζ hζ ⊓ B F ζ hζ C := ⟨hr, hb⟩
    rw [KPGlobalProductPolarizationCharacter.rational_intersection_preimage F ζ hζ C] at hi
    have hp : pD F ζ hζ (KPGlobalCenterRationalCharacter.centralRoot F ζ hζ ε).val = 1 := by
      have hker : KPAdelicCoverRestrictedProduct.pglCentralInjection F ζ hζ ε ∈
          (KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ).ker := by
        rw [← KPAdelicCoverRestrictedProduct.pglCentralInjection_kernel F ζ hζ]
        exact ⟨ε, rfl⟩
      have hp : KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ
          (KPGlobalCenterRationalCharacter.centralRoot F ζ hζ ε).val.val = 1 := by
        rw [KPGlobalCenterRationalCharacter.centralRoot_formula]
        exact MonoidHom.mem_ker.mp hker
      have ht : ((KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ).restrict
          (fun t ht => ht)) (KPGlobalCenterRationalCharacter.centralRoot F ζ hζ ε).val =
            (1 : KPGlobalTorusFunctionData.ordinaryTorus F) := Subtype.ext hp
      change QuotientGroup.mk' _ (KPGlobalTorusFunctionData.torusRatio F _) = 1
      rw [ht, map_one, map_one]
    change pD F ζ hζ (KPGlobalCenterRationalCharacter.centralRoot F ζ hζ ε).val ∈ L.K
    rw [hp]; exact L.K.one_mem⟩

theorem rootPhase_character (ε : rootsOfUnity 3 F) :
    phaseCharacter F ζ hζ C L (rootPhase F ζ hζ C L ε) = KPGlobalTorusFunctionData.iota F ζ hζ ε := by
  let z := KPGlobalCenterRationalCharacter.centralRoot F ζ hζ ε
  let b : B F ζ hζ C := ⟨z.val, KPGlobalProductPolarizationCharacter.center_le_B F ζ hζ C z.property⟩
  change KPGlobalProductPolarizationCharacter.lambdaB F ζ hζ C C.adjustment b /
    KPGlobalCenterRationalCharacter.positiveComplex (KPGlobalCenterRationalCharacter.nu F ζ hζ z.val) = _
  rw [KPGlobalProductPolarizationCharacter.lambdaB_extends_center F ζ hζ C C.adjustment b z rfl,
    KPGlobalCenterRationalCharacter.nu_centralRoot, map_one, div_one,
    KPGlobalCenterRationalCharacter.omegaA_genuine]

def rootPhaseHom : rootsOfUnity 3 F →* phaseGroup F ζ hζ C L where
  toFun := rootPhase F ζ hζ C L
  map_one' := by
    apply Subtype.ext
    apply Subtype.ext
    change (KPGlobalCenterRationalCharacter.centralRoot F ζ hζ 1).val.val = 1
    rw [KPGlobalCenterRationalCharacter.centralRoot_formula, map_one]
  map_mul' ε δ := by
    apply Subtype.ext
    apply Subtype.ext
    change (KPGlobalCenterRationalCharacter.centralRoot F ζ hζ (ε * δ)).val.val =
      (KPGlobalCenterRationalCharacter.centralRoot F ζ hζ ε).val.val *
        (KPGlobalCenterRationalCharacter.centralRoot F ζ hζ δ).val.val
    rw [KPGlobalCenterRationalCharacter.centralRoot_formula,
      KPGlobalCenterRationalCharacter.centralRoot_formula,
      KPGlobalCenterRationalCharacter.centralRoot_formula, map_mul]

def rootToH : rootsOfUnity 3 F →* H F ζ hζ C L :=
  (center F ζ hζ C L).subtype.comp ((phaseToCenter F ζ hζ C L).comp (rootPhaseHom F ζ hζ C L))

def cubicCenter : Subgroup (H F ζ hζ C L) := (rootToH F ζ hζ C L).range

theorem cubicCenter_le_center : cubicCenter F ζ hζ C L ≤ center F ζ hζ C L := by
  rintro _ ⟨ε, rfl⟩
  exact (phaseToCenter F ζ hζ C L (rootPhase F ζ hζ C L ε)).property

instance cubicCenter_finite : Finite (cubicCenter F ζ hζ C L) := by
  exact Set.finite_range _ |>.to_subtype

theorem rootToH_injective : Function.Injective (rootToH F ζ hζ C L) := by
  intro ε δ he
  have hc : phaseToCenter F ζ hζ C L (rootPhase F ζ hζ C L ε) =
      phaseToCenter F ζ hζ C L (rootPhase F ζ hζ C L δ) := Subtype.ext he
  have hi := congrArg (centerCharacter F ζ hζ C L) hc
  rw [centerCharacter_phase, centerCharacter_phase, rootPhase_character, rootPhase_character] at hi
  have h6 := KPLocalCover.coefficientEmbedding_injective F ζ hζ hi
  exact Subtype.ext (congrArg (fun t : rootsOfUnity 6 F => (t : Fˣ)) h6)

def cubicCenterEquiv : rootsOfUnity 3 F ≃* cubicCenter F ζ hζ C L :=
  MulEquiv.ofBijective (rootToH F ζ hζ C L).rangeRestrict
    ⟨fun x y h => rootToH_injective F ζ hζ C L
      (congrArg (fun z : cubicCenter F ζ hζ C L => (z : H F ζ hζ C L)) h),
      fun ⟨z, ε, hε⟩ => ⟨ε, Subtype.ext hε⟩⟩

end

end DedekindZetaZeroFree.TorusFiniteCenterQuotient

section

open scoped NumberField Classical
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.TorusFiniteCenterQuotient
noncomputable section
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
open KPGlobalTorusFiniteStages

variable (C : CompatibleModelData F ζ hζ) (L : Level F ζ hζ C)

private theorem commutator_root (x y : KPGlobalTorusFunctionData.E F ζ hζ) :
    x * y * x⁻¹ * y⁻¹ =
      (KPGlobalCenterRationalCharacter.centralRoot F ζ hζ
        (KPGlobalCubicIdelePairing.beta3 F ζ hζ
          (KPGlobalProductPolarizationCharacter.pD F ζ hζ x)
          (KPGlobalProductPolarizationCharacter.pD F ζ hζ y) ^ 4)).val := by
  apply Subtype.ext
  have h := congrArg (fun t : KPGlobalCubicIdelePairing.E F ζ hζ => t.val.1)
    (KPGlobalCubicIdelePairing.actual_torus_commutator F ζ hζ
      (torusPullbackBridge F ζ hζ x) (torusPullbackBridge F ζ hζ y))
  rw [KPGlobalCenterRationalCharacter.centralRoot_formula]
  exact h

theorem domainProjection_surjective : Function.Surjective (domainProjection F ζ hζ C L) := by
  intro v
  obtain ⟨d, rfl⟩ := QuotientGroup.mk_surjective v
  obtain ⟨t, ht⟩ := KPGlobalTorusFiniteStagesCofinality.finiteTorusClassProjection_surjective F ζ hζ d.val
  have ht' : pD F ζ hζ t.val = d.val := ht
  refine ⟨⟨t.val, ?_⟩, ?_⟩
  · change pD F ζ hζ t.val ∈ annihilator F ζ hζ L.K
    rw [ht']; exact d.property
  · change QuotientGroup.mk (⟨pD F ζ hζ t.val, _⟩ : annihilator F ζ hζ L.K) = QuotientGroup.mk d
    apply congrArg QuotientGroup.mk
    exact Subtype.ext ht'

theorem projection_surjective : Function.Surjective (projection F ζ hζ C L) := by
  intro v
  obtain ⟨x, hx⟩ := domainProjection_surjective F ζ hζ C L v
  exact ⟨QuotientGroup.mk x, hx⟩

theorem center_central : center F ζ hζ C L ≤ Subgroup.center (H F ζ hζ C L) := by
  rintro z ⟨x, hx, rfl⟩
  apply Subgroup.mem_center_iff.mpr
  intro h
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective h
  exact congrArg QuotientGroup.mk (Subgroup.mem_center_iff.mp (phaseInDomain_central F ζ hζ C L hx) y)

theorem commutator_formula (x y : stageDomain F ζ hζ C L) :
    QuotientGroup.mk (x * y * x⁻¹ * y⁻¹) =
      (phaseToCenter F ζ hζ C L (rootPhase F ζ hζ C L
        (stagePairing F ζ hζ C L (domainProjection F ζ hζ C L x)
          (domainProjection F ζ hζ C L y) ^ 4))).val := by
  apply congrArg QuotientGroup.mk
  apply Subtype.ext
  change x.val * y.val * x.val⁻¹ * y.val⁻¹ = _
  have hp : stagePairing F ζ hζ C L (domainProjection F ζ hζ C L x)
      (domainProjection F ζ hζ C L y) = KPGlobalCubicIdelePairing.beta3 F ζ hζ (pD F ζ hζ x.val) (pD F ζ hζ y.val) :=
    stagePairing_formula F ζ hζ C L _ _
  rw [hp]
  exact commutator_root F ζ hζ x.val y.val

end
end DedekindZetaZeroFree.TorusFiniteCenterQuotient

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Torus.SmoothPeriodizationAndAveraging
section








open scoped NumberField Classical NNReal
open NumberField IsDedekindDomain MeasureTheory

namespace DedekindZetaZeroFree.KPGlobalTorusPeriodizationInverse
noncomputable section
set_option autoImplicit false

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

abbrev E := KPGlobalTorusFiniteStages.E F ζ hζ
abbrev A := KPGlobalTorusFiniteStages.A F
abbrev R := KPGlobalTorusFiniteStages.R F ζ hζ
abbrev ModelData := KPGlobalTorusFiniteStages.CompatibleModelData F ζ hζ
abbrev M (C : ModelData F ζ hζ) := KPGlobalTorusFiniteStages.M F ζ hζ C
abbrev B (C : ModelData F ζ hζ) := KPGlobalTorusFiniteStages.B F ζ hζ C
abbrev J (C : ModelData F ζ hζ) := KPGlobalTorusFiniteStages.J F ζ hζ C
abbrev pD := KPGlobalTorusFiniteStages.pD F ζ hζ

abbrev PeriodizationIndex (C : ModelData F ζ hζ) :=
  A F ⧸ (J F ζ hζ C).comap (A F).subtype

abbrev CompactIndex (C : ModelData F ζ hζ) :=
  M F ζ hζ C ⧸ (J F ζ hζ C).comap (M F ζ hζ C).subtype

def intersectionInB (C : ModelData F ζ hζ) : Subgroup (B F ζ hζ C) :=
  (R F ζ hζ).comap (B F ζ hζ C).subtype

instance intersectionInB_normal (C : ModelData F ζ hζ) :
    (intersectionInB F ζ hζ C).Normal := by
  constructor
  intro n hn g
  have hc := (KPGlobalProductPolarizationCharacter.B_maximal_abelian F ζ hζ C).1
    g.val g.property n.val n.property
  have he : g * n * g⁻¹ = n := by
    apply Subtype.ext
    change g.val * n.val * g.val⁻¹ = n.val
    rw [hc.eq, mul_assoc, mul_inv_cancel, mul_one]
  rwa [he]

def averagingClass (C : ModelData F ζ hζ) (b : B F ζ hζ C) :
    CompactIndex F ζ hζ C :=
  QuotientGroup.mk (⟨pD F ζ hζ b.val, b.property⟩ : M F ζ hζ C)

private lemma diag_inverse (A : KPGlobalTorusFunctionData.AdelicMatrixGroup F)
    (h10 : A 1 0 = 0) (h01 : A 0 1 = 0) :
    (KPGlobalTorusFunctionData.diagonal_entries_units F A h10 h01).1.unit⁻¹.val = A⁻¹ 0 0 := by
  have h := congrArg (fun B : Matrix (Fin 2) (Fin 2) (KPAdelicCoverRestrictedProduct.Adeles F) => B 0 0) A.inv_mul
  simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.GeneralLinearGroup.coe_one, Matrix.one_apply, h10, mul_zero, add_zero, if_pos rfl] at h
  have hu := (KPGlobalTorusFunctionData.diagonal_entries_units F A h10 h01).1.unit_spec
  change A⁻¹ 0 0 * A 0 0 = 1 at h
  let u := (KPGlobalTorusFunctionData.diagonal_entries_units F A h10 h01).1.unit
  have hu' : (u : KPAdelicCoverRestrictedProduct.Adeles F) = A 0 0 := hu
  calc
    _ = (u⁻¹ : KPGlobalTorusFunctionData.Ideles F).val * 1 := (mul_one _).symm
    _ = (u⁻¹ : KPGlobalTorusFunctionData.Ideles F).val * (A⁻¹ 0 0 * A 0 0) := by rw [h]
    _ = A⁻¹ 0 0 := by rw [← hu']; simp [← mul_assoc, mul_comm]
private lemma diag_inverse11 (A : KPGlobalTorusFunctionData.AdelicMatrixGroup F)
    (h10 : A 1 0 = 0) (h01 : A 0 1 = 0) :
    (KPGlobalTorusFunctionData.diagonal_entries_units F A h10 h01).2.unit⁻¹.val = A⁻¹ 1 1 := by
  have h := congrArg (fun B : Matrix (Fin 2) (Fin 2) (KPAdelicCoverRestrictedProduct.Adeles F) => B 1 1) A.inv_mul
  simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.GeneralLinearGroup.coe_one, Matrix.one_apply, h01, mul_zero, zero_add, if_pos rfl] at h
  have hu := (KPGlobalTorusFunctionData.diagonal_entries_units F A h10 h01).2.unit_spec
  change A⁻¹ 1 1 * A 1 1 = 1 at h
  let u := (KPGlobalTorusFunctionData.diagonal_entries_units F A h10 h01).2.unit
  have hu' : (u : KPAdelicCoverRestrictedProduct.Adeles F) = A 1 1 := hu
  calc
    _ = (u⁻¹ : KPGlobalTorusFunctionData.Ideles F).val * 1 := (mul_one _).symm
    _ = (u⁻¹ : KPGlobalTorusFunctionData.Ideles F).val * (A⁻¹ 1 1 * A 1 1) := by rw [h]
    _ = A⁻¹ 1 1 := by rw [← hu']; simp [← mul_assoc, mul_comm]
private lemma preimage_diag (A : KPGlobalTorusFunctionData.AdelicMatrixGroup F)
    (hA : QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F) A ∈
      KPGlobalTorusFunctionData.ordinaryTorus F) : A 1 0 = 0 ∧ A 0 1 = 0 := by
  obtain ⟨B, hB, h10, h01⟩ := hA
  rw [QuotientGroup.mk'_eq_mk'] at hB
  obtain ⟨z, hz, he⟩ := hB
  obtain ⟨u, rfl⟩ := hz
  rw [← he]
  simp [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_scalar,
    Matrix.mul_apply, Matrix.scalar, Fin.sum_univ_two, h01, h10]
private lemma ratio_continuous : Continuous (KPGlobalTorusFunctionData.torusRatio F) := by
  let q := QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F)
  let S := (KPGlobalTorusFunctionData.ordinaryTorus F : Set (KPAdelicCoverRestrictedProduct.AdelicPGL2 F))
  have hq : IsOpenQuotientMap q := QuotientGroup.isOpenQuotientMap_mk
  apply (hq.restrictPreimage S).isQuotientMap.continuous_iff.mpr
  let u (A : q ⁻¹' S) := (KPGlobalTorusFunctionData.diagonal_entries_units F A.val
    (preimage_diag F A.val A.property).1 (preimage_diag F A.val A.property).2).1.unit
  let w (A : q ⁻¹' S) := (KPGlobalTorusFunctionData.diagonal_entries_units F A.val
    (preimage_diag F A.val A.property).1 (preimage_diag F A.val A.property).2).2.unit
  have hu : Continuous u := by
    apply Units.continuous_iff.mpr
    constructor
    · change Continuous (fun A : q ⁻¹' S => (u A).val)
      have he : (fun A : q ⁻¹' S => (u A).val) = fun A => A.val 0 0 := by
        funext A; exact IsUnit.unit_spec _
      rw [he]
      exact (show Continuous (fun A : KPGlobalTorusFunctionData.AdelicMatrixGroup F => A 0 0) from (continuous_apply 0).comp ((continuous_apply 0).comp (Units.continuous_val : Continuous (fun A : KPGlobalTorusFunctionData.AdelicMatrixGroup F => A.val)))).comp continuous_subtype_val
    · have he : (fun A : q ⁻¹' S => (u A)⁻¹.val) = fun A => A.val⁻¹ 0 0 := by
        funext A; exact diag_inverse F A.val (preimage_diag F A.val A.property).1 (preimage_diag F A.val A.property).2
      change Continuous (fun A : q ⁻¹' S => (u A)⁻¹.val)
      rw [he]
      exact (show Continuous (fun A : KPGlobalTorusFunctionData.AdelicMatrixGroup F => A⁻¹ 0 0) from (continuous_apply 0).comp ((continuous_apply 0).comp (Units.continuous_coe_inv : Continuous (fun A : KPGlobalTorusFunctionData.AdelicMatrixGroup F => (A⁻¹ : KPGlobalTorusFunctionData.AdelicMatrixGroup F).val)))).comp continuous_subtype_val
  have hw : Continuous w := by
    apply Units.continuous_iff.mpr
    constructor
    · change Continuous (fun A : q ⁻¹' S => (w A).val)
      have he : (fun A : q ⁻¹' S => (w A).val) = fun A => A.val 1 1 := by
        funext A; exact IsUnit.unit_spec _
      rw [he]
      exact (show Continuous (fun A : KPGlobalTorusFunctionData.AdelicMatrixGroup F => A 1 1) from (continuous_apply 1).comp ((continuous_apply 1).comp (Units.continuous_val : Continuous (fun A : KPGlobalTorusFunctionData.AdelicMatrixGroup F => A.val)))).comp continuous_subtype_val
    · have he : (fun A : q ⁻¹' S => (w A)⁻¹.val) = fun A => A.val⁻¹ 1 1 := by
        funext A; exact diag_inverse11 F A.val (preimage_diag F A.val A.property).1 (preimage_diag F A.val A.property).2
      change Continuous (fun A : q ⁻¹' S => (w A)⁻¹.val)
      rw [he]
      exact (show Continuous (fun A : KPGlobalTorusFunctionData.AdelicMatrixGroup F => A⁻¹ 1 1) from (continuous_apply 1).comp ((continuous_apply 1).comp (Units.continuous_coe_inv : Continuous (fun A : KPGlobalTorusFunctionData.AdelicMatrixGroup F => (A⁻¹ : KPGlobalTorusFunctionData.AdelicMatrixGroup F).val)))).comp continuous_subtype_val
  have he : (KPGlobalTorusFunctionData.torusRatio F) ∘ S.restrictPreimage q =
      fun A => u A * (w A)⁻¹ := by
    funext A
    apply Units.ext
    exact KPGlobalTorusFunctionData.ratio_formula F _ A.val rfl
      (preimage_diag F A.val A.property).1 (preimage_diag F A.val A.property).2
  rw [he]
  exact hu.mul hw.inv

private lemma pD_continuous :
    Continuous (KPGlobalProductPolarizationCharacter.pD F ζ hζ) := by
  apply QuotientGroup.continuous_mk.comp
  apply (ratio_continuous F).comp
  exact ((KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.2.continuous.comp
    continuous_subtype_val).subtype_mk (fun t => t.property)

instance compactIndex_compact (C : ModelData F ζ hζ) :
    CompactSpace (CompactIndex F ζ hζ C) := by
  letI : CompactSpace (M F ζ hζ C) := isCompact_iff_compactSpace.mp
    (KPGlobalProductPolarizationCharacter.M_compact_open F ζ hζ C).1
  infer_instance

instance compactIndex_t2 (C : ModelData F ζ hζ) :
    T2Space (CompactIndex F ζ hζ C) := by
  letI := KPGlobalCubicIdelePairing.hausdorff F
  letI := KPGlobalProductPolarizationCharacter.J_finite F ζ hζ C
  have hj : Set.Finite (J F ζ hζ C : Set (KPGlobalCubicIdelePairing.D F)) := by
    simpa using (Set.finite_range (fun j : J F ζ hζ C => j.val))
  haveI : IsClosed (((J F ζ hζ C).comap (M F ζ hζ C).subtype) : Set (M F ζ hζ C)) :=
    hj.isClosed.preimage continuous_subtype_val
  infer_instance

instance compactIndex_topologicalGroup (C : ModelData F ζ hζ) :
    IsTopologicalGroup (CompactIndex F ζ hζ C) := by
  infer_instance

instance compactIndex_measurable (C : ModelData F ζ hζ) :
    MeasurableSpace (CompactIndex F ζ hζ C) := borel _

instance compactIndex_borel (C : ModelData F ζ hζ) :
    BorelSpace (CompactIndex F ζ hζ C) := ⟨rfl⟩

def probabilityHaar (C : ModelData F ζ hζ) : Measure (CompactIndex F ζ hζ C) :=
  Measure.haarMeasure ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩

theorem probabilityHaar_mass (C : ModelData F ζ hζ) :
    probabilityHaar F ζ hζ C Set.univ = 1 := by
  exact Measure.haarMeasure_self

instance probabilityHaar_isHaar (C : ModelData F ζ hζ) :
    (probabilityHaar F ζ hζ C).IsHaarMeasure := by
  unfold probabilityHaar
  infer_instance

instance probabilityHaar_isProbability (C : ModelData F ζ hζ) :
    IsProbabilityMeasure (probabilityHaar F ζ hζ C) := by
  exact ⟨probabilityHaar_mass F ζ hζ C⟩

def rationalModel : KPGlobalTorusFunctionData.Polarization F ζ hζ where
  H := R F ζ hζ
  closed := KPGlobalCenterRationalCharacter.R_closed F ζ hζ
  abelian := by
    intro x y
    apply Subtype.ext
    exact ((KPGlobalCenterRationalCharacter.R_maximal_abelian F ζ hζ).1
      x.val x.property y.val y.property).eq
  contains_center := le_sup_right
  character := KPGlobalCenterRationalCharacter.lambdaR F ζ hζ

def productModel (C : ModelData F ζ hζ) : KPGlobalTorusFunctionData.Polarization F ζ hζ where
  H := B F ζ hζ C
  closed := KPGlobalProductPolarizationCharacter.B_closed F ζ hζ C
  abelian := by
    intro x y
    apply Subtype.ext
    exact ((KPGlobalProductPolarizationCharacter.B_maximal_abelian F ζ hζ C).1
      x.val x.property y.val y.property).eq
  contains_center := KPGlobalProductPolarizationCharacter.center_le_B F ζ hζ C
  character := KPGlobalProductPolarizationCharacter.lambdaB F ζ hζ C C.adjustment

abbrev RationalSmooth := KPGlobalTorusFunctionData.TorusSmoothUnion F ζ hζ (rationalModel F ζ hζ)
abbrev ProductSmooth (C : ModelData F ζ hζ) :=
  KPGlobalTorusFunctionData.TorusSmoothUnion F ζ hζ (productModel F ζ hζ C)
abbrev RationalUnitary := KPGlobalTorusFunctionData.TorusSmoothUnion F ζ hζ
  (KPGlobalTorusFiniteStages.rationalModel F ζ hζ)
abbrev ProductUnitary (C : ModelData F ζ hζ) :=
  KPGlobalTorusFunctionData.TorusSmoothUnion F ζ hζ (KPGlobalTorusFiniteStages.productModel F ζ hζ C)

local instance modelTopology (P : KPGlobalTorusFunctionData.Polarization F ζ hζ) :
    TopologicalSpace (KPGlobalTorusFunctionData.TorusSmoothUnion F ζ hζ P) :=
  KPGlobalTorusFunctionData.torusSmoothTopology F ζ hζ P

def rationalClass (r : R F ζ hζ) : A F :=
  ⟨pD F ζ hζ r.val, by
    have hr : r.val ∈ KPGlobalCenterRationalCharacter.R F ζ hζ := r.property
    rw [KPGlobalCenterRationalCharacter.R_eq_principal_preimage F ζ hζ] at hr
    exact hr⟩

def periodizationClass (C : ModelData F ζ hζ) (r : R F ζ hζ) :
    PeriodizationIndex F ζ hζ C := QuotientGroup.mk (rationalClass F ζ hζ r)

structure PeriodizationRepresentatives (C : ModelData F ζ hζ) where
  lift : PeriodizationIndex F ζ hζ C → R F ζ hζ
  projects : ∀ a, periodizationClass F ζ hζ C (lift a) = a

 theorem rationalLift_mem (y : Fˣ) :
    KPGlobalTorusFunctionData.s F ζ hζ y ∈ R F ζ hζ := by
  exact Subgroup.mem_sup_left ⟨y, rfl⟩

def rationalLift (y : Fˣ) : R F ζ hζ :=
  ⟨KPGlobalTorusFunctionData.s F ζ hζ y, rationalLift_mem F ζ hζ y⟩

private theorem rationalLift_projection (y : Fˣ) : KPGlobalTorusFunctionData.p F ζ hζ (rationalLift F ζ hζ y).val = IdeleGroup.unitEmbedding (𝓞 F) F y := by
  apply Units.val_injective
  let t : KPGlobalTorusFunctionData.ordinaryTorus F :=
    ⟨KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ (rationalLift F ζ hζ y).val.val,
      (rationalLift F ζ hζ y).val.property⟩
  let a := KPAdelicCoverRestrictedProduct.rationalBase F (KPGlobalTorusFunctionData.rationalDiagonal F y)
  have ha : QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F) a = t.val := by
    change QuotientGroup.mk' _ a = QuotientGroup.lift _ _ _ (QuotientGroup.mk _)
    simp only [QuotientGroup.lift_mk, MonoidHom.comp_apply]
    exact congrArg (QuotientGroup.mk' _) (KPAdelicCoverRestrictedProduct.projection_rationalSection F ζ hζ _).symm
  have h10 : a 1 0 = 0 := by simp [a, KPAdelicCoverRestrictedProduct.rationalBase, KPGlobalTorusFunctionData.rationalDiagonal, KubotaRankTwo.d]
  have h01 : a 0 1 = 0 := by simp [a, KPAdelicCoverRestrictedProduct.rationalBase, KPGlobalTorusFunctionData.rationalDiagonal, KubotaRankTwo.d]
  change (KPGlobalTorusFunctionData.torusRatio F t : KPGlobalTorusFunctionData.Adeles F) = _
  have h11 : (KPGlobalTorusFunctionData.diagonal_entries_units F a h10 h01).2.unit = 1 := by
    apply Units.val_injective
    rw [IsUnit.unit_spec]
    simp [a, KPAdelicCoverRestrictedProduct.rationalBase, KPGlobalTorusFunctionData.rationalDiagonal, KubotaRankTwo.d]
  rw [KPGlobalTorusFunctionData.ratio_formula F t a ha h10 h01, h11, inv_one, Units.val_one, mul_one, IsUnit.unit_spec]
  rfl

 theorem rational_representatives_exist (C : ModelData F ζ hζ) :
    ∃ s : PeriodizationRepresentatives F ζ hζ C,
      ∀ a, ∃ y : Fˣ, s.lift a = rationalLift F ζ hζ y := by
  have hs : ∀ a : PeriodizationIndex F ζ hζ C, ∃ y : Fˣ,
      periodizationClass F ζ hζ C (rationalLift F ζ hζ y) = a := by
    intro a
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨y, hy⟩ := x.property
    refine ⟨y, ?_⟩
    apply congrArg QuotientGroup.mk
    apply Subtype.ext
    change pD F ζ hζ (rationalLift F ζ hζ y).val = x.val
    change QuotientGroup.mk' _ (KPGlobalTorusFunctionData.p F ζ hζ _) = _
    rw [rationalLift_projection]
    exact hy
  refine ⟨⟨fun a => rationalLift F ζ hζ (Classical.choose (hs a)),
    fun a => Classical.choose_spec (hs a)⟩, ?_⟩
  intro a
  exact ⟨Classical.choose (hs a), rfl⟩

 theorem rational_representative_norm (y : Fˣ) :
      KPGlobalCenterRationalCharacter.nu F ζ hζ (rationalLift F ζ hζ y).val = 1 := by
  have hc := KPGlobalCenterRationalCharacter.lambdaR_rational F ζ hζ y
    (rationalLift F ζ hζ y) rfl
  have hn := KPGlobalCenterRationalCharacter.lambdaR_norm F ζ hζ (rationalLift F ζ hζ y)
  rw [hc, Units.val_one, norm_one] at hn
  exact Units.val_injective (NNReal.coe_injective (by simpa using hn.symm))

 theorem rational_representative_character (y : Fˣ) :
    KPGlobalCenterRationalCharacter.lambdaR F ζ hζ (rationalLift F ζ hζ y) = 1 ∧
      KPGlobalTorusFiniteStages.rationalUnitCharacter F ζ hζ (rationalLift F ζ hζ y) = 1 := by
  have hc := KPGlobalCenterRationalCharacter.lambdaR_rational F ζ hζ y
    (rationalLift F ζ hζ y) rfl
  refine ⟨hc, ?_⟩
  change KPGlobalTorusFiniteStages.rationalUnitValue F ζ hζ (rationalLift F ζ hζ y) = 1
  simp [KPGlobalTorusFiniteStages.rationalUnitValue, hc, rational_representative_norm]

def periodizationTerm (C : ModelData F ζ hζ)
    (s : PeriodizationRepresentatives F ζ hζ C) (f : ProductSmooth F ζ hζ C)
    (g : E F ζ hζ) (a : PeriodizationIndex F ζ hζ C) : ℂ :=
  ((KPGlobalCenterRationalCharacter.lambdaR F ζ hζ (s.lift a))⁻¹ : ℂˣ) *
    f.val.val ((s.lift a).val * g)

 theorem periodizationTerm_independent (C : ModelData F ζ hζ)
    (s t : PeriodizationRepresentatives F ζ hζ C) (f : ProductSmooth F ζ hζ C)
    (g : E F ζ hζ) (a : PeriodizationIndex F ζ hζ C) :
    periodizationTerm F ζ hζ C s f g a = periodizationTerm F ζ hζ C t f g a := by
  let u := s.lift a
  let v := t.lift a
  have he : periodizationClass F ζ hζ C u = periodizationClass F ζ hζ C v :=
    (s.projects a).trans (t.projects a).symm
  have hdj : pD F ζ hζ (u / v).val ∈ J F ζ hζ C := by
    have hx := QuotientGroup.eq_iff_div_mem.mp he
    change pD F ζ hζ u.val / pD F ζ hζ v.val ∈ J F ζ hζ C at hx
    simpa only [Subgroup.coe_div, map_div] using hx
  let b : B F ζ hζ C := ⟨(u / v).val, hdj.2⟩
  have hu : u = (u / v) * v := by simp
  have hchar := C.agrees b (u / v) rfl
  have hcov := f.val.property b (v.val * g)
  change f.val.val (b.val * (v.val * g)) =
    (KPGlobalProductPolarizationCharacter.lambdaB F ζ hζ C C.adjustment b : ℂ) * f.val.val (v.val * g) at hcov
  change (((KPGlobalCenterRationalCharacter.lambdaR F ζ hζ u)⁻¹ : ℂˣ) : ℂ) * f.val.val (u.val * g) =
    (((KPGlobalCenterRationalCharacter.lambdaR F ζ hζ v)⁻¹ : ℂˣ) : ℂ) * f.val.val (v.val * g)
  rw [hu, map_mul]
  simp only [Subgroup.coe_mul, mul_assoc]
  rw [hcov, hchar]
  simp only [mul_inv_rev, Units.val_mul, Units.val_inv_eq_inv_val]
  have hn : (KPGlobalCenterRationalCharacter.lambdaR F ζ hζ (u / v) : ℂ) ≠ 0 := Units.ne_zero _
  field_simp

 theorem finitePart_normal : (KPGlobalTorusFunctionData.finitePart F ζ hζ).Normal := by
  unfold KPGlobalTorusFunctionData.finitePart
  apply Subgroup.Normal.map (Subgroup.normal_iInf_normal fun w => inferInstance)
  change Function.Surjective (fun x => KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
    (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ x))
  exact (QuotientGroup.mk'_surjective _).comp (QuotientGroup.mk'_surjective _)

 noncomputable def finiteConj (a : E F ζ hζ) :
    KPGlobalTorusFunctionData.finitePart F ζ hζ ≃ₜ KPGlobalTorusFunctionData.finitePart F ζ hζ := by
  letI := finitePart_normal F ζ hζ
  letI := (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
  refine ⟨(MulAut.conjNormal a.val).toEquiv, ?_, ?_⟩
  · apply Continuous.subtype_mk
    change Continuous (fun x : KPGlobalTorusFunctionData.finitePart F ζ hζ => a.val * x.val * a.val⁻¹)
    exact (continuous_const.mul continuous_subtype_val).mul continuous_const
  · apply Continuous.subtype_mk
    have he : (MulAut.conjNormal (H := KPGlobalTorusFunctionData.finitePart F ζ hζ) a.val).symm = MulAut.conjNormal a.val⁻¹ := by
      change (MulAut.conjNormal (H := KPGlobalTorusFunctionData.finitePart F ζ hζ) a.val)⁻¹ = _
      rw [map_inv]
    change Continuous (fun x : KPGlobalTorusFunctionData.finitePart F ζ hζ => ((MulAut.conjNormal a.val).symm x).val)
    rw [he]
    simp only [MulAut.conjNormal_apply, inv_inv]
    exact (continuous_const.mul continuous_subtype_val).mul continuous_const

 noncomputable def conjLevel (a : E F ζ hζ) (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) :
    KPGlobalTorusFunctionData.FiniteLevel F ζ hζ := by
  letI := finitePart_normal F ζ hζ
  exact ⟨J.toOpenSubgroup.comap (MulAut.conjNormal a.val⁻¹).toMonoidHom (by
      change Continuous (finiteConj F ζ hζ a⁻¹)
      exact (finiteConj F ζ hζ a⁻¹).continuous),
    (finiteConj F ζ hζ a⁻¹).isCompact_preimage.mpr J.isCompact⟩

private theorem translate_level (P : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (a : E F ζ hζ) (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
    (f : KPGlobalTorusFunctionData.TorusFunctions F ζ hζ P)
    (hf : f ∈ KPGlobalTorusFunctionData.TorusSmoothLevel F ζ hζ P J) :
    KPGlobalTorusFunctionData.rightTranslation P.H P.character.toMonoidHom a f ∈
      KPGlobalTorusFunctionData.TorusSmoothLevel F ζ hζ P (conjLevel F ζ hζ a J) := by
  constructor
  · intro g
    change ContDiffOn ℝ (⊤ : ℕ∞) (fun z => f.val ((KPGlobalTorusFunctionData.torusArchChart F ζ hζ z * g) * a)) _
    simpa only [mul_assoc] using hf.1 (g * a)
  · intro j
    apply Subtype.ext
    funext g
    have hj : a.val⁻¹ * j.val.val * a.val ∈ KPGlobalTorusFunctionData.globalLevel F ζ hζ J := by
      obtain ⟨k, hk, he⟩ := j.property
      have hk' : a.val⁻¹ * k.val * a.val ∈ KPGlobalTorusFunctionData.globalLevel F ζ hζ J := by
        letI := finitePart_normal F ζ hζ
        apply Subgroup.mem_map.mpr
        exact ⟨MulAut.conjNormal a.val⁻¹ k, hk, by simp only [Subgroup.subtype_apply, MulAut.conjNormal_apply, inv_inv]⟩
      change k.val = j.val.val at he
      rw [← he]
      exact hk'
    let t : E F ζ hζ := a⁻¹ * j.val * a
    have ht : t ∈ (KPGlobalTorusFunctionData.globalLevel F ζ hζ J).comap
        (KPGlobalTorusFunctionData.torus F ζ hζ).subtype := hj
    have hh := congrArg (fun z : KPGlobalTorusFunctionData.TorusFunctions F ζ hζ P => z.val (g * a))
      (hf.2 ⟨t, ht⟩)
    change f.val ((g * j.val) * a) = f.val (g * a)
    change f.val ((g * a) * t) = f.val (g * a) at hh
    have he : (g * a) * t = (g * j.val) * a := by dsimp [t]; group
    rwa [he] at hh

 theorem translate_union (P : KPGlobalTorusFunctionData.Polarization F ζ hζ) (a : E F ζ hζ)
    (f : KPGlobalTorusFunctionData.TorusFunctions F ζ hζ P)
    (hf : f ∈ KPGlobalTorusFunctionData.TorusSmoothUnion F ζ hζ P) :
    KPGlobalTorusFunctionData.rightTranslation P.H P.character.toMonoidHom a f ∈
      KPGlobalTorusFunctionData.TorusSmoothUnion F ζ hζ P := by
  have hle : KPGlobalTorusFunctionData.TorusSmoothUnion F ζ hζ P ≤
      (KPGlobalTorusFunctionData.TorusSmoothUnion F ζ hζ P).comap
        (KPGlobalTorusFunctionData.rightTranslation P.H P.character.toMonoidHom a) := by
    apply iSup_le
    intro J x hx
    exact Submodule.mem_iSup_of_mem (conjLevel F ζ hζ a J) (translate_level F ζ hζ P a J x hx)
  exact hle hf

def rightAction (P : KPGlobalTorusFunctionData.Polarization F ζ hζ) :
    Representation ℂ (E F ζ hζ) (KPGlobalTorusFunctionData.TorusSmoothUnion F ζ hζ P) where
  toFun a := (KPGlobalTorusFunctionData.rightTranslation P.H P.character.toMonoidHom a).restrict
    (translate_union F ζ hζ P a)
  map_one' := by
    ext f g
    change f.val.val (g * 1) = f.val.val g
    rw [mul_one]
  map_mul' a b := by
    ext f g
    change f.val.val (g * (a * b)) = f.val.val ((g * a) * b)
    rw [mul_assoc]

 theorem rightAction_formula (P : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (a g : E F ζ hζ) (f : KPGlobalTorusFunctionData.TorusSmoothUnion F ζ hζ P) :
    (rightAction F ζ hζ P a f).val.val g = f.val.val (g * a) := by rfl

namespace ScalarUntwistHelpers
variable {T : Type*} [Group T] (H : Subgroup T) (χ ψ : H →* ℂˣ) (η : T →* ℂˣ)
variable (hψ : ∀ h : H, ψ h = χ h * η h.val)
 def scalarMap : KPGlobalTorusFunctionData.ScalarFunctions H χ →ₗ[ℂ] KPGlobalTorusFunctionData.ScalarFunctions H ψ where
  toFun f := ⟨fun g => (η g : ℂ) * f.val g, by
    intro h g
    dsimp only
    rw [map_mul, Units.val_mul, f.property h g, hψ, Units.val_mul]
    ring⟩
  map_add' f g := by ext t; simp only [Submodule.coe_add, Pi.add_apply]; ring
  map_smul' c f := by ext t; simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

 def scalarEquiv : KPGlobalTorusFunctionData.ScalarFunctions H χ ≃ₗ[ℂ] KPGlobalTorusFunctionData.ScalarFunctions H ψ := by
  let ηi : T →* ℂˣ := (invMonoidHom : ℂˣ →* ℂˣ).comp η
  have hi : ∀ h : H, χ h = ψ h * ηi h.val := by
    intro h; rw [hψ]; dsimp [ηi]; simp [mul_assoc]
  refine LinearEquiv.ofLinear (scalarMap H χ ψ η hψ) (scalarMap H ψ χ ηi hi) ?_ ?_
  · ext f t
    change (η t : ℂ) * ((ηi t : ℂ) * f.val t) = f.val t
    simp [ηi, Units.val_inv_eq_inv_val, Units.ne_zero]
  · ext f t
    change (ηi t : ℂ) * ((η t : ℂ) * f.val t) = f.val t
    simp [ηi, Units.val_inv_eq_inv_val, Units.ne_zero]
end ScalarUntwistHelpers

 def normInverse : E F ζ hζ →* ℂˣ :=
  (invMonoidHom : ℂˣ →* ℂˣ).comp
    ((KPGlobalCenterRationalCharacter.positiveComplex).comp
      (KPGlobalCenterRationalCharacter.nu F ζ hζ))

def scalarUntwistRational :
    KPGlobalTorusFunctionData.TorusFunctions F ζ hζ (rationalModel F ζ hζ) ≃ₗ[ℂ]
      KPGlobalTorusFunctionData.TorusFunctions F ζ hζ (KPGlobalTorusFiniteStages.rationalModel F ζ hζ) :=
  ScalarUntwistHelpers.scalarEquiv (R F ζ hζ) (rationalModel F ζ hζ).character.toMonoidHom
    (KPGlobalTorusFiniteStages.rationalModel F ζ hζ).character.toMonoidHom
    (normInverse F ζ hζ) (by intro h; rfl)

def scalarUntwistProduct (C : ModelData F ζ hζ) :
    KPGlobalTorusFunctionData.TorusFunctions F ζ hζ (productModel F ζ hζ C) ≃ₗ[ℂ]
      KPGlobalTorusFunctionData.TorusFunctions F ζ hζ (KPGlobalTorusFiniteStages.productModel F ζ hζ C) :=
  ScalarUntwistHelpers.scalarEquiv (B F ζ hζ C) (productModel F ζ hζ C).character.toMonoidHom
    (KPGlobalTorusFiniteStages.productModel F ζ hζ C).character.toMonoidHom
    (normInverse F ζ hζ) (by intro h; rfl)
 theorem scalarUntwistRational_formula
    (f : KPGlobalTorusFunctionData.TorusFunctions F ζ hζ (rationalModel F ζ hζ)) (g : E F ζ hζ) :
    (scalarUntwistRational F ζ hζ f).val g =
      ((KPGlobalCenterRationalCharacter.nu F ζ hζ g : ℝ≥0) : ℂ)⁻¹ * f.val g := by
  change ((normInverse F ζ hζ g : ℂˣ) : ℂ) * f.val g = _
  simp [normInverse, KPGlobalCenterRationalCharacter.positiveComplex]
 theorem scalarUntwistProduct_formula (C : ModelData F ζ hζ)
    (f : KPGlobalTorusFunctionData.TorusFunctions F ζ hζ (productModel F ζ hζ C)) (g : E F ζ hζ) :
    (scalarUntwistProduct F ζ hζ C f).val g =
      ((KPGlobalCenterRationalCharacter.nu F ζ hζ g : ℝ≥0) : ℂ)⁻¹ * f.val g := by
  change ((normInverse F ζ hζ g : ℂˣ) : ℂ) * f.val g = _
  simp [normInverse, KPGlobalCenterRationalCharacter.positiveComplex]
private theorem nu_compact_subgroup (H : Subgroup (E F ζ hζ))
    (hc : IsCompact (H : Set (E F ζ hζ))) (t : H) :
    KPGlobalCenterRationalCharacter.nu F ζ hζ t.val = 1 := by
  let f (a : E F ζ hζ) : ℝ :=
    (((KPGlobalCenterRationalCharacter.nu F ζ hζ a : ℝ≥0) : ℝ))
  have hp (a : E F ζ hζ) : 0 < f a := KPGlobalCenterRationalCharacter.nu_positive F ζ hζ a
  have hf : Continuous f := NNReal.continuous_coe.comp
    (Units.continuous_val.comp (KPGlobalCenterRationalCharacter.nu_continuous F ζ hζ))
  obtain ⟨k, hk, hmax⟩ := hc.exists_isMaxOn ⟨1, H.one_mem⟩ hf.continuousOn
  have hmul (a b : E F ζ hζ) : f (a * b) = f a * f b := by
    simp [f, map_mul, Units.val_mul, NNReal.coe_mul]
  have ht : f t.val ≤ 1 := by
    have h : f (k * t.val) ≤ f k := hmax (H.mul_mem hk t.property)
    rw [hmul] at h
    nlinarith [hp k]
  have hi : 1 ≤ f t.val := by
    have h : f (k * t.val⁻¹) ≤ f k := hmax (H.mul_mem hk (H.inv_mem t.property))
    rw [hmul] at h
    have hprod : f t.val * f t.val⁻¹ = 1 := by rw [← hmul]; simp [f]
    nlinarith [hp k, hp t.val, hp t.val⁻¹]
  apply Units.ext
  apply NNReal.coe_injective
  exact le_antisymm ht hi

theorem torus_closed : IsClosed ((KPGlobalTorusFunctionData.torus F ζ hζ) :
    Set (KPGlobalTorusFunctionData.G F ζ hζ)) := by
  have ho : IsClosed ((KPGlobalTorusFunctionData.ordinaryTorus F) :
      Set (KPAdelicCoverRestrictedProduct.AdelicPGL2 F)) := by
    let q := QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F)
    have hq : IsOpenQuotientMap q := QuotientGroup.isOpenQuotientMap_mk
    apply hq.isQuotientMap.isClosed_preimage.mp
    have he : q ⁻¹' (KPGlobalTorusFunctionData.ordinaryTorus F : Set _) =
        {A : KPGlobalTorusFunctionData.AdelicMatrixGroup F | A 1 0 = 0 ∧ A 0 1 = 0} := by
      ext A
      constructor
      · intro hA
        obtain ⟨B, hB, h10, h01⟩ := hA
        rw [QuotientGroup.mk'_eq_mk'] at hB
        obtain ⟨z, hz, he⟩ := hB
        obtain ⟨u, rfl⟩ := hz
        rw [← he]
        simp [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_scalar,
          Matrix.mul_apply, Matrix.scalar, Fin.sum_univ_two, h01, h10]
      · intro hA; exact ⟨A, rfl, hA⟩
    rw [he]
    have hc (i j : Fin 2) : Continuous (fun A : KPGlobalTorusFunctionData.AdelicMatrixGroup F => A i j) :=
      (continuous_apply j).comp ((continuous_apply i).comp
        (Units.continuous_val : Continuous (fun A : KPGlobalTorusFunctionData.AdelicMatrixGroup F => A.val)))
    exact (isClosed_eq (hc 1 0) continuous_const).inter (isClosed_eq (hc 0 1) continuous_const)
  exact ho.preimage (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.2.continuous

theorem nu_level_trivial (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
    (j : E F ζ hζ) (hj : j ∈ ((KPGlobalTorusFunctionData.globalLevel F ζ hζ J).comap
      (KPGlobalTorusFunctionData.torus F ζ hζ).subtype)) :
    KPGlobalCenterRationalCharacter.nu F ζ hζ j = 1 := by
  let H := (KPGlobalTorusFunctionData.globalLevel F ζ hζ J).comap
    (KPGlobalTorusFunctionData.torus F ζ hζ).subtype
  have hc : IsCompact (H : Set (E F ζ hζ)) :=
    (torus_closed F ζ hζ).isClosedEmbedding_subtypeVal.isCompact_preimage
      (J.isCompact.image continuous_subtype_val)
  exact nu_compact_subgroup F ζ hζ H hc ⟨j, hj⟩

namespace UntwistSmoothHelpers
noncomputable section
open KPGlobalTorusFunctionData
variable {T V ι : Type*} [Group T] [NormedAddCommGroup V] [NormedSpace ℝ V]
variable (H : Subgroup T) (χ ψ : H →* ℂˣ) (chart : V → T) (U : Set V)
  (hU : IsOpen U) (levels : ι → Subgroup T)
variable (e : ScalarFunctions H χ ≃ₗ[ℂ] ScalarFunctions H ψ)
  (a : T → ℂ) (ha : ∀ g, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => a (chart z * g)) U)
  (he : ∀ f t, (e f).val t = a t * f.val t)
  (hl : ∀ i, ∀ j : levels i, a j.val = 1)
  (hm : ∀ t u, a (t * u) = a t * a u)

include e a ha he hl hm
 theorem mem_level (i : ι) (f : ScalarFunctions H χ)
    (hf : f ∈ SmoothLevel H χ chart U (levels i)) :
    e f ∈ SmoothLevel H ψ chart U (levels i) := by
  constructor
  · intro g
    simpa only [he] using (ha g).mul (hf.1 g)
  · intro j
    apply Subtype.ext
    funext t
    change (e f).val (t * j.val) = (e f).val t
    rw [he, he, hm, hl i j, mul_one,
      rightLevel_covariance _ _ _ ⟨f, hf.2⟩ t j.val j.property]

 theorem mem_union (f : ScalarFunctions H χ)
    (hf : f ∈ SmoothUnion H χ chart U levels) :
    e f ∈ SmoothUnion H ψ chart U levels := by
  refine Submodule.iSup_induction
    (p := fun i => SmoothLevel H χ chart U (levels i))
    (motive := fun f => e f ∈ SmoothUnion H ψ chart U levels) hf ?_ ?_ ?_
  · intro i f hf
    exact (le_iSup (fun i => SmoothLevel H ψ chart U (levels i)) i)
      (mem_level H χ ψ chart U levels e a ha he hl hm i f hf)
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro f g hf hg
    rw [map_add]; exact Submodule.add_mem _ hf hg

 def unionMap : SmoothUnion H χ chart U levels →ₗ[ℂ]
    SmoothUnion H ψ chart U levels where
  toFun f := ⟨e f.val, mem_union H χ ψ chart U levels e a ha he hl hm f.val f.property⟩
  map_add' f g := by apply Subtype.ext; exact e.map_add f.val g.val
  map_smul' c f := by apply Subtype.ext; exact e.map_smul c f.val

 def stageMap (i : ι) : SmoothLevel H χ chart U (levels i) →ₗ[ℂ]
    SmoothLevel H ψ chart U (levels i) where
  toFun f := ⟨e f.val, mem_level H χ ψ chart U levels e a ha he hl hm i f.val f.property⟩
  map_add' f g := by apply Subtype.ext; exact e.map_add f.val g.val
  map_smul' c f := by apply Subtype.ext; exact e.map_smul c f.val

 theorem unionMap_continuous :
    @Continuous _ _ (finalLocallyConvexTopology H χ chart U hU levels)
      (finalLocallyConvexTopology H ψ chart U hU levels)
      (unionMap H χ ψ chart U levels e a ha he hl hm) := by
  letI := finalLocallyConvexTopology H χ chart U hU levels
  letI := finalLocallyConvexTopology H ψ chart U hU levels
  let p := fun q : finalSeminorms H χ chart U hU levels => q.val
  let q := fun q : finalSeminorms H ψ chart U hU levels => q.val
  have hp : WithSeminorms p := ⟨rfl⟩
  have hq : WithSeminorms q := ⟨rfl⟩
  letI := hp.isTopologicalAddGroup
  let A := unionMap H χ ψ chart U levels e a ha he hl hm
  apply WithSeminorms.continuous_of_continuous_comp
    (E := SmoothUnion H χ chart U levels) (F := SmoothUnion H ψ chart U levels)
    (𝕝 := ℂ) (𝕝₂ := ℂ)
    (τ₁₂ := RingHom.id ℂ) hq A
  intro r
  let u : finalSeminorms H χ chart U hU levels := ⟨r.val.comp A, fun i => by
    letI := smoothLevelTopology H χ chart U hU (levels i)
    letI := smoothLevelTopology H ψ chart U hU (levels i)
    have hs := KPGlobalTorusBorelNormTwistTransport.JetMultiplierRaw.linearMap_continuous
      H χ chart U hU (levels i) ψ
      (stageMap H χ ψ chart U levels e a ha he hl hm i) a ha (fun f t => he f.val t)
    exact (r.property i).comp hs⟩
  exact hp.continuous_seminorm u

omit e a ha he hl hm
 def smoothEquiv
    (e : ScalarFunctions H χ ≃ₗ[ℂ] ScalarFunctions H ψ)
    (a b : T → ℂ)
    (ha : ∀ g, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => a (chart z * g)) U)
    (hb : ∀ g, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => b (chart z * g)) U)
    (he : ∀ f t, (e f).val t = a t * f.val t)
    (hei : ∀ f t, (e.symm f).val t = b t * f.val t)
    (hl : ∀ i, ∀ j : levels i, a j.val = 1)
    (hli : ∀ i, ∀ j : levels i, b j.val = 1)
    (hm : ∀ t u, a (t * u) = a t * a u)
    (hmi : ∀ t u, b (t * u) = b t * b u) :
    letI := finalLocallyConvexTopology H χ chart U hU levels
    letI := finalLocallyConvexTopology H ψ chart U hU levels
    SmoothUnion H χ chart U levels ≃L[ℂ] SmoothUnion H ψ chart U levels := by
  letI := finalLocallyConvexTopology H χ chart U hU levels
  letI := finalLocallyConvexTopology H ψ chart U hU levels
  let L : SmoothUnion H χ chart U levels ≃ₗ[ℂ] SmoothUnion H ψ chart U levels :=
    LinearEquiv.ofLinear (unionMap H χ ψ chart U levels e a ha he hl hm)
      (unionMap H ψ χ chart U levels e.symm b hb hei hli hmi)
      (by ext f t; exact congrArg (fun f : ScalarFunctions H ψ => f.val t) (e.apply_symm_apply f.val))
      (by ext f t; exact congrArg (fun f : ScalarFunctions H χ => f.val t) (e.symm_apply_apply f.val))
  exact { L with
    continuous_toFun := unionMap_continuous H χ ψ chart U hU levels e a ha he hl hm
    continuous_invFun := unionMap_continuous H ψ χ chart U hU levels e.symm b hb hei hli hmi }

end
end UntwistSmoothHelpers

open KPGlobalTorusFunctionData
 theorem norm_smooth (g : E F ζ hζ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z =>
      ((KPGlobalCenterRationalCharacter.nu F ζ hζ (torusArchChart F ζ hζ z * g) : ℝ≥0) : ℂ))
      (torusArchDomain F) := by
  have hd : ContDiffOn ℝ (⊤ : ℕ∞) (fun z =>
      ((delta F ζ hζ (torusArchChart F ζ hζ z) : ℝ≥0) : ℝ)) (torusArchDomain F) := by
    have hp : ContDiff ℝ (⊤ : ℕ∞)
        (fun z : TorusArch F => ∏ w : NumberField.InfinitePlace F, ‖z w‖ ^ 2) :=
      contDiff_prod (fun w _ => (contDiff_apply ℝ (fun _ => ℂ) w).norm_sq ℝ)
    exact hp.contDiffOn.congr (fun z hz =>
      KPGlobalTorusBorelNormTwistTransport.AnalyticInputs.delta_chart_formula F ζ hζ z hz)
  have ht : ContDiffOn ℝ (⊤ : ℕ∞) (fun z =>
      ((delta F ζ hζ (torusArchChart F ζ hζ z * g) : ℝ≥0) : ℝ)) (torusArchDomain F) := by
    simpa only [map_mul, Units.val_mul, NNReal.coe_mul] using hd.mul contDiffOn_const
  have hn := ht.rpow_const_of_ne (p := (1 / 6 : ℝ)) (fun z _ => by
    exact_mod_cast Units.ne_zero (delta F ζ hζ (torusArchChart F ζ hζ z * g)))
  have hcn := Complex.ofRealCLM.contDiff.comp_contDiffOn hn
  change ContDiffOn ℝ (⊤ : ℕ∞) (fun z =>
    (↑(((delta F ζ hζ (torusArchChart F ζ hζ z * g) : ℝ≥0) : ℝ) ^ (1 / 6 : ℝ)) : ℂ))
    (torusArchDomain F) at hcn
  convert hcn using 1
  funext z
  congr 1

 def normEquiv (H : Subgroup (E F ζ hζ)) (χ ψ : H →* ℂˣ)
    (e : ScalarFunctions H χ ≃ₗ[ℂ] ScalarFunctions H ψ)
    (he : ∀ f t, (e f).val t =
      ((KPGlobalCenterRationalCharacter.nu F ζ hζ t : ℝ≥0) : ℂ)⁻¹ * f.val t) :
    let levels := fun J : FiniteLevel F ζ hζ =>
      (globalLevel F ζ hζ J).comap (torus F ζ hζ).subtype
    letI := finalLocallyConvexTopology H χ (torusArchChart F ζ hζ)
      (torusArchDomain F) (torusArchDomain_open F) levels
    letI := finalLocallyConvexTopology H ψ (torusArchChart F ζ hζ)
      (torusArchDomain F) (torusArchDomain_open F) levels
    SmoothUnion H χ (torusArchChart F ζ hζ) (torusArchDomain F) levels ≃L[ℂ]
      SmoothUnion H ψ (torusArchChart F ζ hζ) (torusArchDomain F) levels := by
  let b (t : E F ζ hζ) := ((KPGlobalCenterRationalCharacter.nu F ζ hζ t : ℝ≥0) : ℂ)
  have hn (t : E F ζ hζ) : b t ≠ 0 := by
    dsimp [b]
    exact_mod_cast Units.ne_zero (KPGlobalCenterRationalCharacter.nu F ζ hζ t)
  have hm (t u : E F ζ hζ) : b (t * u) = b t * b u := by
    simp only [b, map_mul, Units.val_mul, NNReal.coe_mul, Complex.ofReal_mul]
  apply UntwistSmoothHelpers.smoothEquiv H χ ψ
    (torusArchChart F ζ hζ) (torusArchDomain F) (torusArchDomain_open F)
    (fun J : FiniteLevel F ζ hζ => (globalLevel F ζ hζ J).comap (torus F ζ hζ).subtype)
    e (fun t => (b t)⁻¹) b
  · intro g
    exact (norm_smooth F ζ hζ g).inv (fun z _ => hn _)
  · exact norm_smooth F ζ hζ
  · exact he
  · intro f t
    have ht := he (e.symm f) t
    rw [e.apply_symm_apply] at ht
    change f.val t = (b t)⁻¹ * (e.symm f).val t at ht
    rw [ht]
    simp [hn t]
  · intro J j
    simp only [b, nu_level_trivial F ζ hζ J j.val j.property, Units.val_one,
      NNReal.coe_one, inv_one, Complex.ofReal_one]
  · intro J j
    simp only [b, nu_level_trivial F ζ hζ J j.val j.property, Units.val_one,
      NNReal.coe_one, Complex.ofReal_one]
  · intro t u
    rw [hm, mul_inv_rev, mul_comm]
  · exact hm

def untwistRational : RationalSmooth F ζ hζ ≃L[ℂ] RationalUnitary F ζ hζ :=
  normEquiv F ζ hζ (R F ζ hζ) (rationalModel F ζ hζ).character.toMonoidHom
    (KPGlobalTorusFiniteStages.rationalModel F ζ hζ).character.toMonoidHom
    (scalarUntwistRational F ζ hζ) (scalarUntwistRational_formula F ζ hζ)

def untwistProduct (C : ModelData F ζ hζ) :
    ProductSmooth F ζ hζ C ≃L[ℂ] ProductUnitary F ζ hζ C :=
  normEquiv F ζ hζ (B F ζ hζ C) (productModel F ζ hζ C).character.toMonoidHom
    (KPGlobalTorusFiniteStages.productModel F ζ hζ C).character.toMonoidHom
    (scalarUntwistProduct F ζ hζ C) (scalarUntwistProduct_formula F ζ hζ C)

 theorem untwistRational_formula (h : RationalSmooth F ζ hζ) (g : E F ζ hζ) :
    (untwistRational F ζ hζ h).val.val g =
      ((KPGlobalCenterRationalCharacter.nu F ζ hζ g : ℝ≥0) : ℂ)⁻¹ * h.val.val g := by
  exact scalarUntwistRational_formula F ζ hζ h.val g

 theorem untwistProduct_formula (C : ModelData F ζ hζ)
    (f : ProductSmooth F ζ hζ C) (g : E F ζ hζ) :
    (untwistProduct F ζ hζ C f).val.val g =
      ((KPGlobalCenterRationalCharacter.nu F ζ hζ g : ℝ≥0) : ℂ)⁻¹ * f.val.val g := by
  exact scalarUntwistProduct_formula F ζ hζ C f.val g

 theorem retwistRational_formula (h : RationalUnitary F ζ hζ) (g : E F ζ hζ) :
    ((untwistRational F ζ hζ).symm h).val.val g =
      ((KPGlobalCenterRationalCharacter.nu F ζ hζ g : ℝ≥0) : ℂ) * h.val.val g := by
  have ht := untwistRational_formula F ζ hζ ((untwistRational F ζ hζ).symm h) g
  rw [ContinuousLinearEquiv.apply_symm_apply] at ht
  have hn : ((KPGlobalCenterRationalCharacter.nu F ζ hζ g : ℝ≥0) : ℂ) ≠ 0 := by
    exact_mod_cast Units.ne_zero (KPGlobalCenterRationalCharacter.nu F ζ hζ g)
  rw [ht]
  field_simp

 theorem retwistProduct_formula (C : ModelData F ζ hζ)
    (f : ProductUnitary F ζ hζ C) (g : E F ζ hζ) :
    ((untwistProduct F ζ hζ C).symm f).val.val g =
      ((KPGlobalCenterRationalCharacter.nu F ζ hζ g : ℝ≥0) : ℂ) * f.val.val g := by
  have ht := untwistProduct_formula F ζ hζ C ((untwistProduct F ζ hζ C).symm f) g
  rw [ContinuousLinearEquiv.apply_symm_apply] at ht
  have hn : ((KPGlobalCenterRationalCharacter.nu F ζ hζ g : ℝ≥0) : ℂ) ≠ 0 := by
    exact_mod_cast Units.ne_zero (KPGlobalCenterRationalCharacter.nu F ζ hζ g)
  rw [ht]
  field_simp

theorem nu_complex_mul (a b : E F ζ hζ) :
    ((KPGlobalCenterRationalCharacter.nu F ζ hζ (a * b) : ℝ≥0) : ℂ) =
      ((KPGlobalCenterRationalCharacter.nu F ζ hζ a : ℝ≥0) : ℂ) *
        ((KPGlobalCenterRationalCharacter.nu F ζ hζ b : ℝ≥0) : ℂ) := by
  simp [map_mul, Units.val_mul, NNReal.coe_mul]

theorem rational_unit_inverse (r : R F ζ hζ) :
    (((KPGlobalTorusFiniteStages.rationalUnitCharacter F ζ hζ r)⁻¹ : ℂˣ) : ℂ) =
      (((KPGlobalCenterRationalCharacter.lambdaR F ζ hζ r)⁻¹ : ℂˣ) : ℂ) *
        ((KPGlobalCenterRationalCharacter.nu F ζ hζ r.val : ℝ≥0) : ℂ) := by
  change (((KPGlobalTorusFiniteStages.rationalUnitValue F ζ hζ r)⁻¹ : ℂˣ) : ℂ) = _
  simp [KPGlobalTorusFiniteStages.rationalUnitValue,
    KPGlobalCenterRationalCharacter.positiveComplex, div_eq_mul_inv]
  <;> ring

private theorem mul_div_div_cancel {G : Type*} [CommGroup G] (a b c : G) :
    a * b / (b / c) = a * c := by
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  calc
    a * b * (c * b⁻¹) = a * c * (b * b⁻¹) := by ac_rfl
    _ = a * c := by rw [mul_inv_cancel, mul_one]

set_option maxHeartbeats 800000 in

 theorem periodization_stage_locally_finite (C : ModelData F ζ hζ)
    (L : KPGlobalTorusFiniteStages.Level F ζ hζ C)
    (s : PeriodizationRepresentatives F ζ hζ C) (g : E F ζ hζ) :
    ∃ U : Set (E F ζ hζ), U ∈ nhds g ∧
      ∃ S : Finset (PeriodizationIndex F ζ hζ C),
        ∀ (f : ProductSmooth F ζ hζ C),
          (untwistProduct F ζ hζ C f).val ∈
            KPGlobalTorusFiniteStages.Stage F ζ hζ C L (KPGlobalTorusFiniteStages.productModel F ζ hζ C) →
          ∀ g' ∈ U, ∀ a ∉ S, periodizationTerm F ζ hζ C s f g' a = 0 := by
  letI := KPGlobalCubicIdelePairing.hausdorff F
  letI := KPGlobalPrincipalCubicLagrangian.principal_discrete F ζ hζ
  let H := KPGlobalTorusFiniteStages.annihilator F ζ hζ L.K
  have hH := KPGlobalTorusFiniteStages.annihilator_compact_open F ζ hζ C L
  let T : Set (A F) := {a | a.val * pD F ζ hζ g ∈ H}
  have ht : IsCompact T := by
    have hc : IsCompact {d : KPGlobalCubicIdelePairing.D F | d * pD F ζ hζ g ∈ H} := by
      have he : {d : KPGlobalCubicIdelePairing.D F | d * pD F ζ hζ g ∈ H} =
          (fun d => d * (pD F ζ hζ g)⁻¹) '' (H : Set (KPGlobalCubicIdelePairing.D F)) := by
        ext d
        constructor
        · intro hd; exact ⟨d * pD F ζ hζ g, hd, by simp⟩
        · rintro ⟨d', hd', rfl⟩; simpa using hd'
      rw [he]
      exact hH.1.image (continuous_id.mul continuous_const)
    exact (Subgroup.isClosed_of_discrete (U := A F)).isClosedEmbedding_subtypeVal.isCompact_preimage hc
  let S : Finset (PeriodizationIndex F ζ hζ C) :=
    ht.finite_of_discrete.toFinset.image QuotientGroup.mk
  let U : Set (E F ζ hζ) := {g' | pD F ζ hζ g' / pD F ζ hζ g ∈ H}
  have hU : U ∈ nhds g := by
    have ho : IsOpen U := by
      change IsOpen ((fun g' => pD F ζ hζ g' * (pD F ζ hζ g)⁻¹) ⁻¹' (H : Set _))
      exact hH.2.preimage ((pD_continuous F ζ hζ).mul continuous_const)
    apply ho.mem_nhds
    change pD F ζ hζ g / pD F ζ hζ g ∈ H
    simp
  refine ⟨U, hU, S, ?_⟩
  intro f hf g' hg' a ha
  have hn : (s.lift a).val * g' ∉
      KPGlobalTorusFiniteStages.saturatedDomain F ζ hζ C L
        (KPGlobalTorusFiniteStages.productModel F ζ hζ C) := by
    rintro ⟨b, x, hx⟩
    have hbg : pD F ζ hζ ((s.lift a).val * g') ∈ H := by
      rw [hx, map_mul]
      exact H.mul_mem (KPGlobalTorusFiniteStages.product_inside_annihilator F ζ hζ C L b.property) x.property
    have hproj : pD F ζ hζ (s.lift a).val * pD F ζ hζ g ∈ H := by
      have hh := H.div_mem hbg hg'
      have he : pD F ζ hζ ((s.lift a).val * g') / (pD F ζ hζ g' / pD F ζ hζ g) =
          pD F ζ hζ (s.lift a).val * pD F ζ hζ g := by
        rw [map_mul]
        exact mul_div_div_cancel _ _ _
      rwa [he] at hh
    have hmem : a ∈ S := by
      apply Finset.mem_image.mpr
      refine ⟨rationalClass F ζ hζ (s.lift a), ?_, s.projects a⟩
      exact ht.finite_of_discrete.mem_toFinset.mpr hproj
    exact ha hmem
  have hz := hf.1 ((s.lift a).val * g') hn
  have hr := retwistProduct_formula F ζ hζ C (untwistProduct F ζ hζ C f)
    ((s.lift a).val * g')
  rw [ContinuousLinearEquiv.symm_apply_apply, hz, mul_zero] at hr
  simp only [periodizationTerm, hr, mul_zero]

 theorem periodization_locally_finite (C : ModelData F ζ hζ)
    (s : PeriodizationRepresentatives F ζ hζ C) (f : ProductSmooth F ζ hζ C)
    (g : E F ζ hζ) :
    ∃ U : Set (E F ζ hζ), U ∈ nhds g ∧
      ∃ S : Finset (PeriodizationIndex F ζ hζ C),
        ∀ g' ∈ U, ∀ a ∉ S, periodizationTerm F ζ hζ C s f g' a = 0 := by
  obtain ⟨L, hL⟩ := KPGlobalTorusFiniteStages.smooth_vector_in_stage F ζ hζ C
    (KPGlobalTorusFiniteStages.productModel F ζ hζ C) (Or.inr rfl)
    (untwistProduct F ζ hζ C f)
  obtain ⟨U, hU, S, hS⟩ := periodization_stage_locally_finite F ζ hζ C L s g
  exact ⟨U, hU, S, hS f hL⟩

 theorem rawPeriodization_summable (C : ModelData F ζ hζ)
    (s : PeriodizationRepresentatives F ζ hζ C) (f : ProductSmooth F ζ hζ C)
    (g : E F ζ hζ) : Summable (periodizationTerm F ζ hζ C s f g) := by
  obtain ⟨U, hU, S, hS⟩ := periodization_locally_finite F ζ hζ C s f g
  apply summable_of_hasFiniteSupport
  apply S.finite_toSet.subset
  intro a ha
  by_contra hn
  exact ha (hS g (mem_of_mem_nhds hU) a hn)

private theorem rawPeriodization_class_mul (C : ModelData F ζ hζ)
    (r r' : R F ζ hζ) :
    periodizationClass F ζ hζ C (r * r') =
      periodizationClass F ζ hζ C r * periodizationClass F ζ hζ C r' := by
  simp only [periodizationClass, rationalClass, Subgroup.coe_mul, map_mul]
  rfl

private theorem rawPeriodization_weight_descends (C : ModelData F ζ hζ)
    (f : ProductSmooth F ζ hζ C) (g : E F ζ hζ) (u v : R F ζ hζ)
    (he : periodizationClass F ζ hζ C u = periodizationClass F ζ hζ C v) :
    (((KPGlobalCenterRationalCharacter.lambdaR F ζ hζ u)⁻¹ : ℂˣ) : ℂ) * f.val.val (u.val * g) =
      (((KPGlobalCenterRationalCharacter.lambdaR F ζ hζ v)⁻¹ : ℂˣ) : ℂ) * f.val.val (v.val * g) := by
  have hdj : pD F ζ hζ (u / v).val ∈ J F ζ hζ C := by
    have hx := QuotientGroup.eq_iff_div_mem.mp he
    change pD F ζ hζ u.val / pD F ζ hζ v.val ∈ J F ζ hζ C at hx
    simpa only [Subgroup.coe_div, map_div] using hx
  let b : B F ζ hζ C := ⟨(u / v).val, hdj.2⟩
  have hu : u = (u / v) * v := by simp
  have hchar := C.agrees b (u / v) rfl
  have hcov := f.val.property b (v.val * g)
  change f.val.val (b.val * (v.val * g)) =
    (KPGlobalProductPolarizationCharacter.lambdaB F ζ hζ C C.adjustment b : ℂ) * f.val.val (v.val * g) at hcov
  rw [hu, map_mul]
  simp only [Subgroup.coe_mul, mul_assoc]
  rw [hcov, hchar]
  simp only [mul_inv_rev, Units.val_mul, Units.val_inv_eq_inv_val]
  have hn : (KPGlobalCenterRationalCharacter.lambdaR F ζ hζ (u / v) : ℂ) ≠ 0 := Units.ne_zero _
  field_simp

private theorem rawPeriodization_translate_term (C : ModelData F ζ hζ)
    (s : PeriodizationRepresentatives F ζ hζ C) (f : ProductSmooth F ζ hζ C)
    (r : R F ζ hζ) (g : E F ζ hζ) (x : PeriodizationIndex F ζ hζ C) :
    periodizationTerm F ζ hζ C s f (r.val * g) x =
      (KPGlobalCenterRationalCharacter.lambdaR F ζ hζ r : ℂ) *
        periodizationTerm F ζ hζ C s f g (periodizationClass F ζ hζ C r * x) := by
  have he : periodizationClass F ζ hζ C (r * s.lift x) =
      periodizationClass F ζ hζ C (s.lift (periodizationClass F ζ hζ C r * x)) := by
    rw [rawPeriodization_class_mul, s.projects, s.projects]
  have hd := rawPeriodization_weight_descends F ζ hζ C f g
    (r * s.lift x) (s.lift (periodizationClass F ζ hζ C r * x)) he
  unfold periodizationTerm
  rw [← hd]
  have hc : (s.lift x).val * r.val = r.val * (s.lift x).val :=
    ((KPGlobalCenterRationalCharacter.R_maximal_abelian F ζ hζ).1
      (s.lift x).val (s.lift x).property r.val r.property).eq
  simp only [map_mul, Subgroup.coe_mul, mul_inv_rev, Units.val_mul, Units.val_inv_eq_inv_val]
  rw [← mul_assoc, hc, mul_assoc]
  have hn : (KPGlobalCenterRationalCharacter.lambdaR F ζ hζ r : ℂ) ≠ 0 := Units.ne_zero _
  field_simp

 theorem rawPeriodization_left_covariant (C : ModelData F ζ hζ)
    (s : PeriodizationRepresentatives F ζ hζ C) (f : ProductSmooth F ζ hζ C)
    (r : R F ζ hζ) (g : E F ζ hζ) :
    (∑' x, periodizationTerm F ζ hζ C s f (r.val * g) x) =
      (KPGlobalCenterRationalCharacter.lambdaR F ζ hζ r : ℂ) *
        ∑' x, periodizationTerm F ζ hζ C s f g x := by
  simp_rw [rawPeriodization_translate_term F ζ hζ C s f r g]
  rw [tsum_mul_left]
  exact congrArg (fun z : ℂ => (KPGlobalCenterRationalCharacter.lambdaR F ζ hζ r : ℂ) * z)
    ((Equiv.mulLeft (periodizationClass F ζ hζ C r)).tsum_eq
      (periodizationTerm F ζ hζ C s f g))

 def rawPeriodization (C : ModelData F ζ hζ)
    (s : PeriodizationRepresentatives F ζ hζ C) :
    ProductSmooth F ζ hζ C →ₗ[ℂ]
      KPGlobalTorusFunctionData.TorusFunctions F ζ hζ (rationalModel F ζ hζ) where
  toFun f := ⟨fun g => ∑' x, periodizationTerm F ζ hζ C s f g x,
    rawPeriodization_left_covariant F ζ hζ C s f⟩
  map_add' f k := by
    apply Subtype.ext
    funext g
    change (∑' x, periodizationTerm F ζ hζ C s (f + k) g x) = _
    have he : periodizationTerm F ζ hζ C s (f + k) g =
        fun x => periodizationTerm F ζ hζ C s f g x + periodizationTerm F ζ hζ C s k g x := by
      funext x
      simp only [periodizationTerm, Submodule.coe_add, Pi.add_apply, mul_add]
    rw [he, (rawPeriodization_summable F ζ hζ C s f g).tsum_add
      (rawPeriodization_summable F ζ hζ C s k g)]
    rfl
  map_smul' c f := by
    apply Subtype.ext
    funext g
    change (∑' x, periodizationTerm F ζ hζ C s (c • f) g x) = _
    have he : periodizationTerm F ζ hζ C s (c • f) g =
        fun x => c * periodizationTerm F ζ hζ C s f g x := by
      funext x
      simp only [periodizationTerm, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
      ring
    rw [he, tsum_mul_left]
    rfl

 def rawUnitaryPeriodization (C : ModelData F ζ hζ)
    (s : PeriodizationRepresentatives F ζ hζ C) :
    ProductUnitary F ζ hζ C →ₗ[ℂ]
      KPGlobalTorusFunctionData.TorusFunctions F ζ hζ (KPGlobalTorusFiniteStages.rationalModel F ζ hζ) :=
  (scalarUntwistRational F ζ hζ).toLinearMap.comp
    ((rawPeriodization F ζ hζ C s).comp (untwistProduct F ζ hζ C).symm.toLinearMap)

private theorem rawUnitaryPeriodization_formula (C : ModelData F ζ hζ)
    (s : PeriodizationRepresentatives F ζ hζ C)
    (f : ProductUnitary F ζ hζ C) (g : E F ζ hζ) :
    (rawUnitaryPeriodization F ζ hζ C s f).val g =
      ∑' a, (((KPGlobalTorusFiniteStages.rationalUnitCharacter F ζ hζ (s.lift a))⁻¹ : ℂˣ) : ℂ) *
        f.val.val ((s.lift a).val * g) := by
  change (scalarUntwistRational F ζ hζ
    (rawPeriodization F ζ hζ C s ((untwistProduct F ζ hζ C).symm f))).val g = _
  rw [scalarUntwistRational_formula]
  change _ * (∑' a, periodizationTerm F ζ hζ C s ((untwistProduct F ζ hζ C).symm f) g a) = _
  rw [← tsum_mul_left]
  apply tsum_congr
  intro a
  rw [periodizationTerm, retwistProduct_formula, rational_unit_inverse, nu_complex_mul]
  have hn : ((KPGlobalCenterRationalCharacter.nu F ζ hζ g : ℝ≥0) : ℂ) ≠ 0 := by
    exact_mod_cast Units.ne_zero (KPGlobalCenterRationalCharacter.nu F ζ hζ g)
  field_simp
  <;> ring

private theorem rawUnitaryPeriodization_stage (C : ModelData F ζ hζ)
    (L : KPGlobalTorusFiniteStages.Level F ζ hζ C)
    (s : PeriodizationRepresentatives F ζ hζ C) (f : ProductUnitary F ζ hζ C)
    (hf : f.val ∈ KPGlobalTorusFiniteStages.Stage F ζ hζ C L
      (KPGlobalTorusFiniteStages.productModel F ζ hζ C)) :
    rawUnitaryPeriodization F ζ hζ C s f ∈ KPGlobalTorusFiniteStages.Stage F ζ hζ C L
      (KPGlobalTorusFiniteStages.rationalModel F ζ hζ) := by
  constructor
  · intro g hg
    rw [rawUnitaryPeriodization_formula]
    suffices hh : ∀ a, (((KPGlobalTorusFiniteStages.rationalUnitCharacter F ζ hζ (s.lift a))⁻¹ : ℂˣ) : ℂ) *
        f.val.val ((s.lift a).val * g) = 0 by simp only [hh, tsum_zero]
    intro a
    have hn : (s.lift a).val * g ∉ KPGlobalTorusFiniteStages.saturatedDomain F ζ hζ C L
        (KPGlobalTorusFiniteStages.productModel F ζ hζ C) := by
      rintro ⟨b, x, he⟩
      have hb : b.val ∈ KPGlobalTorusFiniteStages.stageDomain F ζ hζ C L :=
        KPGlobalTorusFiniteStages.product_inside_annihilator F ζ hζ C L b.property
      apply hg
      refine ⟨(s.lift a)⁻¹, ⟨b.val * x.val,
        (KPGlobalTorusFiniteStages.stageDomain F ζ hζ C L).mul_mem hb x.property⟩, ?_⟩
      have hh := congrArg (fun t : E F ζ hζ => (s.lift a).val⁻¹ * t) he
      change g = (s.lift a).val⁻¹ * (b.val * x.val)
      simpa only [inv_mul_cancel_left] using hh
    rw [hf.1 _ hn, mul_zero]
  · intro k x
    rw [rawUnitaryPeriodization_formula, rawUnitaryPeriodization_formula, ← tsum_mul_left]
    apply tsum_congr
    intro a
    have hall := KPGlobalTorusTensorFibers.scalar_phase_global_covariance
      (KPGlobalTorusFiniteStages.productModel F ζ hζ C).H
      (KPGlobalTorusFiniteStages.stageDomain F ζ hζ C L)
      (KPGlobalTorusFiniteStages.productModel F ζ hζ C).character.toMonoidHom
      f.val hf.1 k.val (KPGlobalTorusFiniteStages.phase_inside_domain F ζ hζ C L k.property)
      (KPGlobalTorusFiniteStages.phaseCharacter F ζ hζ C L k : ℂ)
      (fun y => hf.2 k y) ((s.lift a).val * x.val)
    rw [← mul_assoc, hall]
    ring

 theorem rawUnitaryPeriodization_smooth (C : ModelData F ζ hζ)
    (s : PeriodizationRepresentatives F ζ hζ C) (f : ProductUnitary F ζ hζ C) :
    rawUnitaryPeriodization F ζ hζ C s f ∈ RationalUnitary F ζ hζ := by
  obtain ⟨L, hL⟩ := KPGlobalTorusFiniteStages.smooth_vector_in_stage F ζ hζ C
    (KPGlobalTorusFiniteStages.productModel F ζ hζ C) (Or.inr rfl) f
  obtain ⟨U, hU⟩ := KPGlobalTorusFiniteStages.stage_in_smooth_level F ζ hζ C L
    (KPGlobalTorusFiniteStages.rationalModel F ζ hζ) (Or.inl rfl)
  exact Submodule.mem_iSup_of_mem U (hU (rawUnitaryPeriodization_stage F ζ hζ C L s f hL))

 def smoothUnitaryPeriodization (C : ModelData F ζ hζ)
    (s : PeriodizationRepresentatives F ζ hζ C) :
    ProductUnitary F ζ hζ C →ₗ[ℂ] RationalUnitary F ζ hζ :=
  (rawUnitaryPeriodization F ζ hζ C s).codRestrict _ (rawUnitaryPeriodization_smooth F ζ hζ C s)

def smoothPeriodization (C : ModelData F ζ hζ)
    (s : PeriodizationRepresentatives F ζ hζ C) :
    ProductSmooth F ζ hζ C →ₗ[ℂ] RationalSmooth F ζ hζ :=
  (untwistRational F ζ hζ).symm.toLinearMap.comp
    ((smoothUnitaryPeriodization F ζ hζ C s).comp (untwistProduct F ζ hζ C).toLinearMap)

theorem smoothPeriodization_formula (C : ModelData F ζ hζ)
    (s : PeriodizationRepresentatives F ζ hζ C) (f : ProductSmooth F ζ hζ C) (g : E F ζ hζ) :
    (smoothPeriodization F ζ hζ C s f).val.val g = ∑' a, periodizationTerm F ζ hζ C s f g a := by
  change ((untwistRational F ζ hζ).symm
    (smoothUnitaryPeriodization F ζ hζ C s (untwistProduct F ζ hζ C f))).val.val g = _
  rw [retwistRational_formula]
  change _ * (rawUnitaryPeriodization F ζ hζ C s (untwistProduct F ζ hζ C f)).val g = _
  change _ * (scalarUntwistRational F ζ hζ
    (rawPeriodization F ζ hζ C s ((untwistProduct F ζ hζ C).symm (untwistProduct F ζ hζ C f)))).val g = _
  rw [ContinuousLinearEquiv.symm_apply_apply, scalarUntwistRational_formula]
  change _ * (_ * (∑' a, periodizationTerm F ζ hζ C s f g a)) = _
  have hn : ((KPGlobalCenterRationalCharacter.nu F ζ hζ g : ℝ≥0) : ℂ) ≠ 0 := by
    exact_mod_cast Units.ne_zero (KPGlobalCenterRationalCharacter.nu F ζ hζ g)
  rw [← mul_assoc, mul_inv_cancel₀ hn, one_mul]

 abbrev periodizationLevelJets (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (U : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) :=
  fun i : E F ζ hζ × ℕ × KPGlobalTorusFunctionData.JetCompact (KPGlobalTorusFunctionData.torusArchDomain F) =>
    KPGlobalTorusFunctionData.jetSeminorm Q.H Q.character.toMonoidHom
      (KPGlobalTorusFunctionData.torusArchChart F ζ hζ)
      (KPGlobalTorusFunctionData.torusArchDomain F)
      (KPGlobalTorusFunctionData.torusArchDomain_open F)
      ((KPGlobalTorusFunctionData.globalLevel F ζ hζ U).comap
        (KPGlobalTorusFunctionData.torus F ζ hζ).subtype) i.1 i.2.1 i.2.2

private theorem periodization_level_separating (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (U : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
    (f : KPGlobalTorusFunctionData.TorusSmoothLevel F ζ hζ Q U) (hf : f ≠ 0) :
    ∃ i, periodizationLevelJets F ζ hζ Q U i f ≠ 0 := by
  have hn : ∃ g : E F ζ hζ, f.val.val g ≠ 0 := by
    by_contra hh
    push Not at hh
    apply hf
    apply Subtype.ext
    apply Subtype.ext
    funext g
    exact hh g
  obtain ⟨g, hg⟩ := hn
  let z : KPGlobalTorusFunctionData.TorusArch F := fun _ => 1
  have hz : z ∈ KPGlobalTorusFunctionData.torusArchDomain F := by
    intro w
    exact one_ne_zero
  let K : KPGlobalTorusFunctionData.JetCompact (KPGlobalTorusFunctionData.torusArchDomain F) :=
    ⟨{z}, isCompact_singleton, Set.singleton_subset_iff.mpr hz⟩
  refine ⟨((KPGlobalTorusFunctionData.torusArchChart F ζ hζ z)⁻¹ * g, 0, K), ?_⟩
  change KPGlobalTorusFunctionData.jetBound Q.H Q.character.toMonoidHom
    (KPGlobalTorusFunctionData.torusArchChart F ζ hζ)
    (KPGlobalTorusFunctionData.torusArchDomain F)
    ((KPGlobalTorusFunctionData.globalLevel F ζ hζ U).comap
      (KPGlobalTorusFunctionData.torus F ζ hζ).subtype)
    ((KPGlobalTorusFunctionData.torusArchChart F ζ hζ z)⁻¹ * g) 0 K f ≠ 0
  simpa only [KPGlobalTorusFunctionData.jetBound, K, Set.image_singleton, csSup_singleton,
    norm_iteratedFDerivWithin_zero, mul_inv_cancel_left, norm_ne_zero_iff] using hg

set_option maxHeartbeats 1000000 in
private theorem periodization_stage_t2 (C : ModelData F ζ hζ)
    (L : KPGlobalTorusFiniteStages.Level F ζ hζ C)
    (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (U : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
    (hU : KPGlobalTorusFiniteStages.Stage F ζ hζ C L Q ≤
      KPGlobalTorusFunctionData.TorusSmoothLevel F ζ hζ Q U) :
    @T2Space (KPGlobalTorusFiniteStages.Stage F ζ hζ C L Q)
      (KPGlobalTorusFiniteStages.stageTopology F ζ hζ C L Q U hU) := by
  letI := KPGlobalTorusFiniteStages.stageTopology F ζ hζ C L Q U hU
  letI := KPGlobalTorusFunctionData.smoothLevelTopology Q.H Q.character.toMonoidHom
    (KPGlobalTorusFunctionData.torusArchChart F ζ hζ)
    (KPGlobalTorusFunctionData.torusArchDomain F)
    (KPGlobalTorusFunctionData.torusArchDomain_open F)
    ((KPGlobalTorusFunctionData.globalLevel F ζ hζ U).comap (KPGlobalTorusFunctionData.torus F ζ hζ).subtype)
  have hp : WithSeminorms (periodizationLevelJets F ζ hζ Q U) := ⟨rfl⟩
  letI : IsTopologicalAddGroup (KPGlobalTorusFunctionData.TorusSmoothLevel F ζ hζ Q U) := hp.isTopologicalAddGroup
  letI : T1Space (KPGlobalTorusFunctionData.TorusSmoothLevel F ζ hζ Q U) :=
    hp.T1_of_separating (periodization_level_separating F ζ hζ Q U)
  letI : T2Space (KPGlobalTorusFunctionData.TorusSmoothLevel F ζ hζ Q U) :=
    IsTopologicalAddGroup.t2Space_iff_zero_closed.mpr (isClosed_singleton)
  exact T2Space.of_injective_continuous (Submodule.inclusion_injective hU) continuous_induced_dom

set_option maxHeartbeats 1000000 in
private theorem periodization_stage_polynorms (C : ModelData F ζ hζ)
    (L : KPGlobalTorusFiniteStages.Level F ζ hζ C)
    (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (U : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
    (hU : KPGlobalTorusFiniteStages.Stage F ζ hζ C L Q ≤
      KPGlobalTorusFunctionData.TorusSmoothLevel F ζ hζ Q U) :
    @WithSeminorms ℂ (KPGlobalTorusFiniteStages.Stage F ζ hζ C L Q) _ _ _ _
      (fun i => (periodizationLevelJets F ζ hζ Q U i).comp (σ₁₂ := RingHom.id ℂ) (Submodule.inclusion hU))
      (KPGlobalTorusFiniteStages.stageTopology F ζ hζ C L Q U hU) := by
  letI := KPGlobalTorusFunctionData.smoothLevelTopology Q.H Q.character.toMonoidHom
    (KPGlobalTorusFunctionData.torusArchChart F ζ hζ)
    (KPGlobalTorusFunctionData.torusArchDomain F)
    (KPGlobalTorusFunctionData.torusArchDomain_open F)
    ((KPGlobalTorusFunctionData.globalLevel F ζ hζ U).comap (KPGlobalTorusFunctionData.torus F ζ hζ).subtype)
  have hp : WithSeminorms (periodizationLevelJets F ζ hζ Q U) := ⟨rfl⟩
  have hh := LinearMap.withSeminorms_induced (E := KPGlobalTorusFiniteStages.Stage F ζ hζ C L Q)
    (σ₁₂ := RingHom.id ℂ) hp (Submodule.inclusion hU)
  exact hh

 abbrev periodizationUnionJets (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ) :=
  KPGlobalTorusFunctionData.finalSeminorms Q.H Q.character.toMonoidHom
    (KPGlobalTorusFunctionData.torusArchChart F ζ hζ)
    (KPGlobalTorusFunctionData.torusArchDomain F)
    (KPGlobalTorusFunctionData.torusArchDomain_open F)
    (fun U : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ =>
      (KPGlobalTorusFunctionData.globalLevel F ζ hζ U).comap (KPGlobalTorusFunctionData.torus F ζ hζ).subtype)

set_option maxHeartbeats 1000000 in
private theorem smoothUnitaryPeriodization_continuous (C : ModelData F ζ hζ)
    (s : PeriodizationRepresentatives F ζ hζ C) :
    Continuous (smoothUnitaryPeriodization F ζ hζ C s) := by
  let Q := KPGlobalTorusFiniteStages.rationalModel F ζ hζ
  have hq : WithSeminorms (fun q : periodizationUnionJets F ζ hζ Q => q.val) := ⟨rfl⟩
  letI : IsTopologicalAddGroup (RationalUnitary F ζ hζ) := hq.isTopologicalAddGroup
  letI : ContinuousSMul ℂ (RationalUnitary F ζ hζ) := hq.continuousSMul
  letI : ContinuousSMul ℝ (RationalUnitary F ζ hζ) := ⟨by
    have hh := ((Complex.continuous_ofReal.comp continuous_fst).smul continuous_snd :
      Continuous (fun x : ℝ × RationalUnitary F ζ hζ => (x.1 : ℂ) • x.2))
    convert hh using 1
    funext x
    exact (IsScalarTower.algebraMap_smul ℂ x.1 x.2).symm⟩
  letI : LocallyConvexSpace ℝ (RationalUnitary F ζ hζ) :=
    KPGlobalTorusFunctionData.finalLocallyConvexTopology_locallyConvex Q.H Q.character.toMonoidHom
      (KPGlobalTorusFunctionData.torusArchChart F ζ hζ)
      (KPGlobalTorusFunctionData.torusArchDomain F)
      (KPGlobalTorusFunctionData.torusArchDomain_open F)
      (fun U : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ =>
        (KPGlobalTorusFunctionData.globalLevel F ζ hζ U).comap (KPGlobalTorusFunctionData.torus F ζ hζ).subtype)
  refine (KPGlobalTorusFiniteStages.levelwise_final_topology F ζ hζ C
    (KPGlobalTorusFiniteStages.productModel F ζ hζ C) (Or.inr rfl)
    (V := RationalUnitary F ζ hζ) (T := smoothUnitaryPeriodization F ζ hζ C s)).mpr ?_
  intro L U hU
  letI := KPGlobalTorusFiniteStages.stageTopology F ζ hζ C L
    (KPGlobalTorusFiniteStages.productModel F ζ hζ C) U hU
  have hp := periodization_stage_polynorms F ζ hζ C L
    (KPGlobalTorusFiniteStages.productModel F ζ hζ C) U hU
  letI : IsTopologicalAddGroup (KPGlobalTorusFiniteStages.Stage F ζ hζ C L
    (KPGlobalTorusFiniteStages.productModel F ζ hζ C)) := hp.isTopologicalAddGroup
  letI : ContinuousSMul ℂ (KPGlobalTorusFiniteStages.Stage F ζ hζ C L
    (KPGlobalTorusFiniteStages.productModel F ζ hζ C)) := hp.continuousSMul
  letI := periodization_stage_t2 F ζ hζ C L (KPGlobalTorusFiniteStages.productModel F ζ hζ C) U hU
  letI := KPGlobalTorusFiniteStages.stage_module_finite F ζ hζ C L
    (KPGlobalTorusFiniteStages.productModel F ζ hζ C) (Or.inr rfl)
  exact LinearMap.continuous_of_finiteDimensional (𝕜 := ℂ)
    (E := KPGlobalTorusFiniteStages.Stage F ζ hζ C L (KPGlobalTorusFiniteStages.productModel F ζ hζ C))
    (F' := RationalUnitary F ζ hζ)
    ((smoothUnitaryPeriodization F ζ hζ C s).comp (Submodule.inclusion
      (hU.trans (le_iSup (fun W : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ =>
        KPGlobalTorusFunctionData.TorusSmoothLevel F ζ hζ
          (KPGlobalTorusFiniteStages.productModel F ζ hζ C) W) U))))

theorem smoothPeriodization_continuous (C : ModelData F ζ hζ)
    (s : PeriodizationRepresentatives F ζ hζ C) : Continuous (smoothPeriodization F ζ hζ C s) :=
  (untwistRational F ζ hζ).symm.continuous.comp
    ((smoothUnitaryPeriodization_continuous F ζ hζ C s).comp (untwistProduct F ζ hζ C).continuous)

end
end DedekindZetaZeroFree.KPGlobalTorusPeriodizationInverse

section

open scoped NumberField Classical NNReal
open NumberField IsDedekindDomain MeasureTheory

namespace DedekindZetaZeroFree.KPGlobalTorusPeriodizationInverse
noncomputable section
set_option autoImplicit false
attribute [local instance] modelTopology

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

abbrev AveragingQuotient (C : ModelData F ζ hζ) :=
  B F ζ hζ C ⧸ intersectionInB F ζ hζ C

 theorem averagingClass_same_coset (C : ModelData F ζ hζ)
    (b b' : B F ζ hζ C)
    (h : (QuotientGroup.mk b : AveragingQuotient F ζ hζ C) = QuotientGroup.mk b') :
    averagingClass F ζ hζ C b = averagingClass F ζ hζ C b' := by
  apply QuotientGroup.eq.mpr
  have hr := QuotientGroup.eq.mp h
  have hi : (b⁻¹ * b').val ∈ R F ζ hζ ⊓ B F ζ hζ C := ⟨hr, (b⁻¹ * b').property⟩
  rw [KPGlobalProductPolarizationCharacter.rational_intersection_preimage F ζ hζ C] at hi
  change (pD F ζ hζ b.val)⁻¹ * pD F ζ hζ b'.val ∈ J F ζ hζ C
  simpa only [Subgroup.mem_comap, Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv] using hi

 theorem compact_quotient_identification (C : ModelData F ζ hζ) :
    ∃ e : AveragingQuotient F ζ hζ C ≃ₜ CompactIndex F ζ hζ C,
      (∀ b, e (QuotientGroup.mk b) = averagingClass F ζ hζ C b) ∧
      (∀ x y, e (x * y) = e x * e y) := by
  let f : B F ζ hζ C →* CompactIndex F ζ hζ C :=
    (QuotientGroup.mk' _).comp
      ((pD F ζ hζ).restrict (fun _ hb => hb))
  have hk : intersectionInB F ζ hζ C = f.ker := by
    ext b
    change b.val ∈ R F ζ hζ ↔ f b = 1
    change b.val ∈ R F ζ hζ ↔
      (QuotientGroup.mk (⟨pD F ζ hζ b.val, b.property⟩ : M F ζ hζ C) : CompactIndex F ζ hζ C) = 1
    rw [QuotientGroup.eq_one_iff]
    change b.val ∈ R F ζ hζ ↔ pD F ζ hζ b.val ∈ J F ζ hζ C
    have hi := KPGlobalProductPolarizationCharacter.rational_intersection_preimage F ζ hζ C
    have he : b.val ∈ R F ζ hζ ⊓ B F ζ hζ C ↔ b.val ∈ R F ζ hζ := by
      simp only [Subgroup.mem_inf, b.property, and_true]
    rw [← he, hi]
    rfl
  let π := KPGlobalTorusFiniteStagesCofinality.finiteTorusClassProjection F ζ hζ
  obtain ⟨hπc, hπo, hπs, _⟩ :=
    KPGlobalTorusFiniteStagesCofinality.finite_torus_projection_and_phase_trivial_class_lifts
      F ζ hζ C C.adjustment
  let X := π ⁻¹' (M F ζ hζ C : Set (KPGlobalCubicIdelePairing.D F))
  let r : X → M F ζ hζ C := (M F ζ hζ C : Set (KPGlobalCubicIdelePairing.D F)).restrictPreimage π
  have hr : IsOpenQuotientMap r :=
    (show IsOpenQuotientMap π from ⟨hπs, hπc, hπo⟩).restrictPreimage _
  let b : X → B F ζ hζ C := fun x => ⟨x.val.val, x.property⟩
  have hbc : Continuous b := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  let q : X → CompactIndex F ζ hζ C := fun x => QuotientGroup.mk (r x)
  have hq : IsOpenQuotientMap q := QuotientGroup.isOpenQuotientMap_mk.comp hr
  have hfb (x : X) : f (b x) = q x := rfl
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨x, hx⟩ := hq.surjective y
    exact ⟨b x, (hfb x).trans hx⟩
  let e := (QuotientGroup.quotientMulEquivOfEq hk).trans
    (QuotientGroup.quotientKerEquivOfSurjective f hf)
  have he (b : B F ζ hζ C) : e (QuotientGroup.mk b) = f b := rfl
  have hfc : Continuous f := QuotientGroup.continuous_mk.comp
    (((pD_continuous F ζ hζ).comp continuous_subtype_val).subtype_mk _)
  have hc : Continuous e := (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr hfc
  have hi : Continuous e.symm := hq.isQuotientMap.continuous_iff.mpr (by
    have hh : e.symm ∘ q = fun x => QuotientGroup.mk (b x) := by
      funext x
      rw [Function.comp_apply, ← hfb, ← he, e.symm_apply_apply]
    rw [hh]
    exact QuotientGroup.continuous_mk.comp hbc)
  exact ⟨⟨e.toEquiv, hc, hi⟩, he, e.map_mul⟩

structure AveragingRepresentatives (C : ModelData F ζ hζ) where
  lift : CompactIndex F ζ hζ C → B F ζ hζ C
  projects : ∀ x, averagingClass F ζ hζ C (lift x) = x

private theorem torusProjection_surjective : Function.Surjective (KPGlobalTorusFunctionData.p F ζ hζ) := by
  intro y
  let a : KPAdelicCoverRestrictedProduct.AdelicGL2 F :=
    ⟨Matrix.diagonal (fun i : Fin 2 => if i = 0 then (y : KPGlobalTorusFunctionData.Adeles F) else 1),
     Matrix.diagonal (fun i : Fin 2 => if i = 0 then (↑(y⁻¹) : KPGlobalTorusFunctionData.Adeles F) else 1),
     by simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_eq_one]; funext i; split_ifs <;> simp,
     by simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_eq_one]; funext i; split_ifs <;> simp⟩
  obtain ⟨b, hb⟩ := KPAdelicCoverRestrictedProduct.projection_surjective F ζ hζ a
  let g := KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ b
  have hg : g ∈ E F ζ hζ := by
    refine ⟨a, ?_, ?_, ?_⟩
    · change QuotientGroup.mk' _ a = QuotientGroup.lift _ _ _ (QuotientGroup.mk b)
      simp only [QuotientGroup.lift_mk, MonoidHom.comp_apply, hb]
    · simp [a, Matrix.diagonal_apply]
    · simp [a, Matrix.diagonal_apply]
  refine ⟨⟨g, hg⟩, ?_⟩
  apply Units.val_injective
  let t : KPGlobalTorusFunctionData.ordinaryTorus F :=
    ⟨KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ g, hg⟩
  have ha : QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F) a = t.val := by
    change QuotientGroup.mk' _ a = QuotientGroup.lift _ _ _ (QuotientGroup.mk b)
    simp only [QuotientGroup.lift_mk, MonoidHom.comp_apply, hb]
  have h10 : a 1 0 = 0 := by simp [a, Matrix.diagonal_apply]
  have h01 : a 0 1 = 0 := by simp [a, Matrix.diagonal_apply]
  have h11 : (KPGlobalTorusFunctionData.diagonal_entries_units F a h10 h01).2.unit = 1 := by
    apply Units.val_injective
    rw [IsUnit.unit_spec]
    simp [a, Matrix.diagonal_apply]
  change (KPGlobalTorusFunctionData.torusRatio F t : KPGlobalTorusFunctionData.Adeles F) = _
  rw [KPGlobalTorusFunctionData.ratio_formula F t a ha h10 h01, h11, inv_one, Units.val_one, mul_one, IsUnit.unit_spec]
  simp [a, Matrix.diagonal_apply]

 theorem averaging_representatives_exist (C : ModelData F ζ hζ) :
    Nonempty (AveragingRepresentatives F ζ hζ C) := by
  have hp : Function.Surjective (pD F ζ hζ) :=
    (QuotientGroup.mk'_surjective _).comp (torusProjection_surjective F ζ hζ)
  have hs : Function.Surjective (averagingClass F ζ hζ C) := by
    intro x
    obtain ⟨m, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨b, hb⟩ := hp m.val
    refine ⟨⟨b, ?_⟩, ?_⟩
    · change pD F ζ hζ b ∈ M F ζ hζ C
      rw [hb]
      exact m.property
    · unfold averagingClass
      apply congrArg QuotientGroup.mk
      exact Subtype.ext hb
  exact ⟨⟨fun x => Classical.choose (hs x), fun x => Classical.choose_spec (hs x)⟩⟩

def averagingIntegrand (C : ModelData F ζ hζ)
    (s : AveragingRepresentatives F ζ hζ C) (h : RationalSmooth F ζ hζ)
    (g : E F ζ hζ) (x : CompactIndex F ζ hζ C) : ℂ :=
  ((KPGlobalProductPolarizationCharacter.lambdaB F ζ hζ C C.adjustment (s.lift x))⁻¹ : ℂˣ) *
    h.val.val ((s.lift x).val * g)

 theorem weighted_integrand_descends (C : ModelData F ζ hζ)
    (h : RationalSmooth F ζ hζ) (g : E F ζ hζ) (b b' : B F ζ hζ C)
    (heq : averagingClass F ζ hζ C b = averagingClass F ζ hζ C b') :
    (((KPGlobalProductPolarizationCharacter.lambdaB F ζ hζ C C.adjustment b)⁻¹ : ℂˣ) : ℂ) *
        h.val.val (b.val * g) =
      (((KPGlobalProductPolarizationCharacter.lambdaB F ζ hζ C C.adjustment b')⁻¹ : ℂˣ) : ℂ) *
        h.val.val (b'.val * g)  := by
  let d : B F ζ hζ C := b / b'
  have hdj : pD F ζ hζ d.val ∈ J F ζ hζ C := by
    have hx := QuotientGroup.eq_iff_div_mem.mp heq
    change pD F ζ hζ b.val / pD F ζ hζ b'.val ∈ J F ζ hζ C at hx
    simpa only [d, Subgroup.coe_div, map_div] using hx
  have hdi : d.val ∈ R F ζ hζ ⊓ B F ζ hζ C := by
    rw [KPGlobalProductPolarizationCharacter.rational_intersection_preimage F ζ hζ C]
    exact hdj
  let r : R F ζ hζ := ⟨d.val, hdi.1⟩
  have hb : b = d * b' := by dsimp [d]; simp
  have hchar := C.agrees d r rfl
  have hcov := h.val.property r (b'.val * g)
  change h.val.val (r.val * (b'.val * g)) =
    (KPGlobalCenterRationalCharacter.lambdaR F ζ hζ r : ℂ) * h.val.val (b'.val * g) at hcov
  rw [hb, map_mul]
  simp only [Subgroup.coe_mul, mul_assoc]
  rw [hcov, ← hchar]
  simp only [mul_inv_rev, Units.val_mul, Units.val_inv_eq_inv_val]
  have hn : (KPGlobalProductPolarizationCharacter.lambdaB F ζ hζ C C.adjustment d : ℂ) ≠ 0 :=
    Units.ne_zero _
  field_simp

 theorem averagingIntegrand_independent (C : ModelData F ζ hζ)
    (s t : AveragingRepresentatives F ζ hζ C) (h : RationalSmooth F ζ hζ)
    (g : E F ζ hζ) (x : CompactIndex F ζ hζ C) :
    averagingIntegrand F ζ hζ C s h g x = averagingIntegrand F ζ hζ C t h g x := by
  exact weighted_integrand_descends F ζ hζ C h g (s.lift x) (t.lift x)
    ((s.projects x).trans (t.projects x).symm)

namespace ScalarUntwistHelpers
variable {T : Type*} [Group T] (H : Subgroup T) (χ ψ : H →* ℂˣ) (η : T →* ℂˣ)
variable (hψ : ∀ h : H, ψ h = χ h * η h.val)

end ScalarUntwistHelpers

private theorem scalarUntwistRational_rightLevel
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
    (f : KPGlobalTorusFunctionData.TorusFunctions F ζ hζ (rationalModel F ζ hζ))
    (hf : f ∈ KPGlobalTorusFunctionData.RightLevel (rationalModel F ζ hζ).H
      (rationalModel F ζ hζ).character.toMonoidHom
        ((KPGlobalTorusFunctionData.globalLevel F ζ hζ J).comap
          (KPGlobalTorusFunctionData.torus F ζ hζ).subtype)) :
    scalarUntwistRational F ζ hζ f ∈ KPGlobalTorusFunctionData.RightLevel
      (KPGlobalTorusFiniteStages.rationalModel F ζ hζ).H
      (KPGlobalTorusFiniteStages.rationalModel F ζ hζ).character.toMonoidHom
        ((KPGlobalTorusFunctionData.globalLevel F ζ hζ J).comap
          (KPGlobalTorusFunctionData.torus F ζ hζ).subtype) := by
  intro j
  apply Subtype.ext
  funext t
  change (scalarUntwistRational F ζ hζ f).val (t * j.val) =
    (scalarUntwistRational F ζ hζ f).val t
  rw [scalarUntwistRational_formula, scalarUntwistRational_formula, map_mul,
    nu_level_trivial F ζ hζ J j.val j.property, mul_one,
    KPGlobalTorusFunctionData.rightLevel_covariance _ _ _ ⟨f, hf⟩ t j.val j.property]

private theorem scalarUntwistProduct_rightLevel (C : ModelData F ζ hζ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
    (f : KPGlobalTorusFunctionData.TorusFunctions F ζ hζ (productModel F ζ hζ C))
    (hf : f ∈ KPGlobalTorusFunctionData.RightLevel (productModel F ζ hζ C).H
      (productModel F ζ hζ C).character.toMonoidHom
        ((KPGlobalTorusFunctionData.globalLevel F ζ hζ J).comap
          (KPGlobalTorusFunctionData.torus F ζ hζ).subtype)) :
    scalarUntwistProduct F ζ hζ C f ∈ KPGlobalTorusFunctionData.RightLevel
      (KPGlobalTorusFiniteStages.productModel F ζ hζ C).H
      (KPGlobalTorusFiniteStages.productModel F ζ hζ C).character.toMonoidHom
        ((KPGlobalTorusFunctionData.globalLevel F ζ hζ J).comap
          (KPGlobalTorusFunctionData.torus F ζ hζ).subtype) := by
  intro j
  apply Subtype.ext
  funext t
  change (scalarUntwistProduct F ζ hζ C f).val (t * j.val) =
    (scalarUntwistProduct F ζ hζ C f).val t
  rw [scalarUntwistProduct_formula, scalarUntwistProduct_formula, map_mul,
    nu_level_trivial F ζ hζ J j.val j.property, mul_one,
    KPGlobalTorusFunctionData.rightLevel_covariance _ _ _ ⟨f, hf⟩ t j.val j.property]

namespace UntwistSmoothHelpers
noncomputable section
open KPGlobalTorusFunctionData
variable {T V ι : Type*} [Group T] [NormedAddCommGroup V] [NormedSpace ℝ V]
variable (H : Subgroup T) (χ ψ : H →* ℂˣ) (chart : V → T) (U : Set V)
  (hU : IsOpen U) (levels : ι → Subgroup T)
variable (e : ScalarFunctions H χ ≃ₗ[ℂ] ScalarFunctions H ψ)
  (a : T → ℂ) (ha : ∀ g, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => a (chart z * g)) U)
  (he : ∀ f t, (e f).val t = a t * f.val t)
  (hl : ∀ i, ∀ j : levels i, a j.val = 1)
  (hm : ∀ t u, a (t * u) = a t * a u)

include e a ha he hl hm

omit e a ha he hl hm

end
end UntwistSmoothHelpers

open KPGlobalTorusFunctionData

theorem product_unit_inverse (C : ModelData F ζ hζ) (b : B F ζ hζ C) :
    (((KPGlobalTorusFiniteStages.productUnitCharacter F ζ hζ C C.adjustment b)⁻¹ : ℂˣ) : ℂ) =
      (((KPGlobalProductPolarizationCharacter.lambdaB F ζ hζ C C.adjustment b)⁻¹ : ℂˣ) : ℂ) *
        ((KPGlobalCenterRationalCharacter.nu F ζ hζ b.val : ℝ≥0) : ℂ) := by
  change (((KPGlobalTorusFiniteStages.productUnitValue F ζ hζ C C.adjustment b)⁻¹ : ℂˣ) : ℂ) = _
  simp [KPGlobalTorusFiniteStages.productUnitValue,
    KPGlobalCenterRationalCharacter.positiveComplex, div_eq_mul_inv]
  <;> ring

private theorem stage_weight_locally_constant (C : ModelData F ζ hζ)
    (L : KPGlobalTorusFiniteStages.Level F ζ hζ C)
    (f : RationalUnitary F ζ hζ)
    (hf : f.val ∈ KPGlobalTorusFiniteStages.Stage F ζ hζ C L
      (KPGlobalTorusFiniteStages.rationalModel F ζ hζ)) :
    IsLocallyConstant (fun b : B F ζ hζ C =>
      (((KPGlobalTorusFiniteStages.productUnitCharacter F ζ hζ C C.adjustment b)⁻¹ : ℂˣ) : ℂ) * f.val.val b.val) := by
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro b
  let U : Set (B F ζ hζ C) := {b' | pD F ζ hζ (b⁻¹ * b').val ∈ L.K}
  have ho : IsOpen U := L.open'.preimage
    ((pD_continuous F ζ hζ).comp (continuous_const.mul continuous_subtype_val))
  refine ⟨U, ho, ?_, ?_⟩
  · change pD F ζ hζ (b⁻¹ * b).val ∈ L.K
    simp
  · intro b' hb'
    let k : KPGlobalTorusFiniteStages.phaseGroup F ζ hζ C L := ⟨(b⁻¹ * b').val, hb'⟩
    have hphase : ∀ x : KPGlobalTorusFiniteStages.stageDomain F ζ hζ C L,
        f.val.val (x.val * k.val) =
          (KPGlobalTorusFiniteStages.phaseCharacter F ζ hζ C L k : ℂ) * f.val.val x.val :=
      fun x => hf.2 k x
    have hall := KPGlobalTorusTensorFibers.scalar_phase_global_covariance
      (KPGlobalTorusFiniteStages.rationalModel F ζ hζ).H
      (KPGlobalTorusFiniteStages.stageDomain F ζ hζ C L)
      (KPGlobalTorusFiniteStages.rationalModel F ζ hζ).character.toMonoidHom
      f.val hf.1 k.val (KPGlobalTorusFiniteStages.phase_inside_domain F ζ hζ C L k.property)
      (KPGlobalTorusFiniteStages.phaseCharacter F ζ hζ C L k : ℂ) hphase b.val
    have hb : b'.val = b.val * k.val := by dsimp [k]; simp
    have hk : (KPGlobalTorusFiniteStages.phaseCharacter F ζ hζ C L k : ℂ) =
        (KPGlobalTorusFiniteStages.productUnitCharacter F ζ hζ C C.adjustment (b⁻¹ * b') : ℂ) := rfl
    have he : b' = b * (b⁻¹ * b') := by simp
    rw [hb, hall, hk, he, map_mul]
    simp only [mul_inv_rev, Units.val_mul, Units.val_inv_eq_inv_val]
    have hn : (KPGlobalTorusFiniteStages.productUnitCharacter F ζ hζ C C.adjustment (b⁻¹ * b') : ℂ) ≠ 0 := Units.ne_zero _
    field_simp
    simp only [inv_mul_cancel_left]

 theorem averagingIntegrand_continuous (C : ModelData F ζ hζ)
    (s : AveragingRepresentatives F ζ hζ C) (h : RationalSmooth F ζ hζ) (g : E F ζ hζ) :
    Continuous (averagingIntegrand F ζ hζ C s h g) := by
  let v := rightAction F ζ hζ (KPGlobalTorusFiniteStages.rationalModel F ζ hζ) g
    (untwistRational F ζ hζ h)
  obtain ⟨L, hL⟩ := KPGlobalTorusFiniteStages.smooth_vector_in_stage F ζ hζ C
    (KPGlobalTorusFiniteStages.rationalModel F ζ hζ) (Or.inl rfl) v
  obtain ⟨e, he, _⟩ := compact_quotient_identification F ζ hζ C
  have hq : Topology.IsQuotientMap (averagingClass F ζ hζ C) := by
    have hh : e ∘ QuotientGroup.mk = averagingClass F ζ hζ C := funext he
    rw [← hh]
    exact e.isQuotientMap.comp (QuotientGroup.isQuotientMap_mk _)
  apply hq.continuous_iff.mpr
  have hh : averagingIntegrand F ζ hζ C s h g ∘ averagingClass F ζ hζ C =
      fun b : B F ζ hζ C =>
        ((KPGlobalCenterRationalCharacter.nu F ζ hζ g : ℝ≥0) : ℂ) *
        ((((KPGlobalTorusFiniteStages.productUnitCharacter F ζ hζ C C.adjustment b)⁻¹ : ℂˣ) : ℂ) * v.val.val b.val) := by
    funext b
    change averagingIntegrand F ζ hζ C s h g (averagingClass F ζ hζ C b) = _
    have hd := weighted_integrand_descends F ζ hζ C h g
      (s.lift (averagingClass F ζ hζ C b)) b (s.projects _)
    change averagingIntegrand F ζ hζ C s h g (averagingClass F ζ hζ C b) =
      (((KPGlobalProductPolarizationCharacter.lambdaB F ζ hζ C C.adjustment b)⁻¹ : ℂˣ) : ℂ) * h.val.val (b.val * g) at hd
    rw [hd, product_unit_inverse]
    change _ = _ * (_ * (untwistRational F ζ hζ h).val.val (b.val * g))
    rw [untwistRational_formula, nu_complex_mul]
    have hnb : ((KPGlobalCenterRationalCharacter.nu F ζ hζ b.val : ℝ≥0) : ℂ) ≠ 0 := by
      exact_mod_cast Units.ne_zero (KPGlobalCenterRationalCharacter.nu F ζ hζ b.val)
    have hng : ((KPGlobalCenterRationalCharacter.nu F ζ hζ g : ℝ≥0) : ℂ) ≠ 0 := by
      exact_mod_cast Units.ne_zero (KPGlobalCenterRationalCharacter.nu F ζ hζ g)
    field_simp
  rw [hh]
  exact continuous_const.mul (stage_weight_locally_constant F ζ hζ C L v hL).continuous

 theorem averagingIntegrand_integrable (C : ModelData F ζ hζ)
    (s : AveragingRepresentatives F ζ hζ C) (h : RationalSmooth F ζ hζ)
    (g : E F ζ hζ) :
    Integrable (averagingIntegrand F ζ hζ C s h g) (probabilityHaar F ζ hζ C) := by
  simpa only [IntegrableOn, Measure.restrict_univ] using
    (averagingIntegrand_continuous F ζ hζ C s h g).continuousOn.integrableOn_compact
      (μ := probabilityHaar F ζ hζ C) isCompact_univ

private theorem rawAveraging_class_mul (C : ModelData F ζ hζ)
    (b b' : B F ζ hζ C) :
    averagingClass F ζ hζ C (b * b') =
      averagingClass F ζ hζ C b * averagingClass F ζ hζ C b' := by
  simp only [averagingClass, Subgroup.coe_mul, map_mul]
  rfl

private theorem rawAveraging_translate_integrand (C : ModelData F ζ hζ)
    (s : AveragingRepresentatives F ζ hζ C) (h : RationalSmooth F ζ hζ)
    (b : B F ζ hζ C) (g : E F ζ hζ) (x : CompactIndex F ζ hζ C) :
    averagingIntegrand F ζ hζ C s h (b.val * g) x =
      (KPGlobalProductPolarizationCharacter.lambdaB F ζ hζ C C.adjustment b : ℂ) *
        averagingIntegrand F ζ hζ C s h g (averagingClass F ζ hζ C b * x) := by
  have he : averagingClass F ζ hζ C (b * s.lift x) =
      averagingClass F ζ hζ C (s.lift (averagingClass F ζ hζ C b * x)) := by
    rw [rawAveraging_class_mul, s.projects, s.projects]
  have hd := weighted_integrand_descends F ζ hζ C h g
    (b * s.lift x) (s.lift (averagingClass F ζ hζ C b * x)) he
  change _ = (KPGlobalProductPolarizationCharacter.lambdaB F ζ hζ C C.adjustment b : ℂ) *
    (averagingIntegrand F ζ hζ C s h g (averagingClass F ζ hζ C b * x))
  unfold averagingIntegrand
  rw [← hd]
  have hc : (s.lift x).val * b.val = b.val * (s.lift x).val :=
    ((KPGlobalProductPolarizationCharacter.B_maximal_abelian F ζ hζ C).1
      (s.lift x).val (s.lift x).property b.val b.property).eq
  simp only [averagingIntegrand, map_mul, Subgroup.coe_mul, mul_inv_rev,
    Units.val_mul, Units.val_inv_eq_inv_val]
  rw [← mul_assoc, hc, mul_assoc]
  have hn : (KPGlobalProductPolarizationCharacter.lambdaB F ζ hζ C C.adjustment b : ℂ) ≠ 0 := Units.ne_zero _
  field_simp

theorem rawAveraging_left_covariant (C : ModelData F ζ hζ)
    (s : AveragingRepresentatives F ζ hζ C) (h : RationalSmooth F ζ hζ)
    (b : B F ζ hζ C) (g : E F ζ hζ) :
    (∫ x, averagingIntegrand F ζ hζ C s h (b.val * g) x ∂probabilityHaar F ζ hζ C) =
      (KPGlobalProductPolarizationCharacter.lambdaB F ζ hζ C C.adjustment b : ℂ) *
        ∫ x, averagingIntegrand F ζ hζ C s h g x ∂probabilityHaar F ζ hζ C := by
  simp_rw [rawAveraging_translate_integrand F ζ hζ C s h b g]
  rw [integral_const_mul, integral_mul_left_eq_self]

def rawAveraging (C : ModelData F ζ hζ)
    (s : AveragingRepresentatives F ζ hζ C) :
    RationalSmooth F ζ hζ →ₗ[ℂ]
      KPGlobalTorusFunctionData.TorusFunctions F ζ hζ (productModel F ζ hζ C) where
  toFun h := ⟨fun g => ∫ x, averagingIntegrand F ζ hζ C s h g x ∂probabilityHaar F ζ hζ C,
    rawAveraging_left_covariant F ζ hζ C s h⟩
  map_add' h k := by
    apply Subtype.ext
    funext g
    change (∫ x, averagingIntegrand F ζ hζ C s (h + k) g x ∂probabilityHaar F ζ hζ C) = _
    have he : averagingIntegrand F ζ hζ C s (h + k) g =
        fun x => averagingIntegrand F ζ hζ C s h g x + averagingIntegrand F ζ hζ C s k g x := by
      funext x
      simp only [averagingIntegrand, Submodule.coe_add, Pi.add_apply, mul_add]
    rw [he, integral_add (averagingIntegrand_integrable F ζ hζ C s h g)
      (averagingIntegrand_integrable F ζ hζ C s k g)]
    rfl
  map_smul' c h := by
    apply Subtype.ext
    funext g
    change (∫ x, averagingIntegrand F ζ hζ C s (c • h) g x ∂probabilityHaar F ζ hζ C) = _
    have he : averagingIntegrand F ζ hζ C s (c • h) g =
        fun x => c * averagingIntegrand F ζ hζ C s h g x := by
      funext x
      simp only [averagingIntegrand, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
      ring
    rw [he, integral_const_mul]
    rfl

private theorem rawAveraging_independent (C : ModelData F ζ hζ)
    (s t : AveragingRepresentatives F ζ hζ C) :
    rawAveraging F ζ hζ C s = rawAveraging F ζ hζ C t := by
  apply LinearMap.ext
  intro h
  apply Subtype.ext
  funext g
  apply integral_congr_ae
  filter_upwards [] with x
  exact averagingIntegrand_independent F ζ hζ C s t h g x

private theorem rawPeriodization_independent (C : ModelData F ζ hζ)
    (s t : PeriodizationRepresentatives F ζ hζ C) :
    rawPeriodization F ζ hζ C s = rawPeriodization F ζ hζ C t := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext g
  apply tsum_congr
  intro x
  exact periodizationTerm_independent F ζ hζ C s t f g x

private theorem smoothPeriodization_independent (C : ModelData F ζ hζ)
    (s t : PeriodizationRepresentatives F ζ hζ C) :
    smoothPeriodization F ζ hζ C s = smoothPeriodization F ζ hζ C t := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  apply Subtype.ext
  funext g
  rw [smoothPeriodization_formula, smoothPeriodization_formula]
  exact tsum_congr (periodizationTerm_independent F ζ hζ C s t f g)

private theorem smoothPeriodization_intertwines (C : ModelData F ζ hζ)
    (s : PeriodizationRepresentatives F ζ hζ C) (a : E F ζ hζ) (f : ProductSmooth F ζ hζ C) :
    smoothPeriodization F ζ hζ C s (rightAction F ζ hζ (productModel F ζ hζ C) a f) =
      rightAction F ζ hζ (rationalModel F ζ hζ) a (smoothPeriodization F ζ hζ C s f) := by
  apply Subtype.ext
  apply Subtype.ext
  funext g
  rw [smoothPeriodization_formula, rightAction_formula, smoothPeriodization_formula]
  apply tsum_congr
  intro x
  simp only [periodizationTerm, rightAction_formula, mul_assoc]

private theorem rawAveraging_right_level (C : ModelData F ζ hζ)
    (s : AveragingRepresentatives F ζ hζ C) (h : RationalSmooth F ζ hζ)
    (U : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
    (hh : h.val ∈ KPGlobalTorusFunctionData.TorusSmoothLevel F ζ hζ (rationalModel F ζ hζ) U) :
    rawAveraging F ζ hζ C s h ∈ KPGlobalTorusFunctionData.RightLevel
      (productModel F ζ hζ C).H (productModel F ζ hζ C).character.toMonoidHom
      ((KPGlobalTorusFunctionData.globalLevel F ζ hζ U).comap (KPGlobalTorusFunctionData.torus F ζ hζ).subtype) := by
  intro j
  apply Subtype.ext
  funext g
  change (∫ x, averagingIntegrand F ζ hζ C s h (g * j.val) x ∂probabilityHaar F ζ hζ C) = _
  apply integral_congr_ae
  filter_upwards [] with x
  have he := congrArg (fun k : KPGlobalTorusFunctionData.TorusFunctions F ζ hζ (rationalModel F ζ hζ) =>
    k.val ((s.lift x).val * g)) (hh.2 j)
  change h.val.val (((s.lift x).val * g) * j.val) = h.val.val ((s.lift x).val * g) at he
  simp only [averagingIntegrand, ← mul_assoc, he]

def rawUnitaryAveraging (C : ModelData F ζ hζ)
    (s : AveragingRepresentatives F ζ hζ C) :
    RationalUnitary F ζ hζ →ₗ[ℂ]
      KPGlobalTorusFunctionData.TorusFunctions F ζ hζ (KPGlobalTorusFiniteStages.productModel F ζ hζ C) :=
  (scalarUntwistProduct F ζ hζ C).toLinearMap.comp
    ((rawAveraging F ζ hζ C s).comp (untwistRational F ζ hζ).symm.toLinearMap)

private theorem rawUnitaryAveraging_formula (C : ModelData F ζ hζ)
    (s : AveragingRepresentatives F ζ hζ C) (h : RationalUnitary F ζ hζ) (g : E F ζ hζ) :
    (rawUnitaryAveraging F ζ hζ C s h).val g =
      ∫ x, (((KPGlobalTorusFiniteStages.productUnitCharacter F ζ hζ C C.adjustment (s.lift x))⁻¹ : ℂˣ) : ℂ) *
        h.val.val ((s.lift x).val * g) ∂probabilityHaar F ζ hζ C := by
  change (scalarUntwistProduct F ζ hζ C
    (rawAveraging F ζ hζ C s ((untwistRational F ζ hζ).symm h))).val g = _
  rw [scalarUntwistProduct_formula]
  change _ * (∫ x, averagingIntegrand F ζ hζ C s ((untwistRational F ζ hζ).symm h) g x
    ∂probabilityHaar F ζ hζ C) = _
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [averagingIntegrand, retwistRational_formula, product_unit_inverse, nu_complex_mul]
  have hn : ((KPGlobalCenterRationalCharacter.nu F ζ hζ g : ℝ≥0) : ℂ) ≠ 0 := by
    exact_mod_cast Units.ne_zero (KPGlobalCenterRationalCharacter.nu F ζ hζ g)
  field_simp

private theorem rawUnitaryAveraging_right_level (C : ModelData F ζ hζ)
    (s : AveragingRepresentatives F ζ hζ C) (h : RationalUnitary F ζ hζ)
    (U : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
    (hh : h.val ∈ KPGlobalTorusFunctionData.TorusSmoothLevel F ζ hζ
      (KPGlobalTorusFiniteStages.rationalModel F ζ hζ) U) :
    rawUnitaryAveraging F ζ hζ C s h ∈ KPGlobalTorusFunctionData.RightLevel
      (KPGlobalTorusFiniteStages.productModel F ζ hζ C).H
      (KPGlobalTorusFiniteStages.productModel F ζ hζ C).character.toMonoidHom
      ((KPGlobalTorusFunctionData.globalLevel F ζ hζ U).comap (KPGlobalTorusFunctionData.torus F ζ hζ).subtype) := by
  intro j
  apply Subtype.ext
  funext g
  change (rawUnitaryAveraging F ζ hζ C s h).val (g * j.val) = _
  rw [rawUnitaryAveraging_formula, rawUnitaryAveraging_formula]
  apply integral_congr_ae
  filter_upwards [] with x
  have he := KPGlobalTorusFunctionData.rightLevel_covariance _ _ _ ⟨h.val, hh.2⟩
    ((s.lift x).val * g) j.val j.property
  rw [← mul_assoc, he]

private theorem rawUnitaryAveraging_phase (C : ModelData F ζ hζ)
    (L : KPGlobalTorusFiniteStages.Level F ζ hζ C)
    (s : AveragingRepresentatives F ζ hζ C) (h : RationalUnitary F ζ hζ)
    (hh : h.val ∈ KPGlobalTorusFiniteStages.Stage F ζ hζ C L
      (KPGlobalTorusFiniteStages.rationalModel F ζ hζ))
    (k : KPGlobalTorusFiniteStages.phaseGroup F ζ hζ C L) (g : E F ζ hζ) :
    (rawUnitaryAveraging F ζ hζ C s h).val (g * k.val) =
      (KPGlobalTorusFiniteStages.phaseCharacter F ζ hζ C L k : ℂ) *
        (rawUnitaryAveraging F ζ hζ C s h).val g := by
  rw [rawUnitaryAveraging_formula, rawUnitaryAveraging_formula, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  have hall := KPGlobalTorusTensorFibers.scalar_phase_global_covariance
    (KPGlobalTorusFiniteStages.rationalModel F ζ hζ).H
    (KPGlobalTorusFiniteStages.stageDomain F ζ hζ C L)
    (KPGlobalTorusFiniteStages.rationalModel F ζ hζ).character.toMonoidHom
    h.val hh.1 k.val (KPGlobalTorusFiniteStages.phase_inside_domain F ζ hζ C L k.property)
    (KPGlobalTorusFiniteStages.phaseCharacter F ζ hζ C L k : ℂ)
    (fun y => hh.2 k y) ((s.lift x).val * g)
  rw [← mul_assoc, hall]
  ring

theorem rawUnitaryAveraging_smooth (C : ModelData F ζ hζ)
    (s : AveragingRepresentatives F ζ hζ C) (h : RationalUnitary F ζ hζ) :
    rawUnitaryAveraging F ζ hζ C s h ∈ ProductUnitary F ζ hζ C := by
  obtain ⟨L, hL⟩ := KPGlobalTorusFiniteStages.smooth_vector_in_stage F ζ hζ C
    (KPGlobalTorusFiniteStages.rationalModel F ζ hζ) (Or.inl rfl) h
  obtain ⟨U, hU⟩ := KPGlobalTorusFiniteStages.stage_in_smooth_level F ζ hζ C L
    (KPGlobalTorusFiniteStages.rationalModel F ζ hζ) (Or.inl rfl)
  apply Submodule.mem_iSup_of_mem U
  refine ⟨?_, rawUnitaryAveraging_right_level F ζ hζ C s h U (hU hL)⟩
  apply KPGlobalTorusTensorFibers.archSmooth_of_chart_character_one F ζ hζ
  apply KPGlobalTorusFiniteStagesCofinality.normalized_arch_chart_character_one F ζ hζ C C.adjustment
  right
  refine ⟨rfl, ?_⟩
  intro r t he
  have ht : r = t := Subtype.ext he
  subst t
  rfl

def smoothUnitaryAveraging (C : ModelData F ζ hζ)
    (s : AveragingRepresentatives F ζ hζ C) :
    RationalUnitary F ζ hζ →ₗ[ℂ] ProductUnitary F ζ hζ C :=
  (rawUnitaryAveraging F ζ hζ C s).codRestrict _ (rawUnitaryAveraging_smooth F ζ hζ C s)

def smoothAveraging (C : ModelData F ζ hζ)
    (s : AveragingRepresentatives F ζ hζ C) :
    RationalSmooth F ζ hζ →ₗ[ℂ] ProductSmooth F ζ hζ C :=
  (untwistProduct F ζ hζ C).symm.toLinearMap.comp
    ((smoothUnitaryAveraging F ζ hζ C s).comp (untwistRational F ζ hζ).toLinearMap)

theorem smoothAveraging_formula (C : ModelData F ζ hζ)
    (s : AveragingRepresentatives F ζ hζ C) (h : RationalSmooth F ζ hζ) (g : E F ζ hζ) :
    (smoothAveraging F ζ hζ C s h).val.val g =
      ∫ x, averagingIntegrand F ζ hζ C s h g x ∂probabilityHaar F ζ hζ C := by
  unfold smoothAveraging
  change ((untwistProduct F ζ hζ C).symm
    (smoothUnitaryAveraging F ζ hζ C s (untwistRational F ζ hζ h))).val.val g = _
  rw [retwistProduct_formula]
  change _ * (scalarUntwistProduct F ζ hζ C
    (rawAveraging F ζ hζ C s ((untwistRational F ζ hζ).symm (untwistRational F ζ hζ h)))).val g = _
  rw [ContinuousLinearEquiv.symm_apply_apply, scalarUntwistProduct_formula]
  change _ * (_ * (∫ x, averagingIntegrand F ζ hζ C s h g x ∂probabilityHaar F ζ hζ C)) = _
  have hn : ((KPGlobalCenterRationalCharacter.nu F ζ hζ g : ℝ≥0) : ℂ) ≠ 0 := by
    exact_mod_cast Units.ne_zero (KPGlobalCenterRationalCharacter.nu F ζ hζ g)
  rw [← mul_assoc, mul_inv_cancel₀ hn, one_mul]

set_option maxHeartbeats 1000000 in
private theorem smoothUnitaryAveraging_continuous (C : ModelData F ζ hζ)
    (s : AveragingRepresentatives F ζ hζ C) :
    Continuous (smoothUnitaryAveraging F ζ hζ C s) := by
  let Q := KPGlobalTorusFiniteStages.productModel F ζ hζ C
  have hq : WithSeminorms (fun q : periodizationUnionJets F ζ hζ Q => q.val) := ⟨rfl⟩
  letI : IsTopologicalAddGroup (ProductUnitary F ζ hζ C) := hq.isTopologicalAddGroup
  letI : ContinuousSMul ℂ (ProductUnitary F ζ hζ C) := hq.continuousSMul
  letI : ContinuousSMul ℝ (ProductUnitary F ζ hζ C) := ⟨by
    have hh := ((Complex.continuous_ofReal.comp continuous_fst).smul continuous_snd :
      Continuous (fun x : ℝ × ProductUnitary F ζ hζ C => (x.1 : ℂ) • x.2))
    convert hh using 1
    funext x
    exact (IsScalarTower.algebraMap_smul ℂ x.1 x.2).symm⟩
  letI : LocallyConvexSpace ℝ (ProductUnitary F ζ hζ C) :=
    KPGlobalTorusFunctionData.finalLocallyConvexTopology_locallyConvex Q.H Q.character.toMonoidHom
      (KPGlobalTorusFunctionData.torusArchChart F ζ hζ)
      (KPGlobalTorusFunctionData.torusArchDomain F)
      (KPGlobalTorusFunctionData.torusArchDomain_open F)
      (fun U : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ =>
        (KPGlobalTorusFunctionData.globalLevel F ζ hζ U).comap (KPGlobalTorusFunctionData.torus F ζ hζ).subtype)
  refine (KPGlobalTorusFiniteStages.levelwise_final_topology F ζ hζ C
    (KPGlobalTorusFiniteStages.rationalModel F ζ hζ) (Or.inl rfl)
    (V := ProductUnitary F ζ hζ C) (T := smoothUnitaryAveraging F ζ hζ C s)).mpr ?_
  intro L U hU
  letI := KPGlobalTorusFiniteStages.stageTopology F ζ hζ C L
    (KPGlobalTorusFiniteStages.rationalModel F ζ hζ) U hU
  have hp := periodization_stage_polynorms F ζ hζ C L
    (KPGlobalTorusFiniteStages.rationalModel F ζ hζ) U hU
  letI : IsTopologicalAddGroup (KPGlobalTorusFiniteStages.Stage F ζ hζ C L
    (KPGlobalTorusFiniteStages.rationalModel F ζ hζ)) := hp.isTopologicalAddGroup
  letI : ContinuousSMul ℂ (KPGlobalTorusFiniteStages.Stage F ζ hζ C L
    (KPGlobalTorusFiniteStages.rationalModel F ζ hζ)) := hp.continuousSMul
  letI := periodization_stage_t2 F ζ hζ C L (KPGlobalTorusFiniteStages.rationalModel F ζ hζ) U hU
  letI := KPGlobalTorusFiniteStages.stage_module_finite F ζ hζ C L
    (KPGlobalTorusFiniteStages.rationalModel F ζ hζ) (Or.inl rfl)
  exact LinearMap.continuous_of_finiteDimensional (𝕜 := ℂ)
    (E := KPGlobalTorusFiniteStages.Stage F ζ hζ C L (KPGlobalTorusFiniteStages.rationalModel F ζ hζ))
    (F' := ProductUnitary F ζ hζ C)
    ((smoothUnitaryAveraging F ζ hζ C s).comp (Submodule.inclusion
      (hU.trans (le_iSup (fun W : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ =>
        KPGlobalTorusFunctionData.TorusSmoothLevel F ζ hζ
          (KPGlobalTorusFiniteStages.rationalModel F ζ hζ) W) U))))

theorem smoothAveraging_continuous (C : ModelData F ζ hζ)
    (s : AveragingRepresentatives F ζ hζ C) : Continuous (smoothAveraging F ζ hζ C s) := by
  unfold smoothAveraging
  exact (untwistProduct F ζ hζ C).symm.continuous.comp
    ((smoothUnitaryAveraging_continuous F ζ hζ C s).comp (untwistRational F ζ hζ).continuous)

end
end DedekindZetaZeroFree.KPGlobalTorusPeriodizationInverse

end

end
