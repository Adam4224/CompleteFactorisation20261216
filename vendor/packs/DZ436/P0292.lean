-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0264
public import DZ436.P0284
public import DZ436.P0247
public import DZ436.P0240
public import DZ436.P0287
public import DZ436.P0252
public import Mathlib
public import DedekindZetaZeroFree.Arithmetic.RayClasses.Character
public import DZ436.P0228
public import DZ436.P0273
public import DZ436.P0251
public import DZ436.P0256

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Arithmetic.Kummer.LocallyPowerSUnitExtensionDegree
section







open scoped NumberField Classical

namespace DedekindZetaZeroFree

noncomputable section

set_option maxHeartbeats 800000

theorem arith_sunit_kummer_degree_one
    (F : Type) [Field F] [NumberField F]
    (A : SArithmeticData F) (hCl : Subsingleton (ClassGroup A.R))
    (n : ℕ+) (hn : (n : ℕ) ∈ ({2, 3, 6} : Finset ℕ))
    (ε : A.U)
    (hlocal : ∀ v : A.Place,
      match v with
      | Sum.inl w =>
          (A.diagonal (ε : Fˣ)).1 w ∈ (powMonoidHom (n : ℕ)).range
      | Sum.inr w =>
          (A.diagonal (ε : Fˣ)).2 w ∈ (powMonoidHom (n : ℕ)).range)
    (hnF : ((n : ℕ) : F) ≠ 0) :
    let a : Fˣ := (ε : Fˣ)
    letI : FiniteDimensional F
        (KummerTheory.chosenSimpleKummerExtension F n hnF a) :=
      KummerTheory.chosenSimpleKummerExtension_finiteDimensional F n hnF a
    Module.finrank F (KummerTheory.chosenSimpleKummerExtension F n hnF a) = 1 := by
  classical
  have hcases : (n : ℕ) = 2 ∨ (n : ℕ) = 3 ∨ (n : ℕ) = 6 := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hn
  have hmu : (primitiveRoots (n : ℕ) F).Nonempty := by
    rcases hcases with hn2 | hn3 | hn6
    · rw [hn2]
      exact ⟨A.zeta12 ^ 6, (mem_primitiveRoots (by decide)).2
        (A.primitive_zeta12.pow (by decide) (by decide : 12 = 6 * 2))⟩
    · rw [hn3]
      exact ⟨A.zeta12 ^ 4, (mem_primitiveRoots (by decide)).2
        (A.primitive_zeta12.pow (by decide) (by decide : 12 = 4 * 3))⟩
    · rw [hn6]
      exact A.primitive_sixth_root
  have hdiv : (n : ℕ) ∣ 6 := by
    rcases hcases with hn2 | hn3 | hn6 <;> simp [*]
  let a : Fˣ := (ε : Fˣ)
  let L := KummerTheory.chosenSimpleKummerExtension F n hnF a
  letI : FiniteDimensional F L :=
    KummerTheory.chosenSimpleKummerExtension_finiteDimensional F n hnF a
  letI : IsAbelianGalois F L :=
    KummerTheory.chosenSimpleKummerExtension_isAbelianGalois F n hnF hmu a
  letI : NumberField L := NumberField.of_module_finite F L
  have hSplit : ∀ v ∈ A.Sf, _root_.FinitePlaceSplitsCompletely (K := F) (L := L) v := by
    intro v hv
    exact KummerTheory.chosenSimpleKummerExtension_finitePlaceSplitsCompletely_of_mem_nthPowerSubgroup
      n hnF hmu a v (hlocal (Sum.inr ⟨v, hv⟩))
  have hAway : ∀ v ∉ A.Sf, _root_.ChosenFinitePlaceIsUnramified (K := F) (L := L) v := by
    intro v hv
    have hnval : v.valuation F ((n : ℕ) : F) = 1 := by
      have hndvd : ((n : ℕ) : 𝓞 F) ∣ (6 : 𝓞 F) := by
        obtain ⟨k, hk⟩ := hdiv
        refine ⟨(k : 𝓞 F), ?_⟩
        simpa only [Nat.cast_mul, Nat.cast_ofNat] using
          congrArg (Nat.cast : ℕ → 𝓞 F) hk
      have hnnot : ((n : ℕ) : 𝓞 F) ∉ v.asIdeal := by
        intro hmem
        exact hv (A.above_six v (v.asIdeal.mem_of_dvd hndvd hmem))
      simpa only [map_natCast] using
        (v.valuation_eq_one_iff_notMem (K := F)).2 hnnot
    have haval : v.valuation F (a : F) = 1 := ε.property v hv
    exact KummerTheory.chosenSimpleKummerExtension_chosenFinitePlaceIsUnramified_of_valuation_eq_one
      n hnF hmu a v haval hnval
  have hInf : ∀ w : NumberField.InfinitePlace F,
      _root_.infiniteTensorNormSubgroup (K := F) (L := L) w = ⊤ := by
    intro w
    exact KummerTheory.chosenSimpleKummerExtension_infiniteTensorNormSubgroup_eq_top_of_mem_nthPowerSubgroup
      n hnF hmu a w (hlocal (Sum.inl w))
  exact (ideleClassNorm_range_top_and_finrank_eq_one_of_supportedAt F L A.Sf
    hSplit hAway hInf
    (supportedAt_sup_principalSubgroup_eq_top_of_classGroup_subsingleton F A hCl)).2

end

end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Units.LocalPowerInjection
section







open scoped NumberField Classical
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree
namespace SArithmeticData

theorem local_power_injection (F : Type) [Field F] [NumberField F]
    (A : SArithmeticData F) (hCl : Subsingleton (ClassGroup A.R))
    (ℓ : ℕ) (hℓ : ℓ ∈ ({2, 3, 6} : Finset ℕ)) (ε : A.U)
    (hlocal :
      (∀ w : InfinitePlace F, ∃ b : w.Completionˣ,
        b ^ ℓ = (A.diagonal ε.val).1 w) ∧
      (∀ v : {v // v ∈ A.Sf}, ∃ b : (v.val.adicCompletion F)ˣ,
        b ^ ℓ = (A.diagonal ε.val).2 v)) :
    ∃ b : A.U, b ^ ℓ = ε := by
  have hℓpos : 0 < ℓ := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hℓ
    omega
  let n : ℕ+ := ⟨ℓ, hℓpos⟩
  have hn : (n : ℕ) ∈ ({2, 3, 6} : Finset ℕ) := hℓ
  have hnF : ((n : ℕ) : F) ≠ 0 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hℓ
    rcases hℓ with h | h | h <;> (subst h; norm_num)
  have hlocal' : ∀ v : A.Place,
      match v with
      | Sum.inl w =>
          (A.diagonal (ε : Fˣ)).1 w ∈ (powMonoidHom (n : ℕ)).range
      | Sum.inr w =>
          (A.diagonal (ε : Fˣ)).2 w ∈ (powMonoidHom (n : ℕ)).range := by
    intro v
    match v with
    | Sum.inl w =>
        obtain ⟨b, hb⟩ := hlocal.1 w
        exact ⟨b, hb⟩
    | Sum.inr w =>
        obtain ⟨b, hb⟩ := hlocal.2 w
        exact ⟨b, hb⟩
  have hdeg := arith_sunit_kummer_degree_one F A hCl n hn ε hlocal' hnF
  exact sunit_root_of_simpleKummerExtension_finrank_one F A n ε hnF hdeg

end SArithmeticData
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Kummer.HilbertPairingLagrangianComplement
section









open scoped NumberField Classical
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.SArithmeticData.GaussCorrection
noncomputable section
set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F]
set_option maxHeartbeats 800000

section LinearAlgebra

variable (n : ℕ) (G C : Type*) [CommGroup G] [CommGroup C]
  [Module (ZMod n) (Additive G)]

def bihomBilinForm (H : G →* G →* C) (coeff : Additive C ≃+ ZMod n) :
    LinearMap.BilinForm (ZMod n) (Additive G) :=
  AddMonoidHom.toZModLinearMap n
    { toFun := fun x => AddMonoidHom.toZModLinearMap n
        (coeff.toAddMonoidHom.comp (H x.toMul).toAdditive)
      map_zero' := by
        ext y
        simp
      map_add' := by
        intro x z
        ext y
        simp }

@[simp] theorem bihomBilinForm_apply
    (H : G →* G →* C) (coeff : Additive C ≃+ ZMod n) (x y : Additive G) :
    bihomBilinForm n G C H coeff x y = coeff (Additive.ofMul (H x.toMul y.toMul)) := rfl

@[simp] theorem bihomBilinForm_eq_zero_iff
    (H : G →* G →* C) (coeff : Additive C ≃+ ZMod n) (x y : Additive G) :
    bihomBilinForm n G C H coeff x y = 0 ↔ H x.toMul y.toMul = 1 := by
  change coeff (Additive.ofMul (H x.toMul y.toMul)) = 0 ↔ _
  rw [← coeff.map_zero, coeff.injective.eq_iff]
  rfl

theorem bihomBilinForm_alternating
    (H : G →* G →* C) (coeff : Additive C ≃+ ZMod n)
    (hAlt : ∀ x : G, H x x = 1) :
    (bihomBilinForm n G C H coeff).IsAlt := by
  intro x
  exact (bihomBilinForm_eq_zero_iff n G C H coeff x x).2 (hAlt x.toMul)

theorem bihomBilinForm_nondegenerate
    (H : G →* G →* C) (coeff : Additive C ≃+ ZMod n)
    (hLeft : ∀ x : G, (∀ y : G, H x y = 1) → x = 1)
    (hRight : ∀ y : G, (∀ x : G, H x y = 1) → y = 1) :
    (bihomBilinForm n G C H coeff).Nondegenerate := by
  constructor
  · intro x hx
    change x.toMul = 1
    apply hLeft x.toMul
    intro y
    exact (bihomBilinForm_eq_zero_iff n G C H coeff x (Additive.ofMul y)).1
      (hx (Additive.ofMul y))
  · intro y hy
    change y.toMul = 1
    apply hRight y.toMul
    intro x
    exact (bihomBilinForm_eq_zero_iff n G C H coeff (Additive.ofMul x) y).1
      (hy (Additive.ofMul x))

theorem bihomBilinForm_isotropic_iff
    (H : G →* G →* C) (coeff : Additive C ≃+ ZMod n)
    (E : Submodule (ZMod n) (Additive G)) :
    E ≤ (bihomBilinForm n G C H coeff).orthogonal E ↔
      ∀ x ∈ E, ∀ y ∈ E, H x.toMul y.toMul = 1 := by
  constructor
  · intro h x hx y hy
    exact (bihomBilinForm_eq_zero_iff n G C H coeff x y).1 (h hy x hx)
  · intro h y hy x hx
    exact (bihomBilinForm_eq_zero_iff n G C H coeff x y).2 (h x hx y hy)

end LinearAlgebra

theorem complement_of_half_dimension
    (K M : Type*) [Field K] [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] (H : LinearMap.BilinForm K M)
    (hAlt : H.IsAlt) (hPerfect : H.Nondegenerate) (E : Submodule K M)
    (hIso : E ≤ H.orthogonal E)
    (hDim : Module.finrank K M = 2 * Module.finrank K E) :
    ∃ B : Submodule K M,
      IsCompl E B ∧ H.orthogonal B = B ∧
      (∀ x ∈ B, ∀ y ∈ B, H x y = 0) ∧
      (∀ v : M, ∃! p : E × B, (p.1 : M) + (p.2 : M) = v) := by
  apply DedekindZetaZeroFree.exists_lagrangian_complement K M H hAlt hPerfect E
  symm
  apply Submodule.eq_of_le_of_finrank_le hIso
  rw [H.finrank_orthogonal hPerfect E, hDim]
  omega

section SubgroupTransfer

variable (n : ℕ) (G : Type*) [CommGroup G] [Module (ZMod n) (Additive G)]

def bilinSubgroup (E : Submodule (ZMod n) (Additive G)) : Subgroup G :=
  AddSubgroup.toSubgroup' E.toAddSubgroup

@[simp] theorem mem_bilinSubgroup
    (E : Submodule (ZMod n) (Additive G)) (x : G) :
    x ∈ bilinSubgroup n G E ↔ Additive.ofMul x ∈ E := Iff.rfl

theorem bilinSubgroup_isCompl
    (E B : Submodule (ZMod n) (Additive G)) (hc : IsCompl E B) :
    IsCompl (bilinSubgroup n G E) (bilinSubgroup n G B) :=
  AddSubgroup.toSubgroup'.isCompl ((AddSubgroup.toZModSubmodule n).symm.isCompl hc)

theorem bilinSubgroup_unique_factorization
    (E B : Submodule (ZMod n) (Additive G)) (hc : IsCompl E B) :
    ∀ v : G, ∃! p : bilinSubgroup n G E × bilinSubgroup n G B,
      (p.1 : G) * (p.2 : G) = v := by
  intro v
  obtain ⟨p, hp, huniq⟩ := Submodule.existsUnique_add_of_isCompl_prod hc (Additive.ofMul v)
  refine ⟨(⟨p.1.val.toMul, p.1.property⟩, ⟨p.2.val.toMul, p.2.property⟩), ?_, ?_⟩
  · exact congrArg Additive.toMul hp
  · intro q hq
    have heq := huniq (⟨Additive.ofMul q.1.val, q.1.property⟩,
      ⟨Additive.ofMul q.2.val, q.2.property⟩) (congrArg Additive.ofMul hq)
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg (fun p : E × B => p.1.val.toMul) heq
    · apply Subtype.ext
      exact congrArg (fun p : E × B => p.2.val.toMul) heq

theorem bihom_exists_isotropic_complement
    [Fact (Nat.Prime n)] [FiniteDimensional (ZMod n) (Additive G)]
    (C : Type*) [CommGroup C] (H : G →* G →* C)
    (coeff : Additive C ≃+ ZMod n)
    (hAlt : ∀ x : G, H x x = 1)
    (hLeft : ∀ x : G, (∀ y : G, H x y = 1) → x = 1)
    (hRight : ∀ y : G, (∀ x : G, H x y = 1) → y = 1)
    (E : Subgroup G) (hIso : ∀ x ∈ E, ∀ y ∈ E, H x y = 1)
    (hDim : Module.finrank (ZMod n) (Additive G) =
      2 * Module.finrank (ZMod n) (AddSubgroup.toZModSubmodule n E.toAddSubgroup)) :
    ∃ B : Subgroup G, IsCompl E B ∧
      (∀ x ∈ B, ∀ y ∈ B, H x y = 1) ∧
      (∀ v : G, ∃! p : E × B, (p.1 : G) * (p.2 : G) = v) := by
  let E' := AddSubgroup.toZModSubmodule n E.toAddSubgroup
  have hi : E' ≤ (bihomBilinForm n G C H coeff).orthogonal E' := by
    apply (bihomBilinForm_isotropic_iff n G C H coeff E').2
    intro x hx y hy
    exact hIso x.toMul hx y.toMul hy
  obtain ⟨B, hc, _, hb, _⟩ := complement_of_half_dimension (ZMod n) (Additive G)
    (bihomBilinForm n G C H coeff) (bihomBilinForm_alternating n G C H coeff hAlt)
    (bihomBilinForm_nondegenerate n G C H coeff hLeft hRight) E' hi hDim
  refine ⟨bilinSubgroup n G B, bilinSubgroup_isCompl n G E' B hc, ?_,
    bilinSubgroup_unique_factorization n G E' B hc⟩
  intro x hx y hy
  exact (bihomBilinForm_eq_zero_iff n G C H coeff (Additive.ofMul x)
    (Additive.ofMul y)).1 (hb _ hx _ hy)

end SubgroupTransfer

 def rawPairing (A : SArithmeticData F) : A.G →* A.G →* Fˣ :=
  MonoidHom.mk' (fun x => MonoidHom.mk' (fun y => (A.H_S x y : Fˣ))
    (fun y z => congrArg Subtype.val (A.H_S_mul_right x y z))) (by
      intro x z
      apply MonoidHom.ext
      intro y
      exact congrArg Subtype.val (A.H_S_mul_left x z y))

 theorem rawPairing_ker (A : SArithmeticData F) :
    A.sixthPowers ≤ (rawPairing A).ker := by
  intro x hx
  obtain ⟨z, hz⟩ := (MonoidHom.mem_range.mp hx : ∃ z : A.G, (powMonoidHom 6) z = x)
  change rawPairing A x = 1
  rw [← hz, powMonoidHom_apply]
  apply MonoidHom.ext
  intro y
  change rawPairing A (z ^ 6) y = 1
  rw [map_pow]
  change (A.H_S z y : Fˣ) ^ 6 = 1
  exact (mem_rootsOfUnity 6 _).mp (A.H_S z y).property

 def leftPairing (A : SArithmeticData F) : A.V →* A.G →* Fˣ :=
  QuotientGroup.lift A.sixthPowers (rawPairing A) (rawPairing_ker A)

 theorem leftPairing_ker (A : SArithmeticData F) (v : A.V) :
    A.sixthPowers ≤ (leftPairing A v).ker := by
  induction v using QuotientGroup.induction_on with
  | H x =>
    intro y hy
    obtain ⟨z, hz⟩ := (MonoidHom.mem_range.mp hy : ∃ z : A.G, (powMonoidHom 6) z = y)
    change rawPairing A x y = 1
    rw [← hz, powMonoidHom_apply]
    rw [map_pow]
    change (A.H_S x z : Fˣ) ^ 6 = 1
    exact (mem_rootsOfUnity 6 _).mp (A.H_S x z).property

def actualQuotientPairing (A : SArithmeticData F) (v w : A.V) : Fˣ :=
  QuotientGroup.lift A.sixthPowers (leftPairing A v) (leftPairing_ker A v) w

@[simp] theorem actualQuotientPairing_mk (A : SArithmeticData F) (x y : A.G) :
    actualQuotientPairing A (QuotientGroup.mk' A.sixthPowers x)
      (QuotientGroup.mk' A.sixthPowers y) = (A.H_S x y : Fˣ) := rfl

theorem quotientUniqueMul_of_isCompl {G : Type*} [CommGroup G]
    (E B : Subgroup G) (hB : IsCompl E B)
    (v : G) : ∃! p : E × B, (p.1 : G) * (p.2 : G) = v := by
  have h : E.IsComplement' B := by
    apply Subgroup.isComplement'_of_disjoint_and_mul_eq_univ hB.disjoint
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨a, ha, b, hb, hab⟩ := (Subgroup.mem_sup (s := E) (t := B) (x := x)).mp (show x ∈ E ⊔ B by rw [hB.sup_eq_top]; trivial)
    exact ⟨a, ha, b, hb, hab⟩
  exact h.existsUnique v

def pairToVnEquiv (A : SArithmeticData F) (n : ℕ) :
    A.LocalPowerClasses n ≃* Vn F A n where
  toFun x v := match v with
    | Sum.inl w => x.1 w
    | Sum.inr v => x.2 v
  invFun x := (fun w => x (Sum.inl w), fun v => x (Sum.inr v))
  left_inv x := rfl
  right_inv x := by funext v; cases v <;> rfl
  map_mul' x y := by funext v; cases v <;> rfl

def quotientToVnEquiv (A : SArithmeticData F) (n : ℕ) :
    PowerQuotient A.G n ≃* Vn F A n :=
  (A.localPowerQuotientEquiv n).trans (pairToVnEquiv A n)

@[simp] theorem quotientToVnEquiv_mk (A : SArithmeticData F) (n : ℕ) (x : A.G) :
    quotientToVnEquiv A n (QuotientGroup.mk' (powMonoidHom (α := A.G) n).range x) =
      (fun p => match p with
        | Sum.inl w => QuotientGroup.mk' (powMonoidHom (α := w.Completionˣ) n).range (x.1 w)
        | Sum.inr v => QuotientGroup.mk' (powMonoidHom (α := (v.val.adicCompletion F)ˣ) n).range (x.2 v)) := rfl

def unitPrimeHom (A : SArithmeticData F) (n : ℕ) : A.U →* Vn F A n :=
  (quotientToVnEquiv A n).toMonoidHom.comp
    ((QuotientGroup.mk' (powMonoidHom (α := A.G) n).range).comp
      (A.diagonal.comp A.U.subtype))

def unitQuotientPrimeHom (A : SArithmeticData F) (n : ℕ) :
    PowerQuotient A.U n →* Vn F A n :=
  QuotientGroup.lift _ (unitPrimeHom A n) (by
    rintro x ⟨y, rfl⟩
    change unitPrimeHom A n (y ^ n) = 1
    rw [map_pow]
    ext v
    exact powerQuotient_pow_eq_one _ _ _)

theorem unitQuotientPrimeHom_injective (A : SArithmeticData F)
    (hCl : Subsingleton (ClassGroup A.R)) (n : ℕ) (hn : n = 2 ∨ n = 3) :
    Function.Injective (unitQuotientPrimeHom A n) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply bot_unique
  intro q hq
  change q = 1
  induction q using QuotientGroup.induction_on with
  | H ε =>
    have h : unitPrimeHom A n ε = 1 := hq
    have hinf (w : InfinitePlace F) : ∃ b : w.Completionˣ, b ^ n = (A.diagonal ε.val).1 w := by
      have hw := congrFun h (Sum.inl w)
      have hh : (QuotientGroup.mk' (powMonoidHom (α := w.Completionˣ) n).range) ((A.diagonal ε.val).1 w) = 1 := hw
      exact MonoidHom.mem_range.mp ((QuotientGroup.eq_one_iff _).mp hh)
    have hfin (v : {v // v ∈ A.Sf}) : ∃ b : (v.val.adicCompletion F)ˣ, b ^ n = (A.diagonal ε.val).2 v := by
      have hv := congrFun h (Sum.inr v)
      have hh : (QuotientGroup.mk' (powMonoidHom (α := (v.val.adicCompletion F)ˣ) n).range) ((A.diagonal ε.val).2 v) = 1 := hv
      exact MonoidHom.mem_range.mp ((QuotientGroup.eq_one_iff _).mp hh)
    have hmem : n ∈ ({2, 3, 6} : Finset ℕ) := by rcases hn with rfl | rfl <;> simp
    obtain ⟨b, hb⟩ := local_power_injection F A hCl n hmem ε ⟨hinf, hfin⟩
    exact (QuotientGroup.eq_one_iff ε).mpr (MonoidHom.mem_range.mpr ⟨b, hb⟩)

def primeUnitImage (A : SArithmeticData F) (n : ℕ) : Subgroup (Vn F A n) :=
  (unitQuotientPrimeHom A n).range

def primeUnitLinearMap (A : SArithmeticData F) (n : ℕ) :
    Additive (PowerQuotient A.U n) →ₗ[ZMod n] Additive (Vn F A n) :=
  (unitQuotientPrimeHom A n).toAdditive.toZModLinearMap n

lemma primeUnitImage_submodule_eq_range (A : SArithmeticData F) (n : ℕ) :
    AddSubgroup.toZModSubmodule n (primeUnitImage A n).toAddSubgroup =
      (primeUnitLinearMap A n).range := by
  ext x
  rfl

lemma primeUnitImage_finrank (A : SArithmeticData F)
    (hCl : Subsingleton (ClassGroup A.R)) (n : ℕ) (hn : n = 2 ∨ n = 3)
    [Fact (Nat.Prime n)] :
    Module.finrank (ZMod n) (AddSubgroup.toZModSubmodule n (primeUnitImage A n).toAddSubgroup) =
      InfinitePlace.nrComplexPlaces F + A.Sf.card := by
  rw [primeUnitImage_submodule_eq_range]
  have hInjective : Function.Injective (primeUnitLinearMap A n) :=
    unitQuotientPrimeHom_injective A hCl n hn
  rw [LinearMap.finrank_range_of_inj hInjective]
  let e := LocalFieldTheory.nthPowerQuotientEquivOfMulEquiv A.U A.Rˣ n A.unitEquiv
  let el := addEquivToZModLinearEquiv n _ _ e.toAdditive
  exact el.finrank_eq.trans (finrank_sunitPowerQuotient F A n hn)

lemma primeUnitImage_halfdim (A : SArithmeticData F)
    (hCl : Subsingleton (ClassGroup A.R)) (n : ℕ) (hn : n = 2 ∨ n = 3)
    [Fact (Nat.Prime n)] :
    Module.finrank (ZMod n) (Additive (Vn F A n)) =
      2 * Module.finrank (ZMod n) (AddSubgroup.toZModSubmodule n (primeUnitImage A n).toAddSubgroup) := by
  rw [Vn_finrank_complex F A n hn, primeUnitImage_finrank A hCl n hn, Nat.add_comm]

lemma unitPrimeHom_isotropic (A : SArithmeticData F) (n : ℕ+) (hn : (n : ℕ) = 2 ∨ (n : ℕ) = 3)
    (a b : A.U) : A.H_Sn n (hn.elim Or.inl (fun h => Or.inr (Or.inl h)))
      (unitPrimeHom A n a) (unitPrimeHom A n b) = 1 := by
  let x : A.V := QuotientGroup.mk' A.sixthPowers (A.diagonal a.val)
  let y : A.V := QuotientGroup.mk' A.sixthPowers (A.diagonal b.val)
  have h : A.H_S6 x y = 1 := A.H_S_sunit_isotropy a b
  rcases hn with h2 | h3
  · have hn2 : n = 2 := Subtype.ext h2
    subst n
    apply Subtype.ext
    have ht := A.H_S6_cube_eq_quadratic x y
    have hh : (A.H_S6 x y : Fˣ) = 1 := congrArg Subtype.val h
    rw [hh, one_pow] at ht
    exact ht.symm
  · have hn3 : n = 3 := Subtype.ext h3
    subst n
    apply Subtype.ext
    have ht := A.H_S6_square_eq_cubic x y
    have hh : (A.H_S6 x y : Fˣ) = 1 := congrArg Subtype.val h
    rw [hh, one_pow] at ht
    exact ht.symm

lemma primeUnitImage_isotropic (A : SArithmeticData F) (n : ℕ+) (hn : (n : ℕ) = 2 ∨ (n : ℕ) = 3) :
    ∀ x ∈ primeUnitImage A n, ∀ y ∈ primeUnitImage A n,
      A.H_Sn n (hn.elim Or.inl (fun h => Or.inr (Or.inl h))) x y = 1 := by
  intro x hx y hy
  obtain ⟨a, rfl⟩ := MonoidHom.mem_range.mp hx
  obtain ⟨b, rfl⟩ := MonoidHom.mem_range.mp hy
  induction a using QuotientGroup.induction_on with
  | H a =>
    induction b using QuotientGroup.induction_on with
    | H b => exact unitPrimeHom_isotropic A n hn a b

lemma actualPrime_skew (A : SArithmeticData F) (n : ℕ+) (hn : IsLocalRootOrder n)
    (x y : Vn F A n) : A.H_Sn n hn x y = (A.H_Sn n hn y x)⁻¹ := by
  rw [H_Sn_apply, H_Sn_apply, ← Finset.prod_inv_distrib]
  apply Finset.prod_congr rfl
  intro v _
  exact A.actualLocalHilbert_skew v.val n hn _ _

lemma actualPrime_left_nondegenerate (A : SArithmeticData F) (n : ℕ+)
    (hn : (n : ℕ) = 2 ∨ (n : ℕ) = 3) (x : Vn F A n)
    (hx : ∀ y, A.H_Sn n (hn.elim Or.inl (fun h => Or.inr (Or.inl h))) x y = 1) : x = 1 := by
  apply (A.H_Sn_perfect n hn).1
  apply MonoidHom.ext
  intro y
  simpa only [map_one, MonoidHom.one_apply] using hx y

lemma actualPrime_right_nondegenerate (A : SArithmeticData F) (n : ℕ+)
    (hn : (n : ℕ) = 2 ∨ (n : ℕ) = 3) (y : Vn F A n)
    (hy : ∀ x, A.H_Sn n (hn.elim Or.inl (fun h => Or.inr (Or.inl h))) x y = 1) : y = 1 := by
  apply actualPrime_left_nondegenerate A n hn y
  intro x
  rw [actualPrime_skew, hy, inv_one]

lemma actualPrimeComplement (A : SArithmeticData F) (hCl : Subsingleton (ClassGroup A.R))
    (n : ℕ+) (hn : (n : ℕ) = 2 ∨ (n : ℕ) = 3) [Fact (Nat.Prime (n : ℕ))] :
    ∃ B : Subgroup (Vn F A n), IsCompl (primeUnitImage A n) B ∧
      (∀ x ∈ B, ∀ y ∈ B, A.H_Sn n (hn.elim Or.inl (fun h => Or.inr (Or.inl h))) x y = 1) ∧
      (∀ v : Vn F A n, ∃! p : primeUnitImage A n × B, (p.1 : Vn F A n) * (p.2 : Vn F A n) = v) := by
  letI := Vn_module_finite F A n hn
  exact bihom_exists_isotropic_complement n (Vn F A n) (rootsOfUnity n F)
    (A.H_Sn n (hn.elim Or.inl (fun h => Or.inr (Or.inl h))))
    (A.hilbertRootsZModEquiv n (hn.elim Or.inl (fun h => Or.inr (Or.inl h)))).symm
    (A.H_Sn_alternating n hn) (actualPrime_left_nondegenerate A n hn)
    (actualPrime_right_nondegenerate A n hn) (primeUnitImage A n)
    (primeUnitImage_isotropic A n hn) (primeUnitImage_halfdim A hCl n hn)

lemma E_eq_prime_product (A : SArithmeticData F) :
    A.E = ((primeUnitImage A 2).prod (primeUnitImage A 3)).comap A.VnSixthCRT.toMonoidHom := by
  ext v
  constructor
  · intro hv
    obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp hv
    obtain ⟨a, ha, rfl⟩ := Subgroup.mem_map.mp hx
    exact ⟨MonoidHom.mem_range.mpr ⟨QuotientGroup.mk' _ ⟨a, ha⟩, rfl⟩,
      MonoidHom.mem_range.mpr ⟨QuotientGroup.mk' _ ⟨a, ha⟩, rfl⟩⟩
  · intro hv
    obtain ⟨a, ha⟩ := MonoidHom.mem_range.mp hv.1
    obtain ⟨b, hb⟩ := MonoidHom.mem_range.mp hv.2
    induction a using QuotientGroup.induction_on with
    | H a =>
      induction b using QuotientGroup.induction_on with
      | H b =>
        change unitPrimeHom A 2 a = (A.VnSixthCRT v).1 at ha
        change unitPrimeHom A 3 b = (A.VnSixthCRT v).2 at hb
        have h2 (q : Vn F A 2) : q ^ 2 = 1 := by
          ext p; exact powerQuotient_pow_eq_one _ _ _
        have h3 (q : Vn F A 3) : q ^ 3 = 1 := by
          ext p; exact powerQuotient_pow_eq_one _ _ _
        let c := a ^ 3 * b ^ 4
        have hc : QuotientGroup.mk' A.sixthPowers (A.diagonal c.val) = v := by
          apply A.VnSixthCRT.injective
          apply Prod.ext
          · change unitPrimeHom A 2 c = (A.VnSixthCRT v).1
            rw [map_mul, map_pow, map_pow, ha,
              show (unitPrimeHom A 2 b) ^ 4 = 1 by rw [show 4 = 2 * 2 from rfl, pow_mul, h2],
              mul_one, pow_succ, h2, one_mul]
          · change unitPrimeHom A 3 c = (A.VnSixthCRT v).2
            rw [map_mul, map_pow, map_pow, hb, h3, one_mul, pow_succ, h3, one_mul]
        rw [← hc]
        exact Subgroup.mem_map.mpr ⟨A.diagonal c.val,
          Subgroup.mem_map.mpr ⟨c.val, c.property, rfl⟩, rfl⟩

lemma subgroupProd_isCompl {G H : Type*} [CommGroup G] [CommGroup H]
    (E B : Subgroup G) (D C : Subgroup H) (hEB : IsCompl E B) (hDC : IsCompl D C) :
    IsCompl (E.prod D) (B.prod C) := by
  constructor
  · apply Subgroup.disjoint_def.mpr
    intro x hx hy
    exact Prod.ext (Subgroup.disjoint_def.mp hEB.disjoint hx.1 hy.1)
      (Subgroup.disjoint_def.mp hDC.disjoint hx.2 hy.2)
  · apply codisjoint_iff.mpr
    apply top_unique
    intro x _
    obtain ⟨a, ha, b, hb, hab⟩ := (Subgroup.mem_sup (s := E) (t := B) (x := x.1)).mp (by rw [hEB.sup_eq_top]; trivial)
    obtain ⟨c, hc, d, hd, hcd⟩ := (Subgroup.mem_sup (s := D) (t := C) (x := x.2)).mp (by rw [hDC.sup_eq_top]; trivial)
    exact Subgroup.mem_sup.mpr ⟨(a, c), ⟨ha, hc⟩, (b, d), ⟨hb, hd⟩, Prod.ext hab hcd⟩

lemma actualQuotientPairing_eq_H_S6 (A : SArithmeticData F) (x y : A.V) :
    actualQuotientPairing A x y = (A.H_S6 x y : Fˣ) := by
  induction x using QuotientGroup.induction_on with
  | H x =>
    induction y using QuotientGroup.induction_on with
    | H y => rfl

theorem actualComplement (A : SArithmeticData F)
    (hCl : Subsingleton (ClassGroup A.R)) :
    ∃ (H : A.V → A.V → Fˣ) (B : Subgroup A.V),
      (∀ x y : A.G, H (QuotientGroup.mk' A.sixthPowers x)
        (QuotientGroup.mk' A.sixthPowers y) = (A.H_S x y : Fˣ)) ∧
        A.IsSUnitIsotropicComplement H B := by
  obtain ⟨B₂, h₂, hi₂, _⟩ := actualPrimeComplement A hCl 2 (Or.inl rfl)
  obtain ⟨B₃, h₃, hi₃, _⟩ := actualPrimeComplement A hCl 3 (Or.inr rfl)
  let B := (B₂.prod B₃).comap A.VnSixthCRT.toMonoidHom
  have hc : IsCompl A.E B := by
    rw [E_eq_prime_product]
    exact A.VnSixthCRT.comapSubgroup.isCompl
      (subgroupProd_isCompl _ _ _ _ h₂ h₃)
  refine ⟨actualQuotientPairing A, B, actualQuotientPairing_mk A, hc, ?_, quotientUniqueMul_of_isCompl (G := A.V) A.E B hc⟩
  intro x hx y hy
  rw [actualQuotientPairing_eq_H_S6]
  have hpair := A.H_S6_coefficientCRT x y
  have h2 := hi₂ (A.VnSixthCRT x).1 hx.1 (A.VnSixthCRT y).1 hy.1
  have h3 := hi₃ (A.VnSixthCRT x).2 hx.2 (A.VnSixthCRT y).2 hy.2
  have hsym : hilbertRootsSixthCRT (A.H_S6 x y) = 1 := by
    rw [hpair, h2, h3]
    rfl
  have hh : A.H_S6 x y = 1 := hilbertRootsSixthCRT.injective (hsym.trans (map_one _).symm)
  exact congrArg Subtype.val hh

end
end DedekindZetaZeroFree.SArithmeticData.GaussCorrection

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Ideals.AllowedGenerators
section







open scoped NumberField nonZeroDivisors

noncomputable section

set_option maxHeartbeats 800000

namespace DedekindZetaZeroFree
namespace SArithmeticData

variable {F : Type} [Field F] [NumberField F]

def sClass (A : SArithmeticData F) : Fˣ →* A.V :=
  (QuotientGroup.mk' A.sixthPowers).comp A.diagonal

def IsAllowed (A : SArithmeticData F) (B : Subgroup A.V) (a : Fˣ) : Prop :=
  A.sClass a ∈ B

def IsAllowedGenerator (A : SArithmeticData F) (B : Subgroup A.V)
    (I : FractionalIdeal A.R⁰ F) (a : Fˣ) : Prop :=
  I = FractionalIdeal.spanSingleton A.R⁰ (a : F) ∧ A.IsAllowed B a

def sUnitSixthPowers (A : SArithmeticData F) : Subgroup Fˣ :=
  A.U.map (powMonoidHom 6)

private lemma mem_E_iff (A : SArithmeticData F) (v : A.V) :
    v ∈ A.E ↔ ∃ u : A.U, A.sClass (u : Fˣ) = v := by
  have hE : A.E = Subgroup.map A.sClass A.U := by
    show (A.U.map A.diagonal).map (QuotientGroup.mk' A.sixthPowers) = _
    rw [Subgroup.map_map]
    rfl
  rw [hE, Subgroup.mem_map]
  exact ⟨fun ⟨x, hx, hxe⟩ => ⟨⟨x, hx⟩, hxe⟩, fun ⟨u, hu⟩ => ⟨u.val, u.property, hu⟩⟩

private lemma spanSingleton_unit (A : SArithmeticData F) (u : A.U) :
    FractionalIdeal.spanSingleton A.R⁰ ((u : Fˣ) : F) = 1 := by
  have h : ((u : Fˣ) : F) = algebraMap A.R F ((A.unitEquiv u : A.Rˣ) : A.R) := rfl
  rw [h, ← FractionalIdeal.coeIdeal_span_singleton,
    Ideal.span_singleton_eq_top.mpr (Units.isUnit _), FractionalIdeal.coeIdeal_top]

theorem exists_allowed_generator_of_isUnit (A : SArithmeticData F)
    (hCl : Subsingleton (ClassGroup A.R)) (H : A.V → A.V → Fˣ)
    (B : Subgroup A.V) (hB : A.IsSUnitIsotropicComplement H B)
    (I : FractionalIdeal A.R⁰ F) (hI : IsUnit I) :
    ∃ a : Fˣ, A.IsAllowedGenerator B I a := by
  letI : Subsingleton (ClassGroup A.R) := hCl
  letI : Submodule.IsPrincipal (I : Submodule A.R F) :=
    ClassGroup.isPrincipal_coeSubmodule_of_isUnit I hI
  let x : F := Submodule.IsPrincipal.generator (I : Submodule A.R F)
  have hx : I = FractionalIdeal.spanSingleton A.R⁰ x :=
    FractionalIdeal.eq_spanSingleton_of_principal I
  have hx0 : x ≠ 0 := by
    intro hz
    apply hI.ne_zero
    simpa [hz] using hx
  let a₀ : Fˣ := Units.mk0 x hx0
  obtain ⟨p, hp, _⟩ := hB.2.2 (A.sClass a₀)
  obtain ⟨u, hu⟩ := (mem_E_iff A p.1.val).mp p.1.property
  refine ⟨a₀ * u.val⁻¹, ?_, ?_⟩
  · rw [Units.val_mul, Units.val_inv_eq_inv_val,
      ← FractionalIdeal.spanSingleton_mul_spanSingleton,
      ← FractionalIdeal.spanSingleton_inv, spanSingleton_unit A u, inv_one, mul_one]
    exact hx
  · change A.sClass (a₀ * u.val⁻¹) ∈ B
    rw [map_mul, map_inv, hu, ← hp]
    rw [mul_comm p.1.val p.2.val, mul_assoc, mul_inv_cancel, mul_one]
    exact p.2.property

theorem exists_allowed_generator (A : SArithmeticData F)
    (hCl : Subsingleton (ClassGroup A.R)) (H : A.V → A.V → Fˣ)
    (B : Subgroup A.V) (hB : A.IsSUnitIsotropicComplement H B)
    (I : FractionalIdeal A.R⁰ F) (hI : I ≠ 0) :
    ∃ a : Fˣ, A.IsAllowedGenerator B I a := by
  have hnum : I.num ≠ ⊥ := (FractionalIdeal.num_eq_zero_iff.not).mpr hI
  let E : A.Exterior := A.exteriorIdealEquiv.symm ⟨I.num, hnum⟩
  have hext : A.extendIdeal E = I.num := by
    rw [← A.exteriorIdealEquiv_apply]
    simp [E]
  have hO : IsUnit (E.val : FractionalIdeal (𝓞 F)⁰ F) := by
    exact isUnit_iff_ne_zero.mpr (FractionalIdeal.coeIdeal_ne_zero.mpr E.property.1)
  have hnumunit : IsUnit (I.num : FractionalIdeal A.R⁰ F) := by
    rw [← hext]
    change IsUnit ((Ideal.map (algebraMap (𝓞 F) A.R) E.val : Ideal A.R) : FractionalIdeal A.R⁰ F)
    rw [← FractionalIdeal.extendedHom_coeIdeal_eq_map (K := F) F A.R E.val]
    exact hO.map (FractionalIdeal.extendedHom F A.R)
  have hprod : IsUnit (FractionalIdeal.spanSingleton A.R⁰
      (algebraMap A.R F I.den) * I) := by
    rw [FractionalIdeal.den_mul_self_eq_num']
    exact hnumunit
  exact A.exists_allowed_generator_of_isUnit hCl H B hB I
    (isUnit_of_mul_isUnit_right hprod)

theorem allowed_generator_unique_mod_sixth (A : SArithmeticData F)
    (hCl : Subsingleton (ClassGroup A.R)) (H : A.V → A.V → Fˣ)
    (B : Subgroup A.V) (hB : A.IsSUnitIsotropicComplement H B)
    (I : FractionalIdeal A.R⁰ F) (a a' : Fˣ)
    (ha : A.IsAllowedGenerator B I a) (ha' : A.IsAllowedGenerator B I a') :
    a / a' ∈ A.sUnitSixthPowers := by
  have heq : FractionalIdeal.spanSingleton A.R⁰ (a' : F) =
      FractionalIdeal.spanSingleton A.R⁰ (a : F) := ha'.1.symm.trans ha.1
  obtain ⟨z, hz⟩ := FractionalIdeal.spanSingleton_eq_spanSingleton.mp heq
  let ε : A.U := A.unitEquiv.symm z
  have hzval : (ε.val : F) = ((z : A.R) : F) := by
    simp [ε, unitEquiv, Set.unitEquivUnitsInteger]
  have hratio : a / a' = ε.val := by
    apply Units.ext
    rw [Units.val_div_eq_div_val]
    rw [div_eq_iff a'.ne_zero, hzval]
    exact hz.symm
  have hE : A.sClass ε.val ∈ A.E := by
    exact ⟨A.diagonal ε.val, ⟨ε.val, ε.property, rfl⟩, rfl⟩
  have hmemB : A.sClass ε.val ∈ B := by
    rw [← hratio, map_div]
    exact B.div_mem ha.2 ha'.2
  have hc : A.sClass ε.val = 1 := by
    apply Subgroup.mem_bot.mp
    rw [← hB.1.disjoint.eq_bot]
    exact ⟨hE, hmemB⟩
  have hpow : A.diagonal ε.val ∈ A.sixthPowers :=
    (QuotientGroup.eq_one_iff _).mp hc
  obtain ⟨g, hg⟩ := hpow
  have hloc :
      (∀ w, ∃ b, b ^ 6 = (A.diagonal ε.val).1 w) ∧
      (∀ v, ∃ b, b ^ 6 = (A.diagonal ε.val).2 v) := by
    constructor
    · intro w
      exact ⟨g.1 w, congrArg (fun x : A.G => x.1 w) hg⟩
    · intro v
      exact ⟨g.2 v, congrArg (fun x : A.G => x.2 v) hg⟩
  obtain ⟨b, hb⟩ := A.local_power_injection F hCl 6 (by simp) ε hloc
  rw [hratio]
  exact ⟨b.val, b.property, congrArg Subtype.val hb⟩

theorem allowed_generator_mul (A : SArithmeticData F) (B : Subgroup A.V)
    (I J : FractionalIdeal A.R⁰ F) (a b : Fˣ)
    (ha : A.IsAllowedGenerator B I a) (hb : A.IsAllowedGenerator B J b) :
    A.IsAllowedGenerator B (I * J) (a * b) := by
  obtain ⟨hI, haB⟩ := ha
  obtain ⟨hJ, hbB⟩ := hb
  refine ⟨?_, ?_⟩
  · rw [hI, hJ, FractionalIdeal.spanSingleton_mul_spanSingleton, Units.val_mul]
  · rw [IsAllowed, map_mul]
    exact B.mul_mem haB hbB

theorem allowed_generator_integral (A : SArithmeticData F) (B : Subgroup A.V)
    (J : Ideal A.R) (a : Fˣ)
    (ha : A.IsAllowedGenerator B (J : FractionalIdeal A.R⁰ F) a) :
    ∃ r : A.R, r ≠ 0 ∧ (r : F) = (a : F) ∧ Ideal.span {r} = J := by
  have hm : (a : F) ∈ (J : FractionalIdeal A.R⁰ F) := by
    rw [ha.1]
    exact FractionalIdeal.mem_spanSingleton_self _ _
  obtain ⟨r, hr, heq⟩ := (FractionalIdeal.mem_coeIdeal A.R⁰).mp hm
  refine ⟨r, ?_, heq, ?_⟩
  · intro hz
    exact a.ne_zero (by simpa [hz] using heq.symm)
  · apply FractionalIdeal.coeIdeal_injective (K := F)
    change (Ideal.span {r} : FractionalIdeal A.R⁰ F) = (J : FractionalIdeal A.R⁰ F)
    rw [FractionalIdeal.coeIdeal_span_singleton, heq, ← ha.1]

theorem exists_allowed_integral_generator (A : SArithmeticData F)
    (hCl : Subsingleton (ClassGroup A.R)) (H : A.V → A.V → Fˣ)
    (B : Subgroup A.V) (hB : A.IsSUnitIsotropicComplement H B)
    (I : A.Exterior) :
    ∃ (r : A.R) (a : Fˣ), A.Generates I r ∧ (a : F) = (r : F) ∧
      A.IsAllowed B a := by
  have hne : (A.extendIdeal I : FractionalIdeal A.R⁰ F) ≠ 0 := by
    rw [FractionalIdeal.coeIdeal_ne_zero]
    exact A.extendIdeal_ne_zero I
  obtain ⟨a, ha⟩ :=
    A.exists_allowed_generator hCl H B hB (A.extendIdeal I : FractionalIdeal A.R⁰ F) hne
  obtain ⟨r, hr0, hra, hspan⟩ := A.allowed_generator_integral B (A.extendIdeal I) a ha
  exact ⟨r, a, ⟨hr0, hspan⟩, hra.symm, ha.2⟩

end SArithmeticData
end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Kummer.HilbertLagrangianProperties
section









open scoped NumberField Classical
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.ArithmeticContext
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
variable {F : Type} [Field F] [NumberField F]

private lemma selfOrth_of_split {G C : Type*} [CommGroup G] [CommGroup C]
    (P : G →* G →* C) (L M : Subgroup G)
    (hL : ∀ x ∈ L, ∀ y ∈ L, P x y = 1)
    (hM : ∀ x ∈ M, ∀ y ∈ M, P x y = 1)
    (hsplit : ∀ x : G, ∃ e : L, ∃ b : M, (e : G) * b = x)
    (hn : ∀ x : G, (∀ y, P y x = 1) → x = 1) :
    ∀ x : G, x ∈ L ↔ ∀ y ∈ L, P y x = 1 := by
  intro x
  constructor
  · intro hx y hy; exact hL y hy x hx
  · intro hx
    obtain ⟨e, b, rfl⟩ := hsplit x
    have hb (y : G) (hy : y ∈ L) : P y (b : G) = 1 := by
      have := hx y hy
      simpa only [map_mul, hL y hy e e.property, one_mul] using this
    have hb1 : (b : G) = 1 := hn b (by
      intro y
      obtain ⟨u, v, rfl⟩ := hsplit y
      change P ((u : G) * v) (b : G) = 1
      rw [map_mul, MonoidHom.mul_apply, hb u u.property, hM v v.property b b.property,
        one_mul])
    simpa [hb1] using e.property

private lemma primary_mem (A : SArithmeticData F) (ℓ : ℕ) (L : Subgroup A.V)
    (x : A.PrimarySpace ℓ) : x ∈ A.primarySubspace ℓ L ↔ x.val.toMul ∈ L := Iff.rfl

private lemma primary_pow (A : SArithmeticData F) (ℓ : ℕ) (x : A.PrimarySpace ℓ) :
    x.val.toMul ^ ℓ = 1 := by
  have hx : (ℓ : ℤ) • x.val = 0 := x.property
  change Additive.ofMul (x.val.toMul ^ (ℓ : ℤ)) = 0 at hx
  have h := congrArg Additive.toMul hx
  change x.val.toMul ^ (ℓ : ℤ) = 1 at h
  simpa only [zpow_natCast] using h

private lemma primary_mk (A : SArithmeticData F) (ℓ : ℕ) (x : A.V) (hx : x ^ ℓ = 1) :
    Additive.ofMul x ∈ A.PrimarySpace ℓ := by
  change (ℓ : ℤ) • Additive.ofMul x = 0
  change Additive.ofMul (x ^ (ℓ : ℤ)) = 0
  apply Additive.toMul.injective
  change x ^ (ℓ : ℤ) = 1
  simpa only [zpow_natCast] using hx

private lemma primary_selfOrth (A : SArithmeticData F) (P : A.V →* A.V →* Fˣ)
    (L : Subgroup A.V) (hL : A.IsSelfOrthogonal (fun x y => P x y) L)
    (ℓ k t : ℕ) (hk : k = 1 + t * ℓ) (h6 : 6 ∣ k * ℓ) :
    ∀ x : A.PrimarySpace ℓ, x ∈ A.primarySubspace ℓ L ↔
      ∀ y : A.PrimarySpace ℓ, y ∈ A.primarySubspace ℓ L → P y.val.toMul x.val.toMul = 1 := by
  intro x
  rw [primary_mem]
  constructor
  · intro hx y hy; exact (hL x.val.toMul).mp hx y.val.toMul ((primary_mem A ℓ L y).mp hy)
  · intro hx
    apply (hL x.val.toMul).mpr
    intro y hy
    have hyk : (y ^ k) ^ ℓ = 1 := by
      rw [← pow_mul]
      obtain ⟨d, hd⟩ := h6
      rw [hd, pow_mul, powerQuotient_pow_eq_one A.G 6 y, one_pow]
    let z : A.PrimarySpace ℓ := ⟨Additive.ofMul (y ^ k), primary_mk A ℓ _ hyk⟩
    have hz : z ∈ A.primarySubspace ℓ L := (primary_mem A ℓ L z).mpr (L.pow_mem hy k)
    have hzP : P y x.val.toMul ^ k = 1 := by
      have h := hx z hz
      change P (y ^ k) x.val.toMul = 1 at h
      simpa only [map_pow, MonoidHom.pow_apply] using h
    have hp : P y x.val.toMul ^ ℓ = 1 := by
      rw [← map_pow, primary_pow, map_one]
    rw [hk, pow_add, pow_one, Nat.mul_comm t ℓ, pow_mul, hp, one_pow, mul_one] at hzP
    exact hzP

private lemma primary_compl (A : SArithmeticData F) (L M : Subgroup A.V)
    (hc : IsCompl L M) (ℓ : ℕ)
    (hsplit : ∀ x : A.V, ∃ e : L, ∃ b : M, (e : A.V) * b = x) :
    IsCompl (A.primarySubspace ℓ L) (A.primarySubspace ℓ M) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro x hx hy
    apply Subtype.ext
    apply Additive.toMul.injective
    change x.val.toMul = 1
    exact Subgroup.disjoint_def.mp hc.disjoint
      ((primary_mem A ℓ L x).mp hx) ((primary_mem A ℓ M x).mp hy)
  · apply codisjoint_iff.mpr
    rw [Submodule.eq_top_iff']
    intro x
    obtain ⟨e, b, he⟩ := hsplit x.val.toMul
    have hp : (e : A.V) ^ ℓ * (b : A.V) ^ ℓ = 1 := by
      calc
        (e : A.V) ^ ℓ * (b : A.V) ^ ℓ = ((e : A.V) * (b : A.V)) ^ ℓ :=
          (mul_pow (e : A.V) (b : A.V) ℓ).symm
        _ = x.val.toMul ^ ℓ := congrArg (fun a : A.V => a ^ ℓ) he
        _ = 1 := primary_pow A ℓ x
    have hep : (e : A.V) ^ ℓ = 1 := by
      apply Subgroup.disjoint_def.mp hc.disjoint (L.pow_mem e.property ℓ)
      have heq : (e : A.V) ^ ℓ = ((b : A.V) ^ ℓ)⁻¹ := (eq_inv_iff_mul_eq_one).mpr hp
      rw [heq]
      exact M.inv_mem (M.pow_mem b.property ℓ)
    have hbp : (b : A.V) ^ ℓ = 1 := by
      rw [hep] at hp
      exact (one_mul ((b : A.V) ^ ℓ)).symm.trans hp
    let u : A.PrimarySpace ℓ := ⟨Additive.ofMul (e : A.V), primary_mk A ℓ _ hep⟩
    let v : A.PrimarySpace ℓ := ⟨Additive.ofMul (b : A.V), primary_mk A ℓ _ hbp⟩
    have huv : u + v = x := by
      apply Subtype.ext
      apply Additive.toMul.injective
      exact he
    rw [← huv]
    exact Submodule.add_mem_sup ((primary_mem A ℓ L u).mpr e.property)
      ((primary_mem A ℓ M v).mpr b.property)

theorem actual_hilbert_lagrangian_properties (A : SArithmeticData F)
    (hCl : Subsingleton (ClassGroup A.R))
    (H : A.V → A.V → Fˣ) (B : Subgroup A.V)
    (hActual : ∀ x y : A.G,
      H (QuotientGroup.mk' A.sixthPowers x) (QuotientGroup.mk' A.sixthPowers y) =
        (A.H_S x y : Fˣ))
    (hB : A.IsSUnitIsotropicComplement H B) :
    A.IsSelfOrthogonal H A.E ∧
      A.PrimaryLagrangianComplementSpec H B 2 ∧
      A.PrimaryLagrangianComplementSpec H B 3 := by
  let P : A.V →* A.V →* Fˣ :=
    { toFun := fun x => (rootsOfUnity 6 F).subtype.comp (A.H_S6 x)
      map_one' := by ext y; simp
      map_mul' := by intro x z; ext y; simp [map_mul, MonoidHom.mul_apply] }
  have hP (x y : A.V) : H x y = P x y := by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective A.sixthPowers x
    obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective A.sixthPowers y
    exact hActual a b
  have hswap (x y : A.V) : P x y = (P y x)⁻¹ := by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective A.sixthPowers x
    obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective A.sixthPowers y
    exact congrArg (fun z : rootsOfUnity 6 F => (z : Fˣ)) (A.H_S_skew a b)
  have hn (x : A.V) (hx : ∀ y, P y x = 1) : x = 1 := by
    apply A.H_S6_perfect.1
    apply MonoidHom.ext
    intro y
    apply Subtype.ext
    have hxy : P x y = 1 := by rw [hswap, hx, inv_one]
    change (A.H_S6 x y : Fˣ) = (A.H_S6 1 y : Fˣ)
    change (A.H_S6 x y : Fˣ) = 1 at hxy
    simpa only [map_one, MonoidHom.one_apply, OneMemClass.coe_one] using hxy
  have hE : ∀ x ∈ A.E, ∀ y ∈ A.E, P x y = 1 := by
    intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := Subgroup.mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := Subgroup.mem_map.mp hy
    obtain ⟨u, hu, rfl⟩ := Subgroup.mem_map.mp ha
    obtain ⟨v, hv, rfl⟩ := Subgroup.mem_map.mp hb
    exact congrArg (fun z : rootsOfUnity 6 F => (z : Fˣ)) (A.H_S_sunit_isotropy ⟨u, hu⟩ ⟨v, hv⟩)
  have hBi : ∀ x ∈ B, ∀ y ∈ B, P x y = 1 := by
    intro x hx y hy
    rw [← hP]
    exact hB.2.1 x hx y hy
  have hs : ∀ x : A.V, ∃ e : A.E, ∃ b : B, (e : A.V) * b = x := by
    intro x
    obtain ⟨p, hp, _⟩ := hB.2.2 x
    exact ⟨p.1, p.2, hp⟩
  have hs' : ∀ x : A.V, ∃ b : B, ∃ e : A.E, (b : A.V) * e = x := by
    intro x
    obtain ⟨e, b, hb⟩ := hs x
    refine ⟨b, e, ?_⟩
    calc
      (b : A.V) * (e : A.V) = (e : A.V) * (b : A.V) := mul_comm (b : A.V) (e : A.V)
      _ = x := hb
  have hEL : A.IsSelfOrthogonal (fun x y => P x y) A.E := by
    unfold SArithmeticData.IsSelfOrthogonal
    exact selfOrth_of_split (G := A.V) (C := Fˣ) P A.E B hE hBi hs hn
  have hBL : A.IsSelfOrthogonal (fun x y => P x y) B := by
    unfold SArithmeticData.IsSelfOrthogonal
    exact selfOrth_of_split (G := A.V) (C := Fˣ) P B A.E hBi hE hs' hn
  have hprim (ℓ k t : ℕ) (hk : k = 1 + t * ℓ) (h6 : 6 ∣ k * ℓ) :
      A.PrimaryLagrangianComplementSpec H B ℓ := by
    refine ⟨primary_compl A A.E B hB.1 ℓ hs, ?_, ?_⟩
    · simpa only [hP] using primary_selfOrth A P A.E hEL ℓ k t hk h6
    · simpa only [hP] using primary_selfOrth A P B hBL ℓ k t hk h6
  refine ⟨?_, hprim 2 3 1 (by decide) (by decide), hprim 3 4 1 (by decide) (by decide)⟩
  intro x
  simpa only [hP] using hEL x

end
end DedekindZetaZeroFree.ArithmeticContext

end

-- Begin source: DedekindZetaZeroFree.Adeles.Characters.FiniteOrderClassCharacters
section







section

open scoped NumberField Classical nonZeroDivisors
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.SArithmeticData.ClassCharacterSteps
noncomputable section
set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F]

private theorem finite_open (v : HeightOneSpectrum (𝓞 F)) :
    IsOpen ((powMonoidHom 6 : (v.adicCompletion F)ˣ →* (v.adicCompletion F)ˣ).range : Set (v.adicCompletion F)ˣ) := by
  letI : ValuativeRel (v.adicCompletion F) :=
    ClassFieldTheory.finitePlaceCompletionValuativeRel F v
  letI : IsNonarchimedeanLocalField (v.adicCompletion F) :=
    ClassFieldTheory.finitePlaceCompletionIsNonarchimedeanLocalField F v
  letI : CharZero (v.adicCompletion F) :=
    charZero_of_injective_algebraMap (algebraMap F (v.adicCompletion F)).injective
  have h6 : (6 : v.adicCompletion F) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (by decide : 6 ≠ 0)
  obtain ⟨E, hE⟩ :=
    LocalClassFieldTheory.exists_finiteGalois_normSubgroup_le_powMonoidHom_range
      (v.adicCompletion F) 6 h6
  letI := E.finiteDimensional
  letI := E.isGalois
  exact Subgroup.isOpen_mono hE
    (LocalClassFieldTheory.localNormSubgroup_isOpen (v.adicCompletion F)
      (E : IntermediateField (v.adicCompletion F) (SeparableClosure (v.adicCompletion F))))

theorem local_character_continuous (A : SArithmeticData F) (χ : A.G →* Circle)
    (hχ : ∀ y : A.G, χ y ^ 6 = 1) : Continuous χ := by
  let P : Set A.G := Set.univ ×ˢ
    Set.pi Set.univ (fun v : {v // v ∈ A.Sf} =>
      ((powMonoidHom 6 : (v.val.adicCompletion F)ˣ →* _).range : Set _))
  have hP : IsOpen P := isOpen_univ.prod
    (isOpen_set_pi Set.finite_univ (fun v _ => finite_open v.val))
  have h1 : (1 : A.G) ∈ P := by
    constructor
    · trivial
    · intro v _
      exact MonoidHom.mem_range.mpr ⟨1, by simp⟩
  have htriv : ∀ x ∈ P, χ x = 1 := by
    intro x hx
    have hinf : ∀ w, ∃ y : w.Completionˣ, y ^ 6 = x.1 w :=
      fun w => A.infinite_unit_isPower w 6 (Or.inr (Or.inr rfl)) (x.1 w)
    have hfin : ∀ v : {v // v ∈ A.Sf}, ∃ y : (v.val.adicCompletion F)ˣ,
        y ^ 6 = x.2 v := by
      intro v
      exact MonoidHom.mem_range.mp (hx.2 v (Set.mem_univ v))
    choose yi hyi using hinf
    choose yf hyf using hfin
    let y : A.G := (yi, yf)
    have hy : y ^ 6 = x := by
      apply Prod.ext <;> funext v
      · exact hyi v
      · exact hyf v
    rw [← hy, map_pow, hχ]
  apply continuous_of_continuousAt_one χ
  have heq : (χ : A.G → Circle) =ᶠ[nhds 1] (fun _ => 1) :=
    Filter.eventually_of_mem (hP.mem_nhds h1) htriv
  exact (continuousAt_const.congr_of_eventuallyEq heq)

end
end DedekindZetaZeroFree.SArithmeticData.ClassCharacterSteps

end

section

open scoped NumberField Classical nonZeroDivisors
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.SArithmeticData.ClassCharacterSteps
noncomputable section
set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F]

def sRestriction (A : SArithmeticData F) : NumberField.IdeleGroup (𝓞 F) F →* A.G :=
  (MonoidHom.pi fun w : InfinitePlace F =>
    Units.map ((Pi.evalRingHom (fun w : InfinitePlace F => w.Completion) w).toMonoidHom.comp
      (RingHom.fst (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F)).toMonoidHom)).prod
  (MonoidHom.pi fun v : {v // v ∈ A.Sf} =>
    Units.map (({ toFun := fun x : FiniteAdeleRing (𝓞 F) F => x v.val
                  map_one' := rfl
                  map_mul' := fun _ _ => rfl } :
        FiniteAdeleRing (𝓞 F) F →* v.val.adicCompletion F).comp
      (RingHom.snd (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F)).toMonoidHom))

def exteriorIdealMap (A : SArithmeticData F) :
    NumberField.IdeleGroup (𝓞 F) F →* (FractionalIdeal A.R⁰ F)ˣ :=
  (Units.map (FractionalIdeal.extendedHom (K := F) F A.R).toMonoidHom).comp
    (FiniteIdeleGroup.fractionalIdeal.comp
      ((MonoidHom.snd (_root_.InfiniteIdeleGroup F) (_root_.FiniteIdeleGroup F)).comp
        (_root_.IdeleGroup.equivAdeleRingUnits (K := F)).symm.toMonoidHom))

def rawCharacter (A : SArithmeticData F) (χ : A.G →* Circle)
    (κ : (FractionalIdeal A.R⁰ F)ˣ →* Circle) :
    NumberField.IdeleGroup (𝓞 F) F →* Circle where
  toFun x := κ (exteriorIdealMap A x) * (χ (sRestriction A x))⁻¹
  map_one' := by simp
  map_mul' x y := by
    simp only [map_mul, mul_inv_rev]
    ac_rfl

def principalIdealMap (A : SArithmeticData F) : Fˣ →* (FractionalIdeal A.R⁰ F)ˣ :=
  Units.map ({ toFun := FractionalIdeal.spanSingleton A.R⁰
               map_one' := FractionalIdeal.spanSingleton_one
               map_mul' := fun x y => (FractionalIdeal.spanSingleton_mul_spanSingleton _ _).symm }
    : F →* FractionalIdeal A.R⁰ F)

theorem glue_on_idele_classes (A : SArithmeticData F) (χ : A.G →* Circle)
    (κ : (FractionalIdeal A.R⁰ F)ˣ →* Circle)
    (hprincipal : ∀ a : Fˣ, κ (principalIdealMap A a) = χ (A.diagonal a))
    (n : ℕ) (hχ : ∀ y : A.G, χ y ^ n = 1)
    (hκ : ∀ I : (FractionalIdeal A.R⁰ F)ˣ, κ I ^ n = 1) :
    ∃ Φ : NumberField.IdeleClassGroup (𝓞 F) F →* Circle,
      (∀ x : NumberField.IdeleGroup (𝓞 F) F,
        Φ (QuotientGroup.mk x) = rawCharacter A χ κ x) ∧
      (∀ z : NumberField.IdeleClassGroup (𝓞 F) F, Φ z ^ n = 1) := by
  have hs (a : Fˣ) :
      sRestriction A (NumberField.IdeleGroup.unitEmbedding (𝓞 F) F a) = A.diagonal a := by
    ext <;> rfl
  have hi (a : Fˣ) :
      exteriorIdealMap A (NumberField.IdeleGroup.unitEmbedding (𝓞 F) F a) =
        principalIdealMap A a := by
    change Units.map (FractionalIdeal.extendedHom (K := F) F A.R).toMonoidHom
      (_root_.IdeleGroup.fractionalIdeal (_root_.IdeleGroup.principalIdele F a)) = _
    rw [_root_.IdeleGroup.fractionalIdeal_principalIdele]
    apply Units.ext
    simp only [Units.coe_map, MonoidHom.coe_coe, coe_toPrincipalIdeal]
    change (FractionalIdeal.extendedHom F A.R)
      (FractionalIdeal.spanSingleton (𝓞 F)⁰ (a : F)) =
        FractionalIdeal.spanSingleton A.R⁰ (a : F)
    rw [FractionalIdeal.extendedHom_spanSingleton (A := 𝓞 F) (K := F) F A.R]
    congr 1
    have hm : (IsFractionRing.map (K := F) (L := F)
        (FaithfulSMul.algebraMap_injective (𝓞 F) A.R)) = RingHom.id F := by
      apply IsLocalization.ringHom_ext (𝓞 F)⁰
      ext x
      simp only [RingHom.comp_apply, RingHom.id_apply, IsFractionRing.map,
        IsLocalization.map_eq]
      exact (IsScalarTower.algebraMap_apply (𝓞 F) A.R F x).symm
    rw [hm]
    rfl
  have hker : NumberField.IdeleGroup.principalSubgroup (𝓞 F) F ≤
      (rawCharacter A χ κ).ker := by
    rintro x ⟨a, rfl⟩
    change κ (exteriorIdealMap A _) * (χ (sRestriction A _))⁻¹ = 1
    rw [hi, hs, hprincipal]
    exact mul_inv_cancel _
  refine ⟨QuotientGroup.lift _ (rawCharacter A χ κ) hker, ?_, ?_⟩
  · intro x
    rfl
  · intro z
    induction z using Quotient.inductionOn with
    | h x =>
      change (κ (exteriorIdealMap A x) * (χ (sRestriction A x))⁻¹) ^ n = 1
      rw [mul_pow, inv_pow, hκ, hχ]
      simp

end
end DedekindZetaZeroFree.SArithmeticData.ClassCharacterSteps

end

section

open scoped NumberField Classical nonZeroDivisors Topology
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.SArithmeticData.ClassCharacterSteps
noncomputable section
set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F]

private theorem finite_char_cont (A : SArithmeticData F)
    (κ : (FractionalIdeal A.R⁰ F)ˣ →* Circle) :
    Continuous ((κ.comp (Units.map (FractionalIdeal.extendedHom (K := F) F A.R).toMonoidHom)).comp
      (FiniteIdeleGroup.fractionalIdeal (K := F))) := by
  let f := (κ.comp (Units.map (FractionalIdeal.extendedHom (K := F) F A.R).toMonoidHom)).comp
      (FiniteIdeleGroup.fractionalIdeal (K := F))
  apply continuous_of_continuousAt_one f
  have hopen : IsOpen (FiniteIdeleGroup.integralSubgroup (K := F) : Set (FiniteIdeleGroup F)) :=
    RestrictedProduct.isOpen_forall_mem (_root_.isOpen_finiteLocalUnits F)
  have heq : (fun x : FiniteIdeleGroup F => f x) =ᶠ[𝓝 1] (fun _ => (1 : Circle)) := by
    filter_upwards [hopen.mem_nhds (FiniteIdeleGroup.integralSubgroup.one_mem)] with x hx
    have hi : FiniteIdeleGroup.fractionalIdeal x = 1 := by
      exact MonoidHom.mem_ker.mp (by rwa [FiniteIdeleGroup.fractionalIdeal_ker])
    change κ (Units.map (FractionalIdeal.extendedHom (K := F) F A.R).toMonoidHom
      (FiniteIdeleGroup.fractionalIdeal x)) = 1
    simp [hi]
  exact continuousAt_const.congr_of_eventuallyEq heq

private theorem sRestr_cont (A : SArithmeticData F) : Continuous (sRestriction A) := by
  apply Continuous.prodMk
  · apply continuous_pi
    intro w
    apply Continuous.units_map
    exact (continuous_apply w).comp continuous_fst
  · apply continuous_pi
    intro v
    apply Continuous.units_map
    exact (RestrictedProduct.continuous_eval v.val).comp continuous_snd

theorem glued_character_continuous (A : SArithmeticData F) (χ : A.G →* Circle)
    (κ : (FractionalIdeal A.R⁰ F)ˣ →* Circle)
    (Φ : NumberField.IdeleClassGroup (𝓞 F) F →* Circle)
    (heval : ∀ x : NumberField.IdeleGroup (𝓞 F) F,
      Φ (QuotientGroup.mk x) = rawCharacter A χ κ x)
    (hχ : Continuous χ) : Continuous Φ := by
  apply (QuotientGroup.isQuotientMap_mk
    (NumberField.IdeleGroup.principalSubgroup (𝓞 F) F)).continuous_iff.mpr
  have hext : Continuous (fun x : NumberField.IdeleGroup (𝓞 F) F =>
      κ (exteriorIdealMap A x)) := by
    exact ((finite_char_cont A κ).comp continuous_snd).comp
      (_root_.IdeleGroup.equivAdeleRingUnitsContinuousMulEquiv F).symm.continuous
  have hraw : Continuous (rawCharacter A χ κ) :=
    hext.mul (hχ.comp (sRestr_cont A)).inv
  exact hraw.congr (fun x => (heval x).symm)

end
end DedekindZetaZeroFree.SArithmeticData.ClassCharacterSteps

end

section

open scoped NumberField Classical nonZeroDivisors
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.SArithmeticData.ClassCharacterSteps
noncomputable section
set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F]

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
private theorem inv_prime_integer (A : SArithmeticData F) (v : HeightOneSpectrum (𝓞 F))
    (hv : v ∈ A.Sf) {x : F} (hx : x ∈ (v.asIdeal : FractionalIdeal (𝓞 F)⁰ F)⁻¹) :
    x ∈ A.R := by
  intro w hw
  have hne : v ≠ w := by intro h; subst w; exact hw hv
  have hnotle : ¬ v.asIdeal ≤ w.asIdeal := by
    intro h
    exact hne (HeightOneSpectrum.ext ((v.isMaximal.eq_of_le w.isPrime.ne_top h)))
  obtain ⟨r, hr, hwr⟩ := Set.not_subset.mp hnotle
  have hm := (FractionalIdeal.mem_inv_iff (FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot)).mp hx
    (algebraMap (𝓞 F) F r) ((FractionalIdeal.mem_coeIdeal _).mpr ⟨r, hr, rfl⟩)
  obtain ⟨a, ha⟩ := (FractionalIdeal.mem_one_iff _).mp hm
  have hh := w.valuation_le_one (K := F) a
  change (w.valuation F) (algebraMap (𝓞 F) F a) ≤ 1 at hh
  rw [ha, map_mul, (w.valuation_eq_one_iff_notMem (K := F)).mpr hwr, mul_one] at hh
  exact hh

private theorem ext_prime (A : SArithmeticData F) (v : HeightOneSpectrum (𝓞 F))
    (hv : v ∈ A.Sf) :
    (Units.map (FractionalIdeal.extendedHom (K := F) F A.R).toMonoidHom)
      (FractionalIdealGroup.prime v) = 1 := by
  let E := FractionalIdeal.extendedHom (A := 𝓞 F) (K := F) F A.R
  have hi : E ((v.asIdeal : FractionalIdeal (𝓞 F)⁰ F)⁻¹) ≤ 1 := by
    change Submodule.span A.R _ ≤ (1 : FractionalIdeal A.R⁰ F).val
    rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    have hxR := inv_prime_integer A v hv hx
    apply (FractionalIdeal.mem_one_iff _).mpr
    refine ⟨⟨x, hxR⟩, ?_⟩
    have hm : (𝓞 F)⁰ ≤ Submonoid.comap (algebraMap (𝓞 F) A.R) A.R⁰ :=
      nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
        (FaithfulSMul.algebraMap_injective (𝓞 F) A.R)
    have hid : IsLocalization.map F (algebraMap (𝓞 F) A.R) hm = RingHom.id F :=
      IsLocalization.map_unique (M := (𝓞 F)⁰) (S := F) (T := A.R⁰) hm (RingHom.id F)
        (fun r => rfl)
    rw [hid]
    rfl
  apply Units.ext
  change E (v.asIdeal : FractionalIdeal (𝓞 F)⁰ F) = 1
  apply le_antisymm
  · exact FractionalIdeal.extended_le_one_of_le_one F _ _ FractionalIdeal.coeIdeal_le_one
  · have hh := mul_le_mul_of_nonneg_left hi (show (0 : FractionalIdeal A.R⁰ F) ≤ E (v.asIdeal : FractionalIdeal (𝓞 F)⁰ F) from bot_le)
    simpa only [← map_mul, FractionalIdeal.coe_ideal_mul_inv v.asIdeal v.ne_bot, map_one, mul_one] using hh

private theorem finite_component_val (x : NumberField.IdeleGroup (𝓞 F) F)
    (v : HeightOneSpectrum (𝓞 F)) :
    ((((_root_.IdeleGroup.equivAdeleRingUnits (K := F)).symm x).2 v) : v.adicCompletion F) =
      (x : NumberField.AdeleRing (𝓞 F) F).2 v := by
  rfl

private theorem ext_supported (A : SArithmeticData F) (x : NumberField.IdeleGroup (𝓞 F) F)
    (hx : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ A.Sf →
      Valued.v ((x : NumberField.AdeleRing (𝓞 F) F).2 v) = 1) : exteriorIdealMap A x = 1 := by
  let a := ((_root_.IdeleGroup.equivAdeleRingUnits (K := F)).symm x).2
  change (Units.map (FractionalIdeal.extendedHom (K := F) F A.R).toMonoidHom)
    (FiniteIdeleGroup.fractionalIdeal a) = 1
  change (Units.map (FractionalIdeal.extendedHom (K := F) F A.R).toMonoidHom)
    ((FiniteIdeleGroup.valuationVector a).toAdd.prod fun v n => FractionalIdealGroup.prime v ^ n) = 1
  rw [Finsupp.prod, map_prod]
  apply Finset.prod_eq_one
  intro v hv
  by_cases hvs : v ∈ A.Sf
  · rw [map_zpow, ext_prime A v hvs, one_zpow]
  · have ho : (FiniteIdeleGroup.valuationVector a).toAdd v = 0 := by
      change -WithZero.log (Valued.v (a v : v.adicCompletion F)) = 0
      rw [finite_component_val x v, hx v hvs]
      rfl
    simp [ho]

private theorem adic_val (v u : HeightOneSpectrum (𝓞 F)) (z : (v.adicCompletion F)ˣ) :
    ((NumberField.IdeleGroup.ofAdicCompletion (𝓞 F) F v z : NumberField.AdeleRing (𝓞 F) F).2 u) = Pi.mulSingle v (z : v.adicCompletion F) u := by
  change ((Units.map (NumberField.AdeleRing.ofAdicCompletion (𝓞 F) F v)) z : NumberField.AdeleRing (𝓞 F) F).2 u = _
  rw [Units.coe_map]
  rfl
private theorem inf_finite_val (w : InfinitePlace F) (z : w.Completionˣ) (v : HeightOneSpectrum (𝓞 F)) :
    ((NumberField.IdeleGroup.ofCompletion (𝓞 F) F w z : NumberField.AdeleRing (𝓞 F) F).2 v) = 1 := rfl
private theorem ext_inf (A : SArithmeticData F) (w : InfinitePlace F) (z : w.Completionˣ) :
    exteriorIdealMap A (NumberField.IdeleGroup.ofCompletion (𝓞 F) F w z) = 1 := by
  apply ext_supported A
  intro v hv
  rw [inf_finite_val, map_one]
private theorem ext_fin (A : SArithmeticData F) (v : HeightOneSpectrum (𝓞 F)) (z : (v.adicCompletion F)ˣ)
    (hz : v ∈ A.Sf ∨ Valued.v (z : v.adicCompletion F) = 1) :
    exteriorIdealMap A (NumberField.IdeleGroup.ofAdicCompletion (𝓞 F) F v z) = 1 := by
  apply ext_supported A
  intro u hu
  rw [adic_val]
  by_cases h : u = v
  · subst u
    rw [Pi.mulSingle_eq_same]
    exact hz.resolve_left hu
  · rw [Pi.mulSingle_eq_of_ne h, map_one]

private theorem sr_inf_val (A : SArithmeticData F) (x : NumberField.IdeleGroup (𝓞 F) F)
    (w : InfinitePlace F) : ((sRestriction A x).1 w : w.Completion) = (x : NumberField.AdeleRing (𝓞 F) F).1 w := rfl
private theorem sr_fin_val (A : SArithmeticData F) (x : NumberField.IdeleGroup (𝓞 F) F)
    (v : {v // v ∈ A.Sf}) : ((sRestriction A x).2 v : v.val.adicCompletion F) = (x : NumberField.AdeleRing (𝓞 F) F).2 v.val := rfl

private theorem sr_inf (A : SArithmeticData F) (w : InfinitePlace F) (z : w.Completionˣ) :
    sRestriction A (NumberField.IdeleGroup.ofCompletion (𝓞 F) F w z) = (Pi.mulSingle w z, 1) := by
  apply Prod.ext
  · funext u
    apply Units.ext
    rw [sr_inf_val]
    change ((Units.map (NumberField.AdeleRing.ofCompletion (𝓞 F) F w)) z : NumberField.AdeleRing (𝓞 F) F).1 u = ((Pi.mulSingle (M := fun w : InfinitePlace F => w.Completionˣ) w z u) : u.Completion)
    rw [Units.coe_map]
    change Pi.mulSingle w (z : w.Completion) u = ((Pi.mulSingle (M := fun w : InfinitePlace F => w.Completionˣ) w z u) : u.Completion)
    by_cases h : w = u
    · subst u; simp
    · simp [Pi.mulSingle_eq_of_ne (Ne.symm h)]
  · funext v
    apply Units.ext
    rw [sr_fin_val]
    rfl
private theorem sr_fin (A : SArithmeticData F) (v : {v // v ∈ A.Sf}) (z : (v.val.adicCompletion F)ˣ) :
    sRestriction A (NumberField.IdeleGroup.ofAdicCompletion (𝓞 F) F v.val z) = (1, Pi.mulSingle v z) := by
  apply Prod.ext
  · funext u
    apply Units.ext
    rw [sr_inf_val]
    rfl
  · funext u
    apply Units.ext
    rw [sr_fin_val]
    change ((Units.map (NumberField.AdeleRing.ofAdicCompletion (𝓞 F) F v.val)) z : NumberField.AdeleRing (𝓞 F) F).2 u.val = ((Pi.mulSingle (M := fun v : {v // v ∈ A.Sf} => (v.val.adicCompletion F)ˣ) v z u) : u.val.adicCompletion F)
    rw [Units.coe_map]
    change (RestrictedProduct.mulSingle (fun w => w.adicCompletionIntegers F) v.val (z : v.val.adicCompletion F)) u.val = ((Pi.mulSingle (M := fun v : {v // v ∈ A.Sf} => (v.val.adicCompletion F)ˣ) v z u) : u.val.adicCompletion F)
    by_cases h : v = u
    · subst u; simp
    · have h' : v.val ≠ u.val := fun e => h (Subtype.ext e)
      simp [Pi.mulSingle_eq_of_ne (Ne.symm h), RestrictedProduct.coe_mulSingle_apply, Pi.mulSingle_eq_of_ne (Ne.symm h')]
private theorem sr_product (A : SArithmeticData F) (y : A.G) :
    sRestriction A ((∏ w : InfinitePlace F, NumberField.IdeleGroup.ofCompletion (𝓞 F) F w (y.1 w)) *
      (∏ v : {v // v ∈ A.Sf}, NumberField.IdeleGroup.ofAdicCompletion (𝓞 F) F v.val (y.2 v))) = y := by
  simp only [map_mul, map_prod, sr_inf, sr_fin]
  apply Prod.ext <;> simp only [Prod.fst_mul, Prod.snd_mul, Prod.fst_prod, Prod.snd_prod, Finset.attach_eq_univ,
    Finset.prod_const_one, mul_one, one_mul, Finset.univ_prod_mulSingle]
private theorem sr_outside (A : SArithmeticData F) (v : HeightOneSpectrum (𝓞 F)) (hv : v ∉ A.Sf)
    (z : (v.adicCompletion F)ˣ) : sRestriction A (NumberField.IdeleGroup.ofAdicCompletion (𝓞 F) F v z) = 1 := by
  apply Prod.ext
  · funext w
    apply Units.ext
    rw [sr_inf_val]
    rfl
  · funext u
    apply Units.ext
    rw [sr_fin_val, adic_val]
    have h : u.val ≠ v := fun e => hv (e ▸ u.property)
    exact Pi.mulSingle_eq_of_ne h _

theorem glued_character_local_components (A : SArithmeticData F) (χ : A.G →* Circle)
    (κ : (FractionalIdeal A.R⁰ F)ˣ →* Circle)
    (Φ : NumberField.IdeleClassGroup (𝓞 F) F →* Circle)
    (heval : ∀ x : NumberField.IdeleGroup (𝓞 F) F,
      Φ (QuotientGroup.mk x) = rawCharacter A χ κ x) :
    (∀ y : A.G,
      (∏ w : InfinitePlace F,
        (Φ (NumberField.IdeleClassGroup.ofCompletion (𝓞 F) F w (y.1 w)))⁻¹) *
      (∏ v : {v // v ∈ A.Sf},
        (Φ (NumberField.IdeleClassGroup.ofAdicCompletion (𝓞 F) F v.val (y.2 v)))⁻¹) = χ y) ∧
    (∀ (v : HeightOneSpectrum (𝓞 F)), v ∉ A.Sf →
      ∀ x : (v.adicCompletion F)ˣ, Valued.v (x : v.adicCompletion F) = 1 →
        Φ (NumberField.IdeleClassGroup.ofAdicCompletion (𝓞 F) F v x) = 1) := by
  constructor
  · intro y
    let x : NumberField.IdeleGroup (𝓞 F) F :=
      (∏ w : InfinitePlace F, NumberField.IdeleGroup.ofCompletion (𝓞 F) F w (y.1 w)) *
      (∏ v : {v // v ∈ A.Sf}, NumberField.IdeleGroup.ofAdicCompletion (𝓞 F) F v.val (y.2 v))
    have hs : sRestriction A x = y := sr_product A y
    have he : exteriorIdealMap A x = 1 := by
      simp only [x, map_mul, map_prod, ext_inf]
      simp only [ext_fin A _ _ (Or.inl (Subtype.property _)), Finset.prod_const_one, mul_one]
    have hh := heval x
    have hf : Φ (QuotientGroup.mk x) = (χ y)⁻¹ := by
      change Φ (QuotientGroup.mk x) = κ (exteriorIdealMap A x) * (χ (sRestriction A x))⁻¹ at hh
      simpa only [he, map_one, hs, one_mul] using hh
    have hi := congrArg Inv.inv hf
    rw [inv_inv] at hi
    rw [← hi]
    change _ = (Φ ((QuotientGroup.mk' (NumberField.IdeleGroup.principalSubgroup (𝓞 F) F)) x))⁻¹
    simp only [x, map_mul, map_prod, Finset.prod_inv_distrib, mul_inv_rev,
      NumberField.IdeleClassGroup.ofCompletion, NumberField.IdeleClassGroup.ofAdicCompletion,
      MonoidHom.comp_apply]
    exact mul_comm _ _
  · intro v hv x hx
    change Φ (QuotientGroup.mk (NumberField.IdeleGroup.ofAdicCompletion (𝓞 F) F v x)) = 1
    rw [heval]
    change κ (exteriorIdealMap A (NumberField.IdeleGroup.ofAdicCompletion (𝓞 F) F v x)) *
      (χ (sRestriction A (NumberField.IdeleGroup.ofAdicCompletion (𝓞 F) F v x)))⁻¹ = 1
    rw [ext_fin A v x (Or.inr hx), sr_outside A v hv x]
    simp

end
end DedekindZetaZeroFree.SArithmeticData.ClassCharacterSteps

end

section

open scoped NumberField Classical nonZeroDivisors
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.SArithmeticData.ClassCharacterSteps
noncomputable section
set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F]

theorem exterior_representative_maps (A : SArithmeticData F) (I : A.Exterior)
    (x : NumberField.IdeleGroup (𝓞 F) F)
    (hw : ∀ w : InfinitePlace F, x.val.1 w = 1)
    (hs : ∀ v : HeightOneSpectrum (𝓞 F), v ∈ A.Sf → x.val.2 v = 1)
    (hv : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ A.Sf →
      Valued.v (x.val.2 v) =
        (((Multiplicative.ofAdd (-(idealPrimeExponent v.asIdeal I.val : ℤ))) :
          Multiplicative ℤ) : WithZero (Multiplicative ℤ))) :
    sRestriction A x = 1 ∧
    exteriorIdealMap A x =
      Units.map (FractionalIdeal.extendedHom (K := F) F A.R).toMonoidHom
        (Units.mk0 (I.val : FractionalIdeal (𝓞 F)⁰ F)
          (FractionalIdeal.coeIdeal_ne_zero.mpr I.property.1)) := by
  have hr : sRestriction A x = 1 := by
    apply Prod.ext
    · funext w
      apply Units.ext
      exact hw w
    · funext v
      apply Units.ext
      exact hs v.val v.property
  have hi : FiniteIdeleGroup.fractionalIdeal
      (((_root_.IdeleGroup.equivAdeleRingUnits (K := F)).symm x).2) =
      Units.mk0 (I.val : FractionalIdeal (𝓞 F)⁰ F)
        (FractionalIdeal.coeIdeal_ne_zero.mpr I.property.1) := by
    apply FractionalIdealGroup.ext_count
    intro v
    rw [show FractionalIdeal.count F v
        ((FiniteIdeleGroup.fractionalIdeal
          (((_root_.IdeleGroup.equivAdeleRingUnits (K := F)).symm x).2) : FractionalIdealGroup F) :
            FractionalIdeal (𝓞 F)⁰ F) =
        (FiniteIdeleGroup.localOrder v
          (((_root_.IdeleGroup.equivAdeleRingUnits (K := F)).symm x).2 v)).toAdd from by
          change FractionalIdeal.count F v
            ((FractionalIdealGroup.factorization (FiniteIdeleGroup.valuationVector
              (((_root_.IdeleGroup.equivAdeleRingUnits (K := F)).symm x).2)) : FractionalIdealGroup F) :
                FractionalIdeal (𝓞 F)⁰ F) = _
          rw [FractionalIdealGroup.count_factorization]
          rfl]
    rw [show FractionalIdeal.count F v
        ((Units.mk0 (I.val : FractionalIdeal (𝓞 F)⁰ F)
            (FractionalIdeal.coeIdeal_ne_zero.mpr I.property.1) : FractionalIdealGroup F) :
          FractionalIdeal (𝓞 F)⁰ F) = (idealPrimeExponent v.asIdeal I.val : ℤ) from by
            exact (show FractionalIdeal.count F v (I.val : FractionalIdeal (𝓞 F)⁰ F) = _ from by
              rw [FractionalIdeal.count_coe F v I.property.1]
              unfold idealPrimeExponent
              congr 1
              rw [Associates.factors_mk _ I.property.1,
                Associates.count_some (Associates.irreducible_mk.mpr v.irreducible),
                ← Multiset.count_map_eq_count' _ _ Subtype.val_injective,
                Associates.map_subtype_coe_factors',
                UniqueFactorizationMonoid.factors_eq_normalizedFactors,
                ← Multiset.count_map_eq_count' _ _ (Associates.mk_injective (M := Ideal (𝓞 F)))])]
    rw [FiniteIdeleGroup.localOrder_apply]
    by_cases h : v ∈ A.Sf
    · have hi : I.val ⊔ v.asIdeal = ⊤ := (A.exterior_iff ⟨I.val, I.property.1⟩).mp I.property.2 v h
      have hz : idealPrimeExponent v.asIdeal I.val = 0 := by
        unfold idealPrimeExponent
        apply Multiset.count_eq_zero.mpr
        intro hp
        have hd : v.asIdeal ∣ I.val := (UniqueFactorizationMonoid.mem_normalizedFactors_iff I.property.1).mp hp |>.2
        have hle : I.val ≤ v.asIdeal := Ideal.le_of_dvd hd
        have hh : v.asIdeal = ⊤ := by simpa [sup_eq_right.mpr hle] using hi
        exact v.isPrime.ne_top hh
      rw [hz]
      have hx : (((_root_.IdeleGroup.equivAdeleRingUnits (K := F)).symm x).2 v).val = 1 := by
        simpa only [show (((_root_.IdeleGroup.equivAdeleRingUnits (K := F)).symm x).2 v).val = x.val.2 v from rfl] using hs v h
      simp [hx]
    · have hx : (((_root_.IdeleGroup.equivAdeleRingUnits (K := F)).symm x).2 v).val = x.val.2 v := rfl
      rw [hx, hv v h]
      change -(-(idealPrimeExponent v.asIdeal I.val : ℤ)) = _
      exact neg_neg _
  constructor
  · exact hr
  · exact congrArg (Units.map (FractionalIdeal.extendedHom (K := F) F A.R).toMonoidHom) hi

end
end DedekindZetaZeroFree.SArithmeticData.ClassCharacterSteps

end

section

open scoped NumberField Classical nonZeroDivisors
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.SArithmeticData

noncomputable section
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F]

abbrev ArithmeticIdeleClasses (A : SArithmeticData F) :=
  NumberField.IdeleClassGroup (𝓞 F) F

def IdeleCharacterHasFiniteOrder (A : SArithmeticData F)
    (Φ : A.ArithmeticIdeleClasses →* Circle) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∀ x : A.ArithmeticIdeleClasses, Φ x ^ n = 1

def ideleInfiniteComponent (A : SArithmeticData F)
    (Φ : A.ArithmeticIdeleClasses →* Circle) (w : InfinitePlace F) :
    w.Completionˣ →* Circle :=
  Φ.comp (NumberField.IdeleClassGroup.ofCompletion (𝓞 F) F w)

def ideleFiniteComponent (A : SArithmeticData F)
    (Φ : A.ArithmeticIdeleClasses →* Circle) (v : HeightOneSpectrum (𝓞 F)) :
    (v.adicCompletion F)ˣ →* Circle :=
  Φ.comp (NumberField.IdeleClassGroup.ofAdicCompletion (𝓞 F) F v)

def IdeleCharacterUnramifiedOutside (A : SArithmeticData F)
    (Φ : A.ArithmeticIdeleClasses →* Circle) : Prop :=
  ∀ (v : HeightOneSpectrum (𝓞 F)), v ∉ A.Sf →
    ∀ x : (v.adicCompletion F)ˣ,
      Valued.v (x : v.adicCompletion F) = 1 → A.ideleFiniteComponent Φ v x = 1

def ideleSInverseProduct (A : SArithmeticData F)
    (Φ : A.ArithmeticIdeleClasses →* Circle) (y : A.G) : Circle :=
  (∏ w : InfinitePlace F, (A.ideleInfiniteComponent Φ w (y.1 w))⁻¹) *
    ∏ v : {v // v ∈ A.Sf}, (A.ideleFiniteComponent Φ v.val (y.2 v))⁻¹

def RepresentsExteriorIdeal (A : SArithmeticData F) (I : A.Exterior)
    (x : NumberField.IdeleGroup (𝓞 F) F) : Prop :=
  (∀ w : InfinitePlace F, x.val.1 w = 1) ∧
  (∀ v : HeightOneSpectrum (𝓞 F), v ∈ A.Sf → x.val.2 v = 1) ∧
  (∀ v : HeightOneSpectrum (𝓞 F), v ∉ A.Sf →
    Valued.v (x.val.2 v) =
      (((Multiplicative.ofAdd (-(idealPrimeExponent v.asIdeal I.val : ℤ))) :
        Multiplicative ℤ) : WithZero (Multiplicative ℤ)))

theorem exists_exterior_ideal_representative (A : SArithmeticData F)
    (I : A.Exterior) :
    ∃ x : NumberField.IdeleGroup (𝓞 F) F, A.RepresentsExteriorIdeal I x := by
  have hs : {v : HeightOneSpectrum (𝓞 F) |
      idealPrimeExponent v.asIdeal I.val ≠ 0}.Finite := by
    have hf := (DedekindZetaZeroFree.idealPrimeSupport I.val).finite_toSet
    have hp := Set.Finite.preimage
      HeightOneSpectrum.asIdeal_injective.injOn hf
    apply hp.subset
    intro v hv
    change v.asIdeal ∈ (UniqueFactorizationMonoid.normalizedFactors I.val).toFinset
    rw [Multiset.mem_toFinset, ← Multiset.count_ne_zero]
    exact hv
  let a : _root_.FiniteIdeleGroup F :=
    ⟨fun v => if v ∈ A.Sf then 1 else
      FiniteIdeleGroup.chosenLocalOrderSection v (idealPrimeExponent v.asIdeal I.val), by
        filter_upwards [hs.eventually_cofinite_notMem] with v hv
        dsimp
        split_ifs
        · exact one_mem _
        · apply (FiniteIdeleGroup.localOrder_eq_zero_iff v _).mp
          rw [FiniteIdeleGroup.localOrder_chosenLocalOrderSection]
          simp_all⟩
  refine ⟨_root_.IdeleGroup.equivAdeleRingUnits (1, a), ?_, ?_, ?_⟩
  · intro w
    rfl
  · intro v hv
    change ((_root_.IdeleGroup.finiteEquivFiniteAdeleUnits a :
      IsDedekindDomain.FiniteAdeleRing (𝓞 F) F)) v = 1
    have he : ((_root_.IdeleGroup.finiteEquivFiniteAdeleUnits a :
      IsDedekindDomain.FiniteAdeleRing (𝓞 F) F)) v = (a v : v.adicCompletion F) := rfl
    rw [he]
    have ha : a v = 1 := by
      change (if v ∈ A.Sf then 1 else _) = _
      rw [if_pos hv]
    rw [ha]
    rfl
  · intro v hv
    change Valued.v (↑(a v) : v.adicCompletion F) = _
    have ha : a v = FiniteIdeleGroup.chosenLocalOrderSection v
      (idealPrimeExponent v.asIdeal I.val) := by
      change (if v ∈ A.Sf then 1 else _) = _
      rw [if_neg hv]
    rw [ha]
    have h := FiniteIdeleGroup.localOrder_chosenLocalOrderSection v
      (idealPrimeExponent v.asIdeal I.val)
    rw [FiniteIdeleGroup.localOrder_apply] at h
    have h' := congrArg (fun z : ℤ => WithZero.exp (-z)) h
    have hz : Valued.v (FiniteIdeleGroup.chosenLocalOrderSection v
        (idealPrimeExponent v.asIdeal I.val) : v.adicCompletion F) ≠ 0 := by simp
    rw [neg_neg, WithZero.exp_log hz] at h'
    exact h'

structure ClassCharacterExtension (A : SArithmeticData F) (B : Subgroup A.V)
    (φ : B →* ℂˣ) where
  ideleCharacter : A.ArithmeticIdeleClasses →* Circle
  continuous : Continuous ideleCharacter
  finiteOrder : A.IdeleCharacterHasFiniteOrder ideleCharacter
  unramified : A.IdeleCharacterUnramifiedOutside ideleCharacter
  idealValue : A.Exterior → Circle
  ideal_multiplicative : ∀ I J K : A.Exterior, K.val = I.val * J.val →
    idealValue K = idealValue I * idealValue J
  ideal_idelic : ∀ (I : A.Exterior) (x : NumberField.IdeleGroup (𝓞 F) F),
    A.RepresentsExteriorIdeal I x →
      ideleCharacter (QuotientGroup.mk x) = idealValue I
  allowed_value : ∀ (I : A.Exterior) (a : Fˣ) (r : A.R)
    (ha : A.IsAllowed B a), A.Generates I r → (a : F) = (r : F) →
      Circle.toUnits (idealValue I) = φ ⟨A.sClass a, ha⟩
  local_split_value : ∀ (y : A.G) (p : A.E × B),
    QuotientGroup.mk y = (p.1 : A.V) * (p.2 : A.V) →
      Circle.toUnits (A.ideleSInverseProduct ideleCharacter y) = φ p.2
  ideal_local : ∀ (I : A.Exterior) (a : Fˣ) (r : A.R),
    A.IsAllowed B a → A.Generates I r → (a : F) = (r : F) →
      idealValue I = A.ideleSInverseProduct ideleCharacter (A.diagonal a)
  unit_trivial : ∀ ε : A.U,
    A.ideleSInverseProduct ideleCharacter (A.diagonal ε.val) = 1

namespace ClassCharacterGluing

variable (A : SArithmeticData F) (B : Subgroup A.V)
variable (hFactor : ∀ v : A.V, ∃! p : A.E × B, (p.1 : A.V) * (p.2 : A.V) = v)
def splitting : A.E × B ≃* A.V :=
  MulEquiv.ofBijective
    ({ toFun := fun p => (p.1 : A.V) * (p.2 : A.V)
       map_one' := by simp
       map_mul' := by
         intro p q
         change ((p.1 : A.V) * q.1) * ((p.2 : A.V) * q.2) = _
         exact mul_mul_mul_comm (p.1 : A.V) (q.1 : A.V) (p.2 : A.V) (q.2 : A.V) } : A.E × B →* A.V)
    ⟨fun p q h => (hFactor _).unique rfl h.symm,
      fun v => ⟨(hFactor v).exists.choose, (hFactor v).exists.choose_spec⟩⟩

def projection : A.V →* B :=
  (MonoidHom.snd A.E B).comp (splitting A B hFactor).symm.toMonoidHom

lemma projection_split (p : A.E × B) :
    projection A B hFactor ((p.1 : A.V) * (p.2 : A.V)) = p.2 := by
  change ((splitting A B hFactor).symm ((splitting A B hFactor) p)).2 = p.2
  rw [MulEquiv.symm_apply_apply]

lemma sixth_power (v : A.V) : v ^ 6 = 1 := by
  induction v using QuotientGroup.induction_on with
  | H y =>
    rw [← QuotientGroup.mk_pow]
    exact (QuotientGroup.eq_one_iff _).mpr ⟨y, rfl⟩

lemma character_sixth (φ : B →* ℂˣ) (b : B) : φ b ^ 6 = 1 := by
  rw [← map_pow]
  have hb : b ^ 6 = 1 := by
    apply Subtype.ext
    exact sixth_power A (b : A.V)
  rw [hb, map_one]

lemma character_norm (φ : B →* ℂˣ) (b : B) : ‖(φ b : ℂ)‖ = 1 := by
  apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by decide : (6 : ℕ) ≠ 0)).mp
  rw [← Complex.norm_pow]
  have h := congrArg (fun u : ℂˣ => (u : ℂ)) (character_sixth A B φ b)
  simpa only [Units.val_pow_eq_pow_val, Units.val_one, norm_one] using congrArg (fun z : ℂ => ‖z‖) h

def circleCharacter (φ : B →* ℂˣ) : B →* Circle where
  toFun b := ⟨φ b, by
    change (φ b : ℂ) ∈ Metric.sphere 0 1
    simpa using character_norm A B φ b⟩
  map_one' := by apply Subtype.ext; exact congrArg (fun u : ℂˣ => (u : ℂ)) φ.map_one
  map_mul' x y := by apply Subtype.ext; exact congrArg (fun u : ℂˣ => (u : ℂ)) (φ.map_mul x y)

lemma circleCharacter_toUnits (φ : B →* ℂˣ) (b : B) :
    Circle.toUnits (circleCharacter A B φ b) = φ b := by
  apply Units.ext
  rfl

def localCharacter (φ : B →* ℂˣ) : A.G →* Circle :=
  ((circleCharacter A B φ).comp (projection A B hFactor)).comp
    (QuotientGroup.mk' A.sixthPowers)

lemma localCharacter_split (φ : B →* ℂˣ) (y : A.G) (p : A.E × B)
    (hp : QuotientGroup.mk y = (p.1 : A.V) * (p.2 : A.V)) :
    Circle.toUnits (localCharacter A B hFactor φ y) = φ p.2 := by
  change Circle.toUnits (circleCharacter A B φ
    (projection A B hFactor (QuotientGroup.mk y))) = _
  rw [hp, projection_split, circleCharacter_toUnits]

lemma localCharacter_unit (φ : B →* ℂˣ) (u : A.U) :
    localCharacter A B hFactor φ (A.diagonal u.val) = 1 := by
  have hu : A.sClass u.val ∈ A.E :=
    ⟨A.diagonal u.val, ⟨u.val, u.property, rfl⟩, rfl⟩
  have hp : projection A B hFactor (A.sClass u.val) = 1 := by
    simpa using projection_split A B hFactor (⟨A.sClass u.val, hu⟩, 1)
  change circleCharacter A B φ (projection A B hFactor (A.sClass u.val)) = 1
  rw [hp, map_one]

lemma localCharacter_sixth (φ : B →* ℂˣ) (y : A.G) :
    localCharacter A B hFactor φ y ^ 6 = 1 := by
  apply Subtype.ext
  change (φ (projection A B hFactor (QuotientGroup.mk y)) : ℂ) ^ 6 = 1
  exact congrArg (fun u : ℂˣ => (u : ℂ))
    (character_sixth A B φ (projection A B hFactor (QuotientGroup.mk y)))

variable (A : SArithmeticData F)

def principalMap : Fˣ →* (FractionalIdeal A.R⁰ F)ˣ :=
  Units.map ({ toFun := FractionalIdeal.spanSingleton A.R⁰
               map_one' := FractionalIdeal.spanSingleton_one
               map_mul' := fun x y => (FractionalIdeal.spanSingleton_mul_spanSingleton _ _).symm }
    : F →* FractionalIdeal A.R⁰ F)

lemma principalMap_surjective (hCl : Subsingleton (ClassGroup A.R)) :
    Function.Surjective (principalMap A) := by
  letI : Subsingleton (ClassGroup A.R) := hCl
  intro I
  letI : Submodule.IsPrincipal ((I : FractionalIdeal A.R⁰ F) : Submodule A.R F) :=
    ClassGroup.isPrincipal_coeSubmodule_of_isUnit _ I.isUnit
  let x : F := Submodule.IsPrincipal.generator ((I : FractionalIdeal A.R⁰ F) : Submodule A.R F)
  have hx : (I : FractionalIdeal A.R⁰ F) = FractionalIdeal.spanSingleton A.R⁰ x :=
    FractionalIdeal.eq_spanSingleton_of_principal _
  have hx0 : x ≠ 0 := by
    intro hz
    apply I.ne_zero
    simpa [hz] using hx
  refine ⟨Units.mk0 x hx0, ?_⟩
  apply Units.ext
  exact hx.symm

variable (B : Subgroup A.V)
variable (hFactor : ∀ v : A.V, ∃! p : A.E × B, (p.1 : A.V) * (p.2 : A.V) = v)
lemma principalMap_ker (φ : B →* ℂˣ) :
    (principalMap A).ker ≤ ((localCharacter A B hFactor φ).comp A.diagonal).ker := by
  intro a ha
  have hs : FractionalIdeal.spanSingleton A.R⁰ (1 : F) =
      FractionalIdeal.spanSingleton A.R⁰ (a : F) := by
    change principalMap A a = 1 at ha
    exact FractionalIdeal.spanSingleton_one.trans (congrArg Units.val ha).symm
  obtain ⟨u, hu⟩ := FractionalIdeal.spanSingleton_eq_spanSingleton.mp hs
  let ε : A.U := A.unitEquiv.symm u
  have huval : (ε.val : F) = ((u : A.R) : F) := by
    simp [ε, unitEquiv, Set.unitEquivUnitsInteger]
  have hae : a = ε.val := by
    apply Units.ext
    rw [huval]
    change (a : F) = algebraMap A.R F (u : A.R)
    simpa only [Units.smul_def, Algebra.smul_def, mul_one] using hu.symm
  change localCharacter A B hFactor φ (A.diagonal a) = 1
  rw [hae, localCharacter_unit]

def fractionalIdealCharacter (hCl : Subsingleton (ClassGroup A.R)) (φ : B →* ℂˣ) :
    (FractionalIdeal A.R⁰ F)ˣ →* Circle :=
  (principalMap A).liftOfSurjective (principalMap_surjective A hCl)
    ⟨(localCharacter A B hFactor φ).comp A.diagonal, principalMap_ker A B hFactor φ⟩

lemma fractionalIdealCharacter_principal (hCl : Subsingleton (ClassGroup A.R))
    (φ : B →* ℂˣ) (a : Fˣ) :
    fractionalIdealCharacter A B hFactor hCl φ (principalMap A a) =
      localCharacter A B hFactor φ (A.diagonal a) := by
  exact MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _

lemma fractionalIdealCharacter_sixth (hCl : Subsingleton (ClassGroup A.R))
    (φ : B →* ℂˣ) (I : (FractionalIdeal A.R⁰ F)ˣ) :
    fractionalIdealCharacter A B hFactor hCl φ I ^ 6 = 1 := by
  obtain ⟨a, rfl⟩ := principalMap_surjective A hCl I
  rw [fractionalIdealCharacter_principal]
  exact localCharacter_sixth A B hFactor φ _

lemma fractionalIdealCharacter_allowed (hCl : Subsingleton (ClassGroup A.R))
    (φ : B →* ℂˣ) (I : (FractionalIdeal A.R⁰ F)ˣ) (a : Fˣ)
    (ha : A.IsAllowed B a)
    (hI : (I : FractionalIdeal A.R⁰ F) = FractionalIdeal.spanSingleton A.R⁰ (a : F)) :
    Circle.toUnits (fractionalIdealCharacter A B hFactor hCl φ I) = φ ⟨A.sClass a, ha⟩ := by
  have hp : I = principalMap A a := Units.ext hI
  rw [hp, fractionalIdealCharacter_principal]
  apply localCharacter_split A B hFactor φ _ (1, ⟨A.sClass a, ha⟩)
  exact (one_mul (A.sClass a)).symm

variable (A : SArithmeticData F)
def exteriorFractionalUnit (I : A.Exterior) : (FractionalIdeal A.R⁰ F)ˣ :=
  Units.map (FractionalIdeal.extendedHom (K := F) F A.R).toMonoidHom
    (Units.mk0 (I.val : FractionalIdeal (𝓞 F)⁰ F)
      (FractionalIdeal.coeIdeal_ne_zero.mpr I.property.1))

lemma exteriorFractionalUnit_val (I : A.Exterior) :
    (exteriorFractionalUnit A I : FractionalIdeal A.R⁰ F) = A.extendIdeal I := by
  change FractionalIdeal.extendedHom (K := F) F A.R (I.val : FractionalIdeal (𝓞 F)⁰ F) = _
  rw [FractionalIdeal.extendedHom_coeIdeal_eq_map]
  rfl

lemma exteriorFractionalUnit_mul (I J K : A.Exterior) (hK : K.val = I.val * J.val) :
    exteriorFractionalUnit A K = exteriorFractionalUnit A I * exteriorFractionalUnit A J := by
  apply Units.ext
  simp only [Units.val_mul, exteriorFractionalUnit_val, ← FractionalIdeal.coeIdeal_mul]
  congr 1
  change Ideal.map _ K.val = Ideal.map _ I.val * Ideal.map _ J.val
  rw [hK, Ideal.map_mul]

variable (B : Subgroup A.V)
variable (hFactor : ∀ v : A.V, ∃! p : A.E × B, (p.1 : A.V) * (p.2 : A.V) = v)
def exteriorIdealValue (hCl : Subsingleton (ClassGroup A.R)) (φ : B →* ℂˣ)
    (I : A.Exterior) : Circle :=
  fractionalIdealCharacter A B hFactor hCl φ (exteriorFractionalUnit A I)

lemma exteriorIdealValue_mul (hCl : Subsingleton (ClassGroup A.R)) (φ : B →* ℂˣ)
    (I J K : A.Exterior) (hK : K.val = I.val * J.val) :
    exteriorIdealValue A B hFactor hCl φ K =
      exteriorIdealValue A B hFactor hCl φ I * exteriorIdealValue A B hFactor hCl φ J := by
  unfold exteriorIdealValue
  rw [exteriorFractionalUnit_mul A I J K hK, map_mul]

lemma exteriorFractionalUnit_generator (I : A.Exterior) (a : Fˣ) (r : A.R)
    (hr : A.Generates I r) (har : (a : F) = (r : F)) :
    exteriorFractionalUnit A I = principalMap A a := by
  apply Units.ext
  rw [exteriorFractionalUnit_val, ← hr.2]
  change (Ideal.span {r} : FractionalIdeal A.R⁰ F) =
    FractionalIdeal.spanSingleton A.R⁰ (a : F)
  rw [FractionalIdeal.coeIdeal_span_singleton]
  congr 1
  exact har.symm

lemma exteriorIdealValue_local (hCl : Subsingleton (ClassGroup A.R)) (φ : B →* ℂˣ)
    (I : A.Exterior) (a : Fˣ) (r : A.R)
    (hr : A.Generates I r) (har : (a : F) = (r : F)) :
    exteriorIdealValue A B hFactor hCl φ I =
      localCharacter A B hFactor φ (A.diagonal a) := by
  unfold exteriorIdealValue
  rw [exteriorFractionalUnit_generator A I a r hr har, fractionalIdealCharacter_principal]

lemma exteriorIdealValue_allowed (hCl : Subsingleton (ClassGroup A.R)) (φ : B →* ℂˣ)
    (I : A.Exterior) (a : Fˣ) (r : A.R) (ha : A.IsAllowed B a)
    (hr : A.Generates I r) (har : (a : F) = (r : F)) :
    Circle.toUnits (exteriorIdealValue A B hFactor hCl φ I) = φ ⟨A.sClass a, ha⟩ := by
  apply fractionalIdealCharacter_allowed A B hFactor hCl φ _ a ha
  have h := congrArg Units.val (exteriorFractionalUnit_generator A I a r hr har)
  exact h

end ClassCharacterGluing

theorem exists_class_character_extension (A : SArithmeticData F)
    (hCl : Subsingleton (ClassGroup A.R)) (B : Subgroup A.V)
    (hSplit : IsCompl A.E B)
    (hFactor : ∀ v : A.V, ∃! p : A.E × B, (p.1 : A.V) * (p.2 : A.V) = v)
    (φ : B →* ℂˣ) (hφ : (Set.range φ).Finite) :
    Nonempty (A.ClassCharacterExtension B φ) := by
  let χ := ClassCharacterGluing.localCharacter A B hFactor φ
  let κ := ClassCharacterGluing.fractionalIdealCharacter A B hFactor hCl φ
  have hχ : ∀ y : A.G, χ y ^ 6 = 1 :=
    ClassCharacterGluing.localCharacter_sixth A B hFactor φ
  have hκ : ∀ I : (FractionalIdeal A.R⁰ F)ˣ, κ I ^ 6 = 1 :=
    ClassCharacterGluing.fractionalIdealCharacter_sixth A B hFactor hCl φ
  have hprincipal : ∀ a : Fˣ,
      κ (ClassCharacterSteps.principalIdealMap A a) = χ (A.diagonal a) :=
    ClassCharacterGluing.fractionalIdealCharacter_principal A B hFactor hCl φ
  obtain ⟨Φ, heval, hΦ⟩ :=
    ClassCharacterSteps.glue_on_idele_classes A χ κ hprincipal 6 hχ hκ
  have hcontinuous : Continuous Φ :=
    ClassCharacterSteps.glued_character_continuous A χ κ Φ heval
      (ClassCharacterSteps.local_character_continuous A χ hχ)
  obtain ⟨hlocal, hunramified⟩ :=
    ClassCharacterSteps.glued_character_local_components A χ κ Φ heval
  have hlocal' : ∀ y : A.G, A.ideleSInverseProduct Φ y = χ y := hlocal
  refine ⟨{
    ideleCharacter := Φ
    continuous := hcontinuous
    finiteOrder := ⟨6, by decide, hΦ⟩
    unramified := hunramified
    idealValue := ClassCharacterGluing.exteriorIdealValue A B hFactor hCl φ
    ideal_multiplicative :=
      ClassCharacterGluing.exteriorIdealValue_mul A B hFactor hCl φ
    ideal_idelic := ?_
    allowed_value := ClassCharacterGluing.exteriorIdealValue_allowed A B hFactor hCl φ
    local_split_value := ?_
    ideal_local := ?_
    unit_trivial := ?_ }⟩
  · intro I x hx
    obtain ⟨hs, hI⟩ :=
      ClassCharacterSteps.exterior_representative_maps A I x hx.1 hx.2.1 hx.2.2
    rw [heval]
    change κ (ClassCharacterSteps.exteriorIdealMap A x) *
      (χ (ClassCharacterSteps.sRestriction A x))⁻¹ = _
    rw [hs, map_one, inv_one, mul_one, hI]
    rfl
  · intro y p hp
    rw [hlocal']
    exact ClassCharacterGluing.localCharacter_split A B hFactor φ y p hp
  · intro I a r ha hr har
    rw [hlocal']
    exact ClassCharacterGluing.exteriorIdealValue_local A B hFactor hCl φ I a r hr har
  · intro ε
    rw [hlocal']
    exact ClassCharacterGluing.localCharacter_unit A B hFactor φ ε

end
end DedekindZetaZeroFree.SArithmeticData

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Characters.LocalArithmeticLaws
section






open scoped NumberField Classical
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.SArithmeticData.GaussCorrection
noncomputable section
set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F]

open Filter Topology

private lemma pow_near_one {K : Type*} [NormedField K] [IsUltrametricDist K]
    (x : K) (hx : ‖x - 1‖ < 1) (n : ℕ) : ‖x ^ n - 1‖ ≤ ‖x - 1‖ := by
  have hnorm : ‖x‖ ≤ 1 := by
    have h := IsUltrametricDist.norm_add_le_max (x - 1) (1 : K)
    simpa [max_eq_right hx.le] using h
  induction n with
  | zero => simp
  | succ n ih =>
    have heq : x ^ (n + 1) - 1 = (x ^ n - 1) * x + (x - 1) := by ring
    rw [heq]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ le_rfl)
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)).trans (by simpa using ih)

private lemma local_circle_character {K : Type*} [NormedField K] [IsUltrametricDist K]
    (Φ : Kˣ →* Circle) (hc : Continuous Φ) : IsLocallyConstant Φ := by
  have harc : (1 : Circle) ∈ Circle.centeredArc (Real.pi / 2) := by
    rw [Circle.mem_centeredArc (by linarith [Real.pi_pos])]
    simp [Real.pi_pos]
  have hnh : Φ ⁻¹' Circle.centeredArc (Real.pi / 2) ∈ 𝓝 (1 : Kˣ) :=
    hc.continuousAt.preimage_mem_nhds ((Circle.isOpen_centeredArc _).mem_nhds (by simpa using harc))
  rw [Units.isEmbedding_val₀.isInducing.nhds_eq_comap] at hnh
  obtain ⟨s, hs, hsub⟩ := Filter.mem_comap.mp hnh
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
  let δ := min ε 1
  have hδ : 0 < δ := lt_min hε zero_lt_one
  have hkill (u : Kˣ) (hu : ‖(u : K) - 1‖ < δ) : Φ u = 1 := by
    apply Circle.eq_one_of_forall_pow_mem_centeredArc_pi_div_two
    intro n hn
    rw [← map_pow]
    apply hsub
    apply hball
    change dist (↑(u ^ n) : K) (↑(1 : Kˣ) : K) < ε
    rw [dist_eq_norm]
    exact (pow_near_one (u : K) (hu.trans_le (min_le_right _ _)) n).trans_lt
      (hu.trans_le (min_le_left _ _))
  rw [IsLocallyConstant.iff_exists_open]
  intro z
  refine ⟨{t | ‖((t * z⁻¹ : Kˣ) : K) - 1‖ < δ}, ?_, ?_, ?_⟩
  · exact isOpen_lt (by fun_prop) continuous_const
  · simpa using hδ
  · intro t ht
    have h := hkill (t * z⁻¹) ht
    simpa only [map_mul, map_inv, mul_inv_eq_one] using h

private lemma continuous_ideleClassGroup_ofAdicCompletion (v : HeightOneSpectrum (𝓞 F)) :
    Continuous (NumberField.IdeleClassGroup.ofAdicCompletion (𝓞 F) F v) := by
  apply continuous_quot_mk.comp
  apply Continuous.units_map
  change Continuous (fun z : v.adicCompletion F =>
    ((1 : InfiniteAdeleRing F), FiniteAdeleRing.ofAdicCompletion F v z))
  apply Continuous.prodMk continuous_const
  let a := fun w : HeightOneSpectrum (𝓞 F) => (w.adicCompletionIntegers F : Set (w.adicCompletion F))
  let f : v.adicCompletion F → RestrictedProduct (fun w : HeightOneSpectrum (𝓞 F) => w.adicCompletion F)
      a (Filter.principal {v}ᶜ) := fun z => ⟨Pi.mulSingle v z, by
        rw [Filter.eventually_principal]
        intro w hw
        rw [Pi.mulSingle_eq_of_ne (by simpa using hw)]
        exact one_mem _⟩
  have hf : Continuous f := RestrictedProduct.continuous_rng_of_principal.mpr (by
    change Continuous (fun z : v.adicCompletion F => Pi.mulSingle v z)
    fun_prop)
  have hi : Filter.cofinite ≤ Filter.principal ({v}ᶜ : Set (HeightOneSpectrum (𝓞 F))) := by
    simp
  exact (RestrictedProduct.continuous_inclusion hi).comp hf

theorem localArithmeticLaws_finite (A : SArithmeticData F)
    (Φ : A.ArithmeticIdeleClasses →* Circle) (hcont : Continuous Φ)
    (v : HeightOneSpectrum (𝓞 F)) : IsLocallyConstant (A.ideleFiniteComponent Φ v) :=
  local_circle_character _ (hcont.comp (continuous_ideleClassGroup_ofAdicCompletion v))

private lemma pi_character_trivial {ι : Type*} {K : ι → Type*}
    [∀ i, CommMonoid (K i)] [∀ i, TopologicalSpace (K i)]
    {M : Type*} [CommMonoid M] [TopologicalSpace M] [T2Space M]
    (χ : ((i : ι) → K i) →* M) (hc : Continuous χ)
    (h : ∀ i z, χ (Pi.mulSingle i z) = 1) : ∀ z, χ z = 1 := by
  intro z
  have hp : HasProd (fun i => Pi.mulSingle i (z i)) z := by
    rw [Pi.hasProd]
    intro j
    have heq : (fun i => Pi.mulSingle i (z i) j) = (fun i => if i = j then z j else 1) := by
      funext i
      by_cases hij : i = j
      · subst i; simp
      · simp [Pi.mulSingle_eq_of_ne' hij, hij]
    rw [heq]
    exact hasProd_ite_eq j (z j)
  have hm := hp.map χ hc
  have hones : (fun i => χ (Pi.mulSingle i (z i))) = (fun _ : ι => (1 : M)) := by
    funext i
    exact h i (z i)
  change HasProd (fun i => χ (Pi.mulSingle i (z i))) (χ z) at hm
  rw [hones] at hm
  exact hm.unique hasProd_one

 def outsideUnitGroup (A : SArithmeticData F) (v : HeightOneSpectrum (𝓞 F)) :
    Subgroup (v.adicCompletion F)ˣ :=
  if v ∈ A.Sf then ⊥ else (v.adicCompletionIntegers F).units

 def outsideUnitsIdele (A : SArithmeticData F) :
    ((v : HeightOneSpectrum (𝓞 F)) → outsideUnitGroup A v) →* _root_.IdeleGroup F where
  toFun z := (1, ⟨fun v => (z v).val, Filter.Eventually.of_forall (fun v => by
    have hz := (z v).property
    dsimp [outsideUnitGroup] at hz
    split_ifs at hz with hv
    · have he : (z v).val = 1 := hz
      change (z v).val ∈ (v.adicCompletionIntegers F).units
      rw [he]
      exact (v.adicCompletionIntegers F).units.one_mem
    · exact hz)⟩)
  map_one' := by ext <;> rfl
  map_mul' _ _ := by
    apply Prod.ext
    · simp
    · rfl

private lemma outsideUnitsIdele_continuous (A : SArithmeticData F) :
    Continuous (outsideUnitsIdele A) := by
  apply Continuous.prodMk continuous_const
  let R := fun v : HeightOneSpectrum (𝓞 F) => (v.adicCompletion F)ˣ
  let B := fun v : HeightOneSpectrum (𝓞 F) => ((v.adicCompletionIntegers F).units : Set (R v))
  let f : ((v : HeightOneSpectrum (𝓞 F)) → outsideUnitGroup A v) → (v : HeightOneSpectrum (𝓞 F)) → B v :=
    fun z v => ⟨(z v).val, by
      have hz := (z v).property
      dsimp [outsideUnitGroup] at hz
      split_ifs at hz with hv
      · have he : (z v).val = 1 := hz
        change (z v).val ∈ (v.adicCompletionIntegers F).units
        rw [he]
        exact (v.adicCompletionIntegers F).units.one_mem
      · exact hz⟩
  have hf : Continuous f := by
    apply continuous_pi
    intro v
    exact (continuous_subtype_val.comp (continuous_apply v)).subtype_mk _
  exact RestrictedProduct.isEmbedding_structureMap.continuous.comp hf

theorem outside_units_trivial (A : SArithmeticData F)
    (Φ : A.ArithmeticIdeleClasses →* Circle)
    (hcont : Continuous Φ) (hunram : A.IdeleCharacterUnramifiedOutside Φ)
    (x : NumberField.IdeleGroup (𝓞 F) F)
    (hinf : ∀ w : InfinitePlace F, x.val.1 w = 1)
    (hS : ∀ v : HeightOneSpectrum (𝓞 F), v ∈ A.Sf → x.val.2 v = 1)
    (hout : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ A.Sf → Valued.v (x.val.2 v) = 1) :
    Φ (QuotientGroup.mk x) = 1 := by
  let e := _root_.IdeleGroup.equivAdeleRingUnitsContinuousMulEquiv F
  let χ := Φ.comp ((QuotientGroup.mk' (NumberField.IdeleGroup.principalSubgroup (𝓞 F) F)).comp
    (e.toMonoidHom.comp (outsideUnitsIdele A)))
  have hc : Continuous χ := hcont.comp (continuous_quot_mk.comp
    (e.continuous.comp (outsideUnitsIdele_continuous A)))
  have hkill : ∀ v z, χ (Pi.mulSingle v z) = 1 := by
    intro v z
    have he : e (outsideUnitsIdele A (Pi.mulSingle v z)) =
        Units.map (NumberField.AdeleRing.ofAdicCompletion (𝓞 F) F v) z.val := by
      apply Units.ext
      apply Prod.ext
      · rfl
      · apply RestrictedProduct.ext
        intro w
        by_cases hw : w = v
        · subst w
          change (↑((Pi.mulSingle (M := fun v => outsideUnitGroup A v) v z v).val) : v.adicCompletion F) = Pi.mulSingle v (z.val : v.adicCompletion F) v
          simp
        · change (↑((Pi.mulSingle (M := fun v => outsideUnitGroup A v) v z w).val) : w.adicCompletion F) = Pi.mulSingle v (z.val : v.adicCompletion F) w
          simp [Pi.mulSingle_eq_of_ne hw]
    change Φ (QuotientGroup.mk (e (outsideUnitsIdele A (Pi.mulSingle v z)))) = 1
    rw [he]
    by_cases hv : v ∈ A.Sf
    · have hz : z.val = 1 := by
        have hz := z.property
        simpa [outsideUnitGroup, hv] using hz
      simp [hz]
    · apply hunram v hv z.val
      rw [← HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one]
      simpa [outsideUnitGroup, hv] using z.property
  let y := e.symm x
  let z : (v : HeightOneSpectrum (𝓞 F)) → outsideUnitGroup A v := fun v => ⟨y.2 v, by
    dsimp [outsideUnitGroup]
    split_ifs with hv
    · change y.2 v = 1
      apply Units.ext
      exact hS v hv
    · rw [HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one]
      exact hout v hv⟩
  have he : outsideUnitsIdele A z = y := by
    apply Prod.ext
    · apply Units.ext
      funext w
      exact (hinf w).symm
    · rfl
  have h := pi_character_trivial χ hc hkill z
  change Φ (QuotientGroup.mk (e (outsideUnitsIdele A z))) = 1 at h
  rwa [he, ContinuousMulEquiv.apply_symm_apply] at h

 def sIdele (A : SArithmeticData F) (y : A.G) : NumberField.IdeleGroup (𝓞 F) F :=
  (∏ w : InfinitePlace F, Units.map (NumberField.AdeleRing.ofCompletion (𝓞 F) F w) (y.1 w)) *
    ∏ v : {v // v ∈ A.Sf}, Units.map (NumberField.AdeleRing.ofAdicCompletion (𝓞 F) F v.val) (y.2 v)

private lemma sIdele_infinite (A : SArithmeticData F) (y : A.G) (w : InfinitePlace F) :
    (sIdele A y).val.1 w = (y.1 w : w.Completion) := by
  classical
  have hval : (sIdele A y).val =
      (∏ w : InfinitePlace F, NumberField.AdeleRing.ofCompletion (𝓞 F) F w (y.1 w : w.Completion)) *
      ∏ v : {v // v ∈ A.Sf}, NumberField.AdeleRing.ofAdicCompletion (𝓞 F) F v.val (y.2 v : v.val.adicCompletion F) := by
    simp [sIdele, Units.coe_prod]
  rw [hval]
  dsimp only [AdeleRing] at *
  have hi : (∏ i : InfinitePlace F, AdeleRing.ofCompletion (𝓞 F) F i ↑(y.1 i)).1 =
      ∏ i : InfinitePlace F, Pi.mulSingle i (y.1 i : i.Completion) := by
    erw [Prod.fst_prod]
    rfl
  have hf : (∏ i : {v // v ∈ A.Sf}, AdeleRing.ofAdicCompletion (𝓞 F) F i.val ↑(y.2 i)).1 = 1 := by
    erw [Prod.fst_prod]
    change (∏ i : {v // v ∈ A.Sf}, (1 : InfiniteAdeleRing F)) = 1
    simp
  erw [Prod.fst_mul, hi, hf, mul_one, Finset.univ_prod_mulSingle]

private lemma sIdele_finite (A : SArithmeticData F) (y : A.G) (v : HeightOneSpectrum (𝓞 F)) :
    (sIdele A y).val.2 v = if h : v ∈ A.Sf then (y.2 ⟨v, h⟩ : v.adicCompletion F) else 1 := by
  classical
  have hval : (sIdele A y).val =
      (∏ w : InfinitePlace F, NumberField.AdeleRing.ofCompletion (𝓞 F) F w (y.1 w : w.Completion)) *
      ∏ v : {v // v ∈ A.Sf}, NumberField.AdeleRing.ofAdicCompletion (𝓞 F) F v.val (y.2 v : v.val.adicCompletion F) := by
    simp [sIdele, Units.coe_prod]
  rw [hval]
  have hi : (∏ i : InfinitePlace F, AdeleRing.ofCompletion (𝓞 F) F i ↑(y.1 i)).2 = 1 := by
    erw [Prod.snd_prod]
    change (∏ i : InfinitePlace F, (1 : FiniteAdeleRing (𝓞 F) F)) = 1
    simp
  erw [Prod.snd_mul, hi, one_mul]
  erw [Prod.snd_prod]
  change (∏ i : {v // v ∈ A.Sf}, FiniteAdeleRing.ofAdicCompletion F i.val (y.2 i : i.val.adicCompletion F)) v = _
  change (RestrictedProduct.evalMonoidHom (R := fun v : HeightOneSpectrum (𝓞 F) => v.adicCompletion F)
    (B := fun v : HeightOneSpectrum (𝓞 F) => v.adicCompletionIntegers F) v)
    (∏ i : {v // v ∈ A.Sf}, FiniteAdeleRing.ofAdicCompletion F i.val (y.2 i : i.val.adicCompletion F)) = _
  erw [map_prod]
  by_cases hv : v ∈ A.Sf
  · rw [dif_pos hv]
    rw [Finset.prod_eq_single (⟨v, hv⟩ : {v // v ∈ A.Sf})]
    · change Pi.mulSingle v (y.2 ⟨v, hv⟩ : v.adicCompletion F) v = _
      simp
    · intro b hb hne
      change Pi.mulSingle b.val (y.2 b : b.val.adicCompletion F) v = 1
      apply Pi.mulSingle_eq_of_ne
      intro h
      exact hne (Subtype.ext h.symm)
    · simp
  · rw [dif_neg hv]
    apply Finset.prod_eq_one
    intro b hb
    change Pi.mulSingle b.val (y.2 b : b.val.adicCompletion F) v = 1
    apply Pi.mulSingle_eq_of_ne
    intro h
    exact hv (h.symm ▸ b.property)

private lemma sIdele_value (A : SArithmeticData F)
    (Φ : A.ArithmeticIdeleClasses →* Circle) (y : A.G) :
    Φ (QuotientGroup.mk (sIdele A y)) = (A.ideleSInverseProduct Φ y)⁻¹ := by
  simp [sIdele, ideleSInverseProduct, ideleInfiniteComponent, ideleFiniteComponent,
    IdeleClassGroup.ofCompletion, IdeleClassGroup.ofAdicCompletion,
    IdeleGroup.ofCompletion, IdeleGroup.ofAdicCompletion]
  rw [mul_comm]
 def infiniteProjection (w : InfinitePlace F) : AdeleRing (𝓞 F) F →* w.Completion where
  toFun x := x.1 w
  map_one' := rfl
  map_mul' _ _ := rfl

 def finiteProjection (v : HeightOneSpectrum (𝓞 F)) : AdeleRing (𝓞 F) F →* v.adicCompletion F where
  toFun x := x.2 v
  map_one' := rfl
  map_mul' _ _ := rfl

private lemma infinite_div (x z : NumberField.IdeleGroup (𝓞 F) F) (w : InfinitePlace F) :
    (x / z).val.1 w = x.val.1 w / z.val.1 w := by
  change (Units.map (infiniteProjection w) (x / z) : w.Completion) = _
  rw [map_div, Units.val_div_eq_div_val]
  rfl

private lemma finite_div (x z : NumberField.IdeleGroup (𝓞 F) F) (v : HeightOneSpectrum (𝓞 F)) :
    (x / z).val.2 v = x.val.2 v / z.val.2 v := by
  change (Units.map (finiteProjection v) (x / z) : v.adicCompletion F) = _
  rw [map_div, Units.val_div_eq_div_val]
  rfl

theorem outside_valuation_one_value (A : SArithmeticData F)
    (Φ : A.ArithmeticIdeleClasses →* Circle)
    (hcont : Continuous Φ) (hunram : A.IdeleCharacterUnramifiedOutside Φ)
    (x : NumberField.IdeleGroup (𝓞 F) F)
    (hout : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ A.Sf → Valued.v (x.val.2 v) = 1) :
    Φ (QuotientGroup.mk x) = (A.ideleSInverseProduct Φ (ClassCharacterSteps.sRestriction A x))⁻¹ := by
  let y := ClassCharacterSteps.sRestriction A x
  have hkill : Φ (QuotientGroup.mk (x / sIdele A y)) = 1 := by
    apply outside_units_trivial A Φ hcont hunram
    · intro w
      rw [infinite_div]
      rw [sIdele_infinite]
      exact div_self (Units.ne_zero (y.1 w))
    · intro v hv
      rw [finite_div]
      rw [sIdele_finite, dif_pos hv]
      exact div_self (Units.ne_zero (y.2 ⟨v, hv⟩))
    · intro v hv
      rw [finite_div]
      rw [sIdele_finite, dif_neg hv, div_one, hout v hv]
  have hv := sIdele_value A Φ y
  change Φ ((QuotientGroup.mk' (NumberField.IdeleGroup.principalSubgroup (𝓞 F) F)) (x / sIdele A y)) = 1 at hkill
  rw [map_div, map_div, div_eq_one] at hkill
  exact hkill.trans hv

theorem localArithmeticLaws_units (A : SArithmeticData F)
    (Φ : A.ArithmeticIdeleClasses →* Circle)
    (hcont : Continuous Φ) (hunram : A.IdeleCharacterUnramifiedOutside Φ)
    (ε : A.U) : A.ideleSInverseProduct Φ (A.diagonal ε.val) = 1 := by
  let x := NumberField.IdeleGroup.unitEmbedding (𝓞 F) F ε.val
  have hx : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ A.Sf → Valued.v (x.val.2 v) = 1 := by
    intro v hv
    change Valued.v (algebraMap F (v.adicCompletion F) (ε.val : F)) = 1
    change Valued.v ((WithVal.toVal (v.valuation F) (ε.val : F) : WithVal (v.valuation F)) : v.adicCompletion F) = 1
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    exact Set.unit_valuation_eq_one (A.Sf : Set (HeightOneSpectrum (𝓞 F))) F ε hv
  have h := outside_valuation_one_value A Φ hcont hunram x hx
  have hs : ClassCharacterSteps.sRestriction A x = A.diagonal ε.val := rfl
  rw [hs] at h
  have hprincipal : QuotientGroup.mk x = (1 : A.ArithmeticIdeleClasses) := by
    apply (QuotientGroup.eq_one_iff _).mpr
    exact ⟨ε.val, rfl⟩
  rw [hprincipal, map_one] at h
  exact inv_eq_one.mp h.symm

theorem localArithmeticLaws_principal_of_valuation (A : SArithmeticData F)
    (Φ : A.ArithmeticIdeleClasses →* Circle)
    (hcont : Continuous Φ) (hunram : A.IdeleCharacterUnramifiedOutside Φ)
    (I : A.Exterior) (x : NumberField.IdeleGroup (𝓞 F) F) (a : Fˣ)
    (hx : A.RepresentsExteriorIdeal I x)
    (ha : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ A.Sf →
      Valued.v (algebraMap F (v.adicCompletion F) (a : F)) = Valued.v (x.val.2 v)) :
    Φ (QuotientGroup.mk x) = A.ideleSInverseProduct Φ (A.diagonal a) := by
  let p := NumberField.IdeleGroup.unitEmbedding (𝓞 F) F a
  have hout : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ A.Sf →
      Valued.v ((x / p).val.2 v) = 1 := by
    intro v hv
    rw [finite_div, map_div₀]
    change Valued.v (x.val.2 v) / Valued.v (algebraMap F (v.adicCompletion F) (a : F)) = 1
    rw [ha v hv]
    apply div_self
    have hn : x.val.2 v ≠ 0 := (Units.map (finiteProjection v) x).ne_zero
    exact (map_ne_zero _).mpr hn
  have h := outside_valuation_one_value A Φ hcont hunram (x / p) hout
  have hs : ClassCharacterSteps.sRestriction A (x / p) = (A.diagonal a)⁻¹ := by
    rw [map_div]
    have hsx : ClassCharacterSteps.sRestriction A x = 1 := by
      apply Prod.ext
      · funext w
        apply Units.ext
        exact hx.1 w
      · funext v
        apply Units.ext
        exact hx.2.1 v.val v.property
    rw [hsx, one_div]
    rfl
  rw [hs] at h
  have hp : QuotientGroup.mk p = (1 : A.ArithmeticIdeleClasses) := by
    apply (QuotientGroup.eq_one_iff _).mpr
    exact ⟨a, rfl⟩
  change Φ ((QuotientGroup.mk' (NumberField.IdeleGroup.principalSubgroup (𝓞 F) F)) (x / p)) = _ at h
  rw [map_div, map_div] at h
  change Φ (QuotientGroup.mk x) / Φ (QuotientGroup.mk p) = _ at h
  rw [hp, map_one, div_one] at h
  simp only [ideleSInverseProduct, ideleInfiniteComponent, ideleFiniteComponent,
    Prod.fst_inv, Prod.snd_inv, Pi.inv_apply, MonoidHom.comp_apply,
    map_inv, inv_inv, Finset.prod_inv_distrib, mul_inv_rev] at h ⊢
  exact h.trans (mul_comm _ _)

 def generatorBoundIdeal (A : SArithmeticData F)
    (v : HeightOneSpectrum (𝓞 F)) (hv : v ∉ A.Sf) (n : ℕ) : Ideal A.R where
  carrier := {a | v.valuation F (a : F) ≤ WithZero.exp (-(n : ℤ))}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change v.valuation F ((a : F) + (b : F)) ≤ _
    exact (ValuationClass.map_add_le_max _ _ _).trans (max_le ha hb)
  smul_mem' := by
    intro a b hb
    change v.valuation F ((a : F) * (b : F)) ≤ _
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_right (a.property v hv) zero_le).trans (by simpa using hb)

private lemma generator_valuation (A : SArithmeticData F)
    (I : A.Exterior) (r : A.R) (hr : A.Generates I r) (a : Fˣ) (ha : (a : F) = (r : F))
    (v : HeightOneSpectrum (𝓞 F)) (hv : v ∉ A.Sf) :
    Valued.v (algebraMap F (v.adicCompletion F) (a : F)) =
      WithZero.exp (-(idealPrimeExponent v.asIdeal I.val : ℤ)) := by
  classical
  let n := idealPrimeExponent v.asIdeal I.val
  have hdvd (k : ℕ) : v.asIdeal ^ k ∣ I.val ↔ k ≤ n := by
    rw [pow_dvd_iff_le_emultiplicity,
      UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors v.irreducible I.property.1]
    simp [n, idealPrimeExponent]
  have hIn : I.val ≤ v.asIdeal ^ n := Ideal.dvd_iff_le.mp ((hdvd n).mpr le_rfl)
  have hnot : ¬ I.val ≤ v.asIdeal ^ (n + 1) := by
    rw [← Ideal.dvd_iff_le, hdvd]; omega
  have hmap : A.extendIdeal I ≤ generatorBoundIdeal A v hv n := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro b hb
    change v.valuation F (b : F) ≤ WithZero.exp (-(n : ℤ))
    rw [v.valuation_of_algebraMap]
    exact (v.intValuation_le_pow_iff_mem b n).mpr (hIn hb)
  have hrv : v.valuation F (r : F) ≤ WithZero.exp (-(n : ℤ)) := by
    apply hmap
    rw [← hr.2]
    exact Ideal.subset_span (Set.mem_singleton r)
  obtain ⟨b, hb, hbn⟩ : ∃ b : 𝓞 F, b ∈ I.val ∧ b ∉ v.asIdeal ^ (n + 1) := by
    contrapose! hnot
    exact hnot
  have hbm : algebraMap (𝓞 F) A.R b ∈ Ideal.span ({r} : Set A.R) := by
    rw [hr.2]
    exact Ideal.mem_map_of_mem _ hb
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hbm
  have hbv : v.valuation F (b : F) ≤ v.valuation F (r : F) := by
    have hh := congrArg (fun t : A.R => (t : F)) hy
    change (b : F) = (r : F) * (y : F) at hh
    rw [hh, map_mul]
    exact (mul_le_mul_of_nonneg_left (y.property v hv) zero_le).trans (by simp)
  have hrv' : ¬ v.valuation F (r : F) ≤ WithZero.exp (-((n + 1 : ℕ) : ℤ)) := by
    intro h
    apply hbn
    apply (v.intValuation_le_pow_iff_mem b (n + 1)).mp
    rw [← v.valuation_of_algebraMap (K := F)]
    exact hbv.trans h
  have hnz : v.valuation F (r : F) ≠ 0 := by
    rw [← ha]
    exact (Valuation.ne_zero_iff _).mpr a.ne_zero
  rw [← WithZero.exp_log hnz, WithZero.exp_le_exp] at hrv hrv'
  have he : WithZero.log (v.valuation F (r : F)) = -(n : ℤ) := by
    push_cast at hrv'
    omega
  change Valued.v ((WithVal.toVal (v.valuation F) (a : F) : WithVal (v.valuation F)) : v.adicCompletion F) = _
  rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation', ha, ← WithZero.exp_log hnz, he]

theorem localArithmeticLaws (A : SArithmeticData F)
    (Φ : A.ArithmeticIdeleClasses →* Circle)
    (hcont : Continuous Φ) (hunram : A.IdeleCharacterUnramifiedOutside Φ) :
    (∀ (I : A.Exterior) (x : NumberField.IdeleGroup (𝓞 F) F)
      (a : Fˣ) (r : A.R), A.RepresentsExteriorIdeal I x →
        A.Generates I r → (a : F) = (r : F) →
        Φ (QuotientGroup.mk x) = A.ideleSInverseProduct Φ (A.diagonal a)) ∧
    (∀ ε : A.U, A.ideleSInverseProduct Φ (A.diagonal ε.val) = 1) ∧
    (∀ v : {v // v ∈ A.Sf}, ∀ z : (v.val.adicCompletion F)ˣ,
      ∃ U : Set (v.val.adicCompletion F)ˣ, IsOpen U ∧ z ∈ U ∧
        ∀ t ∈ U, A.ideleFiniteComponent Φ v.val t =
          A.ideleFiniteComponent Φ v.val z) := by
  refine ⟨?_, localArithmeticLaws_units A Φ hcont hunram, ?_⟩
  · intro I x a r hx hr har
    apply localArithmeticLaws_principal_of_valuation A Φ hcont hunram I x a hx
    intro v hv
    exact (generator_valuation A I r hr a har v hv).trans (hx.2.2 v hv).symm
  · intro v z
    exact (IsLocallyConstant.iff_exists_open _).mp
      (localArithmeticLaws_finite A Φ hcont v.val) z

end
end DedekindZetaZeroFree.SArithmeticData.GaussCorrection

end

-- Begin source: DedekindZetaZeroFree.Adeles.Characters.CubicIdelePairing
section









open scoped NumberField Classical BigOperators
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.KPGlobalCubicIdelePairing

noncomputable section
set_option autoImplicit false

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

abbrev Ideles := KPAdelicCoverRestrictedProduct.Ideles F

abbrev D := Ideles F ⧸ CubicCharacters.cubes (Ideles F)

abbrev LocalD (v : KPHilbert.Place F) :=
  KPLocalTorus.CubeClasses (KPHilbert.Completion F v)ˣ

def localClass (v : KPHilbert.Place F) : (KPHilbert.Completion F v)ˣ →* LocalD F v :=
  QuotientGroup.mk' (CubicCharacters.cubes (KPHilbert.Completion F v)ˣ)

def U (v : KPHilbert.Place F) : Subgroup (LocalD F v) :=
  match v with
  | Sum.inl _ => ⊤
  | Sum.inr q => (KPHilbert.integerUnitInclusion F q).range.map (localClass F (Sum.inr q))

abbrev RestrictedClasses := RestrictedProduct (LocalD F)
  (fun v => (U F v : Set _)) Filter.cofinite

def ideleEval (v : KPHilbert.Place F) : Ideles F →* (KPHilbert.Completion F v)ˣ :=
  Units.map (KPAdelicCoverRestrictedProduct.adeleEval F v)

theorem ideleClass_restricted (x : Ideles F) :
    ∀ᶠ v in Filter.cofinite, localClass F v (ideleEval F v x) ∈ U F v := by
  have hi : ∀ᶠ q : HeightOneSpectrum (𝓞 F) in Filter.cofinite,
      ∃ u : KPHilbert.LocalIntegerUnits F q,
        KPHilbert.integerUnitInclusion F q u = ideleEval F (Sum.inr q) x := by
    filter_upwards [(x.val.2).property, (x.inv.2).property] with q hq hqi
    letI : ValuativeRel (q.adicCompletion F) := ClassFieldTheory.finitePlaceCompletionValuativeRel F q
    letI : (Valued.v : Valuation (q.adicCompletion F) (WithZero (Multiplicative ℤ))).Compatible :=
      Valuation.Compatible.ofValuation _
    have mem (a : q.adicCompletion F) (ha : a ∈ q.adicCompletionIntegers F) :
        a ∈ (ValuativeRel.valuation (q.adicCompletion F)).integer := by
      rw [Valuation.mem_integer_iff, ← Valuation.vle_one_iff]
      exact (Valuation.vle_one_iff
        (Valued.v : Valuation (q.adicCompletion F) (WithZero (Multiplicative ℤ)))).mpr ha
    let z := ideleEval F (Sum.inr q) x
    let u : KPHilbert.LocalIntegerUnits F q :=
      ⟨⟨(z : q.adicCompletion F), mem _ hq⟩,
       ⟨(z⁻¹ : (q.adicCompletion F)ˣ), mem _ hqi⟩,
       by apply Subtype.ext; exact z.val_inv,
       by apply Subtype.ext; exact z.inv_val⟩
    exact ⟨u, rfl⟩
  have hf : {q : HeightOneSpectrum (𝓞 F) | ¬ ∃ u : KPHilbert.LocalIntegerUnits F q,
      KPHilbert.integerUnitInclusion F q u = ideleEval F (Sum.inr q) x}.Finite :=
    Filter.mem_cofinite.mp hi
  filter_upwards [(hf.image (Sum.inr : HeightOneSpectrum (𝓞 F) → KPHilbert.Place F)).compl_mem_cofinite] with v hv
  cases v with
  | inl w => exact Subgroup.mem_top _
  | inr q =>
    have hq : ∃ u : KPHilbert.LocalIntegerUnits F q,
        KPHilbert.integerUnitInclusion F q u = ideleEval F (Sum.inr q) x := by
      by_contra h
      exact hv ⟨q, h, rfl⟩
    obtain ⟨u, hu⟩ := hq
    exact ⟨_, ⟨u, rfl⟩, congrArg (localClass F (Sum.inr q)) hu⟩

def restrictedClassMap : Ideles F →* RestrictedClasses F where
  toFun x := ⟨fun v => localClass F v (ideleEval F v x), ideleClass_restricted F x⟩
  map_one' := by ext v; simp
  map_mul' x y := by
    ext v
    change localClass F v (ideleEval F v (x * y)) =
      localClass F v (ideleEval F v x) * localClass F v (ideleEval F v y)
    simp

theorem restrictedClassMap_kills_cubes :
    CubicCharacters.cubes (Ideles F) ≤ (restrictedClassMap F).ker := by
  rintro x ⟨y, rfl⟩
  change restrictedClassMap F (y ^ 3) = 1
  ext v
  change localClass F v (ideleEval F v (y ^ 3)) = 1
  rw [map_pow]
  apply (QuotientGroup.eq_one_iff _).mpr
  exact ⟨ideleEval F v y, rfl⟩

def classComparison : D F →* RestrictedClasses F :=
  QuotientGroup.lift _ (restrictedClassMap F) (restrictedClassMap_kills_cubes F)

private theorem idele_of_coordinates (a : ∀ v, (KPHilbert.Completion F v)ˣ)
    (ha : ∀ᶠ q : HeightOneSpectrum (𝓞 F) in Filter.cofinite,
      ((a (Sum.inr q) : q.adicCompletion F) ∈ q.adicCompletionIntegers F) ∧
      (((a (Sum.inr q))⁻¹ : (q.adicCompletion F)ˣ) : q.adicCompletion F) ∈ q.adicCompletionIntegers F) :
    ∃ x : Ideles F, ∀ v, ideleEval F v x = a v := by
  let x : Ideles F :=
    { val := (fun w => (a (Sum.inl w) : w.Completion), ⟨fun q => (a (Sum.inr q) : q.adicCompletion F), ha.mono fun q h => h.1⟩)
      inv := (fun w => (((a (Sum.inl w))⁻¹ : w.Completionˣ) : w.Completion), ⟨fun q => (((a (Sum.inr q))⁻¹ : (q.adicCompletion F)ˣ) : q.adicCompletion F), ha.mono fun q h => h.2⟩)
      val_inv := by
        apply Prod.ext
        · funext w; exact (a (Sum.inl w)).val_inv
        · apply RestrictedProduct.ext
          intro q; exact (a (Sum.inr q)).val_inv
      inv_val := by
        apply Prod.ext
        · funext w; exact (a (Sum.inl w)).inv_val
        · apply RestrictedProduct.ext
          intro q; exact (a (Sum.inr q)).inv_val }
  exact ⟨x, fun v => by cases v <;> apply Units.ext <;> rfl⟩

private theorem restricted_cube_root (x : Ideles F) (hx : restrictedClassMap F x = 1) :
    x ∈ CubicCharacters.cubes (Ideles F) := by
  have hr (v : KPHilbert.Place F) : ∃ a : (KPHilbert.Completion F v)ˣ, a ^ 3 = ideleEval F v x := by
    have h := congrArg (fun y : RestrictedClasses F => y v) hx
    change localClass F v (ideleEval F v x) = 1 at h
    exact (QuotientGroup.eq_one_iff _).mp h
  choose a ha using hr
  have hint : ∀ᶠ q : HeightOneSpectrum (𝓞 F) in Filter.cofinite,
      ((a (Sum.inr q) : q.adicCompletion F) ∈ q.adicCompletionIntegers F) ∧
      (((a (Sum.inr q))⁻¹ : (q.adicCompletion F)ˣ) : q.adicCompletion F) ∈ q.adicCompletionIntegers F := by
    filter_upwards [x.val.2.property, x.inv.2.property] with q hq hqi
    have hp : (a (Sum.inr q) : q.adicCompletion F) ^ 3 = (ideleEval F (Sum.inr q) x : q.adicCompletion F) := congrArg Units.val (ha (Sum.inr q))
    have hpi : (((a (Sum.inr q))⁻¹ : (q.adicCompletion F)ˣ) : q.adicCompletion F) ^ 3 = (((ideleEval F (Sum.inr q) x)⁻¹ : (q.adicCompletion F)ˣ) : q.adicCompletion F) := by simpa using congrArg (fun u : (q.adicCompletion F)ˣ => ((u⁻¹ : (q.adicCompletion F)ˣ) : q.adicCompletion F)) (ha (Sum.inr q))
    constructor
    · change (Valued.v : Valuation (q.adicCompletion F) (WithZero (Multiplicative ℤ))) _ ≤ 1
      have hh : Valued.v ((a (Sum.inr q) : q.adicCompletion F) ^ 3) ≤ 1 := hp ▸ hq
      rw [map_pow] at hh
      exact (pow_le_one_iff (by decide : (3 : ℕ) ≠ 0)).mp hh
    · change (Valued.v : Valuation (q.adicCompletion F) (WithZero (Multiplicative ℤ))) _ ≤ 1
      have hh : Valued.v ((((a (Sum.inr q))⁻¹ : (q.adicCompletion F)ˣ) : q.adicCompletion F) ^ 3) ≤ 1 := hpi ▸ hqi
      rw [map_pow] at hh
      exact (pow_le_one_iff (by decide : (3 : ℕ) ≠ 0)).mp hh
  obtain ⟨y, hy⟩ := idele_of_coordinates F a hint
  refine ⟨y, ?_⟩
  apply Units.ext
  apply Prod.ext
  · funext w
    exact congrArg Units.val ((map_pow (ideleEval F (Sum.inl w)) y 3).trans ((congrArg (fun z : w.Completionˣ => z ^ 3) (hy (Sum.inl w))).trans (ha (Sum.inl w))))
  · apply RestrictedProduct.ext
    intro q
    exact congrArg Units.val ((map_pow (ideleEval F (Sum.inr q)) y 3).trans ((congrArg (fun z : (q.adicCompletion F)ˣ => z ^ 3) (hy (Sum.inr q))).trans (ha (Sum.inr q))))

theorem classComparison_injective : Function.Injective (classComparison F) := by
  rw [← MonoidHom.ker_eq_bot_iff]
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro d hd
  induction d using QuotientGroup.induction_on with
  | H x =>
    apply (QuotientGroup.eq_one_iff _).mpr
    apply restricted_cube_root F x
    exact hd

theorem classComparison_surjective : Function.Surjective (classComparison F) := by
  intro d
  have hreps (v : KPHilbert.Place F) : ∃ a : (KPHilbert.Completion F v)ˣ,
      localClass F v a = d v ∧
      (d v ∈ U F v → ∀ q, v = Sum.inr q →
        ∃ u : KPHilbert.LocalIntegerUnits F q,
          HEq (KPHilbert.integerUnitInclusion F q u) a) := by
    cases v with
    | inl w =>
      obtain ⟨a, ha⟩ := QuotientGroup.mk'_surjective _ (d (Sum.inl w))
      refine ⟨a, ha, ?_⟩
      intro h q hq
      cases hq
    | inr q =>
      by_cases hd : d (Sum.inr q) ∈ U F (Sum.inr q)
      · obtain ⟨a, ⟨u, rfl⟩, hu⟩ := hd
        refine ⟨KPHilbert.integerUnitInclusion F q u, hu, ?_⟩
        intro h r hr
        cases hr
        exact ⟨u, HEq.rfl⟩
      · obtain ⟨a, ha⟩ := QuotientGroup.mk'_surjective _ (d (Sum.inr q))
        exact ⟨a, ha, fun h => (hd h).elim⟩
  choose a ha hu using hreps
  have hi : ∀ᶠ q : HeightOneSpectrum (𝓞 F) in Filter.cofinite,
      (a (Sum.inr q) : q.adicCompletion F) ∈ q.adicCompletionIntegers F ∧
      (((a (Sum.inr q))⁻¹ : (q.adicCompletion F)ˣ) : q.adicCompletion F) ∈ q.adicCompletionIntegers F := by
    have hd : ∀ᶠ q : HeightOneSpectrum (𝓞 F) in Filter.cofinite, d (Sum.inr q) ∈ U F (Sum.inr q) :=
      Sum.inr_injective.tendsto_cofinite d.property
    filter_upwards [hd] with q hq
    obtain ⟨u, he⟩ := hu (Sum.inr q) hq q rfl
    have he' : KPHilbert.integerUnitInclusion F q u = a (Sum.inr q) := eq_of_heq he
    rw [← he']
    letI : ValuativeRel (q.adicCompletion F) := ClassFieldTheory.finitePlaceCompletionValuativeRel F q
    letI : (Valued.v : Valuation (q.adicCompletion F) (WithZero (Multiplicative ℤ))).Compatible := Valuation.Compatible.ofValuation _
    have mem (b : q.adicCompletion F) (hb : b ∈ (ValuativeRel.valuation (q.adicCompletion F)).integer) :
        b ∈ q.adicCompletionIntegers F := by
      rw [Valuation.mem_integer_iff, ← Valuation.vle_one_iff] at hb
      exact (Valuation.vle_one_iff (Valued.v : Valuation (q.adicCompletion F) (WithZero (Multiplicative ℤ)))).mp hb
    exact ⟨mem _ u.val.property, mem _ u.inv.property⟩
  obtain ⟨x, hx⟩ := idele_of_coordinates F a hi
  refine ⟨QuotientGroup.mk' _ x, ?_⟩
  ext v
  change localClass F v (ideleEval F v x) = d v
  rw [hx, ha]

theorem restricted_cube_quotient :
    ∃ e : D F ≃ₜ* RestrictedClasses F,
      ∀ d : D F, e d = classComparison F d := by
  have hb : Function.Bijective (classComparison F) :=
    ⟨classComparison_injective F, classComparison_surjective F⟩
  let e : D F ≃* RestrictedClasses F := MulEquiv.ofBijective (classComparison F) hb
  have hc : Continuous (classComparison F) ∧ IsOpenMap (classComparison F) :=
    DedekindZetaZeroFree.RepresentationTheory.KPGlobalCubicIdelePairingRaw.class_comparison_continuous_open F
  let h : D F ≃ₜ RestrictedClasses F :=
    e.toEquiv.toHomeomorphOfContinuousOpen hc.1 hc.2
  let e' : D F ≃ₜ* RestrictedClasses F :=
    { toMulEquiv := e
      continuous_toFun := h.continuous_toFun
      continuous_invFun := h.continuous_invFun }
  exact ⟨e', fun _ => rfl⟩

set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
theorem local_complex_trivial (w : InfinitePlace F) : Subsingleton (LocalD F (Sum.inl w)) := by
  rw [QuotientGroup.subsingleton_iff, Subgroup.eq_top_iff']
  intro u
  have roots : ∀ x : w.Completion, ∃ y, y ^ 3 = x := by
    intro x
    rcases w.isReal_or_isComplex with hw | hw
    · let e := InfinitePlace.Completion.ringEquivRealOfIsReal hw
      have hbot : Filter.Tendsto (fun y : ℝ => y ^ 3) Filter.atBot Filter.atBot := by
        simpa only [Function.comp_def, pow_succ, pow_zero, mul_one, neg_mul, mul_neg, neg_neg] using
          (Filter.tendsto_neg_atTop_atBot (G := ℝ)).comp
          ((Filter.tendsto_pow_atTop (by decide : 3 ≠ 0)).comp
            (Filter.tendsto_neg_atBot_atTop (G := ℝ)))
      obtain ⟨y, hy⟩ := ((show Continuous (fun y : ℝ => y ^ 3) from continuous_id.pow 3).surjective
        (Filter.tendsto_pow_atTop (by decide : 3 ≠ 0)) hbot) (e x)
      refine ⟨e.symm y, ?_⟩
      apply e.injective
      simpa using hy
    · let e := InfinitePlace.Completion.ringEquivComplexOfIsComplex hw
      obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (e x) (by decide : 0 < 3)
      refine ⟨e.symm y, ?_⟩
      apply e.injective
      simpa using hy
  obtain ⟨y, hy⟩ := roots u
  have hne : y ≠ 0 := by
    intro h
    apply Units.ne_zero u
    simpa [h] using hy.symm
  exact ⟨Units.mk0 y hne, Units.ext hy⟩

theorem exponent_three (d : D F) : d ^ 3 = 1 := by
  induction d using QuotientGroup.induction_on with
  | H x =>
    change (QuotientGroup.mk' _ x) ^ 3 = 1
    rw [← map_pow]
    apply (QuotientGroup.eq_one_iff _).mpr
    exact ⟨x, rfl⟩

theorem locally_compact : LocallyCompactSpace (D F) := by
  infer_instance

private theorem local_discrete (v : KPHilbert.Place F) : DiscreteTopology (LocalD F v) := by
  cases v with
  | inl w =>
    letI := local_complex_trivial F w
    infer_instance
  | inr q =>
    let K := q.adicCompletion F
    letI : ValuativeRel K := ClassFieldTheory.finitePlaceCompletionValuativeRel F q
    letI : IsNonarchimedeanLocalField K := ClassFieldTheory.finitePlaceCompletionIsNonarchimedeanLocalField F q
    obtain ⟨E, hE⟩ := LocalClassFieldTheory.exists_finiteGalois_normSubgroup_le_powMonoidHom_range K 3 (Nat.cast_ne_zero.mpr (by decide))
    letI : FiniteDimensional K (E : IntermediateField K (SeparableClosure K)) := E.finiteDimensional
    letI : IsGalois K (E : IntermediateField K (SeparableClosure K)) := E.isGalois
    have hopen : IsOpen ((powMonoidHom 3 : Kˣ →* Kˣ).range : Set Kˣ) :=
      Subgroup.isOpen_mono hE (LocalClassFieldTheory.localNormSubgroup_isOpen K (E : IntermediateField K (SeparableClosure K)))
    exact QuotientGroup.discreteTopology hopen
private theorem classCoordinates_continuous :
    Continuous (fun d : D F => (classComparison F d : ∀ v, LocalD F v)) := by
  apply continuous_pi
  intro v
  apply (QuotientGroup.isQuotientMap_mk (CubicCharacters.cubes (Ideles F))).continuous_iff.mpr
  change Continuous (fun x : Ideles F => localClass F v (ideleEval F v x))
  apply QuotientGroup.continuous_mk.comp
  apply Units.continuous_map
  cases v with
  | inl w => exact (continuous_apply w).comp continuous_fst
  | inr q => exact (RestrictedProduct.continuous_eval q).comp continuous_snd

theorem hausdorff : T2Space (D F) := by
  letI (v : KPHilbert.Place F) := local_discrete F v
  apply T2Space.of_injective_continuous (f := fun d : D F => (classComparison F d : ∀ v, LocalD F v))
  · intro x y h
    apply classComparison_injective F
    ext v
    exact congrFun h v
  · exact classCoordinates_continuous F

theorem localSymbol_congr (v : KPHilbert.Place F)
    (a b a' b' : (KPHilbert.Completion F v)ˣ)
    (ha : QuotientGroup.leftRel (CubicCharacters.cubes (KPHilbert.Completion F v)ˣ) a a')
    (hb : QuotientGroup.leftRel (CubicCharacters.cubes (KPHilbert.Completion F v)ˣ) b b') :
    KPHilbert.B3 F ζ hζ v a b = KPHilbert.B3 F ζ hζ v a' b' := by
  obtain ⟨t, ht⟩ := QuotientGroup.leftRel_apply.mp ha
  obtain ⟨u, hu⟩ := QuotientGroup.leftRel_apply.mp hb
  have ht' : a' = a * t ^ 3 := by
    change t ^ 3 = a⁻¹ * a' at ht
    rw [ht, mul_inv_cancel_left]
  have hu' : b' = b * u ^ 3 := by
    change u ^ 3 = b⁻¹ * b' at hu
    rw [hu, mul_inv_cancel_left]
  rw [ht', hu', (KPHilbert.B3_laws F ζ hζ v).1,
    (KPHilbert.B3_laws F ζ hζ v).2.1]
  rw [(KPHilbert.B3_laws F ζ hζ v).2.2.2.2.1 t (b * u ^ 3) |>.1,
    (KPHilbert.B3_laws F ζ hζ v).2.2.2.2.1 a u |>.2]
  simp

def localPairing (v : KPHilbert.Place F) (a b : LocalD F v) : rootsOfUnity 3 F :=
  Quotient.liftOn₂ a b (KPHilbert.B3 F ζ hζ v) (localSymbol_congr F ζ hζ v)

@[simp] theorem localPairing_representatives (v : KPHilbert.Place F)
    (a b : (KPHilbert.Completion F v)ˣ) :
    localPairing F ζ hζ v (localClass F v a) (localClass F v b) =
      KPHilbert.B3 F ζ hζ v a b := rfl

theorem tame_unit_isotropic (q : HeightOneSpectrum (𝓞 F))
    (hgood : ¬ KPAdelicCoverRestrictedProduct.Bad F q)
    (a b : LocalD F (Sum.inr q)) (ha : a ∈ U F (Sum.inr q))
    (hb : b ∈ U F (Sum.inr q)) :
    localPairing F ζ hζ (Sum.inr q) a b = 1 := by
  obtain ⟨a, ⟨u, rfl⟩, rfl⟩ := ha
  obtain ⟨b, ⟨w, rfl⟩, rfl⟩ := hb
  exact KPTameCompact.B3_units F q ζ hζ
    (fun h => hgood (Or.inr h)) u w

theorem pairing_finiteSupport (x y : RestrictedClasses F) :
    Function.HasFiniteMulSupport (fun v => localPairing F ζ hζ v (x v) (y v)) := by
  have hgood : ∀ᶠ v : KPHilbert.Place F in Filter.cofinite,
      ∀ q, v = Sum.inr q → ¬ KPAdelicCoverRestrictedProduct.Bad F q := by
    have hf := (KPAdelicCoverRestrictedProduct.bad_finite F).image
      (Sum.inr : HeightOneSpectrum (𝓞 F) → KPHilbert.Place F)
    filter_upwards [hf.compl_mem_cofinite] with v hv q hq
    intro hbad
    exact hv ⟨q, hbad, hq.symm⟩
  have heq : ∀ᶠ v in Filter.cofinite, localPairing F ζ hζ v (x v) (y v) = 1 := by
    filter_upwards [x.property, y.property, hgood] with v hx hy hv
    cases v with
    | inl w =>
      induction (x (Sum.inl w)) using QuotientGroup.induction_on with
      | H a =>
        induction (y (Sum.inl w)) using QuotientGroup.induction_on with
        | H b => simp [localPairing, KPHilbert.B3, KPHilbert.B6]
    | inr q => exact tame_unit_isotropic F ζ hζ q (hv q rfl) _ _ hx hy
  exact Filter.mem_cofinite.mp heq

def restrictedBeta (x y : RestrictedClasses F) : rootsOfUnity 3 F :=
  ∏ᶠ v, localPairing F ζ hζ v (x v) (y v)

def beta3 (x y : D F) : rootsOfUnity 3 F :=
  restrictedBeta F ζ hζ (classComparison F x) (classComparison F y)

theorem beta3_idele_formula (x y : Ideles F) :
    beta3 F ζ hζ (QuotientGroup.mk' _ x) (QuotientGroup.mk' _ y) =
      ∏ᶠ v, KPHilbert.B3 F ζ hζ v (ideleEval F v x) (ideleEval F v y) := by
  rfl

theorem beta3_continuous :
    letI : TopologicalSpace (rootsOfUnity 3 F) := ⊥
    Continuous (fun xy : D F × D F => beta3 F ζ hζ xy.1 xy.2) := by
  letI : TopologicalSpace (rootsOfUnity 3 F) := ⊥
  letI : DiscreteTopology (rootsOfUnity 3 F) := ⟨rfl⟩
  letI (v : KPHilbert.Place F) := local_discrete F v
  obtain ⟨e, he⟩ := restricted_cube_quotient F
  have hc : Continuous (fun xy : RestrictedClasses F × RestrictedClasses F => restrictedBeta F ζ hζ xy.1 xy.2) := by
    apply (RestrictedProduct.continuous_dom_prod (fun v => isOpen_discrete _) (fun v => isOpen_discrete _)).mpr
    intro S hS
    have hf : Sᶜ.Finite := Filter.mem_cofinite.mp (Filter.le_principal_iff.mp hS)
    let T : Set (KPHilbert.Place F) := Sᶜ ∪ Sum.inr '' {q | KPAdelicCoverRestrictedProduct.Bad F q}
    have hT : T.Finite := hf.union ((KPAdelicCoverRestrictedProduct.bad_finite F).image Sum.inr)
    have heq (xy : RestrictedProduct (LocalD F) (fun v => (U F v : Set _)) (Filter.principal S) × RestrictedProduct (LocalD F) (fun v => (U F v : Set _)) (Filter.principal S)) :
        restrictedBeta F ζ hζ (RestrictedProduct.inclusion (LocalD F) (fun v => (U F v : Set _)) hS xy.1) (RestrictedProduct.inclusion (LocalD F) (fun v => (U F v : Set _)) hS xy.2) = ∏ v ∈ hT.toFinset, localPairing F ζ hζ v (xy.1 v) (xy.2 v) := by
      unfold restrictedBeta
      simp only [RestrictedProduct.inclusion_apply]
      apply finprod_eq_prod_of_mulSupport_subset
      intro v hv
      by_contra hn
      have hn' : v ∉ T := by simpa using hn
      have hvS : v ∈ S := by simpa [T] using (fun h => hn' (Or.inl h))
      cases v with
      | inl w =>
        letI := local_complex_trivial F w
        have h1 : xy.1 (Sum.inl w) = 1 := Subsingleton.elim _ _
        have h2 : xy.2 (Sum.inl w) = 1 := Subsingleton.elim _ _
        apply hv
        change localPairing F ζ hζ (Sum.inl w) (xy.1 (Sum.inl w)) (xy.2 (Sum.inl w)) = 1
        rw [h1, h2]
        rw [← map_one (localClass F (Sum.inl w))]
        rw [localPairing_representatives]
        exact map_one (KPHilbert.squareToThree F)
      | inr q =>
        apply hv
        apply tame_unit_isotropic F ζ hζ q
        · intro hbad
          exact hn' (Or.inr ⟨q, hbad, rfl⟩)
        · exact (Filter.mem_principal.mp xy.1.property) hvS
        · exact (Filter.mem_principal.mp xy.2.property) hvS
    change Continuous (fun xy : RestrictedProduct (LocalD F) (fun v => (U F v : Set _)) (Filter.principal S) × RestrictedProduct (LocalD F) (fun v => (U F v : Set _)) (Filter.principal S) => restrictedBeta F ζ hζ (RestrictedProduct.inclusion (LocalD F) (fun v => (U F v : Set _)) hS xy.1) (RestrictedProduct.inclusion (LocalD F) (fun v => (U F v : Set _)) hS xy.2))
    simp_rw [heq]
    apply continuous_finsetProd
    intro v hv
    exact (continuous_of_discreteTopology : Continuous (fun ab : LocalD F v × LocalD F v => localPairing F ζ hζ v ab.1 ab.2)).comp
      (((RestrictedProduct.continuous_eval v).comp continuous_fst).prodMk ((RestrictedProduct.continuous_eval v).comp continuous_snd))
  have hc' := hc.comp ((e.continuous.comp continuous_fst).prodMk (e.continuous.comp continuous_snd))
  change Continuous (fun xy : D F × D F => restrictedBeta F ζ hζ (e xy.1) (e xy.2)) at hc'
  simpa only [he, beta3] using hc'

private theorem localPairing_mul_left (v : KPHilbert.Place F) (x y z : LocalD F v) :
    localPairing F ζ hζ v (x * y) z =
      localPairing F ζ hζ v x z * localPairing F ζ hζ v y z := by
  induction x using QuotientGroup.induction_on with
  | H x =>
    induction y using QuotientGroup.induction_on with
    | H y =>
      induction z using QuotientGroup.induction_on with
      | H z => exact (KPHilbert.B3_laws F ζ hζ v).1 x y z

private theorem localPairing_mul_right (v : KPHilbert.Place F) (x y z : LocalD F v) :
    localPairing F ζ hζ v x (y * z) =
      localPairing F ζ hζ v x y * localPairing F ζ hζ v x z := by
  induction x using QuotientGroup.induction_on with
  | H x =>
    induction y using QuotientGroup.induction_on with
    | H y =>
      induction z using QuotientGroup.induction_on with
      | H z => exact (KPHilbert.B3_laws F ζ hζ v).2.1 x y z

private theorem localPairing_self (v : KPHilbert.Place F) (x : LocalD F v) :
    localPairing F ζ hζ v x x = 1 := by
  induction x using QuotientGroup.induction_on with
  | H x => exact ((KPHilbert.B3_laws F ζ hζ v).2.2.2.2.2 x).1

theorem beta3_bilinear :
    (∀ x y z : D F, beta3 F ζ hζ (x * y) z = beta3 F ζ hζ x z * beta3 F ζ hζ y z) ∧
    (∀ x y z : D F, beta3 F ζ hζ x (y * z) = beta3 F ζ hζ x y * beta3 F ζ hζ x z) ∧
    (∀ x : D F, beta3 F ζ hζ x x = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y z
    unfold beta3 restrictedBeta
    rw [map_mul]
    simp only [RestrictedProduct.mul_apply, localPairing_mul_left]
    exact finprod_mul_distrib
      (pairing_finiteSupport F ζ hζ _ _) (pairing_finiteSupport F ζ hζ _ _)
  · intro x y z
    unfold beta3 restrictedBeta
    rw [map_mul]
    simp only [RestrictedProduct.mul_apply, localPairing_mul_right]
    exact finprod_mul_distrib
      (pairing_finiteSupport F ζ hζ _ _) (pairing_finiteSupport F ζ hζ _ _)
  · intro x
    simp [beta3, restrictedBeta, localPairing_self]

private theorem localPairing_radical (v : KPHilbert.Place F) (a : LocalD F v)
    (ha : ∀ b, localPairing F ζ hζ v a b = 1) : a = 1 := by
  cases v with
  | inl w => letI := local_complex_trivial F w; exact Subsingleton.elim _ _
  | inr q =>
    induction a using QuotientGroup.induction_on with
    | H a =>
      change ClassFieldTheory.powerClass (q.adicCompletion F) 3 a = 1
      apply NormalizedSymbolTransport.inverseTransport_left_nondegenerate
        (KPHilbert.finiteRootsThree F ζ hζ q)
        (ClassFieldTheory.finitePlaceAdicHilbertPairingFamily F 3 (KPHilbert.rootsThree F ζ hζ) q)
        (ClassFieldTheory.finitePlaceAdicHilbertPairingFamily_isLocallyHilbert F 3
          (KPHilbert.rootsThree F ζ hζ) q).2.2.1.1
      intro b
      induction b using QuotientGroup.induction_on with
      | H b => exact (KPHilbert.B3_canonical F ζ hζ q a b).symm.trans (ha (localClass F (Sum.inr q) b))
private theorem localPairing_one_right (v : KPHilbert.Place F) (a : LocalD F v) :
    localPairing F ζ hζ v a 1 = 1 := by
  induction a using QuotientGroup.induction_on with
  | H a =>
    change KPHilbert.B3 F ζ hζ v a 1 = 1
    have h := (KPHilbert.B3_laws F ζ hζ v).2.1 a 1 1
    have h' : KPHilbert.B3 F ζ hζ v a 1 * KPHilbert.B3 F ζ hζ v a 1 = KPHilbert.B3 F ζ hζ v a 1 := by simpa using h.symm
    exact mul_eq_left.mp h'

private theorem ideleEval_supported (q : HeightOneSpectrum (𝓞 F)) (a : (q.adicCompletion F)ˣ) (v : KPHilbert.Place F) :
    ideleEval F v (IdeleGroup.ofAdicCompletion (𝓞 F) F q a) = Pi.mulSingle (M := fun v => (KPHilbert.Completion F v)ˣ) (Sum.inr q) a v := by
  apply Units.ext
  cases v with
  | inl w =>
    change (1 : w.Completion) = _
    simp
  | inr r =>
    change RestrictedProduct.mulSingle (fun w => w.adicCompletionIntegers F) q (a : q.adicCompletion F) r = _
    by_cases h : r = q
    · subst r
      simp [RestrictedProduct.mulSingle_eq_same]
    · simp [RestrictedProduct.mulSingle_eq_of_ne, h]

theorem beta3_radical_zero (x : D F) :
    (∀ y : D F, beta3 F ζ hζ x y = 1) ↔ x = 1 := by
  constructor
  · intro hx
    apply classComparison_injective F
    rw [map_one]
    ext v
    apply localPairing_radical F ζ hζ v
    cases v with
    | inl w =>
      intro b
      letI := local_complex_trivial F w
      rw [show b = 1 from Subsingleton.elim _ _]
      exact localPairing_one_right F ζ hζ _ _
    | inr q =>
      intro b
      induction b using QuotientGroup.induction_on with
      | H b =>
        let y := IdeleGroup.ofAdicCompletion (𝓞 F) F q b
        have hy := hx (QuotientGroup.mk' _ y)
        change restrictedBeta F ζ hζ (classComparison F x) (restrictedClassMap F y) = 1 at hy
        unfold restrictedBeta at hy
        rw [finprod_eq_single _ (Sum.inr q)] at hy
        · change localPairing F ζ hζ (Sum.inr q) (classComparison F x (Sum.inr q))
            (localClass F (Sum.inr q) (ideleEval F (Sum.inr q) y)) = 1 at hy
          rw [ideleEval_supported, Pi.mulSingle_eq_same] at hy
          exact hy
        · intro w hw
          change localPairing F ζ hζ w (classComparison F x w) (localClass F w (ideleEval F w y)) = 1
          rw [ideleEval_supported, Pi.mulSingle_eq_of_ne hw, map_one]
          exact localPairing_one_right F ζ hζ _ _
  · rintro rfl y
    have h := (beta3_bilinear F ζ hζ).1 1 1 y
    have h' : beta3 F ζ hζ 1 y * beta3 F ζ hζ 1 y = beta3 F ζ hζ 1 y := by simpa using h.symm
    exact mul_eq_left.mp h'

def diagonalMatrix (y : Ideles F) : KPAdelicCoverRestrictedProduct.AdelicGL2 F where
  val := !![(y : KPAdelicCoverRestrictedProduct.Adeles F), 0; 0, 1]
  inv := !![((y⁻¹ : Ideles F) : KPAdelicCoverRestrictedProduct.Adeles F), 0; 0, 1]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]

def diagonalHom : Ideles F →* KPAdelicCoverRestrictedProduct.AdelicGL2 F where
  toFun := diagonalMatrix F
  map_one' := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diagonalMatrix]
  map_mul' x y := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [diagonalMatrix, Matrix.mul_apply, Fin.sum_univ_two]

def diagonalPGL : Ideles F →* KPAdelicCoverRestrictedProduct.AdelicPGL2 F :=
  (QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F)).comp (diagonalHom F)

def torusPullback : Subgroup
    (KPAdelicCoverRestrictedProduct.CubicPGL2Adelic F ζ hζ × Ideles F) :=
  MonoidHom.eqLocus
    ((KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ).comp (MonoidHom.fst _ _))
    ((diagonalPGL F).comp (MonoidHom.snd _ _))

abbrev E := torusPullback F ζ hζ

def torusProjection : E F ζ hζ →* Ideles F :=
  (MonoidHom.snd _ _).comp (torusPullback F ζ hζ).subtype

theorem torusProjection_surjective : Function.Surjective (torusProjection F ζ hζ) := by
  intro y
  obtain ⟨x, hx⟩ := KPAdelicCoverRestrictedProduct.pglProjection_surjective F ζ hζ (diagonalPGL F y)
  exact ⟨⟨(x, y), hx⟩, rfl⟩

theorem torusCentral_mem (z : rootsOfUnity 3 F) :
    (KPAdelicCoverRestrictedProduct.pglCentralInjection F ζ hζ z, 1) ∈
      torusPullback F ζ hζ := by
  change KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ
    (KPAdelicCoverRestrictedProduct.pglCentralInjection F ζ hζ z) = diagonalPGL F 1
  rw [map_one]
  have hz := KPAdelicCoverRestrictedProduct.pglCentralInjection_kernel F ζ hζ
  change KPAdelicCoverRestrictedProduct.pglCentralInjection F ζ hζ z ∈
    (KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ).ker
  rw [← hz]
  exact ⟨z, rfl⟩

def torusCentralInjection : rootsOfUnity 3 F →* E F ζ hζ where
  toFun z := ⟨(KPAdelicCoverRestrictedProduct.pglCentralInjection F ζ hζ z, 1),
    torusCentral_mem F ζ hζ z⟩
  map_one' := by apply Subtype.ext; simp
  map_mul' x y := by apply Subtype.ext; simp

abbrev Z := Subgroup.center (E F ζ hζ)

theorem actual_torus_commutator (x y : E F ζ hζ) :
    x * y * x⁻¹ * y⁻¹ = torusCentralInjection F ζ hζ
      (beta3 F ζ hζ
        (QuotientGroup.mk' _ (torusProjection F ζ hζ x))
        (QuotientGroup.mk' _ (torusProjection F ζ hζ y)) ^ 4) := by
  exact DedekindZetaZeroFree.RepresentationTheory.KPGlobalCubicIdelePairingRaw.cover_torus_commutator F ζ hζ x y

def iotaThree : rootsOfUnity 3 F →* ℂˣ :=
  (KPLocalCover.coefficientEmbedding F ζ hζ).comp (KPLocalCover.threeToSix F)

private theorem roots_three_pow_four (z : rootsOfUnity 3 F) : z ^ 4 = z := by
  have hz : z ^ 3 = 1 := Subtype.ext z.property
  rw [show (4 : ℕ) = 3 + 1 from rfl, pow_add, hz, pow_one, one_mul]

private theorem torusCentral_injective : Function.Injective (torusCentralInjection F ζ hζ) := by
  intro x y h
  exact KPAdelicCoverRestrictedProduct.pglCentralInjection_injective F ζ hζ
    (congrArg (fun e : E F ζ hζ => e.val.1) h)

private theorem iotaThree_injective : Function.Injective (iotaThree F ζ hζ) := by
  intro x y h
  have h' := KPLocalCover.coefficientEmbedding_injective F ζ hζ h
  exact Subtype.ext (congrArg (fun z : rootsOfUnity 6 F => (z : Fˣ)) h')

theorem commutator_annihilators (x y : E F ζ hζ) :
    Commute x y ↔ beta3 F ζ hζ
      (QuotientGroup.mk' _ (torusProjection F ζ hζ x))
      (QuotientGroup.mk' _ (torusProjection F ζ hζ y)) = 1 := by
  rw [← commutatorElement_eq_one_iff_commute, commutatorElement_def,
    actual_torus_commutator, roots_three_pow_four]
  exact (torusCentral_injective F ζ hζ).eq_iff' (map_one _)

theorem coefficient_annihilators (x y : D F) :
    iotaThree F ζ hζ (beta3 F ζ hζ x y ^ 4) = 1 ↔ beta3 F ζ hζ x y = 1 := by
  rw [roots_three_pow_four]
  exact (iotaThree_injective F ζ hζ).eq_iff' (map_one _)

theorem torus_center : Z F ζ hζ =
    (CubicCharacters.cubes (Ideles F)).comap (torusProjection F ζ hζ) := by
  ext x
  change x ∈ Subgroup.center (E F ζ hζ) ↔
    torusProjection F ζ hζ x ∈ CubicCharacters.cubes (Ideles F)
  rw [← QuotientGroup.eq_one_iff (N := CubicCharacters.cubes (Ideles F))
    (torusProjection F ζ hζ x)]
  rw [← beta3_radical_zero F ζ hζ]
  constructor
  · intro hx d
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (CubicCharacters.cubes (Ideles F)) d
    obtain ⟨y, rfl⟩ := torusProjection_surjective F ζ hζ y
    apply (commutator_annihilators F ζ hζ x y).mp
    exact (show Commute y x from (Subgroup.mem_center_iff.mp hx y)).symm
  · intro hx
    apply Subgroup.mem_center_iff.mpr
    intro y
    exact ((commutator_annihilators F ζ hζ x y).mpr (hx _)).symm.eq

def AdmissibleS (S : Finset (KPHilbert.Place F)) : Prop :=
  (∀ w : InfinitePlace F, Sum.inl w ∈ S) ∧
  (∀ q : HeightOneSpectrum (𝓞 F), KPAdelicCoverRestrictedProduct.Bad F q → Sum.inr q ∈ S)

abbrev FiniteSClasses (S : Finset (KPHilbert.Place F)) :=
  (v : {v : KPHilbert.Place F // v ∈ S}) → LocalD F v.val

abbrev ExteriorValuations (S : Finset (KPHilbert.Place F)) :=
  Multiplicative ({v : KPHilbert.Place F // v ∉ S} →₀ ZMod 3)

@[instance_reducible] def exteriorValuationsTopology (S : Finset (KPHilbert.Place F)) :
    TopologicalSpace (ExteriorValuations F S) := ⊥

attribute [local instance] exteriorValuationsTopology

abbrev LocalValuationClasses (v : KPHilbert.Place F) := LocalD F v ⧸ U F v

theorem unitValuation_congr (q : HeightOneSpectrum (𝓞 F))
    (hgood : ¬ KPAdelicCoverRestrictedProduct.Bad F q)
    (u : U F (Sum.inr q)) (a b : LocalD F (Sum.inr q))
    (hab : QuotientGroup.leftRel (U F (Sum.inr q)) a b) :
    localPairing F ζ hζ (Sum.inr q) u.val a =
      localPairing F ζ hζ (Sum.inr q) u.val b := by
  have hmul : a⁻¹ * b ∈ U F (Sum.inr q) := QuotientGroup.leftRel_apply.mp hab
  have hiso := tame_unit_isotropic F ζ hζ q hgood u.val _ u.property hmul
  have heq := localPairing_mul_right F ζ hζ (Sum.inr q) u.val a (a⁻¹ * b)
  simpa [hiso] using heq.symm

def unitValuationPairing (q : HeightOneSpectrum (𝓞 F))
    (hgood : ¬ KPAdelicCoverRestrictedProduct.Bad F q)
    (u : U F (Sum.inr q)) (a : LocalValuationClasses F (Sum.inr q)) : rootsOfUnity 3 F :=
  Quotient.liftOn a (fun b => localPairing F ζ hζ (Sum.inr q) u.val b)
    (unitValuation_congr F ζ hζ q hgood u)

theorem tame_unit_valuation_perfect (q : HeightOneSpectrum (𝓞 F))
    (hgood : ¬ KPAdelicCoverRestrictedProduct.Bad F q) :
    (∀ χ : LocalValuationClasses F (Sum.inr q) →* rootsOfUnity 3 F,
      ∃! u : U F (Sum.inr q), ∀ a,
        unitValuationPairing F ζ hζ q hgood u a = χ a) ∧
    (∀ χ : U F (Sum.inr q) →* rootsOfUnity 3 F,
      ∃! a : LocalValuationClasses F (Sum.inr q), ∀ u,
        unitValuationPairing F ζ hζ q hgood u a = χ u) := by
  exact DedekindZetaZeroFree.RepresentationTheory.KPGlobalCubicIdelePairingRaw.tame_arithmetic_unit_valuation_duality F ζ hζ q hgood

end
end DedekindZetaZeroFree.KPGlobalCubicIdelePairing

end

-- Begin source: DedekindZetaZeroFree.Adeles.Characters.PrincipalCubicLagrangian
section








section

open scoped NumberField Classical BigOperators
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.RepresentationTheory.KPPrincipalCubic
noncomputable section
set_option autoImplicit false
variable (F : Type) [Field F] [NumberField F]

def rawPrincipalClass : Fˣ →* KPGlobalCubicIdelePairing.D F :=
  (QuotientGroup.mk' (CubicCharacters.cubes (KPGlobalCubicIdelePairing.Ideles F))).comp
    (IdeleGroup.unitEmbedding (𝓞 F) F)

def rawFinitePrimes (S : Finset (KPHilbert.Place F)) : Finset (HeightOneSpectrum (𝓞 F)) :=
  S.biUnion (fun v => match v with | Sum.inl _ => ∅ | Sum.inr q => {q})

abbrev rawSUnits (S : Finset (KPHilbert.Place F)) :=
  (rawFinitePrimes F S : Set (HeightOneSpectrum (𝓞 F))).unit F

def rawClassKillingS (S : Finset (KPHilbert.Place F)) : Prop :=
  KPGlobalCubicIdelePairing.AdmissibleS F S ∧
  (∀ q : HeightOneSpectrum (𝓞 F), (6 : 𝓞 F) ∈ q.asIdeal → Sum.inr q ∈ S) ∧
  Subsingleton (ClassGroup
    ((rawFinitePrimes F S : Set (HeightOneSpectrum (𝓞 F))).integer F))

def rawFiniteClass (S : Finset (KPHilbert.Place F)) :
    Fˣ →* KPGlobalCubicIdelePairing.FiniteSClasses F S where
  toFun a v := KPGlobalCubicIdelePairing.localClass F v.val
    (Units.map (algebraMap F (KPHilbert.Completion F v.val)).toMonoidHom a)
  map_one' := by ext v; simp
  map_mul' a b := by ext v; simp

def rawBetaS (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (S : Finset (KPHilbert.Place F))
    (x y : KPGlobalCubicIdelePairing.FiniteSClasses F S) : rootsOfUnity 3 F :=
  ∏ v ∈ S.attach, KPGlobalCubicIdelePairing.localPairing F ζ hζ v.val (x v) (y v)

end
end DedekindZetaZeroFree.RepresentationTheory.KPPrincipalCubic

end

section

namespace DedekindZetaZeroFree.RepresentationTheory.KPPrincipalCubic
noncomputable section
open scoped NumberField
open NumberField
set_option autoImplicit false

theorem principal_pairing_trivial (F : Type) [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (a b : Fˣ) :
    KPGlobalCubicIdelePairing.beta3 F ζ hζ
      (rawPrincipalClass F a) (rawPrincipalClass F b) = 1 := by
  change KPGlobalCubicIdelePairing.beta3 F ζ hζ
    (QuotientGroup.mk' _ (IdeleGroup.unitEmbedding (𝓞 F) F a))
    (QuotientGroup.mk' _ (IdeleGroup.unitEmbedding (𝓞 F) F b)) = 1
  rw [KPGlobalCubicIdelePairing.beta3_idele_formula]
  convert (KPHilbert.B3_productFormula F ζ hζ a b).2 using 1
  apply finprod_congr
  intro v
  cases v <;> rfl

end
end DedekindZetaZeroFree.RepresentationTheory.KPPrincipalCubic

end

section
open scoped NumberField Classical BigOperators
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.RepresentationTheory.KPPrincipalCubic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
 theorem mem_fp (F : Type) [Field F] [NumberField F]
    (S : Finset (KPHilbert.Place F)) (q : HeightOneSpectrum (𝓞 F)) :
    q ∈ rawFinitePrimes F S ↔ Sum.inr q ∈ S := by
  simp only [rawFinitePrimes, Finset.mem_biUnion]
  constructor
  · rintro ⟨v, hv, h⟩
    cases v with
    | inl w => simp at h
    | inr r => simp only [Finset.mem_singleton] at h; subst r; exact hv
  · intro h; exact ⟨Sum.inr q, h, by simp⟩
 def data (F : Type) [Field F] [NumberField F] (ζ : F)
    (hζ : IsPrimitiveRoot ζ 12) (S : Finset (KPHilbert.Place F))
    (hS : rawClassKillingS F S) : SArithmeticData F where
  zeta12 := ζ
  primitive_zeta12 := hζ
  Sf := rawFinitePrimes F S
  S₀ := ∅
  bad_subset := Finset.empty_subset _
  modulus := ⊤
  modulus_ne_zero := top_ne_bot
  above_six q hq := (mem_fp F S q).mpr (hS.2.1 q hq)
  modulus_support q hq := False.elim (q.isPrime.ne_top (top_le_iff.mp hq))
 def classesEquiv (F : Type) [Field F] [NumberField F] (ζ : F)
    (hζ : IsPrimitiveRoot ζ 12) (S : Finset (KPHilbert.Place F))
    (hS : rawClassKillingS F S) :
    KPGlobalCubicIdelePairing.FiniteSClasses F S ≃*
      SArithmeticData.Vn F (data F ζ hζ S hS) 3 where
  toFun x := by
    intro v
    cases v with
    | inl w => exact x ⟨Sum.inl w, hS.1.1 w⟩
    | inr q => exact x ⟨Sum.inr q.val, (mem_fp F S q.val).mp q.property⟩
  invFun y := by
    rintro ⟨v,hv⟩
    cases v with
    | inl w => exact y (Sum.inl w)
    | inr q => exact y (Sum.inr ⟨q, (mem_fp F S q).mpr hv⟩)
  left_inv x := by ext ⟨v,hv⟩; cases v <;> rfl
  right_inv y := by ext v; cases v <;> rfl
  map_mul' x y := by ext v; cases v <;> rfl
private theorem classes_unit (F : Type) [Field F] [NumberField F] (ζ : F)
    (hζ : IsPrimitiveRoot ζ 12) (S : Finset (KPHilbert.Place F))
    (hS : rawClassKillingS F S) (u : rawSUnits F S) :
    classesEquiv F ζ hζ S hS (rawFiniteClass F S u.val) =
      SArithmeticData.GaussCorrection.unitPrimeHom (data F ζ hζ S hS) 3 u := by
  ext v; cases v <;> rfl
private theorem local_compare (F : Type) [Field F] [NumberField F] (ζ : F)
    (hζ : IsPrimitiveRoot ζ 12) (S : Finset (KPHilbert.Place F))
    (hS : rawClassKillingS F S) (q : HeightOneSpectrum (𝓞 F))
    (a b : KPGlobalCubicIdelePairing.LocalD F (Sum.inr q)) :
    KPGlobalCubicIdelePairing.localPairing F ζ hζ (Sum.inr q) a b =
      (data F ζ hζ S hS).actualLocalHilbert q 3 (Or.inr (Or.inl rfl)) a b := by
  induction a using QuotientGroup.induction_on with
  | H a =>
    induction b using QuotientGroup.induction_on with
    | H b =>
      change KPHilbert.B3 F ζ hζ (Sum.inr q) a b = _
      rw [KPHilbert.B3_canonical]
      rfl
private theorem pairing_compare (F : Type) [Field F] [NumberField F] (ζ : F)
    (hζ : IsPrimitiveRoot ζ 12) (S : Finset (KPHilbert.Place F))
    (hS : rawClassKillingS F S) (x y : KPGlobalCubicIdelePairing.FiniteSClasses F S) :
    rawBetaS F ζ hζ S x y =
      (data F ζ hζ S hS).H_Sn 3 (Or.inr (Or.inl rfl))
        (classesEquiv F ζ hζ S hS x) (classesEquiv F ζ hζ S hS y) := by
  let A := data F ζ hζ S hS
  unfold rawBetaS
  rw [SArithmeticData.H_Sn_apply]
  symm
  let i (q : ↥A.Sf) : ↥S := ⟨Sum.inr q.val, (mem_fp F S q.val).mp q.property⟩
  apply Finset.prod_bij_ne_one (fun q _ _ => i q)
  · intros; exact Finset.mem_attach _ _
  · intro a ha hna b hb hnb hab
    apply Subtype.ext
    exact Sum.inr_injective (congrArg Subtype.val hab)
  · rintro ⟨v,hv⟩ hmem hn
    cases v with
    | inl w =>
      exfalso
      apply hn
      induction (x ⟨Sum.inl w,hv⟩) using QuotientGroup.induction_on with
      | H a =>
        induction (y ⟨Sum.inl w,hv⟩) using QuotientGroup.induction_on with
        | H b => simp [KPGlobalCubicIdelePairing.localPairing, KPHilbert.B3, KPHilbert.B6, KPHilbert.squareToThree]
    | inr q =>
      let a : ↥A.Sf := ⟨q, (mem_fp F S q).mpr hv⟩
      have hna : A.actualLocalHilbert a.val 3 (Or.inr (Or.inl rfl))
          (classesEquiv F ζ hζ S hS x (Sum.inr a))
          (classesEquiv F ζ hζ S hS y (Sum.inr a)) ≠ 1 := by
        rw [← local_compare F ζ hζ S hS]
        exact hn
      exact ⟨a, Finset.mem_univ _, hna, rfl⟩
  · intro a ha hna
    exact (local_compare F ζ hζ S hS a.val (x (i a)) (y (i a))).symm
private theorem prime_criterion {F : Type} [Field F] [NumberField F]
    (A : SArithmeticData F) (hCl : Subsingleton (ClassGroup A.R))
    (x : SArithmeticData.Vn F A 3) :
    (∀ u : A.U, A.H_Sn 3 (Or.inr (Or.inl rfl)) x
      (SArithmeticData.GaussCorrection.unitPrimeHom A 3 u) = 1) ↔
      ∃ u : A.U, SArithmeticData.GaussCorrection.unitPrimeHom A 3 u = x := by
  let P := A.H_Sn 3 (Or.inr (Or.inl rfl))
  let E := SArithmeticData.GaussCorrection.primeUnitImage A 3
  have hE (e : SArithmeticData.Vn F A 3) : e ∈ E ↔
      ∃ u : A.U, SArithmeticData.GaussCorrection.unitPrimeHom A 3 u = e := by
    constructor
    · rintro ⟨q,hq⟩
      induction q using QuotientGroup.induction_on with
      | H u => exact ⟨u,hq⟩
    · rintro ⟨u,rfl⟩
      exact ⟨QuotientGroup.mk' _ u,rfl⟩
  have hi := SArithmeticData.GaussCorrection.primeUnitImage_isotropic A 3 (Or.inr rfl)
  constructor
  · intro hx
    obtain ⟨B, hc, hBi, hs⟩ :=
      SArithmeticData.GaussCorrection.actualPrimeComplement A hCl 3 (Or.inr rfl)
    obtain ⟨⟨e,b⟩, hab, _⟩ := hs x
    have hx' (y : SArithmeticData.Vn F A 3) (hy : y ∈ E) : P y x = 1 := by
      obtain ⟨u,rfl⟩ := (hE y).mp hy
      rw [SArithmeticData.GaussCorrection.actualPrime_skew, hx u, inv_one]
    have hb (y : SArithmeticData.Vn F A 3) (hy : y ∈ E) : P y b.val = 1 := by
      have := hx' y hy
      rw [← hab, map_mul, hi y hy e e.property, one_mul] at this
      exact this
    have hb1 : b.val = 1 := by
      apply SArithmeticData.GaussCorrection.actualPrime_right_nondegenerate A 3 (Or.inr rfl)
      intro y
      obtain ⟨⟨a,c⟩, hay, _⟩ := hs y
      rw [← hay]
      change P (a.val * c.val) b.val = 1
      rw [SArithmeticData.H_Sn_mul_left, hb a.val a.property, hBi c.val c.property b.val b.property, mul_one]
    apply (hE x).mp
    rw [← hab, hb1, mul_one]
    exact e.property
  · rintro ⟨u,rfl⟩ v
    exact hi _ ((hE _).mpr ⟨u,rfl⟩) _ ((hE _).mpr ⟨v,rfl⟩)

theorem finite_sunit_orthogonality_iff (F : Type) [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (S : Finset (KPHilbert.Place F))
    (hS : rawClassKillingS F S) (x : KPGlobalCubicIdelePairing.FiniteSClasses F S) :
    (∀ u : rawSUnits F S, rawBetaS F ζ hζ S x (rawFiniteClass F S u.val) = 1) ↔
      ∃ u : rawSUnits F S, rawFiniteClass F S u.val = x := by
  have hc := prime_criterion (data F ζ hζ S hS) hS.2.2 (classesEquiv F ζ hζ S hS x)
  constructor
  · intro hx
    obtain ⟨u,hu⟩ := hc.mp (by
      intro u
      rw [← classes_unit, ← pairing_compare]
      exact hx u)
    refine ⟨u, (classesEquiv F ζ hζ S hS).injective ?_⟩
    rw [classes_unit]
    exact hu
  · rintro ⟨u,rfl⟩ v
    rw [pairing_compare, classes_unit, classes_unit]
    exact hc.mpr ⟨u,(classes_unit F ζ hζ S hS u).symm⟩ v
end
end DedekindZetaZeroFree.RepresentationTheory.KPPrincipalCubic

end

section

open scoped NumberField Classical BigOperators nonZeroDivisors
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.RepresentationTheory.KPPrincipalCubic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
variable (F : Type) [Field F] [NumberField F]

private lemma finite_mem (S : Finset (KPHilbert.Place F)) (q : HeightOneSpectrum (𝓞 F)) :
    q ∈ rawFinitePrimes F S ↔ Sum.inr q ∈ S := by
  simp only [rawFinitePrimes, Finset.mem_biUnion]
  constructor
  · rintro ⟨v, hv, hq⟩
    cases v with
    | inl w => simp at hq
    | inr p => simpa using (Finset.mem_singleton.mp hq) ▸ hv
  · intro h; exact ⟨Sum.inr q, h, by simp⟩

private lemma principal_unit (S : Finset (KPHilbert.Place F)) (u : rawSUnits F S)
    (v : KPHilbert.Place F) (hv : v ∉ S) :
    KPGlobalCubicIdelePairing.classComparison F (rawPrincipalClass F u.val) v ∈
      KPGlobalCubicIdelePairing.U F v := by
  cases v with
  | inl w => exact Subgroup.mem_top _
  | inr q =>
    have hu := u.property q (by simpa [finite_mem] using hv)
    letI : ValuativeRel (q.adicCompletion F) := ClassFieldTheory.finitePlaceCompletionValuativeRel F q
    letI : (Valued.v : Valuation (q.adicCompletion F) (WithZero (Multiplicative ℤ))).Compatible := Valuation.Compatible.ofValuation _
    let z := Units.map (algebraMap F (q.adicCompletion F)).toMonoidHom u.val
    have hz : ValuativeRel.valuation (q.adicCompletion F) (z : q.adicCompletion F) = 1 := by
      rw [← (ValuativeRel.isEquiv (Valued.v : Valuation (q.adicCompletion F) (WithZero (Multiplicative ℤ))) (ValuativeRel.valuation (q.adicCompletion F))).eq_one_iff_eq_one]
      change Valued.v (algebraMap F (q.adicCompletion F) (u.val : F)) = 1
      exact (q.valuedAdicCompletion_eq_valuation' (u.val : F)).trans hu
    have mem (a : (q.adicCompletion F)ˣ) (ha : ValuativeRel.valuation _ (a : q.adicCompletion F) = 1) :
        (a : q.adicCompletion F) ∈ (ValuativeRel.valuation (q.adicCompletion F)).integer := by
      rw [Valuation.mem_integer_iff, ha]
    let w : KPHilbert.LocalIntegerUnits F q :=
      ⟨⟨(z : q.adicCompletion F), mem z hz⟩,
       ⟨((z⁻¹ : (q.adicCompletion F)ˣ) : q.adicCompletion F), mem z⁻¹ (by simpa using congrArg Inv.inv hz)⟩,
       by apply Subtype.ext; exact z.val_inv,
       by apply Subtype.ext; exact z.inv_val⟩
    exact ⟨_, ⟨w, rfl⟩, rfl⟩
private lemma exists_classkill (T : Finset (KPHilbert.Place F)) :
    ∃ S : Finset (KPHilbert.Place F), T ⊆ S ∧ rawClassKillingS F S := by
  let bad := (KPAdelicCoverRestrictedProduct.bad_finite F).toFinset
  obtain ⟨Sf, hSf, hsix, _, hp⟩ := exists_principalizing_finite_set F
    (rawFinitePrimes F T ∪ bad) ⊤ top_ne_bot
  let S := (Finset.univ : Finset (InfinitePlace F)).image Sum.inl ∪ Sf.image Sum.inr
  have hfin : rawFinitePrimes F S = Sf := by
    ext q
    rw [finite_mem]
    simp [S]
  have hCl : Subsingleton (ClassGroup ((Sf : Set (HeightOneSpectrum (𝓞 F))).integer F)) := by
    have hOne : ∀ C : ClassGroup ((Sf : Set (HeightOneSpectrum (𝓞 F))).integer F), C = 1 := by
      intro C
      refine ClassGroup.induction F (fun I => ?_) C
      obtain ⟨a, ha⟩ := hp _ I.isUnit
      apply ClassGroup.mk_eq_one_iff.mpr
      rw [show (I : Submodule ((Sf : Set (HeightOneSpectrum (𝓞 F))).integer F) F) = Submodule.span _ {(a : F)} by
        change ((I : FractionalIdeal ((Sf : Set (HeightOneSpectrum (𝓞 F))).integer F)⁰ F) : Submodule ((Sf : Set (HeightOneSpectrum (𝓞 F))).integer F) F) = _
        rw [ha, FractionalIdeal.coe_spanSingleton]]
      exact ⟨⟨(a : F), rfl⟩⟩
    exact ⟨fun C D => (hOne C).trans (hOne D).symm⟩
  refine ⟨S, ?_, ⟨⟨?_, ?_⟩, ?_, ?_⟩⟩
  · intro v hv
    cases v with
    | inl w => simp [S]
    | inr q =>
      have hq : q ∈ Sf := hSf (Finset.mem_union_left _ ((finite_mem F T q).mpr hv))
      simp [S, hq]
  · intro w; simp [S]
  · intro q hq
    have hm : q ∈ Sf := hSf (Finset.mem_union_right _ (by simpa [bad] using hq))
    simp [S, hm]
  · intro q hq; simp [S, hsix q hq]
  · change Subsingleton (ClassGroup ((rawFinitePrimes F S : Set (HeightOneSpectrum (𝓞 F))).integer F))
    rw [hfin]; exact hCl

private lemma principal_closed :
    IsClosed ((rawPrincipalClass F).range : Set (KPGlobalCubicIdelePairing.D F)) := by
  apply (QuotientGroup.isQuotientMap_mk (CubicCharacters.cubes (KPGlobalCubicIdelePairing.Ideles F))).isClosed_preimage.mp
  have heq : (QuotientGroup.mk ⁻¹' ((rawPrincipalClass F).range : Set (KPGlobalCubicIdelePairing.D F))) =
      (KPCubicIdele.rationalCubes F : Set _) := by
    ext x
    change (∃ a : Fˣ, rawPrincipalClass F a = QuotientGroup.mk x) ↔ x ∈ KPCubicIdele.rationalCubes F
    rw [KPCubicIdele.mem_rationalCubes_iff]
    constructor
    · rintro ⟨a, ha⟩
      have hmem : x / IdeleGroup.unitEmbedding (𝓞 F) F a ∈ CubicCharacters.cubes (KPGlobalCubicIdelePairing.Ideles F) := QuotientGroup.eq_iff_div_mem.mp ha.symm
      obtain ⟨b, hb⟩ := hmem
      refine ⟨a, b, ?_⟩
      change b ^ 3 = x / IdeleGroup.unitEmbedding (𝓞 F) F a at hb
      rw [hb]; simp
    · rintro ⟨a, b, rfl⟩
      refine ⟨a, ?_⟩
      change QuotientGroup.mk' _ _ = QuotientGroup.mk' _ _
      rw [map_mul, show QuotientGroup.mk' (CubicCharacters.cubes (KPGlobalCubicIdelePairing.Ideles F)) (b ^ 3) = 1 from (QuotientGroup.eq_one_iff _).mpr ⟨b, rfl⟩, mul_one]
  rw [heq]
  exact KPCubicIdele.rationalCubes_isClosed F

private lemma beta_finite (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (S : Finset (KPHilbert.Place F)) (hS : KPGlobalCubicIdelePairing.AdmissibleS F S)
    (x : KPGlobalCubicIdelePairing.D F)
    (hxu : ∀ v, v ∉ S → KPGlobalCubicIdelePairing.classComparison F x v ∈ KPGlobalCubicIdelePairing.U F v)
    (u : rawSUnits F S) :
    KPGlobalCubicIdelePairing.beta3 F ζ hζ x (rawPrincipalClass F u.val) =
      rawBetaS F ζ hζ S (fun v => KPGlobalCubicIdelePairing.classComparison F x v.val) (rawFiniteClass F S u.val) := by
  have hout (v : KPHilbert.Place F) (hv : v ∉ S) :
      KPGlobalCubicIdelePairing.localPairing F ζ hζ v
        (KPGlobalCubicIdelePairing.classComparison F x v)
        (KPGlobalCubicIdelePairing.classComparison F (rawPrincipalClass F u.val) v) = 1 := by
    cases v with
    | inl w => exact False.elim (hv (hS.1 w))
    | inr q =>
      exact KPGlobalCubicIdelePairing.tame_unit_isotropic F ζ hζ q
        (fun h => hv (hS.2 q h)) _ _ (hxu _ hv) (principal_unit F S u _ hv)
  unfold KPGlobalCubicIdelePairing.beta3 KPGlobalCubicIdelePairing.restrictedBeta
  rw [finprod_eq_prod_of_mulSupport_subset _ (by
    intro v hv
    by_contra hn
    exact hv (hout v hn))]
  unfold rawBetaS
  rw [← Finset.prod_attach S]
  apply Finset.prod_congr rfl
  intro v hv
  rcases v with ⟨v, hv⟩
  cases v <;> rfl

theorem principal_of_finite_orthogonality (F : Type) [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (hfinite : ∀ (S : Finset (KPHilbert.Place F)), rawClassKillingS F S →
      ∀ x : KPGlobalCubicIdelePairing.FiniteSClasses F S,
        (∀ u : rawSUnits F S, rawBetaS F ζ hζ S x (rawFiniteClass F S u.val) = 1) →
          ∃ u : rawSUnits F S, rawFiniteClass F S u.val = x)
    (x : KPGlobalCubicIdelePairing.D F)
    (hx : ∀ a : Fˣ, KPGlobalCubicIdelePairing.beta3 F ζ hζ x (rawPrincipalClass F a) = 1) :
    ∃ a : Fˣ, rawPrincipalClass F a = x := by
  obtain ⟨e, he⟩ := KPGlobalCubicIdelePairing.restricted_cube_quotient F
  let z := KPGlobalCubicIdelePairing.classComparison F x
  let T := (Filter.mem_cofinite.mp z.property).toFinset
  have hT : ∀ v, v ∉ T → z v ∈ KPGlobalCubicIdelePairing.U F v := by
    intro v hv
    by_contra h
    apply hv
    exact (Filter.mem_cofinite.mp z.property).mem_toFinset.mpr h
  have approx (I : Finset (KPHilbert.Place F)) :
      ∃ a : Fˣ, (∀ v ∈ I, KPGlobalCubicIdelePairing.classComparison F (rawPrincipalClass F a) v = z v) ∧
        ∀ v, v ∉ T → KPGlobalCubicIdelePairing.classComparison F (rawPrincipalClass F a) v ∈ KPGlobalCubicIdelePairing.U F v := by
    obtain ⟨S, hS, hkill⟩ := exists_classkill F (I ∪ T)
    have hxu : ∀ v, v ∉ S → z v ∈ KPGlobalCubicIdelePairing.U F v := by
      intro v hv
      exact hT v (fun h => hv (hS (Finset.mem_union_right _ h)))
    obtain ⟨u, hu⟩ := hfinite S hkill (fun v => z v.val) (fun u => by
      rw [← beta_finite F ζ hζ S hkill.1 x hxu u]
      exact hx u.val)
    have hucoord (v : KPHilbert.Place F) (hv : v ∈ S) :
        KPGlobalCubicIdelePairing.classComparison F (rawPrincipalClass F u.val) v = z v := by
      have h := congrFun hu ⟨v, hv⟩
      cases v <;> exact h
    refine ⟨u.val, ?_, ?_⟩
    · intro v hv; exact hucoord v (hS (Finset.mem_union_left _ hv))
    · intro v hv
      by_cases hvs : v ∈ S
      · rw [hucoord v hvs]; exact hT v hv
      · exact principal_unit F S u v hvs
  let A : (v : KPHilbert.Place F) → Set (KPGlobalCubicIdelePairing.LocalD F v) := fun v => (KPGlobalCubicIdelePairing.U F v : Set _)
  let Stage := RestrictedProduct (KPGlobalCubicIdelePairing.LocalD F) A (Filter.principal (T : Set _)ᶜ)
  let inc : Stage → KPGlobalCubicIdelePairing.RestrictedClasses F :=
    RestrictedProduct.inclusion _ A (Filter.le_principal_iff.mpr T.finite_toSet.compl_mem_cofinite)
  let zz : Stage := ⟨z, hT⟩
  have hzclosed : IsClosed (e '' ((rawPrincipalClass F).range : Set _)) :=
    e.toHomeomorph.isClosedMap _ (principal_closed F)
  have hsclosed : IsClosed (inc ⁻¹' (e '' ((rawPrincipalClass F).range : Set _))) :=
    hzclosed.preimage (RestrictedProduct.continuous_inclusion (Filter.le_principal_iff.mpr T.finite_toSet.compl_mem_cofinite))
  have hcl : zz ∈ closure (inc ⁻¹' (e '' ((rawPrincipalClass F).range : Set _))) := by
    rw [mem_closure_iff_nhds]
    intro N hN
    have hn := (RestrictedProduct.isEmbedding_coe_of_principal (R := KPGlobalCubicIdelePairing.LocalD F) (A := A) (S := (T : Set _)ᶜ)).isInducing.nhds_eq_comap zz
    rw [hn, Filter.mem_comap] at hN
    obtain ⟨M, hM, hMN⟩ := hN
    rw [nhds_pi, Filter.mem_pi'] at hM
    obtain ⟨I, t, ht, hMt⟩ := hM
    obtain ⟨a, ha, hau⟩ := approx I
    let aa : Stage := ⟨KPGlobalCubicIdelePairing.classComparison F (rawPrincipalClass F a), hau⟩
    refine ⟨aa, hMN (hMt ?_), ?_⟩
    · intro v hv
      change KPGlobalCubicIdelePairing.classComparison F (rawPrincipalClass F a) v ∈ t v
      rw [ha v hv]
      exact mem_of_mem_nhds (ht v)
    · exact ⟨rawPrincipalClass F a, ⟨a, rfl⟩, he _⟩
  rw [hsclosed.closure_eq] at hcl
  obtain ⟨b, hb, hbe⟩ := hcl
  have hbx : b = x := e.injective (hbe.trans (he x).symm)
  exact hbx ▸ hb

end
end DedekindZetaZeroFree.RepresentationTheory.KPPrincipalCubic

end

section

open scoped NumberField Classical BigOperators nonZeroDivisors
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.KPGlobalPrincipalCubicLagrangian

noncomputable section
set_option autoImplicit false

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

def principalClass : Fˣ →* KPGlobalCubicIdelePairing.D F :=
  (QuotientGroup.mk' (CubicCharacters.cubes (KPGlobalCubicIdelePairing.Ideles F))).comp
    (IdeleGroup.unitEmbedding (𝓞 F) F)

def A : Subgroup (KPGlobalCubicIdelePairing.D F) := (principalClass F).range

def annihilator (H : Subgroup (KPGlobalCubicIdelePairing.D F)) :
    Set (KPGlobalCubicIdelePairing.D F) :=
  {x | ∀ y ∈ H, KPGlobalCubicIdelePairing.beta3 F ζ hζ x y = 1}

include ζ hζ

theorem principal_discrete : DiscreteTopology (A F) := by
  letI := KPGlobalCubicIdelePairing.hausdorff F
  letI := KPGlobalCubicIdelePairing.locally_compact F
  have hclosed : IsClosed (A F : Set (KPGlobalCubicIdelePairing.D F)) := by
    apply (QuotientGroup.isQuotientMap_mk
      (CubicCharacters.cubes (KPGlobalCubicIdelePairing.Ideles F))).isClosed_preimage.mp
    have heq : (QuotientGroup.mk ⁻¹' (A F : Set (KPGlobalCubicIdelePairing.D F))) =
        (KPCubicIdele.rationalCubes F : Set _) := by
      ext x
      change (∃ a : Fˣ, principalClass F a = QuotientGroup.mk x) ↔ _
      change (∃ a : Fˣ, principalClass F a = QuotientGroup.mk x) ↔
        x ∈ KPCubicIdele.rationalCubes F
      rw [KPCubicIdele.mem_rationalCubes_iff]
      constructor
      · rintro ⟨a, ha⟩
        have hmem : x / IdeleGroup.unitEmbedding (𝓞 F) F a ∈
            CubicCharacters.cubes (KPGlobalCubicIdelePairing.Ideles F) :=
          QuotientGroup.eq_iff_div_mem.mp ha.symm
        obtain ⟨b, hb⟩ := hmem
        refine ⟨a, b, ?_⟩
        change b ^ 3 = x / IdeleGroup.unitEmbedding (𝓞 F) F a at hb
        rw [hb]
        simp
      · rintro ⟨a, b, rfl⟩
        refine ⟨a, ?_⟩
        change QuotientGroup.mk' _ _ = QuotientGroup.mk' _ _
        rw [map_mul, show QuotientGroup.mk' (CubicCharacters.cubes
          (KPGlobalCubicIdelePairing.Ideles F)) (b ^ 3) = 1 from
          (QuotientGroup.eq_one_iff _).mpr ⟨b, rfl⟩, mul_one]
    rw [heq]
    exact KPCubicIdele.rationalCubes_isClosed F
  letI : LocallyCompactSpace (A F) := hclosed.locallyCompactSpace
  letI : Countable F := (Module.Free.chooseBasis ℚ F).repr.injective.countable
  letI : Countable Fˣ := Units.val_injective.countable
  letI : Countable (A F) := (principalClass F).rangeRestrict_surjective.countable
  obtain ⟨a, b, hb⟩ := nonempty_interior_of_iUnion_of_closed
    (f := fun a : A F => ({a} : Set (A F))) (fun _ => isClosed_singleton)
    (by ext x; simp)
  have ha : IsOpen ({a} : Set (A F)) := by
    have hi := interior_subset hb
    have heq : interior ({a} : Set (A F)) = {a} := by
      apply Set.Subset.antisymm interior_subset
      have hba : b = a := hi
      simpa [hba] using hb
    rw [← heq]
    exact isOpen_interior
  exact discreteTopology_iff_isOpen_singleton_one.mpr (by
    have h := ha.preimage (continuous_const_mul a)
    have heq : (fun x : A F => a * x) ⁻¹' {a} = {1} := by
      ext x
      simp
    rwa [heq] at h)

theorem principal_cocompact :
    CompactSpace (KPGlobalCubicIdelePairing.D F ⧸ A F) := by
  let q := QuotientGroup.mk' (CubicCharacters.cubes (KPGlobalCubicIdelePairing.Ideles F))
  let f := (QuotientGroup.mk' (A F)).comp q
  have hk : KPCubicIdele.rationalCubes F ≤ f.ker := by
    apply sup_le
    · rintro x ⟨a, rfl⟩
      exact (QuotientGroup.eq_one_iff _).mpr ⟨a, rfl⟩
    · rintro x ⟨a, rfl⟩
      change f (a ^ 3) = 1
      change QuotientGroup.mk' (A F) (q (a ^ 3)) = 1
      have ha : q (a ^ 3) = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨a, rfl⟩
      rw [ha, map_one]
  let g := QuotientGroup.lift (KPCubicIdele.rationalCubes F) f hk
  have hg : Continuous g := by
    apply (QuotientGroup.isQuotientMap_mk (KPCubicIdele.rationalCubes F)).continuous_iff.mpr
    exact QuotientGroup.continuous_mk.comp QuotientGroup.continuous_mk
  have hs : Function.Surjective g :=
    QuotientGroup.lift_surjective_of_surjective (N := KPCubicIdele.rationalCubes F) f
      ((QuotientGroup.mk'_surjective (A F)).comp
        (QuotientGroup.mk'_surjective (CubicCharacters.cubes
          (KPGlobalCubicIdelePairing.Ideles F)))) hk
  letI := (KPCubicIdele.cubicClasses_compact_hausdorff F).1
  exact hs.compactSpace hg

theorem principal_self_annihilating : annihilator F ζ hζ (A F) = (A F : Set _) := by
  ext x
  constructor
  · intro hx
    exact RepresentationTheory.KPPrincipalCubic.principal_of_finite_orthogonality F ζ hζ
      (fun S hS x hx =>
        (RepresentationTheory.KPPrincipalCubic.finite_sunit_orthogonality_iff F ζ hζ S hS x).mp hx)
      x (fun a => hx (principalClass F a) ⟨a, rfl⟩)
  · rintro ⟨a, rfl⟩ y ⟨b, rfl⟩
    exact RepresentationTheory.KPPrincipalCubic.principal_pairing_trivial F ζ hζ a b

end
end DedekindZetaZeroFree.KPGlobalPrincipalCubicLagrangian

end

section

open scoped NumberField Classical BigOperators nonZeroDivisors
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.KPGlobalPrincipalCubicLagrangian

noncomputable section
set_option autoImplicit false

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

include ζ hζ

omit ζ hζ

def finitePrimes (S : Finset (KPHilbert.Place F)) : Finset (HeightOneSpectrum (𝓞 F)) :=
  S.biUnion (fun v => match v with | Sum.inl _ => ∅ | Sum.inr q => {q})

abbrev SIntegers (S : Finset (KPHilbert.Place F)) :=
  (finitePrimes F S : Set (HeightOneSpectrum (𝓞 F))).integer F

def ClassKillingS (S : Finset (KPHilbert.Place F)) : Prop :=
  KPGlobalCubicIdelePairing.AdmissibleS F S ∧
  (∀ q : HeightOneSpectrum (𝓞 F), (6 : 𝓞 F) ∈ q.asIdeal → Sum.inr q ∈ S) ∧
  Subsingleton (ClassGroup (SIntegers F S))

abbrev DS (S : Finset (KPHilbert.Place F)) :=
  KPGlobalCubicIdelePairing.FiniteSClasses F S

def finitePrincipalClass (S : Finset (KPHilbert.Place F)) : Fˣ →* DS F S where
  toFun a v := KPGlobalCubicIdelePairing.localClass F v.val
    (Units.map (algebraMap F (KPHilbert.Completion F v.val)).toMonoidHom a)
  map_one' := by ext v; simp
  map_mul' a b := by ext v; simp

include ζ hζ

end
end DedekindZetaZeroFree.KPGlobalPrincipalCubicLagrangian

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Torus.RationalCompactOpenAnnihilator
section






open scoped NumberField Classical
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.KPGlobalTorusTensorFibers
noncomputable section
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

 def pairingHom : KPGlobalCubicIdelePairing.D F →*
    KPGlobalCubicIdelePairing.D F →* Fˣ :=
  MonoidHom.mk' (fun x => MonoidHom.mk'
    (fun y => (KPGlobalCubicIdelePairing.beta3 F ζ hζ x y).val)
    (fun y z => congrArg Subtype.val
      ((KPGlobalCubicIdelePairing.beta3_bilinear F ζ hζ).2.1 x y z)))
    (fun x y => MonoidHom.ext (fun z => congrArg Subtype.val
      ((KPGlobalCubicIdelePairing.beta3_bilinear F ζ hζ).1 x y z)))

private theorem finite_matching
    (K : Subgroup (KPGlobalCubicIdelePairing.D F))
    (x : KPGlobalCubicIdelePairing.D F)
    (hx : ∀ a ∈ KPGlobalPrincipalCubicLagrangian.A F,
      (∀ k ∈ K, KPGlobalCubicIdelePairing.beta3 F ζ hζ a k = 1) →
      KPGlobalCubicIdelePairing.beta3 F ζ hζ x a = 1)
    (u : Finset (KPGlobalPrincipalCubicLagrangian.A F)) :
    ∃ k ∈ K, ∀ a ∈ u,
      KPGlobalCubicIdelePairing.beta3 F ζ hζ k a.val =
        KPGlobalCubicIdelePairing.beta3 F ζ hζ x a.val := by
  let H := Subgroup.closure (u : Set (KPGlobalPrincipalCubicLagrangian.A F))
  have hpow (a : H) : a ^ 3 = 1 := by
    apply Subtype.ext
    apply Subtype.ext
    exact KPGlobalCubicIdelePairing.exponent_three F a.val.val
  letI : Finite H := CommGroup.finite_of_fg_isMulTorsion H
    (ExponentExists.isMulTorsion (show Monoid.ExponentExists H from ⟨3, by decide, hpow⟩))
  letI : HasEnoughRootsOfUnity F 3 :=
    ⟨⟨ζ ^ 4, hζ.pow (by decide) (by decide : 12 = 4 * 3)⟩, rootsOfUnity.isCyclic F 3⟩
  letI : HasEnoughRootsOfUnity F (Monoid.exponent H) :=
    HasEnoughRootsOfUnity.of_dvd F (Monoid.exponent_dvd_of_forall_pow_eq_one hpow)
  let r : KPGlobalCubicIdelePairing.D F →* (H →* Fˣ) :=
    MonoidHom.mk' (fun d => (pairingHom F ζ hζ d).comp
      ((KPGlobalPrincipalCubicLagrangian.A F).subtype.comp H.subtype))
      (fun d e => MonoidHom.ext (fun a => by
        change pairingHom F ζ hζ (d * e) a.val.val = _
        exact DFunLike.congr_fun (map_mul (pairingHom F ζ hζ) d e) a.val.val))
  let Φ := K.map r
  let E := CommGroup.subgroupOrderIsoSubgroupMonoidHom H F
  have hr : r x ∈ (E (E.symm (OrderDual.toDual Φ))).ofDual := by
    rw [CommGroup.mem_subgroupOrderIsoSubgroupMonoidHom_iff]
    intro a ha
    have hak : ∀ k ∈ K, KPGlobalCubicIdelePairing.beta3 F ζ hζ a.val.val k = 1 := by
      intro k hk
      have hka : KPGlobalCubicIdelePairing.beta3 F ζ hζ k a.val.val = 1 := by
        apply Subtype.ext
        exact (CommGroup.mem_subgroupOrderIsoSubgroupMonoidHom_symm_iff F Φ a).mp ha
          (r k) (Subgroup.mem_map.mpr ⟨k, hk, rfl⟩)
      have halt := (KPGlobalCubicIdelePairing.beta3_bilinear F ζ hζ).2.2 (k * a.val.val)
      rw [(KPGlobalCubicIdelePairing.beta3_bilinear F ζ hζ).1,
        (KPGlobalCubicIdelePairing.beta3_bilinear F ζ hζ).2.1,
        (KPGlobalCubicIdelePairing.beta3_bilinear F ζ hζ).2.1,
        (KPGlobalCubicIdelePairing.beta3_bilinear F ζ hζ).2.2,
        (KPGlobalCubicIdelePairing.beta3_bilinear F ζ hζ).2.2,
        hka] at halt
      simpa using halt
    exact congrArg Subtype.val (hx a.val.val a.val.property hak)
  rw [E.apply_symm_apply] at hr
  obtain ⟨k, hk, he⟩ := Subgroup.mem_map.mp hr
  refine ⟨k, hk, ?_⟩
  intro a ha
  apply Subtype.ext
  exact DFunLike.congr_fun he ⟨a, Subgroup.subset_closure ha⟩

theorem rational_compact_open_annihilator
    (K : Subgroup (KPGlobalCubicIdelePairing.D F))
    (hcompact : IsCompact (K : Set (KPGlobalCubicIdelePairing.D F)))
    (hopen : IsOpen (K : Set (KPGlobalCubicIdelePairing.D F)))
    (hisotropic : ∀ x ∈ K, ∀ y ∈ K,
      KPGlobalCubicIdelePairing.beta3 F ζ hζ x y = 1) :
    ∀ x : KPGlobalCubicIdelePairing.D F,
      (∀ k ∈ K, KPGlobalCubicIdelePairing.beta3 F ζ hζ x k = 1) →
      (∀ a ∈ KPGlobalPrincipalCubicLagrangian.A F,
        (∀ k ∈ K, KPGlobalCubicIdelePairing.beta3 F ζ hζ a k = 1) →
        KPGlobalCubicIdelePairing.beta3 F ζ hζ x a = 1) →
      ∃ a : KPGlobalCubicIdelePairing.D F,
        a ∈ KPGlobalPrincipalCubicLagrangian.A F ∧
        (∀ k ∈ K, KPGlobalCubicIdelePairing.beta3 F ζ hζ a k = 1) ∧
        ∃ k ∈ K, x = a * k := by
  intro x hxK hxA
  letI : TopologicalSpace (rootsOfUnity 3 F) := ⊥
  letI : DiscreteTopology (rootsOfUnity 3 F) := ⟨rfl⟩
  let b := KPGlobalCubicIdelePairing.beta3 F ζ hζ
  let t : KPGlobalPrincipalCubicLagrangian.A F → Set (KPGlobalCubicIdelePairing.D F) :=
    fun a => {k | b k a.val = b x a.val}
  have hclosed : ∀ a, IsClosed (t a) := by
    intro a
    exact isClosed_singleton.preimage
      ((KPGlobalCubicIdelePairing.beta3_continuous F ζ hζ).comp
        (continuous_id.prodMk continuous_const))
  have hfinite : ∀ u : Finset (KPGlobalPrincipalCubicLagrangian.A F),
      ((K : Set _) ∩ ⋂ a ∈ u, t a).Nonempty := by
    intro u
    obtain ⟨k, hk, he⟩ := finite_matching F ζ hζ K x hxA u
    exact ⟨k, hk, Set.mem_iInter.mpr (fun a => Set.mem_iInter.mpr (fun ha => he a ha))⟩
  obtain ⟨k, hk, he⟩ := hcompact.inter_iInter_nonempty t hclosed hfinite
  have hmatch : ∀ a ∈ KPGlobalPrincipalCubicLagrangian.A F, b k a = b x a := by
    intro a ha
    exact Set.mem_iInter.mp he ⟨a, ha⟩
  let a := x * k⁻¹
  have haA : a ∈ KPGlobalPrincipalCubicLagrangian.A F := by
    change a ∈ (KPGlobalPrincipalCubicLagrangian.A F : Set _)
    rw [← KPGlobalPrincipalCubicLagrangian.principal_self_annihilating F ζ hζ]
    intro y hy
    apply Subtype.ext
    change pairingHom F ζ hζ (x * k⁻¹) y = 1
    rw [map_mul, MonoidHom.mul_apply, map_inv, MonoidHom.inv_apply]
    have h : pairingHom F ζ hζ k y = pairingHom F ζ hζ x y :=
      congrArg Subtype.val (hmatch y hy)
    rw [h, mul_inv_cancel]
  refine ⟨a, haA, ?_, k, hk, ?_⟩
  · intro y hy
    apply Subtype.ext
    change pairingHom F ζ hζ (x * k⁻¹) y = 1
    rw [map_mul, MonoidHom.mul_apply, map_inv, MonoidHom.inv_apply]
    have hxy : pairingHom F ζ hζ x y = 1 := congrArg Subtype.val (hxK y hy)
    have hky : pairingHom F ζ hζ k y = 1 := congrArg Subtype.val (hisotropic k hk y hy)
    rw [hxy, hky, inv_one, mul_one]
  · simp [a]
end
end DedekindZetaZeroFree.KPGlobalTorusTensorFibers

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.ProperDoubleQuotientTopology
section






noncomputable section

namespace DedekindZetaZeroFree.ActualQuotientTopology.Generic

open Topology

open scoped Pointwise

variable {G : Type*} [Group G] [TopologicalSpace G]

abbrev RawDoubleQuotient (Γ K : Subgroup G) :=
  DoubleCoset.Quotient (Γ : Set G) (K : Set G)

instance (Γ K : Subgroup G) : TopologicalSpace (RawDoubleQuotient Γ K) :=
  inferInstanceAs (TopologicalSpace (_root_.Quotient _))

end DedekindZetaZeroFree.ActualQuotientTopology.Generic

end

section

noncomputable section
namespace DedekindZetaZeroFree.ActualQuotientTopology.Generic
open Topology
open scoped Pointwise

variable {G : Type*} [Group G] [TopologicalSpace G]

abbrev rawQuotientMap (Γ K : Subgroup G) : G → RawDoubleQuotient Γ K :=
  DoubleCoset.mk Γ K

abbrev rawActionCorrespondence (Γ K : Subgroup G) : (Γ × K) × G → G × G :=
  fun p => ((p.1.1 : G) * p.2 * (p.1.2 : G)⁻¹, p.2)

theorem proper_rawActionCorrespondence [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] (Γ K : Subgroup G)
    (hΓ : IsClosed (Γ : Set G)) (dΓ : IsDiscrete (Γ : Set G))
    (hK : IsCompact (K : Set G)) :
    IsProperMap (rawActionCorrespondence Γ K) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hc : Continuous (rawActionCorrespondence Γ K) := by
    fun_prop
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hc, ?_⟩
  intro C hC
  have hB : IsCompact ((Prod.fst '' C) * (K : Set G) * (Prod.snd '' C)⁻¹) :=
    ((hC.image continuous_fst).mul hK).mul (hC.image continuous_snd).inv
  have hΓB := hΓ.isProperMap_subtypeVal.isCompact_preimage hB
  refine ((hΓB.prod (isCompact_univ : IsCompact (Set.univ : Set K))).prod (hC.image continuous_snd)).of_isClosed_subset
    (hC.isClosed.preimage hc) ?_
  rintro ⟨⟨γ, k⟩, x⟩ hx
  refine ⟨⟨?_, Set.mem_univ k⟩, ⟨_, hx, rfl⟩⟩
  change (γ : G) ∈ (Prod.fst '' C) * (K : Set G) * (Prod.snd '' C)⁻¹
  refine Set.mem_mul.mpr ⟨(γ : G) * x, ?_, x⁻¹, ?_, by simp⟩
  · refine Set.mem_mul.mpr ⟨(γ : G) * x * (k : G)⁻¹, ⟨_, hx, rfl⟩,
      (k : G), k.property, by simp⟩
  · exact Set.mem_inv.mpr ⟨_, hx, by simp⟩

theorem locallyCompact_secondCountable_polish (Y : Type*)
    [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
    [SecondCountableTopology Y] : PolishSpace Y := by
  letI : MetricSpace Y := TopologicalSpace.metrizableSpaceMetric Y
  let e : Y → UniformSpace.Completion Y := fun x => x
  have he : IsDenseEmbedding e := UniformSpace.Completion.isDenseEmbedding_coe
  have ho : IsOpen (Set.range e) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x, rfl⟩
    obtain ⟨C, hC, hx⟩ := exists_compact_mem_nhds x
    have hc : IsClosed (e '' C) := (hC.image he.continuous).isClosed
    have hn := he.isDenseInducing.closure_image_mem_nhds hx
    rw [hc.closure_eq] at hn
    exact Filter.mem_of_superset hn (Set.image_subset_range e C)
  letI : PolishSpace (Set.range e) := ho.polishSpace
  exact he.isEmbedding.toHomeomorph.isClosedEmbedding.polishSpace

theorem proper_rawDoubleQuotient_topology [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] (Γ K : Subgroup G)
    (hp : IsProperMap (rawActionCorrespondence Γ K)) :
    LocallyCompactSpace (RawDoubleQuotient Γ K) ∧
      T2Space (RawDoubleQuotient Γ K) ∧
      SecondCountableTopology (RawDoubleQuotient Γ K) ∧
      Continuous (rawQuotientMap Γ K) ∧
      IsOpenMap (rawQuotientMap Γ K) ∧
      IsQuotientMap (rawQuotientMap Γ K) := by
  have hq : IsQuotientMap (rawQuotientMap Γ K) := isQuotientMap_quotient_mk'
  have ho : IsOpenMap (rawQuotientMap Γ K) := by
    intro U hU
    apply hq.isOpen_preimage.mp
    have he : rawQuotientMap Γ K ⁻¹' (rawQuotientMap Γ K '' U) =
        ⋃ (γ : Γ) (k : K), (fun x : G => (γ : G) * x * (k : G)) '' U := by
      ext x
      simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
      constructor
      · rintro ⟨y, hy, he⟩
        obtain ⟨γ, hγ, k, hk, rfl⟩ := DoubleCoset.eq.mp he
        exact ⟨⟨γ, hγ⟩, ⟨k, hk⟩, y, hy, rfl⟩
      · rintro ⟨γ, k, y, hy, rfl⟩
        exact ⟨y, hy, DoubleCoset.eq.mpr ⟨γ, γ.property, k, k.property, rfl⟩⟩
    rw [he]
    exact isOpen_iUnion fun γ => isOpen_iUnion fun k =>
      ((Homeomorph.mulLeft (γ : G)).trans (Homeomorph.mulRight (k : G))).isOpenMap U hU
  have h := IsOpenQuotientMap.of_isOpenMap_isQuotientMap ho hq
  have hr : Set.range (rawActionCorrespondence Γ K) =
      {p : G × G | rawQuotientMap Γ K p.1 = rawQuotientMap Γ K p.2} := by
    ext p
    constructor
    · rintro ⟨⟨⟨γ, k⟩, x⟩, rfl⟩
      change DoubleCoset.mk Γ K ((γ : G) * x * (k : G)⁻¹) = DoubleCoset.mk Γ K x
      exact DoubleCoset.eq.mpr ⟨(γ : G)⁻¹, Γ.inv_mem γ.property,
        (k : G), k.property, by simp [mul_assoc]⟩
    · intro he
      obtain ⟨γ, hγ, k, hk, he⟩ := DoubleCoset.eq.mp he.symm
      exact ⟨((⟨γ, hγ⟩, ⟨k⁻¹, K.inv_mem hk⟩), p.2), by
        simp only [rawActionCorrespondence, Subgroup.coe_mk, inv_inv]
        exact Prod.ext he.symm rfl⟩
  have ht : T2Space (RawDoubleQuotient Γ K) :=
    (t2Space_iff_of_isOpenQuotientMap h).mpr (hr ▸ hp.isClosed_range)
  exact ⟨h.locallyCompactSpace, ht, h.secondCountableTopology,
    h.continuous, ho, hq⟩

end DedekindZetaZeroFree.ActualQuotientTopology.Generic

end
end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.PGL.DoubleQuotientTopology
section








noncomputable section
namespace DedekindZetaZeroFree.ActualQuotient
open Topology
open scoped NumberField Classical

section Generic

variable {G : Type*} [Group G] [TopologicalSpace G]

abbrev DoubleQuotient (Γ K : Subgroup G) := DoubleCoset.Quotient (Γ : Set G) (K : Set G)

instance (Γ K : Subgroup G) : TopologicalSpace (DoubleQuotient Γ K) :=
  inferInstanceAs (TopologicalSpace (_root_.Quotient _))

end Generic

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

abbrev actualCover := KPAdelicCoverRestrictedProduct.CubicPGL2Adelic F ζ hζ
abbrev rationalSplit := KPRationalAdelicSplitting.rationalPGLHom F ζ hζ
abbrev rationalSubgroup : Subgroup (actualCover F ζ hζ) := (rationalSplit F ζ hζ).range

def finiteTuples : Subgroup (KPAdelicCoverRestrictedProduct.RestrictedCover F ζ hζ) where
  carrier := {g | ∀ w : NumberField.InfinitePlace F, g (Sum.inl w) = 1}
  one_mem' := by simp
  mul_mem' := by intro g h hg hh w; simp [hg w, hh w]
  inv_mem' := by intro g hg w; simp [hg w]

def finiteSubgroup : Subgroup (actualCover F ζ hζ) :=
  (finiteTuples F ζ hζ).map
    ((KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ).comp
      (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ))

abbrev FiniteLevel := CompactOpenLevel (finiteSubgroup F ζ hζ)

def levelSubgroup (U : FiniteLevel F ζ hζ) : Subgroup (actualCover F ζ hζ) :=
  U.toOpenSubgroup.toSubgroup.map (finiteSubgroup F ζ hζ).subtype

abbrev centreMap := KPAdelicCoverRestrictedProduct.pglCentralInjection F ζ hζ

def rightSubgroup (U : FiniteLevel F ζ hζ) (geometric : Bool) :
    Subgroup (actualCover F ζ hζ) :=
  if geometric then levelSubgroup F ζ hζ U ⊔ (centreMap F ζ hζ).range
  else levelSubgroup F ζ hζ U

abbrev actualLevelSpace (U : FiniteLevel F ζ hζ) (geometric : Bool) :=
  DoubleQuotient (rationalSubgroup F ζ hζ) (rightSubgroup F ζ hζ U geometric)

theorem actual_cover_lc_t2_group :
    T2Space (actualCover F ζ hζ) ∧ LocallyCompactSpace (actualCover F ζ hζ) ∧
      IsTopologicalGroup (actualCover F ζ hζ) := by
  exact ⟨(KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).1,
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.1,
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1⟩

theorem actual_cover_secondCountable : SecondCountableTopology (actualCover F ζ hζ) := by
  exact ActualQuotientTopology.Cover.rawCover_secondCountable F ζ hζ

abbrev ArchGroup := NumberField.InfinitePlace F → Matrix.ProjGenLinGroup (Fin 2) ℂ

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
  ext w
  change Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map _
    (Matrix.GeneralLinearGroup.scalar (Fin 2) u)) = 1
  rw [Matrix.GeneralLinearGroup.map_scalar, Matrix.ProjGenLinGroup.mk_scalar]

def archProjection : actualCover F ζ hζ →* ArchGroup F :=
  (QuotientGroup.lift (KPAdelicCoverRestrictedProduct.scalarSubgroup F)
    (glArchProjection F ζ hζ) (scalars_le_arch_kernel F ζ hζ)).comp
      (KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ)

end DedekindZetaZeroFree.ActualQuotient

end

section

noncomputable section
namespace DedekindZetaZeroFree.ActualQuotient
open Topology
open scoped NumberField Classical

section Generic
variable {G : Type*} [Group G] [TopologicalSpace G]

abbrev doubleQuotientMap (Γ K : Subgroup G) : G → DoubleQuotient Γ K :=
  DoubleCoset.mk Γ K

def actionCorrespondence (Γ K : Subgroup G) : (Γ × K) × G → G × G :=
  fun p => ((p.1.1 : G) * p.2 * (p.1.2 : G)⁻¹, p.2)

def CompactTransporters (Γ K : Subgroup G) : Prop :=
  ∀ C : Set G, IsCompact C →
    {γ : G | γ ∈ Γ ∧ ∃ x ∈ C, ∃ y ∈ C, ∃ k ∈ K, γ = y * k * x⁻¹}.Finite

theorem compact_transporters [IsTopologicalGroup G] [T2Space G]
    (Γ K : Subgroup G) (hΓ : IsClosed (Γ : Set G))
    (dΓ : IsDiscrete (Γ : Set G)) (hK : IsCompact (K : Set G)) :
    CompactTransporters Γ K := by
  intro C hC
  open scoped Pointwise in
    have hcomp : IsCompact ((Γ : Set G) ∩ (C * (K : Set G) * C⁻¹)) :=
      ((hC.mul hK).mul hC.inv).inter_left hΓ
    have hfin := hcomp.finite (dΓ.mono Set.inter_subset_left)
    apply hfin.subset
    rintro γ ⟨hγ, x, hx, y, hy, k, hk, rfl⟩
    refine ⟨hγ, ?_⟩
    exact Set.mem_mul.mpr ⟨y * k, Set.mem_mul.mpr ⟨y, hy, k, hk, rfl⟩,
      x⁻¹, by simpa using hx, rfl⟩

theorem proper_actionCorrespondence [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] (Γ K : Subgroup G)
    (hΓ : IsClosed (Γ : Set G)) (dΓ : IsDiscrete (Γ : Set G))
    (hK : IsCompact (K : Set G)) : IsProperMap (actionCorrespondence Γ K) := by
  exact ActualQuotientTopology.Generic.proper_rawActionCorrespondence Γ K hΓ dΓ hK

theorem lcsc_polish (Y : Type*) [TopologicalSpace Y] [T2Space Y]
    [LocallyCompactSpace Y] [SecondCountableTopology Y] : PolishSpace Y := by
  exact ActualQuotientTopology.Generic.locallyCompact_secondCountable_polish Y

structure TopologyCertificate (Γ K : Subgroup G) : Prop where
  proper : IsProperMap (actionCorrespondence Γ K)
  locallyCompact : LocallyCompactSpace (DoubleQuotient Γ K)
  hausdorff : T2Space (DoubleQuotient Γ K)
  secondCountable : SecondCountableTopology (DoubleQuotient Γ K)
  polish : PolishSpace (DoubleQuotient Γ K)
  continuous : Continuous (doubleQuotientMap Γ K)
  openMap : IsOpenMap (doubleQuotientMap Γ K)
  quotientMap : IsQuotientMap (doubleQuotientMap Γ K)

theorem proper_doubleQuotient_certificate [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] (Γ K : Subgroup G)
    (hp : IsProperMap (actionCorrespondence Γ K)) : TopologyCertificate Γ K := by
  obtain ⟨hlc, ht2, hsc, hc, ho, hq⟩ :=
    ActualQuotientTopology.Generic.proper_rawDoubleQuotient_topology Γ K hp
  letI : LocallyCompactSpace (DoubleQuotient Γ K) := hlc
  letI : T2Space (DoubleQuotient Γ K) := ht2
  letI : SecondCountableTopology (DoubleQuotient Γ K) := hsc
  exact ⟨hp, hlc, ht2, hsc, lcsc_polish (DoubleQuotient Γ K), hc, ho, hq⟩
end Generic

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

abbrev actualLevelMap (U : FiniteLevel F ζ hζ) (geometric : Bool) :=
  doubleQuotientMap (rationalSubgroup F ζ hζ) (rightSubgroup F ζ hζ U geometric)

theorem actual_rational_closed_discrete :
    IsClosed (rationalSubgroup F ζ hζ : Set (actualCover F ζ hζ)) ∧
      IsDiscrete (rationalSubgroup F ζ hζ : Set (actualCover F ζ hζ)) := by
  have h := ActualQuotientTopology.Arithmetic.rawRational_arithmetic_certificate F ζ hζ
  exact ⟨h.1, h.2.1⟩

theorem actual_rational_arch_injective :
    Function.Injective ((archProjection F ζ hζ).comp (rationalSubgroup F ζ hζ).subtype) := by
  exact (ActualQuotientTopology.Arithmetic.rawRational_arithmetic_certificate F ζ hζ).2.2

open scoped Pointwise in

theorem actual_right_compact (U : FiniteLevel F ζ hζ) (geometric : Bool) :
    IsCompact (rightSubgroup F ζ hζ U geometric : Set (actualCover F ζ hζ)) := by
  letI : IsTopologicalGroup (actualCover F ζ hζ) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
  have hU : IsCompact (levelSubgroup F ζ hζ U : Set (actualCover F ζ hζ)) := by
    change IsCompact ((finiteSubgroup F ζ hζ).subtype ''
      (U.toOpenSubgroup : Set (finiteSubgroup F ζ hζ)))
    exact U.isCompact.image (continuous_subtype_val :
      Continuous ((finiteSubgroup F ζ hζ).subtype))
  cases geometric with
  | false => simpa only [rightSubgroup, Bool.false_eq_true, ↓reduceIte] using hU
  | true =>
    let C := (KPAdelicCoverRestrictedProduct.pglCentralInjection F ζ hζ).range
    letI : C.Normal := Subgroup.normal_of_le_center
      (KPAdelicCoverRestrictedProduct.pglCentralInjection_central F ζ hζ)
    have hC : IsCompact (C : Set (actualCover F ζ hζ)) :=
      (Set.finite_range (KPAdelicCoverRestrictedProduct.pglCentralInjection F ζ hζ)).isCompact
    have heq : ((levelSubgroup F ζ hζ U ⊔ C : Subgroup (actualCover F ζ hζ)) : Set _) =
        (levelSubgroup F ζ hζ U : Set (actualCover F ζ hζ)) *
          (C : Set (actualCover F ζ hζ)) := by
      ext x
      exact Subgroup.mem_sup_of_normal_right
    change IsCompact ((levelSubgroup F ζ hζ U ⊔ C : Subgroup (actualCover F ζ hζ)) :
      Set (actualCover F ζ hζ))
    rw [heq]
    exact hU.mul hC

theorem actual_compact_transporters (U : FiniteLevel F ζ hζ) (geometric : Bool) :
    CompactTransporters (rationalSubgroup F ζ hζ) (rightSubgroup F ζ hζ U geometric) := by
  letI := (actual_cover_lc_t2_group F ζ hζ).1
  letI := (actual_cover_lc_t2_group F ζ hζ).2.2
  exact compact_transporters _ _ (actual_rational_closed_discrete F ζ hζ).1
    (actual_rational_closed_discrete F ζ hζ).2 (actual_right_compact F ζ hζ U geometric)

theorem exists_actual_topology_certificate (U : FiniteLevel F ζ hζ) (geometric : Bool) :
    TopologyCertificate (rationalSubgroup F ζ hζ) (rightSubgroup F ζ hζ U geometric) := by
  letI := (actual_cover_lc_t2_group F ζ hζ).1
  letI := (actual_cover_lc_t2_group F ζ hζ).2.1
  letI := (actual_cover_lc_t2_group F ζ hζ).2.2
  letI := actual_cover_secondCountable F ζ hζ
  apply proper_doubleQuotient_certificate
  exact proper_actionCorrespondence _ _ (actual_rational_closed_discrete F ζ hζ).1
    (actual_rational_closed_discrete F ζ hζ).2 (actual_right_compact F ζ hζ U geometric)

end DedekindZetaZeroFree.ActualQuotient

end
end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.PGL.MeasurableSquaredNormDescent
section






noncomputable section

namespace DedekindZetaZeroFree.ActualQuotient

open Topology

open scoped NumberField Classical ENNReal

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

instance : MeasurableSpace (actualCover F ζ hζ) := borel _

instance (U : FiniteLevel F ζ hζ) (geometric : Bool) :
    MeasurableSpace (actualLevelSpace F ζ hζ U geometric) := borel _

instance : BorelSpace (actualCover F ζ hζ) := ⟨rfl⟩

instance (U : FiniteLevel F ζ hζ) (geometric : Bool) :
    BorelSpace (actualLevelSpace F ζ hζ U geometric) := ⟨rfl⟩

end DedekindZetaZeroFree.ActualQuotient

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Characters.CompactCoordinateAnnihilators
section






noncomputable section
open scoped Classical Topology
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.PoissonFinite.BallExpansion

theorem exists_open_phase_annihilator
    (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F)))
    (e : (v : S) → AddChar (v.val.adicCompletion F) Circle)
    (he : ∀ v, Continuous (e v))
    (K : Set (((v : S) → v.val.adicCompletion F))) (hK : IsCompact K) :
    ∃ U : AddSubgroup (((v : S) → v.val.adicCompletion F)), IsOpen (U : Set (((v : S) → v.val.adicCompletion F))) ∧
      ∀ u ∈ U, ∀ x ∈ K, (∏ v : S, (e v (-x v * u v) : ℂ)) = 1 := by
  let X := (v : S) → v.val.adicCompletion F
  let q : X × X → Circle := fun p ↦ ∏ v : S, e v (-p.1 v * p.2 v)
  have hq : Continuous q := by
    apply continuous_finsetProd
    intro v hv
    exact (he v).comp (((continuous_apply v).comp continuous_fst).neg.mul
      ((continuous_apply v).comp continuous_snd))
  have hq0 (x : X) : q (x, 0) = 1 := by
    change (∏ v : S, e v (-x v * (0 : v.val.adicCompletion F))) = 1
    simp
  let T : Set (X × X) := q ⁻¹' Circle.centeredArc (Real.pi / 2)
  have hT : T ∈ (𝓝ˢ K) ×ˢ 𝓝 (0 : X) := by
    apply hK.mem_nhdsSet_prod_of_forall
    intro x hx
    rw [← nhds_prod_eq]
    apply (hq.isOpen_preimage _ (Circle.isOpen_centeredArc _)).mem_nhds
    change q (x, 0) ∈ Circle.centeredArc (Real.pi / 2)
    rw [hq0]
    simpa using mem_of_mem_nhds
      (Circle.hasBasis_centeredArc_div_two_pow.mem_of_mem (i := 0) trivial)
  obtain ⟨A, hA, B, hB, hAB⟩ := Filter.mem_prod_iff.mp hT
  obtain ⟨U, hU⟩ := NonarchimedeanAddGroup.is_nonarchimedean B hB
  refine ⟨U.toAddSubgroup, U.isOpen, ?_⟩
  intro u hu x hx
  let χ : AddChar X Circle :=
    { toFun := fun u ↦ q (x, u)
      map_zero_eq_one' := hq0 x
      map_add_eq_mul' := by
        intro a b
        change (∏ v : S, e v (-x v * (a v + b v))) =
          (∏ v : S, e v (-x v * a v)) * ∏ v : S, e v (-x v * b v)
        simp only [mul_add, AddChar.map_add_eq_mul, Finset.prod_mul_distrib] }
  have hχ : χ u = 1 := by
    apply Circle.eq_one_of_forall_pow_mem_centeredArc_pi_div_two
    intro n hn
    rw [← χ.map_nsmul_eq_pow]
    exact hAB ⟨subset_of_mem_nhdsSet hA hx, hU (U.nsmul_mem hu n)⟩
  have hcoe := congrArg Circle.coeHom hχ
  change Circle.coeHom (∏ v : S, e v (-x v * u v)) = Circle.coeHom 1 at hcoe
  rw [map_prod, map_one] at hcoe
  exact hcoe

end DedekindZetaZeroFree.PoissonFinite.BallExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.ExteriorNormRadialSection
section






open scoped NumberField Classical
open NumberField

namespace DedekindZetaZeroFree
namespace SArithmeticData

noncomputable section

theorem nrComplexPlaces_pos {F : Type} [Field F] [NumberField F]
    (A : SArithmeticData F) : 0 < InfinitePlace.nrComplexPlaces F := by
  classical
  let w : InfinitePlace F := Classical.arbitrary _
  have : Nonempty {w : InfinitePlace F // w.IsComplex} := ⟨⟨w, A.complex_place w⟩⟩
  exact Fintype.card_pos

def radialSection {F : Type} [Field F] [NumberField F]
    (A : SArithmeticData F) (T : ℝ) (hT : 0 < T) : A.G :=
  (fun w =>
    Units.map
      (InfinitePlace.Completion.ringEquivComplexOfIsComplex (A.complex_place w)).symm.toMonoidHom
      (Units.mk0 ((T ^ (1 / (2 * (InfinitePlace.nrComplexPlaces F : ℝ))) : ℝ) : ℂ)
        (Complex.ofReal_ne_zero.mpr
          (Real.rpow_pos_of_pos hT (1 / (2 * (InfinitePlace.nrComplexPlaces F : ℝ)))).ne')),
    fun _ => 1)

theorem norm_radialSection {F : Type} [Field F] [NumberField F]
    (A : SArithmeticData F) (T : ℝ) (hT : 0 < T) :
    A.norm (A.radialSection T hT) = T := by
  classical
  have hlocal (w : InfinitePlace F) :
      ‖((A.radialSection T hT).1 w : w.Completion)‖ =
        T ^ (1 / (2 * (InfinitePlace.nrComplexPlaces F : ℝ))) := by
    let e := InfinitePlace.Completion.isometryEquivComplexOfIsComplex (A.complex_place w)
    have hd := e.dist_eq ((A.radialSection T hT).1 w : w.Completion) 0
    change dist
      ((InfinitePlace.Completion.ringEquivComplexOfIsComplex (A.complex_place w))
        ((A.radialSection T hT).1 w : w.Completion))
      ((InfinitePlace.Completion.ringEquivComplexOfIsComplex (A.complex_place w)) 0) = _ at hd
    simpa [radialSection, dist_zero_right, Complex.norm_real,
      abs_of_pos (Real.rpow_pos_of_pos hT _)] using hd.symm
  have hc : Fintype.card (InfinitePlace F) = InfinitePlace.nrComplexPlaces F :=
    (Fintype.card_congr (Equiv.subtypeUnivEquiv A.complex_place)).symm
  have hn : (InfinitePlace.nrComplexPlaces F : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr A.nrComplexPlaces_pos).ne'
  unfold norm
  simp_rw [hlocal]
  have hfinite : (∏ v : {v // v ∈ A.Sf},
      ‖((A.radialSection T hT).2 v : v.val.adicCompletion F)‖) = 1 := by
    simp [radialSection]
  rw [hfinite, mul_one, Finset.prod_const, Finset.card_univ, hc]
  rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul hT.le]
  have hexp : 1 / (2 * (InfinitePlace.nrComplexPlaces F : ℝ)) *
      ((2 * InfinitePlace.nrComplexPlaces F : ℕ) : ℝ) = 1 := by
    push_cast
    field_simp
  rw [hexp, Real.rpow_one]

theorem radialSection_one {F : Type} [Field F] [NumberField F]
    (A : SArithmeticData F) : A.radialSection 1 (by norm_num) = 1 := by
  ext w <;> simp [radialSection]

theorem radialSection_mul {F : Type} [Field F] [NumberField F]
    (A : SArithmeticData F) (T T' : ℝ) (hT : 0 < T) (hT' : 0 < T') :
    A.radialSection (T * T') (mul_pos hT hT') =
      A.radialSection T hT * A.radialSection T' hT' := by
  ext w <;> simp [radialSection, Real.mul_rpow hT.le hT'.le]

theorem continuous_radialSection {F : Type} [Field F] [NumberField F]
    (A : SArithmeticData F) :
    Continuous (fun T : {T : ℝ // 0 < T} => A.radialSection T.val T.property) := by
  apply Continuous.prodMk
  · apply continuous_pi
    intro w
    let p : ℝ := 1 / (2 * (InfinitePlace.nrComplexPlaces F : ℝ))
    have hp : Continuous (fun T : {T : ℝ // 0 < T} => T.val ^ p) :=
      continuous_subtype_val.rpow_const (fun T => Or.inl T.property.ne')
    let e := InfinitePlace.Completion.ringEquivComplexOfIsComplex (A.complex_place w)
    have he : Continuous e.symm :=
      (InfinitePlace.Completion.isometryEquivComplexOfIsComplex
        (A.complex_place w)).symm.continuous
    have hu : Continuous (fun T : {T : ℝ // 0 < T} =>
        Units.mk0 ((T.val ^ p : ℝ) : ℂ)
          (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos T.property p).ne')) := by
      apply Units.continuous_iff.mpr
      constructor
      · exact Complex.continuous_ofReal.comp hp
      · simpa only [Units.val_inv_eq_inv_val, Units.val_mk0, Pi.inv_def, Function.comp_def] using
          (Complex.continuous_ofReal.comp hp).inv₀
            (fun T => Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos T.property p).ne')
    exact (he.units_map e.symm.toMonoidHom).comp hu
  · exact continuous_const

theorem exteriorNorm_pos {F : Type} [Field F] [NumberField F]
    (A : SArithmeticData F) (I : A.Exterior) : 0 < A.exteriorNorm I := by
  exact lt_of_lt_of_le zero_lt_one (idealNorm_ge_one I.val I.property.1)

theorem normalized_generator_mem_G1 {F : Type} [Field F] [NumberField F]
    (A : SArithmeticData F) (I : A.Exterior) (r : A.R)
    (hr : A.Generates I r) (a : Fˣ) (ha : (a : F) = (r : F)) :
    A.diagonal a / A.radialSection (A.exteriorNorm I) (A.exteriorNorm_pos I) ∈ A.G1 := by
  change A.norm _ = 1
  have hdiv (x y : A.G) : A.norm (x / y) = A.norm x / A.norm y := by
    simp [norm, norm_div, div_pow, Finset.prod_div_distrib, mul_div_mul_comm]
  rw [hdiv, A.generator_norm I r hr a ha, A.norm_radialSection]
  exact div_self (A.exteriorNorm_pos I).ne'

end
end SArithmeticData
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.SixthPowerCompactCover
section








namespace DedekindZetaZeroFree
namespace SArithmeticData

noncomputable section

variable {F : Type} [Field F] [NumberField F] (A : SArithmeticData F)

instance finiteIndex_Gamma1_subgroupOf_L :
    (A.Gamma1.subgroupOf A.L).FiniteIndex := by
  letI : Finite (PowerQuotient A.Rˣ 6) := A.sunit_structure_and_power_quotients.2.2.2.2
  letI : ((powMonoidHom (α := A.Rˣ) 6).range).FiniteIndex :=
    Subgroup.finiteIndex_of_finite_quotient
  have hU : A.unitSixthPowers =
      ((powMonoidHom (α := A.Rˣ) 6).range).comap A.unitEquiv.toMonoidHom := by
    ext u
    change (∃ v : A.U, v ^ 6 = u) ↔ ∃ v : A.Rˣ, v ^ 6 = A.unitEquiv u
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨A.unitEquiv v, (map_pow A.unitEquiv v 6).symm⟩
    · rintro ⟨v, hv⟩
      refine ⟨A.unitEquiv.symm v, ?_⟩
      apply A.unitEquiv.injective
      simpa using hv
  letI : A.unitSixthPowers.FiniteIndex := hU ▸ inferInstance
  have hm := Subgroup.FiniteIndex.map_of_surjective A.unitSixthPowers
    A.diagonalS.rangeRestrict_surjective
  have hEq : A.Gamma1.subgroupOf A.L =
      A.unitSixthPowers.map A.diagonalS.rangeRestrict := by
    rw [A.Gamma1_eq_sixthPower_image]
    ext x
    simp only [Subgroup.mem_subgroupOf, Subgroup.mem_map]
    constructor
    · rintro ⟨u, hu, hux⟩
      exact ⟨u, hu, Subtype.ext hux⟩
    · rintro ⟨u, hu, hux⟩
      exact ⟨u, hu, congrArg Subtype.val hux⟩
  exact hEq ▸ hm

theorem exists_compact_balanced_cover :
    ∃ K_bal : Set A.G1, IsCompact K_bal ∧
      ∀ y : A.G1, ∃ γ : A.Gamma1, (γ : A.G1) * y ∈ K_bal := by
  classical
  have hrel : MulAction.orbitRel A.L A.G1 = QuotientGroup.leftRel A.L := by
    change QuotientGroup.rightRel A.L = _
    apply Setoid.ext
    intro x y
    rw [QuotientGroup.rightRel_apply, QuotientGroup.leftRel_apply, mul_comm]
  letI : CompactSpace (Quotient (MulAction.orbitRel A.L A.G1)) :=
    hrel ▸ (inferInstance : CompactSpace (A.G1 ⧸ A.L))
  obtain ⟨K, hK, hcover⟩ := exists_compact_subgroup_left_translates A.L
  let H := A.Gamma1.subgroupOf A.L
  let Q := A.L ⧸ H
  let r : Q → A.L := Quotient.out
  refine ⟨⋃ q : Q, (fun x : A.G1 => (r q : A.G1)⁻¹ * x) '' K,
    isCompact_iUnion (fun q => hK.image (continuous_const.mul continuous_id)), ?_⟩
  intro y
  obtain ⟨l, hl⟩ := hcover y
  let q : Q := QuotientGroup.mk l
  have hq : (l : Q) = (r q : Q) := (Quotient.out_eq q).symm
  have hd : l / r q ∈ H := QuotientGroup.eq_iff_div_mem.mp hq
  let γ : A.Gamma1 := ⟨(l / r q : A.L).val, hd⟩
  refine ⟨γ, Set.mem_iUnion.mpr ⟨q, l.val * y, hl, ?_⟩⟩
  dsimp [γ]
  simp only [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

instance compactSpace_Gamma1Quotient : CompactSpace (A.G1 ⧸ A.Gamma1) := by
  obtain ⟨K, hK, hcover⟩ := A.exists_compact_balanced_cover
  have heq : QuotientGroup.mk '' K = (Set.univ : Set (A.G1 ⧸ A.Gamma1)) := by
    rw [Set.eq_univ_iff_forall]
    intro q
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨γ, hγ⟩ := hcover y
    refine ⟨γ.val * y, hγ, ?_⟩
    change QuotientGroup.mk' A.Gamma1 (γ.val * y) = QuotientGroup.mk' A.Gamma1 y
    rw [map_mul]
    have hγone : QuotientGroup.mk' A.Gamma1 γ.val = 1 :=
      (QuotientGroup.eq_one_iff γ.val).mpr γ.prop
    rw [hγone, one_mul]
  exact isCompact_univ_iff.mp (heq ▸ hK.image QuotientGroup.continuous_mk)

end
end SArithmeticData
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Algebra.GLTwoDiagonalAndInverseEntries
section






noncomputable section
open scoped Matrix
namespace DedekindZetaZeroFree.KPGlobalTorusMatrixCertificates
variable {R : Type*} [CommRing R]
abbrev GLTwo := Matrix.GeneralLinearGroup (Fin 2) R
lemma diagonal_units (A : GLTwo (R := R)) (h10 : A 1 0 = 0) :
    IsUnit (A 0 0) ∧ IsUnit (A 1 1) := by
  have h := (Matrix.GeneralLinearGroup.det A).isUnit
  have hh : IsUnit (A 0 0 * A 1 1) := by
    simpa [Matrix.GeneralLinearGroup.det, Matrix.det_fin_two, h10] using h
  exact IsUnit.mul_iff.mp hh
lemma inv10 (A : GLTwo (R := R)) (h10 : A 1 0 = 0) : A⁻¹ 1 0 = 0 := by
  have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M 1 0) A.val_inv
  have hh : A 1 1 * A⁻¹ 1 0 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, h10] using h
  exact (diagonal_units A h10).2.mul_left_cancel (by simpa using hh)
lemma inv01 (A : GLTwo (R := R)) (h10 : A 1 0 = 0) (h01 : A 0 1 = 0) : A⁻¹ 0 1 = 0 := by
  have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M 0 1) A.val_inv
  have hh : A 0 0 * A⁻¹ 0 1 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, h01] using h
  exact (diagonal_units A h10).1.mul_left_cancel (by simpa using hh)
end DedekindZetaZeroFree.KPGlobalTorusMatrixCertificates

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Torus.AdelicSmoothFunctionTopology
section







noncomputable section
open scoped NumberField Classical Matrix NNReal
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.KPGlobalTorusFunctionData

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

abbrev G := KPAdelicCoverRestrictedProduct.CubicPGL2Adelic F ζ hζ
abbrev Ideles := KPAdelicCoverRestrictedProduct.Ideles F
abbrev Adeles := KPAdelicCoverRestrictedProduct.Adeles F
abbrev AdelicMatrixGroup := KPAdelicCoverRestrictedProduct.AdelicGL2 F

def ordinaryTorus : Subgroup (KPAdelicCoverRestrictedProduct.AdelicPGL2 F) where
  carrier := {g | ∃ A : AdelicMatrixGroup F,
    QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F) A = g ∧
      A 1 0 = 0 ∧ A 0 1 = 0}
  one_mem' := by
    refine ⟨1, by simp, ?_, ?_⟩ <;> simp
  mul_mem' := by
    rintro g k ⟨A, rfl, h10, h01⟩ ⟨B, rfl, k10, k01⟩
    refine ⟨A * B, map_mul _ _ _, ?_, ?_⟩
    · simp [Matrix.mul_apply, Fin.sum_univ_two, h10, k10]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, h01, k01]
  inv_mem' := by
    rintro g ⟨A, rfl, h10, h01⟩
    exact ⟨A⁻¹, map_inv _ _,
      KPGlobalTorusMatrixCertificates.inv10 A h10,
      KPGlobalTorusMatrixCertificates.inv01 A h10 h01⟩

def ordinaryBorel : Subgroup (KPAdelicCoverRestrictedProduct.AdelicPGL2 F) where
  carrier := {g | ∃ A : AdelicMatrixGroup F,
    QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F) A = g ∧ A 1 0 = 0}
  one_mem' := by
    refine ⟨1, by simp, ?_⟩; simp
  mul_mem' := by
    rintro g k ⟨A, rfl, h10⟩ ⟨B, rfl, k10⟩
    refine ⟨A * B, map_mul _ _ _, ?_⟩
    simp [Matrix.mul_apply, Fin.sum_univ_two, h10, k10]
  inv_mem' := by
    rintro g ⟨A, rfl, h10⟩
    exact ⟨A⁻¹, map_inv _ _, KPGlobalTorusMatrixCertificates.inv10 A h10⟩

def torus : Subgroup (G F ζ hζ) :=
  (ordinaryTorus F).comap (KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ)
abbrev E := torus F ζ hζ

def borel : Subgroup (G F ζ hζ) :=
  (ordinaryBorel F).comap (KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ)

theorem diagonal_entries_units (A : AdelicMatrixGroup F) (h10 : A 1 0 = 0) (h01 : A 0 1 = 0) :
    IsUnit (A 0 0) ∧ IsUnit (A 1 1) :=
  KPGlobalTorusMatrixCertificates.diagonal_units A h10

 def rawRatio (A : AdelicMatrixGroup F) (h : A 1 0 = 0) : Ideles F :=
  (KPGlobalTorusMatrixCertificates.diagonal_units A h).1.unit *
  ((KPGlobalTorusMatrixCertificates.diagonal_units A h).2.unit)⁻¹
 lemma rawRatio_mul (A B : AdelicMatrixGroup F) (h : A 1 0 = 0)
    (k : B 1 0 = 0) (ha : A 0 1 = 0)
    (hk : (A * B) 1 0 = 0) :
    rawRatio F (A * B) hk = rawRatio F A h * rawRatio F B k := by
  have h0 : (KPGlobalTorusMatrixCertificates.diagonal_units (A * B) hk).1.unit =
      (KPGlobalTorusMatrixCertificates.diagonal_units A h).1.unit *
      (KPGlobalTorusMatrixCertificates.diagonal_units B k).1.unit := by
    apply Units.ext
    simp [Matrix.mul_apply, Fin.sum_univ_two, ha]
  have h1 : (KPGlobalTorusMatrixCertificates.diagonal_units (A * B) hk).2.unit =
      (KPGlobalTorusMatrixCertificates.diagonal_units A h).2.unit *
      (KPGlobalTorusMatrixCertificates.diagonal_units B k).2.unit := by
    apply Units.ext
    simp [Matrix.mul_apply, Fin.sum_univ_two, h]
  unfold rawRatio
  rw [h0, h1]
  simp only [mul_inv_rev]
  ac_rfl
 lemma rawRatio_same (A B : AdelicMatrixGroup F) (h : A 1 0 = 0)
    (k : B 1 0 = 0) (ha : A 0 1 = 0)
    (he : QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F) A =
      QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F) B) :
    rawRatio F A h = rawRatio F B k := by
  obtain ⟨s, hs, rfl⟩ := (QuotientGroup.mk'_eq_mk' _).mp he
  obtain ⟨u, rfl⟩ := hs
  have h0 : (KPGlobalTorusMatrixCertificates.diagonal_units
      (A * Matrix.GeneralLinearGroup.scalar (Fin 2) u) k).1.unit =
      (KPGlobalTorusMatrixCertificates.diagonal_units A h).1.unit * u := by
    apply Units.ext
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.GeneralLinearGroup.coe_scalar,
      Matrix.scalar, Matrix.diagonal]
  have h1 : (KPGlobalTorusMatrixCertificates.diagonal_units
      (A * Matrix.GeneralLinearGroup.scalar (Fin 2) u) k).2.unit =
      (KPGlobalTorusMatrixCertificates.diagonal_units A h).2.unit * u := by
    apply Units.ext
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.GeneralLinearGroup.coe_scalar,
      Matrix.scalar, Matrix.diagonal]
  unfold rawRatio
  rw [h0, h1]
  simp [mul_inv_rev, mul_assoc]

def torusRatio : ordinaryTorus F →* Ideles F where
  toFun t :=
    let A := Classical.choose t.property
    let h := Classical.choose_spec t.property
    (diagonal_entries_units F A h.2.1 h.2.2).1.unit *
      ((diagonal_entries_units F A h.2.1 h.2.2).2.unit)⁻¹
  map_one' := by
    let A := Classical.choose (1 : ordinaryTorus F).property
    have h := Classical.choose_spec (1 : ordinaryTorus F).property
    change rawRatio F A h.2.1 = 1
    have he : QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F) A =
        QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F) 1 := by
      exact h.1.trans (map_one _).symm
    rw [rawRatio_same F A 1 h.2.1 (by simp) h.2.2 he]
    apply Units.ext
    simp [rawRatio]
  map_mul' := by
    intro t u
    let A := Classical.choose t.property
    let B := Classical.choose u.property
    let C := Classical.choose (t * u).property
    have hA := Classical.choose_spec t.property
    have hB := Classical.choose_spec u.property
    have hC := Classical.choose_spec (t * u).property
    change rawRatio F C hC.2.1 = rawRatio F A hA.2.1 * rawRatio F B hB.2.1
    have h10 : (A * B) 1 0 = 0 := by
      simp [Matrix.mul_apply, Fin.sum_univ_two]
      rw [show A 1 0 = 0 from hA.2.1, show B 1 0 = 0 from hB.2.1]
      simp
    have he : QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F) C =
        QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F) (A * B) := by
      rw [map_mul, hA.1, hB.1]; exact hC.1
    rw [rawRatio_same F C (A * B) hC.2.1 h10 hC.2.2 he]
    exact rawRatio_mul F A B hA.2.1 hB.2.1 hA.2.2 h10

def p : E F ζ hζ →* Ideles F :=
  (torusRatio F).comp
    ((KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ).restrict
      (fun t ht => ht))

theorem ratio_formula (t : ordinaryTorus F) (A : AdelicMatrixGroup F)
    (hA : QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F) A = t.val)
    (h10 : A 1 0 = 0) (h01 : A 0 1 = 0) :
    (torusRatio F t : Adeles F) =
      ((diagonal_entries_units F A h10 h01).1.unit : Adeles F) *
      ↑((diagonal_entries_units F A h10 h01).2.unit)⁻¹ := by
  let B := Classical.choose t.property
  have hB := Classical.choose_spec t.property
  change (rawRatio F B hB.2.1 : Adeles F) = (rawRatio F A h10 : Adeles F)
  exact congrArg Units.val (rawRatio_same F B A hB.2.1 h10 hB.2.2
    (hB.1.trans hA.symm))

def rationalDiagonal : Fˣ →* KubotaRankTwo.GL2 F where
  toFun y := KubotaRankTwo.d F y 1
  map_one' := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' := by
    intro x y
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

def rationalDiagonalLift : Fˣ →* G F ζ hζ :=
  (KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ).comp
    ((KPAdelicCoverRestrictedProduct.rationalHom F ζ hζ).comp (rationalDiagonal F))

theorem rationalDiagonalLift_mem (y : Fˣ) :
    rationalDiagonalLift F ζ hζ y ∈ torus F ζ hζ := by
  change KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ
      (KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
        (KPAdelicCoverRestrictedProduct.rationalHom F ζ hζ (rationalDiagonal F y))) ∈
    ordinaryTorus F
  refine ⟨KPAdelicCoverRestrictedProduct.rationalBase F (rationalDiagonal F y), ?_, ?_, ?_⟩
  · change _ = QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F)
      (KPAdelicCoverRestrictedProduct.projection F ζ hζ
        (KPAdelicCoverRestrictedProduct.rationalSection F ζ hζ (rationalDiagonal F y)))
    rw [KPAdelicCoverRestrictedProduct.projection_rationalSection]
  · simp [KPAdelicCoverRestrictedProduct.rationalBase, rationalDiagonal]
  · simp [KPAdelicCoverRestrictedProduct.rationalBase, rationalDiagonal]

def s : Fˣ →* E F ζ hζ :=
  (rationalDiagonalLift F ζ hζ).codRestrict (torus F ζ hζ)
    (rationalDiagonalLift_mem F ζ hζ)

abbrev Z := Subgroup.center (E F ζ hζ)

def iota : rootsOfUnity 3 F →* ℂˣ :=
  (KPLocalCover.coefficientEmbedding F ζ hζ).comp (KPLocalCover.threeToSix F)

 def integralN {R : Type*} [CommRing R] (t : R) : Matrix.GeneralLinearGroup (Fin 2) R :=
  ⟨!![1, t; 0, 1], !![1, -t; 0, 1], by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]⟩
private lemma goodN (q : HeightOneSpectrum (𝓞 F)) (hb : ¬KPAdelicCoverRestrictedProduct.Bad F q)
    (t : q.adicCompletion F) (ht : t ∈ q.adicCompletionIntegers F) :
    KPStandardLocalRootLifts.N F ζ hζ (Sum.inr q) t ∈
      KPAdelicCoverRestrictedProduct.compact F ζ hζ (Sum.inr q) := by
  change _ ∈ KPAdelicCoverRestrictedProduct.finiteCompact F ζ hζ q
  rw [KPAdelicCoverRestrictedProduct.finiteCompact, dif_neg hb]
  have ht' : t ∈ KPTameCompact.O F q := by
    letI : ValuativeRel (q.adicCompletion F) := ClassFieldTheory.finitePlaceCompletionValuativeRel F q
    letI : (Valued.v : Valuation (q.adicCompletion F) (WithZero (Multiplicative ℤ))).Compatible :=
      Valuation.Compatible.ofValuation _
    rw [Valuation.mem_integer_iff]
    rw [← map_one (ValuativeRel.valuation (KPLocalCube.LocalField F q)), ← Valuation.Compatible.vle_iff_le]
    change Valued.v t ≤ Valued.v (1 : q.adicCompletion F)
    simpa only [map_one, HeightOneSpectrum.mem_adicCompletionIntegers] using ht
  let g := integralN (⟨t, ht'⟩ : KPTameCompact.O F q)
  refine ⟨g, ?_⟩
  rw [KPGoodCompactSplitting.kStar_upper_root_matrix F ζ hζ q _ ⟨t, ht'⟩ g rfl]
  unfold KPStandardLocalRootLifts.N
  congr 1
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [g, integralN, KPTameCompact.inclusion,
    KPLocalCube.integerInclusion, KubotaRankTwo.n]

theorem root_integral (x : Adeles F) :
    ∀ᶠ v in Filter.cofinite,
      KPStandardLocalRootLifts.N F ζ hζ v
        (KPAdelicCoverRestrictedProduct.adeleEval F v x) ∈
          KPAdelicCoverRestrictedProduct.compact F ζ hζ v := by
  have hx : ∀ᶠ q in Filter.cofinite, (x.2 q) ∈ q.adicCompletionIntegers F := x.2.property
  have hb : ∀ᶠ q in Filter.cofinite, ¬KPAdelicCoverRestrictedProduct.Bad F q :=
    (KPAdelicCoverRestrictedProduct.bad_finite F).compl_mem_cofinite
  have hq : ∀ᶠ q in Filter.cofinite, KPStandardLocalRootLifts.N F ζ hζ (Sum.inr q)
      (KPAdelicCoverRestrictedProduct.adeleEval F (Sum.inr q) x) ∈
        KPAdelicCoverRestrictedProduct.compact F ζ hζ (Sum.inr q) := by
    filter_upwards [hx, hb] with q hx hb
    exact goodN F ζ hζ q hb _ hx
  apply Filter.mem_cofinite.mpr
  have hfin := Filter.mem_cofinite.mp hq
  apply Set.Finite.subset (hfin.image Sum.inr)
  intro v hv
  cases v with
  | inl w => exact False.elim (hv (show KPStandardLocalRootLifts.N F ζ hζ (Sum.inl w)
      (KPAdelicCoverRestrictedProduct.adeleEval F (Sum.inl w) x) ∈ (⊤ : Subgroup _) from trivial))
  | inr q => exact ⟨q, hv, rfl⟩

def rootTuple (x : Adeles F) : KPAdelicCoverRestrictedProduct.RestrictedCover F ζ hζ :=
  ⟨fun v => KPStandardLocalRootLifts.N F ζ hζ v
    (KPAdelicCoverRestrictedProduct.adeleEval F v x), root_integral F ζ hζ x⟩

def N (x : Adeles F) : G F ζ hζ :=
  KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
    (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ (rootTuple F ζ hζ x))

theorem N_add (x y : Adeles F) : N F ζ hζ (x + y) = N F ζ hζ x * N F ζ hζ y := by
  have ht : rootTuple F ζ hζ (x + y) = rootTuple F ζ hζ x * rootTuple F ζ hζ y := by
    apply RestrictedProduct.ext
    intro v
    change KPStandardLocalRootLifts.N F ζ hζ v
      (KPAdelicCoverRestrictedProduct.adeleEval F v (x + y)) = _
    rw [map_add]
    exact KPStandardLocalRootLifts.N_add F ζ hζ v _ _
  simp only [N, ht, map_mul]

def Nhom : Multiplicative (Adeles F) →* G F ζ hζ where
  toFun x := N F ζ hζ x.toAdd
  map_one' := by
    change N F ζ hζ 0 = 1
    have h := N_add F ζ hζ 0 0
    have hh : N F ζ hζ 0 * N F ζ hζ 0 = N F ζ hζ 0 * 1 := by
      simpa only [zero_add, mul_one] using h.symm
    exact mul_left_cancel hh
  map_mul' x y := N_add F ζ hζ _ _

def ideleAbs : Ideles F →* (ℝ≥0)ˣ :=
  (invMonoidHom : (ℝ≥0)ˣ →* (ℝ≥0)ˣ).comp
    ((IdeleGroup.absoluteNorm (K := F)).comp
      (IdeleGroup.equivAdeleRingUnitsContinuousMulEquiv F).symm.toMonoidHom)

def delta : E F ζ hζ →* (ℝ≥0)ˣ := (ideleAbs F).comp (p F ζ hζ)

def deltaHalf (t : E F ζ hζ) : ℂ :=
  (Real.sqrt (((delta F ζ hζ t : ℝ≥0) : ℝ)) : ℂ)

section Functions
variable {T : Type*} [Group T] (H : Subgroup T) (χ : H →* ℂˣ)

def ScalarFunctions : Submodule ℂ (T → ℂ) where
  carrier := {f | ∀ (h : H) (g : T), f ((h : T) * g) = (χ h : ℂ) * f g}
  zero_mem' := by simp
  add_mem' := by intro f k hf hk h g; simp [hf h g, hk h g, mul_add]
  smul_mem' := by intro c f hf h g; simp only [Pi.smul_apply, smul_eq_mul, hf h g]; ring

def evaluation (g : T) : ScalarFunctions H χ →ₗ[ℂ] ℂ where
  toFun f := f.val g
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def rightTranslation : Representation ℂ T (ScalarFunctions H χ) where
  toFun a :=
    { toFun := fun f => ⟨fun g => f.val (g * a), by
        intro h g; simpa only [mul_assoc] using f.property h (g * a)⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  map_one' := by ext f g; simp
  map_mul' := by intros; ext f g; simp [mul_assoc]

@[simp] theorem evaluation_covariance (f : ScalarFunctions H χ) (h : H) (g : T) :
    evaluation H χ ((h : T) * g) f = (χ h : ℂ) * evaluation H χ g f := f.property h g

@[simp] theorem evaluation_rightTranslation (a g : T) (f : ScalarFunctions H χ) :
    evaluation H χ g (rightTranslation H χ a f) = evaluation H χ (g * a) f := rfl

def RightLevel (J : Subgroup T) : Submodule ℂ (ScalarFunctions H χ) :=
  fixedSubmodule (rightTranslation H χ) J

theorem rightLevel_covariance (J : Subgroup T) (f : RightLevel H χ J)
    (g j : T) (hj : j ∈ J) : f.val.val (g * j) = f.val.val g := by
  have h := f.property ⟨j, hj⟩
  exact congrArg (fun u : ScalarFunctions H χ => u.val g) h
end Functions

structure Polarization where
  H : Subgroup (E F ζ hζ)
  closed : IsClosed (H : Set (E F ζ hζ))
  abelian : ∀ h k : H, h * k = k * h
  contains_center : Z F ζ hζ ≤ H
  character : ContinuousMonoidHom H ℂˣ

abbrev TorusFunctions (P : Polarization F ζ hζ) :=
  ScalarFunctions P.H P.character.toMonoidHom

def BorelFunctions (P : Polarization F ζ hζ) : Submodule ℂ (G F ζ hζ → ℂ) where
  carrier := {f | ∀ (h : P.H) (x : Adeles F) (g : G F ζ hζ),
    f (((h.val.val : G F ζ hζ) * N F ζ hζ x) * g) =
      deltaHalf F ζ hζ h.val * (P.character h : ℂ) * f g}
  zero_mem' := by simp
  add_mem' := by intro f k hf hk h x g; simp [hf h x g, hk h x g, mul_add]
  smul_mem' := by
    intro c f hf h x g
    simp only [Pi.smul_apply, smul_eq_mul, hf h x g]; ring

def borelRightTranslation (P : Polarization F ζ hζ) :
    Representation ℂ (G F ζ hζ) (BorelFunctions F ζ hζ P) where
  toFun a :=
    { toFun := fun f => ⟨fun g => f.val (g * a), by
        intro h x g; simpa only [mul_assoc] using f.property h x (g * a)⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  map_one' := by ext f g; simp
  map_mul' := by intros; ext f g; simp [mul_assoc]

def finitePart : Subgroup (G F ζ hζ) :=
  (⨅ w : InfinitePlace F,
    (RestrictedProduct.evalMonoidHom
      (fun v => KPLocalCover.CubicGL2Raw F ζ hζ v) (Sum.inl w)).ker).map
    ((KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ).comp
      (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ))

abbrev FiniteLevel := CompactOpenLevel (finitePart F ζ hζ)

def globalLevel (J : FiniteLevel F ζ hζ) : Subgroup (G F ζ hζ) :=
  (J.toOpenSubgroup : Subgroup (finitePart F ζ hζ)).map (finitePart F ζ hζ).subtype

abbrev TorusArch := InfinitePlace F → ℂ

def archDiagonalTuple (z : TorusArch F) :
    KPAdelicCoverRestrictedProduct.RestrictedCover F ζ hζ := by
  refine ⟨fun v => ?_, ?_⟩
  · cases v with
    | inl w =>
      let e := InfinitePlace.Completion.ringEquivComplexOfIsComplex
        (KPHilbert.infinite_isComplex F ζ hζ w)
      exact KPStandardLocalRootLifts.A F ζ hζ (Sum.inl w)
        (if h : z w = 0 then 1 else Units.mk0 (e.symm (z w))
          (by exact fun h0 => h (by simpa using congrArg e h0)))
    | inr q => exact 1
  · apply Filter.Eventually.of_forall
    intro v
    cases v with
    | inl w => exact Subgroup.mem_top _
    | inr q => exact Subgroup.one_mem _

def archDiagonalLift (z : TorusArch F) : G F ζ hζ :=
  KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
    (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ (archDiagonalTuple F ζ hζ z))

theorem archDiagonalLift_mem (z : TorusArch F) :
    archDiagonalLift F ζ hζ z ∈ torus F ζ hζ := by
  refine ⟨KPAdelicCoverRestrictedProduct.restrictedProjection F ζ hζ
    (archDiagonalTuple F ζ hζ z), rfl, ?_, ?_⟩
  · change KPAdelicCoverRestrictedProduct.matrixEntry F ζ hζ
      (archDiagonalTuple F ζ hζ z) 1 0 = 0
    apply Prod.ext
    · funext w
      simp [KPAdelicCoverRestrictedProduct.matrixEntry, archDiagonalTuple,
        KPStandardLocalRootLifts.A, KPLocalCover.sectionMap]
      rfl
    · apply RestrictedProduct.ext
      intro q
      change (1 : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr q)).g 1 0 = 0
      simp
  · change KPAdelicCoverRestrictedProduct.matrixEntry F ζ hζ
      (archDiagonalTuple F ζ hζ z) 0 1 = 0
    apply Prod.ext
    · funext w
      simp [KPAdelicCoverRestrictedProduct.matrixEntry, archDiagonalTuple,
        KPStandardLocalRootLifts.A, KPLocalCover.sectionMap]
      rfl
    · apply RestrictedProduct.ext
      intro q
      change (1 : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr q)).g 0 1 = 0
      simp

def torusArchChart (z : TorusArch F) : E F ζ hζ :=
  ⟨archDiagonalLift F ζ hζ z, archDiagonalLift_mem F ζ hζ z⟩

def torusArchDomain : Set (TorusArch F) := {z | ∀ w, z w ≠ 0}

section SmoothCharts
variable {T V : Type*} [Group T] [NormedAddCommGroup V] [NormedSpace ℝ V]
  (H : Subgroup T) (χ : H →* ℂˣ) (chart : V → T) (U : Set V)

def ArchSmooth : Submodule ℂ (ScalarFunctions H χ) where
  carrier := {f | ∀ g, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => f.val (chart z * g)) U}
  zero_mem' := by intro g; exact contDiffOn_const
  add_mem' := by intro f k hf hk g; exact (hf g).add (hk g)
  smul_mem' := by intro c f hf g; exact contDiffOn_const.smul (hf g)

def SmoothLevel (J : Subgroup T) : Submodule ℂ (ScalarFunctions H χ) :=
  ArchSmooth H χ chart U ⊓ RightLevel H χ J

def SmoothUnion {ι : Type*} (levels : ι → Subgroup T) :
    Submodule ℂ (ScalarFunctions H χ) := ⨆ i, SmoothLevel H χ chart U (levels i)

end SmoothCharts

abbrev TorusSmoothLevel (P : Polarization F ζ hζ) (J : FiniteLevel F ζ hζ) :=
  SmoothLevel P.H P.character.toMonoidHom (torusArchChart F ζ hζ)
    (torusArchDomain F) ((globalLevel F ζ hζ J).comap (torus F ζ hζ).subtype)

abbrev TorusSmoothUnion (P : Polarization F ζ hζ) :=
  SmoothUnion P.H P.character.toMonoidHom (torusArchChart F ζ hζ)
    (torusArchDomain F)
    (fun J : FiniteLevel F ζ hζ =>
      (globalLevel F ζ hζ J).comap (torus F ζ hζ).subtype)

section StageTopology
variable {T V : Type*} [Group T] [NormedAddCommGroup V] [NormedSpace ℝ V]
  (H : Subgroup T) (χ : H →* ℂˣ) (chart : V → T) (U : Set V)
  (hU : IsOpen U) (J : Subgroup T)

structure JetCompact where
  set : Set V
  compact : IsCompact set
  inside : set ⊆ U

def jetBound (g : T) (n : ℕ) (K : JetCompact U)
    (f : SmoothLevel H χ chart U J) : ℝ :=
  sSup ((fun z => ‖iteratedFDerivWithin ℝ n
    (fun y => f.val.val (chart y * g)) U z‖) '' K.set)

private lemma jet_bdd (hU : IsOpen U) (g : T) (n : ℕ) (K : JetCompact U)
    (f : SmoothLevel H χ chart U J) :
    BddAbove ((fun z => ‖iteratedFDerivWithin ℝ n
      (fun y => f.val.val (chart y * g)) U z‖) '' K.set) := by
  apply IsCompact.bddAbove
  apply K.compact.image_of_continuousOn
  exact ((f.property.1 g).continuousOn_iteratedFDerivWithin (by simp)
    hU.uniqueDiffOn).norm.mono K.inside

theorem jetBound_add_le (_hU : IsOpen U) (g : T) (n : ℕ) (K : JetCompact U)
    (f k : SmoothLevel H χ chart U J) :
    jetBound H χ chart U J g n K (f + k) ≤
      jetBound H χ chart U J g n K f + jetBound H χ chart U J g n K k := by
  let hU := _hU
  by_cases he : K.set.Nonempty
  · apply csSup_le (he.image _)
    rintro r ⟨z, hz, rfl⟩
    change ‖iteratedFDerivWithin ℝ n
      ((fun y => f.val.val (chart y * g)) + (fun y => k.val.val (chart y * g))) U z‖ ≤ _
    rw [iteratedFDerivWithin_add_apply
      ((f.property.1 g).of_le (by simp) z (K.inside hz))
      ((k.property.1 g).of_le (by simp) z (K.inside hz)) hU.uniqueDiffOn (K.inside hz)]
    exact (norm_add_le _ _).trans (add_le_add
      (le_csSup (jet_bdd H χ chart U J hU g n K f) ⟨z, hz, rfl⟩)
      (le_csSup (jet_bdd H χ chart U J hU g n K k) ⟨z, hz, rfl⟩))
  · have he' : K.set = ∅ := Set.not_nonempty_iff_eq_empty.mp he
    simp [jetBound, he', Real.sSup_empty]

theorem jetBound_smul (_hU : IsOpen U) (g : T) (n : ℕ) (K : JetCompact U)
    (c : ℂ) (f : SmoothLevel H χ chart U J) :
    jetBound H χ chart U J g n K (c • f) =
      ‖c‖ * jetBound H χ chart U J g n K f := by
  let hU := _hU
  by_cases he : K.set.Nonempty
  · have hp : ∀ z ∈ K.set, ‖iteratedFDerivWithin ℝ n
        (fun y => (c • f).val.val (chart y * g)) U z‖ =
      ‖c‖ * ‖iteratedFDerivWithin ℝ n (fun y => f.val.val (chart y * g)) U z‖ := by
      intro z hz
      change ‖iteratedFDerivWithin ℝ n (c • (fun y => f.val.val (chart y * g))) U z‖ = _
      rw [iteratedFDerivWithin_const_smul_apply
        ((f.property.1 g).of_le (by simp) z (K.inside hz)) hU.uniqueDiffOn (K.inside hz)]
      exact norm_smul c _
    unfold jetBound
    rw [Set.image_congr hp, ← Set.image_image]
    exact ((isLUB_csSup (he.image _) (jet_bdd H χ chart U J hU g n K f)).mul_left
      (norm_nonneg c)).csSup_eq ((he.image _).image _)
  · have he' : K.set = ∅ := Set.not_nonempty_iff_eq_empty.mp he
    simp [jetBound, he', Real.sSup_empty]

def jetSeminorm (g : T) (n : ℕ) (K : JetCompact U) :
    Seminorm ℂ (SmoothLevel H χ chart U J) :=
  Seminorm.of (jetBound H χ chart U J g n K)
    (jetBound_add_le H χ chart U J hU g n K)
    (jetBound_smul H χ chart U J hU g n K)

def smoothLevelTopology : TopologicalSpace (SmoothLevel H χ chart U J) :=
  (SeminormFamily.moduleFilterBasis (fun i : T × ℕ × JetCompact U =>
    jetSeminorm H χ chart U hU J i.1 i.2.1 i.2.2)).topology

variable {ι : Type*} (levels : ι → Subgroup T)

def stageInclusion (i : ι) : SmoothLevel H χ chart U (levels i) →ₗ[ℂ]
    SmoothUnion H χ chart U levels :=
  Submodule.inclusion (le_iSup (fun i => SmoothLevel H χ chart U (levels i)) i)

def finalSeminorms :=
  {q : Seminorm ℂ (SmoothUnion H χ chart U levels) // ∀ i,
    @Continuous (SmoothLevel H χ chart U (levels i)) ℝ
      (smoothLevelTopology H χ chart U hU (levels i)) inferInstance
      (q ∘ stageInclusion H χ chart U levels i)}

def finalLocallyConvexTopology : TopologicalSpace (SmoothUnion H χ chart U levels) :=
  (SeminormFamily.moduleFilterBasis
    (fun q : finalSeminorms H χ chart U hU levels => q.val)).topology

theorem finalLocallyConvexTopology_locallyConvex :
    letI := finalLocallyConvexTopology H χ chart U hU levels
    LocallyConvexSpace ℝ (SmoothUnion H χ chart U levels) := by
  letI := finalLocallyConvexTopology H χ chart U hU levels
  exact (show WithSeminorms
    (fun q : finalSeminorms H χ chart U hU levels => q.val) from ⟨rfl⟩).toLocallyConvexSpace

theorem stageInclusion_continuous (i : ι) :
    @Continuous (SmoothLevel H χ chart U (levels i)) (SmoothUnion H χ chart U levels)
      (smoothLevelTopology H χ chart U hU (levels i))
      (finalLocallyConvexTopology H χ chart U hU levels)
      (stageInclusion H χ chart U levels i) := by
  letI := smoothLevelTopology H χ chart U hU (levels i)
  letI := finalLocallyConvexTopology H χ chart U hU levels
  have hp : WithSeminorms (fun j : T × ℕ × JetCompact U =>
    jetSeminorm H χ chart U hU (levels i) j.1 j.2.1 j.2.2) := ⟨rfl⟩
  letI := hp.isTopologicalAddGroup
  have hq : WithSeminorms
    (fun q : finalSeminorms H χ chart U hU levels => q.val) := ⟨rfl⟩
  apply WithSeminorms.continuous_of_continuous_comp
    (E := SmoothLevel H χ chart U (levels i))
    (𝕝 := ℂ) (𝕝₂ := ℂ) (τ₁₂ := RingHom.id ℂ) hq
    (stageInclusion H χ chart U levels i)
  intro q
  exact q.property i
end StageTopology

theorem torusArchDomain_open : IsOpen (torusArchDomain F) := by
  simpa only [torusArchDomain, Set.setOf_forall] using
    isOpen_iInter_of_finite (fun w => isOpen_ne_fun (continuous_apply w) continuous_const)

def torusSmoothTopology (P : Polarization F ζ hζ) :
    TopologicalSpace (TorusSmoothUnion F ζ hζ P) :=
  finalLocallyConvexTopology P.H P.character.toMonoidHom
    (torusArchChart F ζ hζ) (torusArchDomain F) (torusArchDomain_open F)
    (fun J : FiniteLevel F ζ hζ =>
      (globalLevel F ζ hζ J).comap (torus F ζ hζ).subtype)

end DedekindZetaZeroFree.KPGlobalTorusFunctionData

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Torus.RationalCenterCharacterData
section







open scoped NumberField Classical BigOperators NNReal
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.KPGlobalCenterRationalCharacterExtension
noncomputable section
set_option autoImplicit false
variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
abbrev E := KPGlobalTorusFunctionData.E F ζ hζ
abbrev Z := KPGlobalTorusFunctionData.Z F ζ hζ
abbrev Ideles := KPGlobalTorusFunctionData.Ideles F
abbrev Raw := KPAdelicCoverRestrictedProduct.RestrictedCover F ζ hζ

def localAbs (v : KPHilbert.Place F) (y : (KPHilbert.Completion F v)ˣ) : ℝ≥0 := by
  cases v with
  | inl w => exact ‖(y : w.Completion)‖₊ ^ 2
  | inr q => exact ‖(y : q.adicCompletion F)‖₊

theorem localAbs_pos (v : KPHilbert.Place F) (y : (KPHilbert.Completion F v)ˣ) :
    0 < localAbs F v y := by
  cases v with
  | inl w => exact pow_pos (by exact_mod_cast norm_pos_iff.mpr (Units.ne_zero y)) 2
  | inr q => exact_mod_cast norm_pos_iff.mpr (Units.ne_zero y)

def positiveComplex : (ℝ≥0)ˣ →* ℂˣ :=
  Units.map (Complex.ofRealHom.toMonoidHom.comp NNReal.toRealHom.toMonoidHom)

def sixthPower : (ℝ≥0)ˣ →* (ℝ≥0)ˣ := Units.map (NNReal.rpowMonoidHom (1 / 6))

def localValue (v : KPHilbert.Place F) (g : KPLocalCover.CubicGL2Raw F ζ hζ v) : ℂˣ :=
  if h : IsUnit (g.g 0 0) ∧ IsUnit (g.g 1 1) then
    KPGlobalTorusFunctionData.iota F ζ hζ g.epsilon *
      positiveComplex (sixthPower (Units.mk0
        (localAbs F v (h.1.unit * h.2.unit⁻¹)) (ne_of_gt (localAbs_pos F v _))))
  else 1

def rawCenter : Subgroup (Raw F ζ hζ) :=
  ((Z F ζ hζ).map (E F ζ hζ).subtype).comap
    ((KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ).comp
      (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ))

def rawProduct (x : rawCenter F ζ hζ) : ℂˣ :=
  ∏ᶠ v, localValue F ζ hζ v (x.val v)

def rationalCenterSubgroup : Subgroup (E F ζ hζ) :=
  (KPGlobalTorusFunctionData.s F ζ hζ).range ⊔ Z F ζ hζ

end
end DedekindZetaZeroFree.KPGlobalCenterRationalCharacterExtension

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Torus.ClosednessAndNormChartFormula
section






open scoped NumberField Classical Matrix NNReal
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.KPGlobalTorusBorelNormTwistTransport.AnalyticInputs
noncomputable section
variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
open KPAdelicCoverRestrictedProduct KPGlobalTorusFunctionData
set_option maxRecDepth 2000
set_option maxHeartbeats 800000
private theorem archmatrix (z : TorusArch F) :
    let A := restrictedProjection F ζ hζ (archDiagonalTuple F ζ hζ z)
    A 1 0 = 0 ∧ A 0 1 = 0 ∧ A 1 1 = 1 := by
  dsimp [restrictedProjection, matrixValue, matrixEntry]
  constructor
  · apply Prod.ext
    · funext w
      change _ = 0
      simp [archDiagonalTuple, KPStandardLocalRootLifts.A, KPLocalCover.sectionMap]
    · apply RestrictedProduct.ext
      intro w
      change _ = 0
      simp [archDiagonalTuple]
  constructor
  · apply Prod.ext
    · funext w
      change _ = 0
      simp [archDiagonalTuple, KPStandardLocalRootLifts.A, KPLocalCover.sectionMap]
    · apply RestrictedProduct.ext
      intro w
      change _ = 0
      simp [archDiagonalTuple]
  · apply Prod.ext
    · funext w
      change _ = 1
      simp [archDiagonalTuple, KPStandardLocalRootLifts.A, KPLocalCover.sectionMap]
    · apply RestrictedProduct.ext
      intro w
      change _ = 1
      simp [archDiagonalTuple]
private theorem archp (z : TorusArch F) :
    (p F ζ hζ (torusArchChart F ζ hζ z) : KPAdelicCoverRestrictedProduct.Adeles F) =
      (restrictedProjection F ζ hζ (archDiagonalTuple F ζ hζ z)) 0 0 := by
  let A := restrictedProjection F ζ hζ (archDiagonalTuple F ζ hζ z)
  obtain ⟨h10, h01, h11⟩ := archmatrix F ζ hζ z
  have hq : QuotientGroup.mk' (scalarSubgroup F) A =
      pglProjection F ζ hζ (torusArchChart F ζ hζ z).val := rfl
  have hr := ratio_formula F
    ⟨pglProjection F ζ hζ (torusArchChart F ζ hζ z).val,
      (torusArchChart F ζ hζ z).property⟩ A hq h10 h01
  change (torusRatio F ⟨pglProjection F ζ hζ (torusArchChart F ζ hζ z).val,
      (torusArchChart F ζ hζ z).property⟩ : KPAdelicCoverRestrictedProduct.Adeles F) = _
  rw [hr]
  have h1 : (diagonal_entries_units F A h10 h01).2.unit = 1 := by
    apply Units.ext
    simpa using h11
  rw [h1]
  simp [A]
private theorem archp_finite (z : TorusArch F) :
    ((IdeleGroup.equivAdeleRingUnitsContinuousMulEquiv F).symm
      (p F ζ hζ (torusArchChart F ζ hζ z))).2 = 1 := by
  apply (IdeleGroup.finiteEquivFiniteAdeleUnits (K := F)).injective
  apply Units.ext
  have hr := congrArg Prod.snd (archp F ζ hζ z)
  change _ = (1 : IsDedekindDomain.FiniteAdeleRing (𝓞 F) F)
  change _ = (1 : IsDedekindDomain.FiniteAdeleRing (𝓞 F) F) at hr
  have he := congrArg (fun u : KPAdelicCoverRestrictedProduct.Ideles F => u.val.2)
    ((IdeleGroup.equivAdeleRingUnitsContinuousMulEquiv F).apply_symm_apply
      (p F ζ hζ (torusArchChart F ζ hζ z)))
  change _ = (p F ζ hζ (torusArchChart F ζ hζ z)).val.2 at he
  change (IdeleGroup.finiteEquivFiniteAdeleUnits (K := F)
    ((IdeleGroup.equivAdeleRingUnitsContinuousMulEquiv F).symm
      (p F ζ hζ (torusArchChart F ζ hζ z))).2).val = _ at he
  exact he.trans hr
private theorem archp_infinite (z : TorusArch F)
    (hz : z ∈ torusArchDomain F) (w : InfinitePlace F) :
    ((InfiniteIdeleGroup.component w
      ((IdeleGroup.equivAdeleRingUnitsContinuousMulEquiv F).symm
        (p F ζ hζ (torusArchChart F ζ hζ z))).1 : w.Completionˣ) : w.Completion) =
      (InfinitePlace.Completion.ringEquivComplexOfIsComplex
        (KPHilbert.infinite_isComplex F ζ hζ w)).symm (z w) := by
  have hr := congrArg (fun a : KPAdelicCoverRestrictedProduct.Adeles F => a.1 w)
    (archp F ζ hζ z)
  have he := congrArg (fun u : KPAdelicCoverRestrictedProduct.Ideles F => u.val.1 w)
    ((IdeleGroup.equivAdeleRingUnitsContinuousMulEquiv F).apply_symm_apply
      (p F ζ hζ (torusArchChart F ζ hζ z)))
  change ((InfiniteIdeleGroup.component w
    ((IdeleGroup.equivAdeleRingUnitsContinuousMulEquiv F).symm
      (p F ζ hζ (torusArchChart F ζ hζ z))).1 : w.Completionˣ) : w.Completion) = _ at he
  rw [he, hr]
  simp [restrictedProjection, matrixValue, matrixEntry, archDiagonalTuple,
    KPStandardLocalRootLifts.A, KPLocalCover.sectionMap, hz w]

theorem delta_chart_formula (z : TorusArch F) (hz : z ∈ torusArchDomain F) :
    (((delta F ζ hζ (torusArchChart F ζ hζ z) : ℝ≥0) : ℝ)) =
      ∏ w : InfinitePlace F, ‖z w‖ ^ 2 := by
  change (((IdeleGroup.absoluteNorm
    ((IdeleGroup.equivAdeleRingUnitsContinuousMulEquiv F).symm
      (p F ζ hζ (torusArchChart F ζ hζ z))))⁻¹ : ℝ≥0ˣ) : ℝ) = _
  rw [IdeleGroup.absoluteNorm_apply, archp_finite F ζ hζ z, map_one, one_mul, inv_inv,
    InfiniteIdeleGroup.archimedeanNorm_apply]
  simp only [Units.coe_prod, Units.val_pow_eq_pow_val, nnnormUnitHom_val,
    NNReal.coe_prod, NNReal.coe_pow, coe_nnnorm]
  apply Finset.prod_congr rfl
  intro w _
  rw [archp_infinite F ζ hζ z hz w,
    (KPHilbert.infinite_isComplex F ζ hζ w).mult_eq_two]
  congr 1
  let e := InfinitePlace.Completion.isometryEquivComplexOfIsComplex
    (KPHilbert.infinite_isComplex F ζ hζ w)
  have h := e.symm.isometry.dist_eq (z w) 0
  change dist ((InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (KPHilbert.infinite_isComplex F ζ hζ w)).symm (z w))
      ((InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (KPHilbert.infinite_isComplex F ζ hζ w)).symm 0) = _ at h
  simpa only [dist_zero_right, map_zero] using h

end
end DedekindZetaZeroFree.KPGlobalTorusBorelNormTwistTransport.AnalyticInputs

section

open scoped NumberField Classical Matrix NNReal
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.KPGlobalTorusBorelNormTwistTransport.AnalyticInputs
noncomputable section
variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
open KPAdelicCoverRestrictedProduct KPGlobalTorusFunctionData
set_option maxRecDepth 2000
set_option maxHeartbeats 800000

private theorem diagonal_preimage :
    (fun A : AdelicGL2 F => QuotientGroup.mk' (scalarSubgroup F) A) ⁻¹'
      (ordinaryTorus F : Set (AdelicPGL2 F)) = {A | A 1 0 = 0 ∧ A 0 1 = 0} := by
  ext A
  constructor
  · rintro ⟨B, hB, h10, h01⟩
    have h : B⁻¹ * A ∈ scalarSubgroup F := QuotientGroup.eq.mp hB
    obtain ⟨u, hu⟩ := h
    have hA : A = B * Matrix.GeneralLinearGroup.scalar (Fin 2) u := by
      rw [hu]; simp
    rw [hA]
    simp [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_scalar,
      Matrix.mul_apply, Matrix.scalar_apply, h10, h01]
  · rintro ⟨h10, h01⟩
    exact ⟨A, rfl, h10, h01⟩
private theorem ordinarytorusclosed : IsClosed (ordinaryTorus F : Set (AdelicPGL2 F)) := by
  rw [← (QuotientGroup.isQuotientMap_mk (scalarSubgroup F)).isClosed_preimage]
  change IsClosed ((fun A : AdelicGL2 F => QuotientGroup.mk' (scalarSubgroup F) A) ⁻¹' _)
  rw [diagonal_preimage]
  have hc (i j : Fin 2) : Continuous (fun A : AdelicGL2 F => A i j) :=
    (continuous_apply j).comp (Matrix.GeneralLinearGroup.continuous_apply
      (fun A : AdelicGL2 F => A) continuous_id i)
  exact (isClosed_eq (hc 1 0) continuous_const).inter (isClosed_eq (hc 0 1) continuous_const)

theorem actualtorusclosed : IsClosed (torus F ζ hζ : Set (KPGlobalTorusFunctionData.G F ζ hζ)) := by
  exact (ordinarytorusclosed F).preimage (adelic_pgl_topological_cover F ζ hζ).2.2.2.continuous
end
end DedekindZetaZeroFree.KPGlobalTorusBorelNormTwistTransport.AnalyticInputs

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.JetMultiplierContinuity
section






namespace DedekindZetaZeroFree.KPGlobalTorusBorelNormTwistTransport.JetMultiplierRaw

noncomputable section
open MeasureTheory
open scoped BigOperators NNReal
open KPGlobalTorusFunctionData

variable {T V : Type*} [Group T] [NormedAddCommGroup V] [NormedSpace ℝ V]
variable (H : Subgroup T) (χ : H →* ℂˣ) (chart : V → T) (U : Set V)
  (hU : IsOpen U) (J : Subgroup T)

set_option maxHeartbeats 800000
include hU

theorem jet_image_bddAbove (g : T) (n : ℕ) (K : JetCompact U)
    (f : SmoothLevel H χ chart U J) :
    BddAbove ((fun z => ‖iteratedFDerivWithin ℝ n
      (fun y => f.val.val (chart y * g)) U z‖) '' K.set) := by
  have hc := (f.property.1 g).continuousOn_iteratedFDerivWithin
    (m := n) (by simp) hU.uniqueDiffOn
  exact (K.compact.image_of_continuousOn (hc.norm.mono K.inside)).bddAbove

theorem norm_jet_le (g : T) (n : ℕ) (K : JetCompact U)
    (f : SmoothLevel H χ chart U J) (z : V) (hz : z ∈ K.set) :
    ‖iteratedFDerivWithin ℝ n (fun y => f.val.val (chart y * g)) U z‖ ≤
      jetBound H χ chart U J g n K f := by
  exact le_csSup (jet_image_bddAbove H χ chart U hU J g n K f) ⟨z, hz, rfl⟩

theorem multiplier_jet_bound (a : V → ℂ) (ha : ContDiffOn ℝ (⊤ : ℕ∞) a U)
    (n : ℕ) (K : JetCompact U) :
    ∃ C : ℝ≥0, ∀ z ∈ K.set, ‖iteratedFDerivWithin ℝ n a U z‖ ≤ C := by
  obtain ⟨C, hC⟩ := K.compact.exists_bound_of_continuousOn
    ((ha.continuousOn_iteratedFDerivWithin (m := n) (by simp) hU.uniqueDiffOn).mono K.inside)
  exact ⟨⟨max C 0, le_max_right _ _⟩, fun z hz => (hC z hz).trans (le_max_left _ _)⟩

theorem linearMap_jet_bound (ψ : H →* ℂˣ)
    (A : SmoothLevel H χ chart U J →ₗ[ℂ] SmoothLevel H ψ chart U J)
    (a : T → ℂ)
    (ha : ∀ g, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => a (chart z * g)) U)
    (hA : ∀ f t, (A f).val.val t = a t * f.val.val t)
    (g : T) (n : ℕ) (K : JetCompact U) :
    ∃ C : ℕ → ℝ≥0, ∀ f,
      jetSeminorm H ψ chart U hU J g n K (A f) ≤
        (∑ i ∈ Finset.range (n + 1), C i • jetSeminorm H χ chart U hU J g (n - i) K) f := by
  have hb := fun i => multiplier_jet_bound U hU (fun z => a (chart z * g)) (ha g) i K
  choose C hC using hb
  refine ⟨fun i => (n.choose i : ℝ≥0) * C i, fun f => ?_⟩
  change jetBound H ψ chart U J g n K (A f) ≤ _
  by_cases hK : K.set.Nonempty
  · apply csSup_le (hK.image _)
    rintro _ ⟨z, hz, rfl⟩
    have hfun : (fun y => (A f).val.val (chart y * g)) =
        (fun y => a (chart y * g) * f.val.val (chart y * g)) := by
      funext y; exact hA f _
    rw [hfun]
    calc
      _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
          ‖iteratedFDerivWithin ℝ i (fun y => a (chart y * g)) U z‖ *
          ‖iteratedFDerivWithin ℝ (n - i) (fun y => f.val.val (chart y * g)) U z‖ :=
        norm_iteratedFDerivWithin_mul_le (ha g) (f.property.1 g)
          hU.uniqueDiffOn (K.inside hz) (by simp)
      _ ≤ ∑ i ∈ Finset.range (n + 1), ((n.choose i : ℝ≥0) * C i : ℝ) *
          jetBound H χ chart U J g (n - i) K f := by
        apply Finset.sum_le_sum
        intro i hi
        simp only [NNReal.coe_mul, NNReal.coe_natCast]
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left (hC i z hz) (by positivity))
          (norm_jet_le H χ chart U hU J g (n - i) K f z hz)
          (norm_nonneg _) (by positivity)
      _ = _ := by
        simp only [sum_apply, smul_apply]
        simp [jetSeminorm, NNReal.smul_def, Seminorm.of]
        rfl
  · have he : K.set = ∅ := Set.not_nonempty_iff_eq_empty.mp hK
    simp only [jetBound, he, Set.image_empty, Real.sSup_empty]
    exact apply_nonneg (∑ i ∈ Finset.range (n + 1),
      ((n.choose i : ℝ≥0) * C i) • jetSeminorm H χ chart U hU J g (n - i) K) f

theorem linearMap_continuous (ψ : H →* ℂˣ)
    (A : SmoothLevel H χ chart U J →ₗ[ℂ] SmoothLevel H ψ chart U J)
    (a : T → ℂ)
    (ha : ∀ g, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => a (chart z * g)) U)
    (hA : ∀ f t, (A f).val.val t = a t * f.val.val t) :
    @Continuous _ _ (smoothLevelTopology H χ chart U hU J)
      (smoothLevelTopology H ψ chart U hU J) A := by
  letI := smoothLevelTopology H χ chart U hU J
  letI := smoothLevelTopology H ψ chart U hU J
  let p := fun i : T × ℕ × JetCompact U =>
    jetSeminorm H χ chart U hU J i.1 i.2.1 i.2.2
  let q := fun i : T × ℕ × JetCompact U =>
    jetSeminorm H ψ chart U hU J i.1 i.2.1 i.2.2
  have hp : WithSeminorms p := ⟨rfl⟩
  have hq : WithSeminorms q := ⟨rfl⟩
  letI := hp.isTopologicalAddGroup
  apply WithSeminorms.continuous_of_continuous_comp
    (E := SmoothLevel H χ chart U J) (F := SmoothLevel H ψ chart U J)
    (𝕝 := ℂ) (𝕝₂ := ℂ) (τ₁₂ := RingHom.id ℂ) hq A
  rintro ⟨g, n, K⟩
  obtain ⟨C, hC⟩ := linearMap_jet_bound H χ chart U hU J ψ A a ha hA g n K
  apply Seminorm.continuous_of_le (q := ∑ i ∈ Finset.range (n + 1),
    C i • jetSeminorm H χ chart U hU J g (n - i) K)
  · convert (continuous_finsetSum (Finset.range (n + 1)) (fun i _ =>
        (hp.continuous_seminorm (g, n - i, K)).const_smul (C i))) using 1
    funext f
    simp only [sum_apply, smul_apply, Pi.smul_apply]
    rfl
  · exact hC

end
end DedekindZetaZeroFree.KPGlobalTorusBorelNormTwistTransport.JetMultiplierRaw

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Cubic.Wild.ResidualScalarSubmodules
section






noncomputable section

open scoped NumberField

namespace DedekindZetaZeroFree.KPWildActualResidual

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

instance kernelImageAdd (U : Submodule ℂ (KPGlobalTorusFunctionData.G F ζ hζ → ℂ)) :
    AddCommGroup U := Submodule.addCommGroup U

end DedekindZetaZeroFree.KPWildActualResidual

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.TorusCovariance.AdelicDilationJacobian
section






noncomputable section
open MeasureTheory
open scoped Classical NumberField ENNReal NNReal Topology
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.KPGlobalResidualKernel.ScatteringResidue
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}

theorem adelic_integral_mul_idele_inv (μ : Measure (KPGlobalTorusFunctionData.Adeles F)) [μ.IsAddHaarMeasure]
    (a : (KPGlobalTorusFunctionData.Adeles F)ˣ) (k : KPGlobalTorusFunctionData.Adeles F → ℂ) :
    (∫ x, k (x * (↑a⁻¹ : KPGlobalTorusFunctionData.Adeles F)) ∂μ) =
      ((addEquivAddHaarChar (ContinuousAddEquiv.mulLeft a) : ℝ) : ℂ) * ∫ x, k x ∂μ := by
  let T := ContinuousAddEquiv.mulLeft a
  let m := addEquivAddHaarChar T
  have hm := addEquivAddHaarChar_smul_map μ T.symm
  rw [addEquivAddHaarChar_symm] at hm
  have hmap : μ.map T.symm = m • μ := by
    have hh := congrArg (fun ν : Measure (KPGlobalTorusFunctionData.Adeles F) => m • ν) hm
    simpa [m, smul_smul, mul_inv_cancel₀ (addEquivAddHaarChar_pos T).ne'] using hh
  have he : ⇑T.symm.toMeasurableEquiv = fun x : KPGlobalTorusFunctionData.Adeles F =>
      x * (↑a⁻¹ : KPGlobalTorusFunctionData.Adeles F) := by
    ext x
    apply T.injective
    change T (T.symm x) = (↑a : KPGlobalTorusFunctionData.Adeles F) * (x * ↑a⁻¹)
    rw [T.apply_symm_apply, mul_left_comm, Units.mul_inv, mul_one]
  have hh := integral_map_equiv (μ := μ) T.symm.toMeasurableEquiv k
  rw [he] at hh
  have heT : ⇑T.symm = fun x : KPGlobalTorusFunctionData.Adeles F => x * ↑a⁻¹ := he
  rw [heT] at hmap
  rw [← hh, hmap, integral_smul_nnreal_measure]
  rfl

end DedekindZetaZeroFree.KPGlobalResidualKernel.ScatteringResidue

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Torus.CenterCubeIdeles
section






open scoped NumberField Classical BigOperators NNReal
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.KPGlobalCenterRationalCharacterExtension.CubeDiagonalProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

 def torusHom :
    KPGlobalCubicIdelePairing.E F ζ hζ →* KPGlobalTorusFunctionData.E F ζ hζ where
  toFun u := ⟨u.val.1, by
    change KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ u.val.1 ∈
      KPGlobalTorusFunctionData.ordinaryTorus F
    have hmem : KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ u.val.1 =
        KPGlobalCubicIdelePairing.diagonalPGL F u.val.2 := u.property
    rw [hmem]
    refine ⟨KPGlobalCubicIdelePairing.diagonalMatrix F u.val.2, rfl, ?_, ?_⟩
    · simp [KPGlobalCubicIdelePairing.diagonalMatrix]
    · simp [KPGlobalCubicIdelePairing.diagonalMatrix]⟩
  map_one' := Subtype.ext rfl
  map_mul' u v := Subtype.ext rfl

theorem diagonalPGL_injective :
    Function.Injective (KPGlobalCubicIdelePairing.diagonalPGL F) := by
  intro y y' h
  have h2 := h
  rw [KPGlobalCubicIdelePairing.diagonalPGL, MonoidHom.comp_apply, MonoidHom.comp_apply]
    at h2
  rw [QuotientGroup.mk'_eq_mk'] at h2
  obtain ⟨z, hz, hzy⟩ := h2
  obtain ⟨l, rfl⟩ := hz
  have hzy' : KPGlobalCubicIdelePairing.diagonalMatrix F y *
      Matrix.GeneralLinearGroup.scalar (Fin 2) l =
      KPGlobalCubicIdelePairing.diagonalMatrix F y' := hzy
  have h11 := congrArg (fun A : KPAdelicCoverRestrictedProduct.AdelicGL2 F =>
    (A : Matrix (Fin 2) (Fin 2) (KPAdelicCoverRestrictedProduct.Adeles F)) 1 1) hzy'
  have h00 := congrArg (fun A : KPAdelicCoverRestrictedProduct.AdelicGL2 F =>
    (A : Matrix (Fin 2) (Fin 2) (KPAdelicCoverRestrictedProduct.Adeles F)) 0 0) hzy'
  simp [KPGlobalCubicIdelePairing.diagonalMatrix, Matrix.GeneralLinearGroup.coe_scalar,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply_eq,
    Matrix.diagonal_apply_ne] at h11 h00
  rw [h11] at h00
  exact Units.ext (by simpa using h00)

private theorem torusHom_injective : Function.Injective (torusHom F ζ hζ) := by
  intro u v huv
  have h1 : u.val.1 = v.val.1 := congrArg Subtype.val huv
  have hu : KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ u.val.1 =
      KPGlobalCubicIdelePairing.diagonalPGL F u.val.2 := u.property
  have hv : KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ v.val.1 =
      KPGlobalCubicIdelePairing.diagonalPGL F v.val.2 := v.property
  have h2 : KPGlobalCubicIdelePairing.diagonalPGL F u.val.2 =
      KPGlobalCubicIdelePairing.diagonalPGL F v.val.2 := by
    rw [← hu, h1, hv]
  have h3 : u.val.2 = v.val.2 := diagonalPGL_injective F h2
  exact Subtype.ext (Prod.ext h1 h3)

 def toOrdinary (x : KPGlobalTorusFunctionData.E F ζ hζ) :
    KPGlobalTorusFunctionData.ordinaryTorus F :=
  ⟨KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ x.val, x.property⟩

theorem diagonalPGL_torusRatio (t : KPGlobalTorusFunctionData.ordinaryTorus F) :
    KPGlobalCubicIdelePairing.diagonalPGL F (KPGlobalTorusFunctionData.torusRatio F t) =
      t.val := by
  let A := Classical.choose t.property
  have hA := Classical.choose_spec t.property
  have h10 : A 1 0 = 0 := hA.2.1
  have h01 : A 0 1 = 0 := hA.2.2
  have hratio : ((KPGlobalTorusFunctionData.torusRatio F t : KPAdelicCoverRestrictedProduct.Ideles F) :
      KPAdelicCoverRestrictedProduct.Adeles F) =
      ((KPGlobalTorusFunctionData.diagonal_entries_units F A h10 h01).1.unit :
        KPAdelicCoverRestrictedProduct.Adeles F) *
      (((KPGlobalTorusFunctionData.diagonal_entries_units F A h10 h01).2.unit⁻¹ :
        (KPAdelicCoverRestrictedProduct.Adeles F)ˣ) :
        KPAdelicCoverRestrictedProduct.Adeles F) :=
    KPGlobalTorusFunctionData.ratio_formula F t A hA.1 h10 h01
  have hmat : KPGlobalCubicIdelePairing.diagonalMatrix F (KPGlobalTorusFunctionData.torusRatio F t) *
      Matrix.GeneralLinearGroup.scalar (Fin 2)
        (KPGlobalTorusFunctionData.diagonal_entries_units F A h10 h01).2.unit = A := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
        KPGlobalCubicIdelePairing.diagonalMatrix, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne]
    · rw [← IsUnit.unit_spec (KPGlobalTorusFunctionData.diagonal_entries_units F A h10 h01).2]
      rw [hratio, IsUnit.unit_spec
        (KPGlobalTorusFunctionData.diagonal_entries_units F A h10 h01).1]
      rw [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
    · rw [h01]
    · rw [h10]
  rw [KPGlobalCubicIdelePairing.diagonalPGL, MonoidHom.comp_apply, ← hA.1]
  rw [QuotientGroup.mk'_eq_mk']
  exact ⟨Matrix.GeneralLinearGroup.scalar (Fin 2)
    (KPGlobalTorusFunctionData.diagonal_entries_units F A h10 h01).2.unit,
    ⟨(KPGlobalTorusFunctionData.diagonal_entries_units F A h10 h01).2.unit, rfl⟩, hmat⟩

private theorem torusHom_surjective : Function.Surjective (torusHom F ζ hζ) := by
  intro w
  refine ⟨⟨(w.val, KPGlobalTorusFunctionData.torusRatio F (toOrdinary F ζ hζ w)), ?_⟩, ?_⟩
  · exact (diagonalPGL_torusRatio F (toOrdinary F ζ hζ w)).symm
  · exact Subtype.ext rfl

private theorem p_torusHom (u : KPGlobalCubicIdelePairing.E F ζ hζ) :
    KPGlobalTorusFunctionData.p F ζ hζ (torusHom F ζ hζ u) =
      KPGlobalCubicIdelePairing.torusProjection F ζ hζ u := by
  have h := diagonalPGL_torusRatio F (toOrdinary F ζ hζ (torusHom F ζ hζ u))
  have h1 : KPGlobalTorusFunctionData.p F ζ hζ (torusHom F ζ hζ u) =
      KPGlobalTorusFunctionData.torusRatio F (toOrdinary F ζ hζ (torusHom F ζ hζ u)) :=
    rfl
  rw [h1]
  refine diagonalPGL_injective F (h.trans ?_)
  show KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ (torusHom F ζ hζ u).val =
    KPGlobalCubicIdelePairing.diagonalPGL F (KPGlobalCubicIdelePairing.torusProjection F ζ hζ u)
  exact u.property

theorem covered_torus_center_eq_cubes :
    Z F ζ hζ = (CubicCharacters.cubes (Ideles F)).comap
      (KPGlobalTorusFunctionData.p F ζ hζ) := by
  ext x
  change x ∈ Subgroup.center (KPGlobalTorusFunctionData.E F ζ hζ) ↔
    KPGlobalTorusFunctionData.p F ζ hζ x ∈
      CubicCharacters.cubes (KPAdelicCoverRestrictedProduct.Ideles F)
  constructor
  · intro hx
    obtain ⟨u, rfl⟩ := torusHom_surjective F ζ hζ x
    rw [p_torusHom F ζ hζ u]
    rw [← Subgroup.mem_comap, ← KPGlobalCubicIdelePairing.torus_center F ζ hζ]
    apply Subgroup.mem_center_iff.mpr
    intro y
    apply torusHom_injective F ζ hζ
    rw [map_mul, map_mul]
    exact Subgroup.mem_center_iff.mp hx (torusHom F ζ hζ y)
  · intro hx
    apply Subgroup.mem_center_iff.mpr
    intro y
    obtain ⟨u, rfl⟩ := torusHom_surjective F ζ hζ x
    obtain ⟨v, rfl⟩ := torusHom_surjective F ζ hζ y
    rw [p_torusHom F ζ hζ u] at hx
    rw [← Subgroup.mem_comap, ← KPGlobalCubicIdelePairing.torus_center F ζ hζ] at hx
    rw [← map_mul, ← map_mul]
    exact congrArg (torusHom F ζ hζ) (Subgroup.mem_center_iff.mp hx v)

end
end DedekindZetaZeroFree.KPGlobalCenterRationalCharacterExtension.CubeDiagonalProduct

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Torus.LocalDiagonalRatioCoordinates
section






open scoped NumberField Classical BigOperators NNReal
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.KPGlobalCenterRationalCharacterModulus
noncomputable section
set_option autoImplicit false

theorem raw_torus_local_ratio (F : Type) [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (x : KPAdelicCoverRestrictedProduct.RestrictedCover F ζ hζ)
    (t : KPGlobalTorusFunctionData.E F ζ hζ)
    (hx : KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
      (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ x) = t.val)
    (v : KPHilbert.Place F) :
    ∃ h : IsUnit ((x v).g 0 0) ∧ IsUnit ((x v).g 1 1),
      h.1.unit * h.2.unit⁻¹ =
        KPGlobalCubicIdelePairing.ideleEval F v (KPGlobalTorusFunctionData.p F ζ hζ t) := by
  classical
  set A : KPAdelicCoverRestrictedProduct.AdelicGL2 F :=
    KPAdelicCoverRestrictedProduct.restrictedProjection F ζ hζ x with hA

  have hpgl : KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ t.val =
      QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F) A := by
    rw [hA, ← hx]
    simp only [KPAdelicCoverRestrictedProduct.pglProjection,
      KPAdelicCoverRestrictedProduct.scalarQuotient,
      KPAdelicCoverRestrictedProduct.projection_amalgamation,
      QuotientGroup.mk'_apply, QuotientGroup.lift_mk', MonoidHom.comp_apply]

  obtain ⟨B, hB, hB10, hB01⟩ := t.property
  have hAB : QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F) A =
      QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F) B := by
    rw [← hpgl, hB]

  obtain ⟨z, hz, hzA⟩ :=
    (QuotientGroup.mk'_eq_mk' (N := KPAdelicCoverRestrictedProduct.scalarSubgroup F)).mp hAB
  obtain ⟨s, rfl⟩ := hz
  have hA10 : A 1 0 = 0 := by
    have h1 : (A : Matrix (Fin 2) (Fin 2) (KPAdelicCoverRestrictedProduct.Adeles F)) 1 0 *
        (s : KPAdelicCoverRestrictedProduct.Adeles F) = 0 := by
      have h := congrArg (fun M : KPAdelicCoverRestrictedProduct.AdelicGL2 F =>
        (M : Matrix (Fin 2) (Fin 2) (KPAdelicCoverRestrictedProduct.Adeles F)) 1 0) hzA
      simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_scalar,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply, Matrix.diagonal_apply,
        hB10, mul_zero, add_zero, zero_add, Fin.isValue, Fin.reduceEq, ↓reduceIte] at h
      simpa using h
    exact (IsUnit.mul_left_eq_zero ⟨s, rfl⟩).mp h1
  have hA01 : A 0 1 = 0 := by
    have h1 : (A : Matrix (Fin 2) (Fin 2) (KPAdelicCoverRestrictedProduct.Adeles F)) 0 1 *
        (s : KPAdelicCoverRestrictedProduct.Adeles F) = 0 := by
      have h := congrArg (fun M : KPAdelicCoverRestrictedProduct.AdelicGL2 F =>
        (M : Matrix (Fin 2) (Fin 2) (KPAdelicCoverRestrictedProduct.Adeles F)) 0 1) hzA
      simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_scalar,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply, Matrix.diagonal_apply,
        hB01, mul_zero, add_zero, zero_add, Fin.isValue, Fin.reduceEq, ↓reduceIte] at h
      simpa using h
    exact (IsUnit.mul_left_eq_zero ⟨s, rfl⟩).mp h1

  let ot : KPGlobalTorusFunctionData.ordinaryTorus F :=
    ⟨KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ t.val, t.property⟩
  have hp_eq : KPGlobalTorusFunctionData.p F ζ hζ t =
      KPGlobalTorusFunctionData.torusRatio F ot := by
    simp only [KPGlobalTorusFunctionData.p, MonoidHom.comp_apply]
    congr 1
  let D : IsUnit (A 0 0) ∧ IsUnit (A 1 1) :=
    KPGlobalTorusFunctionData.diagonal_entries_units F A hA10 hA01
  have hratio : (KPGlobalTorusFunctionData.torusRatio F ot :
      KPAdelicCoverRestrictedProduct.Adeles F) = ↑D.1.unit * ↑D.2.unit⁻¹ :=
    KPGlobalTorusFunctionData.ratio_formula F ot A hpgl.symm hA10 hA01
  have hratio' : KPGlobalTorusFunctionData.torusRatio F ot = D.1.unit * D.2.unit⁻¹ := by
    apply Units.ext
    simpa only [Units.val_mul, Units.val_inv_eq_inv_val] using hratio
  let u0 : (KPHilbert.Completion F v)ˣ :=
    Units.map (KPAdelicCoverRestrictedProduct.adeleEval F v :
      KPAdelicCoverRestrictedProduct.Adeles F →* KPHilbert.Completion F v) D.1.unit
  let u1 : (KPHilbert.Completion F v)ˣ :=
    Units.map (KPAdelicCoverRestrictedProduct.adeleEval F v :
      KPAdelicCoverRestrictedProduct.Adeles F →* KPHilbert.Completion F v) D.2.unit
  have hkey : KPGlobalCubicIdelePairing.ideleEval F v (KPGlobalTorusFunctionData.p F ζ hζ t) =
      u0 * u1⁻¹ := by
    show Units.map (KPAdelicCoverRestrictedProduct.adeleEval F v :
        KPAdelicCoverRestrictedProduct.Adeles F →* KPHilbert.Completion F v)
      (KPGlobalTorusFunctionData.p F ζ hζ t) = _
    rw [hp_eq, hratio']
    simp only [map_mul, map_inv]
    rfl

  have hentry (i j : Fin 2) :
      (x v).g i j = KPAdelicCoverRestrictedProduct.adeleEval F v (A i j) := by
    have h1 : KPAdelicCoverRestrictedProduct.matrixEval F v A = (x v).g := by
      rw [hA, KPAdelicCoverRestrictedProduct.restrictedProjection_eval]
      rfl
    rw [← h1]
    simp only [KPAdelicCoverRestrictedProduct.matrixEval, Matrix.GeneralLinearGroup.map_apply]
  have hval0 : (u0 : KPHilbert.Completion F v) = (x v).g 0 0 := by
    simp only [u0, Units.coe_map, IsUnit.unit_spec]
    exact (hentry 0 0).symm
  have hval1 : (u1 : KPHilbert.Completion F v) = (x v).g 1 1 := by
    simp only [u1, Units.coe_map, IsUnit.unit_spec]
    exact (hentry 1 1).symm
  refine ⟨⟨⟨u0, hval0⟩, ⟨u1, hval1⟩⟩, ?_⟩
  have e0 : (⟨⟨u0, hval0⟩, ⟨u1, hval1⟩⟩ :
      IsUnit ((x v).g 0 0) ∧ IsUnit ((x v).g 1 1)).1.unit = u0 :=
    Units.ext ((IsUnit.unit_spec ⟨u0, hval0⟩).trans hval0.symm)
  have e1 : (⟨⟨u0, hval0⟩, ⟨u1, hval1⟩⟩ :
      IsUnit ((x v).g 0 0) ∧ IsUnit ((x v).g 1 1)).2.unit = u1 :=
    Units.ext ((IsUnit.unit_spec ⟨u1, hval1⟩).trans hval1.symm)
  rw [e0, e1, hkey]

end
end DedekindZetaZeroFree.KPGlobalCenterRationalCharacterModulus

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Torus.RestrictedProductCubicCenterCharacter
section







open scoped NumberField Classical BigOperators NNReal Matrix Topology
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.KPGlobalCenterRationalCharacterExtension
noncomputable section
set_option autoImplicit false
variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

theorem localAbs_mul (v : KPHilbert.Place F) (u u' : (KPHilbert.Completion F v)ˣ) :
    localAbs F v (u * u') = localAbs F v u * localAbs F v u' := by
  cases v with
  | inl w => simp [localAbs, Units.val_mul, norm_mul, mul_pow]
  | inr q => simp [localAbs, Units.val_mul, norm_mul]

theorem localAbs_inv (v : KPHilbert.Place F) (u : (KPHilbert.Completion F v)ˣ) :
    localAbs F v u⁻¹ = (localAbs F v u)⁻¹ := by
  cases v with
  | inl w => simp [localAbs]
  | inr q => simp [localAbs]

theorem isUnit_diag_entries (v : KPHilbert.Place F)
    (g : KPLocalCover.CubicGL2Raw F ζ hζ v)
    (h10 : (g.g : Matrix (Fin 2) (Fin 2) (KPHilbert.Completion F v)) 1 0 = 0)
    (h01 : (g.g : Matrix (Fin 2) (Fin 2) (KPHilbert.Completion F v)) 0 1 = 0) :
    IsUnit (g.g 0 0) ∧ IsUnit (g.g 1 1) := by
  have hdet : IsUnit ((g.g : Matrix (Fin 2) (Fin 2) (KPHilbert.Completion F v)) 0 0 *
      (g.g : Matrix (Fin 2) (Fin 2) (KPHilbert.Completion F v)) 1 1) := by
    have h := (KubotaRankTwo.det (KPHilbert.Completion F v) g.g).isUnit
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, h10, h01] at h
    simpa using h
  exact ⟨isUnit_of_mul_isUnit_left hdet, isUnit_of_mul_isUnit_right hdet⟩

theorem localValue_diag (v : KPHilbert.Place F) (g : KPLocalCover.CubicGL2Raw F ζ hζ v)
    (h10 : g.g 1 0 = 0) (h01 : g.g 0 1 = 0) :
    localValue F ζ hζ v g = KPGlobalTorusFunctionData.iota F ζ hζ g.epsilon *
      positiveComplex (sixthPower (Units.mk0 (localAbs F v
        ((isUnit_diag_entries F ζ hζ v g h10 h01).1.unit *
         ((isUnit_diag_entries F ζ hζ v g h10 h01).2.unit)⁻¹))
        (ne_of_gt (localAbs_pos F v _)))) := by
  rw [localValue, dif_pos (isUnit_diag_entries F ζ hζ v g h10 h01)]

theorem localValue_mul_diagonal (v : KPHilbert.Place F)
    (g h : KPLocalCover.CubicGL2Raw F ζ hζ v)
    (hg10 : g.g 1 0 = 0) (hg01 : g.g 0 1 = 0)
    (hh10 : h.g 1 0 = 0) (hh01 : h.g 0 1 = 0) :
    localValue F ζ hζ v (g * h) =
      KPGlobalTorusFunctionData.iota F ζ hζ (KPLocalCover.sigmaTwo F ζ hζ v g.g h.g) *
        localValue F ζ hζ v g * localValue F ζ hζ v h := by
  have hdiag := fun (u : KPLocalCover.CubicGL2Raw F ζ hζ v)
    (hu10 : u.g 1 0 = 0) (hu01 : u.g 0 1 = 0) =>
    isUnit_diag_entries F ζ hζ v u hu10 hu01
  have hm10 : (g * h).g 1 0 = 0 := by
    simp only [KPLocalCover.mul_g, Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply,
      Fin.sum_univ_two, hg10, hg01, hh10, hh01, mul_zero, zero_mul, add_zero, zero_add]
  have hm01 : (g * h).g 0 1 = 0 := by
    simp only [KPLocalCover.mul_g, Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply,
      Fin.sum_univ_two, hg10, hg01, hh10, hh01, mul_zero, zero_mul, add_zero, zero_add]
  have hu00 : (hdiag (g * h) hm10 hm01).1.unit = (hdiag g hg10 hg01).1.unit *
      (hdiag h hh10 hh01).1.unit := by
    apply Units.ext
    simp only [IsUnit.unit_spec, Units.val_mul]
    simp only [KPLocalCover.mul_g, Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply,
      Fin.sum_univ_two, hg10, hg01, hh10, hh01, mul_zero, zero_mul, add_zero, zero_add]
  have hu11 : (hdiag (g * h) hm10 hm01).2.unit = (hdiag g hg10 hg01).2.unit *
      (hdiag h hh10 hh01).2.unit := by
    apply Units.ext
    simp only [IsUnit.unit_spec, Units.val_mul]
    simp only [KPLocalCover.mul_g, Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply,
      Fin.sum_univ_two, hg10, hg01, hh10, hh01, mul_zero, zero_mul, add_zero, zero_add]
  have hratio_eq : (hdiag (g * h) hm10 hm01).1.unit *
        ((hdiag (g * h) hm10 hm01).2.unit)⁻¹ =
      ((hdiag g hg10 hg01).1.unit * ((hdiag g hg10 hg01).2.unit)⁻¹) *
        ((hdiag h hh10 hh01).1.unit * ((hdiag h hh10 hh01).2.unit)⁻¹) := by
    rw [hu00, hu11, mul_inv_rev]
    ac_rfl
  have hratio : Units.mk0 (localAbs F v
        ((hdiag (g * h) hm10 hm01).1.unit * ((hdiag (g * h) hm10 hm01).2.unit)⁻¹))
        (ne_of_gt (localAbs_pos F v _)) =
      Units.mk0 (localAbs F v
        ((hdiag g hg10 hg01).1.unit * ((hdiag g hg10 hg01).2.unit)⁻¹))
        (ne_of_gt (localAbs_pos F v _)) *
      Units.mk0 (localAbs F v
        ((hdiag h hh10 hh01).1.unit * ((hdiag h hh10 hh01).2.unit)⁻¹))
        (ne_of_gt (localAbs_pos F v _)) := by
    apply Units.ext
    simp only [Units.val_mk0, Units.val_mul]
    rw [hratio_eq, localAbs_mul]
  rw [localValue_diag F ζ hζ v (g * h) hm10 hm01,
    localValue_diag F ζ hζ v g hg10 hg01, localValue_diag F ζ hζ v h hh10 hh01,
    hratio, KPLocalCover.mul_epsilon]
  simp only [map_mul]
  ac_rfl

theorem rawCenter_local_diagonal (x : rawCenter F ζ hζ) (v : KPHilbert.Place F) :
    (x.val v).g 1 0 = 0 ∧ (x.val v).g 0 1 = 0 := by
  obtain ⟨t, ht, he⟩ := x.property
  have ht' := t.property
  change KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ t.val ∈
    KPGlobalTorusFunctionData.ordinaryTorus F at ht'
  change t.val = KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
    (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ x.val) at he
  rw [he] at ht'
  change QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F)
    (KPAdelicCoverRestrictedProduct.restrictedProjection F ζ hζ x.val) ∈
    KPGlobalTorusFunctionData.ordinaryTorus F at ht'
  obtain ⟨B, hB, h10, h01⟩ := ht'
  rw [QuotientGroup.mk'_eq_mk'] at hB
  obtain ⟨z, hz, he⟩ := hB
  obtain ⟨u, rfl⟩ := hz
  have hd : (KPAdelicCoverRestrictedProduct.restrictedProjection F ζ hζ x.val) 1 0 = 0 ∧
      (KPAdelicCoverRestrictedProduct.restrictedProjection F ζ hζ x.val) 0 1 = 0 := by
    rw [← he]
    simp [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_scalar,
      Matrix.mul_apply, Matrix.scalar, Fin.sum_univ_two, h01, h10]
  have hev := KPAdelicCoverRestrictedProduct.restrictedProjection_eval F ζ hζ x.val v
  have h10v := congrArg (fun A : Matrix (Fin 2) (Fin 2)
      (KPHilbert.Completion F v) => A 1 0) (congrArg Units.val hev)
  have h01v := congrArg (fun A : Matrix (Fin 2) (Fin 2)
      (KPHilbert.Completion F v) => A 0 1) (congrArg Units.val hev)
  change KPAdelicCoverRestrictedProduct.adeleEval F v
    ((KPAdelicCoverRestrictedProduct.restrictedProjection F ζ hζ x.val) 1 0) =
    (x.val v).g 1 0 at h10v
  change KPAdelicCoverRestrictedProduct.adeleEval F v
    ((KPAdelicCoverRestrictedProduct.restrictedProjection F ζ hζ x.val) 0 1) =
    (x.val v).g 0 1 at h01v
  constructor
  · exact h10v.symm.trans (by rw [hd.1, map_zero])
  · exact h01v.symm.trans (by rw [hd.2, map_zero])

private theorem sigmaTwo_diag_cubes (v : KPHilbert.Place F)
    (g h : KPLocalCover.CubicGL2Raw F ζ hζ v)
    (hg10 : g.g 1 0 = 0) (hg01 : g.g 0 1 = 0)
    (hh10 : h.g 1 0 = 0) (hh01 : h.g 0 1 = 0)
    (a b : (KPHilbert.Completion F v)ˣ)
    (ha : a ^ 3 = (isUnit_diag_entries F ζ hζ v g hg10 hg01).1.unit *
      ((isUnit_diag_entries F ζ hζ v g hg10 hg01).2.unit)⁻¹)
    (hb : b ^ 3 = (isUnit_diag_entries F ζ hζ v h hh10 hh01).1.unit *
      ((isUnit_diag_entries F ζ hζ v h hh10 hh01).2.unit)⁻¹) :
    KPLocalCover.sigmaTwo F ζ hζ v g.g h.g = 1 := by
  let K := KPHilbert.Completion F v
  let B := KPHilbert.B3 F ζ hζ v
  let u := (isUnit_diag_entries F ζ hζ v g hg10 hg01).2.unit
  let w := (isUnit_diag_entries F ζ hζ v h hh10 hh01).2.unit
  have hga : (isUnit_diag_entries F ζ hζ v g hg10 hg01).1.unit = a ^ 3 * u := by
    rw [ha]; simp [u]
  have hhb : (isUnit_diag_entries F ζ hζ v h hh10 hh01).1.unit = b ^ 3 * w := by
    rw [hb]; simp [w]
  have hXg : KubotaRankTwo.X K g.g = u := by
    apply Units.ext
    simp [KubotaRankTwo.X, KubotaRankTwo.x, hg10, u]
  have hXh : KubotaRankTwo.X K h.g = w := by
    apply Units.ext
    simp [KubotaRankTwo.X, KubotaRankTwo.x, hh10, w]
  have hXgh : KubotaRankTwo.X K (g.g * h.g) = u * w := by
    apply Units.ext
    simp [KubotaRankTwo.X, KubotaRankTwo.x, Matrix.mul_apply, Fin.sum_univ_two,
      hg10, hh10, u, w]
  have hdg : KubotaRankTwo.det K g.g = a ^ 3 * u ^ 2 := by
    apply Units.ext
    have hh := congrArg Units.val hga
    simp only [IsUnit.unit_spec, Units.val_mul, Units.val_pow_eq_pow_val] at hh
    simp [KubotaRankTwo.det, Matrix.GeneralLinearGroup.val_det_apply,
      Matrix.det_fin_two, hg10, hh, u, pow_two, K, mul_assoc]
  have hdh : KubotaRankTwo.det K h.g = b ^ 3 * w ^ 2 := by
    apply Units.ext
    have hh := congrArg Units.val hhb
    simp only [IsUnit.unit_spec, Units.val_mul, Units.val_pow_eq_pow_val] at hh
    simp [KubotaRankTwo.det, Matrix.GeneralLinearGroup.val_det_apply,
      Matrix.det_fin_two, hh10, hh, w, pow_two, K, mul_assoc]
  obtain ⟨hL, hR, hsk, _, hc, _⟩ := KPHilbert.B3_laws F ζ hζ v
  change ∀ a b c, B (a * b) c = B a c * B b c at hL
  change ∀ a b c, B a (b * c) = B a b * B a c at hR
  change ∀ a b, B a b = (B b a)⁻¹ at hsk
  change ∀ a b, B (a ^ 3) b = 1 ∧ B a (b ^ 3) = 1 at hc
  have hInv := KubotaDefectSymbolAlgebra.inv_right K (rootsOfUnity 3 F) B hR
  have hquot : u * w / (w * (a ^ 3 * u ^ 2)) = (a ^ 3)⁻¹ * u⁻¹ := by
    apply Units.ext
    simp only [Units.val_mul, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val,
      Units.val_inv_eq_inv_val]
    field_simp
    <;> ring
  change B (KubotaRankTwo.X K (g.g * h.g) / KubotaRankTwo.X K g.g)
    (KubotaRankTwo.X K (g.g * h.g) /
      (KubotaRankTwo.X K h.g * KubotaRankTwo.det K g.g)) *
    B (KubotaRankTwo.det K g.g) (KubotaRankTwo.det K h.g) ^ 2 = 1
  rw [hXg, hXh, hXgh, hdg, hdh]
  rw [show u * w / u = w from by simp [mul_comm], hquot]
  change B w ((a ^ 3)⁻¹ * u⁻¹) * B (a ^ 3 * u ^ 2) (b ^ 3 * w ^ 2) ^ 2 = 1
  rw [hR, hInv, (hc w a).2, inv_one, one_mul, hInv, hL,
    (hc a (b ^ 3 * w ^ 2)).1, one_mul, hR, (hc (u ^ 2) b).2, one_mul]
  simp only [pow_two, hL, hR]
  rw [hsk w u]
  simp only [inv_inv]
  have h9 : B u w ^ 9 = 1 := by
    apply Subtype.ext
    change (B u w : Fˣ) ^ 9 = 1
    rw [show (9 : ℕ) = 3 * 3 from rfl, pow_mul, (B u w).property, one_pow]
  convert h9 using 1 <;> simp [pow_succ, pow_two, mul_assoc]

theorem rawCenter_cocycle_twist (x y : rawCenter F ζ hζ) :
    (∏ᶠ v, KPGlobalTorusFunctionData.iota F ζ hζ
      (KPLocalCover.sigmaTwo F ζ hζ v (x.val v).g (y.val v).g)) = 1 := by
  have hc (x : rawCenter F ζ hζ) (v : KPHilbert.Place F) :
      ∃ a : (KPHilbert.Completion F v)ˣ,
        a ^ 3 = (isUnit_diag_entries F ζ hζ v (x.val v)
          (rawCenter_local_diagonal F ζ hζ x v).1
          (rawCenter_local_diagonal F ζ hζ x v).2).1.unit *
          ((isUnit_diag_entries F ζ hζ v (x.val v)
            (rawCenter_local_diagonal F ζ hζ x v).1
            (rawCenter_local_diagonal F ζ hζ x v).2).2.unit)⁻¹ := by
    obtain ⟨t, ht, he⟩ := x.property
    change t.val = KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
      (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ x.val) at he
    rw [CubeDiagonalProduct.covered_torus_center_eq_cubes F ζ hζ] at ht
    obtain ⟨a, ha⟩ := ht
    change a ^ 3 = KPGlobalTorusFunctionData.p F ζ hζ t at ha
    obtain ⟨h, hr⟩ := KPGlobalCenterRationalCharacterModulus.raw_torus_local_ratio
      F ζ hζ x.val t he.symm v
    refine ⟨KPGlobalCubicIdelePairing.ideleEval F v a, ?_⟩
    rw [← map_pow, ha, ← hr]
  calc
    _ = ∏ᶠ v : KPHilbert.Place F, (1 : ℂˣ) := by
      apply finprod_congr
      intro v
      obtain ⟨a, ha⟩ := hc x v
      obtain ⟨b, hb⟩ := hc y v
      rw [sigmaTwo_diag_cubes F ζ hζ v (x.val v) (y.val v)
        (rawCenter_local_diagonal F ζ hζ x v).1
        (rawCenter_local_diagonal F ζ hζ x v).2
        (rawCenter_local_diagonal F ζ hζ y v).1
        (rawCenter_local_diagonal F ζ hζ y v).2 a b ha hb, map_one]
    _ = 1 := finprod_one

private theorem integral_diagonal_value (q : HeightOneSpectrum (𝓞 F))
    (g : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr q))
    (h10 : g.g 1 0 = 0) (h01 : g.g 0 1 = 0)
    (he : g.epsilon = 1) (k : KPTameCompact.K0 F q)
    (hk : g.g = KPTameCompact.inclusion F q k) :
    localValue F ζ hζ (Sum.inr q) g = 1 := by
  obtain ⟨hdet, hentries⟩ := KPTameCompact.det_norm_and_entries F q k
  have hmul : ‖g.g 0 0‖ * ‖g.g 1 1‖ = 1 := by
    have hd : KPTameCompact.Δ F q k = g.g 0 0 * g.g 1 1 := by
      change (Matrix.GeneralLinearGroup.det (KPTameCompact.inclusion F q k) :
        q.adicCompletion F) = _
      rw [← hk, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, h10]
      simp
    rw [hd, norm_mul] at hdet
    exact hdet
  have hle0 : ‖g.g 0 0‖ ≤ 1 := by rw [hk]; exact hentries 0 0
  have hle1 : ‖g.g 1 1‖ ≤ 1 := by rw [hk]; exact hentries 1 1
  have hn0 : ‖g.g 0 0‖ = 1 := by nlinarith [norm_nonneg (g.g 0 0), norm_nonneg (g.g 1 1)]
  have hn1 : ‖g.g 1 1‖ = 1 := by nlinarith [norm_nonneg (g.g 0 0), norm_nonneg (g.g 1 1)]
  have hr : Units.mk0 (localAbs F (Sum.inr q)
      ((isUnit_diag_entries F ζ hζ (Sum.inr q) g h10 h01).1.unit *
        ((isUnit_diag_entries F ζ hζ (Sum.inr q) g h10 h01).2.unit)⁻¹))
      (ne_of_gt (localAbs_pos F (Sum.inr q) _)) = 1 := by
    apply Units.ext
    apply NNReal.coe_injective
    simp [localAbs, norm_mul, norm_inv, hn0, hn1]
  rw [localValue_diag F ζ hζ (Sum.inr q) g h10 h01, he, hr]
  simp

private theorem compact_diagonal_value (q : HeightOneSpectrum (𝓞 F))
    (g : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr q))
    (hg : g ∈ KPAdelicCoverRestrictedProduct.finiteCompact F ζ hζ q)
    (h10 : g.g 1 0 = 0) (h01 : g.g 0 1 = 0) :
    localValue F ζ hζ (Sum.inr q) g = 1 := by
  unfold KPAdelicCoverRestrictedProduct.finiteCompact at hg
  split_ifs at hg with hbad
  · obtain ⟨k, rfl⟩ := hg
    obtain ⟨i, hi, he⟩ := k.property
    apply integral_diagonal_value F ζ hζ q _ h10 h01 rfl i
    exact he.symm
  · obtain ⟨k, rfl⟩ := hg
    have hz : KPTameCompact.c F q k = 0 := h10
    exact integral_diagonal_value F ζ hζ q _ h10 h01
      (KPTameCompact.kappa_zero F q ζ hζ k hz) k rfl

private theorem raw_value_finiteSupport (x : rawCenter F ζ hζ) :
    Function.HasFiniteMulSupport (fun v => localValue F ζ hζ v (x.val v)) := by
  have hf := Filter.mem_cofinite.mp x.val.property
  apply ((Set.finite_univ : (Set.univ : Set (InfinitePlace F)).Finite).image
    (Sum.inl : InfinitePlace F → KPHilbert.Place F)).union hf |>.subset
  intro v hv
  cases v with
  | inl w => exact Or.inl ⟨w, trivial, rfl⟩
  | inr q =>
    apply Or.inr
    intro hg
    exact hv (compact_diagonal_value F ζ hζ q (x.val (Sum.inr q)) hg
      (rawCenter_local_diagonal F ζ hζ x (Sum.inr q)).1
      (rawCenter_local_diagonal F ζ hζ x (Sum.inr q)).2)

private theorem raw_product_mul (x y : rawCenter F ζ hζ) :
    rawProduct F ζ hζ (x * y) = rawProduct F ζ hζ x * rawProduct F ζ hζ y := by
  let f := fun v => localValue F ζ hζ v (x.val v)
  let g := fun v => localValue F ζ hζ v (y.val v)
  let c := fun v => KPGlobalTorusFunctionData.iota F ζ hζ
    (KPLocalCover.sigmaTwo F ζ hζ v (x.val v).g (y.val v).g)
  have hloc : ∀ v, localValue F ζ hζ v ((x * y).val v) = c v * (f v * g v) := by
    intro v
    have hh := localValue_mul_diagonal F ζ hζ v (x.val v) (y.val v)
      (rawCenter_local_diagonal F ζ hζ x v).1 (rawCenter_local_diagonal F ζ hζ x v).2
      (rawCenter_local_diagonal F ζ hζ y v).1 (rawCenter_local_diagonal F ζ hζ y v).2
    change localValue F ζ hζ v (x.val v * y.val v) = _
    simpa only [mul_assoc] using hh
  have hf : Function.HasFiniteMulSupport f := raw_value_finiteSupport F ζ hζ x
  have hg : Function.HasFiniteMulSupport g := raw_value_finiteSupport F ζ hζ y
  have hc : Function.HasFiniteMulSupport c := by
    have hm := raw_value_finiteSupport F ζ hζ (x * y)
    have hh : c = (fun v => localValue F ζ hζ v ((x * y).val v)) * (f * g)⁻¹ := by
      funext v
      change c v = localValue F ζ hζ v ((x * y).val v) * (f v * g v)⁻¹
      rw [hloc]
      exact (mul_inv_cancel_right (c v) (f v * g v)).symm
    rw [hh]
    exact hm.mul (hf.mul hg).inv
  change (∏ᶠ v, localValue F ζ hζ v ((x * y).val v)) = (∏ᶠ v, f v) * ∏ᶠ v, g v
  simp_rw [hloc]
  change (∏ᶠ v, c v * (f * g) v) = _
  rw [finprod_mul_distrib hc (hf.mul hg)]
  change (∏ᶠ v, c v) * (∏ᶠ v, f v * g v) = _
  rw [finprod_mul_distrib hf hg]
  rw [show (∏ᶠ v, c v) = 1 from rawCenter_cocycle_twist F ζ hζ x y, one_mul]

private theorem complex_raw_value_continuous (w : InfinitePlace F) :
    Continuous (fun x : rawCenter F ζ hζ => localValue F ζ hζ (Sum.inl w) (x.val (Sum.inl w))) := by
  letI : TopologicalSpace (rootsOfUnity 3 F) := ⊥
  letI : DiscreteTopology (rootsOfUnity 3 F) := ⟨rfl⟩
  letI := KPAdelicCoverRestrictedProduct.localTopology F ζ hζ
  letI : TopologicalSpace w.Completion := inferInstance
  have hev : Continuous (fun x : rawCenter F ζ hζ => x.val (Sum.inl w)) :=
    (RestrictedProduct.continuous_eval (Sum.inl w)).comp continuous_subtype_val
  obtain ⟨e, he, hc, _⟩ := KPLocalChartTopology.complex_product_cover F ζ hζ w
  have hc' := hc.comp hev
  have hmatrix : Continuous (fun x : rawCenter F ζ hζ => (x.val (Sum.inl w)).g) := by
    convert continuous_fst.comp hc' using 1
    funext x
    simp only [Function.comp_apply, he]
  have heps : Continuous (fun x : rawCenter F ζ hζ => (x.val (Sum.inl w)).epsilon) := by
    convert continuous_snd.comp hc' using 1
    funext x
    simp only [Function.comp_apply, he]
  let d := fun x : rawCenter F ζ hζ => isUnit_diag_entries F ζ hζ (Sum.inl w)
    (x.val (Sum.inl w)) (rawCenter_local_diagonal F ζ hζ x (Sum.inl w)).1
      (rawCenter_local_diagonal F ζ hζ x (Sum.inl w)).2
  let r := fun x : rawCenter F ζ hζ => (d x).1.unit * ((d x).2.unit)⁻¹
  have hent (i j : Fin 2) : Continuous (fun x : rawCenter F ζ hζ =>
      (x.val (Sum.inl w)).g i j) :=
    (continuous_apply_apply i j).comp ((show Continuous (fun A :
      Matrix.GeneralLinearGroup (Fin 2) w.Completion =>
      (A : Matrix (Fin 2) (Fin 2) w.Completion)) from Units.continuous_val).comp hmatrix)
  have hrat : Continuous r := by
    apply Units.continuous_iff.mpr
    constructor
    · change Continuous (fun x => (r x : w.Completion))
      have hh : ∀ x, (r x : w.Completion) =
          (x.val (Sum.inl w)).g 0 0 / (x.val (Sum.inl w)).g 1 1 := by
        intro x
        simp [r, d, div_eq_mul_inv]
      simp_rw [hh]
      exact (hent 0 0).div (hent 1 1) (fun x => (d x).2.ne_zero)
    · change Continuous (fun x => ((r x)⁻¹ : (w.Completion)ˣ).val)
      have hh : ∀ x, ((r x)⁻¹ : (w.Completion)ˣ).val =
          (x.val (Sum.inl w)).g 1 1 / (x.val (Sum.inl w)).g 0 0 := by
        intro x
        simp [r, d, div_eq_mul_inv]
      simp_rw [hh]
      exact (hent 1 1).div (hent 0 0) (fun x => (d x).1.ne_zero)
  let a := fun x : rawCenter F ζ hζ => Units.mk0 (localAbs F (Sum.inl w) (r x))
    (ne_of_gt (localAbs_pos F (Sum.inl w) (r x)))
  have ha : Continuous a := by
    apply Units.continuous_iff.mpr
    constructor
    · change Continuous (fun x => localAbs F (Sum.inl w) (r x))
      exact (Units.continuous_val.comp hrat).nnnorm.pow 2
    · change Continuous (fun x => ((a x)⁻¹ : (ℝ≥0)ˣ).val)
      have hh : ∀ x, ((a x)⁻¹ : (ℝ≥0)ˣ).val = localAbs F (Sum.inl w) ((r x)⁻¹) := by
        intro x
        change (localAbs F (Sum.inl w) (r x))⁻¹ = _
        exact (localAbs_inv F (Sum.inl w) (r x)).symm
      simp_rw [hh]
      exact (Units.continuous_val.comp hrat.inv).nnnorm.pow 2
  have hpos : Continuous positiveComplex := by
    apply Units.continuous_map
    exact Complex.continuous_ofReal.comp NNReal.continuous_coe
  have hsix : Continuous sixthPower := by
    apply Units.continuous_map
    exact NNReal.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 6)
  have hi : Continuous (KPGlobalTorusFunctionData.iota F ζ hζ) := continuous_of_discreteTopology
  convert (hi.comp heps).mul (hpos.comp (hsix.comp ha)) using 1
  funext x
  exact (localValue_diag F ζ hζ (Sum.inl w) (x.val (Sum.inl w))
    (rawCenter_local_diagonal F ζ hζ x (Sum.inl w)).1
    (rawCenter_local_diagonal F ζ hζ x (Sum.inl w)).2)

theorem raw_character_laws :
    (∀ x : rawCenter F ζ hζ,
      Function.HasFiniteMulSupport (fun v => localValue F ζ hζ v (x.val v))) ∧
    (∀ x y : rawCenter F ζ hζ,
      rawProduct F ζ hζ (x * y) = rawProduct F ζ hζ x * rawProduct F ζ hζ y) ∧
    Continuous (rawProduct F ζ hζ) := by
  refine ⟨raw_value_finiteSupport F ζ hζ, raw_product_mul F ζ hζ, ?_⟩
  letI := KPAdelicCoverRestrictedProduct.localTopology F ζ hζ
  letI : ∀ v : KPHilbert.Place F, IsTopologicalGroup
      (KPLocalCover.CubicGL2Raw F ζ hζ v) := fun v => by
    cases v with
    | inl w => exact (KPLocalChartTopology.complex_topological_cover F ζ hζ w).2.2.1
    | inr q => exact (KPLocalChartTopology.finite_topological_group F ζ hζ q _
        (KPAdelicCoverRestrictedProduct.depth_admissible F ζ hζ q)).2.2
  letI : Fact (∀ v : KPHilbert.Place F, IsOpen
      (KPAdelicCoverRestrictedProduct.compact F ζ hζ v :
        Set (KPLocalCover.CubicGL2Raw F ζ hζ v))) :=
    ⟨KPAdelicCoverRestrictedProduct.compact_open F ζ hζ⟩
  letI : IsTopologicalGroup (Raw F ζ hζ) :=
    RestrictedProduct.isTopologicalGroup
      (R := fun v => KPLocalCover.CubicGL2Raw F ζ hζ v)
      (B := KPAdelicCoverRestrictedProduct.compact F ζ hζ)
  have h1 : rawProduct F ζ hζ 1 = 1 := by
    unfold rawProduct
    have hh : ∀ v, localValue F ζ hζ v ((1 : rawCenter F ζ hζ).val v) = 1 := by
      intro v
      change localValue F ζ hζ v (1 : KPLocalCover.CubicGL2Raw F ζ hζ v) = 1
      have hdiag : (1 : KPLocalCover.CubicGL2Raw F ζ hζ v).g 1 0 = 0 ∧
          (1 : KPLocalCover.CubicGL2Raw F ζ hζ v).g 0 1 = 0 := by simp
      rw [localValue_diag F ζ hζ v 1 hdiag.1 hdiag.2]
      have hh : (isUnit_diag_entries F ζ hζ v 1 hdiag.1 hdiag.2).1.unit = 1 ∧
          (isUnit_diag_entries F ζ hζ v 1 hdiag.1 hdiag.2).2.unit = 1 := by
        constructor <;> apply Units.ext <;> simp
      rw [hh.1, hh.2]
      cases v <;> simp [localAbs]
    simp_rw [hh]
    exact finprod_one
  let χ : rawCenter F ζ hζ →* ℂˣ :=
    { toFun := rawProduct F ζ hζ
      map_one' := h1
      map_mul' := raw_product_mul F ζ hζ }
  apply continuous_of_continuousAt_one χ
  let S : Finset (KPHilbert.Place F) := Finset.univ.image Sum.inl
  let f := fun x : rawCenter F ζ hζ =>
    ∏ w : InfinitePlace F, localValue F ζ hζ (Sum.inl w) (x.val (Sum.inl w))
  have hf : Continuous f := continuous_finsetProd _
    (fun w _ => complex_raw_value_continuous F ζ hζ w)
  have ho : IsOpen {x : Raw F ζ hζ | ∀ v, x v ∈ KPAdelicCoverRestrictedProduct.compact F ζ hζ v} :=
    RestrictedProduct.isOpen_forall_mem (KPAdelicCoverRestrictedProduct.compact_open F ζ hζ)
  have hevent : ∀ᶠ x : rawCenter F ζ hζ in 𝓝 1,
      ∀ v, x.val v ∈ KPAdelicCoverRestrictedProduct.compact F ζ hζ v :=
    (ho.preimage continuous_subtype_val).mem_nhds (by intro v; exact Subgroup.one_mem _)
  have heq : rawProduct F ζ hζ =ᶠ[𝓝 (1 : rawCenter F ζ hζ)] f := by
    filter_upwards [hevent] with x hx
    unfold rawProduct
    rw [finprod_eq_prod_of_mulSupport_subset _ (s := S)]
    · change (∏ v ∈ Finset.univ.image Sum.inl, localValue F ζ hζ v (x.val v)) = _
      rw [Finset.prod_image (fun _ _ _ _ h => Sum.inl_injective h)]
    · intro v hv
      cases v with
      | inl w => exact Finset.mem_image.mpr ⟨w, Finset.mem_univ _, rfl⟩
      | inr q =>
        exact False.elim (hv (compact_diagonal_value F ζ hζ q (x.val (Sum.inr q))
          (hx (Sum.inr q)) (rawCenter_local_diagonal F ζ hζ x (Sum.inr q)).1
          (rawCenter_local_diagonal F ζ hζ x (Sum.inr q)).2))
  exact hf.continuousAt.congr heq.symm

end
end DedekindZetaZeroFree.KPGlobalCenterRationalCharacterExtension

end

-- Begin source: DedekindZetaZeroFree.Adeles.Characters.LocalAbsoluteValueFiniteSupport
section






open scoped NumberField Classical BigOperators NNReal
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.KPGlobalCenterRationalCharacterExtension.CubeDiagonalProduct
noncomputable section
set_option autoImplicit false
variable (F : Type) [Field F] [NumberField F]

theorem idele_localAbs_hasFiniteMulSupport (y : Ideles F) :
    Function.HasFiniteMulSupport (fun v : KPHilbert.Place F =>
      Units.mk0 (localAbs F v (KPGlobalCubicIdelePairing.ideleEval F v y))
        (ne_of_gt (localAbs_pos F v (KPGlobalCubicIdelePairing.ideleEval F v y)))) := by
  rw [Function.HasFiniteMulSupport, Function.mulSupport]

  let z : (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F)ˣ := (MulEquiv.prodUnits y).2
  have hz : {q : HeightOneSpectrum (𝓞 F) |
      ‖(z : IsDedekindDomain.FiniteAdeleRing (𝓞 F) F) q‖ ≠ 1}.Finite := by
    have h := FiniteAdeleRing.hasFiniteMulSupport_norm z
    rwa [Function.HasFiniteMulSupport, Function.mulSupport] at h
  refine ((Set.finite_univ : (Set.univ : Set (InfinitePlace F)).Finite).image
    (Sum.inl : InfinitePlace F → KPHilbert.Place F)).union (hz.image Sum.inr) |>.subset ?_
  intro v hv
  rcases v with w | q
  · exact Or.inl ⟨w, trivial, rfl⟩
  · refine Or.inr ⟨q, ?_, rfl⟩
    intro h1
    have hnorm : ‖((KPGlobalCubicIdelePairing.ideleEval F (Sum.inr q) y :
        (KPHilbert.Completion F (Sum.inr q))ˣ) :
          KPHilbert.Completion F (Sum.inr q))‖ =
        ‖(z : IsDedekindDomain.FiniteAdeleRing (𝓞 F) F) q‖ :=
      rfl
    have hreal : ‖((KPGlobalCubicIdelePairing.ideleEval F (Sum.inr q) y :
        (KPHilbert.Completion F (Sum.inr q))ˣ) :
          KPHilbert.Completion F (Sum.inr q))‖ = 1 := by
      rw [hnorm]; exact h1
    have hnn : ‖((KPGlobalCubicIdelePairing.ideleEval F (Sum.inr q) y :
        (KPHilbert.Completion F (Sum.inr q))ˣ) :
          KPHilbert.Completion F (Sum.inr q))‖₊ = 1 := by
      apply NNReal.coe_injective
      rw [coe_nnnorm, hreal]
      simp
    have hf1 : Units.mk0 (localAbs F (Sum.inr q)
        (KPGlobalCubicIdelePairing.ideleEval F (Sum.inr q) y))
        (ne_of_gt (localAbs_pos F (Sum.inr q)
          (KPGlobalCubicIdelePairing.ideleEval F (Sum.inr q) y))) = 1 := by
      refine Units.ext ?_
      rw [Units.val_mk0, Units.val_one]
      exact hnn
    exact hv hf1

end
end DedekindZetaZeroFree.KPGlobalCenterRationalCharacterExtension.CubeDiagonalProduct

end

-- Begin source: DedekindZetaZeroFree.Adeles.Characters.TotallyComplexIdeleNorm
section






open scoped NumberField Classical BigOperators NNReal
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.KPGlobalCenterRationalCharacterExtension.CubeDiagonalProduct
noncomputable section
set_option autoImplicit false
variable (F : Type) [Field F] [NumberField F]

private lemma finite_component_norm (q : HeightOneSpectrum (𝓞 F)) (z : (q.adicCompletion F)ˣ) :
    ‖(z : q.adicCompletion F)‖₊ =
      ((q.asIdeal.absNorm : ℝ≥0)) ^ (-(FiniteIdeleGroup.localOrder q z).toAdd) := by
  have hx : Valued.v (z : q.adicCompletion F) ≠ 0 := by simp
  rw [← NNReal.coe_inj, coe_nnnorm, FinitePlace.norm_def,
    WithZeroMulInt.toNNReal_neg_apply (HeightOneSpectrum.absNorm_ne_zero q) hx]
  rw [FiniteIdeleGroup.localOrder_apply]
  simp only [NNReal.coe_zpow, neg_neg]

private lemma unit_eq (q : HeightOneSpectrum (𝓞 F)) (z : (q.adicCompletion F)ˣ) :
    Units.mk0 (‖(z : q.adicCompletion F)‖₊) (by simp) =
      (FiniteIdeleGroup.primeNorm q ^ (FiniteIdeleGroup.localOrder q z).toAdd)⁻¹ := by
  apply Units.ext
  simp only [Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val, Units.val_mk0]
  rw [FiniteIdeleGroup.primeNorm, Units.val_mk0, finite_component_norm, zpow_neg]

private lemma finite_finprod_eq (a : FiniteIdeleGroup F) :
    (∏ᶠ q, Units.mk0 (‖(a q : q.adicCompletion F)‖₊) (by simp)) =
      (FiniteIdeleGroup.absoluteNorm a)⁻¹ := by
  classical
  let n : HeightOneSpectrum (𝓞 F) →₀ ℤ := (FiniteIdeleGroup.valuationVector a).toAdd
  have hg : ∀ q, Units.mk0 (‖(a q : q.adicCompletion F)‖₊) (by simp) =
      (FiniteIdeleGroup.primeNorm q ^ n q)⁻¹ := by
    intro q
    rw [unit_eq]
    rfl
  have hsub : Function.mulSupport (fun q => Units.mk0 (‖(a q : q.adicCompletion F)‖₊) (by simp))
      ⊆ (n.support : Set (HeightOneSpectrum (𝓞 F))) := by
    intro q hq
    by_contra h
    apply hq
    change Units.mk0 (‖(a q : q.adicCompletion F)‖₊) (by simp) = 1
    rw [hg q]
    have : n q = 0 := Finsupp.notMem_support_iff.mp h
    rw [this, zpow_zero, inv_one]
  rw [finprod_eq_finsetProd_of_mulSupport_subset _ hsub]
  trans ∏ q ∈ n.support, (FiniteIdeleGroup.primeNorm q ^ n q)⁻¹
  · exact Finset.prod_congr rfl (fun q _ => hg q)
  · rw [Finset.prod_inv_distrib]
    congr 1

theorem idele_localAbs_finprod [NumberField.IsTotallyComplex F] (y : Ideles F) :
    (∏ᶠ v : KPHilbert.Place F,
      Units.mk0 (localAbs F v (KPGlobalCubicIdelePairing.ideleEval F v y))
        (ne_of_gt (localAbs_pos F v (KPGlobalCubicIdelePairing.ideleEval F v y)))) =
      KPGlobalTorusFunctionData.ideleAbs F y := by
  classical
  let a := (IdeleGroup.equivAdeleRingUnits (K := F)).symm y
  let n : HeightOneSpectrum (𝓞 F) →₀ ℤ := (FiniteIdeleGroup.valuationVector a.2).toAdd
  let f : KPHilbert.Place F → (ℝ≥0)ˣ := fun v =>
    Units.mk0 (localAbs F v (KPGlobalCubicIdelePairing.ideleEval F v y))
      (ne_of_gt (localAbs_pos F v (KPGlobalCubicIdelePairing.ideleEval F v y)))
  change (∏ᶠ v, f v) = KPGlobalTorusFunctionData.ideleAbs F y
  have hfin : ∀ q, f (Sum.inr q) = (FiniteIdeleGroup.primeNorm q ^ n q)⁻¹ := by
    intro q
    have h1 : f (Sum.inr q) =
        Units.mk0 (‖(a.2 q : q.adicCompletion F)‖₊) (by simp) := by
      apply Units.ext
      rw [Units.val_mk0]
      rfl
    rw [h1, unit_eq F q (a.2 q)]
    rfl
  have hinf : ∀ w, f (Sum.inl w) =
      Units.mk0 (‖(InfiniteIdeleGroup.component w a.1 : w.Completion)‖₊ ^ 2) (by simp) := by
    intro w
    apply Units.ext
    rw [Units.val_mk0]
    rfl
  have hA : (Set.range (Sum.inl : InfinitePlace F → KPHilbert.Place F) ∩
      Function.mulSupport f).Finite :=
    (Set.finite_range _).inter_of_left _
  have hB : (Set.range (Sum.inr : HeightOneSpectrum (𝓞 F) → KPHilbert.Place F) ∩
      Function.mulSupport f).Finite := by
    apply Set.Finite.subset ((n.support.finite_toSet).image Sum.inr)
    rintro v ⟨⟨q, rfl⟩, hv⟩
    refine ⟨q, ?_, rfl⟩
    by_contra hq
    apply hv
    rw [hfin q]
    have h0 : n q = 0 := Finsupp.notMem_support_iff.mp hq
    rw [h0, zpow_zero, inv_one]
  have hsplit : (∏ᶠ v, f v) =
      (∏ w : InfinitePlace F, f (Sum.inl w)) * (∏ᶠ q, f (Sum.inr q)) := by
    rw [← finprod_mem_univ f]
    rw [show (Set.univ : Set (KPHilbert.Place F)) =
        Set.range (Sum.inl : InfinitePlace F → KPHilbert.Place F) ∪
        Set.range (Sum.inr : HeightOneSpectrum (𝓞 F) → KPHilbert.Place F) from by
      ext v; cases v <;> simp]
    rw [finprod_mem_union' (Set.disjoint_left.mpr (fun v hv hw => by
      obtain ⟨w, rfl⟩ := hv; obtain ⟨q, h⟩ := hw; exact Sum.inr_ne_inl h)) hA hB]
    congr 1
    · rw [finprod_mem_range Sum.inl_injective, finprod_eq_prod_of_fintype]
    · rw [finprod_mem_range Sum.inr_injective]
  rw [hsplit]
  have harch : (∏ w : InfinitePlace F, f (Sum.inl w)) =
      InfiniteIdeleGroup.archimedeanNorm a.1 := by
    rw [InfiniteIdeleGroup.archimedeanNorm_apply]
    apply Finset.prod_congr rfl
    intro w _
    rw [hinf w,
      NumberField.InfinitePlace.IsComplex.mult_eq_two (NumberField.IsTotallyComplex.isComplex w)]
    apply Units.ext
    simp [nnnormUnitHom, nnnormHom]
  have hfinp : (∏ᶠ q, f (Sum.inr q)) = (FiniteIdeleGroup.absoluteNorm a.2)⁻¹ := by
    have : (∏ᶠ q, f (Sum.inr q)) =
        ∏ᶠ q, Units.mk0 (‖(a.2 q : q.adicCompletion F)‖₊) (by simp) := by
      apply finprod_congr
      intro q
      apply Units.ext
      rw [Units.val_mk0]
      rfl
    rw [this, finite_finprod_eq F a.2]
  rw [harch, hfinp]
  rw [show KPGlobalTorusFunctionData.ideleAbs F y =
      (FiniteIdeleGroup.absoluteNorm (K := F) a.2 *
        (InfiniteIdeleGroup.archimedeanNorm (K := F) a.1)⁻¹)⁻¹ from rfl]
  rw [mul_inv, inv_inv, mul_comm]

end
end DedekindZetaZeroFree.KPGlobalCenterRationalCharacterExtension.CubeDiagonalProduct

end

-- Begin source: DedekindZetaZeroFree.Adeles.Characters.NormalizedLocalNormProduct
section







open scoped NumberField Classical BigOperators NNReal
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.KPGlobalCenterRationalCharacterModulus
noncomputable section
set_option autoImplicit false

def localAbsUnit (F : Type) [Field F] [NumberField F]
    (v : KPHilbert.Place F) (y : (KPHilbert.Completion F v)ˣ) : (ℝ≥0)ˣ :=
  Units.mk0 (KPGlobalCenterRationalCharacterExtension.localAbs F v y)
    (ne_of_gt (KPGlobalCenterRationalCharacterExtension.localAbs_pos F v y))

theorem idele_abs_finite_product (F : Type) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (u : KPGlobalTorusFunctionData.Ideles F) :
    Function.HasFiniteMulSupport (fun v =>
      localAbsUnit F v (KPGlobalCubicIdelePairing.ideleEval F v u)) ∧
    (∏ᶠ v, localAbsUnit F v (KPGlobalCubicIdelePairing.ideleEval F v u)) =
      KPGlobalTorusFunctionData.ideleAbs F u := by
  letI : NumberField.IsTotallyComplex F :=
    NumberField.nrRealPlaces_eq_zero_iff.mp hF
  refine ⟨?_, ?_⟩
  · exact KPGlobalCenterRationalCharacterExtension.CubeDiagonalProduct.idele_localAbs_hasFiniteMulSupport F u
  · exact KPGlobalCenterRationalCharacterExtension.CubeDiagonalProduct.idele_localAbs_finprod F u

end
end DedekindZetaZeroFree.KPGlobalCenterRationalCharacterModulus

end
