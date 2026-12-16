-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0359
public import DZ436.P0363
public import DZ436.P0367
public import DZ436.P0343
public import DZ436.P0368
public import DZ436.P0319
public import DZ436.P0318
public import DZ436.P0336
public import DedekindZetaZeroFree.Arithmetic.RayClasses.Character
public import ClassFieldTheory.Definitions.ConductorsAndRayClassFields.IsRayCongruent
public import DZ436.P0073
public import DZ436.P0232
public import DZ436.P0234
public import ClassFieldTheory.Definitions.ConductorsAndRayClassFields.RayClassOfFinitePrime
public import DZ436.P0348
public import DZ436.P0331
public import DZ436.P0300
public import DZ436.P0351
public import DZ436.P0273
public import DZ436.P0372
public import DZ436.P0309

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Arithmetic.Ideals.TraceQuotients.CodifferentGenerators
section








/-
https://github.com/LeanPool/lean-pool
Revision: 68aa6ee63d20ad76bcc15f595adfc72949991f06.
-/

noncomputable section

open scoped nonZeroDivisors

namespace DedekindZetaZeroFree.Hecke

-- Keep the linear equivalence abstract when transferring a generator.
-- This avoids normalizing the quotient and its scalar action during replay.
def traceGeneratorImage {R M N : Type} [Semiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    (e : M ≃ₗ[R] N) (x : M) : N := e x

private theorem traceGeneratorImage_bijective {R M N : Type} [Semiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    (e : M ≃ₗ[R] N) (x : M) (h : Function.Bijective (LinearMap.toSpanSingleton R M x)) :
    Function.Bijective (LinearMap.toSpanSingleton R N (traceGeneratorImage e x)) := by
  unfold traceGeneratorImage
  have he : (LinearMap.toSpanSingleton R N (e x) : R → N) =
      e ∘ LinearMap.toSpanSingleton R M x := by
    funext k
    exact (e.map_smul k x).symm
  rw [he]
  exact e.bijective.comp h

private theorem surjective_smul_of_equiv {R M N : Type} [Semiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    (e : M ≃ₗ[R] N) (z : M) (h : Function.Surjective (LinearMap.toSpanSingleton R M z)) :
    Function.Surjective (fun k : R => k • e z) := by
  intro y
  obtain ⟨k, hk⟩ := h (e.symm y)
  change k • z = e.symm y at hk
  exact ⟨k, (e.map_smul k z).symm.trans ((congrArg e hk).trans (e.apply_symm_apply y))⟩

variable {F : Type} [Field F] [hNF : NumberField F]

include hNF

def quotientPresentationEquiv
    (I J I' J' : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F)
    (hI : I = I') (hJ : J = J') :
    fractionalIdealQuotient I J ≃ₗ[NumberField.RingOfIntegers F]
      fractionalIdealQuotient I' J' := by
  subst I' J'
  exact LinearEquiv.refl _ _

private theorem quotientPresentationEquiv_mk
    (I J I' J' : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F)
    (hI : I = I') (hJ : J = J') (β : I.coeToSubmodule) :
    quotientPresentationEquiv I J I' J' hI hJ (fractionalIdealQuotientMk I J β) =
      Submodule.Quotient.mk (p := J'.coeToSubmodule.comap I'.coeToSubmodule.subtype)
        ⟨(β : F), by rw [← hI]; exact β.property⟩ := by
  subst I' J'
  rfl

theorem traceNumerator_eq
    (m : Ideal (NumberField.RingOfIntegers F)) :
    (m : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F)⁻¹ * codifferentFractionalIdeal F =
      rayDualResidueNumerator m 1 := (rayDualResidueNumerator_one m).symm

theorem traceDenominator_eq :
    codifferentFractionalIdeal F = rayDualFractionalIdeal (1 : FractionalIdeal
      (NumberField.RingOfIntegers F)⁰ F) := rayDualFractionalIdeal_one.symm

theorem traceQuotient_torsion
    (m : Ideal (NumberField.RingOfIntegers F)) (hm : m ≠ ⊥) :
    Module.IsTorsionBySet (NumberField.RingOfIntegers F) (rayTraceQuotient m)
      (m : Set (NumberField.RingOfIntegers F)) := by
  apply fractionalIdealQuotient_isTorsionBySet m
  · rw [traceNumerator_eq m, traceDenominator_eq]
    exact rayDualResidue_denominator_le m 1 hm one_ne_zero
  · rw [traceNumerator_eq m, traceDenominator_eq, mul_comm]
    exact rayDualResidue_mul_eq m 1 hm one_ne_zero

def rayTraceQuotientDualResidueEquiv
    (m : Ideal (NumberField.RingOfIntegers F)) (hm : m ≠ ⊥) :
    letI := rayTraceQuotientModule m hm
    rayTraceQuotient m ≃ₗ[NumberField.RingOfIntegers F ⧸ m]
      rayDualResidueModule m (1 : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F) := by
  letI := rayTraceQuotientModule m hm
  letI := (traceQuotient_torsion m hm).isScalarTower (S := NumberField.RingOfIntegers F)
  letI := (rayDualResidueModule_isTorsionBySet m 1).isScalarTower
    (S := NumberField.RingOfIntegers F)
  exact LinearEquiv.extendScalarsOfSurjective Ideal.Quotient.mk_surjective
    (quotientPresentationEquiv _ _ _ _ (traceNumerator_eq m) traceDenominator_eq)

@[simp] theorem rayTraceQuotientDualResidueEquiv_mk
    (m : Ideal (NumberField.RingOfIntegers F)) (hm : m ≠ ⊥)
    (β : ((m : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F)⁻¹ *
      codifferentFractionalIdeal F).coeToSubmodule) :
    rayTraceQuotientDualResidueEquiv m hm
      (fractionalIdealQuotientMk _ (codifferentFractionalIdeal F) β) =
      Submodule.Quotient.mk (p := rayDualResidueDenominator m 1)
        ⟨(β : F), by
          rw [rayDualResidueNumerator_one]
          exact β.property⟩ := by
  letI := rayTraceQuotientModule m hm
  letI := (traceQuotient_torsion m hm).isScalarTower (S := NumberField.RingOfIntegers F)
  letI := (rayDualResidueModule_isTorsionBySet m 1).isScalarTower
    (S := NumberField.RingOfIntegers F)
  -- Compare the two maps before substituting the concrete quotient presentations.
  suffices ∀ (f : fractionalIdealQuotient
          ((m : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F)⁻¹ * codifferentFractionalIdeal F)
          (codifferentFractionalIdeal F) ≃ₗ[NumberField.RingOfIntegers F]
        fractionalIdealQuotient (rayDualResidueNumerator m 1) (rayDualFractionalIdeal 1))
      (g : rayTraceQuotient m ≃ₗ[NumberField.RingOfIntegers F ⧸ m] rayDualResidueModule m 1),
      g = LinearEquiv.extendScalarsOfSurjective Ideal.Quotient.mk_surjective f →
      g (fractionalIdealQuotientMk _ (codifferentFractionalIdeal F) β) =
      f (fractionalIdealQuotientMk _ (codifferentFractionalIdeal F) β) by
    exact (this (quotientPresentationEquiv _ _ _ _ (traceNumerator_eq m) traceDenominator_eq)
      (rayTraceQuotientDualResidueEquiv m hm) rfl).trans
      (quotientPresentationEquiv_mk _ _ _ _ (traceNumerator_eq m) traceDenominator_eq β)
  intro f g he
  subst g
  rfl

def rayTraceQuotientGenerator
    (m : Ideal (NumberField.RingOfIntegers F)) (hm : m ≠ ⊥) : rayTraceQuotient m :=
  letI := rayTraceQuotientModule m hm
  traceGeneratorImage (rayTraceQuotientDualResidueEquiv m hm).symm
    (rayDualResidueGenerator m 1 hm one_ne_zero)

theorem rayTraceQuotientGenerator_bijective
    (m : Ideal (NumberField.RingOfIntegers F)) (hm : m ≠ ⊥) :
    letI := rayTraceQuotientModule m hm
    Function.Bijective (LinearMap.toSpanSingleton (NumberField.RingOfIntegers F ⧸ m)
      (rayTraceQuotient m) (rayTraceQuotientGenerator m hm)) := by
  letI := rayTraceQuotientModule m hm
  exact traceGeneratorImage_bijective (rayTraceQuotientDualResidueEquiv m hm).symm
    (rayDualResidueGenerator m 1 hm one_ne_zero)
    (rayDualResidueGenerator_bijective m 1 hm one_ne_zero)

def rayTraceGeneratorChar
    (m : Ideal (NumberField.RingOfIntegers F)) (hm : m ≠ ⊥)
    (z : rayTraceQuotient m) : AddChar (NumberField.RingOfIntegers F ⧸ m) ℂ :=
  rayTraceQuotientPairingTransposeEquiv m hm z

@[simp] theorem rayTraceGeneratorChar_apply
    (m : Ideal (NumberField.RingOfIntegers F)) (hm : m ≠ ⊥)
    (z : rayTraceQuotient m) (k : NumberField.RingOfIntegers F ⧸ m) :
    rayTraceGeneratorChar m hm z k = rayTraceQuotientPairing m hm k z := by
  exact rayTraceQuotientPairingTransposeEquiv_apply m hm z k

theorem rayTraceGeneratorChar_primitive
    (m : Ideal (NumberField.RingOfIntegers F)) (hm : m ≠ ⊥) :
    letI := rayTraceQuotientModule m hm
    ∀ (z : rayTraceQuotient m)
      (hz : Function.Bijective (LinearMap.toSpanSingleton (NumberField.RingOfIntegers F ⧸ m)
        (rayTraceQuotient m) z)) (J : Ideal (NumberField.RingOfIntegers F ⧸ m)),
      (∀ k ∈ J, rayTraceGeneratorChar m hm z k = 1) → J = ⊥ := by
  letI := rayTraceQuotientModule m hm
  intro z hz J hJ
  apply balancedPairingGeneratorChar_primitive (rayTraceQuotientPairing m hm)
    (rayTraceQuotientPairing_zero_left m hm)
    (rayTraceQuotientPairing_add_left m hm)
    (rayTraceQuotientPairing_balance m hm)
    (fun k h => (rayTraceQuotientPairing_left_radical m hm k).mp h) z hz.2 J
  intro k hk
  simpa only [balancedPairingGeneratorChar_apply, rayTraceGeneratorChar_apply] using hJ k hk

theorem rayTraceQuotientGenerator_lift_coprime
    (m : Ideal (NumberField.RingOfIntegers F)) (hm : m ≠ ⊥) (hm1 : m ≠ ⊤) :
    letI := rayTraceQuotientModule m hm
    ∀ (z : rayTraceQuotient m)
      (hz : Function.Bijective (LinearMap.toSpanSingleton (NumberField.RingOfIntegers F ⧸ m)
        (rayTraceQuotient m) z))
      (β : ((m : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F)⁻¹ *
        codifferentFractionalIdeal F).coeToSubmodule),
      fractionalIdealQuotientMk _ (codifferentFractionalIdeal F) β = z →
      (β : F) ≠ 0 ∧ ∃ b : Ideal (NumberField.RingOfIntegers F),
        b ≠ ⊥ ∧ m ⊔ b = ⊤ ∧
        (b : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F) =
          FractionalIdeal.spanSingleton (NumberField.RingOfIntegers F)⁰ (β : F) *
            (m : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F) * rayDifferentFrac F ∧
        FractionalIdeal.spanSingleton (NumberField.RingOfIntegers F)⁰ (β : F) =
          (b : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F) *
            ((m : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F)⁻¹ *
              codifferentFractionalIdeal F) := by
  letI := rayTraceQuotientModule m hm
  intro z hz β hlift
  have hz' := surjective_smul_of_equiv (rayTraceQuotientDualResidueEquiv m hm) z hz.2
  have hβ : (β : F) ∈ rayDualResidueNumerator m 1 := by
    rw [rayDualResidueNumerator_one]
    exact β.property
  have hlift' : Submodule.Quotient.mk (p := rayDualResidueDenominator m 1)
      ⟨(β : F), hβ⟩ = (rayTraceQuotientDualResidueEquiv m hm) z := by
    rw [← rayTraceQuotientDualResidueEquiv_mk m hm β, hlift]
  simpa only [one_mul, rayDualResidueNumerator_one, rayCodifferent,
    codifferentFractionalIdeal, traceDualFractionalIdeal] using
    rayDualResidueGenerator_lift_coprime m 1 hm hm1 one_ne_zero (rayTraceQuotientDualResidueEquiv m hm z) hz'
      (β : F) hβ hlift'

theorem rayTraceQuotientGenerator_exists_coprime_lift
    (m : Ideal (NumberField.RingOfIntegers F)) (hm : m ≠ ⊥) (hm1 : m ≠ ⊤) :
    ∃ (β : ((m : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F)⁻¹ *
        codifferentFractionalIdeal F).coeToSubmodule) (b : Ideal (NumberField.RingOfIntegers F)),
      fractionalIdealQuotientMk _ (codifferentFractionalIdeal F) β =
        rayTraceQuotientGenerator m hm ∧
      (β : F) ≠ 0 ∧ b ≠ ⊥ ∧ m ⊔ b = ⊤ ∧
      (b : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F) =
        FractionalIdeal.spanSingleton (NumberField.RingOfIntegers F)⁰ (β : F) *
          (m : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F) * rayDifferentFrac F ∧
      FractionalIdeal.spanSingleton (NumberField.RingOfIntegers F)⁰ (β : F) =
        (b : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F) *
          ((m : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F)⁻¹ *
            codifferentFractionalIdeal F) := by
  obtain ⟨β, hlift⟩ := fractionalIdealQuotientMk_surjective _ _
    (rayTraceQuotientGenerator m hm)
  obtain ⟨hn, b, hb0, hcop, hb, hp⟩ := rayTraceQuotientGenerator_lift_coprime
    m hm hm1 (rayTraceQuotientGenerator m hm)
      (rayTraceQuotientGenerator_bijective m hm) β hlift
  exact ⟨β, b, hlift, hn, hb0, hcop, hb, hp⟩

end DedekindZetaZeroFree.Hecke

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Representatives.GeneratorIdealCoefficients
section










noncomputable section

open scoped NumberField nonZeroDivisors

namespace DedekindZetaZeroFree.Hecke.Theta

variable {F : Type} [Field F] [nf : NumberField F]
include nf

private theorem generator_of_coprime
    {m : Ideal (𝓞 F)} (L : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (ξ : {x : F // x ∈ (L : FractionalIdeal (𝓞 F)⁰ F)})
    (hc : integralElementIdeal L ξ ⊔ m = ⊤) :
    Function.Surjective (fun k : 𝓞 F ⧸ m => k •
      fractionalIdealQuotientMk (L : FractionalIdeal (𝓞 F)⁰ F)
        ((m : FractionalIdeal (𝓞 F)⁰ F) * (L : FractionalIdeal (𝓞 F)⁰ F)) ξ) := by
  have hs : (m : FractionalIdeal (𝓞 F)⁰ F) +
      FractionalIdeal.spanSingleton (𝓞 F)⁰ ξ.val * (L : FractionalIdeal (𝓞 F)⁰ F)⁻¹ = 1 := by
    have h := congrArg (fun a : Ideal (𝓞 F) => (a : FractionalIdeal (𝓞 F)⁰ F)) hc
    simpa only [FractionalIdeal.coeIdeal_sup, FractionalIdeal.coeIdeal_top,
      integralElementIdeal_coe, add_comm] using h
  have hs' := congrArg (fun J : FractionalIdeal (𝓞 F)⁰ F => J * L) hs
  rw [add_mul, mul_assoc, inv_mul_cancel₀ (Units.ne_zero L), mul_one, one_mul] at hs'
  intro q
  obtain ⟨x, rfl⟩ := fractionalIdealQuotientMk_surjective _ _ q
  have hx : x.val ∈ (m : FractionalIdeal (𝓞 F)⁰ F) * L +
      FractionalIdeal.spanSingleton (𝓞 F)⁰ ξ.val := by rw [hs']; exact x.property
  obtain ⟨a, ha, b, hb, hab⟩ := (FractionalIdeal.mem_add _ _ _).mp hx
  obtain ⟨r, hr⟩ := (FractionalIdeal.mem_spanSingleton (𝓞 F)⁰).mp hb
  refine ⟨Ideal.Quotient.mk m r, ?_⟩
  change Ideal.Quotient.mk m r • Submodule.Quotient.mk
    (p := fractionalResidueDenominator m (L : FractionalIdeal (𝓞 F)⁰ F)) ξ =
    Submodule.Quotient.mk x
  rw [fractionalResidueModule_mk_smul_mk]
  apply (Submodule.Quotient.eq _).mpr
  change r • ξ.val - x.val ∈ (m : FractionalIdeal (𝓞 F)⁰ F) * L
  have he : r • ξ.val - x.val = -a := by rw [← hr] at hab; rw [← hab]; abel
  rw [he]
  exact (((m : FractionalIdeal (𝓞 F)⁰ F) * L : FractionalIdeal (𝓞 F)⁰ F) :
    Submodule (𝓞 F) F).neg_mem ha

private theorem generator_injective
    {m : Ideal (𝓞 F)} (hm : m ≠ ⊥)
    (L : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (q : fractionalResidueModule m (L : FractionalIdeal (𝓞 F)⁰ F))
    (hq : Function.Surjective (fun k : 𝓞 F ⧸ m => k • q)) :
    Function.Injective (fun k : 𝓞 F ⧸ m => k • q) := by
  let e := fractionalResidueEquiv m (L : FractionalIdeal (𝓞 F)⁰ F) hm (Units.ne_zero L)
  obtain ⟨a, ha⟩ := hq (e 1)
  have hunit : IsUnit (e.symm q) := by
    have he : a * e.symm q = 1 := by
      simpa using congrArg e.symm ha
    exact ⟨⟨e.symm q, a, by simpa [mul_comm] using he, he⟩, rfl⟩
  intro a b hab
  have he : a * e.symm q = b * e.symm q := by
    simpa using congrArg e.symm hab
  exact hunit.mul_right_cancel he

theorem integralElementIdeal_generator_coprime
    {m : Ideal (𝓞 F)} (hm : m ≠ ⊥) (hmt : m ≠ ⊤)
    (L : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (ξ₀ : {x : F // x ∈ (L : FractionalIdeal (𝓞 F)⁰ F)})
    (hgen : Function.Surjective (fun k : 𝓞 F ⧸ m =>
      k • fractionalIdealQuotientMk (L : FractionalIdeal (𝓞 F)⁰ F)
        ((m : FractionalIdeal (𝓞 F)⁰ F) * (L : FractionalIdeal (𝓞 F)⁰ F)) ξ₀)) :
    ξ₀.val ≠ 0 ∧ integralElementIdeal L ξ₀ ≠ ⊥ ∧
      integralElementIdeal L ξ₀ ⊔ m = ⊤ := by
  have hne : (L : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := Units.ne_zero L
  obtain ⟨hξ, _, hb, _, hsum⟩ := fractionalResidueGenerator_lift_properties m
    (L : FractionalIdeal (𝓞 F)⁰ F) hm hmt hne _ hgen ξ₀.val ξ₀.property rfl
  have hcoe : (integralElementIdeal L ξ₀ : FractionalIdeal (𝓞 F)⁰ F) =
      fractionalResidueLiftIdeal (L : FractionalIdeal (𝓞 F)⁰ F) ξ₀.val :=
    integralElementIdeal_coe L ξ₀
  refine ⟨hξ, ?_, ?_⟩
  · intro hz
    apply hb
    rw [← hcoe, hz, FractionalIdeal.coeIdeal_bot]
  · apply FractionalIdeal.coeIdeal_injective (K := F)
    simpa only [FractionalIdeal.coeIdeal_sup, FractionalIdeal.coeIdeal_top, hcoe,
      add_comm] using hsum

private theorem coefficient_mul_numerator
    (L : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (ξ : {x : F // x ∈ (L : FractionalIdeal (𝓞 F)⁰ F)}) :
    (integralElementIdeal L ξ : FractionalIdeal (𝓞 F)⁰ F) *
      (L : FractionalIdeal (𝓞 F)⁰ F) = FractionalIdeal.spanSingleton (𝓞 F)⁰ ξ.val := by
  rw [integralElementIdeal_coe, mul_assoc, inv_mul_cancel₀ (Units.ne_zero L), mul_one]

private theorem coefficient_scalar_comparison
    {m : Ideal (𝓞 F)} (hmt : m ≠ ⊤)
    (L : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (ξ₀ ξ : {x : F // x ∈ (L : FractionalIdeal (𝓞 F)⁰ F)})
    (hξ₀ : ξ₀.val ≠ 0) (hc : integralElementIdeal L ξ₀ ⊔ m = ⊤)
    (a : 𝓞 F) (hcong : ξ.val - a • ξ₀.val ∈
      (m : FractionalIdeal (𝓞 F)⁰ F) * (L : FractionalIdeal (𝓞 F)⁰ F)) :
    ∃ d γ : 𝓞 F, d ≠ 0 ∧ d - 1 ∈ m ∧
      Ideal.Quotient.mk m γ = Ideal.Quotient.mk m a ∧
      Ideal.span {d} * integralElementIdeal L ξ =
        Ideal.span {γ} * integralElementIdeal L ξ₀ := by
  obtain ⟨d, hd, e, he, hde⟩ :=
    Submodule.mem_sup.mp ((Ideal.eq_top_iff_one _).mp hc)
  have hd1 : d - 1 ∈ m := by
    have heq : d - 1 = -e := by rw [← hde]; ring
    rw [heq]
    exact m.neg_mem he
  have hdne : d ≠ 0 := by
    intro hz
    have hone : (1 : 𝓞 F) ∈ m := by simpa [hz] using m.neg_mem hd1
    exact hmt ((Ideal.eq_top_iff_one _).mpr hone)
  have hdmem : (d : F) ∈ (integralElementIdeal L ξ₀ : FractionalIdeal (𝓞 F)⁰ F) :=
    FractionalIdeal.mem_coeIdeal_of_mem (𝓞 F)⁰ hd
  have hdx : (d : F) * ξ.val ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ ξ₀.val := by
    rw [← coefficient_mul_numerator L ξ₀]
    exact FractionalIdeal.mul_mem_mul hdmem ξ.property
  obtain ⟨γ, hγ⟩ := (FractionalIdeal.mem_spanSingleton (𝓞 F)⁰).mp hdx
  have hdiff : (d : F) * (ξ.val - a • ξ₀.val) ∈
      (m : FractionalIdeal (𝓞 F)⁰ F) * FractionalIdeal.spanSingleton (𝓞 F)⁰ ξ₀.val := by
    rw [← coefficient_mul_numerator L ξ₀, mul_left_comm
      (m : FractionalIdeal (𝓞 F)⁰ F)]
    exact FractionalIdeal.mul_mem_mul hdmem hcong
  rw [mul_comm] at hdiff
  obtain ⟨r, hr, her⟩ := FractionalIdeal.mem_singleton_mul.mp hdiff
  obtain ⟨r', hr', hrr⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 F)⁰).mp hr
  have hγda : γ - d * a = r' := by
    apply IsFractionRing.injective (𝓞 F) F
    apply mul_right_cancel₀ hξ₀
    simp only [map_sub, map_mul]
    rw [← hrr] at her
    simp only [Algebra.smul_def] at hγ her
    linear_combination hγ + her
  have hγa : γ - a ∈ m := by
    have hh : γ - a = (γ - d * a) + (d - 1) * a := by ring
    rw [hh, hγda]
    exact m.add_mem hr' (m.mul_mem_right a hd1)
  refine ⟨d, γ, hdne, hd1,
    (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr hγa, ?_⟩
  apply FractionalIdeal.coeIdeal_injective (K := F)
  simp only [FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_span_singleton,
    integralElementIdeal_coe]
  rw [← mul_assoc, FractionalIdeal.spanSingleton_mul_spanSingleton,
    ← mul_assoc, FractionalIdeal.spanSingleton_mul_spanSingleton]
  congr 2
  simpa only [Algebra.smul_def] using hγ.symm

private theorem scalar_coprime_iff (m : Ideal (𝓞 F)) (a : 𝓞 F) :
    Ideal.span {a} ⊔ m = ⊤ ↔ IsUnit (Ideal.Quotient.mk m a) := by
  constructor
  · intro hc
    obtain ⟨b, hb, c, hc, hbc⟩ := Submodule.mem_sup.mp ((Ideal.eq_top_iff_one _).mp hc)
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hb
    have hh : Ideal.Quotient.mk m a * Ideal.Quotient.mk m r = 1 := by
      rw [← map_mul]
      apply (Ideal.Quotient.mk_eq_one_iff_sub_mem _).mpr
      have he : a * r - 1 = -c := by rw [← hbc]; ring
      rw [he]
      exact m.neg_mem hc
    exact ⟨⟨Ideal.Quotient.mk m a, Ideal.Quotient.mk m r, hh, by simpa [mul_comm] using hh⟩, rfl⟩
  · rintro ⟨u, hu⟩
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective ((u⁻¹ : (𝓞 F ⧸ m)ˣ) : 𝓞 F ⧸ m)
    have hh : Ideal.Quotient.mk m (a * r) = 1 := by rw [map_mul, ← hu, hr]; exact u.val_inv
    have hm := (Ideal.Quotient.mk_eq_one_iff_sub_mem _).mp hh
    apply (Ideal.eq_top_iff_one _).mpr
    have ha : a * r ∈ Ideal.span {a} ⊔ m :=
      Ideal.mem_sup_left (Ideal.mul_mem_right r _ (Ideal.mem_span_singleton_self a))
    simpa using (Ideal.span {a} ⊔ m).sub_mem ha (Ideal.mem_sup_right hm)

private theorem scalar_character_extend
    (hF : NumberField.IsTotallyComplex F) {m : Ideal (𝓞 F)}
    (hm : m ≠ ⊥) (hmt : m ≠ ⊤)
    (η : DedekindZetaZeroFree.RayClassCharacter F m) (a : 𝓞 F) :
    η (Ideal.span {a}) =
      unitCharExtend ((Units.coeHom ℂ).comp (residueRayCharacter hF hm hmt η))
        (Ideal.Quotient.mk m a) := by
  classical
  by_cases hu : IsUnit (Ideal.Quotient.mk m a)
  · obtain ⟨u, hu⟩ := hu
    have ha : a ≠ 0 := by
      intro hz
      letI : Nontrivial (𝓞 F ⧸ m) := Ideal.Quotient.nontrivial_iff.mpr hmt
      exact u.ne_zero (by simpa [hz] using hu)
    rw [← hu, unitCharExtend_coe]
    exact (residueRayCharacter_apply hF hm hmt η a ha
      ((scalar_coprime_iff m a).mpr ⟨u, hu⟩) u hu).symm
  · rw [unitCharExtend_nonunit _ hu]
    exact (η.eq_zero_iff' _).mpr (Or.inr (fun hc => hu ((scalar_coprime_iff m a).mp hc)))

private theorem scalar_positive (hF : NumberField.IsTotallyComplex F)
    (a : 𝓞 F) : ∀ φ : F →+* ℝ, 0 < φ (a : F) := by
  letI := hF
  intro φ
  exfalso
  apply NumberField.IsTotallyComplex.complexEmbedding_not_isReal (Complex.ofRealHom.comp φ)
  change star (Complex.ofRealHom.comp φ) = Complex.ofRealHom.comp φ
  ext x
  simp

theorem integralElementIdeal_residue_coefficient
    (hF : NumberField.IsTotallyComplex F)
    {m : Ideal (𝓞 F)} (hm : m ≠ ⊥) (hmt : m ≠ ⊤)
    (η : DedekindZetaZeroFree.RayClassCharacter F m)
    (L : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (ξ₀ : {x : F // x ∈ (L : FractionalIdeal (𝓞 F)⁰ F)})
    (hgen : Function.Surjective (fun k : 𝓞 F ⧸ m =>
      k • fractionalIdealQuotientMk (L : FractionalIdeal (𝓞 F)⁰ F)
        ((m : FractionalIdeal (𝓞 F)⁰ F) * (L : FractionalIdeal (𝓞 F)⁰ F)) ξ₀))
    (ξ : {x : F // x ∈ (L : FractionalIdeal (𝓞 F)⁰ F)}) (k : 𝓞 F ⧸ m)
    (hcong : fractionalIdealQuotientMk (L : FractionalIdeal (𝓞 F)⁰ F)
      ((m : FractionalIdeal (𝓞 F)⁰ F) * (L : FractionalIdeal (𝓞 F)⁰ F)) ξ =
      k • fractionalIdealQuotientMk (L : FractionalIdeal (𝓞 F)⁰ F)
        ((m : FractionalIdeal (𝓞 F)⁰ F) * (L : FractionalIdeal (𝓞 F)⁰ F)) ξ₀) :
    η (integralElementIdeal L ξ) =
      unitCharExtend ((Units.coeHom ℂ).comp (residueRayCharacter hF hm hmt η)) k *
        η (integralElementIdeal L ξ₀) := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective k
  have hh : ξ.val - a • ξ₀.val ∈
      (m : FractionalIdeal (𝓞 F)⁰ F) * (L : FractionalIdeal (𝓞 F)⁰ F) := by
    change Submodule.Quotient.mk (p := fractionalResidueDenominator m
      (L : FractionalIdeal (𝓞 F)⁰ F)) ξ = Ideal.Quotient.mk m a •
      Submodule.Quotient.mk (p := fractionalResidueDenominator m
        (L : FractionalIdeal (𝓞 F)⁰ F)) ξ₀ at hcong
    rw [fractionalResidueModule_mk_smul_mk] at hcong
    have hd := (Submodule.Quotient.eq (fractionalResidueDenominator m
      (L : FractionalIdeal (𝓞 F)⁰ F))).mp hcong
    exact hd
  have hc := integralElementIdeal_generator_coprime hm hmt L ξ₀ hgen
  obtain ⟨d, γ, hd, hd1, hres, hid⟩ :=
    coefficient_scalar_comparison hmt L ξ₀ ξ hc.1 hc.2.2 a hh
  have heval := congrArg η hid
  rw [η.map_mul', η.map_mul',
    η.map_span' d hd hd1 (scalar_positive hF d), one_mul,
    scalar_character_extend hF hm hmt η γ, hres] at heval
  exact heval

theorem integralElementIdeal_residue_coprime_iff
    {m : Ideal (𝓞 F)} (hm : m ≠ ⊥) (hmt : m ≠ ⊤)
    (L : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (ξ₀ : {x : F // x ∈ (L : FractionalIdeal (𝓞 F)⁰ F)})
    (hgen : Function.Surjective (fun k : 𝓞 F ⧸ m =>
      k • fractionalIdealQuotientMk (L : FractionalIdeal (𝓞 F)⁰ F)
        ((m : FractionalIdeal (𝓞 F)⁰ F) * (L : FractionalIdeal (𝓞 F)⁰ F)) ξ₀))
    (ξ : {x : F // x ∈ (L : FractionalIdeal (𝓞 F)⁰ F)}) (k : 𝓞 F ⧸ m)
    (hcong : fractionalIdealQuotientMk (L : FractionalIdeal (𝓞 F)⁰ F)
      ((m : FractionalIdeal (𝓞 F)⁰ F) * (L : FractionalIdeal (𝓞 F)⁰ F)) ξ =
      k • fractionalIdealQuotientMk (L : FractionalIdeal (𝓞 F)⁰ F)
        ((m : FractionalIdeal (𝓞 F)⁰ F) * (L : FractionalIdeal (𝓞 F)⁰ F)) ξ₀) :
    (integralElementIdeal L ξ ≠ ⊥ ∧ integralElementIdeal L ξ ⊔ m = ⊤) ↔
      IsUnit k := by
  let q₀ : fractionalResidueModule m (L : FractionalIdeal (𝓞 F)⁰ F) :=
    fractionalIdealQuotientMk _ _ ξ₀
  have hgen' : Function.Bijective (fun r : 𝓞 F ⧸ m => r • q₀) :=
    ⟨generator_injective hm L q₀ hgen, hgen⟩
  constructor
  · intro hc
    have hs := generator_of_coprime L ξ hc.2
    have hs' : Function.Bijective (fun r : 𝓞 F ⧸ m => r • (k • q₀)) := by
      rw [← hcong]
      exact ⟨generator_injective hm L _ hs, hs⟩
    exact (smul_mem_rankOneGenerators_iff q₀ hgen' k).mp hs'
  · intro hk
    have hs := (smul_mem_rankOneGenerators_iff q₀ hgen' k).mpr hk
    have hs' : Function.Surjective (fun r : 𝓞 F ⧸ m => r •
        fractionalIdealQuotientMk (L : FractionalIdeal (𝓞 F)⁰ F)
          ((m : FractionalIdeal (𝓞 F)⁰ F) * (L : FractionalIdeal (𝓞 F)⁰ F)) ξ) := by
      rw [hcong]
      exact hs.2
    exact (integralElementIdeal_generator_coprime hm hmt L ξ hs').2

theorem traceCoefficient_denominator_eq
    {m : Ideal (𝓞 F)} (hm : m ≠ ⊥)
    (L : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (hL : (L : FractionalIdeal (𝓞 F)⁰ F) =
      (m : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * codifferentFractionalIdeal F) :
    (m : FractionalIdeal (𝓞 F)⁰ F) * (L : FractionalIdeal (𝓞 F)⁰ F) =
      codifferentFractionalIdeal F := by
  rw [hL, ← mul_assoc, mul_inv_cancel₀ (FractionalIdeal.coeIdeal_ne_zero.mpr hm),
    one_mul]

theorem integralElementIdeal_trace_coe
    {m : Ideal (𝓞 F)} (hm : m ≠ ⊥)
    (L : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (hL : (L : FractionalIdeal (𝓞 F)⁰ F) =
      (m : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * codifferentFractionalIdeal F)
    (β : {x : F // x ∈ (L : FractionalIdeal (𝓞 F)⁰ F)}) :
    (integralElementIdeal L β : FractionalIdeal (𝓞 F)⁰ F) =
      FractionalIdeal.spanSingleton (𝓞 F)⁰ β.val *
        (m : FractionalIdeal (𝓞 F)⁰ F) * (codifferentFractionalIdeal F)⁻¹ := by
  rw [integralElementIdeal_coe]
  have hinv := congrArg Inv.inv hL
  rw [mul_inv, inv_inv] at hinv
  rw [hinv, mul_assoc]

theorem integralElementIdeal_trace_residue_coefficient
    (hF : NumberField.IsTotallyComplex F)
    {m : Ideal (𝓞 F)} (hm : m ≠ ⊥) (hmt : m ≠ ⊤)
    (η : DedekindZetaZeroFree.RayClassCharacter F m)
    (L : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (hL : (L : FractionalIdeal (𝓞 F)⁰ F) =
      (m : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * codifferentFractionalIdeal F)
    (β₀ β : {x : F // x ∈ (L : FractionalIdeal (𝓞 F)⁰ F)})
    (k : 𝓞 F ⧸ m) :
    letI := rayTraceQuotientModule m hm
    let q₀ : rayTraceQuotient m := fractionalIdealQuotientMk _
      (codifferentFractionalIdeal F) ⟨β₀.val, by rw [← hL]; exact β₀.property⟩
    let q : rayTraceQuotient m := fractionalIdealQuotientMk _
      (codifferentFractionalIdeal F) ⟨β.val, by rw [← hL]; exact β.property⟩
    Function.Surjective (fun r : 𝓞 F ⧸ m => r • q₀) → q = k • q₀ →
      integralElementIdeal L β₀ ≠ ⊥ ∧ integralElementIdeal L β₀ ⊔ m = ⊤ ∧
      η (integralElementIdeal L β) =
        unitCharExtend ((Units.coeHom ℂ).comp (residueRayCharacter hF hm hmt η)) k *
          η (integralElementIdeal L β₀) ∧
      ((integralElementIdeal L β ≠ ⊥ ∧ integralElementIdeal L β ⊔ m = ⊤) ↔
        IsUnit k) := by
  dsimp only
  intro hgen hcong
  have hden := traceCoefficient_denominator_eq hm L hL
  letI := rayTraceQuotientModule m hm
  have heq (r : 𝓞 F)
      (x y : {x : F // x ∈ (L : FractionalIdeal (𝓞 F)⁰ F)}) :
      (Ideal.Quotient.mk m r • fractionalIdealQuotientMk
        ((m : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * codifferentFractionalIdeal F)
        (codifferentFractionalIdeal F) ⟨x.val, by rw [← hL]; exact x.property⟩ =
        fractionalIdealQuotientMk
          ((m : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * codifferentFractionalIdeal F) (codifferentFractionalIdeal F)
          ⟨y.val, by rw [← hL]; exact y.property⟩) ↔
      (Ideal.Quotient.mk m r • fractionalIdealQuotientMk _
        ((m : FractionalIdeal (𝓞 F)⁰ F) * (L : FractionalIdeal (𝓞 F)⁰ F)) x =
        fractionalIdealQuotientMk _
          ((m : FractionalIdeal (𝓞 F)⁰ F) * (L : FractionalIdeal (𝓞 F)⁰ F)) y) := by
    let I := (m : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * codifferentFractionalIdeal F
    let x' : I.coeToSubmodule := ⟨x.val, by dsimp [I]; rw [← hL]; exact x.property⟩
    let y' : I.coeToSubmodule := ⟨y.val, by dsimp [I]; rw [← hL]; exact y.property⟩
    change r • fractionalIdealQuotientMk I (codifferentFractionalIdeal F) x' =
      fractionalIdealQuotientMk I (codifferentFractionalIdeal F) y' ↔ _
    change fractionalIdealQuotientMk I (codifferentFractionalIdeal F) (r • x') =
      fractionalIdealQuotientMk I (codifferentFractionalIdeal F) y' ↔
      Ideal.Quotient.mk m r • Submodule.Quotient.mk
        (p := fractionalResidueDenominator m (L : FractionalIdeal (𝓞 F)⁰ F)) x =
        Submodule.Quotient.mk
          (p := fractionalResidueDenominator m (L : FractionalIdeal (𝓞 F)⁰ F)) y
    rw [fractionalResidueModule_mk_smul_mk]
    simp only [fractionalIdealQuotientMk, Submodule.mkQ_apply, Submodule.Quotient.eq,
      Submodule.mem_comap, Submodule.coe_sub, Submodule.coe_smul]
    rw [hden]
    rfl
  have hgen' : Function.Surjective (fun r : 𝓞 F ⧸ m => r •
      fractionalIdealQuotientMk (L : FractionalIdeal (𝓞 F)⁰ F)
        ((m : FractionalIdeal (𝓞 F)⁰ F) * (L : FractionalIdeal (𝓞 F)⁰ F)) β₀) := by
    intro q
    obtain ⟨y, rfl⟩ := fractionalIdealQuotientMk_surjective _ _ q
    obtain ⟨r, hr⟩ := hgen (fractionalIdealQuotientMk
          ((m : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * codifferentFractionalIdeal F) (codifferentFractionalIdeal F)
      ⟨y.val, by rw [← hL]; exact y.property⟩)
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
    exact ⟨Ideal.Quotient.mk m r, (heq r β₀ y).mp hr⟩
  have hcong' : fractionalIdealQuotientMk (L : FractionalIdeal (𝓞 F)⁰ F)
      ((m : FractionalIdeal (𝓞 F)⁰ F) * (L : FractionalIdeal (𝓞 F)⁰ F)) β = k •
      fractionalIdealQuotientMk _ ((m : FractionalIdeal (𝓞 F)⁰ F) * (L : FractionalIdeal (𝓞 F)⁰ F)) β₀ := by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective k
    exact ((heq r β₀ β).mp hcong.symm).symm
  obtain ⟨_, hb, hc⟩ := integralElementIdeal_generator_coprime hm hmt L β₀ hgen'
  exact ⟨hb, hc, integralElementIdeal_residue_coefficient hF hm hmt η L β₀ hgen' β k hcong',
    integralElementIdeal_residue_coprime_iff hm hmt L β₀ hgen' β k hcong'⟩

end DedekindZetaZeroFree.Hecke.Theta

end

end

-- Begin source: DedekindZetaZeroFree.CharacterSums.Gauss.RayClasses.PrimitiveTracePacket
section









/-
https://github.com/LeanPool/lean-pool
Revision: 68aa6ee63d20ad76bcc15f595adfc72949991f06.
-/

noncomputable section
open scoped NumberField nonZeroDivisors
open DedekindZetaZeroFree.AbelianQuotient

namespace DedekindZetaZeroFree.Hecke.Theta
variable {F : Type} [Field F] [NumberField F]

theorem coprimeIdealResidueCoefficient_integral_lift
    (hF : NumberField.IsTotallyComplex F)
    (m a : Ideal (𝓞 F)) (hm : m ≠ ⊥) (ha : a ≠ ⊥)
    (hcop : a ⊔ m = ⊤) (hmt : m ≠ ⊤)
    (η : DedekindZetaZeroFree.RayClassCharacter F m)
    (E : RayCharacterData F m hm η) (α : 𝓞 F) (hα : α ∈ a) :
    coprimeIdealResidueCoefficient hF m a hm ha hcop hmt η E
      (fractionalIdealQuotientMk
        (rayIdealFractionalIdeal F a ha : FractionalIdeal (𝓞 F)⁰ F)
        ((rayIdealFractionalIdeal F a ha * rayIdealFractionalIdeal F m hm) :
          FractionalIdeal (𝓞 F)⁰ F)
        ⟨(algebraMap (𝓞 F) F) α, coprimeIdealResidue_mem a ha α hα⟩) =
      (η a)⁻¹ * unitCharExtend
        ((Units.coeHom ℂ).comp (residueRayCharacter hF hm hmt η))
        (Ideal.Quotient.mk m α) := by
  classical
  let x : {x : F // x ∈ (rayIdealFractionalIdeal F a ha :
      FractionalIdeal (𝓞 F)⁰ F)} :=
    ⟨algebraMap (𝓞 F) F α, coprimeIdealResidue_mem a ha α hα⟩
  rw [coprimeIdealResidueCoefficient_mk]
  have hηa : η a ≠ 0 := by
    rw [ne_eq, η.eq_zero_iff']
    simp [ha, hcop]
  have hp := ResidueCoefficientAux.coefficient_mul a ha x α rfl
  have hv : η (Ideal.span {α}) = η (integralElementIdeal
      (rayIdealFractionalIdeal F a ha) x) * η a := by
    rw [← hp, η.map_mul']
  by_cases hu : IsUnit (Ideal.Quotient.mk m α)
  · obtain ⟨u, hu⟩ := hu
    have hc := (ResidueCoefficientAux.quotient_unit_iff m α).mp (hu ▸ u.isUnit)
    have hn : α ≠ 0 := by
      intro hz
      have : m = ⊤ := by simpa [hz] using hc
      exact hmt this
    rw [← hu, unitCharExtend_coe]
    change η (integralElementIdeal (rayIdealFractionalIdeal F a ha) x) =
      (η a)⁻¹ * (residueRayCharacter hF hm hmt η u : ℂ)
    rw [residueRayCharacter_apply hF hm hmt η α hn hc u hu, hv]
    field_simp
  · rw [unitCharExtend_nonunit _ hu, mul_zero]
    have hc : Ideal.span {α} ⊔ m ≠ ⊤ :=
      fun h => hu ((ResidueCoefficientAux.quotient_unit_iff m α).mpr h)
    have hz : η (Ideal.span {α}) = 0 := (η.eq_zero_iff' _).mpr (Or.inr hc)
    exact (mul_eq_zero.mp (hv.symm.trans hz)).resolve_right hηa

theorem coprimeIdealResidueCoefficient_eq_residueRayCharacter
    (hF : NumberField.IsTotallyComplex F)
    (m a : Ideal (𝓞 F)) (hm : m ≠ ⊥) (ha : a ≠ ⊥)
    (hcop : a ⊔ m = ⊤) (hmt : m ≠ ⊤)
    (η : DedekindZetaZeroFree.RayClassCharacter F m)
    (E : RayCharacterData F m hm η) (q : coprimeIdealResidue F m a hm ha) :
    coprimeIdealResidueCoefficient hF m a hm ha hcop hmt η E q =
      (η a)⁻¹ * unitCharExtend
        ((Units.coeHom ℂ).comp (residueRayCharacter hF hm hmt η))
        (coprimeIdealResidueReduction F m a hm ha hcop q) := by
  obtain ⟨x, rfl⟩ := fractionalIdealQuotientMk_surjective
    (rayIdealFractionalIdeal F a ha : FractionalIdeal (𝓞 F)⁰ F)
    ((rayIdealFractionalIdeal F a ha * rayIdealFractionalIdeal F m hm) :
      FractionalIdeal (𝓞 F)⁰ F) q
  obtain ⟨α, hα, hx⟩ := ResidueCoefficientAux.integral_lift a ha x
  have hxeq : x = ⟨algebraMap (𝓞 F) F α,
      coprimeIdealResidue_mem a ha α hα⟩ := Subtype.ext hx.symm
  rw [hxeq, coprimeIdealResidueReduction_mk m a hm ha hcop α hα]
  exact coprimeIdealResidueCoefficient_integral_lift hF m a hm ha hcop hmt η E α hα

theorem coprimeIdealResiduePacket_eq_gauss_conjugate_coefficient
    (hF : NumberField.IsTotallyComplex F)
    (m : Ideal (𝓞 F)) (hm : m ≠ ⊥) (hmt : m ≠ ⊤)
    (η : DedekindZetaZeroFree.RayClassCharacter F m) (hprim : η.IsPrimitive) :
    letI : Finite (𝓞 F ⧸ m) := m.finiteQuotientOfFreeOfNeBot hm
    letI : Fintype (𝓞 F ⧸ m) := Fintype.ofFinite _
    letI := rayTraceQuotientModule m hm
    ∀ (β₀ : ((m : FractionalIdeal (𝓞 F)⁰ F)⁻¹ *
        codifferentFractionalIdeal F).coeToSubmodule)
      (hgen : Function.Bijective (LinearMap.toSpanSingleton (𝓞 F ⧸ m)
        (rayTraceQuotient m)
        (fractionalIdealQuotientMk _ (codifferentFractionalIdeal F) β₀)))
      (b : Ideal (𝓞 F)) (hb : b ≠ ⊥) (hbcop : m ⊔ b = ⊤)
      (hbimage : (b : FractionalIdeal (𝓞 F)⁰ F) =
        FractionalIdeal.spanSingleton (𝓞 F)⁰ (β₀ : F) *
          (m : FractionalIdeal (𝓞 F)⁰ F) * (codifferentFractionalIdeal F)⁻¹)
      (e₀ : AddChar (𝓞 F ⧸ m) ℂ)
      (he₀ : e₀ = rayTraceGeneratorChar m hm
        (fractionalIdealQuotientMk _ (codifferentFractionalIdeal F) β₀))
      (τ : ℂ)
      (hτ : τ = finiteRingGaussSum e₀
        ((Units.coeHom ℂ).comp (residueRayCharacter hF hm hmt η)))
      (a : Ideal (𝓞 F)) (ha : a ≠ ⊥) (hcop : a ⊔ m = ⊤)
      (E : RayCharacterData F m hm η)
      (β : {β : F // β ∈ (Theta.traceDualIdealUnit F
        (rayIdealFractionalIdeal F a ha * rayIdealFractionalIdeal F m hm) :
          FractionalIdeal (𝓞 F)⁰ F)}),
      coprimeIdealResiduePacket hF m a hm ha hcop hmt η E β =
        τ * η b * (starRingEnd ℂ)
          (η (integralElementIdeal (Theta.traceDualIdealUnit F
            (rayIdealFractionalIdeal F a ha * rayIdealFractionalIdeal F m hm)) β)) := by
  classical
  letI : Finite (𝓞 F ⧸ m) := m.finiteQuotientOfFreeOfNeBot hm
  letI : Fintype (𝓞 F ⧸ m) := Fintype.ofFinite _
  letI := rayTraceQuotientModule m hm
  intro β₀ hgen b hb hbcop hbimage e₀ he₀ τ hτ a ha hcop E β
  let I := rayIdealFractionalIdeal F a ha
  let M := rayIdealFractionalIdeal F m hm
  let L := Theta.traceDualIdealUnit F M
  let J := Theta.traceDualIdealUnit F (I * M)
  have hL : (L : FractionalIdeal (𝓞 F)⁰ F) =
      (m : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * codifferentFractionalIdeal F := by
    rw [Theta.coe_traceDualIdealUnit_eq_dual_one_mul_inv]
    exact mul_comm _ _
  have hIJ : (I : FractionalIdeal (𝓞 F)⁰ F) *
      (J : FractionalIdeal (𝓞 F)⁰ F) = L := by
    change (I : FractionalIdeal (𝓞 F)⁰ F) *
      (Theta.traceDualIdealUnit F (I * M) : FractionalIdeal (𝓞 F)⁰ F) =
      (Theta.traceDualIdealUnit F M : FractionalIdeal (𝓞 F)⁰ F)
    rw [Theta.coe_traceDualIdealUnit_eq_dual_one_mul_inv,
      Theta.coe_traceDualIdealUnit_eq_dual_one_mul_inv, Units.val_mul,
      mul_inv_rev]
    calc
      _ = FractionalIdeal.dual ℤ ℚ 1 * (M : FractionalIdeal (𝓞 F)⁰ F)⁻¹ *
          ((I : FractionalIdeal (𝓞 F)⁰ F) * (I : FractionalIdeal (𝓞 F)⁰ F)⁻¹) := by ac_rfl
      _ = _ := by rw [mul_inv_cancel₀ (Units.ne_zero I), mul_one]
  obtain ⟨γ, hγ, δ, hδ, hγδ⟩ := Ideal.isCoprime_iff_exists.mp
    (Ideal.isCoprime_iff_sup_eq.mpr hcop)
  have hγres : Ideal.Quotient.mk m γ = 1 := by
    have hh := congrArg (Ideal.Quotient.mk m) hγδ
    simpa [Ideal.Quotient.eq_zero_iff_mem.mpr hδ] using hh
  let xγ : {x : F // x ∈ (I : FractionalIdeal (𝓞 F)⁰ F)} :=
    ⟨algebraMap (𝓞 F) F γ, coprimeIdealResidue_mem a ha γ hγ⟩
  let ξ : {x : F // x ∈ (L : FractionalIdeal (𝓞 F)⁰ F)} :=
    ⟨(γ : F) * β.val, by
      rw [← hIJ]
      exact FractionalIdeal.mul_mem_mul xγ.property β.property⟩
  let ξ₀ : {x : F // x ∈ (L : FractionalIdeal (𝓞 F)⁰ F)} :=
    ⟨β₀.val, by rw [hL]; exact β₀.property⟩
  let t : rayTraceQuotient m := fractionalIdealQuotientMk _
    (codifferentFractionalIdeal F) ⟨ξ.val, by rw [← hL]; exact ξ.property⟩
  let t₀ : rayTraceQuotient m := fractionalIdealQuotientMk _
    (codifferentFractionalIdeal F) β₀
  obtain ⟨k, hk⟩ := hgen.2 t
  have htk : t = k • t₀ := hk.symm
  have hcoeff := integralElementIdeal_trace_residue_coefficient hF hm hmt η L hL
    ξ₀ ξ k hgen.2 htk
  have hb₀ : integralElementIdeal L ξ₀ = b := by
    apply FractionalIdeal.coeIdeal_injective (K := F)
    change (integralElementIdeal L ξ₀ : FractionalIdeal (𝓞 F)⁰ F) =
      (b : FractionalIdeal (𝓞 F)⁰ F)
    rw [integralElementIdeal_trace_coe hm L hL, hbimage]
  have hC : η (integralElementIdeal L ξ) =
      unitCharExtend ((Units.coeHom ℂ).comp (residueRayCharacter hF hm hmt η)) k * η b := by
    simpa [hb₀] using hcoeff.2.2.1
  have hγcoeff : η (integralElementIdeal I xγ) = (η a)⁻¹ := by
    have hh := coprimeIdealResidueCoefficient_integral_lift hF m a hm ha hcop hmt η E γ hγ
    rw [coprimeIdealResidueCoefficient_mk, hγres] at hh
    simpa [unitCharExtend] using hh
  have hξideal : integralElementIdeal L ξ =
      integralElementIdeal I xγ * integralElementIdeal J β := by
    apply FractionalIdeal.coeIdeal_injective (K := F)
    change (integralElementIdeal L ξ : FractionalIdeal (𝓞 F)⁰ F) =
      ((integralElementIdeal I xγ * integralElementIdeal J β : Ideal (𝓞 F)) :
        FractionalIdeal (𝓞 F)⁰ F)
    rw [FractionalIdeal.coeIdeal_mul, integralElementIdeal_coe,
      integralElementIdeal_coe, integralElementIdeal_coe]
    change FractionalIdeal.spanSingleton (𝓞 F)⁰ ((γ : F) * β.val) *
      (L : FractionalIdeal (𝓞 F)⁰ F)⁻¹ =
      FractionalIdeal.spanSingleton (𝓞 F)⁰ (γ : F) * (I : FractionalIdeal (𝓞 F)⁰ F)⁻¹ *
        (FractionalIdeal.spanSingleton (𝓞 F)⁰ β.val * (J : FractionalIdeal (𝓞 F)⁰ F)⁻¹)
    rw [← FractionalIdeal.spanSingleton_mul_spanSingleton,
      ← hIJ, mul_inv_rev]
    ac_rfl
  have hrel : (η a)⁻¹ * η (integralElementIdeal J β) =
      unitCharExtend ((Units.coeHom ℂ).comp (residueRayCharacter hF hm hmt η)) k * η b := by
    rw [hξideal, η.map_mul', hγcoeff] at hC
    exact hC
  have hphase : ∀ q : coprimeIdealResidue F m a hm ha,
      coprimeIdealResiduePhase m a hm ha q β =
        e₀ (k * coprimeIdealResidueReduction F m a hm ha hcop q) := by
    intro q
    obtain ⟨x, rfl⟩ := fractionalIdealQuotientMk_surjective
      (I : FractionalIdeal (𝓞 F)⁰ F) ((I * M) : FractionalIdeal (𝓞 F)⁰ F) q
    obtain ⟨α, hα, hx⟩ := ResidueCoefficientAux.integral_lift a ha x
    have hxeq : x = ⟨algebraMap (𝓞 F) F α,
        coprimeIdealResidue_mem a ha α hα⟩ := Subtype.ext hx.symm
    rw [hxeq, coprimeIdealResidueReduction_mk m a hm ha hcop α hα]
    have hqeq : fractionalIdealQuotientMk (I : FractionalIdeal (𝓞 F)⁰ F)
        ((I * M) : FractionalIdeal (𝓞 F)⁰ F) (γ • x) =
        fractionalIdealQuotientMk (I : FractionalIdeal (𝓞 F)⁰ F)
          ((I * M) : FractionalIdeal (𝓞 F)⁰ F) x := by
      apply (Submodule.Quotient.eq _).mpr
      change (γ : F) * x.val - x.val ∈ ((I * M) : FractionalIdeal (𝓞 F)⁰ F)
      have hd : (δ : F) ∈ (M : FractionalIdeal (𝓞 F)⁰ F) :=
        coprimeIdealResidue_mem m hm δ hδ
      have hdγ : (γ : F) + (δ : F) = 1 := by exact_mod_cast hγδ
      have heq : (γ : F) * x.val - x.val = -(x.val * (δ : F)) := by
        calc
          _ = (γ : F) * x.val - ((γ : F) + (δ : F)) * x.val := by rw [hdγ, one_mul]
          _ = _ := by ring
      rw [heq]
      exact ((I * M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
        FractionalIdeal (𝓞 F)⁰ F).coeToSubmodule.neg_mem
          (FractionalIdeal.mul_mem_mul x.property hd)
    have hpeq := congrArg (fun z => coprimeIdealResiduePhase m a hm ha z β) hqeq
    rw [coprimeIdealResiduePhase_mk, coprimeIdealResiduePhase_mk] at hpeq
    rw [he₀, rayTraceGeneratorChar_apply,
      rayTraceQuotientPairing_balance, ← htk]
    have hp := rayTraceQuotientPairing_mk m hm α
      (⟨ξ.val, by rw [← hL]; exact ξ.property⟩ :
        ((m : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * codifferentFractionalIdeal F).coeToSubmodule)
    change rationalTracePhase (Algebra.trace ℚ F ((α : F) * β.val)) =
      rayTraceQuotientPairing m hm (Ideal.Quotient.mk m α) t
    rw [hp, ← rationalTracePhase_apply_real]
    change rationalTracePhase (Algebra.trace ℚ F ((α : F) * β.val)) =
      rationalTracePhase (Algebra.trace ℚ F ((α : F) * ((γ : F) * β.val)))
    have hh : rationalTracePhase (Algebra.trace ℚ F ((γ : F) * x.val * β.val)) =
        rationalTracePhase (Algebra.trace ℚ F (x.val * β.val)) := hpeq
    rw [← hx] at hh
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hh.symm
  let χ := (Units.coeHom ℂ).comp (residueRayCharacter hF hm hmt η)
  letI : Nontrivial (𝓞 F ⧸ m) := Ideal.Quotient.nontrivial_iff.mpr hmt
  have he : IsPrimitiveRingAddChar e₀ := by
    rw [he₀]
    exact rayTraceGeneratorChar_primitive m hm t₀ hgen
  have hχ : IsPrimitiveRingUnitChar χ := by
    intro A hA
    let f := Ideal.comap (Ideal.Quotient.mk m) A
    have hmf : m ≤ f := by
      intro z hz
      change Ideal.Quotient.mk m z ∈ A
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hz]
      exact A.zero_mem
    have hstrict : m < f := by
      refine lt_of_le_of_ne hmf ?_
      intro heq
      apply hA
      apply bot_unique
      intro z hz
      obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
      have hw : w ∈ f := hz
      rw [← heq] at hw
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hw
    obtain ⟨u, hu, hne⟩ := residueRayCharacter_exists_kernel_ne_one hF hm hmt η hprim f hstrict
    refine ⟨u, ?_, ?_⟩
    · obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective (u : 𝓞 F ⧸ m)
      have hf : Ideal.Quotient.mk f w = 1 := by
        rw [← Ideal.Quotient.factor_mk hmf, hw]
        exact congrArg Units.val hu
      have hmem : w - 1 ∈ f := (Ideal.Quotient.mk_eq_one_iff_sub_mem w).mp hf
      change Ideal.Quotient.mk m w - 1 ∈ A at hmem
      simpa [hw] using hmem
    · change (residueRayCharacter hF hm hmt η u : ℂ) ≠ 1
      exact fun h => hne (Units.ext h)
  have hpacket : coprimeIdealResiduePacket hF m a hm ha hcop hmt η E β =
      (η a)⁻¹ * finiteRingFourier e₀ (unitCharExtend χ) k := by
    letI := coprimeIdealResidue_finite m a hm ha hcop
    letI := Fintype.ofFinite (coprimeIdealResidue F m a hm ha)
    unfold coprimeIdealResiduePacket finiteRingFourier
    rw [Finset.mul_sum]
    calc
      _ = ∑ q : coprimeIdealResidue F m a hm ha,
          (η a)⁻¹ * (unitCharExtend χ
            (coprimeIdealResidueReduction F m a hm ha hcop q) *
            e₀ (k * coprimeIdealResidueReduction F m a hm ha hcop q)) := by
        apply Finset.sum_congr rfl
        intro q hq
        rw [coprimeIdealResidueCoefficient_eq_residueRayCharacter, hphase]
        exact mul_assoc _ _ _
      _ = _ := Equiv.sum_comp (coprimeIdealResidueReduction F m a hm ha hcop).toEquiv
        (fun z : 𝓞 F ⧸ m => (η a)⁻¹ * (unitCharExtend χ z * e₀ (k * z)))
  rw [primitiveUnitChar_fourier e₀ he χ hχ k, ← hτ] at hpacket
  have hηa : η a ≠ 0 := by
    rw [ne_eq, η.eq_zero_iff']
    simp [ha, hcop]
  have hnorma : ‖η a‖ = 1 := rayClassCharacter_norm_eq_one hm η a ha hcop
  have hnormb : ‖η b‖ = 1 :=
    rayClassCharacter_norm_eq_one hm η b hb (sup_comm m b ▸ hbcop)
  have hrel' : η (integralElementIdeal J β) =
      η a * unitCharExtend χ k * η b := by
    have hh := congrArg (fun z : ℂ => η a * z) hrel
    simpa only [← mul_assoc, mul_inv_cancel₀ hηa, one_mul] using hh
  change coprimeIdealResiduePacket hF m a hm ha hcop hmt η E β =
    τ * η b * (starRingEnd ℂ) (η (integralElementIdeal J β))
  rw [hpacket, hrel', map_mul, map_mul, ← RCLike.inv_eq_conj hnorma]
  have hbconj : η b * (starRingEnd ℂ) (η b) = 1 := by
    rw [Complex.mul_conj', hnormb]
    norm_num
  calc
    _ = (η a)⁻¹ * ((starRingEnd ℂ) (unitCharExtend χ k) * τ) *
        (η b * (starRingEnd ℂ) (η b)) := by rw [hbconj, mul_one]
    _ = _ := by ring

end DedekindZetaZeroFree.Hecke.Theta

end

end

-- Begin source: DedekindZetaZeroFree.CharacterSums.Gauss.RayClasses.NormalizedFactor
section












/-
https://github.com/LeanPool/lean-pool
Revision: 68aa6ee63d20ad76bcc15f595adfc72949991f06.
-/

noncomputable section

open scoped NumberField nonZeroDivisors

namespace DedekindZetaZeroFree.Hecke

variable {F : Type} [Field F] [nf : NumberField F]

def rayNormalizedGaussFactor
    (m : Ideal (𝓞 F)) (η : DedekindZetaZeroFree.RayClassCharacter F m)
    (b : Ideal (𝓞 F)) (τ : ℂ) : ℂ :=
  (τ * η b) / (Real.sqrt (Ideal.absNorm m : ℝ) : ℂ)

variable (hF : NumberField.IsTotallyComplex F)
    (m : Ideal (𝓞 F)) (hm : m ≠ ⊥) (hmt : m ≠ ⊤)
    (η : DedekindZetaZeroFree.RayClassCharacter F m) (hprim : η.IsPrimitive)

include nf hF hm hmt hprim

private theorem normalizedGauss_residue_primitive :
    IsPrimitiveRingUnitChar
      ((Units.coeHom ℂ).comp (residueRayCharacter hF hm hmt η)) := by
  intro J hJ
  let f := Ideal.comap (Ideal.Quotient.mk m) J
  have hmf : m ≤ f := by
    intro x hx
    change Ideal.Quotient.mk m x ∈ J
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact J.zero_mem
  have hstrict : m < f := by
    apply lt_of_le_of_ne hmf
    intro heq
    apply hJ
    have hh := Ideal.map_comap_of_surjective (Ideal.Quotient.mk m)
      (Ideal.Quotient.mk_surjective) J
    change Ideal.map (Ideal.Quotient.mk m) f = J at hh
    rw [← heq, Ideal.map_quotient_self] at hh
    exact hh.symm
  obtain ⟨u, hu, hne⟩ := residueRayCharacter_exists_kernel_ne_one
    hF hm hmt η hprim f hstrict
  refine ⟨u, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (u : 𝓞 F ⧸ m)
    have hv := congrArg Units.val hu
    have hxf : x - 1 ∈ f := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      have hv' : Ideal.Quotient.factor hstrict.le (u : 𝓞 F ⧸ m) = 1 := hv
      have hx' : Ideal.Quotient.mk f x = 1 := by
        rw [← Ideal.Quotient.factor_mk hstrict.le x, hx]
        exact hv'
      simp [hx']
    change Ideal.Quotient.mk m (x - 1) ∈ J at hxf
    simpa only [map_sub, map_one, hx] using hxf
  · change ((residueRayCharacter hF hm hmt η u : ℂˣ) : ℂ) ≠ 1
    intro h
    apply hne
    exact Units.ext h

theorem rayNormalizedGaussFactor_norm_eq_one :
    letI : Finite (𝓞 F ⧸ m) := m.finiteQuotientOfFreeOfNeBot hm
    letI : Fintype (𝓞 F ⧸ m) := Fintype.ofFinite _
    letI := rayTraceQuotientModule m hm
    ∀ (β₀ : ((m : FractionalIdeal (𝓞 F)⁰ F)⁻¹ *
        codifferentFractionalIdeal F).coeToSubmodule)
      (hgen : Function.Bijective (LinearMap.toSpanSingleton (𝓞 F ⧸ m)
        (rayTraceQuotient m)
        (fractionalIdealQuotientMk _ (codifferentFractionalIdeal F) β₀)))
      (b : Ideal (𝓞 F)) (hb : b ≠ ⊥) (hbcop : m ⊔ b = ⊤)
      (hbimage : (b : FractionalIdeal (𝓞 F)⁰ F) =
        FractionalIdeal.spanSingleton (𝓞 F)⁰ (β₀ : F) *
          (m : FractionalIdeal (𝓞 F)⁰ F) * (codifferentFractionalIdeal F)⁻¹)
      (e₀ : AddChar (𝓞 F ⧸ m) ℂ)
      (he₀ : e₀ = rayTraceGeneratorChar m hm
        (fractionalIdealQuotientMk _ (codifferentFractionalIdeal F) β₀))
      (τ : ℂ)
      (hτ : τ = finiteRingGaussSum e₀
        ((Units.coeHom ℂ).comp (residueRayCharacter hF hm hmt η))),
      ‖rayNormalizedGaussFactor m η b τ‖ = 1 := by
  letI : Finite (𝓞 F ⧸ m) := m.finiteQuotientOfFreeOfNeBot hm
  letI : Fintype (𝓞 F ⧸ m) := Fintype.ofFinite _
  letI := rayTraceQuotientModule m hm
  letI : Nontrivial (𝓞 F ⧸ m) := Ideal.Quotient.nontrivial_iff.mpr hmt
  intro β₀ hgen b hb hbcop hbimage e₀ he₀ τ hτ
  have he : IsPrimitiveRingAddChar e₀ := by
    rw [he₀]
    exact rayTraceGeneratorChar_primitive m hm _ hgen
  have hn := finiteRingGaussSum_normalized_norm e₀ he _
    (normalizedGauss_residue_primitive hF m hm hmt η hprim)
  have hc : Fintype.card (𝓞 F ⧸ m) = Ideal.absNorm m := by
    rw [Ideal.absNorm_apply]
    exact Nat.card_eq_fintype_card.symm
  rw [hc, ← hτ] at hn
  unfold rayNormalizedGaussFactor
  rw [mul_div_right_comm, norm_mul, hn,
    rayClassCharacter_norm_eq_one hm η b hb (sup_comm m b ▸ hbcop), one_mul]

end DedekindZetaZeroFree.Hecke

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Moduli.LocalCongruenceAndPositivity
section









noncomputable section

namespace DedekindZetaZeroFree.LargeSieve.RayBridge

open scoped NumberField Classical WithZero
open WithZeroMulInt
open NumberField

variable {F : Type*} [Field F] [NumberField F]

private lemma maximalIdeal_pow_mem_iff_exp (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    (n : ℕ) (y : v.adicCompletionIntegers F) :
    y ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) ^ n ↔
      Valued.v (y : v.adicCompletion F) ≤ WithZero.exp (-(n : ℤ)) := by
  haveI : IsDiscreteValuationRing (v.adicCompletionIntegers F) := inferInstance
  haveI hw : ((Valued.v : Valuation (v.adicCompletion F) ℤᵐ⁰)).IsRankOneDiscrete := inferInstance
  let O := v.adicCompletionIntegers F
  let ϖ : O := Submodule.IsPrincipal.generator (IsLocalRing.maximalIdeal O)
  have hspan : IsLocalRing.maximalIdeal O = Ideal.span {ϖ} :=
    (Ideal.span_singleton_generator _).symm
  have hunif : Valuation.IsUniformizer (Valued.v : Valuation (v.adicCompletion F) ℤᵐ⁰) ϖ :=
    Valuation.isUniformizer_of_maximalIdeal_eq_span
      (v := (Valued.v : Valuation (v.adicCompletion F) ℤᵐ⁰)) hspan
  have hsurj : Function.Surjective (Valued.v : v.adicCompletion F → ℤᵐ⁰) :=
    IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_surjective F v
  have hirr : Irreducible ϖ := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mpr hspan
  have hval : Valued.v (ϖ : v.adicCompletion F) = WithZero.exp (-1 : ℤ) := by
    rw [Valuation.IsUniformizer.iff.mp hunif,
      Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_surjective
        (v := (Valued.v : Valuation (v.adicCompletion F) ℤᵐ⁰)) hsurj, Units.val_mk0]
  have hvint := IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers.integers F v
  rw [← SetLike.mem_coe,
    Valuation.Integers.maximalIdeal_pow_eq_setOfPred_le_v_algebraMap_pow
      (v := (Valued.v : Valuation (v.adicCompletion F) ℤᵐ⁰)) hvint hirr n]
  simp only [Set.mem_setOf_eq]
  have hval' : (Valued.v : Valuation (v.adicCompletion F) ℤᵐ⁰)
      (algebraMap O (v.adicCompletion F) ϖ) = WithZero.exp (-1 : ℤ) := by
    simpa using hval
  rw [hval']
  have hpow : (WithZero.exp (-1 : ℤ) : ℤᵐ⁰) ^ n = WithZero.exp (-(n : ℤ)) := by
    rw [← WithZero.exp_nsmul, nsmul_eq_mul]
    norm_num
  rw [hpow]
  simp

private lemma valued_algebraMap_eq_intValuation (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    (a : 𝓞 F) :
    Valued.v (algebraMap (𝓞 F) (v.adicCompletionIntegers F) a : v.adicCompletion F) =
      v.intValuation a := by
  have h1 : (algebraMap (𝓞 F) (v.adicCompletionIntegers F) a : v.adicCompletion F) =
      (algebraMap (𝓞 F) F a : v.adicCompletion F) :=
    IsDedekindDomain.HeightOneSpectrum.algebraMap_adicCompletionIntegers_apply (𝓞 F) F v a
  rw [h1, IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v
      (algebraMap (𝓞 F) F a),
    IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap v a]

private lemma local_power_mem_iff
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) (n : ℕ) (a : 𝓞 F) :
    algebraMap (𝓞 F) (v.adicCompletionIntegers F) a ∈
        (IsLocalRing.maximalIdeal (v.adicCompletionIntegers F)) ^ n ↔
      a ∈ v.asIdeal ^ n := by
  rw [maximalIdeal_pow_mem_iff_exp v n, valued_algebraMap_eq_intValuation]
  exact v.intValuation_le_pow_iff_mem a n

theorem ray_congruent_sub_mem (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (x : Fˣ) (hx : ClassFieldTheory.IsRayCongruent (fullModulus m hm) x)
    (a b : 𝓞 F) (hab : (a : F) = (x : F) * (b : F)) :
    a - b ∈ m := by
  rw [← Ideal.iInf_maxPowDividing_eq hm, Ideal.mem_iInf]
  intro v
  rw [IsDedekindDomain.HeightOneSpectrum.maxPowDividing]
  let n : ℕ := (Associates.mk v.asIdeal).count (Associates.mk m).factors
  change a - b ∈ v.asIdeal ^ n
  by_cases hn : n = 0
  · rw [hn, pow_zero]
    simp
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have hfp : (fullModulus m hm).finitePart v = n := rfl
    have hsupp : v ∈ (fullModulus m hm).finitePart.support := by
      rw [Finsupp.mem_support_iff, hfp]
      exact hn
    have hlocal := hx.1 v hsupp
    rw [hfp] at hlocal
    obtain ⟨t, ht, hxeq⟩ :=
      (ClassFieldTheory.mem_rayLocalHigherUnitGroup_iff_exists_one_add v n hn1
        (ClassFieldTheory.finitePlaceUnitEmbedding v x)).mp hlocal
    rw [← local_power_mem_iff v n (a - b)]
    have hxe : algebraMap F (v.adicCompletion F) (x : F) = 1 + (t : v.adicCompletion F) := by
      have h1 : algebraMap F (v.adicCompletion F) (x : F) =
          ((ClassFieldTheory.finitePlaceUnitEmbedding v x : (v.adicCompletion F)ˣ) :
            v.adicCompletion F) := by
        simp [ClassFieldTheory.finitePlaceUnitEmbedding]
      rw [h1, hxeq]
      simp
    have hG : (algebraMap (𝓞 F) (v.adicCompletionIntegers F) (a - b) : v.adicCompletion F) =
        (algebraMap (𝓞 F) (v.adicCompletionIntegers F) b : v.adicCompletion F) *
          (t : v.adicCompletion F) := by
      rw [IsDedekindDomain.HeightOneSpectrum.algebraMap_adicCompletionIntegers_apply,
        IsDedekindDomain.HeightOneSpectrum.algebraMap_adicCompletionIntegers_apply,
        map_sub (algebraMap (𝓞 F) F) a b]
      show algebraMap F (v.adicCompletion F) ((a : F) - (b : F)) =
        algebraMap F (v.adicCompletion F) (b : F) * (t : v.adicCompletion F)
      rw [hab, map_sub, map_mul, hxe]
      ring
    have hEq : algebraMap (𝓞 F) (v.adicCompletionIntegers F) (a - b) =
        algebraMap (𝓞 F) (v.adicCompletionIntegers F) b * t := by
      apply Subtype.ext
      rw [hG]
      simp
    rw [hEq]
    exact Ideal.mul_mem_left _ _ ht

theorem ray_congruent_pos (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (x : Fˣ) (hx : ClassFieldTheory.IsRayCongruent (fullModulus m hm) x) :
    ∀ φ : F →+* ℝ, 0 < φ (x : F) := by
  intro φ
  let ψ : F →+* ℂ := Complex.ofRealHom.comp φ
  have hψ : ComplexEmbedding.IsReal ψ := by
    rw [ComplexEmbedding.isReal_iff]
    ext s
    simp [RingHom.star_apply, ψ, Complex.conj_ofReal]
  let w : InfinitePlace F := InfinitePlace.mk ψ
  have hw : w.IsReal := ⟨ψ, hψ, rfl⟩
  have hpos := hx.2 ⟨w, hw⟩ (Finset.mem_univ _)
  have hconv : InfinitePlace.embedding_of_isReal hw (x : F) = φ (x : F) := by
    apply Complex.ofReal_injective
    rw [InfinitePlace.embedding_of_isReal_apply]
    have hwemb : w.embedding = ψ := InfinitePlace.embedding_mk_eq_of_isReal hψ
    rw [hwemb]
    rfl
  rwa [hconv] at hpos

end DedekindZetaZeroFree.LargeSieve.RayBridge

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Representatives.PositiveIntegralGenerators
section









namespace DedekindZetaZeroFree.LargeSieve.RayBridge

open scoped NumberField Classical

variable {F : Type*} [Field F] [NumberField F]

theorem exists_positive_integral_generator
    (m : Ideal (𝓞 F)) (hm : m ≠ ⊥) (x : Fˣ)
    (hx : ClassFieldTheory.IsRayCongruent (fullModulus m hm) x) :
    ∃ a b : 𝓞 F, a ≠ 0 ∧ b ≠ 0 ∧
      (a : F) = (x : F) * (b : F) ∧ a - 1 ∈ m ∧ b - 1 ∈ m ∧
      (∀ φ : F →+* ℝ, 0 < φ (a : F)) ∧
      (∀ φ : F →+* ℝ, 0 < φ (b : F)) := by
  classical

  have hmem : toPrincipalIdeal (𝓞 F) F x ∈
      ClassFieldTheory.rayClassPrimeToIdeals (fullModulus m hm) :=
    ClassFieldTheory.rayPrincipalIdealSubgroup_le_primeToIdeals F (fullModulus m hm)
      (Subgroup.subset_closure ⟨x, hx, rfl⟩)

  obtain ⟨A, B, hA, hB, hAm, hBm, hratio⟩ :=
    exists_integralIdealUnit_ratio m hm ⟨toPrincipalIdeal (𝓞 F) F x, hmem⟩

  obtain ⟨b, hbne, hbB, hb1, hbpos⟩ :=
    exists_positive_mem_congruent_one m hm B hB hBm
  have hratio' : toPrincipalIdeal (𝓞 F) F x =
      integralIdealUnit A hA * (integralIdealUnit B hB)⁻¹ := hratio
  have hmul : toPrincipalIdeal (𝓞 F) F x * integralIdealUnit B hB = integralIdealUnit A hA := by
    rw [hratio', mul_assoc, inv_mul_cancel, mul_one]
  have hAB : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (x : F) *
      (B : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) =
      (A : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) := by
    have h := congrArg
      (fun u : (FractionalIdeal (nonZeroDivisors (𝓞 F)) F)ˣ =>
        (u : FractionalIdeal (nonZeroDivisors (𝓞 F)) F)) hmul
    simpa [integralIdealUnit, coe_toPrincipalIdeal] using h
  have hspanb : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (b : F) ≤
      (B : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) :=
    FractionalIdeal.spanSingleton_le_iff_mem.mpr
      (FractionalIdeal.mem_coeIdeal_of_mem (S := nonZeroDivisors (𝓞 F)) hbB)

  have hle : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) ((x : F) * (b : F)) ≤
      (1 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) := by
    rw [← FractionalIdeal.spanSingleton_mul_spanSingleton (x : F) (b : F)]
    calc FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (x : F) *
            FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (b : F)
        ≤ FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (x : F) *
            (B : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) :=
          mul_le_mul_right hspanb _
      _ = (A : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) := hAB
      _ ≤ 1 := FractionalIdeal.coeIdeal_le_one
  have hy1 : (x : F) * (b : F) ∈ (1 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) :=
    FractionalIdeal.spanSingleton_le_iff_mem.mp hle
  obtain ⟨a, ha⟩ := (FractionalIdeal.mem_one_iff (nonZeroDivisors (𝓞 F))).mp hy1
  have hbF : (algebraMap (𝓞 F) F) b ≠ 0 :=
    fun h => hbne (IsFractionRing.injective (𝓞 F) F (by simpa using h))
  have haF : (algebraMap (𝓞 F) F) a ≠ 0 := by
    rw [ha]; exact mul_ne_zero (Units.ne_zero x) hbF
  have hane : a ≠ 0 := fun h => haF (by rw [h]; exact map_zero _)
  refine ⟨a, b, hane, hbne, ha, ?_, hb1, ?_, hbpos⟩
  ·
    have h1 : a - b ∈ m := ray_congruent_sub_mem m hm x hx a b ha
    have : a - 1 = (a - b) + (b - 1) := by ring
    rw [this]; exact m.add_mem h1 hb1
  ·
    intro φ
    change 0 < φ ((algebraMap (𝓞 F) F) a)
    have hxpos : 0 < φ (x : F) := ray_congruent_pos m hm x hx φ
    rw [ha, map_mul]
    exact mul_pos hxpos (hbpos φ)

end DedekindZetaZeroFree.LargeSieve.RayBridge

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Representatives.CoprimePositiveGenerators
section








noncomputable section

namespace DedekindZetaZeroFree.LargeSieve.RayBridge

open scoped NumberField Classical

variable {F : Type*} [Field F] [NumberField F]

private theorem sup_eq_top_of_forall_count_zero
    (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (I : Ideal (𝓞 F)) (hI : I ≠ ⊥)
    (h : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 F),
      v ∈ (fullModulus m hm).finitePart.support →
      FractionalIdeal.count F v (I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) = 0) :
    I ⊔ m = ⊤ := by
  by_contra hne
  obtain ⟨P, hPmax, hle⟩ := Ideal.exists_le_maximal (I ⊔ m) hne
  have hPprime : P.IsPrime := hPmax.isPrime
  have hPne : P ≠ ⊥ := by
    intro hbot
    exact hI (le_bot_iff.mp (le_trans le_sup_left (hbot ▸ hle)))
  let v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) := ⟨P, hPprime, hPne⟩
  have hPI : v.asIdeal ∣ I := Ideal.dvd_iff_le.mpr (le_trans le_sup_left hle)
  have hPm : v.asIdeal ∣ m := Ideal.dvd_iff_le.mpr (le_trans le_sup_right hle)
  have hmem : v ∈ (fullModulus m hm).finitePart.support := by
    rw [Finsupp.mem_support_iff, fullModulus_finitePart]
    intro hzero
    exact (Associates.count_ne_zero_iff_dvd hm v.irreducible).mpr hPm hzero
  have hcount := h v hmem
  rw [FractionalIdeal.count_coe F v hI] at hcount
  exact (Associates.count_ne_zero_iff_dvd hI v.irreducible).mpr hPI (Nat.cast_eq_zero.mp hcount)

theorem exists_mixed_integral_generator
    (m f : Ideal (𝓞 F)) (hm : m ≠ ⊥) (hf : f ≠ ⊥) (hmf : m ≤ f)
    (x : Fˣ) (hx : ClassFieldTheory.IsRayCongruent (fullModulus f hf) x)
    (hprime : toPrincipalIdeal (𝓞 F) F x ∈
      ClassFieldTheory.rayClassPrimeToIdeals (fullModulus m hm)) :
    ∃ a b : 𝓞 F,
      a ≠ 0 ∧ b ≠ 0 ∧ (a : F) = (x : F) * (b : F) ∧
      a - 1 ∈ f ∧ b - 1 ∈ f ∧
      (∀ φ : F →+* ℝ, 0 < φ (a : F)) ∧
      (∀ φ : F →+* ℝ, 0 < φ (b : F)) ∧
      Ideal.span {a} ⊔ m = ⊤ ∧ Ideal.span {b} ⊔ m = ⊤ := by
  classical
  obtain ⟨A, B, hA, hB, hAcop, hBcop, hJ⟩ :=
    exists_integralIdealUnit_ratio m hm ⟨toPrincipalIdeal (𝓞 F) F x, hprime⟩
  obtain ⟨b, hb0, hbB, hb1m, hbpos⟩ := exists_positive_mem_congruent_one m hm B hB hBcop

  have hJunit : toPrincipalIdeal (𝓞 F) F x =
      integralIdealUnit A hA * (integralIdealUnit B hB)⁻¹ := hJ
  have hcalc : toPrincipalIdeal (𝓞 F) F x * integralIdealUnit B hB = integralIdealUnit A hA := by
    rw [hJunit, mul_assoc, inv_mul_cancel, mul_one]
  have hval' : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (x : F) *
      (B : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) =
      (A : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) := by
    have hh := congr_arg Units.val hcalc
    simpa [integralIdealUnit, coe_toPrincipalIdeal, Units.val_mul] using hh

  have hspanb : (Ideal.span {b} : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) =
      FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (b : F) := by
    rw [FractionalIdeal.coeIdeal_span_singleton]
  have hb_le_B : (Ideal.span {b} : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) ≤
      (B : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) :=
    (FractionalIdeal.coeIdeal_le_coeIdeal F).mpr ((Ideal.span_singleton_le_iff_mem (I := B)).mpr hbB)

  have hkey : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) ((x : F) * (b : F)) ≤
      (1 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) := by
    rw [← FractionalIdeal.spanSingleton_mul_spanSingleton]
    calc FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (x : F) *
            FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (b : F)
        = FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (x : F) *
            (Ideal.span {b} : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) := by rw [hspanb]
      _ ≤ FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (x : F) *
            (B : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) := by gcongr
      _ = (A : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) := hval'
      _ ≤ 1 := FractionalIdeal.coeIdeal_le_one
  have hmem : ((x : F) * (b : F)) ∈ (1 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) :=
    FractionalIdeal.spanSingleton_le_iff_mem.mp hkey
  obtain ⟨a, ha⟩ := (FractionalIdeal.mem_one_iff (nonZeroDivisors (𝓞 F))).mp hmem

  have hxF : (x : F) ≠ 0 := Units.ne_zero x
  have hbF : (b : F) ≠ 0 := fun h => hb0 (FaithfulSMul.algebraMap_injective (𝓞 F) F h)
  have ha0 : a ≠ 0 := by
    intro hzero
    have : (x : F) * (b : F) = 0 := by rw [← ha, hzero, map_zero]
    exact mul_ne_zero hxF hbF this

  have hposx : ∀ φ : F →+* ℝ, 0 < φ (x : F) := ray_congruent_pos f hf x hx
  have hapos : ∀ φ : F →+* ℝ, 0 < φ (a : F) := by
    intro φ
    have h1 : (a : F) = (x : F) * (b : F) := ha
    rw [h1, map_mul]
    exact mul_pos (hposx φ) (hbpos φ)

  have hsub : a - b ∈ f := ray_congruent_sub_mem f hf x hx a b ha
  have hb1f : b - 1 ∈ f := hmf hb1m
  have ha1f : a - 1 ∈ f := by
    have heq : a - 1 = (a - b) + (b - 1) := by ring
    rw [heq]
    exact f.add_mem hsub hb1f

  have hspanb_cop : Ideal.span {b} ⊔ m = ⊤ := by
    apply (Ideal.eq_top_iff_one _).mpr
    have hb_in : b ∈ Ideal.span {b} ⊔ m := Submodule.mem_sup_left (Ideal.mem_span_singleton_self b)
    have hb1_in : b - 1 ∈ Ideal.span {b} ⊔ m := Submodule.mem_sup_right hb1m
    have hthis : b - (b - 1) ∈ Ideal.span {b} ⊔ m := sub_mem hb_in hb1_in
    have h1eq : b - (b - 1) = (1 : 𝓞 F) := by ring
    rwa [h1eq] at hthis

  have hspan_a_ne : Ideal.span {a} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp ha0
  have hspan_b_ne : Ideal.span {b} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hb0
  have hcount_a : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 F),
      v ∈ (fullModulus m hm).finitePart.support →
      FractionalIdeal.count F v
        ((Ideal.span {a} : Ideal (𝓞 F)) : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) = 0 := by
    intro v hv
    have hxcount : FractionalIdeal.count F v
        (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (x : F)) = 0 := by
      have h1 := hprime v hv
      rwa [coe_toPrincipalIdeal] at h1
    have hv_ne : (fullModulus m hm).finitePart v ≠ 0 := Finsupp.mem_support_iff.mp hv
    have hdvd_m : v.asIdeal ∣ m := by
      rw [fullModulus_finitePart] at hv_ne
      exact (Associates.count_ne_zero_iff_dvd hm v.irreducible).mp hv_ne
    have hbcount : FractionalIdeal.count F v
        (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (b : F)) = 0 := by
      rw [← hspanb, FractionalIdeal.count_coe F v hspan_b_ne]
      by_contra hne
      have hdvd : v.asIdeal ∣ Ideal.span {b} :=
        (Associates.count_ne_zero_iff_dvd hspan_b_ne v.irreducible).mp (fun h => hne (Nat.cast_eq_zero.mpr h))
      have hb_mem_v : b ∈ v.asIdeal :=
        (Ideal.dvd_iff_le.mp hdvd) (Ideal.mem_span_singleton_self b)
      have hb1_mem_v : b - 1 ∈ v.asIdeal := (Ideal.dvd_iff_le.mp hdvd_m) hb1m
      have h1 : (1 : 𝓞 F) ∈ v.asIdeal := by
        have := sub_mem hb_mem_v hb1_mem_v
        simpa using this
      exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
    have hcoe : ((Ideal.span {a} : Ideal (𝓞 F)) :
        FractionalIdeal (nonZeroDivisors (𝓞 F)) F) =
        FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) ((x : F) * (b : F)) := by
      rw [FractionalIdeal.coeIdeal_span_singleton, ha]
    rw [hcoe, ← FractionalIdeal.spanSingleton_mul_spanSingleton,
      FractionalIdeal.count_mul F v
        ((FractionalIdeal.spanSingleton_ne_zero_iff (S := nonZeroDivisors (𝓞 F))).mpr hxF)
        ((FractionalIdeal.spanSingleton_ne_zero_iff (S := nonZeroDivisors (𝓞 F))).mpr hbF),
      hxcount, hbcount, add_zero]
  have hspana : Ideal.span {a} ⊔ m = ⊤ :=
    sup_eq_top_of_forall_count_zero m hm (Ideal.span {a}) hspan_a_ne hcount_a
  exact ⟨a, b, ha0, hb0, ha, ha1f, hb1f, hapos, hbpos, hspana, hspanb_cop⟩

end DedekindZetaZeroFree.LargeSieve.RayBridge

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Characters.FractionalCharacterExtensionUniqueness
section







noncomputable section

namespace DedekindZetaZeroFree.LargeSieve.RayBridge

open scoped NumberField Classical

variable {F : Type} [Field F] [NumberField F]

 def characterUnit {m : Ideal (𝓞 F)}
    (η : DedekindZetaZeroFree.RayClassCharacter F m)
    (A : Ideal (𝓞 F)) (hA : A ≠ ⊥) (hAcop : A ⊔ m = ⊤) : ℂˣ :=
  Units.mk0 (η A) ((RayOperations.ne_zero_iff η A).mpr ⟨hA, hAcop⟩)

private theorem characterUnit_mul {m : Ideal (𝓞 F)}
    (η : DedekindZetaZeroFree.RayClassCharacter F m)
    (A B : Ideal (𝓞 F)) (hA : A ≠ ⊥) (hB : B ≠ ⊥)
    (hAcop : A ⊔ m = ⊤) (hBcop : B ⊔ m = ⊤)
    (hAB : A * B ≠ ⊥) (hABcop : (A * B) ⊔ m = ⊤) :
    characterUnit η (A * B) hAB hABcop =
      characterUnit η A hA hAcop * characterUnit η B hB hBcop := by
  apply Units.ext
  exact η.map_mul' A B

private theorem character_ratio_well_defined {m : Ideal (𝓞 F)}
    (η : DedekindZetaZeroFree.RayClassCharacter F m)
    (A B C D : Ideal (𝓞 F))
    (hA : A ≠ ⊥) (hB : B ≠ ⊥) (hC : C ≠ ⊥) (hD : D ≠ ⊥)
    (hAcop : A ⊔ m = ⊤) (hBcop : B ⊔ m = ⊤)
    (hCcop : C ⊔ m = ⊤) (hDcop : D ⊔ m = ⊤)
    (h : integralIdealUnit A hA * (integralIdealUnit B hB)⁻¹ =
      integralIdealUnit C hC * (integralIdealUnit D hD)⁻¹) :
    characterUnit η A hA hAcop * (characterUnit η B hB hBcop)⁻¹ =
      characterUnit η C hC hCcop * (characterUnit η D hD hDcop)⁻¹ := by
  have hcross := mul_inv_eq_mul_inv_iff_mul_eq_mul.mp h
  have hideals : A * D = C * B := by
    apply FractionalIdeal.coeIdeal_injective (K := F)
    have hval := congrArg (fun u : ClassFieldTheory.NumberFieldFractionalIdealGroup F =>
      (u : FractionalIdeal (nonZeroDivisors (𝓞 F)) F)) hcross
    simpa only [Units.val_mul, integralIdealUnit, Units.val_mk0,
      FractionalIdeal.coeIdeal_mul] using hval
  apply mul_inv_eq_mul_inv_iff_mul_eq_mul.mpr
  apply Units.ext
  change η A * η D = η C * η B
  rw [← η.map_mul' A D, ← η.map_mul' C B, hideals]

 structure CharacterRatio (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (J : ClassFieldTheory.rayClassPrimeToIdeals (fullModulus m hm)) where
  A : Ideal (𝓞 F)
  B : Ideal (𝓞 F)
  hA : A ≠ ⊥
  hB : B ≠ ⊥
  hAcop : A ⊔ m = ⊤
  hBcop : B ⊔ m = ⊤
  eq_ratio : (J : ClassFieldTheory.NumberFieldFractionalIdealGroup F) =
    integralIdealUnit A hA * (integralIdealUnit B hB)⁻¹

 def chooseCharacterRatio (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (J : ClassFieldTheory.rayClassPrimeToIdeals (fullModulus m hm)) :
    CharacterRatio m hm J := by
  have hex : Nonempty (CharacterRatio m hm J) := by
    obtain ⟨A, B, hA, hB, hAcop, hBcop, h⟩ := exists_integralIdealUnit_ratio m hm J
    exact ⟨⟨A, B, hA, hB, hAcop, hBcop, h⟩⟩
  exact Classical.choice hex

 def fractionalValue (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (η : DedekindZetaZeroFree.RayClassCharacter F m)
    (J : ClassFieldTheory.rayClassPrimeToIdeals (fullModulus m hm)) : ℂˣ :=
  let r := chooseCharacterRatio m hm J
  characterUnit η r.A r.hA r.hAcop * (characterUnit η r.B r.hB r.hBcop)⁻¹

private theorem fractionalValue_ratio (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (η : DedekindZetaZeroFree.RayClassCharacter F m)
    (A B : Ideal (𝓞 F)) (hA : A ≠ ⊥) (hB : B ≠ ⊥)
    (hAcop : A ⊔ m = ⊤) (hBcop : B ⊔ m = ⊤)
    (J : ClassFieldTheory.rayClassPrimeToIdeals (fullModulus m hm))
    (hJ : (J : ClassFieldTheory.NumberFieldFractionalIdealGroup F) =
      integralIdealUnit A hA * (integralIdealUnit B hB)⁻¹) :
    fractionalValue m hm η J =
      characterUnit η A hA hAcop * (characterUnit η B hB hBcop)⁻¹ := by
  let r := chooseCharacterRatio m hm J
  exact character_ratio_well_defined η r.A r.B A B r.hA r.hB hA hB
    r.hAcop r.hBcop hAcop hBcop (r.eq_ratio.symm.trans hJ)

 theorem fractionalValue_one (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (η : DedekindZetaZeroFree.RayClassCharacter F m) :
    fractionalValue m hm η 1 = 1 := by
  apply (fractionalValue_ratio m hm η ⊤ ⊤ top_ne_bot top_ne_bot
    (by simp) (by simp) 1 (by simp)).trans
  exact mul_inv_cancel _

 theorem fractionalValue_mul (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (η : DedekindZetaZeroFree.RayClassCharacter F m)
    (J K : ClassFieldTheory.rayClassPrimeToIdeals (fullModulus m hm)) :
    fractionalValue m hm η (J * K) = fractionalValue m hm η J * fractionalValue m hm η K := by
  let r := chooseCharacterRatio m hm J
  let s := chooseCharacterRatio m hm K
  have h : ((J * K) : ClassFieldTheory.NumberFieldFractionalIdealGroup F) =
      integralIdealUnit (r.A * s.A) (ideal_mul_ne_bot _ _ r.hA s.hA) *
        (integralIdealUnit (r.B * s.B) (ideal_mul_ne_bot _ _ r.hB s.hB))⁻¹ := by
    rw [r.eq_ratio, s.eq_ratio,
      integralIdealUnit_mul _ _ r.hA s.hA,
      integralIdealUnit_mul _ _ r.hB s.hB, mul_inv_rev]
    ac_rfl
  rw [fractionalValue_ratio m hm η (r.A * s.A) (r.B * s.B)
    (ideal_mul_ne_bot _ _ r.hA s.hA) (ideal_mul_ne_bot _ _ r.hB s.hB)
    (ideal_mul_coprime m _ _ r.hAcop s.hAcop)
    (ideal_mul_coprime m _ _ r.hBcop s.hBcop) (J * K) h]
  rw [characterUnit_mul η _ _ r.hA s.hA r.hAcop s.hAcop,
    characterUnit_mul η _ _ r.hB s.hB r.hBcop s.hBcop]
  unfold fractionalValue
  dsimp only
  rw [mul_inv_rev]
  ac_rfl

def fractionalCharacter (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (η : DedekindZetaZeroFree.RayClassCharacter F m) :
    ClassFieldTheory.rayClassPrimeToIdeals (fullModulus m hm) →* ℂˣ where
  toFun := fractionalValue m hm η
  map_one' := fractionalValue_one m hm η
  map_mul' := fractionalValue_mul m hm η

@[simp] theorem fractionalCharacter_apply (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (η : DedekindZetaZeroFree.RayClassCharacter F m)
    (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) (hcop : I ⊔ m = ⊤) :
    (fractionalCharacter m hm η (idealToPrimeTo m hm I hI hcop) : ℂ) = η I := by
  have h := fractionalValue_ratio m hm η I ⊤ hI top_ne_bot hcop (by simp)
    (idealToPrimeTo m hm I hI hcop) (by
      rw [idealToPrimeTo_coe]
      have ht : integralIdealUnit (⊤ : Ideal (𝓞 F)) top_ne_bot = 1 := by
        simpa only [Ideal.one_eq_top] using integralIdealUnit_one (F := F) (by simp)
      rw [ht, inv_one, mul_one])
  change (fractionalValue m hm η (idealToPrimeTo m hm I hI hcop) : ℂ) = η I
  rw [h]
  simp [characterUnit, η.map_top']

theorem fractionalCharacter_apply_ratio (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (η : DedekindZetaZeroFree.RayClassCharacter F m)
    (A B : Ideal (𝓞 F)) (hA : A ≠ ⊥) (hB : B ≠ ⊥)
    (hAcop : A ⊔ m = ⊤) (hBcop : B ⊔ m = ⊤)
    (J : ClassFieldTheory.rayClassPrimeToIdeals (fullModulus m hm))
    (hJ : (J : ClassFieldTheory.NumberFieldFractionalIdealGroup F) =
      integralIdealUnit A hA * (integralIdealUnit B hB)⁻¹) :
    (fractionalCharacter m hm η J : ℂ) = η A / η B := by
  change (fractionalValue m hm η J : ℂ) = η A / η B
  rw [fractionalValue_ratio m hm η A B hA hB hAcop hBcop J hJ]
  simp [characterUnit, div_eq_mul_inv]

theorem fractionalCharacter_unique (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (η : DedekindZetaZeroFree.RayClassCharacter F m)
    (χ : ClassFieldTheory.rayClassPrimeToIdeals (fullModulus m hm) →* ℂˣ)
    (hχ : ∀ (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) (hcop : I ⊔ m = ⊤),
      (χ (idealToPrimeTo m hm I hI hcop) : ℂ) = η I) :
    χ = fractionalCharacter m hm η := by
  ext J
  obtain ⟨A, B, hA, hB, hAcop, hBcop, hJ⟩ := exists_integralIdealUnit_ratio m hm J
  have heq : J = idealToPrimeTo m hm A hA hAcop *
      (idealToPrimeTo m hm B hB hBcop)⁻¹ := by
    apply Subtype.ext
    simpa only [Subgroup.coe_mul, Subgroup.coe_inv, idealToPrimeTo_coe] using hJ
  rw [fractionalCharacter_apply_ratio m hm η A B hA hB hAcop hBcop J hJ]
  rw [heq, map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val,
    hχ A hA hAcop, hχ B hB hBcop]
  rfl

end DedekindZetaZeroFree.LargeSieve.RayBridge

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Characters.PrincipalIdealCharacterValues
section







open scoped NumberField Classical

namespace DedekindZetaZeroFree.LargeSieve

variable {F : Type} [Field F] [NumberField F]

theorem rayCharacter_span_eq_of_residue {m : Ideal (𝓞 F)} (hm : m ≠ ⊥)
    (η : DedekindZetaZeroFree.RayClassCharacter F m) (a b : 𝓞 F)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a - b ∈ m)
    (ha_coprime : Ideal.span {a} ⊔ m = ⊤)
    (ha_pos : ∀ φ : F →+* ℝ, 0 < φ (a : F))
    (hb_pos : ∀ φ : F →+* ℝ, 0 < φ (b : F)) :
    η (Ideal.span {a}) = η (Ideal.span {b}) := by

  have hmem : (1 : 𝓞 F) ∈ Ideal.span {a} ⊔ m := by
    rw [ha_coprime]; exact Submodule.mem_top
  obtain ⟨c, d, hd, hcd⟩ := Ideal.mem_span_singleton_sup.mp hmem
  have hc : a * c - 1 ∈ m := by
    have h1 : a * c - 1 = -d := by linear_combination hcd
    rw [h1]; exact neg_mem hd

  obtain ⟨u, hu_ne, hu_mem, hu_pos⟩ := exists_totallyPositive_residue F m hm c

  have hau : a * u - 1 ∈ m := by
    have h1 : a * u - 1 = a * (u - c) + (a * c - 1) := by ring
    rw [h1]
    exact m.add_mem (m.mul_mem_left a hu_mem) hc
  have hbu : b * u - 1 ∈ m := by
    have h1 : b * u - 1 = (b - a) * u + (a * u - 1) := by ring
    rw [h1]
    exact m.add_mem (m.mul_mem_right u (by simpa using neg_mem hab)) hau

  have hAu : η (Ideal.span {a * u}) = 1 := by
    refine η.map_span' (a * u) (mul_ne_zero ha hu_ne) hau ?_
    intro φ
    have hcoe : ((a * u : 𝓞 F) : F) = (a : F) * (u : F) :=
      map_mul (algebraMap (𝓞 F) F) a u
    rw [hcoe, map_mul]; exact mul_pos (ha_pos φ) (hu_pos φ)
  have hBu : η (Ideal.span {b * u}) = 1 := by
    refine η.map_span' (b * u) (mul_ne_zero hb hu_ne) hbu ?_
    intro φ
    have hcoe : ((b * u : 𝓞 F) : F) = (b : F) * (u : F) :=
      map_mul (algebraMap (𝓞 F) F) b u
    rw [hcoe, map_mul]; exact mul_pos (hb_pos φ) (hu_pos φ)

  have hA : η (Ideal.span {a}) * η (Ideal.span {u}) = 1 := by
    rw [← RayOperations.map_mul, Ideal.span_singleton_mul_span_singleton]
    exact hAu
  have hB : η (Ideal.span {b}) * η (Ideal.span {u}) = 1 := by
    rw [← RayOperations.map_mul, Ideal.span_singleton_mul_span_singleton]
    exact hBu
  rw [eq_inv_of_mul_eq_one_left hA, eq_inv_of_mul_eq_one_left hB]

end DedekindZetaZeroFree.LargeSieve

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Conductors.PrimitiveModulusComparison
section







open scoped NumberField Classical

namespace DedekindZetaZeroFree.LargeSieve

variable {F : Type} [Field F] [NumberField F]

theorem rayCharacter_primitive_modulus_le {m f q : Ideal (𝓞 F)}
    (hm : m ≠ ⊥) (hf : f ≠ ⊥) (hq : q ≠ ⊥)
    (η : DedekindZetaZeroFree.RayClassCharacter F m) (hη : η.IsPrimitive)
    (θ : DedekindZetaZeroFree.RayClassCharacter F f)
    (h : ∀ I : Ideal (𝓞 F), I ≠ ⊥ → I ⊔ (m * f * q) = ⊤ → η I = θ I) :
    f ≤ m := by
  by_contra hfm

  have hlt : m < m ⊔ f := by
    rw [lt_iff_le_not_ge]
    exact ⟨le_sup_left, fun hge => hfm (le_trans le_sup_right hge)⟩

  obtain ⟨α, hα0, hα1, hαpos, hαcop, hηα⟩ := hη (m ⊔ f) hlt

  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hα1

  set b0 : 𝓞 F := α - u with hb0def
  have hb0_eq : b0 = 1 + v := by
    have hα : α = u + v + 1 := by rw [huv]; ring
    rw [hb0def, hα]; ring
  have hb0α : b0 - α ∈ m := by
    have : b0 - α = -u := by rw [hb0def]; ring
    rw [this]; exact neg_mem hu
  have hb0f : b0 - 1 ∈ f := by
    have : b0 - 1 = v := by rw [hb0_eq]; ring
    rw [this]; exact hv

  have key : ∀ {a b : 𝓞 F}, a - b ∈ m → Ideal.span {a} ⊔ m = Ideal.span {b} ⊔ m := by
    intro a b hab
    apply le_antisymm
    · rw [sup_le_iff]
      refine ⟨?_, le_sup_right⟩
      rw [Ideal.span_singleton_le_iff_mem]
      have : a = b + (a - b) := by ring
      rw [this]
      exact Submodule.add_mem_sup (Ideal.mem_span_singleton_self b) hab
    · rw [sup_le_iff]
      refine ⟨?_, le_sup_right⟩
      rw [Ideal.span_singleton_le_iff_mem]
      have : b = a - (a - b) := by ring
      rw [this]
      exact Submodule.sub_mem_sup (Ideal.mem_span_singleton_self a) hab

  have hsup_b0_m : Ideal.span {b0} ⊔ m = ⊤ := by
    rw [key hb0α, hαcop]
  have hsup_b0_f : Ideal.span {b0} ⊔ f = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    have : (1 : 𝓞 F) = b0 - (b0 - 1) := by ring
    rw [this]
    exact Submodule.sub_mem_sup (Ideal.mem_span_singleton_self b0) hb0f
  have hmf : m * f ≠ ⊥ := by
    intro hc
    rcases (Ideal.mul_eq_bot.mp hc) with hc | hc
    · exact hm hc
    · exact hf hc
  have hsup_b0_mf : Ideal.span {b0} ⊔ (m * f) = ⊤ := by
    rw [Ideal.sup_mul_eq_of_coprime_left (I := Ideal.span {b0}) (J := m) (K := f) hsup_b0_m,
      hsup_b0_f]

  obtain ⟨b, hb0, hbb0, hbcop, hbpos⟩ :=
    exists_totallyPositive_coprime_residue F (m * f) q hmf hq b0 hsup_b0_mf
  have hb_α : b - α ∈ m := by
    have : b - α = (b - b0) + (b0 - α) := by ring
    rw [this]
    exact add_mem (Ideal.mul_le_left (I := m) (J := f) hbb0) hb0α
  have hb_1 : b - 1 ∈ f := by
    have : b - 1 = (b - b0) + (b0 - 1) := by ring
    rw [this]
    exact add_mem (Ideal.mul_le_right (I := m) (J := f) hbb0) hb0f

  have hres : η (Ideal.span {α}) = η (Ideal.span {b}) :=
    rayCharacter_span_eq_of_residue hm η α b hα0 hb0 (by
      have : α - b = -(b - α) := by ring
      rw [this]; exact neg_mem hb_α) hαcop hαpos hbpos
  have hspanb_ne : Ideal.span {b} ≠ ⊥ := fun hc => hb0 (Ideal.span_singleton_eq_bot.mp hc)
  have hηb : η (Ideal.span {b}) = θ (Ideal.span {b}) := h _ hspanb_ne hbcop
  have hθb : θ (Ideal.span {b}) = 1 := θ.map_span' b hb0 hb_1 hbpos
  exact hηα (hres.trans (hηb.trans hθb))

end DedekindZetaZeroFree.LargeSieve

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Representatives.CoprimeInverseRepresentatives
section






namespace DedekindZetaZeroFree.LargeSieve

open scoped NumberField Classical

theorem exists_ray_inverse_coprime (F : Type) [Field F] [NumberField F]
    (m q I : Ideal (𝓞 F)) (hm : m ≠ ⊥) (hq : q ≠ ⊥) (hI : I ≠ ⊥)
    (hIm : I ⊔ m = ⊤) :
    ∃ (J : Ideal (𝓞 F)) (a : 𝓞 F),
      J ≠ ⊥ ∧ J ⊔ (m * q) = ⊤ ∧ a ≠ 0 ∧ a - 1 ∈ m ∧
        (∀ φ : F →+* ℝ, 0 < φ (a : F)) ∧ I * J = Ideal.span {a} := by
  classical
  set r : Ideal (𝓞 F) := I * (m * q) with hrdef
  have hr : r ≠ ⊥ := by
    rw [hrdef]; exact mul_ne_zero hI (mul_ne_zero hm hq)
  have hrI : r ≤ I := by
    rw [hrdef]
    calc I * (m * q) ≤ I * ⊤ := Ideal.mul_mono_right le_top
      _ = I := Ideal.mul_top I
  have hrm : r ≤ m := by
    rw [hrdef]; exact le_trans Ideal.mul_le_right Ideal.mul_le_left

  obtain ⟨b0, hb0⟩ := IsDedekindDomain.exists_sup_span_eq hrI hr

  obtain ⟨b, hbne, hbsub, hbpos⟩ := exists_totallyPositive_residue F r hr b0
  have hb0I : b0 ∈ I := by
    rw [← hb0]
    exact (le_sup_right : Ideal.span {b0} ≤ r ⊔ Ideal.span {b0}) (Ideal.mem_span_singleton_self b0)
  have hbI : b ∈ I := by
    have hb' : b - b0 ∈ I := hrI hbsub
    have : b = b0 + (b - b0) := by ring
    rw [this]; exact Ideal.add_mem I hb0I hb'
  have hspanb_le : Ideal.span {b} ≤ I := (Ideal.span_singleton_le_iff_mem I).mpr hbI
  obtain ⟨J0, hJ0⟩ := (Ideal.dvd_iff_le.mpr hspanb_le : I ∣ Ideal.span {b})
  have hJ0ne : J0 ≠ ⊥ := by
    intro h
    rw [h, Ideal.mul_bot] at hJ0
    exact hbne (Ideal.span_singleton_eq_bot.mp hJ0)
  have hsup_br : Ideal.span {b} ⊔ r = I := by
    refine le_antisymm (sup_le hspanb_le hrI) ?_
    rw [← hb0]
    refine sup_le le_sup_right ?_
    rw [Ideal.span_singleton_le_iff_mem]
    have h1 : b ∈ Ideal.span {b} ⊔ r := Submodule.mem_sup_left (Ideal.mem_span_singleton_self b)
    have h2 : b - b0 ∈ Ideal.span {b} ⊔ r := Submodule.mem_sup_right hbsub
    have : b0 = b - (b - b0) := by ring
    rw [this]; exact sub_mem h1 h2
  have hJ0sup : J0 ⊔ (m * q) = ⊤ := by
    have h : I * (J0 ⊔ m * q) = I * ⊤ := by
      rw [Ideal.mul_sup, ← hJ0, ← hrdef, Ideal.mul_top, hsup_br]
    exact mul_left_cancel₀ hI h
  have hspanb_m : Ideal.span {b} ⊔ m = ⊤ := by
    have hle : I ≤ Ideal.span {b} ⊔ m := by
      rw [← hb0]
      refine sup_le ?_ ?_
      · exact le_trans hrm le_sup_right
      · rw [Ideal.span_singleton_le_iff_mem]
        have h1 : b ∈ Ideal.span {b} ⊔ m := Submodule.mem_sup_left (Ideal.mem_span_singleton_self b)
        have h2 : b - b0 ∈ Ideal.span {b} ⊔ m := Submodule.mem_sup_right (hrm hbsub)
        have : b0 = b - (b - b0) := by ring
        rw [this]; exact sub_mem h1 h2
    rw [eq_top_iff]
    calc ⊤ = I ⊔ m := hIm.symm
      _ ≤ (Ideal.span {b} ⊔ m) ⊔ m := sup_le_sup_right hle m
      _ = Ideal.span {b} ⊔ m := by rw [sup_assoc, sup_idem]

  obtain ⟨x, hx, y, hy, hxy⟩ :=
    Ideal.isCoprime_iff_exists.mp (Ideal.isCoprime_iff_sup_eq.mpr hspanb_m)
  obtain ⟨u0, rfl⟩ := Ideal.mem_span_singleton.mp hx
  have hbu0 : b * u0 - 1 ∈ m := by
    have : b * u0 - 1 = -y := by linear_combination hxy
    rw [this]; exact neg_mem hy
  have hspanu0 : Ideal.span {u0} ⊔ m = ⊤ := by
    rw [← Ideal.isCoprime_iff_sup_eq]
    refine Ideal.coprime_of_no_prime_ge ?_
    intro P hle1 hle2 hP
    have hu0P : u0 ∈ P := hle1 (Ideal.mem_span_singleton_self u0)
    have hbu0P : b * u0 ∈ P := Ideal.mul_mem_left P b hu0P
    have hsubP : b * u0 - 1 ∈ P := hle2 hbu0
    have hone : (1 : 𝓞 F) ∈ P := by
      have : b * u0 - (b * u0 - 1) = 1 := by ring
      rw [← this]; exact sub_mem hbu0P hsubP
    exact hP.ne_top (Ideal.eq_top_iff_one P |>.mpr hone)

  obtain ⟨u, hune, husub, husup, hupos⟩ :=
    exists_totallyPositive_coprime_residue F m q hm hq u0 hspanu0
  refine ⟨J0 * Ideal.span {u}, b * u, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact mul_ne_zero hJ0ne (by
      intro h; exact hune (Ideal.span_singleton_eq_bot.mp h))
  · have h1 : IsCoprime J0 (m * q) := Ideal.isCoprime_iff_sup_eq.mpr hJ0sup
    have h2 : IsCoprime (Ideal.span {u}) (m * q) := Ideal.isCoprime_iff_sup_eq.mpr husup
    exact (h1.mul_left h2).sup_eq
  · exact mul_ne_zero hbne hune
  · have h1 : b * u - b * u0 ∈ m := by
      rw [← mul_sub]; exact Ideal.mul_mem_left m b husub
    have : b * u - 1 = (b * u - b * u0) + (b * u0 - 1) := by ring
    rw [this]; exact Ideal.add_mem m h1 hbu0
  · intro φ
    have : ((b * u : 𝓞 F) : F) = (b : F) * (u : F) := by push_cast; ring
    rw [this, map_mul]
    exact mul_pos (hbpos φ) (hupos φ)
  · rw [← mul_assoc, ← hJ0, Ideal.span_singleton_mul_span_singleton]

end DedekindZetaZeroFree.LargeSieve

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Characters.CharacterUniqueness
section







open scoped NumberField Classical

namespace DedekindZetaZeroFree.LargeSieve

variable {F : Type} [Field F] [NumberField F]

theorem rayCharacter_eq_of_eq_away {m q : Ideal (𝓞 F)}
    (hm : m ≠ ⊥) (hq : q ≠ ⊥)
    (η θ : DedekindZetaZeroFree.RayClassCharacter F m)
    (h : ∀ I : Ideal (𝓞 F), I ≠ ⊥ → I ⊔ (m * q) = ⊤ → η I = θ I) :
    ∀ I : Ideal (𝓞 F), η I = θ I := by
  intro I
  by_cases hI : I = ⊥
  · rw [(η.eq_zero_iff' I).mpr (Or.inl hI), (θ.eq_zero_iff' I).mpr (Or.inl hI)]
  by_cases hIm : I ⊔ m = ⊤
  ·
    obtain ⟨J, a, hJ0, hJcop, ha0, ha1, hpos, hIJ⟩ :=
      exists_ray_inverse_coprime F m q I hm hq hI hIm

    have hmq_le : m * q ≤ m := Ideal.mul_le_left
    have hJm : J ⊔ m = ⊤ :=
      le_antisymm le_top
        (le_trans (le_of_eq hJcop.symm) (sup_le_sup_left hmq_le J))
    have hJne : η J ≠ 0 := fun hz =>
      (η.eq_zero_iff' J).mp hz |>.elim hJ0 (fun hc => hc hJm)

    have hJ_eq : η J = θ J := h J hJ0 hJcop
    have hspanη : η (Ideal.span {a}) = 1 := η.map_span' a ha0 ha1 hpos
    have hspanθ : θ (Ideal.span {a}) = 1 := θ.map_span' a ha0 ha1 hpos
    have eη : η I * η J = 1 := by
      rw [← RayOperations.map_mul η I J, hIJ, hspanη]
    have eθ : θ I * θ J = 1 := by
      rw [← RayOperations.map_mul θ I J, hIJ, hspanθ]
    have key : η I * η J = θ I * η J := by
      rw [eη, hJ_eq, eθ]
    exact mul_right_cancel₀ hJne key
  ·
    rw [(η.eq_zero_iff' I).mpr (Or.inr hIm), (θ.eq_zero_iff' I).mpr (Or.inr hIm)]

end DedekindZetaZeroFree.LargeSieve

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Conductors.ProductConductorComparison
section







namespace DedekindZetaZeroFree.LargeSieve.RayComparison

open scoped NumberField Classical
open DedekindZetaZeroFree

variable {F : Type} [Field F] [NumberField F]

theorem away_uniqueness {m q : Ideal (𝓞 F)}
    (hm : m ≠ ⊥) (hq : q ≠ ⊥)
    (η θ : RayClassCharacter F m)
    (hagree : ∀ I : Ideal (𝓞 F), I ≠ ⊥ → I ⊔ (m * q) = ⊤ → η I = θ I) :
    ∀ I : Ideal (𝓞 F), η I = θ I :=
  DedekindZetaZeroFree.LargeSieve.rayCharacter_eq_of_eq_away hm hq η θ hagree

theorem primitive_conductor_dvd {m f q : Ideal (𝓞 F)}
    (hm : m ≠ ⊥) (hf : f ≠ ⊥) (hq : q ≠ ⊥)
    (η : RayClassCharacter F m) (θ : RayClassCharacter F f)
    (hprim : η.IsPrimitive)
    (hagree : ∀ I : Ideal (𝓞 F), I ≠ ⊥ → I ⊔ (m * f * q) = ⊤ → η I = θ I) :
    m ∣ f :=
  Ideal.dvd_iff_le.mpr
    (DedekindZetaZeroFree.LargeSieve.rayCharacter_primitive_modulus_le hm hf hq η hprim θ hagree)

theorem primitive_product_conductor_dvd {m f k q : Ideal (𝓞 F)}
    (hm : m ≠ ⊥) (hf : f ≠ ⊥) (hk : k ≠ ⊥) (hq : q ≠ ⊥)
    (η : RayClassCharacter F m) (θ : RayClassCharacter F f)
    (ξ : RayClassCharacter F k) (hprim : η.IsPrimitive)
    (hagree : ∀ I : Ideal (𝓞 F), I ≠ ⊥ → I ⊔ (m * f * k * q) = ⊤ →
      η I = θ I * ξ I) :
    m ∣ f * k := by
  have hfk : f * k ≠ ⊥ := fun h => (Ideal.mul_eq_bot.mp h).elim hf hk
  refine Ideal.dvd_iff_le.mpr
    (DedekindZetaZeroFree.LargeSieve.rayCharacter_primitive_modulus_le hm hfk hq η hprim
      (DedekindZetaZeroFree.LargeSieve.RayOperations.mul θ ξ) ?_)
  intro I hI hcop
  rw [DedekindZetaZeroFree.LargeSieve.RayOperations.mul_apply]
  refine hagree I hI ?_
  simpa only [mul_assoc] using hcop

end DedekindZetaZeroFree.LargeSieve.RayComparison

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Characters.CharacterLift
section






namespace DedekindZetaZeroFree.LargeSieve.Sieve.Initial

open scoped NumberField Classical
open DedekindZetaZeroFree

variable {F : Type} [Field F] [NumberField F]

noncomputable def liftCharacter {f m : Ideal (𝓞 F)} (hfm : f ∣ m)
    (ψ : RayClassCharacter F f) : RayClassCharacter F m where
  toFun I := if I ⊔ m = ⊤ then ψ I else 0
  map_mul' := fun I J => by
    have hcop : I * J ⊔ m = ⊤ ↔ I ⊔ m = ⊤ ∧ J ⊔ m = ⊤ := by
      constructor
      · intro h
        exact ⟨top_unique (le_trans (le_of_eq h.symm)
            (sup_le_sup_right (Ideal.mul_le_left (I := I) (J := J)) m)),
          top_unique (le_trans (le_of_eq h.symm)
            (sup_le_sup_right (Ideal.mul_le_right (I := I) (J := J)) m))⟩
      · rintro ⟨hI, hJ⟩
        rw [Ideal.mul_sup_eq_of_coprime_left hI, hJ]
    by_cases hI : I ⊔ m = ⊤
    · by_cases hJ : J ⊔ m = ⊤
      · simp only [hcop, hI, hJ, and_self, ↓reduceIte, ψ.map_mul' I J]
      · have hIJ : I * J ⊔ m ≠ ⊤ := by simpa [hcop, hI] using hJ
        simp [hIJ, hI, hJ]
    · have hIJ : I * J ⊔ m ≠ ⊤ := by
        intro h
        exact hI (hcop.mp h).1
      simp [hIJ, hI]
  map_top' := by simp [ψ.map_top']
  eq_zero_iff' := fun I => by
    by_cases hIm : I ⊔ m = ⊤
    · have hIf : I ⊔ f = ⊤ := by
        have hmf : m ≤ f := Ideal.dvd_iff_le.mp hfm
        exact top_unique (le_trans (le_of_eq hIm.symm) (sup_le_sup_left hmf I))
      simp only [hIm, if_pos, not_true_eq_false, or_false]
      simpa [ψ.eq_zero_iff' I, hIf]
    · simp [hIm]
  map_span' := fun α hα hmem hpos => by
    have hcop : Ideal.span {α} ⊔ m = ⊤ := by
      apply (Ideal.eq_top_iff_one _).mpr
      have ha : α ∈ (Ideal.span {α} : Ideal (𝓞 F)) := Ideal.mem_span_singleton_self α
      exact (Submodule.mem_sup.mpr ⟨α, ha, 1 - α, by
        simpa only [neg_sub] using m.neg_mem hmem, by ring⟩)
    simp [hcop, ψ.map_span' α hα (Ideal.dvd_iff_le.mp hfm hmem) hpos]

@[simp] theorem liftCharacter_apply {f m : Ideal (𝓞 F)} (hfm : f ∣ m)
    (ψ : RayClassCharacter F f) (I : Ideal (𝓞 F)) :
    liftCharacter hfm ψ I = if I ⊔ m = ⊤ then ψ I else 0 := rfl

theorem liftCharacter_apply_of_coprime {f m : Ideal (𝓞 F)} (hfm : f ∣ m)
    (ψ : RayClassCharacter F f) (I : Ideal (𝓞 F)) (hIm : I ⊔ m = ⊤) :
    liftCharacter hfm ψ I = ψ I := by
  rw [liftCharacter_apply, if_pos hIm]

@[simp] theorem liftCharacter_apply_bot {f m : Ideal (𝓞 F)} (hfm : f ∣ m)
    (ψ : RayClassCharacter F f) : liftCharacter hfm ψ ⊥ = 0 := by
  rw [liftCharacter_apply, bot_sup_eq]
  by_cases hm : m = ⊤
  · rw [if_pos hm]
    exact (ψ.eq_zero_iff' ⊥).mpr (Or.inl rfl)
  · rw [if_neg hm]

end DedekindZetaZeroFree.LargeSieve.Sieve.Initial

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Moduli.IntegralPrincipalCongruence
section









noncomputable section

namespace DedekindZetaZeroFree.LargeSieve.RayBridge

open scoped NumberField Classical

variable {F : Type*} [Field F] [NumberField F]

open scoped WithZero
open WithZeroMulInt

private lemma loc_maximalIdeal_pow_mem_iff_exp (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    (n : ℕ) (y : v.adicCompletionIntegers F) :
    y ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) ^ n ↔
      Valued.v (y : v.adicCompletion F) ≤ WithZero.exp (-(n : ℤ)) := by
  haveI : IsDiscreteValuationRing (v.adicCompletionIntegers F) := inferInstance
  haveI hw : ((Valued.v : Valuation (v.adicCompletion F) ℤᵐ⁰)).IsRankOneDiscrete := inferInstance
  let O := v.adicCompletionIntegers F
  let ϖ : O := Submodule.IsPrincipal.generator (IsLocalRing.maximalIdeal O)
  have hspan : IsLocalRing.maximalIdeal O = Ideal.span {ϖ} :=
    (Ideal.span_singleton_generator _).symm
  have hunif : Valuation.IsUniformizer (Valued.v : Valuation (v.adicCompletion F) ℤᵐ⁰) ϖ :=
    Valuation.isUniformizer_of_maximalIdeal_eq_span
      (v := (Valued.v : Valuation (v.adicCompletion F) ℤᵐ⁰)) hspan
  have hsurj : Function.Surjective (Valued.v : v.adicCompletion F → ℤᵐ⁰) :=
    IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_surjective F v
  have hirr : Irreducible ϖ := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mpr hspan
  have hval : Valued.v (ϖ : v.adicCompletion F) = WithZero.exp (-1 : ℤ) := by
    rw [Valuation.IsUniformizer.iff.mp hunif,
      Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_surjective
        (v := (Valued.v : Valuation (v.adicCompletion F) ℤᵐ⁰)) hsurj, Units.val_mk0]
  have hvint := IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers.integers F v
  rw [← SetLike.mem_coe,
    Valuation.Integers.maximalIdeal_pow_eq_setOfPred_le_v_algebraMap_pow
      (v := (Valued.v : Valuation (v.adicCompletion F) ℤᵐ⁰)) hvint hirr n]
  simp only [Set.mem_setOf_eq]
  have hval' : (Valued.v : Valuation (v.adicCompletion F) ℤᵐ⁰)
      (algebraMap O (v.adicCompletion F) ϖ) = WithZero.exp (-1 : ℤ) := by
    simpa using hval
  rw [hval']
  have hpow : (WithZero.exp (-1 : ℤ) : ℤᵐ⁰) ^ n = WithZero.exp (-(n : ℤ)) := by
    rw [← WithZero.exp_nsmul, nsmul_eq_mul]
    norm_num
  rw [hpow]
  simp

private lemma loc_valued_algebraMap_eq_intValuation (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    (a : 𝓞 F) :
    Valued.v (algebraMap (𝓞 F) (v.adicCompletionIntegers F) a : v.adicCompletion F) =
      v.intValuation a := by
  have h1 : (algebraMap (𝓞 F) (v.adicCompletionIntegers F) a : v.adicCompletion F) =
      (algebraMap (𝓞 F) F a : v.adicCompletion F) :=
    IsDedekindDomain.HeightOneSpectrum.algebraMap_adicCompletionIntegers_apply (𝓞 F) F v a
  rw [h1, IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v
      (algebraMap (𝓞 F) F a),
    IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap v a]

private lemma loc_local_power_mem_iff
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) (n : ℕ) (a : 𝓞 F) :
    algebraMap (𝓞 F) (v.adicCompletionIntegers F) a ∈
        (IsLocalRing.maximalIdeal (v.adicCompletionIntegers F)) ^ n ↔
      a ∈ v.asIdeal ^ n := by
  rw [loc_maximalIdeal_pow_mem_iff_exp v n, loc_valued_algebraMap_eq_intValuation]
  exact v.intValuation_le_pow_iff_mem a n

theorem integral_isRayCongruent (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (a : 𝓞 F) (ha : a ≠ 0) (ha1 : a - 1 ∈ m)
    (hpos : ∀ φ : F →+* ℝ, 0 < φ (a : F)) :
    ClassFieldTheory.IsRayCongruent (fullModulus m hm)
      (Units.mk0 (a : F) (by exact_mod_cast ha)) := by
  refine ⟨?_, ?_⟩
  · intro v hv
    set n : ℕ := (fullModulus m hm).finitePart v with hn
    have hn_eq : n = (Associates.mk v.asIdeal).count (Associates.mk m).factors :=
      hn.trans (fullModulus_finitePart m hm v)
    have hn_pos : n ≠ 0 := by
      rw [hn]
      exact Finsupp.mem_support_iff.mp hv
    have hle : m ≤ v.asIdeal ^ n := by
      have h1 : m ≤ v.maxPowDividing m := by
        conv_lhs => rw [← Ideal.iInf_maxPowDividing_eq hm]
        exact iInf_le _ v
      rwa [IsDedekindDomain.HeightOneSpectrum.maxPowDividing, ← hn_eq] at h1
    have hmem : a - 1 ∈ v.asIdeal ^ n := hle ha1
    let b : v.adicCompletionIntegers F := algebraMap (𝓞 F) (v.adicCompletionIntegers F) a
    have hb1 : b - 1 ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) ^ n := by
      have h := (loc_local_power_mem_iff v n (a - 1)).mpr hmem
      simpa [b] using h
    have hb1' : b - 1 ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) :=
      Ideal.pow_le_self hn_pos hb1
    have hunit : IsUnit b := by
      rw [← IsLocalRing.notMem_maximalIdeal]
      intro hb
      have h1mem : (1 : v.adicCompletionIntegers F) ∈
          IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) := by
        have h := sub_mem hb hb1'
        rwa [sub_sub_cancel] at h
      exact absurd isUnit_one (mem_nonunits_iff.mp ((IsLocalRing.mem_maximalIdeal 1).mp h1mem))
    refine (ClassFieldTheory.mem_rayLocalHigherUnitGroup_iff v n _).mpr
      ⟨hunit.unit, ?_, ?_⟩
    · apply Units.ext
      rw [Submonoid.val_unitsEquivUnitsType_symm_apply_coe, ClassFieldTheory.finitePlaceUnitEmbedding,
        Units.coe_map, Units.val_mk0, IsUnit.unit_spec,
        IsDedekindDomain.HeightOneSpectrum.algebraMap_adicCompletionIntegers_apply]
      exact (IsScalarTower.algebraMap_apply (𝓞 F) F (v.adicCompletion F) a).symm
    · rw [IsUnit.unit_spec]
      exact hb1
  · intro v _
    simpa using hpos (v.1.embedding_of_isReal v.2)

theorem principal_integral_span (a : 𝓞 F) (ha : a ≠ 0) :
    toPrincipalIdeal (𝓞 F) F (Units.mk0 (a : F) (by exact_mod_cast ha)) =
      integralIdealUnit (Ideal.span {a}) (mt Ideal.span_singleton_eq_bot.mp ha) := by
  apply Units.ext
  rw [coe_toPrincipalIdeal]
  simp only [integralIdealUnit, Units.val_mk0, FractionalIdeal.coeIdeal_span_singleton]

end DedekindZetaZeroFree.LargeSieve.RayBridge

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Characters.CharacterDescentUniqueness
section









noncomputable section

namespace DedekindZetaZeroFree.LargeSieve.RayBridge

open scoped NumberField Classical

variable {F : Type} [Field F] [NumberField F]

def descendedCharacter (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (η : DedekindZetaZeroFree.RayClassCharacter F m) :
    ClassFieldTheory.RayClassGroup (fullModulus m hm) →* ℂˣ := by
  refine QuotientGroup.lift
    (ClassFieldTheory.rayPrincipalIdealSubgroupInPrimeTo (fullModulus m hm))
    (fractionalCharacter m hm η) ?_
  intro J hJ
  change fractionalCharacter m hm η J = 1
  have hmem : (J : ClassFieldTheory.NumberFieldFractionalIdealGroup F) ∈
      ClassFieldTheory.rayPrincipalIdealSubgroup (fullModulus m hm) := hJ
  obtain ⟨x, hx, hxeq⟩ :=
    (ClassFieldTheory.mem_rayPrincipalIdealSubgroup_iff (fullModulus m hm) J).mp hmem
  obtain ⟨a, b, ha, hb, hab, ha1, hb1, hapos, hbpos⟩ :=
    exists_positive_integral_generator m hm x hx
  have hcop : ∀ c : 𝓞 F, c - 1 ∈ m → Ideal.span {c} ⊔ m = ⊤ := by
    intro c hc
    apply (Ideal.eq_top_iff_one _).mpr
    have hc' : c ∈ Ideal.span {c} ⊔ m :=
      Ideal.mem_sup_left (Ideal.subset_span (Set.mem_singleton c))
    have hc1' : c - 1 ∈ Ideal.span {c} ⊔ m := Ideal.mem_sup_right hc
    simpa using (Ideal.span {c} ⊔ m).sub_mem hc' hc1'
  have haI : Ideal.span {a} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp ha
  have hbI : Ideal.span {b} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hb
  have hxratio : x = Units.mk0 (a : F) (by exact_mod_cast ha) *
      (Units.mk0 (b : F) (by exact_mod_cast hb))⁻¹ := by
    apply Units.ext
    change (x : F) = (a : F) * (b : F)⁻¹
    rw [hab, mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hb), mul_one]
  have hratio : (J : ClassFieldTheory.NumberFieldFractionalIdealGroup F) =
      integralIdealUnit (Ideal.span {a}) haI *
        (integralIdealUnit (Ideal.span {b}) hbI)⁻¹ := by
    rw [← hxeq, hxratio, map_mul, map_inv,
      principal_integral_span a ha, principal_integral_span b hb]
  apply Units.ext
  change (fractionalCharacter m hm η J : ℂ) = 1
  rw [fractionalCharacter_apply_ratio m hm η _ _ haI hbI
    (hcop a ha1) (hcop b hb1) J hratio,
    η.map_span' a ha ha1 hapos, η.map_span' b hb hb1 hbpos, one_div, inv_one]

@[simp] theorem descendedCharacter_apply_idealClass
    (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (η : DedekindZetaZeroFree.RayClassCharacter F m)
    (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) (hcop : I ⊔ m = ⊤) :
    (descendedCharacter m hm η (idealClass m hm I hI hcop) : ℂ) = η I := by
  change (fractionalCharacter m hm η (idealToPrimeTo m hm I hI hcop) : ℂ) = η I
  exact fractionalCharacter_apply m hm η I hI hcop

theorem descendedCharacter_unique (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (η : DedekindZetaZeroFree.RayClassCharacter F m)
    (ψ : ClassFieldTheory.RayClassGroup (fullModulus m hm) →* ℂˣ)
    (hψ : ∀ (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) (hcop : I ⊔ m = ⊤),
      (ψ (idealClass m hm I hI hcop) : ℂ) = η I) :
    ψ = descendedCharacter m hm η := by
  apply QuotientGroup.monoidHom_ext
  rw [descendedCharacter, QuotientGroup.lift_comp_mk']
  apply fractionalCharacter_unique m hm η
  intro I hI hcop
  exact hψ I hI hcop

end DedekindZetaZeroFree.LargeSieve.RayBridge

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Representatives.IntegralPrincipalAndPrimeClasses
section








noncomputable section

namespace DedekindZetaZeroFree.LargeSieve.RayBridge

open scoped NumberField Classical

variable {F : Type*} [Field F] [NumberField F]

theorem integral_span_coprime (m : Ideal (𝓞 F)) (a : 𝓞 F)
    (hcong : a - 1 ∈ m) :
    Ideal.span {a} ⊔ m = ⊤ := by
  refine Ideal.eq_top_iff_one _ |>.mpr ?_
  have h1 : a - (a - 1) ∈ Ideal.span {a} ⊔ m :=
    sub_mem (Ideal.mem_sup_left (Ideal.subset_span (Set.mem_singleton a)))
      (Ideal.mem_sup_right hcong)
  simpa using h1

theorem idealClass_integral_principal (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (a : 𝓞 F) (ha : a ≠ 0) (hcong : a - 1 ∈ m)
    (hpos : ∀ φ : F →+* ℝ, 0 < φ (a : F)) :
    idealClass m hm (Ideal.span {a})
      (mt Ideal.span_singleton_eq_bot.mp ha)
      (integral_span_coprime m a hcong) = 1 := by
  have hmem : idealToPrimeTo m hm (Ideal.span {a})
      (mt Ideal.span_singleton_eq_bot.mp ha) (integral_span_coprime m a hcong) ∈
      ClassFieldTheory.rayPrincipalIdealSubgroupInPrimeTo (fullModulus m hm) := by
    rw [ClassFieldTheory.rayPrincipalIdealSubgroupInPrimeTo, Subgroup.mem_comap]
    change integralIdealUnit (Ideal.span {a}) (mt Ideal.span_singleton_eq_bot.mp ha) ∈
      ClassFieldTheory.rayPrincipalIdealSubgroup (fullModulus m hm)
    rw [← principal_integral_span a ha]
    exact Subgroup.subset_closure
      ⟨_, integral_isRayCongruent m hm a ha hcong hpos, rfl⟩
  unfold idealClass
  rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  exact hmem

theorem prime_not_mem_fullModulus_support (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (p : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    (hcop : p.asIdeal ⊔ m = ⊤) :
    p ∉ (fullModulus m hm).finitePart.support := by
  intro hp
  rw [Finsupp.mem_support_iff, fullModulus_finitePart] at hp
  rw [Associates.count_ne_zero_iff_dvd hm p.irreducible] at hp
  have hle : m ≤ p.asIdeal := Ideal.dvd_iff_le.mp hp
  have hsup : p.asIdeal ⊔ m = p.asIdeal := sup_eq_left.mpr hle
  exact p.isPrime.ne_top (hsup ▸ hcop)

theorem idealClass_prime (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (p : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    (hcop : p.asIdeal ⊔ m = ⊤) :
    idealClass m hm p.asIdeal p.ne_bot hcop =
      ClassFieldTheory.rayClassOfFinitePrime (fullModulus m hm) p
        (prime_not_mem_fullModulus_support m hm p hcop) := by
  unfold idealClass ClassFieldTheory.rayClassOfFinitePrime
  congr 1

end DedekindZetaZeroFree.LargeSieve.RayBridge

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Moduli.ModulusReductionKernel
section









noncomputable section

namespace DedekindZetaZeroFree.LargeSieve.RayBridge

open scoped NumberField Classical

variable {F : Type*} [Field F] [NumberField F]

private lemma rayPrimeToIdeals_antitone' {m n : ClassFieldTheory.RayClassModulus F}
    (hmn : m ≤ n) :
    ClassFieldTheory.rayClassPrimeToIdeals n ≤ ClassFieldTheory.rayClassPrimeToIdeals m := by
  intro I hI v hv
  exact hI v (Finsupp.support_mono hmn.1 hv)

private lemma modulusReduction_mk'_apply (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (f : Ideal (𝓞 F)) (hf : f ≠ ⊥) (hmf : m ≤ f)
    (J : ClassFieldTheory.rayClassPrimeToIdeals (fullModulus m hm)) :
    modulusReduction m hm f hf hmf
      (QuotientGroup.mk' (ClassFieldTheory.rayPrincipalIdealSubgroupInPrimeTo
        (fullModulus m hm)) J) =
      QuotientGroup.mk' (ClassFieldTheory.rayPrincipalIdealSubgroupInPrimeTo
        (fullModulus f hf))
      (⟨(J : ClassFieldTheory.NumberFieldFractionalIdealGroup F),
        rayPrimeToIdeals_antitone' (fullModulus_le_of_le m hm f hf hmf) J.2⟩) := by
  simp only [modulusReduction, ClassFieldTheory.rayClassIdealModulusProjection,
    QuotientGroup.map_mk']
  refine congrArg _ (Subtype.ext ?_)
  exact Subgroup.coe_inclusion _ J

theorem modulusReduction_kernel (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (f : Ideal (𝓞 F)) (hf : f ≠ ⊥) (hmf : m ≤ f)
    (c : ClassFieldTheory.RayClassGroup (fullModulus m hm))
    (hc : modulusReduction m hm f hf hmf c = 1) :
    ∃ (a b : 𝓞 F) (ha : a ≠ 0) (hb : b ≠ 0)
      (hca : Ideal.span {a} ⊔ m = ⊤) (hcb : Ideal.span {b} ⊔ m = ⊤),
      a - 1 ∈ f ∧ b - 1 ∈ f ∧
      (∀ φ : F →+* ℝ, 0 < φ (a : F)) ∧
      (∀ φ : F →+* ℝ, 0 < φ (b : F)) ∧
      c = idealClass m hm (Ideal.span {a})
          (mt Ideal.span_singleton_eq_bot.mp ha) hca *
        (idealClass m hm (Ideal.span {b})
          (mt Ideal.span_singleton_eq_bot.mp hb) hcb)⁻¹ := by
  classical

  obtain ⟨J, hJ⟩ := QuotientGroup.mk'_surjective
    (ClassFieldTheory.rayPrincipalIdealSubgroupInPrimeTo (fullModulus m hm)) c
  have hc' : modulusReduction m hm f hf hmf
      (QuotientGroup.mk' (ClassFieldTheory.rayPrincipalIdealSubgroupInPrimeTo
        (fullModulus m hm)) J) = 1 := by rw [hJ]; exact hc
  rw [modulusReduction_mk'_apply m hm f hf hmf J] at hc'

  have hkey2 : (J : ClassFieldTheory.NumberFieldFractionalIdealGroup F) ∈
      ClassFieldTheory.rayPrincipalIdealSubgroup (fullModulus f hf) := by
    have hmem : (⟨(J : ClassFieldTheory.NumberFieldFractionalIdealGroup F),
        rayPrimeToIdeals_antitone' (fullModulus_le_of_le m hm f hf hmf) J.2⟩ :
        ClassFieldTheory.rayClassPrimeToIdeals (fullModulus f hf)) ∈
        ClassFieldTheory.rayPrincipalIdealSubgroupInPrimeTo (fullModulus f hf) := by
      rw [← QuotientGroup.eq_one_iff]
      exact hc'
    exact hmem
  rw [ClassFieldTheory.mem_rayPrincipalIdealSubgroup_iff] at hkey2
  obtain ⟨x, hx, hxJ⟩ := hkey2

  have hprime : toPrincipalIdeal (𝓞 F) F x ∈
      ClassFieldTheory.rayClassPrimeToIdeals (fullModulus m hm) := by
    rw [hxJ]; exact J.2
  obtain ⟨a, b, ha, hb, hab, ha1, hb1, hposa, hposb, hcam, hcbm⟩ :=
    exists_mixed_integral_generator m f hm hf hmf x hx hprime
  refine ⟨a, b, ha, hb, hcam, hcbm, ha1, hb1, hposa, hposb, ?_⟩
  have hxa : Units.mk0 (a : F) (by exact_mod_cast ha) =
      x * Units.mk0 (b : F) (by exact_mod_cast hb) := by
    apply Units.ext
    simp only [Units.val_mk0, Units.val_mul]
    exact hab
  have hunit : integralIdealUnit (Ideal.span {a})
        (mt Ideal.span_singleton_eq_bot.mp ha) =
      (J : ClassFieldTheory.NumberFieldFractionalIdealGroup F) *
        integralIdealUnit (Ideal.span {b}) (mt Ideal.span_singleton_eq_bot.mp hb) := by
    rw [← principal_integral_span a ha, hxa, map_mul, principal_integral_span b hb, hxJ]
  have hrep : idealClass m hm (Ideal.span {a})
        (mt Ideal.span_singleton_eq_bot.mp ha) hcam =
      c * idealClass m hm (Ideal.span {b})
        (mt Ideal.span_singleton_eq_bot.mp hb) hcbm := by
    have helem : idealToPrimeTo m hm (Ideal.span {a})
          (mt Ideal.span_singleton_eq_bot.mp ha) hcam =
        J * idealToPrimeTo m hm (Ideal.span {b})
          (mt Ideal.span_singleton_eq_bot.mp hb) hcbm := by
      apply Subtype.ext
      simpa only [Subgroup.coe_mul, idealToPrimeTo_coe] using hunit
    rw [idealClass, idealClass, helem, map_mul, hJ]
  rw [hrep]
  group

end DedekindZetaZeroFree.LargeSieve.RayBridge

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Characters.CharacterFiniteOrder
section






namespace DedekindZetaZeroFree.LargeSieve.RayOperations

open scoped NumberField Classical
open DedekindZetaZeroFree

variable {F : Type} [Field F] [NumberField F]

theorem exists_pow_eq_one {m : Ideal (𝓞 F)} (η : RayClassCharacter F m)
    (hm : m ≠ ⊥) {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) (hcop : I ⊔ m = ⊤) :
    ∃ k : ℕ, 0 < k ∧ (η I) ^ k = 1 := by
  haveI : Finite (ClassFieldTheory.RayClassGroup (RayBridge.fullModulus m hm)) :=
    ClassFieldTheory.rayClassGroup_finite F (RayBridge.fullModulus m hm)
  obtain ⟨k, hkpos, hk⟩ :=
    (isOfFinOrder_of_finite (RayBridge.idealClass m hm I hI hcop)).exists_pow_eq_one
  refine ⟨k, hkpos, ?_⟩
  have h1 : (RayBridge.descendedCharacter m hm η
      (RayBridge.idealClass m hm I hI hcop)) ^ k = 1 := by
    rw [← map_pow, hk, map_one]
  have h2 : ((RayBridge.descendedCharacter m hm η
      (RayBridge.idealClass m hm I hI hcop) : ℂ)) ^ k = 1 := by
    have hc := congrArg (fun u : ℂˣ => (u : ℂ)) h1
    simpa using hc
  rw [← RayBridge.descendedCharacter_apply_idealClass m hm η I hI hcop]
  exact h2

theorem norm_eq_one {m : Ideal (𝓞 F)} (η : RayClassCharacter F m)
    {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) (hcop : I ⊔ m = ⊤) : ‖η I‖ = 1 := by
  by_cases hm : m = ⊥
  · subst hm
    have hItop : I = ⊤ := by simpa using hcop
    rw [hItop, map_top, norm_one]
  · obtain ⟨k, hkpos, hk⟩ := exists_pow_eq_one η hm hI hcop
    exact Complex.norm_eq_one_of_pow_eq_one hk hkpos.ne'

theorem norm_le_one {m : Ideal (𝓞 F)} (η : RayClassCharacter F m)
    (I : Ideal (𝓞 F)) : ‖η I‖ ≤ 1 := by
  rcases eq_or_ne (η I) 0 with h | h
  · rw [h, norm_zero]; norm_num
  · obtain ⟨hI, hcop⟩ := (ne_zero_iff η I).mp h
    rw [norm_eq_one η hI hcop]

end DedekindZetaZeroFree.LargeSieve.RayOperations

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Characters.QuadraticCharacterDescent
section






noncomputable section

namespace DedekindZetaZeroFree.LargeSieve.RayBridge

open scoped NumberField

variable {F : Type} [Field F] [NumberField F]

theorem descendedCharacter_square (f : Ideal (𝓞 F)) (hf : f ≠ ⊥)
    (η : DedekindZetaZeroFree.RayClassCharacter F f)
    (hq : ∀ I : Ideal (𝓞 F), η I ^ 3 = η I) :
    ∀ x : ClassFieldTheory.RayClassGroup (fullModulus f hf),
      (descendedCharacter f hf η) x ^ 2 = 1 := by

  let ψ := descendedCharacter f hf η
  have hpow : ψ ^ 3 = ψ := by
    have huniq := descendedCharacter_unique f hf η (ψ ^ 3) (by
      intro I hI hcop
      have hx : ((ψ (idealClass f hf I hI hcop)) : ℂ) = η I := by
        simp [ψ]
      rw [MonoidHom.pow_apply, Units.val_pow_eq_pow_val, hx, hq I])
    rw [huniq]
  intro x
  have hx : (ψ x) ^ 3 = ψ x := by
    have := DFunLike.congr_fun hpow x
    rwa [MonoidHom.pow_apply] at this
  have hcancel : (ψ x) ^ 2 * ψ x = 1 * ψ x := by
    rw [one_mul, ← pow_succ]
    exact hx
  exact mul_right_cancel hcancel

theorem descendedCharacter_ne_one (f : Ideal (𝓞 F)) (hf : f ≠ ⊥)
    (η : DedekindZetaZeroFree.RayClassCharacter F f)
    (hn : ¬η.IsPrincipal) :
    descendedCharacter f hf η ≠ 1 := by
  intro h
  apply hn
  intro I hI hcop
  have hx := descendedCharacter_apply_idealClass f hf η I hI hcop
  rw [h] at hx
  simpa using hx.symm

end DedekindZetaZeroFree.LargeSieve.RayBridge

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Representatives.FinitePrimeClassCompatibility
section






noncomputable section

namespace DedekindZetaZeroFree.LargeSieve.RayBridge

open scoped NumberField Classical

variable {F : Type} [Field F] [NumberField F]

theorem prime_not_mem_fullModulus_support_iff
    (f : Ideal (𝓞 F)) (hf : f ≠ ⊥)
    (p : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) :
    p ∉ (fullModulus f hf).finitePart.support ↔ p.asIdeal ⊔ f = ⊤ := by
  rw [Finsupp.mem_support_iff, fullModulus_finitePart,
    Associates.count_ne_zero_iff_dvd hf p.irreducible, Ideal.dvd_iff_le]
  constructor
  · intro h
    apply (Ideal.isMaximal_def.mp (p.isPrime.isMaximal p.ne_bot)).lt_iff.mp
    exact lt_of_le_of_ne le_sup_left (fun he => h (he ▸ le_sup_right))
  · intro h hle
    have ht : (⊤ : Ideal (𝓞 F)) ≤ p.asIdeal := by
      rw [← h]
      exact sup_le le_rfl hle
    exact p.isPrime.ne_top (top_le_iff.mp ht)

theorem idealClass_eq_rayClassOfFinitePrime
    (f : Ideal (𝓞 F)) (hf : f ≠ ⊥)
    (p : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    (hp : p.asIdeal ⊔ f = ⊤) :
    idealClass f hf p.asIdeal p.ne_bot hp =
      ClassFieldTheory.rayClassOfFinitePrime (fullModulus f hf) p
        ((prime_not_mem_fullModulus_support_iff f hf p).2 hp) := by
  unfold idealClass ClassFieldTheory.rayClassOfFinitePrime
  congr 1

@[simp] theorem descendedCharacter_apply_finitePrime
    (f : Ideal (𝓞 F)) (hf : f ≠ ⊥)
    (η : DedekindZetaZeroFree.RayClassCharacter F f)
    (p : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    (hp : p.asIdeal ⊔ f = ⊤) :
    (descendedCharacter f hf η
      (ClassFieldTheory.rayClassOfFinitePrime (fullModulus f hf) p
        ((prime_not_mem_fullModulus_support_iff f hf p).2 hp)) : ℂ) =
      η p.asIdeal := by
  rw [← idealClass_eq_rayClassOfFinitePrime f hf p hp]
  exact descendedCharacter_apply_idealClass f hf η p.asIdeal p.ne_bot hp

end DedekindZetaZeroFree.LargeSieve.RayBridge

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Characters.IdealCharacterFromGroup
section






noncomputable section

namespace DedekindZetaZeroFree.LargeSieve.RayBridge

open scoped NumberField Classical

variable {F : Type} [Field F] [NumberField F]

def characterFromRayGroup (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (ψ : ClassFieldTheory.RayClassGroup (fullModulus m hm) →* ℂˣ) :
    DedekindZetaZeroFree.RayClassCharacter F m where
  toFun I := if hI : I = ⊥ then 0
    else if hcop : I ⊔ m = ⊤ then
      (ψ (idealClass m hm I hI hcop) : ℂ)
    else 0
  map_mul' := by
    intro I J
    by_cases hI : I = ⊥
    · subst hI
      rw [Ideal.bot_mul]
      simp
    by_cases hJ : J = ⊥
    · subst hJ
      rw [Ideal.mul_bot]
      simp
    have hIJ : I * J ≠ ⊥ := ideal_mul_ne_bot I J hI hJ
    by_cases hIJm : (I * J) ⊔ m = ⊤
    · have hIm : I ⊔ m = ⊤ := by
        by_contra h
        have hle : (I * J) ⊔ m ≤ I ⊔ m :=
          sup_le (Ideal.mul_le_left.trans le_sup_left) le_sup_right
        rw [hIJm] at hle
        exact h (top_le_iff.mp hle)
      have hJm : J ⊔ m = ⊤ := by
        by_contra h
        have hle : (I * J) ⊔ m ≤ J ⊔ m :=
          sup_le (Ideal.mul_le_right.trans le_sup_left) le_sup_right
        rw [hIJm] at hle
        exact h (top_le_iff.mp hle)
      rw [dif_neg hIJ, dif_pos hIJm, dif_neg hI, dif_pos hIm, dif_neg hJ, dif_pos hJm,
        idealClass_mul m hm I J hI hJ hIm hJm hIJ hIJm, map_mul]
      exact Units.val_mul _ _
    · rw [dif_neg hIJ, dif_neg hIJm]
      by_cases hIm : I ⊔ m = ⊤
      · rw [dif_neg hI, dif_pos hIm, dif_neg hJ]
        have hJm : J ⊔ m ≠ ⊤ := fun h => hIJm (ideal_mul_coprime m I J hIm h)
        rw [dif_neg hJm]
        simp
      · rw [dif_neg hI, dif_neg hIm]
        simp
  map_top' := by
    show (if h : (⊤ : Ideal (𝓞 F)) = ⊥ then 0
      else if hcop : ⊤ ⊔ m = ⊤ then (ψ (idealClass m hm ⊤ h hcop) : ℂ) else 0) = 1
    rw [dif_neg (top_ne_bot), dif_pos (by simp)]
    rw [idealClass_top]
    simp
  eq_zero_iff' := by
    intro I
    by_cases hI : I = ⊥
    · subst hI
      simp
    · by_cases hcop : I ⊔ m = ⊤
      · rw [dif_neg hI, dif_pos hcop]
        constructor
        · intro h
          exact absurd h (Units.ne_zero (ψ (idealClass m hm I hI hcop)))
        · intro h
          rcases h with h | h
          · exact absurd h hI
          · exact absurd hcop h
      · rw [dif_neg hI, dif_neg hcop]
        simp [hI, hcop]
  map_span' := by
    intro α hα hcong hpos
    have hne : Ideal.span {α} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hα
    have hcop : Ideal.span {α} ⊔ m = ⊤ := integral_span_coprime m α hcong
    rw [dif_neg hne, dif_pos hcop]
    rw [idealClass_integral_principal m hm α hα hcong hpos]
    simp

theorem characterFromRayGroup_apply (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (ψ : ClassFieldTheory.RayClassGroup (fullModulus m hm) →* ℂˣ)
    (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) (hcop : I ⊔ m = ⊤) :
    (characterFromRayGroup m hm ψ) I =
      (ψ (idealClass m hm I hI hcop) : ℂ) := by
  show (if hI' : I = ⊥ then 0
    else if hcop' : I ⊔ m = ⊤ then (ψ (idealClass m hm I hI' hcop') : ℂ) else 0) = _
  rw [dif_neg hI, dif_pos hcop]

end DedekindZetaZeroFree.LargeSieve.RayBridge

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Conductors.CharacterModulusDescent
section








namespace DedekindZetaZeroFree.LargeSieve

open scoped NumberField Classical

theorem initial_ray_one_step_descent
    (F : Type) [Field F] [NumberField F]
    (m f : Ideal (𝓞 F)) (hm : m ≠ ⊥) (hf : f ≠ ⊥) (hmf : m ≤ f)
    (η : DedekindZetaZeroFree.RayClassCharacter F m)
    (htriv : ∀ a : 𝓞 F, a ≠ 0 → a - 1 ∈ f →
      (∀ φ : F →+* ℝ, 0 < φ (a : F)) →
      Ideal.span {a} ⊔ m = ⊤ → η (Ideal.span {a}) = 1) :
    ∃ θ : DedekindZetaZeroFree.RayClassCharacter F f,
      ∀ I : Ideal (𝓞 F), η I = if I = ⊥ ∨ I ⊔ m ≠ ⊤ then 0 else θ I := by
  classical
  let χ : ClassFieldTheory.RayClassGroup (RayBridge.fullModulus m hm) →* ℂˣ :=
    RayBridge.descendedCharacter m hm η
  have hker : (RayBridge.modulusReduction m hm f hf hmf).ker ≤ χ.ker := by
    intro c hc
    rw [MonoidHom.mem_ker] at hc ⊢
    obtain ⟨a, b, ha, hb, hca, hcb, haf, hbf, hpa, hpb, hc_eq⟩ :=
      RayBridge.modulusReduction_kernel m hm f hf hmf c hc
    rw [hc_eq, map_mul, map_inv]
    have h1 : (χ (RayBridge.idealClass m hm (Ideal.span {a})
        (mt Ideal.span_singleton_eq_bot.mp ha) hca) : ℂ) = 1 := by
      rw [RayBridge.descendedCharacter_apply_idealClass m hm η (Ideal.span {a})
        (mt Ideal.span_singleton_eq_bot.mp ha) hca, htriv a ha haf hpa hca]
    have h2 : (χ (RayBridge.idealClass m hm (Ideal.span {b})
        (mt Ideal.span_singleton_eq_bot.mp hb) hcb) : ℂ) = 1 := by
      rw [RayBridge.descendedCharacter_apply_idealClass m hm η (Ideal.span {b})
        (mt Ideal.span_singleton_eq_bot.mp hb) hcb, htriv b hb hbf hpb hcb]
    apply Units.ext
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_one]
    rw [h1, h2]
    simp
  have hsurj : Function.Surjective (RayBridge.modulusReduction m hm f hf hmf) :=
    RayBridge.modulusReduction_surjective m hm f hf hmf
  let χf : ClassFieldTheory.RayClassGroup (RayBridge.fullModulus f hf) →* ℂˣ :=
    (RayBridge.modulusReduction m hm f hf hmf).liftOfSurjective hsurj ⟨χ, hker⟩
  have hχf : ∀ x : ClassFieldTheory.RayClassGroup (RayBridge.fullModulus m hm),
      χf (RayBridge.modulusReduction m hm f hf hmf x) = χ x := by
    intro x
    exact MonoidHom.liftOfRightInverse_comp_apply
      (RayBridge.modulusReduction m hm f hf hmf) (Function.surjInv hsurj)
      (Function.rightInverse_surjInv hsurj) ⟨χ, hker⟩ x
  refine ⟨RayBridge.characterFromRayGroup f hf χf, ?_⟩
  intro I
  by_cases hbad : I = ⊥ ∨ I ⊔ m ≠ ⊤
  · rw [if_pos hbad]
    exact (η.eq_zero_iff' I).mpr hbad
  · rw [if_neg hbad]
    push Not at hbad
    obtain ⟨hI, hcop⟩ := hbad
    have hcopf : I ⊔ f = ⊤ :=
      top_unique (le_trans (le_of_eq hcop.symm) (sup_le_sup_left hmf I))
    have hθ : (RayBridge.characterFromRayGroup f hf χf) I =
        (χf (RayBridge.idealClass f hf I hI hcopf) : ℂ) :=
      RayBridge.characterFromRayGroup_apply f hf χf I hI hcopf
    have hred : RayBridge.modulusReduction m hm f hf hmf
          (RayBridge.idealClass m hm I hI hcop) =
        RayBridge.idealClass f hf I hI hcopf := by
      rw [RayBridge.modulusReduction_apply_idealClass m hm f hf hmf I hI hcop]
    have hχI : (χf (RayBridge.idealClass f hf I hI hcopf) : ℂ) = η I := by
      rw [← hred, hχf]
      exact RayBridge.descendedCharacter_apply_idealClass m hm η I hI hcop
    rw [hθ, hχI]

end DedekindZetaZeroFree.LargeSieve

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Characters.InductionAndPrincipality
section







namespace DedekindZetaZeroFree.LargeSieve

open scoped NumberField Classical

theorem initial_ray_principal_descent_equiv {F : Type} [Field F] [NumberField F]
    {m f : Ideal (𝓞 F)} (hm : m ≠ ⊥) (hf : f ≠ ⊥) (hfm : f ∣ m)
    (η : DedekindZetaZeroFree.RayClassCharacter F m)
    (θ : DedekindZetaZeroFree.RayClassCharacter F f)
    (hind : ∀ I : Ideal (𝓞 F),
      η I = if I = ⊥ ∨ I ⊔ m ≠ ⊤ then 0 else θ I) :
    η.IsPrincipal ↔ θ.IsPrincipal := by

  have hmf : m ≤ f := Ideal.dvd_iff_le.mp hfm

  have hηθ : ∀ I : Ideal (𝓞 F), I ≠ ⊥ → I ⊔ m = ⊤ → η I = θ I := by
    intro I hI hIcop
    have hcond : ¬ (I = ⊥ ∨ I ⊔ m ≠ ⊤) := by
      rintro (h | h)
      · exact hI h
      · exact h hIcop
    rw [hind I]
    simp only [hcond, ↓reduceIte]
  constructor
  ·
    intro hη

    let ε : DedekindZetaZeroFree.RayClassCharacter F f :=
      RayBridge.characterFromRayGroup f hf
        (1 : ClassFieldTheory.RayClassGroup (RayBridge.fullModulus f hf) →* ℂˣ)
    have hεprincipal : ε.IsPrincipal := by
      intro I hI hIf
      rw [RayBridge.characterFromRayGroup_apply f hf _ I hI hIf]
      simp

    have hθε : ∀ I : Ideal (𝓞 F), θ I = ε I :=
      RayComparison.away_uniqueness hf hm θ ε (by
        intro I hI hIfm
        have hIf : I ⊔ f = ⊤ :=
          top_unique (le_trans (le_of_eq hIfm.symm) (sup_le_sup_left Ideal.mul_le_left I))
        have hIm : I ⊔ m = ⊤ :=
          top_unique (le_trans (le_of_eq hIfm.symm) (sup_le_sup_left Ideal.mul_le_right I))
        have h1 : θ I = 1 := by rw [← hηθ I hI hIm, hη I hI hIm]
        exact h1.trans (hεprincipal I hI hIf).symm)
    intro I hI hIf
    rw [hθε I, hεprincipal I hI hIf]
  ·
    intro hθ I hI hIm
    have hIf : I ⊔ f = ⊤ :=
      top_unique (le_trans (le_of_eq hIm.symm) (sup_le_sup_left hmf I))
    rw [hηθ I hI hIm]
    exact hθ I hI hIf

end DedekindZetaZeroFree.LargeSieve

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Ideals.BoundedNormFinsets
section






namespace DedekindZetaZeroFree.LargeSieve

open scoped NumberField Classical

theorem finite_ideals_absNorm_le (F : Type*) [Field F] [NumberField F] (X : ℝ) :
    {I : Ideal (𝓞 F) | (Ideal.absNorm I : ℝ) ≤ X}.Finite := by
  rcases lt_or_ge X 0 with hX | hX
  · refine Set.finite_empty.subset ?_
    rintro I hI
    exact absurd (le_trans (Nat.cast_nonneg (Ideal.absNorm I)) hI) (not_le.mpr hX)
  · refine (Ideal.finite_setOfPred_absNorm_le ⌊X⌋₊).subset ?_
    rintro I hI
    exact (Nat.le_floor_iff hX).mpr hI

noncomputable def boundedNormIdeals (F : Type*) [Field F] [NumberField F] (X : ℝ) :
    Finset (Ideal (𝓞 F)) :=
  (finite_ideals_absNorm_le F X).toFinset

@[simp]
theorem mem_boundedNormIdeals {F : Type*} [Field F] [NumberField F]
    {X : ℝ} {I : Ideal (𝓞 F)} :
    I ∈ boundedNormIdeals F X ↔ (Ideal.absNorm I : ℝ) ≤ X := by
  rw [boundedNormIdeals, Set.Finite.mem_toFinset]
  rfl

theorem boundedNormIdeals_mono (F : Type*) [Field F] [NumberField F]
    {X Y : ℝ} (hXY : X ≤ Y) :
    boundedNormIdeals F X ⊆ boundedNormIdeals F Y := by
  intro I hI
  rw [mem_boundedNormIdeals] at hI ⊢
  exact le_trans hI hXY

@[simp]
theorem boundedNormIdeals_eq_empty_of_neg (F : Type*) [Field F] [NumberField F]
    {X : ℝ} (hX : X < 0) : boundedNormIdeals F X = ∅ := by
  ext I
  simp only [mem_boundedNormIdeals, Finset.notMem_empty, iff_false, not_le]
  exact lt_of_lt_of_le hX (Nat.cast_nonneg (Ideal.absNorm I))

@[simp]
theorem boundedNormIdeals_eq_singleton_bot (F : Type*) [Field F] [NumberField F]
    {X : ℝ} (hX0 : 0 ≤ X) (hX1 : X < 1) : boundedNormIdeals F X = {⊥} := by
  ext I
  rw [mem_boundedNormIdeals, Finset.mem_singleton]
  constructor
  · intro hI
    have h0 : Ideal.absNorm I = 0 := by
      by_contra h
      have h1 : (1 : ℝ) ≤ (Ideal.absNorm I : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
      linarith
    exact Ideal.absNorm_eq_zero_iff.mp h0
  · rintro rfl
    simpa using hX0

@[simp]
theorem boundedNormIdeals_one (F : Type*) [Field F] [NumberField F] :
    boundedNormIdeals F 1 = {⊥, ⊤} := by
  ext I
  rw [mem_boundedNormIdeals, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hI
    have h1 : Ideal.absNorm I ≤ 1 := by exact_mod_cast hI
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with h | h
    · exact Or.inl (Ideal.absNorm_eq_zero_iff.mp h)
    · exact Or.inr (Ideal.absNorm_eq_one_iff.mp h)
  · rintro (rfl | rfl) <;> simp

end DedekindZetaZeroFree.LargeSieve

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Ideals.LinearCountingBound
section






namespace DedekindZetaZeroFree.LargeSieve

open scoped NumberField Classical

private theorem card_boundedNormIdeals_eq_natCard (F : Type*) [Field F] [NumberField F] (X : ℝ) :
    Nat.card {I : Ideal (𝓞 F) // (Ideal.absNorm I : ℝ) ≤ X} = (boundedNormIdeals F X).card := by
  change Nat.card (setOf (fun I : Ideal (𝓞 F) => (Ideal.absNorm I : ℝ) ≤ X)) =
    (boundedNormIdeals F X).card
  have h := Set.ncard_eq_toFinset_card
    (setOf (fun I : Ideal (𝓞 F) => (Ideal.absNorm I : ℝ) ≤ X)) (finite_ideals_absNorm_le F X)
  rw [Nat.card_coe_set_eq, h]
  rfl

theorem exists_ideal_count_bound_finset (F : Type*) [Field F] [NumberField F] :
    ∃ C : ℝ, 1 ≤ C ∧
      (∀ X : ℝ, 1 ≤ X → ((boundedNormIdeals F X).card : ℝ) ≤ C * X) ∧
      (∀ X : ℝ, 1 ≤ X → ∀ s : Finset (Ideal (𝓞 F)),
        (∀ I ∈ s, (Ideal.absNorm I : ℝ) ≤ X) → (s.card : ℝ) ≤ C * X) := by
  classical

  have htend := NumberField.Ideal.tendsto_norm_le_div_atTop F
  obtain ⟨b, hb⟩ := (htend.isBoundedUnder_le (u := fun X : ℝ =>
    (Nat.card {I : Ideal (𝓞 F) // (Ideal.absNorm I : ℝ) ≤ X} : ℝ) / X)).eventually_le
  rw [Filter.eventually_atTop] at hb
  obtain ⟨T, hT⟩ := hb

  set T' : ℝ := max T 1 with hT'def
  have hT'1 : 1 ≤ T' := le_max_right _ _
  have hTT' : T ≤ T' := le_max_left _ _
  have hbound : ∀ X : ℝ, T' ≤ X → ((boundedNormIdeals F X).card : ℝ) ≤ b * X := by
    intro X hX
    have hX1 : 1 ≤ X := le_trans hT'1 hX
    have hXpos : 0 < X := lt_of_lt_of_le zero_lt_one hX1
    have h := hT X (le_trans hTT' hX)
    rw [card_boundedNormIdeals_eq_natCard F X] at h
    exact (div_le_iff₀ hXpos).mp h

  set K : ℝ := max 1 (max b ((boundedNormIdeals F T').card : ℝ)) with hK
  have hK1 : 1 ≤ K := by rw [hK]; exact le_max_left _ _
  have hglob : ∀ X : ℝ, 1 ≤ X → ((boundedNormIdeals F X).card : ℝ) ≤ K * X := by
    intro X hX1
    have hXpos : 0 < X := lt_of_lt_of_le zero_lt_one hX1
    rcases le_or_gt T' X with h | h
    · have hb' := hbound X h
      have hKb : b ≤ K := by
        rw [hK]; exact le_trans (le_max_left _ _) (le_max_right _ _)
      exact le_trans hb' (mul_le_mul_of_nonneg_right hKb (le_of_lt hXpos))
    · have hmono : boundedNormIdeals F X ⊆ boundedNormIdeals F T' :=
        boundedNormIdeals_mono F (le_of_lt h)
      have hcard : ((boundedNormIdeals F X).card : ℝ) ≤ ((boundedNormIdeals F T').card : ℝ) := by
        exact_mod_cast Finset.card_le_card hmono
      have hKT : ((boundedNormIdeals F T').card : ℝ) ≤ K := by
        rw [hK]; exact le_trans (le_max_right _ _) (le_max_right _ _)
      exact le_trans hcard (le_trans hKT (le_mul_of_one_le_right (le_trans zero_le_one hK1) hX1))
  refine ⟨K, hK1, hglob, ?_⟩
  intro X hX1 s hs
  have hsub : s ⊆ boundedNormIdeals F X := by
    intro I hI
    rw [mem_boundedNormIdeals]
    exact hs I hI
  have hcard : (s.card : ℝ) ≤ ((boundedNormIdeals F X).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact le_trans hcard (hglob X hX1)

theorem exists_ideal_count_bound (F : Type*) [Field F] [NumberField F] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ X : ℝ, 1 ≤ X →
      ((boundedNormIdeals F X).card : ℝ) ≤ C * X := by
  obtain ⟨C, hC, hglobal, _⟩ := exists_ideal_count_bound_finset F
  exact ⟨C, hC, hglobal⟩

end DedekindZetaZeroFree.LargeSieve

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Ideals.DivisorFinsets
section






namespace DedekindZetaZeroFree.LargeSieve

open scoped NumberField Classical

noncomputable def idealDivisors {F : Type*} [Field F] [NumberField F]
    (A : Ideal (𝓞 F)) : Finset (Ideal (𝓞 F)) :=
  if A = ⊥ then ∅ else
    (boundedNormIdeals F (Ideal.absNorm A : ℝ)).filter (fun D => D ∣ A)

@[simp]
theorem mem_idealDivisors {F : Type*} [Field F] [NumberField F]
    {A D : Ideal (𝓞 F)} (hA : A ≠ ⊥) :
    D ∈ idealDivisors A ↔ D ∣ A := by
  rw [idealDivisors, if_neg hA, Finset.mem_filter, mem_boundedNormIdeals]
  refine ⟨fun h => h.2, fun hdvd => ⟨?_, hdvd⟩⟩
  have hpos : 0 < Ideal.absNorm A :=
    Nat.pos_of_ne_zero (by simpa [Ideal.absNorm_eq_zero_iff] using hA)
  have hdvdn : Ideal.absNorm D ∣ Ideal.absNorm A :=
    Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hdvd)
  exact_mod_cast Nat.le_of_dvd hpos hdvdn

theorem ne_bot_of_mem_idealDivisors {F : Type*} [Field F] [NumberField F]
    {A D : Ideal (𝓞 F)} (hD : D ∈ idealDivisors A) : D ≠ ⊥ := by
  by_cases hA : A = ⊥
  · simp [idealDivisors, hA] at hD
  · intro hDb
    have hle : A ≤ D := Ideal.dvd_iff_le.mp ((mem_idealDivisors hA).mp hD)
    rw [hDb] at hle
    exact hA (le_bot_iff.mp hle)

theorem absNorm_le_of_mem_idealDivisors {F : Type*} [Field F] [NumberField F]
    {A D : Ideal (𝓞 F)} (hD : D ∈ idealDivisors A) :
    Ideal.absNorm D ≤ Ideal.absNorm A := by
  by_cases hA : A = ⊥
  · simp [idealDivisors, hA] at hD
  · have hpos : 0 < Ideal.absNorm A :=
      Nat.pos_of_ne_zero (by simpa [Ideal.absNorm_eq_zero_iff] using hA)
    exact Nat.le_of_dvd hpos
      (Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp ((mem_idealDivisors hA).mp hD)))

@[simp]
theorem idealDivisors_bot {F : Type*} [Field F] [NumberField F] :
    idealDivisors (⊥ : Ideal (𝓞 F)) = ∅ := by
  simp [idealDivisors]

@[simp]
theorem idealDivisors_top {F : Type*} [Field F] [NumberField F] :
    idealDivisors (⊤ : Ideal (𝓞 F)) = {⊤} := by
  rw [idealDivisors, if_neg (top_ne_bot), Ideal.absNorm_top, Nat.cast_one,
    boundedNormIdeals_one]
  ext D
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
    Ideal.dvd_iff_le]
  constructor
  · rintro ⟨hD, hle⟩
    rcases hD with rfl | rfl
    · exact le_antisymm bot_le hle
    · rfl
  · rintro rfl
    exact ⟨Or.inr rfl, le_top⟩

noncomputable def idealDivisorCount {F : Type*} [Field F] [NumberField F]
    (A : Ideal (𝓞 F)) : ℕ :=
  (idealDivisors A).card

end DedekindZetaZeroFree.LargeSieve

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Conductors.PrimitiveCharacterDescent
section








namespace DedekindZetaZeroFree.LargeSieve

open scoped NumberField Classical
open DedekindZetaZeroFree

theorem initial_ray_primitive_descent
    (F : Type) [Field F] [NumberField F]
    (m : Ideal (𝓞 F)) (hm : m ≠ ⊥) (η : RayClassCharacter F m) :
    ∃ f : Ideal (𝓞 F), f ≠ ⊥ ∧ f ∣ m ∧
      ∃ η0 : RayClassCharacter F f, η0.IsPrimitive ∧
        (∀ I : Ideal (𝓞 F), η I = if I = ⊥ ∨ I ⊔ m ≠ ⊤ then 0 else η0 I) ∧
        (η.IsPrincipal ↔ η0.IsPrincipal) := by
  classical

  let P : Ideal (𝓞 F) → Prop := fun f =>
    ∃ θ : RayClassCharacter F f, ∀ I : Ideal (𝓞 F),
      η I = if I = ⊥ ∨ I ⊔ m ≠ ⊤ then 0 else θ I

  have hmP : P m := ⟨η, fun I => by
    by_cases h : I = ⊥ ∨ I ⊔ m ≠ ⊤
    · rw [if_pos h]
      exact (RayOperations.eq_zero_iff η I).mpr h
    · rw [if_neg h]⟩
  have hm_mem : m ∈ idealDivisors m := (mem_idealDivisors hm).mpr dvd_rfl
  have hSne : ((idealDivisors m).filter P).Nonempty :=
    ⟨m, Finset.mem_filter.mpr ⟨hm_mem, hmP⟩⟩
  obtain ⟨f, hfS, hfmax⟩ := Finset.exists_maximal hSne
  obtain ⟨hfm_mem, hfP⟩ := Finset.mem_filter.mp hfS
  have hfm : f ∣ m := (mem_idealDivisors hm).mp hfm_mem
  have hfne : f ≠ ⊥ := ne_bot_of_mem_idealDivisors hfm_mem
  obtain ⟨θ, hθ⟩ := hfP

  have hprim : θ.IsPrimitive := by
    intro g hfg
    by_contra hno
    have hfg_le : f ≤ g := le_of_lt hfg
    have hgne : g ≠ ⊥ := by
      intro hg
      exact hfne (le_bot_iff.mp (hg ▸ hfg_le))

    have htriv : ∀ a : 𝓞 F, a ≠ 0 → a - 1 ∈ g →
        (∀ φ : F →+* ℝ, 0 < φ (a : F)) →
        Ideal.span {a} ⊔ f = ⊤ → θ (Ideal.span {a}) = 1 := by
      intro a ha hmem hpos hcop
      by_contra hne
      exact hno ⟨a, ha, hmem, hpos, hcop, hne⟩
    obtain ⟨θg, hθg⟩ :=
      initial_ray_one_step_descent F f g hfne hgne hfg_le θ htriv

    have hgdiv : g ∣ m := dvd_trans (Ideal.dvd_iff_le.mpr hfg_le) hfm
    have hgP : P g := ⟨θg, fun I => by
      by_cases hcond : I = ⊥ ∨ I ⊔ m ≠ ⊤
      · rw [if_pos hcond]
        exact (RayOperations.eq_zero_iff η I).mpr hcond
      · have hI : I ≠ ⊥ := fun h => hcond (Or.inl h)
        have hIcop : I ⊔ m = ⊤ := by
          by_contra h; exact hcond (Or.inr h)
        have hmf : m ≤ f := Ideal.dvd_iff_le.mp hfm
        have hcond' : ¬ (I = ⊥ ∨ I ⊔ f ≠ ⊤) := by
          rintro (h | h)
          · exact hI h
          · exact h (top_unique (le_trans (le_of_eq hIcop.symm) (sup_le_sup_left hmf I)))
        rw [if_neg hcond, hθ I, if_neg hcond, hθg I, if_neg hcond']⟩
    have hgmem : g ∈ (idealDivisors m).filter P :=
      Finset.mem_filter.mpr ⟨(mem_idealDivisors hm).mpr hgdiv, hgP⟩
    exact hfg.2 (hfmax hgmem hfg_le)
  exact ⟨f, hfne, hfm, θ, hprim, hθ,
    initial_ray_principal_descent_equiv hm hfne hfm η θ hθ⟩

end DedekindZetaZeroFree.LargeSieve

end

-- Begin source: DedekindZetaZeroFree.Theta.Profiles.LogarithmicAngularCoordinates
section






noncomputable section
open scoped NumberField nonZeroDivisors
open DedekindZetaZeroFree.AbelianQuotient
open Module NumberField NumberField.InfinitePlace NumberField.Units.dirichletUnitTheorem
open scoped Classical
open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
namespace DedekindZetaZeroFree.Hecke.Theta.Bridge
variable (F : Type) [Field F] [NumberField F]
private theorem sum_basis (i : InfinitePlace F) :
    (∑ v, completeBasis F i v) = if i = w₀ then (Module.finrank ℚ F : ℝ) else 0 := by
  classical
  by_cases hi : i = w₀
  · subst i
    simp [completeBasis_apply_of_eq, ← Nat.cast_sum, sum_mult_eq]
  · rw [if_neg hi, completeBasis_apply_of_ne F ⟨i, hi⟩]
    rw [sum_expMap_symm_apply (NumberField.Units.coe_ne_zero _),
      NumberField.Units.norm, Rat.cast_one, Real.log_one]
private theorem sum_symm (x : realSpace F) :
    (∑ v, (completeBasis F).equivFun.symm x v) =
      x w₀ * (Module.finrank ℚ F : ℝ) := by
  classical
  simp only [Basis.equivFun_symm_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_basis]
  simp
 def weighted (h : RayCoset.logHyperplane F) : realSpace F :=
  fun v => (v.mult : ℝ) * h.val v
private theorem sum_weighted (h : RayCoset.logHyperplane F) : ∑ v, weighted F h v = 0 := by
  simpa [weighted, RayCoset.logHyperplane, RayCoset.weightedLogSum] using h.property
private theorem coord_zero (h : RayCoset.logHyperplane F) :
    (completeBasis F).equivFun (weighted F h) w₀ = 0 := by
  have hs := sum_symm F ((completeBasis F).equivFun (weighted F h))
  rw [LinearEquiv.symm_apply_apply, sum_weighted] at hs
  exact (mul_eq_zero.mp hs.symm).resolve_right (Nat.cast_ne_zero.mpr Module.finrank_pos.ne')
 def coordMap : RayCoset.logHyperplane F →ₗ[ℝ] Theta.Angular F where
  toFun h v := (completeBasis F).equivFun (weighted F h) v
  map_add' h g := by
    have he : weighted F (h+g) = weighted F h + weighted F g := by ext v; simp [weighted, mul_add]
    ext v
    simp only [he, map_add, Pi.add_apply]
  map_smul' r h := by
    have he : weighted F (r • h) = r • weighted F h := by ext v; simp [weighted, mul_left_comm]
    ext v
    simp only [he, map_smul, Pi.smul_apply, RingHom.id_apply]
private theorem lift_coordMap (h : RayCoset.logHyperplane F) :
    Theta.angularLift F (coordMap F h) = (completeBasis F).equivFun (weighted F h) := by
  classical
  ext v
  by_cases hv : v = w₀
  · subst v; simp [Theta.angularLift, coord_zero]
  · simp [Theta.angularLift, hv, coordMap]
 theorem bijective : Function.Bijective (coordMap F) := by
  constructor
  · intro h g he
    have hh := congrArg (Theta.angularLift F) he
    rw [lift_coordMap, lift_coordMap] at hh
    have hw := (completeBasis F).equivFun.injective hh
    apply Subtype.ext
    ext v
    exact mul_left_cancel₀ mult_coe_ne_zero (congrFun hw v)
  · intro u
    let h : InfinitePlace F → ℝ := fun v => (completeBasis F).equivFun.symm (Theta.angularLift F u) v / (v.mult : ℝ)
    have hm : h ∈ RayCoset.logHyperplane F := by
      have hs := sum_symm F (Theta.angularLift F u)
      rw [show Theta.angularLift F u w₀ = 0 by simp [Theta.angularLift], zero_mul] at hs
      change RayCoset.weightedLogSum F h = 0
      simpa only [RayCoset.weightedLogSum, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, h, mul_div_cancel₀ _ mult_coe_ne_zero] using hs
    refine ⟨⟨h, hm⟩, ?_⟩
    have hw : weighted F ⟨h, hm⟩ = (completeBasis F).equivFun.symm (Theta.angularLift F u) := by
      ext v
      simp [weighted, h, mul_div_cancel₀, mult_coe_ne_zero]
    ext v
    change (completeBasis F).equivFun (weighted F ⟨h, hm⟩) v = u v
    rw [hw, LinearEquiv.apply_symm_apply]
    simp [Theta.angularLift, v.property]
 def equiv : RayCoset.logHyperplane F ≃L[ℝ] Theta.Angular F :=
  (LinearEquiv.ofBijective (coordMap F) (bijective F)).toContinuousLinearEquiv
private theorem lift_equiv (h : RayCoset.logHyperplane F) :
    Theta.angularLift F (equiv F h) = (completeBasis F).equivFun (weighted F h) :=
  lift_coordMap F h
private theorem shape_eq (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (t : ℝ) (ht : 0 < t)
    (h : RayCoset.logHyperplane F) :
    centeredLogShape F I t h = Theta.mixedThetaShape F I t (equiv F h) := by
  let b : ℝ := (Real.log t - Real.log (Theta.mixedThetaCovolume F I)) / (Module.finrank ℚ F : ℝ)
  have hr : (completeBasis F).equivFun.symm (Theta.radialLift F b) =
      fun v => b * (v.mult : ℝ) := by
    ext v
    simp only [Basis.equivFun_symm_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Theta.radialLift]
    simp [completeBasis_apply_of_eq]
  have hp : 0 < t / Theta.mixedThetaCovolume F I := div_pos ht (mixedThetaCovolume_pos F I)
  have he : (t / Theta.mixedThetaCovolume F I) ^ ((Module.finrank ℚ F : ℝ)⁻¹) = Real.exp b := by
    rw [Real.rpow_def_of_pos hp, Real.log_div ht.ne' (mixedThetaCovolume_pos F I).ne']
    rfl
  ext v
  change (t / Theta.mixedThetaCovolume F I) ^ ((Module.finrank ℚ F : ℝ)⁻¹) * Real.exp (h.val v) =
    expMapBasis (Theta.angularLift F (equiv F h) + Theta.radialLift F b) v
  rw [expMapBasis_apply, map_add, lift_equiv, LinearEquiv.symm_apply_apply, hr, expMap_apply, Pi.add_apply]
  dsimp [weighted]
  rw [mul_add, inv_mul_cancel_left₀ mult_coe_ne_zero]
  have hv : (v.mult : ℝ)⁻¹ * (b * (v.mult : ℝ)) = b := by field_simp
  rw [hv, Real.exp_add, he, mul_comm]
private theorem theta_eq (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (t : ℝ) (ht : 0 < t)
    (h : RayCoset.logHyperplane F) :
    centeredLogIdealTheta F I t h = Theta.mixedRadialTheta F I t (equiv F h) := by
  unfold centeredLogIdealTheta Theta.mixedRadialTheta
  rw [dif_pos ht]
  congr 1
  exact shape_eq F I t ht h
private theorem periodic (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (t : ℝ) (ht : 0 < t)
    (γ : RayCoset.rayUnitLogLattice F ⊤) (h : RayCoset.logHyperplane F) :
    centeredLogIdealTheta F I t (h + (γ : RayCoset.logHyperplane F)) = centeredLogIdealTheta F I t h := by
  obtain ⟨u, hu⟩ := γ.property
  let e : (𝓞 F)ˣ := u.toMul.val
  have hg : (γ : RayCoset.logHyperplane F) = RayCoset.logAbs F (Additive.ofMul e) := hu.symm
  have he (v : InfinitePlace F) : 0 < v (e : F) := NumberField.Units.pos_at_place e v
  have hs : centeredLogShape F I t (h + (γ : RayCoset.logHyperplane F)) =
      fun v => v (algebraMap (𝓞 F) F (e : 𝓞 F)) * centeredLogShape F I t h v := by
    ext v
    simp only [centeredLogShape, hg, Submodule.coe_add, Pi.add_apply, RayCoset.logAbs_apply]
    change (t / Theta.mixedThetaCovolume F I) ^ ((Module.finrank ℚ F : ℝ)⁻¹) *
      Real.exp (h.val v + Real.log (v (e : F))) = _
    rw [Real.exp_add, Real.exp_log (he v)]
    ring
  unfold centeredLogIdealTheta
  rw [dif_pos ht, dif_pos ht]
  have hq : ∀ v, v (algebraMap (𝓞 F) F (e : 𝓞 F)) * centeredLogShape F I t h v ≠ 0 := by
    intro v
    rw [← congrFun hs v]
    exact ne_of_gt (centeredLogShape_pos F I ht _ v)
  convert Theta.fractionalShapeIdealTheta_unit_invariant F I e (centeredLogShape F I t h)
    (fun v => ne_of_gt (centeredLogShape_pos F I ht h v)) hq using 1
  congr 1
end DedekindZetaZeroFree.Hecke.Theta.Bridge

namespace DedekindZetaZeroFree.Hecke.Theta

variable (F : Type) [Field F] [NumberField F]

def logAngularEquiv : RayCoset.logHyperplane F ≃L[ℝ]
    DedekindZetaZeroFree.AbelianQuotient.Theta.Angular F := by
  exact Bridge.equiv F

theorem centeredLogIdealTheta_eq_mixedRadialTheta
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (t : ℝ) (ht : 0 < t)
    (h : RayCoset.logHyperplane F) :
    centeredLogIdealTheta F I t h =
      DedekindZetaZeroFree.AbelianQuotient.Theta.mixedRadialTheta F I t
        (logAngularEquiv F h) := by
  exact Bridge.theta_eq F I t ht h

theorem centeredLogIdealTheta_rayUnit_periodic
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (t : ℝ) (ht : 0 < t)
    (γ : RayCoset.rayUnitLogLattice F ⊤) (h : RayCoset.logHyperplane F) :
    centeredLogIdealTheta F I t (h + (γ : RayCoset.logHyperplane F)) =
      centeredLogIdealTheta F I t h := by
  exact Bridge.periodic F I t ht γ h

end DedekindZetaZeroFree.Hecke.Theta

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Profiles.PrincipalIdealCenteredShapeCovariance
section







open NumberField
open scoped nonZeroDivisors

namespace DedekindZetaZeroFree.Hecke

open Classical NumberField.InfinitePlace NumberField.Units.dirichletUnitTheorem
open NumberField.mixedEmbedding.fundamentalCone
open DedekindZetaZeroFree.AbelianQuotient.Theta

private theorem covariance_exp_add {F : Type} [Field F] [NumberField F]
    (x y : mixedEmbedding.realSpace F) :
    expMapBasis (x + y) = expMapBasis x * expMapBasis y := by
  simp only [expMapBasis_apply, map_add, expMap_add]

private theorem covariance_covolume_pos {F : Type} [Field F] [NumberField F]
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : 0 < mixedThetaCovolume F I := by
  apply mul_pos
  · exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _)
      (Ne.symm (fun h => Units.ne_zero I (FractionalIdeal.absNorm_eq_zero_iff.mp h)))
  · apply Real.sqrt_pos.mpr
    exact abs_pos.mpr (by exact_mod_cast discr_ne_zero F)

private theorem covariance_reindex {F : Type} [Field F] [NumberField F]
    (I J : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (a : Fˣ)
    (hJ : (J : FractionalIdeal (𝓞 F)⁰ F) =
      FractionalIdeal.spanSingleton (𝓞 F)⁰ (a : F) * (I : FractionalIdeal (𝓞 F)⁰ F))
    (f : F → ℂ) :
    (∑' x : ↥((J : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F), f (x : F)) =
    ∑' x : ↥((I : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F), f ((a : F) * x) := by
  have h := FractionalIdeal.eq_spanSingleton_mul.mp hJ
  let m : ↥((I : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) →
      ↥((J : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) :=
    fun x => ⟨(a : F) * x, h.2 x x.2⟩
  have hm : Function.Bijective m := by
    constructor
    · intro x y hxy
      apply Subtype.ext
      exact mul_left_cancel₀ (Units.ne_zero a) (congrArg Subtype.val hxy)
    · intro y
      obtain ⟨x, hx, he⟩ := h.1 y y.2
      exact ⟨⟨x, hx⟩, Subtype.ext he⟩
  exact ((Equiv.ofBijective m hm).tsum_eq (fun x => f (x : F))).symm

theorem principalCenteredShapeCovariance (F : Type) [Field F] [NumberField F]
    (I J : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (a : Fˣ)
    (hJ : (J : FractionalIdeal (𝓞 F)⁰ F) =
      FractionalIdeal.spanSingleton (𝓞 F)⁰ (a : F) *
        (I : FractionalIdeal (𝓞 F)⁰ F)) :
    ∃ d : DedekindZetaZeroFree.AbelianQuotient.Theta.Angular F,
      ∀ t : ℝ, 0 < t →
        ∀ u : DedekindZetaZeroFree.AbelianQuotient.Theta.Angular F,
          DedekindZetaZeroFree.AbelianQuotient.Theta.mixedRadialTheta F J t u =
            DedekindZetaZeroFree.AbelianQuotient.Theta.mixedRadialTheta F I t (u + d) := by
  classical
  let A : mixedEmbedding.realSpace F := fun v => v (a : F)
  let L : mixedEmbedding.realSpace F := expMapBasis.symm A
  have hA : ∀ v, 0 < A v := by
    intro v
    exact InfinitePlace.pos_iff.mpr (Units.ne_zero a)
  have hL : expMapBasis L = A := by
    apply expMapBasis.right_inv
    change A ∈ expMap.target
    rw [expMap_target]
    exact Set.mem_univ_pi.mpr hA
  let N : ℝ := (|(Algebra.norm ℚ) (a : F)| : ℚ)
  have hN : 0 < N := by
    dsimp [N]
    exact_mod_cast (abs_pos.mpr
      (show (Algebra.norm ℚ) (a : F) ≠ 0 from Algebra.norm_ne_zero_iff.mpr (Units.ne_zero a)))
  have hrad : L w₀ = Real.log N / (Module.finrank ℚ F : ℝ) := by
    have hp := prod_expMapBasis_pow L
    rw [hL, prod_eq_abs_norm] at hp
    have hl := congrArg Real.log hp
    rw [Real.log_pow, Real.log_exp] at hl
    dsimp [N]
    exact (eq_div_iff (by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F)).ne')).mpr
      (by linarith)
  have hc : mixedThetaCovolume F J = N * mixedThetaCovolume F I := by
    unfold mixedThetaCovolume
    rw [hJ, map_mul, FractionalIdeal.absNorm_span_singleton]
    dsimp [N]
    push_cast
    ring
  let d : Angular F := fun v => L v
  refine ⟨d, ?_⟩
  intro t ht u
  have hcoords :
      angularLift F (u + d) + radialLift F
          ((Real.log t - Real.log (mixedThetaCovolume F I)) / (Module.finrank ℚ F : ℝ)) =
      (angularLift F u + radialLift F
          ((Real.log t - Real.log (mixedThetaCovolume F J)) / (Module.finrank ℚ F : ℝ))) + L := by
    have hlog : Real.log (mixedThetaCovolume F J) =
        Real.log N + Real.log (mixedThetaCovolume F I) := by
      rw [hc, Real.log_mul hN.ne' (covariance_covolume_pos I).ne']
    funext v
    by_cases hv : v = w₀
    · subst v
      simp only [Pi.add_apply, angularLift, radialLift, dite_true, ite_true]
      rw [hlog, hrad]
      ring
    · simp only [Pi.add_apply, angularLift, radialLift, dif_neg hv, if_neg hv,
        add_zero, d]
  have hs : mixedThetaShape F I t (u + d) =
      (fun v => mixedThetaShape F J t u v * v (a : F)) := by
    unfold mixedThetaShape
    rw [hcoords, covariance_exp_add, hL]
    rfl
  unfold mixedRadialTheta
  rw [fractionalShapeIdealTheta_eq_tsum_mixedGaussian,
    fractionalShapeIdealTheta_eq_tsum_mixedGaussian]
  rw [covariance_reindex I J a hJ (fun x => mixedGaussian F x (mixedThetaShape F J t u))]
  apply tsum_congr
  intro x
  unfold mixedGaussian
  congr 3
  apply Finset.sum_congr rfl
  intro v _
  rw [map_mul, hs]
  ring

end DedekindZetaZeroFree.Hecke

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.LogarithmicAverageClassInvariance
section








noncomputable section

open scoped NumberField nonZeroDivisors
open MeasureTheory
open DedekindZetaZeroFree.AbelianQuotient

namespace DedekindZetaZeroFree.Hecke.Theta

variable (F : Type) [Field F] [NumberField F]

private theorem principal_of_class_top
    (I J : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (hclass : ClassGroup.mk F I = ClassGroup.mk F J) :
    ∃ a : Fˣ, (J : FractionalIdeal (𝓞 F)⁰ F) =
      FractionalIdeal.spanSingleton (𝓞 F)⁰ (a : F) * (I : FractionalIdeal (𝓞 F)⁰ F) := by
  have hq := congrArg (ClassGroup.equiv F) hclass
  simp only [ClassGroup.equiv_mk, FractionalIdeal.canonicalEquiv_self,
    RingEquiv.toMulEquiv_eq_coe, RingEquiv.coe_monoidHom_refl] at hq
  have hq' : QuotientGroup.mk' (toPrincipalIdeal (𝓞 F) F).range I =
      QuotientGroup.mk' (toPrincipalIdeal (𝓞 F) F).range J := hq
  rw [QuotientGroup.mk'_eq_mk'] at hq'
  rcases hq' with ⟨a, ⟨b, rfl⟩, ha⟩
  refine ⟨b, ?_⟩
  simpa only [Units.val_mul, coe_toPrincipalIdeal, mul_comm] using
    (congrArg (fun U : (FractionalIdeal (𝓞 F)⁰ F)ˣ => (U : FractionalIdeal (𝓞 F)⁰ F)) ha).symm

theorem topLogIdealAverage_class_invariant
    (htop : (⊤ : Ideal (𝓞 F)) ≠ ⊥)
    (I J : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (t : ℝ) (ht : 0 < t)
    (hclass : ClassGroup.mk F I = ClassGroup.mk F J) :
    topLogIdealAverage F htop I t = topLogIdealAverage F htop J t := by
  classical
  obtain ⟨a, ha⟩ := principal_of_class_top F I J hclass
  obtain ⟨d, hd⟩ := DedekindZetaZeroFree.Hecke.principalCenteredShapeCovariance F I J a ha
  have hpoint : ∀ h : RayCoset.logHyperplane F,
      centeredLogIdealTheta F J t h =
        centeredLogIdealTheta F I t (h + (logAngularEquiv F).symm d) := by
    intro h
    rw [centeredLogIdealTheta_eq_mixedRadialTheta F J t ht h,
      centeredLogIdealTheta_eq_mixedRadialTheta F I t ht
        (h + (logAngularEquiv F).symm d),
      hd t ht (logAngularEquiv F h)]
    congr 1
    simp [map_add]
  have hint :
      (∫ h in RayCoset.rayUnitHalfOpenDomain F ⊤ htop, centeredLogIdealTheta F J t h
        ∂DedekindZetaZeroFree.AbelianQuotient.Theta.normalizedLogHaar F) =
      ∫ h in RayCoset.rayUnitHalfOpenDomain F ⊤ htop, centeredLogIdealTheta F I t h
        ∂DedekindZetaZeroFree.AbelianQuotient.Theta.normalizedLogHaar F := by
    rw [show (∫ h in RayCoset.rayUnitHalfOpenDomain F ⊤ htop, centeredLogIdealTheta F J t h
          ∂DedekindZetaZeroFree.AbelianQuotient.Theta.normalizedLogHaar F) =
        ∫ h in RayCoset.rayUnitHalfOpenDomain F ⊤ htop,
          centeredLogIdealTheta F I t (h + (logAngularEquiv F).symm d)
          ∂DedekindZetaZeroFree.AbelianQuotient.Theta.normalizedLogHaar F from
      integral_congr_ae (Filter.Eventually.of_forall hpoint)]
    exact topLogDomainIntegral_translation F htop
      (fun h => centeredLogIdealTheta F I t h)
      (fun γ h => centeredLogIdealTheta_rayUnit_periodic F I t ht γ h)
      ((logAngularEquiv F).symm d)
  unfold topLogIdealAverage
  rw [hint]

theorem topLogIdealAverage_reflection
    (htop : (⊤ : Ideal (𝓞 F)) ≠ ⊥)
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (t : ℝ) (ht : 0 < t) :
    (RayCoset.rayUnitTorsionCard F ⊤ : ℂ)⁻¹ *
      (∫ h in RayCoset.rayUnitHalfOpenDomain F ⊤ htop,
        centeredLogIdealTheta F I t (-h)
        ∂DedekindZetaZeroFree.AbelianQuotient.Theta.normalizedLogHaar F) =
      topLogIdealAverage F htop I t := by
  unfold topLogIdealAverage
  rw [topLogDomainIntegral_reflection F htop
    (fun h => centeredLogIdealTheta F I t h)
    (fun γ h => centeredLogIdealTheta_rayUnit_periodic F I t ht γ h)]

end DedekindZetaZeroFree.Hecke.Theta

end

end

-- Begin source: DedekindZetaZeroFree.Theta.RayClasses.WeightedIdealBlockClassInvariance
section








noncomputable section

open scoped NumberField nonZeroDivisors
open DedekindZetaZeroFree.AbelianQuotient NumberField NumberField.mixedEmbedding
open MeasureTheory

open NumberField DedekindZetaZeroFree.AbelianQuotient
open NumberField.mixedEmbedding

namespace DedekindZetaZeroFree.Hecke.Theta

variable {F : Type} [Field F] [NumberField F]

-- Source attribution and Apache 2.0 credit: `hecke_ray_angular_transport`.
 def weightedIntegrand {m : Ideal (𝓞 F)}
 (η : DedekindZetaZeroFree.RayClassCharacter F m)
 (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (u : ℝ) (h : RayCoset.logHyperplane F) : ℂ :=
 ∑' x : {x : F // x ∈ (I : FractionalIdeal (𝓞 F)⁰ F)},
 η (integralElementIdeal I x) *
 RayParity.gδ F ∅ (RayParity.Q F (RayTheta.q F u h)
  ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℝ) ^
   (-1 / (Module.finrank ℚ F : ℝ)) • Theta.traceEmbedding F x.val))
private theorem gaussian_shape (c : ℝ) (hc : c ≠ 0)
 (q : InfinitePlace F → ℝ) (hq : ∀ v, q v ≠ 0) (x : F) :
 RayParity.gδ F ∅ (RayParity.Q F q (c • Theta.traceEmbedding F x)) =
 Theta.mixedGaussian F x (fun v => c * q v) := by
 rw [Theta.mixedGaussian_eq_latticeGaussian F x _ (fun v => mul_ne_zero hc (hq v))]
 simp only [RayParity.gδ, Finset.prod_empty, one_mul]
 congr 1
 rw [← RayParity.Q_eq_traceRadialScale]
 apply (Theta.traceToMixed F).injective
 simp only [RayParity.Q, ContinuousLinearEquiv.apply_symm_apply, map_smul]
 ext v <;> simp [mixedSpaceOfRealSpace] <;> ring
private theorem span_unit (e : (𝓞 F)ˣ) :
 FractionalIdeal.spanSingleton (𝓞 F)⁰ (algebraMap (𝓞 F) F (e : 𝓞 F)) = 1 := by
 rw [← FractionalIdeal.spanSingleton_one]
 apply FractionalIdeal.spanSingleton_eq_spanSingleton.mpr
 refine ⟨e⁻¹, ?_⟩
 change algebraMap (𝓞 F) F (↑e⁻¹ : 𝓞 F) * algebraMap (𝓞 F) F (e : 𝓞 F) = 1
 rw [← map_mul, Units.inv_mul, map_one]
 def unitEquiv (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : (𝓞 F)ˣ) :
 {x : F // x ∈ (I : FractionalIdeal (𝓞 F)⁰ F)} ≃ {x : F // x ∈ (I : FractionalIdeal (𝓞 F)⁰ F)} where
 toFun x := ⟨algebraMap (𝓞 F) F (e : 𝓞 F) * x.val, by
  rw [← Algebra.smul_def]; exact Submodule.smul_mem _ _ x.2⟩
 invFun x := ⟨algebraMap (𝓞 F) F (↑e⁻¹ : 𝓞 F) * x.val, by
  rw [← Algebra.smul_def]; exact Submodule.smul_mem _ _ x.2⟩
 left_inv x := by
  apply Subtype.ext
  change algebraMap (𝓞 F) F (↑e⁻¹ : 𝓞 F) * (algebraMap (𝓞 F) F (e : 𝓞 F) * x.val) = x.val
  rw [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
 right_inv x := by
  apply Subtype.ext
  change algebraMap (𝓞 F) F (e : 𝓞 F) * (algebraMap (𝓞 F) F (↑e⁻¹ : 𝓞 F) * x.val) = x.val
  rw [← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]
private theorem coefficient_unit (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : (𝓞 F)ˣ)
 (x : {x : F // x ∈ (I : FractionalIdeal (𝓞 F)⁰ F)}) :
 integralElementIdeal I (unitEquiv I e x) = integralElementIdeal I x := by
 apply FractionalIdeal.coeIdeal_injective (K := F)
 change (integralElementIdeal I (unitEquiv I e x) : FractionalIdeal (𝓞 F)⁰ F) = (integralElementIdeal I x : FractionalIdeal (𝓞 F)⁰ F)
 rw [integralElementIdeal_coe, integralElementIdeal_coe]
 change FractionalIdeal.spanSingleton (𝓞 F)⁰ (algebraMap (𝓞 F) F (e : 𝓞 F) * x.val) * _ = _
 rw [← FractionalIdeal.spanSingleton_mul_spanSingleton, span_unit, one_mul]
private theorem weighted_periodic {m : Ideal (𝓞 F)}
 (η : DedekindZetaZeroFree.RayClassCharacter F m)
 (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (u : ℝ) (hu : 0 < u)
 (γ : RayCoset.rayUnitLogLattice F m) (h : RayCoset.logHyperplane F) :
 weightedIntegrand η I u (h+γ) = weightedIntegrand η I u h := by
 obtain ⟨e, he⟩ := γ.property
 let ε : (𝓞 F)ˣ := e.toMul.val
 have hg : (γ : RayCoset.logHyperplane F) = RayCoset.logAbs F (Additive.ofMul ε) := he.symm
 have hq (h : RayCoset.logHyperplane F) (v : InfinitePlace F) : RayTheta.q F u h v ≠ 0 := by
  exact mul_ne_zero (Real.rpow_pos_of_pos hu _).ne' (Real.exp_pos _).ne'
 have hn : (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℝ) ^ (-1 / (Module.finrank ℚ F : ℝ)) ≠ 0 := by
  apply (Real.rpow_pos_of_pos _ _).ne'
  exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _) (Ne.symm (fun hz => Units.ne_zero I (FractionalIdeal.absNorm_eq_zero_iff.mp hz)))
 have hshape : ∀ v, RayTheta.q F u (h+γ) v = v (algebraMap (𝓞 F) F (ε : 𝓞 F)) * RayTheta.q F u h v := by
  intro v
  simp only [RayTheta.q, hg, Submodule.coe_add, Pi.add_apply, RayCoset.logAbs_apply, Real.exp_add]
  change u ^ (Module.finrank ℚ F : ℝ)⁻¹ * (Real.exp (h.val v) * Real.exp (Real.log (v (algebraMap (𝓞 F) F (ε : 𝓞 F))))) = _
  rw [Real.exp_log (NumberField.Units.pos_at_place ε v)]
  ring
 unfold weightedIntegrand
 simp_rw [gaussian_shape _ hn _ (hq _) ]
 symm
 rw [← (unitEquiv I ε).tsum_eq]
 apply tsum_congr
 intro x
 rw [coefficient_unit]
 congr 1
 change Theta.mixedGaussian F (algebraMap (𝓞 F) F (ε : 𝓞 F) * x.val) _ = _
 rw [Theta.mixedGaussian_mul_unit]
 congr 1
 ext v
 rw [hshape]
 ring
private theorem periodic_translation_without_continuity
    (F : Type) [Field F] [NumberField F]
    (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (f : RayCoset.logHyperplane F → ℂ)
    (hperiodic : ∀ (γ : RayCoset.rayUnitLogLattice F m)
      (h : RayCoset.logHyperplane F), f (h + (γ : RayCoset.logHyperplane F)) = f h)
    (v : RayCoset.logHyperplane F) :
    (∫ h in RayCoset.rayUnitHalfOpenDomain F m hm,
      f (h + v) ∂Theta.normalizedLogHaar F) =
      ∫ h in RayCoset.rayUnitHalfOpenDomain F m hm,
        f h ∂Theta.normalizedLogHaar F := by
  classical
  letI := RayCoset.isZLattice_rayUnitLogLattice F m hm
  let L := RayCoset.rayUnitLogLattice F m
  let D := RayCoset.rayUnitHalfOpenDomain F m hm
  let μ := Theta.normalizedLogHaar F
  have hD : IsAddFundamentalDomain L D μ :=
    RayCoset.isAddFundamentalDomain_rayUnitHalfOpenDomain F m hm
  letI : VAddInvariantMeasure L (RayCoset.logHyperplane F) μ := ⟨fun g s hs =>
    (measurePreserving_add_left μ (g : RayCoset.logHyperplane F)).measure_preimage
      hs.nullMeasurableSet⟩
  have hp : ∀ (g : L) h, f (g +ᵥ h) = f h := by
    intro g h
    change f ((g : RayCoset.logHyperplane F) + h) = f h
    rw [add_comm]
    exact hperiodic g h
  let e : RayCoset.logHyperplane F ≃ᵐ RayCoset.logHyperplane F :=
    MeasurableEquiv.addRight v
  have he : MeasurePreserving e μ μ :=
    ⟨e.measurable, by simpa [e] using map_add_right_eq_self μ v⟩
  have hT : IsAddFundamentalDomain L (e '' D) μ := by
    apply hD.image_of_equiv e.toEquiv ?_ (Equiv.refl L) ?_
    · exact (measurePreserving_add_right μ (-v)).quasiMeasurePreserving
    · intro g h
      change ((g : RayCoset.logHyperplane F) + h) + v =
        (g : RayCoset.logHyperplane F) + (h + v)
      exact add_assoc _ _ _
  calc
    _ = ∫ h in e '' D, f h ∂μ :=
      (he.setIntegral_image_emb e.measurableEmbedding f D).symm
    _ = ∫ h in D, f h ∂μ := hT.setIntegral_eq hD hp

private theorem periodic_negation_without_continuity
    (F : Type) [Field F] [NumberField F]
    (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (f : RayCoset.logHyperplane F → ℂ)
    (hperiodic : ∀ (γ : RayCoset.rayUnitLogLattice F m)
      (h : RayCoset.logHyperplane F), f (h + (γ : RayCoset.logHyperplane F)) = f h) :
    (∫ h in RayCoset.rayUnitHalfOpenDomain F m hm,
      f (-h) ∂Theta.normalizedLogHaar F) =
      ∫ h in RayCoset.rayUnitHalfOpenDomain F m hm,
        f h ∂Theta.normalizedLogHaar F := by
  classical
  letI := RayCoset.isZLattice_rayUnitLogLattice F m hm
  let L := RayCoset.rayUnitLogLattice F m
  let D := RayCoset.rayUnitHalfOpenDomain F m hm
  let μ := Theta.normalizedLogHaar F
  have hD : IsAddFundamentalDomain L D μ :=
    RayCoset.isAddFundamentalDomain_rayUnitHalfOpenDomain F m hm
  letI : VAddInvariantMeasure L (RayCoset.logHyperplane F) μ := ⟨fun g s hs =>
    (measurePreserving_add_left μ (g : RayCoset.logHyperplane F)).measure_preimage
      hs.nullMeasurableSet⟩
  have hp : ∀ (g : L) h, f (g +ᵥ h) = f h := by
    intro g h
    change f ((g : RayCoset.logHyperplane F) + h) = f h
    rw [add_comm]
    exact hperiodic g h
  let e : RayCoset.logHyperplane F ≃ᵐ RayCoset.logHyperplane F :=
    MeasurableEquiv.neg (RayCoset.logHyperplane F)
  have he : MeasurePreserving e μ μ := Measure.measurePreserving_neg μ
  have hT : IsAddFundamentalDomain L (e '' D) μ := by
    apply hD.image_of_equiv e.toEquiv ?_ (Equiv.neg L) ?_
    · exact (Measure.measurePreserving_neg μ).quasiMeasurePreserving
    · intro g h
      change -(-(g : RayCoset.logHyperplane F) + h) =
        (g : RayCoset.logHyperplane F) + -h
      simp [add_comm]
  calc
    _ = ∫ h in e '' D, f h ∂μ :=
      (he.setIntegral_image_emb e.measurableEmbedding f D).symm
    _ = ∫ h in D, f h ∂μ := hT.setIntegral_eq hD hp

private theorem weightedNeg_eq (hF : NumberField.IsTotallyComplex F)
    {m : Ideal (𝓞 F)} (hm : m ≠ ⊥) (hmt : m ≠ ⊤)
    (η : DedekindZetaZeroFree.RayClassCharacter F m)
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (u : ℝ) (hu : 0 < u) :
    weightedIdealBlockNeg hF hm hmt η I u = weightedIdealBlock hF hm hmt η I u := by
  unfold weightedIdealBlockNeg weightedIdealBlock
  rw [if_pos hu, if_pos hu]
  change _ * (∫ h in RayCoset.rayUnitHalfOpenDomain F m hm,
    weightedIntegrand η I u (-h) ∂Theta.normalizedLogHaar F) =
      _ * (∫ h in RayCoset.rayUnitHalfOpenDomain F m hm,
    weightedIntegrand η I u h ∂Theta.normalizedLogHaar F)
  rw [periodic_negation_without_continuity F m hm (weightedIntegrand η I u)
    (weighted_periodic η I u hu)]

theorem weightedIdealBlockNeg_eq_weightedIdealBlock
    (hF : NumberField.IsTotallyComplex F)
    {m : Ideal (𝓞 F)} (hm : m ≠ ⊥) (hmt : m ≠ ⊤)
    (η : DedekindZetaZeroFree.RayClassCharacter F m)
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (u : ℝ) (hu : 0 < u) :
    weightedIdealBlockNeg hF hm hmt η I u = weightedIdealBlock hF hm hmt η I u := by
  exact weightedNeg_eq hF hm hmt η I u hu

private theorem gaussian_scale (q : InfinitePlace F → ℝ) (hq : ∀ v, q v ≠ 0)
    (c : ℝ) (hc : c ≠ 0) (x : F) :
    RayParity.gδ F ∅ (RayParity.Q F q (c • Theta.traceEmbedding F x)) =
      Theta.mixedGaussian F x (fun v => c * q v) := by
  simp only [RayParity.gδ, Finset.prod_empty, one_mul]
  rw [Theta.mixedGaussian_eq_latticeGaussian F x (fun v => c * q v)
    (fun v => mul_ne_zero hc (hq v))]
  rw [← RayParity.Q_eq_traceRadialScale]
  congr 1
  apply (Theta.traceToMixed F).injective
  simp only [RayParity.Q, ContinuousLinearEquiv.apply_symm_apply, map_smul]
  ext v <;> simp [mixedSpaceOfRealSpace, mul_assoc, mul_left_comm, smul_eq_mul]

 def idealMulEquiv (I J : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (a : Fˣ)
    (hJ : (J : FractionalIdeal (𝓞 F)⁰ F) =
      FractionalIdeal.spanSingleton (𝓞 F)⁰ (a : F) * (I : FractionalIdeal (𝓞 F)⁰ F)) :
    {x : F // x ∈ (I : FractionalIdeal (𝓞 F)⁰ F)} ≃
      {x : F // x ∈ (J : FractionalIdeal (𝓞 F)⁰ F)} := by
  have h := FractionalIdeal.eq_spanSingleton_mul.mp hJ
  let f : {x : F // x ∈ (I : FractionalIdeal (𝓞 F)⁰ F)} →
      {x : F // x ∈ (J : FractionalIdeal (𝓞 F)⁰ F)} := fun x => ⟨a * x, h.2 x x.2⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro x y hxy
    apply Subtype.ext
    exact mul_left_cancel₀ (Units.ne_zero a) (congrArg Subtype.val hxy)
  · intro y
    obtain ⟨x, hx, he⟩ := h.1 y y.2
    exact ⟨⟨x, hx⟩, Subtype.ext he⟩

private theorem idealMulEquiv_val (I J : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (a : Fˣ)
    (hJ : (J : FractionalIdeal (𝓞 F)⁰ F) =
      FractionalIdeal.spanSingleton (𝓞 F)⁰ (a : F) * (I : FractionalIdeal (𝓞 F)⁰ F))
    (x : {x : F // x ∈ (I : FractionalIdeal (𝓞 F)⁰ F)}) :
    (idealMulEquiv I J a hJ x).val = a * x := rfl

private theorem idealMulEquiv_coeff (I J : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (a : Fˣ)
    (hJ : (J : FractionalIdeal (𝓞 F)⁰ F) =
      FractionalIdeal.spanSingleton (𝓞 F)⁰ (a : F) * (I : FractionalIdeal (𝓞 F)⁰ F))
    (x : {x : F // x ∈ (I : FractionalIdeal (𝓞 F)⁰ F)}) :
    integralElementIdeal J (idealMulEquiv I J a hJ x) = integralElementIdeal I x := by
  apply FractionalIdeal.coeIdeal_injective (K := F)
  change (integralElementIdeal J (idealMulEquiv I J a hJ x) : FractionalIdeal (𝓞 F)⁰ F) =
    (integralElementIdeal I x : FractionalIdeal (𝓞 F)⁰ F)
  rw [integralElementIdeal_coe, integralElementIdeal_coe, idealMulEquiv_val,
    ← FractionalIdeal.spanSingleton_mul_spanSingleton]
  have hJu : J = (toPrincipalIdeal (𝓞 F) F a) * I := by
    apply Units.ext
    simpa using hJ
  rw [hJu]
  simp only [Units.val_mul, Units.val_inv_eq_inv_val]
  have h : FractionalIdeal.spanSingleton (𝓞 F)⁰ (a : F) =
    (toPrincipalIdeal (𝓞 F) F a : FractionalIdeal (𝓞 F)⁰ F) := (coe_toPrincipalIdeal a).symm
  rw [h, ← Units.val_mul, ← Units.val_inv_eq_inv_val]
  have hinv : ↑(((toPrincipalIdeal (𝓞 F) F) a * I)⁻¹) =
      (↑((toPrincipalIdeal (𝓞 F) F) a)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) * ↑I⁻¹ := by
    simp [mul_comm]
  rw [hinv]
  calc
    _ = FractionalIdeal.spanSingleton (𝓞 F)⁰ (x : F) *
      (↑((toPrincipalIdeal (𝓞 F) F) a) * ↑((toPrincipalIdeal (𝓞 F) F) a)⁻¹) * ↑I⁻¹ := by ring
    _ = _ := by simp [← Units.val_mul]

private theorem norm_pos (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    0 < (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℝ) := by
  exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _)
    (Ne.symm (fun h => Units.ne_zero I (FractionalIdeal.absNorm_eq_zero_iff.mp h)))

 def normShape (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (t : ℝ) (h : RayCoset.logHyperplane F) (v : InfinitePlace F) : ℝ :=
  (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℝ) ^
    (-1 / (Module.finrank ℚ F : ℝ)) * RayTheta.q F t h v

private theorem exists_normShape_shift
    (I J : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (a : Fˣ)
    (hJ : (J : FractionalIdeal (𝓞 F)⁰ F) =
      FractionalIdeal.spanSingleton (𝓞 F)⁰ (a : F) * (I : FractionalIdeal (𝓞 F)⁰ F)) :
    ∃ d : RayCoset.logHyperplane F, ∀ t h v,
      normShape I t (h + d) v = normShape J t h v * v (a : F) := by
  classical
  let N : ℝ := (|(Algebra.norm ℚ) (a : F)| : ℚ)
  have hN : 0 < N := by
    dsimp [N]
    exact_mod_cast abs_pos.mpr (Algebra.norm_ne_zero_iff.mpr (Units.ne_zero a))
  have ha : ∀ v : InfinitePlace F, 0 < v (a : F) :=
    fun v => InfinitePlace.pos_iff.mpr (Units.ne_zero a)
  have hlog : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (a : F)) =
      Real.log N := by
    have h := congrArg Real.log (InfinitePlace.prod_eq_abs_norm (a : F))
    simpa only [Real.log_prod (fun v _ => pow_ne_zero _ (ha v).ne'), Real.log_pow, N] using h
  have hn : (Module.finrank ℚ F : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F)).ne'
  let d : RayCoset.logHyperplane F := ⟨fun v => Real.log (v (a : F)) -
    Real.log N / (Module.finrank ℚ F : ℝ), by
      change RayCoset.weightedLogSum F _ = 0
      simp only [RayCoset.weightedLogSum, LinearMap.sum_apply, LinearMap.smul_apply,
        LinearMap.proj_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
        ← Finset.sum_mul, hlog]
      have hmult : ∑ v : InfinitePlace F, (v.mult : ℝ) = Module.finrank ℚ F := by
        exact_mod_cast (InfinitePlace.sum_mult_eq : ∑ v : InfinitePlace F, v.mult = Module.finrank ℚ F)
      rw [hmult]
      field_simp
      ring⟩
  refine ⟨d, ?_⟩
  intro t h v
  have habs : (FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 F)⁰ F) : ℝ) =
      N * (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℝ) := by
    rw [hJ, map_mul, FractionalIdeal.absNorm_span_singleton]
    simp [N]
  have he : Real.exp ((d : InfinitePlace F → ℝ) v) =
      v (a : F) * N ^ (-1 / (Module.finrank ℚ F : ℝ)) := by
    dsimp [d]
    rw [Real.exp_sub, Real.exp_log (ha v), Real.rpow_def_of_pos hN]
    rw [div_eq_mul_inv, ← Real.exp_neg]
    congr 2
    ring
  unfold normShape RayTheta.q
  rw [habs, Real.mul_rpow hN.le (norm_pos I).le]
  change _ * (_ * Real.exp ((h : InfinitePlace F → ℝ) v + (d : InfinitePlace F → ℝ) v)) = _
  rw [Real.exp_add, he]
  ring

private theorem weighted_series_covariance
    (I J : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (a : Fˣ)
    (hJ : (J : FractionalIdeal (𝓞 F)⁰ F) =
      FractionalIdeal.spanSingleton (𝓞 F)⁰ (a : F) * (I : FractionalIdeal (𝓞 F)⁰ F))
    (η : Ideal (𝓞 F) → ℂ) :
    ∃ d : RayCoset.logHyperplane F, ∀ t h,
      (∑' x : {x : F // x ∈ (J : FractionalIdeal (𝓞 F)⁰ F)},
        η (integralElementIdeal J x) * Theta.mixedGaussian F x.val (normShape J t h)) =
      ∑' x : {x : F // x ∈ (I : FractionalIdeal (𝓞 F)⁰ F)},
        η (integralElementIdeal I x) * Theta.mixedGaussian F x.val (normShape I t (h + d)) := by
  obtain ⟨d, hd⟩ := exists_normShape_shift I J a hJ
  refine ⟨d, ?_⟩
  intro t h
  rw [← (idealMulEquiv I J a hJ).tsum_eq]
  apply tsum_congr
  intro x
  rw [idealMulEquiv_coeff, idealMulEquiv_val]
  congr 1
  unfold Theta.mixedGaussian
  congr 3
  apply Finset.sum_congr rfl
  intro v _
  rw [map_mul, hd]
  ring

private theorem gaussian_normShape (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {t : ℝ} (ht : 0 < t) (h : RayCoset.logHyperplane F) (x : F) :
    RayParity.gδ F ∅ (RayParity.Q F (RayTheta.q F t h)
      ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℝ) ^
        (-1 / (Module.finrank ℚ F : ℝ)) • Theta.traceEmbedding F x)) =
      Theta.mixedGaussian F x (normShape I t h) := by
  apply gaussian_scale
  · intro v
    exact (mul_pos (Real.rpow_pos_of_pos ht _) (Real.exp_pos _)).ne'
  · exact (Real.rpow_pos_of_pos (norm_pos I) _).ne'

private theorem exists_principal_of_class_eq
    (I J : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (hc : ClassGroup.mk F I = ClassGroup.mk F J) :
    ∃ a : Fˣ, (J : FractionalIdeal (𝓞 F)⁰ F) =
      FractionalIdeal.spanSingleton (𝓞 F)⁰ (a : F) * (I : FractionalIdeal (𝓞 F)⁰ F) := by
  have h : (ClassGroup.equiv F) (ClassGroup.mk F I) =
      (ClassGroup.equiv F) (ClassGroup.mk F J) := congrArg (ClassGroup.equiv F) hc
  simp only [ClassGroup.equiv_mk, QuotientGroup.mk'_eq_mk', MonoidHom.mem_range] at h
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := h
  refine ⟨a, ?_⟩
  have he := congrArg (fun u : (FractionalIdeal (𝓞 F)⁰ F)ˣ => (u : FractionalIdeal (𝓞 F)⁰ F)) ha
  simpa [mul_comm] using he.symm

theorem weightedIdealBlock_class_invariant
    (hF : NumberField.IsTotallyComplex F)
    {m : Ideal (𝓞 F)} (hm : m ≠ ⊥) (hmt : m ≠ ⊤)
    (η : DedekindZetaZeroFree.RayClassCharacter F m)
    (I J : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (hclass : ClassGroup.mk F I = ClassGroup.mk F J)
    (u : ℝ) (hu : 0 < u) :
    weightedIdealBlock hF hm hmt η I u =
      weightedIdealBlock hF hm hmt η J u := by
  obtain ⟨a, ha⟩ := exists_principal_of_class_eq I J hclass
  obtain ⟨d, hd⟩ := weighted_series_covariance I J a ha η
  have hpoint : ∀ h : RayCoset.logHyperplane F,
      weightedIntegrand η J u h = weightedIntegrand η I u (h + d) := by
    intro h
    unfold weightedIntegrand
    simp_rw [gaussian_normShape _ hu]
    exact hd u h
  unfold weightedIdealBlock
  rw [if_pos hu, if_pos hu]
  change _ * (∫ h in RayCoset.rayUnitHalfOpenDomain F m hm,
    weightedIntegrand η I u h ∂Theta.normalizedLogHaar F) =
      _ * (∫ h in RayCoset.rayUnitHalfOpenDomain F m hm,
    weightedIntegrand η J u h ∂Theta.normalizedLogHaar F)
  have hint : (∫ h in RayCoset.rayUnitHalfOpenDomain F m hm,
      weightedIntegrand η J u h ∂Theta.normalizedLogHaar F) =
    ∫ h in RayCoset.rayUnitHalfOpenDomain F m hm,
      weightedIntegrand η I u (h+d) ∂Theta.normalizedLogHaar F :=
    integral_congr_ae (Filter.Eventually.of_forall hpoint)
  rw [hint]
  rw [periodic_translation_without_continuity F m hm (weightedIntegrand η I u)
    (weighted_periodic η I u hu) d]

end DedekindZetaZeroFree.Hecke.Theta

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.LogarithmicAveragePoissonInversion
section







noncomputable section

open scoped NumberField nonZeroDivisors
open DedekindZetaZeroFree.AbelianQuotient

namespace DedekindZetaZeroFree.Hecke.Theta

variable (F : Type) [Field F] [NumberField F]

theorem topLogIdealAverage_poisson
    (htop : (⊤ : Ideal (𝓞 F)) ≠ ⊥)
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (t : ℝ) (ht : 0 < t) :
    topLogIdealAverage F htop I (1 / t) =
      (t : ℂ) * topLogIdealAverage F htop
        (DedekindZetaZeroFree.AbelianQuotient.Theta.traceDualIdealUnit F I) t := by
  have hpoint (h : RayCoset.logHyperplane F) :
      centeredLogIdealTheta F I (1 / t) h =
        (t : ℂ) * centeredLogIdealTheta F
          (DedekindZetaZeroFree.AbelianQuotient.Theta.traceDualIdealUnit F I) t (-h) := by
    rw [centeredLogIdealTheta_eq_mixedRadialTheta F I (1 / t) (one_div_pos.mpr ht),
      DedekindZetaZeroFree.AbelianQuotient.Theta.mixedRadialTheta_poisson F I t ht,
      centeredLogIdealTheta_eq_mixedRadialTheta F _ t ht, map_neg]
  unfold topLogIdealAverage
  simp_rw [hpoint]
  rw [MeasureTheory.integral_const_mul]
  rw [← mul_assoc, mul_comm _ (t : ℂ), mul_assoc]
  congr 1
  exact topLogIdealAverage_reflection F htop _ t ht

end DedekindZetaZeroFree.Hecke.Theta

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Unfolding.RayClasses.DualGaussianNormalization
section








/-
https://github.com/LeanPool/lean-pool
Revision: 68aa6ee63d20ad76bcc15f595adfc72949991f06.
-/

noncomputable section
open Classical
open scoped NumberField nonZeroDivisors
open DedekindZetaZeroFree.AbelianQuotient

namespace DedekindZetaZeroFree.Hecke.Theta

variable {F : Type} [Field F] [NumberField F]

private theorem dual_Q_smul (q : NumberField.InfinitePlace F → ℝ)
    (c : ℝ) (x : NumberField.mixedEmbedding.euclidean.mixedSpace F) :
    RayParity.Q F q (c • x) = RayParity.Q F (fun v => c * q v) x := by
  apply (Theta.traceToMixed F).injective
  simp only [RayParity.Q, ContinuousLinearEquiv.apply_symm_apply, map_smul]
  ext v <;> simp [NumberField.mixedEmbedding.mixedSpaceOfRealSpace] <;> ring

private theorem dual_gaussian_conjugation
    (q : NumberField.InfinitePlace F → ℝ) (hq : ∀ v, q v ≠ 0)
    (x : NumberField.mixedEmbedding.euclidean.mixedSpace F) :
    RayParity.gδ F ∅ (RayParity.Q F q (Theta.traceConjugation F x)) =
      RayParity.gδ F ∅ (RayParity.Q F q x) := by
  simp only [RayParity.gδ, Finset.prod_empty, one_mul]
  rw [RayParity.Q_eq_traceRadialScale F q hq,
    RayParity.Q_eq_traceRadialScale F q hq,
    ← Theta.traceConjugation_traceRadialScale]
  simp only [Theta.latticeGaussian, LinearIsometryEquiv.norm_map]

private theorem dual_norm (m a : Ideal (𝓞 F)) (hm : m ≠ ⊥) (ha : a ≠ ⊥) :
    (FractionalIdeal.absNorm (Theta.traceDualIdealUnit F
      (rayIdealFractionalIdeal F a ha * rayIdealFractionalIdeal F m hm) :
        FractionalIdeal (𝓞 F)⁰ F) : ℝ) =
      (conductorNorm F m * (Ideal.absNorm a : ℝ))⁻¹ := by
  rw [Theta.absNorm_traceDualIdealUnit, Theta.absNorm_traceDual_one]
  simp only [Units.val_mul, map_mul, rayIdealFractionalIdeal_coe,
    FractionalIdeal.coeIdeal_absNorm]
  push_cast
  unfold conductorNorm
  ring

private theorem dual_radial_scale (A N u r : ℝ) (hA : 0 < A)
    (hN : 0 < N) (hu : 0 < u) :
    u ^ r * (N ^ (-r))⁻¹ = (u / A) ^ r * ((A * N)⁻¹) ^ (-r) := by
  rw [Real.div_rpow hu.le hA.le, Real.inv_rpow (mul_pos hA hN).le,
    Real.rpow_neg (mul_pos hA hN).le, inv_inv,
    Real.mul_rpow hA.le hN.le, Real.rpow_neg hN.le, inv_inv]
  field_simp

theorem coprimeIdealDualKernel_eq_conductorGaussian
    (hF : NumberField.IsTotallyComplex F)
    (m a : Ideal (𝓞 F)) (hm : m ≠ ⊥) (ha : a ≠ ⊥)
    (hcop : a ⊔ m = ⊤) (hmt : m ≠ ⊤)
    (u : ℝ) (hu : 0 < u)
    (β : {β : F // β ∈ (Theta.traceDualIdealUnit F
      (rayIdealFractionalIdeal F a ha * rayIdealFractionalIdeal F m hm) :
        FractionalIdeal (𝓞 F)⁰ F)})
    (h : RayCoset.logHyperplane F) :
    RayParity.gδ F ∅ (RayParity.Q F (RayTheta.q F u (-h))
      (((Ideal.absNorm a : ℝ) ^ (-(Module.finrank ℚ F : ℝ)⁻¹))⁻¹ •
        Theta.traceConjugation F (Theta.traceEmbedding F β.val))) =
    RayParity.gδ F ∅ (RayParity.Q F
      (RayTheta.q F (u / conductorNorm F m) (-h))
      ((FractionalIdeal.absNorm (Theta.traceDualIdealUnit F
        (rayIdealFractionalIdeal F a ha * rayIdealFractionalIdeal F m hm) :
          FractionalIdeal (𝓞 F)⁰ F) : ℝ) ^
        (-1 / (Module.finrank ℚ F : ℝ)) • Theta.traceEmbedding F β.val)) := by
  have hn : 0 < (Ideal.absNorm a : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr ha)
  have hA := conductorNorm_pos hm
  have hq : ∀ v, RayTheta.q F u (-h) v ≠ 0 := by
    intro v
    exact (mul_pos (Real.rpow_pos_of_pos hu _) (Real.exp_pos _)).ne'
  rw [← LinearIsometryEquiv.map_smul]
  rw [dual_gaussian_conjugation _ hq]
  rw [dual_Q_smul, dual_Q_smul, dual_norm m a hm ha]
  congr 2
  funext v
  simp only [RayTheta.q]
  have hs := dual_radial_scale (conductorNorm F m) (Ideal.absNorm a : ℝ) u
    (Module.finrank ℚ F : ℝ)⁻¹ hA hn hu
  simp only [neg_div, one_div] at *
  calc
    _ = (u ^ (Module.finrank ℚ F : ℝ)⁻¹ *
      ((Ideal.absNorm a : ℝ) ^ (-(Module.finrank ℚ F : ℝ)⁻¹))⁻¹) *
        Real.exp ((-h).val v) := by ring
    _ = _ := by rw [hs]; ring

theorem conductorScale_div_modulusCovolume
    (hF : NumberField.IsTotallyComplex F)
    (m : Ideal (𝓞 F)) (hm : m ≠ ⊥) :
    conductorScale F m / RayCoset.modulusCovolume F m =
      1 / Real.sqrt (Ideal.absNorm m : ℝ) := by
  have hn : 0 < (Ideal.absNorm m : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hm)
  have hd : 0 < |(NumberField.discr F : ℝ)| :=
    abs_pos.mpr (by exact_mod_cast NumberField.discr_ne_zero F)
  simp only [conductorScale, conductorNorm, RayCoset.modulusCovolume,
    Theta.covolume_traceIdealLattice, Units.val_one, map_one, Rat.cast_one, one_mul]
  rw [Real.sqrt_mul (le_of_lt hd)]
  have hs := Real.sq_sqrt (le_of_lt hn)
  have hspos := Real.sqrt_pos.mpr hn
  have hdpos := Real.sqrt_pos.mpr hd
  field_simp
  nlinarith

theorem rayTheta_dual_fiber_eq_conjugateWeightedIdealBlock
    (hF : NumberField.IsTotallyComplex F)
    (m : Ideal (𝓞 F)) (hm : m ≠ ⊥) (hmt : m ≠ ⊤)
    (η : DedekindZetaZeroFree.RayClassCharacter F m) (hprim : η.IsPrimitive) :
    letI : Finite (𝓞 F ⧸ m) := m.finiteQuotientOfFreeOfNeBot hm
    letI : Fintype (𝓞 F ⧸ m) := Fintype.ofFinite _
    letI := rayTraceQuotientModule m hm
    ∀ (β₀ : ((m : FractionalIdeal (𝓞 F)⁰ F)⁻¹ *
        codifferentFractionalIdeal F).coeToSubmodule)
      (hgen : Function.Bijective (LinearMap.toSpanSingleton (𝓞 F ⧸ m)
        (rayTraceQuotient m)
        (fractionalIdealQuotientMk _ (codifferentFractionalIdeal F) β₀)))
      (b : Ideal (𝓞 F)) (hb : b ≠ ⊥) (hbcop : m ⊔ b = ⊤)
      (hbimage : (b : FractionalIdeal (𝓞 F)⁰ F) =
        FractionalIdeal.spanSingleton (𝓞 F)⁰ (β₀ : F) *
          (m : FractionalIdeal (𝓞 F)⁰ F) * (codifferentFractionalIdeal F)⁻¹)
      (e₀ : AddChar (𝓞 F ⧸ m) ℂ)
      (he₀ : e₀ = rayTraceGeneratorChar m hm
        (fractionalIdealQuotientMk _ (codifferentFractionalIdeal F) β₀))
      (τ : ℂ)
      (hτ : τ = finiteRingGaussSum e₀
        ((Units.coeHom ℂ).comp (residueRayCharacter hF hm hmt η)))
      (a : Ideal (𝓞 F)) (ha : a ≠ ⊥) (hcop : a ⊔ m = ⊤)
      (E : RayCharacterData F m hm η)
      (D : RayThetaRepresentatives F m hm) (u : ℝ) (hu : 0 < u),
      letI : Fintype (RayIdealClass F m hm) := Fintype.ofFinite _
      (∑ c ∈ Finset.univ.filter (fun c : RayIdealClass F m hm =>
        rayToOrdinary F m hm c = (ClassGroup.mk F
          (rayIdealFractionalIdeal F a ha))⁻¹),
        E.ψ c * RayTheta.gδDual (D.coset c) ∅ u) =
        (τ * η b / (RayCoset.modulusCovolume F m : ℂ)) *
          weightedIdealBlock hF hm hmt (conjugateRayCharacter η)
            (Theta.traceDualIdealUnit F
              (rayIdealFractionalIdeal F a ha * rayIdealFractionalIdeal F m hm))
            (u / conductorNorm F m) := by
  intro β₀ hgen b hb hbcop hbimage e₀ he₀ τ hτ a ha hcop E D u hu
  let J := Theta.traceDualIdealUnit F
    (rayIdealFractionalIdeal F a ha * rayIdealFractionalIdeal F m hm)
  have hv : 0 < u / conductorNorm F m := div_pos hu (conductorNorm_pos hm)
  rw [rayTheta_dual_fiber_eq_residuePacketIntegral hF m a hm ha hcop hmt η E D u hu]
  have hpacket := coprimeIdealResiduePacket_eq_gauss_conjugate_coefficient
    hF m hm hmt η hprim β₀ hgen b hb hbcop hbimage e₀ he₀ τ hτ a ha hcop E
  have hkernel := coprimeIdealDualKernel_eq_conductorGaussian
    hF m a hm ha hcop hmt u hu
  have hsum : ∀ h : RayCoset.logHyperplane F,
      (∑' β : {β : F // β ∈ (J : FractionalIdeal (𝓞 F)⁰ F)},
        coprimeIdealResiduePacket hF m a hm ha hcop hmt η E β *
          coprimeIdealDualKernel m a hm ha u h β) =
      (τ * η b) * ∑' β : {β : F // β ∈ (J : FractionalIdeal (𝓞 F)⁰ F)},
        conjugateRayCharacter η (integralElementIdeal J β) *
          RayParity.gδ F ∅ (RayParity.Q F
            (RayTheta.q F (u / conductorNorm F m) (-h))
            ((FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 F)⁰ F) : ℝ) ^
              (-1 / (Module.finrank ℚ F : ℝ)) • Theta.traceEmbedding F β.val)) := by
    intro h
    rw [← tsum_mul_left]
    apply tsum_congr
    intro β
    rw [hpacket β]
    unfold coprimeIdealDualKernel
    rw [hkernel β h, conjugateRayCharacter_apply]
    ring
  dsimp only [J] at hsum
  simp_rw [hsum]
  rw [MeasureTheory.integral_const_mul]
  have hneg : weightedIdealBlockNeg hF hm hmt (conjugateRayCharacter η) J
      (u / conductorNorm F m) =
      weightedIdealBlock hF hm hmt (conjugateRayCharacter η) J
        (u / conductorNorm F m) :=
    weightedIdealBlockNeg_eq_weightedIdealBlock hF hm hmt
      (conjugateRayCharacter η) J (u / conductorNorm F m) hv
  rw [← hneg, weightedIdealBlockNeg, if_pos hv]
  dsimp only [J]
  ring

end DedekindZetaZeroFree.Hecke.Theta

end

end

-- Begin source: DedekindZetaZeroFree.Theta.RayClasses.RamifiedDualConjugacy
section








noncomputable section

open scoped NumberField nonZeroDivisors
open DedekindZetaZeroFree.AbelianQuotient

namespace DedekindZetaZeroFree.Hecke.Theta

variable {F : Type} [Field F] [instNF : NumberField F]
variable {m : Ideal (𝓞 F)} {hm : m ≠ ⊥}
variable {η : DedekindZetaZeroFree.RayClassCharacter F m}

include instNF

 noncomputable def barData {η : DedekindZetaZeroFree.RayClassCharacter F m}
    (χ : RayCharacterData F m hm η) : RayCharacterData F m hm (conjugateRayCharacter η) where
  ψ := (starRingEnd ℂ).toMonoidHom.comp χ.ψ
  descent := by
    intro I
    rw [conjugateRayCharacter_apply, χ.descent]
    cases rayIdealClass F m hm I <;> simp
  principal_iff := by
    rw [conjugateRayCharacter_isPrincipal_iff, χ.principal_iff]
    constructor
    · intro h
      simp [h]
    · intro h
      apply MonoidHom.ext
      intro c
      have hc := DFunLike.congr_fun h c
      simpa using congrArg (starRingEnd ℂ) hc

private theorem primal_sum (hF : NumberField.IsTotallyComplex F) (hmt : m ≠ ⊤)
    (η : DedekindZetaZeroFree.RayClassCharacter F m)
    (χ : RayCharacterData F m hm η) (D : RayThetaRepresentatives F m hm)
    (u : ℝ) (hu : 0 < u) :
    letI : Fintype (RayIdealClass F m hm) := Fintype.ofFinite _
    letI : Fintype (ClassGroup (𝓞 F)) := Fintype.ofFinite _
    (∑ c, χ.ψ c * RayTheta.fδ (D.coset c) ∅ u) =
      ∑ C, weightedIdealBlock hF hm hmt η
        (FractionalIdeal.mk0 F (inverseOrdinaryClassCoprimeRepresentative F m hm C)) u := by
  classical
  letI : Fintype (RayIdealClass F m hm) := Fintype.ofFinite _
  letI : Fintype (ClassGroup (𝓞 F)) := Fintype.ofFinite _
  rw [← Finset.sum_fiberwise Finset.univ (rayToOrdinary F m hm)]
  apply Finset.sum_congr rfl
  intro C hC
  let a := inverseOrdinaryClassCoprimeRepresentative F m hm C
  have ha : (a : Ideal (𝓞 F)) ≠ ⊥ := nonZeroDivisors.ne_zero a.property
  have hclass : ClassGroup.mk F (rayIdealFractionalIdeal F (a : Ideal (𝓞 F)) ha) = C⁻¹ :=
    mk_inverseOrdinaryClassCoprimeRepresentative F m hm C
  have haeq : rayIdealFractionalIdeal F (a : Ideal (𝓞 F)) ha = FractionalIdeal.mk0 F a := by
    apply Units.ext
    rfl
  simpa only [haeq, a, mk_inverseOrdinaryClassCoprimeRepresentative, inv_inv] using
    rayTheta_primal_fiber_eq_weightedIdealBlock hF m (a : Ideal (𝓞 F)) hm ha
      (inverseOrdinaryClassCoprimeRepresentative_coprime F m hm C) hmt η χ D u hu

private theorem uniform_aux (hF : NumberField.IsTotallyComplex F) (hmt : m ≠ ⊤)
    {η : DedekindZetaZeroFree.RayClassCharacter F m}
    (χ : RayCharacterData F m hm η) (hprim : η.IsPrimitive) :
    ∃ w : ℂ, w ≠ 0 ∧ ‖w‖ = 1 ∧
      ∀ (D : RayThetaRepresentatives F m hm) (t : ℝ), 0 < t →
        normalizedRayDualTheta D χ.ψ t = w * normalizedRayConjugateTheta D χ.ψ t := by
  classical
  letI : Finite (𝓞 F ⧸ m) := m.finiteQuotientOfFreeOfNeBot hm
  letI : Fintype (𝓞 F ⧸ m) := Fintype.ofFinite _
  letI := rayTraceQuotientModule m hm
  obtain ⟨β, b, hlift, hβ, hb, hcop, himage, _⟩ :=
    rayTraceQuotientGenerator_exists_coprime_lift m hm hmt
  have hgen : Function.Bijective (LinearMap.toSpanSingleton (𝓞 F ⧸ m)
      (rayTraceQuotient m) (fractionalIdealQuotientMk _ (codifferentFractionalIdeal F) β)) := by
    rw [hlift]
    exact rayTraceQuotientGenerator_bijective m hm
  have hbimage : (b : FractionalIdeal (𝓞 F)⁰ F) =
      FractionalIdeal.spanSingleton (𝓞 F)⁰ (β : F) *
        (m : FractionalIdeal (𝓞 F)⁰ F) * (codifferentFractionalIdeal F)⁻¹ := by
    simpa only [rayDifferentFrac, rayCodifferent, codifferentFractionalIdeal,
      traceDualFractionalIdeal] using himage
  let e := rayTraceGeneratorChar m hm
    (fractionalIdealQuotientMk _ (codifferentFractionalIdeal F) β)
  let τ := finiteRingGaussSum e ((Units.coeHom ℂ).comp (residueRayCharacter hF hm hmt η))
  let w := rayNormalizedGaussFactor m η b τ
  have hw : ‖w‖ = 1 := rayNormalizedGaussFactor_norm_eq_one hF m hm hmt η hprim
    β hgen b hb hcop hbimage e rfl τ rfl
  refine ⟨w, norm_ne_zero_iff.mp (by rw [hw]; exact one_ne_zero), hw, ?_⟩
  intro D t ht
  letI : Fintype (RayIdealClass F m hm) := Fintype.ofFinite _
  letI : Fintype (ClassGroup (𝓞 F)) := Fintype.ofFinite _
  have hp : 0 < t / conductorScale F m := div_pos ht (conductorScale_pos hm)
  have hd : 0 < conductorScale F m * t := mul_pos (conductorScale_pos hm) ht
  have hparam : conductorScale F m * t / conductorNorm F m = t / conductorScale F m := by
    rw [← conductorScale_sq hm]
    field_simp
    <;> ring
  let B := fun C : ClassGroup (𝓞 F) => weightedIdealBlock hF hm hmt (conjugateRayCharacter η)
    (FractionalIdeal.mk0 F (inverseOrdinaryClassCoprimeRepresentative F m hm C))
    (t / conductorScale F m)
  have hprimal : normalizedRayConjugateTheta D χ.ψ t =
      (4 : ℂ) ^ NumberField.InfinitePlace.nrComplexPlaces F * ∑ C, B C := by
    unfold normalizedRayConjugateTheta
    rw [show (∑ c, (starRingEnd ℂ) (χ.ψ c) * RayTheta.fδ (D.coset c) ∅ (t / conductorScale F m)) =
      ∑ C, B C from primal_sum hF hmt (conjugateRayCharacter η) (barData χ) D _ hp]
  have hdual : (∑ c, χ.ψ c * RayTheta.gδDual (D.coset c) ∅ (conductorScale F m * t)) =
      (τ * η b / (RayCoset.modulusCovolume F m : ℂ)) * ∑ C, B C := by
    rw [← Finset.sum_fiberwise Finset.univ (rayToOrdinary F m hm)]
    calc
      _ = ∑ C, (τ * η b / (RayCoset.modulusCovolume F m : ℂ)) *
          B (ramifiedTraceDualClassEquiv F m hm C) := by
        apply Finset.sum_congr rfl
        intro C hC
        let a := inverseOrdinaryClassCoprimeRepresentative F m hm C
        have ha : (a : Ideal (𝓞 F)) ≠ ⊥ := nonZeroDivisors.ne_zero a.property
        have hclass : ClassGroup.mk F (rayIdealFractionalIdeal F (a : Ideal (𝓞 F)) ha) = C⁻¹ :=
          mk_inverseOrdinaryClassCoprimeRepresentative F m hm C
        have hfiber := rayTheta_dual_fiber_eq_conjugateWeightedIdealBlock hF m hm hmt η hprim
          β hgen b hb hcop hbimage e rfl τ rfl (a : Ideal (𝓞 F)) ha
          (inverseOrdinaryClassCoprimeRepresentative_coprime F m hm C) χ D _ hd
        rw [hclass, inv_inv, hparam] at hfiber
        rw [hfiber]
        congr 1
        exact weightedIdealBlock_class_invariant hF hm hmt (conjugateRayCharacter η) _ _
          (mk_traceDual_mul_modulus_inverseOrdinaryClassCoprimeRepresentative F m hm C) _ hp
      _ = _ := by
        rw [← Finset.mul_sum, (ramifiedTraceDualClassEquiv F m hm).sum_comp B]
  have hfactor : (conductorScale F m : ℂ) *
      (τ * η b / (RayCoset.modulusCovolume F m : ℂ)) = w := by
    have hc := congrArg (fun x : ℝ => (x : ℂ)) (conductorScale_div_modulusCovolume hF m hm)
    push_cast at hc
    dsimp [w, rayNormalizedGaussFactor]
    calc
      _ = (τ * η b) * ((conductorScale F m : ℂ) / (RayCoset.modulusCovolume F m : ℂ)) := by ring
      _ = _ := by rw [hc]; ring
  rw [hprimal]
  unfold normalizedRayDualTheta
  rw [hdual]
  calc
    _ = (4 : ℂ) ^ NumberField.InfinitePlace.nrComplexPlaces F *
      ((conductorScale F m : ℂ) * (τ * η b / (RayCoset.modulusCovolume F m : ℂ))) * ∑ C, B C := by ring
    _ = _ := by rw [hfactor]; ring

theorem normalizedRayDualTheta_eq_ramified_conjugate
    (hF : NumberField.IsTotallyComplex F) (hmt : m ≠ ⊤)
    (D : RayThetaRepresentatives F m hm) (χ : RayCharacterData F m hm η)
    (hprim : η.IsPrimitive) (hη : ¬ η.IsPrincipal) :
    ∃ w : ℂ, w ≠ 0 ∧ ∀ t : ℝ, 0 < t →
      normalizedRayDualTheta D χ.ψ t = w * normalizedRayConjugateTheta D χ.ψ t := by
  obtain ⟨w, hw, _, hdual⟩ := uniform_aux hF hmt χ hprim
  exact ⟨w, hw, hdual D⟩

end DedekindZetaZeroFree.Hecke.Theta

end

end

-- Begin source: DedekindZetaZeroFree.Theta.RayClasses.UnramifiedDualConjugacy
section















noncomputable section

open scoped NumberField
open DedekindZetaZeroFree.AbelianQuotient

namespace DedekindZetaZeroFree.Hecke.Theta

variable {F : Type} [Field F] [NumberField F]
variable {m : Ideal (𝓞 F)} {hm : m ≠ ⊥}
variable {η : DedekindZetaZeroFree.RayClassCharacter F m}

theorem normalizedRayDualTheta_eq_unramified_conjugate
    (hF : NumberField.IsTotallyComplex F) (htop : m = ⊤)
    (D : RayThetaRepresentatives F m hm) (χ : RayCharacterData F m hm η)
    (hη : ¬ η.IsPrincipal) :
    ∃ w : ℂ, w ≠ 0 ∧ ∀ t : ℝ, 0 < t →
      normalizedRayDualTheta D χ.ψ t = w * normalizedRayConjugateTheta D χ.ψ t := by
  classical
  subst m
  letI : Fintype (RayIdealClass F ⊤ hm) := Fintype.ofFinite _
  let E := topRayClassEquivClassGroup F hF hm
  let d := E.symm (DedekindZetaZeroFree.Hecke.principalTraceDualClass F)
  let I := fun c : RayIdealClass F ⊤ hm =>
    rayIdealFractionalIdeal F (D.coset c).a (D.coset c).ideal_ne_bot
  let B := fun (t : ℝ) (c : RayIdealClass F ⊤ hm) =>
    topLogIdealAverage F hm (I c) t
  let a := conductorScale F (⊤ : Ideal (𝓞 F))
  have ha : 0 < a := conductorScale_pos hm
  have hscale : a = Real.sqrt |(NumberField.discr F : ℝ)| := by
    simp [a, conductorScale, conductorNorm, Int.cast_abs]
  have hψ : ∀ c, ‖χ.ψ c‖ = 1 :=
    rayCharacterDescent_norm_eq_one hm η χ.ψ χ.descent
  refine ⟨χ.ψ (d⁻¹), weightedInvolution_factor_ne_zero χ.ψ hψ d, ?_⟩
  intro t ht
  have hprimal (c : RayIdealClass F ⊤ hm) (u : ℝ) (hu : 0 < u) :
      RayTheta.fδ (D.coset c) ∅ (u / a) = B u c := by
    rw [hscale]
    exact topPrimal_eq_topLogIdealAverage F (D.coset c) (D.modulus_eq c) hm u hu
  have hclass (c : RayIdealClass F ⊤ hm) :
      ClassGroup.mk F (DedekindZetaZeroFree.AbelianQuotient.Theta.traceDualIdealUnit F (I c)) =
        ClassGroup.mk F (I (weightedInverseClassEquiv d c)) := by
    rw [DedekindZetaZeroFree.Hecke.mk_traceDualIdealUnit,
      topRayClassEquivClassGroup_representatives F hF hm D c,
      topRayClassEquivClassGroup_representatives F hF hm D
        (weightedInverseClassEquiv d c)]
    simp only [weightedInverseClassEquiv_apply, map_mul, map_inv, inv_inv, mul_inv_rev]
    have hd : E d = DedekindZetaZeroFree.Hecke.principalTraceDualClass F := E.apply_symm_apply _
    change DedekindZetaZeroFree.Hecke.principalTraceDualClass F * E c = E c * E d
    rw [hd, mul_comm]
  have hdual (c : RayIdealClass F ⊤ hm) :
      (a : ℂ) * RayTheta.gδDual (D.coset c) ∅ (a * t) =
        B t (weightedInverseClassEquiv d c) := by
    have hfe := RayTheta.fδ_one_div (D.coset c) ∅ (a * t) (mul_pos ha ht)
    simp only [RayParity.εδ, Finset.card_empty, pow_zero, one_mul,
      Complex.ofReal_mul] at hfe
    have harg : 1 / (a * t) = (1 / t) / a := by ring
    rw [harg, hprimal c (1 / t) (one_div_pos.mpr ht)] at hfe
    have hp := topLogIdealAverage_poisson F hm (I c) t ht
    have hi := topLogIdealAverage_class_invariant F hm
      (DedekindZetaZeroFree.AbelianQuotient.Theta.traceDualIdealUnit F (I c))
      (I (weightedInverseClassEquiv d c)) t ht (hclass c)
    rw [hi] at hp
    apply mul_left_cancel₀ (show (t : ℂ) ≠ 0 by exact_mod_cast ht.ne')
    calc
      (t : ℂ) * ((a : ℂ) * RayTheta.gδDual (D.coset c) ∅ (a * t)) = B (1 / t) c := by
        rw [hfe]
        ring
      _ = (t : ℂ) * B t (weightedInverseClassEquiv d c) := hp
  change (4 : ℂ) ^ NumberField.InfinitePlace.nrComplexPlaces F * (a : ℂ) *
      (∑ c, χ.ψ c * RayTheta.gδDual (D.coset c) ∅ (a * t)) =
    χ.ψ (d⁻¹) * ((4 : ℂ) ^ NumberField.InfinitePlace.nrComplexPlaces F *
      ∑ c, (starRingEnd ℂ) (χ.ψ c) * RayTheta.fδ (D.coset c) ∅ (t / a))
  rw [mul_assoc, Finset.mul_sum]
  simp_rw [← mul_assoc (a : ℂ), mul_comm (a : ℂ) (χ.ψ _),
    mul_assoc (χ.ψ _), hdual, hprimal _ t ht]
  rw [weightedInvolution_sum χ.ψ hψ d (B t)]
  ring

end DedekindZetaZeroFree.Hecke.Theta

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Profiles.UniformMixedThetaTail
section









noncomputable section

open Classical NumberField NumberField.InfinitePlace
open NumberField.mixedEmbedding.fundamentalCone
open scoped nonZeroDivisors

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable (K : Type*) [Field K] [NumberField K]

private theorem continuous_angularLift : Continuous (angularLift K) := by
  apply continuous_pi
  intro v
  by_cases h : v = NumberField.Units.dirichletUnitTheorem.w₀
  · simpa [angularLift, h] using (continuous_const : Continuous (fun _ : Angular K => (0 : ℝ)))
  · simpa [angularLift, h] using (continuous_apply (⟨v,h⟩ : {v : InfinitePlace K // v ≠ NumberField.Units.dirichletUnitTheorem.w₀}))
private theorem continuous_radialLift : Continuous (radialLift K) := by
  apply continuous_pi
  intro v
  by_cases h : v = NumberField.Units.dirichletUnitTheorem.w₀
  · change Continuous (fun x : ℝ => if v = NumberField.Units.dirichletUnitTheorem.w₀ then x else 0)
    simp only [if_pos h]
    fun_prop
  · simpa [radialLift, h] using (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
private theorem continuousOn_shape (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
  ContinuousOn (fun p : ℝ × Angular K => mixedThetaShape K I p.1 p.2)
    (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
  apply (continuous_expMapBasis K).comp_continuousOn
  apply ((continuous_angularLift K).comp continuous_snd).continuousOn.add
  apply (continuous_radialLift K).comp_continuousOn
  apply ContinuousOn.div_const
  apply ContinuousOn.sub _ continuousOn_const
  apply Real.continuousOn_log.comp continuous_fst.continuousOn
  intro p hp
  exact ne_of_gt hp.1
private theorem continuous_scale_family :
  Continuous (fun p : (InfinitePlace K → ℝ) × NumberField.mixedEmbedding.euclidean.mixedSpace K =>
    (traceToMixed K).symm (NumberField.mixedEmbedding.mixedSpaceOfRealSpace p.1 * traceToMixed K p.2)) := by
  apply (traceToMixed K).symm.continuous.comp
  apply Continuous.mul _ ((traceToMixed K).continuous.comp continuous_snd)
  exact (NumberField.mixedEmbedding.mixedSpaceOfRealSpace (K := K)).continuous.comp continuous_fst
private theorem uniform_lower_scale
    (T : Set (InfinitePlace K → ℝ)) (hT : IsCompact T)
    (hpos : ∀ q ∈ T, ∀ v, q v ≠ 0) :
    ∃ d : ℝ, 0 < d ∧ ∀ q, ∀ hq : q ∈ T, ∀ x : NumberField.mixedEmbedding.euclidean.mixedSpace K,
      d * ‖x‖ ≤ ‖traceRadialScale K q (hpos q hq) x‖ := by
  let E := NumberField.mixedEmbedding.euclidean.mixedSpace K
  let F : (InfinitePlace K → ℝ) × E → E := fun p =>
    (traceToMixed K).symm (NumberField.mixedEmbedding.mixedSpaceOfRealSpace p.1 * traceToMixed K p.2)
  have hc : IsCompact (T ×ˢ Metric.sphere (0 : E) 1) := hT.prod (isCompact_sphere _ _)
  obtain ⟨d, hd, hbound⟩ := hc.exists_forall_le' (continuous_scale_family K).norm.continuousOn (a := 0) (by
    intro p hp
    have heq : F p = traceRadialScale K p.1 (hpos _ hp.1) p.2 := by
      apply (traceToMixed K).injective
      simp [F, traceToMixed_traceRadialScale]
    change 0 < ‖F p‖
    rw [heq, norm_pos_iff]
    intro hz
    have : p.2 = 0 := (traceRadialScale K p.1 (hpos _ hp.1)).injective (by simpa using hz)
    have hs : dist p.2 0 = 1 := hp.2
    rw [this, dist_self] at hs
    norm_num at hs)
  refine ⟨d, hd, ?_⟩
  intro q hq x
  by_cases hx : x = 0
  · simp [hx]
  have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hy : ‖(‖x‖⁻¹ : ℝ) • x‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hnorm.ne']
  have hb := hbound (q, (‖x‖⁻¹ : ℝ) • x) ⟨hq, by simpa [Metric.mem_sphere, dist_eq_norm] using hy⟩
  have heq : F (q, (‖x‖⁻¹ : ℝ) • x) = traceRadialScale K q (hpos q hq) ((‖x‖⁻¹ : ℝ) • x) := by
    apply (traceToMixed K).injective
    simp [F, traceToMixed_traceRadialScale]
  change d ≤ ‖F (q, (‖x‖⁻¹ : ℝ) • x)‖ at hb
  rw [heq, map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))] at hb
  calc
    d * ‖x‖ ≤ (‖x‖⁻¹ * ‖traceRadialScale K q (hpos q hq) x‖) * ‖x‖ := mul_le_mul_of_nonneg_right hb (norm_nonneg _)
    _ = _ := by field_simp
private theorem theta_tsum_fixed (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (q : InfinitePlace K → ℝ) (hq : ∀ v, q v ≠ 0) :
    fractionalShapeIdealTheta K I q hq =
      ∑' x : traceIdealLattice K I, latticeGaussian Real.pi (traceRadialScale K q hq x) := by
  let e : traceIdealLattice K I ≃ shapeIdealLattice K I q hq := {
    toFun := fun x => ⟨traceRadialScale K q hq x, by
      change (traceRadialScale K q hq).symm (traceRadialScale K q hq x) ∈ traceIdealLattice K I
      simpa using x.prop⟩
    invFun := fun x => ⟨(traceRadialScale K q hq).symm x, x.prop⟩
    left_inv := fun x => by ext; simp
    right_inv := fun x => by ext; simp }
  exact (e.tsum_eq (fun x => latticeGaussian Real.pi (x : NumberField.mixedEmbedding.euclidean.mixedSpace K))).symm

private theorem shape_radial (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (t : ℝ) (ht : 0 < t) (u : Angular K) :
    mixedThetaShape K I t u = t ^ (1 / (Module.finrank ℚ K : ℝ)) • mixedThetaShape K I 1 u := by
  let n : ℝ := Module.finrank ℚ K
  have hshape (s : ℝ) : mixedThetaShape K I s u =
      Real.exp ((Real.log s - Real.log (mixedThetaCovolume K I)) / n) • expMapBasis (angularLift K u) := by
    rw [mixedThetaShape, expMapBasis_apply'']
    congr 1
    · simp [angularLift, radialLift, n]
    · congr 1
      funext v
      by_cases hv : v = NumberField.Units.dirichletUnitTheorem.w₀
      · simp [angularLift, radialLift, hv]
      · simp [angularLift, radialLift, hv]
  rw [hshape t, hshape 1, smul_smul, Real.rpow_def_of_pos ht, ← Real.exp_add]
  congr 2
  simp only [Real.log_one]
  ring
set_option maxHeartbeats 800000 in
private theorem scale_shape_radial (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (t : ℝ) (ht : 0 < t) (u : Angular K)
    (x : NumberField.mixedEmbedding.euclidean.mixedSpace K) :
    traceRadialScale K (mixedThetaShape K I t u) (fun v => ne_of_gt (expMapBasis_pos _ v)) x =
    t ^ (1 / (Module.finrank ℚ K : ℝ)) •
      traceRadialScale K (mixedThetaShape K I 1 u) (fun v => ne_of_gt (expMapBasis_pos _ v)) x := by
  apply (traceToMixed K).injective
  simp only [traceToMixed_traceRadialScale, map_smul]
  rw [shape_radial K I t ht u, map_smul, smul_mul_assoc]

set_option maxHeartbeats 3000000 in

theorem mixedRadialTheta_uniform_exponential_tail
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (S : Set (Angular K)) (hS : IsCompact S) :
    ∃ B b : ℝ, 0 < B ∧ 0 < b ∧
      ∀ t : ℝ, 1 ≤ t → ∀ u ∈ S,
        ‖mixedRadialTheta K I t u - 1‖ ≤
          B * Real.exp (-b * t ^ (2 / (Module.finrank ℚ K : ℝ))) := by
  let L := traceIdealLattice K I
  let E := NumberField.mixedEmbedding.euclidean.mixedSpace K
  let X := {x : L // x ≠ 0}
  let T := (mixedThetaShape K I 1) '' S
  have hT : IsCompact T := by
    apply hS.image_of_continuousOn
    change ContinuousOn (fun u => expMapBasis (angularLift K u + radialLift K ((Real.log 1 - Real.log (mixedThetaCovolume K I)) / (Module.finrank ℚ K : ℝ)))) S
    exact ((continuous_expMapBasis K).comp ((continuous_angularLift K).add continuous_const)).continuousOn
  have hn : ∀ q ∈ T, ∀ v, q v ≠ 0 := by
    intro q hq v
    obtain ⟨u, hu, rfl⟩ := hq
    exact ne_of_gt (expMapBasis_pos _ _)
  obtain ⟨d, hd, hb⟩ := uniform_lower_scale K T hT hn
  obtain ⟨η, hη, hgap⟩ := DedekindZetaZeroFree.thetaTranslateGap L (0 : E)
  let c := Real.pi * d ^ 2
  let p := 2 / (Module.finrank ℚ K : ℝ)
  have hc : 0 < c := mul_pos Real.pi_pos (sq_pos_of_pos hd)
  have hp : 0 < p := div_pos (by norm_num) (Nat.cast_pos.mpr (Module.finrank_pos (R := ℚ) (M := K)))
  let F : ℝ → Angular K → X → ℂ := fun t u x => latticeGaussian Real.pi
    (traceRadialScale K (mixedThetaShape K I t u) (fun v => ne_of_gt (expMapBasis_pos _ v)) (x.val : E))
  have hs : Summable (fun x : X => Real.exp (-(c / 2) * ‖(x.val : E)‖ ^ 2)) := by
    have hh := ((summable_latticeGaussian L (half_pos hc)).norm).subtype (fun x => x ≠ 0)
    change Summable (fun x : {x : L // x ≠ 0} => Real.exp (-(c / 2) * ‖(x.val : E)‖ ^ 2))
    simpa only [Function.comp_def, norm_latticeGaussian] using hh
  have hg : ∀ x : X, η ≤ ‖(x.val : E)‖ := by
    intro x
    have hxx : (x.val : E) ≠ 0 := fun hz => x.prop (Subtype.ext hz)
    have hgg := hgap x.val (by simpa only [zero_add] using hxx)
    simpa only [zero_add] using hgg
  have hbound : ∀ t : ℝ, 1 ≤ t → ∀ u ∈ S, ∀ x : X,
      ‖F t u x‖ ≤ 1 * Real.exp (-c * t ^ p * ‖(x.val : E)‖ ^ 2) := by
    intro t ht u hu x
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
    change ‖latticeGaussian Real.pi _‖ ≤ _
    rw [norm_latticeGaussian, scale_shape_radial K I t ht0 u, norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _), mul_pow, one_mul]
    have hpow : (t ^ (1 / (Module.finrank ℚ K : ℝ))) ^ 2 = t ^ p := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ht0.le]
      congr 1
      dsimp [p]
      ring
    rw [hpow]
    apply Real.exp_le_exp.mpr
    have hh := hb _ ⟨u, hu, rfl⟩ (x.val : E)
    have hh2 : d ^ 2 * ‖(x.val : E)‖ ^ 2 ≤
        ‖traceRadialScale K (mixedThetaShape K I 1 u) (fun v => ne_of_gt (expMapBasis_pos _ v)) (x.val : E)‖ ^ 2 := by
      simpa only [mul_pow] using (sq_le_sq₀ (mul_nonneg hd.le (norm_nonneg _)) (norm_nonneg _)).mpr hh
    have hmm := mul_le_mul_of_nonneg_left hh2 (mul_nonneg Real.pi_pos.le (Real.rpow_nonneg ht0.le p))
    dsimp [c]
    nlinarith [hmm]
  obtain ⟨B, hB, hres⟩ := DedekindZetaZeroFree.thetaUniformGaussianTail
    (fun x : X => (x.val : E)) S F 1 c p η one_pos hc hp hη hg hs hbound
  refine ⟨B, c * η ^ 2 / 2, hB, div_pos (mul_pos hc (sq_pos_of_pos hη)) (by norm_num), ?_⟩
  intro t ht u hu
  have hres' := hres t ht u hu
  have hfull : Summable (fun x : L => latticeGaussian Real.pi
      (traceRadialScale K (mixedThetaShape K I t u) (fun v => ne_of_gt (expMapBasis_pos _ v)) (x : E))) := by
    let e : L ≃ shapeIdealLattice K I (mixedThetaShape K I t u) (fun v => ne_of_gt (expMapBasis_pos _ v)) := {
      toFun := fun x => ⟨traceRadialScale K (mixedThetaShape K I t u) (fun v => ne_of_gt (expMapBasis_pos _ v)) x, by
        change (traceRadialScale K (mixedThetaShape K I t u) (fun v => ne_of_gt (expMapBasis_pos _ v))).symm (traceRadialScale K (mixedThetaShape K I t u) (fun v => ne_of_gt (expMapBasis_pos _ v)) x) ∈ traceIdealLattice K I
        rw [ContinuousLinearEquiv.symm_apply_apply]
        exact x.prop⟩
      invFun := fun x => ⟨(traceRadialScale K (mixedThetaShape K I t u) (fun v => ne_of_gt (expMapBasis_pos _ v))).symm x, x.prop⟩
      left_inv := fun x => by ext; simp
      right_inv := fun x => by ext; simp }
    exact e.summable_iff.mpr (summable_latticeGaussian _ Real.pi_pos)
  have heq : mixedRadialTheta K I t u - 1 = ∑' x : X, F t u x := by
    rw [mixedRadialTheta, theta_tsum_fixed]
    have hh := hfull.tsum_subtype_add_tsum_subtype_compl ({0} : Set L)
    have hsingle : (∑' x : ↥({0} : Set L), latticeGaussian Real.pi (traceRadialScale K (mixedThetaShape K I t u) (fun v => ne_of_gt (expMapBasis_pos _ v)) (x.val : E))) = latticeGaussian Real.pi (traceRadialScale K (mixedThetaShape K I t u) (fun v => ne_of_gt (expMapBasis_pos _ v)) (0 : L)) :=
      tsum_singleton (0 : L) (fun x : L => latticeGaussian Real.pi (traceRadialScale K (mixedThetaShape K I t u) (fun v => ne_of_gt (expMapBasis_pos _ v)) (x : E)))
    rw [hsingle] at hh
    have hz : latticeGaussian Real.pi (traceRadialScale K (mixedThetaShape K I t u) (fun v => ne_of_gt (expMapBasis_pos _ v)) (0 : L)) = 1 := by
      simp [latticeGaussian]
    rw [hz] at hh
    have he : (∑' x : ↥({0} : Set L)ᶜ, latticeGaussian Real.pi (traceRadialScale K (mixedThetaShape K I t u) (fun v => ne_of_gt (expMapBasis_pos _ v)) (x.val : E))) = ∑' x : X, F t u x := by
      rfl
    rw [he] at hh
    exact sub_eq_iff_eq_add.mpr (by simpa [add_comm] using hh.symm)
  rw [heq]
  exact hres'.2

theorem mixedRadialTheta_hasSumUniformlyOn
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (a b' : ℝ) (ha : 0 < a) (hab : a ≤ b')
    (S : Set (Angular K)) (hS : IsCompact S) :
    HasSumUniformlyOn
      (fun (x : ↥(traceIdealLattice K I)) (p : ℝ × Angular K) ↦
        latticeGaussian Real.pi
          (traceRadialScale K (mixedThetaShape K I p.1 p.2)
            (fun v ↦ ne_of_gt (expMapBasis_pos _ v))
            (x : NumberField.mixedEmbedding.euclidean.mixedSpace K)))
      (fun p : ℝ × Angular K ↦ mixedRadialTheta K I p.1 p.2)
      (Set.Icc a b' ×ˢ S) := by
  let C := Set.Icc a b' ×ˢ S
  have hC : IsCompact C := isCompact_Icc.prod hS
  have hsub : C ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.univ := fun p hp => ⟨lt_of_lt_of_le ha hp.1.1, Set.mem_univ _⟩
  have hc := (continuousOn_shape K I).mono hsub
  let T := (fun p : ℝ × Angular K => mixedThetaShape K I p.1 p.2) '' C
  have hT : IsCompact T := hC.image_of_continuousOn hc
  have hn : ∀ q ∈ T, ∀ v, q v ≠ 0 := by
    intro q hq v
    obtain ⟨p, hp, rfl⟩ := hq
    exact ne_of_gt (expMapBasis_pos _ _)
  obtain ⟨d, hd, hb⟩ := uniform_lower_scale K T hT hn
  have hs := (summable_latticeGaussian (traceIdealLattice K I) (mul_pos Real.pi_pos (sq_pos_of_pos hd))).norm
  have heq : (fun p : ℝ × Angular K => mixedRadialTheta K I p.1 p.2) =
    (fun p => ∑' x : traceIdealLattice K I, latticeGaussian Real.pi
      (traceRadialScale K (mixedThetaShape K I p.1 p.2) (fun v => ne_of_gt (expMapBasis_pos _ v)) x)) := by
    funext p
    exact theta_tsum_fixed K I _ _
  rw [heq]
  apply HasSumUniformlyOn.of_norm_le_summable hs
  intro x p hp
  rw [norm_latticeGaussian, norm_latticeGaussian]
  apply Real.exp_le_exp.mpr
  have hb' := hb _ ⟨p, hp, rfl⟩ x
  have hsquare : d ^ 2 * ‖(x : NumberField.mixedEmbedding.euclidean.mixedSpace K)‖ ^ 2 ≤
    ‖traceRadialScale K (mixedThetaShape K I p.1 p.2) (fun v => ne_of_gt (expMapBasis_pos _ v)) x‖ ^ 2 := by
    have hh := sq_le_sq₀ (mul_nonneg hd.le (norm_nonneg (x : NumberField.mixedEmbedding.euclidean.mixedSpace K))) (norm_nonneg (traceRadialScale K (mixedThetaShape K I p.1 p.2) (fun v => ne_of_gt (expMapBasis_pos _ v)) x))
    simpa only [mul_pow] using hh.mpr hb'
  nlinarith [Real.pi_pos]

private theorem continuousOn_summand (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (x : traceIdealLattice K I) : ContinuousOn
      (fun p : ℝ × Angular K => latticeGaussian Real.pi
        (traceRadialScale K (mixedThetaShape K I p.1 p.2) (fun v => ne_of_gt (expMapBasis_pos _ v)) x))
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
  have heq : (fun p : ℝ × Angular K => traceRadialScale K (mixedThetaShape K I p.1 p.2) (fun v => ne_of_gt (expMapBasis_pos _ v)) x) =
    (fun p => (traceToMixed K).symm (NumberField.mixedEmbedding.mixedSpaceOfRealSpace (mixedThetaShape K I p.1 p.2) * traceToMixed K x)) := by
    funext p
    apply (traceToMixed K).injective
    simp [traceToMixed_traceRadialScale]
  have hgauss : Continuous (latticeGaussian Real.pi (E := NumberField.mixedEmbedding.euclidean.mixedSpace K)) := by
    unfold latticeGaussian
    fun_prop
  apply hgauss.comp_continuousOn
  rw [heq]
  apply (traceToMixed K).symm.continuous.comp_continuousOn
  apply ContinuousOn.mul _ continuousOn_const
  exact NumberField.mixedEmbedding.mixedSpaceOfRealSpace.continuous.comp_continuousOn (continuousOn_shape K I)

theorem continuousOn_mixedRadialTheta
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ContinuousOn (fun p : ℝ × Angular K ↦ mixedRadialTheta K I p.1 p.2)
      (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (Angular K))) := by
  intro p hp
  have hpp : 0 < p.1 := hp.1
  let a := p.1 / 2
  let b := p.1 + 1
  let S := Metric.closedBall p.2 1
  have ha : 0 < a := half_pos hp.1
  have hab : a ≤ b := by dsimp [a, b]; linarith [hpp]
  have hc : ContinuousOn (fun p : ℝ × Angular K => mixedRadialTheta K I p.1 p.2) (Set.Icc a b ×ˢ S) := by
    apply (mixedRadialTheta_hasSumUniformlyOn K I a b ha hab S (isCompact_closedBall _ _)).tendstoUniformlyOn.continuousOn
    apply Filter.Eventually.frequently
    apply Filter.Eventually.of_forall
    intro n
    apply continuousOn_finsetSum
    intro x hx
    apply (continuousOn_summand K I x).mono
    intro q hq
    exact ⟨lt_of_lt_of_le ha hq.1.1, Set.mem_univ _⟩
  apply (hc.continuousAt ?_).continuousWithinAt
  rw [show p = (p.1, p.2) from rfl, nhds_prod_eq]
  exact Filter.Eventually.prod_mk (Icc_mem_nhds (by dsimp [a]; linarith [hpp]) (by dsimp [b]; linarith)) (Metric.closedBall_mem_nhds _ (by norm_num : (0 : ℝ) < 1))

end DedekindZetaZeroFree.AbelianQuotient.Theta

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.AngularAverageClassInvariance
section








open NumberField
open scoped nonZeroDivisors

namespace DedekindZetaZeroFree.Hecke

open DedekindZetaZeroFree.AbelianQuotient.Theta

private theorem continuous_slice (F : Type) [Field F] [NumberField F]
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (t : ℝ) (ht : 0 < t) :
    Continuous (mixedRadialTheta F I t) := by
  change Continuous ((fun p : ℝ × Angular F ↦ mixedRadialTheta F I p.1 p.2) ∘
    (fun u : Angular F ↦ (t, u)))
  exact (continuousOn_mixedRadialTheta F I).comp_continuous
    (continuous_const.prodMk continuous_id) (fun _ ↦ ⟨ht, Set.mem_univ _⟩)

private theorem periodic_slice (F : Type) [Field F] [NumberField F]
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (t : ℝ)
    (z : {v : InfinitePlace F // v ≠ Units.dirichletUnitTheorem.w₀} → ℤ)
    (u : Angular F) :
    mixedRadialTheta F I t (u + fun i => (z i : ℝ)) = mixedRadialTheta F I t u := by
  classical
  have h : angularLift F (u + fun i => (z i : ℝ)) =
      angularLift F u + DedekindZetaZeroFree.Theta.unitCoordinateShift z := by
    ext v
    by_cases hv : v = Units.dirichletUnitTheorem.w₀ <;>
      simp [angularLift, DedekindZetaZeroFree.Theta.unitCoordinateShift, hv]
  simpa only [mixedRadialTheta, mixedThetaShape, h, add_right_comm] using
    fractionalShapeIdealTheta_expMapBasis_add_unitCoordinateShift F I
      (angularLift F u + radialLift F ((Real.log t - Real.log (mixedThetaCovolume F I)) /
        (Module.finrank ℚ F : ℝ))) z

private theorem principal_of_class (F : Type) [Field F] [NumberField F]
    (I J : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (hclass : ClassGroup.mk F I = ClassGroup.mk F J) :
    ∃ a : Fˣ, (J : FractionalIdeal (𝓞 F)⁰ F) =
      FractionalIdeal.spanSingleton (𝓞 F)⁰ (a : F) * (I : FractionalIdeal (𝓞 F)⁰ F) := by
  have hq := congrArg (ClassGroup.equiv F) hclass
  simp only [ClassGroup.equiv_mk, FractionalIdeal.canonicalEquiv_self,
    RingEquiv.toMulEquiv_eq_coe, RingEquiv.coe_monoidHom_refl] at hq
  have hq' : QuotientGroup.mk' (toPrincipalIdeal (𝓞 F) F).range I =
      QuotientGroup.mk' (toPrincipalIdeal (𝓞 F) F).range J := hq
  rw [QuotientGroup.mk'_eq_mk'] at hq'
  rcases hq' with ⟨a, ⟨b, rfl⟩, ha⟩
  refine ⟨b, ?_⟩
  simpa only [Units.val_mul, coe_toPrincipalIdeal, mul_comm] using
    (congrArg (fun U : (FractionalIdeal (𝓞 F)⁰ F)ˣ => (U : FractionalIdeal (𝓞 F)⁰ F)) ha).symm

theorem mixedAngularAverage_class_invariant (F : Type) [Field F] [NumberField F]
    (I J : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (hclass : ClassGroup.mk F I = ClassGroup.mk F J)
    (t : ℝ) (ht : 0 < t) :
    DedekindZetaZeroFree.AbelianQuotient.Theta.mixedAngularAverage F I t =
      DedekindZetaZeroFree.AbelianQuotient.Theta.mixedAngularAverage F J t := by
  classical
  obtain ⟨a, ha⟩ := principal_of_class F I J hclass
  obtain ⟨d, hd⟩ := principalCenteredShapeCovariance F I J a ha
  unfold mixedAngularAverage
  simp_rw [hd t ht]
  exact (periodicCubeIntegral_translation (mixedRadialTheta F I t)
    (continuous_slice F I t ht) (periodic_slice F I t) d).symm

theorem mixedNegAngularAverage_eq_mixedAngularAverage
    (F : Type) [Field F] [NumberField F]
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (t : ℝ) (ht : 0 < t) :
    DedekindZetaZeroFree.AbelianQuotient.Theta.mixedNegAngularAverage F I t =
      DedekindZetaZeroFree.AbelianQuotient.Theta.mixedAngularAverage F I t := by
  classical
  exact periodicCubeIntegral_negation (mixedRadialTheta F I t)
    (continuous_slice F I t ht) (periodic_slice F I t)

end DedekindZetaZeroFree.Hecke

end

-- Begin source: DedekindZetaZeroFree.Theta.Unfolding.MixedConeMellinSummability
section







noncomputable section

open NumberField NumberField.InfinitePlace MeasureTheory
open NumberField.mixedEmbedding.fundamentalCone
open DedekindZetaZeroFree.Theta
open scoped nonZeroDivisors

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable (K : Type*) [Field K] [NumberField K]

theorem summable_integral_norm_mixedMellinGaussian_idealSet
    (J : (Ideal (𝓞 K))⁰) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun a : idealSet K J ↦
      ∫ q : InfinitePlace K → ℝ,
        ‖mixedMellinGaussian K (idealSetElement K J a) s q‖
        ∂Measure.pi (fun _v : InfinitePlace K ↦
          (volume : Measure ℝ).restrict (Set.Ioi 0))) := by
  have hbase := (summable_idealSet_inverseNormPower K J (s := (s.re : ℂ)) hs).norm
  refine (hbase.mul_left ((1 / 2 : ℝ) ^ nrRealPlaces K *
    (1 / 4 : ℝ) ^ nrComplexPlaces K *
    ‖Complex.Gammaℝ (s.re : ℂ)‖ ^ nrRealPlaces K *
    ‖Complex.Gammaℂ (s.re : ℂ)‖ ^ nrComplexPlaces K)).congr fun a ↦ ?_
  rw [integral_norm_mixedMellinGaussian K (idealSetElement K J a) (idealSetElement_ne_zero K J a) s
    (lt_trans zero_lt_one hs)]
  rw [absNorm_idealSetElement K J a]
  rw [← Complex.ofReal_natCast]
  rw [Complex.norm_cpow_eq_rpow_re_of_pos
    (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (idealSetIntNorm_ne_zero K J a)))]
  simp

theorem hasSum_integral_mixedMellinGaussian_idealSet
    (J : (Ideal (𝓞 K))⁰) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun a : idealSet K J ↦
      ∫ q : InfinitePlace K → ℝ,
        mixedMellinGaussian K (idealSetElement K J a) s q
        ∂Measure.pi (fun _v : InfinitePlace K ↦
          (volume : Measure ℝ).restrict (Set.Ioi 0)))
      (((1 / 2 : ℂ) ^ nrRealPlaces K *
          (1 / 4 : ℂ) ^ nrComplexPlaces K *
          Complex.Gammaℝ s ^ nrRealPlaces K *
          Complex.Gammaℂ s ^ nrComplexPlaces K) *
        fundamentalConeZeta K J s) := by
  have h := (hasSum_idealSet_inverseNormPower K J hs).mul_left
    ((1 / 2 : ℂ) ^ nrRealPlaces K *
      (1 / 4 : ℂ) ^ nrComplexPlaces K *
      Complex.Gammaℝ s ^ nrRealPlaces K *
      Complex.Gammaℂ s ^ nrComplexPlaces K)
  refine h.congr_fun fun a ↦ ?_
  rw [integral_mixedMellinGaussian K (idealSetElement K J a) (idealSetElement_ne_zero K J a) s
    (lt_trans zero_lt_one hs)]
  congr 2
  exact_mod_cast absNorm_idealSetElement K J a

end DedekindZetaZeroFree.AbelianQuotient.Theta

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Unfolding.MixedConeMellin
section







noncomputable section

open NumberField NumberField.InfinitePlace MeasureTheory
open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
open DedekindZetaZeroFree.Theta
open scoped nonZeroDivisors

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable (K : Type*) [Field K] [NumberField K]

/-!
The change-of-variables and unit-slab helpers below adapt proof code from
LeanPool/lean-pool, commit 68aa6ee63d20ad76bcc15f595adfc72949991f06,
`CompletedZeta/ConeGaussianRadial.lean` and `IdealThetaUnfolding.lean`.
Copyright (c) 2026 The FLT Project. Released under Apache 2.0;
see `DedekindZetaZeroFree/LICENSE`.
-/

def mixedConeRadialKernel (x : K) (s : ℂ) (y : realSpace K) : ℂ :=
  (mixedRadialJacobian K y : ℂ) * mixedMellinGaussian K x s (expMapBasis y)

private theorem mixedCone_expMapBasis_image_univ :
    expMapBasis '' (Set.univ : Set (realSpace K)) =
      Set.univ.pi (fun _ : InfinitePlace K ↦ Set.Ioi (0 : ℝ)) := by
  ext q
  constructor
  · rintro ⟨x, -, rfl⟩
    exact Set.mem_univ_pi.mpr fun w ↦ expMapBasis_pos x w
  · intro hq
    have htarget : q ∈ expMapBasis.target := hq
    exact ⟨expMapBasis.symm q, Set.mem_univ _, expMapBasis.right_inv htarget⟩

private theorem mixedCone_pi_restrict :
    Measure.pi (fun _ : InfinitePlace K ↦ (volume : Measure ℝ).restrict (Set.Ioi 0)) =
      (volume : Measure (realSpace K)).restrict
        (Set.univ.pi (fun _ : InfinitePlace K ↦ Set.Ioi (0 : ℝ))) := by
  rw [← Measure.restrict_pi_pi, ← MeasureTheory.volume_pi]

theorem integral_mixedConeRadialKernel (x : K) (s : ℂ) :
    (∫ y : realSpace K, mixedConeRadialKernel K x s y) =
      ∫ q : realSpace K, mixedMellinGaussian K x s q
        ∂Measure.pi (fun _ : InfinitePlace K ↦
          (volume : Measure ℝ).restrict (Set.Ioi 0)) := by
  rw [mixedCone_pi_restrict, ← mixedCone_expMapBasis_image_univ]
  symm
  convert setIntegral_expMapBasis_image (K := K) MeasurableSet.univ
    (mixedMellinGaussian K x s) using 1
  simp only [MeasureTheory.setIntegral_univ, mixedConeRadialKernel,
    mixedRadialJacobian, smul_eq_mul, Complex.real_smul,
    mul_comm (b := (Module.finrank ℚ K : ℝ))]

theorem integrable_mixedConeRadialKernel {x : K} (hx : x ≠ 0)
    {s : ℂ} (hs : 0 < s.re) : Integrable (mixedConeRadialKernel K x s) := by
  have h := integrable_mixedMellinGaussian K x hx s hs
  rw [mixedCone_pi_restrict, ← mixedCone_expMapBasis_image_univ] at h
  have h' := (integrableOn_expMapBasis_image_iff (K := K) MeasurableSet.univ
    (mixedMellinGaussian K x s)).mp h
  change Integrable (fun y ↦ (mixedRadialJacobian K y : ℂ) *
    mixedMellinGaussian K x s (expMapBasis y))
  simpa only [integrableOn_univ, mixedConeRadialKernel, mixedRadialJacobian,
    smul_eq_mul, Complex.real_smul, mul_comm (b := (Module.finrank ℚ K : ℝ))] using h'

theorem integral_norm_mixedConeRadialKernel (x : K) (s : ℂ) :
    (∫ y : realSpace K, ‖mixedConeRadialKernel K x s y‖) =
      ∫ q : realSpace K, ‖mixedMellinGaussian K x s q‖
        ∂Measure.pi (fun _ : InfinitePlace K ↦
          (volume : Measure ℝ).restrict (Set.Ioi 0)) := by
  classical
  rw [mixedCone_pi_restrict, ← mixedCone_expMapBasis_image_univ]
  symm
  convert setIntegral_expMapBasis_image (K := K) MeasurableSet.univ
    (fun q ↦ ‖mixedMellinGaussian K x s q‖) using 1
  simp only [setIntegral_univ]
  apply integral_congr_ae
  filter_upwards with y
  have hprod : 0 < ∏ v : {v : InfinitePlace K // IsComplex v}, expMapBasis y v.1 :=
    Finset.prod_pos fun _ _ ↦ expMapBasis_pos _ _
  have hreg := Units.regulator_pos K
  have hpos : 0 ≤ mixedRadialJacobian K y := by
    unfold mixedRadialJacobian
    positivity
  rw [mixedConeRadialKernel, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hpos]
  simp only [smul_eq_mul, mixedRadialJacobian,
    mul_comm (b := (Module.finrank ℚ K : ℝ))]

theorem mixedConeRadialKernel_add_unitCoordinateShift
    (x : K) (s : ℂ) (y : realSpace K) (z : unitShiftIndex K) :
    mixedConeRadialKernel K x s (y + unitCoordinateShift z) =
      mixedConeRadialKernel K
        (((fundamentalUnitForShift z : (𝓞 K)ˣ) : K) * x) s y := by
  simp only [mixedConeRadialKernel, mixedRadialJacobian_mul_mixedMellinGaussian]
  have hrad : (y + unitCoordinateShift z) Units.dirichletUnitTheorem.w₀ =
      y Units.dirichletUnitTheorem.w₀ := by
    simp [unitCoordinateShift]
  rw [hrad, expMapBasis_add_unitCoordinateShift, mixedGaussian_mul_unit]
  rfl

theorem hasSum_integral_norm_mixedConeRadialKernel_unitSlab
    (J : (Ideal (𝓞 K))⁰) (a : idealSet K J)
    {s : ℂ} (hs : 0 < s.re) :
    HasSum (fun z : unitShiftIndex K ↦
      ∫ y in unitFundamentalParamSet K,
        ‖mixedConeRadialKernel K
          (((fundamentalUnitForShift z : (𝓞 K)ˣ) : K) * idealSetElement K J a) s y‖)
      (∫ y : realSpace K, ‖mixedConeRadialKernel K (idealSetElement K J a) s y‖) := by
  classical
  let f : realSpace K → ℝ := fun y ↦
    ‖mixedConeRadialKernel K (idealSetElement K J a) s y‖
  have hf : Integrable f :=
    (integrable_mixedConeRadialKernel K (idealSetElement_ne_zero K J a) hs).norm
  have hp := hasSum_integral_iUnion (f := f)
    (fun z : unitShiftIndex K ↦ measurableSet_unitFundamentalTranslate z)
    pairwise_disjoint_unitFundamentalTranslate (by
      rw [iUnion_unitFundamentalTranslate]
      simpa only [integrableOn_univ] using hf)
  have hp' : HasSum (fun z : unitShiftIndex K ↦
      ∫ y in unitFundamentalTranslate z, f y) (∫ y, f y) := by
    simpa only [iUnion_unitFundamentalTranslate, setIntegral_univ] using hp
  refine hp'.congr_fun fun z ↦ ?_
  rw [setIntegral_unitFundamentalTranslate f z]
  apply setIntegral_congr_fun measurableSet_unitFundamentalParamSet
  intro y _
  exact congrArg norm (mixedConeRadialKernel_add_unitCoordinateShift K
    (idealSetElement K J a) s y z).symm

theorem summable_prod_integral_norm_mixedConeRadialKernel_unitSlab
    (J : (Ideal (𝓞 K))⁰) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun p : idealSet K J × unitShiftIndex K ↦
      ∫ y in unitFundamentalParamSet K,
        ‖mixedConeRadialKernel K
          (((fundamentalUnitForShift p.2 : (𝓞 K)ˣ) : K) * idealSetElement K J p.1) s y‖) := by
  classical
  apply (summable_prod_of_nonneg fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _).mpr
  constructor
  · intro a
    exact (hasSum_integral_norm_mixedConeRadialKernel_unitSlab K J a
      (lt_trans zero_lt_one hs)).summable
  · refine (summable_integral_norm_mixedMellinGaussian_idealSet K J hs).congr fun a ↦ ?_
    rw [(hasSum_integral_norm_mixedConeRadialKernel_unitSlab K J a
      (lt_trans zero_lt_one hs)).tsum_eq, integral_norm_mixedConeRadialKernel]

theorem integral_mixedConeRadialKernel_eq_tsum_unitSlab
    {x : K} (hx : x ≠ 0) {s : ℂ} (hs : 0 < s.re) :
    (∫ y : realSpace K, mixedConeRadialKernel K x s y) =
      ∑' z : unitShiftIndex K, ∫ y in unitFundamentalParamSet K,
        mixedConeRadialKernel K (((fundamentalUnitForShift z : (𝓞 K)ˣ) : K) * x) s y := by
  rw [integral_eq_tsum_setIntegral_add_unitCoordinateShift _
    (integrable_mixedConeRadialKernel K hx hs)]
  apply tsum_congr
  intro z
  apply setIntegral_congr_fun measurableSet_unitFundamentalParamSet
  intro y _
  exact mixedConeRadialKernel_add_unitCoordinateShift K x s y z

open Classical in
noncomputable def coneIdealElementShapeMap
    (J : (Ideal (𝓞 K))⁰)
    (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0)
    (x : ↥(J : Ideal (𝓞 K))) :
    shapeIdealLattice K (FractionalIdeal.mk0 K J) q hq :=
  ⟨traceRadialScale K q hq
      (traceEmbedding K (((x : 𝓞 K) : K))),
      (traceRadialScale_traceEmbedding_mem_shapeIdealLattice
        K (FractionalIdeal.mk0 K J) q hq _).2 (by
          rw [FractionalIdeal.coe_mk0, FractionalIdeal.mem_coeIdeal]
          exact ⟨x, x.prop, rfl⟩)⟩

theorem coneIdealElementShapeMap_bijective
    (J : (Ideal (𝓞 K))⁰)
    (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0) :
    Function.Bijective (coneIdealElementShapeMap K J q hq) := by
  constructor
  · intro x y hxy
    have htrace :
        traceEmbedding K (((x : 𝓞 K) : K)) =
          traceEmbedding K (((y : 𝓞 K) : K)) :=
      (traceRadialScale K q hq).injective (congrArg Subtype.val hxy)
    apply Subtype.ext
    apply RingOfIntegers.coe_injective
    apply mixedEmbedding_injective K
    simpa [traceEmbedding] using congrArg (traceToMixed K) htrace
  · intro v
    have hv :
        (traceRadialScale K q hq).symm (v : mixedEmbedding.euclidean.mixedSpace K) ∈
          traceIdealLattice K (FractionalIdeal.mk0 K J) :=
      v.prop
    obtain ⟨x, hx, hxv⟩ :=
      exists_traceEmbedding_eq_of_mem_traceIdealLattice
        K (FractionalIdeal.mk0 K J) hv
    rw [FractionalIdeal.coe_mk0, FractionalIdeal.mem_coeIdeal] at hx
    obtain ⟨y, hy, hyx⟩ := hx
    refine ⟨⟨y, hy⟩, Subtype.ext ?_⟩
    change traceRadialScale K q hq (traceEmbedding K ((y : 𝓞 K) : K)) = v
    simp_all

noncomputable def coneIdealElementShapeEquiv
    (J : (Ideal (𝓞 K))⁰)
    (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0) :
    ↥(J : Ideal (𝓞 K)) ≃
      shapeIdealLattice K (FractionalIdeal.mk0 K J) q hq :=
  Equiv.ofBijective (coneIdealElementShapeMap K J q hq)
    (coneIdealElementShapeMap_bijective K J q hq)

@[simp]
theorem coneIdealElementShapeEquiv_coe
    (J : (Ideal (𝓞 K))⁰)
    (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0)
    (x : ↥(J : Ideal (𝓞 K))) :
    ((coneIdealElementShapeEquiv K J q hq x :
        shapeIdealLattice K (FractionalIdeal.mk0 K J) q hq) :
      mixedEmbedding.euclidean.mixedSpace K) =
      traceRadialScale K q hq
        (traceEmbedding K (((x : 𝓞 K) : K))) :=
  by rfl

open Classical in
def coneNonzeroEquivSingletonCompl
    (J : (Ideal (𝓞 K))⁰) :
    nonzeroIdealElement K J ≃
      {x : ↥(J : Ideal (𝓞 K)) // x ∉ ({0} : Finset ↥(J : Ideal (𝓞 K)))} where
  toFun x :=
    ⟨⟨x.1, x.2.1⟩, by
      simp only [Finset.mem_singleton]
      intro hx
      exact x.2.2 (congrArg Subtype.val hx)⟩
  invFun x :=
    ⟨x.1.1, x.1.2, by
      intro hx
      apply x.2
      simp_all⟩
  left_inv x := by
    simp
  right_inv x := by
    apply Subtype.ext
    simp

private theorem coneTheta_eq_one_add_nonzero
    (J : (Ideal (𝓞 K))⁰) (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0) :
    fractionalShapeIdealTheta K (FractionalIdeal.mk0 K J) q hq =
      1 + ∑' x : nonzeroIdealElement K J, mixedGaussian K (((x : 𝓞 K) : K)) q := by
  classical
  let f : ↥(J : Ideal (𝓞 K)) → ℂ := fun x ↦ mixedGaussian K (((x : 𝓞 K) : K)) q
  have hsL := summable_latticeTheta
    (shapeIdealLattice K (FractionalIdeal.mk0 K J) q hq) Real.pi_pos
  have hs : Summable f := by
    have h := (Equiv.summable_iff (coneIdealElementShapeEquiv K J q hq)).mpr hsL
    exact h.congr fun x ↦ by
      dsimp only [Function.comp_apply, f]
      rw [coneIdealElementShapeEquiv_coe, ← mixedGaussian_eq_latticeGaussian]
  have heq : fractionalShapeIdealTheta K (FractionalIdeal.mk0 K J) q hq = ∑' x, f x := by
    rw [fractionalShapeIdealTheta, latticeTheta,
      ← (coneIdealElementShapeEquiv K J q hq).tsum_eq]
    apply tsum_congr
    intro x
    rw [coneIdealElementShapeEquiv_coe, ← mixedGaussian_eq_latticeGaussian]
  rw [heq, ← hs.sum_add_tsum_subtype_compl ({0} : Finset ↥(J : Ideal (𝓞 K)))]
  simp only [Finset.sum_singleton]
  have hz : f 0 = 1 := by simp [f, mixedGaussian]
  rw [hz, ← (coneNonzeroEquivSingletonCompl K J).tsum_eq]
  rfl

private theorem coneRadialConstant_ne_zero :
    ((((2 : ℝ)⁻¹ ^ nrComplexPlaces K * (Module.finrank ℚ K : ℝ) *
      Units.regulator K) : ℝ) : ℂ) ≠ 0 := by
  apply Complex.ofReal_ne_zero.mpr
  have hn : 0 < (Module.finrank ℚ K : ℝ) := by exact_mod_cast Module.finrank_pos
  exact (mul_pos (mul_pos (by positivity) hn) (Units.regulator_pos K)).ne'

private theorem cone_tsum_radialKernel
    (J : (Ideal (𝓞 K))⁰) (s : ℂ) (y : realSpace K) :
    (∑' x : nonzeroIdealElement K J, mixedConeRadialKernel K (((x : 𝓞 K) : K)) s y) =
      (((2 : ℝ)⁻¹ ^ nrComplexPlaces K * (Module.finrank ℚ K : ℝ) *
        Units.regulator K : ℝ) : ℂ) *
      (Complex.exp ((Module.finrank ℚ K : ℂ) * s *
        (y Units.dirichletUnitTheorem.w₀ : ℂ)) *
      (fractionalShapeIdealTheta K (FractionalIdeal.mk0 K J) (expMapBasis y)
        (fun w ↦ ne_of_gt (expMapBasis_pos _ w)) - 1)) := by
  rw [coneTheta_eq_one_add_nonzero]
  simp only [add_sub_cancel_left]
  rw [← mul_assoc, ← tsum_mul_left]
  apply tsum_congr
  intro x
  exact mixedRadialJacobian_mul_mixedMellinGaussian K y (((x : 𝓞 K) : K)) s

private theorem cone_summable_integral_norm
    (J : (Ideal (𝓞 K))⁰) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun x : nonzeroIdealElement K J ↦ ∫ y in unitFundamentalParamSet K,
      ‖mixedConeRadialKernel K (((x : 𝓞 K) : K)) s y‖) := by
  rw [← (idealElementMulDecompositionEquiv K J).summable_iff]
  convert summable_prod_integral_norm_mixedConeRadialKernel_unitSlab K J hs using 1
  funext p
  apply setIntegral_congr_fun measurableSet_unitFundamentalParamSet
  intro y _
  rw [idealElementMulDecompositionEquiv_coe]

private theorem cone_integrable_tsum {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} [Countable ι] {F : ι → α → ℂ}
    (hF_int : ∀ i, Integrable (F i) μ)
    (hF_sum : Summable fun i ↦ ∫ a, ‖F i a‖ ∂μ) :
    Integrable (fun a ↦ ∑' i, F i a) μ := by
  let G : ι → α →₁[μ] ℂ := fun i ↦ (hF_int i).toL1 (F i)
  have hnorm (i : ι) : ‖G i‖ = ∫ a, ‖F i a‖ ∂μ := by
    rw [show G i = (hF_int i).toL1 (F i) by rfl,
      Integrable.norm_toL1, integral_norm_eq_lintegral_enorm
        (hF_int i).aestronglyMeasurable]
    simp only [edist_zero_right]
  have hG_norm : Summable fun i ↦ ‖G i‖ := hF_sum.congr fun i ↦ (hnorm i).symm
  have hG_enorm : ∑' i, ‖G i‖ₑ ≠ ⊤ := tsum_enorm_ne_top_iff_summable_norm.mpr hG_norm
  have hcoe : (⇑(∑' i, G i) : α → ℂ) =ᵐ[μ] fun a ↦ ∑' i, F i a := by
    filter_upwards [Lp.coeFn_tsum hG_enorm,
      ae_all_iff.mpr (fun i ↦ (hF_int i).coeFn_toL1)] with a hsum hterm
    exact hsum.trans (tsum_congr fun i ↦ hterm i)
  exact (L1.integrable_coeFn (∑' i, G i)).congr hcoe

theorem integrableOn_fractionalShapeIdealTheta_logMellin
    (J : (Ideal (𝓞 K))⁰) {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn
      (fun y : realSpace K ↦
        Complex.exp ((Module.finrank ℚ K : ℂ) * s *
          (y Units.dirichletUnitTheorem.w₀ : ℂ)) *
          (fractionalShapeIdealTheta K (FractionalIdeal.mk0 K J)
            (expMapBasis y) (fun w ↦ ne_of_gt (expMapBasis_pos _ w)) - 1))
      (unitFundamentalParamSet K) := by
  classical
  letI := countable_nonzeroIdealElement K J
  have hi (x : nonzeroIdealElement K J) : IntegrableOn
      (mixedConeRadialKernel K (((x : 𝓞 K) : K)) s) (unitFundamentalParamSet K) :=
    (integrable_mixedConeRadialKernel K (RingOfIntegers.coe_ne_zero_iff.mpr x.prop.2)
      (lt_trans zero_lt_one hs)).integrableOn
  have ht := cone_integrable_tsum hi (cone_summable_integral_norm K J hs)
  have hscaled := ht.const_mul (
    ((((2 : ℝ)⁻¹ ^ nrComplexPlaces K * (Module.finrank ℚ K : ℝ) *
      Units.regulator K) : ℝ) : ℂ)⁻¹)
  apply IntegrableOn.congr_fun hscaled _ measurableSet_unitFundamentalParamSet
  intro y _
  dsimp only
  rw [cone_tsum_radialKernel, ← mul_assoc, inv_mul_cancel₀ (coneRadialConstant_ne_zero K), one_mul]

private theorem cone_integral_tsum_radialKernel
    (J : (Ideal (𝓞 K))⁰) {s : ℂ} (hs : 1 < s.re) :
    (∫ y in unitFundamentalParamSet K,
      ∑' x : nonzeroIdealElement K J, mixedConeRadialKernel K (((x : 𝓞 K) : K)) s y) =
      ((1 / 2 : ℂ) ^ nrRealPlaces K * (1 / 4 : ℂ) ^ nrComplexPlaces K *
        Complex.Gammaℝ s ^ nrRealPlaces K * Complex.Gammaℂ s ^ nrComplexPlaces K) *
          fundamentalConeZeta K J s := by
  classical
  letI := countable_nonzeroIdealElement K J
  letI := countable_idealSet K J
  have hi (x : nonzeroIdealElement K J) : IntegrableOn
      (mixedConeRadialKernel K (((x : 𝓞 K) : K)) s) (unitFundamentalParamSet K) :=
    (integrable_mixedConeRadialKernel K (RingOfIntegers.coe_ne_zero_iff.mpr x.prop.2)
      (lt_trans zero_lt_one hs)).integrableOn
  rw [← integral_tsum_of_summable_integral_norm hi (cone_summable_integral_norm K J hs),
    ← (idealElementMulDecompositionEquiv K J).tsum_eq]
  have hp : Summable (fun p : idealSet K J × unitShiftIndex K ↦
      ∫ y in unitFundamentalParamSet K,
        mixedConeRadialKernel K
          (((fundamentalUnitForShift p.2 : (𝓞 K)ˣ) : K) * idealSetElement K J p.1) s y) := by
    apply Summable.of_norm_bounded
      (summable_prod_integral_norm_mixedConeRadialKernel_unitSlab K J hs)
    intro p
    exact norm_integral_le_integral_norm _
  have hrewrite : (fun p : idealSet K J × unitShiftIndex K ↦
    ∫ y in unitFundamentalParamSet K,
      mixedConeRadialKernel K (((idealElementMulDecompositionEquiv K J p : 𝓞 K) : K)) s y) =
    (fun p : idealSet K J × unitShiftIndex K ↦
    ∫ y in unitFundamentalParamSet K,
      mixedConeRadialKernel K
        (((fundamentalUnitForShift p.2 : (𝓞 K)ˣ) : K) * idealSetElement K J p.1) s y) := by
    funext p
    apply setIntegral_congr_fun measurableSet_unitFundamentalParamSet
    intro y _
    rw [idealElementMulDecompositionEquiv_coe]
  rw [hrewrite, hp.tsum_prod]
  have hin : (fun a : idealSet K J ↦ ∑' z : unitShiftIndex K,
      ∫ y in unitFundamentalParamSet K,
        mixedConeRadialKernel K
          (((fundamentalUnitForShift z : (𝓞 K)ˣ) : K) * idealSetElement K J a) s y) =
      (fun a : idealSet K J ↦ ∫ q : realSpace K,
        mixedMellinGaussian K (idealSetElement K J a) s q
        ∂Measure.pi (fun _ : InfinitePlace K ↦
          (volume : Measure ℝ).restrict (Set.Ioi 0))) := by
    funext a
    rw [← integral_mixedConeRadialKernel_eq_tsum_unitSlab K
      (idealSetElement_ne_zero K J a) (lt_trans zero_lt_one hs),
      integral_mixedConeRadialKernel]
  rw [hin]
  exact (hasSum_integral_mixedMellinGaussian_idealSet K J hs).tsum_eq

private theorem cone_normalizingCoefficient :
    ((((2 : ℝ)⁻¹ ^ nrComplexPlaces K * (Module.finrank ℚ K : ℝ) *
      Units.regulator K) : ℝ) : ℂ)⁻¹ *
      ((1 / 2 : ℂ) ^ nrRealPlaces K * (1 / 4 : ℂ) ^ nrComplexPlaces K) =
    (2 : ℂ) ^ (-(↑(nrRealPlaces K + nrComplexPlaces K) : ℤ)) /
      ((Module.finrank ℚ K : ℂ) * (Units.regulator K : ℂ)) := by
  push_cast
  rw [zpow_neg, zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0)]
  simp only [zpow_natCast]
  have hfour : (1 / 4 : ℂ) = (2 : ℂ)⁻¹ ^ 2 := by norm_num
  rw [hfour, one_div, inv_pow, ← pow_mul, Nat.mul_comm 2, pow_mul]
  simp only [mul_inv_rev, inv_inv, inv_pow]
  field_simp
  <;> ring

theorem setIntegral_fractionalShapeIdealTheta_logMellin
    (J : (Ideal (𝓞 K))⁰) {s : ℂ} (hs : 1 < s.re) :
    (∫ y : realSpace K in unitFundamentalParamSet K,
      Complex.exp ((Module.finrank ℚ K : ℂ) * s *
        (y Units.dirichletUnitTheorem.w₀ : ℂ)) *
        (fractionalShapeIdealTheta K (FractionalIdeal.mk0 K J)
          (expMapBasis y) (fun w ↦ ne_of_gt (expMapBasis_pos _ w)) - 1)) =
      (2 : ℂ) ^ (-(↑(nrRealPlaces K + nrComplexPlaces K) : ℤ)) /
        ((Module.finrank ℚ K : ℂ) * (Units.regulator K : ℂ)) *
        Complex.Gammaℝ s ^ nrRealPlaces K *
        Complex.Gammaℂ s ^ nrComplexPlaces K *
        fundamentalConeZeta K J s := by
  have hi := cone_integral_tsum_radialKernel K J hs
  simp_rw [cone_tsum_radialKernel] at hi
  rw [integral_const_mul] at hi
  have hi' := congrArg
    (fun z : ℂ ↦
      ((((2 : ℝ)⁻¹ ^ nrComplexPlaces K * (Module.finrank ℚ K : ℝ) *
        Units.regulator K) : ℝ) : ℂ)⁻¹ * z) hi
  rw [← mul_assoc, inv_mul_cancel₀ (coneRadialConstant_ne_zero K), one_mul] at hi'
  calc
    _ = _ := hi'
    _ = _ := by
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc,
        cone_normalizingCoefficient]

end DedekindZetaZeroFree.AbelianQuotient.Theta

end

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Dedekind.GammaFactors
section






namespace DedekindZetaZeroFree.AbelianQuotient

noncomputable section

def zetaGammaFactor (K : Type) [Field K] [NumberField K] (s : ℂ) : ℂ :=
  (((|NumberField.discr K| : ℤ) : ℂ) ^ (s / 2)) *
    Complex.Gammaℝ s ^ NumberField.InfinitePlace.nrRealPlaces K *
    Complex.Gammaℂ s ^ NumberField.InfinitePlace.nrComplexPlaces K

def zetaGammaReciprocal (K : Type) [Field K] [NumberField K] (s : ℂ) : ℂ :=
  (((|NumberField.discr K| : ℤ) : ℂ) ^ (-s / 2)) *
    (Complex.Gammaℝ s)⁻¹ ^ NumberField.InfinitePlace.nrRealPlaces K *
    (Complex.Gammaℂ s)⁻¹ ^ NumberField.InfinitePlace.nrComplexPlaces K

end

end DedekindZetaZeroFree.AbelianQuotient

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Dedekind.ReciprocalGammaFactor
section






namespace DedekindZetaZeroFree.AbelianQuotient

open Complex

theorem zetaGammaReciprocal_differentiable (K : Type) [Field K] [NumberField K] :
    Differentiable ℂ (zetaGammaReciprocal K) := by
  have hc : ((|NumberField.discr K| : ℤ) : ℂ) ≠ 0 := by
    simp [NumberField.discr_ne_zero K]
  unfold zetaGammaReciprocal
  refine Differentiable.mul (Differentiable.mul ?_ ?_) ?_
  · exact (differentiable_id.neg.div_const 2).const_cpow (Or.inl hc)
  · exact (Complex.differentiable_Gammaℝ_inv.pow _)
  · exact (Complex.differentiable_Gammaℂ_inv.pow _)

theorem zetaGammaReciprocal_zero (K : Type) [Field K] [NumberField K] :
    zetaGammaReciprocal K 0 = 0 := by
  have hsum := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank (K := K)
  have hrank : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hGℝ : Complex.Gammaℝ 0 = 0 := by
    rw [Complex.Gammaℝ_eq_zero_iff]; exact ⟨0, by simp⟩
  have hGℂ : Complex.Gammaℂ 0 = 0 := by
    rw [Complex.Gammaℂ_def, (Complex.Gamma_eq_zero_iff 0).mpr ⟨0, by simp⟩, mul_zero]
  unfold zetaGammaReciprocal
  simp only [neg_zero, zero_div, cpow_zero, one_mul, hGℝ, hGℂ, inv_zero]
  rcases eq_or_ne (NumberField.InfinitePlace.nrRealPlaces K) 0 with h1 | h1
  · have h2 : NumberField.InfinitePlace.nrComplexPlaces K ≠ 0 := by
      rw [h1] at hsum; omega
    rw [h1]
    simp only [pow_zero, one_mul]
    exact zero_pow h2
  · rw [zero_pow h1, zero_mul]

theorem zetaGammaReciprocal_mul_factor (K : Type) [Field K] [NumberField K]
    (s : ℂ) (hs : 1 < s.re) :
    zetaGammaReciprocal K s * zetaGammaFactor K s = 1 := by
  have hs0 : 0 < s.re := lt_trans zero_lt_one hs
  have hc : ((|NumberField.discr K| : ℤ) : ℂ) ≠ 0 := by
    simp [NumberField.discr_ne_zero K]
  have hGℝ : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hs0
  have hGℂ : Complex.Gammaℂ s ≠ 0 := by
    rw [Complex.Gammaℂ_def]
    exact mul_ne_zero (mul_ne_zero two_ne_zero (cpow_ne_zero_iff.mpr (Or.inl (by norm_num))))
      (Complex.Gamma_ne_zero_of_re_pos hs0)
  have hc1 : ((|NumberField.discr K| : ℤ) : ℂ) ^ (-s / 2) *
      ((|NumberField.discr K| : ℤ) : ℂ) ^ (s / 2) = 1 := by
    rw [← cpow_add _ _ hc, show -s / 2 + s / 2 = 0 by ring, cpow_zero]
  have hℝ : (Complex.Gammaℝ s)⁻¹ ^ NumberField.InfinitePlace.nrRealPlaces K *
      Complex.Gammaℝ s ^ NumberField.InfinitePlace.nrRealPlaces K = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hGℝ, one_pow]
  have hℂ : (Complex.Gammaℂ s)⁻¹ ^ NumberField.InfinitePlace.nrComplexPlaces K *
      Complex.Gammaℂ s ^ NumberField.InfinitePlace.nrComplexPlaces K = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hGℂ, one_pow]
  unfold zetaGammaReciprocal zetaGammaFactor
  calc (((|NumberField.discr K| : ℤ) : ℂ) ^ (-s / 2) *
        (Complex.Gammaℝ s)⁻¹ ^ NumberField.InfinitePlace.nrRealPlaces K *
        (Complex.Gammaℂ s)⁻¹ ^ NumberField.InfinitePlace.nrComplexPlaces K) *
      (((|NumberField.discr K| : ℤ) : ℂ) ^ (s / 2) *
        Complex.Gammaℝ s ^ NumberField.InfinitePlace.nrRealPlaces K *
        Complex.Gammaℂ s ^ NumberField.InfinitePlace.nrComplexPlaces K)
      = (((|NumberField.discr K| : ℤ) : ℂ) ^ (-s / 2) *
          ((|NumberField.discr K| : ℤ) : ℂ) ^ (s / 2)) *
        ((Complex.Gammaℝ s)⁻¹ ^ NumberField.InfinitePlace.nrRealPlaces K *
          Complex.Gammaℝ s ^ NumberField.InfinitePlace.nrRealPlaces K) *
        ((Complex.Gammaℂ s)⁻¹ ^ NumberField.InfinitePlace.nrComplexPlaces K *
          Complex.Gammaℂ s ^ NumberField.InfinitePlace.nrComplexPlaces K) := by ring
    _ = 1 := by rw [hc1, hℝ, hℂ]; ring

end DedekindZetaZeroFree.AbelianQuotient

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.Completion.ConductorGammaPrefactor
section






namespace DedekindZetaZeroFree.Hecke

open scoped NumberField

noncomputable def normalizedHeckePrefactor (F : Type) [Field F] [NumberField F]
    (m : Ideal (𝓞 F)) (s : ℂ) : ℂ :=
  (((|NumberField.discr F| : ℤ) : ℂ) * (Ideal.absNorm m : ℂ)) ^ (s / 2) *
    Complex.Gammaℂ s ^ NumberField.InfinitePlace.nrComplexPlaces F

end DedekindZetaZeroFree.Hecke

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.CompletionFactor
section






namespace DedekindZetaZeroFree

noncomputable section
open scoped NumberField

def heckeCompletionFactor (F : Type*) [Field F] [NumberField F]
    (𝔪 : Ideal (𝓞 F)) (s : ℂ) : ℂ :=
  (((|NumberField.discr F| : ℤ) : ℂ) * (Ideal.absNorm 𝔪 : ℂ)) ^ (s / 2) *
    Complex.Gammaℂ s ^ NumberField.InfinitePlace.nrComplexPlaces F

private lemma differentiableAt_Gammaℂ {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ Complex.Gammaℂ s := by
  change DifferentiableAt ℂ (fun z => 2 * (2 * (Real.pi : ℂ)) ^ (-z) * Complex.Gamma z) s
  refine DifferentiableAt.mul (DifferentiableAt.mul (differentiableAt_const (2 : ℂ)) ?_)
    (Complex.differentiableAt_Gamma s ?_)
  · exact (differentiableAt_id.neg).const_cpow
      (Or.inl (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
  · intro m h
    have hsre : 0 < s.re := hs
    rw [h] at hsre
    simp at hsre
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith

private lemma Gammaℂ_ne_zero_of_re_pos {s : ℂ} (hs : 0 < s.re) : Complex.Gammaℂ s ≠ 0 := by
  rw [Complex.Gammaℂ_def]
  refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) (Complex.Gamma_ne_zero_of_re_pos hs)
  exact Complex.cpow_ne_zero_iff.mpr
    (Or.inl (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))

private lemma heckeCompletionFactor_base_ne_zero (F : Type*) [Field F] [NumberField F]
    (𝔪 : Ideal (𝓞 F)) (h𝔪 : 𝔪 ≠ ⊥) :
    (((|NumberField.discr F| : ℤ) : ℂ) * (Ideal.absNorm 𝔪 : ℂ)) ≠ 0 := by
  apply mul_ne_zero
  · rw [Int.cast_ne_zero, abs_ne_zero]
    exact NumberField.discr_ne_zero F
  · rw [Nat.cast_ne_zero]
    exact Ideal.absNorm_eq_zero_iff.not.mpr h𝔪

theorem heckeCompletionFactor_ne_zero (F : Type*) [Field F] [NumberField F]
    (𝔪 : Ideal (𝓞 F)) (h𝔪 : 𝔪 ≠ ⊥) (s : ℂ) (hs : 0 < s.re) :
    heckeCompletionFactor F 𝔪 s ≠ 0 := by
  unfold heckeCompletionFactor
  exact mul_ne_zero
    (Complex.cpow_ne_zero_iff.mpr (Or.inl (heckeCompletionFactor_base_ne_zero F 𝔪 h𝔪)))
    (pow_ne_zero _ (Gammaℂ_ne_zero_of_re_pos hs))

theorem differentiableOn_heckeCompletionFactor (F : Type*) [Field F] [NumberField F]
    (𝔪 : Ideal (𝓞 F)) (h𝔪 : 𝔪 ≠ ⊥) :
    DifferentiableOn ℂ (heckeCompletionFactor F 𝔪) {s : ℂ | 0 < s.re} := by
  intro s hs
  unfold heckeCompletionFactor
  refine DifferentiableAt.differentiableWithinAt ?_
  refine DifferentiableAt.mul ?_ ?_
  · exact (differentiableAt_id (𝕜 := ℂ) (x := s)).div_const (2 : ℂ) |>.const_cpow
      (Or.inl (heckeCompletionFactor_base_ne_zero F 𝔪 h𝔪))
  · exact (differentiableAt_Gammaℂ hs).pow _

theorem differentiableOn_inv_heckeCompletionFactor (F : Type*) [Field F] [NumberField F]
    (𝔪 : Ideal (𝓞 F)) (h𝔪 : 𝔪 ≠ ⊥) :
    DifferentiableOn ℂ (fun s => (heckeCompletionFactor F 𝔪 s)⁻¹)
      {s : ℂ | 0 < s.re} := by
  exact (differentiableOn_heckeCompletionFactor F 𝔪 h𝔪).inv
    (fun s hs => heckeCompletionFactor_ne_zero F 𝔪 h𝔪 s hs)

theorem hasSum_div_heckeCompletionFactor (F : Type*) [Field F] [NumberField F]
    (𝔪 : Ideal (𝓞 F)) (h𝔪 : 𝔪 ≠ ⊥) (s : ℂ) (hs : 0 < s.re)
    {ι : Type*} (a : ι → ℂ) (B : ℂ)
    (h : HasSum (fun I => heckeCompletionFactor F 𝔪 s * a I) B) :
    HasSum a (B / heckeCompletionFactor F 𝔪 s) := by
  have hA := heckeCompletionFactor_ne_zero F 𝔪 h𝔪 s hs
  have h' := h.mul_left (heckeCompletionFactor F 𝔪 s)⁻¹
  simpa [div_eq_mul_inv, ← mul_assoc, hA, mul_comm] using h'

end

end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.RayContinuationData
section






namespace DedekindZetaZeroFree

noncomputable section
open scoped NumberField

structure NonprincipalRayHeckeData (F : Type) [Field F] [NumberField F]
    (𝔪 : Ideal (𝓞 F)) (η : RayClassCharacter F 𝔪) where
  L : ℂ → ℂ
  Λ : ℂ → ℂ
  Λdual : ℂ → ℂ
  W : ℂ
  L_holo : DifferentiableOn ℂ L {s | 0 < s.re}
  Λ_entire : Differentiable ℂ Λ
  Λdual_entire : Differentiable ℂ Λdual
  series : ∀ s : ℂ, 1 < s.re →
    HasSum (fun I : Ideal (𝓞 F) => η I * (Ideal.absNorm I : ℂ) ^ (-s)) (L s)
  completed : ∀ s : ℂ, 0 < s.re → Λ s = heckeCompletionFactor F 𝔪 s * L s
  dual_series : ∀ s : ℂ, 1 < s.re →
    HasSum (fun I : Ideal (𝓞 F) => heckeCompletionFactor F 𝔪 s *
      ((starRingEnd ℂ) (η I) * (Ideal.absNorm I : ℂ) ^ (-s))) (Λdual s)
  root_norm : ‖W‖ = 1
  reflection : ∀ s : ℂ, Λ s = W * Λdual (1 - s)
  order_bound : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ s : ℂ,
    ‖Λ s‖ ≤ C * Real.exp (‖s‖ ^ (1 + ε))

structure PrincipalRayHeckeData (F : Type) [Field F] [NumberField F]
    (𝔪 : Ideal (𝓞 F)) (η : RayClassCharacter F 𝔪) where
  L : ℂ → ℂ
  R : ℂ → ℂ
  Λ : ℂ → ℂ
  E : ℂ → ℂ
  L_holo : DifferentiableOn ℂ L {s | 0 < s.re ∧ s ≠ 1}
  R_holo : DifferentiableOn ℂ R {s | 0 < s.re}
  Λ_holo : DifferentiableOn ℂ Λ {s | s ≠ 0 ∧ s ≠ 1}
  E_entire : Differentiable ℂ E
  series : ∀ s : ℂ, 1 < s.re →
    HasSum (fun I : Ideal (𝓞 F) => η I * (Ideal.absNorm I : ℂ) ^ (-s)) (L s)
  completed : ∀ s : ℂ, 0 < s.re → s ≠ 1 →
    Λ s = heckeCompletionFactor F 𝔪 s * L s
  regularized : ∀ s : ℂ, 0 < s.re → s ≠ 1 → R s = (s - 1) * L s
  E_eq : ∀ s : ℂ, 0 < s.re → E s = s * heckeCompletionFactor F 𝔪 s * R s
  reflection : ∀ s : ℂ, s ≠ 0 → s ≠ 1 → Λ s = Λ (1 - s)
  order_bound : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ s : ℂ,
    ‖E s‖ ≤ C * Real.exp (‖s‖ ^ (1 + ε))

end
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.Completion.PrefactorNormalization
section






namespace DedekindZetaZeroFree.Hecke

open scoped NumberField

theorem conductor_real_pos
    (F : Type) [Field F] [NumberField F] (m : Ideal (𝓞 F)) (hm : m ≠ ⊥) :
    0 < (((|NumberField.discr F| : ℤ) : ℝ) * (Ideal.absNorm m : ℝ)) ∧
      (((|NumberField.discr F| : ℤ) : ℂ) * (Ideal.absNorm m : ℂ)) =
        ((((|NumberField.discr F| : ℤ) : ℝ) * (Ideal.absNorm m : ℝ)) : ℂ) := by
  have hd : 0 < ((|NumberField.discr F| : ℤ) : ℝ) := by
    exact_mod_cast abs_pos.mpr (NumberField.discr_ne_zero F)
  have hm' : 0 < (Ideal.absNorm m : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hm)
  exact ⟨mul_pos hd hm', by simp only [Complex.ofReal_mul, Complex.ofReal_intCast,
    Complex.ofReal_natCast]⟩

theorem completed_prefactor_eq_kappa
    (F : Type) [Field F] [NumberField F] (hF : NumberField.IsTotallyComplex F)
    (m : Ideal (𝓞 F)) (s : ℂ) :
    ((((|NumberField.discr F| : ℤ) : ℂ) * (Ideal.absNorm m : ℂ)) ^ (s / 2) *
      Complex.Gammaℂ s ^ NumberField.InfinitePlace.nrComplexPlaces F) =
      (4 : ℂ) ^ NumberField.InfinitePlace.nrComplexPlaces F *
        (((|NumberField.discr F| : ℤ) : ℂ) * (Ideal.absNorm m : ℂ)) ^ (s / 2) *
        DedekindZetaZeroFree.AbelianQuotient.RayParity.κδ F ∅ s := by
  classical
  letI : NumberField.IsTotallyComplex F := hF
  letI : IsEmpty (DedekindZetaZeroFree.AbelianQuotient.RayCoset.RealPlaces F) :=
    ⟨fun v => NumberField.InfinitePlace.not_isReal_iff_isComplex.mpr
      (NumberField.IsTotallyComplex.isComplex v.1) v.2⟩
  have hr : NumberField.InfinitePlace.nrRealPlaces F = 0 := by
    exact Fintype.card_eq_zero
  simp only [DedekindZetaZeroFree.AbelianQuotient.RayParity.κδ, hr, pow_zero,
    inv_one, one_mul, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  have h4 : (4 : ℂ) ^ NumberField.InfinitePlace.nrComplexPlaces F ≠ 0 :=
    pow_ne_zero _ (by norm_num)
  field_simp
  <;> ring

theorem completed_prefactor_ne_zero
    (F : Type) [Field F] [NumberField F] (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (s : ℂ) (hs : 1 < s.re) :
    (((|NumberField.discr F| : ℤ) : ℂ) * (Ideal.absNorm m : ℂ)) ^ (s / 2) *
      Complex.Gammaℂ s ^ NumberField.InfinitePlace.nrComplexPlaces F ≠ 0 := by
  have hA := conductor_real_pos F m hm
  have hA0 : (((|NumberField.discr F| : ℤ) : ℂ) * (Ideal.absNorm m : ℂ)) ≠ 0 := by
    rw [hA.2]
    exact_mod_cast ne_of_gt hA.1
  have hG : Complex.Gammaℂ s ≠ 0 := by
    rw [Complex.Gammaℂ_def]
    apply mul_ne_zero
    · apply mul_ne_zero (by norm_num)
      apply Complex.cpow_ne_zero_iff.mpr
      left
      have hp : (2 * (Real.pi : ℂ)) ≠ 0 := by
        exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      exact hp
    · exact Complex.Gamma_ne_zero_of_re_pos (by linarith)
  exact mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hA0)) (pow_ne_zero _ hG)

end DedekindZetaZeroFree.Hecke

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.ThetaMellinCalibration
section









noncomputable section

open scoped NumberField Classical
open DedekindZetaZeroFree.AbelianQuotient

namespace DedekindZetaZeroFree.Hecke.Theta

variable {F : Type} [Field F] [NumberField F]
variable {m : Ideal (𝓞 F)} {hm : m ≠ ⊥}
variable {η : DedekindZetaZeroFree.RayClassCharacter F m}

private theorem partial_hasSum (hF : NumberField.IsTotallyComplex F)
    (E : RayCoset.Data F) (hEm : E.m = m) (c : RayIdealClass F m hm)
    (hc : rayIdealClass F m hm E.a = some c⁻¹) (s : ℂ) (hs : 1 < s.re) :
    HasSum (fun I : Ideal (𝓞 F) =>
      if rayIdealClass F m hm I = some c then (Ideal.absNorm I : ℂ) ^ (-s) else 0)
      (RayCoset.Zδ E ∅ s) := by
  letI : NumberField.IsTotallyComplex F := hF
  letI : IsEmpty (RayCoset.RealPlaces F) :=
    ⟨fun v => NumberField.InfinitePlace.not_isReal_iff_isComplex.mpr
      (NumberField.IsTotallyComplex.isComplex v.1) v.2⟩
  have hr : NumberField.InfinitePlace.nrRealPlaces F = 0 := Fintype.card_eq_zero
  subst m
  simpa [hr, Finset.univ_eq_empty] using
    DedekindZetaZeroFree.rayParityProjection E c hc s hs

private theorem sum_hasMellin {ι : Type*} (S : Finset ι)
    (f : ι → ℝ → ℂ) (M : ι → ℂ) (s : ℂ)
    (h : ∀ i ∈ S, HasMellin (f i) s (M i)) :
    HasMellin (fun t => ∑ i ∈ S, f i t) s (∑ i ∈ S, M i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [HasMellin, MellinConvergent, mellin]
  | @insert a S ha ih =>
    have hS := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have ha' := h a (Finset.mem_insert_self a S)
    simpa only [Finset.sum_insert ha, ha'.2, hS.2] using hasMellin_add ha'.1 hS.1

private theorem scale_hasMellin {f : ℝ → ℂ} {s M : ℂ} {a : ℝ}
    (ha : 0 < a) (h : HasMellin f s M) :
    HasMellin (fun t => f (t / a)) s ((a : ℂ) ^ s * M) := by
  have he : ((a⁻¹ : ℝ) : ℂ) ^ (-s) = (a : ℂ) ^ s := by
    rw [Complex.ofReal_inv, Complex.inv_cpow_ofReal_nonneg ha.le, Complex.cpow_neg, inv_inv]
  constructor
  · simpa only [div_eq_mul_inv, mul_comm] using
      (MellinConvergent.comp_mul_left (inv_pos.mpr ha)).mpr h.1
  · simpa only [div_eq_mul_inv, mul_comm, smul_eq_mul, he, h.2] using
      mellin_comp_mul_left f s (inv_pos.mpr ha)

private theorem scale_cpow (hm : m ≠ ⊥) (s : ℂ) :
    (conductorScale F m : ℂ) ^ s =
      (((|NumberField.discr F| : ℤ) : ℂ) * (Ideal.absNorm m : ℂ)) ^ (s / 2) := by
  have ha := conductorScale_pos (F := F) hm
  have hpow := Complex.cpow_ofNat_mul' (x := (conductorScale F m : ℂ)) (n := 2)
    (by simp [Complex.arg_ofReal_of_nonneg ha.le, Real.pi_pos])
    (by simp [Complex.arg_ofReal_of_nonneg ha.le, Real.pi_pos.le]) (s / 2)
  have hsq : (conductorScale F m : ℂ) ^ (2 : ℕ) =
      (((|NumberField.discr F| : ℤ) : ℂ) * (Ideal.absNorm m : ℂ)) := by
    rw [← Complex.ofReal_pow, conductorScale_sq hm]
    simp only [conductorNorm, ← Int.cast_abs, Complex.ofReal_mul,
      Complex.ofReal_intCast, Complex.ofReal_natCast]
  rw [hsq] at hpow
  convert hpow using 1 <;> ring

private theorem aggregate_calibration
    (hF : NumberField.IsTotallyComplex F) (D : RayThetaRepresentatives F m hm)
    (w : RayIdealClass F m hm → ℂ) (v : Ideal (𝓞 F) → ℂ)
    (hdescent : ∀ I, v I = match rayIdealClass F m hm I with
      | none => 0 | some c => w c)
    (f : ℝ → ℂ)
    (hf : ∀ t, 0 < t → f t = (4 : ℂ) ^ NumberField.InfinitePlace.nrComplexPlaces F *
      ∑ c : RayIdealClass F m hm, w c *
        (RayTheta.fδ (D.coset c) ∅ (t / conductorScale F m) - RayTheta.f0δ (D.coset c) ∅))
    (s : ℂ) (hs : 1 < s.re) :
    MellinConvergent f s ∧ HasSum (fun I : Ideal (𝓞 F) =>
      normalizedHeckePrefactor F m s * (v I * (Ideal.absNorm I : ℂ) ^ (-s)))
      (mellin f s) := by
  classical
  letI : Fintype (RayIdealClass F m hm) := Fintype.ofFinite _
  let Z := fun c => RayCoset.Zδ (D.coset c) ∅ s
  let g := fun t => ∑ c : RayIdealClass F m hm,
    w c * (RayTheta.fδ (D.coset c) ∅ t - RayTheta.f0δ (D.coset c) ∅)
  have hg : HasMellin g s (RayParity.κδ F ∅ s * ∑ c, w c * Z c) := by
    have h := sum_hasMellin Finset.univ
      (fun c t => w c * (RayTheta.fδ (D.coset c) ∅ t - RayTheta.f0δ (D.coset c) ∅))
      (fun c => w c * (RayParity.κδ F ∅ s * Z c)) s (by
        intro c _
        have h := RayParity.ThetaMellinIntegral.hasMellin (D.coset c) ∅ s hs
        have h' := hasMellin_const_smul h.1 (w c)
        simpa only [smul_eq_mul, h.2] using h')
    convert h using 1
    simp only [Finset.mul_sum, Z]
    congr 1
    ext c
    ring
  have hscaled := scale_hasMellin (conductorScale_pos hm) hg
  have htotal := hasMellin_const_smul hscaled.1
    ((4 : ℂ) ^ NumberField.InfinitePlace.nrComplexPlaces F)
  have hM : HasMellin
      (fun t => (4 : ℂ) ^ NumberField.InfinitePlace.nrComplexPlaces F * g (t / conductorScale F m))
      s (normalizedHeckePrefactor F m s * ∑ c, w c * Z c) := by
    convert htotal using 1
    rw [hscaled.2, scale_cpow hm, normalizedHeckePrefactor,
      completed_prefactor_eq_kappa F hF m s]
    simp only [smul_eq_mul]
    ring
  have heq : (fun t : ℝ => (t : ℂ) ^ (s - 1) • f t) =ᵐ[MeasureTheory.volume.restrict (Set.Ioi 0)]
      (fun t => (t : ℂ) ^ (s - 1) •
        ((4 : ℂ) ^ NumberField.InfinitePlace.nrComplexPlaces F * g (t / conductorScale F m))) := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
    rw [hf t ht]
  have hconv : MellinConvergent f s := hM.1.congr heq.symm
  have hmel : mellin f s = normalizedHeckePrefactor F m s * ∑ c, w c * Z c := by
    rw [mellin, MeasureTheory.integral_congr_ae heq]
    exact hM.2
  have hseries : HasSum (fun I => v I * (Ideal.absNorm I : ℂ) ^ (-s))
      (∑ c, w c * Z c) := by
    have h := hasSum_sum (s := Finset.univ) (fun c _ =>
      (partial_hasSum hF (D.coset c) (D.modulus_eq c) c (D.inverse_class c) s hs).mul_left (w c))
    apply h.congr_fun
    intro I
    rw [hdescent I]
    cases hI : rayIdealClass F m hm I with
    | none => simp [hI]
    | some c => simp [hI, eq_comm]
  refine ⟨hconv, ?_⟩
  rw [hmel]
  exact hseries.mul_left _

theorem normalizedRayTheta_mellin_calibration
    (hF : NumberField.IsTotallyComplex F)
    (D : RayThetaRepresentatives F m hm) (χ : RayCharacterData F m hm η)
    (hη : ¬ η.IsPrincipal) (s : ℂ) (hs : 1 < s.re) :
    MellinConvergent (normalizedRayTheta D χ.ψ) s ∧
      HasSum (fun I : Ideal (𝓞 F) =>
        (((|NumberField.discr F| : ℤ) : ℂ) * (Ideal.absNorm m : ℂ)) ^ (s / 2) *
          Complex.Gammaℂ s ^ NumberField.InfinitePlace.nrComplexPlaces F *
          (η I * (Ideal.absNorm I : ℂ) ^ (-s)))
        (mellin (normalizedRayTheta D χ.ψ) s) := by
  exact aggregate_calibration hF D χ.ψ η χ.descent
    (normalizedRayTheta D χ.ψ)
    (normalizedRayTheta_eq_sub_zero_modes D χ hη) s hs

theorem normalizedRayConjugateTheta_mellin_calibration
    (hF : NumberField.IsTotallyComplex F)
    (D : RayThetaRepresentatives F m hm) (χ : RayCharacterData F m hm η)
    (hη : ¬ η.IsPrincipal) (s : ℂ) (hs : 1 < s.re) :
    MellinConvergent (normalizedRayConjugateTheta D χ.ψ) s ∧
      HasSum (fun I : Ideal (𝓞 F) =>
        (((|NumberField.discr F| : ℤ) : ℂ) * (Ideal.absNorm m : ℂ)) ^ (s / 2) *
          Complex.Gammaℂ s ^ NumberField.InfinitePlace.nrComplexPlaces F *
          ((starRingEnd ℂ) (η I) * (Ideal.absNorm I : ℂ) ^ (-s)))
        (mellin (normalizedRayConjugateTheta D χ.ψ) s) := by
  apply aggregate_calibration hF D (fun c => (starRingEnd ℂ) (χ.ψ c))
    (fun I => (starRingEnd ℂ) (η I)) ?_
    (normalizedRayConjugateTheta D χ.ψ)
    (normalizedRayConjugateTheta_eq_sub_zero_modes D χ hη) s hs
  intro I
  rw [χ.descent I]
  cases rayIdealClass F m hm I <;> simp

end DedekindZetaZeroFree.Hecke.Theta

end

end

-- Begin source: DedekindZetaZeroFree.Theta.RayClasses.KernelNonvanishing
section







namespace DedekindZetaZeroFree.Hecke

open scoped NumberField

theorem rayCharacter_allIdealSeries_tendsto_one
    (F : Type) [Field F] [NumberField F]
    (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (η : DedekindZetaZeroFree.RayClassCharacter F m) :
    Filter.Tendsto (fun σ : ℝ =>
      ∑' I : Ideal (𝓞 F), η I * (Ideal.absNorm I : ℂ) ^ (-(σ : ℂ)))
      Filter.atTop (nhds (1 : ℂ)) := by
  classical
  let g : Ideal (𝓞 F) → ℂ := fun I => if I = ⊤ then 1 else 0
  have hg : (∑' I, g I) = 1 := by simp [g]
  rw [← hg]
  apply tendsto_tsum_of_dominated_convergence
    (DedekindZetaZeroFree.Odlyzko.summable_ideal_absNorm_rpow F (σ := 2) (by norm_num))
  · intro I
    by_cases htop : I = ⊤
    · subst I
      simpa [g, η.map_top'] using
        (Filter.tendsto_const_nhds : Filter.Tendsto (fun _ : ℝ => (1 : ℂ))
          Filter.atTop (nhds 1))
    by_cases hbot : I = ⊥
    · have hzero : η I = 0 := (η.eq_zero_iff' I).mpr (Or.inl hbot)
      simpa [g, htop, hzero] using
        (Filter.tendsto_const_nhds : Filter.Tendsto (fun _ : ℝ => (0 : ℂ))
          Filter.atTop (nhds 0))
    have hn : 1 < (Ideal.absNorm I : ℝ) := by
      have hn0 : Ideal.absNorm I ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp hbot
      have hn1 : Ideal.absNorm I ≠ 1 := mt Ideal.absNorm_eq_one_iff.mp htop
      exact_mod_cast (show 1 < Ideal.absNorm I by omega)
    have hr : Filter.Tendsto (fun σ : ℝ => (Ideal.absNorm I : ℝ) ^ (-σ))
        Filter.atTop (nhds 0) := by
      simp_rw [Real.rpow_def_of_pos (lt_trans zero_lt_one hn)]
      exact Real.tendsto_exp_atBot.comp
        (Filter.tendsto_neg_atTop_atBot.const_mul_atBot (Real.log_pos hn))
    have hc := (Complex.continuous_ofReal.tendsto 0).comp hr
    have heq (σ : ℝ) : (Ideal.absNorm I : ℂ) ^ (-(σ : ℂ)) =
        (((Ideal.absNorm I : ℝ) ^ (-σ) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow (Nat.cast_nonneg _)]
      simp
    simpa only [g, if_neg htop, heq, Function.comp_apply, Complex.ofReal_zero,
      mul_zero] using hc.const_mul (η I)
  · filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with σ hσ
    intro I
    by_cases hbot : I = ⊥
    · have hzero : η I = 0 := (η.eq_zero_iff' I).mpr (Or.inl hbot)
      simp only [hzero, zero_mul, norm_zero]
      positivity
    have hn : 1 ≤ (Ideal.absNorm I : ℝ) := by
      have hn0 : Ideal.absNorm I ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp hbot
      exact_mod_cast (show 1 ≤ Ideal.absNorm I by omega)
    rw [norm_mul]
    have hnorm : ‖(Ideal.absNorm I : ℂ) ^ (-(σ : ℂ))‖ =
        (Ideal.absNorm I : ℝ) ^ (-σ) := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_natCast,
        ← Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    rw [hnorm]
    calc
      ‖η I‖ * (Ideal.absNorm I : ℝ) ^ (-σ) ≤
          1 * (Ideal.absNorm I : ℝ) ^ (-σ) :=
        mul_le_mul_of_nonneg_right (rayClassCharacter_norm_le_one hm η I)
          (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ ≤ (Ideal.absNorm I : ℝ) ^ (-(2 : ℝ)) := by
        rw [one_mul]
        exact Real.rpow_le_rpow_of_exponent_le hn (neg_le_neg hσ)

theorem rayCharacter_allIdealSeries_nonzero_somewhere
    (F : Type) [Field F] [NumberField F]
    (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (η : DedekindZetaZeroFree.RayClassCharacter F m) :
    ∃ σ : ℝ, 1 < σ ∧
      (∑' I : Ideal (𝓞 F), η I * (Ideal.absNorm I : ℂ) ^ (-(σ : ℂ))) ≠ 0 := by
  have hne := (rayCharacter_allIdealSeries_tendsto_one F m hm η).eventually_ne
    (one_ne_zero : (1 : ℂ) ≠ 0)
  obtain ⟨σ, hσ, hn⟩ := ((Filter.eventually_gt_atTop (1 : ℝ)).and hne).exists
  exact ⟨σ, hσ, hn⟩

namespace Theta

theorem normalizedRayTheta_nonzero_somewhere
    (F : Type) [Field F] [NumberField F]
    (hF : NumberField.IsTotallyComplex F)
    (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (η : DedekindZetaZeroFree.RayClassCharacter F m)
    (hnonprincipal : ¬ η.IsPrincipal)
    (D : RayThetaRepresentatives F m hm)
    (χ : RayCharacterData F m hm η) :
    ∃ t : ℝ, 0 < t ∧ normalizedRayTheta D χ.ψ t ≠ 0 := by
  classical
  by_contra h
  have hzero : ∀ t : ℝ, 0 < t → normalizedRayTheta D χ.ψ t = 0 := by
    intro t ht
    by_contra hn
    exact h ⟨t, ht, hn⟩
  obtain ⟨σ, hσ, hL⟩ := rayCharacter_allIdealSeries_nonzero_somewhere F m hm η
  have hs : 1 < (σ : ℂ).re := by simpa using hσ
  have hcal := (normalizedRayTheta_mellin_calibration hF D χ hnonprincipal
    (σ : ℂ) hs).2
  have hmellin : mellin (normalizedRayTheta D χ.ψ) (σ : ℂ) = 0 := by
    unfold mellin
    have heq := MeasureTheory.setIntegral_congr_fun (s := Set.Ioi (0 : ℝ))
      (μ := MeasureTheory.volume) measurableSet_Ioi
      (f := fun t : ℝ => (t : ℂ) ^ ((σ : ℂ) - 1) • normalizedRayTheta D χ.ψ t)
      (g := fun _ : ℝ => (0 : ℂ))
      (fun t ht => by simp only [hzero t ht, smul_zero])
    simpa using heq
  have hprod := hcal.tsum_eq
  rw [tsum_mul_left, hmellin] at hprod
  exact (mul_ne_zero (completed_prefactor_ne_zero F m hm (σ : ℂ) hs) hL) hprod

end Theta

end DedekindZetaZeroFree.Hecke

end

-- Begin source: DedekindZetaZeroFree.Theta.RayClasses.PrimitiveNonprincipalThetaPair
section












namespace DedekindZetaZeroFree.Hecke

open scoped NumberField

theorem primitiveNonprincipalThetaPair
    (F : Type) [Field F] [NumberField F]
    (hF : NumberField.IsTotallyComplex F)
    (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (η : DedekindZetaZeroFree.RayClassCharacter F m)
    (hprim : η.IsPrimitive) (hnon : ¬ η.IsPrincipal) :
    ∃ P : WeakFEPair ℂ,
      P.k = 1 ∧ P.f₀ = 0 ∧ P.g₀ = 0 ∧ ‖P.ε‖ = 1 ∧
      ContinuousOn P.f (Set.Ioi 0) ∧ ContinuousOn P.g (Set.Ioi 0) ∧
      (∀ t : ℝ, 0 < t → P.g t = (starRingEnd ℂ) (P.f t)) ∧
      (∃ C b p : ℝ, 0 < C ∧ 0 < b ∧ 0 < p ∧
        ∀ t : ℝ, 1 ≤ t →
          ‖P.f t‖ ≤ C * Real.exp (-b * t ^ p) ∧
          ‖P.g t‖ ≤ C * Real.exp (-b * t ^ p)) ∧
      (∀ s : ℂ, 1 < s.re →
        MellinConvergent P.f s ∧ MellinConvergent P.g s ∧
        HasSum (fun I : Ideal (𝓞 F) =>
          (((|NumberField.discr F| : ℤ) : ℂ) * (Ideal.absNorm m : ℂ)) ^ (s / 2) *
            Complex.Gammaℂ s ^ NumberField.InfinitePlace.nrComplexPlaces F *
            (η I * (Ideal.absNorm I : ℂ) ^ (-s))) (mellin P.f s) ∧
        HasSum (fun I : Ideal (𝓞 F) =>
          (((|NumberField.discr F| : ℤ) : ℂ) * (Ideal.absNorm m : ℂ)) ^ (s / 2) *
            Complex.Gammaℂ s ^ NumberField.InfinitePlace.nrComplexPlaces F *
            ((starRingEnd ℂ) (η I) * (Ideal.absNorm I : ℂ) ^ (-s))) (mellin P.g s)) := by
  classical
  let D := Theta.chooseRayThetaRepresentatives F m hm
  let χ := Theta.chooseRayCharacterData (hm := hm) η
  obtain ⟨w, hw, hdual⟩ : ∃ w : ℂ, w ≠ 0 ∧ ∀ t : ℝ, 0 < t →
      Theta.normalizedRayDualTheta D χ.ψ t =
        w * Theta.normalizedRayConjugateTheta D χ.ψ t := by
    by_cases htop : m = ⊤
    · exact Theta.normalizedRayDualTheta_eq_unramified_conjugate hF htop D χ hnon
    · exact Theta.normalizedRayDualTheta_eq_ramified_conjugate hF htop D χ hprim hnon
  have hinv (t : ℝ) (ht : 0 < t) :
      Theta.normalizedRayTheta D χ.ψ t =
        w * (t : ℂ)⁻¹ * (starRingEnd ℂ) (Theta.normalizedRayTheta D χ.ψ t⁻¹) := by
    rw [Theta.normalizedRayTheta_one_div D χ.ψ t ht,
      hdual t⁻¹ (inv_pos.mpr ht), Theta.normalizedRayConjugateTheta_eq_conj]
    ring
  have hwnorm : ‖w‖ = 1 := thetaInversionScalar_norm_eq_one _ w hinv
    (Theta.normalizedRayTheta_nonzero_somewhere F hF m hm η hnon D χ)
  have hfe (t : ℝ) (ht : 0 < t) :
      Theta.normalizedRayTheta D χ.ψ (1 / t) =
        w * (t : ℂ) * Theta.normalizedRayConjugateTheta D χ.ψ t := by
    simpa only [one_div, inv_inv, Complex.ofReal_inv] using
      (Theta.normalizedRayTheta_one_div D χ.ψ t⁻¹ (inv_pos.mpr ht)).trans
        (by rw [inv_inv, hdual t ht]; simp only [Complex.ofReal_inv, inv_inv]; ring)
  obtain ⟨hp, C, b, hC, hb, htail⟩ := Theta.normalizedRayTheta_tail_bound D χ hnon
  have hdecay (t : ℝ) (ht : 1 ≤ t) :
      ‖Theta.normalizedRayTheta D χ.ψ t‖ ≤
        C * Real.exp (-b * t ^ (2 / (Module.finrank ℚ F : ℝ))) ∧
      ‖Theta.normalizedRayConjugateTheta D χ.ψ t‖ ≤
        C * Real.exp (-b * t ^ (2 / (Module.finrank ℚ F : ℝ))) :=
    ⟨(htail t ht).1, (htail t ht).2.2⟩
  obtain ⟨P, hfP, hgP, hkP, hwP, haP, hbP, _⟩ :=
    existsStrongFEPair_weight_one
      (Theta.normalizedRayTheta D χ.ψ) (Theta.normalizedRayConjugateTheta D χ.ψ)
      w C b (2 / (Module.finrank ℚ F : ℝ))
      (Theta.normalizedRayTheta_locallyIntegrableOn D χ)
      (Theta.normalizedRayConjugateTheta_locallyIntegrableOn D χ)
      hw hC.le hb hp hfe hdecay
  refine ⟨P, hkP, haP, hbP, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [hwP]
  · rw [hfP]; exact Theta.normalizedRayTheta_continuousOn D χ
  · rw [hgP]; exact Theta.normalizedRayConjugateTheta_continuousOn D χ
  · intro t ht
    rw [hfP, hgP]
    exact Theta.normalizedRayConjugateTheta_eq_conj D χ.ψ t
  · refine ⟨C, b, 2 / (Module.finrank ℚ F : ℝ), hC, hb, hp, ?_⟩
    simpa only [hfP, hgP] using hdecay
  · intro s hs
    rw [hfP, hgP]
    obtain ⟨hf, hsumf⟩ := Theta.normalizedRayTheta_mellin_calibration hF D χ hnon s hs
    obtain ⟨hg, hsumg⟩ := Theta.normalizedRayConjugateTheta_mellin_calibration hF D χ hnon s hs
    exact ⟨hf, hg, hsumf, hsumg⟩

end DedekindZetaZeroFree.Hecke

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.FunctionalEquation.Nonprincipal
section








namespace DedekindZetaZeroFree.Hecke

open scoped NumberField

theorem heckeNonprincipalFunctionalEquation
    (F : Type) [Field F] [NumberField F]
    (hF : NumberField.IsTotallyComplex F)
    (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (η : DedekindZetaZeroFree.RayClassCharacter F m)
    (hprim : η.IsPrimitive) (hnonprincipal : ¬ η.IsPrincipal) :
    ∃ (Λ Λ' : ℂ → ℂ) (W : ℂ),
      Differentiable ℂ Λ ∧ Differentiable ℂ Λ' ∧ ‖W‖ = 1 ∧
      (∀ s : ℂ, 1 < s.re → HasSum (fun I : Ideal (𝓞 F) =>
        (((|NumberField.discr F| : ℤ) : ℂ) * (Ideal.absNorm m : ℂ)) ^ (s / 2) *
          Complex.Gammaℂ s ^ NumberField.InfinitePlace.nrComplexPlaces F *
          (η I * (Ideal.absNorm I : ℂ) ^ (-s))) (Λ s)) ∧
      (∀ s : ℂ, 1 < s.re → HasSum (fun I : Ideal (𝓞 F) =>
        (((|NumberField.discr F| : ℤ) : ℂ) * (Ideal.absNorm m : ℂ)) ^ (s / 2) *
          Complex.Gammaℂ s ^ NumberField.InfinitePlace.nrComplexPlaces F *
          ((starRingEnd ℂ) (η I) * (Ideal.absNorm I : ℂ) ^ (-s))) (Λ' s)) ∧
      (∀ s : ℂ, Λ s = W * Λ' (1 - s)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ s : ℂ,
        ‖Λ s‖ ≤ C * Real.exp (‖s‖ ^ (1 + ε))) := by
  obtain ⟨P, hk, hf₀, hg₀, hε, _hf, _hg, _hconj, hdecay, hseries⟩ :=
    primitiveNonprincipalThetaPair F hF m hm η hprim hnonprincipal
  have hP : IsStrongFEPair P := ⟨hf₀, hg₀⟩
  obtain ⟨hΛ, hΛ', hMf, hMg, hFE⟩ := mellinStrongPairContinuation P hk hP
  refine ⟨P.Λ, P.symm.Λ, P.ε, hΛ, hΛ', hε, ?_, ?_, hFE, ?_⟩
  · intro s hs
    have hsum := (hseries s hs).2.2.1
    rw [(hMf s).2] at hsum
    exact hsum
  · intro s hs
    have hsum := (hseries s hs).2.2.2
    rw [(hMg s).2] at hsum
    exact hsum
  · apply strongPair_orderOneBound P hk hP
    obtain ⟨C, b, p, hC, hb, hp, htail⟩ := hdecay
    refine ⟨C, b, p, hC.le, hb, hp, ?_⟩
    intro t ht
    simpa [hf₀, hg₀, Real.rpow_eq_pow] using htail t ht

end DedekindZetaZeroFree.Hecke

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.QuadraticFamilies.CharacterValues
section






namespace DedekindZetaZeroFree.LargeSieve

open scoped NumberField Classical

variable {F : Type} [Field F] [NumberField F]
variable {c : Ideal (𝓞 F)} (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
variable {a : Ideal (𝓞 F)}

private lemma mem_zero_one_neg_one_of_cube_eq_self {z : ℂ} (h : z ^ 3 = z) :
    z ∈ ({0, 1, -1} : Set ℂ) := by
  have hfac : z * (z - 1) * (z + 1) = z ^ 3 - z := by ring
  have hzero : z * (z - 1) * (z + 1) = 0 := by rw [hfac, sub_eq_zero.mpr h]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases mul_eq_zero.mp hzero with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (sub_eq_zero.mp h))
  · exact Or.inr (Or.inr (add_eq_zero_iff_eq_neg.mp h))

theorem quadraticFamily_eq_zero_iff
    (ha : Squarefree a) (hac : a ⊔ c = ⊤) (n : Ideal (𝓞 F)) :
    (Q.χ a) n = 0 ↔ n = ⊥ ∨ n ⊔ Q.cond a ≠ ⊤ :=
  (Q.χ a).eq_zero_iff' n

theorem quadraticFamily_mem_zero_one_neg_one
    (ha : Squarefree a) (hac : a ⊔ c = ⊤) (n : Ideal (𝓞 F)) :
    (Q.χ a) n ∈ ({0, 1, -1} : Set ℂ) :=
  mem_zero_one_neg_one_of_cube_eq_self (Q.quadratic a n ha hac)

theorem quadraticFamily_eq_one_or_neg_one
    (ha : Squarefree a) (hac : a ⊔ c = ⊤) (n : Ideal (𝓞 F))
    (hn : n ≠ ⊥) (hncond : n ⊔ Q.cond a = ⊤) :
    (Q.χ a) n = 1 ∨ (Q.χ a) n = -1 := by
  have hne : (Q.χ a) n ≠ 0 := by
    intro h0
    rcases (quadraticFamily_eq_zero_iff Q ha hac n).mp h0 with h | h
    · exact hn h
    · exact h hncond
  have hmem := quadraticFamily_mem_zero_one_neg_one Q ha hac n
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with h | h | h
  · exact absurd h hne
  · exact Or.inl h
  · exact Or.inr h

theorem quadraticFamily_value_sq_eq_one
    (ha : Squarefree a) (hac : a ⊔ c = ⊤) (n : Ideal (𝓞 F))
    (hn : n ≠ ⊥) (hncond : n ⊔ Q.cond a = ⊤) :
    ((Q.χ a) n) ^ 2 = 1 := by
  rcases quadraticFamily_eq_one_or_neg_one Q ha hac n hn hncond with h | h <;>
    rw [h] <;> norm_num

theorem quadraticFamily_conj
    (ha : Squarefree a) (hac : a ⊔ c = ⊤) (n : Ideal (𝓞 F)) :
    (starRingEnd ℂ) ((Q.χ a) n) = (Q.χ a) n := by
  have hmem := quadraticFamily_mem_zero_one_neg_one Q ha hac n
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with h | h | h <;> rw [h] <;> simp

theorem quadraticFamily_norm_le_one
    (ha : Squarefree a) (hac : a ⊔ c = ⊤) (n : Ideal (𝓞 F)) :
    ‖(Q.χ a) n‖ ≤ 1 := by
  have hmem := quadraticFamily_mem_zero_one_neg_one Q ha hac n
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with h | h | h <;> rw [h] <;> norm_num

end DedekindZetaZeroFree.LargeSieve

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.QuadraticFamilies.PrimitiveProductValues
section







namespace DedekindZetaZeroFree.LargeSieve.Bilinear

open scoped NumberField Classical
open DedekindZetaZeroFree

noncomputable section

variable {F : Type} [Field F] [NumberField F]
variable {c : Ideal (𝓞 F)}

def cube {m : Ideal (𝓞 F)} (ψ : RayClassCharacter F m) :
    RayClassCharacter F m where
  toFun I := (ψ I) ^ 3
  map_mul' := fun I J => by rw [ψ.map_mul', mul_pow]
  map_top' := by rw [ψ.map_top', one_pow]
  eq_zero_iff' := fun I => by
    rw [pow_eq_zero_iff (show (3 : ℕ) ≠ 0 by norm_num), ψ.eq_zero_iff' I]
  map_span' := fun α hα hmem hpos => by
    rw [ψ.map_span' α hα hmem hpos, one_pow]

private lemma cube_apply {m : Ideal (𝓞 F)} (ψ : RayClassCharacter F m)
    (I : Ideal (𝓞 F)) : cube ψ I = (ψ I) ^ 3 := rfl

private lemma cube_eq_self_mem {z : ℂ} (h : z ^ 3 = z) :
    z ∈ ({0, 1, -1} : Set ℂ) := by
  have hfac : z * (z - 1) * (z + 1) = z ^ 3 - z := by ring
  have hzero : z * (z - 1) * (z + 1) = 0 := by rw [hfac, sub_eq_zero.mpr h]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases mul_eq_zero.mp hzero with h' | h'
  · rcases mul_eq_zero.mp h' with h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inl (sub_eq_zero.mp h'))
  · exact Or.inr (Or.inr (add_eq_zero_iff_eq_neg.mp h'))

theorem primitiveProductQuadratic
    (Q : QuadraticHeckeFamily F c)
    {u v : Ideal (𝓞 F)} (hu0 : u ≠ ⊥) (hv0 : v ≠ ⊥)
    (hu : Squarefree u) (hv : Squarefree v)
    (huc : u ⊔ c = ⊤) (hvc : v ⊔ c = ⊤) (huv : u ⊔ v = ⊤)
    (hclass : Q.cls u = Q.cls v)
    (ψ : RayClassCharacter F (u * v))
    (hagrees : ∀ I : Ideal (𝓞 F), I ⊔ (Q.cond u * Q.cond v) = ⊤ →
      ψ I = (Q.χ u) I * starRingEnd ℂ ((Q.χ v) I)) :
    (∀ I : Ideal (𝓞 F), starRingEnd ℂ (ψ I) = ψ I ∧
      ψ I ∈ ({0, 1, -1} : Set ℂ) ∧ (ψ I) ^ 3 = ψ I ∧ ‖ψ I‖ ≤ 1) ∧
      (∀ I : Ideal (𝓞 F), I ≠ ⊥ → I ⊔ (u * v) = ⊤ → (ψ I) ^ 2 = 1) := by
  have huv0 : u * v ≠ ⊥ := fun h => (Ideal.mul_eq_bot.mp h).elim hu0 hv0
  have hcu0 : Q.cond u ≠ ⊥ := (Q.primitive u hu huc).1
  have hcv0 : Q.cond v ≠ ⊥ := (Q.primitive v hv hvc).1
  have hcond0 : Q.cond u * Q.cond v ≠ ⊥ := fun h =>
    (Ideal.mul_eq_bot.mp h).elim hcu0 hcv0

  have hcube_eq : ∀ I : Ideal (𝓞 F), (cube ψ) I = ψ I :=
    RayComparison.away_uniqueness huv0 hcond0 (cube ψ) ψ (by
      intro I _ hsup
      have hle : (u * v) * (Q.cond u * Q.cond v) ≤ Q.cond u * Q.cond v :=
        Ideal.dvd_iff_le.mp ⟨u * v, mul_comm _ _⟩
      have hcI : I ⊔ (Q.cond u * Q.cond v) = ⊤ :=
        le_antisymm le_top (hsup ▸ sup_le_sup_left hle I)
      have hv3 : (starRingEnd ℂ ((Q.χ v) I)) ^ 3 = starRingEnd ℂ ((Q.χ v) I) := by
        rw [← map_pow, Q.quadratic v I hv hvc]
      rw [cube_apply, hagrees I hcI, mul_pow, hv3, Q.quadratic u I hu huc])
  have hquad : ∀ I : Ideal (𝓞 F), (ψ I) ^ 3 = ψ I := fun I =>
    (cube_apply ψ I).symm.trans (hcube_eq I)
  refine ⟨fun I => ?_, fun I hI hcop => ?_⟩
  · have h3 := hquad I
    have hmem := cube_eq_self_mem h3
    refine ⟨?_, hmem, h3, ?_⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with h | h | h <;> rw [h] <;> simp
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with h | h | h <;> rw [h] <;> norm_num
  · have hmem := cube_eq_self_mem (hquad I)
    have hne : ψ I ≠ 0 := fun h0 =>
      (ψ.eq_zero_iff' I).mp h0 |>.elim hI (fun hc => hc hcop)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h | h | h
    · exact absurd h hne
    · rw [h]; norm_num
    · rw [h]; norm_num

end

end DedekindZetaZeroFree.LargeSieve.Bilinear

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.QuadraticFamilies.ClassTwists
section






namespace DedekindZetaZeroFree.LargeSieve.ClassTwists

open scoped NumberField Classical
open DedekindZetaZeroFree

variable {F : Type} [Field F] [NumberField F] {c : Ideal (𝓞 F)}

instance familyGroup (Q : QuadraticHeckeFamily F c) : Group Q.G := Q.instGroup

instance familyFinite (Q : QuadraticHeckeFamily F c) : Finite Q.G := Q.instFinite

theorem C_eq_one_or_neg_one (Q : QuadraticHeckeFamily F c) (g h : Q.G) :
    Q.C g h = 1 ∨ Q.C g h = -1 := by
  have hprod : (Q.C g h - 1) * (Q.C g h + 1) = 0 := by
    have hs := Q.C_sq g h
    calc (Q.C g h - 1) * (Q.C g h + 1) = Q.C g h ^ 2 - 1 := by ring
      _ = 0 := by rw [hs]; ring
  rcases mul_eq_zero.mp hprod with h1 | h2
  · left; exact sub_eq_zero.mp h1
  · right; exact add_eq_zero_iff_eq_neg.mp h2

theorem norm_C (Q : QuadraticHeckeFamily F c) (g h : Q.G) :
    ‖Q.C g h‖ = 1 := by
  rcases C_eq_one_or_neg_one Q g h with h | h <;> rw [h] <;> simp

theorem cls_mul_eq_iff (Q : QuadraticHeckeFamily F c) (d b₁ b₂ : Ideal (𝓞 F))
    (hdc : d ⊔ c = ⊤) (hb₁c : b₁ ⊔ c = ⊤) (hb₂c : b₂ ⊔ c = ⊤)
    (hdb₁c : (d * b₁) ⊔ c = ⊤) (hdb₂c : (d * b₂) ⊔ c = ⊤) :
    Q.cls (d * b₁) = Q.cls (d * b₂) ↔ Q.cls b₁ = Q.cls b₂ := by
  constructor
  · intro h
    rw [Q.cls_mul d b₁ hdc hb₁c, Q.cls_mul d b₂ hdc hb₂c] at h
    exact mul_left_cancel h
  · intro h
    rw [Q.cls_mul d b₁ hdc hb₁c, Q.cls_mul d b₂ hdc hb₂c, h]

end DedekindZetaZeroFree.LargeSieve.ClassTwists

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.QuadraticFamilies.CoreNormalizationData
section






namespace DedekindZetaZeroFree.LargeSieve.Sieve

open scoped NumberField Classical

structure NormalizedFamilyData {F : Type} [Field F] [NumberField F]
    {c : Ideal (𝓞 F)} (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c) where
  bad : Ideal (𝓞 F)
  bad_ne_bot : bad ≠ ⊥
  original_dvd_bad : c ∣ bad
  index_dvd_conductor : ∀ a, Squarefree a → a ⊔ bad = ⊤ → a ∣ Q.cond a
  conductor_dvd_index_bad : ∀ a, Squarefree a → a ⊔ bad = ⊤ → Q.cond a ∣ a * bad

end DedekindZetaZeroFree.LargeSieve.Sieve

end
