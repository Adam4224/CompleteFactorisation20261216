module

public import BitGenusWittPlace
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.Localization.AtPrime.Basic

@[expose] public section

/-! Give the common complex field a valuation compatible with the Witt
embedding and the prescribed prime of the Galois number field. Only the
unit and positive-valuation loci enter the CM type. -/
noncomputable section
namespace BitGenusWittValuation
open BitGenusWittComplex BitGenusWittPlace NumberField Cardinal
open scoped NumberField Cardinal
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
set_option synthInstance.maxHeartbeats 900000

theorem dominates {A : Type} [CommRing A] (i : A →+* ℂ) (inj : Function.Injective i)
    (M : Ideal A) (prime : M.IsPrime) :
    ∃ V : ValuationSubring ℂ, ∀ x : A,
      V.valuation (i x) ≤ 1 ∧ (V.valuation (i x) < 1 ↔ x ∈ M) := by
  let L := Localization.AtPrime M
  have ok (y : M.primeCompl) : IsUnit (i y) :=
    isUnit_iff_ne_zero.mpr (fun h => y.2 ((inj (h.trans (map_zero i).symm)).symm ▸ M.zero_mem))
  let j : L →+* ℂ := IsLocalization.lift ok
  obtain ⟨V,hV,localMap⟩ := IsLocalRing.exists_factor_valuationRing j
  let t := j.codRestrict V.toSubring hV
  refine ⟨V,fun x => ?_⟩
  have eq : (t (algebraMap A L x) : ℂ) = i x := IsLocalization.lift_eq ok x
  rw [← eq]
  refine ⟨V.valuation_le_one _, ?_⟩
  rw [← V.valuation_lt_one_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    isUnit_map_iff, IsLocalization.AtPrime.isUnit_to_map_iff L M]
  exact not_not

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p]
variable {S : Type} [Field S] [NumberField S]

structure Compatible (f : S →+* ℂ) (P : Ideal (𝓞 S)) where
  embedding : W p k →+* ℂ
  injective : Function.Injective embedding
  V : ValuationSubring ℂ
  witt : ∀ x, V.valuation (embedding x) ≤ 1 ∧
    (V.valuation (embedding x) < 1 ↔ x.coeff 0 = 0)
  integers : ∀ x : 𝓞 S, V.valuation (f x.val) ≤ 1 ∧
    (V.valuation (f x.val) < 1 ↔ x ∈ P)

omit [NumberField S] in
theorem ofPlacement {f : S →+* ℂ} {P : Ideal (𝓞 S)} (D : Placement p k f P) :
    Nonempty (Compatible p k f P) := by
  let i : O p k →+* ℂ := D.u.toRingHom.comp (O p k).val.toRingHom
  obtain ⟨V,acts⟩ := dominates i (fun _ _ h => Subtype.ext (D.u.injective h)) D.M D.prime
  refine ⟨⟨D.embedding,D.injective,V,fun x => ?_,fun x => ?_⟩⟩
  · have cond := acts (algebraMap (W p k) (O p k) x)
    have eq : algebraMap (W p k) (O p k) x ∈ D.M ↔ x.coeff 0 = 0 := by
      change x ∈ D.M.under (W p k) ↔ _
      rw [D.witt]
      rfl
    exact ⟨cond.1,cond.2.trans eq⟩
  · rw [← D.complex]
    have cond := acts (liftInteger p k D.j x)
    exact ⟨cond.1,cond.2.trans (D.place x)⟩

theorem exists_compatible [IsGalois ℚ S] (small : #k ≤ ℵ₀)
    (f : S →+* ℂ) (P : Ideal (𝓞 S)) (prime : P.IsPrime)
    (over : P.under ℤ = Ideal.span {(p : ℤ)}) : Nonempty (Compatible p k f P) := by
  obtain ⟨D⟩ := compatible p k small f P prime over
  exact ofPlacement p k D

end BitGenusWittValuation
set_option linter.hashCommand false in
#print axioms BitGenusWittValuation.exists_compatible
