module

public import Mathlib.RingTheory.WittVector.DiscreteValuationRing
public import Mathlib.RingTheory.Localization.Cardinality
public import Mathlib.FieldTheory.IsAlgClosed.Classification
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Analysis.Complex.Cardinality
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.Algebraic.Cardinality

@[expose] public section

/-! Realize the algebraic closure of the Witt fraction field in the complex
numbers, respecting a prescribed embedding of a countable subfield. -/
noncomputable section
namespace BitGenusWittComplex
open Cardinal
open scoped Cardinal
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 2500000

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p]
abbrev W := WittVector p k
abbrev Omega := AlgebraicClosure (FractionRing (W p k))

theorem characteristic : CharZero (W p k) := by
  let q := ringChar (W p k)
  have hq : (q : W p k) = 0 := CharP.cast_eq_zero _ q
  have h : (q : k) = 0 := by
    simpa only [map_natCast,map_zero] using congrArg (WittVector.constantCoeff : W p k →+* k) hq
  have d : p ∣ q := (CharP.cast_eq_zero_iff k p q).mp h
  rcases CharP.char_is_prime_or_zero (W p k) q with prime | zero
  · have eq := (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) prime).mp d
    exact False.elim (WittVector.p_ne_zero p k ((congrArg (fun n : ℕ => (n : W p k)) eq).trans hq))
  · have : CharP (W p k) 0 := zero ▸ (inferInstance : CharP (W p k) q)
    exact CharP.charP_to_charZero _

omit [Fact p.Prime] [CharP k p] in
theorem witt_card (small : #k ≤ ℵ₀) : #(W p k) = 𝔠 := by
  let e : W p k ≃ (ℕ → k) := ⟨WittVector.coeff, WittVector.mk p, fun _ => rfl, fun _ => rfl⟩
  rw [Cardinal.mk_congr e, mk_arrow, lift_id, lift_id, mk_nat]
  exact power_aleph0_of_le_continuum (two_le_iff.mpr ⟨0,1,zero_ne_one⟩)
    (small.trans aleph0_le_continuum)

theorem omega_card (small : #k ≤ ℵ₀) : #(Omega p k) = 𝔠 := by
  let F := FractionRing (W p k)
  have size : #F = 𝔠 := (mk_fractionRing (W p k)).trans (witt_card p k small)
  apply le_antisymm
  · exact (Algebra.IsAlgebraic.cardinalMk_le_max F (Omega p k)).trans
      (max_le size.le aleph0_le_continuum)
  · exact size.ge.trans (mk_le_of_injective (algebraMap F (Omega p k)).injective)

/-- Match the two embeddings on the whole countable field, using a relative
transcendence basis. The extension is an abstract field isomorphism. -/
theorem align {S E : Type} [Field S] [Field E] [IsAlgClosed E]
    (count : #S ≤ ℵ₀) (size : #E = 𝔠) (j : S →+* E) (f : S →+* ℂ) :
    ∃ u : E ≃+* ℂ, ∀ x, u (j x) = f x := by
  let : Algebra S E := j.toAlgebra
  let : Algebra S ℂ := f.toAlgebra
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis S E
  obtain ⟨t,ht⟩ := exists_isTranscendenceBasis S ℂ
  have eq : #s = #t := by
    rw [← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs count
      (by rw [size]; exact aleph0_lt_continuum),
      ← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht count
      (by rw [mk_complex]; exact aleph0_lt_continuum), size, mk_complex]
  obtain ⟨e⟩ := Cardinal.eq.mp eq
  let A := Algebra.adjoin S (Set.range (Subtype.val : s → E))
  let B := Algebra.adjoin S (Set.range (Subtype.val : t → ℂ))
  let d : A ≃ₐ[S] B :=
    (hs.1.aevalEquiv.symm.trans (MvPolynomial.renameEquiv S e)).trans ht.1.aevalEquiv
  let : IsAlgClosure A E := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  let : IsAlgClosure B ℂ := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht
  refine ⟨IsAlgClosure.equivOfEquiv E ℂ d.toRingEquiv, fun x => ?_⟩
  change IsAlgClosure.equivOfEquiv E ℂ d.toRingEquiv
    (algebraMap A E (algebraMap S A x)) = algebraMap B ℂ (algebraMap S B x)
  rw [IsAlgClosure.equivOfEquiv_algebraMap]
  exact congrArg (algebraMap B ℂ) (d.commutes x)

end BitGenusWittComplex
set_option linter.hashCommand false in
#print axioms BitGenusWittComplex.omega_card
set_option linter.hashCommand false in
#print axioms BitGenusWittComplex.align
