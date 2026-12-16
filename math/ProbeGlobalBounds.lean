module

public import ProbeLocalRepresentative
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.GroupTheory.Index

@[expose] public section

/-! Astra 6.2. The parity reduction of the supported square-class bound
and the half-principal ideal over the actual ring of integers. -/

noncomputable section
namespace ProbeGlobalBounds
open IsDedekindDomain
open scoped NumberField Classical nonZeroDivisors

section Ideals
variable {K : Type*} [Field K] [NumberField K]

theorem valuation_divisibility_count (v : HeightOneSpectrum (𝓞 K))
    (a : 𝓞 K) (u : Kˣ) (rep : (u : K) = algebraMap (𝓞 K) K a)
    (even : v.valuationOfNeZeroMod 2 (QuotientGroup.mk u) = 1) :
    2 ∣ (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {a})).factors := by
  have an : a ≠ 0 := by
    intro h
    exact u.ne_zero (by rw [rep, h, map_zero])
  have ev := ProbeLocalRepresentative.valuation_even v u even
  have eq : Multiplicative.toAdd (v.valuationOfNeZero u) =
      -((Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {a})).factors : ℤ) := by
    apply congrArg Multiplicative.toAdd
    apply WithZero.coe_inj.mp
    rw [v.valuationOfNeZero_eq, rep, v.valuation_of_algebraMap]
    exact v.intValuationDef_if_neg an
  rw [eq, dvd_neg] at ev
  exact_mod_cast ev

theorem principal_has_half (a : 𝓞 K) (u : Kˣ) (rep : (u : K) = algebraMap (𝓞 K) K a)
    (even : ∀ v : HeightOneSpectrum (𝓞 K), v.valuationOfNeZeroMod 2 (QuotientGroup.mk u) = 1) :
    ∃ J : Ideal (𝓞 K), J ≠ ⊥ ∧ J^2 = Ideal.span {a} := by
  have an : a ≠ 0 := by
    intro h
    exact u.ne_zero (by rw [rep, h, map_zero])
  have sp : Ideal.span ({a} : Set (𝓞 K)) ≠ 0 := by
    rw [Ideal.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot]
    exact an
  have count (j : Associates (Ideal (𝓞 K))) (irr : Irreducible j) :
      2 ∣ j.count (Associates.mk (Ideal.span {a})).factors := by
    obtain ⟨J, rfl⟩ := Quot.exists_rep j
    have rJ := Associates.irreducible_mk.mp irr
    have pr := UniqueFactorizationMonoid.irreducible_iff_prime.mp rJ
    let v : HeightOneSpectrum (𝓞 K) := ⟨J, Ideal.isPrime_of_prime pr, pr.ne_zero⟩
    exact valuation_divisibility_count v a u rep (even v)
  obtain ⟨J, eq⟩ := Associates.is_pow_of_dvd_count (Associates.mk_ne_zero.mpr sp) count
  obtain ⟨I, rfl⟩ := Quot.exists_rep J
  change Associates.mk (Ideal.span {a}) = (Associates.mk I)^2 at eq
  rw [← Associates.mk_pow] at eq
  have pow : I^2 = Ideal.span {a} := associated_iff_eq.mp
    (Associates.mk_eq_mk_iff_associated.mp eq.symm)
  refine ⟨I, ?_, pow⟩
  intro h
  apply sp
  have iz : I = 0 := h.trans Ideal.zero_eq_bot.symm
  rw [← pow, iz, zero_pow (by decide : 2 ≠ 0)]

end Ideals

section Parity
variable {K : Type*} [Field K] [NumberField K]
variable (S : Set (HeightOneSpectrum (𝓞 K)))

local notation3 "H " s => @selmerGroup (𝓞 K) _ _ K _ _ _ s 2

theorem parity_card_bound [Finite S] [Finite (H (∅ : Set (HeightOneSpectrum (𝓞 K))))] :
    Nat.card (H S) ≤ 2^Nat.card S * Nat.card (H (∅ : Set (HeightOneSpectrum (𝓞 K)))) := by
  let v : (H S) →* (S → Multiplicative (ZMod 2)) := selmerGroup.valuation
  have hv : v.ker = (H (∅ : Set (HeightOneSpectrum (𝓞 K)))).subgroupOf (H S) :=
    selmerGroup.valuation_ker_eq
  have mono : (H (∅ : Set (HeightOneSpectrum (𝓞 K)))) ≤ (H S) :=
    selmerGroup.monotone (Set.empty_subset S)
  let eqKer : v.ker ≃ ((H (∅ : Set (HeightOneSpectrum (𝓞 K)))).subgroupOf (H S)) :=
    Equiv.cast (congrArg (fun p : Subgroup (H S) => ↥p) hv)
  let e : v.ker ≃ H (∅ : Set (HeightOneSpectrum (𝓞 K))) :=
    eqKer.trans (Subgroup.subgroupOfEquivOfLe mono).toEquiv
  letI : Finite v.ker := Finite.of_equiv _ e.symm
  letI : Fintype S := Fintype.ofFinite _
  letI : Fintype v.ker := Fintype.ofFinite _
  letI : Finite ((H S) ⧸ v.ker) := Finite.of_injective _ (QuotientGroup.kerLift_injective v)
  letI : Fintype ((H S) ⧸ v.ker) := Fintype.ofFinite _
  have cd : Nat.card ((H S) ⧸ v.ker) ≤ Fintype.card (S → Multiplicative (ZMod 2)) := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective _ (QuotientGroup.kerLift_injective v)
  have prod := Nat.card_congr (Subgroup.groupEquivQuotientProdSubgroup (s := v.ker))
  have eq := Nat.card_congr e
  rw [Nat.card_prod] at prod
  rw [prod, eq]
  have cards : Fintype.card (S → Multiplicative (ZMod 2)) = 2^Nat.card S := by
    simp [Nat.card_eq_fintype_card, Fintype.card_pi]
  rw [cards] at cd
  exact Nat.mul_le_mul_right _ cd

end Parity
end ProbeGlobalBounds

#print axioms ProbeGlobalBounds.principal_has_half
#print axioms ProbeGlobalBounds.parity_card_bound
