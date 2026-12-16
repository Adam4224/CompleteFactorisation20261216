module

public import ProbeHalfClass
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem

@[expose] public section

/-! Astra 6.2. The actual supported square-class group is finite, with
the ordinary unit rank, class number, and one parity per allowed prime. -/

noncomputable section
namespace ProbeClassCount
open IsDedekindDomain NumberField
open scoped NumberField Classical BigOperators

variable {K : Type*} [Field K] [NumberField K]

local notation "R" => (𝓞 K)
local notation3 "H " s => @selmerGroup R _ _ K _ _ _ s 2
local notation "H₀" => H (∅ : Set (HeightOneSpectrum R))

private def unitMap : Rˣ →* H₀ := selmerGroup.fromUnit

private theorem from_unit_square (w : Rˣ) : unitMap (w^2) = 1 := by
  letI : Fact (0 < (2 : ℕ)) := ⟨by decide⟩
  change (w^2) ∈ (selmerGroup.fromUnit (n := 2) (K := K)).ker
  rw [selmerGroup.fromUnit_ker]
  exact ⟨w, rfl⟩

private theorem exists_kernel_surjection :
    ∃ enc : ((Option (Fin (NumberField.Units.rank K))) → Fin 2) → (ProbeHalfClass.halfClass (K := K)).ker,
      Function.Surjective enc := by
  obtain ⟨g, gen⟩ := IsCyclic.exists_generator (α := NumberField.Units.torsion K)
  let gs : Option (Fin (NumberField.Units.rank K)) → Rˣ :=
    fun i => i.elim g.val (NumberField.Units.fundSystem K)
  let enc (e : Option (Fin (NumberField.Units.rank K)) → Fin 2) :
      (ProbeHalfClass.halfClass (K := K)).ker :=
    ⟨unitMap (∏ i, gs i ^ (e i).val), by
      rw [ProbeHalfClass.halfClass_ker]
      exact ⟨_, rfl⟩⟩
  refine ⟨enc, ?_⟩
  intro y
  have hy := (SetLike.ext_iff.mp (ProbeHalfClass.halfClass_ker (K := K)) y.val).mp y.property
  obtain ⟨w, hw⟩ := hy
  obtain ⟨⟨ζ, n⟩, hn, _⟩ := NumberField.Units.exist_unique_eq_mul_prod K w
  obtain ⟨j, hj⟩ := gen ζ
  have hz : ((g : Rˣ)^j) = (ζ : Rˣ) := by
    exact congrArg Subtype.val hj
  let a : Option (Fin (NumberField.Units.rank K)) → ℤ := fun i => i.elim j n
  have wa : w = ∏ i, gs i ^ a i := by
    rw [Fintype.prod_option, hn]
    change (ζ : Rˣ) * _ = (g : Rˣ)^j * _
    rw [hz]
    rfl
  let rem (i : Option (Fin (NumberField.Units.rank K))) : Fin 2 :=
    ⟨(a i % 2).toNat, by
      have hi := Int.emod_lt_of_pos (a i) (by decide : 0 < (2 : ℤ))
      have hi' : ((a i % 2).toNat : ℤ) < 2 := by
        rwa [Int.toNat_of_nonneg (Int.emod_nonneg (a i) (by decide))]
      exact_mod_cast hi'⟩
  refine ⟨rem, Subtype.ext ?_⟩
  change unitMap (∏ i, gs i ^ (rem i).val) = y.val
  change unitMap w = y.val at hw
  have factor (i : Option (Fin (NumberField.Units.rank K))) :
      gs i ^ a i = gs i ^ (rem i).val * (gs i ^ (a i / 2)) ^ (2 : ℕ) := by
    have hmod : ((rem i).val : ℤ) = a i % 2 :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
    calc
      _ = gs i ^ (a i % 2 + 2*(a i / 2)) := by rw [Int.emod_add_mul_ediv]
      _ = _ := by
        rw [zpow_add, ← hmod, zpow_natCast, mul_comm (2 : ℤ), zpow_mul]
        rfl
  have all := Finset.prod_congr rfl (fun i (_ : i ∈ Finset.univ) => factor i)
  rw [← hw, wa, all, Finset.prod_mul_distrib, Finset.prod_pow, map_mul, from_unit_square, mul_one]

theorem kernel_count :
    Nat.card (ProbeHalfClass.halfClass (K := K)).ker ≤ 2^(NumberField.Units.rank K+1) := by
  obtain ⟨enc, surj⟩ := exists_kernel_surjection (K := K)
  letI : Fintype (ProbeHalfClass.halfClass (K := K)).ker := Fintype.ofSurjective enc surj
  have h := Fintype.card_le_of_surjective enc surj
  rw [Nat.card_eq_fintype_card]
  simpa [Fintype.card_pi] using h

private theorem finite_kernel : Finite (ProbeHalfClass.halfClass (K := K)).ker := by
  obtain ⟨enc, surj⟩ := exists_kernel_surjection (K := K)
  exact Finite.of_surjective enc surj

private theorem finite_empty : Finite H₀ := by
  let φ := ProbeHalfClass.halfClass (K := K)
  letI : Finite φ.ker := finite_kernel
  letI : Finite (H₀ ⧸ φ.ker) := Finite.of_injective _ (QuotientGroup.kerLift_injective φ)
  exact Finite.of_equiv _ (Subgroup.groupEquivQuotientProdSubgroup (s := φ.ker)).symm

theorem empty_card_bound :
    Nat.card H₀ ≤ 2^(NumberField.Units.rank K+1) * NumberField.classNumber K := by
  let φ := ProbeHalfClass.halfClass (K := K)
  letI : Finite φ.ker := finite_kernel
  letI : Fintype φ.ker := Fintype.ofFinite _
  letI : Finite (H₀ ⧸ φ.ker) := Finite.of_injective _ (QuotientGroup.kerLift_injective φ)
  letI : Fintype (H₀ ⧸ φ.ker) := Fintype.ofFinite _
  have card_quotient : Nat.card (H₀ ⧸ φ.ker) ≤ NumberField.classNumber K := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective _ (QuotientGroup.kerLift_injective φ)
  have prod := Nat.card_congr (Subgroup.groupEquivQuotientProdSubgroup (s := φ.ker))
  rw [Nat.card_prod] at prod
  rw [prod, Nat.mul_comm]
  exact Nat.mul_le_mul kernel_count card_quotient

theorem supported_card_bound (S : Set (HeightOneSpectrum R)) [Finite S] :
    Nat.card (H S) ≤ 2^(Nat.card S + NumberField.Units.rank K+1) * NumberField.classNumber K := by
  letI : Finite H₀ := finite_empty
  calc
    _ ≤ 2^Nat.card S * Nat.card H₀ := ProbeGlobalBounds.parity_card_bound S
    _ ≤ 2^Nat.card S * (2^(NumberField.Units.rank K+1) * NumberField.classNumber K) :=
      Nat.mul_le_mul_left _ empty_card_bound
    _ = _ := by rw [← mul_assoc, ← pow_add, ← Nat.add_assoc]

end ProbeClassCount

#print axioms ProbeClassCount.kernel_count
#print axioms ProbeClassCount.supported_card_bound
