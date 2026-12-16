module

public import NativeProbeParameters
public import Mathlib.GroupTheory.FiniteAbelian.Basic

@[expose] public section

/-! Astra 6.2. Finite supported classes for the actual bad-prime integer.
The class-number and unit-rank count in NativeProbeParameters is unchanged. -/
noncomputable section
namespace NativeProbeClassFinite

open NumberField IsDedekindDomain PublicFieldSquares NativeProbeParameters
open scoped NumberField Classical
set_option maxHeartbeats 3400000
set_option maxRecDepth 14000

variable {K : Type*} [Field K] [NumberField K]
local notation "R" => 𝓞 K
local notation3 "H " s => @selmerGroup R _ _ K _ _ _ s 2
local notation "H₀" => H (∅ : Set (HeightOneSpectrum R))

private theorem class_sq (x : SquareClass K) : x^2 = 1 := by
  obtain ⟨u,rfl⟩ := QuotientGroup.mk_surjective x
  change ((QuotientGroup.mk' (powMonoidHom 2 : Kˣ→*Kˣ).range) u)^2 = 1
  rw [← map_pow]
  exact (QuotientGroup.eq_one_iff (u^2)).mpr ⟨u,rfl⟩

private theorem empty_finite : Finite H₀ := by
  let φ := ProbeHalfClass.halfClass (K:=K)
  let unitMap : Rˣ →* H₀ := selmerGroup.fromUnit
  have hf : Finite unitMap.range := by
    letI : CommGroup (SquareClass K) := QuotientGroup.Quotient.commGroup _
    letI : CommGroup H₀ := Subgroup.toCommGroup _
    letI : CommGroup unitMap.range := Subgroup.toCommGroup _
    haveI : Group.FG Rˣ := Group.fg_iff_monoid_fg.mpr inferInstance
    apply CommGroup.finite_of_fg_torsion
    intro x
    apply isOfFinOrder_iff_pow_eq_one.mpr
    refine ⟨2,by decide,?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact class_sq x.val.val
  have eq : φ.ker = unitMap.range := ProbeHalfClass.halfClass_ker
  letI : Finite φ.ker := eq ▸ hf
  letI : Finite (H₀ ⧸ φ.ker) := Finite.of_injective _ (QuotientGroup.kerLift_injective φ)
  exact Finite.of_equiv _ (Subgroup.groupEquivQuotientProdSubgroup (s:=φ.ker)).symm

private theorem finite_support {D : ℕ} (hD : D ≠ 0) :
    Finite (ProbeMinkowskiAllowance.support (K:=K) D) := by
  let slots := ProbePrimeSlots.actualSlots (K:=K)
  let S := ProbeMinkowskiAllowance.support (K:=K) D
  let e (v : S) : D.primeFactors × Fin (Module.finrank ℚ K) := by
    let P := v.val.asIdeal
    have pr : Prime P := Ideal.prime_of_isPrime v.val.ne_bot v.val.isPrime
    have pDiv := ProbePrimeSlots.rational_dvd_of_mem P D v.property
    exact (⟨slots.p P, Nat.mem_primeFactors.mpr ⟨slots.prime P pr, pDiv, hD⟩⟩, slots.slot P)
  refine Finite.of_injective e ?_
  intro v w eq
  apply Subtype.ext
  apply HeightOneSpectrum.ext
  exact slots.distinct v.val.asIdeal w.val.asIdeal
    (Ideal.prime_of_isPrime v.val.ne_bot v.val.isPrime)
    (Ideal.prime_of_isPrime w.val.ne_bot w.val.isPrime)
    (congrArg (fun z => z.1.val) eq) (congrArg Prod.snd eq)

theorem finite_supported {D : ℕ} (hD : D ≠ 0) :
    Finite (H (ProbeMinkowskiAllowance.support (K:=K) D)) := by
  let S := ProbeMinkowskiAllowance.support (K:=K) D
  letI : Finite S := finite_support hD
  letI : Fintype S := Fintype.ofFinite _
  letI : Finite H₀ := empty_finite
  let v : (H S) →* (S → Multiplicative (ZMod 2)) := selmerGroup.valuation
  have hv : v.ker = (H₀).subgroupOf (H S) := selmerGroup.valuation_ker_eq
  have mono : H₀ ≤ (H S) := selmerGroup.monotone (Set.empty_subset S)
  let eqKer : v.ker ≃ (H₀).subgroupOf (H S) :=
    Equiv.cast (congrArg (fun p : Subgroup (H S) => ↥p) hv)
  let e : v.ker ≃ H₀ := eqKer.trans (Subgroup.subgroupOfEquivOfLe mono).toEquiv
  letI : Finite v.ker := Finite.of_equiv _ e.symm
  letI : Finite ((H S) ⧸ v.ker) := Finite.of_injective _ (QuotientGroup.kerLift_injective v)
  exact Finite.of_equiv _ (Subgroup.groupEquivQuotientProdSubgroup (s:=v.ker)).symm

theorem finite_kept {N n : ℕ} (P : NativeInitializedField.Proposal N n) : Finite (Kept P) := by
  letI : Finite (Supported P) := finite_supported (Dpos P).ne'
  exact Finite.of_injective (fun c : Kept P => (⟨c.val, supports P c.property⟩ : Supported P))
    (fun _ _ e => Subtype.ext (congrArg (fun z : Supported P => z.val) e))

end NativeProbeClassFinite
