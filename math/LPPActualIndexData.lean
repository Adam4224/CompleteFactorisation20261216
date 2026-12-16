module

public import LPPCMCoefficients

@[expose] public section

/-! Astra 6.2. Every index and discriminant in the LPP II numerical
class-number bound is the actual index or field discriminant. -/
noncomputable section
namespace LPPActualIndexData
open LPPActualPicard LPPWeilBox LPPWeilFieldModel LPPQuarticRealSubfield
open LPPTraceField LPPCMMajorOrder LPPCMCoefficients NumberField
open scoped Polynomial
set_option maxHeartbeats 9500000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 1600000
set_option synthInstance.maxSize 250

variable {p : ℕ} {a b : ℤ}

theorem relativeDiscriminant (R : Regular p a b) :
    (realDisc a b R.regular)^2∣fullDisc R := by
  letI : Fact (Irreducible (Quartic p a b)) :=
    ⟨LPPWeilIrreducible.actual R.large R.box R.regular⟩
  letI : Fact (Irreducible (TracePolynomial a b)) := ⟨traceIrreducible R.regular⟩
  let K := TraceOrder a b
  let L := QuarticField p a b
  let g := traceEmbed R.large R.box R.regular
  letI : Algebra K L := g.toRingHom.toAlgebra
  letI : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  letI : FiniteDimensional K L := FiniteDimensional.right ℚ K L
  letI : IsScalarTower (𝓞 K) (𝓞 L) L := IsScalarTower.of_algebraMap_eq (fun _=>rfl)
  letI : IsScalarTower ℤ (𝓞 K) L := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  letI : Algebra.IsIntegral ℤ (𝓞 K) := ⟨NumberField.RingOfIntegers.isIntegral⟩
  letI : IsIntegralClosure (𝓞 L) (𝓞 K) L := IsIntegralClosure.tower_top (R:=ℤ)
  have injective : Function.Injective (algebraMap (𝓞 K) (𝓞 L)) := by
    intro x y eq
    apply NumberField.RingOfIntegers.coe_injective
    apply (algebraMap K L).injective
    exact congrArg (algebraMap (𝓞 L) L) eq
  letI : NoZeroSMulDivisors (𝓞 K) (𝓞 L) := by
    constructor
    intro scalar value zero
    rw [Algebra.smul_def, mul_eq_zero] at zero
    exact zero.imp_left (fun h => injective (h.trans (map_zero _).symm))
  have rank := Module.finrank_mul_finrank ℚ K L
  change Module.finrank ℚ (TraceOrder a b)*Module.finrank K L=
    Module.finrank ℚ (QuarticField p a b) at rank
  rw [finrankTrace,finrankQuartic] at rank
  have degree : Module.finrank K L=2 := by omega
  have H := ProbeDifferentTower.absolute_discr_tower (K:=K) (L:=L)
  rw [degree,mul_comm] at H
  exact ⟨_,H⟩

theorem realPositive (R : Regular p a b) : (0:ℤ)<deltaOne a b := by
  have H := (LPPRawDiscriminantMax.actual R.large R.box).1
  exact_mod_cast H

theorem fullPositive (R : Regular p a b) : (0:ℤ)<deltaTwo p a b := by
  have H := (LPPRawDiscriminantMax.actual R.large R.box).2.2.1
  exact_mod_cast H

theorem fullDiscGT (R : Regular p a b) : 1<fullDisc R := by
  letI : Fact (Irreducible (Quartic p a b)) :=
    ⟨LPPWeilIrreducible.actual R.large R.box R.regular⟩
  have H := NumberField.abs_discr_gt_two (K:=QuarticField p a b) (by rw [finrankQuartic]; decide)
  rw [Int.abs_eq_natAbs] at H
  change 2<((fullDisc R:ℕ):ℤ) at H
  exact (by omega)

theorem realDiscGT (R : Regular p a b) : 1<realDisc a b R.regular := by
  letI : Fact (Irreducible (TracePolynomial a b)) := ⟨traceIrreducible R.regular⟩
  have H := NumberField.abs_discr_gt_two (K:=TraceOrder a b) (by rw [finrankTrace]; decide)
  rw [Int.abs_eq_natAbs] at H
  change 2<((realDisc a b R.regular:ℕ):ℤ) at H
  exact (by omega)

section Local
variable [Fact (Irreducible (Quartic p a b))] [Fact (Irreducible (TracePolynomial a b))]

theorem relativeIndexDvd (R : Regular p a b) :
    (overIndex R)^2∣(deltaTwo p a b).toNat := by
  let d₁ := (deltaOne a b).natAbs
  let d₂ := (deltaTwo p a b).natAbs
  obtain ⟨t,ht⟩ := relativeDiscriminant R
  have H := full_disc R
  change fullIndex R^2*fullDisc R=d₁^2*d₂ at H
  rw [total_index,ht] at H
  have h := real_disc a b R.regular
  change realIndex a b R.regular^2*realDisc a b R.regular=d₁ at h
  have eq : d₁^2*(overIndex R^2*t)=d₁^2*d₂ := by
    calc
      _ = (overIndex R * realIndex a b R.regular^2)^2 * (realDisc a b R.regular^2 * t) := by
        rw [←h]
        ring
      _ = _ := H
  have dpos : 0<d₁ := Int.natAbs_pos.mpr (realPositive R).ne'
  have equal : overIndex R^2*t=d₂ := Nat.eq_of_mul_eq_mul_left (pow_pos dpos 2) eq
  have abs : d₂=(deltaTwo p a b).toNat := by
    have t := (Int.natAbs_of_nonneg (fullPositive R).le).trans
      (Int.toNat_of_nonneg (fullPositive R).le).symm
    exact_mod_cast t
  exact ⟨t,abs.symm.trans equal.symm⟩

end Local

def actual (R : Regular p a b) : LPPPrintedFibres.IndexData R := by
  letI : Fact (Irreducible (Quartic p a b)) :=
    ⟨LPPWeilIrreducible.actual R.large R.box R.regular⟩
  letI : Fact (Irreducible (TracePolynomial a b)) := ⟨traceIrreducible R.regular⟩
  refine ⟨fullDisc R,realDisc a b R.regular,fullIndex R,realIndex a b R.regular,overIndex R,
    fullDiscGT R,realDiscGT R,fullIndex_pos R,realIndex_pos a b R.regular,over_pos R,total_index R,
    ?_,?_,relativeIndexDvd R⟩
  · have H := full_disc R
    have d₁ := abs_of_nonneg (realPositive R).le
    have d₂ := abs_of_nonneg (fullPositive R).le
    have HZ := congrArg (fun n : ℕ=>(n:ℤ)) H
    push_cast at HZ
    rw [d₁,d₂] at HZ
    exact_mod_cast HZ
  · have H := real_disc a b R.regular
    have d₁ := abs_of_nonneg (realPositive R).le
    have HZ := congrArg (fun n : ℕ=>(n:ℤ)) H
    push_cast at HZ
    rw [d₁] at HZ
    exact_mod_cast HZ

end LPPActualIndexData

set_option linter.hashCommand false in
#print axioms LPPActualIndexData.actual
set_option linter.hashCommand false in
#print axioms LPPActualIndexData.relativeDiscriminant
