module

public import LPPConductorFractions
public import LPPActualFrobeniusReadback

@[expose] public section

/-! Astra 6.2. The CRT unit-density product uses the same actual
primary decomposition as the finite Frobenius graph. In particular the
reduced fourth ring is the literal reduced image of the trace order. -/
noncomputable section
namespace LPPActualConductorCRT
open LPPActualPicard LPPWeilBox LPPWeilFieldModel LPPTraceField LPPCMMajorOrder
open LPPActualConductor LPPActualFrobenius LPPReducedIntersection LPPFiniteRingRank
open scoped Polynomial BigOperators
set_option maxHeartbeats 13000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 1700000
set_option synthInstance.maxSize 255

variable {p : ℕ} {a b : ℤ}
  [Fact (Irreducible (Quartic p a b))] [Fact (Irreducible (TracePolynomial a b))]
variable (R : Regular p a b)

abbrev Index := LPPPhysicalConductorCRT.Index (fullIndex R)

abbrev Primary (i : Index R) := LPPConductorLocalDegree.Primary R i.val

abbrev primaryProject (i : Index R) : ConductorAlgebra R→+*Primary R i :=
  LPPPhysicalConductorCRT.coord (ConductorAlgebra R) (fullIndex R) i

abbrev bPrimary (i : Index R) := (realIntegers R).map (primaryProject R i)
abbrev cPrimary (i : Index R) := (fullResidues R).map (primaryProject R i)
abbrev dPrimary (i : Index R) := (realResidues R).map (primaryProject R i)

def meetAlgebra (q : ℕ) : Subring (PrimeReduced R q) :=
  leftAlgebra R q ⊓ rightAlgebra R q

theorem annihilate : (fullIndex R:ConductorAlgebra R)=0 :=
  LPPConductorActual.annihilate (LPPActualConductor.L p a b) (fullIndex R)

def actualCRT : ConductorAlgebra R≃+*∀ i : Index R,Primary R i :=
  LPPPhysicalConductorCRT.ringEquiv _ _ (fullIndex_pos R).ne' (annihilate R)

def actualSubringCRT (B : Subring (ConductorAlgebra R)) :
    B≃+*∀ i : Index R,B.map (primaryProject R i) :=
  LPPPhysicalConductorCRT.subringEquiv _ _ (fullIndex_pos R).ne' (annihilate R) B

instance primaryFinite (i : Index R) : Finite (Primary R i) := by
  letI := quotientFinite R
  exact Finite.of_surjective (primaryProject R i) Ideal.Quotient.mk_surjective

theorem unreduced_meet (i : Index R) :
    dPrimary R i=bPrimary R i⊓cPrimary R i := by
  unfold dPrimary bPrimary cPrimary
  rw [←intersect_after R]
  exact LPPPhysicalConductorCRT.map_intersection _ _ (fullIndex_pos R).ne' (annihilate R) _ _ i

theorem actual_meet (i : Index R) :
    (realResidues R).map (LPPConductorLocalDegree.primaryReduction R i.val)=meetAlgebra R i.val := by
  have h := LPPReducedIntersection.map_intersection (Nat.prime_of_mem_primeFactors i.property)
    (LPPConductorLocalDegree.primaryCharacteristic R i.val) (bPrimary R i) (cPrimary R i)
  rw [←unreduced_meet] at h
  simp only [Subring.map_map] at h
  exact h

def localFraction (q : ℕ) : ℝ :=
  (fraction (PrimeReduced R q)*fraction (meetAlgebra R q))/
    (fraction (leftAlgebra R q)*fraction (rightAlgebra R q))

theorem local_reduction (i : Index R) :
    (fraction (Primary R i)*fraction (dPrimary R i))/
      (fraction (bPrimary R i)*fraction (cPrimary R i))=localFraction R i.val := by
  unfold localFraction
  rw [LPPConductorFractions.reduction (Primary R i),
    LPPConductorFractions.subring_reduction (bPrimary R i),
    LPPConductorFractions.subring_reduction (cPrimary R i),
    LPPConductorFractions.subring_reduction (dPrimary R i)]
  let F:=fun U : Subring (PrimeReduced R i.val)=>fraction U
  have images (S : Subring (ConductorAlgebra R)) :
      F ((S.map (primaryProject R i)).map reduction)=F (S.map (LPPConductorLocalDegree.primaryReduction R i.val)) :=
    congrArg F (Subring.map_map S reduction (primaryProject R i))
  have D:=congrArg F (actual_meet R i)
  change (fraction (PrimeReduced R i.val)* F (((realResidues R).map (primaryProject R i)).map reduction))/
    (F (((realIntegers R).map (primaryProject R i)).map reduction)* F (((fullResidues R).map (primaryProject R i)).map reduction)) = _
  rw [images,images,images,D]
  rfl

theorem unreduced_product :
    LPPActualClassNumber.actualFraction R=∏ i : Index R,
      (fraction (Primary R i)*fraction (dPrimary R i))/
        (fraction (bPrimary R i)*fraction (cPrimary R i)) := by
  classical
  change (_ * _) / (_ * _) = _
  rw [LPPConductorFractions.ringEquiv (actualCRT R),
    LPPConductorFractions.ringEquiv (actualSubringCRT R (realResidues R)),
    LPPConductorFractions.ringEquiv (actualSubringCRT R (realIntegers R)),
    LPPConductorFractions.ringEquiv (actualSubringCRT R (fullResidues R))]
  simp only [LPPConductorFractions.product,Finset.prod_div_distrib,Finset.prod_mul_distrib]

theorem product :
    LPPActualClassNumber.actualFraction R=∏ q∈(fullIndex R).primeFactors,localFraction R q := by
  classical
  rw [unreduced_product,←Finset.prod_coe_sort (fullIndex R).primeFactors (localFraction R)]
  exact Finset.prod_congr rfl (fun i _=>local_reduction R i)

end LPPActualConductorCRT

set_option linter.hashCommand false in
#print axioms LPPActualConductorCRT.actual_meet

set_option linter.hashCommand false in
#print axioms LPPActualConductorCRT.product
