module

public import LPPResidueDet
public import LPPActualConductorCRT
public import LPPPhysicalGraphCount

@[expose] public section

/-! Astra 6.2. The conductor unit fraction is the product of the
actual incidence-graph determinant quotients at the conductor primes. -/
noncomputable section
namespace LPPResidueDetReadback
open LPPActualPicard LPPWeilBox LPPWeilFieldModel LPPTraceField LPPCMMajorOrder
open LPPActualFrobenius LPPConductorLocalDegree LPPFrobeniusGraph LPPFrobeniusDeterminant
open LPPActualFrobeniusReadback LPPActualConductorCRT LPPResidueDet LPPFiniteRingRank
open scoped BigOperators Polynomial
set_option maxHeartbeats 12000000
set_option maxRecDepth 15000
set_option synthInstance.maxHeartbeats 1700000
set_option synthInstance.maxSize 255
set_option autoImplicit false

variable {p : ℕ} {a b : ℤ}
  [Fact (Irreducible (Quartic p a b))] [Fact (Irreducible (TracePolynomial a b))]
variable (R : Regular p a b) (q : ℕ) [Fact q.Prime]

abbrev Graph := actualGraph (q:=q) R
abbrev Frobenius := actualFrobenius (q:=q) R
private abbrev MeetHom := (meetAlgebra R q)→+*Closure q

theorem characters_component (x : Components (Graph R q)) :
    LPPPhysicalGraphCount.characters R q (component (Graph R q) (Frobenius R q) x)=
      permutation (q:=q) (meetAlgebra R q) (LPPPhysicalGraphCount.characters R q x) := by
  refine Quotient.inductionOn x ?_
  intro v
  cases v <;> apply RingHom.ext <;> intro y <;> rfl

def componentPerm : Equiv.Perm (Components (Graph R q)) :=
  (LPPPhysicalGraphCount.characters R q).symm.permCongr (permutation (q:=q) (meetAlgebra R q))

theorem componentPerm_apply (x : Components (Graph R q)) :
    componentPerm R q x=component (Graph R q) (Frobenius R q) x := by
  apply (LPPPhysicalGraphCount.characters R q).injective
  let E : Components (Graph R q) ≃ MeetHom R q := LPPPhysicalGraphCount.characters R q
  let P := permutation (q:=q) (meetAlgebra R q)
  change E (E.symm (P (E x))) = E (component (Graph R q) (Frobenius R q) x)
  exact (E.apply_symm_apply (P (E x))).trans (characters_component R q x).symm

theorem component_det (t : ℂ) :
    LinearMap.det (atComponent (Graph R q) (Frobenius R q) t)=
      determinant (q:=q) (meetAlgebra R q) t := by
  let E : Components (Graph R q)≃MeetHom R q := LPPPhysicalGraphCount.characters R q
  letI : Finite (MeetHom R q) := finiteHom _ _
  letI : Fintype (MeetHom R q) := Fintype.ofFinite _
  letI : Finite (Components (Graph R q)) := Finite.of_injective E E.injective
  letI : Fintype (Components (Graph R q)) := Fintype.ofFinite _
  have e : component (Graph R q) (Frobenius R q)=
      (componentPerm R q : Components (Graph R q)→Components (Graph R q)) :=
    funext (fun x=>(componentPerm_apply R q x).symm)
  unfold atComponent determinant
  rw [e]
  apply LPPOrbitProduct.det_transport (componentPerm R q) (permutation (q:=q) (meetAlgebra R q)) E
  intro x
  rw [componentPerm_apply]
  exact characters_component R q x

private theorem edge_det (t : ℂ) :
    LinearMap.det (atEdge (Graph R q) (Frobenius R q) t)=determinant (q:=q) (PrimeReduced R q) t :=
  rfl

private theorem vertex_det (t : ℂ) :
    LinearMap.det (atVertex (Graph R q) (Frobenius R q) t)=
      determinant (q:=q) (leftAlgebra R q) t*determinant (q:=q) (rightAlgebra R q) t := by
  letI : Fintype (Left R q) := Fintype.ofFinite _
  letI : Fintype (Right R q) := Fintype.ofFinite _
  exact LPPOrbitProduct.det_sum (permutation (q:=q) (leftAlgebra R q))
    (permutation (q:=q) (rightAlgebra R q)) t

theorem local_readback : (localFraction R q:ℂ)=ratio R q := by
  letI : IsReduced (leftAlgebra R q) := LPPMeetGraph.sub_reduced (leftAlgebra R q)
  letI : IsReduced (rightAlgebra R q) := LPPMeetGraph.sub_reduced (rightAlgebra R q)
  letI : IsReduced (meetAlgebra R q) := LPPMeetGraph.sub_reduced (meetAlgebra R q)
  have zero := reducedCharacteristic R q
  have edge := unit_fraction (PrimeReduced R q) zero
  have left := unit_fraction (leftAlgebra R q) (Subtype.ext zero : (q:leftAlgebra R q)=0)
  have right := unit_fraction (rightAlgebra R q) (Subtype.ext zero : (q:rightAlgebra R q)=0)
  have meet := unit_fraction (meetAlgebra R q) (Subtype.ext zero : (q:meetAlgebra R q)=0)
  rw [ratio,dif_pos (Fact.out : q.Prime)]
  simp only [localFraction,ratioAt,Complex.ofReal_div,Complex.ofReal_mul,edge,left,right,meet,
    edge_det,component_det,vertex_det]

theorem readback : CycleReadback := by
  intro p a b R
  letI : Fact (Irreducible (Quartic p a b)) :=
    ⟨LPPWeilIrreducible.actual R.large R.box R.regular⟩
  letI : Fact (Irreducible (TracePolynomial a b)) := ⟨traceIrreducible R.regular⟩
  rw [LPPActualConductorCRT.product,Complex.ofReal_prod]
  apply Finset.prod_congr rfl
  intro q hq
  letI : Fact q.Prime := ⟨Nat.prime_of_mem_primeFactors hq⟩
  exact local_readback R q

end LPPResidueDetReadback

set_option linter.hashCommand false in
#print axioms LPPResidueDetReadback.readback
