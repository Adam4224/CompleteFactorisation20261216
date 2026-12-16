module

public import LPPComponentCharacters
public import LPPConductorIntersectionCard
public import LPPActualFrobeniusReadback

@[expose] public section

/-! Astra 6.2. The quotient of the actual reduced conductor ring has q to
the complex incidence-cokernel dimension elements, at every conductor prime. -/
noncomputable section
namespace LPPPhysicalGraphCount
open LPPActualPicard LPPActualFrobenius LPPWeilBox LPPWeilFieldModel LPPTraceField
open LPPCMMajorOrder LPPConductorLocalDegree LPPFrobeniusGraph LPPActualFrobeniusReadback
open scoped BigOperators Polynomial
variable {p : ℕ} {a b : ℤ} [Fact (Irreducible (Quartic p a b))] [Fact (Irreducible (TracePolynomial a b))]
variable (R : Regular p a b) (q : ℕ) [Fact q.Prime]

def characters :
    Components (actualGraph (q:=q) R)≃(↥(leftAlgebra R q⊓rightAlgebra R q)→+*Closure q) :=
  LPPComponentCharacters.equiv (leftAlgebra R q) (rightAlgebra R q) (reducedCharacteristic R q)

theorem local_count :
    Nat.card (LocalQuotient R q)=q^Module.finrank ℂ
      ((Edge R q→ℂ) ⧸ LinearMap.range (difference (K:=ℂ) (actualGraph (q:=q) R))) := by
  let G:=actualGraph (q:=q) R
  let B:=leftAlgebra R q
  let C:=rightAlgebra R q
  letI : Fintype (Edge R q):=Fintype.ofFinite _
  letI : Fintype (Left R q):=Fintype.ofFinite _
  letI : Fintype (Right R q):=Fintype.ofFinite _
  let e:=Nat.card (Edge R q)
  let l:=Nat.card (Left R q)
  let r:=Nat.card (Right R q)
  let m:=Nat.card (Components G)
  let d:=Module.finrank ℂ ((Edge R q→ℂ) ⧸ LinearMap.range (difference (K:=ℂ) G))
  have v:=LPPFrobeniusGraph.rank (K:=ℂ) G
  simp only [←Nat.card_eq_fintype_card] at v
  change d+(l+r)=e+m at v
  have h:=LPPConductorIntersectionCard.exact (leftImage R q) (rightImage R q)
  change Nat.card (PrimeReduced R q)*Nat.card (↥(B⊓C))=
    (Nat.card B*Nat.card C)*Nat.card (LocalQuotient R q) at h
  have meet : Nat.card (↥(B⊓C))=q^m :=
    (LPPReducedEmbeddingCard.actualMeet R).trans (congrArg (q^·) (Nat.card_congr (characters R q)).symm)
  rw [meet,LPPReducedEmbeddingCard.actualEdge,show Nat.card B=q^l from LPPReducedEmbeddingCard.actualLeft R,
    show Nat.card C=q^r from LPPReducedEmbeddingCard.actualRight R,←pow_add,←pow_add] at h
  change q^(e+m)=q^(l+r)*Nat.card (LocalQuotient R q) at h
  change Nat.card (LocalQuotient R q)=q^d
  apply Nat.eq_of_mul_eq_mul_left (pow_pos (Fact.out : q.Prime).pos (l+r))
  rw [←h,←pow_add,←v,Nat.add_comm d]

theorem count : EmbeddingCounts := by
  intro p a b R
  letI : Fact (Irreducible (Quartic p a b)):=⟨LPPWeilIrreducible.actual R.large R.box R.regular⟩
  letI : Fact (Irreducible (TracePolynomial a b)):=⟨traceIrreducible R.regular⟩
  intro q hq
  letI : Fact q.Prime:=⟨Nat.prime_of_mem_primeFactors hq⟩
  exact local_count R q

end LPPPhysicalGraphCount
set_option linter.hashCommand false in
#print axioms LPPPhysicalGraphCount.count
