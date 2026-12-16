module

public import LPPActualFrobenius
public import LPPFinalNativeFibres

@[expose] public section

/-! Astra 6.2. Reduction of the primary conductor polynomial theorem to
the finite-field embedding counts and their cycle-factor readback.
The graph determinant and roots-of-unity construction are now native. -/
noncomputable section
namespace LPPActualFrobeniusReadback
open LPPActualPicard LPPWeilBox LPPWeilFieldModel LPPTraceField LPPCMMajorOrder
open LPPConductorLocalDegree LPPActualFrobenius LPPFrobeniusGraph LPPFrobeniusDeterminant
open LPPConductorSpectral
open scoped BigOperators Polynomial
set_option maxHeartbeats 13000000
set_option maxRecDepth 15500
set_option synthInstance.maxHeartbeats 1800000
set_option synthInstance.maxSize 255

variable {p : ℕ} {a b : ℤ}
  [Fact (Irreducible (Quartic p a b))] [Fact (Irreducible (TracePolynomial a b))]

def ratioAt (R : Regular p a b) (q : ℕ) [Fact q.Prime] : ℂ :=
  let G := actualGraph (q:=q) R
  let F := actualFrobenius (q:=q) R
  (LinearMap.det (atEdge G F (1/(q:ℂ)))*LinearMap.det (atComponent G F (1/(q:ℂ))))/
    LinearMap.det (atVertex G F (1/(q:ℂ)))

def ratio (R : Regular p a b) (q : ℕ) : ℂ :=
  if h:q.Prime then
    letI : Fact q.Prime := ⟨h⟩
    ratioAt R q
  else 1

def roots (R : Regular p a b) (q : ℕ) : Multiset ℂ :=
  if h:q.Prime then
    letI : Fact q.Prime := ⟨h⟩
    (graphFactor (q:=q) R).choose
  else 0

private theorem rootsAt (R : Regular p a b) (q : ℕ) [Fact q.Prime] :
    roots R q=(graphFactor (q:=q) R).choose := by
  unfold roots
  rw [dif_pos (Fact.out : q.Prime)]

private theorem factor_eq (R : Regular p a b) (q : ℕ) [Fact q.Prime] :
    ratio R q=localFactor q (roots R q) := by
  let G := actualGraph (q:=q) R
  let A := actualFrobenius (q:=q) R
  letI : Fintype (Edge R q) := Fintype.ofFinite _
  letI : Fintype (Left R q) := Fintype.ofFinite _
  letI : Fintype (Right R q) := Fintype.ofFinite _
  have prime : q.Prime := Fact.out
  have q0 : (q:ℂ)≠0 := Nat.cast_ne_zero.mpr prime.ne_zero
  have H := exactDeterminant G A (1/(q:ℂ))
  have nonzero : LinearMap.det (atVertex G A (1/(q:ℂ)))≠0 :=
    LPPFrobeniusSpectrum.permutation_nonzero (Equiv.sumCongr A.left A.right) prime
  have factor := (graphFactor (q:=q) R).choose_spec.2.2 _ (one_div_ne_zero q0)
  have func : (fun z : ℂ=>1-(1/(q:ℂ))*z)=(fun z=>1-z/(q:ℂ)) := by
    funext z
    ring
  rw [func] at factor
  rw [rootsAt R q,ratio,dif_pos prime]
  unfold ratioAt localFactor
  apply (div_eq_iff nonzero).mpr
  rw [←factor]
  exact H.trans (mul_comm _ _)

def EmbeddingCounts : Prop :=
  ∀ (p : ℕ) (a b : ℤ) (R : Regular p a b),
    letI : Fact (Irreducible (Quartic p a b)) :=
      ⟨LPPWeilIrreducible.actual R.large R.box R.regular⟩
    letI : Fact (Irreducible (TracePolynomial a b)) := ⟨traceIrreducible R.regular⟩
    ∀ (q : ℕ) (hq : q∈(fullIndex R).primeFactors),
      letI : Fact q.Prime := ⟨Nat.prime_of_mem_primeFactors hq⟩
      Nat.card (LocalQuotient R q)=
        q^Module.finrank ℂ
          ((Edge R q→ℂ) ⧸ LinearMap.range (difference (K:=ℂ) (actualGraph (q:=q) R)))

def CycleReadback : Prop :=
  ∀ (p : ℕ) (a b : ℤ) (R : Regular p a b),
    letI : Fact (Irreducible (Quartic p a b)) :=
      ⟨LPPWeilIrreducible.actual R.large R.box R.regular⟩
    letI : Fact (Irreducible (TracePolynomial a b)) := ⟨traceIrreducible R.regular⟩
    (LPPActualClassNumber.actualFraction R:ℂ)=∏ q∈(fullIndex R).primeFactors,ratio R q

theorem polynomial (count : EmbeddingCounts) (readback : CycleReadback) : PolynomialInput := by
  intro p a b R
  letI : Fact (Irreducible (Quartic p a b)) :=
    ⟨LPPWeilIrreducible.actual R.large R.box R.regular⟩
  letI : Fact (Irreducible (TracePolynomial a b)) := ⟨traceIrreducible R.regular⟩
  refine ⟨roots R,?_,?_,?_⟩
  · intro q hq z hz
    letI : Fact q.Prime := ⟨Nat.prime_of_mem_primeFactors hq⟩
    rw [rootsAt R q] at hz
    exact (graphFactor (q:=q) R).choose_spec.2.1 z hz
  · intro q hq
    letI : Fact q.Prime := ⟨Nat.prime_of_mem_primeFactors hq⟩
    rw [rootsAt R q,(graphFactor (q:=q) R).choose_spec.1]
    exact count p a b R q hq
  · rw [readback p a b R]
    exact Finset.prod_congr rfl (fun q hq=>by
      letI : Fact q.Prime := ⟨Nat.prime_of_mem_primeFactors hq⟩
      exact factor_eq R q)

theorem published
    (stark : LPPStarkGeometry.Proposition42)
    (count : EmbeddingCounts) (readback : CycleReadback)
    (rosser : LPPPrimeProduct59.RosserSchoenfeld)
    (picard : LPPActualClassNumber.PicardFormulaInput)
    (geometry : LPPGeometryTransfer.PlaneInput) :
    GuardedCantorRecognition.PublishedFibres :=
  LPPFinalNativeFibres.published_by_sources stark (polynomial count readback) rosser picard geometry

end LPPActualFrobeniusReadback

set_option linter.hashCommand false in
#print axioms LPPActualFrobeniusReadback.polynomial
set_option linter.hashCommand false in
#print axioms LPPActualFrobeniusReadback.published
