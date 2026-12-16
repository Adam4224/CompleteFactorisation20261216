module

public import AuxiliaryGoodCellCounts

@[expose] public section

/-! Astra 6.2. Exact support inclusions for the literal three auxiliary
ranked search sets on an ordinary source or a marked internal tape. -/
noncomputable section
namespace AuxiliaryLiteralSearchSets
open Real Finset FifthIncoming FifthIncomingPublic
open AuxiliaryPrintedScales AuxiliaryPrintedProfile AuxiliaryTwentyReferences
open AuxiliaryDividedAnchors AuxiliarySignedScales
open AuxiliarySameFieldIncoming (S)
open AuxiliaryCleanTape (Status)
open MainParentChildIncidences (tapeForm)
open FifthChildRationalPopulation (rawBox)
open scoped Classical BigOperators
set_option maxHeartbeats 4200000
set_option maxRecDepth 12000

theorem source {R : Row} {N n p Q r : ℕ} [Fact p.Prime]
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (bad : Status R N) (xs : List (Option ℤ))
    (hQ : Q∈fieldPrimes (height d N)) (hr : r∈offsets (height d N)) (qp : p<Q)
    (μpos : 0<AuxiliaryCleanSource.μ R N p f Q r) (good : ¬AuxiliaryCleanSource.failed R N p f bad Q r xs) :
    let V := alphabet d (value R.width) N
    let P := S R N p Q r
    let Z := FieldIncidences.candidates (tapeForm Q r (f Q r) xs) P (2^exponent R N) 1 0
    let C := AuxiliaryCleanSource.clean R N p f bad Q r xs
    AuxiliaryTwentyReferences.ref R N 1 p/2≤(P.card:ℝ) ∧
    P⊆rawBox p (height d N) V Q r ((r:ZMod p)*(Q:ZMod p)⁻¹) ∧ Z⊆P ∧ C⊆Z ∧
    AuxiliaryCleanSource.μ R N p f Q r/4≤(C.card:ℝ) ∧
    (Z.card:ℝ)≤3*AuxiliaryCleanSource.μ R N p f Q r/2 := by
  intro V P Z C
  obtain ⟨nd,k,u,cz⟩ := AuxiliaryGoodCellCounts.ownCounts f bad xs μpos good
  have enough : AuxiliaryTwentyReferences.ref R N 1 p/2≤(P.card:ℝ) := le_of_not_gt nd
  have raw := AuxiliaryRawRank.sourceSubset hQ hr qp (y:=alphabet mainD a N) (V:=V)
  have sub : Z⊆P := (filter_subset _ _).trans (filter_subset _ _)
  exact ⟨enough,raw,sub,cz,k,u⟩

theorem internal {R : Row} {N n q Q r : ℕ} [Fact q.Prime]
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (bad : Status R N) (s : ZMod q) (xs : List (Option ℤ))
    (hQ : Q∈fieldPrimes (height d N)) (hr : r∈offsets (height d N))
    (len : xs.length=n+2) (mark : marked Q r (f Q r) s xs)
    (good : ¬AuxiliaryCleanInternal.failed R N f bad Q r s xs) :
    let V := alphabet d (value R.width) N
    let P := AuxiliaryTaggedPoints.points q 1 (alphabet mainD a N) (height d N) V Q r s
    let Z := FieldIncidences.candidates (tapeForm Q r (f Q r) xs) (S R N 1 Q r) (2^exponent R N) q s.val
    let C := AuxiliaryCleanInternal.clean R N f bad Q r s xs
    AuxiliaryTwentyReferences.ref R N q 1/2≤(P.card:ℝ) ∧ P⊆rawBox q (height d N) V Q r s ∧
    Z⊆P ∧ C⊆Z ∧ AuxiliaryCleanInternal.μ R N f Q r s/4≤(C.card:ℝ) ∧
    (Z.card:ℝ)≤3*AuxiliaryCleanInternal.μ R N f Q r s/2 := by
  intro V P Z C
  obtain ⟨nd,k,u,cz⟩ := AuxiliaryGoodCellCounts.rootCounts f bad s xs len mark good
  have enough : AuxiliaryTwentyReferences.ref R N q 1/2≤(P.card:ℝ) := le_of_not_gt nd
  have raw := AuxiliaryRawRank.internalSubset s hQ hr (y:=alphabet mainD a N) (V:=V)
  have sub : Z⊆P := by
    dsimp only [Z,S]
    rw [AuxiliaryActualIncidence.candidatesEq _ xs s mark.1]
    exact filter_subset _ _
  exact ⟨enough,raw,sub,cz,k,u⟩

end AuxiliaryLiteralSearchSets
#print axioms AuxiliaryLiteralSearchSets.source
#print axioms AuxiliaryLiteralSearchSets.internal
