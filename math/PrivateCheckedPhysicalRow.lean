module

public import PrivatePhysicalProduct
public import PrivateOriginalRows

@[expose] public section

/-! Astra 6.2. A failed norm identity is included in the failure event
priced on the complete private screen and same-field source tapes. -/
noncomputable section
namespace PrivateCheckedPhysicalRow
open Filter Finset FifthWindowCase FifthIncoming FifthIncomingPublic FifthOwnRationalPopulation
open FifthIncomingNormalization (M)
open MainTopRecursiveInterface MainRoutedSchedule
open MainPrivateScreenReports (State launchable)
open MainPrivateScreenScan
open PrivateWordProduct (Records)
open PrivateWindowMinimum (represented)
open CantorPointCountFibres
open scoped Classical Topology BigOperators
set_option synthInstance.maxSize 4096
set_option maxRecDepth 19000
set_option maxHeartbeats 7000000

def defect (N Q r a : ℕ) (fs : SmallPart.Factors) : MainInternalChildLoop.Outcome N Records → Prop
  | .failed => True
  | .factor _ _ => False
  | .row ws => ¬(ws.map Prod.fst=fs ∧ PrivateWordProduct.units N Q r ws ∧ PrivateWordProduct.value N Q r ws=(a:ZMod N))

def checkedAfter {N n a : ℕ} (A : OriginalMainLocalCount.BaseFamily N n) (Q r : ℕ) (xs : List (Option ℤ))
    (bad : ℤ) (reserve : ℚ) : ScanResult N a→ℝ
  | .discarded _ | .stopped _ => 1
  | .launch _ st _ =>
    let U:=RoutedPrivateFactorSearch.RowTape N Q r reserve st.factors
    (((univ : Finset U).filter (fun t=>defect N Q r a st.factors
      (RoutedPrivateFactorSearch.run N n A Q r xs bad reserve st.factors t))).card:ℝ)/Fintype.card U

def failure {N n a : ℕ} (A : OriginalMainLocalCount.BaseFamily N n) (Q r : ℕ) (xs : List (Option ℤ))
    (bad : ℤ) (reserve : ℚ) (caps : Caps) (used : Counts) (st : State a) :=
  (∑t : PrivateExecutedScreenTape.Coins N,
    checkedAfter A Q r xs bad reserve (scan caps (PrivateExecutedScreenTape.reports N t) printedOrder used st)) /
      Fintype.card (PrivateExecutedScreenTape.Coins N)

theorem sameFailure : ∀ᶠ N : ℕ in atTop,∀(n : ℕ)[NeZero N](A : OriginalMainLocalCount.BaseFamily N n),
    (∀q : ℕ,q.Prime → q≤2^topBits N → ¬q∣N) →
    ∀Q∈fieldPrimes (M N),∀r∈offsets (M N),IsUnit (Q:ZMod N) → ∀xs : List (Option ℤ),
    ∀(bad : ℤ)(reserve : ℚ)(a : ℕ)(caps : Caps)(used : Counts)(st : State a),
      failure A Q r xs bad reserve caps used st=PrivatePhysicalRow.failure A Q r xs bad reserve caps used st := by
  filter_upwards [PrivatePhysicalProduct.returned] with N product
  intro n inst A rough Q hQ r hr qU xs bad reserve a caps used st
  unfold failure PrivatePhysicalRow.failure
  congr 1
  apply sum_congr rfl
  intro t _
  cases scan caps (PrivateExecutedScreenTape.reports N t) printedOrder used st with
  | discarded u => rfl
  | stopped reason => rfl
  | launch u last ready =>
    dsimp only [checkedAfter,PrivatePhysicalRow.afterScan]
    congr 3
    ext tape
    simp only [mem_filter,mem_univ,true_and]
    cases out : RoutedPrivateFactorSearch.run N n A Q r xs bad reserve last.factors tape with
    | failed => simp [defect,MainInternalChildLoop.Outcome.failedFlag]
    | factor d h => simp [defect,MainInternalChildLoop.Outcome.failedFlag]
    | row ws =>
      have valid:=product n A rough Q hQ r hr qU xs a last ready bad reserve tape ws out
      simp [defect,valid,MainInternalChildLoop.Outcome.failedFlag]

theorem completed (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (lpp : LPPPointCountFibres)
    {c : ℝ} (cp : 0<c) (models : FastEllipticPublished.PublishedTriples c) (reserve : ℚ) (rr : 0<reserve) :
    ∀ᶠ N : ℕ in atTop,∀ {n : ℕ} [NeZero N] (deg : n+2=mainDegree N),0<N → ¬N.Prime →
    (∀q : ℕ,q.Prime → q≤2^topBits N → ¬q∣N) →
    ∀(b : Polynomial (ZMod 2))(mo : b.Monic)(ir : Irreducible b)(bd : b.natDegree=n+2)
      (base : FifthIncomingPublic.BaseFamily N n (M N) b),
    let A:=asInternal deg mo ir bd base
    ∀Q∈fieldPrimes (M N),∀r∈offsets (M N),IsUnit (Q:ZMod N) →
    ∀xs : List (Option ℤ),xs.length=n+2 → MainExecutedNormHeight.Supported N xs →
    ∀z : KalaiClassLaw.Reduced N,z∈represented (MainFivePrivateClasses.mask A base.form Q r xs) →
    ∀(caps : Caps)(used : Counts)(st : State z.a),(∀j,used.visits j<caps.visits j) → used.launches<caps.launches →
    ∀bad : ℤ,failure A Q r xs bad reserve caps used st ≤ PrivateOriginalRows.failureBudget N := by
  filter_upwards [sameFailure,PrivatePhysicalRow.completed rh grh lpp cp models reserve rr] with N same bound
  intro n inst deg pos comp rough b mo ir bd base A Q hQ r hr unit xs len sup z hz caps used st room left bad
  rw [same n A rough Q hQ r hr unit xs bad reserve z.a caps used st]
  exact bound deg pos comp rough b mo ir bd base Q hQ r hr xs len sup z hz caps used st room left bad

end PrivateCheckedPhysicalRow
