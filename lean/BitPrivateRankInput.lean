module

public import ReachedInternalLiveDraft
public import SmallFactorStreamedTrials

@[expose] public section

/-! The reached rank length is obtained from the Euclidean strip count.
The represented rank is a natural and carries no enumerated population. -/
namespace BitPrivateRankInput

open FifthChildRationalPopulation (rawBox)
open FifthIncoming (fieldPrimes offsets)
open FairStoppedSuffix FairStoppedSuffix.Reader
open SmallFactorStreamedTrials (Input transform ret thenRead digitInput)

def rankInput (q M V Q r slope : ℕ) : Input ℕ :=
  transform (digitInput ((ReachedStripDigit.population q M V Q r slope)-1).size) Fin.val

theorem count_eq {q M V Q r size : ℕ} (s : ZMod q)
    (shape : (rawBox q M V Q r s).card = size)
    (qp : 0 < q) (hq : Q ∈ fieldPrimes M) (hr : r ∈ offsets M)
    (fit : PhysicalStripFibres.low M V ≤ PhysicalStripFibres.high M V) :
    ReachedStripDigit.population q M V Q r s.val = size :=
  (PhysicalStripRank.fullCount s qp hq hr fit).trans shape

theorem rank_eq (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {q M V Q r size : ℕ} (s : ZMod q) (shape : (rawBox q M V Q r s).card = size)
    (qp : 0 < q) (hq : Q ∈ fieldPrimes M) (hr : r ∈ offsets M)
    (fit : PhysicalStripFibres.low M V ≤ PhysicalStripFibres.high M V) :
    rankInput q M V Q r s.val = transform (ReachedStripDigit.read rh grh s shape).read Fin.val := by
  rw [ReachedStripDigit.exact_read rh grh s shape, SmallFactorStreamedTrials.digit_agrees,
    rankInput, count_eq s shape qp hq hr fit]

def rankThen {T : Type*} (q M V Q r slope : ℕ) (take : ℕ → Input T) : Input T :=
  thenRead (rankInput q M V Q r slope) take

theorem rank_then (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {q M V Q r size : ℕ} (s : ZMod q) (shape : (rawBox q M V Q r s).card = size)
    (qp : 0 < q) (hq : Q ∈ fieldPrimes M) (hr : r ∈ offsets M)
    (fit : PhysicalStripFibres.low M V ≤ PhysicalStripFibres.high M V) {T : Type*}
    (take : ℕ → Input T) (after : Fin (2^(size-1).size) → Reader T)
    (same : ∀ i, take i.val = (after i).read) :
    rankThen q M V Q r s.val take = ((ReachedStripDigit.read rh grh s shape).bind after).read := by
  rw [rankThen, rank_eq rh grh s shape qp hq hr fit, SmallFactorStreamedTrials.read_bind]
  funext w
  unfold transform thenRead
  cases hw : (ReachedStripDigit.read rh grh s shape).read w with
  | none => rfl
  | some hit =>
    rcases hit with ⟨i,rest⟩
    simp only [ret]
    exact congrFun (same i) rest

end BitPrivateRankInput

set_option linter.hashCommand false in
#print axioms BitPrivateRankInput.rank_then
