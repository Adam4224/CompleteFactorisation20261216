module

public import PrivatePhysicalRow

@[expose] public section

/-! Astra 6.2. Under the original field measure the shared
class and its independent endpoints support the full physical five-screen
transaction and every source it launches, at their original supply price. -/
noncomputable section
namespace PrivateOriginalRows
open Filter Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingPublic FifthOwnRationalPopulation
open FifthIncomingNormalization (M)
open MainTopRecursiveInterface FifthPhysicalRecursiveSource
open PrivateWindowMinimum (represented)
open MainPrivateScreenReports (initial)
open MainPrivateScreenScan (Caps Counts)
open CantorPointCountFibres
open FastEllipticWeightedSource (WeightedClasses HasseLower)
open FifthCleanOctaves (onField)
open scoped Classical Topology BigOperators
set_option synthInstance.maxSize 4096
set_option maxRecDepth 19000
set_option maxHeartbeats 6500000

def failureBudget (N : ℕ) : ℝ := (20*(N.size:ℝ))/2^(128*N.size)+1/(16*2^(N.size:ℕ))

def priced {N n : ℕ} (A : OriginalMainLocalCount.BaseFamily N n) (Q r : ℕ) (xs : List (Option ℤ))
    (reserve : ℚ) (S : Finset (KalaiClassLaw.Reduced N)) :=
  S.filter (fun z=>∀(caps : Caps)(used : Counts),(∀j,used.visits j<caps.visits j) → used.launches<caps.launches →
    ∀bad : ℤ,PrivatePhysicalRow.failure A Q r xs bad reserve caps used (initial z.a z.positive)≤failureBudget N)

theorem originalField (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (lpp : LPPPointCountFibres)
    {cT cS : ℝ} (t0 : 0<cT) (s0 : 0<cS) (weighted : WeightedClasses cT cS) (hasse : HasseLower)
    (reserve : ℚ) (rr : 0<reserve) (η : ℝ) (ep : 0<η) :
    ∀ᶠ N : ℕ in atTop,∀(n : ℕ)(deg : n+2=mainDegree N)(height : 4≤M N)(odd : Odd N)
    (pos : 0<N),¬N.Prime → (∀q : ℕ,q.Prime → q≤2^topBits N → ¬q∣N) →
    ∀(b : Polynomial (ZMod 2))(mo : b.Monic)(ir : Irreducible b)(bd : b.natDegree=n+2)
      (large : 64≤N.size)(sp : 0<ShortScorePhysicalWidth.sigma N),
    let base:=physicalBase N n height odd b ir bd
    let A:=asInternal deg mo ir bd base
    let u:=originalSampler N large sp
    onField u N n (fun Q r xs=>if MainPhysicalPrivateQuota.misses pos (KalaiOuterAcceptance.scale_covers N)
      (priced A Q r xs reserve (represented (MainFivePrivateClasses.mask A base.form Q r xs))) η
      then 1 else 0) ≤ (D N)^(-2*B N)+1/16 := by
  obtain ⟨positive,elliptic⟩:=FastEllipticWeightedSource.published t0 s0 weighted hasse
  filter_upwards [MainPhysicalPrivateQuota.epochInputs rh grh η ep,
    PrivatePhysicalRow.completed rh grh lpp positive elliptic reserve rr] with N original completed
  intro n deg height odd pos comp rough b mo ir bd large sp base A u
  let S := fun Q r xs=>represented (MainFivePrivateClasses.mask A base.form Q r xs)
  have eq (Q r : ℕ) (hq : Q∈fieldPrimes (M N)) (hr : r∈offsets (M N)) (xs : List (Option ℤ))
      (len : xs.length=n+2) (sup : MainExecutedNormHeight.Supported N xs) :
      priced A Q r xs reserve (S Q r xs)=S Q r xs := by
    apply Finset.filter_true_of_mem
    intro z hz caps used room free bad
    exact completed deg pos comp rough b mo ir bd base Q hq r hr xs len sup z hz caps used
      (initial z.a z.positive) room free bad
  have law := original n pos deg odd rough b mo ir bd base large sp
  apply le_trans _ law
  unfold onField originalMean
  apply div_le_div_of_nonneg_right _ (by unfold envSize;positivity)
  apply sum_le_sum
  intro Q hQ
  apply sum_le_sum
  intro r hr
  dsimp only [u]
  simp only [originalSamplerTape]
  apply le_of_eq
  apply MainExecutedCoefficientSupport.original
  · exact sp
  · intro xs len sup
    rw [eq Q r hQ hr xs len sup]

end PrivateOriginalRows
#print axioms PrivateOriginalRows.originalField
