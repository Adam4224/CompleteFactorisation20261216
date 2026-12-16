module

public import RoutedPhysicalInputs
public import RoutedSourceTransactionBounds

@[expose] public section

/-! Astra 6.2. On the original physical field and coefficient law, the
private classes passing the five screened windows supply one or more
actual primes in each window. Every tagged prime in the represented
norm has the all-history physical source guarantee. -/

noncomputable section
namespace RoutedExecutedFieldSupply
open Filter Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingPublic
open FifthOwnRationalPopulation FifthPhysicalRecursiveSource MainTopRecursiveInterface
open FifthIncomingNormalization (M)
open MainRoutedSchedule (Tagged)
open FifthPrintedStoppedSource (rawInverse)
open FifthCleanOctaves (onField)
open PrivateWindowMinimum (represented)
open PrivateWindowPopulations (Bin expn Mask usable primes)
open MainExecutedGateJoin (RatCoins)
open MainExecutedAlgebraicGate (Coins)
open MainExecutedNormHeight (Supported)
open RoutedExecutedChildren (start)
open MainInternalRecursiveExecution (FamilyTape)
open MainInternalChildLoop (Outcome Tape)
open MainInternalRequestLoop (Word)
open MainInternalDepthFirst (budgetScale)
open KalaiClassLaw (Reduced)
open scoped Classical BigOperators Topology

set_option synthInstance.maxSize 4096
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000

abbrev ChildTape (N : ℕ) (j : Fin 5) (Q r : ℕ) :=
  Tape (FamilyTape N Q r (RatCoins N) (Coins N) N.size.size (start N j)) (2^start N j)

abbrev PhysicalTape (N : ℕ) (j : Fin 5) (p Q r : ℕ) (reserve : ℚ) :=
  RoutedSourceTransaction.SearchTape N (MainRoutedRaw.domain N j p Q r)
    (RatCoins N) (Coins N) (ChildTape N j Q r) (rawInverse reserve N)

abbrev Program (reserve : ℚ) :=
  (N n : ℕ) → OriginalMainLocalCount.BaseFamily N n → (j : Fin 5) → (p Q r : ℕ) →
    List (Option ℤ) → ℤ → PhysicalTape N j p Q r reserve → Unit×Outcome N Word

instance physicalTapeNonempty (N : ℕ) (j : Fin 5) (p Q r : ℕ) (reserve : ℚ) :
    Nonempty (PhysicalTape N j p Q r reserve) := by
  let D := MainRoutedRaw.domain N j p Q r
  letI : Nonempty (Fin (FifthOwnRawSearch.rankSpace D.card)) := ⟨⟨0,Nat.pow_pos (by decide)⟩⟩
  change Nonempty (Tape (RoutedSourceTransaction.RankBlock D (RatCoins N) (Coins N) (ChildTape N j Q r)) _)
  infer_instance

theorem tapePositive (N : ℕ) (j : Fin 5) (p Q r : ℕ) (reserve : ℚ) :
    0<Fintype.card (PhysicalTape N j p Q r reserve) := Fintype.card_pos

def failureCard {reserve : ℚ} (execute : Program reserve) {N n : ℕ}
    (A : OriginalMainLocalCount.BaseFamily N n) (j : Fin 5) (p Q r : ℕ)
    (xs : List (Option ℤ)) (bad : ℤ) : ℕ :=
  ((univ : Finset (PhysicalTape N j p Q r reserve)).filter
    (fun t=>(execute N n A j p Q r xs bad t).2.failedFlag=true)).card

def successCard {reserve : ℚ} (execute : Program reserve) {N n : ℕ}
    (A : OriginalMainLocalCount.BaseFamily N n) (j : Fin 5) (p Q r : ℕ)
    (xs : List (Option ℤ)) (bad : ℤ) : ℕ :=
  ((univ : Finset (PhysicalTape N j p Q r reserve)).filter
    (fun t=>(execute N n A j p Q r xs bad t).2.failedFlag=false)).card

theorem fullCard {reserve : ℚ} (execute : Program reserve) {N n : ℕ}
    (A : OriginalMainLocalCount.BaseFamily N n) (j : Fin 5) (p Q r : ℕ)
    (xs : List (Option ℤ)) (bad : ℤ) :
    failureCard execute A j p Q r xs bad + successCard execute A j p Q r xs bad =
      Fintype.card (PhysicalTape N j p Q r reserve) := by
  unfold failureCard successCard
  let f := fun t : PhysicalTape N j p Q r reserve=>(execute N n A j p Q r xs bad t).2.failedFlag
  have e : (univ.filter (fun t=>f t=false)) = univ.filter (fun t=>¬f t=true) := by
    ext t
    simp only [mem_filter,mem_univ,true_and]
    cases f t <;> decide
  change (univ.filter (fun t=>f t=true)).card+(univ.filter (fun t=>f t=false)).card=_
  rw [e,card_filter_add_card_filter_not,card_univ]

/-- One concrete algorithm supplies this single bound on each reached
original source. The gate construction can be verified independently. -/
def AbortCard {reserve : ℚ} (execute : Program reserve) (N : ℕ) : Prop :=
  ∀(n : ℕ)(deg : n+2=mainDegree N)(height : 4≤M N)(odd : Odd N),
    0<N → ¬N.Prime → (∀q : ℕ,q.Prime → q≤2^topBits N → ¬q∣N) →
    ∀(b : Polynomial (ZMod 2))(mo : b.Monic)(ir : Irreducible b)(bd : b.natDegree=n+2),
    let base:=physicalBase N n height odd b ir bd
    let A:=asInternal deg mo ir bd base
    ∀Q∈fieldPrimes (M N),∀r∈offsets (M N),
    ∀xs : List (Option ℤ),xs.length=n+2 → Supported N xs →
    ∀(j : Fin 5)(p : ℕ),Tagged N j p → RoutedExecutedChildren.passes A j p Q r xs →
    ∀bad : ℤ,budgetScale N*failureCard execute A j p Q r xs bad≤
      Fintype.card (PhysicalTape N j p Q r reserve)

def pays {reserve : ℚ} (execute : Program reserve) {N n : ℕ}
    (A : OriginalMainLocalCount.BaseFamily N n) (j : Fin 5) (p Q r : ℕ)
    (xs : List (Option ℤ)) : Prop :=
  ∀bad : ℤ,15*Fintype.card (PhysicalTape N j p Q r reserve)≤16*successCard execute A j p Q r xs bad

def paying {reserve : ℚ} (execute : Program reserve) {N n : ℕ}
    (A : OriginalMainLocalCount.BaseFamily N n) (Q r : ℕ) (xs : List (Option ℤ))
    (S : Finset (Reduced N)) :=
  S.filter (fun z=>∀j : Fin 5,(∃p,Tagged N j p ∧ p∣z.a) ∧
    ∀p,Tagged N j p → p∣z.a → pays execute A j p Q r xs)

theorem someTag : ∀ᶠ N : ℕ in atTop, ∀ (mask : Mask N) (z : Reduced N),z∈represented mask →
    ∀j : Fin 5,∃p,Tagged N j p ∧ p∣z.a := by
  filter_upwards [PrivateWindowPopulations.ranges] with N bands
  intro mask z repr j
  obtain ⟨x,norm⟩ := (mem_filter.mp repr).2
  let mid : Bin N :=
    ⟨j,MainRoutedSchedule.centre N j,mem_Icc.mpr ⟨Nat.sub_le _ _,Nat.le_add_right _ _⟩⟩
  have count : 0<MainRoutedSchedule.count N j := by
    by_contra! zero
    have z := Nat.eq_zero_of_le_zero zero
    have none : MainRoutedSchedule.centre N j=0 := by simp [MainRoutedSchedule.centre,z]
    have center : 0<MainRoutedSchedule.centre N j := bands.1 mid
    omega
  have mass := (x.1.property j).1
  have existsBin : ∃ i : Bin N,i.1=j ∧ 0<(x.1.val i).val := by
    by_contra! no
    have z : (∑ i∈univ.filter (fun i : Bin N=>i.1=j), (x.1.val i).val)=0 := by
      apply sum_eq_zero
      intro i hi
      exact Nat.eq_zero_of_le_zero (no i (mem_filter.mp hi).2)
    omega
  obtain ⟨i,ij,ipos⟩ := existsBin
  obtain ⟨sub,card⟩ := mem_powersetCard.mp (x.2 i).property
  obtain ⟨p,hp⟩ := card_pos.mp (card.symm ▸ ipos)
  have hu := sub hp
  obtain ⟨pp,lo,hi⟩ := sourcePrimeData (mem_filter.mp hu).1
  have endEq : 2*2^(expn i-1)=2^expn i := by
    rw [mul_comm,←pow_succ,Nat.sub_add_cancel (bands.1 i)]
  have inside : p∈Ioc (2^(expn i-1)) (2^expn i) := mem_Ioc.mpr ⟨lo,endEq ▸ hi⟩
  have tag : Tagged N j p := ⟨pp,expn i,(by simpa only [ij] using! i.2.property),inside⟩
  have pprod : p∈primes x := mem_biUnion.mpr ⟨i,mem_univ _,hp⟩
  exact ⟨p,tag,norm.symm ▸ dvd_prod_of_mem id pprod⟩

private theorem budgetAtLeast (N : ℕ) : 16≤budgetScale N := by
  have hpow := Nat.one_le_pow N.size 2 (by decide)
  unfold budgetScale
  nlinarith only [hpow,Nat.zero_le N.size,Nat.zero_le ((2^N.size)*N.size)]

theorem paysOfAbort {reserve : ℚ} (execute : Program reserve) {N n : ℕ}
    (A : OriginalMainLocalCount.BaseFamily N n) (j : Fin 5) (p Q r : ℕ)
    (xs : List (Option ℤ))
    (cap : ∀bad : ℤ,budgetScale N*failureCard execute A j p Q r xs bad≤
      Fintype.card (PhysicalTape N j p Q r reserve)) :
    pays execute A j p Q r xs := by
  intro bad
  have debit := (Nat.mul_le_mul_right (failureCard execute A j p Q r xs bad) (budgetAtLeast N)).trans (cap bad)
  have total := fullCard execute A j p Q r xs bad
  omega

/-- A private norm already in the represented pool passes the physical
search filter for every tagged prime it can release. -/
theorem representedPaying {reserve : ℚ} (execute : Program reserve)
    (completed : ∀ᶠ N : ℕ in atTop, AbortCard execute N) :
    ∀ᶠ N : ℕ in atTop,∀(n : ℕ)(deg : n+2=mainDegree N)(height : 4≤M N)(odd : Odd N),
    0<N → ¬N.Prime → (∀q : ℕ,q.Prime → q≤2^topBits N → ¬q∣N) →
    ∀(b : Polynomial (ZMod 2))(mo : b.Monic)(ir : Irreducible b)(bd : b.natDegree=n+2),
    let base:=physicalBase N n height odd b ir bd
    let A:=asInternal deg mo ir bd base
    ∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀xs : List (Option ℤ),xs.length=n+2 → Supported N xs →
    let S := represented (MainFivePrivateClasses.mask A base.form Q r xs)
    paying execute A Q r xs S=S := by
  filter_upwards [completed,RoutedPhysicalInputs.supplied,someTag] with N cap supply tags
  intro n deg height odd pos comp rough b mo ir bd base A Q hQ r hr xs len sup S
  apply Finset.filter_true_of_mem
  intro z hz j
  refine ⟨tags _ z hz j,?_⟩
  intro p tag divides
  have good := supply n A base.form Q r xs z (OriginalMainLocalCount.fieldForm_at A hQ hr) hz j p tag divides
  apply paysOfAbort
  exact cap n deg height odd pos comp rough b mo ir bd Q hQ r hr xs len sup j p tag good

theorem originalFieldFromAbort (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {reserve : ℚ} (execute : Program reserve) (completed : ∀ᶠ N : ℕ in atTop, AbortCard execute N)
    (η : ℝ) (ep : 0<η) :
    ∀ᶠ N : ℕ in atTop,∀(n : ℕ)(deg : n+2=mainDegree N)(height : 4≤M N)(odd : Odd N)
    (pos : 0<N),¬N.Prime → (∀q : ℕ,q.Prime → q≤2^topBits N → ¬q∣N) →
    ∀(b : Polynomial (ZMod 2))(mo : b.Monic)(ir : Irreducible b)(bd : b.natDegree=n+2)
      (large : 64≤N.size)(sp : 0<ShortScorePhysicalWidth.sigma N),
    let base:=physicalBase N n height odd b ir bd
    let A:=asInternal deg mo ir bd base
    let u:=originalSampler N large sp
    onField u N n (fun Q r xs=>if MainPhysicalPrivateQuota.misses pos (KalaiOuterAcceptance.scale_covers N)
      (paying execute A Q r xs (represented (MainFivePrivateClasses.mask A base.form Q r xs))) η
      then 1 else 0) ≤ (D N)^(-2*B N)+1/16 := by
  filter_upwards [MainPhysicalPrivateQuota.epochInputs rh grh η ep,representedPaying execute completed]
    with N original eq
  intro n deg height odd pos comp rough b mo ir bd large sp base A u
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
    rw [eq n deg height odd pos comp rough b mo ir bd Q hQ r hr xs len sup]

#print axioms tapePositive
#print axioms someTag
#print axioms representedPaying
#print axioms originalFieldFromAbort

end RoutedExecutedFieldSupply
