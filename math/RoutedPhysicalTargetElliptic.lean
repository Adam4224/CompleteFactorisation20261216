module

public import RoutedPrivateFactorSearch
public import Mathlib.Data.Nat.Size
public import RoutedExecutedTargetElliptic

@[expose] public section

/-! Astra 6.2. The central-order input suffices for the physical routed
search and the original private factor-list loop on that same field. -/
noncomputable section
namespace RoutedPhysicalTargetElliptic
open RoutedPhysicalSearch FastEllipticTargetOnly
open Filter Finset FifthWindowCase FifthIncoming FifthIncomingPublic FifthOwnRationalPopulation
open FifthIncomingNormalization (M)
open MainRoutedSchedule MainTopRecursiveInterface
open MainExecutedNormHeight (Supported)
open RoutedExecutedChildren (passes)
open FifthPrintedStoppedSource (algebraicInverse rawInverse)
open MainInternalDepthFirst (budgetScale)
open CantorPointCountFibres
open scoped Classical Topology
set_option synthInstance.maxSize 4096
set_option maxRecDepth 18000
set_option maxHeartbeats 7000000
theorem completed (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (lpp : LPPPointCountFibres)
    {c : ℝ} (cp : 0<c) (elliptic : TargetTriples c) (reserve : ℚ) (rr : 0<reserve) :
    ∀ᶠ N : ℕ in atTop,∀ {n : ℕ}(deg : n+2=mainDegree N),0<N → ¬N.Prime →
    (∀q : ℕ,q.Prime → q≤2^topBits N → ¬q∣N) →
    ∀(b : Polynomial (ZMod 2))(mo : b.Monic)(ir : Irreducible b)(bd : b.natDegree=n+2)
      (base : FifthIncomingPublic.BaseFamily N n (M N) b),
    let A:=asInternal deg mo ir bd base
    ∀(j : Fin 5)(p Q r : ℕ),Tagged N j p → Q∈fieldPrimes (M N) → r∈offsets (M N) →
    ∀xs : List (Option ℤ),xs.length=n+2 → Supported N xs → passes A j p Q r xs → ∀bad : ℤ,
    budgetScale N*((univ : Finset (Addresses N j p Q r reserve)).filter
      (fun bits=>(search N n A j p Q r xs bad reserve bits).2.failedFlag=true)).card ≤
      Fintype.card (Addresses N j p Q r reserve) := by
  filter_upwards [RoutedPhysicalInputs.prices rh grh reserve rr,RoutedExecutedTargetElliptic.gates rh grh lpp cp elliptic]
    with N allPrices allGates
  intro n deg pos comp rough b mo ir bd base A j p Q r tag hQ hr xs len sup pass bad
  have price := allPrices deg rough b mo ir bd base j p Q r tag hQ hr xs pass
  have gate := allGates deg pos comp rough b mo ir bd base j p Q r tag hQ hr xs len sup reserve price bad
  exact RoutedSourceTransaction.abortCard _ gate price.rational price.ordinary price.clean
    (algebraicInverse reserve N) (rawInverse reserve N) (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    price.algebraic price.candidates price.raw ()

end RoutedPhysicalTargetElliptic
#print axioms RoutedPhysicalTargetElliptic.completed

namespace RoutedPrivateTargetElliptic
open RoutedPrivateFactorSearch FastEllipticTargetOnly
open Filter Finset FifthWindowCase FifthIncoming FifthIncomingPublic FifthOwnRationalPopulation
open FifthIncomingNormalization (M)
open MainRoutedSchedule MainTopRecursiveInterface
open OriginalMainLocalCount (fieldForm)
open MainExecutedNormHeight (Supported)
open MainInternalDepthFirst (budgetScale)
open MainPrivateScreenReports (State launchable)
open PrivateFactorSearchLoop (slot)
open PrivateWindowMinimum (represented)
open CantorPointCountFibres
open scoped Classical Topology
set_option synthInstance.maxSize 4096
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000
theorem completed (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (lpp : LPPPointCountFibres)
    {c : ℝ} (cp : 0<c) (elliptic : TargetTriples c) (reserve : ℚ) (rr : 0<reserve) :
    ∀ᶠ N : ℕ in atTop,∀ {n : ℕ}(deg : n+2=mainDegree N),0<N → ¬N.Prime →
    (∀q : ℕ,q.Prime → q≤2^topBits N → ¬q∣N) →
    ∀(b : Polynomial (ZMod 2))(mo : b.Monic)(ir : Irreducible b)(bd : b.natDegree=n+2)
      (base : FifthIncomingPublic.BaseFamily N n (M N) b),
    let A:=asInternal deg mo ir bd base
    ∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀xs : List (Option ℤ),xs.length=n+2 → Supported N xs →
    ∀z : KalaiClassLaw.Reduced N,z∈represented (MainFivePrivateClasses.mask A base.form Q r xs) →
    ∀st : State z.a,launchable N st → ∀bad : ℤ,
    let U:=RowTape N Q r reserve st.factors
    (16*2^N.size)*((univ : Finset U).filter (fun t=>(run N n A Q r xs bad reserve st.factors t).failedFlag=true)).card ≤
      Fintype.card U := by
  filter_upwards [RoutedPhysicalTargetElliptic.completed rh grh lpp cp elliptic reserve rr,RoutedPhysicalInputs.supplied,
    eventually_ge_atTop (4:ℕ)] with N per supplied large
  intro n deg pos comp rough b mo ir bd base A Q hQ r hr xs len sup z hz st ready bad U
  let T:=TagTape N Q r reserve
  let f:=(fun p (bits : T p)=>(RoutedPhysicalSearch.search N n A (slot N p) p Q r xs bad reserve bits).2)
  have e : fieldForm A Q r=base.form Q r := OriginalMainLocalCount.fieldForm_at A hQ hr
  have each (pe : ℕ×ℕ) (h : pe∈st.factors) :
      budgetScale N*((univ : Finset (T pe.1)).filter (fun x=>(f pe.1 x).failedFlag=true)).card≤Fintype.card (T pe.1) := by
    have found : pe.1∈st.primes := List.mem_toFinset.mpr (List.mem_map.mpr ⟨pe,h,rfl⟩)
    have tag := PrivateFactorSearchLoop.slotTagged (ready.2 _ found)
    have passes := supplied n A base.form Q r xs z e hz (slot N pe.1) pe.1 tag (st.prime_dvd found).2
    exact per deg pos comp rough b mo ir bd base (slot N pe.1) pe.1 Q r tag hQ hr xs len sup passes bad
  let failed := ((univ : Finset U).filter (fun t=>(run N n A Q r xs bad reserve st.factors t).failedFlag=true)).card
  have total : budgetScale N*failed≤st.factors.length*Fintype.card U :=
    PrivateFactorSearchLoop.debit T f (budgetScale N) st.factors each
  have fit : z.a≤N := by
    have sq : z.a^2≤4*N := z.leading_square_bound
    by_contra! h
    nlinarith only [sq,Nat.mul_le_mul large (Nat.le_refl N),Nat.mul_self_lt_mul_self h]
  have calls := (PrivateFactorSearchLoop.launchedLength st ready).trans (Nat.size_le_size fit)
  change (16*2^N.size)*failed≤Fintype.card U
  apply Nat.le_of_mul_le_mul_left (c:=N.size+1) _ (Nat.succ_pos _)
  calc
    (N.size+1)*(16*2^N.size*failed) = budgetScale N*failed := by unfold budgetScale;ac_rfl
    _ ≤ st.factors.length*Fintype.card U := total
    _ ≤ (N.size+1)*Fintype.card U := Nat.mul_le_mul_right _ (calls.trans (Nat.le_succ _))

end RoutedPrivateTargetElliptic
#print axioms RoutedPrivateTargetElliptic.completed
