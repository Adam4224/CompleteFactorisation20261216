module

public import MainInternalChildren
public import MainTopChildWitness

@[expose] public section

/-! Astra 6.2. With the internal physical report checks and the live
three counters, failure after an observed clean hit exposes a failed
marked good child of that specific candidate or a proper input factor. -/
noncomputable section
namespace MainInternalChildWitness
open Filter Finset FifthIncomingPublic FifthWindowCase FifthIncoming FifthIncomingNormalization
open MainInternalRational OriginalMainRootedResidual OriginalMainLocalCount MainParentChildIncidences
open MainParentChildExchange MainActualDescentDepth MainReciprocalChildSum MainActualRecursiveTree
open FifthPrintedStoppedSource FifthOwnRawSearch
open FifthPrintedGateWiring (Report)
open MainTopChildWitness (completeChildren failedEntry entryDivides)
open scoped Classical Topology
set_option maxRecDepth 15000
set_option maxHeartbeats 3000000

theorem actual : ∀ᶠ N : ℕ in atTop,∀(e n p h : ℕ) (A : BaseFamily N n) (s : ZMod p),
    baseBits N≤e → e≤firstBits N → 0<N → ¬N.Prime →
    ∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀xs : List (Option ℤ),xs.length=n+2 →
    marked Q r (fieldForm A Q r) s xs →
    let θ:=printedTheta N e
    let V:=internalWidth N e
    let D:=FifthChildRationalPopulation.rawBox p (M N) V Q r s
    let S:=carrier (y N) (M N) V Q r
    let Y:=2^step N e
    let F:=tapeForm Q r (fieldForm A Q r) xs
    let B:=failedTree A h (step N e)
    let K:=DescendantRecurrence.clean F S Y p s.val (childPrimes N e θ)
      (childBadNat (N:=N) (e:=e) (θ:=θ) (fun q=>B q.val) Q r xs)
    let a:=fun v : Point=>r*v.2-Q*v.1
    let b:=fun v : Point=>FieldIncidences.norm F v/p
    ∀ {H GR GA : Type*} (rat : H→Point→GR→Report) (alg : H→Point→GR→GA→Report)
      (child : H→Point→GR→GA→ℕ→Bool) (update : H→Block D (GR×GA)→H)
      (us : List (Block D (GR×GA))) (ac cc : ℕ) (initial : H),
    let finish:=fun k v g j=>completeChildren (2^baseBits N) (alg k v g j).factors (child k v g j)
    let call:=MainRoutedGate.rankCall D N (y N) Y a b rat alg finish
    aborts (observe N D ∅ call) update us ac cc initial=true →
    aborts (observe N D K call) update us ac cc initial=false →
    ∃k u v q,RecursiveStoppedWitness.Reached (observe N D K call) update us ac cc initial k u ∧
      ranks D u.1=some v ∧ v∈K ∧ (call k u).verified=true ∧ q.Prime ∧
      2^baseBits N<q ∧ q≤Y ∧ q∣b v ∧ child k v u.2.1 u.2.2 q=false ∧
      ((1<q ∧ q<N ∧ q∣N) ∨
       let t : ZMod q:=(v.1:ZMod q)*(v.2:ZMod q)⁻¹
       marked Q r (fieldForm A Q r) t xs ∧ ¬B q Q r t xs) := by
  filter_upwards [MainInternalChildren.point] with N point
  intro e n p h A s lo hi npos composite Q hQ r hr xs len mark θ V D S Y F B K a b H GR GA rat alg child update us ac cc initial finish call real obs
  obtain ⟨k,u,reach,ver,hit,no⟩:=RecursiveStoppedWitness.actualHit N call update us ac cc initial real obs
  obtain ⟨v,hv,rank⟩:=hit
  have data:=MainRoutedGate.rankVerified D N (y N) Y a b rat alg finish k u v rank ver
  have miss : completeChildren (2^baseBits N) (alg k v u.2.1 u.2.2).factors (child k v u.2.1 u.2.2)=false :=
    data.2.2.symm.trans no
  obtain ⟨pe,inside,above,fail⟩:=failedEntry _ _ _ miss
  obtain ⟨prime,cap,power⟩:=data.2.1.2.1 pe inside
  have divides : pe.1∣b v:=data.2.1.2.2 ▸ entryDivides inside power
  have childLaw:=point e n p A s lo hi npos composite Q hQ r hr xs len mark B v hv pe.1 prime above cap divides
  exact ⟨k,u,v,pe.1,reach,rank,hv,ver,prime,above,cap,divides,fail,childLaw⟩

end MainInternalChildWitness
#print axioms MainInternalChildWitness.actual
