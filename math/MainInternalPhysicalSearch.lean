module

public import MainInternalStopped
public import MainInternalNumerical

@[expose] public section

/-! Astra 6.2. The three printed inverse odds on a live good internal
label, its actual verified-candidate population and its full child mask. -/
noncomputable section
namespace MainInternalPhysicalSearch
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open MainInternalRational OriginalMainRootedResidual OriginalMainLocalCount FifthIncomingPublic
open MainParentChildIncidences MainParentChildExchange MainActualRecursiveMass MainActualRecursiveTree
open MainActualDescentDepth MainReciprocalChildSum
open FifthOwnRationalPopulation (timeTop)
open MainInternalCleanQuotas (raw alg)
open FifthPrintedGateWiring (TreeResult globalFactor accepts incompleteTrees)
open FifthPrintedStoppedSource
open scoped Classical BigOperators Topology
set_option maxRecDepth 15000
set_option maxHeartbeats 3200000

theorem hit (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀(n e p h : ℕ) (A : BaseFamily N n) [Fact p.Prime],
      n+2=mainDegree N → baseBits N≤e → e≤firstBits N → 2^baseBits N≤p → p≤2^e → 2^step N e<p →
      (∀l : ℕ,l.Prime → l≤y N → ¬l∣N) →
      ∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀(s : ZMod p) (xs : List (Option ℤ)),xs.length=n+2 →
      marked Q r (fieldForm A Q r) s xs → ¬failedTree A (h+1) e p Q r s xs →
      let θ:=printedTheta N e
      let V:=internalWidth N e
      let S:=carrier (y N) (M N) V Q r
      let F:=tapeForm Q r (fieldForm A Q r) xs
      let T:=FifthChildRationalPopulation.rawBox p (M N) V Q r s
      let Y:=2^step N e
      let B:=failedTree A h (step N e)
      let K:=DescendantRecurrence.clean F S Y p s.val (childPrimes N e θ)
        (childBadNat (N:=N) (e:=e) (θ:=θ) (fun q=>B q.val) Q r xs)
      let a:=fun v : Point=>r*v.2-Q*v.1
      let b:=fun v : Point=>FieldIncidences.norm F v/p
      ∀ {GR GA H : Type*} [Fintype GR] [Nonempty GR] [Fintype GA] [Nonempty GA]
        (rat : H→(v : Point)→GR→TreeResult (a v)) (rec : H→(v : Point)→GR→GA→TreeResult (b v))
        (complete : H→Point→GR→GA→Bool) (update : H→Block T (GR×GA)→H) (initial : H),
      let call:=MainRoutedGate.rankCall T N (y N) Y a b (fun k v g=>(rat k v g).report (y N))
        (fun k v g j=>(rec k v g j).report Y) complete
      let trial:=observe N T K call
      let L:=FifthPrintedRawQuota.repeats N
      let rs:=rawFromInverse (raw N e) N
      let as:=4096*alg N e*L
      let cs:=128*L
      let ts:=tapes (blocks T (GR×GA)) rs
      (∀k v,v∈K → 16*(incompleteTrees N (y N) (rat k v)).card≤Fintype.card GR) →
      (∀k v g,v∈K → globalFactor N ((rat k v g).report (y N))=none →
        accepts (y N) (a v) ((rat k v g).report (y N)).factors →
        16*(incompleteTrees N Y (rec k v g)).card≤Fintype.card GA) →
      16*2^N.size*(N.size+1)*CommonField.mass ts (fun us=>CommonField.flag (aborts trial update us as cs initial))≤ts.length := by
  filter_upwards [MainInternalStopped.hit rh grh] with N stop
  intro n e p h A fp deg lo hi pl ph live rough Q hQ r hr s xs len mark good θ V S F T Y B K a b GR GA H fg ng fa na rat rec complete update initial call trial L rs as cs ts ratBudget algBudget
  let R:=childBox p (y N) (M N) V Q r s
  let Z:=FieldIncidences.candidates F S Y p s.val
  have root : FieldIncidences.isRoot F p s.val := by
    simpa only [F,onMark (fieldForm A Q r) s xs len mark] using mark.2.2
  have kz : K⊆Z := filter_subset _ _
  have gates : Gates T R Z K trial := MainInternalNumerical.trees (V:=V) N s F hQ hr root K kz rat rec complete ratBudget algBudget
  exact stop n e p h A deg lo hi pl ph live rough Q hQ r hr s xs len mark good call update initial gates
end MainInternalPhysicalSearch
#print axioms MainInternalPhysicalSearch.hit
