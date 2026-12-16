module

public import MainInternalCleanQuotas
public import FifthPrintedStoppedSource

@[expose] public section

/-! Astra 6.2. The three printed inverse odds on a live good internal
label, its actual verified-candidate population and its full child mask. -/
noncomputable section
namespace MainInternalStopped
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open MainInternalRational OriginalMainRootedResidual OriginalMainLocalCount FifthIncomingPublic
open MainParentChildIncidences MainParentChildExchange MainActualRecursiveMass MainActualRecursiveTree
open MainActualDescentDepth MainReciprocalChildSum
open FifthOwnRationalPopulation (timeTop)
open MainInternalCleanQuotas (raw alg)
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
      let R:=childBox p (y N) (M N) V Q r s
      let T:=FifthChildRationalPopulation.rawBox p (M N) V Q r s
      let Y:=2^step N e
      let Z:=FieldIncidences.candidates F S Y p s.val
      let B:=failedTree A h (step N e)
      let K:=DescendantRecurrence.clean F S Y p s.val (childPrimes N e θ)
        (childBadNat (N:=N) (e:=e) (θ:=θ) (fun q=>B q.val) Q r xs)
      ∀ {G H : Type*} [Fintype G] [Nonempty G] (call : H→Block T G→Attempt)
        (update : H→Block T G→H) (initial : H),
      let trial:=observe N T K call
      let L:=FifthPrintedRawQuota.repeats N
      let rs:=rawFromInverse (raw N e) N
      let as:=4096*alg N e*L
      let cs:=128*L
      let ts:=tapes (blocks T G) rs
      Gates T R Z K trial →
      16*2^N.size*(N.size+1)*CommonField.mass ts (fun us=>CommonField.flag (aborts trial update us as cs initial))≤ts.length := by
  filter_upwards [MainInternalCleanQuotas.actual rh grh] with N sizes
  intro n e p h A inst deg lo hi pl ph live rough Q hQ r hr s xs len mark good θ V S F R T Y Z B K G H fg ng call update initial trial L rs as cs ts gates
  have odds:=sizes n e p h A deg lo hi pl ph live rough Q hQ r hr s xs len mark good
  have root : FieldIncidences.isRoot F p s.val := by
    simpa only [F,onMark (fieldForm A Q r) s xs len mark] using mark.2.2
  have inside : Z⊆R := by
    intro v hv
    simp only [Z,FieldIncidences.candidates,FieldIncidences.parents,mem_filter] at hv
    obtain ⟨⟨inS,unit,dvs,_⟩,sl⟩:=hv
    rw [show R=FieldIncidences.incoming F S p s.val from MainParentActualCandidates.box s F hQ hr root]
    simp only [FieldIncidences.incoming,mem_filter]
    exact ⟨inS,unit,sl,dvs⟩
  have a0 : 0<alg N e := Nat.pow_pos (by decide)
  have b0 : 0<raw N e := Nat.pow_pos (by decide)
  have kz : K⊆Z := filter_subset _ _
  have rd : R⊆T := MainInternalSearchRanks.subset inst.out s
  have co := pricedRanks gates rd inside kz update N
    (alg N e) (raw N e) a0 b0 initial odds.1 odds.2.1 odds.2.2
  change 16*2^N.size*(N.size+1)*CommonField.mass (tapes (blocks T G) rs) (fun us=>CommonField.flag (aborts trial update us as cs initial))≤(tapes (blocks T G) rs).length
  rw [stoppedOnTapes,tapesLength]
  exact co

end MainInternalStopped
#print axioms MainInternalStopped.hit
