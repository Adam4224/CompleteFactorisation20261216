module

public import MainInternalCompletedGates

@[expose] public section

/-! Astra 6.2. The three-counter bound pays the live child calls before
counting a verified candidate as a completed request. -/
noncomputable section
namespace MainInternalDepthFirst
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open MainInternalRational OriginalMainRootedResidual OriginalMainLocalCount FifthIncomingPublic
open MainParentChildIncidences MainParentChildExchange MainActualRecursiveMass MainActualRecursiveTree
open MainActualDescentDepth MainReciprocalChildSum FifthPrintedStoppedSource MainInternalChildLoop
open FifthPrintedGateWiring (TreeResult Report globalFactor accepts incompleteTrees)
open MainInternalCleanQuotas (raw alg)
open scoped Classical BigOperators Topology
set_option maxHeartbeats 12500000
set_option maxRecDepth 16000

def budgetScale (N : ℕ) := 16*2^N.size*(N.size+1)

theorem active (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀(n e p h : ℕ) (A : BaseFamily N n) [Fact p.Prime],
      n+2=mainDegree N → baseBits N≤e → e≤firstBits N → 2^baseBits N≤p → p≤2^e → 2^step N e<p →
      0<N → ¬N.Prime → (∀l : ℕ,l.Prime → l≤2^topBits N → ¬l∣N) →
      ∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀(s : ZMod p) (xs : List (Option ℤ)),xs.length=n+2 →
      marked Q r (fieldForm A Q r) s xs → ¬failedTree A (h+1) e p Q r s xs →
      let θ:=printedTheta N e
      let V:=internalWidth N e
      let S:=carrier (y N) (M N) V Q r
      let F:=tapeForm Q r (fieldForm A Q r) xs
      let T:=FifthChildRationalPopulation.rawBox p (M N) V Q r s
      let Y:=2^step N e
      let B:=failedTree A h (step N e)
      let _K:=DescendantRecurrence.clean F S Y p s.val (childPrimes N e θ)
        (childBadNat (N:=N) (e:=e) (θ:=θ) (fun q=>B q.val) Q r xs)
      let a:=fun v : Point=>r*v.2-Q*v.1
      let b:=fun v : Point=>FieldIncidences.norm F v/p
      ∀ {GR GA C H W : Type*} [Fintype GR] [Nonempty GR] [Fintype GA] [Nonempty GA]
        [Fintype C] [Nonempty C] (fieldBad : ℤ)
        (rat : H→(v : Point)→GR→TreeResult (a v)) (rec : H→(v : Point)→GR→GA→TreeResult (b v))
        (begin : H→Point→GR→GA→H)
        (child : H→(q : ℕ)→ZMod q→C→H×Outcome N W)
        (update : H→Block T (GR×(GA×Tape C Y))→H) (initial : H),
      let rational:=fun k v g=>(rat k v g).report (y N)
      let algebraic:=fun k v g j=>(rec k v g j).report Y
      let descendants:= fun k (v : Point) g j cs=>run
        (fun z q bits=>child z q ((v.1:ZMod q)*(v.2:ZMod q)⁻¹) bits) Y
        (ordered (2^baseBits N) fieldBad (algebraic k v g j).factors) cs (begin k v g j)
      let finish:=fun k v g j cs=>!(descendants k v g j cs).2.failedFlag
      let call:=MainRoutedGate.rankCall T N (y N) Y a b rational
        (fun k v g (j : GA×Tape C Y)=>algebraic k v g j.1)
        (fun k v g (j : GA×Tape C Y)=>finish k v g j.1 j.2)
      let trial:=observe N T ∅ call
      let L:=FifthPrintedRawQuota.repeats N
      let rs:=rawFromInverse (raw N e) N
      let as:=4096*alg N e*L
      let cs:=128*L
      let ts:=tapes (blocks T (GR×(GA×Tape C Y))) rs
      (∀k v,v∈T → SmoothIntervals.smooth (y N) (a v) →
        16*(incompleteTrees N (y N) (rat k v)).card≤Fintype.card GR) →
      (∀k v g,v∈T → SmoothIntervals.smooth Y (b v) →
        (∀q : ℕ,q.Prime → 2^baseBits N<q → q∣b v → ¬NumericalPrimeBands.bad q) →
        globalFactor N (rational k v g)=none → accepts (y N) (a v) (rational k v g).factors →
        16*(incompleteTrees N Y (rec k v g)).card≤Fintype.card GA) →
      (∀k q (t : ZMod q),q.Prime → 2^baseBits N<q → q≤Y →
        marked Q r (fieldForm A Q r) t xs → ¬B q Q r t xs →
        budgetScale N*((univ : Finset C).filter (fun bits=>(child k q t bits).2.failedFlag=true)).card≤Fintype.card C) →
      budgetScale N*CommonField.mass ts (fun us=>CommonField.flag (aborts trial update us as cs initial))≤ts.length := by
  filter_upwards [MainInternalCleanQuotas.actual rh grh,MainInternalRecognizable.divisors,
    MainInternalChildren.point,FifthOwnSource.prices,MainActualDescentDepth.starts,
    MainRoutedMarked.initialStep,MainRoutedMarked.earlyDecreases,printedStep] with N sizes numerical markedAt prices starts init dec cut
  intro n e p h A pp deg lo hi pl ph live npos composite rough Q hQ r hr s xs len mark good V F T Y B a b
    GR GA C H W fGR neGR fGA neGA fC neC fieldBad rat rec begin child update initial rational algebraic
    descendants finish call trial L rs as cs ts ratBudget algBudget childBudget
  let θ:=printedTheta N e
  let S:=carrier (y N) (M N) V Q r
  let K:=DescendantRecurrence.clean F S Y p s.val (childPrimes N e θ)
    (childBadNat (N:=N) (e:=e) (θ:=θ) (fun q=>B q.val) Q r xs)
  let R:=childBox p (y N) (M N) V Q r s
  let Z:=FieldIncidences.candidates F S Y p s.val
  have root : FieldIncidences.isRoot F p s.val := by
    simpa only [F,onMark (fieldForm A Q r) s xs len mark] using mark.2.2
  have kz : K⊆Z := filter_subset _ _
  have ZR : Z⊆R := by
    intro v hv
    simp only [Z,FieldIncidences.candidates,FieldIncidences.parents,mem_filter] at hv
    obtain ⟨⟨inS,unit,dvs,_⟩,sl⟩:=hv
    rw [show R=FieldIncidences.incoming F S p s.val from MainParentActualCandidates.box s F hQ hr root]
    simp only [FieldIncidences.incoming,mem_filter]
    exact ⟨inS,unit,sl,dvs⟩
  have RT : R⊆T := MainInternalSearchRanks.subset pp.out s
  have KT : K⊆T := kz.trans (ZR.trans RT)
  have shapes (v : Point) (hv : v∈K) : SmoothIntervals.smooth (y N) (a v) ∧ SmoothIntervals.smooth Y (b v) :=
    ((MainInternalNumerical.shape (y:=y N) (V:=V) (z:=Y) s F hQ hr root).2.2 v (kz hv)).2
  have roughY : ∀l : ℕ,l.Prime → l≤y N → ¬l∣N := fun l pr cap=>rough l pr (cap.trans prices.2.1)
  have yp : step N e≤e := (cut e lo hi).2.2.1
  have top : firstBits N≤topBits N := by rw [←init]; exact dec 0 (by decide)
  have yt : Y≤2^topBits N := Nat.pow_le_pow_right (by decide) (yp.trans (hi.trans top))
  have yn : Y≤2^N.size := Nat.pow_le_pow_right (by decide) (yp.trans (hi.trans starts))
  have limit : 16*Y≤budgetScale N := by
    exact (Nat.mul_le_mul_left 16 yn).trans (Nat.le_mul_of_pos_right _ (by omega))
  have budget (k : H) (v : Point) (g : GR) (j : GA) (hv : v∈K)
      (verified : accepts Y (b v) (algebraic k v g j).factors) :
      16*((univ : Finset (Tape C Y)).filter (fun coins=>finish k v g j coins=false)).card≤Fintype.card (Tape C Y) := by
    let fs := (algebraic k v g j).factors
    let demands := ordered (2^baseBits N) fieldBad fs
    let down := fun state q bits=>child state q ((v.1:ZMod q)*(v.2:ZMod q)⁻¹) bits
    have demandCount : demands.length≤Y := orderedLength verified
    have price (q : ℕ) (inList : q∈demands) (state : H) :
        budgetScale N*((univ : Finset C).filter (fun bits=>(down state q bits).2.failedFlag=true)).card≤Fintype.card C := by
      obtain ⟨above,_,m,entry⟩:=orderedEntry inList
      obtain ⟨prime,cap,mpos⟩:=verified.2.1 (q,m) entry
      have divides : q∣b v := verified.2.2 ▸ MainTopChildWitness.entryDivides entry mpos
      rcases markedAt e n p A s lo hi npos composite Q hQ r hr xs len mark B v hv q prime above cap divides with factor|goodMark
      · exact (rough q prime (cap.trans yt) factor.2.2).elim
      · exact childBudget state q _ prime above cap goodMark.1 goodMark.2
    have loop := loopFailure down (budgetScale N) Y demands (begin k v g j) demandCount price
    have large := loop.trans (Nat.mul_le_mul_right _ demandCount)
    let Dbad := (univ : Finset (Tape C Y)).filter (fun coins=>(run down Y demands coins (begin k v g j)).2.failedFlag=true)
    have cost : 16*Y*Dbad.card≤Y*Fintype.card (Tape C Y) :=
      (Nat.mul_le_mul_right _ limit).trans large
    have Ypos : 0<Y := Nat.pow_pos (by decide)
    have pay : 16*Dbad.card≤Fintype.card (Tape C Y) := Nat.le_of_mul_le_mul_left (c:=Y) (by
      calc
        Y*(16*Dbad.card) = 16*Y*Dbad.card := by ac_rfl
        _ ≤ _ := cost) Ypos
    have eq : ((univ : Finset (Tape C Y)).filter (fun coins=>finish k v g j coins=false))=Dbad := by
      ext bits
      simp only [finish,descendants,Dbad,down,demands,fs,mem_filter,mem_univ,true_and]
      change (!(run down Y demands bits (begin k v g j)).2.failedFlag)=false ↔
        (run down Y demands bits (begin k v g j)).2.failedFlag=true
      cases (run down Y demands bits (begin k v g j)).2.failedFlag <;> decide
    rw [eq]
    exact pay
  have gates : RankWins T R Z K trial := by
    refine MainInternalCompletedGates.trees (V:=V) N s F hQ hr root K kz rat rec finish ?_ ?_ budget
    · intro k v hv
      have inside : v∈T := KT hv
      with_reducible exact ratBudget k v inside (shapes v hv).1
    · intro k v g hv nonfactor paid
      have cleanDiv (q : ℕ) (pr : q.Prime) (above : 2^baseBits N<q) (divides : q∣b v) : ¬NumericalPrimeBands.bad q := by
        with_reducible exact numerical e n p h A s lo hi npos composite rough Q hQ r hr xs len mark v hv q pr above divides
      have inside : v∈T := KT hv
      with_reducible exact algBudget k v g inside (shapes v hv).2 cleanDiv nonfactor paid
  have odds := sizes n e p h A deg lo hi pl ph live roughY Q hQ r hr s xs len mark good
  have complete := pricedCompletedRanks gates RT ZR kz update N (alg N e) (raw N e)
    (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)) initial odds.1 odds.2.1 odds.2.2
  change budgetScale N*CommonField.mass (tapes (blocks T (GR×(GA×Tape C Y))) rs)
    (fun us=>CommonField.flag (aborts trial update us as cs initial))≤(tapes (blocks T (GR×(GA×Tape C Y))) rs).length
  rw [stoppedOnTapes,tapesLength]
  exact complete

end MainInternalDepthFirst
#print axioms MainInternalDepthFirst.active
