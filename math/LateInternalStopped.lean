module

public import LateInternalGoodQuotas
public import LateInternalNormArguments
public import LateInternalPhysicalLink
public import MainInternalDepthFirst

@[expose] public section

/-! Astra 6.2. The literal three counters on a live internal box of
each fixed late schedule. The local child tape has polynomial length
because every reached child is an actual verified prime divisor. -/
noncomputable section
namespace LateInternalStopped

open Filter Finset Real IntegerInputScales FifthWindowCase FifthIncoming
open FifthIncomingNormalization (M y)
open NativeLateMainSchedule NativeLateMainIncoming LateInternalGeometry LateInternalProfile
open FifthIncomingPublic MainParentChildIncidences FifthPrintedStoppedSource MainInternalChildLoop
open FifthPrintedGateWiring (TreeResult Report globalFactor accepts incompleteTrees)
open LateInternalCounterQuotas (alg raw)
open LateInternalPhysicalParent (mean own)
open LateInternalPhysicalDebit (clean failed)
open LateInternalPhysicalExchange (Child Bad)
open MainPrivateGenusLimit (Rough)
open MainInternalDepthFirst (budgetScale)
open scoped Classical Topology BigOperators
set_option maxHeartbeats 13500000
set_option maxRecDepth 26000

local instance {k N : ℕ} (q : Incoming k N) : Fact q.val.Prime := ⟨(incomingData q).1⟩
local instance {k N : ℕ} (q : Incoming k N) : NeZero q.val := ⟨(incomingData q).1.ne_zero⟩

abbrev childrenRoom (N : ℕ) := N.size+1
abbrev rawCount (k N e : ℕ) := rawFromInverse (raw k N e) N
abbrev algCount (k N e : ℕ) := 4096*alg k N e*FifthPrintedRawQuota.repeats N
abbrev candCount (N : ℕ) := 128*FifthPrintedRawQuota.repeats N

theorem active {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀e,eligible k N e →
    ∀n,n+2=mainDegree N → ∀p : Incoming k N,p.val≤2^e → 2^cut k N e<p.val → Rough N →
    ∀{B₂ : Polynomial (ZMod 2)},Irreducible B₂ → B₂.Monic → B₂.natDegree=n+2 →
    ∀(A : BaseFamily N n (M N) B₂) (large : 64≤N.size) (bad : Bad k N),
    ∀Q∈fieldPrimes (M N),∀r∈offsets (M N),IsUnit (Q:ZMod N) →
    ∀(s : ZMod p.val) (xs : List (Option ℤ)),xs.length=n+2 →
      LateInternalNormArguments.Supported k N xs → marked Q r (A.form Q r) s xs →
    let f:=A.form Q r
    ¬failed e bad f Q r xs p.val s (own k e Q r large f s xs (NumericalPrimeBands.bad p.val))
      (mean k e Q r large f s) →
    let V:=width k N e
    let F:=tapeForm Q r f xs
    let T:=FifthChildRationalPopulation.rawBox p.val (M N) V Q r s
    let Y:=2^cut k N e
    let a:=fun v : Point=>r*v.2-Q*v.1
    let b:=fun v : Point=>FieldIncidences.norm F v/p.val
    ∀ {GR GA C H W : Type*} [Fintype GR] [Nonempty GR] [Fintype GA] [Nonempty GA]
      [Fintype C] [Nonempty C] (fieldBad : ℤ)
      (rat : H→(v : Point)→GR→TreeResult (a v)) (rec : H→(v : Point)→GR→GA→TreeResult (b v))
      (begin : H→Point→GR→GA→H)
      (child : H→(q : ℕ)→ZMod q→C→H×Outcome N W)
      (update : H→Block T (GR×(GA×Tape C (childrenRoom N)))→H) (initial : H),
    let rational:=fun h v g=>(rat h v g).report (y N)
    let algebraic:=fun h v g j=>(rec h v g j).report Y
    let descendants:=fun h (v : Point) g j cs=>MainInternalChildLoop.run
      (fun h' q bits=>child h' q ((v.1:ZMod q)*(v.2:ZMod q)⁻¹) bits) (childrenRoom N)
      (ordered (2^lower k N) fieldBad (algebraic h v g j).factors) cs (begin h v g j)
    let finish:=fun h v g j cs=>!(descendants h v g j cs).2.failedFlag
    let call:=MainRoutedGate.rankCall T N (y N) Y a b rational
      (fun h v g (j : GA×Tape C (childrenRoom N))=>algebraic h v g j.1)
      (fun h v g (j : GA×Tape C (childrenRoom N))=>finish h v g j.1 j.2)
    let trial:=observe N T ∅ call
    let ts:=tapes (blocks T (GR×(GA×Tape C (childrenRoom N)))) (rawCount k N e)
    (∀h v,v∈T → SmoothIntervals.smooth (y N) (a v) →
      16*(incompleteTrees N (y N) (rat h v)).card≤Fintype.card GR) →
    (∀h v g,v∈T → SmoothIntervals.smooth Y (b v) →
      (∀q : ℕ,q.Prime → 2^lower k N<q → q∣b v → ¬NumericalPrimeBands.bad q) →
      globalFactor N (rational h v g)=none → accepts (y N) (a v) (rational h v g).factors →
      16*(incompleteTrees N Y (rec h v g)).card≤Fintype.card GA) →
    (∀(q : Child k N e) (t : ZMod q.val),marked Q r f t xs → ¬bad q.incoming Q r t xs →
      ¬NumericalPrimeBands.bad q.val) →
    (∀h (q : Child k N e) (t : ZMod q.val),marked Q r f t xs → ¬bad q.incoming Q r t xs →
      budgetScale N*((univ : Finset C).filter (fun bits=>(child h q.val t bits).2.failedFlag=true)).card≤Fintype.card C) →
    budgetScale N*CommonField.mass ts (fun us=>CommonField.flag
      (aborts trial update us (algCount k N e) (candCount N) initial))≤ts.length := by
  filter_upwards [LateInternalGoodQuotas.actual late rh grh,LateInternalPhysicalLink.point late,
    LateInternalNormArguments.internal late,LateInternalGeometry.reserveReady late,LateInternalGuard.cutoff]
    with N sizes markedAt heights shape ycut
  intro e ok n dn p ph _live rough B₂ irr mon bd A large bad Q hQ r hr unit s xs len support mark
    f good V F T Y a b GR GA C H W fGR neGR fGA neGA fC neC fieldBad rat rec begin child update initial
    rational algebraic descendants finish call trial ts ratBudget algBudget numerical childBudget
  let S:=carrier (y N) (M N) V Q r
  let R:=childBox p.val (y N) (M N) V Q r s
  let Z:=FieldIncidences.candidates F S Y p.val s.val
  let K:=clean e bad f Q r xs p.val s
  have pp := (incomingData p).1
  have root : FieldIncidences.isRoot F p.val s.val := by
    simpa only [F,onMark f s xs len mark] using mark.2.2
  have kz : K⊆Z := filter_subset _ _
  have ZR : Z⊆R := by
    intro v hv
    simp only [Z,FieldIncidences.candidates,FieldIncidences.parents,mem_filter] at hv
    obtain ⟨⟨inS,unit,dvs,_⟩,sl⟩:=hv
    rw [show R=FieldIncidences.incoming F S p.val s.val from MainParentActualCandidates.box s F hQ hr root]
    simp only [FieldIncidences.incoming,mem_filter]
    exact ⟨inS,unit,sl,dvs⟩
  have RT : R⊆T := MainInternalSearchRanks.subset pp s
  have KT : K⊆T := kz.trans (ZR.trans RT)
  have shapes (v : Point) (hv : v∈K) : SmoothIntervals.smooth (y N) (a v) ∧ SmoothIntervals.smooth Y (b v) :=
    ((MainInternalNumerical.shape (y:=y N) (V:=V) (z:=Y) s F hQ hr root).2.2 v (kz hv)).2
  have roughY : ∀q : ℕ,q.Prime → q≤y N → ¬q∣N := fun q qp cap=>rough q qp (cap.trans ycut)
  have base7 : 7≤2^lower k N := (by decide : 7≤2^64).trans (Nat.pow_le_pow_right (by decide) shape.2.2.1)
  have limit : 16*childrenRoom N≤budgetScale N := by
    unfold budgetScale childrenRoom
    have p : 1≤(2:ℕ)^N.size := Nat.one_le_pow _ _ (by decide)
    exact Nat.mul_le_mul_right _ (by omega)
  have budget (h : H) (v : Point) (g : GR) (j : GA) (hv : v∈K)
      (verified : accepts Y (b v) (algebraic h v g j).factors) :
      16*((univ : Finset (Tape C (childrenRoom N))).filter (fun coins=>finish h v g j coins=false)).card≤
        Fintype.card (Tape C (childrenRoom N)) := by
    let fs := (algebraic h v g j).factors
    let demands := ordered (2^lower k N) fieldBad fs
    let down := fun (state : H) q bits=>child state q ((v.1:ZMod q)*(v.2:ZMod q)⁻¹) bits
    have ht : b v≤N^3 := heights dn A Q hQ r hr xs support e ok p.val s v (KT hv)
    have demandCount : demands.length≤childrenRoom N := (orderedWorkBound base7 ht verified).trans (Nat.le_succ _)
    have price (q : ℕ) (inList : q∈demands) (state : H) :
        budgetScale N*((univ : Finset C).filter (fun bits=>(down state q bits).2.failedFlag=true)).card≤Fintype.card C := by
      obtain ⟨above,_,m,entry⟩:=orderedEntry inList
      obtain ⟨prime,_,mpos⟩:=verified.2.1 (q,m) entry
      have divides : q∣b v := verified.2.2 ▸ MainTopChildWitness.entryDivides entry mpos
      obtain ⟨label,rfl,goodChild⟩ := markedAt rough e ok n p.val A large bad Q r hQ hr xs len s mark v hv q prime above divides
      exact childBudget state label _ goodChild.1 goodChild.2
    have loop := loopFailure down (budgetScale N) (childrenRoom N) demands (begin h v g j) demandCount price
    have large := loop.trans (Nat.mul_le_mul_right _ demandCount)
    let Dbad := (univ : Finset (Tape C (childrenRoom N))).filter (fun coins=>
      (run down (childrenRoom N) demands coins (begin h v g j)).2.failedFlag=true)
    have cost : 16*childrenRoom N*Dbad.card≤childrenRoom N*Fintype.card (Tape C (childrenRoom N)) :=
      (Nat.mul_le_mul_right _ limit).trans large
    have pay : 16*Dbad.card≤Fintype.card (Tape C (childrenRoom N)) :=
      Nat.le_of_mul_le_mul_left (c:=childrenRoom N)
        ((by ac_rfl : childrenRoom N*(16*Dbad.card)=16*childrenRoom N*Dbad.card).le.trans cost)
        (Nat.succ_pos _)
    have eq : ((univ : Finset (Tape C (childrenRoom N))).filter
        (fun coins=>finish h v g j coins=false))=Dbad := by
      ext bits
      simp only [finish,descendants,Dbad,down,demands,fs,mem_filter,mem_univ,true_and]
      change (!(run down (childrenRoom N) demands bits (begin h v g j)).2.failedFlag)=false ↔
        (run down (childrenRoom N) demands bits (begin h v g j)).2.failedFlag=true
      cases (run down (childrenRoom N) demands bits (begin h v g j)).2.failedFlag <;> decide
    rw [eq]
    exact pay
  have gates : RankWins T R Z K trial := by
    refine MainInternalCompletedGates.trees (V:=V) N s F hQ hr root K kz rat rec finish ?_ ?_ budget
    · intro h v hv
      exact ratBudget h v (KT hv) (shapes v hv).1
    · intro h v g hv nonfactor paid
      have cleanDiv (q : ℕ) (pr : q.Prime) (above : 2^lower k N<q) (divides : q∣b v) :
          ¬NumericalPrimeBands.bad q := by
        obtain ⟨label,rfl,child⟩ := markedAt rough e ok n p.val A large bad Q r hQ hr xs len s mark v hv q pr above divides
        exact numerical label _ child.1 child.2
      exact algBudget h v g (KT hv) (shapes v hv).2 cleanDiv nonfactor paid
  have odds:=sizes e ok n dn p ph roughY irr mon bd A large bad Q r hQ hr unit s xs len mark
    (NumericalPrimeBands.bad p.val) good
  have complete := pricedCompletedRanks gates RT ZR kz update N (alg k N e) (raw k N e)
    (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)) initial odds.1 odds.2.1 odds.2.2
  change budgetScale N*CommonField.mass (tapes (blocks T (GR×(GA×Tape C (childrenRoom N)))) (rawCount k N e))
    (fun us=>CommonField.flag (aborts trial update us (algCount k N e) (candCount N) initial))≤
      (tapes (blocks T (GR×(GA×Tape C (childrenRoom N)))) (rawCount k N e)).length
  rw [stoppedOnTapes,tapesLength]
  exact complete

end LateInternalStopped
