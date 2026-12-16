module

public import LateInternalStopped
public import LateInternalTrialBridge
public import MainInternalRecursiveExecution

@[expose] public section

/-! Astra 6.2. Literal ranked internal requests at all late rounded
depths. A verified candidate calls its ordered children once and
commits their returned words, with no descendant on a rejected gate. -/
noncomputable section
namespace LateInternalRanked

open Filter Finset FifthWindowCase FifthIncoming
open FifthIncomingNormalization (M y)
open NativeLateMainSchedule NativeLateMainIncoming LateInternalGeometry LateInternalProfile
open FifthIncomingPublic MainParentChildIncidences FifthPrintedStoppedSource MainInternalChildLoop
open FifthPrintedGateWiring (TreeResult Report globalFactor accepts incompleteTrees)
open LateInternalPhysicalParent (mean own)
open LateInternalPhysicalDebit (clean failed)
open LateInternalPhysicalExchange (Child Bad)
open MainPrivateGenusLimit (Rough)
open MainInternalDepthFirst (budgetScale)
open MainInternalRequestLoop (Word)
open MainInternalRecursiveExecution (Recognizers)
open LateInternalStopped (childrenRoom rawCount algCount candCount)
open scoped Classical Topology BigOperators
set_option maxHeartbeats 10500000
set_option maxRecDepth 25000
universe u

local instance {k N : ℕ} (q : Incoming k N) : Fact q.val.Prime := ⟨(incomingData q).1⟩
local instance {k N : ℕ} (q : Incoming k N) : NeZero q.val := ⟨(incomingData q).1.ne_zero⟩

def domain (k N e Q r p : ℕ) (s : ZMod p) : Finset Point :=
  FifthChildRationalPopulation.rawBox p (M N) (width k N e) Q r s

abbrev LocalBlock (k N e Q r p : ℕ) (s : ZMod p) (GR GA C : Type u) :=
  Block (domain k N e Q r p s) (GR×(GA×Tape C (childrenRoom N)))

def complete {N n Q r : ℕ} {F : FieldIncidences.Form (n+2)} {H GR GA C : Type u}
    (k e p : ℕ) (R : Recognizers N n Q r F H GR GA) (fieldBad : ℤ)
    (child : H→(q : ℕ)→ZMod q→C→H×Outcome N Word)
    (h : H) (v : Point) (coins : GR×(GA×Tape C (childrenRoom N))) : H×Outcome N Word :=
  let Y := 2^cut k N e
  let rhat := (R.rational e p h v coins.1).report (y N)
  let ahat := (R.algebraic e p h v coins.1 coins.2.1).report Y
  let out := MainInternalChildLoop.run
    (fun h' q bits=>child h' q ((v.1:ZMod q)*(v.2:ZMod q)⁻¹) bits) (childrenRoom N)
    (ordered (2^lower k N) fieldBad ahat.factors) coins.2.2 (R.enter e p h v coins.1 coins.2.1)
  (out.1,MainInternalRequestLoop.commit N p v rhat ahat out.2)

def run {N n Q r : ℕ} {F : FieldIncidences.Form (n+2)} {H GR GA C : Type u}
    (k e p : ℕ) (s : ZMod p) (R : Recognizers N n Q r F H GR GA) (fieldBad : ℤ)
    (child : H→(q : ℕ)→ZMod q→C→H×Outcome N Word)
    (coins : Tape (LocalBlock k N e Q r p s GR GA C) (rawCount k N e)) (h : H) : H×Outcome N Word :=
  LateInternalTrialBridge.run (domain k N e Q r p s) (y N) (2^cut k N e)
    (fun v=>r*v.2-Q*v.1) (fun v=>FieldIncidences.norm F v/p)
    (fun z v g=>(R.rational e p z v g).report (y N))
    (fun z v g j=>(R.algebraic e p z v g j.1).report (2^cut k N e))
    (fun z u=>R.resume e p z u.1.val u.2.1 u.2.2.1) (complete k e p R fieldBad child)
    (MainInternalFreshTape.toList (rawCount k N e) coins) (algCount k N e) (candCount N) h

theorem ranked {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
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
    let F:=tapeForm Q r f xs
    let T:=domain k N e Q r p.val s
    let Y:=2^cut k N e
    let a:=fun v : Point=>r*v.2-Q*v.1
    let b:=fun v : Point=>FieldIncidences.norm F v/p.val
    ∀ {GR GA C H : Type u} [Fintype GR] [Nonempty GR] [Fintype GA] [Nonempty GA]
      [Fintype C] [Nonempty C] (R : Recognizers N n Q r F H GR GA) (fieldBad : ℤ)
      (child : H→(q : ℕ)→ZMod q→C→H×Outcome N Word) (initial : H),
    (∀h v,v∈T → SmoothIntervals.smooth (y N) (a v) →
      16*(incompleteTrees N (y N) (R.rational e p.val h v)).card≤Fintype.card GR) →
    (∀h v g,v∈T → SmoothIntervals.smooth Y (b v) →
      (∀q : ℕ,q.Prime → 2^lower k N<q → q∣b v → ¬NumericalPrimeBands.bad q) →
      globalFactor N ((R.rational e p.val h v g).report (y N))=none →
      accepts (y N) (a v) ((R.rational e p.val h v g).report (y N)).factors →
      16*(incompleteTrees N Y (R.algebraic e p.val h v g)).card≤Fintype.card GA) →
    (∀(q : Child k N e) (t : ZMod q.val),marked Q r f t xs → ¬bad q.incoming Q r t xs →
      ¬NumericalPrimeBands.bad q.val) →
    (∀h (q : Child k N e) (t : ZMod q.val),marked Q r f t xs → ¬bad q.incoming Q r t xs →
      budgetScale N*((univ : Finset C).filter (fun bits=>(child h q.val t bits).2.failedFlag=true)).card≤Fintype.card C) →
    let U:=LocalBlock k N e Q r p.val s GR GA C
    budgetScale N*((univ : Finset (Tape U (rawCount k N e))).filter
      (fun t=>(run k e p.val s R fieldBad child t initial).2.failedFlag=true)).card≤
      Fintype.card (Tape U (rawCount k N e)) := by
  filter_upwards [LateInternalStopped.active late rh grh] with N active
  intro e ok n dn p ph live rough B₂ irr mon bd A large bad Q hQ r hr unit s xs len support mark
    f good F T Y a b GR GA C H fgr ngr fga nga fc nc R fieldBad child initial
    ratBudget algBudget numerical childBudget U
  let c := complete k e p.val R fieldBad child
  let rr := fun z v g=>(R.rational e p.val z v g).report (y N)
  let aa := fun z v g (j : GA×Tape C (childrenRoom N))=>(R.algebraic e p.val z v g j.1).report Y
  let gate := MainRoutedGate.rankCall T N (y N) Y a b rr aa (fun _ _ _ _=>false)
  let ghost := MainRoutedGate.rankCall T N (y N) Y a b rr aa (fun z v g j=>!(c z v (g,j)).2.failedFlag)
  let after := fun z (u : U)=>R.resume e p.val z u.1.val u.2.1 u.2.2.1
  let update := fun z (u : U)=>(MainInternalRequestLoop.execute T gate after c z u).1
  let fails : List U→Bool := fun us=>aborts (observe N T ∅ ghost)
    update us (algCount k N e) (candCount N) initial
  have charge := active e ok n dn p ph live rough irr mon bd A large bad Q hQ r hr unit s xs len support
    mark good fieldBad (R.rational e p.val) (R.algebraic e p.val) (R.enter e p.val) child update initial
      ratBudget algBudget numerical childBudget
  have flag (t : Tape U (rawCount k N e)) :
      (run k e p.val s R fieldBad child t initial).2.failedFlag=
        fails (MainInternalFreshTape.toList (rawCount k N e) t) :=
    LateInternalTrialBridge.runFlag T (y N) Y a b rr aa after c
      (MainInternalFreshTape.toList (rawCount k N e) t) (algCount k N e) (candCount N) initial
  simp only [flag]
  rw [MainInternalFreshTape.wordFailures (rawCount k N e) fails,MainInternalFreshTape.wordCard (C:=U) (rawCount k N e)]
  dsimp only [fails,U,domain]
  simpa only [blocks,ghost,c,complete,MainInternalRequestLoop.commitFlag] using! charge

end LateInternalRanked
