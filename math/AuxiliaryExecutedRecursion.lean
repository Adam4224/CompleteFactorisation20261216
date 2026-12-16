module

public import AuxiliaryExecutedCellPrice
public import AuxiliaryExecutedHeight
public import AuxiliaryExecutedChildWitness
public import AuxiliaryExecutedSchedule
public import AuxiliaryFamilyPrice

@[expose] public section

/-! Astra 6.2. Fixed-field induction for the actual auxiliary tape.
Carry and active returns use exactly the next printed row and the
same accepted field; subsequent factor and rank tapes stay fresh. -/
noncomputable section
namespace AuxiliaryExecutedRecursion
open Filter Finset FifthIncoming FifthIncomingPublic
open ActualFieldDegree AuxiliaryPrintedProfile AuxiliaryPrintedScales
open AuxiliaryExecutedFrame AuxiliaryExecutedTree AuxiliaryExecutedCellPrice
open AuxiliaryExecutedSchedule AuxiliaryPrintedFieldSupply
open AuxiliaryCleanTape (Status Child badNat childBounds)
open MainParentChildIncidences (tapeForm)
open MainInternalDepthFirst (budgetScale)
open FifthPrintedGateWiring (accepts)
open MainInternalChildLoop (Outcome ordered)
open MainInternalRequestLoop (Word)
open FieldIncidences (Point)
open scoped Classical Topology
set_option maxRecDepth 32000
set_option maxHeartbeats 7800000

abbrev Rated (N Q r : ℕ) {n : ℕ} (R : Row) (m : Mode) (F : FieldIncidences.Form n)
    (K : Finset Point) :=
  Price N (searchDomain N Q r R m)
    (m.rationalSet (baseCap N) (height d N) (width R N) Q r)
    (m.ordinarySet F (childCap R N) (baseCap N) (height d N) (width R N) Q r) K

structure Fixed (N n Q r : ℕ) (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) : Prop where
  pos : 0<N
  baseEight : 8≤baseCap N
  degreeEq : n+2=degree d N
  degreeHeight : 2^degree d N≤height d N
  fieldPrime : Q∈fieldPrimes (height d N)
  offset : r∈offsets (height d N)
  anchor : FieldIncidences.evaluation (f Q r) (r,Q)=(N:ℤ)
  len : xs.length=n+2
  complete : none∉xs
  decoded : xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs)
  coefficient : ∀i,(tapeForm Q r (f Q r) xs i).natAbs≤N
  rough : ∀q : ℕ,q.Prime → q≤alphabet mainD 1024 N → ¬q∣N
  numericRational : AuxiliaryExecutedFrameGate.Numeric N (baseCap N)
  numericAlgebraic : ∀R∈table,AuxiliaryExecutedFrameGate.Numeric N (childCap R N)
  geometry : ∀R∈table,childCap R N≤width R N/2 ∧ width R N≤3*height d N/4
  firstCapUpper : alphabet mainD 1024 N≤3*height d N/4
  belowBR : ∀R∈table,childCap R N≤alphabet mainD 1024 N
  belowFirst : ∀R∈table,childCap R N≤childCap first N
  cell : ∀R∈table,R.source=false → ∀(q : ℕ) [Fact q.Prime],baseCap N≤q → q≤parentCap R N →
    ∀(s : ZMod q) (B : Status R N),marked Q r (f Q r) s xs →
    ¬AuxiliaryCleanInternal.failed R N f B Q r s xs →
    Rated N Q r R (.internal q s) (tapeForm Q r (f Q r) xs)
      (AuxiliaryCleanInternal.clean R N f B Q r s xs)

private theorem childMembership {N n Q r : ℕ} {f : ℕ→ℕ→FieldIncidences.Form (n+2)}
    {xs : List (Option ℤ)} (ctx : Fixed N n Q r f xs) {R : Row} (hr : R∈table)
    (q : Child R N) : q.val∈AuxiliaryCleanTape.children first N := by
  obtain ⟨bounds,prime⟩ := mem_filter.mp q.property
  obtain ⟨above,below⟩ := mem_Ioc.mp bounds
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨above,below.trans (ctx.belowFirst R hr)⟩,prime⟩

private theorem capArguments {N n Q r : ℕ} {f : ℕ→ℕ→FieldIncidences.Form (n+2)}
    {xs : List (Option ℤ)} (ctx : Fixed N n Q r f xs) {R : Row} (hr : R∈table)
    (m : Mode) {K : Finset Point} (price : Rated N Q r R m (tapeForm Q r (f Q r) xs) K) :
    ∀v∈K,AuxiliaryExecutedArguments.rational m.tag Q r v≤N^3 ∧
      AuxiliaryExecutedArguments.algebraic m.parent (tapeForm Q r (f Q r) xs) v≤N^3 := by
  have w : width R N≤height d N := by have h := (ctx.geometry R hr).2;omega
  intro v hv
  exact AuxiliaryExecutedHeight.arguments R m _ Q r v ctx.pos ctx.degreeEq w ctx.offset
    ctx.coefficient ctx.degreeHeight (price.rationalRaw (price.ordinaryRational (price.cleanOrdinary hv)))

private theorem cleanNext {N n Q r : ℕ} {f : ℕ→ℕ→FieldIncidences.Form (n+2)}
    {xs : List (Option ℤ)} (ctx : Fixed N n Q r f xs) (R : Row) (row : R∈table)
    (m : Mode) (s : ℕ) (bad : ℤ) (B : Status R N) (S K : Finset Point)
    (valid : m.valid (baseCap N))
    (price : Rated N Q r R m (tapeForm Q r (f Q r) xs) K)
    (clean : K⊆DescendantRecurrence.clean (tapeForm Q r (f Q r) xs) S (childCap R N)
      m.parent s (AuxiliaryCleanTape.children R N) (badNat B Q r xs))
    {C : Type} [Fintype C] (go : (q : ℕ)→ZMod q→C→Outcome N Word)
    (tail : ∀q : Child R N,∀s : ZMod q.val,marked Q r (f Q r) s xs → ¬B q Q r s xs →
      budgetScale N*((univ : Finset C).filter (fun bits=>(go q.val s bits).failedFlag=true)).card≤Fintype.card C) :
    AuxiliaryExecutedFrameGate.NextPrice N R m (tapeForm Q r (f Q r) xs) bad K (C:=C) go := by
  intro v hv fs paid q qmem
  have rpoint := price.ordinaryRational (price.cleanOrdinary hv)
  have rawPoint := price.rationalRaw rpoint
  have prime := (rawOfRational m valid ctx.fieldPrime ctx.offset rpoint).1
  have rise : childCap R N<v.2 := by
    have vsmall {l : ℕ} {phase : ZMod l} (h : v∈FifthChildRationalPopulation.rawBox l
        (height d N) (width R N) Q r phase) : width R N/2<v.2 :=
      (mem_Ioc.mp (mem_product.mp (mem_filter.mp h).1).2).1
    have b : width R N/2<v.2 := by cases m <;> exact vsmall rawPoint
    exact (ctx.geometry R row).1.trans_lt b
  have largeQ : childCap R N<Q := by
    have b := (ctx.geometry R row).1
    have w := (ctx.geometry R row).2
    exact (show childCap R N≤3*height d N/4 by omega).trans_lt (fieldPrimeData ctx.fieldPrime).2.1
  have witness := AuxiliaryExecutedChildWitness.witnessed R (f Q r) xs B S bad v fs q qmem
    ctx.len ctx.complete ctx.decoded ctx.anchor (fieldPrimeData ctx.fieldPrime).1 largeQ
    (fun p pr qp=>ctx.rough p pr (qp.trans (ctx.belowBR R row))) prime rise (clean hv) paid
  obtain ⟨kid,eq,mark,ok⟩ := witness
  subst q
  exact tail kid (FifthSourceIncidence.pointSlope kid.val v) mark ok

def FailurePrice {N n : ℕ} (Q r : ℕ) (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (xs : List (Option ℤ)) (fieldBad : ℤ) (rows : List Row) (k : Key N) : Prop :=
  budgetScale N*((univ : Finset (FamilyTape N Q r rows)).filter (fun bits=>
    (runInternal N Q r (tapeForm Q r (f Q r) xs) fieldBad rows k bits).failedFlag=true)).card≤
    Fintype.card (FamilyTape N Q r rows)

private theorem passPaid {N n Q r : ℕ} {f : ℕ→ℕ→FieldIncidences.Form (n+2)} {xs : List (Option ℤ)}
    {fieldBad : ℤ} (R : Row) (rows : List Row) (k : Key N) (cap : k.1.val≤parentCap R N)
    (carry : k.1.val≤childCap R N) (tail : FailurePrice Q r f xs fieldBad rows k) :
    FailurePrice Q r f xs fieldBad (R::rows) k := by
  let F := tapeForm Q r (f Q r) xs
  let P := fun a : FamilyTape N Q r rows => (runInternal N Q r F fieldBad rows k a).failedFlag=true
  have pad := AuxiliaryFamilyPrice.pass R rows (budgetScale N) P tail
  unfold FailurePrice
  refine (Nat.mul_le_mul_left _ (card_le_card ?_)).trans pad
  intro bits hb
  have fail := (mem_filter.mp hb).2
  have same := AuxiliaryExecutedTree.pass F fieldBad R rows k bits cap carry
  rw [same] at fail
  exact mem_filter.mpr ⟨mem_univ _,fail⟩

private theorem activeLift {N n Q r : ℕ} {f : ℕ→ℕ→FieldIncidences.Form (n+2)} {xs : List (Option ℤ)}
    {fieldBad : ℤ} (R : Row) (rows : List Row) (k : Key N) (cap : k.1.val≤parentCap R N)
    (active : childCap R N<k.1.val)
    (localPrice : budgetScale N*((univ : Finset (FrameTape N R
      (searchDomain N Q r R (pointMode k)) (FamilyTape N Q r rows))).filter (fun bits=>
        (AuxiliaryExecutedFrame.run N R (pointMode k) Q r (searchDomain N Q r R (pointMode k))
          (tapeForm Q r (f Q r) xs) fieldBad
          (descend N Q r (tapeForm Q r (f Q r) xs) fieldBad rows) bits).failedFlag=true)).card≤
      Fintype.card (FrameTape N R (searchDomain N Q r R (pointMode k)) (FamilyTape N Q r rows))) :
    FailurePrice Q r f xs fieldBad (R::rows) k := by
  let F := tapeForm Q r (f Q r) xs
  let P := fun bits : FrameTape N R (searchDomain N Q r R (pointMode k)) (FamilyTape N Q r rows) =>
    (AuxiliaryExecutedFrame.run N R (pointMode k) Q r (searchDomain N Q r R (pointMode k))
      F fieldBad (descend N Q r F fieldBad rows) bits).failedFlag=true
  have pad := AuxiliaryFamilyPrice.active R rows k (budgetScale N) P localPrice
  unfold FailurePrice
  refine (Nat.mul_le_mul_left _ (card_le_card ?_)).trans pad
  intro bits hb
  have fail := (mem_filter.mp hb).2
  rw [AuxiliaryExecutedTree.active F fieldBad R rows k bits cap active] at fail
  exact mem_filter.mpr ⟨mem_univ _,fail⟩

private theorem descendPaid {N n Q r : ℕ} (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (xs : List (Option ℤ))
    (fieldBad : ℤ) (rows : List Row) (q : ℕ) (s : ZMod q)
    (hq : q∈AuxiliaryCleanTape.children first N)
    (paid : FailurePrice Q r f xs fieldBad rows ⟨⟨q,hq⟩,s⟩) :
    budgetScale N*((univ : Finset (FamilyTape N Q r rows)).filter (fun bits=>
      (descend N Q r (tapeForm Q r (f Q r) xs) fieldBad rows q s bits).failedFlag=true)).card≤
      Fintype.card (FamilyTape N Q r rows) := by
  let F := tapeForm Q r (f Q r) xs
  let k : Key N := ⟨⟨q,hq⟩,s⟩
  have same (bits : FamilyTape N Q r rows) :
      descend N Q r F fieldBad rows q s bits=runInternal N Q r F fieldBad rows k bits :=
    dif_pos hq
  have equivalent : (fun bits : FamilyTape N Q r rows=>
      (descend N Q r F fieldBad rows q s bits).failedFlag=true) =
      (fun bits : FamilyTape N Q r rows=>(runInternal N Q r F fieldBad rows k bits).failedFlag=true) :=
    funext fun bits=>congrArg (fun e : Outcome N Word=>e.failedFlag=true) (same bits)
  have equalCounts : ((univ : Finset (FamilyTape N Q r rows)).filter (fun bits=>
      (descend N Q r F fieldBad rows q s bits).failedFlag=true)).card =
      ((univ : Finset (FamilyTape N Q r rows)).filter (fun bits=>
        (runInternal N Q r F fieldBad rows k bits).failedFlag=true)).card := by
    apply congrArg Finset.card
    ext bits
    simp only [mem_filter]
    exact and_congr_right fun _=>Iff.of_eq (congrFun equivalent bits)
  exact (Nat.mul_le_mul_left _ equalCounts.le).trans paid

def ContinuationPrice {n : ℕ} (N Q r : ℕ) (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (xs : List (Option ℤ)) (fieldBad : ℤ) (rows : List Row) : Prop :=
  ∀(q : ℕ) (firstMem : q∈AuxiliaryCleanTape.children first N) (s : ZMod q),
    q≤headCap N rows → marked Q r (f Q r) s xs → ¬status N f rows q Q r s xs →
      FailurePrice Q r f xs fieldBad rows ⟨⟨q,firstMem⟩,s⟩
private theorem activeContinuation {N n Q r : ℕ} {f : ℕ→ℕ→FieldIncidences.Form (n+2)}
    {xs : List (Option ℤ)} (ctx : Fixed N n Q r f xs) (fieldBad : ℤ) (R : Row)
    (rows : List Row) (row : R∈table) (link : LastLink R rows)
    (tail : ContinuationPrice N Q r f xs fieldBad rows)
    (kid : Child R N) (s : ZMod kid.val)
    (mark : marked Q r (f Q r) s xs) (good : ¬status N f rows kid.val Q r s xs) :
    budgetScale N*((univ : Finset (FamilyTape N Q r rows)).filter (fun bits=>
      (descend N Q r (tapeForm Q r (f Q r) xs) fieldBad rows kid.val s bits).failedFlag=true)).card≤
      Fintype.card (FamilyTape N Q r rows) := by
  have firstMem : kid.val∈AuxiliaryCleanTape.children first N :=
    childMembership ctx (R:=R) row kid
  have nextBound : kid.val≤headCap N rows := by
    rw [←linkCap N link]
    exact (childBounds (R:=R) (N:=N) kid).2
  have before := tail kid.val firstMem s nextBound mark good
  exact descendPaid (N:=N) f xs fieldBad rows kid.val s firstMem before
private theorem activeCandidates {N n Q r : ℕ} {f : ℕ→ℕ→FieldIncidences.Form (n+2)}
    {xs : List (Option ℤ)} (ctx : Fixed N n Q r f xs) (fieldBad : ℤ) (R : Row) (rows : List Row)
    (k : Key N) (row : R∈table) (link : LastLink R rows)
    (valid : (pointMode k).valid (baseCap N))
    (price : Rated N Q r R (pointMode k) (tapeForm Q r (f Q r) xs)
      (AuxiliaryCleanInternal.clean R N f (fun j=>status N f rows j.val) Q r k.2 xs))
    (tail : ContinuationPrice N Q r f xs fieldBad rows) :
    AuxiliaryExecutedFrameGate.NextPrice N R (pointMode k) (tapeForm Q r (f Q r) xs) fieldBad
      (AuxiliaryCleanInternal.clean R N f (fun j=>status N f rows j.val) Q r k.2 xs)
      (descend N Q r (tapeForm Q r (f Q r) xs) fieldBad rows) := by
  refine cleanNext ctx R row (pointMode k) k.2.val fieldBad (fun j=>status N f rows j.val)
    (AuxiliarySameFieldIncoming.S R N 1 Q r) _ valid price ?_ _ ?_
  · intro v mem
    simpa only [AuxiliaryCleanInternal.clean,exponentCutoff] using! mem
  · exact activeContinuation ctx fieldBad R rows row link tail

private theorem activePaid {N n Q r : ℕ} {f : ℕ→ℕ→FieldIncidences.Form (n+2)} {xs : List (Option ℤ)}
    (ctx : Fixed N n Q r f xs) (fieldBad : ℤ) (R : Row) (rows : List Row) (k : Key N)
    (row : R∈table) (internal : R.source=false) (link : LastLink R rows)
    (cap : k.1.val≤parentCap R N) (active : childCap R N<k.1.val)
    (mark : marked Q r (f Q r) k.2 xs) (good : ¬status N f (R::rows) k.1.val Q r k.2 xs)
    (tail : ContinuationPrice N Q r f xs fieldBad rows) :
    FailurePrice Q r f xs fieldBad (R::rows) k := by
  let F:=tapeForm Q r (f Q r) xs
  let q := k.1.val
  have prime : q.Prime := (AuxiliaryCleanTape.childPrime k.1).out
  have above : baseCap N<q := (mem_Ioc.mp (mem_filter.mp k.1.property).1).1
  letI : Fact q.Prime := ⟨prime⟩
  let m := pointMode k
  let B : Status R N := fun j=>status N f rows j.val
  let K := AuxiliaryCleanInternal.clean R N f B Q r k.2 xs
  let go := descend N Q r F fieldBad rows
  have ready : ¬AuxiliaryCleanInternal.failed R N f B Q r k.2 xs := by
    simpa only [status,AuxiliaryRowRecurrence.withRow,if_neg (Nat.not_le_of_lt active)] using good
  have valid : m.valid (baseCap N) := ⟨prime,above⟩
  have price : Rated N Q r R m F K := ctx.cell R row internal q above.le cap k.2 B mark ready
  have nextPrice := activeCandidates ctx fieldBad R rows k row link valid price tail
  have localPrice := stopped R m F fieldBad K go ctx.pos ctx.baseEight valid ctx.fieldPrime ctx.offset
    ctx.numericRational (ctx.numericAlgebraic R row) (capArguments ctx row m price) nextPrice price
  exact activeLift R rows k cap active localPrice
theorem internal {N n Q r : ℕ} {f : ℕ→ℕ→FieldIncidences.Form (n+2)} {xs : List (Option ℤ)}
    (ctx : Fixed N n Q r f xs) (fieldBad : ℤ) :
    ∀rows : List Row,Chain rows → ∀k : Key N,k.1.val≤headCap N rows →
    marked Q r (f Q r) k.2 xs → ¬status N f rows k.1.val Q r k.2 xs →
    FailurePrice Q r f xs fieldBad rows k := by
  intro rows
  induction rows with
  | nil =>
    intro _ k cap _ _
    exact (not_le_of_gt (mem_Ioc.mp (mem_filter.mp k.1.property).1).1 cap).elim
  | cons R rows ih =>
    intro chain k cap mark good
    obtain ⟨row,internal,link,subChain⟩ := chain
    change k.1.val≤parentCap R N at cap
    by_cases carry : k.1.val≤childCap R N
    · have passGood : ¬status N f rows k.1.val Q r k.2 xs := by
        simpa only [status,AuxiliaryRowRecurrence.withRow,if_pos carry] using good
      have tailCap : k.1.val≤headCap N rows := (linkCap N link) ▸ carry
      exact passPaid R rows k cap carry (ih subChain k tailCap mark passGood)
    · exact activePaid ctx fieldBad R rows k row internal link cap (Nat.lt_of_not_ge carry) mark good (fun q mem s cap atRoot ok=>ih subChain ⟨⟨q,mem⟩,s⟩ cap atRoot ok)
theorem source {N n Q r p : ℕ} {f : ℕ→ℕ→FieldIncidences.Form (n+2)} {xs : List (Option ℤ)}
    (ctx : Fixed N n Q r f xs) (fieldBad : ℤ)
    (prime : p.Prime) (lo : baseCap N<p) (hi : p≤parentCap first N)
    (price : Rated N Q r first (.source p) (tapeForm Q r (f Q r) xs)
      (AuxiliaryCleanSource.clean first N p f (fun q=>status N f rest q.val) Q r xs)) :
    budgetScale N*((univ : Finset (SourceTape N Q r p)).filter (fun bits=>
      (AuxiliaryExecutedTree.source N Q r p (tapeForm Q r (f Q r) xs) fieldBad bits).failedFlag=true)).card≤
      Fintype.card (SourceTape N Q r p) := by
  let F:=tapeForm Q r (f Q r) xs
  let K:=AuxiliaryCleanSource.clean first N p f (fun q=>status N f rest q.val) Q r xs
  let go:=descend N Q r F fieldBad rest
  have row := AuxiliaryPrintedFieldSupply.profile.1
  have valid : (Mode.source p).valid (baseCap N) := ⟨prime,lo⟩
  have kids : AuxiliaryExecutedFrameGate.NextPrice N first (.source p) F fieldBad K go := by
    refine cleanNext ctx first row (.source p) 0 fieldBad (fun q=>status N f rest q.val)
      (AuxiliarySameFieldIncoming.S first N p Q r) K valid price ?_ go ?_
    · intro v mem
      simpa only [K,AuxiliaryCleanSource.clean,exponentCutoff] using! mem
    · intro kid s root good
      let k : Key N := ⟨kid,s⟩
      have cap : k.1.val≤headCap N rest := (linkCap N sourceLink) ▸ (childBounds kid).2
      have pay := AuxiliaryExecutedRecursion.internal ctx fieldBad rest actualChain k cap root good
      exact descendPaid f xs fieldBad rest kid.val s kid.property pay
  have live := stopped first (.source p) F fieldBad K go ctx.pos ctx.baseEight valid ctx.fieldPrime ctx.offset
    ctx.numericRational (ctx.numericAlgebraic first row) (capArguments ctx row (.source p) price) kids price
  refine (Nat.mul_le_mul_left _ (card_le_card ?_)).trans live
  intro bits hb
  have fail := (mem_filter.mp hb).2
  rw [sourceEq _ fieldBad bits prime lo hi] at fail
  exact mem_filter.mpr ⟨mem_univ _,fail⟩

end AuxiliaryExecutedRecursion
#print axioms AuxiliaryExecutedRecursion.internal
#print axioms AuxiliaryExecutedRecursion.source
