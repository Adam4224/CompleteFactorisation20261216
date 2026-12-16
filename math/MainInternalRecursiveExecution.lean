module

public import MainInternalDepthFirst
public import MainInternalFreshTape
public import MainInternalRequestLoop

@[expose] public section

/-! Astra 6.2. The physical search stack with a fresh dependent tape for
each reached child. Padding covers the possible label shapes, and is
never read by the sequential implementation. -/
noncomputable section
namespace MainInternalRecursiveExecution
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open MainInternalRational OriginalMainRootedResidual OriginalMainLocalCount FifthIncomingPublic
open MainParentChildIncidences MainParentChildExchange MainActualRecursiveMass MainActualRecursiveTree
open MainActualDescentDepth MainReciprocalChildSum FifthPrintedStoppedSource MainInternalChildLoop
open MainInternalCleanQuotas (raw alg)
open MainInternalDepthFirst (budgetScale)
open MainInternalRequestLoop (Word)
open FifthPrintedGateWiring (TreeResult globalFactor accepts incompleteTrees)
open scoped Classical BigOperators Topology
set_option maxHeartbeats 7500000
set_option maxRecDepth 20000
universe u

abbrev Key (N : ℕ) := Fin (2^firstBits N+1)×Fin (2^firstBits N+1)

abbrev slope {N : ℕ} (k : Key N) : ZMod k.1.val := k.2.val

def domain (N Q r e : ℕ) (k : Key N) : Finset Point :=
  FifthChildRationalPopulation.rawBox k.1.val (M N) (internalWidth N e) Q r (slope k)

abbrev rawCount (N e : ℕ) := rawFromInverse (raw N e) N
abbrev algCount (N e : ℕ) := 4096*alg N e*FifthPrintedRawQuota.repeats N
abbrev candCount (N : ℕ) := 128*FifthPrintedRawQuota.repeats N

abbrev LocalBlock (N Q r e : ℕ) (GR GA C : Type u) (k : Key N) :=
  Block (domain N Q r e k) (GR×(GA×Tape C (2^step N e)))

/-- Carry and active slots have separate padding. The active tape contains
one exact rank per raw attempt and separate recognition and child coins. -/
abbrev NodeTape (N Q r e : ℕ) (GR GA C : Type u) (k : Key N) :=
  C×Tape (LocalBlock N Q r e GR GA C k) (rawCount N e)

def FamilyTape (N Q r : ℕ) (GR GA : Type u) : ℕ→ℕ→Type u
  | 0, _ => PUnit
  | h+1, e => (k : Key N)→NodeTape N Q r e GR GA (FamilyTape N Q r GR GA h (step N e)) k

instance familyFintype (N Q r : ℕ) (GR GA : Type u) [Fintype GR] [Fintype GA] :
    ∀h e,Fintype (FamilyTape N Q r GR GA h e)
  | 0, _ => inferInstanceAs (Fintype PUnit)
  | h+1, e =>
    letI : Fintype (FamilyTape N Q r GR GA h (step N e)) := familyFintype N Q r GR GA h (step N e)
    inferInstanceAs (Fintype ((k : Key N)→NodeTape N Q r e GR GA (FamilyTape N Q r GR GA h (step N e)) k))

theorem rankPositive (D : Finset Point) : 0<FifthOwnRawSearch.rankSpace D.card := by
  unfold FifthOwnRawSearch.rankSpace FifthChildRationalPopulation.rankSpace
  exact Nat.pow_pos (by decide)

instance tapeNonempty (C : Type u) [Nonempty C] : ∀m,Nonempty (Tape C m)
  | 0 => inferInstanceAs (Nonempty PUnit)
  | m+1 =>
    letI : Nonempty (Tape C m) := tapeNonempty C m
    inferInstanceAs (Nonempty (C×Tape C m))

instance familyNonempty (N Q r : ℕ) (GR GA : Type u) [Nonempty GR] [Nonempty GA] :
    ∀h e,Nonempty (FamilyTape N Q r GR GA h e)
  | 0, _ => inferInstanceAs (Nonempty PUnit)
  | h+1, e =>
    letI : Nonempty (FamilyTape N Q r GR GA h (step N e)) := familyNonempty N Q r GR GA h (step N e)
    letI (k : Key N) : Nonempty (Fin (FifthOwnRawSearch.rankSpace (domain N Q r e k).card)) :=
      ⟨⟨0,rankPositive _⟩⟩
    inferInstanceAs (Nonempty ((k : Key N)→NodeTape N Q r e GR GA (FamilyTape N Q r GR GA h (step N e)) k))

structure Recognizers (N n Q r : ℕ) (F : FieldIncidences.Form (n+2))
    (H GR GA : Type*) where
  rational : ℕ→ℕ→H→(v : Point)→GR→TreeResult (r*v.2-Q*v.1)
  algebraic : ℕ→(p : ℕ)→H→(v : Point)→GR→GA→TreeResult (FieldIncidences.norm F v/p)
  enter : ℕ→ℕ→H→Point→GR→GA→H
  resume : ℕ→ℕ→H→ℕ→GR→GA→H

structure GateBounds {N n Q r : ℕ} {F : FieldIncidences.Form (n+2)} {H GR GA : Type*}
    [Fintype GR] [Fintype GA] (R : Recognizers N n Q r F H GR GA) : Prop where
  rational : ∀e (k : Key N),baseBits N≤e → e≤firstBits N → k.1.val.Prime → 2^step N e<k.1.val → k.1.val≤2^e →
    ∀z v,v∈domain N Q r e k → SmoothIntervals.smooth (y N) (r*v.2-Q*v.1) →
    16*(incompleteTrees N (y N) (R.rational e k.1.val z v)).card≤Fintype.card GR
  algebraic : ∀e (k : Key N),baseBits N≤e → e≤firstBits N → k.1.val.Prime → 2^step N e<k.1.val → k.1.val≤2^e →
    ∀z v g,v∈domain N Q r e k → SmoothIntervals.smooth (2^step N e) (FieldIncidences.norm F v/k.1.val) →
    (∀q : ℕ,q.Prime → 2^baseBits N<q → q∣FieldIncidences.norm F v/k.1.val → ¬NumericalPrimeBands.bad q) →
    globalFactor N ((R.rational e k.1.val z v g).report (y N))=none →
    accepts (y N) (r*v.2-Q*v.1) ((R.rational e k.1.val z v g).report (y N)).factors →
    16*(incompleteTrees N (2^step N e) (R.algebraic e k.1.val z v g)).card≤Fintype.card GA

def localComplete {N n Q r e : ℕ} {F : FieldIncidences.Form (n+2)} {H GR GA C : Type u}
    (R : Recognizers N n Q r F H GR GA) (fieldBad : ℤ) (k : Key N)
    (child : H→(q : ℕ)→ZMod q→C→H×Outcome N Word)
    (z : H) (v : Point) (j : GR×(GA×Tape C (2^step N e))) : H×Outcome N Word :=
  let p := k.1.val
  let Y := 2^step N e
  let rr := (R.rational e p z v j.1).report (y N)
  let ar := (R.algebraic e p z v j.1 j.2.1).report Y
  let out := MainInternalChildLoop.run
    (fun state q bits=>child state q ((v.1:ZMod q)*(v.2:ZMod q)⁻¹) bits) Y
    (ordered (2^baseBits N) fieldBad ar.factors) j.2.2 (R.enter e p z v j.1 j.2.1)
  (out.1,MainInternalRequestLoop.commit N p v rr ar out.2)

def localCall {N n Q r e : ℕ} {F : FieldIncidences.Form (n+2)} {H GR GA C : Type u}
    (R : Recognizers N n Q r F H GR GA) (fieldBad : ℤ) (k : Key N)
    (child : H→(q : ℕ)→ZMod q→C→H×Outcome N Word) : H→LocalBlock N Q r e GR GA C k→Attempt :=
  MainRoutedGate.rankCall (domain N Q r e k) N (y N) (2^step N e)
    (fun v=>r*v.2-Q*v.1) (fun v=>FieldIncidences.norm F v/k.1.val)
    (fun z v g=>(R.rational e k.1.val z v g).report (y N))
    (fun z v g j=>(R.algebraic e k.1.val z v g j.1).report (2^step N e))
    (fun z v g j=>!(localComplete (e:=e) R fieldBad k child z v (g,j)).2.failedFlag)

def localStep {N n Q r e : ℕ} {F : FieldIncidences.Form (n+2)} {H GR GA C : Type u}
    (R : Recognizers N n Q r F H GR GA) (fieldBad : ℤ) (k : Key N)
    (child : H→(q : ℕ)→ZMod q→C→H×Outcome N Word) :
    H→LocalBlock N Q r e GR GA C k→H×Outcome N Word :=
  MainInternalRequestLoop.execute (domain N Q r e k) (localCall (e:=e) R fieldBad k child)
    (fun z u=>R.resume e k.1.val z u.1.val u.2.1 u.2.2.1) (localComplete (e:=e) R fieldBad k child)

theorem localStepFlag {N n Q r e : ℕ} {F : FieldIncidences.Form (n+2)} {H GR GA C : Type u}
    (R : Recognizers N n Q r F H GR GA) (fieldBad : ℤ) (k : Key N)
    (child : H→(q : ℕ)→ZMod q→C→H×Outcome N Word)
    (z : H) (u : LocalBlock N Q r e GR GA C k) :
    (localStep R fieldBad k child z u).2.failedFlag=
      !(observe N (domain N Q r e k) ∅ (localCall R fieldBad k child) z u).win := by
  unfold localStep localCall
  exact @MainInternalRequestLoop.executeFlag N H GR (GA×Tape C (2^step N e))
    (domain N Q r e k) (y N) (2^step N e)
    (fun v=>r*v.2-Q*v.1) (fun v=>FieldIncidences.norm F v/k.1.val)
    (fun w v g=>(R.rational e k.1.val w v g).report (y N))
    (fun w v g j=>(R.algebraic e k.1.val w v g j.1).report (2^step N e))
    (fun w u=>R.resume e k.1.val w u.1.val u.2.1 u.2.2.1)
    (localComplete (e:=e) R fieldBad k child) z u

def runRanked {N n Q r e : ℕ} {F : FieldIncidences.Form (n+2)} {H GR GA C : Type u}
    (R : Recognizers N n Q r F H GR GA) (fieldBad : ℤ) (k : Key N)
    (child : H→(q : ℕ)→ZMod q→C→H×Outcome N Word)
    (localTape : Tape (LocalBlock N Q r e GR GA C k) (rawCount N e)) (initial : H) : H×Outcome N Word :=
  MainInternalRequestLoop.search (observe N (domain N Q r e k) ∅ (localCall (e:=e) R fieldBad k child))
    (localStep (e:=e) R fieldBad k child)
    (MainInternalFreshTape.toList (rawCount N e) localTape) (algCount N e) (candCount N) initial

theorem ranked (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀(n e h : ℕ) (A : BaseFamily N n), n+2=mainDegree N →
      baseBits N≤e → e≤firstBits N → 0<N → ¬N.Prime →
      (∀l : ℕ,l.Prime → l≤2^topBits N → ¬l∣N) →
      ∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀(xs : List (Option ℤ)),xs.length=n+2 →
      ∀(k : Key N) [Fact k.1.val.Prime],2^baseBits N≤k.1.val → k.1.val≤2^e → 2^step N e<k.1.val →
      marked Q r (fieldForm A Q r) (slope k) xs → ¬failedTree A (h+1) e k.1.val Q r (slope k) xs →
      let F:=tapeForm Q r (fieldForm A Q r) xs
      ∀ {H GR GA C : Type u} [Fintype GR] [Nonempty GR] [Fintype GA] [Nonempty GA]
        [Fintype C] [Nonempty C] (R : Recognizers N n Q r F H GR GA) (fieldBad : ℤ)
        (child : H→(q : ℕ)→ZMod q→C→H×Outcome N Word) (initial : H),
      GateBounds R →
      (∀z q (t : ZMod q),q.Prime → 2^baseBits N<q → q≤2^step N e →
        marked Q r (fieldForm A Q r) t xs → ¬failedTree A h (step N e) q Q r t xs →
        budgetScale N*((univ : Finset C).filter (fun bits=>(child z q t bits).2.failedFlag=true)).card≤Fintype.card C) →
      budgetScale N*((univ : Finset (Tape (LocalBlock N Q r e GR GA C k) (rawCount N e))).filter
        (fun t=>(runRanked R fieldBad k child t initial).2.failedFlag=true)).card≤
        Fintype.card (Tape (LocalBlock N Q r e GR GA C k) (rawCount N e)) := by
  filter_upwards [MainInternalDepthFirst.active rh grh] with N active
  intro n e h A deg lo hi npos composite rough Q hQ r hr xs len k prime above cap live mark good F
    H GR GA C fgr ngr fga nga fc nc R fieldBad child initial budgets subtree
  let update := fun z (u : LocalBlock N Q r e GR GA C k)=>(localStep R fieldBad k child z u).1
  have charge := active n e k.1.val h A deg lo hi above cap live npos composite rough Q hQ r hr (slope k)
    xs len mark good fieldBad (R.rational e k.1.val) (R.algebraic e k.1.val) (R.enter e k.1.val)
    child update initial (budgets.rational e k lo hi prime.out live cap)
      (budgets.algebraic e k lo hi prime.out live cap) subtree
  let U := LocalBlock N Q r e GR GA C k
  let fails : List U→Bool := fun us=>aborts (observe N (domain N Q r e k) ∅ (localCall R fieldBad k child))
    update us (algCount N e) (candCount N) initial
  simp only [runRanked,MainInternalRequestLoop.searchFlag _ _ (localStepFlag (e:=e) R fieldBad k child)]
  have failedCard := MainInternalFreshTape.wordFailures (rawCount N e) fails
  have tapeCard := MainInternalFreshTape.wordCard (C:=U) (rawCount N e)
  have same : ((univ : Finset (Tape U (rawCount N e))).filter (fun t=>
      aborts (observe N (domain N Q r e k) ∅ (localCall R fieldBad k child)) update
        (MainInternalFreshTape.toList (rawCount N e) t) (algCount N e) (candCount N) initial=true)).card=
      CommonField.mass (tapes (univ : Finset U).toList (rawCount N e)) (fun us=>CommonField.flag (fails us)) := by
    refine Eq.trans ?_ failedCard
    congr 1
  rw [same,tapeCard]
  dsimp only [fails,U,domain]
  simp only [localCall,localComplete,MainInternalRequestLoop.commitFlag,domain]
  simpa only [blocks,rawCount,algCount,candCount,F] using! charge

def run {N n Q r : ℕ} {F : FieldIncidences.Form (n+2)} {H GR GA : Type u}
    (R : Recognizers N n Q r F H GR GA) (fieldBad : ℤ) :
    (h e : ℕ)→Key N→FamilyTape N Q r GR GA h e→H→H×Outcome N Word
  | 0, _, k, _, z => if k.1.val≤2^baseBits N then (z,.row []) else (z,.failed)
  | h+1, e, k, bits, z =>
    if k.1.val≤2^baseBits N then (z,.row [])
    else if k.1.val≤2^step N e then run R fieldBad h (step N e) k (bits k).1 z
    else
      let down := fun w (q : ℕ) (t : ZMod q) childBits=>
        if live : q≤2^firstBits N ∧ t.val≤2^firstBits N then
          run R fieldBad h (step N e) (⟨q,Nat.lt_succ_of_le live.1⟩,⟨t.val,Nat.lt_succ_of_le live.2⟩) childBits w
        else (w,.failed)
      runRanked (e:=e) R fieldBad k down (bits k).2 z

private theorem filterUnivEq {α : Type*} (i j : Fintype α) (P : α → Prop) (d₁ d₂ : DecidablePred P) :
    @Finset.filter α P d₁ (@Finset.univ α i) = @Finset.filter α P d₂ (@Finset.univ α j) := by
  rw [Subsingleton.elim i j, Subsingleton.elim d₁ d₂]

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀(n : ℕ) (A : BaseFamily N n), n+2=mainDegree N →
      0<N → ¬N.Prime → (∀l : ℕ,l.Prime → l≤2^topBits N → ¬l∣N) →
      ∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀(xs : List (Option ℤ)),xs.length=n+2 →
      let F:=tapeForm Q r (fieldForm A Q r) xs
      ∀ {H GR GA : Type u} [Fintype GR] [Nonempty GR] [Fintype GA] [Nonempty GA]
        (R : Recognizers N n Q r F H GR GA) (fieldBad : ℤ),
      GateBounds R →
      ∀(h e : ℕ) (k : Key N) (initial : H),baseBits N≤e → e≤firstBits N →
        k.1.val.Prime → 2^baseBits N<k.1.val → k.1.val≤2^e →
        marked Q r (fieldForm A Q r) (slope k) xs → ¬failedTree A h e k.1.val Q r (slope k) xs →
      budgetScale N*((univ : Finset (FamilyTape N Q r GR GA h e)).filter
        (fun bits=>(run R fieldBad h e k bits initial).2.failedFlag=true)).card≤
        Fintype.card (FamilyTape N Q r GR GA h e) := by
  filter_upwards [ranked rh grh,printedStep] with N active cut
  intro n A deg npos composite rough Q hQ r hr xs len F H GR GA fgr ngr fga nga R fieldBad budgets h
  induction h with
  | zero =>
    intro e k z _lo _hi _prime _above _cap _markedAt good
    exact (good trivial).elim
  | succ h ih =>
    intro e k z lo hi prime above cap markedAt good
    let E := step N e
    let C := FamilyTape N Q r GR GA h E
    have elow : baseBits N≤E := le_max_left _ _
    have ele : E≤e := (cut e lo hi).2.2.1
    have ehigh := ele.trans hi
    have parentAbove : ¬k.1.val≤2^baseBits N := Nat.not_le.mpr above
    let piType : Fintype ((j : Key N)→NodeTape N Q r e GR GA C j) :=
      @Pi.instFintype (Key N) (fun j=>NodeTape N Q r e GR GA C j)
        (fun i j=>Classical.propDecidable (i=j)) inferInstance (fun j=>inferInstance)
    have fullCard : @Fintype.card _ piType=Fintype.card (FamilyTape N Q r GR GA (h+1) e) :=
      @Fintype.card_congr ((j : Key N)→NodeTape N Q r e GR GA C j) (FamilyTape N Q r GR GA (h+1) e)
        piType (familyFintype N Q r GR GA (h+1) e) (Equiv.refl _)
    by_cases carry : k.1.val≤2^E
    · let P := fun bits : C=>(run R fieldBad h E k bits z).2.failedFlag=true
      have subgood : ¬failedTree A h E k.1.val Q r (slope k) xs :=
        fun bad=>good ((MainInternalRecognizedSearch.carry A (slope k) xs carry).mpr bad)
      have price : budgetScale N*((univ : Finset C).filter P).card≤Fintype.card C :=
        ih E k z elow ehigh prime above carry markedAt subgood
      have padded : budgetScale N*((univ : Finset (NodeTape N Q r e GR GA C k)).filter
          (fun bits=>P bits.1)).card≤Fintype.card (NodeTape N Q r e GR GA C k) :=
        MainInternalFreshTape.fstPrice (budgetScale N) P price
      have whole := MainInternalFreshTape.coordinatePrice k (budgetScale N)
        (fun bits : NodeTape N Q r e GR GA C k=>P bits.1) padded
      have same : ((univ : Finset (FamilyTape N Q r GR GA (h+1) e)).filter (fun bits=>
          (run R fieldBad (h+1) e k bits z).2.failedFlag=true)) =
          (univ.filter (fun bits : FamilyTape N Q r GR GA (h+1) e=>P (bits k).1)) := by
        apply Finset.filter_congr
        intro bits _
        simp only [run,E,parentAbove,carry,if_pos,if_neg,if_false,P]
      rw [same]
      refine (Nat.le_of_eq ?_).trans (whole.trans_eq fullCard)
      apply congrArg (fun t=>budgetScale N*t)
      apply congrArg Finset.card
      exact filterUnivEq _ _ _ _ _
    · let child : H→(q : ℕ)→ZMod q→C→H×Outcome N Word := fun w q t bits=>
        if live : q≤2^firstBits N ∧ t.val≤2^firstBits N then
          run R fieldBad h E (⟨q,Nat.lt_succ_of_le live.1⟩,⟨t.val,Nat.lt_succ_of_le live.2⟩) bits w
        else (w,.failed)
      have live : 2^step N e<k.1.val := Nat.lt_of_not_ge carry
      have qPrice (w : H) (q : ℕ) (t : ZMod q) (qp : q.Prime) (qa : 2^baseBits N<q)
          (qc : q≤2^step N e) (root : marked Q r (fieldForm A Q r) t xs)
          (pass : ¬failedTree A h E q Q r t xs) :
          budgetScale N*((univ : Finset C).filter (fun bits=>(child w q t bits).2.failedFlag=true)).card≤Fintype.card C := by
        letI : NeZero q := ⟨qp.ne_zero⟩
        have upper : q≤2^firstBits N := qc.trans (Nat.pow_le_pow_right (by decide) ehigh)
        have both : q≤2^firstBits N ∧ t.val≤2^firstBits N :=
          ⟨upper,(ZMod.val_lt t).le.trans upper⟩
        let next : Key N := (⟨q,Nat.lt_succ_of_le both.1⟩,⟨t.val,Nat.lt_succ_of_le both.2⟩)
        have rootEq : slope next=t := ZMod.natCast_zmod_val t
        have follow := ih E next w elow ehigh qp qa qc (by simpa only [rootEq] using root)
          (by simpa only [rootEq] using pass)
        simpa only [child,dif_pos both] using follow
      letI : Fact k.1.val.Prime := ⟨prime⟩
      let P := fun bits : Tape (LocalBlock N Q r e GR GA C k) (rawCount N e)=>
        (runRanked R fieldBad k child bits z).2.failedFlag=true
      have price : budgetScale N*((univ : Finset (Tape (LocalBlock N Q r e GR GA C k) (rawCount N e))).filter
          P).card≤Fintype.card (Tape (LocalBlock N Q r e GR GA C k) (rawCount N e)) :=
        active n e h A deg lo hi npos composite rough Q hQ r hr xs len k above.le cap live markedAt good R
          fieldBad child z budgets qPrice
      have padded : budgetScale N*((univ : Finset (NodeTape N Q r e GR GA C k)).filter
          (fun bits=>P bits.2)).card≤Fintype.card (NodeTape N Q r e GR GA C k) :=
        MainInternalFreshTape.sndPrice (budgetScale N) P price
      have whole := MainInternalFreshTape.coordinatePrice k (budgetScale N)
        (fun bits : NodeTape N Q r e GR GA C k=>P bits.2) padded
      have same : ((univ : Finset (FamilyTape N Q r GR GA (h+1) e)).filter (fun bits=>
          (run R fieldBad (h+1) e k bits z).2.failedFlag=true)) =
          (univ.filter (fun bits : FamilyTape N Q r GR GA (h+1) e=>P (bits k).2)) := by
        apply Finset.filter_congr
        intro bits _
        simp only [run,E,parentAbove,carry,if_neg,if_false,P,child] <;> rfl
      rw [same]
      refine (Nat.le_of_eq ?_).trans (whole.trans_eq fullCard)
      apply congrArg (fun t=>budgetScale N*t)
      apply congrArg Finset.card
      exact filterUnivEq _ _ _ _ _

end MainInternalRecursiveExecution
#print axioms MainInternalRecursiveExecution.original
