module

public import LateInternalRanked
public import LateRecursiveTree
public import LateInternalDepths
import all MainInternalRecursiveExecution

@[expose] public section

/-! Astra 6.2. The native main search at a typed marked root of the
same supported field. Carry takes one depth step and spends no local
gate quota. A live attempt extracts child coordinates only when it
reaches them. -/
noncomputable section
namespace LateInternalRecursiveMachine

open Filter Finset FifthWindowCase FifthIncoming
open FifthIncomingNormalization (M y)
open NativeLateMainSchedule NativeLateMainIncoming LateInternalGeometry LateInternalProfile
open FifthIncomingPublic MainParentChildIncidences FifthPrintedStoppedSource MainInternalChildLoop
open FifthPrintedGateWiring (globalFactor accepts incompleteTrees)
open LateInternalPhysicalParent (mean own)
open LateInternalPhysicalDebit (clean failed)
open LateInternalPhysicalExchange (Child Bad childData)
open MainPrivateGenusLimit (Rough)
open MainInternalDepthFirst (budgetScale)
open MainInternalRecursiveExecution (Recognizers tapeNonempty)
open private filterUnivEq from MainInternalRecursiveExecution
open MainInternalRequestLoop (Word)
open LateInternalStopped (childrenRoom rawCount algCount candCount)
open LateInternalRanked (domain LocalBlock)
open scoped Classical Topology BigOperators
set_option maxHeartbeats 14500000
set_option maxRecDepth 28000
universe u

local instance {k N : ℕ} (q : Incoming k N) : NeZero q.val := ⟨(incomingData q).1.ne_zero⟩

abbrev Key (k N : ℕ) := Σ p : Incoming k N,ZMod p.val

abbrev NodeTape (k N Q r e : ℕ) (GR GA C : Type u) (key : Key k N) :=
  C×Tape (LocalBlock k N e Q r key.1.val key.2 GR GA C) (rawCount k N e)

def FamilyTape (k N Q r : ℕ) (GR GA : Type u) : ℕ→ℕ→Type u
  | 0, _ => PUnit
  | h+1, j => (key : Key k N)→NodeTape k N Q r (levelBits k N (j+1))
      GR GA (FamilyTape k N Q r GR GA h (j+1)) key

instance familyFintype (k N Q r : ℕ) (GR GA : Type u) [Fintype GR] [Fintype GA] :
    ∀ h j,Fintype (FamilyTape k N Q r GR GA h j)
  | 0, _ => inferInstanceAs (Fintype PUnit)
  | h+1, j =>
    letI : Fintype (FamilyTape k N Q r GR GA h (j+1)) := familyFintype k N Q r GR GA h (j+1)
    letI : DecidableEq (Key k N) := Classical.decEq _
    inferInstanceAs (Fintype ((key : Key k N)→NodeTape k N Q r (levelBits k N (j+1))
      GR GA (FamilyTape k N Q r GR GA h (j+1)) key))

theorem rankPositive (D : Finset Point) : 0<FifthOwnRawSearch.rankSpace D.card := by
  unfold FifthOwnRawSearch.rankSpace FifthChildRationalPopulation.rankSpace
  exact Nat.pow_pos (by decide)

instance familyNonempty (k N Q r : ℕ) (GR GA : Type u) [Nonempty GR] [Nonempty GA] :
    ∀ h j,Nonempty (FamilyTape k N Q r GR GA h j)
  | 0, _ => inferInstanceAs (Nonempty PUnit)
  | h+1, j =>
    letI : Nonempty (FamilyTape k N Q r GR GA h (j+1)) := familyNonempty k N Q r GR GA h (j+1)
    letI (key : Key k N) : Nonempty
        (Fin (FifthOwnRawSearch.rankSpace (domain k N (levelBits k N (j+1)) Q r key.1.val key.2).card)) :=
      ⟨⟨0,rankPositive _⟩⟩
    inferInstanceAs (Nonempty ((key : Key k N)→NodeTape k N Q r (levelBits k N (j+1))
      GR GA (FamilyTape k N Q r GR GA h (j+1)) key))

def legal (k N q : ℕ) : Prop :=
  q.Prime ∧ 2^lower k N<q ∧ q≤2^upper k N

def keyAt {k N q : ℕ} (hq : legal k N q) (t : ZMod q) : Key k N :=
  ⟨⟨q,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hq.2.1,hq.2.2⟩,hq.1⟩⟩,t⟩

private theorem legalIncoming {k N : ℕ} (p : Incoming k N) : legal k N p.val := incomingData p

structure GateBounds {k N n Q r : ℕ} {F : FieldIncidences.Form (n+2)} {H GR GA : Type u}
    [Fintype GR] [Fintype GA] (R : Recognizers N n Q r F H GR GA) : Prop where
  rational : ∀j (key : Key k N),let e:=levelBits k N (j+1)
    2^cut k N e<key.1.val → key.1.val≤2^e →
    ∀h v,v∈domain k N e Q r key.1.val key.2 → SmoothIntervals.smooth (y N) (r*v.2-Q*v.1) →
    16*(incompleteTrees N (y N) (R.rational e key.1.val h v)).card≤Fintype.card GR
  algebraic : ∀j (key : Key k N),let e:=levelBits k N (j+1)
    2^cut k N e<key.1.val → key.1.val≤2^e →
    ∀h v g,v∈domain k N e Q r key.1.val key.2 →
    SmoothIntervals.smooth (2^cut k N e) (FieldIncidences.norm F v/key.1.val) →
    (∀q : ℕ,q.Prime → 2^lower k N<q → q∣FieldIncidences.norm F v/key.1.val → ¬NumericalPrimeBands.bad q) →
    globalFactor N ((R.rational e key.1.val h v g).report (y N))=none →
    accepts (y N) (r*v.2-Q*v.1) ((R.rational e key.1.val h v g).report (y N)).factors →
    16*(incompleteTrees N (2^cut k N e) (R.algebraic e key.1.val h v g)).card≤Fintype.card GA

def run {k N n Q r : ℕ} {F : FieldIncidences.Form (n+2)} {H GR GA : Type u}
    (R : Recognizers N n Q r F H GR GA) (fieldBad : ℤ) :
    (h j : ℕ)→Key k N→FamilyTape k N Q r GR GA h j→H→H×Outcome N Word
  | 0, _, _, _, h => (h,.failed)
  | fuel+1, j, key, bits, h =>
    let e:=levelBits k N (j+1)
    if key.1.val≤2^e then
      if key.1.val≤2^cut k N e then run R fieldBad fuel (j+1) key (bits key).1 h
      else
        let down := fun h' q (t : ZMod q) childBits=>
          if hq : legal k N q then
            run R fieldBad fuel (j+1) (keyAt hq t) childBits h'
          else (h',.failed)
        LateInternalRanked.run k e key.1.val key.2 R fieldBad down (bits key).2 h
    else (h,.failed)

/-- Labels below the terminal cutoff are already columns. They produce
an empty continuation and read no search bits. -/
def launch {k N n Q r : ℕ} {F : FieldIncidences.Form (n+2)} {H GR GA : Type u}
    (R : Recognizers N n Q r F H GR GA) (fieldBad : ℤ) (fuel j q : ℕ)
    (s : ZMod q) (bits : FamilyTape k N Q r GR GA fuel j) (h : H) : H×Outcome N Word :=
  if q≤2^lower k N then (h,.row [])
  else if hq : legal k N q then run R fieldBad fuel j (keyAt hq s) bits h
  else (h,.failed)

theorem terminal {k N n Q r : ℕ} {F : FieldIncidences.Form (n+2)} {H GR GA : Type u}
    (R : Recognizers N n Q r F H GR GA) (fieldBad : ℤ) (fuel j q : ℕ)
    (s : ZMod q) (bits : FamilyTape k N Q r GR GA fuel j) (h : H) (hq : q≤2^lower k N) :
    launch R fieldBad fuel j q s bits h=(h,.row []) := by simp only [launch,if_pos hq]

private theorem numerical {k N n : ℕ} (large : 64≤N.size)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (Q r : ℕ) (unit : IsUnit (Q:ZMod N)) (xs : List (Option ℤ))
    (p : Incoming k N) (s : ZMod p.val) (mark : marked Q r (f Q r) s xs) :
    ∀ fuel j,¬LateRecursiveTree.tree large f fuel j p Q r s xs→¬NumericalPrimeBands.bad p.val := by
  intro fuel
  induction fuel with
  | zero => intro j good; exact (good trivial).elim
  | succ step ih =>
    intro j good
    by_cases gr : p.val≤2^cut k N (levelBits k N (j+1))
    · rw [LateRecursiveTree.carry large f step j p gr] at good
      exact ih (j+1) good
    · simp only [LateRecursiveTree.tree,LateRecursiveBandAssembly.extend,if_neg gr] at good
      intro bad
      exact good ⟨unit,mark,Or.inl (Or.inl bad)⟩

/-- Condition on the actual supported marked field. Only the external
per-reached-history numerical report laws are inputs to the internal
search-success estimate. -/
theorem original {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀n,n+2=mainDegree N → Rough N →
    ∀{B₂ : Polynomial (ZMod 2)},Irreducible B₂ → B₂.Monic → B₂.natDegree=n+2 →
    ∀(A : BaseFamily N n (M N) B₂) (large : 64≤N.size),
    ∀Q∈fieldPrimes (M N),∀r∈offsets (M N),IsUnit (Q:ZMod N) →
    ∀(xs : List (Option ℤ)),xs.length=n+2 → LateInternalNormArguments.Supported k N xs →
    let f:=A.form
    let F:=tapeForm Q r (f Q r) xs
    ∀ {H GR GA : Type u} [Fintype GR] [Nonempty GR] [Fintype GA] [Nonempty GA]
      (R : Recognizers N n Q r F H GR GA) (fieldBad : ℤ),GateBounds (k:=k) R →
    ∀(fuel j : ℕ) (key : Key k N) (h : H),key.1.val≤2^levelBits k N (j+1) →
      marked Q r (f Q r) key.2 xs → ¬LateRecursiveTree.tree large f fuel j key.1 Q r key.2 xs →
    budgetScale N*((univ : Finset (FamilyTape k N Q r GR GA fuel j)).filter
      (fun bits=>(run R fieldBad fuel j key bits h).2.failedFlag=true)).card≤
      Fintype.card (FamilyTape k N Q r GR GA fuel j) := by
  filter_upwards [LateInternalRanked.ranked late rh grh,LateInternalDepths.all late] with N active depths
  intro n dn rough B₂ irr mon bd A large Q hQ r hr unit xs len support f F H GR GA fgr ngr fga nga R fieldBad
    budgets fuel
  induction fuel with
  | zero => intro j key h _cap _mark good; exact (good trivial).elim
  | succ fuel ih =>
    intro j key h cap mark good
    let e := levelBits k N (j+1)
    let C := FamilyTape k N Q r GR GA fuel (j+1)
    let T := FamilyTape k N Q r GR GA (fuel+1) j
    have ok : eligible k N e := depths j
    let piType : Fintype ((key : Key k N)→NodeTape k N Q r e GR GA C key) :=
      @Pi.instFintype (Key k N) (fun key=>NodeTape k N Q r e GR GA C key)
        (fun i j=>Classical.propDecidable (i=j)) inferInstance (fun key=>inferInstance)
    have fullCard : @Fintype.card _ piType=Fintype.card T :=
      @Fintype.card_congr ((key : Key k N)→NodeTape k N Q r e GR GA C key) T
        piType (familyFintype k N Q r GR GA (fuel+1) j) (Equiv.refl _)
    by_cases gr : key.1.val≤2^cut k N e
    · let P := fun bits : C=>(run R fieldBad fuel (j+1) key bits h).2.failedFlag=true
      have subGood : ¬LateRecursiveTree.tree large f fuel (j+1) key.1 Q r key.2 xs := by
        rwa [LateRecursiveTree.carry large f fuel j key.1 gr] at good
      have price : budgetScale N*((univ : Finset C).filter P).card≤Fintype.card C :=
        ih (j+1) key h gr mark subGood
      have padded : budgetScale N*((univ : Finset (NodeTape k N Q r e GR GA C key)).filter
          (fun bits=>P bits.1)).card≤Fintype.card (NodeTape k N Q r e GR GA C key) :=
        MainInternalFreshTape.fstPrice (budgetScale N) P price
      have whole := MainInternalFreshTape.coordinatePrice key (budgetScale N)
        (fun bits : NodeTape k N Q r e GR GA C key=>P bits.1) padded
      have same : ((univ : Finset T).filter (fun bits=>(run R fieldBad (fuel+1) j key bits h).2.failedFlag=true)) =
          (univ.filter (fun bits : T=>P (bits key).1)) := by
        apply Finset.filter_congr
        intro bits _
        simp only [run,if_pos cap,show key.1.val≤2^cut k N (levelBits k N (j+1)) from gr,if_true,P]
      rw [same]
      refine (Nat.le_of_eq ?_).trans (whole.trans_eq fullCard)
      apply congrArg (fun t=>budgetScale N*t)
      apply congrArg Finset.card
      exact filterUnivEq _ _ _ _ _
    · let down : H→(q : ℕ)→ZMod q→C→H×Outcome N Word := fun h' q t coins=>
        if hq : legal k N q then run R fieldBad fuel (j+1) (keyAt hq t) coins h' else (h',.failed)
      let bad : Bad k N := LateRecursiveTree.tree large f fuel (j+1)
      have live : 2^cut k N e<key.1.val := Nat.lt_of_not_ge gr
      have pass : ¬failed e bad (f Q r) Q r xs key.1.val key.2
          (own k e Q r large (f Q r) key.2 xs (NumericalPrimeBands.bad key.1.val))
          (mean k e Q r large (f Q r) key.2) := by
        simpa only [LateRecursiveTree.tree,LateRecursiveBandAssembly.extend,show ¬key.1.val≤
          2^cut k N (levelBits k N (j+1)) from gr,if_false,LateInternalPhysicalBandEvent.failure,
          LateRecursiveBandAssembly.intrinsic,e,bad] using good
      have qPrice (h' : H) (q : Child k N e) (t : ZMod q.val)
          (hit : marked Q r (f Q r) t xs) (pass : ¬bad q.incoming Q r t xs) :
          budgetScale N*((univ : Finset C).filter (fun coins=>(down h' q.val t coins).2.failedFlag=true)).card≤
            Fintype.card C := by
        have qok : legal k N q.val := legalIncoming q.incoming
        let next : Key k N := ⟨q.incoming,t⟩
        have eq : keyAt qok t=next := rfl
        have follow := ih (j+1) next h' (childData q).2.2 hit pass
        simpa only [down,dif_pos qok,eq] using follow
      have num (q : Child k N e) (t : ZMod q.val) (hit : marked Q r (f Q r) t xs)
          (pass : ¬bad q.incoming Q r t xs) : ¬NumericalPrimeBands.bad q.val :=
        numerical large f Q r unit xs q.incoming t hit fuel (j+1) pass
      let P := fun bits : Tape (LocalBlock k N e Q r key.1.val key.2 GR GA C) (rawCount k N e)=>
        (LateInternalRanked.run k e key.1.val key.2 R fieldBad down bits h).2.failedFlag=true
      have price : budgetScale N*((univ : Finset (Tape (LocalBlock k N e Q r key.1.val key.2 GR GA C)
          (rawCount k N e))).filter P).card≤Fintype.card (Tape (LocalBlock k N e Q r key.1.val key.2 GR GA C)
          (rawCount k N e)) :=
        active e ok n dn key.1 cap live rough irr mon bd A large bad Q hQ r hr unit key.2 xs len support mark
          pass R fieldBad down h (budgets.rational j key live cap) (budgets.algebraic j key live cap) num qPrice
      have padded : budgetScale N*((univ : Finset (NodeTape k N Q r e GR GA C key)).filter
          (fun bits=>P bits.2)).card≤Fintype.card (NodeTape k N Q r e GR GA C key) :=
        MainInternalFreshTape.sndPrice (budgetScale N) P price
      have whole := MainInternalFreshTape.coordinatePrice key (budgetScale N)
        (fun bits : NodeTape k N Q r e GR GA C key=>P bits.2) padded
      have same : ((univ : Finset T).filter (fun bits=>(run R fieldBad (fuel+1) j key bits h).2.failedFlag=true)) =
          (univ.filter (fun bits : T=>P (bits key).2)) := by
        apply Finset.filter_congr
        intro bits _
        simp only [run,if_pos cap,show ¬key.1.val≤2^cut k N (levelBits k N (j+1)) from gr,if_false,P,down,e] <;> rfl
      rw [same]
      refine (Nat.le_of_eq ?_).trans (whole.trans_eq fullCard)
      apply congrArg (fun t=>budgetScale N*t)
      apply congrArg Finset.card
      exact filterUnivEq _ _ _ _ _

end LateInternalRecursiveMachine
