module

public import FifthRationalLedger
public import RoutedSourceTransaction
public import RoutedExecutedDescendants

@[expose] public section

/-! Astra 6.2. The signed rational identity of a returned routed source
word comes from the checked divided source report and the actual recursive
child words, on the same field and from the same rank transaction. -/
noncomputable section
namespace RoutedSourceSignedProduct
open Finset FifthWindowCase FifthIncoming FifthOwnRationalPopulation FifthIncomingNormalization MainRoutedSchedule
open MainInternalRequestLoop (Atom Word)
open MainInternalChildLoop (Outcome Tape ordered)
open MainInternalRecursiveExecution (Recognizers)
open MainInternalSignedRational (ValidRational internalRational)
open FifthRationalLedger
open FifthSignedSourceWord (sourceResidue)
open FifthPrintedStoppedSource (Point)
open FifthPrintedGateWiring (Report globalFactor accepts rawChecks rationalArgument decodedInDomain)
open scoped Classical
set_option maxRecDepth 16000
set_option maxHeartbeats 6500000
universe u

theorem stepRow {N : ℕ} {H U : Type u} (go : H→U→FifthRecursiveSourceTransaction.Result N H)
    (coins : List U) (a c : ℕ) (state : H) (W : Word)
    (returned : (FifthRecursiveSourceTransaction.search go coins a c state).2=.row W) :
    ∃ k u,u∈coins ∧ (go k u).outcome=.row W := by
  induction coins generalizing state a c with
  | nil => simp [FifthRecursiveSourceTransaction.search] at returned
  | cons u us ih =>
    cases a with
    | zero => simp [FifthRecursiveSourceTransaction.search] at returned
    | succ a =>
      cases c with
      | zero => simp [FifthRecursiveSourceTransaction.search] at returned
      | succ c =>
        by_cases bad : (go state u).outcome.failedFlag=true
        · simp only [FifthRecursiveSourceTransaction.search,if_pos bad] at returned
          obtain ⟨k,w,mem,row⟩ := ih _ _ _ returned
          exact ⟨k,w,List.mem_cons_of_mem _ mem,row⟩
        · simp only [FifthRecursiveSourceTransaction.search,if_neg bad] at returned
          exact ⟨state,u,List.mem_cons_self,returned⟩

open Lean Meta Elab Tactic in
elab "routedSourceFactor" h:ident : tactic => withMainContext do
  let some decl := (← getLCtx).findFromUserName? h.getId
    | throwError "missing returned outcome"
  let lhs := decl.type.getAppArgs[1]!
  let name := lhs.getAppFn.constName!
  evalTactic (← `(tactic| unfold $(mkIdent name) at $h:ident))
  evalTactic (← `(tactic| split at $h:ident <;> contradiction))
theorem reached {N p y Y : ℕ} {D : Finset Point} {a b : Point→ℕ} {H GR GA C : Type u}
    (S : RoutedSourceTransaction.Code N p y Y D a b H GR GA C)
    (state : H) (bits : RoutedSourceTransaction.RankBlock D GR GA C) (W : Word)
    (returned : (RoutedSourceTransaction.trial S state bits).outcome=.row W) :
    ∃ (v : Point) (children : List Word),
      FifthOwnRawSearch.ranks D bits.1=some v ∧ rawChecks v ∧
      accepts y (a v) (S.rational state v bits.2.1).factors ∧
      accepts Y (b v) (S.algebraic state v bits.2.1 bits.2.2.1).factors ∧
      (RoutedSourceTransaction.children S state v bits.2.1 bits.2.2.1 bits.2.2.2).2=.row children ∧
      W=⟨p,v,(S.rational state v bits.2.1).factors,(S.algebraic state v bits.2.1 bits.2.2.1).factors⟩::children.flatten := by
  unfold RoutedSourceTransaction.trial at returned
  cases rank : FifthOwnRawSearch.ranks D bits.1 with
  | none => simp only [rank,Option.elim] at returned <;> contradiction
  | some v =>
    simp only [rank,Option.elim] at returned
    unfold FifthRecursiveSourceTransaction.point at returned
    let rat := S.rational state v bits.2.1
    let alg := S.algebraic state v bits.2.1 bits.2.2.1
    by_cases raw : rawChecks v
    · simp only [if_pos raw] at returned
      by_cases rf : globalFactor N rat≠none
      · simp only [rat,dif_pos rf] at returned
        routedSourceFactor returned
      · simp only [rat,dif_neg rf] at returned
        by_cases rp : accepts y (a v) rat.factors
        · simp only [rat,if_pos rp] at returned
          by_cases af : globalFactor N alg≠none
          · simp only [alg,dif_pos af] at returned
            routedSourceFactor returned
          · simp only [alg,dif_neg af] at returned
            by_cases ap : accepts Y (b v) alg.factors
            · simp only [alg,if_pos ap] at returned
              let children := RoutedSourceTransaction.children S state v bits.2.1 bits.2.2.1 bits.2.2.2
              change FifthRecursiveSourceExecution.sourceCommit N p v rat alg children.2=.row W at returned
              cases done : children.2 with
              | failed => simp only [done,FifthRecursiveSourceExecution.sourceCommit] at returned <;> contradiction
              | factor d proper => simp only [done,FifthRecursiveSourceExecution.sourceCommit] at returned <;> contradiction
              | row words =>
                simp only [done,FifthRecursiveSourceExecution.sourceCommit,Outcome.row.injEq] at returned
                exact ⟨v,words,rfl,raw,rp,ap,done,returned.symm⟩
            · simp only [alg,if_neg ap] at returned <;> contradiction
        · simp only [rat,if_neg rp] at returned <;> contradiction
    · simp only [if_neg raw] at returned <;> contradiction

private theorem childRational {N n Q r : ℕ} {F : FieldIncidences.Form (n+2)} {H GR GA : Type u}
    (j : Fin 5) (R : Recognizers N n Q r F H GR GA)
    (fieldBad : ℤ) (v : Point) (fs : SmallPart.Factors) (state : H)
    (bits : RoutedExecutedDescendants.AllTape N Q r j GR GA) (children : List Word)
    (out : (RoutedExecutedDescendants.run j R fieldBad v fs state bits).2=.row children) :
    ∀ a∈children.flatten,ValidRational N Q r a := by
  let go := fun z q=>RoutedExecutedDescendants.dispatch j R fieldBad z q (FifthSourceIncidence.pointSlope q v)
  have seen := MainReturnedWord.childRows go (childCeiling N j) (ordered (2^baseBits N) fieldBad fs)
    bits state children out
  have each (q : ℕ) (w : Word) (trace : ∃ z coins,(go z q coins).2=.row w) :
      ∀ a∈w,ValidRational N Q r a := by
    obtain ⟨z,coins,res⟩ := trace
    dsimp only [go,RoutedExecutedDescendants.dispatch] at res
    split at res
    · exact internalRational R fieldBad _ _ _ _ _ w res
    · contradiction
  intro a ha
  obtain ⟨word,mem,inner⟩ := List.mem_flatten.mp ha
  clear out bits state
  generalize ordered (2^baseBits N) fieldBad fs = qs at seen
  induction seen with
  | nil => simp at mem
  | @cons q row _qs words trace _rest ih =>
    rcases List.mem_cons.mp mem with equal | later
    · subst word
      exact each q row trace a inner
    · apply ih <;> first | exact (List.mem_flatten.mpr ⟨word,later,inner⟩) | exact later

private theorem coprimeRough {N u : ℕ}
    (sm : SmoothIntervals.smooth (rationalCutoff N) u)
    (rle : rationalCutoff N≤2^topBits N)
    (rough : ∀q : ℕ,q.Prime → q≤2^topBits N → ¬q∣N) :
    u.Coprime N := by
  exact PublicAnchorGuards.coprime_of_smooth_rough _ _ _
    (fun q pr d=>(Nat.lt_succ_iff.mp (Nat.mem_smoothNumbers'.mp sm q pr d)).trans rle)
    (fun q pr d=>lt_of_not_ge (fun ld=>rough q pr ld d))

private theorem internalResidue {N Q r : ℕ} [NeZero N] (a : Atom) (h : ValidRational N Q r a)
    (rle : rationalCutoff N≤2^topBits N) (rough : ∀q : ℕ,q.Prime → q≤2^topBits N → ¬q∣N)
    (qU : IsUnit (Q:ZMod N)) : IsUnit (FifthRationalLedger.evalAtom N Q r a) ∧
    FifthRationalLedger.evalCorrection N Q a * FifthRationalLedger.evalAtom N Q r a=1 := by
  let u := SmallPart.value a.rational
  have positive := h.1
  have order : Q*a.point.1≤r*a.point.2 := by omega
  have eq : Q*a.point.1+1*u=r*a.point.2 := by
    dsimp only [u]
    rw [one_mul,h.2.2,Nat.add_sub_of_le order]
  have sm : SmoothIntervals.smooth (rationalCutoff N) u := by
    dsimp only [u]
    rw [h.2.2]
    exact FifthPrintedGateWiring.acceptsSmooth h
  simpa only [FifthRationalLedger.evalAtom,FifthRationalLedger.evalCorrection,Nat.cast_one] using
    sourceResidue a.point eq qU ((ZMod.isUnit_iff_coprime u N).mpr (coprimeRough sm rle rough))
      (by simpa only [Nat.cast_one] using (isUnit_one : IsUnit (1:ZMod N)))

private theorem productOne {α β : Type*} [Monoid β] (f : α→β) :
    ∀ (l : List α), (∀ a∈l,f a=1) → (l.map f).prod=1 := by
  intro l
  induction l with
  | nil => intro _;rfl
  | cons a tl ih =>
    intro unit
    rw [List.map_cons,List.prod_cons,unit a (List.mem_cons_self),one_mul]
    exact ih (fun e em=>unit e (List.mem_cons_of_mem _ em))

abbrev Code (N p Q r : ℕ) (j : Fin 5) (av : Point→ℕ) (H GR GA : Type u) :=
  RoutedSourceTransaction.Code N p (rationalCutoff N) (childCeiling N j) (MainRoutedRaw.domain N j p Q r)
    (rationalArgument p Q r) av H GR GA (RoutedExecutedDescendants.AllTape N Q r j GR GA)

theorem trialProduct {N n p Q r : ℕ} {F : FieldIncidences.Form (n+2)} {H GR GA : Type u} [NeZero N]
    (j : Fin 5) (av : Point→ℕ) (S : Code N p Q r j av H GR GA)
    (R : Recognizers N n Q r F H GR GA) (fieldBad : ℤ)
    (sameChildren : ∀ h v g algCoins alg bits, S.cont h v g algCoins alg bits =
      RoutedExecutedDescendants.run j R fieldBad v alg.factors h bits)
    (state : H) (bits : RoutedSourceTransaction.RankBlock (MainRoutedRaw.domain N j p Q r) GR GA
      (RoutedExecutedDescendants.AllTape N Q r j GR GA)) (W : Word)
    (prime : p.Prime) (ple : p≤2^topBits N) (rough : ∀q : ℕ,q.Prime → q≤2^topBits N → ¬q∣N)
    (rle : rationalCutoff N≤2^topBits N) (pQ : p<Q) (hQ : Q∈fieldPrimes (fieldHeight N))
    (hr : r∈offsets (fieldHeight N)) (qU : IsUnit (Q:ZMod N))
    (returned : (RoutedSourceTransaction.trial S state bits).outcome=.row W) :
    (∀ a∈W,IsUnit (FifthRationalLedger.evalAtom N Q r a)) ∧
    FifthRationalLedger.rationalValue N Q W*FifthRationalLedger.fieldValue N Q r W=(p:ZMod N) := by
  obtain ⟨v,children,rank,raw,rat,_alg,done,word⟩ := reached (N:=N) (p:=p) (y:=rationalCutoff N) (Y:=childCeiling N j)
    (D:=MainRoutedRaw.domain N j p Q r) (a:=rationalArgument p Q r) (b:=av) S state bits W returned
  let a : Atom := ⟨p,v,(S.rational state v bits.2.1).factors,(S.algebraic state v bits.2.1 bits.2.2.1).factors⟩
  let u := SmallPart.value a.rational
  have vr : v∈MainRoutedRaw.domain N j p Q r := decodedInDomain rank
  have vR := MainRoutedGate.rationalVerifiedPoint (win:=j) prime hQ hr pQ vr raw rat
  unfold MainRoutedRaw.rationalPoints at vR
  obtain ⟨_,_,_,_,_,k,_hk,identity⟩ := @physical (rationalCutoff N) (fieldHeight N) (sourceWidth N j)
    p Q r prime.pos hQ hr v vR
  have uk : u=k := by
    change SmallPart.value (S.rational state v bits.2.1).factors=k
    rw [rat.2.2]
    unfold rationalArgument
    rw [←identity,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ prime.pos]
  have sm : SmoothIntervals.smooth (rationalCutoff N) u := by
    dsimp only [u,a]
    rw [rat.2.2]
    exact FifthPrintedGateWiring.acceptsSmooth rat
  have pU := (ZMod.isUnit_iff_coprime p N).mpr (prime.coprime_iff_not_dvd.mpr (rough p prime ple))
  have head := sourceResidue v (show Q*v.1+p*u=r*v.2 by rw [uk]; exact identity) qU
    ((ZMod.isUnit_iff_coprime u N).mpr (coprimeRough sm rle rough)) pU
  have trail := childRational j R fieldBad v (S.algebraic state v bits.2.1 bits.2.2.1).factors state
    bits.2.2.2 children (by simpa only [RoutedSourceTransaction.children,sameChildren] using done)
  have every (next : Atom) (mem : next∈children.flatten) := internalResidue next (trail next mem) rle rough qU
  have Wsplit : W=a::children.flatten := word
  refine ⟨?_,?_⟩
  · intro z hz
    rw [Wsplit] at hz
    rcases List.mem_cons.mp hz with same | tail
    · subst z
      exact head.1
    · exact (every z tail).1
  · calc
      _ = (W.map (fun a=>FifthRationalLedger.evalCorrection N Q a*FifthRationalLedger.evalAtom N Q r a)).prod := by
        rw [List.prod_map_mul]
        rfl
      _ = _ := by
        have q : (children.flatten.map (fun a=>FifthRationalLedger.evalCorrection N Q a*FifthRationalLedger.evalAtom N Q r a)).prod=1 :=
          productOne _ children.flatten (fun z hz=>(every z hz).2)
        rw [Wsplit,List.map_cons,List.prod_cons,q,mul_one]
        exact head.2

theorem returnedProduct {N n p Q r : ℕ} {F : FieldIncidences.Form (n+2)} {H GR GA : Type u} [NeZero N]
    (j : Fin 5) (av : Point→ℕ) (S : Code N p Q r j av H GR GA)
    (R : Recognizers N n Q r F H GR GA) (fieldBad : ℤ)
    (sameChildren : ∀ h v g algCoins alg bits, S.cont h v g algCoins alg bits =
      RoutedExecutedDescendants.run j R fieldBad v alg.factors h bits)
    (invAlg invRaw : ℕ) (state : H)
    (bits : RoutedSourceTransaction.SearchTape N (MainRoutedRaw.domain N j p Q r) GR GA
      (RoutedExecutedDescendants.AllTape N Q r j GR GA) invRaw) (W : Word)
    (prime : p.Prime) (ple : p≤2^topBits N) (rough : ∀q : ℕ,q.Prime → q≤2^topBits N → ¬q∣N)
    (rle : rationalCutoff N≤2^topBits N) (pQ : p<Q) (hQ : Q∈fieldPrimes (fieldHeight N))
    (hr : r∈offsets (fieldHeight N)) (qU : IsUnit (Q:ZMod N))
    (returned : (RoutedSourceTransaction.run S invAlg invRaw bits state).2=.row W) :
    (∀ a∈W,IsUnit (FifthRationalLedger.evalAtom N Q r a)) ∧
    FifthRationalLedger.rationalValue N Q W*FifthRationalLedger.fieldValue N Q r W=(p:ZMod N) := by
  unfold RoutedSourceTransaction.run RoutedSourceTransaction.search at returned
  obtain ⟨h,coins,_,row⟩ := stepRow _ _ _ _ _ _ returned
  exact trialProduct j av S R fieldBad sameChildren h coins W prime ple rough rle pQ hQ hr qU row

end RoutedSourceSignedProduct
#print axioms RoutedSourceSignedProduct.reached
#print axioms RoutedSourceSignedProduct.trialProduct
#print axioms RoutedSourceSignedProduct.returnedProduct
