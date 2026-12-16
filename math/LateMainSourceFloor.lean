module

public import LateInternalFloorTrial
public import LateMainSourceSearchCode
import all LateInternalFloorTrial

@[expose] public section

/-! Astra 6.2. Apply the arithmetic rank decoder to each of the five
native retained-prime source searches with its own printed width. -/

noncomputable section
namespace LateMainSourceFloor

open Filter Finset FifthIncoming
open FifthIncomingNormalization (M y)
open NativeLateMainSchedule (sourceWidth childCeiling)
open LateSourceCommonQuota (domain)
open FifthOwnRawSearch (ranks)
open FifthPrintedGateWiring (reject rationalArgument algebraicArgument)
open FifthPrintedStoppedSource (algebraicInverse rawInverse rawFromInverse)
open FifthRecursiveSourceTransaction (Result point search)
open MainInternalChildLoop (Outcome Tape)
open MainInternalRequestLoop (Word)
open LateMainSourceSearch (RatCoins AlgCoins Address code)
open scoped Classical
open private liftTape unpack from LateInternalFloorTrial
set_option maxHeartbeats 16000000
set_option maxRecDepth 28000

def trial (k N : ℕ) (i : Fin 5) (n p Q r : ℕ) (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ))
    (fieldBad : ℤ) {C : Type} (descend : ∀q : ℕ,ZMod q→C→Outcome N Word)
    (bits : RoutedSourceTransaction.RankBlock (domain k N i p Q r) (RatCoins N) (AlgCoins k N i)
      (Tape C (N.size+1))) : Result N Unit :=
  let S:=code k N i n p Q r f xs fieldBad descend
  let s:=(r:ZMod p)*(Q:ZMod p)⁻¹
  (PhysicalStripRank.decode p (M N) (sourceWidth k N i) Q r s.val bits.1.val).elim
    ⟨reject,(),.failed⟩ (fun v=>
      point N p (y N) (childCeiling k N i) (rationalArgument p Q r v) (algebraicArgument n Q r f xs v)
        v (fun _=>()) (fun _=>S.rational () v bits.2.1)
        (fun _=>S.algebraic () v bits.2.1 bits.2.2.1)
        (fun alg=>S.cont () v bits.2.1 bits.2.2.1 alg bits.2.2.2))

private theorem mapped {N : ℕ} {A B : Type} (E : A→B) (old : Unit→B→Result N Unit)
    (new : Unit→A→Result N Unit) (agree : ∀h x,new h x=old h (E x)) :
    ∀xs a c h,search new xs a c h=search old (xs.map E) a c h := by
  intro xs
  induction xs with
  | nil => intros;rfl
  | cons x xs ih =>
    intro a c h
    cases a with
    | zero => rfl
    | succ a =>
      cases c with
      | zero => rfl
      | succ c =>
        simp only [search,List.map_cons,agree]
        split
        · rw [ih]
        · rfl

def run (k N : ℕ) (i : Fin 5) (n p Q r : ℕ) (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ))
    (fieldBad : ℤ) {C : Type} (descend : ∀q : ℕ,ZMod q→C→Outcome N Word)
    (bits : Address k N i p Q r C) : Outcome N Word :=
  let z:=LatePrivateCutoffs.zetaQ k
  (search (fun _=>trial k N i n p Q r f xs fieldBad descend)
    (MainInternalFreshTape.toList (rawFromInverse (LateMainSourceSearch.rawTapeInverse k N) N) bits)
    (RoutedSourceTransaction.algebraicCap N (algebraicInverse z N)) (RoutedSourceTransaction.candidateCap N) ()).2

theorem coupled (k N : ℕ) (i : Fin 5) (n p Q r : ℕ) (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ))
    (fieldBad : ℤ) {C : Type} (descend : ∀q : ℕ,ZMod q→C→Outcome N Word)
    (pp : 0<p) (hQ : Q∈fieldPrimes (M N)) (hr : r∈offsets (M N))
    (fit : 16≤M N*sourceWidth k N i) :
    ∃ E : Equiv.Perm (Address k N i p Q r C),∀ bits,run k N i n p Q r f xs fieldBad descend bits =
      LateMainSourceSearch.run k N i n p Q r f xs fieldBad descend (E bits) := by
  let s : ZMod p:=(r:ZMod p)*(Q:ZMod p)⁻¹
  obtain ⟨R,eq,_⟩ := PhysicalStripRankLaw.permutation s pp hQ hr (PhysicalStripRank.stripFits fit)
  let S:=code k N i n p Q r f xs fieldBad descend
  let d:=rawFromInverse (LateMainSourceSearch.rawTapeInverse k N) N
  let B := RoutedSourceTransaction.RankBlock (domain k N i p Q r) (RatCoins N) (AlgCoins k N i) (Tape C (N.size+1))
  let P : Equiv.Perm B := Equiv.prodCongr R (Equiv.refl _)
  let E : Equiv.Perm (Address k N i p Q r C):=liftTape P d
  have step (h : Unit) (bits : B) : trial k N i n p Q r f xs fieldBad descend bits =
      RoutedSourceTransaction.trial S h (P bits) := by
    cases h
    unfold trial RoutedSourceTransaction.trial
    have Pe : P bits=(R bits.1,bits.2) := rfl
    have hit : ranks (domain k N i p Q r) (R bits.1)=
        PhysicalStripRank.decode p (M N) (sourceWidth k N i) Q r s.val bits.1.val := eq bits.1
    simp only [Pe,Prod.fst,Prod.snd,S,hit,s,LateMainSourceSearch.code]
  refine ⟨E,fun bits=>?_⟩
  unfold run LateMainSourceSearch.run RoutedSourceTransaction.run RoutedSourceTransaction.search
  change _=(search (RoutedSourceTransaction.trial S) (MainInternalFreshTape.toList d (liftTape P d bits)) _ _ ()).2
  rw [unpack]
  exact congrArg Prod.snd (mapped P _ _ step _ _ _ ())

theorem sameLaw (k N : ℕ) (i : Fin 5) (n p Q r : ℕ) (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ))
    (fieldBad : ℤ) {C : Type} (descend : ∀q : ℕ,ZMod q→C→Outcome N Word)
    (pp : 0<p) (hQ : Q∈fieldPrimes (M N)) (hr : r∈offsets (M N))
    (fit : 16≤M N*sourceWidth k N i) (accept : Outcome N Word→Prop) :
    Nat.card {b : Address k N i p Q r C // accept (run k N i n p Q r f xs fieldBad descend b)} =
      Nat.card {b : Address k N i p Q r C // accept (LateMainSourceSearch.run k N i n p Q r f xs fieldBad descend b)} := by
  obtain ⟨e,eq⟩ := coupled k N i n p Q r f xs fieldBad descend pp hQ hr fit
  exact Nat.card_congr (e.subtypeEquiv (fun b=>by rw [eq b]))

end LateMainSourceFloor
set_option linter.hashCommand false in
#print axioms LateMainSourceFloor.coupled
