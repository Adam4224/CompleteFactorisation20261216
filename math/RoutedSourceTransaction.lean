module

public import FifthRecursiveSourceTransaction
public import MainInternalFreshTape

@[expose] public section

/-! Astra 6.2. A source transaction with the literal raw rank and its
two checked reports, followed by the children on the same field. -/

noncomputable section
namespace RoutedSourceTransaction
open Finset FifthPrintedStoppedSource MainInternalChildLoop
open FifthOwnRawSearch (ranks rankHit)
open MainInternalRequestLoop (Word)
open FifthPrintedGateWiring (Report globalFactor accepts rawChecks reject)
open scoped Classical

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

universe u

abbrev RankBlock (D : Finset Point) (GR GA C : Type u) :=
  Block D (GR×(GA×C))

structure Code (N p y Y : ℕ) (D : Finset Point) (a b : Point→ℕ) (H GR GA C : Type u) where
  rational : H→Point→GR→Report
  algebraic : H→Point→GR→GA→Report
  resume : H→RankBlock D GR GA C→H
  cont : H→Point→GR→GA→Report→C→H×Outcome N (List Word)

variable {N p y Y : ℕ} {D : Finset Point} {a b : Point→ℕ} {H GR GA C : Type u}

def children (S : Code N p y Y D a b H GR GA C) (h : H) (v : Point) (g : GR) (j : GA)
    (cs : C) : H×Outcome N (List Word) :=
  S.cont h v g j (S.algebraic h v g j) cs

def finish (S : Code N p y Y D a b H GR GA C) (h : H) (v : Point) (g : GR) (j : GA)
    (cs : C) : Bool :=
  !(children S h v g j cs).2.failedFlag

def call (S : Code N p y Y D a b H GR GA C) : H→RankBlock D GR GA C→Attempt :=
  MainRoutedGate.rankCall D N y Y a b S.rational
    (fun h v g j=>S.algebraic h v g j.1) (fun h v g j=>finish S h v g j.1 j.2)

def trial (S : Code N p y Y D a b H GR GA C) (h : H) (bits : RankBlock D GR GA C) :
    FifthRecursiveSourceTransaction.Result N H :=
  (ranks D bits.1).elim ⟨reject,S.resume h bits,.failed⟩ (fun v=>
    FifthRecursiveSourceTransaction.point N p y Y (a v) (b v) v (fun _=>S.resume h bits)
      (fun _=>S.rational h v bits.2.1) (fun _=>S.algebraic h v bits.2.1 bits.2.2.1)
      (fun alg=>S.cont h v bits.2.1 bits.2.2.1 alg bits.2.2.2))

private def pointMark (N y Y av bv : ℕ) (v : Point)
    (rat alg : Report) (finished : Bool) : Attempt :=
  if rawChecks v then
    if globalFactor N rat≠none then ⟨globalFactor N rat,false,false,false⟩
    else if accepts y av rat.factors then
      if globalFactor N alg≠none then ⟨globalFactor N alg,true,false,false⟩
      else if accepts Y bv alg.factors then ⟨none,true,true,finished⟩
      else ⟨none,true,false,false⟩
    else reject
  else reject

private theorem markAt (S : Code N p y Y D a b H GR GA C)
    (h : H) (bits : RankBlock D GR GA C) (v : Point) (decoded : ranks D bits.1=some v) :
    call S h bits =
      pointMark N y Y (a v) (b v) v (S.rational h v bits.2.1)
        (S.algebraic h v bits.2.1 bits.2.2.1) (finish S h v bits.2.1 bits.2.2.1 bits.2.2.2) := by
  unfold call MainRoutedGate.rankCall
  rw [decoded]
  rfl

theorem trialView (S : Code N p y Y D a b H GR GA C) (h : H) (u : RankBlock D GR GA C) :
    (trial S h u).attempt=call S h u := by
  unfold trial
  cases d : ranks D u.1 with
  | none => simp only [call,MainRoutedGate.rankCall,d,Option.elim]
  | some v =>
    rw [markAt S h u v d]
    simp only [Option.elim]
    unfold FifthRecursiveSourceTransaction.point pointMark
    by_cases raw : rawChecks v
    · simp only [if_pos raw]
      by_cases rf : globalFactor N (S.rational h v u.2.1)≠none
      · simp only [dif_pos rf,if_pos rf]
      · simp only [dif_neg rf,if_neg rf]
        by_cases rp : accepts y (a v) (S.rational h v u.2.1).factors
        · simp only [if_pos rp]
          by_cases af : globalFactor N (S.algebraic h v u.2.1 u.2.2.1)≠none
          · simp only [dif_pos af,if_pos af]
          · simp only [dif_neg af,if_neg af]
            by_cases ap : accepts Y (b v) (S.algebraic h v u.2.1 u.2.2.1).factors
            · simp only [if_pos ap,FifthRecursiveSourceExecution.sourceCommitFlag,finish,children]
            · simp only [if_neg ap]
        · simp only [if_neg rp]
    · simp only [if_neg raw]

private theorem validHit {N : ℕ} (r : Report) (has : globalFactor N r≠none) :
    ∃d,globalFactor N r=some d ∧ 1<d ∧ d<N ∧ d∣N := by
  cases e : globalFactor N r with
  | none => exact (has e).elim
  | some d => exact ⟨d,rfl,FifthPrintedGateWiring.globalFactorSound e⟩

private theorem globalFlag {N : ℕ} (r : Report) (has : globalFactor N r≠none) :
    (match e : globalFactor N r with
      | none => (has e).elim
      | some d => (.factor d (FifthPrintedGateWiring.globalFactorSound e) : Outcome N Word)).failedFlag=false := by
  split
  · contradiction
  · rfl

theorem trialFlag (S : Code N p y Y D a b H GR GA C) (h : H) (u : RankBlock D GR GA C) :
    (trial S h u).outcome.failedFlag=!(observe N D ∅ (call S) h u).win := by
  unfold observe
  rw [←trialView]
  unfold trial
  cases ranks D u.1 with
  | none => simp [observe,Trial.win,reject,Outcome.failedFlag]
  | some v =>
    simp only [Option.elim]
    unfold FifthRecursiveSourceTransaction.point
    by_cases raw : rawChecks v
    · simp only [if_pos raw]
      by_cases rf : globalFactor N (S.rational h v u.2.1)≠none
      · simp only [dif_pos rf]
        refine (globalFlag _ rf).trans ?_
        simp [Trial.win,validHit _ rf]
      · simp only [dif_neg rf]
        by_cases rp : accepts y (a v) (S.rational h v u.2.1).factors
        · simp only [if_pos rp]
          by_cases af : globalFactor N (S.algebraic h v u.2.1 u.2.2.1)≠none
          · simp only [dif_pos af]
            refine (globalFlag _ af).trans ?_
            simp [Trial.win,validHit _ af]
          · simp only [dif_neg af]
            by_cases ap : accepts Y (b v) (S.algebraic h v u.2.1 u.2.2.1).factors
            · simp [ap,observe,Trial.win,rankHit]
            · simp [ap,observe,Trial.win,Outcome.failedFlag]
        · simp [rp,observe,Trial.win,reject,Outcome.failedFlag]
    · simp [raw,observe,Trial.win,reject,Outcome.failedFlag]

abbrev algebraicCap (N invAlg : ℕ) := 4096*invAlg*FifthPrintedRawQuota.repeats N
abbrev candidateCap (N : ℕ) := 128*FifthPrintedRawQuota.repeats N
abbrev SearchTape (N : ℕ) (D : Finset Point) (GR GA C : Type u) (invRaw : ℕ) :=
  Tape (RankBlock D GR GA C) (rawFromInverse invRaw N)

def search (S : Code N p y Y D a b H GR GA C) :
    List (RankBlock D GR GA C)→ℕ→ℕ→H→H×Outcome N Word :=
  FifthRecursiveSourceTransaction.search (trial S)

def run (S : Code N p y Y D a b H GR GA C) (invAlg invRaw : ℕ)
    (bits : SearchTape N D GR GA C invRaw) (initial : H) : H×Outcome N Word :=
  search S (MainInternalFreshTape.toList (rawFromInverse invRaw N) bits)
    (algebraicCap N invAlg) (candidateCap N) initial

theorem searchFlag (S : Code N p y Y D a b H GR GA C) :
    ∀(blocks : List (RankBlock D GR GA C)) (aCap cCap : ℕ) (initial : H),
      (search S blocks aCap cCap initial).2.failedFlag =
        aborts (observe N D ∅ (call S)) (fun h u=>(trial S h u).next) blocks aCap cCap initial := by
  intro blocks
  induction blocks with
  | nil => intro aCap cCap h; rfl
  | cons u us ih =>
    intro aCap cCap h
    cases aCap with
    | zero => rfl
    | succ aCap =>
      cases cCap with
      | zero => rfl
      | succ cCap =>
        have mark := (trialView S h u).symm
        cases win : (observe N D ∅ (call S) h u).win
        · simp only [search,FifthRecursiveSourceTransaction.search,aborts,trialFlag,win,
            Bool.not_false,if_true,if_false]
          rw [show (observe N D ∅ (call S) h u).invocationMark =
            (decide (∃d,(trial S h u).attempt.globalDivisor=some d ∧ 1<d ∧ d<N ∧ d∣N) ||
              (trial S h u).attempt.invoked) from by
                dsimp only [observe,Trial.invocationMark]; rw [mark]]
          rw [show (observe N D ∅ (call S) h u).candidateMark =
            (decide (∃d,(trial S h u).attempt.globalDivisor=some d ∧ 1<d ∧ d<N ∧ d∣N) ||
              (trial S h u).attempt.verified) from by
                dsimp only [observe,Trial.candidateMark]; rw [mark]]
          exact ih _ _ _
        · simp only [search,FifthRecursiveSourceTransaction.search,aborts,trialFlag,win,
            Bool.not_true,Bool.false_eq_true,if_true,if_false]

#print axioms trialView
#print axioms trialFlag
#print axioms searchFlag

end RoutedSourceTransaction
