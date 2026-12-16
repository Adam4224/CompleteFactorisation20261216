module

public import LateInternalFrameCounters

@[expose] public section

/-! Astra 6.2. Descendant charges belong to the actual attempted path,
including paths whose candidate is later discarded. The loop never
charges unreachable suffix children or unreachable frame blocks. -/
noncomputable section
namespace LateInternalReachedWork

open FifthWindowCase FifthIncoming
open FifthIncomingNormalization (M y)
open NativeLateMainSchedule LateInternalGeometry
open FifthPrintedStoppedSource (Point Block)
open FifthOwnRawSearch (ranks)
open MainInternalChildLoop (Outcome ordered Tape)
open MainInternalRequestLoop (Word)
open MainInternalRecursiveExecution (Recognizers)
open AuxiliaryExecutedCounters (Calls charge counted)
open LateInternalRanked (domain LocalBlock)
open LateInternalStopped (childrenRoom rawCount algCount candCount)
open scoped Classical
set_option maxHeartbeats 8500000
set_option maxRecDepth 25000
universe u

def children {N : ℕ} {H C : Type u} (go : H→ℕ→C→H×Outcome N Word) (work : H→ℕ→C→ℕ) :
    (m : ℕ)→List ℕ→Tape C m→H→ℕ
  | _,[],_,_ => 0
  | 0,_::_,_,_ => 0
  | m+1,q::qs,(b,bs),h =>
    let result := go h q b
    work h q b + match result.2 with
    | .row _ => children go work m qs bs result.1
    | .failed | .factor _ _ => 0

theorem childrenBound {N : ℕ} {H C : Type u} (go : H→ℕ→C→H×Outcome N Word)
    (work : H→ℕ→C→ℕ) (bound : ℕ) (limited : ∀h q bits,work h q bits≤bound) :
    ∀m qs (bits : Tape C m) h,children go work m qs bits h≤m*bound := by
  intro m
  induction m with
  | zero =>
    intro qs bits h
    cases qs <;> simp only [children,Nat.zero_mul,Nat.le_refl]
  | succ m ih =>
    intro qs bits h
    cases qs with
    | nil => exact Nat.zero_le _
    | cons q qs =>
      obtain ⟨u,us⟩ := bits
      have cap := limited h q u
      have sub := ih qs us (go h q u).1
      cases got : (go h q u).2 <;> simp only [children,got,Nat.succ_mul,Nat.add_zero]
      · exact cap.trans (Nat.le_add_left _ _)
      · exact (Nat.add_le_add cap sub).trans_eq (Nat.add_comm _ _)
      · exact cap.trans (Nat.le_add_left _ _)

def trialWork {N n Q r : ℕ} {F : FieldIncidences.Form (n+2)} {H GR GA C : Type u}
    (k e p : ℕ) (s : ZMod p) (R : Recognizers N n Q r F H GR GA) (bad : ℤ)
    (go : H→(q : ℕ)→ZMod q→C→H×Outcome N Word) (work : H→(q : ℕ)→ZMod q→C→ℕ)
    (h : H) (b : LocalBlock k N e Q r p s GR GA C) : ℕ :=
  if (LateInternalActualTrial.trial k e p s R bad go h b).attempt.verified then
    (ranks (domain k N e Q r p s) b.1).elim 0 fun v=>
      let alg := (R.algebraic e p h v b.2.1 b.2.2.1).report (2^cut k N e)
      let start := R.enter e p h v b.2.1 b.2.2.1
      children (fun z q c=>go z q (FifthSourceIncidence.pointSlope q v) c)
        (fun z q c=>work z q (FifthSourceIncidence.pointSlope q v) c)
        (childrenRoom N) (ordered (2^lower k N) bad alg.factors) b.2.2.2 start
  else 0

theorem trialBound {N n Q r : ℕ} {F : FieldIncidences.Form (n+2)} {H GR GA C : Type u}
    (k e p : ℕ) (s : ZMod p) (R : Recognizers N n Q r F H GR GA) (bad : ℤ)
    (go : H→(q : ℕ)→ZMod q→C→H×Outcome N Word) (work : H→(q : ℕ)→ZMod q→C→ℕ)
    (bound : ℕ) (limited : ∀h q s c,work h q s c≤bound)
    (h : H) (b : LocalBlock k N e Q r p s GR GA C) :
    trialWork k e p s R bad go work h b≤childrenRoom N*bound*
      (charge (LateInternalActualTrial.trial k e p s R bad go h b)).candidates := by
  let out := LateInternalActualTrial.trial k e p s R bad go h b
  by_cases yes : out.attempt.verified=true
  · have one : (charge out).candidates=1 := by
      simp only [charge,yes,Bool.or_true]
      rfl
    change trialWork k e p s R bad go work h b≤childrenRoom N*bound*(charge out).candidates
    rw [one,Nat.mul_one]
    unfold trialWork
    rw [show LateInternalActualTrial.trial k e p s R bad go h b=out from rfl,if_pos yes]
    cases ranks (domain k N e Q r p s) b.1 with
    | none => exact Nat.zero_le _
    | some v =>
      apply childrenBound
      intro z q c
      exact limited z q _ c
  · unfold trialWork
    rw [show LateInternalActualTrial.trial k e p s R bad go h b=out from rfl,if_neg yes]
    exact Nat.zero_le _

def frameWork {N n Q r : ℕ} {F : FieldIncidences.Form (n+2)} {H GR GA C : Type u}
    (g : Calls→ℕ) (k e p : ℕ) (s : ZMod p) (R : Recognizers N n Q r F H GR GA) (bad : ℤ)
    (go : H→(q : ℕ)→ZMod q→C→H×Outcome N Word) (work : H→(q : ℕ)→ZMod q→C→ℕ)
    (bits : Tape (LocalBlock k N e Q r p s GR GA C) (rawCount k N e)) (h : H) : ℕ :=
  g (LateInternalFrameCounters.metered k e p s R bad go bits h).1 +
    AuxiliaryExecutionWork.sumReached (LateInternalActualTrial.trial k e p s R bad go)
      (trialWork k e p s R bad go work) (MainInternalFreshTape.toList (rawCount k N e) bits)
      (algCount k N e) (candCount N) h

def branches (N : ℕ) := childrenRoom N*candCount N

theorem frameBound {N n Q r : ℕ} {F : FieldIncidences.Form (n+2)} {H GR GA C : Type u}
    (g : Calls→ℕ) (k e p : ℕ) (s : ZMod p) (R : Recognizers N n Q r F H GR GA) (bad : ℤ)
    (go : H→(q : ℕ)→ZMod q→C→H×Outcome N Word) (work : H→(q : ℕ)→ZMod q→C→ℕ)
    (own bound : ℕ) (localPrice : ∀u : Calls,u.raw≤rawCount k N e→u.algebraic≤algCount k N e→u.candidates≤candCount N → g u≤own)
    (limited : ∀h q s c,work h q s c≤bound)
    (bits : Tape (LocalBlock k N e Q r p s GR GA C) (rawCount k N e)) (h : H) :
    frameWork g k e p s R bad go work bits h≤own+branches N*bound := by
  obtain ⟨_,raw,alg,cand⟩ := LateInternalFrameCounters.exact k e p s R bad go bits h
  have part := localPrice _ raw alg cand
  have via := AuxiliaryExecutionWork.sumReachedBound (LateInternalActualTrial.trial k e p s R bad go)
    (trialWork k e p s R bad go work) (childrenRoom N*bound)
    (trialBound k e p s R bad go work bound limited) (MainInternalFreshTape.toList (rawCount k N e) bits)
    (algCount k N e) (candCount N) h
  have chargeBound : (childrenRoom N*bound)*(LateInternalFrameCounters.metered k e p s R bad go bits h).1.candidates≤
      branches N*bound := calc
    _ ≤ (childrenRoom N*bound)*candCount N := Nat.mul_le_mul_left _ cand
    _ = _ := by unfold branches;ac_rfl
  exact Nat.add_le_add part (via.trans chargeBound)

end LateInternalReachedWork
