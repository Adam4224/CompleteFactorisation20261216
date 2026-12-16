module

public import MainInternalCompletedGates

@[expose] public section

/-! Astra 6.2. The bounded request commits a word only after its child
loop has completed. A failed attempt goes back to its parent counters,
with all charges already made. -/
noncomputable section
namespace MainInternalRequestLoop
open Finset FifthPrintedStoppedSource MainInternalChildLoop
open FifthPrintedGateWiring (Report)
open FifthOwnRawSearch (ranks rankHit)
open scoped Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 14000

/-- Keep the actual point and both verified lists; internal normalization
puts the active parent back into the full algebraic norm list. -/
structure Atom where
  parent : ℕ
  point : Point
  rational : SmallPart.Factors
  algebraic : SmallPart.Factors

abbrev Word := List Atom

def commit (N p : ℕ) (v : Point) (rat alg : Report) : Outcome N (List Word)→Outcome N Word
  | .failed => .failed
  | .factor d proper => .factor d proper
  | .row words => .row (⟨p,v,rat.factors,(p,1)::alg.factors⟩::words.flatten)

@[simp] theorem commitFlag (N p : ℕ) (v : Point) (rat alg : Report) (out : Outcome N (List Word)) :
    (commit N p v rat alg out).failedFlag=out.failedFlag := by cases out <;> rfl

def execute {N : ℕ} {H G : Type*} (D : Finset Point)
    (call : H→Block D G→Attempt) (afterLocal : H→Block D G→H)
    (complete : H→Point→G→H×Outcome N Word) (h : H) (u : Block D G) : H×Outcome N Word :=
  let a := call h u
  if proper : ∃ d, a.globalDivisor=some d ∧ 1<d ∧ d<N ∧ d∣N then
    (afterLocal h u,.factor (Classical.choose proper) (Classical.choose_spec proper).2)
  else if a.verified then
    (ranks D u.1).elim (afterLocal h u,.failed) (fun v=>complete h v u.2)
  else (afterLocal h u,.failed)

theorem executeFlag {N : ℕ} {H GR GA : Type*} (D : Finset Point) (y Y : ℕ) (a b : Point→ℕ)
    (rat : H→Point→GR→Report) (alg : H→Point→GR→GA→Report)
    (afterLocal : H→Block D (GR×GA)→H) (complete : H→Point→(GR×GA)→H×Outcome N Word)
    (h : H) (u : Block D (GR×GA)) :
    let finished:=fun k v g j=>!(complete k v (g,j)).2.failedFlag
    let call:=MainRoutedGate.rankCall D N y Y a b rat alg finished
    (execute D call afterLocal complete h u).2.failedFlag=!(observe N D ∅ call h u).win := by
  intro finished call
  by_cases factor : ∃d,(call h u).globalDivisor=some d ∧ 1<d ∧ d<N ∧ d∣N
  · simp [execute,factor,observe,Trial.win,Outcome.failedFlag]
  cases verified : (call h u).verified
  · simp [execute,factor,verified,observe,Trial.win,Outcome.failedFlag]
  · cases decoded : ranks D u.1 with
    | none =>
      have never : (call h u).verified=false := by simp [call,MainRoutedGate.rankCall,decoded,FifthPrintedGateWiring.reject]
      simp [never] at verified
    | some v =>
      have checked := MainRoutedGate.rankVerified D N y Y a b rat alg finished h u v decoded verified
      simp only [execute,factor,dif_neg,verified,if_true,decoded,Option.elim]
      have h0 : (u.1∈rankHit D ∅)=False := by simp [rankHit]
      simp [observe,Trial.win,factor,verified,h0]
      rw [show (call h u).completedRow=finished h v u.2.1 u.2.2 from checked.2.2]
      simp [finished,Prod.eta]

def search {N : ℕ} {H U : Type*} (trial : H→U→Trial) (runTrial : H→U→H×Outcome N Word) :
    List U→ℕ→ℕ→H→H×Outcome N Word
  | [], _, _, h => (h,.failed)
  | _::_, 0, _, h => (h,.failed)
  | _::_, _+1, 0, h => (h,.failed)
  | u::us, a+1, c+1, h =>
    let result := runTrial h u
    if result.2.failedFlag then search trial runTrial us
      (a+1-CommonField.flag (trial h u).invocationMark)
      (c+1-CommonField.flag (trial h u).candidateMark) result.1 else result

theorem searchFlag {N : ℕ} {H U : Type*} (trial : H→U→Trial) (runTrial : H→U→H×Outcome N Word)
    (exactTrial : ∀h u,(runTrial h u).2.failedFlag=!(trial h u).win) :
    ∀(us : List U) (a c : ℕ) (initial : H),
      (search trial runTrial us a c initial).2.failedFlag=
        aborts trial (fun h u=>(runTrial h u).1) us a c initial := by
  intro us
  induction us with
  | nil => intro a c h; rfl
  | cons u us ih =>
    intro a c h
    cases a with
    | zero => rfl
    | succ a =>
      cases c with
      | zero => rfl
      | succ c =>
        cases hit : (trial h u).win
        · simp only [search,aborts,hit,exactTrial,Bool.not_false,Bool.false_eq_true,if_true,if_false]
          exact ih _ _ _
        · simp only [search,aborts,hit,exactTrial,Bool.not_true,Bool.false_eq_true,if_true,if_false]

end MainInternalRequestLoop
#print axioms MainInternalRequestLoop.executeFlag
#print axioms MainInternalRequestLoop.searchFlag
