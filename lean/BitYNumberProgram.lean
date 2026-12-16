module

public import BitYNumberQuery

@[expose] public section

noncomputable section
namespace BitYNumber
open BitXCode BitYFeasible BitYSeed
open BitPrivateNumberSchedule (baseBits baseRat high proposed step level width rational inverse)
open BitSeedSelection.IntegerSchedule (mainTime mainTop mainDegree mainHeight ceilSqrt)
open BitPrivateNumberSchedule (reserve interior)
set_option maxHeartbeats 800000
set_option maxRecDepth 18000
variable {S : Type} {e : S → T} {w n k d j : S → ℕ}
open FifthPrintedRawQuota (repeats theta delta internalLoss sourceLoss)
open LateInternalCounterQuotas (rawHi rawLo algHi algLo)
open FifthPrintedStoppedSource (rawFromInverse)
open BitPrivateNumberSchedule (frame schedule)

open BitXCode (index)
open BitYCost BitYSource
open BitYPre (indexed)
variable {a b N K : ℕ} {x y ρ : T}
def topBody := T.app (.lam (body topData.fast)) (.mk .outer .arg)
def levelBody := T.app (.lam (body entry_fast)) (.mk .outer .arg)
def topTree (k N : ℕ) := T.pair topBody (baseEnv k N)
def cursor (k N : ℕ) := T.pair levelBody (baseEnv k N)
def schedTree (k N : ℕ) := T.pair (num (schedule k N).terminal)
  (.pair (num (schedule k N).maxLabel) (.pair (cursor k N) .nil))
def topPrice (k N : ℕ) (i : Fin 5) := (unit k N+i.val+2)^exp topData.fast+10
def levelPrice (k N j : ℕ) := (unit k N+j+2)^exp entry_fast+10

theorem top_call (k N : ℕ) (i : Fin 5) :
    Call (topTree k N) (num i.val) (TopTree (trow ⟨k,N,i⟩)) (topPrice k N i) := by
  apply Call.body
  refine (Within.app Within.lam (Within.mk Within.outer Within.arg)
    (priced topData.fast ⟨k,N,i⟩ _)).mono ?_
  unfold topPrice
  dsimp only [topSize,Query.size]
  omega

theorem level_call (k N j : ℕ) :
    Call (cursor k N) (num j) (atTree ⟨k,N,j⟩) (levelPrice k N j) := by
  apply Call.body
  refine (Within.app Within.lam (Within.mk Within.outer Within.arg)
    (priced entry_fast ⟨k,N,j⟩ _)).mono ?_
  unfold levelPrice
  dsimp only [atSize,Query.size]
  omega

theorem top_repr (k N : ℕ) : RTable (BitPrivateNumberSchedule.top k N) (topTree k N) := by
  rintro i _ rfl
  exact ⟨_,(top_call k N i).value,Top_repr _⟩

theorem sched_repr (k N : ℕ) : RSchedule (schedule k N) (schedTree k N) := by
  have call : Arrow RN (fun _ => RLevel) (schedule k N).atLevel (cursor k N) := by
    rintro j _ rfl
    exact ⟨atTree ⟨k,N,j⟩,(level_call k N j).value,at_repr ⟨k,N,j⟩⟩
  exact ⟨rfl,rfl,call,trivial⟩

def capture := T.mk (index 1) .arg
def selectTop := T.mk (.literal topBody) capture
def start := T.app (.lam (body start_fast)) (.mk capture (.literal (num 0)))
def selectSchedule := T.mk start.fst (.mk start.snd (.mk (.mk (.literal levelBody) capture) (.literal .nil)))
def topCode := selectTop.lam.lam
def scheduleCode := selectSchedule.lam.lam
def openFee (k N : ℕ) := 2*(unit k N+2)^exp start_fast+100
def env (code : T) (k N : ℕ) (ρ : T) := T.pair (num N) (.pair code (.pair (num k) (.pair code.lam ρ)))

theorem top_body (k N : ℕ) (ρ : T) :
    Within selectTop (env selectTop k N ρ) (topTree k N) 9 :=
  .mk .literal (.mk (indexed 1 rfl) .arg)

theorem schedule_body (k N : ℕ) (ρ : T) :
    Within selectSchedule (env selectSchedule k N ρ) (schedTree k N) (openFee k N) := by
  have c : Within capture (env selectSchedule k N ρ) (baseEnv k N) 7 :=
    .mk (indexed 1 rfl) .arg
  have h := Within.app .lam (c.mk (Within.literal (y:=num 0)))
    (priced start_fast ⟨k,N,0⟩ _)
  refine (h.fst.mk (h.snd.mk (((Within.literal (y:=levelBody)).mk c).mk Within.literal))).mono ?_
  unfold openFee
  dsimp only [atSize,Query.size,Nat.add_zero]
  omega

abbrev TopRule := Arrow RN fun _ => Arrow RN fun _ => RTable
abbrev ScheduleRule := Arrow RN fun _ => Arrow RN fun _ => RSchedule

theorem top_rule (ρ : T) : Realizes TopRule BitPrivateNumberSchedule.top topCode ρ := by
  apply Realizes.lam
  rintro k _ rfl
  apply Realizes.lam
  rintro N _ rfl
  exact ⟨_,(top_body k N ρ).value,top_repr k N⟩

theorem schedule_rule (ρ : T) : Realizes ScheduleRule schedule scheduleCode ρ := by
  apply Realizes.lam
  rintro k _ rfl
  apply Realizes.lam
  rintro N _ rfl
  exact ⟨_,(schedule_body k N ρ).value,sched_repr k N⟩

end BitYNumber
#print axioms BitYNumber.top_rule
#print axioms BitYNumber.schedule_rule
