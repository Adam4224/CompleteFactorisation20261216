module

public import BitPrivateInitializedSlot
public import ReachedVerifiedFactorOutput
public import Batteries.Tactic.OpenPrivate

@[expose] public section

/-! The chronological private loop calls the next class and the next
screen on the current suffix. It never constructs the ask/flip tree. -/
namespace BitPrivateDirectDriver

open FairStoppedSuffix FairStoppedSuffix.Reader FairCursorLaw
open KalaiClassLaw KalaiCompositeRow PrivateCanonicalProduct PrivateChronological PrivateChronologicalLinear
open MainPrivateScreenScan MainPrivateStoppedDriver PrivateWordProduct
open ReachedVerifiedFactorOutput (Factor OutputPlan publicRead terminal)
open MainPrivateStoppedDriver (keep)
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000

abbrev Screen (N : ℕ) := ℕ → Counts → ℕ → SmallFactorStreamedTrials.Input (SlotReply N Records)
abbrev Deliver (N : ℕ) := ReachedPublicCursor.Private N → Cursor (Option (Factor N))

def use {α β : Type*} (read : SmallFactorStreamedTrials.Input α) (next : α → Cursor (Option β)) :
    Cursor (Option β) := fun bits =>
  match read bits with
  | none => (none,[])
  | some (x,rest) => next x rest

theorem use_read {α β γ : Type} {n : ℕ} (draw : Cursor (Option α))
    (r : Reader β) (tail : β → OutputPlan α (Option γ) n) :
    use r.read (fun x => OutputPlan.run none draw (tail x)) =
      OutputPlan.run none draw (publicRead r tail) := by
  funext bits
  induction r generalizing bits with
  | done v => rfl
  | draw l r hl hr =>
    cases bits with
    | nil => rfl
    | cons b bs =>
      cases b with
      | false => exact hl bs
      | true => exact hr bs

def body {N : ℕ} [NeZero N] (draw : Cursor (Option (Reduced N))) (screen : Screen N) (caps : Caps) (I : PairCode) :
    ℕ → ℕ → Counts → Deliver N → Cursor (Option (Factor N))
  | 0, _, used, finish =>
    if caps.rows ≤ used.rows then finish (.returned [] [] .rows [])
    else finish (.returned [] [] (.exhaustion .raw) [])
  | fuel+1, b, used, finish =>
    if caps.rows ≤ used.rows then finish (.returned [] [] .rows [])
    else fun bits =>
      let request := draw bits
      match request.1 with
      | none => (none,request.2)
      | some t =>
        match step N I (.ofAccepted t) with
        | .factor d => finish (.factor d [b]) request.2
        | .accepted row => use (screen b used row.endpoint.a) (fun reply =>
          let more := fun out => finish (prepend b (fun _ => keep reply) row out)
          match reply with
          | .discarded c | .retained c _ => body draw screen caps I fuel (b+1) c more
          | .halted reason => more (.returned [] [] reason [])) request.2

theorem body_eq {N : ℕ} [NeZero N] (draw : Cursor (Option (Reduced N)))
    (screen : Screen N) (ref : ReachedPrivatePlan.Screen N)
    (screenEq : ∀ b used a, screen b used a = (ref b used a).read)
    (caps : Caps) (I : PairCode) (fuel b : ℕ) (used : Counts) (finish : Deliver N)
    (old : ReachedPublicCursor.Private N → Reader (Option (Factor N)))
    (finishEq : ∀ out, finish out = use (old out).read pureValue) :
    body draw screen caps I fuel b used finish = OutputPlan.run none draw
      (ReachedVerifiedFactorOutput.body ref caps I fuel b used old) := by
  induction fuel generalizing b used finish old with
  | zero =>
    by_cases full : caps.rows ≤ used.rows
    · rw [body, ReachedVerifiedFactorOutput.body, if_pos full, if_pos full, finishEq, terminal, ←use_read]
      rfl
    · rw [body, ReachedVerifiedFactorOutput.body, if_neg full, if_neg full, finishEq, terminal, ←use_read]
      rfl
  | succ fuel ih =>
    by_cases full : caps.rows ≤ used.rows
    · rw [body, ReachedVerifiedFactorOutput.body, if_pos full, if_pos full, finishEq, terminal, ←use_read]
      rfl
    · rw [body, ReachedVerifiedFactorOutput.body, if_neg full, if_neg full]
      funext bits
      rcases hd : draw bits with ⟨drawn,tail⟩
      cases drawn with
      | none => simp only [hd, OutputPlan.run, chain, Option.elim, pureValue]
      | some t =>
        simp only [hd, OutputPlan.run, chain, Option.elim]
        cases hit : step N I (.ofAccepted t) with
        | factor d => simp only [finishEq, terminal, ←use_read]; rfl
        | accepted row =>
          simp only [hit, screenEq, ←use_read]
          apply congrFun (congrArg (use (ref b used row.endpoint.a).read) ?_) tail
          funext reply
          cases reply with
          | discarded c => exact ih _ c _ _ (fun x => finishEq _)
          | retained c rows => exact ih _ c _ _ (fun x => finishEq _)
          | halted reason => simp only [finishEq, terminal, ←use_read]; rfl

end BitPrivateDirectDriver

set_option linter.hashCommand false in
#print axioms BitPrivateDirectDriver.body_eq
