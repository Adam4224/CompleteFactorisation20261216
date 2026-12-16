module

public import Batteries.Tactic.OpenPrivate
public import BitPrivateDirectOutput

@[expose] public section

/-! Expose the actual private terminal once, with its shared coefficient,
retained chronology and unread suffix, before choosing a public clock. -/
namespace BitPrivateCapture

open FairStoppedSuffix FairCursorLaw
open KalaiClassLaw KalaiCompositeRow PrivateCanonicalProduct PrivateChronological PrivateChronologicalLinear
open MainPrivateScreenScan MainPrivateStoppedDriver
open BitPrivateDirectDriver (Screen use)
open ReachedVerifiedFactorOutput (Factor)
open MainPrivateStoppedDriver (keep)

set_option maxHeartbeats 2300000
set_option maxRecDepth 11000

abbrev Captured (N : ℕ) := ℕ × ReachedPublicCursor.Private N

def forward {α β : Type*} (take : α → Cursor (Option β)) (r : Option α × List Bool) : Option β × List Bool :=
  match r.1 with
  | none => (none,r.2)
  | some a => take a r.2

def body {N : ℕ} [NeZero N] {α : Type} (draw : Cursor (Option (Reduced N))) (screen : Screen N)
    (caps : Caps) (I : PairCode) : ℕ → ℕ → Counts → (ReachedPublicCursor.Private N → Cursor (Option α)) → Cursor (Option α)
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

theorem body_specialize {N : ℕ} [NeZero N] (draw : Cursor (Option (Reduced N))) (screen : Screen N)
    (caps : Caps) (I : PairCode) (fuel b : ℕ) (used : Counts) (finish : BitPrivateDirectDriver.Deliver N) :
    body draw screen caps I fuel b used finish = BitPrivateDirectDriver.body draw screen caps I fuel b used finish := by
  induction fuel generalizing b used finish with
  | zero => rfl
  | succ fuel ih =>
    funext tape
    rw [body,BitPrivateDirectDriver.body]
    by_cases full : caps.rows≤used.rows
    · rw [if_pos full,if_pos full]
    · rw [if_neg full,if_neg full]
      obtain ⟨value,tail⟩ := draw tape
      cases value with
      | none => rfl
      | some t =>
        dsimp only
        cases step N I (.ofAccepted t) with
        | factor d => rfl
        | accepted row =>
          apply congrFun (congrArg (use (screen b used row.endpoint.a)) ?_) tail
          funext reply
          cases reply with
          | discarded c => exact ih _ _ _
          | retained c w => exact ih _ _ _
          | halted why => rfl

theorem body_forward {N : ℕ} [NeZero N] {α β : Type} (draw : Cursor (Option (Reduced N))) (screen : Screen N)
    (caps : Caps) (I : PairCode) (fuel b : ℕ) (used : Counts)
    (finish : ReachedPublicCursor.Private N → Cursor (Option α)) (take : α → Cursor (Option β)) (tape : List Bool) :
    forward take (body draw screen caps I fuel b used finish tape) =
      body draw screen caps I fuel b used (fun out rest => forward take (finish out rest)) tape := by
  induction fuel generalizing b used finish tape with
  | zero =>
    by_cases full : caps.rows≤used.rows <;> simp only [body,if_pos,if_neg,full,not_false_eq_true]
  | succ fuel ih =>
    rw [body,body]
    by_cases full : caps.rows≤used.rows
    · rw [if_pos full,if_pos full]
    · rw [if_neg full,if_neg full]
      obtain ⟨value,tail⟩ := draw tape
      cases value with
      | none => rfl
      | some t =>
        dsimp only
        cases step N I (.ofAccepted t) with
        | factor d => rfl
        | accepted row =>
          dsimp only
          unfold use
          cases screen b used row.endpoint.a tail with
          | none => rfl
          | some found =>
            obtain ⟨reply,spare⟩ := found
            cases reply with
            | discarded c => exact ih _ _ _ _
            | retained c w => exact ih _ _ _ _
            | halted why => rfl

def run {N : ℕ} [NeZero N] (draw : Cursor (Option (Reduced N))) (screen : Screen N) (caps : Caps) (fuel : ℕ) :
    Cursor (Option (Captured N)) := fun tape =>
  let request := draw tape
  match request.1 with
  | none => (none,request.2)
  | some t =>
    let I := PairCode.ofAccepted t
    match guard N I.a with
    | some d => (some (I.a,.factor d []),request.2)
    | none => body draw screen caps I fuel 0 zeroCounts (fun out tail => (some (I.a,out),tail)) request.2

theorem execute_forward {N : ℕ} [NeZero N] (draw : Cursor (Option (Reduced N))) (screen : Screen N)
    (caps : Caps) (fuel : ℕ) (deliver : ℕ → BitPrivateDirectDriver.Deliver N) (tape : List Bool) :
    forward (fun x => deliver x.1 x.2) (run draw screen caps fuel tape) =
      BitPrivateDirectOutput.execute draw screen caps fuel deliver tape := by
  unfold run BitPrivateDirectOutput.execute
  obtain ⟨value,tail⟩ := draw tape
  cases value with
  | none => rfl
  | some t =>
    dsimp only
    cases guard N (PairCode.ofAccepted t).a with
    | some d => rfl
    | none =>
      rw [body_forward,body_specialize]
      rfl

end BitPrivateCapture

set_option linter.hashCommand false in
#print axioms BitPrivateCapture.execute_forward
