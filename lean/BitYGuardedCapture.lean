module

public import BitYCertifiedScreen

@[expose] public section

/-! Evaluate the fallback slot loop only after the shared coefficient
has failed to yield a factor. Both alternatives are closures. -/
namespace BitYGuarded
open FairCursorLaw KalaiClassLaw PrivateCanonicalProduct PrivateChronological
open MainPrivateScreenScan BitPrivateCapture
open BitPrivateDirectDriver (Screen)
set_option maxRecDepth 18000
set_option maxHeartbeats 40000000

open FairStoppedSuffix FairCursorLaw
open KalaiClassLaw KalaiCompositeRow PrivateCanonicalProduct PrivateChronological PrivateChronologicalLinear
open MainPrivateScreenScan MainPrivateStoppedDriver
open BitPrivateDirectDriver (Screen use)
open ReachedVerifiedFactorOutput (Factor)
open MainPrivateStoppedDriver (keep)

/-- Make the exhausted-fuel case return a closure before it calls the
chronology continuation. An eager case split can then discard the base
value without replaying the previously retained rows. -/
def delayed {N : ℕ} [NeZero N] {α : Type} (draw : Cursor (Option (Reduced N))) (screen : Screen N)
    (caps : Caps) (I : PairCode) : ℕ → ℕ → Counts → (ReachedPublicCursor.Private N → Cursor (Option α)) → Cursor (Option α)
  | 0, _, used, finish =>
    fun bits => if caps.rows ≤ used.rows then finish (.returned [] [] .rows []) bits
      else finish (.returned [] [] (.exhaustion .raw) []) bits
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
          | .discarded c | .retained c _ => delayed draw screen caps I fuel (b+1) c more
          | .halted reason => more (.returned [] [] reason [])) request.2

theorem delayed_eq {N : ℕ} [NeZero N] {α : Type} (draw : Cursor (Option (Reduced N))) (screen : Screen N)
    (caps : Caps) (I : PairCode) (fuel b : ℕ) (used : Counts) (finish : ReachedPublicCursor.Private N → Cursor (Option α)) :
    delayed draw screen caps I fuel b used finish = BitPrivateCapture.body draw screen caps I fuel b used finish := by
  induction fuel generalizing b used finish with
  | zero =>
    funext tape
    rw [delayed,BitPrivateCapture.body]
    split <;> rfl
  | succ fuel ih =>
    funext tape
    rw [delayed,BitPrivateCapture.body]
    by_cases full : caps.rows≤used.rows
    · rw [ite_eq_left full,ite_eq_left full]
    · rw [ite_eq_right full,ite_eq_right full]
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

def run {N : ℕ} [NeZero N] (draw : Cursor (Option (Reduced N))) (screen : Screen N)
    (caps : Caps) (fuel : ℕ) : Cursor (Option (Captured N)) := fun tape =>
  let request := draw tape
  match request.1 with
  | none => (none,request.2)
  | some t =>
    let I := PairCode.ofAccepted t
    Option.rec (motive:=fun _ => Unit → Option (Captured N) × List Bool)
      (fun _ => delayed draw screen caps I fuel 0 zeroCounts
        (fun out tail => (some (I.a,out),tail)) request.2)
      (fun d _ => (some (I.a,.factor d []),request.2)) (guard N I.a) ()

theorem same : @run = @BitPrivateCapture.run := by
  funext N nz draw screen caps fuel tape
  unfold run BitPrivateCapture.run
  dsimp only
  cases (draw tape).1 with
  | none => rfl
  | some t =>
    dsimp only
    simp only [delayed_eq]
    cases PrivateChronological.guard N (PairCode.ofAccepted t).a <;> rfl
end BitYGuarded

set_option maxRecDepth 18000
set_option maxHeartbeats 40000000
run_meta do YCompile.certify [``BitYGuarded.run]
#print axioms YPrograms.correct.BitYGuarded.run
#print axioms BitYGuarded.same
