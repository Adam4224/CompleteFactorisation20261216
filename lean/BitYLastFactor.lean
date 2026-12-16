module

public import BitYSparseCapture

@[expose] public section

/-! Size bounds from the real private controller, before any
public validation. A candidate may equal the modulus, so use ≤. -/
namespace BitYLast
open FairStoppedSuffix FairCursorLaw
open KalaiClassLaw KalaiCompositeRow PrivateCanonicalProduct PrivateChronological PrivateChronologicalLinear
open MainPrivateScreenScan MainPrivateStoppedDriver
open BitPrivateDirectDriver (Screen use)
open BitPrivateCapture (body run)
open ReachedPublicCursor (Private)
open MainPrivateStoppedDriver (keep)
set_option maxHeartbeats 2200000
set_option maxRecDepth 19000

variable {N : ℕ}
def Bounded (b fuel : ℕ) : Private N → Prop
  | .factor d _ => d ≤ N
  | .exhausted _ => True
  | .returned _ _ _ xs => xs.length≤fuel ∧ ∀ x∈xs,x.1<b+fuel

theorem extend {b fuel : ℕ} (f : ℕ → Option PrivateWordProduct.Records) (row : Row N)
    {out : Private N} (ok : Bounded (b+1) fuel out) :
    Bounded b (fuel+1) (prepend b f row out) := by
  cases out with
  | factor | exhausted => exact ok
  | returned obs kept result xs =>
    simp only [Bounded,prepend,List.length_cons,List.forall_mem_cons] at ok ⊢
    exact ⟨by omega,by omega,fun x h => (ok.2 x h).trans_le (by omega)⟩

variable [NeZero N]
theorem from_guard {d a : ℕ} (hit : PrivateChronological.guard N a=some d) : d ≤ N := by
  simp only [PrivateChronological.guard] at hit
  split at hit
  · contradiction
  · obtain rfl := Option.some.inj hit
    exact Nat.gcd_le_right _ (NeZero.pos _)

theorem from_step {d : ℕ} {I T : PairCode} (hit : step N I T=.factor d) : d≤N := by
  unfold step stepCore at hit
  cases e : PrivateChronological.guard N T.a with
  | some r => rw [e] at hit; cases hit; exact from_guard e
  | none =>
    rw [e] at hit
    dsimp only at hit
    split at hit
    · rename_i h
      cases hit
      exact from_guard h
    · contradiction

variable (draw : Cursor (Option (Reduced N))) (screen : Screen N) (caps : Caps)

theorem body_bound {α : Type} (P : Option α→Prop) (empty : P none) (I : PairCode)
    (fuel b : ℕ) (used : Counts) (finish : Private N → Cursor (Option α)) (bits : List Bool)
    (post : ∀ out,Bounded b fuel out → ∀ rest,P (finish out rest).1) :
    P (body draw screen caps I fuel b used finish bits).1 := by
  induction fuel generalizing b used finish bits with
  | zero =>
    rw [BitPrivateCapture.body]
    split <;> apply post <;> simp [Bounded]
  | succ fuel ih =>
    rw [BitPrivateCapture.body]
    split
    · apply post; simp [Bounded]
    dsimp only
    obtain ⟨value,tail⟩ := draw bits
    cases value with
    | none => exact empty
    | some t =>
      dsimp only
      cases e : step N I (.ofAccepted t) with
      | factor d => apply post; exact from_step e
      | accepted row =>
        simp only [use]
        rcases screen b used row.endpoint.a tail with _|⟨reply,spare⟩
        · exact empty
        cases reply with
        | halted reason =>
          dsimp only
          apply post
          simp [Bounded,keep,prepend]
        | discarded c =>
          dsimp only
          apply ih _ c _ spare
          exact fun _ ok => post _ (extend _ _ ok)
        | retained c rs =>
          dsimp only
          apply ih _ c _ spare
          exact fun _ ok => post _ (extend _ _ ok)

theorem bounded (fuel : ℕ) (bits : List Bool) :
    ∀ pair, (BitPrivateCapture.run draw screen caps fuel bits).1=some pair → Bounded 0 fuel pair.2 := by
  unfold BitPrivateCapture.run
  obtain ⟨value,tail⟩ := draw bits
  cases value with
  | none => simp
  | some t =>
    dsimp only
    cases e : PrivateChronological.guard N (PairCode.ofAccepted t).a with
    | some d =>
      intro pair eq
      cases Option.some.inj eq
      exact from_guard e
    | none =>
      apply body_bound draw screen caps
        (fun v : Option (BitPrivateCapture.Captured N)=>∀ pair,v=some pair→Bounded 0 fuel pair.2)
        (by simp)
      intro out ok rest pair eq
      cases Option.some.inj eq
      exact ok

end BitYLast
#print axioms BitYLast.bounded
