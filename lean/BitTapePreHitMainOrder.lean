module

public import BitYBackendScalars

@[expose] public section

/-! The private capture supplies the strict chronological order required
by the physical selection tapes, including any nonzero starting slot. -/
namespace BitTape.PreHit.Main
open FairStoppedSuffix FairCursorLaw
open KalaiClassLaw KalaiCompositeRow PrivateCanonicalProduct PrivateChronological PrivateChronologicalLinear
open MainPrivateScreenScan MainPrivateStoppedDriver
open BitPrivateDirectDriver (Screen use)
open BitPrivateCapture (body run)
open ReachedPublicCursor (Private)
open PrivateWordProduct (Records)
set_option maxHeartbeats 400000
set_option maxRecDepth 17000
set_option autoImplicit false

variable {N : ℕ}

def Ordered (b : ℕ) : Private N → Prop
  | .returned _ _ _ xs => (xs.map Prod.fst).Pairwise (·<·) ∧ (∀ i ∈ xs.map Prod.fst, b ≤ i)
  | _ => True

theorem ordered_cons (b : ℕ) (row : Row N) (out : Private N) (keep : ℕ→Option Records)
    (h : Ordered (b+1) out) : Ordered b (prepend b keep row out) := by
  cases out with
  | factor | exhausted => trivial
  | returned obs kept result scalars =>
    simp only [Ordered,prepend,List.map_cons,List.pairwise_cons,List.forall_mem_cons] at h ⊢
    exact ⟨⟨h.2,h.1⟩,le_rfl,fun i hi=>Nat.le_of_lt (h.2 i hi)⟩

variable [NeZero N] (draw : Cursor (Option (Reduced N))) (screen : Screen N) (caps : Caps)

theorem body_order {α : Type} (P : Option α→Prop) (empty : P none) (I : PairCode)
    (fuel b : ℕ) (used : Counts) (finish : Private N → Cursor (Option α)) (bits : List Bool)
    (post : ∀ out,Ordered b out → ∀ rest,P (finish out rest).1) :
    P (body draw screen caps I fuel b used finish bits).1 := by
  induction fuel generalizing b used finish bits with
  | zero =>
    rw [BitPrivateCapture.body]
    split <;> apply post <;> simp [Ordered]
  | succ fuel ih =>
    rw [BitPrivateCapture.body]
    split
    · apply post; simp [Ordered]
    dsimp only
    obtain ⟨value,tail⟩ := draw bits
    cases value with
    | none => exact empty
    | some t =>
      dsimp only
      cases step N I (.ofAccepted t) with
      | factor d => apply post; trivial
      | accepted row =>
        simp only [use]
        rcases e : screen b used row.endpoint.a tail with _|⟨reply,spare⟩
        · exact empty
        cases reply with
        | halted reason =>
          dsimp only
          apply post
          apply ordered_cons
          simp [Ordered]
        | discarded c | retained c _ =>
          dsimp only
          apply ih _ c _ spare
          intro out ok
          exact post _ (ordered_cons _ _ _ _ ok)

theorem run_order (fuel : ℕ) (bits : List Bool) :
    ∀ pair, (BitPrivateCapture.run draw screen caps fuel bits).1=some pair → Ordered 0 pair.2 := by
  unfold BitPrivateCapture.run
  obtain ⟨value,tail⟩ := draw bits
  cases value with
  | none => simp
  | some t =>
    dsimp only
    cases PrivateChronological.guard N (PairCode.ofAccepted t).a with
    | some d => simp [Ordered]
    | none =>
      apply body_order draw screen caps
        (fun v : Option (BitPrivateCapture.Captured N)=>∀ pair,v=some pair→Ordered 0 pair.2)
        (by simp) _ _ _ _ _ _
      intro out ok rest pair eq
      cases Option.some.inj eq
      exact ok

end BitTape.PreHit.Main
#print axioms BitTape.PreHit.Main.run_order
