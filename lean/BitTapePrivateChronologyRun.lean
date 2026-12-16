module

public import BitTapePrivateEndpoint
public import BitTapePreHitMainOrder

@[expose] public section

/-! Keep the endpoint class and slot range on every returned arm of the
original private cursor. An early halt still counts its accepted slot. -/
namespace BitTape.Private.Chronology
open FairStoppedSuffix FairCursorLaw
open KalaiClassLaw (Reduced)
open PrivateCanonicalProduct (PairCode)
open PrivateChronologicalLinear (prepend)
open MainPrivateScreenScan MainPrivateStoppedDriver
open BitPrivateDirectDriver (Screen use)
open BitPrivateCapture (body)
open PrivateWordProduct (Records)
set_option maxRecDepth 12000
set_option maxHeartbeats 700000
set_option autoImplicit false
variable {N : ℕ}

def Clean (b fuel : ℕ) : ReachedPublicCursor.Private N → Prop
  | .returned obs kept _ scalars =>
      obs.length≤fuel ∧ kept.length≤fuel ∧ scalars.length≤fuel ∧
      (∀ r∈obs,r.1 < b+fuel ∧ r.2.size≤N.size+3) ∧
      (∀ r∈kept,r.1 < b+fuel) ∧
      (∀ r∈scalars,r.1 < b+fuel ∧ ∃ J : Reduced N,r.2.endpoint=.ofAccepted J)
  | _ => True

theorem prepend_clean (b fuel : ℕ) (row : PrivateChronological.Row N)
    (out : ReachedPublicCursor.Private N) (keep : ℕ→Option Records)
    (endpt : ∃ J : Reduced N,row.endpoint=.ofAccepted J)
    (h : Clean (b+1) fuel out) : Clean b (fuel+1) (prepend b keep row out) := by
  cases out with
  | factor | exhausted => trivial
  | returned obs kept result scalars =>
    have width : row.endpoint.a.size≤N.size+3 := by
      obtain ⟨J,e⟩ := endpt
      rw [e]
      exact (Class.class_width J).1
    have slot : b < b+(fuel+1) := by omega
    simp only [Clean,show b+1+fuel=b+(fuel+1) by omega] at h
    obtain ⟨lo,lk,ls,ho,hk,hs⟩ := h
    cases e : keep row.endpoint.a <;>
      simp only [Clean,prepend,e,List.length_cons,List.forall_mem_cons]
    · exact ⟨Nat.succ_le_succ lo, Nat.le.step lk, Nat.succ_le_succ ls, ⟨⟨slot,width⟩,ho⟩,hk,⟨slot,endpt⟩,hs⟩
    · exact ⟨Nat.succ_le_succ lo, Nat.succ_le_succ lk, Nat.succ_le_succ ls, ⟨⟨slot,width⟩,ho⟩,⟨slot,hk⟩,⟨slot,endpt⟩,hs⟩

variable [NeZero N] (draw : Cursor (Option (Reduced N))) (screen : Screen N) (caps : Caps)

theorem body_clean {α : Type} (P : Option α→Prop) (empty : P none) (I : Reduced N)
    (fuel b : ℕ) (used : Counts) (finish : ReachedPublicCursor.Private N → Cursor (Option α)) (bits : List Bool)
    (post : ∀ out,Clean b fuel out → ∀ rest,P (finish out rest).1) :
    P (body draw screen caps (.ofAccepted I) fuel b used finish bits).1 := by
  induction fuel generalizing b used finish bits with
  | zero =>
    rw [BitPrivateCapture.body]
    split <;> apply post <;> simp [Clean]
  | succ fuel ih =>
    rw [BitPrivateCapture.body]
    split
    · apply post; simp [Clean]
    dsimp only
    obtain ⟨value,tail⟩ := draw bits
    cases value with
    | none => exact empty
    | some t =>
      dsimp only
      cases he : PrivateChronological.step N (.ofAccepted I) (.ofAccepted t) with
      | factor d => apply post; trivial
      | accepted row =>
        have endpt := Endpoint.endpoint I t (NeZero.pos N) he
        simp only [use]
        rcases e : screen b used row.endpoint.a tail with _|⟨reply,spare⟩
        · exact empty
        cases reply with
        | halted reason =>
          dsimp only
          apply post
          apply prepend_clean _ _ _ _ _ endpt
          simp [Clean]
        | discarded c | retained c _ =>
          dsimp only
          apply ih _ c _ spare
          intro out ok
          exact post _ (prepend_clean _ _ _ _ _ endpt ok)

theorem run_clean (fuel : ℕ) (bits : List Bool) :
    ∀ pair, (BitPrivateCapture.run draw screen caps fuel bits).1=some pair → Clean 0 fuel pair.2 := by
  unfold BitPrivateCapture.run
  obtain ⟨value,tail⟩ := draw bits
  cases value with
  | none => simp
  | some t =>
    dsimp only
    cases PrivateChronological.guard N (PairCode.ofAccepted t).a with
    | some d => simp [Clean]
    | none =>
      apply body_clean draw screen caps
        (fun v : Option (BitPrivateCapture.Captured N)=>∀ pair,v=some pair→Clean 0 fuel pair.2)
        (by simp) t _ _ _ _ _
      intro out ok rest pair eq
      cases Option.some.inj eq
      exact ok

end BitTape.Private.Chronology
#print axioms BitTape.Private.Chronology.run_clean
