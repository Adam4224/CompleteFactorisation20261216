module

public import BitYSparseSlot

@[expose] public section

/-! The successful mixed solve sees a chronological prefix of the
retained requests. Keep the slot invariant through the continuation
without inspecting the raw fuel or replaying a private draw. -/
namespace BitYSparse
open FairStoppedSuffix FairCursorLaw
open KalaiClassLaw KalaiCompositeRow PrivateCanonicalProduct PrivateChronological PrivateChronologicalLinear
open MainPrivateScreenScan MainPrivateStoppedDriver
open BitDirectPrivateSlots (Trial)
open BitPrivateDirectDriver (Screen use)
open BitPrivateCapture (body run)
open ReachedPublicCursor (Private)
open PrivateWordProduct (Records)
open MainPrivateStoppedDriver (keep)
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
set_option autoImplicit false

variable {N : ℕ}

def Valid (single : Trial N) (cap used : ℕ) : Private N → Prop
  | .returned _ kept _ _ => used+kept.length≤cap ∧ ∀ r∈kept, Origin single r.2
  | _ => True

theorem valid_prepend {single : Trial N} {cap used : ℕ} (b : ℕ)
    (row : Row N) (out : Private N) (rs : Records)
    (h : Valid single cap (used+1) out) (origin : Origin single rs) :
    Valid single cap used (prepend b (fun _=>some rs) row out) := by
  cases out with
  | factor | exhausted => trivial
  | returned obs kept result scalars =>
    simp only [Valid,prepend,List.length_cons,List.forall_mem_cons] at h ⊢
    exact ⟨by omega,origin,h.2⟩

theorem valid_skip {single : Trial N} {cap used : ℕ} (b : ℕ) (row : Row N) (out : Private N)
    (h : Valid single cap used out) :
    Valid single cap used (prepend b (fun _=>none) row out) := by
  cases out <;> exact h

variable [NeZero N] (single : Trial N) (draw : Cursor (Option (Reduced N))) (screen : Screen N)
  (caps : Caps) (good : ∀ b c a x reply y, screen b c a x=some (reply,y) → Reply single c reply)

include good in
theorem body_valid {α : Type} (P : Option α→Prop) (empty : P none) (I : PairCode)
    (fuel b : ℕ) (used : Counts) (finish : Private N → Cursor (Option α)) (bits : List Bool)
    (room : used.rows≤caps.rows)
    (post : ∀ out,Valid single caps.rows used.rows out → ∀ rest,P (finish out rest).1) :
    P (body draw screen caps I fuel b used finish bits).1 := by
  induction fuel generalizing b used finish bits with
  | zero =>
    rw [BitPrivateCapture.body]
    split <;> apply post <;> exact ⟨room,by simp⟩
  | succ fuel ih =>
    rw [BitPrivateCapture.body]
    split
    · apply post; exact ⟨room,by simp⟩
    rename_i free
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
        have h := good _ _ _ _ _ _ e
        cases reply with
        | halted reason =>
          dsimp only
          apply post
          exact ⟨room,by simp [keep]⟩
        | discarded c =>
          change c.rows=used.rows at h
          dsimp only
          apply ih _ c _ spare (h.le.trans room)
          intro out ok
          rw [h] at ok
          exact post _ (valid_skip _ _ _ ok)
        | retained c rs =>
          obtain ⟨hc,origin⟩ := h
          dsimp only
          apply ih _ c _ spare (hc.le.trans (Nat.lt_of_not_ge free))
          intro out ok
          rw [hc] at ok
          exact post _ (valid_prepend _ _ _ _ ok origin)

include good in
theorem run_valid (fuel : ℕ) (bits : List Bool) :
    ∀ pair, (BitPrivateCapture.run draw screen caps fuel bits).1=some pair → Valid single caps.rows 0 pair.2 := by
  unfold BitPrivateCapture.run
  obtain ⟨value,tail⟩ := draw bits
  cases value with
  | none => simp
  | some t =>
    dsimp only
    cases PrivateChronological.guard N (PairCode.ofAccepted t).a with
    | some d => simp [Valid]
    | none =>
      apply body_valid single draw screen caps good
        (fun v : Option (BitPrivateCapture.Captured N)=>∀ pair,v=some pair→Valid single caps.rows 0 pair.2)
        (by simp) _ _ _ _ _ _ (Nat.zero_le _)
      intro out ok rest pair eq
      cases Option.some.inj eq
      exact ok

omit [NeZero N] in
theorem read_slots {raw : ℕ} (kept : List (ℕ×Records)) (log : NativePhysicalPrepared.Returned raw)
    (hit : LiteralReachedArchive.readSlots kept=some log) :
    log.map Prod.snd=kept.map Prod.snd := by
  induction kept generalizing log with
  | nil =>
    simp [LiteralReachedArchive.readSlots] at hit
    simp [←hit]
  | cons entry kept ih =>
    obtain ⟨i,w⟩ := entry
    rw [LiteralReachedArchive.readSlots] at hit
    split at hit
    · rcases r : LiteralReachedArchive.readSlots (raw:=raw) kept with _|xs
      · simp [r] at hit
      simp only [r,Option.map_some,Option.some.injEq] at hit
      rw [←hit,List.map_cons,List.map_cons,ih xs r]
    · contradiction

end BitYSparse
set_option linter.hashCommand false in
#print axioms BitYSparse.run_valid
set_option linter.hashCommand false in
#print axioms BitYSparse.read_slots
