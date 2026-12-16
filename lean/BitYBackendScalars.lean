module

public import BitYBackendRational

@[expose] public section

/-! Scalar logs are chronological prefixes. Every retained absolute
index is an input slot of the same raw loop. -/
namespace BitYBackend
open FairStoppedSuffix FairCursorLaw
open KalaiClassLaw KalaiCompositeRow PrivateCanonicalProduct PrivateChronological PrivateChronologicalLinear
open MainPrivateScreenScan MainPrivateStoppedDriver
open BitPrivateDirectDriver (Screen use)
open BitPrivateCapture (body run)
open ReachedPublicCursor (Private)
open PrivateWordProduct (Records)
open NativeMixedLedger (Archive)
open BitPublicBackendReserve (selectWidth columnWidth)
open BitPublicBackendReserve (tags)
set_option maxHeartbeats 2200000
set_option maxRecDepth 17000
set_option autoImplicit false

variable {N : ℕ}

def Prefix (b fuel : ℕ) : Private N → Prop
  | .returned _ _ _ scalars => scalars.length≤fuel ∧ ∀ x∈scalars,x.1<b+fuel
  | _ => True

theorem prefix_cons (b fuel : ℕ) (row : Row N) (out : Private N) (keep : ℕ→Option Records)
    (h : Prefix (b+1) fuel out) : Prefix b (fuel+1) (prepend b keep row out) := by
  cases out with
  | factor | exhausted => trivial
  | returned obs kept result scalars =>
    simp only [Prefix,prepend,List.length_cons,List.forall_mem_cons] at h ⊢
    exact ⟨Nat.succ_le_succ h.1,by omega,fun x hx=>(h.2 x hx).trans_eq (by omega)⟩

variable [NeZero N] (draw : Cursor (Option (Reduced N))) (screen : Screen N) (caps : Caps)

theorem body_prefix {α : Type} (P : Option α→Prop) (empty : P none) (I : PairCode)
    (fuel b : ℕ) (used : Counts) (finish : Private N → Cursor (Option α)) (bits : List Bool)
    (post : ∀ out,Prefix b fuel out → ∀ rest,P (finish out rest).1) :
    P (body draw screen caps I fuel b used finish bits).1 := by
  induction fuel generalizing b used finish bits with
  | zero =>
    rw [BitPrivateCapture.body]
    split <;> apply post <;> simp [Prefix]
  | succ fuel ih =>
    rw [BitPrivateCapture.body]
    split
    · apply post; simp [Prefix]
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
          apply prefix_cons
          simp [Prefix]
        | discarded c | retained c _ =>
          dsimp only
          apply ih _ c _ spare
          intro out ok
          exact post _ (prefix_cons _ _ _ _ _ ok)

theorem run_prefix (fuel : ℕ) (bits : List Bool) :
    ∀ pair, (BitPrivateCapture.run draw screen caps fuel bits).1=some pair → Prefix 0 fuel pair.2 := by
  unfold BitPrivateCapture.run
  obtain ⟨value,tail⟩ := draw bits
  cases value with
  | none => simp
  | some t =>
    dsimp only
    cases PrivateChronological.guard N (PairCode.ofAccepted t).a with
    | some d => simp [Prefix]
    | none =>
      apply body_prefix draw screen caps
        (fun v : Option (BitPrivateCapture.Captured N)=>∀ pair,v=some pair→Prefix 0 fuel pair.2)
        (by simp) _ _ _ _ _ _
      intro out ok rest pair eq
      cases Option.some.inj eq
      exact ok

theorem column_le {X : Type} (xs : List (ℕ×X)) (raw : ℕ) (h : ∀ x∈xs,x.1<raw) :
    columnWidth 0 xs≤raw.size := by
  suffices ∀ b,b≤raw.size→xs.foldl (fun s x=>max s x.1.size) b≤raw.size from this _ (by simp)
  induction xs with
  | nil => exact fun _ hb=>hb
  | cons x xs ih =>
    intro b hb
    exact ih (fun _ hx=>h _ (List.mem_cons_of_mem _ hx)) _
      (max_le hb (Nat.size_le_size (h x List.mem_cons_self).le))

omit [NeZero N] in
theorem scalar_width {raw k : ℕ} (archive : Archive raw k) (xs : List (ℕ×Row N))
    (h : ∀ x∈xs,x.1<raw) : selectWidth archive xs ≤ raw.size := by
  refine max_le (column_le _ _ ?_) (column_le _ _ h)
  intro x hx
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
  exact y.1.isLt

end BitYBackend
set_option linter.hashCommand false in
#print axioms BitYBackend.run_prefix
set_option linter.hashCommand false in
#print axioms BitYBackend.scalar_width
