module

public import BitTapePrivateChronologySlot

@[expose] public section

/-! Uniform residual room. Only the class cursor requires a long
initial tape for its equivalence with a finite reader. In particular
the input threshold is independent of the cached fields and proposals. -/
noncomputable section
namespace BitTape.Private.Chronology
open FairStoppedSuffix FairCursorLaw
open BitXCode (T)
open KalaiClassLaw (Reduced)
open PrivateCanonicalProduct (PairCode)
open MainPrivateScreenScan (Counts Caps zeroCounts)
open BitPrivateDirectDriver (Screen use)
open BitPrivateCapture (body)
open BitPrivateInitializedSlot (raw)
open BitXUncut (margin)
open Probe.Cache (Load)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1200000

variable {N k H B : ℕ} [NeZero N]
variable {draw : Cursor (Option (Reduced N))} {screen : Screen N} {caps : Caps}

def DrawRoom (draw : Cursor (Option (Reduced N))) (H : ℕ) :=
  ∀ w : List Bool,H ≤ w.length → w.length ≤ H+(draw w).2.length

def ScreenRoom (screen : Screen N) (B : ℕ) :=
  ∀ i c a, a≤4*N → ∀ w o t, screen i c a w=some (o,t) → w.length ≤ B+t.length

theorem body_tail (dr : DrawRoom draw H) (sc : ScreenRoom screen B)
    {α : Type} (I : Reduced N) (fuel b : ℕ) (used : Counts)
    (finish : ReachedPublicCursor.Private N → Cursor (Option α)) (bits : List Bool)
    (post : ∀ o (r : List Bool),margin N ≤ r.length → ∀ a t, finish o r=(some a,t) → margin N ≤ t.length)
    (enough : fuel*(H+B)+margin N≤bits.length) :
    ∀ a t, body draw screen caps (.ofAccepted I) fuel b used finish bits=(some a,t) → margin N ≤ t.length := by
  induction fuel generalizing b used finish bits with
  | zero =>
    rw [body]
    split <;> exact post _ _ (by omega)
  | succ fuel ih =>
    rw [Nat.succ_mul] at enough
    rw [body]
    split
    · exact post _ _ (by omega)
    dsimp only
    have h := dr bits (by omega)
    revert h
    obtain ⟨d,w⟩ := draw bits
    intro h
    dsimp only at h
    cases d with
    | none => intro x t hit; cases (show none=some x from congrArg Prod.fst hit)
    | some J =>
      dsimp only
      cases stepEq : PrivateChronological.step N (.ofAccepted I) (.ofAccepted J) with
      | factor => exact post _ _ (by omega)
      | accepted row =>
        obtain ⟨K,endpt⟩ := Endpoint.endpoint I J (NeZero.pos N) stepEq
        have fit : row.endpoint.a≤4*N := by
          rw [endpt]
          change K.a≤4*N
          have sq : K.a^2≤4*N := K.leading_square_bound
          nlinarith
        simp only [use]
        rcases he : screen b used row.endpoint.a w with _ | ⟨r,u⟩
        · intro x t hit; cases (show none=some x from congrArg Prod.fst hit)
        have y := sc _ _ _ fit _ _ _ he
        cases r with
        | halted => exact post _ _ (by omega)
        | discarded c | retained c _ =>
          dsimp only
          exact ih _ c _ u (fun _=>post _) (by omega)

theorem run_tail (dr : DrawRoom draw H) (sc : ScreenRoom screen B) (fuel : ℕ)
    (w : List Bool) (enough : H+fuel*(H+B)+margin N≤w.length) :
    ∀ x t, BitPrivateCapture.run draw screen caps fuel w=(some x,t) → margin N≤t.length := by
  have h := dr w (by omega)
  unfold BitPrivateCapture.run
  revert h
  obtain ⟨q,u⟩ := draw w
  intro h
  dsimp only at h
  cases q with
  | none => intro x t hit; cases (show none=some x from congrArg Prod.fst hit)
  | some I =>
    dsimp only
    cases PrivateChronological.guard N (PairCode.ofAccepted I).a with
    | some d =>
      intro x t hit
      have eq : u=t := (Prod.mk.inj hit).2
      subst t
      omega
    | none =>
      apply body_tail dr sc I
      · intro o r enough x t hit
        exact (Prod.mk.inj hit).2 ▸ enough
      · omega

theorem tail (k N : ℕ) [NeZero N] :
    ∃ D : ℕ, ∀ (l : Load k N) (x : l.D.Probes) (w : List Bool), D ≤ w.length →
      ∀ {P : Draw.Block Pair.Port} {ctx : T} {W : ℕ},
        Entry.Served P ctx N W (BitYSparse.privateTrial l.D l.rh l.grh l.table) →
        ∀ shared out t, (l.stage x w).capture=(some (shared,out),t) → margin N ≤ t.length := by
  by_cases existsLoad : Nonempty (Load k N)
  · obtain ⟨s⟩ := existsLoad
    let dr := DrawCode.cursor s.rh s.grh k N
    obtain ⟨r,B,e⟩ := Class.reader s.rh s.grh k N
    let H := B+r.depth
    have bounded : DrawRoom dr H := by
      intro w room
      unfold H at room ⊢
      have eq : r.read w=some (dr w) := e w (by omega)
      have u := LiteralIntervalRetry.consumed r w (dr w).2 (dr w).1 eq
      omega
    let A := screenRoom s.rh s.grh k N
    refine ⟨H+raw k N*(H+A)+margin N,?_⟩
    intro l x w pre P ctx W entry shared out t hit
    let cap := BitPrivateInitializedSlot.caps k N
      (BitPrivateInitializedSlot.columns k N (BitPublicAttempt.mainIndex N) (BitPublicAttempt.auxiliaryIndex k N) l.table)
    let screen : Screen N := fun _ => BitPrivatePaidScreen.mount l.D l.table l.rh l.grh l.pos
    have gate : ScreenRoom screen A := by
      intro i c a fit v o u reach
      exact slot_spend (Q:=l.D.z.val.1.1) (r:=l.D.z.val.1.2) (cap:=cap) (c:=c)
        (pos:=l.pos) (k:=k) (rh:=l.rh) (grh:=l.grh) (w:=v) (t:=u) (o:=o) entry fit reach
    exact run_tail (caps:=cap) bounded gate (raw k N) w pre (shared,out) t hit
  · exact ⟨0,fun l=>(existsLoad ⟨l⟩).elim⟩

end BitTape.Private.Chronology
#print axioms BitTape.Private.Chronology.tail
