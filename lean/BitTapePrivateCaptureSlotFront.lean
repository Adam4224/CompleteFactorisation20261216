module

public import BitTapePrivateCaptureActions
public import BitTapePrivateCaptureSlotBudget

@[expose] public section

/-! A controller that has exhausted either limit, or that found
a divisor in the class step, needs no more reports or random bits. -/
noncomputable section
namespace BitTape.Private.Capture.Slot
open BitXCode (T num)
open TreeIO (state width)
open MainPrivateScreenScan (Counts)
open KalaiClassLaw (Reduced)
open BitYPrivate (joinedInvariant)
open BitPrivateInitializedSlot (raw)
open BitTape.Probe.Cache (Load)
set_option maxHeartbeats 1450000
set_option maxRecDepth 36000
set_option synthInstance.maxSize 140000
set_option autoImplicit false

variable {k N W V C : ℕ} [NeZero N] {cfg : T} {G P : Draw.Block Pair.Port}

omit [NeZero N] in
theorem finish_front {x z y : T} {j : ℕ} {v : List Bool} (tag : j≤2)
    (size : width (closed z (.tag j) y)≤ span k N W V)
    (run : classify.Exec (state x true) (state (closed z (.tag j) y) true) v
      (localFare classPrepare classCommit (localRoom k N W V C)+ClassCall.price k N)) :
    (logic cfg G P).Exec (state x true) (state (closed z (.tag j) y) true) v (base cfg k N W V C) :=
  closed_paid (B:=Screens.price k N W) (n:=factorBase N V W) cfg run
    (screen_hold tag (by unfold localRoom;omega))
    (factor_hold cfg (by omega) (by unfold localRoom;omega))

variable (l : Load k N) (x : l.D.Probes) (u : List Bool) (I : Reduced N)
  (g : Geometry k N (Boot.ctx l x u) (Boot.cap l) W)
  (key : bootBand (Boot.ctx l x u)=num k)
include g key

theorem idle_logic : ∀ (h b : ℕ) (c : Counts), h+b≤ raw k N → joinedInvariant (Boot.cap l) c →
    c.rows≤(Boot.cap l).rows → ((Boot.cap l).rows≤c.rows ∨ h=0) →
    let old := model N (Boot.ctx l x u) (.ofAccepted I) (Boot.cap l) h b c
    let y := if (Boot.cap l).rows≤c.rows then depletedRows old else exhausted old
    width y≤ span k N W V ∧ (logic cfg G P).Exec (state old true) (state y true) [] (base cfg k N W V C) := by
  intro h b c fuel ok rows why
  let old := model N (Boot.ctx l x u) (.ofAccepted I) (Boot.cap l) h b c
  let y := if (Boot.cap l).rows≤c.rows then depletedRows old else exhausted old
  have m : width old≤ W := g.model I h b c fuel ok rows
  have sy : width y≤ span k N W V := by
    obtain ⟨p,q⟩ := spent_width k N V m
    unfold y
    split <;> assumption
  have fit : width old+2+width y+classPreparePrice (Boot.cap l)+(38*(Boot.cap l).rows.size+120)≤localRoom k N W V C := by
    have r := g.rows
    unfold classPreparePrice localRoom
    omega
  have run := paid_idle (N:=N) (A:=ClassCall.price k N) (Boot.ctx l x u) key (.ofAccepted I)
    (Boot.cap l) h b c why fit
  refine ⟨sy,?_⟩
  change classify.Exec (state old true) (state y true) [] _ at run
  change (logic cfg G P).Exec (state old true) (state y true) [] _
  unfold y at sy run ⊢
  by_cases full : (Boot.cap l).rows≤c.rows
  · rw [ite_eq_left full] at sy run ⊢
    exact finish_front (j:=1) (z:=old) (y:=.nil) (by decide) sy run
  · rw [ite_eq_right full] at sy run ⊢
    exact finish_front (j:=0) (z:=old) (y:=.nil) (by decide) sy run

theorem guard_logic (odd : Odd N) (installed : BitYSlotControl.Installed) :
    ∀ (h b : ℕ) (c : Counts) (w t : List Bool) (J : Reduced N) (a : ℕ),
    h+1+b≤ raw k N → joinedInvariant (Boot.cap l) c → c.rows<(Boot.cap l).rows →
    BitXUncut.margin N≤ t.length → Boot.sampler l w=(some J,t) → Endpoint.result I J=.factor a →
    let old := model N (Boot.ctx l x u) (.ofAccepted I) (Boot.cap l) (h+1) b c
    let y := discovered old a
    0<a ∧ width y≤ span k N W V ∧ ∃ v, w=v++t ∧ (logic cfg G P).Exec (state old true) (state y true) v (base cfg k N W V C) := by
  intro h b c w t J a fuel ok free margin hit factor
  let old := model N (Boot.ctx l x u) (.ofAccepted I) (Boot.cap l) (h+1) b c
  have m : width old≤ W := g.model I (h+1) b c fuel ok free.le
  have sy := picked_width (V:=V) g m l.pos I J
  have fit : width old+width (.pair (num k) (num N))+width (Class.returned (some J))+
      width (picked old (Endpoint.result I J))+classPreparePrice (Boot.cap l)+
      (BitYSlotControl.operationFee N+200)≤localRoom k N W V C := by
    have r := g.rows
    have j := returned_width (V:=V) g J
    have z := class_input_width (V:=V) g
    have p := small_packet k N W V
    unfold classPreparePrice localRoom
    omega
  obtain ⟨v,eq,run⟩ := paid_class l.rh l.grh odd installed (Boot.ctx l x u) key I J (Boot.cap l)
    h b c free margin hit fit
  rw [factor] at run sy
  exact ⟨divisor_pos l.pos factor,sy,v,eq,finish_front (z:=old) (j:=2) (y:=num a) (by decide) sy run⟩

end BitTape.Private.Capture.Slot
#print axioms BitTape.Private.Capture.Slot.guard_logic
