module

public import BitTapePrivateCaptureSlotDebit

@[expose] public section

/-! Expose the successful draw and the exact slot reply to the physical
controller. The same computation certifies the growth of its log tapes. -/
noncomputable section
namespace BitTape.Private.Capture.Slot
open BitXCode (T)
open MainPrivateScreenScan (Counts)
open MainPrivateStoppedDriver (SlotReply)
open PrivateWordProduct (Records)
open KalaiClassLaw (Reduced)
open BitYPrivate (captureSlotValue captureSlotCharge)
open BitPrivateInitializedSlot (caps columns raw)
open LateOpenedProbePayoff (Data)
open RoughReachedSetupData (ProbeNumbers)
open NativeMixedLedger (FieldSlot)
open DrawCode (cursor)
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 24000

variable {N k n m b W : ℕ} [NeZero N]
  {rh : RiemannHypothesis} {grh : CharacterAbel.GRH}
  {c d : Counts} {w t u : List Bool} {keep : Option Records}
  {row : PrivateChronological.Row N} {screen : BitPrivateDirectDriver.Screen N}

def nextReply {N : ℕ} (d : Counts) : Option Records → SlotReply N Records
  | none => .discarded d
  | some rs => .retained d rs

theorem next_split (I : Reduced N)
    (hit : captureSlotValue (cursor rh grh k N) screen (.ofAccepted I) b c w=.next row keep d t) :
    ∃ J u, cursor rh grh k N w=(some J,u) ∧ Endpoint.result I J=.accepted row ∧
      screen b c row.endpoint.a u=some (nextReply d keep,t) := by
  unfold captureSlotValue at hit
  rcases e : cursor rh grh k N w with ⟨_|J,u⟩
  · simp [e] at hit
  rw [e] at hit
  cases z : PrivateChronological.step N (.ofAccepted I) (.ofAccepted J) with
  | factor a => simp [z] at hit
  | accepted s =>
    simp only [z] at hit
    rcases r : screen b c s.endpoint.a u with _|⟨reply,x⟩
    · simp [r] at hit
    rw [r] at hit
    cases reply with
    | halted => cases hit
    | discarded | retained =>
      cases hit
      exact ⟨J,u,rfl,z,r⟩

theorem stop_split (I : Reduced N) {out : ReachedPublicCursor.Private N}
    (hit : captureSlotValue (cursor rh grh k N) screen (.ofAccepted I) b c w=.stop (some out,t)) :
    (∃ J n, cursor rh grh k N w=(some J,t) ∧ Endpoint.result I J=.factor n ∧ out=.factor n [b]) ∨
    ∃ J u r why, cursor rh grh k N w=(some J,u) ∧
      Endpoint.result I J=.accepted r ∧ screen b c r.endpoint.a u=some (.halted why,t) ∧
      out=PrivateChronologicalLinear.prepend b (fun _=>none) r (.returned [] [] why []) := by
  unfold captureSlotValue at hit
  rcases e : cursor rh grh k N w with ⟨_|J,u⟩
  · simp [e] at hit
  rw [e] at hit
  cases z : PrivateChronological.step N (.ofAccepted I) (.ofAccepted J) with
  | factor a =>
    simp only [z] at hit
    cases hit
    exact .inl ⟨J,a,rfl,z,rfl⟩
  | accepted s =>
    simp only [z] at hit
    rcases r : screen b c s.endpoint.a u with _|⟨reply,x⟩
    · simp [r] at hit
    rw [r] at hit
    cases reply with
    | halted why =>
      cases hit
      exact .inr ⟨J,u,s,why,rfl,z,r,rfl⟩
    | discarded | retained => cases hit

variable {I J : Reduced N} {meter : BitPrivateScreenEpoch.Meter N}

theorem accepted_charge (e : cursor rh grh k N w=(some J,u)) (f : Endpoint.result I J=.accepted row) :
    captureSlotCharge (cursor rh grh k N) meter (.ofAccepted I) b c w =
      (meter b c row.endpoint.a u).work := by
  unfold Endpoint.result at f
  simp only [captureSlotCharge,e,f]

theorem factor_charge {x : ℕ} (e : cursor rh grh k N w=(some J,u)) (f : Endpoint.result I J=.factor x) :
    captureSlotCharge (cursor rh grh k N) meter (.ofAccepted I) b c w = 0 := by
  unfold Endpoint.result at f
  simp only [captureSlotCharge,e,f]

variable {D : Data k N n m} {table : FieldSlot N.size→ProbeNumbers}
  {pos : 0<N} {ctx : T} {P : Draw.Block Pair.Port}

theorem bounded (I : Reduced N) (entry : Entry.Served P ctx N W (BitYSparse.privateTrial D rh grh table))
    (free : c.rows < (caps k N (columns k N n m table)).rows) (index : b<raw k N)
    (hit : captureSlotValue (cursor rh grh k N) (fun _=>BitPrivatePaidScreen.mount D table rh grh pos)
      (.ofAccepted I) b c w=.next row keep d t) :
    d.rows ≤ (caps k N (columns k N n m table)).rows ∧
    (bump b row keep).cells ≤ Chronology.gain k N W := by
  obtain ⟨J,u,_,f,g⟩ := next_split I hit
  have endpt := Endpoint.endpoint I J pos f
  have ok := BitYSparse.slot_reply pos (caps k N (columns k N n m table))
    (BitPrivatePaidScreen.gate rh grh k N) D.z.val.1.1 D.z.val.1.2
    (BitYSparse.privateTrial D rh grh table) c row.endpoint.a u t (nextReply d keep) g
  constructor
  · cases keep <;> simp only [nextReply,BitYSparse.Reply] at ok <;> omega
  · apply Chronology.bump entry pos index endpt
    intro rs e
    subst keep
    exact ok.2

end BitTape.Private.Capture.Slot
#print axioms BitTape.Private.Capture.Slot.next_split
#print axioms BitTape.Private.Capture.Slot.stop_split
#print axioms BitTape.Private.Capture.Slot.bounded
