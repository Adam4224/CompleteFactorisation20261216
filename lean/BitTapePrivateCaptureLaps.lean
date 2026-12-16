module

public import BitTapePrivateCaptureAssemble

@[expose] public section

/-! Each of the four reachable loop cases runs the same physical
block. The slot debit is the reached reservation, and the bound on new
book cells comes from the exact row returned by that slot. -/
noncomputable section
namespace BitTape.Private.Capture.Slot
open BitXCode (T num)
open TreeIO (state width)
open MainPrivateScreenScan (Caps Counts)
open KalaiClassLaw (Reduced)
open PrivateCanonicalProduct (PairCode)
open PrivateWordProduct (Records)
open MainPrivateStoppedDriver (SlotReply)
open BitYPrivate (joinedInvariant captureSlotCharge captureSlotValue)
open BitPrivateInitializedSlot (raw)
open BitTape.Probe.Cache (Load)
open BitTape.Private.Capture.Boot (sampler meter)
open BitYBackend (Rate Cost)
set_option maxHeartbeats 1450000
set_option maxRecDepth 36000
set_option synthInstance.maxSize 140000
set_option autoImplicit false
variable {k N h b W V S d B : ℕ} {ctx cfg : T} {G P : Draw.Block Pair.Port} {I : Reduced N}
  {cap : Caps} {c : Counts} {L : Books} {row : PrivateChronological.Row N}

variable [NeZero N] {l : Load k N} {x : l.D.Probes} {u : List Bool}

theorem laps (geo : Geometry k N (Boot.ctx l x u) (Boot.cap l) W)
    (entry : Entry.Served P (Boot.ctx l x u) N V (BitYSparse.privateTrial l.D l.rh l.grh l.table))
    (actions : Actions l x u cfg G P d B S I) :
    Laps N (block cfg G P) (Boot.ctx l x u) (.ofAccepted I) (Boot.cap l)
      (captureSlotValue (sampler l) (Boot.screen l) (.ofAccepted I))
      (captureSlotCharge (sampler l) (meter l x d) (.ofAccepted I))
      (joinedInvariant (Boot.cap l)) (BitXUncut.margin N) (ordinary W B S) (raw k N) (Chronology.gain k N V) := by
  constructor
  · intro h b c L full fuel ok rows
    have run := actions.idle h b c fuel ok rows (.inl full)
    simp only [ite_eq_left full] at run
    have out := emit_depleted (Boot.ctx l x u) (.ofAccepted I) L run.1
    exact assemble (I:=I) (B:=B) (cost:=0) geo fuel ok rows run.2 out
  · intro b c L free fuel ok rows
    have run := actions.idle 0 b c fuel ok rows (.inr rfl)
    simp only [ite_eq_right (Nat.not_le.mpr free)] at run
    have out := emit_exhausted (Boot.ctx l x u) (.ofAccepted I) L run.1
    exact assemble (I:=I) (B:=B) (cost:=0) geo fuel ok rows run.2 out
  · intro h b c L w out t free ok room hit fuel
    rcases stop_split I hit with ⟨J,a,e,f,rfl⟩|⟨J,s,r,why,e,f,reply,rfl⟩
    · obtain ⟨pos,size,v,wv,run⟩ := actions.guard h b c w t J a fuel ok free room e f
      have last := emit_discovered (Boot.ctx l x u) (.ofAccepted I) L size pos
      refine ⟨v,wv,?_⟩
      rw [sampler,factor_charge e f]
      exact assemble (I:=I) (B:=B) (cost:=0) geo fuel ok free.le run last
    · obtain ⟨denied,size,v,wv,run⟩ := actions.accepted h b c w s t J r (.halted why) fuel ok free room e f reply
      have no : why≠.rows := fun eq=>denied (congrArg MainPrivateStoppedDriver.SlotReply.halted eq)
      have last := halt_emit (key:=.ofAccepted I) (row:=r) L no size
      refine ⟨v,wv,?_⟩
      rw [sampler,accepted_charge e f]
      exact assemble (I:=I) geo fuel ok free.le run last
  · intro h b c L w row keep count t free ok room hit fuel
    obtain ⟨J,s,e,f,reply⟩ := next_split I hit
    obtain ⟨_,size,v,wv,run⟩ := actions.accepted h b c w s t J row (nextReply count keep) fuel ok free room e f reply
    have last := resume_emit (key:=.ofAccepted I) (row:=row) (next:=count) (keep:=keep) L size
    refine ⟨v,wv,?_⟩
    rw [sampler,accepted_charge e f]
    exact assemble (I:=I) geo fuel ok free.le run last
  · intro b c w row keep count tail free _ index hit
    exact bounded (pos:=l.pos) I entry free index hit

theorem all_of_actions (geo : Geometry k N (Boot.ctx l x u) (Boot.cap l) W)
    (entry : Entry.Served P (Boot.ctx l x u) N V (BitYSparse.privateTrial l.D l.rh l.grh l.table))
    (actions : ∀ I : Reduced N, Actions l x u cfg G P d B S I) :
    Boot.All l x u (block cfg G P) d (Chronology.gain k N V) (ordinary W B S) := by
  intro I
  exact ⟨ordinary W B S,le_rfl,laps geo entry (actions I)⟩

end BitTape.Private.Capture.Slot
#print axioms BitTape.Private.Capture.Slot.laps
#print axioms BitTape.Private.Capture.Slot.all_of_actions
