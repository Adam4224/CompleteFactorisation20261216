module

public import BitTapePrivateChronologyWidth
public import BitYPrivateMountedReserve

@[expose] public section

/-! The executed screen and optional prime list are exactly the two
debits of the existing mounted meter. The intermediate suffix is exposed
even on a discarded or stopped reply. -/
noncomputable section
namespace BitTape.Private.Capture.Slot
open MainPrivateScreenScan (Caps Counts ScanResult printedOrder)
open MainPrivateScreenReports (initial)
open MainPrivateStoppedDriver (SlotReply)
open PrivateWordProduct (Records)
open BitPrivateSlotInput (slotInput sourceInput)
open BitDirectPrivateSlots (Trial primes)
open BitScreenTraffic (receipt reader_exact)
open BitYPrivate (traceCost joinedMeter mountedMeter)
open BitReachedDescentCharge (launched)
open LateOpenedProbePayoff (Data)
open RoughReachedSetupData (ProbeNumbers numbers)
open NativeMixedLedger (FieldSlot)
open BitPrivateInitializedSlot (caps columns)
open BitYSparse (privateTrial)
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 24000

variable {k N n m a Q r : ℕ} {c : Counts} {cap : Caps} {w t : List Bool}
  {reply : SlotReply N Records} {rh : RiemannHypothesis} {grh : CharacterAbel.GRH}

def After (Q r : ℕ) (src : Trial N) (z : ScanResult N a) (rest : List Bool)
    (reply : SlotReply N Records) (t : List Bool) : Prop :=
  match z with
  | .discarded d => reply=.discarded d ∧ rest=t
  | .stopped why => reply=.halted (.exhaustion why) ∧ rest=t
  | .launch d s _ => ∃ o, primes src s.factors rest=some (o,t) ∧
      reply=BitPrivateRowVerify.verify N Q r a s.factors d o

theorem split_slot {src : Trial N} {pos : 0<N} (positive : 0<a) (fit : a≤N)
    (cop : a.Coprime N) (hit : slotInput pos cap (BitPrivatePaidScreen.gate rh grh k N)
      (sourceInput Q r src) c a w=some (reply,t)) :
    ∃ z rest, (receipt cap (ReachedNativeFiveScreens.gate rh grh k N)
      printedOrder c (initial a positive) w).result=some (z,rest) ∧ After Q r src z rest reply t := by
  rw [BitPrivateSlotInput.slot_input,BitDirectPrivateSlots.slotInput,ite_eq_left cop,dite_eq_left positive,
    BitDirectPrivateSlots.screens_exact _ _ _ (BitPrivatePaidScreen.gate_eq rh grh k N pos),
    ←reader_exact] at hit
  obtain ⟨⟨z,rest⟩,hr,h⟩ := Option.bind_eq_some_iff.mp hit
  refine ⟨z,rest,hr,?_⟩
  cases z with
  | discarded d | stopped d =>
    obtain ⟨left,right⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨left.symm,right⟩
  | launch d s ready =>
    dsimp only at h
    rw [ite_eq_left fit,sourceInput] at h
    obtain ⟨⟨o,u⟩,hp,hv⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨left,right⟩ := Prod.mk.inj hv
    change u=t at right
    subst u
    exact ⟨o,hp,left.symm⟩

theorem debit {z : ScanResult N a} {rest : List Bool} (positive : 0<a) (cop : a.Coprime N)
    (seen : (receipt cap (ReachedNativeFiveScreens.gate rh grh k N) printedOrder c
      (initial a positive) w).result=some (z,rest)) (Q r : ℕ) (f : FieldIncidences.Form (n+2))
    (xs : List (Option ℤ)) (bad : ℤ) (C d launch b : ℕ) (fee : Fin 5→ℕ) :
    (joinedMeter (k:=k) (N:=N) (Q:=Q) (r:=r) rh grh f xs bad C d launch cap fee b c a w).work =
    traceCost fee (receipt cap (ReachedNativeFiveScreens.gate rh grh k N)
      printedOrder c (initial a positive) w) + (launched z).toNat*launch := by
  rw [reader_exact] at seen
  simp only [joinedMeter,BitPrivateJoinedBudget.addMeter,BitYPrivate.repricedScreens,
    BitPrivateScreenEpoch.native,BitScreenTraffic.actual,BitReachedDescentCharge.chargeSlot,
    ite_eq_left cop,dite_eq_left positive,seen]
  rfl

variable [NeZero N] {D : Data k N n m} {table : FieldSlot N.size→ProbeNumbers} {pos : 0<N}

theorem screen_split (out : D.Probes)
    (known : ∀ i,table i=numbers (D.P i) (LateUniformProbeFamily.width N))
    (C d launch b : ℕ) (fee : Fin 5→ℕ) (positive : 0<a) (fit : a≤N) (cop : a.Coprime N)
    (hit : BitPrivatePaidScreen.mount D table rh grh pos c a w=some (reply,t)) :
    let cap := caps k N (columns k N n m table)
    let seen := receipt cap (ReachedNativeFiveScreens.gate rh grh k N) printedOrder c (initial a positive) w
    ∃ z rest, seen.result=some (z,rest) ∧
      (mountedMeter D out rh grh C d launch fee b c a w).work = traceCost fee seen+(launched z).toNat*launch ∧
      After D.z.val.1.1 D.z.val.1.2 (privateTrial D rh grh table) z rest reply t := by
  let cap := caps k N (columns k N n m table)
  obtain ⟨z,rest,seen,ok⟩ := split_slot (k:=k) (pos:=pos) (cap:=cap) (rh:=rh) (grh:=grh)
    (c:=c) (w:=w) (reply:=reply) (t:=t) (Q:=D.z.val.1.1) (r:=D.z.val.1.2)
    (src:=privateTrial D rh grh table) positive fit cop hit
  refine ⟨z,rest,seen,?_,ok⟩
  have hc : cap=ReachedEveryProbeTable.caps D out := by
    unfold cap
    rw [BitPrivateInitializedSlot.caps_eq pos,BitPrivateInitializedSlot.columns_eq pos D out table known]
  unfold mountedMeter
  rw [←hc]
  exact debit positive cop seen _ _ _ _ _ _ _ _ _ _

end BitTape.Private.Capture.Slot
#print axioms BitTape.Private.Capture.Slot.screen_split
