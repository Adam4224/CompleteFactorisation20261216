module

public import BitTapePrivateCaptureRelay
public import BitTapePrivateCaptureActions

@[expose] public section

/-! The accepted transaction consumes a class draw, the reached reports,
and the optional prime list. Exactness is expressed at the original meter. -/
noncomputable section
namespace BitTape.Private.Capture.Slot
open BitXCode (T num)
open BitYCost (Call)
open TreeIO (state width)
open BitTape.Probe.Cache (Load packet)
open KalaiClassLaw (Reduced)
open MainPrivateScreenScan (Counts Caps)
open MainPrivateStoppedDriver (SlotReply)
open PrivateWordProduct (Records)
open BitYPrivate (joinedInvariant gateFee)
open BitPrivateInitializedSlot (raw)
set_option maxHeartbeats 670000
set_option maxRecDepth 18000
set_option synthInstance.maxSize 140000

theorem accepted_logic {k N W V C d : ℕ} [NeZero N]
    {cfg : T} {G P : Draw.Block Pair.Port}
    (l : Load k N) (x : l.D.Probes) (u : List Bool) (I : Reduced N)
    (big : 4≤N) (odd : Odd N) (installed : BitYSlotControl.Installed)
    (g : Geometry k N (Boot.ctx l x u) (Boot.cap l) W)
    (params : Call cfg (Boot.ctx l x u) (Config.value l) C)
    (qsize : l.D.z.val.1.1.size≤C) (rsize : l.D.z.val.1.2.size≤C)
    (pay : ScreenReport.PrivateSpec G d)
    (serve : Entry.Served P (Boot.ctx l x u) N V (BitYSparse.privateTrial l.D l.rh l.grh l.table)) :
    ∀ (h b : ℕ) (c : Counts) (w s t : List Bool) (J : Reduced N) (row : PrivateChronological.Row N)
    (reply : SlotReply N Records), h+1+b≤raw k N → joinedInvariant (Boot.cap l) c →
    c.rows<(Boot.cap l).rows →
    BitXUncut.margin N≤t.length → Boot.sampler l w=(some J,s) →
    Endpoint.result I J=.accepted row → Boot.screen l b c row.endpoint.a s=some (reply,t) →
    let old := model N (Boot.ctx l x u) (.ofAccepted I) (Boot.cap l) (h+1) b c
    let y := verified old row reply
    reply≠.halted .rows ∧ width y≤ span k N W V ∧
    ∃ v, w=v++t ∧ (logic cfg G P).Exec (state old true) (state y true) v
      (base cfg k N W V C+(Boot.meter l x d b c row.endpoint.a s).work) := by
  intro h b c w s t J row reply room ok free margin drawn route hit
  dsimp only
  let ctx := Boot.ctx l x u
  let cap := Boot.cap l
  let old := model N ctx (.ofAccepted I) cap (h+1) b c
  let M := localRoom k N W V C
  let S := span k N W V
  have key : bootBand ctx=num k := rfl
  obtain ⟨positive,fit,cop⟩ := BitYSlotControl.valid_row I J big route
  have endpt := Endpoint.endpoint I J l.pos route
  have hit' : BitPrivatePaidScreen.mount l.D l.table l.rh l.grh l.pos c row.endpoint.a s=some (reply,t) := hit
  obtain ⟨o,rest,read,charge,after⟩ :=
    screen_split x l.sound 0 0 (launchFee N) b (gateFee d k N) positive fit cop hit'
  have p : Call cfg ctx (.pair (num (raw k N))
      (.pair (config cap) (.pair (num l.D.z.val.1.1) (num l.D.z.val.1.2)))) C := params
  obtain ⟨noRows,widthOut,v,last,tailRun⟩ := relay l.rh l.grh key l.pos g p qsize rsize pay
    (BitYSparse.privateTrial l.D l.rh l.grh l.table) serve I (h+1) b c room ok free row endpt positive fit read after
  have oldSmall : width old≤W := g.model I (h+1) b c room ok free.le
  have x1 := class_input_width (V:=V) g
  have x2 := returned_width (V:=V) g J
  have x3 := picked_width (V:=V) g oldSmall l.pos I J
  have x4 := small_packet k N W V
  have bc := g.rows
  have more : BitXUncut.margin N≤ s.length := by rw [last,List.length_append];omega
  have ready : width old+width (.pair (num k) (num N))+width (Class.returned (some J))+
      width (picked old (Endpoint.result I J))+classPreparePrice cap+(BitYSlotControl.operationFee N+200)≤M := by
    unfold M localRoom classPreparePrice
    dsimp only [cap] at bc ⊢
    omega
  obtain ⟨z,first,head⟩ := paid_class (W:=M) l.rh l.grh odd installed ctx key I J cap h b c free more drawn ready
  rw [route] at head
  have start : classify.Exec (state old true) (state (accept old row) true) z
      (localFare classPrepare classCommit M+ClassCall.price k N) := head
  let bill := (Boot.meter l x d b c row.endpoint.a s).work
  have invoice : bill = BitYPrivate.traceCost (gateFee d k N)
      (BitScreenTraffic.receipt (Boot.cap l) (ReachedNativeFiveScreens.gate l.rh l.grh k N)
        MainPrivateScreenScan.printedOrder c (MainPrivateScreenReports.initial row.endpoint.a positive) s)+
      (BitReachedDescentCharge.launched o).toNat*launchFee N := charge
  rw [← invoice] at tailRun
  have finish : ((screen G).seq (descend cfg P)).Exec
      (state (accept old row) true) (state (verified old row reply) true) v (relayFare cfg k N W V C+bill) := tailRun
  have joined := start.seq finish
  refine ⟨noRows,widthOut,z++v,by rw [first,last,List.append_assoc],?_⟩
  change (logic cfg G P).Exec (state old true) (state (verified old row reply) true) (z++v)
    (base cfg k N W V C+bill)
  refine joined.mono ?_
  unfold base bills relayFare
  dsimp only [M]
  omega
end BitTape.Private.Capture.Slot
