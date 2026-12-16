module

public import BitTapePrivateCaptureLaps
public import BitTapePrivateCaptureSlotActions
public import BitTapePrivateBootComplete
public import BitTapeScreenReportPrivate

@[expose] public section

/-! Use the initialized packet and the two fixed request machines
on every reached slot. All allowances are functions of the input length
and schedule alone and are used only in the proof. -/
noncomputable section
namespace BitTape.Private.Capture.Slot
open BitXCode (T num)
open BitYBackend (Rate)
open TreeIO (width)
open BitTape.Probe.Cache (Load)
open Filter
set_option maxHeartbeats 3400000
set_option maxRecDepth 44000
set_option synthInstance.maxSize 180000
set_option autoImplicit false

theorem fields {k N C : ℕ} [NeZero N] (l : Load k N) (h : width (Config.value l)≤ C) :
    l.D.z.val.1.1.size≤ C ∧ l.D.z.val.1.2.size≤ C := by
  have a := Source.num_lower l.D.z.val.1.1
  have b := Source.num_lower l.D.z.val.1.2
  simp only [Config.value,TreeIO.pair_width] at h
  omega

theorem policy {k : ℕ} {P : Draw.Block Pair.Port} {V : ℕ→ℕ} (late : 15≤ k)
    (v : Rate (X:=fun _=>Unit) 0 (fun N _=>V N)) :
    ∃ F, Boot.Policy (block Config.code ScreenReport.privateGate P) P k ScreenReport.private_exp V F := by
  obtain ⟨C,c,call⟩ := Config.config_ready late
  obtain ⟨W,w,geo⟩ := geometry late
  let F := fun N=>ordinary (W N) (base Config.code k N (W N) (V N) (C N)) (span k N (W N) (V N))
  have rate := ordinary_rate w (base_rate late Config.code w v c) (span_rate k w v)
  refine ⟨F,rate,?_⟩
  filter_upwards [call,geo,eventually_ge_atTop 4] with N start get big
  intro test good large nz l x u short ready serve
  obtain ⟨run,sz⟩ := start l x u ready
  obtain ⟨q,r⟩ := fields l sz
  have g := get l x u short ready
  have ins : BitYSlotControl.Installed := rfl
  exact all_of_actions g serve (fun I=>actions l x u I big good.2.1 ins g run q r ScreenReport.private_exec serve)

end BitTape.Private.Capture.Slot
#print axioms BitTape.Private.Capture.Slot.policy
