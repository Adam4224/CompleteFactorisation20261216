module

public import BitTapePrivateChronologyData
public import BitTapePrivateChronologyRun

@[expose] public section

/-! Log widths and total storage on the actual captured private run,
including a factor returned by the screen after earlier accepted slots. -/
namespace BitTape.Private.Chronology
open BitXCode (T num)
open TreeIO (width)
open BitPrivateInitializedSlot (raw columns)
open LateOpenedProbePayoff (Data)
open NativeMixedLedger (FieldSlot)
open RoughReachedSetupData (ProbeNumbers)
open BitYSparse (privateTrial run_valid slot_reply)
open PrivateWordProduct (Records)
open BitTape.PreHit.Main (Stage)
set_option maxRecDepth 22000
set_option maxHeartbeats 1300000
set_option autoImplicit false

variable {k N n m W : ℕ} {P : Draw.Block Pair.Port} {ctx : T}
  {o : List (ℕ×ℕ)} {ks : List (ℕ×Records)} {ss : List (ℕ×PrivateChronological.Row N)}
  {reason : MainPrivateStoppedDriver.Halt N}

theorem toFits {src : BitDirectPrivateSlots.Trial N} (entry : Entry.Served P ctx N W src) (pos : 0<N)
    (r : Clean 0 (raw k N) (.returned o ks reason ss))
    (h : ∀ x∈ks,BitYSparse.Origin src x.2) :
    Fits (raw k N) (bound k N W) (total k N W) o ks ss := by
  simp only [Clean,zero_add] at r
  obtain ⟨lo,lk,ls,ho,hk,hs⟩ := r
  have a := cells num lo (Z:=bound k N W) (fun x hx=>obs (ho x hx).1 (ho x hx).2)
  have w : ∀ x∈ks,width (.pair (num x.1) (Log.recordsTree x.2))≤bound k N W :=
    fun x hx=>kept entry (hk x hx) (h x hx)
  have v : ∀ x∈ss,width (.pair (num x.1) (BitYPrivate.rowTree x.2))≤bound k N W :=
    fun x hx=>scalar pos (hs x hx).1 (hs x hx).2
  refine ⟨lo,lk,ls,?_,w,v⟩
  have b := cells Log.recordsTree lk w
  have c := cells BitYPrivate.rowTree ls v
  unfold Log.obs Log.kept Log.scalars total gain
  rw [Nat.mul_left_comm (raw k N) 3 (bound k N W+1)]
  omega

variable [NeZero N] {D : Data k N n m} {a : FieldSlot N.size→ProbeNumbers}
  {rh : RiemannHypothesis} {grh : CharacterAbel.GRH} {bits : List Bool} {pos : 0<N} {shared : ℕ}

theorem fits (entry : Entry.Served P ctx N W (privateTrial D rh grh a))
    (hit : (BitPrivatePaidPublic.capture D a rh grh pos bits).1 =
      some (shared,.returned o ks reason ss)) :
    Fits (raw k N) (bound k N W) (total k N W) o ks ss := by
  let fuel := raw k N
  let draw := KalaiBinaryClassCursor.accepted rh grh N (BitPrivateCachedOutput.drawLimits N fuel)
  let cap := BitPrivateInitializedSlot.caps k N (columns k N n m a)
  let screen : BitPrivateDirectDriver.Screen N := fun _=>BitPrivatePaidScreen.mount D a rh grh pos
  have valid := run_valid (privateTrial D rh grh a) draw screen cap
    (fun _ c t x y z h=>slot_reply pos cap (BitPrivatePaidScreen.gate rh grh k N)
      D.z.val.1.1 D.z.val.1.2 (privateTrial D rh grh a) c t x z y h) fuel bits
    (shared,.returned o ks reason ss) hit
  have r := run_clean draw screen cap fuel bits (shared,.returned o ks reason ss) hit
  simp only [BitYSparse.Valid] at valid
  exact toFits (reason:=reason) entry pos r valid.2

theorem panel {s : Stage k N} (p : s.Panel)
    (entry : Entry.Served P ctx N W (privateTrial s.D s.rh s.grh s.a)) :
    Fits (raw k N) (bound k N W) (total k N W) p.obs p.kept p.scalars :=
  fits (bits:=s.bits) (pos:=s.pos) (reason:=.rows) (shared:=p.start) entry (congrArg Prod.fst p.hit)

end BitTape.Private.Chronology
#print axioms BitTape.Private.Chronology.fits
#print axioms BitTape.Private.Chronology.panel
