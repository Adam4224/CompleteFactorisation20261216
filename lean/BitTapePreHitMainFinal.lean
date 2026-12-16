module

public import BitTapePreHitMainOrder
public import BitYBackendFinish
public import BitYBackendPayload

@[expose] public section

/-! Recover the actual sparse instance and final chronological
reconstruction problem from the pivot and capture transcripts. -/
noncomputable section
namespace BitTape.PreHit.Main
open LateOpenedProbePayoff (Data)
open NativeMixedLedger (FieldSlot Family)
open NativeObservedArchive (PivotRows)
open RoughReachedSetupData (ProbeNumbers numbers)
open BitPublicFinalCursor (Raw readSlotsWith)
open BitPublicPivotDebit (SourceForm pivot needed)
open BitPublicSparseReserve (pack markWidthWith)
open BitAuxiliaryNumberSchedule (mount)
open NativePhysicalPrepared (Returned)
open LateAuxiliarySchedule (fieldHeight fieldDegree)
open FifthWindowCase (mainDegree)
open BitYSparse (Entered PivotData)
open BitYBackend (Call Final)
open ReachedVerifiedFactorOutput (Factor)
open BitPublicPaidTerminal (numericalRows)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 520000
variable {k N n m : ℕ}

variable [NeZero N]

structure Stage (k N : ℕ) [NeZero N] where
  n : ℕ
  m : ℕ
  dn : n+2=mainDegree N
  dm : m+2=fieldDegree k N
  D : Data k N n m
  out : D.Probes
  rh : RiemannHypothesis
  grh : CharacterAbel.GRH
  a : FieldSlot N.size→ProbeNumbers
  known : ∀i,a i=numbers (D.P i) (LateUniformProbeFamily.width N)
  form : SourceForm D
  pos : 0<N
  bits : List Bool

namespace Stage
variable (s : Stage k N)
def capture := BitPrivatePaidPublic.capture s.D s.a s.rh s.grh s.pos s.bits
def family := BitPublicResidentField.family s.D s.out s.a s.known
def mark := markWidthWith k N s.n s.m s.a

structure Panel where
  start : ℕ
  obs : List (ℕ×ℕ)
  kept : List (ℕ×PrivateWordProduct.Records)
  scalars : List (ℕ×PrivateChronological.Row N)
  middle : List Bool
  log : Returned (Raw (k:=k) (N:=N))
  hit : s.capture=(some (start,.returned obs kept .rows scalars),middle)
  slots : readSlotsWith k N kept=some log

variable {s} (p : s.Panel)

def Panel.rows := numericalRows k N p.log
def Panel.piv :=
  (pivot s.D s.rh s.grh 0 (mount k N) s.a s.form
    (needed (k:=k) (N:=N) (mount k N) p.log) p.middle).2

theorem Panel.bounds :
    p.scalars.length≤BitPrivateInitializedSlot.raw k N ∧
    (∀ x∈p.scalars,x.1<BitPrivateInitializedSlot.raw k N) ∧
    (p.scalars.map Prod.fst).Pairwise (·<·) := by
  let fuel := BitPrivateInitializedSlot.raw k N
  let draw := KalaiBinaryClassCursor.accepted s.rh s.grh N (BitPrivateCachedOutput.drawLimits N fuel)
  let cap := BitPrivateInitializedSlot.caps k N (BitPrivateInitializedSlot.columns k N s.n s.m s.a)
  let screen : BitPrivateDirectDriver.Screen N := fun _=>BitPrivatePaidScreen.mount s.D s.a s.rh s.grh s.pos
  have h := BitYBackend.run_prefix draw screen cap fuel s.bits
    (p.start,.returned p.obs p.kept .rows p.scalars) (congrArg Prod.fst p.hit)
  have ord := run_order draw screen cap fuel s.bits
    (p.start,.returned p.obs p.kept .rows p.scalars) (congrArg Prod.fst p.hit)
  simp only [BitYBackend.Prefix,zero_add] at h
  simp only [Ordered] at ord
  exact ⟨h.1,h.2,ord.1⟩

def Panel.call (ws : PivotData s.D) (suffix : List Bool)
    (arrive : p.piv=some (.row ws,suffix)) (marks : List (ℕ×ZMod 2)) : Call k N :=
  ⟨s.n,s.m,s.dn,s.dm,s.D,s.out,s.rh,s.grh,s.a,s.known,s.form,p.log,ws,suffix,
    ⟨s.pos,s.bits,p.start,p.obs,p.kept,p.scalars,p.middle,p.hit,p.slots,arrive⟩,marks⟩

def Paid (x : Call k N) (j : ℕ) (tail : List Bool) : Prop :=
  let q := BitFlagMountedCall.build 0 x.F x.archive.privateRows x.archive.pivotRows
  (BitSparsePaidMounted.solve q.1.2 j x.tail).value=some (some x.payload,tail)

def Completed (z : Final k N) (d : Factor N) : Prop :=
  (BitPublicFinalClock.finish 0 z.call.archive z.call.F z.start z.scalars z.call.payload).1=some d

def Panel.Backend (d : Factor N) (tail : List Bool) : Prop :=
  ∃ ws suffix, ∃ arrive : p.piv=some (.row ws,suffix), ∃ marks, ∃ z : Final k N,
    z.call=p.call ws suffix arrive marks ∧ z.start=p.start ∧ z.scalars=p.scalars ∧
    (z.scalars.map Prod.fst).Pairwise (·<·) ∧ Paid z.call s.mark tail ∧ Completed z d

theorem Panel.backend {ws : PivotData s.D} {suffix tail : List Bool}
    {f : Family N N.size} {ps : PivotRows N.size} {marks : List (ℕ×ZMod 2)} {d : Factor N}
    (arrive : p.piv=some (.row ws,suffix))
    (reply : BitXUncut.archive s.family p.rows (pack s.D ws) s.mark suffix=some (.row (f,ps,marks),tail))
    (done : (BitPublicFinalClock.finish 0 ⟨p.rows,ps⟩ f p.start p.scalars marks).1=some d) :
    p.Backend d tail := by
  obtain ⟨len,indices,ord⟩ := p.bounds
  obtain ⟨rfl,rfl,dense⟩ := BitYBackend.archive_length _ _ _ _ _ _ _ _ reply
  let x := p.call ws suffix arrive marks
  let z : Final k N := ⟨x,p.start,p.scalars,len,indices,dense⟩
  refine ⟨ws,suffix,arrive,marks,z,rfl,rfl,rfl,ord,?_,done⟩
  unfold BitXUncut.archive at reply
  obtain ⟨⟨_|m,u⟩,ok,h⟩ := Option.map_eq_some_iff.mp reply
  · cases h
  · cases h
    exact ok

end Stage
end BitTape.PreHit.Main
#print axioms BitTape.PreHit.Main.Stage.Panel.backend
