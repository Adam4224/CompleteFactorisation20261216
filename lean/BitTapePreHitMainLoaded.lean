module

public import BitTapePreHitMainStage
public import BitXUncut

@[expose] public section

/-! The probe family must have returned an actual table. A
failed probe cannot itself contribute a divisor. -/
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

open LateOpenedFieldColumns (Seed)
open FifthIncoming (envSize)
open FifthIncomingNormalization (M)
open RoughFieldProbeComposition (Records)
open BitDenseSeededWatchdog (proposals exactForm known)

variable [NeZero N]

structure Loaded (k N n m : ℕ) [NeZero N] where
  S : Seed N n (M N)
  T : Seed N m (fieldHeight k N)
  dn : n+2=mainDegree N
  dm : m+2=fieldDegree k N
  rh : RiemannHypothesis
  grh : CharacterAbel.GRH
  pos : 0<N
  large : 64≤N.size
  jp : 0<N.size
  env : 0<envSize (M N)
  pool : 0<envSize (fieldHeight k N)
  widths : ∀ i : FieldSlot N.size, NativeMixedPrepared.Family.width (N:=N) i≤LateUniformProbeFamily.width N
  p : Records n m
  ok : RoughSourcedProbeCursor.Certificate S T large jp env pool p
  tape : List Bool

namespace Loaded
variable (u : Loaded k N n m)
def D := RoughSourcedProbeCursor.data u.S u.T u.large u.jp u.env u.pool u.widths u.p u.ok
def forms := BitIntegerProbeCursor.recordForm u.p u.ok.size
def table := BitPrivateInitializedSlot.cache N u.forms (LateUniformProbeFamily.width N)
theorem sound : ∀i,u.table i=numbers (u.D.P i) (LateUniformProbeFamily.width N) :=
  known u.S u.T u.large u.jp u.env u.pool u.widths u.p u.ok

def probes : Option (Option u.D.Probes × List Bool) :=
  (BitProbePaidCursor.family
    (proposals u.S u.T u.large u.jp u.env u.pool u.widths u.p u.ok)
    u.forms (exactForm u.S u.T u.large u.jp u.env u.pool u.widths u.p u.ok)
    u.table u.sound (NativeLiteralPrimeTest.correct u.rh u.grh) 0 u.tape).1

def stage (a : u.D.Probes) (t : List Bool) : Stage k N :=
  ⟨n,m,u.dn,u.dm,u.D,a,u.rh,u.grh,u.table,u.sound,
    BitDenseSeededWatchdog.auxForm u.D u.forms,u.pos,t⟩

def Win (d : Factor N) (tail : List Bool) :=
  ∃ a t,u.probes=some (some a,t) ∧ (u.stage a t).Win d tail

def run :=
  (BitChargedSetup.charged u.S u.T u.large u.jp u.env u.pool u.widths u.rh u.grh u.p u.ok 0 u.tape
    (fun probes table sound form _ _ rest =>
      BitXUncut.continued u.D probes u.rh u.grh table sound form u.pos rest)).1

theorem run_eq :
    u.run=u.probes.map (fun (a,t) => a.elim (none,t) (fun r=>(u.stage r t).run)) := rfl

theorem run_win {d : Factor N} {tail : List Bool}
    (h : u.run=some (some d,tail)) : u.Win d tail := by
  rw [run_eq] at h
  obtain ⟨⟨_|a,t⟩,e,win⟩ := Option.map_eq_some_iff.mp h
  · cases win
  · exact ⟨a,t,e,(u.stage a t).run_win win⟩

end Loaded
end BitTape.PreHit.Main
#print axioms BitTape.PreHit.Main.Loaded.run_win
