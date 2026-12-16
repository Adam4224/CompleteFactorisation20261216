module

public import BitProbePaidCursor
public import BitPrepCaller
public import BitDenseSeededWatchdog
public import Batteries.Tactic.OpenPrivate
import all BitDenseSeededWatchdog

@[expose] public section

/-! Both local prices are attached to the same accepted numerical
records. The probe counter stays observable on failure. The terminal
charges preparation only on its reached private state. -/
namespace BitChargedSetup
open BitDenseSeededWatchdog (Runtime collect fits)
open private readProbes_eq from BitDenseSeededWatchdog
open BitDenseSeededWatchdog (known exactForm auxAccepted proposals)
open NativeMixedLedger (FieldSlot)
open RoughReachedSetupData (ProbeNumbers)
open LateOpenedProbePayoff (Data)
open LateOpenedFieldColumns (Seed)
open FifthIncoming (envSize)
open FifthIncomingNormalization (M)
open LateAuxiliarySchedule (fieldHeight)
open ReachedVerifiedFactorOutput (Factor)
open RoughFieldProbeComposition (Records)

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000

variable {k N n m : ℕ} [NeZero N] (S : Seed N n (M N)) (T : Seed N m (fieldHeight k N))
  (large : 64≤N.size) (jp : 0<N.size) (env : 0<envSize (M N)) (pool : 0<envSize (fieldHeight k N))
  (widths : ∀ i : FieldSlot N.size, NativeMixedPrepared.Family.width (N:=N) i≤LateUniformProbeFamily.width N)
  (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (p : Records n m)
  (ok : RoughSourcedProbeCursor.Certificate S T large jp env pool p)

local notation "D" => RoughSourcedProbeCursor.data S T large jp env pool widths p ok
local notation "F" => BitIntegerProbeCursor.recordForm p ok.size
local notation "a" => BitPrivateInitializedSlot.cache N F (LateUniformProbeFamily.width N)


local notation "indexed" => proposals S T large jp env pool widths p ok
local notation "agrees" => exactForm S T large jp env pool widths p ok
local notation "cert" => known S T large jp env pool widths p ok
local notation "rows" => auxAccepted S T large jp env pool widths p ok

def charged (A : ℕ) (tape : List Bool) (next : Runtime D (Option (Factor N) × List Bool)) :
    RoughSourcedProbeCursor.Phase (Option (Factor N)) × ℕ :=
  let table := a
  let q := BitProbePaidCursor.family indexed F agrees table cert
    (NativeLiteralPrimeTest.correct rh grh) A tape
  (q.1.map (fun (out,tail) => out.elim (none,tail)
    (fun probes => next probes table cert F agrees rows tail)),q.2)

theorem charged_eq (A : ℕ) (tape : List Bool) (next : Runtime D (Option (Factor N) × List Bool)) :
    (charged S T large jp env pool widths rh grh p ok A tape next).1 =
      collect S T large jp env pool widths rh grh p ok tape next := by
  simp only [charged,collect,readProbes_eq S T large jp env pool widths rh grh p ok]
  apply congrArg (Option.map _)
  exact BitProbePaidCursor.family_value indexed F agrees a cert
    (NativeLiteralPrimeTest.correct rh grh) A tape

theorem charged_bound (A : ℕ) (tape : List Bool) (next : Runtime D (Option (Factor N) × List Bool)) :
    (charged S T large jp env pool widths rh grh p ok A tape next).2 ≤
      (∑ i : FieldSlot N.size, BitProbePaidCursor.fieldCap A N (F i) (a i))+N.size+2 :=
  BitProbePaidCursor.family_bound indexed F agrees a cert
    (NativeLiteralPrimeTest.correct rh grh) A tape

def stage (pos : 0<N) (A left pages : ℕ) (tape : List Bool) :=
  charged S T large jp env pool widths rh grh p ok A tape
    (fun probes table sound form _ _ rest =>
      BitPrepCaller.continued D probes table sound form rh grh pos A left pages rest)

def room (pos : 0<N) (A left pages : ℕ) (tape : List Bool) : Prop :=
  fits S T large jp env pool widths rh grh p ok tape
    (fun probes table sound form _ _ rest =>
      BitDenseSeededPaidTerminal.reachedFits D probes table sound form rh grh pos A left
        (BitPublicPrepRate.prep k N pages) rest ∧
      BitPrepCaller.room D probes table sound form rh grh pos A left pages rest)

theorem stage_eq (pos : 0<N) (big : 16≤M N) (A left pages C d : ℕ) (tape : List Bool)
    (fit : room S T large jp env pool widths rh grh p ok pos A left pages tape) :
    (stage S T large jp env pool widths rh grh p ok pos A left pages tape).1 =
      RoughSourcedProbeCursor.probeStage NativeLiteralPrimeTest.test (NativeLiteralPrimeTest.correct rh grh)
        S T large jp env pool widths none p ok
        (fun data probes rest => some (ReachedEveryProbeTable.run data probes rh grh C d rest)) tape := by
  unfold stage
  rw [charged_eq]
  apply BitDenseSeededWatchdog.collect_with_eq
  intro probes tail seen
  have h := fit probes tail seen
  exact BitPrepCaller.continued_eq D probes a cert F rh grh pos agrees rows A left pages C d
    big tail h.1 h.2

end BitChargedSetup
set_option linter.hashCommand false in
#print axioms BitChargedSetup.stage_eq
set_option linter.hashCommand false in
#print axioms BitChargedSetup.charged_bound
