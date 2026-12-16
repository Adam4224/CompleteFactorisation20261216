module

public import BitChargedSetup
public import BitDirectJoinedPaidAttempt
public import Batteries.Tactic.OpenPrivate

@[expose] public section

/-! One public setup interface for the uncut execution. The continuation
receives the actual table, its form equality and the accepted auxiliary
rows together. No room premise is needed for this value comparison. -/
namespace BitXSetup
open BitDenseSeededWatchdog (Runtime)
open BitDirectJoinedPaidAttempt (supports)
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

theorem reachedSupports {k N n m : ℕ} [NeZero N] (ready : BitPublicAttempt.Ready k N)
    (S : Seed N n (M N)) (T : Seed N m (fieldHeight k N))
    (test : ℕ→Bool) (correct : ∀p,test p=true↔p.Prime) {bits tail : List Bool}
    {p : RoughFieldProbeComposition.Records n m}
    (seen : RoughSourcedProbeCursor.initial (k:=k) test S T bits=some (.row p,tail)) :
    0<envSize (M N) ∧ 0<envSize (fieldHeight k N) :=
  supports ready S T test correct seen

variable {k N n m : ℕ} [NeZero N] (S : Seed N n (M N)) (T : Seed N m (fieldHeight k N))
  (large : 64≤N.size) (jp : 0<N.size) (env : 0<envSize (M N)) (pool : 0<envSize (fieldHeight k N))
  (widths : ∀ i : FieldSlot N.size, NativeMixedPrepared.Family.width (N:=N) i≤LateUniformProbeFamily.width N)
  (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (p : Records n m)
  (ok : RoughSourcedProbeCursor.Certificate S T large jp env pool p)

local notation "D" => RoughSourcedProbeCursor.data S T large jp env pool widths p ok

theorem charged_with_eq (A C d : ℕ) (tape : List Bool)
    (next : Runtime D (Option (Factor N) × List Bool))
    (agree : ∀ probes table sound form same rows tail,
      next probes table sound form same rows tail =
        ReachedEveryProbeTable.run D probes rh grh C d tail) :
    (BitChargedSetup.charged S T large jp env pool widths rh grh p ok A tape next).1 =
      RoughSourcedProbeCursor.probeStage NativeLiteralPrimeTest.test (NativeLiteralPrimeTest.correct rh grh)
        S T large jp env pool widths none p ok
        (fun data probes rest => some (ReachedEveryProbeTable.run data probes rh grh C d rest)) tape := by
  rw [BitChargedSetup.charged_eq]
  apply BitDenseSeededWatchdog.collect_with_eq
  exact fun probes rest _ => agree probes _ _ _ _ _ rest

end BitXSetup

set_option linter.hashCommand false in
#print axioms BitXSetup.charged_with_eq
