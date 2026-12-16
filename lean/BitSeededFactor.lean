module

public import ReachedEveryProbeTable
public import RoughSourcedProbeCursor

@[expose] public section

/-! Astra 6.2. A seeded numerical epoch returns a checked proper divisor.
The actual initial field records, returned probes and private computation
share the source of random bits. A factor found during setup is preserved.
No coprime factorization or global probe-separation test is an input. -/
noncomputable section
namespace BitSeededFactor
open MainInternalChildLoop (Outcome)
open RoughSourcedProbeCursor (data certify Certificate)
open LateOpenedFieldColumns (Seed)
open FifthIncoming (envSize)
open FifthIncomingNormalization (M)
open LateAuxiliarySchedule (fieldHeight)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 24000

variable {k N n m : ℕ} [NeZero N]
variable (test : ℕ→Bool) (correct : ∀p,test p=true ↔ p.Prime)
variable (S : Seed N n (M N)) (T : Seed N m (fieldHeight k N))
variable (large : 64≤N.size) (jp : 0<N.size) (env : 0<envSize (M N)) (pool : 0<envSize (fieldHeight k N))
variable (widths : ∀i : NativeMixedLedger.FieldSlot N.size,
  NativeMixedPrepared.Family.width (N:=N) i≤LateUniformProbeFamily.width N)

abbrev Hit (N : ℕ) := LiteralPublicFactorJoin.Factor N
abbrev Phase (N : ℕ) := RoughSourcedProbeCursor.Phase (Option (Hit N))
def success {N : ℕ} (out : Phase N) := out.map (fun e=>(e.1.isSome,e.2))

def run (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (C d : ℕ) (bits : List Bool) : Phase N :=
  RoughSourcedProbeCursor.dispatch test correct S T large jp env pool widths none some
    (fun D table rest=>some (ReachedEveryProbeTable.run D table rh grh C d rest)) bits

theorem projected (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (C d : ℕ) (bits : List Bool) :
    success (run test correct S T large jp env pool widths rh grh C d bits)=
    RoughSourcedProbeCursor.run test correct S T large jp env pool widths
      (fun D table rest=>success (some (ReachedEveryProbeTable.run D table rh grh C d rest))) bits := by
  unfold run RoughSourcedProbeCursor.run RoughSourcedProbeCursor.dispatch RoughSourcedProbeCursor.dispatchReached
  dsimp only
  split <;> try rfl
  rename_i records tail reached
  let D := data S T large jp env pool widths records
    (certify test correct S T large jp env pool reached)
  unfold RoughSourcedProbeCursor.probeStage
  dsimp only
  generalize RoughProbeFamilyReader.runCursor D.P test correct tail = cursor
  rcases cursor with _|⟨out,tail⟩
  · rfl
  · cases out <;> rfl

end BitSeededFactor
set_option linter.hashCommand false in
#print axioms BitSeededFactor.projected
