module

public import Batteries.Tactic.OpenPrivate
public import BitDenseSeededState
public import BitProbeDenseCursor

@[expose] public section

/-! Stream the actual probe history using one mounted table of integer
metadata, forwarding the resident field forms on the identical suffix. -/
namespace BitDenseSeededWatchdog
open NativeMixedLedger (FieldSlot)
open RoughReachedSetupData (ProbeNumbers)
open LateOpenedProbePayoff (Data)
open LateOpenedFieldColumns (Seed)
open FifthIncoming (envSize)
open FifthIncomingNormalization (M)
open LateAuxiliarySchedule (fieldHeight)
open ReachedVerifiedFactorOutput (Factor)
open RoughFieldProbeComposition (Records)
open BitIntegerProbeCursor (recordForm_value)

set_option maxHeartbeats 1000000
set_option maxRecDepth 5600

abbrev Runtime {k N n m : ℕ} [NeZero N] (D : Data k N n m) (β : Sort _) :=
  (D).Probes → (a : FieldSlot N.size → ProbeNumbers) →
  (∀ i, a i=RoughReachedSetupData.numbers ((D).P i) (LateUniformProbeFamily.width N)) →
  (F : Forms N n m) → (∀ i, F i=((D).P i).form) →
  (∃ fs, (D).auxResult=.row fs) → List Bool → β

variable {k N n m : ℕ} [NeZero N] (S : Seed N n (M N)) (T : Seed N m (fieldHeight k N))
  (large : 64≤N.size) (jp : 0<N.size) (env : 0<envSize (M N)) (pool : 0<envSize (fieldHeight k N))
  (widths : ∀ i : FieldSlot N.size, NativeMixedPrepared.Family.width (N:=N) i≤LateUniformProbeFamily.width N)
  (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (p : Records n m)
  (ok : RoughSourcedProbeCursor.Certificate S T large jp env pool p)

local notation "D" => RoughSourcedProbeCursor.data S T large jp env pool widths p ok
local notation "F" => BitIntegerProbeCursor.recordForm p ok.size
local notation "a" => BitPrivateInitializedSlot.cache N F (LateUniformProbeFamily.width N)

theorem exactForm : ∀ i, F i=((D).P i).form := recordForm_value S T large jp env pool widths p ok

theorem known : ∀ i, a i=RoughReachedSetupData.numbers ((D).P i) (LateUniformProbeFamily.width N) :=
  BitPrivateInitializedSlot.cache_eq (D).P F (exactForm S T large jp env pool widths p ok)
    (LateUniformProbeFamily.width N)

theorem auxAccepted : ∃ fs,(D).auxResult=.row fs :=
  ⟨p.2.map RoughInitializedSetupPacket.Accepted.field,
    (RoughSourcedProbeCursor.erasure S T large jp env pool widths p ok).2.2.2.2⟩

/-- Reconstruct the proposal indices from the reached records. The analytic
support conditions occur only in proof fields, so they need no runtime values. -/
def proposals : (i : FieldSlot N.size) →
    NativeInitializedField.Proposal N (LateOpenedFamilyBudget.levels n m i) :=
  LateOpenedFamilyBudget.proposals
    { Q := p.1.Q
      r := p.1.r
      base := FifthSourcePairCase.fixed n p.1.Q p.1.r (S.base.c p.1.Q p.1.r) (S.base.e p.1.Q p.1.r)
      tape := p.1.coefficients
      anchor := ((D).P none).anchor
      binary := ((D).P none).binary
      binaryMonic := ((D).P none).binaryMonic
      binaryDegree := ((D).P none).binaryDegree }
    (fun j =>
      let row := p.2.get (Fin.cast ok.size.symm j)
      { Q := row.Q
        r := row.r
        base := FifthSourcePairCase.fixed m row.Q row.r (T.base.c row.Q row.r) (T.base.e row.Q row.r)
        tape := row.coefficients
        anchor := ((D).P (some j)).anchor
        binary := ((D).P (some j)).binary
        binaryMonic := ((D).P (some j)).binaryMonic
        binaryDegree := ((D).P (some j)).binaryDegree })

def readProbes (table : FieldSlot N.size→ProbeNumbers)
    (sound : ∀i,table i=RoughReachedSetupData.numbers ((D).P i) (LateUniformProbeFamily.width N)) :
    List Bool → Option (Option (D).Probes × List Bool) :=
  BitProbeDenseCursor.family (proposals S T large jp env pool widths p ok) F (exactForm S T large jp env pool widths p ok)
    table sound NativeLiteralPrimeTest.test (NativeLiteralPrimeTest.correct rh grh)

private theorem readProbes_eq (table : FieldSlot N.size→ProbeNumbers)
    (sound : ∀i,table i=RoughReachedSetupData.numbers ((D).P i) (LateUniformProbeFamily.width N)) :
    readProbes S T large jp env pool widths rh grh p ok table sound =
      RoughProbeFamilyReader.runCursor (D).P NativeLiteralPrimeTest.test (NativeLiteralPrimeTest.correct rh grh) :=
  BitProbeDenseCursor.family_value (D).P F (exactForm S T large jp env pool widths p ok)
    table sound NativeLiteralPrimeTest.test (NativeLiteralPrimeTest.correct rh grh)

def collect (tape : List Bool) (next : Runtime D (Option (Factor N) × List Bool)) :
    RoughSourcedProbeCursor.Phase (Option (Factor N)) :=
  let table := a
  let sound := known S T large jp env pool widths p ok
  (readProbes S T large jp env pool widths rh grh p ok table sound tape).map fun (out,tail) =>
    out.elim (none,tail) (fun probes => next probes table sound
      F (exactForm S T large jp env pool widths p ok) (auxAccepted S T large jp env pool widths p ok) tail)

def fits (tape : List Bool) (check : Runtime D Prop) : Prop :=
  let table := a
  let sound := known S T large jp env pool widths p ok
  ∀ probes tail, readProbes S T large jp env pool widths rh grh p ok table sound tape=some (some probes,tail) →
    check probes table sound F (exactForm S T large jp env pool widths p ok)
      (auxAccepted S T large jp env pool widths p ok) tail

set_option maxHeartbeats 480000 in
set_option maxRecDepth 2000 in
theorem collect_with_eq (C d : ℕ) (tape : List Bool) (next : Runtime D (Option (Factor N) × List Bool))
    (faithful : fits S T large jp env pool widths rh grh p ok tape
      (fun probes table sound form same rows tail => next probes table sound form same rows tail =
        ReachedEveryProbeTable.run D probes rh grh C d tail)) :
    collect S T large jp env pool widths rh grh p ok tape next =
      RoughSourcedProbeCursor.probeStage NativeLiteralPrimeTest.test (NativeLiteralPrimeTest.correct rh grh)
        S T large jp env pool widths none p ok (fun data probes rest => some (ReachedEveryProbeTable.run data probes rh grh C d rest)) tape := by
  simp only [collect,RoughSourcedProbeCursor.probeStage,readProbes_eq S T large jp env pool widths rh grh p ok]
  cases arrived : RoughProbeFamilyReader.runCursor (D).P NativeLiteralPrimeTest.test
      (NativeLiteralPrimeTest.correct rh grh) tape with
  | none => rfl
  | some packet =>
    obtain ⟨value,remaining⟩ := packet
    cases value with
    | none => rfl
    | some probes =>
      have found := (congrFun (readProbes_eq S T large jp env pool widths rh grh p ok
        a (known S T large jp env pool widths p ok)) tape).trans arrived
      exact congrArg some (faithful probes remaining found)

end BitDenseSeededWatchdog

set_option linter.hashCommand false in
#print axioms BitDenseSeededWatchdog.collect_with_eq
