module

public import BitPrivateInitializedSlot
public import Batteries.Tactic.OpenPrivate

@[expose] public section

/-! One numerical metadata table is shared by all probe reads and the
private phase. In particular the private marker is read from that table. -/
namespace BitPrivateProbeCache

open RoughReachedSetupData (ProbeNumbers)
open NativeInitializedField (Proposal)
open NativeMixedLedger (FieldSlot)
open LateOpenedProbePayoff (Data)
open LateOpenedFieldColumns (Seed)
open FifthIncoming (envSize)
open FifthIncomingNormalization (M)
open LateAuxiliarySchedule (fieldHeight)
open RoughFieldProbeComposition (Records)
open BitIntegerProbeCursor (recordForm_value)
set_option maxHeartbeats 2100000
set_option maxRecDepth 11000

theorem valid_numbers {N n : ℕ} (P : Proposal N n) (w : ℕ)
    (a : ProbeNumbers) (same : a = RoughReachedSetupData.numbers P w) : BitIntegerProbeCursor.Exact P w a := by
  rw [same]
  obtain ⟨_,_,_,prec,count,cap⟩ := RoughReachedSetupData.numbers_exact P w
  exact ⟨prec,count,cap⟩

noncomputable def family {N k : ℕ} {n : FieldSlot k → ℕ} (P : (i : FieldSlot k) → Proposal N (n i))
    (F : (i : FieldSlot k) → FieldIncidences.Form (n i+2)) (same : ∀ i, F i = (P i).form)
    (a : FieldSlot k → ProbeNumbers)
    (cert : ∀ i, a i = RoughReachedSetupData.numbers (P i) (LateUniformProbeFamily.width N))
    (test : ℕ → Bool) (correct : ∀p,test p=true ↔ p.Prime) :=
  RoughProbeFamilyReader.optionCursor k (fun i =>
    BitIntegerProbeCursor.field (P i) (LateUniformProbeFamily.width N) test correct
      (F i) (same i) (a i) (valid_numbers (P i) _ (a i) (cert i)))

theorem family_eq {N k : ℕ} {n : FieldSlot k → ℕ} (P : (i : FieldSlot k) → Proposal N (n i))
    (F : (i : FieldSlot k) → FieldIncidences.Form (n i+2)) (same : ∀ i, F i = (P i).form)
    (a : FieldSlot k → ProbeNumbers)
    (cert : ∀ i, a i = RoughReachedSetupData.numbers (P i) (LateUniformProbeFamily.width N))
    (test : ℕ → Bool) (correct : ∀p,test p=true ↔ p.Prime) :
    family P F same a cert test correct = RoughProbeFamilyReader.runCursor P test correct := by
  unfold family RoughProbeFamilyReader.runCursor
  apply congrArg (RoughProbeFamilyReader.optionCursor k)
  funext i w
  exact BitIntegerProbeCursor.field_value (P i) _ test correct (F i) (same i) (a i)
    (valid_numbers (P i) _ (a i) (cert i)) w

variable {k N n m : ℕ} [NeZero N] (test : ℕ→Bool) (correct : ∀p,test p=true ↔ p.Prime)
  (S : Seed N n (M N)) (T : Seed N m (fieldHeight k N))
  (large : 64≤N.size) (jp : 0<N.size) (env : 0<envSize (M N))
  (pool : 0<envSize (fieldHeight k N))
  (widths : ∀i : FieldSlot N.size,
    NativeMixedPrepared.Family.width (N:=N) i≤LateUniformProbeFamily.width N)

abbrev After (k N n m : ℕ) [NeZero N] (α : Type*) :=
  (D : Data k N n m) → D.Probes → (a : FieldSlot N.size → ProbeNumbers) →
  (∀ i, a i = RoughReachedSetupData.numbers (D.P i) (LateUniformProbeFamily.width N)) →
  List Bool → RoughSourcedProbeCursor.Phase α

noncomputable def stage {α : Type*} (failed : α) (p : Records n m)
    (ok : RoughSourcedProbeCursor.Certificate S T large jp env pool p)
    (after : After k N n m α) (input : List Bool) : RoughSourcedProbeCursor.Phase α :=
  let D := RoughSourcedProbeCursor.data S T large jp env pool widths p ok
  let F := BitIntegerProbeCursor.recordForm p ok.size
  let a := BitPrivateInitializedSlot.cache N F (LateUniformProbeFamily.width N)
  let known := recordForm_value S T large jp env pool widths p ok
  let good := BitPrivateInitializedSlot.cache_eq D.P F known (LateUniformProbeFamily.width N)
  (family D.P F known a good test correct input).bind fun ⟨out,tail⟩ =>
    out.elim (some (failed,tail)) (fun table => after D table a good tail)

theorem stage_eq {α : Type*} (failed : α) (p : Records n m)
    (ok : RoughSourcedProbeCursor.Certificate S T large jp env pool p)
    (after : (D : Data k N n m) → D.Probes → List Bool → RoughSourcedProbeCursor.Phase α)
    (input : List Bool) :
    stage test correct S T large jp env pool widths failed p ok
      (fun D probes _ _ rest => after D probes rest) input =
      RoughSourcedProbeCursor.probeStage test correct S T large jp env pool widths failed p ok after input := by
  simp only [stage, family_eq, RoughSourcedProbeCursor.probeStage]

noncomputable def dispatch {α : Type*} (failed : α) (found : {d : ℕ // 1<d ∧ d<N ∧ d∣N} → α)
    (after : After k N n m α) (input : List Bool) : RoughSourcedProbeCursor.Phase α :=
  RoughSourcedProbeCursor.dispatchReached test S T failed found input fun p tail seen =>
    stage test correct S T large jp env pool widths failed p
      (RoughSourcedProbeCursor.certify test correct S T large jp env pool seen) after tail

theorem dispatch_eq {α : Type*} (failed : α) (found : {d : ℕ // 1<d ∧ d<N ∧ d∣N} → α)
    (after : (D : Data k N n m) → D.Probes → List Bool → RoughSourcedProbeCursor.Phase α)
    (input : List Bool) :
    dispatch test correct S T large jp env pool widths failed found
      (fun D probes _ _ rest => after D probes rest) input =
      RoughSourcedProbeCursor.dispatch test correct S T large jp env pool widths failed found after input := by
  simp only [dispatch, stage_eq, RoughSourcedProbeCursor.dispatch]

end BitPrivateProbeCache

set_option linter.hashCommand false in
#print axioms BitPrivateProbeCache.dispatch_eq
