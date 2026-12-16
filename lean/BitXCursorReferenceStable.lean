module

public import BitXCursorReference
public import BitXCursorOutputStable

@[expose] public section

/-! The reference preserves every returned suffix. A residual word long
enough for a single draw also preserves all earlier decisions when replaced. -/
namespace BitXCursor

open FairStoppedSuffix FairStoppedSuffix.Reader
open BitXUncut (Stable stable_done stable_read)
open MainInternalChildLoop (Outcome)
open RoughFieldProbeComposition (Records)
open LateOpenedFieldColumns (Seed)
open FifthIncoming (envSize)
open FifthIncomingNormalization (M)
open LateAuxiliarySchedule (fieldHeight)

set_option maxHeartbeats 2400000
set_option maxRecDepth 24000

section Setup

variable {k N n m B : ℕ} [NeZero N] {α : Type*}
variable (test : ℕ → Bool) (correct : ∀ p, test p = true ↔ p.Prime)
variable (S : Seed N n (M N)) (T : Seed N m (fieldHeight k N))
variable (large : 64 ≤ N.size) (jp : 0 < N.size)
variable (env : 0 < envSize (M N)) (pool : 0 < envSize (fieldHeight k N))
variable (widths : ∀ i : NativeMixedLedger.FieldSlot N.size,
  NativeMixedPrepared.Family.width (N := N) i ≤ LateUniformProbeFamily.width N)
variable (failed : α) (found : {a : ℕ // 1 < a ∧ a < N ∧ a ∣ N} → α)

local notation "DType" => LateOpenedProbePayoff.Data k N n m

private theorem setup_next_stable (after : (D : DType) → D.Probes → Input α)
    (same : ∀ D t, Stable B (after D t)) (reply : Outcome N (Records n m)) :
    Stable B (setupCursor test correct S T large jp env pool widths failed found after reply) := by
  cases reply with
  | failed => exact stable_done B _
  | factor a h => exact stable_done B _
  | row p =>
    rw [setupCursor]
    split
    · rename_i h
      unfold RoughSourcedProbeCursor.probeStage
      simp only [← RoughProbeFamilyReader.run_read]
      let D := RoughSourcedProbeCursor.data S T large jp env pool widths p
        (setup_certificate test correct S T large jp env pool h)
      have more (z : Option D.Probes) :
          Stable B (fun tail => z.elim (some (failed,tail)) (fun t => after D t tail)) := by
        cases z with
        | none => exact stable_done B _
        | some t => exact same D t
      exact (stable_read B (RoughProbeFamilyReader.run D.P test correct)).bind more
    · exact stable_done B _

theorem dispatch_stable (after : (D : DType) → D.Probes → Input α)
    (same : ∀ D t, Stable B (after D t)) :
    Stable B (RoughSourcedProbeCursor.dispatch test correct S T large jp env pool widths failed found after) := by
  rw [← dispatch_cursor_eq]
  have first : Stable B (RoughSourcedProbeCursor.initial (k := k) test S T) := by
    have equal : (RoughSetupDataCursor.reader (k := k) test S T).read =
        RoughSourcedProbeCursor.initial (k := k) test S T :=
      funext (RoughSetupDataCursor.read_eq (k := k) test S T)
    exact equal ▸ stable_read B (RoughSetupDataCursor.reader (k := k) test S T)
  exact first.bind (setup_next_stable test correct S T large jp env pool widths failed found after same)

theorem seeded_stable (pos : 0 < B) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (C d : ℕ)
    (draw : Stable B (fun w => some (ReachedEveryProbeTable.classDraw rh grh k N w))) :
    Stable B (BitSeededFactor.run test correct S T large jp env pool widths rh grh C d) :=
  dispatch_stable test correct S T large jp env pool widths none some
    (fun D t w => some (ReachedEveryProbeTable.run D t rh grh C d w))
    (fun D t => afterProbes_stable pos D t rh grh C d draw)

end Setup

theorem rough_stable_at {B : ℕ} (pos : 0 < B)
    (k N : ℕ) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (env : 0 < envSize (M N)) (pool : 0 < envSize (fieldHeight k N)) (C d : ℕ)
    (draw : Stable B (fun w => some (ReachedEveryProbeTable.classDraw rh grh k N w))) :
    Stable B (BitDirectJoinedPaidAttempt.rough_reference k N rh grh env pool C d) := by
  by_cases yes : BitPublicAttempt.guard k N = true
  · let ready := BitPublicAttempt.guard_iff.mp yes
    let _ := ready.neZero
    simpa only [rough_reference_true k N rh grh env pool C d yes] using
      (seeded_stable NativeLiteralPrimeTest.test (NativeLiteralPrimeTest.correct rh grh)
        (BitOrderedBaseSeed.mainSeed ready) (BitOrderedBaseSeed.auxiliarySeed ready)
        ready.2.1 ready.positiveBits env pool ready.widths pos rh grh C d draw)
  · simpa only [rough_reference_false k N rh grh env pool C d yes] using
      (stable_done B (none : Option (BitSeededFactor.Hit N)))

theorem reference_stable_at {B : ℕ} (enough : 0 < B)
    (k N : ℕ) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (env : 0 < envSize (M N)) (pool : 0 < envSize (fieldHeight k N)) (C d : ℕ)
    (draw : Stable B (fun w => some (ReachedEveryProbeTable.classDraw rh grh k N w))) :
    Stable B (BitDirectJoinedPaidAttempt.reference k N rh grh env pool C d) := by
  by_cases pos : 0 < N
  · have first : Stable B (PrintedSmallFactorNativeStages.readInput rh grh N pos) := by
      rw [PrintedSmallFactorNativeStages.actual, ← PrintedSmallFactorCursor.reader_eq]
      exact stable_read B _
    rw [reference_pos k N rh grh env pool C d pos]
    apply first.bind
    intro a
    cases a with
    | none => exact rough_stable_at enough k N rh grh env pool C d draw
    | some hit => exact stable_done B (some hit)
  · simpa only [reference_zero k N rh grh env pool C d pos] using
      (stable_done B (none : Option (BitSeededFactor.Hit N)))

end BitXCursor

set_option linter.hashCommand false in
#print axioms BitXCursor.reference_stable_at
