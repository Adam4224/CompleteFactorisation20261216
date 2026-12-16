module

public import BitXCursorOutput
public import BitSeededFactor

@[expose] public section

/-! Compose the setup with the probes and the reached continuation. The only
evidence used to construct a setup certificate comes from the returned setup
records. -/
noncomputable section
namespace BitXCursor

open FairStoppedSuffix FairStoppedSuffix.Reader
open MainInternalChildLoop (Outcome)
open RoughFieldProbeComposition (Records Reached)
open LateOpenedFieldColumns (Seed)
open FifthIncoming (envSize)
open FifthIncomingNormalization (M)
open LateAuxiliarySchedule (fieldHeight)
open scoped Classical

set_option maxHeartbeats 2600000
set_option maxRecDepth 24000

variable {k N n m : ℕ} [NeZero N] {α : Type*}
variable (test : ℕ → Bool) (correct : ∀ p, test p = true ↔ p.Prime)
variable (S : Seed N n (M N)) (T : Seed N m (fieldHeight k N))
variable (large : 64 ≤ N.size) (jp : 0 < N.size)
variable (env : 0 < envSize (M N)) (pool : 0 < envSize (fieldHeight k N))
variable (widths : ∀ i : NativeMixedLedger.FieldSlot N.size,
  NativeMixedPrepared.Family.width (N := N) i ≤ LateUniformProbeFamily.width N)
variable (failed : α) (found : {a : ℕ // 1 < a ∧ a < N ∧ a ∣ N} → α)

local notation "Setup" => RoughSetupDataCursor.reader (k := k) test S T
local notation "DType" => LateOpenedProbePayoff.Data k N n m

include correct in
theorem setup_certificate {p : Records n m} (reached : Reached Setup (.row p)) :
    RoughSourcedProbeCursor.Certificate S T large jp env pool p := by
  obtain ⟨bits,tail,actual⟩ := reached
  exact RoughSourcedProbeCursor.certify test correct S T large jp env pool
    ((RoughSetupDataCursor.read_eq test S T bits).symm.trans actual)

def setupNext (following : (D : DType) → D.Probes → Reader α) :
    Outcome N (Records n m) → Reader α
  | .failed => .done failed
  | .factor a h => .done (found ⟨a,h⟩)
  | .row p =>
    if h : Reached Setup (.row p) then
      let D := RoughSourcedProbeCursor.data S T large jp env pool widths p
        (setup_certificate test correct S T large jp env pool h)
      (RoughProbeFamilyReader.run D.P test correct).bind fun z =>
        z.elim (.done failed) (following D)
    else .done failed

def setupCursor (after : (D : DType) → D.Probes → Input α) :
    Outcome N (Records n m) → Input α
  | .failed => fun w => some (failed,w)
  | .factor a h => fun w => some (found ⟨a,h⟩,w)
  | .row p =>
    if h : Reached Setup (.row p) then
      RoughSourcedProbeCursor.probeStage test correct S T large jp env pool widths failed p
        (setup_certificate test correct S T large jp env pool h) after
    else fun w => some (failed,w)

private theorem setup_next_agrees (following : (D : DType) → D.Probes → Reader α)
    (after : (D : DType) → D.Probes → Input α)
    (same : ∀ D t, Agrees (following D t) (after D t))
    (reply : Outcome N (Records n m)) :
    Agrees (setupNext test correct S T large jp env pool widths failed found following reply)
      (setupCursor test correct S T large jp env pool widths failed found after reply) := by
  cases reply with
  | failed => exact done _
  | factor a h => exact done _
  | row p =>
    rw [setupNext,setupCursor]
    by_cases h : Reached Setup (.row p)
    · simp only [dite_eq_left h]
      unfold RoughSourcedProbeCursor.probeStage
      let D := RoughSourcedProbeCursor.data S T large jp env pool widths p
        (setup_certificate test correct S T large jp env pool h)
      apply bind
        (next := fun z => z.elim (.done failed) (following D))
        (q := fun z tl => z.elim (some (failed,tl)) (fun t => after D t tl))
        (of_eq (funext (RoughProbeFamilyReader.run_read D.P test correct)))
      intro z
      cases z with
      | none => exact done _
      | some t => exact same _ t
    · rw [dite_eq_right h,dite_eq_right h]
      exact done _

theorem dispatch_cursor_eq (after : (D : DType) → D.Probes → Input α) :
    (fun w => (RoughSourcedProbeCursor.initial test S T w).bind
      fun (a,tail) => setupCursor test correct S T large jp env pool widths failed found after a tail) =
    RoughSourcedProbeCursor.dispatch test correct S T large jp env pool widths failed found after := by
  funext w
  unfold RoughSourcedProbeCursor.dispatch RoughSourcedProbeCursor.dispatchReached
  symm
  split
  · rename_i ret
    rw [ret]
    rfl
  · rename_i ret
    rw [ret]
    rfl
  · rename_i ret
    rw [ret]
    rfl
  · rename_i p tail ret
    have reached : Reached Setup (.row p) :=
      ⟨w,tail,(RoughSetupDataCursor.read_eq test S T w).trans ret⟩
    simp only [ret,Option.bind_some,setupCursor,dite_eq_left reached]

def dispatchReader (following : (D : DType) → D.Probes → Reader α) : Reader α :=
  (Setup).bind (setupNext test correct S T large jp env pool widths failed found following)

theorem dispatch_agrees (following : (D : DType) → D.Probes → Reader α)
    (after : (D : DType) → D.Probes → Input α)
    (same : ∀ D t, Agrees (following D t) (after D t)) :
    Agrees (dispatchReader test correct S T large jp env pool widths failed found following)
      (RoughSourcedProbeCursor.dispatch test correct S T large jp env pool widths failed found after) := by
  rw [← dispatch_cursor_eq]
  exact bind (of_eq (funext (RoughSetupDataCursor.read_eq (k := k) test S T)))
    (setup_next_agrees test correct S T large jp env pool widths failed found following after same)

theorem seeded_agrees (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (C d : ℕ) :
    ∃ r : Reader (Option (BitSeededFactor.Hit N)),
      Agrees r (BitSeededFactor.run test correct S T large jp env pool widths rh grh C d) := by
  obtain ⟨q,hq⟩ := class_draw rh grh k N
  let next (D : DType) (t : D.Probes) := afterProbes D t rh grh C d q
  refine ⟨dispatchReader test correct S T large jp env pool widths none some next,?_⟩
  exact dispatch_agrees test correct S T large jp env pool widths none some next
    (fun D t w => some (ReachedEveryProbeTable.run D t rh grh C d w))
    (fun D t => afterProbes_agrees D t rh grh C d hq)

end BitXCursor

set_option linter.hashCommand false in
#print axioms BitXCursor.seeded_agrees
