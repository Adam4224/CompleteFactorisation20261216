module

public import BitXCursorCore
public import ReachedEveryProbeTable

@[expose] public section

/-! A stopped reader for the factor-valued private/public continuation.
Its class requests use the actual class sampler on sufficiently long words. -/
noncomputable section
namespace BitXCursor

open FairStoppedSuffix FairStoppedSuffix.Reader FairCursorLaw
open KalaiClassLaw (Reduced)
open ReachedVerifiedFactorOutput (OutputPlan)

def outputReader {α β : Type} (failure : β) (draw : Reader (Option α)) :
    {n : ℕ} → OutputPlan α β n → Reader β
  | _, .stop a => .done a
  | _, .flip l r => .draw (outputReader failure draw l) (outputReader failure draw r)
  | _, .ask next => draw.bind fun z =>
      z.elim (.done failure) (fun a => outputReader failure draw (next a))

theorem output_fits {α β : Type} {n : ℕ} (failure : β)
    {r : Reader (Option α)} {p : Cursor (Option α)} (same : fits r p)
    (tree : OutputPlan α β n) :
    fits (outputReader failure r tree) (OutputPlan.run failure p tree) := by
  induction tree with
  | stop a => exact pure_fits a
  | flip l r hl hr =>
    obtain ⟨A,ha⟩ := hl
    obtain ⟨B,hb⟩ := hr
    refine ⟨max A B+1,fun w room => ?_⟩
    cases w with
    | nil => simp at room
    | cons b w =>
      simp only [List.length_cons] at room
      cases b with
      | false => exact ha w (by omega)
      | true => exact hb w (by omega)
  | ask next ih =>
    apply bind_fits r p same
    intro z
    cases z with
    | none => exact pure_fits failure
    | some a => exact ih a

theorem class_draw (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (k N : ℕ) :
    ∃ r : Reader (Option (Reduced N)), fits r (ReachedEveryProbeTable.classDraw rh grh k N) := by
  let limits := ReachedEveryProbeTable.classBudget k N
  obtain ⟨r,hr,_⟩ := NativeClassProposal.native rh grh N limits
  exact ⟨FairFiniteRetry.retry r limits.outer, FairFiniteRetry.native hr limits.outer⟩

def afterProbes {k N n m : ℕ} [NeZero N] (D : LateOpenedProbePayoff.Data k N n m) (out : D.Probes)
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (C d : ℕ)
    (r : Reader (Option (Reduced N))) : Reader (Option (ReachedVerifiedFactorOutput.Factor N)) :=
  outputReader none r (ReachedVerifiedFactorOutput.plan (ReachedEveryProbeTable.slot D out rh grh C d)
    (ReachedEveryProbeTable.caps D out) (ReachedEveryProbeTable.publicReader D out rh grh))

theorem afterProbes_agrees {k N n m : ℕ} [NeZero N]
    (D : LateOpenedProbePayoff.Data k N n m) (out : D.Probes)
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (C d : ℕ)
    {r : Reader (Option (Reduced N))} (same : fits r (ReachedEveryProbeTable.classDraw rh grh k N)) :
    Agrees (afterProbes D out rh grh C d r) (fun w => some (ReachedEveryProbeTable.run D out rh grh C d w)) :=
  of_fits (output_fits none same _)

end BitXCursor

set_option linter.hashCommand false in
#print axioms BitXCursor.afterProbes_agrees
