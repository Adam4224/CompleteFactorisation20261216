module

public import BitXCursorOutput
public import BitXUncutStable

@[expose] public section

namespace BitXCursor

open BitXUncut (Stable stable_done)
open FairCursorLaw (Cursor)
open ReachedVerifiedFactorOutput (OutputPlan)
open KalaiClassLaw (Reduced)

theorem output_stable {α β : Type} {n B : ℕ} (pos : 0 < B) (failure : β)
    {p : Cursor (Option α)} (draw : Stable B (fun w => some (p w)))
    (tree : OutputPlan α β n) :
    Stable B (fun w => some (OutputPlan.run failure p tree w)) := by
  induction tree with
  | stop v => exact stable_done B v
  | flip l r hl hr =>
    intro w a z seen
    cases w with
    | nil =>
      have empty : ([] : List Bool) = z := congrArg Prod.snd (Option.some.inj seen)
      subst z
      refine ⟨[],rfl,?_⟩
      intro room
      simp only [List.length_nil] at room
      omega
    | cons b w =>
      cases b with
      | false =>
        obtain ⟨used,split,replay⟩ := hl w a z seen
        exact ⟨false :: used, congrArg (List.cons false) split, fun room x len => replay room x len⟩
      | true =>
        obtain ⟨used,split,replay⟩ := hr w a z seen
        exact ⟨true :: used, congrArg (List.cons true) split, fun room x len => replay room x len⟩
  | ask next ih =>
    let thenRun : Option α → Input β
      | none => fun w => some (failure,w)
      | some a => fun w => some (OutputPlan.run failure p (next a) w)
    have more (z : Option α) : Stable B (thenRun z) := by
      cases z with
      | none => exact stable_done B failure
      | some a => exact ih a
    have h := draw.bind more
    convert h using 1
    funext w
    rw [OutputPlan.run]
    obtain ⟨z,rest,eq⟩ : ∃ z rest, p w = (z,rest) := ⟨_,_,Prod.mk.eta.symm⟩
    cases z <;> simp only [FairCursorLaw.chain,eq,Option.bind_some,Option.elim,thenRun,
      FairCursorLaw.pureValue]

theorem afterProbes_stable {k N n m B : ℕ} [NeZero N] (pos : 0 < B)
    (D : LateOpenedProbePayoff.Data k N n m) (out : D.Probes)
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (C d : ℕ)
    (draw : Stable B (fun w => some (ReachedEveryProbeTable.classDraw rh grh k N w))) :
    Stable B (fun w => some (ReachedEveryProbeTable.run D out rh grh C d w)) :=
  output_stable pos none draw _

end BitXCursor
