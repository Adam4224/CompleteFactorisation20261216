module

public import BitTapePrivateSourceChildBudget

@[expose] public section

/-! Exit a suspended source traversal once at its root. The final
deterministic lap consumes the continuation marker and exports the reply. -/
noncomputable section
namespace BitTape.Private.Source
open BitXCode (T)
open TreeIO (state width)
open BitYFeasible (Small)

def finishPaid (D : T) (key out : T) :=
  TreeIO.bill bootCode key (requestState key .nil) true 20+
    Suspend.overhead scheduleCode (commitCode D) (returnState out .nil) .nil .nil out false false 30 60+5

theorem halt_paid {D key out : T} {B : Draw.Block Pair.Port} {w t : List Bool} {n : ℕ}
    (h : Run D B (requestState key .nil) (returnState out .nil) w t n) :
    ∃ u, w=u++t ∧ (program D B).Exec (state key true) (state out false) u (n+finishPaid D key out) := by
  obtain ⟨u,eq,r⟩ := h
  have done := (Suspend.idle B (schedule_back out .nil) (commit_back D (back_done out))).travel
    (BitTape.Private.Source.active_ne _)
  have full := (r.trans done).exit rfl
  rw [List.append_nil] at full
  have go := (TreeIO.one (boot key)).draw.seq full
  rw [List.nil_append] at go
  refine ⟨u,eq,go.mono ?_⟩
  unfold finishPaid Suspend.overhead Suspend.roundFee
  norm_num only [Nat.reduceAdd]
  omega

theorem finish_small {S : Type} {w : S→ℕ} {key out : S→T} (D : T)
    (a : Small w (fun s=>width (key s))) (b : Small w (fun s=>width (out s))) :
    Small w (fun s=>finishPaid D (key s) (out s)) := by
  have r : Small w (fun s=>width (requestState (key s) .nil)) := by
    simp only [requestState,TreeIO.pair_width,TreeIO.nil_width]
    exact (((Small.const _).add ((a.add (.const 1)).add (.const 1))).add (.const 1))
  have p : Small w (fun s=>width (returnState (out s) .nil)) := by
    simp only [returnState,TreeIO.pair_width,TreeIO.nil_width]
    exact (((Small.const _).add ((b.add (.const 1)).add (.const 1))).add (.const 1))
  exact ((TreeIO.small (b:=fun _=>true) bootCode a r (.const 20)).add
    (Suspend.overhead_small (a:=fun _=>false) (b:=fun _=>false) scheduleCode (commitCode D)
      p (.const 1) (.const 1) b (.const 30) (.const 60))).add (.const 5)

end BitTape.Private.Source
