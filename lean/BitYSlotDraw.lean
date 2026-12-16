module

public import BitYSlotStep
public import BitYLastFirst
public import BitYClassUse

@[expose] public section

/-! The next fresh class is drawn from precisely the unconsumed suffix.
Failure pays for a terminal reply. Success enters the chronological step. -/
namespace BitYSlotControl
open BitXCode BitYCost BitYSeedBuild BitYSparseCode
open BitXCode (index)
open BitYLast.Private (dispatch no_class has_class)
open BitYClassRetry (Result answer)
open KalaiClassLaw (Reduced)
noncomputable section
set_option maxRecDepth 36000
set_option maxHeartbeats 8500000

theorem actual : live = T.app (dispatch participate).lam ((index 14).app (index 0)) := rfl

noncomputable def after (env w u t : T) :=
  push u participate (push (.pair (.pair u .nil) t) (dispatch participate) (push w live env))

variable {N i K n : ℕ} {d g a p e cap b c f z : T} {w t : List Bool}

theorem tried (r : Option (Reduced N) × List Bool) (call : Call d (.bits w) z i)
    (h : Result r z)
    (ok : ∀ y u, r.1=some y → answer y u →
      ∃ v, Within participate (after (reached live d g a p e cap n b c f) (.bits w) u (.bits r.2)) v K) :
    ∃ v, Call (.pair live (reached live d g a p e cap n b c f)) (.bits w) v (i+K+550) := by
  let x := push (.bits w) live (reached live d g a p e cap n b c f)
  have step := call.run (idx 14 d (env:=x) rfl) (idx 0 (.bits w) (env:=x) rfl)
  obtain ⟨_,rfl,out⟩ := h
  rcases out with ⟨_,rfl⟩|⟨y,u,eq,rfl,rep⟩
  · refine ⟨.pair .nil (.bits r.2),Call.body ?_⟩
    change Within live x _ _
    rw [actual]
    exact (Within.app .lam step (no_class x participate _)).mono (by omega)
  · obtain ⟨v,o⟩ := ok y u eq rep
    refine ⟨v,Call.body ?_⟩
    change Within live x v _
    rw [actual]
    exact (Within.app .lam step (has_class (r:=participate) (ρ:=x) (u:=u) (w:=.bits r.2) o)).mono (by omega)

end
end BitYSlotControl
#print axioms BitYSlotControl.tried
