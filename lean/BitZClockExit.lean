module

public import BitZClockHeap

@[expose] public section

/-! Labels reachable after the evaluator returns cannot lead back to its
exit label. Thus stopping at its first visit implements the proven prefix. -/
namespace BitZClock
open BitXHeap BitXHeap.Tree BitXCode
open BitYBatch (program labels oldPc output_code dispatch_code)
open BitXCursor.Heap (WrapperLabels)
set_option maxHeartbeats 2000000

def Tail (i : Fin WrapperLabels) : Prop := 37 ≤ i.val ∧ i.val ≤ 55 ∨ 64 ≤ i.val ∧ i.val ≤ 65
def Past (p : T) (pc : Fin (labels p)) : Prop := ∃ i, Tail i ∧ pc = oldPc p i

variable {p : T} {s t : State 32 (labels p)}

def targets (p : T) : Op 32 (labels p) → Prop
  | .act _ j => Past p j
  | .test _ j k | .equal _ _ j k => Past p j ∧ Past p k
  | _ => True

theorem leave (h : step (program p) s = .work 0 t)
    (ok : targets p ((program p).code s.pc)) : Past p t.pc := by
  unfold step at h
  cases op : (program p).code s.pc <;> rw [op] at h ok <;>
    simp only [dispatch,targets,BitEpochCostCutoff.Instruction.work.injEq,true_and] at h ok
  all_goals first | contradiction | subst t
  · rw [BitXCursor.Heap.act_pc]
    exact ok
  all_goals dsimp only; split <;> first | exact ok.2 | exact ok.1

theorem past_targets (h : Past p s.pc) : targets p ((program p).code s.pc) := by
  obtain ⟨i,hi,e⟩ := h
  rw [e,output_code p i hi]
  unfold Tail at hi
  rcases i with ⟨i,lt⟩
  dsimp only at hi
  have cases' : i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 64 ∨ i = 65 := by omega
  rcases cases' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨38,by unfold Tail; decide,rfl⟩
  · exact ⟨⟨39,by unfold Tail; decide,rfl⟩,⟨64,by unfold Tail; decide,rfl⟩⟩
  · exact ⟨40,by unfold Tail; decide,rfl⟩
  · exact ⟨41,by unfold Tail; decide,rfl⟩
  · exact ⟨⟨42,by unfold Tail; decide,rfl⟩,⟨49,by unfold Tail; decide,rfl⟩⟩
  · exact ⟨43,by unfold Tail; decide,rfl⟩
  · exact ⟨44,by unfold Tail; decide,rfl⟩
  · exact ⟨45,by unfold Tail; decide,rfl⟩
  · exact ⟨46,by unfold Tail; decide,rfl⟩
  · exact ⟨47,by unfold Tail; decide,rfl⟩
  · exact ⟨41,by unfold Tail; decide,rfl⟩
  · exact True.intro
  · exact ⟨⟨50,by unfold Tail; decide,rfl⟩,⟨65,by unfold Tail; decide,rfl⟩⟩
  · exact ⟨51,by unfold Tail; decide,rfl⟩
  · exact ⟨52,by unfold Tail; decide,rfl⟩
  · exact ⟨⟨53,by unfold Tail; decide,rfl⟩,⟨54,by unfold Tail; decide,rfl⟩⟩
  · exact ⟨55,by unfold Tail; decide,rfl⟩
  · exact ⟨55,by unfold Tail; decide,rfl⟩
  · exact ⟨49,by unfold Tail; decide,rfl⟩
  · exact True.intro
  · exact True.intro

theorem no_return {n : ℕ} (run : Steps (program p) n s t) (h : Past p s.pc) :
    t.pc ≠ oldPc p 36 := by
  induction run with
  | refl =>
    obtain ⟨i,hi,eq⟩ := h
    intro e
    have val := congrArg Fin.val (eq.symm.trans e)
    change (BitXCursor.Heap.mountOps p).length + (128 + i.val) =
      (BitXCursor.Heap.mountOps p).length + (128 + 36) at val
    unfold Tail at hi
    omega
  | cons e _ ih => exact ih (leave e (past_targets h))

theorem before {n : ℕ} {u : State 32 (labels p)} (run : Steps (program p) n t u)
    (e : step (program p) s = .work 0 t) (exitLabel : u.pc = oldPc p 36) :
    s.pc ≠ oldPc p 36 := by
  intro eq
  apply no_return run _ exitLabel
  apply leave e
  rw [eq,dispatch_code]
  exact ⟨⟨37,by unfold Tail; decide,rfl⟩,⟨64,by unfold Tail; decide,rfl⟩⟩

end BitZClock
