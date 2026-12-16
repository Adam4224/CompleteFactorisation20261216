module

public import BitXHeapInvocation
public import BitInstructionEpoch

@[expose] public section

/-! A whole truncated invocation is one segment of a restart slot.
The remaining allowance is debited once for a reset. An answer on
the last permitted instruction is retained. -/
namespace BitZDeadline
open BitEpochCostCutoff BitXStop BitInstructionEpoch
open FairRestartDeadline FairStoppedSuffix
variable {α σ : Type} {next : σ → Instruction σ α}
set_option maxHeartbeats 1800000

def after (root : Epoch α) (b : ℕ) (w : List Bool) (z : Bill α) :
    Option (Option α × List Bool) :=
  let tail := w.drop z.draws
  if z.result.isSome || b ≤ z.paid then some (z.result,tail)
  else (root.resume (b-z.paid-1) root).read tail

theorem after_stop (root : Epoch α) (b : ℕ) (w : List Bool) (x : Option α) :
    (root.resume b (.finish x)).read w = after root b w ⟨0,0,x⟩ := by
  cases b <;> cases x <;> simp [after,Epoch.resume,Reader.read]

theorem after_work (root : Epoch α) (b : ℕ) (w : List Bool) (z : Bill α) :
    after root (b+1) w ⟨1+z.paid,z.draws,z.result⟩ = after root b w z := by
  simp [after,Nat.add_comm 1]

theorem after_fair (root : Epoch α) (b : ℕ) (c : Bool) (w : List Bool) (z : Bill α) :
    after root (b+1) (c::w) ⟨1+z.paid,1+z.draws,z.result⟩ = after root b w z := by
  simp [after,Nat.add_comm 1]

theorem segment (unit : UnitBody next) (root : Epoch α) (s : σ)
    (f b : ℕ) (w : List Bool) (enough : b ≤ w.length) :
    (root.resume b (compile next f f s)).read w = after root b w (bill next s (min b f) w) := by
  induction f generalizing s b w with
  | zero =>
    cases h : next s <;> simp only [compile,h,bill,Nat.min_zero,run,after_stop]
  | succ f ih =>
    have e := unit s
    cases h : next s with
    | halt a =>
      rw [compile,h,after_stop]
      cases b <;> simp [bill,run,h]
    | work x t =>
      rw [h] at e
      change x = 0 at e
      subst x
      cases b with
      | zero => simp [bill,compile,units,after,run,h,Epoch.resume,Reader.read]
      | succ b =>
        simp only [bill,compile,h,Nat.zero_add,Nat.succ_le_succ_iff,Nat.zero_le,
          ite_true,Nat.succ_sub_one,units,Epoch.resume,show min (b+1) (f+1) = min b f+1 by omega,run,after_work]
        exact ih t b w (by omega)
    | fair x l r =>
      rw [h] at e
      change x = 0 at e
      subst x
      cases b with
      | zero => simp [bill,compile,units,after,run,h,Epoch.resume,Reader.read]
      | succ b =>
        cases w with
        | nil => simp at enough
        | cons c w =>
          have le : b ≤ w.length := by simpa using enough
          cases c <;>
            simp only [bill,compile,h,Nat.zero_add,Nat.succ_le_succ_iff,Nat.zero_le,ite_true,
              Nat.succ_sub_one,units,Epoch.resume,show min (b+1) (f+1) = min b f+1 by omega,run,Reader.read,
              Bool.false_eq_true,ite_false,after_fair] <;>
            first | exact ih l b w le | exact ih r b w le

end BitZDeadline

set_option linter.hashCommand false in
#print axioms BitZDeadline.segment
