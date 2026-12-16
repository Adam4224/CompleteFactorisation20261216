module

public import BitZSlot
public import BitZDeadline

@[expose] public section

/-! Trace equality at a slot boundary includes the returned divisor
and exact unused suffix, even after failed attempts and timeouts. -/
namespace BitZSlot
open BitXHeap BitXStop BitXInterface BitEpochCostCutoff FairRestartDeadline
open PrintedDovetailRound (Factor)
set_option maxHeartbeats 2300000

variable {r l : ℕ}

theorem once (P : Program r l) (N j f b : ℕ) (w : Word) (enough : b ≤ w.length) :
    ((root P N j f).resume b (root P N j f)).read w =
      BitZDeadline.after (root P N j f) b w (debit P N j f b w) :=
  BitZDeadline.segment (checked_unit P) (root P N j f)
    (⟨start P N j,(start_valid P N j).1⟩ : Checked r l N) f b w enough

theorem restart (P : Program r l) (N j f b : ℕ) (w : Word) (m : RAM) (enough : b ≤ w.length) :
    let z := execute P N j f b w m
    ∃ x, ((root P N j f).resume b (root P N j f)).read w = some (x,z.tail) ∧
      z.result = x.map Subtype.val := by
  induction b using Nat.strong_induction_on generalizing w m with
  | ind b ih =>
    let a := segment P N j f b w m
    let y := debit P N j f b w
    have h : Account r N j f b w y a := account P N j f b w m
    have stop : (a.result.isSome || decide (b ≤ a.used)) =
        (y.result.isSome || decide (b ≤ y.paid)) := by simp only [h.result,h.used,Option.isSome_map]
    rw [execute]
    dsimp only
    rw [once P N j f b w enough]
    unfold BitZDeadline.after
    dsimp only
    rw [← stop]
    split
    · exact ⟨y.result,by rw [h.tail],h.result⟩
    · rename_i go
      change ¬(a.result.isSome || decide (b ≤ a.used)) = true at go
      simp only [Bool.or_eq_true,decide_eq_true_eq,not_or] at go
      have le := h.le
      have eq := h.used
      have rest : b-a.used-1 ≤ a.tail.length := by rw [h.tail,List.length_drop]; omega
      obtain ⟨x,obs,ans⟩ := ih (b-a.used-1) (by omega) a.tail a.mem rest
      refine ⟨x,?_,ans⟩
      change ((root P N j f).resume (b-y.paid-1) (root P N j f)).read (w.drop y.draws) =
        some (x,(execute P N j f (b-a.used-1) a.tail a.mem).tail)
      rw [← h.used,← h.tail]
      exact obs

end BitZSlot

set_option linter.hashCommand false in
#print axioms BitZSlot.restart
