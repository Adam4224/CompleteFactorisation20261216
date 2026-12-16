module

public import BitZAccount

@[expose] public section

/-! Execute a slot from arbitrary scratch memory. The remaining word
and RAM are passed directly to the next restart. The charge is the sum
of the physical receipts. The controller is priced separately. -/
namespace BitZSlot
open BitXHeap
variable {r l : ℕ}

structure Outcome where
  result : Option ℕ
  tail : Word
  mem : RAM
  charge : ℕ
  draws : ℕ
  attempts : ℕ

def execute (P : Program r l) (N j f b : ℕ) (w : Word) (m : RAM) : Outcome :=
  let a := segment P N j f b w m
  let paid := a.log.price r (width N j (min b f))
  if a.result.isSome || b ≤ a.used then
    ⟨a.result,a.tail,a.mem,paid,a.log.draws,1⟩
  else
    let z := execute P N j f (b-a.used-1) a.tail a.mem
    {z with charge := paid+z.charge, draws := a.log.draws+z.draws, attempts := 1+z.attempts}
termination_by b
decreasing_by
  simp only [Bool.or_eq_true,decide_eq_true_eq,not_or] at *
  omega

structure Metered (r N j f b : ℕ) (w : Word) (z : Outcome) : Prop where
  charge : z.charge ≤ (b+1)*fee r N j f
  draws : z.draws ≤ b
  attempts : z.attempts ≤ b+1
  tail : z.tail = w.drop z.draws

theorem metered (P : Program r l) (N j f b : ℕ) (w : Word) (m : RAM) :
    Metered r N j f b w (execute P N j f b w m) := by
  induction b using Nat.strong_induction_on generalizing w m with
  | ind b ih =>
    let a := segment P N j f b w m
    have acc := account P N j f b w m
    have cost : a.log.price r (width N j (min b f)) ≤ (a.used+1)*fee r N j f := by
      rw [show a.used = _ from acc.used]
      exact acc.price
    have used : a.used ≤ b := acc.used.trans_le acc.bound
    have bits : a.log.draws ≤ a.used := acc.draws.trans_le (acc.le.trans_eq acc.used.symm)
    have rest : a.tail = w.drop a.log.draws := acc.tail.trans (congrArg (List.drop · w) acc.draws.symm)
    rw [execute]
    dsimp only
    split
    · exact ⟨cost.trans (Nat.mul_le_mul_right _ (by omega)),bits.trans used,Nat.succ_pos _,rest⟩
    · rename_i go
      have lt : a.used < b := by
        change ¬(a.result.isSome || decide (b ≤ a.used)) = true at go
        simp only [Bool.or_eq_true,decide_eq_true_eq,not_or] at go
        omega
      let k := b-a.used-1
      let z := execute P N j f k a.tail a.mem
      have h : Metered r N j f k a.tail z := ih k (by unfold k; omega) _ _
      refine ⟨(Nat.add_le_add cost h.charge).trans ?_,?_,?_,?_⟩
      · rw [← Nat.add_mul]
        exact Nat.mul_le_mul_right _ (by unfold k; omega)
      · change a.log.draws + z.draws ≤ b
        have := h.draws
        unfold k at this
        omega
      · change 1+z.attempts ≤ b+1
        have := h.attempts
        unfold k at this
        omega
      · change z.tail = w.drop (a.log.draws+z.draws)
        rw [h.tail,rest,List.drop_drop]

end BitZSlot

set_option linter.hashCommand false in
#print axioms BitZSlot.metered
