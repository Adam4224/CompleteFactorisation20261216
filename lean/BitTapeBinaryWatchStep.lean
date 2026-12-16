module

public import BitTapeBinaryWatchCount

@[expose] public section

/-! One guarded physical step and its cleanup. Countdown traffic uses
the binary register while the journal moves by one record. -/
namespace BitTape.BinaryWatch
open Watch (Log Moves Move keep command entry back restored)
set_option maxRecDepth 18000
set_option maxHeartbeats 2800000
variable {I Q : Type} (M : Machine I Cell Q) (accept : Q → Bool) (restart : Option Q)
variable (w : Stream)

theorem tick (x : Watch.Inner I Q) (n : ℕ) (l : Log I) (h : M.stop x.control=false) :
    ((machine M accept restart).next w)^[2] (active x (n+1) l) =
      counting (M.next w x) (n+1) (entry M w x::l) false := by
  let m := Watch.surface x.tapes 0 l
  have e : enabled M x.control (heads (frame (Watch.surface x.tapes 0 l) (n+1)))=true := by
    rw [enabled,h,budget_pos];rfl
  have first : (machine M accept restart).next w (active x (n+1) l) =
      ⟨.inl (Watch.save (M.next w x).control (entry M w x)),
       Watch.actions (core (Watch.phase1 (command M w x) (grow (entry M w x)))) (frame m (n+1)),
       (M.next w x).cursor⟩ := by
    simp only [Machine.next,machine,active,lift,Watch.active,Watch.run,Bool.false_eq_true,ite_false,e,
      Bool.true_and,ite_true,h]
    rfl
  rw [Function.iterate_succ_apply,Function.iterate_one,first]
  change State.mk (.inr ((M.next w x).control,false,.inl (.scan false)) : PC I Q)
    (Watch.actions (core (Watch.phase2 (grow (entry M w x))))
      (Watch.actions (core (Watch.phase1 (command M w x) (grow (entry M w x))))
        (frame m (n+1)))) (M.next w x).cursor = _
  rw [core_act,core_act]
  unfold m Watch.surface
  rw [Watch.paired,grow_book]
  unfold counting
  rw [Watch.after_step M w x h]
  rfl

theorem untick (x : Watch.Inner I Q) (n : ℕ) (l : Log I) (d : Moves I) :
    ((machine M accept restart).next w)^[2] (clearing x n (d::l)) =
      counting (back M accept x d) n l true := by
  let u : Moves I := if keep M accept x.control then Watch.stay else d
  let m := Watch.surface x.tapes 0 (d::l)
  have read : Watch.read (inner (heads (frame (Watch.surface x.tapes 0 (d::l)) n)))=d :=
    Watch.read_log _ _ _ _
  have first : (machine M accept restart).next w (clearing x n (d::l)) =
      ⟨.inl (Watch.erase x.control),Watch.actions (core (Watch.phase1 u shrink)) (frame m n),x.cursor⟩ := by
    simp only [Machine.next,machine,clearing,lift,Watch.clearing,Watch.clean,Bool.false_eq_true,ite_false,
      Bool.toNat_false,Nat.add_zero,
      show Watch.spent (inner (heads (frame (Watch.surface x.tapes 0 (d::l)) n)))=true from rfl,
      ite_true,read]
    rfl
  rw [Function.iterate_succ_apply,Function.iterate_one,first]
  change State.mk (.inr (x.control,true,.inl (.scan true)) : PC I Q)
    (Watch.actions (core (Watch.phase2 shrink))
      (Watch.actions (core (Watch.phase1 u shrink)) (frame m n))) x.cursor = _
  rw [core_act,core_act]
  unfold m Watch.surface
  rw [Watch.paired,shrink_book]
  unfold counting Watch.back u
  split <;> rfl

theorem forward (x : Watch.Inner I Q) (n : ℕ) (l : Log I) (h : M.stop x.control=false) :
    (machine M accept restart).AtMost w (active x (n+1) l)
      (active (M.next w x) n (entry M w x::l)) (Countdown.period (n+1)) := by
  have a : (machine M accept restart).AtMost w (active x (n+1) l)
      (counting (M.next w x) (n+1) (entry M w x::l) false) 2 :=
    ⟨2,le_rfl,tick M accept restart w x n l h⟩
  exact (a.trans (down M accept restart w (M.next w x) n (entry M w x::l))).mono (by unfold Countdown.period;omega)

theorem backward (x : Watch.Inner I Q) (n : ℕ) (l : Log I) (d : Moves I) :
    (machine M accept restart).AtMost w (clearing x n (d::l))
      (clearing (back M accept x d) (n+1) l) (Countdown.period (n+1)) := by
  have a : (machine M accept restart).AtMost w (clearing x n (d::l))
      (counting (back M accept x d) n l true) 2 :=
    ⟨2,le_rfl,untick M accept restart w x n l d⟩
  exact (a.trans (up M accept restart w (back M accept x d) n l)).mono (by unfold Countdown.period;omega)

end BitTape.BinaryWatch
#print axioms BitTape.BinaryWatch.forward
#print axioms BitTape.BinaryWatch.backward
