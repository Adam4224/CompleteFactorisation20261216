module

public import BitTapeWatchRule

@[expose] public section

/-! Advance one inner transition in two outer transitions, or undo one
journal entry in two outer transitions. No cleanup transition draws. -/
namespace BitTape.Watch
variable {I Q : Type} (M : Machine I Cell Q) (accept : Q → Bool) (w : Stream)

def command (x : Inner I Q) : Moves I :=
  let a := M.ask x.control (heads x.tapes)
  (M.table x.control (heads x.tapes) (if a then w x.cursor else false)).2

def entry (x : Inner I Q) : Moves I := inverse (command M w x) (heads x.tapes)

theorem after_step (x : Inner I Q) (h : M.stop x.control=false) :
    (M.next w x).tapes = actions (command M w x) x.tapes := by
  rw [Machine.next,h]
  rfl

theorem reverse_step (x : Inner I Q) (h : M.stop x.control=false) :
    actions (entry M w x) (M.next w x).tapes=x.tapes := by
  rw [after_step M w x h]
  exact cancel _ _

theorem tick (x : Inner I Q) (n : ℕ) (l : Log I) (h : M.stop x.control=false) :
    ((machine M accept).next w)^[2] (active x (n+1) l) =
      active (M.next w x) n (entry M w x::l) := by
  have e : enabled M x.control (heads (surface x.tapes (n+1) l))=true := by
    rw [enabled,h]
    rfl
  have first : (machine M accept).next w (active x (n+1) l) =
      ⟨save (M.next w x).control (entry M w x),
       actions (phase1 (command M w x) (grow (entry M w x))) (surface x.tapes (n+1) l),
       (M.next w x).cursor⟩ := by
    simp only [Machine.next,machine,active,run,Bool.false_eq_true,ite_false,e,
      Bool.true_and,ite_true,h]
    rfl
  rw [Function.iterate_succ_apply,Function.iterate_one,first]
  change State.mk (run (M.next w x).control)
    (actions (phase2 (grow (entry M w x)))
      (actions (phase1 (command M w x) (grow (entry M w x)))
        (combine x.tapes (mount (book (n+1) l))))) (M.next w x).cursor = _
  rw [paired,grow_book]
  unfold active surface
  rw [after_step M w x h]

def back (x : Inner I Q) (d : Moves I) : Inner I Q :=
  {x with tapes := if keep M accept x.control then x.tapes else actions d x.tapes}

theorem untick (x : Inner I Q) (n : ℕ) (l : Log I) (d : Moves I) :
    ((machine M accept).next w)^[2] (clearing x n (d::l)) =
      clearing (back M accept x d) (n+1) l := by
  let u : Moves I := if keep M accept x.control then stay else d
  have first : (machine M accept).next w (clearing x n (d::l)) =
      ⟨erase x.control,actions (phase1 u shrink) (surface x.tapes n (d::l)),x.cursor⟩ := by
    simp only [Machine.next,machine,clearing,clean,Bool.false_eq_true,ite_false,
      Bool.toNat_false,Nat.add_zero,show spent (heads (surface x.tapes n (d::l)))=true from rfl,
      ite_true,read_log]
    rfl
  rw [Function.iterate_succ_apply,Function.iterate_one,first]
  change State.mk (clean x.control)
    (actions (phase2 shrink) (actions (phase1 u shrink)
      (combine x.tapes (mount (book n (d::l)))))) x.cursor = _
  rw [paired,shrink_book]
  unfold clearing back surface u
  split <;> rfl

end BitTape.Watch
#print axioms BitTape.Watch.tick
#print axioms BitTape.Watch.untick
