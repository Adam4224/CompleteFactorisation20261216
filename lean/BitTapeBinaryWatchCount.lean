module

public import BitTapeBinaryWatchRule

@[expose] public section

/-! A carry sweep is deterministic. The work tapes and entire rollback
journal stand still during all its physical transitions. -/
namespace BitTape.BinaryWatch
open Watch (Log Moves Move keep command entry back restored)
set_option maxRecDepth 18000
set_option maxHeartbeats 2800000
variable {I Q : Type} (M : Machine I Cell Q) (accept : Q → Bool) (restart : Option Q)
variable (w : Stream)

theorem count_twice (q : Q) (up : Bool) (m : Surface (Watch.Stack I) Cell)
    (r : Countdown.PC) (b : Store Bool Cell) (p : ℕ) (h : r≠.done) :
    let z := step Countdown.rule r b
    ((machine M accept restart).next w)^[2] (countState q up m r b p) =
      countState q up m z.1 z.2 p := by
  have e : small (heads (Sum.elim m (mount b)))=peek b :=
    heads_mount b
  rw [Function.iterate_succ_apply,Function.iterate_one]
  simp only [Machine.next,machine,countState,Bool.false_eq_true,ite_false,Bool.toNat_false,
    Nat.add_zero,ite_eq_right h,e,step]
  congr 1
  funext i
  cases i with
  | inl => rfl
  | inr i => exact local_step _ _

theorem count_run (q : Q) (up : Bool) (m : Surface (Watch.Stack I) Cell) (p : ℕ)
    {r s : Countdown.PC} {b c : Store Bool Cell} {t : ℕ}
    (h : Countdown.Run r b s c t) :
    (machine M accept restart).AtMost w (countState q up m r b p)
      (countState q up m s c p) (2*t) := by
  induction h with
  | refl => exact ⟨0,le_rfl,rfl⟩
  | @single r b s c eq =>
    by_cases e : r=.done
    · subst r
      have self : step Countdown.rule .done b = (.done,b) := by rw [step,Countdown.stopped];rfl
      rw [self] at eq
      cases eq
      exact ⟨0,Nat.zero_le _,rfl⟩
    exact ⟨2,le_rfl,by rw [count_twice M accept restart w _ _ _ _ _ _ e]; simp only [eq]⟩
  | trans _ _ a b => rw [Nat.mul_add];exact a.trans b
  | mono _ le a => exact a.mono (Nat.mul_le_mul_left _ le)

theorem down (x : Watch.Inner I Q) (n : ℕ) (l : Log I) :
    (machine M accept restart).AtMost w (counting x (n+1) l false)
      (active x n l) (2*(2*Countdown.borrow (Countdown.code (n+1))+3)+1) := by
  have h := count_run M accept restart w x.control false (Watch.surface x.tapes 0 l)
    x.cursor (Countdown.down n)
  exact h.trans ⟨1,le_rfl,rfl⟩

theorem up (x : Watch.Inner I Q) (n : ℕ) (l : Log I) :
    (machine M accept restart).AtMost w (counting x n l true)
      (clearing x (n+1) l) (2*(2*Countdown.borrow (Countdown.code (n+1))+3)+1) := by
  have h := count_run M accept restart w x.control true (Watch.surface x.tapes 0 l)
    x.cursor (Countdown.up n)
  exact h.trans ⟨1,le_rfl,rfl⟩

end BitTape.BinaryWatch
#print axioms BitTape.BinaryWatch.count_run
#print axioms BitTape.BinaryWatch.down
