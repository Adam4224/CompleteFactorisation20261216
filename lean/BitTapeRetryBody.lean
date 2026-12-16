module

public import BitTapeRetryOffset

@[expose] public section

/-! Retry a fixed machine at a fixed restored budget. A single transition
after a rolled-back attempt returns to the original control. -/
namespace BitTape.Retry
open Watch
variable {I Q : Type} (M : Machine I Cell Q) (accept : Q → Bool)

def passes : PC I Q → Bool
  | .inr (.inr (.inr q)) => keep M accept q
  | _ => false

def machine (q₀ : Q) : Machine (Stack I) Cell (PC I Q) where
  stop := passes M accept
  ask := (Watch.machine M accept).ask
  table c v b :=
    if (Watch.machine M accept).stop c then (Watch.run q₀,stay)
    else (Watch.machine M accept).table c v b

variable (q₀ : Q) (w : Stream)

theorem next_eq (z : Outer I Q) (h : (Watch.machine M accept).stop z.control=false) :
    (machine M accept q₀).next w z = (Watch.machine M accept).next w z := by
  have e : passes M accept z.control=false := by
    rcases z with ⟨(_|_)|(_|_|_),_,_⟩ <;> first | rfl | contradiction
  simp only [Machine.next,machine,e,h,Bool.false_eq_true,ite_false]
  rfl

variable (x : Watch.Inner I Q) (n : ℕ)

def good (w : Stream) : Prop := keep M accept (M.after x n w).control=true

def nextStream (w : Stream) := Fair.drop (M.after x n w).cursor w

theorem through (u : ℕ) (le : u ≤ cost (ticks M w x n)) :
    (machine M accept q₀).after (start x n) u w =
      (Watch.machine M accept).after (start x n) u w := by
  induction u with
  | zero => rfl
  | succ u ih =>
    unfold Machine.after at ih ⊢
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply' ((Watch.machine M accept).next w),
      ih (by omega)]
    exact next_eq M accept q₀ w _ ((exact_time M accept w x n).2 u le)

theorem attempt :
    (machine M accept q₀).after (start x n) (cost (ticks M w x n)) w = result M accept w x n :=
  (through M accept q₀ w x n _ le_rfl).trans (exact_time M accept w x n).1

theorem pass (h : good M accept x n w) :
    (machine M accept q₀).stop (result M accept w x n).control=true := h

theorem again (zero : x.cursor=0) (h : ¬good M accept x n w) :
    (machine M accept x.control).after (start x n) (cost (ticks M w x n)+1) w =
      (start x n).offset (M.after x n w).cursor := by
  have a := attempt M accept x.control w x n
  unfold Machine.after at a ⊢
  rw [Function.iterate_succ_apply',a]
  have e : keep M accept (M.after x n w).control=false := Bool.eq_false_iff.mpr h
  have g : result M accept w x n = finish {M.after x n w with tapes:=x.tapes} n := by
    simp [result,restored,e]
  rw [g]
  have late : (machine M accept x.control).stop
      (finish {M.after x n w with tapes:=x.tapes} n).control=false := e
  rw [Machine.next,late,ite_eq_right (by decide)]
  unfold State.offset start active
  rw [zero]
  rfl

theorem resumed (zero : x.cursor=0) (h : ¬good M accept x n w) (u : ℕ) :
    let R := machine M accept x.control
    R.after (start x n) (u+(cost (ticks M w x n)+1)) w =
      (R.after (start x n) u (nextStream M x n w)).offset (M.after x n w).cursor := by
  let R := machine M accept x.control
  change R.after _ _ _ = _
  have h' := again M accept w x n zero h
  unfold Machine.after at h' ⊢
  rw [Function.iterate_add_apply,h']
  exact R.after_offset _ _ _ _

end BitTape.Retry
#print axioms BitTape.Retry.resumed
