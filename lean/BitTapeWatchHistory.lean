module

public import BitTapeWatchStep

@[expose] public section

/-! The reverse sweep keeps the final control and cursor even when
rolling back every tape, so retries cannot reuse any consumed bit. -/
namespace BitTape.Watch
variable {I Q : Type} (M : Machine I Cell Q) (accept : Q → Bool) (w : Stream)
    (x : Inner I Q)

def live (t : ℕ) := ∀ u<t, M.stop (M.after x u w).control=false

def log : ℕ → Log I
  | 0 => []
  | t+1 => entry M w (M.after x t w) :: log t

theorem log_length (t : ℕ) : (log M w x t).length=t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [log,List.length_cons,ih]

theorem advance (t n : ℕ) (h : live M w x t) :
    ((machine M accept).next w)^[2*t] (active x (t+n) []) =
      active (M.after x t w) n (log M w x t) := by
  induction t generalizing n with
  | zero => rw [Nat.zero_add,Nat.mul_zero];rfl
  | succ t ih =>
    have l : live M w x t := fun u hu => h u (by omega)
    rw [show 2*(t+1)=2+2*t by omega,Function.iterate_add_apply,
      show t+1+n=t+(n+1) by omega,ih (n+1) l,tick M accept w _ _ _ (h t (by omega)),log]
    rw [show M.after x (t+1) w = M.next w (M.after x t w) from Function.iterate_succ_apply' _ _ _]

def restored (y : Inner I Q) : Inner I Q :=
  {y with tapes := if keep M accept y.control then y.tapes else x.tapes}

theorem restored_self : restored M accept x x = x := by simp [restored]

theorem pop (t : ℕ) (h : M.stop (M.after x t w).control=false) (y : Inner I Q) :
    back M accept (restored M accept (M.after x (t+1) w) y)
      (entry M w (M.after x t w)) = restored M accept (M.after x t w) y := by
  have prev := reverse_step M w _ h
  have e : M.after x (t+1) w = M.next w (M.after x t w) := Function.iterate_succ_apply' _ _ _
  rw [e]
  cases k : keep M accept y.control <;> simp [back,restored,k,prev]

theorem unwind (t n : ℕ) (h : live M w x t) (y : Inner I Q) :
    ((machine M accept).next w)^[2*t]
      (clearing (restored M accept (M.after x t w) y) n (log M w x t)) =
      clearing (restored M accept x y) (t+n) [] := by
  induction t generalizing n with
  | zero => rw [Nat.zero_add,Nat.mul_zero];rfl
  | succ t ih =>
    have l : live M w x t := fun u hu => h u (by omega)
    rw [show 2*(t+1)=2*t+2 by omega,Function.iterate_add_apply,log,untick,
      pop M accept w x t (h t (by omega)),show t+1+n=t+(n+1) by omega]
    exact ih (n+1) l

def cost (t : ℕ) := 4*t+2

theorem complete (t n : ℕ) (h : live M w x t)
    (last : M.stop (M.after x t w).control=true ∨ n=0) :
    ((machine M accept).next w)^[cost t] (active x (t+n) []) =
      finish (restored M accept x (M.after x t w)) (t+n) := by
  rw [show cost t=1+(2*t+(1+2*t)) by unfold cost;omega,
    Function.iterate_add_apply,Function.iterate_add_apply,Function.iterate_add_apply,
    advance M accept w x t n h,Function.iterate_one,leave M accept w _ _ _ last]
  have a := unwind M accept w x t n h (M.after x t w)
  rw [restored_self] at a
  rw [a,finish_clean]

theorem halts (t n : ℕ) (h : live M w x t)
    (last : M.stop (M.after x t w).control=true ∨ n=0) :
    (machine M accept).Halts w (active x (t+n) [])
      (finish (restored M accept x (M.after x t w)) (t+n)) (cost t) :=
  Machine.AtMost.halts ⟨_,le_rfl,complete M accept w x t n h last⟩ (stopped M accept _ _)

end BitTape.Watch
#print axioms BitTape.Watch.complete
#print axioms BitTape.Watch.halts
