module

public import BitTapeBinaryWatchStep

@[expose] public section

/-! No up-front expansion. The guard starts immediately from the
little-endian bits of n. Returning restores those bits and only those
bits, even after an interrupted instruction. -/
namespace BitTape.BinaryWatch
open Watch (Log Moves Move keep command entry back restored)
set_option maxRecDepth 18000
set_option maxHeartbeats 2800000
variable {I Q : Type} (M : Machine I Cell Q) (accept : Q → Bool) (restart : Option Q)
open Watch (live ticks ticks_le ticks_exit ticks_live ticks_eq)
open Countdown (work)
variable (w : Stream) (x : Watch.Inner I Q)

theorem advance (t n : ℕ) (h : live M w x t) :
    (machine M accept restart).AtMost w (start x (t+n))
      (active (M.after x t w) n (Watch.log M w x t)) (work t n) := by
  induction t generalizing n with
  | zero => rw [Nat.zero_add];exact ⟨0,le_rfl,rfl⟩
  | succ t ih =>
    have l : live M w x t := fun u hu => h u (by omega)
    rw [show t+1+n=t+(n+1) by omega,work,Watch.log,
      show M.after x (t+1) w = M.next w (M.after x t w) from Function.iterate_succ_apply' _ _ _]
    exact (ih (n+1) l).trans (forward _ _ _ _ _ _ _ (h t (by omega)))

theorem unwind (t n : ℕ) (h : live M w x t) (y : Watch.Inner I Q) :
    (machine M accept restart).AtMost w
      (clearing (restored M accept (M.after x t w) y) n (Watch.log M w x t))
      (clearing (restored M accept x y) (t+n) []) (work t n) := by
  induction t generalizing n with
  | zero => rw [Nat.zero_add];exact ⟨0,le_rfl,rfl⟩
  | succ t ih =>
    have l : live M w x t := fun u hu => h u (by omega)
    have a := backward M accept restart w (restored M accept (M.after x (t+1) w) y) n
      (Watch.log M w x t) (entry M w (M.after x t w))
    rw [Watch.pop M accept w x t (h t (by omega))] at a
    rw [Watch.log,show t+1+n=t+(n+1) by omega,work,Nat.add_comm (work t (n+1))]
    exact a.trans (ih (n+1) l)

def price (n t : ℕ) := 26*t+8*n.size+2

theorem complete (t n : ℕ) (h : live M w x t)
    (last : M.stop (M.after x t w).control=true ∨ n=0) :
    (machine M accept restart).AtMost w (start x (t+n))
      (finish (restored M accept x (M.after x t w)) (t+n)) (price (t+n) t) := by
  let y := M.after x t w
  let l := Watch.log M w x t
  have a := advance M accept restart w x t n h
  have b : (machine M accept restart).AtMost w (active y n l) (clearing y n l) 1 :=
    ⟨1,le_rfl,leave M accept restart w _ _ _ last⟩
  have c := unwind M accept restart w x t n h (M.after x t w)
  rw [Watch.restored_self] at c
  have d : (machine M accept restart).AtMost w (clearing (restored M accept x y) (t+n) [])
      (finish (restored M accept x y) (t+n)) 1 :=
    ⟨1,le_rfl,finish_clean _ _ _ _ _ _⟩
  apply (((a.trans b).trans c).trans d).mono
  have e := Countdown.work_le t n
  unfold price
  omega

def result (n : ℕ) := finish (restored M accept x (M.after x n w)) n

theorem cap (n : ℕ) :
    (machine M accept restart).AtMost w (start x n) (result M accept w x n)
      (price n (ticks M w x n)) := by
  have last := (ticks_exit M w x n).imp_right (fun e => Nat.sub_eq_zero_of_le e.ge)
  have h := complete M accept restart w x (ticks M w x n) (n-ticks M w x n)
    (ticks_live M w x n) last
  rw [Nat.add_sub_of_le (ticks_le M w x n),ticks_eq] at h
  exact h

theorem halts (n : ℕ) :
    (machine M accept none).Halts w (start x n) (result M accept w x n)
      (price n (ticks M w x n)) :=
  (cap M accept none w x n).halts (stopped _ _ _ _)

theorem result_cursor (n : ℕ) : (result M accept w x n).cursor=(M.after x n w).cursor := rfl

theorem accepted {y : Watch.Inner I Q} {n t : ℕ} (done : M.Halts w x y t) (early : t≤n)
    (good : accept y.control=true) :
    (machine M accept none).Halts w (start x n) (finish y n) (price n t) := by
  obtain ⟨stop,u,le,eq,h⟩ := done
  have enough := le.trans early
  change M.after x u w=y at eq
  have z := complete M accept none w x u (n-u) h (.inl (by rw [eq];exact stop))
  rw [eq,Nat.add_sub_of_le enough] at z
  have same : restored M accept x y=y := by simp [restored,keep,stop,good]
  rw [same] at z
  exact (z.mono (show price n u ≤ price n t by unfold price;omega)).halts (stopped _ _ _ _)

theorem rollback (n : ℕ) (h : keep M accept (M.after x n w).control=false) :
    (machine M accept none).Halts w (start x n)
      (finish {M.after x n w with tapes:=x.tapes} n) (price n (ticks M w x n)) := by
  simpa [result,restored,h] using halts M accept w x n

end BitTape.BinaryWatch
#print axioms BitTape.BinaryWatch.halts
#print axioms BitTape.BinaryWatch.accepted
#print axioms BitTape.BinaryWatch.rollback
