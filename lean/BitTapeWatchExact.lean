module

public import BitTapeWatch
public import BitTapeFairReturn

@[expose] public section

/-! Exact first-halt time and fair residual suffix of the physical guard. -/
namespace BitTape.Watch
open MeasureTheory BitZFair
variable {I Q : Type} (M : Machine I Cell Q) (accept : Q → Bool) (w : Stream)
    (x : Inner I Q)

theorem before_final (t n : ℕ) (h : live M w x t)
    (last : M.stop (M.after x t w).control=true ∨ n=0) :
    ((machine M accept).next w)^[4*t+1] (start x (t+n)) =
      clearing (restored M accept x (M.after x t w)) (t+n) [] := by
  rw [start,show 4*t+1=2*t+(1+2*t) by omega,
    Function.iterate_add_apply,Function.iterate_add_apply,
    advance M accept w x t n h,Function.iterate_one,leave M accept w _ _ _ last]
  have a := unwind M accept w x t n h (M.after x t w)
  rw [restored_self] at a
  exact a

theorem before (n : ℕ) :
    (machine M accept).stop
      (((machine M accept).next w)^[4*ticks M w x n+1] (start x n)).control=false := by
  have last := (ticks_exit M w x n).imp_right (fun e => Nat.sub_eq_zero_of_le e.ge)
  have a := before_final M accept w x (ticks M w x n) (n-ticks M w x n)
    (ticks_live M w x n) last
  rw [Nat.add_sub_of_le (ticks_le M w x n)] at a
  rw [a]
  rfl

theorem exact_time (n : ℕ) :
    (machine M accept).after (start x n) (cost (ticks M w x n)) w = result M accept w x n ∧
    ∀ t<cost (ticks M w x n),
      (machine M accept).stop ((machine M accept).after (start x n) t w).control=false := by
  have last := (ticks_exit M w x n).imp_right (fun e => Nat.sub_eq_zero_of_le e.ge)
  have a := complete M accept w x (ticks M w x n) (n-ticks M w x n)
    (ticks_live M w x n) last
  rw [Nat.add_sub_of_le (ticks_le M w x n),ticks_eq] at a
  refine ⟨a,?_⟩
  intro t ht
  apply Bool.eq_false_iff.mpr
  intro e
  let u := 4*ticks M w x n+1
  have le : t≤u := by unfold cost at ht;unfold u;omega
  have g := Machine.fixed (M:=machine M accept) (w:=w)
    (x:=(machine M accept).after (start x n) t w) e (u-t)
  unfold Machine.after at g e
  rw [←Function.iterate_add_apply,Nat.sub_add_cancel le] at g
  have h := before M accept w x n
  rw [show 4*ticks M w x n+1=u from rfl,g,e] at h
  contradiction

omit w in
theorem total (n : ℕ) : (machine M accept).terminates (start x n) = Set.univ := by
  ext r
  refine iff_of_true ?_ (Set.mem_univ _)
  exact ⟨_,by rw [(exact_time M accept r x n).1];rfl⟩

omit w in
theorem suffix (n : ℕ) {S : Set Stream} (hs : MeasurableSet S) :
    law ((machine M accept).returnsTail (start x n) (fun _ => Set.univ) S) = law S :=
  Machine.fair_suffix _ _ (by rw [total,measure_univ]) hs

end BitTape.Watch
#print axioms BitTape.Watch.exact_time
#print axioms BitTape.Watch.suffix
