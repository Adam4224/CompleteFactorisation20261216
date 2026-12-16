module

public import BitTapeOrderLiftStep

@[expose] public section

/-! Each turn returns the updated modulus, root and inverse to their
original registers, and consumes one cell of unary iteration fuel. -/
namespace BitTape.Order.Lift
open LiteralPublicOrder BitPublicOrderClock BitPublicLiftClock
open BitTape.Order.Add (term Port bank)
open BitTape.Order.Stream (L record word)


set_option maxHeartbeats 2300000
set_option maxRecDepth 6000

abbrev Triple := BitPublicLiftClock.State

def rotate := (((mv 6 3).seq (mv 7 4)).seq (mv 8 5)).seq (tick 29 .pop)
def iter (P : Block Port) := ((step P).seq rotate).loop 29

theorem rotate_exec (l w c : Word) (s : Triple) (t : L) :
    rotate.Exec (after l w c s (.mark::t)) (before l w c s t)
      (4*(term s.1).length+4*(word s.2.1).length+4*(word s.2.2).length+25) := by
  let m := after l w c s (.mark::t)
  let m1 := put (put m 6 []) 3 (term s.1)
  let m2 := put (put m1 7 []) 4 (word s.2.1)
  let m3 := put (put m2 8 []) 5 (word s.2.2)
  have a := mv_run 6 3 m (term s.1)
  have b := mv_run 7 4 m1 (word s.2.1)
  have d := mv_run 8 5 m2 (word s.2.2)
  have e := tick_run 29 m3 .pop (.mark::t)
  have eq : put m3 29 (Cmd.pop.act (.mark::t)) = before l w c s t := by
    funext i; fin_cases i <;> rfl
  rw [eq] at e
  exact (((a.seq b).seq d).seq e).mono (by omega)

theorem step_valid (A : ℕ) (l w c : Word) (pos : 0<l.length) (s : Triple)
    (hq : 0<s.1) (hy : s.2.1.length=l.length) :
    let r := (liftRun A l w c s).1
    0<r.1 ∧ r.2.1.length=l.length ∧ r.2.2.length=l.length := by
  rw [lift_value]
  refine ⟨?_,LiteralPublicRootLift.lift_width l w c pos s hy⟩
  rcases s with ⟨q,y,b⟩
  change 0<q at hq
  change 0<q^2
  exact pow_pos hq _

theorem iter_valid (A : ℕ) (l w c : Word) (pos : 0<l.length) (t : ℕ) (s : Triple)
    (hq : 0<s.1) (hy : s.2.1.length=l.length) (hb : s.2.2.length=l.length) :
    let r := (iterateRun A l w c t s).1
    0<r.1 ∧ r.2.1.length=l.length ∧ r.2.2.length=l.length := by
  induction t generalizing s with
  | zero => exact ⟨hq,hy,hb⟩
  | succ t ih =>
    have g := step_valid A l w c pos s hq hy
    exact ih _ g.1 g.2.1 g.2.2

def fuel (t : ℕ) : L := List.replicate t .mark

theorem iter_exec {P : Block Port} {C : ℕ} (H : Center P C)
    (A : ℕ) (l w c : Word) (pos : 0<l.length) (hw : w.length=l.length) (hc : c.length=l.length)
    (t : ℕ) (s : Triple) (hq : 0<s.1) (hy : s.2.1.length=l.length) (hb : s.2.2.length=l.length) :
    (iter P).Exec (before l w c s (fuel t)) (before l w c (iterateRun A l w c t s).1 [])
      ((78*C+8000)*(iterateRun A l w c t s).2) := by
  induction t generalizing s with
  | zero =>
    simp only [iterateRun]
    apply Block.Exec.mono (Block.exit _ rfl)
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  | succ t ih =>
    let n := (6*C+100)*(liftRun A l w c s).2+500
    let r := (liftRun A l w c s).1
    have fit := step_valid A l w c pos s hq hy
    have trial := run H A l w c pos hw hc s hq hy hb (.mark::fuel t)
    have q : (term r.1).length ≤ 0+n := trial.length 6
    have y : (word r.2.1).length ≤ 0+n := trial.length 7
    have b : (word r.2.2).length ≤ 0+n := trial.length 8
    have tail := ih r fit.1 fit.2.1 fit.2.2
    have body := trial.seq (rotate_exec l w c r (fuel t))
    have test : before l w c s (.mark::fuel t) 29 ≠ [] := by intro e; cases e
    simp only [fuel,List.replicate_succ,iterateRun]
    apply (body.iter test tail).mono
    have le : 13*n+28 ≤ (78*C+8000)*(liftRun A l w c s).2 + (78*C+8000)*(A+1) := by
      unfold n
      ring_nf
      omega
    rw [Nat.mul_add (78*C+8000),Nat.mul_add (78*C+8000)]
    simp only [r] at q y b ⊢
    omega

end BitTape.Order.Lift
#print axioms BitTape.Order.Lift.iter_exec
