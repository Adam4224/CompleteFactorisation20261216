module

public import BitTapeOrderDerivativeBase

@[expose] public section

/-! Binary natural products on the signed tape, and powering with an
explicit unary exponent. Every intermediate accumulator is bounded by
the final positive power. -/
namespace BitTape.Order.Height
open LiteralPublicOrder (Word)
open BitPublicOrderClock BitPublicLiftClock
open BitTape.Order.Stream (L record word)
open BitTape.Order.Add (term bank Port)
open BitTape.Order.Lift (Slot Mem put tick lit literal store call cp cp_run mv mv_run erase tick_run fuel)
open BitArchiveProductCost (mass)
open BitYReconstruct.Height (value Room room exact_height)
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000

def nat (a : ℕ) := term (a:ℤ)
@[simp] theorem len (a : ℕ) : (nat a).length=a.size+1 := by simp [nat]

def square (H : ℕ) := (H+1)^2

theorem wide (H : ℕ) : H+1 ≤ square H := by
  unfold square;rw [pow_two];exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

theorem times (a b H : ℕ) (ha : a.size≤H) (hb : b.size≤H) :
    Mul.block.Exec (bank (nat a) (nat b) []) (bank (nat a) (nat b) (nat (a*b))) (32*square H) := by
  have cost := Derivative.cost_mul (a:ℤ) (b:ℤ) H H (by simpa using ha) (by simpa using hb)
  unfold nat square
  rw [Nat.cast_mul,pow_two]
  exact (Mul.exec _ _).mono cost

theorem plus (a b H : ℕ) (ha : a.size≤H) (hb : b.size≤H) :
    Add.block.Exec (bank (nat a) (nat b) []) (bank (nat a) (nat b) (nat (a+b))) (24*(H+1)) := by
  have cost := Derivative.add_le (a:ℤ) (b:ℤ) H (by simpa using ha) (by simpa using hb)
  unfold nat
  rw [Nat.cast_add]
  exact (Add.exec _ _).mono cost

namespace Power
def raw (a d : ℕ) : Mem := put (put (fun _ => []) 0 (nat a)) 1 (fuel d)
def state (a d i j : ℕ) := put (put (raw a d) 2 (nat (a^i))) 3 (fuel j)
def init := (cp 1 3).seq (lit 2 (nat 1))
def body := (((call Mul.block 2 0 4).seq (Block.clear 2)).seq (mv 4 2)).seq (tick 3 .pop)

theorem init_run (a d : ℕ) : init.Exec (raw a d) (state a d 0 d) (3*d+10) := by
  have c := cp_run 1 3 (raw a d) (fuel d)
  have t := literal 2 (put (raw a d) 3 (fuel d)) (nat 1)
  have e : put (put (raw a d) 3 (fuel d)) 2 (nat 1++[]) = state a d 0 d := by
    unfold state; rw [pow_zero,List.append_nil]
    funext i; fin_cases i <;> rfl
  rw [e] at t
  have l : (fuel d).length=d := List.length_replicate
  have u : (nat 1).length=2 := rfl
  exact (c.seq t).mono (by omega)

theorem body_run (a d i j H : ℕ) (pos : 0<a) (ha : a.size≤H) (hd : (a^d).size≤H)
    (le : i+1≤d) : body.Exec (state a d i (j+1)) (state a d (i+1) j) (56*square H) := by
  let m := state a d i (j+1)
  let m1 := put m 4 (nat (a^i*a))
  let m2 := put m1 2 []
  let m3 := put (put m2 4 []) 2 (nat (a^i*a))
  have u := (Nat.size_le_size (Nat.pow_le_pow_right pos (Nat.le_of_succ_le le))).trans hd
  have v : (a^i*a).size≤H := by
    rw [←pow_succ];exact (Nat.size_le_size (Nat.pow_le_pow_right pos le)).trans hd
  have r₁ := store (times (a^i) a H u ha) 2 0 4 m
  have r₂ := erase 2 m1 (nat (a^i))
  have r₃ := mv_run 4 2 m2 (nat (a^i*a))
  have r₄ := tick_run 3 m3 .pop (fuel (j+1))
  have e : put m3 3 (Cmd.pop.act (fuel (j+1))) = state a d (i+1) j := by
    unfold state
    rw [pow_succ]
    funext t;fin_cases t <;> rfl
  rw [e] at r₄
  have w := wide H
  apply (((r₁.seq r₂).seq r₃).seq r₄).mono
  simp only [len]
  omega

theorem loop_run (a d i j H : ℕ) (pos : 0<a) (ha : a.size≤H) (hd : (a^d).size≤H)
    (eq : i+j=d) : (body.loop 3).Exec (state a d i j) (state a d d 0) (j*(56*square H+2)+1) := by
  induction j generalizing i with
  | zero =>
    rw [Nat.add_zero] at eq
    subst i
    simp only [zero_mul,zero_add]
    exact Block.exit body rfl
  | succ j ih =>
    have ne : state a d i (j+1) 3≠[] := by
      change fuel (j+1) ≠ []
      simp [fuel]
    have step := body_run a d i j H pos ha hd (by omega)
    have tail := ih (i+1) (by omega)
    rw [Nat.succ_mul]
    exact (step.iter ne tail).mono (by omega)

def ports : Link Slot Port where
  toSlot i := match i.val with
    | 0 => some .x
    | 1 => some .y
    | 2 => some .out
    | _ => none
  fromSlot
    | .x => some 0
    | .y => some 1
    | .out => some 2
  forward := by intro i j h;fin_cases i <;> cases h <;> rfl
  backward := by intro i j h;cases i <;> cases h <;> rfl

def block := ports.subcall (init.seq (body.loop 3))

theorem exec (a d H : ℕ) (pos : 0<a) (ha : a.size≤H) (hd : (a^d).size≤H) :
    block.Exec (bank (nat a) (fuel d) []) (bank (nat a) (fuel d) (nat (a^d)))
      (80*(d+1)*square H) := by
  have r := (init_run a d).seq (loop_run a d 0 d H pos ha hd (zero_add d))
  apply Block.Exec.mono (ports.subrun r (by intro i; fin_cases i <;> rfl)
    (by intro i; fin_cases i <;> rfl) (by intro i h; cases i <;> cases h))
  have w := wide H
  have p := Nat.le_mul_of_pos_right d (show 0<square H by omega)
  ring_nf at p ⊢
  omega

end Power
end BitTape.Order.Height
#print axioms BitTape.Order.Height.Power.exec
