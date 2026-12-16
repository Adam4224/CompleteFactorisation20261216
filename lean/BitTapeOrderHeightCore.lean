module

public import BitTapeOrderHeightMeasure

@[expose] public section

/-! Compute the exact integer height used by recovery, followed by
two binary lengths. The stop count is returned as a unary stack. -/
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

def loaded (l p : Word) := put (put (Derivative.output l) 9 (word p)) 6 (nat (mass p))
def state (l p : Word) (t : ℕ) : Mem :=
  put (put (put (put (put (fun _ => []) 0 (word l))
    1 (word (LiteralPublicSquare.derivativeWord l))) 5 (fuel l.length)) 9 (word p)) 19 (fuel t)

def keep (i : Slot) := decide (i.val = 0 ∨ i.val = 1 ∨ i.val = 5 ∨ i.val = 9 ∨ i.val = 19)

def core :=
  (((((((((((call Add.block 3 4 7).seq
    (call Add.block 7 4 8)).seq
    (call Power.block 7 5 10)).seq
    (call Power.block 8 5 11)).seq
    (call Mul.block 6 10 12)).seq
    (call Add.block 12 4 13)).seq
    (call Mul.block 2 13 14)).seq
    (call Mul.block 14 11 15)).seq
    (call Add.block 15 4 16)).seq
    (call Measure.block 16 17 18)).seq
    (call Measure.block 17 22 19))

def calculate := core.seq (Sweep.program keep)

theorem load_size (l p : Word) (pos : 0<l.length) (i : Slot) (e : keep i=false) :
    (loaded l p i).length ≤ (value l.length (mass l) (mass p)).size+2 := by
  have fit := room pos (mass l) (mass p)
  have dl := fit.len
  have ma := fit.low
  have mb := fit.seed
  fin_cases i <;> first | exact absurd e (by decide) | exact Nat.zero_le _ | (change (nat l.length).length ≤ _; rw [len]; omega) | (change (nat (mass l)).length ≤ _; rw [len]; omega) | (change (nat (mass p)).length ≤ _; rw [len]; omega) | (change 2 ≤ _; omega)

theorem calculate_exec (l p : Word) (pos : 0<l.length) :
    let v := value l.length (mass l) (mass p)
    calculate.Exec (loaded l p) (state l p v.size.size)
      (1600*(l.length+1)*square v.size) := by
  intro v
  let d := l.length
  let a := mass l
  let b := mass p
  let H := v.size
  have h : Room d a b H := room pos a b
  have base2 : (a+1+1).size≤H := by
    have g := Nat.pow_le_pow_right (show 0<a+1+1 by omega) (show 1≤d from pos)
    rw [pow_one] at g
    exact (Nat.size_le_size g).trans h.pow₂
  have one : (1:ℕ).size≤H := (Nat.size_le_size (show 1≤d from pos)).trans h.len
  let m0 := loaded l p
  have r1 := store (plus a 1 H h.low one) 3 4 7 m0
  let m1 := put m0 7 (nat (a+1))
  have r2 := store (plus (a+1) 1 H h.base one) 7 4 8 m1
  let m2 := put m1 8 (nat (a+1+1))
  have r3 := store (Power.exec (a+1) d H (by omega) h.base h.pow₁) 7 5 10 m2
  let m3 := put m2 10 (nat ((a+1)^d))
  have r4 := store (Power.exec (a+1+1) d H (by omega) base2 h.pow₂) 8 5 11 m3
  let m4 := put m3 11 (nat ((a+1+1)^d))
  have r5 := store (times b _ H h.seed h.pow₁) 6 10 12 m4
  let m5 := put m4 12 (nat (b*(a+1)^d))
  have r6 := store (plus _ 1 H h.mul one) 12 4 13 m5
  let m6 := put m5 13 (nat (b*(a+1)^d+1))
  have r7 := store (times d _ H h.len h.inc) 2 13 14 m6
  let m7 := put m6 14 (nat (d*(b*(a+1)^d+1)))
  have r8 := store (times _ _ H h.times h.pow₂) 14 11 15 m7
  let m8 := put m7 15 (nat (d*(b*(a+1)^d+1)*(a+1+1)^d))
  have r9 := store (plus _ 1 H h.out one) 15 4 16 m8
  let m9 := put m8 16 (nat v)
  let m10 := put (put (put m9 16 []) 17 (nat H)) 18 (fuel H)
  have r10 := Lift.call_run (Measure.exec v H le_rfl) 16 17 18 m9 m10 (by decide)
    rfl rfl rfl rfl rfl rfl (by intro i u e g;simp [m10,put,u,e,g])
  let m11 := put (put (put m10 17 []) 22 (nat H.size)) 19 (fuel H.size)
  have r11 := Lift.call_run (Measure.exec H H (Nat.size_le.mpr Nat.lt_two_pow_self)) 17 22 19 m10 m11 (by decide)
    rfl rfl rfl rfl rfl rfl (by intro i u e g;simp [m11,put,u,e,g])
  have fin : Sweep.retain keep m11 = state l p v.size.size := by
    funext i; fin_cases i <;> rfl
  have all := ((((((((((r1.seq r2).seq r3).seq r4).seq r5).seq r6).seq r7).seq r8).seq r9).seq r10).seq r11)
  apply (all.sweep keep (load_size l p pos) fin).mono
  have w := wide H
  have extra := Nat.le_mul_of_pos_left (square H) (show 0<d+1 by omega)
  change 2*(24*(H+1)+1+24*(H+1)+1+80*(d+1)*square H+1+80*(d+1)*square H+
      1+32*square H+1+24*(H+1)+1+32*square H+1+32*square H+1+24*(H+1)+
      1+80*square H+1+80*square H)+(H+2)+2 ≤ 1600*(d+1)*square H
  rw [mul_assoc 80, mul_assoc 1600]
  omega

end BitTape.Order.Height
#print axioms BitTape.Order.Height.calculate_exec
