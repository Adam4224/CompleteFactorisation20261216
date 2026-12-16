module

public import BitTapeOrderLiftReady
public import BitYReconstructHeightWidth

@[expose] public section

/-! Concurrent sum of magnitudes and integer polynomial derivative.
The finite registers 0 to 8 hold one original word, its working copy,
the index, accumulated magnitude, one, a unary count, the reversed
derivative, one loaded coefficient and one subroutine result. -/
namespace BitTape.Order.Derivative
open LiteralPublicOrder (Word)
open BitPublicOrderClock BitPublicLiftClock
open BitTape.Order.Stream (L record word)
open BitTape.Order.Add (term)
open BitTape.Order.Lift (Slot Mem put tick lit literal store call cp cp_run mv mv_run erase tick_run fuel)
open BitArchiveProductCost (mass)
open BitYReconstruct (derivativeFrom)
set_option maxHeartbeats 3300000
set_option maxRecDepth 10000

theorem word_bound (p : Word) (H : ℕ) (h : (mass p).size≤H) :
    (word p).length ≤ p.length*(H+2) := by
  induction p with
  | nil => simp
  | cons x p ih =>
    rw [mass] at h
    have a := (Nat.size_le_size (Nat.le_add_right _ _)).trans h
    have b := ih ((Nat.size_le_size (Nat.le_add_left _ _)).trans h)
    simp only [Stream.word_cons,List.length_append,Stream.record_length,width,
      List.length_cons,Nat.succ_mul]
    omega

def unit (H J : ℕ) := (H+1)*(J+1)

theorem widths (H J : ℕ) : H+J+1 ≤ unit H J := by
  unfold unit; ring_nf; omega

theorem cost_mul (x y : ℤ) (H J : ℕ) (hx : x.natAbs.size≤H) (hy : y.natAbs.size≤J) :
    Mul.price x.natAbs.size y.natAbs.size ≤ 32*unit H J := by
  have m := Mul.price_le 0 x y
  have u : mulTicks 0 x y ≤ 16*(H+2)*(J+2) := by
    unfold mulTicks width
    exact Nat.mul_le_mul (Nat.mul_le_mul (by decide) (by omega)) (by omega)
  have h : 16*(H+2)*(J+2) ≤ 64*unit H J := by unfold unit;ring_nf;omega
  omega

def input (p q : Word) (i n : ℕ) (a : L) : Mem :=
  put (put (put (put (put (put (put (fun _ => []) 0 (word p)) 1 (word q))
    2 (term (i:ℤ))) 3 (term (n:ℤ))) 4 (term 1)) 5 (fuel i)) 6 a

def loaded (p q : Word) (i n : ℕ) (a : L) (x : ℤ) := put (input p q i n a) 7 (term x)
def accumulated (p q : Word) (i n : ℕ) (a : L) := put (input p q i n a) 5 (fuel (i+1))

def consume := call (Stream.Shift.action (.read false)) 1 7 31
def push := call (Stream.Shift.action (.turn true)) 8 6 31

theorem consume_run (p q : Word) (i n : ℕ) (a : L) (x : ℤ) :
    consume.Exec (input p (x::q) i n a) (loaded p q i n a x) (2*width x+2) := by
  apply Lift.call_run (Stream.Shift.read_exec false x (word q) []) 1 7 31 _ _ (by decide)
  all_goals try rfl
  intro j h e _
  simp only [loaded,input,put]
  split_ifs <;> rfl

def product := (consume.seq (call Mul.block 7 2 8)).seq push

theorem push_exec (p q : Word) (i n : ℕ) (a : L) (x z : ℤ) :
    push.Exec (put (loaded p q i n a x) 8 (term z))
      (loaded p q i n ((record z).reverse++a) x) (width z+1) := by
  apply Lift.call_run (Stream.Shift.close_exec z a []) 8 6 31 _ _ (by decide)
  all_goals try rfl
  intro j h e _
  simp [loaded,input,put,h,e]

theorem product_exec (p q : Word) (i n : ℕ) (a : L) (x : ℤ)
    (H J : ℕ) (hx : x.natAbs.size≤H) (hi : i.size≤J) :
    product.Exec (input p (x::q) i n a)
      (loaded p q i n ((record (x*(i:ℤ))).reverse++a) x) (72*unit H J) := by
  have h₁ := consume_run p q i n a x
  have h₂ := store (Mul.exec x (i:ℤ)) 7 2 8 (loaded p q i n a x)
  have h₃ := push_exec p q i n a x (x*(i:ℤ))
  have m := cost_mul x (i:ℤ) H J hx (by simpa using hi)
  have z := Stream.coeff_length (Mul.exec x (i:ℤ))
  have u := widths H J
  have d : width x≤H+1 := by unfold width; omega
  exact ((h₁.seq h₂).seq h₃).mono (by omega)

def absolute := (tick 7 .pop).seq (tick 7 (.push (.bit false)))

theorem abs_exec (p q : Word) (i n : ℕ) (a : L) (x : ℤ) :
    absolute.Exec (loaded p q i n a x) (loaded p q i n a (x.natAbs:ℤ)) 3 := by
  have s := tick_run 7 (loaded p q i n a x) .pop (term x)
  have t := tick_run 7 (put (loaded p q i n a x) 7 (Rect.nat x.natAbs)) (.push (.bit false))
    (Rect.nat x.natAbs) (by simp [put])
  have e : put (put (loaded p q i n a x) 7 (Rect.nat x.natAbs)) 7
      ((Cmd.push (.bit false)).act (Rect.nat x.natAbs)) = loaded p q i n a (x.natAbs:ℤ) := by
    have sg : Rect.Signed.sign (x.natAbs:ℤ) = false := decide_eq_false (by omega)
    simp only [loaded,term,Rect.Signed.tape,sg,Int.natAbs_natCast]
    funext j; by_cases h : j=7 <;> simp [put,h,Cmd.act]
  rw [e] at t
  exact s.seq t

theorem add_le (x y : ℤ) (H : ℕ) (hx : x.natAbs.size≤H) (hy : y.natAbs.size≤H) :
    Add.price x.natAbs.size y.natAbs.size ≤ 24*(H+1) := by
  have m := Add.price_le 0 x y
  unfold addTicks width at m
  omega

end BitTape.Order.Derivative
#print axioms BitTape.Order.Derivative.product_exec
