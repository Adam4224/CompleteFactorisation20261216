module

public import BitTapeOrderHeight

@[expose] public section

/-! The exact recovery target on the ordered-product representation.
The derivative, mass sums and degree metadata are read from the supplied
words. No width advice is needed. -/
namespace BitTape.Order.Recover
open LiteralPublicOrder (Word multiply_length)
open LiteralPublicSquare (derivativeWord)
open BitPublicOrderClock BitPublicLiftClock
open BitTape.Order.Stream (L word)
open BitTape.Order.Add (Port bank)
open BitTape.Order.Lift (Slot Mem put fuel)
open BitTape.Order.Height (budget)
set_option maxHeartbeats 2900000
set_option maxRecDepth 9000

def base (l p : Word) := Height.state l p (budget l p).size
def target (A : ℕ) (l p : Word) :=
  let d := derivativeWord l
  put (put (base l p) 20 (word (multiplyRun A l d d).1)) 21 (word (targetRun A l p).1)

def produce := (Lift.mul 1 1 20).seq (Lift.mul 20 9 21)

theorem target_length (A : ℕ) (l p : Word) (pos : 0<l.length) :
    (targetRun A l p).1.length=l.length := by
  simp only [targetRun,multiply_value,multiply_length _ _ _ pos]

theorem produce_exec (A : ℕ) (l p : Word) (pos : 0<l.length) (hp : p.length=l.length) :
    produce.Exec (base l p) (target A l p) (36*(targetRun A l p).2+11) := by
  let d := derivativeWord l
  have hd : d.length=l.length := by simp [d,derivativeWord]
  let a := multiplyRun A l d d
  have ha : a.1.length=l.length := by unfold a; rw [multiply_value]; exact multiply_length _ _ _ pos
  have r₁ := Lift.mul_exec A l d d pos hd hd 1 1 20 (base l p)
  have r₂ := Lift.mul_exec A l a.1 p pos ha hp 20 9 21 (put (base l p) 20 (word a.1))
  apply (r₁.seq r₂).mono
  unfold a d
  simp only [targetRun]
  omega

def setupDebit (A : ℕ) (l p : Word) := 128*(A+1)*(l.length+1)^3*(budget l p+1)^2

theorem setup_bound (A : ℕ) (l p : Word) :
    2500*(l.length+1)*Height.square (budget l p) + 10*l.length + 40 ≤ 20*setupDebit A l p := by
  have pw : l.length+1 ≤ (A+1)*(l.length+1)^3 := by
    apply le_trans _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    simpa only [pow_one] using Nat.pow_le_pow_right (Nat.succ_pos l.length) (by decide : 1≤3)
  have bound := Nat.mul_le_mul_right (Height.square (budget l p)) pw
  have unit : 1 ≤ Height.square (budget l p) := Nat.le_trans (show 1 ≤ budget l p+1 by omega) (Height.wide _)
  have d := Nat.le_mul_of_pos_right (l.length+1) unit
  unfold setupDebit
  rw [mul_assoc 128 (A+1)]
  change 2500*(l.length+1)*Height.square (budget l p)+10*l.length+40 ≤
    20*(128*((A+1)*(l.length+1)^3)*Height.square (budget l p))
  rw [mul_assoc 2500,mul_assoc 128]
  omega

def enter := Height.prepare.seq produce

theorem enter_exec (A : ℕ) (l p : Word) (pos : 0<l.length) (hp : p.length=l.length) :
    enter.Exec (Height.pack l p) (target A l p)
      (20*setupDebit A l p+36*(targetRun A l p).2-(10*l.length+28)) := by
  have h := (Height.prepare_exec l p pos hp.le).seq (produce_exec A l p pos hp)
  have le := setup_bound A l p
  exact h.mono (by omega)

end BitTape.Order.Recover
#print axioms BitTape.Order.Recover.enter_exec
