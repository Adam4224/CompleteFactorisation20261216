module

public import BitProbeDenseDivisionPrice

@[expose] public section

/-! Meter the actual dense recursions. Work is counted in padded word
instructions here. The final conversion includes extended Euclid's
coefficient growth, numeric addresses and schoolbook products. -/
namespace BitProbeDenseClock
open BitCantorDenseCoefficients (poly mul sub scale)
open BitCantorDenseDegree (zero lc trim degree)
open BitProbeDenseArithmetic (Word monic rem gcdLoop residue power start)
open BitProbeDenseLengths
open BitProbeDenseDivisionPrice (meter cap)
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000

variable {p : ℕ} [Fact p.Prime]

def normalizeRun (a : Word (p:=p)) : Word (p:=p) × ℕ :=
  let inv := BitScreenArithmetic.inverseMeter (lc a)
  (trim (scale inv.1 a), 32*(a.length+inv.2+1))

theorem normalize_value (a : Word (p:=p)) : (normalizeRun a).1 = monic a := rfl

def normalization (n w : ℕ) := 32*(n+(2*w+3)+1)

theorem normalize_bound (a : Word (p:=p)) (n w : ℕ) (ha : a.length ≤ n) (hw : p.size ≤ w) :
    (normalizeRun a).2 ≤ normalization n w := by
  have inv := BitScreenArithmetic.inverse_count (Fact.out : p.Prime).pos (lc a)
  simp only [normalizeRun,normalization]
  omega

def euclid : ℕ → Word (p:=p) → Word (p:=p) → Word (p:=p) × ℕ
  | 0,_,b => (b,1)
  | k+1,a,b =>
    let scan := 32*(a.length+b.length+1)
    if zero a then (b,scan) else
      let d := normalizeRun a
      let r := meter b d.1
      let t := euclid k (trim r.1.2) a
      (t.1,t.2+(scan+d.2+r.2))

theorem euclid_value (k : ℕ) (a b : Word (p:=p)) : (euclid k a b).1 = gcdLoop k a b := by
  induction k generalizing a b with
  | zero => rfl
  | succ k ih =>
    rw [euclid,gcdLoop]
    simp only [BitProbeDenseDivisionPrice.value,normalize_value,rem]
    split
    · rfl
    · exact ih _ _

def euclidStep (n w : ℕ) := 32*(n+n+1)+normalization n w+cap n

theorem euclid_bound (k : ℕ) (a b : Word (p:=p)) (n w : ℕ)
    (ha : a.length ≤ n) (hb : b.length ≤ n) (hw : p.size ≤ w) :
    (euclid k a b).2 ≤ 1+k*euclidStep n w := by
  induction k generalizing a b with
  | zero => simp [euclid]
  | succ k ih =>
    rw [Nat.succ_mul k (euclidStep n w),←Nat.add_assoc 1,euclid]
    dsimp only
    split
    · unfold euclidStep
      dsimp only
      omega
    · dsimp only
      refine Nat.add_le_add ?_ (Nat.add_le_add (Nat.add_le_add ?_ (normalize_bound a n w ha hw)) ?_)
      · apply ih _ _ _ ha
        rw [BitProbeDenseDivisionPrice.value,normalize_value]
        exact (rem_length _ _).trans hb
      · omega
      · exact BitProbeDenseDivisionPrice.bound _ _ n hb ((monic_length a).trans ha)

def reduceRun (a g : Word (p:=p)) : Word (p:=p) × ℕ :=
  let r := meter a g
  (trim r.1.2,r.2+32*(a.length+g.length+1))

theorem reduce_value (a g : Word (p:=p)) : (reduceRun a g).1 = residue a g := by
  simp only [reduceRun,BitProbeDenseDivisionPrice.value,residue]

def productCost (i j : ℕ) := 32*(i+j+1)^2
def reduction (n : ℕ) := cap (3*n)+32*(3*n+n+1)
def powStep (n : ℕ) := reduction n+2*productCost (2*n) n+16

theorem reduce_bound (a g : Word (p:=p)) (n : ℕ) (ha : a.length ≤ 3*n) (hg : g.length ≤ n) :
    (reduceRun a g).2 ≤ reduction n := by
  exact Nat.add_le_add (BitProbeDenseDivisionPrice.bound a g (3*n) ha (by omega))
    (Nat.mul_le_mul_left 32 (by omega))

def powRun (g a : Word (p:=p)) (e : ℕ) : Word (p:=p) × ℕ :=
  if hz : e=0 then reduceRun [1] g
  else
    have _drop := Nat.div_lt_self (Nat.pos_of_ne_zero hz) (by decide : 1<2)
    let h := powRun g a (e/2)
    let sq := mul h.1 h.1
    let cost := h.2+productCost h.1.length h.1.length+16
    if e%2=0 then
      let r := reduceRun sq g
      (r.1,cost+r.2)
    else
      let r := reduceRun (mul sq a) g
      (r.1,cost+productCost sq.length a.length+r.2)
termination_by e

theorem pow_value (g a : Word (p:=p)) (e : ℕ) : (powRun g a e).1 = power g a e := by
  induction e using Nat.strong_induction_on with
  | ind e ih =>
    rw [powRun,power]
    by_cases z : e=0
    · simp only [dite_eq_left z,reduce_value]
    · have h := ih (e/2) (Nat.div_lt_self (Nat.pos_of_ne_zero z) (by decide))
      simp only [dite_eq_right z,h]
      split <;> exact reduce_value _ _

theorem pow_bound (g a : Word (p:=p)) (e n : ℕ) (hm : (poly g).Monic)
    (hg : g.length ≤ n) (ha : a.length ≤ n) (hn : 1 ≤ n) :
    (powRun g a e).2 ≤ (e.size+1)*powStep n := by
  induction e using Nat.strong_induction_on with
  | ind e ih =>
    rw [powRun]
    by_cases z : e=0
    · subst e
      simp only [Nat.size_zero,zero_add,one_mul]
      exact (reduce_bound _ _ n (by simp; omega) hg).trans (by unfold powStep; omega)
    have ep := Nat.pos_of_ne_zero z
    have step := ih (e/2) (Nat.div_lt_self ep (by decide))
    have less := NativeJacobiClock.shorter_div2 ep
    have prev := step.trans (Nat.mul_le_mul_right (powStep n) (show (e/2).size+1 ≤ e.size by omega))
    let h := (powRun g a (e/2)).1
    have lh : h.length ≤ n := by
      unfold h
      rw [pow_value]
      exact (power_length g a _ hm).trans hg
    have ls : (mul h h).length ≤ 2*n := (mul_length h h).trans (by omega)
    have lm : (mul (mul h h) a).length ≤ 3*n := (mul_length _ _).trans (by omega)
    have prod (i j : ℕ) (hi : i ≤ 2*n) (hj : j ≤ n) :
        productCost i j ≤ productCost (2*n) n :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
    have c := prod h.length h.length (by omega) lh
    have d := prod (mul h h).length a.length ls ha
    rw [Nat.succ_mul]
    simp only [dite_eq_right z]
    split
    · have r := reduce_bound (mul h h) g n (by omega) hg
      dsimp only [h] at c r
      dsimp only
      unfold powStep at *
      omega
    · have r := reduce_bound (mul (mul h h) a) g n lm hg
      dsimp only [h] at c d r
      dsimp only
      unfold powStep at *
      omega

end BitProbeDenseClock
