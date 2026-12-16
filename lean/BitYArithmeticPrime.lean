module

public import BitYArithmeticBase
public import NativeLiteralPrimeTest

@[expose] public section

/-!
A tree implementation of the exact literal Euler–Jacobi test. It
enumerates the original descending base range, checking gcd, modular
power and a signed Jacobi symbol. The correctness proof compares
executions, so the analytic hypotheses needed to characterize primes
are absent from this module.
-/
namespace BitYArithmetic
open BitXCode BitXHeap.Tree NativeEulerJacobi

def scanBody : T :=
  let a := T.fst .arg
  let n := T.snd .arg
  let next := T.app .self (.mk (.app predCode a) n)
  .branch a (.literal (.bit true)) (.branch baseCode (.literal (.bit false)) next)

def scanPrice (w : ℕ) := basePrice w + 15*w + 21

theorem scan_counted (ρ : T) (n k : ℕ) (lt : k < n) (ho : n%2 = 1) (big : 1 < n) :
    Within scanBody (Frame scanBody ρ k n) (.bit (scan n k)) (k * scanPrice n.size + 5) := by
  induction k with
  | zero =>
    rw [scan]
    exact ⟨_,by omega,.no (zero first) .literal⟩
  | succ k ih =>
    obtain ⟨i,hi,ei⟩ := base_counted (.pair scanBody ρ) (k+1) n lt ho big
    rw [scan,Nat.succ_mul]
    cases e : atBase n (k+1) <;> rw [e] at ei
    · unfold scanPrice
      exact ⟨_,by omega,positive first (Nat.succ_pos k) (.no ei .literal)⟩
    · obtain ⟨c,hc,ec⟩ := ih (by omega)
      obtain ⟨j,hj,ej⟩ := pred_counted (first (body := scanBody) (ρ := ρ) (m := k+1) (n := n))
      rw [Nat.add_sub_cancel] at ej
      have h := Nat.size_le_size lt.le
      unfold scanPrice at *
      refine ⟨_,?_,positive first (Nat.succ_pos k) (.yes ei
        (.app (.snd .env) (.mk ej second) ec))⟩
      omega

def capCode (C : ℕ) : T :=
  let w := T.app succCode (.app sizeCode .arg)
  .app (.app mulCode (.literal (num C))) (.app (.app powCode w) (.literal (num 5)))

def capPrice (C w : ℕ) :=
  53*w + 3*powStepCost (5*(w+1)+1) + C.size*(64*(5*(w+1)+1)+60)+56

theorem cap_counted (C n : ℕ) (z : T) :
    Within (capCode C) (.pair (num n) z) (num (C*(n.size+1)^5)) (capPrice C n.size) := by
  have e : Counted .arg (.pair (num n) z) (num n) 2 := .fst .env
  obtain ⟨i,hi,ei⟩ := size_counted e
  obtain ⟨j,hj,ej⟩ := succ_counted ei
  obtain ⟨r,hr,er⟩ := pow_counted ej (Counted.literal (v:=num 5))
  obtain ⟨c,hc,ec⟩ := mul_counted (Counted.literal (v:=num C)) er
  have s : n.size.size ≤ n.size := Nat.size_le.mpr Nat.lt_two_pow_self
  have b : (n.size+1).size ≤ n.size+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  have lim := (size_pow (n.size+1) 5).trans (Nat.add_le_add_right (Nat.mul_le_mul_left 5 b) 1)
  have h : max 1 ((n.size+1)^5).size ≤ 5*(n.size+1)+1 := by omega
  have cost : powStepCost (max 1 ((n.size+1)^5).size) ≤ powStepCost (5*(n.size+1)+1) := by
    unfold powStepCost
    gcongr
  have prod := Nat.mul_le_mul_left C.size
    (Nat.add_le_add_right (Nat.mul_le_mul_left 64 lim) 60)
  unfold powCost at hr
  rw [show Nat.size 5 = 3 by decide] at hr
  unfold capPrice
  exact ⟨c,by omega,ec⟩

def boundCode (C : ℕ) : T :=
  .branch (.app (.app ltCode (capCode C)) .arg) (.app predCode .arg) (capCode C)

theorem bound_counted (C n : ℕ) (z : T) :
    Within (boundCode C) (.pair (num n) z) (num (bound C n))
      (2*capPrice C n.size + 53*n.size+48) := by
  have e : Counted .arg (.pair (num n) z) (num n) 2 := .fst .env
  obtain ⟨i,hi,ei⟩ := cap_counted C n z
  obtain ⟨j,hj,ej⟩ := lt_counted ei e
  unfold bound
  by_cases h : C*(n.size+1)^5 < n
  · rw [decide_eq_true h] at ej
    rw [min_eq_right (by omega)]
    exact ⟨_,by omega,.yes ej ei⟩
  · rw [decide_eq_false h] at ej
    rw [min_eq_left (by omega)]
    obtain ⟨r,hr,er⟩ := pred_counted e
    exact ⟨_,by omega,.no ej er⟩

def testBody (C : ℕ) : T :=
  let two := T.literal (num 2)
  let no := T.literal (.bit false)
  let run := T.app (.lam scanBody) (.mk (boundCode C) .arg)
  .branch (.app (.app eqCode .arg) two)
    (.branch (.app (.app ltCode .arg) two) (.branch (.fst .arg) no run) no)
    (.literal (.bit true))

def testPrice (C w : ℕ) :=
  C*(w+1)^5*scanPrice w + 2*capPrice C w + 53*w + 435

theorem test_counted (C n : ℕ) (z : T) :
    Within (testBody C) (.pair (num n) z) (.bit (test C n)) (testPrice C n.size) := by
  have e : Counted .arg (.pair (num n) z) (num n) 2 := .fst .env
  obtain ⟨i,hi,eq⟩ := eq_counted e (Counted.literal (v := num 2))
  obtain ⟨j,hj,lt⟩ := lt_counted e (Counted.literal (v := num 2))
  rw [show Nat.size 2 = 2 by decide] at hi hj
  unfold test testPrice
  by_cases h : n=2
  · rw [ite_eq_left h]
    rw [decide_eq_true h] at eq
    exact ⟨_,by omega,.yes eq .literal⟩
  rw [ite_eq_right h]
  rw [decide_eq_false h] at eq
  by_cases l : n<2
  · rw [ite_eq_left (Or.inl l)]
    rw [decide_eq_true l] at lt
    exact ⟨_,by omega,.no eq (.yes lt .literal)⟩
  rw [decide_eq_false l] at lt
  by_cases a : n%2=1
  · have neg : ¬ (n<2 ∨ Even n) := by rw [Nat.even_iff]; omega
    rw [ite_eq_right neg]
    obtain ⟨k,hk,ek⟩ := bound_counted C n z
    obtain ⟨c,hc,ec⟩ := scan_counted (.pair (num n) z) n (bound C n)
      (bound_lt C (by omega)) a (by omega)
    have := Nat.mul_le_mul_right (scanPrice n.size)
      (show bound C n ≤ C*(n.size+1)^5 from min_le_right _ _)
    exact ⟨_,by omega,.no eq (.no lt (.yes (odd e a) (.app .lam (.mk ek e) ec)))⟩
  · rw [ite_eq_left (Or.inr (Nat.even_iff.mpr (by omega)))]
    exact ⟨_,by omega,.no eq (.no lt (.no (even e a) .literal))⟩

def primeCode : T := .lam (testBody NativeLiteralPrimeTest.constant)
def primePrice (w : ℕ) := testPrice NativeLiteralPrimeTest.constant w + 2

theorem prime_counted {x ρ : T} {n p : ℕ} (h : Counted x ρ (num n) p) :
    Within (.app primeCode x) ρ (.bit (NativeLiteralPrimeTest.test n)) (p+primePrice n.size) := by
  obtain ⟨c,hc,ec⟩ := test_counted NativeLiteralPrimeTest.constant n (.pair (testBody NativeLiteralPrimeTest.constant) ρ)
  unfold primePrice
  exact ⟨_,by omega,.app .lam h ec⟩

theorem literal_prime (ρ : T) :
    Realizes (Arrow RN (fun _ => RB)) NativeLiteralPrimeTest.test primeCode ρ := by
  apply Realizes.lam
  rintro n _ rfl
  obtain ⟨_,_,ec⟩ := test_counted NativeLiteralPrimeTest.constant n _
  exact ⟨_,ec.value,rfl⟩

theorem testPrice_bound (C w : ℕ) :
    testPrice C w + 2 ≤ 1000000 * (C + C.size + 1) * (w+1)^8 := by
  unfold testPrice scanPrice basePrice gcdStepCost powModStep mulRed jacobiStep capPrice powStepCost
  apply Int.ofNat_le.mp
  rw [← sub_nonneg]
  push_cast
  ring_nf
  positivity

theorem primePrice_bound (w : ℕ) : primePrice w ≤
    1000000 * (NativeLiteralPrimeTest.constant + NativeLiteralPrimeTest.constant.size + 1) * (w+1)^8 :=
  testPrice_bound _ _

end BitYArithmetic

set_option linter.hashCommand false in
#print axioms BitYArithmetic.literal_prime
set_option linter.hashCommand false in
#print axioms BitYArithmetic.prime_counted
