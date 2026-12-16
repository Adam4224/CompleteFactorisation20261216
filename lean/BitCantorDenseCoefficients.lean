module

public import GuardedCantorSetup

@[expose] public section

/-! Dense low-degree-first coefficients for the actual composite-ring
genus-two operations. The polynomial conversion is used only in proofs. -/
namespace BitCantorDenseCoefficients

open Polynomial
open scoped Polynomial
set_option maxHeartbeats 1800000
set_option maxRecDepth 8500

abbrev Dense (R : Type*) := List R

noncomputable def poly {R : Type*} [CommRing R] : Dense R → R[X]
  | [] => 0
  | a :: q => C a + X * poly q

def coeff {R : Type*} [Zero R] (q : Dense R) (i : ℕ) : R := q.getD i 0

theorem coeff_eq {R : Type*} [CommRing R] (q : Dense R) (i : ℕ) :
    (poly q).coeff i = coeff q i := by
  induction q generalizing i with
  | nil => simp [poly,coeff]
  | cons a q ih =>
    cases i with
    | zero => simp [poly, coeff, Polynomial.coeff_X_mul_zero]
    | succ i => simp [poly, coeff, Polynomial.coeff_X_mul, ih]

def add {R : Type*} [Add R] : Dense R → Dense R → Dense R
  | [], q => q
  | x::xs, [] => x::xs
  | x::xs, y::ys => (x+y)::add xs ys

theorem add_eq {R : Type*} [CommRing R] (a b : Dense R) : poly (add a b) = poly a + poly b := by
  induction a generalizing b with
  | nil => simp [add,poly]
  | cons x xs ih =>
    cases b with
    | nil => simp [add,poly]
    | cons y ys => simp only [add,poly,ih,map_add]; ring

def neg {R : Type*} [Neg R] (a : Dense R) : Dense R := a.map Neg.neg

theorem neg_eq {R : Type*} [CommRing R] (a : Dense R) : poly (neg a) = -poly a := by
  induction a with
  | nil => simp [neg,poly]
  | cons x xs ih => simp only [neg,List.map_cons,poly,map_neg] at *; rw [ih]; ring

def sub {R : Type*} [Add R] [Neg R] (a b : Dense R) : Dense R := add a (neg b)

theorem sub_eq {R : Type*} [CommRing R] (a b : Dense R) : poly (sub a b) = poly a - poly b := by
  rw [sub,add_eq,neg_eq,sub_eq_add_neg]

def scale {R : Type*} [Mul R] (x : R) (a : Dense R) : Dense R := a.map (x * ·)

theorem scale_eq {R : Type*} [CommRing R] (x : R) (a : Dense R) : poly (scale x a) = C x * poly a := by
  induction a with
  | nil => simp [scale,poly]
  | cons y ys ih => simp only [scale,List.map_cons,poly,map_mul] at *; rw [ih]; ring

def mul {R : Type*} [Zero R] [Add R] [Mul R] : Dense R → Dense R → Dense R
  | [], _ => []
  | a::as, b => add (scale a b) (0::mul as b)

theorem mul_eq {R : Type*} [CommRing R] (a b : Dense R) : poly (mul a b) = poly a * poly b := by
  induction a with
  | nil => simp [mul,poly]
  | cons a as ih => simp only [mul,poly,add_eq,scale_eq,map_zero,zero_add,ih]; ring

def pow {R : Type*} [Zero R] [One R] [Add R] [Mul R] (a : Dense R) : ℕ → Dense R
  | 0 => [1]
  | k+1 => mul (pow a k) a

theorem pow_eq {R : Type*} [CommRing R] (a : Dense R) (k : ℕ) : poly (pow a k) = poly a ^ k := by
  induction k with
  | zero => simp [pow,poly]
  | succ k ih => simp only [pow,pow_succ,mul_eq,ih]

def monomial {R : Type*} [Zero R] (k : ℕ) (a : R) : Dense R := List.replicate k 0 ++ [a]

theorem monomial_eq {R : Type*} [CommRing R] (k : ℕ) (a : R) : poly (monomial k a) = C a * X^k := by
  induction k with
  | zero => simp [monomial,poly]
  | succ k ih =>
    simp only [monomial,List.replicate_succ,List.cons_append,poly,map_zero,zero_add] at *
    change X * poly (List.replicate k 0 ++ [a]) = _
    rw [ih,pow_succ]
    ring

def fromFn {R : Type*} {k : ℕ} (a : Fin k → R) : Dense R := List.ofFn a

theorem from_fn {R : Type*} [CommRing R] {k : ℕ} (a : Fin k → R) :
    poly (fromFn a) = CoefficientFibres.pack a := by
  ext i
  rw [coeff_eq]
  by_cases hi : i<k
  · simpa [fromFn, coeff, List.getD_eq_getElem?_getD, hi] using
      (CoefficientFibres.packCoeff a ⟨i,hi⟩).symm
  · have hm : (CoefficientFibres.pack a).degree < k := CoefficientFibres.packDegree a
    have above : (CoefficientFibres.pack a).degree < i := hm.trans_le (by exact_mod_cast Nat.le_of_not_gt hi)
    rw [coeff_eq_zero_of_degree_lt above]
    simp [fromFn, coeff, List.getD_eq_getElem?_getD, hi]

end BitCantorDenseCoefficients

set_option linter.hashCommand false in
#print axioms BitCantorDenseCoefficients.mul_eq
