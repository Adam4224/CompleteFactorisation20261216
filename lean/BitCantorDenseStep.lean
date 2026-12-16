module

public import BitCantorDenseEuclid

@[expose] public section

/-! Actual guarded composition and reduction on native dense data. Failure
and factor exits follow the same order as the polynomial reference. -/
namespace BitCantorDenseStep

open Polynomial GuardedCantorArithmetic BitCantorDenseCoefficients
open BitCantorDenseDegree (degree_eq trim trim_eq)
open BitCantorDenseDivision (divMod mod_eq)
open BitCantorDenseSetup (mapResult)
open BitCantorDenseEuclid (BezoutDense tripleImage normalizedImage map_bind)
open scoped Polynomial

set_option maxHeartbeats 1800000

variable {n : ℕ} [NeZero n] [Fact (1<n)]

structure Pair (n : ℕ) where
  u : Dense (ZMod n)
  v : Dense (ZMod n)

noncomputable def pairImage (a : Pair n) : GuardedCantorStep.Pair (ZMod n) := ⟨poly a.u,poly a.v⟩

def numerator (f : Dense (ZMod n)) (a b : Pair n) (h : BezoutDense n × Dense (ZMod n)) : Dense (ZMod n) :=
  add (add (mul (mul h.1.s a.u) b.v) (mul (mul h.1.t b.u) a.v)) (mul h.2 (add (mul a.v b.v) f))

theorem numerator_eq (f : Dense (ZMod n)) (a b : Pair n) (h : BezoutDense n × Dense (ZMod n)) :
    poly (numerator f a b h) = GuardedCantorStep.numerator (poly f) (pairImage a) (pairImage b) (tripleImage h) := by
  simp only [numerator,GuardedCantorStep.numerator,add_eq,mul_eq,pairImage,tripleImage,BitCantorDenseEuclid.bezoutImage]

def compose (f : Dense (ZMod n)) (a b : Pair n) : Result (Pair n) :=
  (BitCantorDenseEuclid.threeBezout a.u b.u (add a.v b.v)).bind fun h =>
  (BitCantorDenseEuclid.exactDivide a.u h.1.d).bind fun q =>
  (BitCantorDenseEuclid.exactDivide b.u h.1.d).bind fun r =>
  (BitCantorDenseEuclid.exactDivide (numerator f a b h) h.1.d).bind fun w =>
  let u := trim (mul q r)
  .ok ⟨u,trim (divMod w u).2⟩

theorem compose_eq (f : Dense (ZMod n)) (a b : Pair n) :
    mapResult pairImage (compose f a b) = GuardedCantorStep.compose (poly f) (pairImage a) (pairImage b) := by
  rw [compose, GuardedCantorStep.compose]
  have triple := BitCantorDenseEuclid.three_eq a.u b.u (add a.v b.v)
  rw [add_eq] at triple
  apply map_bind tripleImage pairImage triple
  intro h
  apply map_bind poly pairImage (BitCantorDenseEuclid.exact_divide_eq a.u h.1.d)
  intro q
  apply map_bind poly pairImage (BitCantorDenseEuclid.exact_divide_eq b.u h.1.d)
  intro r
  have num := BitCantorDenseEuclid.exact_divide_eq (numerator f a b h) h.1.d
  rw [numerator_eq] at num
  apply map_bind poly pairImage num
  intro w
  simp only [mapResult,pairImage,trim_eq,mod_eq,mul_eq]

def reduce (f : Dense (ZMod n)) (a : Pair n) : Result (Pair n) :=
  if BitCantorDenseDegree.degree a.u ≤ 2 then .ok a
  else (BitCantorDenseEuclid.exactDivide (sub f (pow a.v 2)) a.u).bind fun q =>
    (BitCantorDenseEuclid.normalize q).bind fun z => .ok ⟨z.1,trim (divMod (neg a.v) z.1).2⟩

theorem reduce_eq (f : Dense (ZMod n)) (a : Pair n) :
    mapResult pairImage (reduce f a) = GuardedCantorStep.reduce (poly f) (pairImage a) := by
  classical
  rw [reduce,GuardedCantorStep.reduce]
  simp only [degree_eq]
  by_cases h : (poly a.u).natDegree ≤ 2
  · have h' : (pairImage a).u.natDegree ≤ 2 := h
    simp only [if_pos h, if_pos h']
    rfl
  · have h' : ¬ (pairImage a).u.natDegree ≤ 2 := h
    simp only [if_neg h, if_neg h']
    simp only [pairImage]
    have quo := BitCantorDenseEuclid.exact_divide_eq (sub f (pow a.v 2)) a.u
    rw [sub_eq,pow_eq] at quo
    apply map_bind poly pairImage quo
    intro q
    apply map_bind normalizedImage pairImage (BitCantorDenseEuclid.normalize_eq q)
    intro z
    simp only [mapResult,pairImage,normalizedImage,trim_eq,mod_eq,neg_eq]

def addPoint (f : Dense (ZMod n)) (a b : Pair n) : Result (Pair n) :=
  (compose f a b).bind (reduce f)

theorem add_eq_reference (f : Dense (ZMod n)) (a b : Pair n) :
    mapResult pairImage (addPoint f a b) = GuardedCantorStep.add (poly f) (pairImage a) (pairImage b) := by
  rw [addPoint,GuardedCantorStep.add]
  exact map_bind pairImage pairImage (compose_eq f a b) (reduce_eq f)

end BitCantorDenseStep

set_option linter.hashCommand false in
#print axioms BitCantorDenseStep.add_eq_reference
