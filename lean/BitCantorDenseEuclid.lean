module

public import BitCantorDenseDivision
public import BitCantorDenseSetup

@[expose] public section

/-! Ordered arithmetic up to the guarded Bézout certificate. All three
coefficient tests and failure exits are preserved. -/
namespace BitCantorDenseEuclid

open Polynomial GuardedCantorArithmetic BitCantorDenseCoefficients
open BitCantorDenseDegree (lc zero zero_eq lc_eq trim trim_eq)
open BitCantorDenseDivision (divMod div_eq mod_eq)
open BitCantorDenseSetup (mapResult)
open scoped Polynomial

set_option maxHeartbeats 1800000

variable {n : ℕ} [NeZero n] [Fact (1<n)]

theorem map_bind {A B C D : Type*} (f : A → B) (g : C → D)
    {a : Result A} {b : Result B} (eq : mapResult f a = b)
    {k : A → Result C} {j : B → Result D}
    (h : ∀ x, mapResult g (k x) = j (f x)) :
    mapResult g (a.bind k) = b.bind j := by
  rw [← eq]
  cases a with
  | ok x => exact h x
  | factor d => rfl
  | invalid => rfl

def exactDivide (p q : Dense (ZMod n)) : Result (Dense (ZMod n)) :=
  let ans := divMod p q
  match (BitScreenArithmetic.guardMeter (lc ans.2)).1 with
  | .zero => .ok ans.1
  | .unit => .invalid
  | .factor d => .factor d

theorem exact_divide_eq (p q : Dense (ZMod n)) :
    mapResult poly (exactDivide p q) = GuardedCantorArithmetic.exactDivide (poly p) (poly q) := by
  rw [exactDivide,GuardedCantorArithmetic.exactDivide]
  simp only [BitScreenArithmetic.guard_value,lc_eq,mod_eq]
  cases GenusTwoCompositeDraw.test (poly p %ₘ poly q).leadingCoeff with
  | zero => exact congrArg Result.ok (div_eq p q)
  | unit => rfl
  | factor d => rfl

def normalize (f : Dense (ZMod n)) : Result (Dense (ZMod n) × ZMod n) :=
  let a := lc f
  match (BitScreenArithmetic.guardMeter a).1 with
  | .zero => .ok ([],1)
  | .unit => .ok (trim (scale a⁻¹ f),a⁻¹)
  | .factor d => .factor d

noncomputable def normalizedImage (p : Dense (ZMod n) × ZMod n) : (ZMod n)[X] × ZMod n :=
  (poly p.1,p.2)

theorem normalize_eq (f : Dense (ZMod n)) :
    mapResult normalizedImage (normalize f) = GuardedCantorArithmetic.normalize (poly f) := by
  rw [normalize,GuardedCantorArithmetic.normalize]
  simp only [BitScreenArithmetic.guard_value,lc_eq]
  cases GenusTwoCompositeDraw.test (poly f).leadingCoeff with
  | zero => rfl
  | unit => simp only [mapResult,normalizedImage,trim_eq,scale_eq]
  | factor d => rfl

structure BezoutDense (n : ℕ) where
  d : Dense (ZMod n)
  s : Dense (ZMod n)
  t : Dense (ZMod n)

noncomputable def bezoutImage (b : BezoutDense n) : Bezout (ZMod n) := ⟨poly b.d,poly b.s,poly b.t⟩

def euclid : ℕ → Dense (ZMod n) → Dense (ZMod n) → Result (BezoutDense n)
  | 0, _, _ => .invalid
  | fuel+1, f, g => (normalize g).bind fun z =>
    if zero z.1 then (normalize f).bind fun w => .ok ⟨w.1,[w.2],[]⟩
    else
      let qr := divMod f z.1
      (euclid fuel z.1 qr.2).bind fun h => .ok ⟨h.d,h.t,scale z.2 (sub h.s (mul h.t qr.1))⟩

theorem euclid_eq (fuel : ℕ) (f g : Dense (ZMod n)) :
    mapResult bezoutImage (euclid fuel f g) = GuardedCantorArithmetic.euclid fuel (poly f) (poly g) := by
  classical
  induction fuel generalizing f g with
  | zero => rfl
  | succ fuel ih =>
    rw [euclid, GuardedCantorArithmetic.euclid]
    apply map_bind normalizedImage bezoutImage (normalize_eq g)
    intro z
    by_cases hz : zero z.1 = true
    · have h := (zero_eq z.1).1 hz
      simp only [hz, if_true, normalizedImage, h]
      apply map_bind normalizedImage bezoutImage (normalize_eq f)
      intro w
      simp [mapResult, bezoutImage, normalizedImage, poly]
    · have h := mt (zero_eq z.1).2 hz
      have h' : (normalizedImage z).1 ≠ 0 := h
      simp only [if_neg hz, if_neg h']
      simp only [normalizedImage]
      have target := ih z.1 (divMod f z.1).2
      rw [mod_eq] at target
      apply map_bind bezoutImage bezoutImage target
      intro b
      simp only [mapResult, bezoutImage, scale_eq, sub_eq, mul_eq, div_eq]
      rw [mul_comm (C z.2)]

def threeBezout (a b c : Dense (ZMod n)) : Result (BezoutDense n × Dense (ZMod n)) :=
  (euclid 4 a b).bind fun h =>
  (euclid 4 h.d c).bind fun k => .ok (⟨k.d,mul k.s h.s,mul k.s h.t⟩,k.t)

noncomputable def tripleImage (v : BezoutDense n × Dense (ZMod n)) : Bezout (ZMod n) × (ZMod n)[X] :=
  (bezoutImage v.1,poly v.2)

theorem three_eq (a b c : Dense (ZMod n)) :
    mapResult tripleImage (threeBezout a b c) = GuardedCantorStep.threeBezout (poly a) (poly b) (poly c) := by
  rw [threeBezout,GuardedCantorStep.threeBezout]
  apply map_bind bezoutImage tripleImage (euclid_eq 4 a b)
  intro h
  apply map_bind bezoutImage tripleImage (euclid_eq 4 h.d c)
  intro k
  simp only [mapResult, tripleImage, bezoutImage, mul_eq]

end BitCantorDenseEuclid

set_option linter.hashCommand false in
#print axioms BitCantorDenseEuclid.three_eq
