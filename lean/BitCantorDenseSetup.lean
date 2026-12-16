module

public import BitCantorDenseCoefficients
public import BitScreenArithmeticEuclid

@[expose] public section

/-! The fixed-size Sylvester guards of the actual genus-two setup over
the composite modulus. Only the reached guard can return a factor. -/
namespace BitCantorDenseSetup

open Polynomial
open BitCantorDenseCoefficients (Dense poly coeff_eq add_eq mul_eq pow_eq scale_eq from_fn monomial_eq)
open GenusTwoCompositeDraw (Tape)
open GuardedCantorArithmetic (Result)
open scoped Polynomial BigOperators
set_option maxHeartbeats 2200000
set_option maxRecDepth 11000

def determinant {R : Type*} [CommRing R] : (d : ℕ) → Matrix (Fin d) (Fin d) R → R
  | 0, _ => 1
  | d+1, M => (List.ofFn fun j : Fin (d+1) =>
      (-1 : R)^j.val * M 0 j * determinant d (M.submatrix Fin.succ j.succAbove)).sum

theorem det_value {R : Type*} [CommRing R] (d : ℕ) (M : Matrix (Fin d) (Fin d) R) :
    determinant d M = M.det := by
  induction d with
  | zero => simp [determinant]
  | succ d ih =>
    rw [determinant, List.sum_ofFn, Matrix.det_succ_row_zero]
    apply Finset.sum_congr rfl
    intro j _
    rw [ih]

def sylvester {R : Type*} [CommRing R] (m k : ℕ) (f g : Dense R) :
    Matrix (Fin (k+m)) (Fin (k+m)) R :=
  fun i j => Fin.addCases (fun c : Fin k => if c.val ≤ i.val then BitCantorDenseCoefficients.coeff f (i.val-c.val) else 0)
    (fun c : Fin m => if c.val ≤ i.val then BitCantorDenseCoefficients.coeff g (i.val-c.val) else 0) j

theorem sylvester_eq {R : Type*} [CommRing R] (m k : ℕ) (f g : Dense R) :
    sylvester m k f g = GuardedCantorSetup.sylvester m k (poly f) (poly g) := by
  ext i j
  unfold sylvester GuardedCantorSetup.sylvester
  induction j using Fin.addCases with
  | left c => simp only [Fin.addCases_left, Polynomial.coeff_X_pow_mul', coeff_eq]
  | right c => simp only [Fin.addCases_right, Polynomial.coeff_X_pow_mul', coeff_eq]

def resultant {R : Type*} [CommRing R] (m k : ℕ) (f g : Dense R) : R :=
  determinant (k+m) (sylvester m k f g)

theorem resultant_eq {R : Type*} [CommRing R] (m k : ℕ) (f g : Dense R) :
    resultant m k f g = GuardedCantorSetup.resultant m k (poly f) (poly g) := by
  simp only [resultant,det_value,sylvester_eq,GuardedCantorSetup.resultant]

def derivFrom {R : Type*} [CommRing R] : ℕ → Dense R → Dense R
  | _, [] => []
  | j, a :: as => ((j:R)*a) :: derivFrom (j+1) as

private theorem deriv_coeff {R : Type*} [CommRing R] (q : Dense R) (j i : ℕ) :
    BitCantorDenseCoefficients.coeff (derivFrom j q) i = ((j+i:ℕ):R)*BitCantorDenseCoefficients.coeff q i := by
  induction q generalizing j i with
  | nil => simp [derivFrom,BitCantorDenseCoefficients.coeff]
  | cons a as ih =>
    cases i with
    | zero => simp [derivFrom,BitCantorDenseCoefficients.coeff]
    | succ i =>
      change BitCantorDenseCoefficients.coeff (derivFrom (j+1) as) i =
        ((j+(i+1):ℕ):R)*BitCantorDenseCoefficients.coeff as i
      rw [ih,show j+1+i=j+(i+1) by omega]

def derivative {R : Type*} [CommRing R] (q : Dense R) : Dense R := derivFrom 1 q.tail

theorem derivative_eq {R : Type*} [CommRing R] (q : Dense R) :
    poly (derivative q) = Polynomial.derivative (poly q) := by
  ext i
  rw [Polynomial.coeff_derivative, coeff_eq, coeff_eq, derivative, deriv_coeff, Nat.add_comm 1]
  cases q <;> simp [BitCantorDenseCoefficients.coeff,mul_comm]

def variableScale {R : Type*} [CommRing R] (c : R) : Dense R → Dense R
  | [] => []
  | a::as => a :: BitCantorDenseCoefficients.scale c (variableScale c as)

theorem scale_x {R : Type*} [CommRing R] (c : R) (f : Dense R) :
    poly (variableScale c f) = (poly f).comp (C c*X) := by
  induction f with
  | nil => simp [variableScale,poly]
  | cons a as ih =>
    simp only [variableScale,poly,add_comp,mul_comp,C_comp,X_comp,scale_eq,ih]
    ring

open BitCantorDenseCoefficients (add mul pow fromFn monomial scale)

structure Prepared (n : ℕ) where
  f : Dense (ZMod n)
  u : Dense (ZMod n)
  v : Dense (ZMod n)

def rawU {n : ℕ} (x : Tape n) : Dense (ZMod n) := add (monomial 2 1) (fromFn (GuardedCantorSetup.uCoeff x))
def rawV {n : ℕ} (x : Tape n) : Dense (ZMod n) := fromFn (GuardedCantorSetup.vCoeff x)
def rawF {n : ℕ} (x : Tape n) : Dense (ZMod n) :=
  add (mul (rawU x) (fromFn (GuardedCantorSetup.hCoeff x))) (pow (rawV x) 2)

theorem raw_u {n : ℕ} (x : Tape n) : poly (rawU x) = (GuardedCantorSetup.rawPoint x).u := by
  simp only [rawU,GuardedCantorSetup.rawPoint,add_eq,monomial_eq,C_1,one_mul,from_fn]

theorem raw_v {n : ℕ} (x : Tape n) : poly (rawV x) = (GuardedCantorSetup.rawPoint x).v := by
  simp only [rawV,GuardedCantorSetup.rawPoint,from_fn]

theorem raw_f {n : ℕ} (x : Tape n) : poly (rawF x) = GuardedCantorSetup.rawCurve x := by
  simp only [rawF,GuardedCantorSetup.rawCurve,add_eq,mul_eq,from_fn,pow_eq,raw_u,raw_v]

def scaled {n : ℕ} (a : ZMod n) (k : ℕ) (f : Dense (ZMod n)) : Dense (ZMod n) :=
  scale (a^k) (variableScale a⁻¹ f)

theorem scaled_eq {n : ℕ} (a : ZMod n) (k : ℕ) (f : Dense (ZMod n)) :
    poly (scaled a k f) = GuardedCantorSetup.scaled a k (poly f) := by
  simp only [scaled, scale_eq, scale_x, GuardedCantorSetup.scaled]

def prepared {n : ℕ} (x : Tape n) : Prepared n :=
  let lead := GuardedCantorSetup.lead x
  ⟨scaled lead 4 (rawF x),scaled lead 2 (rawU x),scaled lead 2 (rawV x)⟩

def scalars {n : ℕ} (x : Tape n) : List (ZMod n) :=
  let f := rawF x
  let u := rawU x
  let lead := GuardedCantorSetup.lead x
  [lead⁻¹*resultant 5 4 f (derivative f), -resultant 2 1 u (derivative u), resultant 2 5 u f]

theorem scalars_eq {n : ℕ} (x : Tape n) : scalars x = GuardedCantorSetup.guardScalars x := by
  simp only [scalars,GuardedCantorSetup.guardScalars,resultant_eq,derivative_eq,raw_u,raw_f]

def mapResult {A B : Type*} (f : A → B) : Result A → Result B
  | .ok a => .ok (f a)
  | .factor d => .factor d
  | .invalid => .invalid

def guard {n : ℕ} (a : ZMod n) : Result Unit :=
  match (BitScreenArithmetic.guardMeter a).1 with
  | .zero => .invalid
  | .unit => .ok ()
  | .factor d => .factor d

theorem guard_eq {n : ℕ} [NeZero n] (a : ZMod n) :
    guard a = mapResult (fun _ => ()) (GuardedCantorSetup.guardUnit a) := by
  unfold guard GuardedCantorSetup.guardUnit
  rw [BitScreenArithmetic.guard_value]
  split <;> split <;> simp_all [mapResult]

def guards {n : ℕ} : List (ZMod n) → Result Unit
  | [] => .ok ()
  | a :: as => (guard a).bind (fun _ => guards as)

theorem guards_eq {n : ℕ} [NeZero n] (xs : List (ZMod n)) : guards xs = GuardedCantorSetup.guardList xs := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    rw [guards, GuardedCantorSetup.guardList, guard_eq, ih]
    cases GuardedCantorSetup.guardUnit a <;> rfl

def setup {n : ℕ} (x : Tape n) : Result (Prepared n) :=
  (guard (GuardedCantorSetup.lead x)).bind (fun _ => (guards (scalars x)).bind fun _ => .ok (prepared x))

noncomputable def image {n : ℕ} (a : Prepared n) : (ZMod n)[X] × GuardedCantorStep.Pair (ZMod n) :=
  (poly a.f,⟨poly a.u,poly a.v⟩)

private theorem prepared_eq {n : ℕ} [NeZero n] [Fact (1<n)] (x : Tape n) (h : IsUnit (GuardedCantorSetup.lead x)) :
    image (prepared x) = ((GuardedCantorSetup.makeInput x h).f,(GuardedCantorSetup.makeInput x h).point) := by
  simp only [image,prepared,scaled_eq,raw_f,raw_u,raw_v,GuardedCantorSetup.makeInput]

theorem setup_eq {n : ℕ} [NeZero n] [Fact (1<n)] (x : Tape n) :
    mapResult image (setup x) = mapResult (fun a => (a.f,a.point)) (GuardedCantorSetup.setup x) := by
  rw [setup, GuardedCantorSetup.setup, guard_eq, guards_eq, scalars_eq]
  cases GuardedCantorSetup.guardUnit (GuardedCantorSetup.lead x) with
  | factor d => rfl
  | invalid => rfl
  | ok unit =>
    cases GuardedCantorSetup.guardList (GuardedCantorSetup.guardScalars x) with
    | factor d => rfl
    | invalid => rfl
    | ok u => simpa only [mapResult, Result.bind] using congrArg Result.ok (prepared_eq x unit.down)

end BitCantorDenseSetup

set_option linter.hashCommand false in
#print axioms BitCantorDenseSetup.setup_eq
