module

public import BitGenusCMDirectional

@[expose] public section

/-! Covariant derivative in unitary coordinates. Centering first makes
the derivative commute with all Heisenberg translations. -/
noncomputable section
namespace BitGenusCM
open Module
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 8500
open Real Periods

namespace Periods
open Riemann
variable {M : Type} [AddCommGroup M] {L : Periods M} {ε : Characteristic}
open Normalized
variable {O : ValuationSubring ℂ} {n m k : ℕ}

variable {F G : V → ℂ}

theorem Entire.dir_smul (h : Entire F) (a : ℂ) (u x : V) :
    dir F (a • u) x = a * dir F u x := by
  have d : HasDerivAt (fun t : ℂ => t*a) a 0 := by simpa using! (hasDerivAt_id' (0:ℂ)).mul_const a
  have e := (show HasDerivAt (fun t : ℂ => F (x+t • u)) (dir F u x) (0*a)
    by rw [zero_mul]; exact h.has u x).comp (0:ℂ) d
  rw [mul_comm]
  exact (h.has (a • u) x).unique (by simpa only [Function.comp_def,mul_smul] using! e)

theorem dir_const (c : ℂ) (F : V → ℂ) (u x : V) (h : Entire F) :
    dir (fun y => c * F y) u x = c * dir F u x := ((h.has u x).const_mul c).deriv

theorem dir_mul (h : Entire F) (g : Entire G) (u x : V) :
    dir (fun y => F y * G y) u x = dir F u x * G x + F x * dir G u x := by
  simpa only [zero_smul,add_zero,dir] using! ((h.has u x).mul (g.has u x)).deriv

def D (n : ℕ) (F : V → ℂ) (v z : V) := dir (weighted n (shift n z F)) v 0

theorem Degree.has (h : Degree n F) (v z : V) :
    HasDerivAt (fun t : ℂ => weighted n (shift n z F) (t • v)) (D n F v z) 0 := by
  simpa only [zero_add] using! Entire.has (h.shifted z) v 0

theorem Degree.D_add (h : Degree n F) (a b x : V) :
    D n F (a+b) x = D n F a x + D n F b x := Entire.dir_add (h.shifted x) _ _ _

theorem Degree.D_smul (h : Degree n F) (a : ℂ) (v x : V) :
    D n F (a • v) x = a * D n F v x := Entire.dir_smul (h.shifted x) _ _ _

def Degree.grad (h : Degree n F) (x : V) : V →ₗ[ℂ] ℂ where
  toFun v := D n F v x
  map_add' a b := h.D_add a b x
  map_smul' a v := h.D_smul a v x

@[simp] theorem centered_zero (n : ℕ) (F : V → ℂ) (z : V) :
    weighted n (shift n z F) 0 = F z := by simp [weighted,shift]

theorem Degree.D_translate (h : Degree n F) (a v z : V) :
    D n (shift n a F) v z = phase a (-z)^n * D n F v (z+a) := by
  have e (x) : weighted n (shift n z (shift n a F)) x =
      phase a (-z)^n * weighted n (shift n (z+a) F) x := by
    rw [weighted,shift_mul,phase_neg',← phase_swap a z,weighted,mul_left_comm]
  rw [D,funext e,dir_const _ _ _ _ (h.shifted _),D]

theorem centered_mul (n m : ℕ) (F G : V → ℂ) (z x : V) :
    weighted (n+m) (shift (n+m) z (fun y => F y * G y)) x =
      weighted n (shift n z F) x * weighted m (shift m z G) x := by
  simp only [weighted,shift,pow_add]
  ring

theorem Degree.D_mul (h : Degree n F) (g : Degree m G) (v z : V) :
    D (n+m) (fun y => F y * G y) v z = D n F v z * G z + F z * D m G v z := by
  rw [D,funext (centered_mul n m F G z),dir_mul (h.shifted z) (g.shifted z),centered_zero,centered_zero]
  rfl

theorem Degree.D_pow (h : Degree n F) (k : ℕ) (v z : V) :
    D (n*k) (fun y => F y ^ k) v z = k * F z ^ (k-1) * D n F v z := by
  have e (x) : weighted (n*k) (shift (n*k) z (fun y => F y ^ k)) x =
      weighted n (shift n z F) x ^ k := by simp only [weighted,shift,pow_mul,mul_pow]
  rw [D,funext e]
  simpa only [zero_smul,add_zero,centered_zero,dir] using!
    ((Entire.has (h.shifted z) v 0).pow k).deriv

theorem Degree.D_rescale (h : Degree n F) (k : ℕ) (v z : V) :
    D (k^2*n) (fun y => F (k • y)) v z = k * D n F v (k • z) := by
  have e (x) : weighted (k^2*n) (shift (k^2*n) z (fun y => F (k • y))) x =
      weighted n (shift n (k • z) F) (k • x) := by
    rw [weighted,weighted,shift,shift,weight_nsmul,← smul_neg,phase_nsmul,phase_nsmul',
      smul_add,← pow_mul (phase z (-x)),← sq,pow_mul,pow_mul (phase z (-x))]
  have a := h.has ((k:ℂ) • v) (k • z)
  have d := (h.rescale k).has v z
  simp only [e,smul_comm k] at d
  rw [← h.D_smul,Nat.cast_smul_eq_nsmul]
  exact d.unique (by simpa only [Nat.cast_smul_eq_nsmul] using! a)

end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Degree.D_translate
