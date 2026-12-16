module

public import BitGenusCMNondegenerate

@[expose] public section

/-! Higher level theta sections. We keep their functions in unitary
coordinates and keep track of holomorphy and integrality separately. -/
noncomputable section
namespace BitGenusCM
open Module
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 8500
open Real Periods

namespace Periods
open Riemann
variable {M : Type} [AddCommGroup M] {L : Periods M} {ε : Characteristic}
open Normalized
variable {O : ValuationSubring ℂ} {n m k : ℕ}

def shift (n : ℕ) (a : V) (F : V → ℂ) (z : V) := phase a (-z) ^ n * F (z+a)
def weighted (n : ℕ) (F : V → ℂ) (z : V) := weight z ^ n * F z

structure Entire (F : V → ℂ) : Prop where
  continuous : Continuous F
  line : ∀ g : ℂ → V, Differentiable ℂ g → Differentiable ℂ (fun z => F (g z))

def Degree (n : ℕ) (F : V → ℂ) := Entire (weighted n F)

def Law (L : Periods M) (n : ℕ) (F : V → ℂ) :=
  ∀ (a : M) (z : V), F (z+L.ι a) = phase (L.ι a) z ^ n * F z

structure Level (L : Periods M) (O : ValuationSubring ℂ) (n : ℕ) (F : V → ℂ) : Prop where
  hol : Degree n F
  law : L.Law n F
  bound : L.Bounded O F

variable {F G : V → ℂ}

theorem Entire.mul (h : Entire F) (g : Entire G) : Entire (fun z => F z * G z) :=
  ⟨h.continuous.mul g.continuous,fun x dx => (h.line x dx).mul (g.line x dx)⟩

theorem Entire.pow (h : Entire F) (k : ℕ) : Entire (fun z => F z ^ k) :=
  ⟨h.continuous.pow _,fun x dx => (h.line x dx).pow _⟩

theorem Entire.comp (h : Entire F) {A : V → V} (ha : Differentiable ℂ A) :
    Entire (fun z => F (A z)) :=
  ⟨h.continuous.comp ha.continuous,fun _ dx => h.line _ (ha.comp dx)⟩

theorem Degree.mul (h : Degree n F) (g : Degree m G) : Degree (n+m) (fun z => F z * G z) := by
  have e : weighted (n+m) (fun z => F z * G z) =
      fun z => weighted n F z * weighted m G z := by funext z; rw [weighted,weighted,weighted,pow_add]; ring
  rw [Degree,e]
  exact Entire.mul h g

theorem Degree.pow (h : Degree n F) (k : ℕ) : Degree (n*k) (fun z => F z ^ k) := by
  have e : weighted (n*k) (fun z => F z ^ k) =
      fun z => weighted n F z ^ k := by funext z; rw [weighted,weighted,pow_mul,mul_pow]
  rw [Degree,e]
  exact Entire.pow h k

theorem Level.mul (h : L.Level O n F) (g : L.Level O m G) :
    L.Level O (n+m) (fun z => F z * G z) := by
  refine ⟨h.hol.mul g.hol,fun a z => ?_,fun z hz => ?_⟩
  · rw [h.law,g.law,pow_add]; ring
  · rw [map_mul]
    exact (mul_le_mul_of_nonneg_right (h.bound z hz) zero_le).trans (by rw [one_mul]; exact g.bound z hz)

theorem Level.pow (h : L.Level O n F) (k : ℕ) : L.Level O (n*k) (fun z => F z ^ k) := by
  refine ⟨h.hol.pow k,fun a z => ?_,fun z hz => ?_⟩
  · rw [h.law,pow_mul,mul_pow]
  · rw [map_pow]; exact pow_le_one₀ zero_le (h.bound z hz)

theorem shift_weight (n : ℕ) (a : V) (F : V → ℂ) (z : V) :
    weighted n (shift n a F) z = kernel (-a) z ^ n * weighted n F (z+a) := by
  have e := τ_weight a (fun _ => 1) z
  simp only [τ,mul_one] at e
  rw [weighted,weighted,shift,← mul_assoc,← mul_pow,e,mul_pow,mul_assoc]

theorem Degree.shifted (h : Degree n F) (a : V) : Degree n (shift n a F) := by
  have ker : Entire (kernel (-a)) := by
    have d := (innerSL ℂ (-a)).differentiable
    have hd : Differentiable ℂ (kernel (-a)) :=
      ((d.sub_const (inner ℂ (-a) (-a) / 2)).const_mul (π:ℂ)).cexp
    exact ⟨hd.continuous,fun _ hg => hd.comp hg⟩
  rw [Degree,funext (shift_weight n a F)]
  exact (ker.pow n).mul (Entire.comp h (differentiable_id.add_const a))

theorem shift_mag {a z : V} (ha : a ∈ L.rational) (hz : z ∈ L.rational) :
    O.valuation (shift n a F z) = O.valuation (F (z+a)) := by
  rw [shift,map_mul,map_pow,val_phase O ha (L.rational.neg_mem hz),one_pow,one_mul]

theorem Bounded.shifted (h : L.Bounded O F) {a : V} (ha : a ∈ L.rational) (n : ℕ) :
    L.Bounded O (shift n a F) :=
  fun _ hz => (shift_mag ha hz).le.trans (h _ (L.rational.add_mem hz ha))

theorem shift_mul (n : ℕ) (a b : V) (F : V → ℂ) (z : V) :
    shift n a (shift n b F) z = phase a b ^ n * shift n (a+b) F z := by
  have h : phase b (-a) = phase a b := by rw [phase_neg',phase_swap a b,inv_inv]
  rw [shift,shift,shift,neg_add,phase_add',h,phase_add,add_assoc,mul_pow,mul_pow]
  ring

theorem Law.shifted (h : L.Law n F) (a : V) (b : M) (z : V) :
    shift n a F (z + L.ι b) =
      phase (L.ι b) a ^ (2*n) * (phase (L.ι b) z ^ n * shift n a F z) := by
  rw [shift,shift,add_right_comm z,h,phase_add',neg_add,phase_add',phase_neg' a (L.ι b),
    phase_swap (L.ι b) a,inv_inv,mul_pow,mul_pow,pow_mul',sq]
  ring

end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Law.shifted
