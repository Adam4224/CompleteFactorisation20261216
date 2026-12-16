module

public import BitGenusCMStableSupport

@[expose] public section

/-! The alternating phase pairing after reduction, on the divisible group of rational lifts. -/
noncomputable section
namespace BitGenusCM
open Module
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8500
open Real Periods

namespace Periods
open Riemann
variable {M : Type} [AddCommGroup M] {L : Periods M} {ε : Characteristic}
open Normalized
variable {O : ValuationSubring ℂ} {n m k : ℕ}

variable {F G : V → ℂ}

variable {f g : Fn L O} {N : L.Normalized O} {v x : V}

variable {x y : Q L}


def rho (O : ValuationSubring ℂ) (x y : Q L) := red O (phase x.val y.val)
def period (L : Periods M) (i : M) : Q L := ⟨L.ι i,L.rational_period i⟩
def mid (x : Q L) : Q L := ⟨half x.val,L.rational_half x.property⟩

theorem mid_add (x y : Q L) : mid (x+y) = mid x + mid y := Subtype.ext (half_add _ _)
theorem mid_sub (x y : Q L) : mid (x-y) = mid x - mid y := Subtype.ext (half_sub _ _)
@[simp] theorem mid_twice (x : Q L) : mid (x+x) = x := Subtype.ext (half_twice _)
@[simp] theorem twice_mid (x : Q L) : mid x + mid x = x := Subtype.ext (twice_half _)

theorem hp_add (L : Periods M) (i j : M) : L.hpoint (i+j) = L.hpoint i + L.hpoint j :=
  Subtype.ext (by change half (L.ι _) = _; rw [map_add,half_add]; rfl)
theorem hp_sub (L : Periods M) (i j : M) : L.hpoint (i-j) = L.hpoint i - L.hpoint j :=
  Subtype.ext (by change half (L.ι _) = _; rw [map_sub,half_sub]; rfl)
theorem hp_twice (L : Periods M) (i : M) : L.hpoint i + L.hpoint i = L.period i :=
  twice_mid (L.period i)
@[simp] theorem hp_zero (L : Periods M) : L.hpoint 0 = 0 :=
  Subtype.ext (by change half (L.ι 0) = 0; simp)
theorem per_add (L : Periods M) (i j : M) : L.period (i+j) = L.period i + L.period j :=
  Subtype.ext (map_add _ _ _)
theorem per_sub (L : Periods M) (i j : M) : L.period (i-j) = L.period i - L.period j :=
  Subtype.ext (map_sub _ _ _)
@[simp] theorem per_zero (L : Periods M) : L.period 0 = 0 := Subtype.ext (map_zero _)

variable (O) (x y z : Q L)
theorem rho_ne : rho O x y ≠ 0 := red_ne (val_phase O x.property y.property)
theorem rho_add : rho O (x+y) z = rho O x z * rho O y z := by
  change red O (phase (x.val+y.val) z.val) = _
  rw [phase_add,red_mul (val_phase O x.property z.property).le (val_phase O y.property z.property).le]
  rfl
theorem rho_add' : rho O x (y+z) = rho O x y * rho O x z := by
  change red O (phase x.val (y.val+z.val)) = _
  rw [phase_add',red_mul (val_phase O x.property y.property).le (val_phase O x.property z.property).le]
  rfl
@[simp] theorem rho_zero : rho O 0 y = 1 := by simp [rho]
@[simp] theorem rho_zero' : rho O x 0 = 1 := by simp [rho]
@[simp] theorem rho_self : rho O x x = 1 := by
  rw [rho,phase_formula,sub_self,mul_zero,Complex.exp_zero,red_one]
theorem rho_swap : rho O y x = (rho O x y)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [rho,rho,← red_mul (val_phase O y.property x.property).le (val_phase O x.property y.property).le,
    phase_swap x.val y.val,inv_mul_cancel₀ (phase_ne _ _),red_one]
theorem rho_neg : rho O (-x) y = (rho O x y)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← rho_add,neg_add_cancel,rho_zero]
theorem rho_neg' : rho O x (-y) = (rho O x y)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← rho_add',neg_add_cancel,rho_zero']
theorem rho_mid : rho O (mid x) y = rho O x (mid y) :=
  congrArg (red O) (phase_half _ _)
theorem rho_two : rho O x (2 • y) = rho O x y ^ 2 := by rw [two_smul,rho_add',sq]

end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.rho_swap
