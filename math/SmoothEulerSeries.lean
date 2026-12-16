module

public import DividedCharacters
public import Mathlib.NumberTheory.EulerProduct.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-! Astra 6.2. The actual character sum on smooth numbers and its finite
Euler product on the entire open right half-plane. -/
noncomputable section
namespace SmoothEulerSeries
open Finset Complex CharacterPhases
open scoped BigOperators Classical

def coefficient {m : ℕ} (χ : Character m) (s : ℂ) : ℕ →* ℂ where
  toFun n := χ (n:ZMod m)*(n:ℂ)^(-s)
  map_one' := by simp
  map_mul' n k := by push_cast;rw [map_mul,natCast_mul_natCast_cpow];ring

def product {m : ℕ} (χ : Character m) (y : ℕ) (s : ℂ) :=
  ∏ p ∈ (y+1).primesBelow,(1-coefficient χ s p)⁻¹

theorem normCoefficient {m : ℕ} (χ : Character m) (s : ℂ) {n : ℕ} (np : 0<n) :
    ‖coefficient χ s n‖=‖χ (n:ZMod m)‖*(n:ℝ)^(-s.re) := by
  change ‖χ _ * (n:ℂ)^(-s)‖=_
  rw [norm_mul,norm_natCast_cpow_of_pos np];rfl

theorem series {m : ℕ} (χ : Character m) (y : ℕ) {s : ℂ} (sp : 0<s.re) :
    Summable (fun j : (y+1).smoothNumbers => ‖coefficient χ s j‖) ∧
      HasSum (fun j : (y+1).smoothNumbers => coefficient χ s j) (product χ y s) := by
  apply EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
  intro p hp
  rw [normCoefficient χ s hp.pos]
  apply lt_of_le_of_lt (mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg _) _) (χ.norm_le_one _))
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (neg_lt_zero.mpr sp)

theorem absolute {m : ℕ} (χ : Character m) (y : ℕ) {σ : ℝ} (sp : 0<σ) :
    Summable (fun j : (y+1).smoothNumbers => ‖χ ((j:ℕ):ZMod m)‖*((j:ℕ):ℝ)^(-σ)) := by
  have H := (series χ y (s := (σ:ℂ)) sp).1
  apply H.congr
  intro j
  exact normCoefficient χ (σ:ℂ) (Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers j.property))

def increment (n : ℕ) := Real.log ((n+1:ℕ):ℝ)-Real.log (n:ℝ)
def ramp (u : ℝ) := max u 0

theorem integerRamp {n j : ℕ} (np : 0<n) (jp : 0<j) :
    ramp (Real.log ((n+1:ℕ):ℝ)-Real.log (j:ℝ))-ramp (Real.log (n:ℝ)-Real.log (j:ℝ))=
      if j≤n then increment n else 0 := by
  have p : 0<(j:ℝ) := by exact_mod_cast jp
  have q : 0<(n:ℝ) := by exact_mod_cast np
  by_cases e : j≤n
  · have h := Real.log_le_log p (show (j:ℝ)≤(n:ℝ) by exact_mod_cast e)
    have k := Real.log_le_log p (show (j:ℝ)≤((n+1:ℕ):ℝ) by exact_mod_cast Nat.le_trans e (Nat.le_succ _))
    simp only [ramp,max_eq_left (sub_nonneg.mpr k),max_eq_left (sub_nonneg.mpr h),if_pos e,increment]
    ring
  · have h := Real.log_le_log q (show (n:ℝ)≤(j:ℝ) by exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge e)))
    have k := Real.log_le_log (by positivity : 0<((n+1:ℕ):ℝ)) (show ((n+1:ℕ):ℝ)≤(j:ℝ) by exact_mod_cast (Nat.lt_of_not_ge e))
    simp only [ramp,max_eq_right (sub_nonpos.mpr k),max_eq_right (sub_nonpos.mpr h),sub_zero,if_neg e]

end SmoothEulerSeries
#print axioms SmoothEulerSeries.series
#print axioms SmoothEulerSeries.absolute
#print axioms SmoothEulerSeries.integerRamp
