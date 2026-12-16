module

public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Tactic

@[expose] public section

/-! Astra 6.2. The local biquadratic Euler identity and the exceptional-zero
descent at a simple zero of the absolute zeta of a quartic compositum. -/

noncomputable section
namespace BitGenusStarkSubfield

open Set Filter
open scoped Topology

/-- The Euler denominator in a quadratic layer for split or inert Frobenius. -/
def quadraticDenominator (split : Bool) (T : ℂ) : ℂ :=
  if split then (1 - T)^2 else 1 - T^2

/-- For `V₄`, an identity Frobenius fixes four places and each other
Frobenius has two orbits of size two on the regular permutation action. -/
def closureDenominator (u v : Bool) (T : ℂ) : ℂ :=
  if u && v then (1 - T)^4 else (1 - T^2)^2

/-- Denominators for the three quadratic quotients of `V₄` multiply to
the compositum denominator times the square of the base denominator.
The first two Boolean values indicate whether the corresponding quadratic
character is trivial at Frobenius. The third character is their product. -/
theorem local_denominators (u v : Bool) (T : ℂ) :
    closureDenominator u v T * (1 - T)^2 =
      quadraticDenominator u T * quadraticDenominator v T * quadraticDenominator (u == v) T := by
  cases u <;> cases v <;> simp [closureDenominator, quadraticDenominator] <;> ring_nf <;> simp

theorem local_euler_factors (u v : Bool) (T : ℂ) :
    (closureDenominator u v T)⁻¹ * ((1 - T)⁻¹)^2 =
      (quadraticDenominator u T)⁻¹ * (quadraticDenominator v T)⁻¹ *
        (quadraticDenominator (u == v) T)⁻¹ := by
  simpa only [mul_inv_rev, mul_comm, mul_left_comm, mul_assoc, inv_pow] using
    congrArg Inv.inv (local_denominators u v T)

/-- Assemble the unramified identity over any common index type of primes. -/
theorem unramified_product {ι : Type*} (u v : ι → Bool) (T : ι → ℂ)
    {N E M M' J : ℂ}
    (n : HasProd (fun i => (closureDenominator (u i) (v i) (T i))⁻¹) N)
    (e : HasProd (fun i => (1 - T i)⁻¹) E)
    (m : HasProd (fun i => (quadraticDenominator (u i) (T i))⁻¹) M)
    (m' : HasProd (fun i => (quadraticDenominator (v i) (T i))⁻¹) M')
    (j : HasProd (fun i => (quadraticDenominator (u i == v i) (T i))⁻¹) J) :
    N * E^2 = M * M' * J := by
  rw [pow_two]
  have l := n.mul (e.mul e)
  have rr := (m.mul m').mul j
  change HasProd (fun i => (closureDenominator (u i) (v i) (T i))⁻¹ *
    ((1 - T i)⁻¹ * (1 - T i)⁻¹)) (N * (E * E)) at l
  have factors : (fun i => (closureDenominator (u i) (v i) (T i))⁻¹ *
      ((1 - T i)⁻¹ * (1 - T i)⁻¹)) =
      fun i => (quadraticDenominator (u i) (T i))⁻¹ * (quadraticDenominator (v i) (T i))⁻¹ *
        (quadraticDenominator (u i == v i) (T i))⁻¹ := by
    funext i
    rw [← pow_two, local_euler_factors]
  rw [factors] at l
  exact l.unique rr

/-- The discriminant divisibility for the two conjugate quartic fields
widens the exclusion interval by the precise factor of four. -/
theorem closure_range {D DN : ℕ} (hN : 1 < DN) (hD : 1 < D) (dvd : DN ∣ D^4)
    {β : ℝ} (lo : 1 - 1 / (16 * Real.log (D : ℝ)) ≤ β) :
    1 - 1 / (4 * Real.log (DN : ℝ)) ≤ β := by
  have cap : DN ≤ D^4 := Nat.le_of_dvd (pow_pos (Nat.zero_lt_of_lt hD) _) dvd
  have castCap : (DN : ℝ) ≤ (D : ℝ)^4 := by exact_mod_cast cap
  have posN : (1 : ℝ) < DN := by exact_mod_cast hN
  have logN := Real.log_pos posN
  have logCap := Real.log_le_log (zero_lt_one.trans posN) castCap
  rw [Real.log_pow] at logCap
  norm_num only [Nat.cast_ofNat] at logCap
  have inv : 1 / (16 * Real.log (D : ℝ)) ≤ 1 / (4 * Real.log (DN : ℝ)) :=
    one_div_le_one_div_of_le (by positivity) (by linarith only [logCap])
  linarith only [lo,inv]

/-- Transport the Euler product identity from absolute convergence to the
punctured plane. `R` can absorb omitted ramified Euler factors. -/
theorem continue_identity {N E M M' J R : ℂ → ℂ}
    (n : DifferentiableOn ℂ N ({1}ᶜ : Set ℂ))
    (e : DifferentiableOn ℂ E ({1}ᶜ : Set ℂ))
    (m : DifferentiableOn ℂ M ({1}ᶜ : Set ℂ))
    (m' : DifferentiableOn ℂ M' ({1}ᶜ : Set ℂ))
    (j : DifferentiableOn ℂ J ({1}ᶜ : Set ℂ))
    (r : DifferentiableOn ℂ R ({1}ᶜ : Set ℂ))
    (right : ∀ z : ℂ, 1 < z.re → N z * (E z)^2 = M z * M' z * J z * R z) :
    EqOn (fun z => N z * (E z)^2) (fun z => M z * M' z * J z * R z) ({1}ᶜ : Set ℂ) := by
  have op : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_singleton
  have conn : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num) (1 : ℂ)).isPreconnected
  have left := (n.mul (e.pow 2)).analyticOnNhd op
  have rhs := (((m.mul m').mul j).mul r).analyticOnNhd op
  apply left.eqOn_of_preconnected_of_eventuallyEq rhs conn (z₀ := (2 : ℂ))
  · norm_num
  · have two : (2 : ℂ) ∈ {z : ℂ | (1 : ℝ) < z.re} := by
      change (1 : ℝ) < (2 : ℂ).re
      norm_num
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds two] with z hz
    exact right z hz

/-- Two conjugate quartic zeros would force a double zero in the
compositum unless the trace field itself has a zero. -/
theorem inherits_from_germ {N E M M' J R : ℂ → ℂ} {z : ℂ}
    (n : DifferentiableAt ℂ N z) (e : DifferentiableAt ℂ E z)
    (m : DifferentiableAt ℂ M z) (m' : DifferentiableAt ℂ M' z)
    (j : DifferentiableAt ℂ J z) (r : DifferentiableAt ℂ R z)
    (germ : (fun w => N w * (E w)^2) =ᶠ[𝓝 z] (fun w => M w * M' w * J w * R w))
    (root : M z = 0) (root' : M' z = 0) (simple : N z = 0 → deriv N z ≠ 0) : E z = 0 := by
  by_contra he
  have atRoot : N z * (E z)^2 = 0 := by simpa only [root,zero_mul] using germ.self_of_nhds
  have nz : N z = 0 := (mul_eq_zero.mp atRoot).resolve_right (pow_ne_zero _ he)
  have dl : HasDerivAt (fun w => N w * (E w)^2) (deriv N z * (E z)^2) z := by
    simpa only [nz,zero_mul,add_zero] using n.hasDerivAt.fun_mul (e.hasDerivAt.fun_pow 2)
  have dr : HasDerivAt (fun w => M w * M' w * J w * R w) 0 z := by
    simpa only [root,root',mul_zero,zero_mul,add_zero] using
      ((m.hasDerivAt.fun_mul m'.hasDerivAt).fun_mul j.hasDerivAt).fun_mul r.hasDerivAt
  have h := germ.deriv_eq
  rw [dl.deriv, dr.deriv] at h
  exact (mul_ne_zero (simple nz) (pow_ne_zero _ he)) h

/-- Quartic exceptional zeros descend using the continued biquadratic
identity and simplicity in the closure's larger exceptional rectangle. -/
theorem inherits {N E M M' J R : ℂ → ℂ} {D DN : ℕ} {β : ℝ}
    (hN : 1 < DN) (hD : 1 < D) (dvd : DN ∣ D^4)
    (lo : 1 - 1 / (16 * Real.log (D : ℝ)) ≤ β) (hi : β < 1)
    (n : DifferentiableOn ℂ N ({1}ᶜ : Set ℂ))
    (e : DifferentiableOn ℂ E ({1}ᶜ : Set ℂ))
    (m : DifferentiableOn ℂ M ({1}ᶜ : Set ℂ))
    (m' : DifferentiableOn ℂ M' ({1}ᶜ : Set ℂ))
    (j : DifferentiableOn ℂ J ({1}ᶜ : Set ℂ))
    (r : DifferentiableOn ℂ R ({1}ᶜ : Set ℂ))
    (right : ∀ z : ℂ, 1 < z.re → N z * (E z)^2 = M z * M' z * J z * R z)
    (root : M (β : ℂ) = 0) (root' : M' (β : ℂ) = 0)
    (simple : ∀ x : ℝ, 1 - 1 / (4 * Real.log (DN : ℝ)) ≤ x → x < 1 →
      N (x : ℂ) = 0 → deriv N (x : ℂ) ≠ 0) : E (β : ℂ) = 0 := by
  have op : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_singleton
  have mem : (β : ℂ) ∈ ({1}ᶜ : Set ℂ) := by
    intro h
    change (β : ℂ) = 1 at h
    exact hi.ne (by simpa only [Complex.ofReal_re, Complex.one_re] using congrArg Complex.re h)
  have nh := op.mem_nhds mem
  have germ : (fun z => N z * (E z)^2) =ᶠ[𝓝 (β : ℂ)] (fun z => M z * M' z * J z * R z) := by
    filter_upwards [nh] with z hz
    exact continue_identity n e m m' j r right hz
  apply inherits_from_germ ((n _ mem).differentiableAt nh) ((e _ mem).differentiableAt nh)
    ((m _ mem).differentiableAt nh) ((m' _ mem).differentiableAt nh)
    ((j _ mem).differentiableAt nh) ((r _ mem).differentiableAt nh)
    germ root root'
  exact simple β (closure_range hN hD dvd lo) hi

/-- When only the unramified factors are compared, cross-multiply by the
finite products of the omitted Euler denominators. This allows entire
corrections on both sides without poles on the imaginary axis. -/
theorem inherits_with_ramification {N E M M' J S R : ℂ → ℂ} {D DN : ℕ} {β : ℝ}
    (hN : 1 < DN) (hD : 1 < D) (dvd : DN ∣ D^4)
    (lo : 1 - 1 / (16 * Real.log (D : ℝ)) ≤ β) (hi : β < 1)
    (n : DifferentiableOn ℂ N ({1}ᶜ : Set ℂ))
    (e : DifferentiableOn ℂ E ({1}ᶜ : Set ℂ))
    (m : DifferentiableOn ℂ M ({1}ᶜ : Set ℂ))
    (m' : DifferentiableOn ℂ M' ({1}ᶜ : Set ℂ))
    (j : DifferentiableOn ℂ J ({1}ᶜ : Set ℂ))
    (s : DifferentiableOn ℂ S ({1}ᶜ : Set ℂ))
    (r : DifferentiableOn ℂ R ({1}ᶜ : Set ℂ))
    (right : ∀ z : ℂ, 1 < z.re → (N z * S z) * (E z)^2 = M z * M' z * J z * R z)
    (root : M (β : ℂ) = 0) (root' : M' (β : ℂ) = 0) (correction : S (β : ℂ) ≠ 0)
    (simple : ∀ x : ℝ, 1 - 1 / (4 * Real.log (DN : ℝ)) ≤ x → x < 1 →
      N (x : ℂ) = 0 → deriv N (x : ℂ) ≠ 0) : E (β : ℂ) = 0 := by
  have op : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_singleton
  have mem : (β : ℂ) ∈ ({1}ᶜ : Set ℂ) := by
    intro h
    change (β : ℂ) = 1 at h
    exact hi.ne (by simpa only [Complex.ofReal_re, Complex.one_re] using congrArg Complex.re h)
  have nh := op.mem_nhds mem
  have germ : (fun z => (N z * S z) * (E z)^2) =ᶠ[𝓝 (β : ℂ)]
      (fun z => M z * M' z * J z * R z) := by
    filter_upwards [nh] with z hz
    exact continue_identity (n.mul s) e m m' j r right hz
  have nz : N (β : ℂ) * S (β : ℂ) = 0 → N (β : ℂ) = 0 :=
    fun h => (mul_eq_zero.mp h).resolve_right correction
  have simple' (h : N (β : ℂ) * S (β : ℂ) = 0) : deriv (fun w => N w * S w) (β : ℂ) ≠ 0 := by
    have hd := ((n _ mem).differentiableAt nh).hasDerivAt.fun_mul
      ((s _ mem).differentiableAt nh).hasDerivAt
    rw [hd.deriv, nz h, zero_mul, add_zero]
    exact mul_ne_zero (simple β (closure_range hN hD dvd lo) hi (nz h)) correction
  exact inherits_from_germ (((n.mul s) _ mem).differentiableAt nh) ((e _ mem).differentiableAt nh)
    ((m _ mem).differentiableAt nh) ((m' _ mem).differentiableAt nh)
    ((j _ mem).differentiableAt nh) ((r _ mem).differentiableAt nh)
    germ root root' simple'

end BitGenusStarkSubfield

set_option linter.hashCommand false in
#print axioms BitGenusStarkSubfield.inherits
set_option linter.hashCommand false in
#print axioms BitGenusStarkSubfield.inherits_with_ramification
