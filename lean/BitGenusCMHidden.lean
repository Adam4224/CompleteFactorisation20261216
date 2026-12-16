module

public import BitGenusCMZeroRadius

@[expose] public section

/-! A projectively invisible point has the same reduced evaluations as the identity, up to a common unit at level sixteen. -/
noncomputable section
namespace BitGenusCM
open Module
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8500
open Real Periods

namespace Periods
open Riemann
variable {M : Type} [AddCommGroup M] {L : Periods M} {ε : Characteristic}
open Normalized
variable {O : ValuationSubring ℂ} {n m k : ℕ}

variable {F G : V → ℂ}

variable {f g : Fn L O} {N : L.Normalized O} {v x : V}

open Precision
variable {μ : O.ValueGroup} {z : Q L} {P : V → ℂ}


namespace Normalized.Frame
variable (T : N.Frame)
include T in
theorem wave_eq (z : Q L) (t : Digits 4) :
    let y : Q L := ⟨L.divide 4 (L.nth 4 t),L.rational_divide _⟩
    red O (N.wave 4 t z.val) = rho O y (-(4 • z)) * N.valQ (4 • z+y) := by
  let y : Q L := ⟨L.divide 4 (L.nth 4 t),L.rational_divide _⟩
  have h := L.rational.neg_mem (L.rational.nsmul_mem z.property 4)
  have b := red_mul (val_phase O y.property h).le (N.integral T.two (L.rational.add_mem (L.rational.nsmul_mem z.property 4) y.property))
  exact b

theorem hidden {z : Q L} (hz : T.uniformize z = 0) :
    ∃ a : κ O, a ≠ 0 ∧ ∀ t, red O (N.wave 4 t z.val) = a * red O (N.wave 4 t 0) := by
  obtain ⟨a,ha,e⟩ := T.kernel_character (z := z+z) (by rw [map_add,hz,zero_add])
  refine ⟨a,ha,fun t => ?_⟩
  let m := L.nth 4 t
  let y : Q L := ⟨L.divide 4 m,L.rational_divide _⟩
  have hy : (4:ℕ) • y = L.period m := Subtype.ext (L.divide_mul (by decide) _)
  have g : rho O z y ^ 4 * rho O z y ^ 4 = 1 := by
    rw [← sq,rho_swap O y z,inv_pow,← rho_smul,hy,inv_pow,T.kernel_phase hz,inv_one]
  have v := congrFun (e (mid y)) (0 : M)
  have d : rho O (z+z) (mid y) = rho O z y := by
    rw [rho_add,← rho_add',twice_mid]
  have l : mid y + (z+z) + (mid y + (z+z)) = 4 • z + y := by
    rw [show (4:ℕ) • z = (z+z)+(z+z) by abel]
    calc
      _ = (z+z)+(z+z)+(mid y+mid y) := by abel
      _ = _ := by rw [twice_mid]
  simp only [Pi.smul_apply,smul_eq_mul,coord,Periods.per_zero,rho_zero,hp_zero,add_zero,
    one_mul,d,twice_mid,l] at v
  have r : rho O y (-(4 • z)) = rho O z y ^ 4 := by
    rw [rho_neg',rho_swap O (4 • z) y,inv_inv,rho_smul]
  rw [T.wave_eq z t]
  have w₀ : red O (N.wave 4 t 0) = N.valQ y := by simp [wave,τ,valQ,y,m,value]
  rw [w₀]
  change rho O y (-(4 • z)) * N.valQ (4 • z+y) = a * N.valQ y
  rw [r,v]
  linear_combination a * N.valQ y * g
end Normalized.Frame

end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Normalized.Frame.hidden
