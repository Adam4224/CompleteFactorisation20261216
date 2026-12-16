module

public import BitGenusCMIntegralPowerSpan

@[expose] public section

/-! Norm-one elements with any prescribed congruence in the real quadratic order. -/
noncomputable section
namespace BitGenusCM
open LPPActualPicard LPPIntegralClass LPPWeilFieldModel LPPQuarticRealSubfield
open LPPWeilBox LPPWeilRootPairing LPPPositiveCMType LPPPositiveCMPlace LPPWeilGaloisQuartic
open LPPNativeDeligne LPPNativeDeligneConditions LPPTraceDualLattice LPPIntegralTrace
open LPPPolarizedTrace LPPPolarizedInvolution LPPPrincipalLattice LPPDeligneTraceForm
open LPPDeligneFrobenius BitGenusWittCM
open scoped ComplexConjugate Classical
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 900000

open scoped InnerProductSpace
variable {p : ℕ} {a b : ℤ} {R : Regular p a b}

open BitGenusPeriodic Periods
namespace CM
variable [Fact p.Prime] (D : Common R) (J : Pairs p a b)

open Periods.Normalized


omit [Fact p.Prime] in
theorem pell (R : Regular p a b) (m k : ℕ) (hm : 0 < m) (hk : 0 < k) :
    ∃ c e : ℤ, 1 < c ∧ (k:ℤ) ∣ c-1 ∧
      c^2 - ((m:ℤ)^2 * deltaOne a b) * ((k:ℤ)*e)^2 = 1 := by
  have neg : b < 0 := by
    have le := R.box.2.2.2.2
    unfold middleEnd at le
    have hp : (8100:ℝ) ≤ p := by exact_mod_cast R.large
    have w : ⌈-(p:ℝ)/3⌉ ≤ (-1 : ℤ) := Int.ceil_le.mpr (by push_cast; linarith)
    omega
  have pos : 0 < deltaOne a b := by unfold deltaOne; nlinarith [sq_nonneg a]
  let d := ((m:ℤ)*k)^2 * deltaOne a b
  have ns : ¬IsSquare d := by
    rintro ⟨y,hy⟩
    rw [← sq] at hy
    have v : ((m:ℤ)*k)^2 ∣ y^2 := ⟨_,hy.symm⟩
    obtain ⟨z,hz⟩ := (Int.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp v
    apply R.regular
    refine ⟨z,mul_left_cancel₀ (by positivity : ((m:ℤ)*k)^2 ≠ 0) ?_⟩
    rw [← mul_pow,← hz,← hy]
  obtain ⟨s,hx,_⟩ := Pell.Solution₁.exists_pos_of_not_isSquare (show 0 < d by unfold d;positivity) ns
  have w := s.prop
  refine ⟨2*s.x^2-1,2*s.x*s.y,by nlinarith,?_,?_⟩
  · refine ⟨2*m^2*k*deltaOne a b*s.y^2,?_⟩
    unfold d at w
    linear_combination 2*w
  · unfold d at w
    linear_combination 4*s.x^2*w
end CM
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.CM.pell
