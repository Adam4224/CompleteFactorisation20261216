module

public import BitGenusCMTwisted

@[expose] public section

/-! Finite tests for covariant derivatives at the origin. -/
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

variable {O : ValuationSubring ℂ}

namespace Normalized
variable (N : L.Normalized O)


def Tests (v : V) (μ : O.ValueGroup) :=
  ∀ t, O.valuation (D (4^2) (N.wave 4 t) v 0) ≤ μ

theorem unit_four (h₂ : O.valuation 2 = 1) : O.valuation (4:ℕ) = 1 := by
  rw [show ((4:ℕ):ℂ) = 2*2 by norm_num,map_mul,h₂,one_mul]

theorem wave_level {k : ℕ} [NeZero k] (h₂ : O.valuation 2 = 1) (hk : Even k) (t : Digits k) :
    L.Level O (k^2) (N.wave k t) := square_basis_level N h₂ hk _

variable {N} {v : V} {μ : O.ValueGroup} {F : V → ℂ}

theorem Tests.bound (h : N.Tests v μ) (h₂ : O.valuation 2 = 1)
    (lev : L.Level O (4^2) F) : O.valuation (D (4^2) F v 0) ≤ μ := by
  obtain ⟨c,hc,_,e⟩ := N.expansion (by decide : Even 4) (unit_four h₂) lev
  rw [funext e,D_sum c _ (fun t => (N.wave_level h₂ (by decide : Even 4) t).hol)]
  obtain ⟨t,_,max⟩ := Finset.exists_max_image Finset.univ
    (fun t => O.valuation (c t * D (4^2) (N.wave 4 t) v 0)) Finset.univ_nonempty
  refine (O.valuation.map_sum_le max).trans ?_
  rw [map_mul]
  exact (mul_le_mul_of_nonneg_right (hc t) zero_le).trans (by rw [one_mul]; exact h t)

theorem Tests.pad (h : N.Tests v μ) (h₂ : O.valuation 2 = 1) {n : ℕ}
    (lev : L.Level O n F) (m : ℕ) (hm : n+2*m = 4^2) : O.valuation (D n F v 0) ≤ μ := by
  obtain ⟨P,hP,u,d⟩ := N.pair_unit h₂
  have aux (G) (hg : L.Level O (n+2*m) G) : O.valuation (D (n+2*m) G v 0) ≤ μ := by
    rw [hm] at *
    exact h.bound h₂ hg
  have a := aux _ (lev.mul (hP.pow m))
  rw [lev.hol.D_mul (hP.hol.pow m),hP.hol.D_pow,d,u,one_pow,mul_zero,mul_zero,add_zero,mul_one] at a
  exact a

end Normalized
end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Normalized.Tests.pad
