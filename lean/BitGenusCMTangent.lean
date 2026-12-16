module

public import BitGenusCMPadding

@[expose] public section

/-! Integral tangent directions are preserved under pullback by integral similitudes. -/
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


variable {N} {x y v : V} {μ : O.ValueGroup} {m n k : ℕ} {F H : V → ℂ}

theorem Tests.pull (h : N.Tests v μ) (T : N.Frame) (S : L.Similitude n) :
    N.Tests (S.A v) μ := by
  have g := h.G_period T 0
  rw [map_zero] at g
  intro t
  have lev := N.wave_level T.two (by decide : Even 4) t
  have p := lev.pull S
  have e := h.control T ((show Even (4^2) by decide).mul_left n) p L.rational.zero_mem
  rw [δ,lev.hol.D_pull,map_zero] at e
  have a := O.valuation.map_add_le e (val_mul
    (val_mul' (val_nat O (n * 4^2)) g) (lev.bound _ L.rational.zero_mem))
  rwa [sub_add_cancel] at a

theorem Tests.combo {u : V} (T : N.Frame) (a b : ℂ)
    (ha : O.valuation a ≤ μ) (hb : O.valuation b ≤ μ)
    (hv : N.Tests v 1) (hu : N.Tests u 1) : N.Tests (a • v - b • u) μ := by
  intro i
  change O.valuation (T.probe i _) ≤ μ
  rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  exact O.valuation.map_sub_le (val_mul ha (hv i)) (val_mul hb (hu i))

theorem Tests.mono {ν : O.ValueGroup} (h : N.Tests v μ) (e : μ ≤ ν) :
    N.Tests v ν := fun t => (h t).trans e

end Normalized
end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Normalized.Tests.pull
