module

public import BitGenusCMPrecision

@[expose] public section

/-! A level-two unit normalizes the evaluations near the identity. -/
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

open Precision
variable {μ : O.ValueGroup} {z : Q L} {P : V → ℂ}


structure Vicinity (N : L.Normalized O) (P : V → ℂ) (z : Q L) (μ : O.ValueGroup) : Prop where
  frame : N.Frame
  level : L.Level O 2 P
  origin : P 0 = 1
  unit : O.valuation (P z.val) = 1
  near : ∀ F, L.Level O 16 F → O.valuation (F z.val - P z.val ^ 8 * F 0) ≤ μ

theorem pow_bound {x : ℂ} (h : O.valuation x ≤ 1) (k : ℕ) :
    O.valuation (x^k) ≤ 1 := by rw [map_pow]; exact pow_le_one₀ zero_le h

namespace Vicinity
variable (h : Vicinity N P z μ)

include h
theorem padded (lev : L.Level O n F) (r s : ℕ) (e : n + 2*s = 16) (d : r+s = 8) :
    cut O μ (F z.val) = cut O μ (P z.val) ^ r * cut O μ (F 0) := by
  have g := lev.mul (h.level.pow s)
  rw [e] at g
  have a := h.near _ g
  change O.valuation (F z.val * P z.val ^ s - P z.val ^ 8 * (F 0 * P 0 ^ s)) ≤ μ at a
  rw [h.origin,one_pow,mul_one] at a
  have b := (Precision.eq μ (val_mul (lev.bound _ z.property) (pow_bound h.unit.le s))
    (val_mul (pow_bound h.unit.le 8) (lev.bound _ L.rational.zero_mem))).mpr a
  rw [Precision.mul μ (lev.bound _ z.property) (pow_bound h.unit.le s),
    Precision.mul μ (pow_bound h.unit.le 8) (lev.bound _ L.rational.zero_mem),
    power μ h.unit.le,power μ h.unit.le,← d,pow_add,mul_right_comm (_ ^ r)] at b
  exact ((Precision.unit μ h.unit).pow s).mul_left_inj.mp b

theorem double {a b : V} (ha : L.Twisted O 2 a F) (hb : L.Twisted O 2 b G) (e : a+b = 0) :
    cut O μ (F z.val) * cut O μ (G z.val) =
      cut O μ (P z.val) ^ 2 * (cut O μ (F 0) * cut O μ (G 0)) := by
  rw [← Precision.mul μ (ha.bound _ z.property) (hb.bound _ z.property),
    ← Precision.mul μ (ha.bound _ L.rational.zero_mem) (hb.bound _ L.rational.zero_mem)]
  exact h.padded ((ha.mul hb).level e) 2 6 rfl rfl

theorem triple {a b c : V} {H : V → ℂ} (ha : L.Twisted O 2 a F)
    (hb : L.Twisted O 2 b G) (hc : L.Twisted O 2 c H) (e : a+b+c = 0) :
    cut O μ (F z.val) * cut O μ (G z.val) * cut O μ (H z.val) =
      cut O μ (P z.val) ^ 3 * (cut O μ (F 0) * cut O μ (G 0) * cut O μ (H 0)) := by
  have p := ha.mul hb
  have h₀ := L.rational.zero_mem
  rw [← Precision.mul μ (ha.bound _ z.property) (hb.bound _ z.property),
    ← Precision.mul μ (ha.bound _ h₀) (hb.bound _ h₀),
    ← Precision.mul μ (val_mul (ha.bound _ z.property) (hb.bound _ z.property)) (hc.bound _ z.property),
    ← Precision.mul μ (val_mul (ha.bound _ h₀) (hb.bound _ h₀)) (hc.bound _ h₀)]
  exact h.padded ((p.mul hc).level e) 3 5 rfl rfl
end Vicinity

end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Vicinity.triple
