module

public import BitGenusCMFaithful

@[expose] public section

/-! Congruence rings for arbitrary closed valuation balls, including radius zero. -/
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


namespace Precision
variable (O : ValuationSubring ℂ) (μ : O.ValueGroup)

def ball (O : ValuationSubring ℂ) (μ : O.ValueGroup) : Ideal O where
  carrier := {x | O.valuation x.val ≤ μ}
  zero_mem' := by change O.valuation 0 ≤ _; rw [map_zero]; exact zero_le
  add_mem' := fun {a b} hx hy => O.valuation.map_add_le (x := a.val) (y := b.val) hx hy
  smul_mem' := fun x _ hy => val_mul' ((O.valuation_le_one_iff _).mpr x.property) hy

abbrev Ring := O ⧸ ball O μ

def cut (x : ℂ) : Ring O μ :=
  if h : x ∈ O then Ideal.Quotient.mk _ ⟨x,h⟩ else 0

theorem coe (x : O) : cut O μ x.val = Ideal.Quotient.mk _ x := by simp [cut,x.property]

@[simp] theorem one : cut O μ 1 = 1 := (coe O μ 1).trans (map_one _)

variable {O}
theorem mul {a b : ℂ} (ha : O.valuation a ≤ 1) (hb : O.valuation b ≤ 1) :
    cut O μ (a*b) = cut O μ a * cut O μ b := by
  let c : O := ⟨a,(O.valuation_le_one_iff _).mp ha⟩
  let d : O := ⟨b,(O.valuation_le_one_iff _).mp hb⟩
  exact (coe O μ (c*d)).trans ((map_mul _ c d).trans
    (congrArg₂ (· * ·) (coe O μ c).symm (coe O μ d).symm))

theorem power {a : ℂ} (ha : O.valuation a ≤ 1) (n : ℕ) :
    cut O μ (a^n) = cut O μ a ^ n := by
  let c : O := ⟨a,(O.valuation_le_one_iff _).mp ha⟩
  exact (coe O μ (c^n)).trans ((map_pow _ c n).trans (congrArg (· ^ n) (coe O μ c).symm))

theorem eq {a b : ℂ} (ha : O.valuation a ≤ 1) (hb : O.valuation b ≤ 1) :
    cut O μ a = cut O μ b ↔ O.valuation (a-b) ≤ μ := by
  let c : O := ⟨a,(O.valuation_le_one_iff _).mp ha⟩
  let d : O := ⟨b,(O.valuation_le_one_iff _).mp hb⟩
  change cut O μ c.val = cut O μ d.val ↔ _
  rw [coe O μ c,coe O μ d,Ideal.Quotient.eq]
  rfl

theorem unit {a : ℂ} (ha : O.valuation a = 1) : IsUnit (cut O μ a) := by
  have h : a ≠ 0 := by intro e; rw [e,map_zero] at ha; exact zero_ne_one ha
  have b : O.valuation a⁻¹ ≤ 1 := by rw [map_inv₀,ha,inv_one]
  have u : cut O μ a * cut O μ a⁻¹ = 1 := by rw [← mul μ ha.le b,mul_inv_cancel₀ h,one]
  exact ⟨⟨_,_,u,(mul_comm _ _).trans u⟩,rfl⟩
end Precision

end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Precision.unit
