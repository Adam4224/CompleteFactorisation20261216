module

public import BitGenusCMVicinity

@[expose] public section

/-! Twisted pairs have a multiplier depending only on their total displacement. -/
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


namespace Vicinity
variable (h : Vicinity N P z μ)
include h

theorem multiplier (a : Q L) :
    ∃ g : Precision.Ring O μ, IsUnit g ∧
      ∀ F, L.Twisted O 2 a.val F →
        cut O μ (F z.val) = g * cut O μ (P z.val) * cut O μ (F 0) := by
  obtain ⟨A⟩ := N.split_exists h.frame.two h.frame.good a.property
  have l := A.twist h.frame.two
  have r := A.opp.twist h.frame.two
  have e := h.double l r (add_neg_cancel _)
  have u := Precision.unit μ h.unit
  have v := Precision.unit μ A.unit
  have w := Precision.unit μ A.opp.unit
  have b : IsUnit (cut O μ (A.opp.func z.val)) :=
    isUnit_of_mul_isUnit_right (e.symm ▸ (u.pow 2).mul (v.mul w))
  have b' := b
  obtain ⟨i,hi⟩ := b'
  obtain ⟨j,hj⟩ := u
  refine ⟨j.val * cut O μ (A.opp.func 0) * (i⁻¹).val,
    (j.isUnit.mul w).mul (i⁻¹).isUnit,fun F hF => ?_⟩
  apply b.mul_left_inj.mp
  rw [h.double hF r (add_neg_cancel _),← hi,← hj]
  linear_combination -(j.val ^ 2 * cut O μ (A.opp.func 0) * cut O μ (F 0)) *
    (Units.inv_mul i)

theorem character :
    ∃ g : Q L → Precision.Ring O μ, (∀ a, IsUnit (g a)) ∧
      (∀ a b, g (a+b) = g a * g b) ∧
      ∀ a : Q L, ∀ F, L.Twisted O 2 a.val F →
        cut O μ (F z.val) = g a * cut O μ (P z.val) * cut O μ (F 0) := by
  choose g u e using h.multiplier
  refine ⟨g,u,fun a b => ?_,e⟩
  obtain ⟨A⟩ := N.split_exists h.frame.two h.frame.good a.property
  obtain ⟨B⟩ := N.split_exists h.frame.two h.frame.good b.property
  obtain ⟨C⟩ := N.split_exists h.frame.two h.frame.good (a+b).property
  have r := A.twist h.frame.two
  have s := B.twist h.frame.two
  have t := C.opp.twist h.frame.two
  have p := h.triple r s t (add_neg_cancel _)
  have q := h.double (C.twist h.frame.two) t (add_neg_cancel _)
  have d := Precision.unit μ h.unit
  let U := cut O μ (P z.val)
  have cancel : IsUnit (U^3 * (cut O μ (A.func 0) * cut O μ (B.func 0) *
      cut O μ (C.opp.func 0)) * g (-(a+b))) :=
    ((d.pow 3).mul (((Precision.unit μ A.unit).mul (Precision.unit μ B.unit)).mul
      (Precision.unit μ C.opp.unit))).mul (u _)
  rw [e a _ r,e b _ s,e (-(a+b)) _ t] at p
  rw [e (a+b) _ (C.twist h.frame.two),e (-(a+b)) _ t] at q
  apply cancel.mul_left_inj.mp
  apply (Precision.unit μ C.unit).mul_left_inj.mp
  unfold U
  linear_combination cut O μ (P z.val) * cut O μ (A.func 0) * cut O μ (B.func 0) * q -
    cut O μ (C.func 0) * p
end Vicinity

end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Vicinity.character
