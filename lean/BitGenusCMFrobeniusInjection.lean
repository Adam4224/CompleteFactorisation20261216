module

public import BitGenusCMMeetsTranslate

@[expose] public section

/-! Injectivity of projective Frobenius on the entire geometric closure. -/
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


namespace Similitude.Lift
variable {p : ℕ} {S : L.Similitude p} (l : Lift N S)
include l

open Projective
theorem reverse_coord (j : M) : ∃ i a, a ≠ (0:κ O) ∧ ∀ X, Cone N.coord X →
    l.power.F X i = a * (X j)^p := by
  obtain ⟨i,a,ha,t⟩ := l.match_both.2 j
  refine ⟨i,a,ha,fun X hx => ?_⟩
  have g : Form p (fun Y => a * (Y j)^p) := by
    simpa only [one_mul] using ((Form.coord j).pow p).scalar a
  exact Model.transfer (l.homogeneous i) g (fun x => by
    rw [l.power.law]; exact t x) hx

theorem power_inj [Fact p.Prime] [CharP (κ O) p] : Function.Injective l.power.hom := by
  intro x y e
  obtain ⟨a,ha,v⟩ := l.power.repr x
  obtain ⟨b,hb,w⟩ := l.power.repr y
  have t : a • l.power.F x.val = b • l.power.F y.val :=
    v.symm.trans ((congrArg Point.val e).trans w)
  have h (j) : a * (x.val j)^p = b * (y.val j)^p := by
    obtain ⟨i,c,hc,g⟩ := l.reverse_coord j
    have eq := congrFun t i
    simp only [Pi.smul_apply,smul_eq_mul,g _ x.cone,g _ y.cone] at eq
    apply mul_left_cancel₀ hc
    rwa [mul_left_comm c a,mul_left_comm c b]
  apply Point.eq
  intro i j
  apply (frobenius (κ O) p).injective
  rw [frobenius_def,frobenius_def,mul_pow,mul_pow]
  apply mul_left_cancel₀ ha
  rw [← mul_assoc,h,← mul_assoc a,h]
  ring
end Similitude.Lift

end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Similitude.Lift.power_inj
