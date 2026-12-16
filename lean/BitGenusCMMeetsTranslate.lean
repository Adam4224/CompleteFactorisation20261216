module

public import BitGenusCMCommonPoint

@[expose] public section

/-! The projective theta hyperplane meets every translate by a parameter point. -/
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

namespace Normalized
variable (N : L.Normalized O)


open Projective
variable {N}
namespace Frame
variable (T : N.Frame)

theorem pair_square (t : Q L) :
    ∃ H, Form 1 H ∧ ∀ x, H (N.coord x)^2 =
      T.thetaForm (N.coord (x+t)) * T.thetaForm (N.coord (x-t)) := by
  obtain ⟨H,h,v⟩ := T.linear4 ((N.even_pair T.two t.property).pow 2)
  refine ⟨H,h,fun x => ?_⟩
  have e : N.twin t.val (-t.val) x.val =
      N.f.unitary (x.val+t.val) * N.f.unitary (x.val+ -t.val) := by
    simp only [twin,shift,pow_one,phase_neg]
    field_simp [phase_ne]
  have a := N.integral T.two (L.rational.add_mem x.property t.property)
  have b := N.integral T.two (L.rational.add_mem x.property (L.rational.neg_mem t.property))
  rw [← v,T.theta_eval,T.theta_eval]
  change red O (N.twin _ _ _ ^ 2) ^ 2 =
    red O (N.f.unitary (x.val+t.val)) ^ 4 * red O (N.f.unitary (x.val + -t.val)) ^ 4
  rw [e,red_pow (by rw [map_mul]; exact (mul_le_mul_of_nonneg_right a zero_le).trans (by rwa [one_mul])),red_mul a b]
  ring

theorem meets_translate (big : T.model.Wide) (t : Q L) :
    ∃ y, y ∈ T.thetaLocus ∧ y + T.uniformize t ∈ T.thetaLocus := by
  obtain ⟨H,u,v⟩ := T.pair_square t
  exact Model.meet_translate T.regular big T.linear u v

theorem locus (z : Q L) : T.uniformize z ∈ T.thetaLocus ↔ N.valQ z = 0 := by
  change T.thetaForm (T.model.vec (T.model.param z)) = 0 ↔ _
  apply not_iff_not.mp
  change T.thetaForm (T.model.vec (T.model.param z)) ≠ 0 ↔ N.valQ z ≠ 0
  rw [Model.param_ne T.linear,T.theta_eval,pow_ne_zero_iff (by decide : 4 ≠ 0)]
end Frame

end Normalized

end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Normalized.Frame.meets_translate
