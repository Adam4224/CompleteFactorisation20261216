module

public import BitGenusCMHalfShift

@[expose] public section

/-! Frobenius on the theta section over the whole projective surface. -/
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
theorem stability : ∃ m : M, ∀ x, l.power.hom x ∈ l.frame.thetaLocus ↔
    x + l.frame.uniformize (L.hpoint m) ∈ l.frame.thetaLocus := by
  obtain ⟨m,a,ha,e⟩ := l.comparison
  let T := l.frame
  obtain ⟨A,h,nz,g⟩ := Frame.linear_shift (N := N) m
  have d : Form p (fun X => T.thetaForm (l.power.F X)) := by
    simpa only [mul_one] using T.linear.comp l.homogeneous
  have r : Form p (fun X => a^4 * T.thetaForm (A X) ^ p) := by
    simpa only [one_mul] using ((T.linear.comp h).pow p).scalar (a^4)
  have q (z) : T.thetaForm (l.power.F (N.coord z)) = a^4 * T.thetaForm (A (N.coord z))^p := by
    rw [l.power.law,g,T.linear.scale,pow_one,T.theta_eval,T.theta_eval]
    have t : N.valQ (S.act z) = a * (rho O (L.hpoint m) (-z) * N.valQ (z+L.hpoint m)) ^ p :=
      e z.val z.property
    rw [t,mul_pow,← mul_pow (rho O (L.hpoint m) (-z)),← pow_mul,← pow_mul,mul_comm p]
  refine ⟨m,fun x => ?_⟩
  obtain ⟨u,hu,v⟩ := l.power.repr x
  obtain ⟨w,hw,b⟩ := T.vec_shift m h nz g x
  change T.thetaForm (T.model.vec (l.power.hom x)) = 0 ↔
    T.thetaForm (T.model.vec (x + T.uniformize (L.hpoint m))) = 0
  change T.model.vec (l.power.hom x) = u • l.power.F (T.model.vec x) at v
  rw [v,b,T.linear.scale,T.linear.scale,Model.transfer d r q (T.model.vcone x)]
  have hp := l.odd.pos.ne'
  simp [hu,hw,ha,hp]
end Similitude.Lift
end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Similitude.Lift.stability
