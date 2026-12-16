module

public import BitGenusCMPermutation
public import BitGenusCMEndomorphism
public import BitGenusCMForms

@[expose] public section

/-! The projective Frobenius endomorphism has pure p-power coordinates. -/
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
theorem exists_power : ∃ P : l.frame.model.Power S.act p,
    ∀ i, ∃ (j : M) (a : κ O), a ≠ 0 ∧ ∀ X, P.F X i = a * (X j)^p := by
  choose σ h using l.match_both.1
  unfold Match at h
  choose c hc e using h
  let F := fun (X : M → κ O) (i : M) => c i * (X (σ i))^p
  have deg (i) : Form p (fun X => F X i) := by
    simpa only [one_mul] using ((Form.coord (σ i)).pow p).scalar (c i)
  have sc (a : κ O) (X) : F (a • X) = a^p • F X :=
    funext fun i => (deg i).scale a X
  have ev (x) : F (N.coord x) = N.coord (S.act x) := funext fun i => (e i x).symm
  refine ⟨⟨F,fun i => (deg i).poly,sc,ev,?_⟩,fun i => ⟨σ i,c i,hc i,fun X => rfl⟩⟩
  intro X hz
  obtain ⟨j,hj⟩ := Function.ne_iff.mp X.nonzero
  obtain ⟨i,a,ha,t⟩ := l.match_both.2 j
  have v := X.cone _ _ (deg i).poly (((Form.coord j).pow p).scalar a).poly (fun b x => by
    rw [sc,ev,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,t,mul_pow];ring)
  rw [hz,Pi.zero_apply] at v
  exact mul_ne_zero ha (pow_ne_zero p hj) v.symm

def power := l.exists_power.choose

theorem homogeneous (i : M) : Form p (fun X => l.power.F X i) := by
  obtain ⟨j,a,_,e⟩ := l.exists_power.choose_spec i
  change Form p (fun X => l.exists_power.choose.F X i)
  simp only [e]
  simpa only [one_mul] using ((Form.coord j).pow p).scalar a
end Similitude.Lift

end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Similitude.Lift.homogeneous
