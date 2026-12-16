module

public import BitGenusCMFrobeniusInjection

@[expose] public section

/-! Half-period translation is a linear change of projective coordinates. -/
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

theorem linear_shift (m : M) :
    ∃ A : Vec M O → Vec M O, (∀ i, Form 1 (fun X => A X i)) ∧
      (∀ X, X ≠ 0 → A X ≠ 0) ∧
      ∀ y, A (N.coord y) = (rho O (L.hpoint m) (-y))^4 • N.coord (y + L.hpoint m) := by
  let t := mid (L.hpoint m)
  let u := L.period m
  let f := fun i => rho O (L.period i) (-t)
  let c := fun i => f i * rho O u t * f (i+m)
  let A := fun X : Vec M O => fun i => (c i) * X (i+m+m)
  refine ⟨A,fun i => (Form.coord _).scalar _,?_,fun y => ?_⟩
  · intro X h e
    apply h
    funext i
    have p := congrFun e (i-m-m)
    simp only [A,sub_add_cancel,Pi.zero_apply] at p
    exact (mul_eq_zero.mp p).resolve_left (mul_ne_zero
      (mul_ne_zero (rho_ne _ _ _) (rho_ne _ _ _)) (rho_ne _ _ _))
  funext i
  have g : N.coord (y+L.hpoint m) i = c i * rho O u y ^ 2 * N.coord y (i+m+m) := by
    rw [← twice_mid (L.hpoint m),← add_assoc,N.coord_shift,N.coord_shift,rho_add']
    unfold c f t u
    ring
  have e : rho O u y = rho O (L.hpoint m) y ^ 2 := by
    unfold u
    rw [← L.hp_twice,rho_add,sq]
  rw [Pi.smul_apply,smul_eq_mul,g,e,rho_neg']
  change (c i) * _ = _
  field_simp [rho_ne]

theorem vec_shift (m : M) {A : Vec M O → Vec M O} (h : ∀ i, Form 1 (fun X => A X i))
    (nz : ∀ X, X ≠ 0 → A X ≠ 0)
    (e : ∀ y, A (N.coord y) = rho O (L.hpoint m) (-y)^4 • N.coord (y+L.hpoint m))
    (x : T.Surface) :
    ∃ a : κ O, a ≠ 0 ∧ T.model.vec (x+T.uniformize (L.hpoint m)) = a • A (T.model.vec x) := by
  obtain ⟨j,c,_,g⟩ := Model.param_shift T.regular (L.hpoint m) x
  have cr : Cross (A (T.model.vec x)) (T.model.col j (T.model.vec x) (N.coord (L.hpoint m))) := by
    refine (T.model.vcone x).cross (show Map A from fun i => (h i).poly)
      (T.model.poly Map.id (Map.const _) j) (fun a z => ?_)
    obtain ⟨b,u⟩ := T.model.law j a 1 z (L.hpoint m)
    simp only [one_smul] at u
    have p : A (a • N.coord z) = a^1 • A (N.coord z) := funext fun i => (h i).scale a _
    rw [p,e,u,smul_smul]
    exact Cross.scalar _ _ _
  obtain ⟨b,r⟩ := cr.multiple (nz _ (T.model.vne x))
  rw [r,smul_smul] at g
  exact ⟨_,fun f => T.model.vne _ (g.trans (by rw [f,zero_smul])),g⟩
end Frame

end Normalized

end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Normalized.Frame.vec_shift
