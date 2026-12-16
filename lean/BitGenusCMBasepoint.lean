module

public import BitGenusCMBiquadratic

@[expose] public section

/-! Recovery of every product of squared coordinates from the diagonal entries of the addition matrix. -/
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


theorem diag_move (x y : Q L) (m : M) :
    N.coord (x+y) (-m) * N.coord (x-y) (-m) = (L.move O m (N.pair (y+y))) (x+x) := by
  have d : L.hpoint (-m) = -L.hpoint m := by simpa using L.hp_sub 0 m
  rw [coord_cross,sub_self,per_zero,rho_zero,one_mul,per_add,rho_add,
    show L.period (-m) = -L.period m from Subtype.ext (map_neg _ _),
    rho_neg,rho_neg',inv_inv,← rho_add',sub_self,show mid (0 : Q L) = 0 by
      simpa using mid_twice (0 : Q L),add_zero,mid_twice,d,← sub_eq_add_neg,N.pair_comm]
  rfl

variable {N}
theorem coord_square (T : N.Frame) (x : Q L) (m : M) :
    N.coord x m ^ 2 = red O (L.χ N.char m) * N.pair (L.hpoint m) (x+x) := by
  have h := N.diag_move x 0 (-m)
  rw [add_zero,sub_zero,neg_neg,add_zero,N.move_pair T.two,Pi.smul_apply,smul_eq_mul,zero_sub,
    show L.hpoint (-m) = -L.hpoint m by simpa using L.hp_sub 0 m,
    neg_neg,L.χ_neg,show (0 : Q L).val = 0 from rfl,phase_zero',red_one,mul_one,← sq] at h
  exact h

namespace Frame
variable (T : N.Frame)

theorem recover (i j : M) :
    ∃ c : Orbit → κ O, ∀ x y, (N.coord x i)^2 * (N.coord y j)^2 =
      ∑ t, c t * T.form (N.coord x) (N.coord y) (-L.rep t) (-L.rep t) := by
  let A : Module.End (κ O) N.space := {
    toFun := fun f => f.val (L.hpoint j) • (⟨N.pair (L.hpoint i),N.pair_mem _⟩ : N.space)
    map_add' := by intros; simp only [Submodule.coe_add,Pi.add_apply,add_smul]
    map_smul' := by intros; simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,
      RingHom.id_apply,mul_smul] }
  obtain ⟨c,e⟩ := matrix_expansion T A
  refine ⟨fun t => red O (L.χ N.char i) * red O (L.χ N.char j) * c t,fun x y => ?_⟩
  have h := congrFun (congrArg Subtype.val (e ⟨N.pair (y+y),N.pair_mem _⟩)) (x+x)
  simp only [A,LinearMap.coe_mk,AddHom.coe_mk,Submodule.coe_sum,Submodule.coe_smul_of_tower,
    operator,LinearMap.restrict_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at h
  rw [coord_square T,coord_square T,N.pair_comm (L.hpoint j),mul_mul_mul_comm,
    mul_comm (N.pair (L.hpoint i) _),h,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [T.form_eval,N.diag_move]; ring
end Frame

end Normalized

end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Normalized.Frame.recover
