module

public import BitGenusCMRationalPhase

@[expose] public section

/-! Half-period operators span the endomorphism algebra of the Kummer space. In particular every nonzero vector generates the whole space. -/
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
variable (T : N.Frame)

theorem end_span {K I X : Type} [Field K] [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    [Fintype I] [Nonempty I] {U : I → Module.End K X} (h : LinearIndependent K U)
    (card : Fintype.card I = finrank K (Module.End K X)) (A : Module.End K X) :
    ∃ c : I → K, ∀ x, A x = ∑ i, c i • U i x := by
  let B := Basis.mk h (h.span_eq_top_of_card_eq_finrank card).ge
  refine ⟨B.repr A,fun x => ?_⟩
  have e := DFunLike.congr_fun (B.sum_repr A).symm x
  simpa only [LinearMap.sum_apply,LinearMap.smul_apply,B,Basis.coe_mk] using e

theorem matrix_expansion (A : Module.End (κ O) N.space) :
    ∃ c : Characteristic → κ O, ∀ x : N.space, A x = ∑ i, c i • N.operator T.two i x := by
  let := (N.small T.two).1
  have card : Fintype.card Characteristic = finrank (κ O) (Module.End (κ O) N.space) := by
    rw [show finrank (κ O) (Module.End (κ O) N.space) =
      finrank (κ O) N.space * finrank (κ O) N.space from Module.finrank_linearMap _ _ _ _,
      N.dimension T.two]
    simp [Characteristic,ZMod.card]
  exact end_span (N.op_independent T.two) card A

include T in
theorem pair_span (y w : Q L) :
    ∃ c : Characteristic → κ O, N.pair w = ∑ i, c i • N.pair (y-L.hpoint (L.rep i)) := by
  have nz := (N.pair_ne T.two y).mpr (T.good _ y.property)
  obtain ⟨x,hx⟩ := Function.ne_iff.mp nz
  let A : Module.End (κ O) N.space := {
    toFun := fun f => (f.val x / N.pair y x) • (⟨N.pair w,N.pair_mem w⟩ : N.space)
    map_add' := by intros; simp [add_div,add_smul]
    map_smul' := by intros; simp [mul_div_assoc,smul_smul] }
  obtain ⟨c,e⟩ := matrix_expansion T A
  have u := congrArg Subtype.val (e ⟨N.pair y,N.pair_mem y⟩)
  change N.pair y x ≠ 0 at hx
  simp only [A,LinearMap.coe_mk,AddHom.coe_mk,div_self hx,one_smul,Submodule.coe_sum,
    Submodule.coe_smul_of_tower,operator,LinearMap.restrict_apply,N.move_pair T.two,
    smul_smul] at u
  exact ⟨_,u⟩

end Normalized

end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Normalized.pair_span
