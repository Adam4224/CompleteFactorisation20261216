module

public import BitGenusCMHomogeneous

@[expose] public section

/-! Sixteen coordinates generate the cone, which is irreducible with biquadratic addition. -/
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

include T

theorem finite_gen : Generated N.coord (fun x i => N.coord x (L.rep i)) := by
  intro i
  obtain ⟨b,hb⟩ := L.code_eq.mp (L.code_rep (L.code i)).symm
  obtain ⟨a,ha,e⟩ := N.coord_index T (L.rep (L.code i)) b
  refine ⟨MvPolynomial.C a⁻¹ * MvPolynomial.X (L.code i),fun x => ?_⟩
  rw [map_mul,MvPolynomial.eval_C,MvPolynomial.eval_X]
  have t := e x
  rw [two_smul,← hb] at t
  simp only [t,inv_mul_cancel_left₀ ha]

theorem domain : Domain N.coord := by
  refine T.model.domain T.finite_gen ?_
  intro n hn x
  let : NeZero n := ⟨hn.ne'⟩
  exact ⟨⟨divV n x.val,divV_rat x.property⟩,Subtype.ext (mul_divV (k := n) x.val)⟩

theorem regular : T.model.Regular := by
  refine ⟨T.domain,?_,fun i => Form.coord (-i),fun x y i j => T.form_eval x y i j⟩
  intro d e A B hA hB i j
  change Form _ (fun X => ∑ s, ∑ t, T.coeff i j s t * L.quad i j s (A X) * L.quad i (-j) t (B X))
  refine Form.sum _ fun s => Form.sum _ fun t => ?_
  exact (((hA _).mul (hA _)).scalar _).mul ((hB _).mul (hB _))

theorem doubleRep (i : M) : Rep N.coord 4 (fun x => N.coord (x+x) i) := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (N.coord_ne T 0)
  have h := T.regular.column (A := id) (B := id) (fun k => Form.coord k) (fun k => Form.coord k) i j
  refine ⟨_,h.scalar ((N.coord 0 j)⁻¹),fun x => ?_⟩
  simp only [id_eq,T.regular.formula,sub_self]
  rw [mul_comm (N.coord (x+x) i),inv_mul_cancel_left₀ hj]
end Frame

end Normalized

end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Normalized.Frame.doubleRep
