module

public import BitGenusCMFrobeniusDivision

@[expose] public section

/-! A scalar of multiplier m² has adjoint inducing m times the inverse
on the divisible periodic groups. -/
noncomputable section
namespace BitGenusPeriodic
open LPPActualPicard LPPIntegralClass LPPWeilFieldModel LPPDeligneFrobenius
open BitGenusPowerIsometry BitGenusCM.Projective
open LPPInvertibleLattice LPPQuarticRealSubfield
open scoped nonZeroDivisors
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 900000
set_option maxRecDepth 10000

variable {p : ℕ} {a b : ℤ} {I J L : Pairs p a b} {c d : CM p a b}
open LPPNativeDeligne BitGenusRosati LPPWeilBox
open LPPIntegralFrobenius LPPIntegralTrace LPPPrincipalLattice
variable (R : Regular p a b) {m : ℕ}
namespace Sends

theorem composite (h : Sends I J c) (g : Sends J I d)
    (e : d*c = ((m*m:ℕ):CM p a b)) (x : A I) :
    g.induced (h.induced x) = (m*m) • x := by
  apply Subtype.ext
  change g.quotient (h.quotient x.val) = (m*m) • x.val
  obtain ⟨z,hz⟩ := Submodule.Quotient.mk_surjective (I.1.ideal.restrictScalars ℤ) x.val
  rw [← show residue I z = _ from hz,value,value,← mul_assoc,e,← nsmul_eq_mul]
  rfl

include R in
theorem dual_action (h : Sends I J c) (g : Sends J I d) (α : A I ≃+ A J)
    (hm : 0 < m) (e : h.induced = m • α.toAddMonoidHom) (v : d*c = ((m*m:ℕ):CM p a b)) :
    g.induced = m • α.symm.toAddMonoidHom := by
  apply AddMonoidHom.ext
  intro y
  obtain ⟨x,rfl⟩ := α.surjective y
  obtain ⟨z,rfl⟩ := periodic_div I R m hm x
  have t := h.composite g v z
  rw [e,AddMonoidHom.smul_apply,mul_smul] at t
  change g.induced (α (m • z)) = m • α.symm (α (m • z))
  rw [α.symm_apply_apply,map_nsmul α]
  exact t

theorem dual_witness (h : Sends I J c) (hm : 0 < m)
    (e : ∀ x, adjoint R h.lattice (h.lattice x) = (m*m) • x) :
    ∃ d, ∃ g : Sends J I d, g.lattice = adjoint R h.lattice ∧ d*c = ((m*m:ℕ):CM p a b) := by
  let x := latticeBasis R I 0
  have nx : x.val ≠ 0 := fun t => (latticeBasis R I).ne_zero 0 (Subtype.ext t)
  have nc : c ≠ 0 := by
    intro z
    have hx : h.lattice x = 0 := Subtype.ext (show c*x.val = 0 by rw [z,zero_mul])
    have q := e x
    rw [hx,map_zero] at q
    exact (latticeBasis R I).ne_zero 0 (lattice_cancel I (Nat.mul_pos hm hm)
      (q.symm.trans (smul_zero _).symm))
  let a' := (unit_cm R nc).unit
  let d := (dualScalar I J a' : CM p a b)
  have w : ∀ y, (adjoint R h.lattice y).val = d * y.val :=
    adjoint_scalar R h.lattice a' (fun _ => rfl)
  have g : Sends J I d := fun y => by rw [← w];exact Subtype.property _
  refine ⟨d,g,LinearMap.ext fun y => Subtype.ext (w y).symm,?_⟩
  apply (unit_cm R nx).mul_left_inj.mp
  rw [mul_assoc,← nsmul_eq_mul]
  exact (w (h.lattice x)).symm.trans (congrArg Subtype.val (e x))

theorem opposite_lattice (h : Sends I J c) (g : Sends J I d)
    (e : d*c = ((m*m:ℕ):CM p a b)) (y : J.1.ideal) :
    h.lattice (g.lattice y) = (m*m) • y := by
  apply Subtype.ext
  change c*(d*y.val) = (m*m) • y.val
  rw [← mul_assoc,mul_comm c,e,← nsmul_eq_mul]

end Sends
end BitGenusPeriodic
set_option linter.hashCommand false in
#print axioms BitGenusPeriodic.Sends.dual_action
