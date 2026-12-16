module

public import BitGenusThetaCoordinates
public import BitGenusChartRigidity

@[expose] public section

/-! Recognition by the branch locus alone. The two rational marks supply
the poles in a description of a projectivity as an affine map in the
corresponding fractional linear coordinates. -/
noncomputable section
namespace BitGenusThetaSections
open BitGenusGeometricMark BitGenusChartAlgebra
open scoped Polynomial Classical
set_option autoImplicit false
set_option maxHeartbeats 1900000

variable {K : Type} [Field K]

def Related (S T : Set (Option K)) : Prop :=
  ∃ b ∈ S, ∃ d ∈ T, ∃ u v : K, u ≠ 0 ∧
    ∀ t, param d t ∈ T ↔ param b (u*t+v) ∈ S

variable {p : ℕ} [Fact p.Prime] [CharP K p] {D E : Curve}
namespace Line
def branches (B : Line p K D) : Set (Option K) :=
  {t | ∃ z, D.invol z = z ∧ B.q z = t}

theorem mark_mem (B : Line p K D) (r : Mark D) : B.q r.point ∈ B.branches :=
  ⟨r.point,r.branch,rfl⟩

theorem finite_branch (B : Line p K D) (r : Mark D)
    (A : Coordinates p K r) (eq : ∀ u, (A.e u).val.1 = B.x r u)
    (two : (2:K) ≠ 0) (t : K) :
    param (B.q r.point) t ∈ B.branches ↔ A.f.eval t = 0 := by
  constructor
  · rintro ⟨z,hz,qz⟩
    let u : Away r := ⟨z,fun e => avoids _ _ (qz.symm.trans (congrArg B.q e))⟩
    have he : B.x r u = t := param_inj _ ((B.param_x r u).trans qz)
    have fixed : affineFlip r u = u := Subtype.ext hz
    have h := A.sheet u
    rw [fixed] at h
    have neg : (A.e u).val.2 = -(A.e u).val.2 := congrArg (fun w => w.val.2) h
    have zero := (mul_eq_zero.mp ((two_mul _).trans (eq_neg_iff_add_eq_zero.mp neg))).resolve_left two
    rw [← he,← eq,← (A.e u).property,zero]
    norm_num
  · intro ht
    let P : CantorPointCountBase.AffinePoint A.f := ⟨(t,0),by rw [ht]; norm_num⟩
    let u := A.e.symm P
    have hu : A.e u = P := A.e.apply_symm_apply _
    have he : B.x r u = t := (eq u).symm.trans (congrArg (fun z => z.val.1) hu)
    have fixed : affineFlip r u = u := by
      apply A.e.injective
      rw [A.sheet,hu]
      exact Subtype.ext (Prod.ext rfl neg_zero)
    exact ⟨u.val,congrArg Subtype.val fixed,by rw [← he,B.param_x]⟩

theorem related [IsAlgClosed K] (B : Line p K D) (B' : Line p K E)
    (r : Mark D) (s : Mark E) (A : Coordinates p K r) (A' : Coordinates p K s)
    (eq : ∀ u, (A.e u).val.1 = B.x r u) (eq' : ∀ u, (A'.e u).val.1 = B'.x s u)
    (two : (2:K) ≠ 0) (iso : CoordinateRing A.f ≃ₐ[K] CoordinateRing A'.f) :
    Related B.branches B'.branches := by
  obtain ⟨u,v,ne,h⟩ := BitGenusChartNorm.affine_branches iso A.degree A'.degree two
  refine ⟨_, B.mark_mem r, _, B'.mark_mem s, u,v,ne,fun t => ?_⟩
  rw [B'.finite_branch s A' eq' two,B.finite_branch r A eq two,h]

end Line
end BitGenusThetaSections
set_option linter.hashCommand false in
#print axioms BitGenusThetaSections.Line.related
