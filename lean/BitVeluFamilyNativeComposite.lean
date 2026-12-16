module

public import BitVeluFamilyScaling
public import EllipticVeluPointDual

@[expose] public section

/-! Astra 6.2. The actual family composite is the native quotient,
the transported short-coordinate unit, and the native geometric
dual. This eliminates any freedom in the interpretation of the
two quotient representatives. -/
noncomputable section
namespace BitVeluFamilyNativeComposite
open EllipticOrdinaryLocalMass EllipticQuotientTorsion
open EllipticVeluFamily EllipticVeluPointDual
open EllipticGeneratedKernel EllipticPrimitiveOrdinaryMass
open scoped Classical WeierstrassCurve.Affine
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 45000
set_option maxRecDepth 3200

variable {p m : ℕ} [Fact p.Prime] {c : Curves p m}
variable (S : Source c) (a b : Forms p m)
local instance kernelFinite (q : Forms p m) : Finite (generated S.lifts (S.basis q)) := S.finite q
local notation "A" => EllipticVeluPointDual.actual S a
local notation "Q" => EllipticVeluFamily.actual S
abbrev fromRep (q : Forms p m) := EllipticShortPointScaling.fromRepresentative (selected S q) (fibre S q)

theorem dual_transport (q : Forms p m) (R : Points (selected S q)) :
    (EllipticVeluPointDual.actual S q).map R=
      BitVeluPointNaturality.dual (generated S.lifts (S.basis q)) (stable S.lifts (S.basis q))
        (decoded S q) (fromRep S q R) := by
  obtain ⟨P,hP⟩ := (decoded S q).onto (fromRep S q R)
  have e : quotient S q P=R := by
    change (fromRep S q).symm ((decoded S q).map P)=R
    rw [hP,(fromRep S q).symm_apply_apply]
  nth_rewrite 1 [←e]
  rw [←hP]
  change descend (quotient S q) (quotient_onto S q) (degree S q) (degree_kills S q)
    (quotient S q P)=_
  rw [descend_left,BitVeluPointNaturality.dual,descend_left]
  rfl

theorem composite_transport
    (g : Points (selected S b) ≃+ Points (selected S a)) (P : Points c) :
    composite A g P=
      BitVeluPointNaturality.dual (generated S.lifts (S.basis a)) (stable S.lifts (S.basis a))
        (decoded S a) (BitVeluFamilyScaling.physicalMap S a b g ((decoded S b).map P)) := by
  change (A).map (g (quotient S b P))=_
  rw [dual_transport]
  rfl

end BitVeluFamilyNativeComposite

set_option linter.hashCommand false in
#print axioms BitVeluFamilyNativeComposite.composite_transport
