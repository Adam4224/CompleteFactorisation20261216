module

public import BitVeluPointNaturality
public import EllipticVeluFamily
public import Batteries.Tactic.OpenPrivate

@[expose] public section

/-! Astra 6.2. Move a representative isomorphism to the native Vélu
target equations. The resulting map is literal scaling by the
product of the two selected orbit witnesses and the representative
unit, with the source witness inverted. -/
noncomputable section
namespace BitVeluFamilyScaling
open EllipticOrdinaryLocalMass EllipticQuotientAutomorphisms
open FastEllipticShortOrbits GuardedEllipticArithmetic EllipticVeluDescent
open EllipticShortPointScaling (scaleWitness)
open scoped Classical WeierstrassCurve.Affine FastEllipticShortOrbits
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 60000
set_option maxRecDepth 3200

variable {p m : ℕ} [Fact p.Prime] {c : Curves p m}
variable (S : EllipticVeluFamily.Source c) (a b : Forms p m)

abbrev orbitUnit (q : Forms p m) : (ZMod p)ˣ :=
  (scaleWitness (EllipticVeluFamily.selected S q) (EllipticVeluFamily.fibre S q)).1

def physicalUnit (u : (ZMod p)ˣ) : (ZMod p)ˣ :=
  orbitUnit S a*u*(orbitUnit S b)⁻¹

private theorem scale_mul_pair (u v : (ZMod p)ˣ) (x : ZMod p×ZMod p) :
    scale u (scale v x)=scale (u*v) x := by
  apply Prod.ext <;> simp only [scale,Units.val_mul,mul_pow,mul_assoc]

theorem coefficients (u : (ZMod p)ˣ)
    (matching : scale u (representative (EllipticVeluFamily.selected S b)).1=
      (representative (EllipticVeluFamily.selected S a)).1) :
    scale (physicalUnit S a b u) (EllipticVeluFamily.output S b)=EllipticVeluFamily.output S a := by
  have aEq := (scaleWitness (EllipticVeluFamily.selected S a) (EllipticVeluFamily.fibre S a)).2
  have bEq := (scaleWitness (EllipticVeluFamily.selected S b) (EllipticVeluFamily.fibre S b)).2
  change scale (orbitUnit S a) (representative (EllipticVeluFamily.selected S a)).1=EllipticVeluFamily.output S a at aEq
  change scale (orbitUnit S b) (representative (EllipticVeluFamily.selected S b)).1=EllipticVeluFamily.output S b at bEq
  rw [←bEq,scale_mul_pair,physicalUnit,mul_assoc,inv_mul_cancel,mul_one,←scale_mul_pair,matching,aEq]

private theorem scale_mul_raw (u v : (ZMod p)ˣ) (R : RawPoint (Closure p)) :
    scaleRaw u (scaleRaw v R)=scaleRaw (u*v) R := by
  cases R <;> simp only [scaleRaw,scalarOfUnit,Units.val_mul,map_mul,mul_pow,mul_assoc]

private theorem scale_one_raw (R : RawPoint (Closure p)) : scaleRaw 1 R=R := by
  cases R <;> simp only [scaleRaw,scalarOfUnit,Units.val_one,map_one,one_pow,one_mul]

abbrev fromRep (q : Forms p m) :
    EllipticQuotientTorsion.Points (EllipticVeluFamily.selected S q) ≃+
      EllipticVeluDescent.Points (Closure p) (EllipticVeluFamily.output S q).1
        (EllipticVeluFamily.output S q).2 :=
  EllipticShortPointScaling.fromRepresentative (EllipticVeluFamily.selected S q) (EllipticVeluFamily.fibre S q)

def physicalMap
    (g : EllipticQuotientTorsion.Points (EllipticVeluFamily.selected S b) ≃+
      EllipticQuotientTorsion.Points (EllipticVeluFamily.selected S a)) :=
  (fromRep S b).symm.trans (g.trans (fromRep S a))

theorem coordinates_map
    (g : EllipticQuotientTorsion.Points (EllipticVeluFamily.selected S b) ≃+
      EllipticQuotientTorsion.Points (EllipticVeluFamily.selected S a))
    (u : (ZMod p)ˣ) (given : ∀ P,coordinates (g P)=scaleRaw u (coordinates P))
    (P : EllipticVeluDescent.Points (Closure p) (EllipticVeluFamily.output S b).1
      (EllipticVeluFamily.output S b).2) :
    coordinates (physicalMap S a b g P)=scaleRaw (physicalUnit S a b u) (coordinates P) := by
  have srcEq : coordinates ((fromRep S b).symm P)=scaleRaw (orbitUnit S b)⁻¹ (coordinates P) := by
    have e := EllipticShortPointScaling.fromRepresentative_coordinates
      (EllipticVeluFamily.selected S b) (EllipticVeluFamily.fibre S b) ((fromRep S b).symm P)
    change coordinates ((fromRep S b) ((fromRep S b).symm P))=
      scaleRaw (orbitUnit S b) (coordinates ((fromRep S b).symm P)) at e
    have ep := (congrArg coordinates ((fromRep S b).apply_symm_apply P)).symm.trans e
    rw [ep,scale_mul_raw,inv_mul_cancel,scale_one_raw]
  change coordinates (fromRep S a (g ((fromRep S b).symm P))) = _
  have dstEq : coordinates (fromRep S a (g ((fromRep S b).symm P))) =
      scaleRaw (orbitUnit S a) (coordinates (g ((fromRep S b).symm P))) :=
    EllipticShortPointScaling.fromRepresentative_coordinates
      (EllipticVeluFamily.selected S a) (EllipticVeluFamily.fibre S a) _
  rw [dstEq, given, srcEq, scale_mul_raw, scale_mul_raw, physicalUnit, mul_assoc]

end BitVeluFamilyScaling

set_option linter.hashCommand false in
#print axioms BitVeluFamilyScaling.coefficients
set_option linter.hashCommand false in
#print axioms BitVeluFamilyScaling.coordinates_map
