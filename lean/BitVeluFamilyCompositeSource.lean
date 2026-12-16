module

public import BitVeluScaledTraceLaws
public import BitEllipticInputFamilyTransport
public import BitEllipticInputTarget
public import Batteries.Tactic.OpenPrivate
import all EllipticOrdinaryVeluAdditiveSource

@[expose] public section

/-! Astra 6.2. Use the two exact characteristic equations on the
actual matching and scalar representatives. The ordinary target
caller then needs a curve of the specified ordinary cardinality. -/
noncomputable section
namespace BitVeluFamilyCompositeSource
open EllipticOrdinaryLocalMass EllipticQuotientAutomorphisms EllipticGeneratedKernel
open EllipticPrimitiveOrdinaryMass FastEllipticShortOrbits GuardedEllipticArithmetic
open EllipticVeluFamily EllipticShortPointScaling EllipticVeluAbscissa
open BitEllipticInputFamilyTransport (x_coeff y_coeff)
open private cast_nonzero from EllipticOrdinaryVeluAdditiveSource
open EllipticOrdinaryVeluAdditiveSource (two_ne_zero three_ne_zero)
open scoped Classical WeierstrassCurve.Affine
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 55000
set_option maxRecDepth 3800

variable {p m : ℕ} [Fact p.Prime] {c : Curves p m}
variable (S : Source c) (p3 : 3<p) (a b : Forms p m)
local instance finiteAt (q : Forms p m) : Finite (generated S.lifts (S.basis q)) := S.finite q
local notation "G" => generated S.lifts (S.basis a)
local notation "H" => generated S.lifts (S.basis b)
local notation "sG" => stable S.lifts (S.basis a)
local notation "sH" => stable S.lifts (S.basis b)
local notation "DG" => decoded S a
local notation "DH" => decoded S b
local notation "K" => Closure p
local notation "F" => BitVeluOrdinaryCharacteristicSource.actualFrobenius S p3

private theorem unitNonzero (q : Forms p m) : (Nat.card (generated S.lifts (S.basis q)):K)≠0 :=
  cast_nonzero _ (unitCard S.lifts (S.basis q))

variable (g : EllipticQuotientTorsion.Points (selected S b) ≃+
  EllipticQuotientTorsion.Points (selected S a))
variable (u : (ZMod p)ˣ)
variable (matching : scale u (representative (selected S b)).1=(representative (selected S a)).1)
variable (given : ∀ P : EllipticQuotientTorsion.Points (selected S b),
  coordinates (g P)=scaleRaw u (coordinates P))
local notation "vK" => liftedUnit (BitVeluFamilyScaling.physicalUnit S a b u)

include given in
private theorem composite_point (P : EllipticQuotientTorsion.Points c) :
    BitVeluScaledTraceLaws.onBase G H sG sH DG DH vK
      (x_coeff S a b u matching) (y_coeff S a b u matching) P =
      composite (Q:=EllipticVeluFamily.actual S) (a:=a) (b:=b) (EllipticVeluPointDual.actual S a) g P := by
  unfold BitVeluScaledTraceLaws.onBase
  exact BitEllipticInputFamilyTransport.composite_point S a b u matching g given P

include p3 u matching given in
theorem oneEquation : BitEllipticInputTarget.MapEquations S (a:=a) (b:=b) g := by
  have laws := BitVeluScaledTraceLaws.actual G H sG sH DG DH (two_ne_zero p3) (three_ne_zero p3)
    (unitNonzero S a) (unitNonzero S b) (representative c).2.1 vK
    (x_coeff S a b u matching) (y_coeff S a b u matching)
  have onBase_eq : BitVeluScaledTraceLaws.onBase G H sG sH DG DH vK
      (x_coeff S a b u matching) (y_coeff S a b u matching) =
      composite (Q:=EllipticVeluFamily.actual S) (a:=a) (b:=b) (EllipticVeluPointDual.actual S a) g :=
    AddMonoidHom.ext (composite_point S a b g u matching given)
  rw [onBase_eq] at laws
  exact laws

include u matching given in
theorem one :
    Nonempty (CompositeTrace F (EllipticVeluPointDual.actual S a) (EllipticVeluPointDual.actual S b) g) := by
  have h := oneEquation S p3 a b g u matching given
  exact BitVeluCompositeTraceCriterion.actual S F (a:=a) (b:=b) g p3 h.1 h.2

private theorem equal_coeff {r t : Curves p m} (e : r=t) :
    scale (1:(ZMod p)ˣ) (representative r).1=(representative t).1 := by
  cases e
  apply Prod.ext <;> simp only [scale,Units.val_one,one_pow,one_mul]

private theorem equal_coords {r t : Curves p m} (e : r=t) (P : EllipticQuotientTorsion.Points r) :
    coordinates (EllipticSeparableOrdinaryMass.pointsEq e P)=scaleRaw (1:(ZMod p)ˣ) (coordinates P) := by
  cases e
  change coordinates P = scaleRaw (1:(ZMod p)ˣ) (coordinates P)
  generalize coordinates P = raw
  cases raw <;> simp only [scaleRaw,scalarOfUnit,Units.val_one,map_one,one_pow,one_mul]

private theorem fixed_coeff (r : Curves p m) (u : Auto r) :
    scale u.val (representative r).1 = (representative r).1 :=
  congrArg Subtype.val u.property

include p3 in
private theorem matching_equation (e : selected S b = selected S a) :
    BitEllipticInputTarget.MapEquations S (a:=a) (b:=b) (EllipticSeparableOrdinaryMass.pointsEq e) :=
  oneEquation S p3 a b (EllipticSeparableOrdinaryMass.pointsEq e) 1 (equal_coeff e) (equal_coords e)

include p3 in
private theorem scalar_equation (v : Auto (selected S a)) :
    BitEllipticInputTarget.MapEquations S (a:=a) (b:=a) (EllipticShortPointScaling.actual (selected S a) v) :=
  oneEquation S p3 a a (EllipticShortPointScaling.actual (selected S a) v) v.val
    (fixed_coeff (selected S a) v) (EllipticShortPointScaling.actualCoordinates (selected S a) v)

include p3 in
theorem equations : BitEllipticInputTarget.Equations S where
  matching := matching_equation S p3
  scalar := scalar_equation S p3

theorem actual : BitVeluOrdinaryCharacteristicSource.CompositeSource S p3 :=
  BitEllipticInputTarget.compositeSource S p3 (equations S p3)

theorem target (grh : CharacterAbel.GRH) (existsCurve : EllipticSeparableOrdinaryMass.TraceExistence) :
    FastEllipticTargetOnly.TargetTriples EllipticEpsteinTarget.triplePrice := by
  apply BitOrdinaryActualLifts.target grh
  intro p hp p3 m middle ordinary
  obtain ⟨c⟩ := existsCurve p p3 m middle ordinary
  exact ⟨c,actual _ p3⟩

theorem targetWeierstrass (grh : CharacterAbel.GRH) (existsCurve : BitEllipticInputTrace.WeierstrassExistence) :
    FastEllipticTargetOnly.TargetTriples EllipticEpsteinTarget.triplePrice := by
  apply BitEllipticInputTarget.target grh existsCurve
  intro p hp p3 m middle ordinary c
  exact equations _ p3

end BitVeluFamilyCompositeSource

set_option linter.hashCommand false in
#print axioms BitVeluFamilyCompositeSource.actual
set_option linter.hashCommand false in
#print axioms BitVeluFamilyCompositeSource.target
set_option linter.hashCommand false in
#print axioms BitVeluFamilyCompositeSource.targetWeierstrass
