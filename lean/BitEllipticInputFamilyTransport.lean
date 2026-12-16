module

public import BitVeluFamilyNativeComposite
public import BitShortScaleRational
public import Batteries.Tactic.OpenPrivate
import all EllipticShortPointScaling
import all EllipticVeluInvariance

@[expose] public section

/-! Astra 6.2. Identify the scaled native point composite with the
same composite on the short-model representatives. -/

noncomputable section
namespace BitEllipticInputFamilyTransport
open EllipticOrdinaryLocalMass EllipticQuotientAutomorphisms EllipticGeneratedKernel
open EllipticPrimitiveOrdinaryMass FastEllipticShortOrbits GuardedEllipticArithmetic
open EllipticVeluFamily EllipticShortPointScaling EllipticVeluAbscissa
open private coordinates_inj from EllipticVeluInvariance
open private liftedUnit_coe from EllipticShortPointScaling
open BitShortScaleRational (unitL)
open scoped Classical WeierstrassCurve.Affine
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 55000
set_option maxRecDepth 3800

variable {p m : ℕ} [Fact p.Prime] {c : Curves p m}
variable (S : Source c) (a b : Forms p m)
local instance finiteAt (q : Forms p m) : Finite (generated S.lifts (S.basis q)) := S.finite q
local notation "G" => generated S.lifts (S.basis a)
local notation "H" => generated S.lifts (S.basis b)
local notation "sG" => stable S.lifts (S.basis a)
local notation "sH" => stable S.lifts (S.basis b)
local notation "DG" => decoded S a
local notation "DH" => decoded S b
local notation "K" => Closure p
local notation "uₐ" => EllipticVeluFamily.output S a
local notation "uᵦ" => EllipticVeluFamily.output S b

variable (u : (ZMod p)ˣ)
variable (matching : scale u (representative (selected S b)).1 = (representative (selected S a)).1)
local notation "v" => BitVeluFamilyScaling.physicalUnit S a b u
local notation "vK" => liftedUnit (BitVeluFamilyScaling.physicalUnit S a b u)

include matching

theorem x_coeff : (EllipticVeluDescent.coefficients G).1 = (vK:K)^4 * (EllipticVeluDescent.coefficients H).1 := by
  have e := congrArg (fun P : ZMod p×ZMod p => algebraMap (ZMod p) K P.1)
    (BitVeluFamilyScaling.coefficients S a b u matching)
  change algebraMap (ZMod p) K ((v:ZMod p)^4 * (Prod.fst uᵦ)) = algebraMap (ZMod p) K (Prod.fst uₐ) at e
  simpa only [map_mul,map_pow,liftedUnit_coe,output,
    (EllipticVeluQuotient.groundValues_spec G sG).1,
    (EllipticVeluQuotient.groundValues_spec H sH).1] using e.symm

theorem y_coeff : (EllipticVeluDescent.coefficients G).2 = (vK:K)^6 * (EllipticVeluDescent.coefficients H).2 := by
  have e := congrArg (fun P : ZMod p×ZMod p => algebraMap (ZMod p) K P.2)
    (BitVeluFamilyScaling.coefficients S a b u matching)
  change algebraMap (ZMod p) K ((v:ZMod p)^6 * (Prod.snd uᵦ)) = algebraMap (ZMod p) K (Prod.snd uₐ) at e
  simpa only [map_mul,map_pow,liftedUnit_coe,output,
    (EllipticVeluQuotient.groundValues_spec G sG).2,
    (EllipticVeluQuotient.groundValues_spec H sH).2] using e.symm

theorem x_ground : coefficient (Prod.fst uₐ) K =
    (vK:K)^4 * coefficient (Prod.fst uᵦ) K := by
  simpa only [output,coefficient,
    (EllipticVeluQuotient.groundValues_spec G sG).1,
    (EllipticVeluQuotient.groundValues_spec H sH).1] using x_coeff S a b u matching

theorem y_ground : coefficient (Prod.snd uₐ) K =
    (vK:K)^6 * coefficient (Prod.snd uᵦ) K := by
  simpa only [output,coefficient,
    (EllipticVeluQuotient.groundValues_spec G sG).2,
    (EllipticVeluQuotient.groundValues_spec H sH).2] using y_coeff S a b u matching

theorem composite_point
    (g : EllipticQuotientTorsion.Points (selected S b) ≃+ EllipticQuotientTorsion.Points (selected S a))
    (given : ∀ P, coordinates (g P) = scaleRaw u (coordinates P))
    (P : EllipticQuotientTorsion.Points c) :
    BitVeluPointNaturality.dual G sG DG
        (BitShortScaleRational.scale (L := K) vK (x_ground S a b u matching)
          (y_ground S a b u matching) (DH).smooth (DG).smooth ((DH).map P)) =
      composite (Q := EllipticVeluFamily.actual S) (a := a) (b := b) (EllipticVeluPointDual.actual S a) g P := by
  rw [BitVeluFamilyNativeComposite.composite_transport S a b g P]
  apply congrArg (BitVeluPointNaturality.dual G sG DG)
  apply coordinates_inj
  change coordinates _ = coordinates _
  refine (BitShortScaleRational.coordinates_scale (L:=K) vK (x_ground S a b u matching)
    (y_ground S a b u matching) (DH).smooth (DG).smooth ((DH).map P)).trans ?_
  refine Eq.trans ?_ (BitVeluFamilyScaling.coordinates_map S a b g u given ((DH).map P)).symm
  have same (R : RawPoint K) : scaleCoords (unitL vK K) R = scaleRaw v R := by
    cases R <;> rfl
  exact same (coordinates ((DH).map P))

end BitEllipticInputFamilyTransport

set_option linter.hashCommand false in
#print axioms BitEllipticInputFamilyTransport.composite_point
