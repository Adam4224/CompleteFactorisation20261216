module

public import BitEllipticMultiplicationGeneric
public import BitEllipticConstantPoints
public import BitPrimeToDegreeSeparable
public import Batteries.Tactic.OpenPrivate
import all EllipticVeluInvariance

@[expose] public section

/-! Astra 6.2. Embeddings of the actual multiplication function field
are precisely the points in one generic multiplication fibre. Taking
differences identifies that fibre with the torsion of the original
geometric point group. -/
noncomputable section
namespace BitEllipticMultiplicationFibre
open GuardedEllipticArithmetic EllipticVeluDescent EllipticVeluAbscissa EllipticFrobeniusGroup
open EllipticFrobeniusDegree EllipticShortFunctionField
open BitEllipticConstantPoints BitEllipticMultiplicationGeneric
open EllipticVeluInvariance (generic)
open private generic_coordinates from EllipticVeluInvariance
open scoped Classical WeierstrassCurve.Affine
local instance (priority := 2000) fractionDecidableEq (R : Type*) [CommRing R] :
    DecidableEq (FractionRing R) := Classical.decEq _

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 3500

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra (ZMod p) K] [IsAlgClosed K]
variable {a b : ZMod p}
local notation "A" => coefficient a K
local notation "B" => coefficient b K
local notation "T" => F A B
local notation "E" => AlgebraicClosure T
local notation "X₀" => xField (W A B)
local notation "Y₀" => yField (W A B)
attribute [local instance] EllipticVeluInvariance.lowAlgebra
local instance towerK : @IsScalarTower (ZMod p) K T
    (inferInstance : Algebra (ZMod p) K).toSMul (inferInstance : Algebra K T).toSMul
    (inferInstance : Algebra (ZMod p) T).toSMul := IsScalarTower.of_algebraMap_eq fun _=>rfl
local instance extensionK : Algebra K E := ((algebraMap T E).comp (algebraMap K T)).toAlgebra
local instance extensionPrime : Algebra (ZMod p) E := ((algebraMap T E).comp (algebraMap (ZMod p) T)).toAlgebra
local instance towerConst : @IsScalarTower (ZMod p) K E
    (inferInstance : Algebra (ZMod p) K).toSMul (inferInstance : Algebra K E).toSMul
    (inferInstance : Algebra (ZMod p) E).toSMul := IsScalarTower.of_algebraMap_eq fun _=>rfl
local instance towerPrime : @IsScalarTower (ZMod p) T E
    (inferInstance : Algebra (ZMod p) T).toSMul (inferInstance : Algebra T E).toSMul
    (inferInstance : Algebra (ZMod p) E).toSMul := IsScalarTower.of_algebraMap_eq fun _=>rfl

local notation "inc" => IsScalarTower.toAlgHom (ZMod p) T E
local notation "inclPoint" => (inclusion (K:=K) (L:=E) (a:=a) (b:=b))

variable (source : (model a b).Δ≠0) (two : (2:K)≠0) {n : ℕ} (positive : 0<n)
local notation "g" => generic (K:=K) source
local notation "γ" => EllipticVeluScalarExtension.pointMap (a:=a) (b:=b) inc g
local notation "f" => BitEllipticMultiplicationGeneric.pullback (K:=K) (a:=a) (b:=b) source two positive
local notation "I" => RingHom.fieldRange (AlgHom.toRingHom f)

def rangeIntoClosure : I→+*E :=
  (algebraMap T E).comp (I).subtype

local instance fibreAlgebra : Algebra I E := (rangeIntoClosure source two positive).toAlgebra

private abbrev Emb := @AlgHom I T E inferInstance inferInstance inferInstance (I).toAlgebra (fibreAlgebra source two positive)
private abbrev Fibre := {P : Points E a b // n • P=n • γ}
abbrev Torsion (n : ℕ) := {P : Points K a b // n • P=0}

include source two positive in
private theorem lifted_multiple_not_constant (u : K) : pointX (n • γ)≠algebraMap K E u := by
  rw [←map_nsmul,x_map]
  intro e
  have h := (inc).injective e
  exact multiple_nonconstant source two positive u h

private theorem point_comp (i : T→ₐ[ZMod p]E) (j : T→ₐ[ZMod p]T) (P : Points T a b) :
    EllipticVeluScalarExtension.pointMap (a:=a) (b:=b) i (EllipticVeluScalarExtension.pointMap (a:=a) (b:=b) j P)=
      EllipticVeluScalarExtension.pointMap (a:=a) (b:=b) (i.comp j) P :=
  by cases P <;> rfl

private theorem by_generator {u v : T→ₐ[ZMod p]E}
    (constants : ∀ k : K,u (algebraMap K T k)=v (algebraMap K T k))
    (e : EllipticVeluScalarExtension.pointMap (a:=a) (b:=b) u g=EllipticVeluScalarExtension.pointMap (a:=a) (b:=b) v g) : u=v := by
  have x := congrArg pointX e
  have y := congrArg pointY e
  rw [x_map,x_map] at x
  rw [y_map,y_map] at y
  have readX : pointX g=X₀ := congrArg xCoord (generic_coordinates (K:=K) source)
  have readY : pointY g=Y₀ := congrArg yCoord (generic_coordinates (K:=K) source)
  rw [readX] at x
  rw [readY] at y
  exact AlgHom.coe_ringHom_injective (ring_ext constants x y)

private theorem extends_base (u : Emb source two positive) (x : T) :
    u (f x)=inc (f x) :=
  u.commutes ⟨f x,RingHom.mem_fieldRange.mpr ⟨x,rfl⟩⟩

private theorem reduced_constants (u : Emb source two positive) (k : K) :
    u (algebraMap K T k)=algebraMap K E k := by
  have h := extends_base source two positive u (algebraMap K T k)
  rw [constants source two positive] at h
  exact h

private def reduced (u : Emb source two positive) : T→ₐ[ZMod p]E where
  toRingHom := u.toRingHom
  commutes' c := reduced_constants source two positive u (coefficient c K)

private def intoFibre (u : Emb source two positive) : Fibre (K:=K) (n:=n) source := by
  refine ⟨EllipticVeluScalarExtension.pointMap (a:=a) (b:=b) (reduced source two positive u) g,?_⟩
  rw [←map_nsmul,←on_generic source two positive,point_comp]
  have h : (reduced source two positive u).comp f=(inc).comp f :=
    AlgHom.ext (extends_base source two positive u)
  rw [h,←point_comp,on_generic source two positive,map_nsmul]

include source two positive in
private theorem fibre_not_constant (P : Fibre (K:=K) (n:=n) source) (k : K) :
    pointX P.val≠algebraMap K E k := by
  intro e
  obtain ⟨Q,hQ⟩ := from_x source k e
  have h : inclPoint (n • Q)=n • γ := by rw [map_nsmul,hQ,P.property]
  have hx := congrArg pointX h
  rw [x_map] at hx
  exact lifted_multiple_not_constant source two positive (pointX (n • Q)) hx.symm

private def fromFibre (P : Fibre (K:=K) (n:=n) source) : Emb source two positive := by
  let v : T→ₐ[ZMod p]E := BitEllipticRationalPointPullback.asAlgHom P.val (fibre_not_constant source two positive P)
  have evaluated : EllipticVeluScalarExtension.pointMap (a:=a) (b:=b) v g=P.val :=
    BitEllipticRationalPointPullback.generic_maps P.val (fibre_not_constant source two positive P) source
  have comp : v.comp f=(inc).comp f := by
    apply by_generator source
    · intro k
      change v (f (algebraMap K T k))=inc (f (algebraMap K T k))
      rw [constants source two positive]
      exact BitEllipticRationalPointPullback.constant P.val (fibre_not_constant source two positive P) k
    · rw [←point_comp,←point_comp,on_generic source two positive,map_nsmul,map_nsmul,evaluated]
      exact P.property
  refine ⟨v.toRingHom,?_⟩
  intro u
  change v u.val=algebraMap T E u.val
  obtain ⟨w,e⟩ := RingHom.mem_fieldRange.mp u.property
  have h := DFunLike.congr_fun comp w
  change v (f w)=algebraMap T E (f w) at h
  change f w=u.val at e
  rwa [e] at h

private def fibreEquiv : Emb source two positive≃Fibre (K:=K) (n:=n) source where
  toFun := intoFibre source two positive
  invFun := fromFibre source two positive
  left_inv u := by
    apply AlgHom.ext
    intro x
    let P := intoFibre source two positive u
    let v := BitEllipticRationalPointPullback.asAlgHom P.val (fibre_not_constant source two positive P)
    have e : v=reduced source two positive u := by
      apply by_generator source
      · intro k
        exact (BitEllipticRationalPointPullback.constant P.val (fibre_not_constant source two positive P) k).trans
          (reduced_constants source two positive u k).symm
      · exact BitEllipticRationalPointPullback.generic_maps P.val (fibre_not_constant source two positive P) source
    exact DFunLike.congr_fun e x
  right_inv P := Subtype.ext (BitEllipticRationalPointPullback.generic_maps P.val (fibre_not_constant source two positive P) source)

include source two positive in
private theorem torsion_is_constant {P : Points E a b} (kill : n • P=0) :
    ∃ Q : Points K a b,inclPoint Q=P := by
  by_cases constant : ∃ u : K,pointX P=algebraMap K E u
  · obtain ⟨u,e⟩ := constant
    exact from_x source u e
  · have nonconstant (u : K) : pointX P≠algebraMap K E u :=
      fun h=>constant ⟨u,h⟩
    let v := BitEllipticRationalPointPullback.asAlgHom P nonconstant
    have hv : EllipticVeluScalarExtension.pointMap (a:=a) (b:=b) v g=P :=
      BitEllipticRationalPointPullback.generic_maps P nonconstant source
    have hz : EllipticVeluScalarExtension.pointMap (a:=a) (b:=b) v (n • g)=0 := by rw [map_nsmul,hv,kill]
    have hx := congrArg pointX hz
    rw [x_map] at hx
    change v (pointX (n • g))=0 at hx
    have equal := v.injective (hx.trans (map_zero _).symm)
    exact (multiple_nonconstant source two positive 0 (equal.trans (map_zero _).symm)).elim

private def shift (origin : Fibre (K:=K) (n:=n) source) : Torsion (K:=K) (a:=a) (b:=b) n→Fibre (K:=K) (n:=n) source :=
  fun Q=>⟨inclPoint Q.val+origin.val,by rw [nsmul_add,←map_nsmul,Q.property,map_zero,zero_add,origin.property]⟩

include source two positive in
private theorem shift_bijective (origin : Fibre (K:=K) (n:=n) source) :
    Function.Bijective (shift source origin) := by
  constructor
  · intro Q R e
    apply Subtype.ext
    apply BitEllipticGenericDegree.pointMap_injective (a:=a) (b:=b) (ringInclusion (K:=K) (L:=E))
    exact add_right_cancel (congrArg Subtype.val e)
  · intro P
    have kill : n • (P.val-origin.val)=0 := by rw [nsmul_sub,P.property,origin.property,sub_self]
    obtain ⟨Q,hQ⟩ := torsion_is_constant source two positive kill
    have hQ0 : n • Q=0 := by
      apply BitEllipticGenericDegree.pointMap_injective (a:=a) (b:=b) (ringInclusion (K:=K) (L:=E))
      rw [map_nsmul,hQ,kill,map_zero]
    exact ⟨⟨Q,hQ0⟩,Subtype.ext (by change inclPoint Q+origin.val=P.val; rw [hQ,sub_add_cancel])⟩

include source two positive in
/-- For multiplication prime to the characteristic, the actual
geometric n-torsion has precisely n² elements. -/
theorem card_torsion (unit : ¬p∣n) : Nat.card (Torsion (K:=K) (a:=a) (b:=b) n)=n^2 := by
  have degree := BitEllipticMultiplicationGeneric.degree source two positive
  letI : FiniteDimensional I T := FiniteDimensional.of_finrank_pos (by rw [degree]; positivity)
  letI : CharP T p := charP_of_injective_algebraMap' (ZMod p) p
  letI : CharP I p := (Subfield.subtype I).charP (Subfield.subtype I).injective p
  have primeDegree : ¬p∣Module.finrank I T := by
    rw [degree]
    exact fun e=>unit ((Fact.out : p.Prime).dvd_of_dvd_pow e)
  letI : Algebra.IsSeparable I T := BitPrimeToDegreeSeparable.actual primeDegree
  let origin : Fibre (K:=K) (n:=n) source := ⟨γ,rfl⟩
  let shiftEq := Equiv.ofBijective _ (shift_bijective source two positive origin)
  have h := Nat.card_congr (shiftEq.trans (fibreEquiv source two positive).symm)
  exact h.trans ((Field.finSepDegree_eq_of_isAlgClosed I T E).symm.trans
    ((Field.finSepDegree_eq_finrank_of_isSeparable I T).trans degree))

end BitEllipticMultiplicationFibre

set_option linter.hashCommand false in
#print axioms BitEllipticMultiplicationFibre.card_torsion
