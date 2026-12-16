module

public import BitEllipticMultiplicationGeneric
public import BitEllipticFrobeniusReadback
public import BitEllipticConstantPoints
public import Batteries.Tactic.OpenPrivate
import all BitEllipticFrobeniusReadback
import all EllipticVeluInvariance

@[expose] public section

/-! Astra 6.2. Positive multiplication on actual geometric points
is onto. Choose preimages over the closure of the generic field,
subtract to cancel the generic point, and descend the resulting
constant multiple back to the original coefficient field. -/
noncomputable section
namespace BitEllipticMultiplicationOnto
open GuardedEllipticArithmetic EllipticFrobeniusGroup EllipticVeluDescent EllipticVeluAbscissa
open EllipticShortFunctionField BitEllipticConstantPoints
open EllipticVeluInvariance (generic incl)
open private translation translated_generic translation_constants from BitEllipticFrobeniusReadback
open scoped Classical WeierstrassCurve.Affine
local instance (priority := 2000) fractionDecidableEq (R : Type*) [CommRing R] :
    DecidableEq (FractionRing R) := Classical.decEq _

set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 4100

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra (ZMod p) K] [IsAlgClosed K]
variable {a b : ZMod p}
local notation "A" => coefficient a K
local notation "B" => coefficient b K
local notation "T" => F A B
local notation "E" => AlgebraicClosure T
attribute [local instance] EllipticVeluInvariance.lowAlgebra
local instance extensionK : Algebra K E := ((algebraMap T E).comp (algebraMap K T)).toAlgebra
local instance extensionPrime : Algebra (ZMod p) E :=
  ((algebraMap T E).comp (algebraMap (ZMod p) T)).toAlgebra
local instance towerConst : @IsScalarTower (ZMod p) K E
    (inferInstance : Algebra (ZMod p) K).toSMul (inferInstance : Algebra K E).toSMul
    (inferInstance : Algebra (ZMod p) E).toSMul := IsScalarTower.of_algebraMap_eq fun _=>rfl
local instance towerPrime : @IsScalarTower (ZMod p) T E
    (inferInstance : Algebra (ZMod p) T).toSMul (inferInstance : Algebra T E).toSMul
    (inferInstance : Algebra (ZMod p) E).toSMul := IsScalarTower.of_algebraMap_eq fun _=>rfl
local notation "j" => IsScalarTower.toAlgHom (ZMod p) T E
local notation "inc" => inclusion (K:=K) (L:=E) (a:=a) (b:=b)
local notation "pm" => EllipticVeluScalarExtension.pointMap (a:=a) (b:=b)

variable (source : (model a b).Δ≠0) (two : (2:K)≠0) {n : ℕ} (positive : 0<n)
local notation "g" => generic (K:=K) source
local notation "γ" => pm j g
local notation "f" => BitEllipticMultiplicationGeneric.pullback (K:=K) (a:=a) (b:=b) source two positive
local notation "I" => RingHom.fieldRange (AlgHom.toRingHom f)

private theorem comp (i : T→ₐ[ZMod p]E) (k : T→ₐ[ZMod p]T) (P : Points T a b) :
    pm (i.comp k) P=pm i (pm k P) := by
  cases P <;> rfl

private theorem translate_points (Q : Points K a b) :
    pm j (pm (translation source Q) g)=γ+inc Q := by
  rw [translated_generic,map_add]
  congr 1
  change pm j (pm (incl (p:=p) (K:=K) (a:=a) (b:=b)) Q)=inc Q
  cases Q <;> rfl

include source two positive in
private theorem generic_preimage (Q : Points K a b) :
    ∃ P : Points E a b,n • P=γ+inc Q := by
  let τ := translation source Q
  let J := BitEllipticPullbackDegree.rangeEquiv (f).toRingHom
  let z : I→+*E := (algebraMap T E).comp (τ.toRingHom.comp J.symm.toRingHom)
  letI : Algebra I E := z.toAlgebra
  have deg := BitEllipticMultiplicationGeneric.degree source two positive
  letI : FiniteDimensional I T := FiniteDimensional.of_finrank_pos (by rw [deg]; positivity)
  let v : T→ₐ[I]E := IsAlgClosed.lift
  have restrict (x : T) : v (f x)=j (τ x) := by
    have e := v.commutes (J x)
    change v (f x)=algebraMap T E (τ (J.symm (J x))) at e
    rwa [RingEquiv.symm_apply_apply] at e
  have keeps (x : K) : v (algebraMap K T x)=algebraMap K E x := by
    have e := restrict (algebraMap K T x)
    rw [BitEllipticMultiplicationGeneric.constants] at e
    have h : τ (algebraMap K T x)=algebraMap K T x :=
      (EllipticShortTranslations.translation A B _ _).commutes x
    exact e.trans (congrArg j h)
  let w : T→ₐ[ZMod p]E := ⟨v.toRingHom,fun c=>keeps (coefficient c K)⟩
  refine ⟨pm w g,?_⟩
  have h : w.comp f=(j).comp τ := AlgHom.ext restrict
  calc
    n • pm w g = pm w (n • g) := (map_nsmul _ _ _).symm
    _ = pm w (pm f g) := congrArg (pm w) (BitEllipticMultiplicationGeneric.on_generic source two positive).symm
    _ = pm (w.comp f) g := (comp w f g).symm
    _ = pm ((j).comp τ) g := by rw [h]
    _ = γ+inc Q := (comp j τ g).trans (translate_points source Q)

include source two positive in
private theorem constant_multiple {P : Points E a b} (Q : Points K a b) (equal : n • P=inc Q) :
    ∃ R : Points K a b,inc R=P := by
  by_cases constant : ∃ c : K,pointX P=algebraMap K E c
  · obtain ⟨c,h⟩ := constant
    exact from_x source c h
  · have trans (c : K) : pointX P≠algebraMap K E c := fun h=>constant ⟨c,h⟩
    let e := BitEllipticRationalPointPullback.asAlgHom P trans
    have evaluates : pm e g=P := BitEllipticRationalPointPullback.generic_maps P trans source
    have eq : pm e (n • g)=inc Q := by rw [map_nsmul,evaluates,equal]
    have read := congrArg pointX eq
    rw [x_map,x_map] at read
    have k : e (algebraMap K T (pointX Q))=algebraMap K E (pointX Q) :=
      BitEllipticRationalPointPullback.constant P trans (pointX Q)
    change e (pointX (n • g))=algebraMap K E (pointX Q) at read
    rw [←k] at read
    exact (BitEllipticMultiplicationGeneric.multiple_nonconstant source two positive (pointX Q)
      (e.injective read)).elim

include source two positive in
theorem onto : Function.Surjective (fun P : Points K a b=>n • P) := by
  intro Q
  obtain ⟨P,hP⟩ := generic_preimage source two positive Q
  obtain ⟨R,hR⟩ := generic_preimage source two positive (0:Points K a b)
  rw [map_zero,add_zero] at hR
  have delta : n • (P-R)=inc Q := by rw [nsmul_sub,hP,hR,add_sub_cancel_left]
  obtain ⟨S,hS⟩ := constant_multiple source two positive Q delta
  refine ⟨S,?_⟩
  change n • S=Q
  apply BitEllipticGenericDegree.pointMap_injective (a:=a) (b:=b) (ringInclusion (K:=K) (L:=E))
  change inc (n • S)=inc Q
  rw [map_nsmul,hS,delta]

end BitEllipticMultiplicationOnto

set_option linter.hashCommand false in
#print axioms BitEllipticMultiplicationOnto.onto
