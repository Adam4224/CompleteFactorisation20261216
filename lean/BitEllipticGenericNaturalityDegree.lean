module

public import BitEllipticMultiplicationGeneric
public import BitEllipticConstantPoints
public import BitEllipticFrobeniusReadback
public import Batteries.Tactic.OpenPrivate
import all BitEllipticGenericDegree
import all EllipticVeluInvariance

@[expose] public section

/-! Astra 6.2. A coefficient-natural map of geometric points has
multiplicative degree on odd generic points. This includes maps of
degree zero, and identifies the function-field composition used by
the characteristic-polynomial argument. -/
noncomputable section
namespace BitEllipticGenericNaturalityDegree
open GuardedEllipticArithmetic EllipticFrobeniusGroup EllipticVeluDescent EllipticVeluAbscissa
open EllipticFrobeniusDegree EllipticShortFunctionField BitEllipticGenericDegree
open BitEllipticConstantPoints
open EllipticVeluInvariance (generic incl)
open private generic_coordinates from EllipticVeluInvariance
open private represents_rational from BitEllipticGenericDegree
open BitEllipticGenericDegree (rational_read)
open private coordinates_inj from EllipticVeluInvariance
open scoped Classical WeierstrassCurve.Affine
local instance (priority := 2000) fractionDecidableEq (R : Type*) [CommRing R] :
    DecidableEq (FractionRing R) := Classical.decEq _

set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 75000
set_option maxRecDepth 2600

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra (ZMod p) K] [IsAlgClosed K]
variable {a b : ZMod p}
local notation "A" => coefficient a K
local notation "B" => coefficient b K
local notation "T" => F A B
local notation "O" => Odd (a:=a) (b:=b) (K:=K)
local notation "GP" => Points T a b
local notation "KP" => Points K a b
local notation "pm" => EllipticVeluScalarExtension.pointMap (a:=a) (b:=b)
local notation "inc" => pm (incl (a:=a) (b:=b) (K:=K))
attribute [local instance] EllipticVeluInvariance.lowAlgebra
local instance tower : @IsScalarTower (ZMod p) K T
    (inferInstance : Algebra (ZMod p) K).toSMul (inferInstance : Algebra K T).toSMul
    (inferInstance : Algebra (ZMod p) T).toSMul := IsScalarTower.of_algebraMap_eq fun _=>rfl

variable (source : (model a b).Δ≠0) (two : (2:K)≠0)
local notation "g" => generator (K:=K) source
local notation "height" => BitEllipticGenericDegree.degree two

private theorem zero_degree_x (P : O) (u : K) (hx : pointX P.val=algebraMap K T u) :
    height P=0 := by
  by_cases zero : P.val=0
  · rw [show P=0 from Subtype.ext zero,BitEllipticGenericDegree.degree_zero]
  · have shape : embed A B (RatFunc.C u)=pointX P.val :=
      (BitEllipticPullbackDegree.embed_constant A B u).trans hx.symm
    rw [represented_degree two P _ (represents_rational zero shape)]
    simp only [BitEllipticKummerDegree.height,BitEllipticKummerDegree.ofRational,RatFunc.num_C,RatFunc.denom_C,
      Polynomial.natDegree_C,Polynomial.natDegree_one,max_self]

private theorem zero_degree_point (P : O) (Q : KP) (e : inc Q=P.val) : height P=0 := by
  have h := congrArg pointX e
  rw [x_map] at h
  exact zero_degree_x two P (pointX Q) h.symm

private theorem positive_x (P : O) (nonzero : height P≠0) (u : K) :
    pointX P.val≠algebraMap K T u :=
  fun h=>nonzero (zero_degree_x two P u h)

private def fieldAt (P : O) (nonzero : height P≠0) : T→ₐ[ZMod p]T :=
  BitEllipticRationalPointPullback.asAlgHom P.val (positive_x two P nonzero)

private theorem fieldAt_constant (P : O) (nonzero : height P≠0) (u : K) :
    fieldAt two P nonzero (algebraMap K T u)=algebraMap K T u :=
  BitEllipticRationalPointPullback.constant P.val (positive_x two P nonzero) u

private theorem fieldAt_generic (P : O) (nonzero : height P≠0) : pm (fieldAt two P nonzero) (g).val=P.val :=
  BitEllipticRationalPointPullback.generic_maps P.val (positive_x two P nonzero) source

private theorem fieldAt_degree (P : O) (nonzero : height P≠0) :
    Module.finrank (fieldAt two P nonzero).toRingHom.fieldRange T=height P := by
  obtain ⟨r,hr⟩ := rational_read two P
  have nonconstant : BitRatFuncAllDegrees.Nonconstant r := by
    intro u e
    rw [e,BitEllipticPullbackDegree.embed_constant] at hr
    exact positive_x two P nonzero u hr.symm
  have alive : P.val≠0 := by
    intro e
    apply nonzero
    rw [show P=0 from Subtype.ext e,BitEllipticGenericDegree.degree_zero]
  let f := (fieldAt two P nonzero).toRingHom
  have abscissa : f (xField (W A B))=embed A B r :=
    (BitEllipticRationalPointPullback.x P.val (positive_x two P nonzero)).trans hr.symm
  have h := BitEllipticPullbackDegree.actual f r nonconstant (fieldAt_constant two P nonzero) abscissa
  exact h.trans (represented_degree two P _ (represents_rational alive hr)).symm

private theorem same_map {f h : T→ₐ[ZMod p]T}
    (constants : ∀ u : K,f (algebraMap K T u)=h (algebraMap K T u))
    (e : pm f (g).val=pm h (g).val) : f=h := by
  have ex := congrArg pointX e
  have ey := congrArg pointY e
  have gx : pointX (g).val=xField (W A B) := congrArg xCoord (generic_coordinates (K:=K) source)
  have gy : pointY (g).val=yField (W A B) := congrArg yCoord (generic_coordinates (K:=K) source)
  rw [x_map,x_map,gx] at ex
  rw [y_map,y_map,gy] at ey
  exact AlgHom.coe_ringHom_injective (ring_ext constants ex ey)

/-- Naturality under the actual coefficient-preserving pullbacks
implies exact multiplication of degree. -/
theorem multiplicative (u : GP→+GP) (u₀ : KP→+KP) (U : O→+O)
    (represents : ∀ P : O,(U P).val=u P.val)
    (base : ∀ Q : KP,u (inc Q)=inc (u₀ Q))
    (natural : ∀ f : T→ₐ[ZMod p]T,
      (∀ c : K,f (algebraMap K T c)=algebraMap K T c)→∀ P : GP,pm f (u P)=u (pm f P))
    (P : O) : height (U P)=height (U g)*height P := by
  by_cases dP : height P=0
  · obtain ⟨Q,hQ⟩ := degree_zero_constant source two P dP
    have e : inc (u₀ Q)=(U P).val := by rw [←base, hQ,represents]
    rw [zero_degree_point two (U P) (u₀ Q) e,dP,mul_zero]
  · let f := fieldAt two P dP
    have pEq : pm f (g).val=P.val := fieldAt_generic source two P dP
    have preserves (c : K) : f (algebraMap K T c)=algebraMap K T c :=
      fieldAt_constant two P dP c
    have toP : pm f (U g).val=(U P).val := by
      rw [represents,natural f preserves,pEq,represents]
    by_cases dG : height (U g)=0
    · obtain ⟨Q,hQ⟩ := degree_zero_constant source two (U g) dG
      have const : pm f (inc Q)=inc Q := by
        apply coordinates_inj
        change coordinates (pm f (inc Q))=coordinates (inc Q)
        rw [EllipticVeluScalarExtension.coordinates_map,EllipticVeluScalarExtension.coordinates_map]
        cases coordinates Q with
        | infinity => rfl
        | affine x y =>
          change RawPoint.affine (f (algebraMap K T x)) (f (algebraMap K T y))=
            RawPoint.affine (algebraMap K T x) (algebraMap K T y)
          rw [preserves,preserves]
      have e : inc Q=(U P).val := const.symm.trans ((congrArg (pm f) hQ).trans toP)
      rw [zero_degree_point two (U P) Q e,dG,zero_mul]
    · have live : height (U P)≠0 := by
        intro h
        obtain ⟨Q,hQ⟩ := degree_zero_constant source two (U P) h
        have x := congrArg pointX (toP.trans hQ.symm)
        rw [x_map,x_map] at x
        change f (pointX (U g).val)=algebraMap K T (pointX Q) at x
        rw [←preserves] at x
        exact positive_x two (U g) dG (pointX Q) (f.injective x)
      let h := fieldAt two (U g) dG
      let j := fieldAt two (U P) live
      have jf : j=f.comp h := by
        apply same_map source
        · intro c
          change j (algebraMap K T c)=f (h (algebraMap K T c))
          rw [fieldAt_constant two (U P) live,fieldAt_constant two (U g) dG,preserves]
        · have compose : pm (f.comp h) (g).val=pm f (pm h (g).val) := by
            cases (g).val <;> rfl
          rw [compose,fieldAt_generic source two (U g) dG,toP]
          exact fieldAt_generic source two (U P) live
      have eq := BitEllipticPullbackDegree.degree_comp f.toRingHom h.toRingHom
      change Module.finrank (f.comp h).toRingHom.fieldRange T=
        Module.finrank h.toRingHom.fieldRange T*Module.finrank f.toRingHom.fieldRange T at eq
      rw [←jf,fieldAt_degree two (U P) live,fieldAt_degree two (U g) dG,fieldAt_degree two P dP] at eq
      exact eq

end BitEllipticGenericNaturalityDegree

set_option linter.hashCommand false in
#print axioms BitEllipticGenericNaturalityDegree.multiplicative
