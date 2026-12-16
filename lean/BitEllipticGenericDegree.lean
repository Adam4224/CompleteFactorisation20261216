module

public import BitEllipticKummerSecant
public import BitVeluChordInfinity
public import EllipticVeluInvariance
public import Batteries.Tactic.OpenPrivate
import all BitVeluChordInfinity
import all EllipticShortFunctionField
import all EllipticVeluInvariance
import all EllipticVeluOrdinate
import all EllipticVeluPolynomial

@[expose] public section

/-! Astra 6.2. Degree on the actual odd generic points of a short
elliptic curve. These include the generator and its inseparable
Frobenius images, and are closed under the native group operations. -/
noncomputable section
namespace BitEllipticGenericDegree
open Polynomial GuardedEllipticArithmetic EllipticFrobeniusGroup EllipticVeluDescent
open EllipticVeluAbscissa EllipticFrobeniusDegree EllipticCoordinateIsomorphism EllipticShortFunctionField
open BitEllipticKummerDegree BitEllipticKummerSecant BitVeluInfinityOrder
open WeierstrassCurve.Affine
open private generic_coordinates generic_nonzero generic_eval from EllipticVeluInvariance
open EllipticVeluInvariance (generic incl)
open private source_equation from BitVeluChordInfinity
open private polyInjective coordPullback_base from EllipticShortFunctionField
open EllipticFrobeniusGroup (smooth_ext)
open private source_simple from EllipticVeluPolynomial
open private equation_of_point from EllipticVeluOrdinate
open scoped Classical Polynomial WeierstrassCurve.Affine
set_option maxHeartbeats 13500000
set_option maxRecDepth 20000

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra (ZMod p) K] [IsAlgClosed K]
variable {a b : ZMod p}
local notation "A" => coefficient a K
local notation "B" => coefficient b K
local notation "T" => F A B
local notation "X₀" => xField (W A B)
local notation "Y₀" => yField (W A B)
local notation "ground" => algebraMap K T
local notation "polys" => polyMap A B
local notation "rational" => embed A B

attribute [local instance] EllipticVeluInvariance.lowAlgebra

local instance (priority := 2000) fractionDecidableEq (R : Type*) [CommRing R] :
    DecidableEq (FractionRing R) := Classical.decEq _

theorem pointMap_injective {L M : Type*} [Field L] [Field M] [Algebra (ZMod p) L]
    [Algebra (ZMod p) M] (f : L→ₐ[ZMod p]M) :
    Function.Injective (EllipticVeluScalarExtension.pointMap (a:=a) (b:=b) f) :=
  Point.map_injective (W':=(model a b).toAffine) f

private theorem source_eval (P : K[X]) : eval₂RingHom ground X₀ P=polys P := by
  rw [coe_eval₂RingHom,eval₂_eq_eval_map]
  exact generic_eval P

theorem source_inj : Function.Injective (eval₂RingHom ground X₀) := by
  intro P Q e
  rw [source_eval,source_eval] at e
  exact polyInjective A B e

theorem neg_equation : (-Y₀)^2=X₀^3+ground A*X₀+ground B := by
  rw [neg_sq,source_equation]

def conjugateRing : T→+*T :=
  pointPullback A B ground X₀ (-Y₀) source_inj neg_equation

theorem conjugate_const (c : K) : conjugateRing (ground c)=ground c := by
  have hc : constantField (W A B) c=ground c :=
    (IsScalarTower.algebraMap_apply K (W A B).CoordinateRing T c).symm
  rw [←hc]
  exact pointPullback_constant A B ground X₀ (-Y₀) source_inj neg_equation c

private theorem conjugate_x : conjugateRing X₀=X₀ :=
  pointPullback_x A B ground X₀ (-Y₀) source_inj neg_equation

private theorem conjugate_y : conjugateRing Y₀= -Y₀ :=
  pointPullback_y A B ground X₀ (-Y₀) source_inj neg_equation

private theorem conjugate_poly (P : K[X]) : conjugateRing (polys P)=polys P := by
  unfold conjugateRing pointPullback
  change IsFractionRing.lift _ (algebraMap (W A B).CoordinateRing T (base (W A B) P))=_
  rw [IsFractionRing.lift_algebraMap,coordPullback_base]
  exact source_eval P

private theorem conjugate_rational (r : RatFunc K) : conjugateRing (rational r)=rational r := by
  rw [←RatFunc.num_div_denom r]
  simp only [map_div₀,embed_polynomial,conjugate_poly]

def conjugate : T→ₐ[ZMod p]T := ⟨conjugateRing,fun c=>conjugate_const (coefficient c K)⟩

def conjugatePoint : Points T a b→+Points T a b := EllipticVeluScalarExtension.pointMap conjugate

private theorem read_x (P : Points T a b) : pointX (conjugatePoint P)=conjugateRing (pointX P) := by
  change xCoord (coordinates (EllipticVeluScalarExtension.pointMap conjugate P))=_
  rw [EllipticVeluScalarExtension.coordinates_map]
  cases P with
  | zero => exact (map_zero _).symm
  | some => rfl

private theorem read_y (P : Points T a b) : pointY (conjugatePoint P)=conjugateRing (pointY P) := by
  change yCoord (coordinates (EllipticVeluScalarExtension.pointMap conjugate P))=_
  rw [EllipticVeluScalarExtension.coordinates_map]
  cases P with
  | zero => exact (map_zero _).symm
  | some => rfl

def oddPoints : AddSubgroup (Points T a b) where
  carrier := {P | conjugatePoint P= -P}
  zero_mem' := by change conjugatePoint 0= -(0:Points T a b); rw [map_zero,neg_zero]
  add_mem' := by
    intro P Q hp hq
    change conjugatePoint P= -P at hp
    change conjugatePoint Q= -Q at hq
    change conjugatePoint (P+Q)= -(P+Q)
    rw [map_add,hp,hq,neg_add]
  neg_mem' := by
    intro P hp
    change conjugatePoint P= -P at hp
    change conjugatePoint (-P)= -(-P)
    rw [map_neg,hp]

abbrev Odd := oddPoints (a:=a) (b:=b) (K:=K)
local notation "O" => Odd (a:=a) (b:=b) (K:=K)

private theorem point_ext {P Q : Points T a b} (p0 : P≠0) (q0 : Q≠0)
    (x : pointX P=pointX Q) (y : pointY P=pointY Q) : P=Q := by
  cases P with
  | zero => exact (p0 rfl).elim
  | some =>
    cases Q with
    | zero => exact (q0 rfl).elim
    | some => rw [Point.some.injEq]; exact ⟨x,y⟩

theorem generic_mem (source : (model a b).Δ≠0) : generic (K:=K) source∈O := by
  have nz := generic_nonzero (K:=K) source
  have px : pointX (generic (K:=K) source)=X₀ := congrArg xCoord (generic_coordinates (K:=K) source)
  have py : pointY (generic (K:=K) source)=Y₀ := congrArg yCoord (generic_coordinates (K:=K) source)
  change conjugatePoint (generic (K:=K) source)= -(generic (K:=K) source)
  have nonzero : conjugatePoint (generic (K:=K) source)≠0 := by
    intro e
    apply nz
    have same : conjugatePoint (generic (K:=K) source)=conjugatePoint 0 :=
      e.trans (map_zero conjugatePoint).symm
    have injective : Function.Injective (conjugatePoint (K:=K) (a:=a) (b:=b)) :=
      pointMap_injective (L:=T) (M:=T) (a:=a) (b:=b) (conjugate (K:=K) (a:=a) (b:=b))
    exact injective same
  apply point_ext nonzero (neg_ne_zero.mpr nz)
  · rw [read_x,x_neg,px,conjugate_x]
  · rw [read_y,y_neg,py,conjugate_y]

def generator (source : (model a b).Δ≠0) : O := ⟨generic (K:=K) source,generic_mem source⟩

private theorem fixed_is_rational (two : (2:K)≠0) {z : T} (fixed : conjugateRing z=z) :
    ∃ r : RatFunc K,rational r=z := by
  obtain ⟨r,s,shape⟩ := rational_pair A B z
  have eq := fixed
  rw [shape,map_add,map_mul,conjugate_rational,conjugate_rational,conjugate_y] at eq
  have product : (2:T)*Y₀*rational s=0 := by linear_combination -eq
  have twoT : (2:T)≠0 := fun e=>two ((algebraMap K T).injective (by simpa only [map_ofNat,map_zero] using e))
  have y0 : Y₀≠0 := fun e=>EllipticAffinePoleShape.y_nonzero (W A B)
    ((IsFractionRing.injective (W A B).CoordinateRing T) (e.trans (map_zero _).symm))
  have zero := (mul_eq_zero.mp product).resolve_left (mul_ne_zero twoT y0)
  exact ⟨r,by rw [shape,zero,mul_zero,add_zero]⟩

theorem rational_read (two : (2:K)≠0) (P : O) : ∃ r : RatFunc K,rational r=pointX P.val := by
  apply fixed_is_rational two
  have e := congrArg pointX P.property
  rw [read_x,x_neg] at e
  exact e

def abscissa (two : (2:K)≠0) (P : O) : Abscissa K :=
  if P.val=0 then infinity else ofRational (rational_read two P).choose

def degree (two : (2:K)≠0) (P : O) : ℕ := height (abscissa two P)

private theorem represents_rational {P : Points T a b} (nz : P≠0) {r : RatFunc K}
    (shape : rational r=pointX P) : Represents polys P (ofRational r) := by
  rw [Represents,if_neg nz]
  have denom : polys r.denom≠0 := fun e=>r.denom_ne_zero (polyInjective A B (e.trans (map_zero _).symm))
  refine ⟨denom,?_⟩
  rw [←RatFunc.num_div_denom r,map_div₀,embed_polynomial,embed_polynomial] at shape
  exact ((eq_div_iff denom).mp shape.symm).symm

theorem represents (two : (2:K)≠0) (P : O) : Represents polys P.val (abscissa two P) := by
  by_cases zero : P.val=0
  · rw [abscissa,if_pos zero,Represents,if_pos zero]
    exact map_zero _
  · rw [abscissa,if_neg zero]
    exact represents_rational zero (rational_read two P).choose_spec

theorem represented_degree (two : (2:K)≠0) (P : O) (R : Abscissa K) (hr : Represents polys P.val R) :
    degree two P=height R := by
  apply same_abscissa_height
  apply polyInjective A B
  rw [map_mul,map_mul]
  have hp := represents two P
  by_cases zero : P.val=0
  · rw [Represents,if_pos zero] at hr hp
    rw [hr,hp,mul_zero,mul_zero]
  · rw [Represents,if_neg zero] at hr hp
    rw [hr.2,hp.2]
    ring

theorem degree_zero (two : (2:K)≠0) : degree (a:=a) (b:=b) two 0=0 := by
  unfold degree abscissa
  rw [if_pos (show ((0:O).val:Points T a b)=0 from rfl)]
  simp only [height,infinity,natDegree_one,natDegree_zero,max_self]

theorem degree_generator (source : (model a b).Δ≠0) (two : (2:K)≠0) : degree two (generator source)=1 := by
  have shape : rational (RatFunc.X:RatFunc K)=pointX (generator (K:=K) source).val :=
    (BitVeluChordInfinity.rational_x (a:=a) (b:=b) (K:=K)).trans
      (congrArg xCoord (generic_coordinates (K:=K) source)).symm
  rw [represented_degree two _ _ (represents_rational (generic_nonzero source) shape)]
  norm_num [height,ofRational,RatFunc.num_X,RatFunc.denom_X,natDegree_X,natDegree_one]

theorem degree_parallelogram (source : (model a b).Δ≠0) (two : (2:K)≠0) (P Q : O) :
    degree two (P+Q)+degree two (P-Q)=2*(degree two P+degree two Q) := by
  have twoT : (2:T)≠0 := fun e=>two ((algebraMap K T).injective (by simpa only [map_ofNat,map_zero] using e))
  have src : (model A B).Δ≠0 := by
    rw [←baseChangedModel]
    exact smooth_ext K a b source
  have coeff (c : ZMod p) : polys (C (coefficient c K))=coefficient c T := by
    rw [←embed_polynomial]
    exact BitVeluChordInfinity.rational_const (coefficient c K)
  exact parallelogram polys (polyInjective A B) coeff two twoT
    (fun _ eq=>source_simple src eq)
    (represents two P) (represents two Q) (represents two (P+Q)) (represents two (P-Q))

theorem map_frobenius {L M : Type*} [Field L] [Field M] [Algebra (ZMod p) L] [Algebra (ZMod p) M]
    (u : L→ₐ[ZMod p]M) (P : Points L a b) :
    EllipticVeluScalarExtension.pointMap u (frob L a b P)=
      frob M a b (EllipticVeluScalarExtension.pointMap u P) := by
  change Point.map (W':=(model a b).toAffine) u
    (Point.map (W':=(model a b).toAffine) (power L) P)=
    Point.map (W':=(model a b).toAffine) (power M)
      (Point.map (W':=(model a b).toAffine) u P)
  rw [Point.map_map,Point.map_map]
  apply congrArg (fun f : L→ₐ[ZMod p]M=>Point.map (W':=(model a b).toAffine) f P)
  apply AlgHom.ext
  intro z
  exact map_pow u z p

def frobenius : O→+O where
  toFun P := ⟨frob T a b P.val,by
    change conjugatePoint (frob T a b P.val)= -(frob T a b P.val)
    rw [conjugatePoint,map_frobenius]
    change frob T a b (conjugatePoint P.val)= -(frob T a b P.val)
    rw [show conjugatePoint P.val= -P.val from P.property,map_neg]⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' P Q := Subtype.ext (map_add _ P.val Q.val)

private theorem frobenius_injective : Function.Injective (frob T a b) :=
  pointMap_injective (power T)

theorem abscissa_frobenius (P : Points T a b) : pointX (frob T a b P)=(pointX P)^p := by
  change xCoord (coordinates (frob T a b P))=_
  rw [frobCoordinates]
  cases P with
  | zero => exact (zero_pow (Fact.out : p.Prime).ne_zero).symm
  | some => rfl

private def power_pair (n : ℕ) (R : Abscissa K) : Abscissa K where
  num := R.num^n
  den := R.den^n
  primitive z h := by
    simp only [eval_pow] at h
    exact R.primitive z ⟨eq_zero_of_pow_eq_zero h.1,eq_zero_of_pow_eq_zero h.2⟩

theorem degree_frobenius (two : (2:K)≠0) (P : O) : degree two (frobenius P)=p*degree two P := by
  let R := abscissa two P
  have rel := represents two P
  have relPower : Represents polys (frobenius P).val (power_pair p R) := by
    change Represents polys (frob T a b P.val) (power_pair p R)
    by_cases zero : P.val=0
    · rw [Represents,if_pos zero] at rel
      rw [Represents,if_pos ((congrArg (frob T a b) zero).trans (map_zero _))]
      change polys (R.den^p)=0
      rw [map_pow,rel,zero_pow (Fact.out : p.Prime).ne_zero]
    · have nz : frob T a b P.val≠0 := fun e=>zero (frobenius_injective (e.trans (map_zero _).symm))
      rw [Represents,if_neg zero] at rel
      rw [Represents,if_neg nz]
      change polys (R.den^p)≠0 ∧ polys (R.num^p)=pointX (frob T a b P.val)*polys (R.den^p)
      simp only [map_pow,abscissa_frobenius]
      exact ⟨pow_ne_zero _ rel.1,by rw [rel.2,mul_pow]⟩
  rw [represented_degree two _ _ relPower]
  simp only [height,power_pair,natDegree_pow,max_mul_mul_left,degree,R]

/-- Degree zero means that the generic point in question is the image
of a literal constant point on the original curve. -/
theorem degree_zero_constant (source : (model a b).Δ≠0) (two : (2:K)≠0) (P : O)
    (deg : degree two P=0) :
    ∃ Q : Points K a b,EllipticVeluScalarExtension.pointMap (incl (a:=a) (b:=b) (K:=K)) Q=P.val := by
  by_cases zero : P.val=0
  · exact ⟨0,(map_zero _).trans zero.symm⟩
  let R := abscissa two P
  have rel := represents two P
  rw [Represents,if_neg zero] at rel
  have ndeg : R.num.natDegree=0 := Nat.eq_zero_of_le_zero ((le_max_left _ R.den.natDegree).trans_eq deg)
  have ddeg : R.den.natDegree=0 := Nat.eq_zero_of_le_zero ((le_max_right R.num.natDegree _).trans_eq deg)
  let u := R.num.coeff 0
  let v := R.den.coeff 0
  have x_eq : polys R.num=ground u := by
    rw [eq_C_of_natDegree_eq_zero ndeg]
    exact BitVeluChordPullback.field_constant u
  have d_eq : polys R.den=ground v := by
    rw [eq_C_of_natDegree_eq_zero ddeg]
    exact BitVeluChordPullback.field_constant v
  rw [x_eq,d_eq] at rel
  let x := u/v
  have xshape : pointX P.val=ground x := by
    change pointX P.val=ground (u/v)
    rw [map_div₀]
    exact (eq_div_iff rel.1).mpr rel.2.symm
  have c := equation_of_point zero
  change (pointY P.val)^2=(pointX P.val)^3+ground A*(pointX P.val)+ground B at c
  rw [xshape,←map_pow,←map_mul,←map_add,←map_add] at c
  obtain ⟨y,root⟩ := IsAlgClosed.exists_pow_nat_eq (x^3+A*x+B) (by decide : 0<2)
  have square : (pointY P.val)^2=(ground y)^2 := by rw [←map_pow,root,c]
  obtain ⟨z,zshape,zroot⟩ : ∃ z : K,pointY P.val=ground z ∧ z^2=x^3+A*x+B := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp square with pos|neg
    · exact ⟨y,pos,root⟩
    · exact ⟨-y,by rwa [map_neg],by rwa [neg_sq]⟩
  have srcEq : (baseChanged K a b).toAffine.Equation x z := by
    rw [baseChangedModel]
    rw [equation_iff]
    simpa only [model, WeierstrassCurve.toAffine, zero_mul, add_zero, zero_add] using zroot
  let Q : Points K a b := Point.some x z
    (((baseChanged K a b).toAffine.equation_iff_nonsingular_of_Δ_ne_zero
      (smooth_ext K a b source)).mp srcEq)
  have q0 : Q≠0 := by
    change Point.some x z _≠(0:Points K a b)
    intro e
    cases e
  refine ⟨Q,point_ext (fun e=>q0 ((pointMap_injective incl) (e.trans (map_zero _).symm))) zero ?_ ?_⟩
  · exact xshape.symm
  · exact zshape.symm

end BitEllipticGenericDegree

set_option linter.hashCommand false in
#print axioms BitEllipticGenericDegree.degree_parallelogram
