module

public import BitEllipticFrobeniusMinusDegree
public import BitEllipticConstantPoints
public import Batteries.Tactic.OpenPrivate
import all EllipticVeluInvariance

@[expose] public section

/-! Astra 6.2. A finite subgroup annihilated by Frobenius minus a
scalar has size at most the degree of that actual function-field map.
The map lands in the fixed field of the subgroup's free translations. -/
noncomputable section
namespace BitEllipticFrobeniusMinusKernel
open GuardedEllipticArithmetic EllipticVeluDescent EllipticFrobeniusGroup EllipticVeluAbscissa
open EllipticShortFunctionField EllipticFrobeniusDegree EllipticVeluFixedField
open BitEllipticFrobeniusMinusDegree BitEllipticConstantPoints
open EllipticVeluInvariance (generic incl)
open private generic_coordinates move move_generic scalarAction from EllipticVeluInvariance
open scoped Classical WeierstrassCurve.Affine
local instance (priority := 2000) fractionDecidableEq (R : Type*) [CommRing R] :
    DecidableEq (FractionRing R) := Classical.decEq _
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 2600

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra (ZMod p) K] [IsAlgClosed K]
variable {a b : ZMod p}
local notation "A" => coefficient a K
local notation "B" => coefficient b K
local notation "T" => F A B
local notation "t" => BitEllipticFrobeniusMinusDegree.traceAt (p:=p) a b
attribute [local instance] EllipticVeluInvariance.lowAlgebra

variable (source : (model a b).Δ≠0) (two : (2:K)≠0) (p3 : 3<p) (r : ℤ)
variable (positive : 0 < r^2 - BitEllipticFrobeniusMinusDegree.traceAt (p:=p) a b * r + (p:ℤ))
variable (G : AddSubgroup (Points K a b)) [Finite G]
variable (kills : ∀ q : G, frob K a b q.val=r • q.val)
local notation "f" => BitEllipticFrobeniusMinusDegree.pullback (K:=K) (a:=a) (b:=b) source two p3 r positive
local notation "g" => generic (K:=K) source
local notation "inc" => (incl (K:=K) (a:=a) (b:=b))
local notation "difference" => (frob T a b g-r • g)

private abbrev endo : T→+*T := (f).toRingHom

include kills in
private theorem fixed_generic (q : G) :
    move G source q difference=difference := by
  change EllipticVeluScalarExtension.pointMap (a:=a) (b:=b) (scalarAction G source q) difference=difference
  rw [map_sub,map_zsmul,BitEllipticGenericDegree.map_frobenius]
  have translated := move_generic G source q
  change EllipticVeluScalarExtension.pointMap (a:=a) (b:=b) (scalarAction G source q) g=
    g+EllipticVeluScalarExtension.pointMap (a:=a) (b:=b) inc q.val at translated
  rw [translated,map_add,zsmul_add,←BitEllipticGenericDegree.map_frobenius,
    kills q,map_zsmul]
  abel

include kills in
private theorem fixed_coordinates (q : G) :
    (action G source q).toAlgHom.toRingHom.comp (endo source two p3 r positive)=endo source two p3 r positive := by
  refine EllipticShortFunctionField.ext_xy A B ?_ ?_ ?_
  · intro c
    have ground : constantField (W A B) c=algebraMap K T c :=
      (IsScalarTower.algebraMap_apply K (W A B).CoordinateRing T c).symm
    rw [ground]
    change action G source q (f (algebraMap K T c))=f (algebraMap K T c)
    rw [constants source two p3 r positive]
    exact (action G source q).commutes c
  · have e := congrArg pointX (fixed_generic source r G kills q)
    change pointX (EllipticVeluScalarExtension.pointMap (a:=a) (b:=b) (scalarAction G source q) difference)=pointX difference at e
    rw [x_map] at e
    have coords := congrArg pointX (on_generic source two p3 r positive)
    rw [x_map] at coords
    have x : pointX g=xField (W A B) := congrArg xCoord (generic_coordinates (K:=K) source)
    rw [x] at coords
    change action G source q (f (xField (W A B)))=f (xField (W A B))
    rw [coords]
    exact e
  · have e := congrArg pointY (fixed_generic source r G kills q)
    change pointY (EllipticVeluScalarExtension.pointMap (a:=a) (b:=b) (scalarAction G source q) difference)=pointY difference at e
    rw [y_map] at e
    have coords := congrArg pointY (on_generic source two p3 r positive)
    rw [y_map] at coords
    have y : pointY g=yField (W A B) := congrArg yCoord (generic_coordinates (K:=K) source)
    rw [y] at coords
    change action G source q (f (yField (W A B)))=f (yField (W A B))
    rw [coords]
    exact e

include source two p3 positive kills in
theorem bound : (Nat.card G:ℤ)≤r^2-t*r+(p:ℤ) := by
  let I := (endo source two p3 r positive).fieldRange
  let J := (EllipticVeluFunctionField.pullback G source two).fieldRange
  have sub : I≤J := by
    letI := translations G source
    change I≤(EllipticVeluFunctionField.pullback G source two).fieldRange
    rw [←EllipticVeluInvariance.invariant_field G source two]
    intro y h
    obtain ⟨z,rfl⟩ := RingHom.mem_fieldRange.mp h
    change ∀ q : Multiplicative G,action G source (Multiplicative.toAdd q) (f z)=f z
    intro q
    exact DFunLike.congr_fun (fixed_coordinates source two p3 r positive G kills (Multiplicative.toAdd q)) z
  let S : IntermediateField I T := J.toIntermediateField (fun x=>sub x.property)

  have d : (Module.finrank I T:ℤ)=r^2-t*r+(p:ℤ) :=
    fieldDegree source two p3 r positive
  letI : FiniteDimensional I T := FiniteDimensional.of_finrank_pos (by
    have q : 0<(Module.finrank I T:ℤ) := d.symm ▸ positive
    exact_mod_cast q)
  letI : FiniteDimensional I S := FiniteDimensional.left I S T
  have eq : Module.finrank S T=Nat.card G :=
    EllipticVeluFunctionField.degree G source two
  have tower := Module.finrank_mul_finrank I S T
  have positiveDegree : 0<Module.finrank I S := Module.finrank_pos
  have boundNat : Nat.card G≤Module.finrank I T := by
    calc
      _ = Module.finrank S T := eq.symm
      _ ≤ Module.finrank I S*Module.finrank S T :=
        Nat.le_mul_of_pos_left _ positiveDegree
      _ = _ := tower
  exact (Int.ofNat_le.mpr boundNat).trans_eq d

end BitEllipticFrobeniusMinusKernel

set_option linter.hashCommand false in
#print axioms BitEllipticFrobeniusMinusKernel.bound
