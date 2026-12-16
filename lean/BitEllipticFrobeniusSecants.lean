module

public import BitEllipticGenericDegree
public import EllipticFrobeniusSecantDegree
public import Batteries.Tactic.OpenPrivate
import all BitEllipticKummerSecant
import all BitVeluChordLocal
import all EllipticShortFunctionField
import all EllipticVeluInvariance

@[expose] public section

/-! Astra 6.2. Both literal Frobenius secants have positive abscissa
degree at infinity. The exact finite point count identifies the
degree of the difference on the same generic-point group. -/
noncomputable section
namespace BitEllipticFrobeniusSecants
open Polynomial GuardedEllipticArithmetic EllipticFrobeniusGroup EllipticVeluDescent
open EllipticVeluAbscissa EllipticCoordinateIsomorphism EllipticShortFunctionField
open EllipticFrobeniusDegree BitEllipticKummerDegree BitEllipticKummerSecant BitEllipticGenericDegree
open scoped Classical Polynomial WeierstrassCurve.Affine

local instance (priority := 2000) fractionDecidableEq (R : Type*) [CommRing R] :
    DecidableEq (FractionRing R) := Classical.decEq _
open private generic_coordinates generic_nonzero from EllipticVeluInvariance
open EllipticVeluInvariance (generic)
open private affine_sum_x from BitVeluChordLocal
open private nonzero_add from BitEllipticKummerSecant
open private polyInjective from EllipticShortFunctionField
set_option maxHeartbeats 13500000
set_option maxRecDepth 20000

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra (ZMod p) K] [IsAlgClosed K]
variable {a b : ZMod p}
local notation "A" => coefficient a K
local notation "B" => coefficient b K
local notation "T" => F A B
local notation "X₀" => xField (W A B)
local notation "Y₀" => yField (W A B)
local notation "polys" => polyMap A B
local notation "ground" => algebraMap K T
local notation "rat" => embed A B
local notation "ι" => algebraMap (ZMod p) K

attribute [local instance] EllipticVeluInvariance.lowAlgebra

def gap : K[X] := X^p-X
def den : K[X] := (gap (p:=p) (K:=K))^2
def minusNumerator : K[X] :=
  cubic A B*((cubic A B)^((p-1)/2)+1)^2-(X^p+X)*den (p:=p) (K:=K)
def plusNumerator : K[X] :=
  cubic A B*((cubic A B)^((p-1)/2)-1)^2-(X^p+X)*den (p:=p) (K:=K)

private theorem den_map : (EllipticFrobeniusSecant.denominator p).map ι=den (p:=p) (K:=K) := by
  simp only [EllipticFrobeniusSecant.denominator,EllipticFrobeniusSecant.gap,den,gap,
    Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_X]

private theorem minus_map : (EllipticFrobeniusSecant.numerator a b).map ι=minusNumerator (a:=a) (b:=b) (K:=K) := by
  simp only [EllipticFrobeniusSecant.numerator,minusNumerator,Polynomial.map_sub,Polynomial.map_mul,
    Polynomial.map_add,Polynomial.map_pow,Polynomial.map_one,Polynomial.map_X,den_map,cubic,Polynomial.map_C]
  rfl

private theorem gap_degree (p3 : 3<p) : (gap (p:=p) (K:=K)).natDegree=p := by
  unfold gap
  rw [natDegree_sub_eq_left_of_natDegree_lt,natDegree_X_pow]
  rw [natDegree_X_pow,natDegree_X]
  omega

private theorem gap_nonzero (p3 : 3<p) : gap (p:=p) (K:=K)≠0 := fun h=>by
  have e := gap_degree (K:=K) p3
  rw [h,natDegree_zero] at e
  omega

private theorem degree_den (p3 : 3<p) : (den (p:=p) (K:=K)).natDegree=2*p := by
  rw [den,natDegree_pow,gap_degree p3]

private theorem degree_minus (p3 : 3<p) : (minusNumerator (a:=a) (b:=b) (K:=K)).natDegree=2*p+1 := by
  rw [←minus_map,natDegree_map_eq_of_injective (ι).injective,EllipticFrobeniusSecant.numeratorDegree p3]

private theorem degree_plus (p3 : 3<p) : (plusNumerator (a:=a) (b:=b) (K:=K)).natDegree=2*p+1 := by
  have e : plusNumerator (a:=a) (b:=b) (K:=K)=minusNumerator (a:=a) (b:=b) (K:=K)-
      C 4*(cubic A B)^((p-1)/2+1) := by
    rw [plusNumerator,minusNumerator,pow_succ,map_ofNat]
    ring
  have bound : (C (4:K)*(cubic A B)^((p-1)/2+1)).natDegree≤2*p := by
    refine (natDegree_C_mul_le _ _).trans ((natDegree_pow_le).trans ?_)
    rw [cubic_degree]
    omega
  rw [e,natDegree_sub_eq_left_of_natDegree_lt,degree_minus p3]
  rw [degree_minus p3]
  omega

def fraction (N : K[X]) : RatFunc K :=
  algebraMap K[X] (RatFunc K) N/algebraMap K[X] (RatFunc K) (den (p:=p) (K:=K))

def minusAbscissa : RatFunc K := fraction (p:=p) (minusNumerator (a:=a) (b:=b) (K:=K))
def plusAbscissa : RatFunc K := fraction (p:=p) (plusNumerator (a:=a) (b:=b) (K:=K))

private theorem fraction_degree {N : K[X]} (p3 : 3<p) (h : N.natDegree=2*p+1) :
    (fraction (p:=p) N).intDegree=1 := by
  have nz : N≠0 := fun e=>by rw [e,natDegree_zero] at h; omega
  have denz : den (p:=p) (K:=K)≠0 := pow_ne_zero 2 (gap_nonzero (K:=K) p3)
  unfold fraction
  rw [div_eq_mul_inv,RatFunc.intDegree_mul (RatFunc.algebraMap_ne_zero nz)
    (inv_ne_zero (RatFunc.algebraMap_ne_zero denz)),
    BitVeluInfinityOrder.rational_inverse_degree (RatFunc.algebraMap_ne_zero denz),
    RatFunc.intDegree_polynomial,RatFunc.intDegree_polynomial,h,degree_den p3]
  omega

theorem minus_positive (p3 : 3<p) : 0<(minusAbscissa (a:=a) (b:=b) (K:=K)).intDegree := by
  rw [minusAbscissa,fraction_degree p3 (degree_minus p3)]
  decide

theorem plus_positive (p3 : 3<p) : 0<(plusAbscissa (a:=a) (b:=b) (K:=K)).intDegree := by
  rw [plusAbscissa,fraction_degree p3 (degree_plus p3)]
  decide

private theorem coord_poly_x : polys X=X₀ := BitVeluChordPullback.field_abscissa

private theorem coord_poly_cubic : polys (cubic A B)=Y₀^2 := by
  rw [y_square_field,embed_polynomial]

private theorem coord_poly_den : polys (den (p:=p) (K:=K))=(X₀^p-X₀)^2 := by
  rw [den,gap,map_pow,map_sub,map_pow,coord_poly_x]

private theorem gap_field (p3 : 3<p) : X₀^p-X₀≠0 := by
  have eq : polys (gap (p:=p) (K:=K))=X₀^p-X₀ := by rw [gap,map_sub,map_pow,coord_poly_x]
  intro e
  exact gap_nonzero (K:=K) p3 (polyInjective A B ((eq.trans e).trans (map_zero _).symm))

variable (source : (model a b).Δ≠0)
local notation "g" => generator (K:=K) source
local notation "Fg" => (frobenius g)

private theorem x_g : pointX (g).val=X₀ := congrArg xCoord (generic_coordinates (K:=K) source)
private theorem y_g : pointY (g).val=Y₀ := congrArg yCoord (generic_coordinates (K:=K) source)
private theorem x_f : pointX (Fg).val=X₀^p := (abscissa_frobenius (g).val).trans (congrArg (·^p) (x_g source))
private theorem y_f : pointY (Fg).val=Y₀^p := by
  change yCoord (coordinates (frob T a b (generic (K:=K) source)))=_
  rw [frobCoordinates,generic_coordinates]
  rfl

private theorem distinct (p3 : 3<p) : pointX (g).val≠pointX (Fg).val := by
  rw [x_g source,x_f source]
  exact fun e=>gap_field (a:=a) (b:=b) (K:=K) p3 (sub_eq_zero.mpr e.symm)

private theorem frob_live : (Fg).val≠0 := fun e=>generic_nonzero source
  ((pointMap_injective (power T)) (e.trans (map_zero _).symm))

theorem minus_live (p3 : 3<p) : (g-Fg).val≠0 := by
  change (g).val+(-(Fg).val)≠0
  exact nonzero_add (by simpa only [x_neg] using distinct source p3)

theorem plus_live (p3 : 3<p) : (g+Fg).val≠0 :=
  nonzero_add (distinct source p3)

private theorem power_y (p3 : 3<p) : Y₀^p=Y₀*(Y₀^2)^((p-1)/2) := by
  have odd := Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two (by omega))
  have e : p=1+2*((p-1)/2) := by omega
  calc
    _ = Y₀^(1+2*((p-1)/2)) := congrArg (fun n : ℕ=>Y₀^n) e
    _ = _ := by rw [pow_add,pow_one,pow_mul]

theorem x_minus (p3 : 3<p) : pointX (g-Fg).val=rat (minusAbscissa (a:=a) (b:=b) (K:=K)) := by
  change pointX ((g).val+(-(Fg).val))=_
  have nonzero : -(Fg).val≠0 := neg_ne_zero.mpr (frob_live source)
  have pg0 : (g).val≠0 := generic_nonzero (K:=K) source
  have diff : pointX (g).val≠pointX (-(Fg).val) := by simpa only [x_neg] using distinct source p3
  rw [affine_sum_x pg0 nonzero diff,x_neg,y_neg,x_g source,y_g source,x_f source,y_f source]
  simp only [minusAbscissa,fraction,map_div₀,embed_polynomial,minusNumerator,
    map_sub,map_mul,map_pow,map_add,map_one,coord_poly_cubic,coord_poly_x,coord_poly_den]
  have d := gap_field (a:=a) (b:=b) (K:=K) p3
  have d' : X₀-X₀^p≠0 := sub_ne_zero.mpr (fun e=>d (sub_eq_zero.mpr e.symm))
  rw [power_y p3]
  field_simp [d,d']
  ring

theorem x_plus (p3 : 3<p) : pointX (g+Fg).val=rat (plusAbscissa (a:=a) (b:=b) (K:=K)) := by
  change pointX ((g).val+(Fg).val)=_
  have pg0 : (g).val≠0 := generic_nonzero (K:=K) source
  rw [affine_sum_x pg0 (frob_live source) (distinct source p3),
    x_g source,y_g source,x_f source,y_f source]
  simp only [plusAbscissa,fraction,map_div₀,embed_polynomial,plusNumerator,
    map_sub,map_mul,map_pow,map_one,coord_poly_cubic,coord_poly_x,coord_poly_den,map_add]
  have d := gap_field (a:=a) (b:=b) (K:=K) p3
  have d' : X₀-X₀^p≠0 := sub_ne_zero.mpr (fun e=>d (sub_eq_zero.mpr e.symm))
  rw [power_y p3]
  field_simp [d,d']
  ring

private def reducedExtended (r : RatFunc (ZMod p)) : Abscissa K where
  num := r.num.map ι
  den := r.denom.map ι
  primitive z both := by
    have c := r.isCoprime_num_denom.map (Polynomial.mapRingHom ι)
    obtain ⟨u,v,e⟩ := c
    change u*(r.num.map ι)+v*(r.denom.map ι)=1 at e
    have ev := congrArg (eval z) e
    simp only [eval_add,eval_mul,eval_one,both.1,both.2,mul_zero,add_zero] at ev
    exact zero_ne_one ev

theorem minus_degree (p3 : 3<p) (two : (2:K)≠0) :
    BitEllipticGenericDegree.degree two (g-Fg)=Nat.card (model a b).toAffine.Point := by
  let r := EllipticFrobeniusSecantDegree.abscissa a b
  let R := reducedExtended (K:=K) r
  have degreeEq := EllipticFrobeniusSecantDegree.actual p3 a b source
  have denote := x_minus (K:=K) source p3
  rw [minusAbscissa,fraction,map_div₀,embed_polynomial,embed_polynomial] at denote
  have D0 : EllipticFrobeniusSecant.denominator p≠0 :=
    pow_ne_zero _ (Polynomial.X_pow_sub_X_ne_zero (by omega))
  have cross : r.num*EllipticFrobeniusSecant.denominator p=EllipticFrobeniusSecant.numerator a b*r.denom :=
    (RatFunc.num_mul_eq_mul_denom_iff D0).mpr rfl
  have crossK := congrArg ((polys).comp (Polynomial.mapRingHom ι)) cross
  change polys ((r.num*EllipticFrobeniusSecant.denominator p).map ι)=
    polys ((EllipticFrobeniusSecant.numerator a b*r.denom).map ι) at crossK
  rw [Polynomial.map_mul,Polynomial.map_mul,den_map,minus_map,map_mul,map_mul] at crossK
  have dn : polys (den (p:=p) (K:=K))≠0 := by rw [coord_poly_den]; exact pow_ne_zero _ (gap_field p3)
  have rn : polys R.den≠0 := by
    intro h
    have e : r.denom.map ι=0 := polyInjective A B (h.trans (map_zero _).symm)
    exact r.denom_ne_zero ((Polynomial.map_injective (ι) (ι).injective)
      (e.trans (map_zero (Polynomial.mapRingHom ι)).symm))
  have rep : Represents polys (g-Fg).val R := by
    rw [Represents,if_neg (minus_live source p3)]
    refine ⟨rn,?_⟩
    apply mul_right_cancel₀ dn
    change polys (r.num.map ι)*polys (den (p:=p) (K:=K))=
      (pointX (g-Fg).val*polys (r.denom.map ι))*polys (den (p:=p) (K:=K))
    rw [crossK]
    have e := (eq_div_iff dn).mp denote
    linear_combination -polys (r.denom.map ι)*e
  have ordered : r.denom.natDegree≤r.num.natDegree := by
    have e : r.num.natDegree=r.denom.natDegree+1 := degreeEq.2
    omega
  rw [represented_degree two _ _ rep]
  change max (r.num.map ι).natDegree (r.denom.map ι).natDegree=_
  rw [natDegree_map_eq_of_injective (ι).injective,natDegree_map_eq_of_injective (ι).injective,max_eq_left ordered]
  exact degreeEq.1

end BitEllipticFrobeniusSecants

set_option linter.hashCommand false in
#print axioms BitEllipticFrobeniusSecants.minus_degree
