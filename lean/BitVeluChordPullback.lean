module

public import BitVeluChordLocal
public import EllipticVeluInvariance
public import Batteries.Tactic.OpenPrivate
import all BitVeluChordLocal
import all EllipticShortTranslations
import all EllipticVeluInvariance
import all EllipticVeluOrdinate

@[expose] public section

/-! Astra 6.2. Identify each explicit secant factor with translation of a
line in the actual source function field. The product which has the
affine local values is therefore the product that descends. -/
noncomputable section
namespace BitVeluChordPullback
open Polynomial GuardedEllipticArithmetic EllipticFrobeniusGroup
open EllipticVeluAbscissa EllipticVeluDescent EllipticVeluFunctionField
open EllipticFrobeniusDegree EllipticCoordinateIsomorphism EllipticVeluFixedField
open BitVeluAffineLocal BitVeluChordLocal WeierstrassCurve.Affine
open private affine_sum_x from BitVeluChordLocal
open BitVeluChordLocal (line fromSlope)
open private secantY from EllipticVeluOrdinate
open EllipticVeluInvariance (generic)
open private generic_coordinates generic_nonzero move move_generic from EllipticVeluInvariance
open EllipticVeluFixedField (action_zero)
open private gx_not_constant from EllipticShortTranslations
open scoped Classical BigOperators Polynomial WeierstrassCurve.Affine
set_option maxHeartbeats 9000000
set_option maxRecDepth 19000

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra (ZMod p) K] [IsAlgClosed K]
variable {a b : ZMod p} (G : AddSubgroup (Points K a b)) [Finite G]
local instance kernelFinite : Fintype G := Fintype.ofFinite G
local notation "A" => coefficient a K
local notation "B" => coefficient b K
local instance (priority := 2000) fractionDecidableEq (R : Type*) [CommRing R] :
    DecidableEq (FractionRing R) := Classical.decEq _

local notation "T" => F₀ (a:=a) (b:=b) (K:=K)
local notation "X₀" => xField (C₀ (a:=a) (b:=b) (K:=K))
local notation "Y₀" => yField (C₀ (a:=a) (b:=b) (K:=K))
local notation "ground" => algebraMap K T

attribute [local instance] EllipticVeluInvariance.lowAlgebra
open EllipticVeluInvariance (incl)

theorem field_abscissa : inField (a:=a) (b:=b) (poly A B X)=xField (C₀ (a:=a) (b:=b) (K:=K)) :=
  congrArg (inField (a:=a) (b:=b)) (x_base (C₀ (a:=a) (b:=b) (K:=K))).symm

theorem field_ordinate : inField (a:=a) (b:=b) (ordinate A B)=yField (C₀ (a:=a) (b:=b) (K:=K)) :=
  congrArg (inField (a:=a) (b:=b)) (y_basis (C₀ (a:=a) (b:=b) (K:=K))).symm

theorem field_constant (c : K) : inField (a:=a) (b:=b) (poly A B (C c))=algebraMap K T c := by
  change (algebraMap (Coord A B) T) (base (C₀ (a:=a) (b:=b) (K:=K)) (C c))=_
  rw [const_base,←IsScalarTower.algebraMap_apply]

def sourceLine (m c : K) : T :=
  line (algebraMap K T m) (algebraMap K T c) (xField (C₀ (a:=a) (b:=b) (K:=K)))
    (yField (C₀ (a:=a) (b:=b) (K:=K)))

variable (source : (model a b).Δ≠0)

private theorem translated_coordinates (q : G) (zero : q.val≠0) :
    let u := ground (pointX q.val)
    let v := ground (pointY q.val)
    let s := (Y₀-v)/(X₀-u)
    action G source q X₀=s^2-X₀-u ∧
    action G source q Y₀=s*(2*X₀+u)-s^3-Y₀ ∧
    action G source q X₀=u+(3*u^2+ground A)/(X₀-u)+(2*v^2-2*Y₀*v)/(X₀-u)^2 := by
  let P := generic (K:=K) source
  let Q : Points T a b := EllipticVeluScalarExtension.pointMap (incl (a:=a) (b:=b) (K:=K)) q.val
  have hp : P≠0 := generic_nonzero source
  have hq : Q≠0 := by
    let e := EllipticVeluScalarExtension.subgroupMap G (incl (a:=a) (b:=b) (K:=K))
    intro h
    have hzero : e q=e 0 := (show e q=0 from Subtype.ext h).trans (map_zero e).symm
    exact zero (congrArg Subtype.val (e.injective hzero))
  have px : pointX P=xField (C₀ (a:=a) (b:=b) (K:=K)) :=
    congrArg xCoord (generic_coordinates (K:=K) source)
  have py : pointY P=yField (C₀ (a:=a) (b:=b) (K:=K)) :=
    congrArg yCoord (generic_coordinates (K:=K) source)
  have qx : pointX Q=algebraMap K T (pointX q.val) := by
    change xCoord (coordinates (EllipticVeluScalarExtension.pointMap incl q.val))=_
    rw [EllipticVeluScalarExtension.coordinates_map]
    change xCoord ((coordinates q.val).map incl)=incl (xCoord (coordinates q.val))
    cases coordinates q.val <;> simp only [RawPoint.map,xCoord,map_zero]
  have qy : pointY Q=algebraMap K T (pointY q.val) := by
    change yCoord (coordinates (EllipticVeluScalarExtension.pointMap incl q.val))=_
    rw [EllipticVeluScalarExtension.coordinates_map]
    change yCoord ((coordinates q.val).map incl)=incl (yCoord (coordinates q.val))
    cases coordinates q.val <;> simp only [RawPoint.map,yCoord,map_zero]
  have off : pointX P≠pointX Q := by rw [px,qx]; exact gx_not_constant A B _
  have ex : action G source q (xField (C₀ (a:=a) (b:=b) (K:=K)))=pointX (P+Q) := by
    have e := congrArg (fun R : Points T a b=>xCoord (coordinates R)) (move_generic G source q)
    simp only [move,EllipticVeluScalarExtension.coordinates_map,generic_coordinates] at e
    simp only [RawPoint.map, xCoord] at e
    exact e
  have ey : action G source q (yField (C₀ (a:=a) (b:=b) (K:=K)))=pointY (P+Q) := by
    have e := congrArg (fun R : Points T a b=>yCoord (coordinates R)) (move_generic G source q)
    simp only [move,EllipticVeluScalarExtension.coordinates_map,generic_coordinates] at e
    simp only [RawPoint.map, yCoord] at e
    exact e
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [ex,affine_sum_x hp hq off,px,py,qx,qy]
  · rw [ey,secantY hp hq off,px,py,qx,qy]
  · have step := x_add_term hp hq off
    rw [←ex,px,py,qx,qy] at step
    change action G source q X₀-ground (pointX q.val)=
      (3*(ground (pointX q.val))^2+ground A)/(X₀-ground (pointX q.val))+
        (2*(ground (pointY q.val))^2-2*Y₀*ground (pointY q.val))/(X₀-ground (pointX q.val))^2 at step
    linear_combination step

theorem translated_x (q : G) (zero : q.val≠0) :
    let u := ground (pointX q.val)
    let v := ground (pointY q.val)
    action G source q X₀=u+(3*u^2+ground A)/(X₀-u)+(2*v^2-2*Y₀*v)/(X₀-u)^2 :=
  (translated_coordinates G source q zero).2.2

theorem translate_line (m c : K) (q : G) :
    action G source q (sourceLine (a:=a) (b:=b) m c)=chord G m c q := by
  by_cases zero : q.val=0
  · have q0 : q=0 := Subtype.ext zero
    rw [chord,if_pos zero,q0,action_zero]
    simp only [sourceLine,field_abscissa,field_ordinate,field_constant]
  have ⟨ex,ey,_⟩ := translated_coordinates G source q zero
  rw [chord,if_neg zero,field_abscissa,field_ordinate]
  simp only [field_constant,sourceLine,line,map_sub,map_mul,AlgEquiv.commutes,ex,ey]
  rfl

/-- The explicit chord product is pulled back from a unique target
function. The affine local specializations of the same product are
available in `BitVeluChordLocal.product_regular`. -/
theorem descends (two : (2:K)≠0) (m c : K) :
    ∃! z : F₁ G,pullback G source two z=∏ q : G,chord G m c q := by
  have identity : (∏ q : G,action G source q (sourceLine (a:=a) (b:=b) m c))=
      ∏ q : G,chord G m c q :=
    Finset.prod_congr rfl (fun q _=>translate_line G source m c q)
  rw [←identity]
  exact EllipticVeluInvariance.norm_descends G source two (sourceLine (a:=a) (b:=b) m c)

end BitVeluChordPullback

set_option linter.hashCommand false in
#print axioms BitVeluChordPullback.descends
