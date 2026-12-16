module

public import BitEllipticGenericDegree
public import BitEllipticDegreeQuadratic
public import EllipticVeluInvariance
public import Batteries.Tactic.OpenPrivate
import all BitEllipticGenericDegree
import all EllipticVeluInvariance
import all EllipticVeluOrdinate

@[expose] public section

/-! Astra 6.2. Multiplication by the actual kernel size descends from
the source generic point to the target function field. This gives the
literal rational pullback underlying the previously constructed
point dual. -/
noncomputable section
namespace BitVeluGenericDual
open Polynomial GuardedEllipticArithmetic EllipticFrobeniusGroup EllipticVeluDescent
open EllipticVeluAbscissa EllipticVeluFunctionField EllipticVeluPolynomial EllipticVeluFixedField
open EllipticFrobeniusDegree EllipticShortFunctionField BitEllipticGenericDegree BitEllipticKummerDegree
open WeierstrassCurve.Affine
open EllipticVeluInvariance (incl)
open private move move_generic from EllipticVeluInvariance
open private equation_of_point from EllipticVeluOrdinate
open private represents_rational from BitEllipticGenericDegree
open scoped Polynomial Classical WeierstrassCurve.Affine
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra (ZMod p) K] [IsAlgClosed K]
variable {a b : ZMod p} (G : AddSubgroup (Points K a b)) [Finite G]
variable (source : (model a b).Δ≠0) (two : (2:K)≠0)
local notation "A" => coefficient a K
local notation "B" => coefficient b K
local notation "T" => F₀ (a:=a) (b:=b) (K:=K)
local notation "size" => Nat.card G
local notation "ground" => algebraMap K T
local notation "O" => Odd (a:=a) (b:=b) (K:=K)

attribute [local instance] EllipticVeluInvariance.lowAlgebra

local instance (priority := 2000) fractionDecidableEq (R : Type*) [CommRing R] :
    DecidableEq (FractionRing R) := Classical.decEq _

def multiplied : O := (Nat.card G) • generator (K:=K) source

private theorem multiplied_value :
    (multiplied G source).val=(Nat.card G) • (generator (K:=K) source).val := rfl

private theorem multiplied_degree : BitEllipticGenericDegree.degree two (multiplied G source)=size^2 := by
  let d (X : O) : ℤ := (BitEllipticGenericDegree.degree two X:ℤ)
  have d0 : d 0=0 := by
    dsimp only [d]
    exact_mod_cast BitEllipticGenericDegree.degree_zero (a:=a) (b:=b) two
  have pl (X Y : O) : d (X+Y)+d (X-Y)=2*(d X+d Y) := by
    dsimp only [d]
    exact_mod_cast degree_parallelogram source two X Y
  have r := BitEllipticDegreeQuadratic.degree_zsmul d d0 pl (Nat.card G:ℤ) (generator (K:=K) source)
  rw [natCast_zsmul] at r
  have g : d (generator (K:=K) source)=1 := by
    dsimp only [d]
    exact_mod_cast degree_generator source two
  rw [g,mul_one] at r
  dsimp only [d] at r
  unfold multiplied
  exact_mod_cast r

include two in
private theorem multiplied_live : (multiplied G source).val≠0 := by
  intro e
  have h : multiplied G source=0 := Subtype.ext e
  have r := multiplied_degree G source two
  rw [h,BitEllipticGenericDegree.degree_zero] at r
  haveI : Nonempty G := ⟨0⟩
  exact (pow_ne_zero 2 Nat.card_pos.ne') r.symm

private theorem same_multiple (q : G) : move G source q (multiplied G source).val=(multiplied G source).val := by
  rw [multiplied_value,map_nsmul]
  have translated := move_generic G source q
  change move G source q (generator (K:=K) source).val=
    (generator (K:=K) source).val+EllipticVeluScalarExtension.pointMap (incl (a:=a) (b:=b) (K:=K)) q.val at translated
  have killQ : (Nat.card G) • q=0 := card_nsmul_eq_zero'
  have kill : (Nat.card G) • q.val=0 := congrArg Subtype.val killQ
  rw [translated,nsmul_add,←map_nsmul,kill,map_zero,add_zero]

private theorem descend (u : T) (fixed : ∀ q : G,action G source q u=u) :
    ∃ v : F₁ G,pullback G source two v=u := by
  letI := translations G source
  have h : u∈FixedPoints.subfield (Multiplicative G) T := by
    change ∀ q : Multiplicative G,action G source (Multiplicative.toAdd q) u=u
    intro q
    exact fixed (Multiplicative.toAdd q)
  rw [EllipticVeluInvariance.invariant_field G source two] at h
  exact RingHom.mem_fieldRange.mp h

private theorem read_x (q : G) (P : Points T a b) : pointX (move G source q P)=action G source q (pointX P) := by
  change xCoord (coordinates (move G source q P))=_
  rw [EllipticVeluScalarExtension.coordinates_map]
  cases P with
  | zero => exact (map_zero _).symm
  | some => rfl

private theorem read_y (q : G) (P : Points T a b) : pointY (move G source q P)=action G source q (pointY P) := by
  change yCoord (coordinates (move G source q P))=_
  rw [EllipticVeluScalarExtension.coordinates_map]
  cases P with
  | zero => exact (map_zero _).symm
  | some => rfl

/-- The actual multiple of the native generic point gives both dual
coordinates in the target function field. -/
theorem coordinates : ∃ u v : F₁ G,
    pullback G source two u=pointX (multiplied G source).val ∧
    pullback G source two v=pointY (multiplied G source).val := by
  have xFix (q : G) := (read_x G source q (multiplied G source).val).symm.trans
    (congrArg pointX (same_multiple G source q))
  have yFix (q : G) := (read_y G source q (multiplied G source).val).symm.trans
    (congrArg pointY (same_multiple G source q))
  obtain ⟨u,hu⟩ := descend G source two _ xFix
  obtain ⟨v,hv⟩ := descend G source two _ yFix
  exact ⟨u,v,hu,hv⟩

private theorem pulled_constant (c : K) : pullback G source two (algebraMap K (F₁ G) c)=ground c := by
  have sourceC : constantField (C₀ (a:=a) (b:=b) (K:=K)) c=ground c :=
    (IsScalarTower.algebraMap_apply K (C₀ (a:=a) (b:=b) (K:=K)).CoordinateRing T c).symm
  have targetC : constantField (C₁ G) c=algebraMap K (F₁ G) c :=
    (IsScalarTower.algebraMap_apply K (C₁ G).CoordinateRing (F₁ G) c).symm
  rw [←targetC,pullback_constant,sourceC]

private theorem transcendental {u : F₁ G} (hu : pullback G source two u=pointX (multiplied G source).val) :
    ∀ k : K,u≠algebraMap K (F₁ G) k := by
  intro k h
  have x : pointX (multiplied G source).val=embed A B (RatFunc.C k) := by
    rw [←hu,h,pulled_constant,BitVeluChordInfinity.rational_const]
  have r : BitEllipticGenericDegree.degree two (multiplied G source)=0 := by
    rw [represented_degree two _ _ (represents_rational (multiplied_live G source two) x.symm)]
    simp only [height,ofRational,RatFunc.num_C,RatFunc.denom_C,natDegree_C,natDegree_one,max_self]
  have e := multiplied_degree G source two
  rw [r] at e
  haveI : Nonempty G := ⟨0⟩
  exact pow_ne_zero 2 Nat.card_pos.ne' e.symm

private theorem ordinate_equation {u v : F₁ G}
    (hu : pullback G source two u=pointX (multiplied G source).val)
    (hv : pullback G source two v=pointY (multiplied G source).val) :
    v^2=u^3+algebraMap K (F₁ G) A*u+algebraMap K (F₁ G) B := by
  apply (pullback G source two).injective
  rw [map_pow,map_add,map_add,map_pow,map_mul,pulled_constant,pulled_constant,hu,hv]
  exact equation_of_point (multiplied_live G source two)

private theorem evaluate_injective {u : F₁ G} (nonconstant : ∀ k : K,u≠algebraMap K (F₁ G) k) :
    Function.Injective (eval₂RingHom (algebraMap K (F₁ G)) u) := by
  let f := eval₂RingHom (algebraMap K (F₁ G)) u
  suffices zeros : ∀ P : K[X],f P=0 → P=0 by
    intro P Q e
    exact sub_eq_zero.mp (zeros (P-Q) (by rw [map_sub,e,sub_self]))
  intro P h
  by_contra ne
  rw [(IsAlgClosed.splits P).eq_prod_roots,map_mul,map_multiset_prod,Multiset.map_map] at h
  have evC (c : K) : f (C c)=algebraMap K (F₁ G) c := eval₂_C _ _
  have evX : f X=u := eval₂_X _ _
  have lc : f (C P.leadingCoeff)≠0 := by
    rw [evC]
    exact fun e=>(leadingCoeff_ne_zero.mpr ne) ((algebraMap K (F₁ G)).injective (e.trans (map_zero _).symm))
  have roots : (0:F₁ G)∉P.roots.map (f ∘ (fun c=>X-C c)) := by
    intro z
    obtain ⟨c,_,e⟩ := Multiset.mem_map.mp z
    simp only [Function.comp_apply,map_sub,evC,evX] at e
    exact nonconstant c (sub_eq_zero.mp e)
  exact (mul_ne_zero lc (Multiset.prod_ne_zero roots)) h

/-- The dual has an actual function-field pullback. Composing it with
the Vélu pullback has the two coordinates of multiplication by |G|
on the source generic point. -/
theorem realizes : ∃ d : T→+*F₁ G,
    pullback G source two (d (xField (C₀ (a:=a) (b:=b) (K:=K))))=pointX (multiplied G source).val ∧
    pullback G source two (d (yField (C₀ (a:=a) (b:=b) (K:=K))))=pointY (multiplied G source).val := by
  obtain ⟨u,v,hu,hv⟩ := coordinates G source two
  let inj := evaluate_injective G (transcendental G source two hu)
  let curveEq := ordinate_equation G source two hu hv
  let d := pointPullback A B (algebraMap K (F₁ G)) u v inj curveEq
  refine ⟨d,?_,?_⟩
  · change pullback G source two (pointPullback A B (algebraMap K (F₁ G)) u v inj curveEq
      (xField (W A B)))=_
    rw [pointPullback_x,hu]
  · change pullback G source two (pointPullback A B (algebraMap K (F₁ G)) u v inj curveEq
      (yField (W A B)))=_
    rw [pointPullback_y,hv]

end BitVeluGenericDual

set_option linter.hashCommand false in
#print axioms BitVeluGenericDual.realizes
