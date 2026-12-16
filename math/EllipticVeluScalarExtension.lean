module

public import EllipticVeluPolynomial

@[expose] public section

/-! Astra 6.2. Extending the coefficient field carries the exact
kernel fibers, pole coefficients and reduced abscissa polynomials to
those of the literal extended kernel. -/
noncomputable section
namespace EllipticVeluScalarExtension
open Polynomial GuardedEllipticArithmetic EllipticFrobeniusGroup EllipticVeluDescent
open EllipticVeluAbscissa EllipticVeluOnto EllipticVeluPolynomial EllipticPoleSurjectivity
open EllipticVeluSmoothCriterion (wronskian)
open WeierstrassCurve.Affine Finset
open scoped Classical BigOperators Polynomial WeierstrassCurve.Affine
set_option maxHeartbeats 9000000
set_option maxRecDepth 16000

variable {p : ℕ} [Fact p.Prime] {K L : Type*} [Field K] [Field L]
  [Algebra (ZMod p) K] [Algebra (ZMod p) L] {a b : ZMod p}
variable (G : AddSubgroup (Points K a b)) [Finite G] (f : K→ₐ[ZMod p]L)

def pointMap : Points K a b→+Points L a b :=
  Point.map (R:=ZMod p) (S:=ZMod p) (F:=K) (K:=L) (W' := (model a b).toAffine) f

def extended : AddSubgroup (Points L a b) := G.map (pointMap f)

def subgroupMap : G≃+extended G f :=
  AddSubgroup.equivMapOfInjective G (pointMap f) (Point.map_injective (W' := (model a b).toAffine) f)

instance finiteExtended : Finite (extended G f) := Finite.of_equiv _ (subgroupMap G f).toEquiv

local instance finiteBaseFintype : Fintype G := Fintype.ofFinite G
local instance finiteExtendedFintype : Fintype (extended G f) := Fintype.ofFinite _

theorem coordinates_map (P : Points K a b) :
    coordinates (pointMap f P)=(coordinates P).map f := by
  cases P <;> rfl

private theorem x_map (q : G) :
    memberX (extended G f) (subgroupMap G f q)=f (memberX G q) := by
  change pointX (pointMap f q.val)=_
  rw [pointX,coordinates_map]
  change xCoord ((coordinates q.val).map f)=f (xCoord (coordinates q.val))
  cases q.val <;> simp only [coordinates,RawPoint.map,xCoord,map_zero]

private theorem y_map (q : G) :
    memberY (extended G f) (subgroupMap G f q)=f (memberY G q) := by
  change pointY (pointMap f q.val)=_
  rw [pointY,coordinates_map]
  change yCoord ((coordinates q.val).map f)=f (yCoord (coordinates q.val))
  cases q.val <;> simp only [coordinates,RawPoint.map,yCoord,map_zero]

private theorem mem_nonzero_map (q : G) :
    subgroupMap G f q∈nonzeroMembers (extended G f) ↔ q∈nonzeroMembers G := by
  simp only [nonzeroMembers,Finset.mem_erase,Finset.mem_univ,true_and,and_true]
  rw [←map_zero (subgroupMap G f), (subgroupMap G f).injective.ne_iff]

private theorem mem_fiber_map (q : G) (u : K) :
    subgroupMap G f q∈fiber (extended G f) (f u) ↔ q∈fiber G u := by
  rw [fiber,fiber,Finset.mem_filter,Finset.mem_filter,mem_nonzero_map,x_map]
  constructor
  · rintro ⟨member,h⟩
    exact ⟨member,f.injective h⟩
  · rintro ⟨member,h⟩
    exact ⟨member,congrArg f h⟩

theorem abscissas_map : abscissas (extended G f)=(abscissas G).image f := by
  ext v
  constructor
  · intro h
    obtain ⟨r,hr,e⟩ := Finset.mem_image.mp h
    obtain ⟨q,rfl⟩ := (subgroupMap G f).surjective r
    refine Finset.mem_image.mpr ⟨memberX G q,Finset.mem_image.mpr ⟨q,(mem_nonzero_map G f q).mp hr,rfl⟩,?_⟩
    exact (x_map G f q).symm.trans e
  · intro h
    obtain ⟨u,hu,e⟩ := Finset.mem_image.mp h
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hu
    exact Finset.mem_image.mpr ⟨subgroupMap G f q,(mem_nonzero_map G f q).mpr hq,
      (x_map G f q).trans e⟩

theorem simple_map (u : K) :
    simpleCoefficient (extended G f) (f u)=f (simpleCoefficient G u) := by
  unfold simpleCoefficient
  rw [map_sum]
  symm
  apply Finset.sum_equiv (subgroupMap G f).toEquiv
  · exact fun q=>(mem_fiber_map G f q u).symm
  · intro q _
    change f (3*(memberX G q)^2+coefficient a K)=
      3*(memberX (extended G f) (subgroupMap G f q))^2+coefficient a L
    rw [x_map]
    simp only [map_add,map_mul,map_ofNat,map_pow,coefficient,AlgHom.commutes]

theorem double_map (u : K) :
    doubleCoefficient (extended G f) (f u)=f (doubleCoefficient G u) := by
  unfold doubleCoefficient
  rw [map_sum]
  symm
  apply Finset.sum_equiv (subgroupMap G f).toEquiv
  · exact fun q=>(mem_fiber_map G f q u).symm
  · intro q _
    change f (2*(memberY G q)^2)=2*(memberY (extended G f) (subgroupMap G f q))^2
    rw [y_map]
    simp only [map_mul,map_ofNat,map_pow]

theorem order_map (u : K) : order (extended G f) (f u)=order G u := by
  by_cases e : doubleCoefficient G u=0
  · simp only [order,double_map,e,map_zero,if_pos]
  · have nz : f (doubleCoefficient G u)≠0 := fun h=>e (f.injective (h.trans (map_zero _).symm))
    simp only [order,double_map,if_neg e,if_neg nz]

theorem numerator_map (u : K) :
    numerator (extended G f) (f u)=(numerator G u).map f.toRingHom := by
  unfold numerator
  rw [double_map]
  by_cases e : doubleCoefficient G u=0
  · simp only [e,map_zero,if_pos,simple_map,map_C,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom]
  · have nz : f (doubleCoefficient G u)≠0 := fun h=>e (f.injective (h.trans (map_zero _).symm))
    simp only [if_neg e,if_neg nz,simple_map,Polynomial.map_add,Polynomial.map_mul,
      Polynomial.map_sub,map_X,map_C,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom]

theorem pole_map (u : K) :
    poleFactor (order (extended G f)) (f u)=(poleFactor (order G) u).map f.toRingHom := by
  simp only [poleFactor,order_map,Polynomial.map_pow,Polynomial.map_sub,map_X,map_C,
    AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom]

theorem denominator_map (s : Finset K) :
    denominator (s.image f) (order (extended G f))=(denominator s (order G)).map f.toRingHom := by
  unfold denominator
  change (∏ u∈s.image f,poleFactor (order (extended G f)) u)=
    Polynomial.mapRingHom f.toRingHom (∏ u∈s,poleFactor (order G) u)
  rw [map_prod]
  calc
    _ = ∏ u∈s,poleFactor (order (extended G f)) (f u) :=
      Finset.prod_image (g:=fun u=>f u) (fun _ _ _ _ x=>f.injective x)
    _ = _ := Finset.prod_congr rfl (fun u _=>pole_map G f u)

theorem den_map : den (extended G f)=(den G).map f.toRingHom := by
  rw [den,den,abscissas_map,denominator_map]

theorem num_map : num (extended G f)=(num G).map f.toRingHom := by
  unfold num cleared
  simp only [abscissas_map,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_sub,map_X,map_C,
    map_zero,Polynomial.map_zero,sub_zero]
  rw [denominator_map]
  congr 1
  change _=Polynomial.mapRingHom f.toRingHom _
  rw [map_sum]
  calc
    _ = ∑ u∈abscissas G,numerator (extended G f) (f u)*
        denominator (((abscissas G).image f).erase (f u)) (order (extended G f)) :=
      Finset.sum_image (g:=fun u=>f u) (fun _ _ _ _ x=>f.injective x)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro u _
      have erased := Finset.image_erase (f:=fun x=>f x) f.injective (abscissas G) u
      rw [←erased,denominator_map,numerator_map,Polynomial.coe_mapRingHom,Polynomial.map_mul]

theorem wronskian_map :
    wronskian (num (extended G f)) (den (extended G f))=(wronskian (num G) (den G)).map f.toRingHom := by
  simp only [wronskian,num_map,den_map,Polynomial.map_sub,Polynomial.map_mul,derivative_map]

end EllipticVeluScalarExtension
set_option linter.hashCommand false in
#print axioms EllipticVeluScalarExtension.num_map
set_option linter.hashCommand false in
#print axioms EllipticVeluScalarExtension.wronskian_map
