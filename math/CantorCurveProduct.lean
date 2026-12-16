module

public import CantorIdealCore

@[expose] public section

/-! Astra 6.2. The Cantor polynomial identities give the actual product
ideal in every affine realization satisfying the curve equation. -/
noncomputable section
namespace CantorCurveProduct
open CantorIdealCore CantorComposition Ideal

theorem scale {S : Type*} [CommRing S] (d a b : S) :
    Ideal.span {d}*pair a b=pair (d*a) (d*b) := by
  let I := pair (d*a) (d*b)
  have dm : d∈Ideal.span ({d}:Set S) := Ideal.subset_span (Set.mem_singleton _)
  apply le_antisymm
  · apply Ideal.span_singleton_mul_le_iff.mpr
    intro z hz
    obtain ⟨u,v,eq⟩ := Ideal.mem_span_pair.mp hz
    rw [←eq,show d*(u*a+v*b)=u*(d*a)+v*(d*b) by ring]
    exact I.add_mem (I.mul_mem_left _ (first _ _)) (I.mul_mem_left _ (second _ _))
  · exact pairLE _ _ _ (Ideal.mul_mem_mul dm (first _ _)) (Ideal.mul_mem_mul dm (second _ _))

theorem product {R S : Type*} [EuclideanDomain R] [CommRing S] (φ : R→+*S)
    (g : Input R) (sf : Squarefree g.f) (odd : IsUnit (2:R)) (y : S) (curve : y^2=φ g.f) :
    pair (φ (g.d*g.a)) (y-φ g.v₁)*pair (φ (g.d*g.b)) (y-φ g.v₂)=
      Ideal.span {φ g.d}*pair (φ (g.a*g.b)) (y-φ g.W) := by
  have e₁ := congrArg φ g.leftDifference
  have e₂ := congrArg φ g.rightDifference
  have cn := congrArg φ g.numerator
  have off := congrArg φ g.offset
  have cc := congrArg φ g.sum
  have bz := congrArg φ g.bezout
  have cb := congrArg φ g.combination
  simp only [map_add,_root_.map_mul,map_sub,map_one,map_zero] at e₁ e₂ cn off cc bz cb
  have common : (y-φ g.v₁)*(y-φ g.v₂)=φ g.d*(-(φ g.c)*(y-φ g.W)+φ g.a*φ g.b*φ g.S) := by
    linear_combination curve-cn-y*cc+φ g.d*off
  obtain ⟨i,j,k,l,eq⟩ := four g.d g.P g.Q g.S (fun h hd hp hq hs => g.primitive sf odd hd hp hq hs)
  have eq' := congrArg φ eq
  simp only [map_add,_root_.map_mul,map_one] at eq'
  rw [scale]
  simpa only [_root_.map_mul,mul_assoc] using composition (φ g.d) (φ g.a) (φ g.b) (φ g.c) (φ g.v₁) (φ g.v₂)
    y (φ g.W) (φ g.P) (φ g.Q) (φ g.S) (φ g.i) (φ g.j) (φ g.k) e₁ e₂ common bz cb ⟨φ i,φ j,φ k,φ l,eq'⟩

end CantorCurveProduct
#print axioms CantorCurveProduct.product
