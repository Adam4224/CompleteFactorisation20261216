module

public import CantorCurveProduct

@[expose] public section

/-! Astra 6.2. Both principal ideal identities in Cantor reduction,
including a nonmonic curve and an arbitrary common branch point. -/
noncomputable section
namespace CantorReduction
open CantorIdealCore

theorem generator {S : Type*} [CommRing S] (U y v w q : S) (h : w=v+q*U) :
    pair U (y-w)=pair U (y-v) := by
  let a := pair U (y-w);let b := pair U (y-v)
  apply le_antisymm
  · apply pairLE _ _ _ (first _ _)
    rw [show y-w=(y-v)-q*U by linear_combination -h]
    exact b.sub_mem (second _ _) (b.mul_mem_left q (first _ _))
  · apply pairLE _ _ _ (first _ _)
    rw [show y-v=(y-w)+q*U by linear_combination h]
    exact a.add_mem (second _ _) (a.mul_mem_left q (first _ _))

theorem principal {S : Type*} [CommRing S] (u w v y l a i j k : S)
    (inv : a*l=1) (curve : (y-v)*(y+v)=l*u*w) (bez : i*u+j*w+k*(2*v)=1) :
    pair u (y-v)*pair w (y-v)=Ideal.span {y-v} ∧
    pair w (y-v)*pair w (y+v)=Ideal.span {w} := by
  let t := y-v;let A := pair u t*pair w t;let B := pair w t*pair w (y+v)
  have switch : u*w=a*(t*(y+v)) := by
    dsimp only [t];linear_combination -(u*w)*inv-a*curve
  have repr (z : S) : i*(u*z)+j*(w*z)+k*((2*v)*z)=z := by linear_combination z*bez
  constructor
  · apply le_antisymm
    · apply productLE
      · exact Ideal.mem_span_singleton.mpr ⟨a*(y+v),by rw [switch];ring⟩
      · exact Ideal.mem_span_singleton.mpr ⟨u,mul_comm _ _⟩
      · exact Ideal.mem_span_singleton.mpr ⟨w,rfl⟩
      · exact Ideal.mem_span_singleton.mpr ⟨t,rfl⟩
    apply (Ideal.span_singleton_le_iff_mem _).mpr
    have uw : u*w∈A := Ideal.mul_mem_mul (first _ _) (first _ _)
    have ut : u*t∈A := Ideal.mul_mem_mul (first _ _) (second _ _)
    have wt : w*t∈A := mul_comm t w ▸ Ideal.mul_mem_mul (second _ _) (first _ _)
    have tt : t*t∈A := Ideal.mul_mem_mul (second _ _) (second _ _)
    have vt : (2*v)*t∈A := by
      have eq : l*(u*w)-t*t=(2*v)*t := by dsimp only [t];linear_combination -curve
      exact eq ▸ A.sub_mem (A.mul_mem_left l uw) tt
    have ht := A.add_mem (A.add_mem (A.mul_mem_left i ut) (A.mul_mem_left j wt)) (A.mul_mem_left k vt)
    rwa [repr t] at ht
  · apply le_antisymm
    · apply productLE
      · exact Ideal.mem_span_singleton.mpr ⟨w,rfl⟩
      · exact Ideal.mem_span_singleton.mpr ⟨y+v,rfl⟩
      · exact Ideal.mem_span_singleton.mpr ⟨t,mul_comm _ _⟩
      · exact Ideal.mem_span_singleton.mpr ⟨l*u,curve.trans (mul_comm _ _)⟩
    apply (Ideal.span_singleton_le_iff_mem _).mpr
    have ww : w*w∈B := Ideal.mul_mem_mul (first _ _) (first _ _)
    have plus : w*(y+v)∈B := Ideal.mul_mem_mul (first _ _) (second _ _)
    have minus : t*w∈B := Ideal.mul_mem_mul (second _ _) (first _ _)
    have prod : t*(y+v)∈B := Ideal.mul_mem_mul (second _ _) (second _ _)
    have uw : u*w∈B := switch.symm ▸ B.mul_mem_left a prod
    have vt : (2*v)*w∈B := by
      have eq : w*(y+v)-t*w=(2*v)*w := by dsimp only [t];ring
      exact eq ▸ B.sub_mem plus minus
    have hw := B.add_mem (B.add_mem (B.mul_mem_left i uw) (B.mul_mem_left j ww)) (B.mul_mem_left k vt)
    rwa [repr w] at hw

theorem curveReduction {R S : Type*} [EuclideanDomain R] [CommRing S] (φ : R→+*S)
    (f u v w l : R) (y : S) (sf : Squarefree f) (odd : IsUnit (2:R)) (unit : IsUnit l)
    (eq : f-v^2=l*u*w) (curve : y^2=φ f) :
    pair (φ u) (y-φ v)*pair (φ w) (y-φ v)=Ideal.span {y-φ v} ∧
    pair (φ w) (y-φ v)*pair (φ w) (y+φ v)=Ideal.span {φ w} := by
  obtain ⟨a,inv⟩ := unit.exists_left_inv
  obtain ⟨i,j,k,b,bz⟩ := four u w (2*v) 0 (fun h hu hw hv _ =>
    CantorComposition.Input.reduction sf eq hu hw (odd.dvd_mul_left.mp hv))
  have e := congrArg φ eq;have be := congrArg φ bz;have iv := congrArg φ inv
  simp only [map_add,map_mul,map_sub,map_pow,map_one,map_zero,map_ofNat,mul_zero,add_zero] at e be iv
  apply principal _ _ _ _ (φ l) (φ a) (φ i) (φ j) (φ k) iv _ be
  linear_combination curve+e

end CantorReduction
#print axioms CantorReduction.generator
#print axioms CantorReduction.curveReduction
