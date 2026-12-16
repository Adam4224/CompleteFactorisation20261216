module

public import BitGenusNormCoordinates
public import LPPPolarizedInvolution

@[expose] public section

/-! Astra 6.2. The relative determinant ideal over a quadratic order.
Its extension is the product with the conjugate for every pair of integral
ideals whose product has a nonzero generator in the base ring. -/
noncomputable section
namespace BitGenusNormIdeals
open LPPQuadraticOrder BitGenusNormCoordinates
open scoped Pointwise
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A : Type*} [CommRing A] [Nontrivial A] (t n : A)
local notation "B" => Order t n
local notation "m" => algebraMap A B
local notation "w" => gen t n

def minors (I : Ideal B) : Set A := {d | ∃ x∈I, ∃ y∈I, determinant t n x y=d}
def normIdeal (I : Ideal B) : Ideal A := Ideal.span (minors t n I)

theorem mapped_minor (I : Ideal B) {x y : B} (hx : x∈I) (hy : y∈I) :
    m (determinant t n x y) ∈ Ideal.map m (normIdeal t n I) :=
  Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨x,hx,y,hy,rfl⟩)

variable (bar : Order t n →+* Order t n) (barEq : ∀ y : Order t n, bar y=conjugate t n y)

include barEq in
theorem product_le (I : Ideal B) :
    I * I.map bar ≤ (normIdeal t n I).map m := by
  apply Ideal.mul_le.mpr
  intro x hx y hy
  let T := (normIdeal t n I).map m
  have along (z : B) (hz : z∈I) : x*bar z∈T := by
    rw [barEq,times_conjugate]
    exact T.sub_mem (mapped_minor t n I hx (I.mul_mem_left _ hz))
      (T.mul_mem_right _ (mapped_minor t n I hx hz))
  rw [Ideal.map] at hy
  refine Submodule.span_induction (p:=fun z _ => x*z∈T) ?_ ?_ ?_ ?_ hy
  · intro v hv
    obtain ⟨z,hz,rfl⟩ := hv; exact along z hz
  · change x*0∈T
    rw [mul_zero]; exact T.zero_mem
  · intro u v _ _ hu hv
    rw [mul_add]; exact T.add_mem hu hv
  · intro c v _ hv
    change x*(c*v)∈T
    rw [mul_left_comm]
    exact T.mul_mem_left c hv

theorem top_divisible {z : B} (d : A) (hz : z∈Ideal.span ({m d} : Set B)) :
    d ∣ coordinate t n z 1 := by
  obtain ⟨s,rfl⟩ := Ideal.mem_span_singleton.mp hz
  refine ⟨coordinate t n s 1,?_⟩
  change (basis t n).repr (m d*s) 1=d*(basis t n).repr s 1
  rw [←Algebra.smul_def,LinearEquiv.map_smul,Finsupp.smul_apply,smul_eq_mul]

theorem determinants_le (I J : Ideal B) (d : A) (h : I*J≤Ideal.span ({m d} : Set B)) :
    normIdeal t n I * normIdeal t n J ≤ Ideal.span ({d*d} : Set A) := by
  rw [normIdeal,normIdeal,Ideal.span_mul_span',Ideal.span_le]
  rintro _ ⟨_,⟨x,hx,y,hy,rfl⟩,_,⟨u,hu,v,hv,rfl⟩,rfl⟩
  change determinant t n x y * determinant t n u v ∈ Ideal.span ({d*d} : Set A)
  rw [determinant_product,Ideal.mem_span_singleton]
  exact dvd_sub (mul_dvd_mul (top_divisible t n d (h (Ideal.mul_mem_mul hx hv)))
    (top_divisible t n d (h (Ideal.mul_mem_mul hy hu))))
    (mul_dvd_mul (top_divisible t n d (h (Ideal.mul_mem_mul hx hu)))
    (top_divisible t n d (h (Ideal.mul_mem_mul hy hv))))

private theorem cancel_sandwich {S : Type*} [CommRing S] [IsDomain S] {I J P Q : Ideal S}
    (left : I≤P) (right : J≤Q) {c : S} (nonzero : c≠0)
    (product : I*J=Ideal.span ({c} : Set S)) (bound : P*Q≤I*J) : P=I := by
  have le : P*J≤I*J := (mul_le_mul_right right P).trans bound
  have both : (I*J)*P≤(I*J)*I := by
    calc
      _ = (P*J)*I := by ac_rfl
      _ ≤ (I*J)*I := mul_le_mul_left le I
  rw [product] at both
  exact le_antisymm ((Ideal.span_singleton_mul_right_mono nonzero).mp both) left

include barEq in
theorem exact_norm [IsDomain B] (I J : Ideal B) (d : A) (nonzero : m d ≠ 0)
    (fixed : bar (m d)=m d) (prod : I*J=Ideal.span ({m d} : Set B)) :
    (normIdeal t n I).map m = I * I.map bar := by
  have idealProduct : (I*I.map bar)*(J*J.map bar)=Ideal.span ({m d*m d}:Set B) := by
    calc
      _ = (I*J)*((I*J).map bar) := by rw [Ideal.map_mul]; ac_rfl
      _ = _ := by rw [prod,Ideal.map_span,Set.image_singleton,fixed,Ideal.span_singleton_mul_span_singleton]
  apply cancel_sandwich (product_le t n bar barEq I) (product_le t n bar barEq J)
    (mul_ne_zero nonzero nonzero) idealProduct
  rw [←Ideal.map_mul,idealProduct]
  have h := Ideal.map_mono (f:=m) (determinants_le t n I J d prod.le)
  rwa [Ideal.map_span,Set.image_singleton,map_mul] at h

end BitGenusNormIdeals
set_option linter.hashCommand false in
#print axioms BitGenusNormIdeals.exact_norm
