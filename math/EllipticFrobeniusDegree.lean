module

public import EllipticCoordinateIsomorphism
public import Mathlib.FieldTheory.PurelyInseparable.Tower
public import Mathlib.Algebra.CharP.IntermediateField

@[expose] public section

/-! Astra 6.2. The p-power map on the literal elliptic function field has
degree p. The abscissa generates the extension of the Frobenius image.
Its non-pth-power property follows from the norm degree at infinity. -/
noncomputable section
namespace EllipticFrobeniusDegree
open Polynomial EllipticAffinePoleShape EllipticCoordinateIsomorphism
open WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing
open scoped Polynomial IntermediateField
set_option maxHeartbeats 11000000
set_option maxRecDepth 12500

section Field
variable {K : Type*} [Field K]

abbrev xField (W : WeierstrassCurve.Affine K) : W.FunctionField :=
  algebraMap W.CoordinateRing W.FunctionField (x W)

abbrev yField (W : WeierstrassCurve.Affine K) : W.FunctionField :=
  algebraMap W.CoordinateRing W.FunctionField (y W)

def constantField (W : WeierstrassCurve.Affine K) : K→+*W.FunctionField :=
  (algebraMap W.CoordinateRing W.FunctionField).comp (algebraMap K W.CoordinateRing)

/-- The abscissa has pole order two and therefore cannot be an n-th power
for any integer n at least three. The proof differentiates no function. -/
theorem x_not_power (W : WeierstrassCurve.Affine K) {n : ℕ} (hn : 2<n) (z : W.FunctionField) :
    z^n≠xField W := by
  intro hx
  let R:=W.CoordinateRing
  let F:=W.FunctionField
  let f : R→+*F := algebraMap _ _
  have inj := IsFractionRing.injective R F
  obtain ⟨⟨a,b⟩,h⟩ := IsLocalization.surj (nonZeroDivisors R) z
  change z*f b.1=f a at h
  have b0 : b.val≠0 := mem_nonZeroDivisors_iff_ne_zero.mp b.2
  have power := congrArg (fun y : F=>y^n) h
  simp only [mul_pow,←map_pow,hx] at power
  have relation : x W*b.val^n=a^n := inj (by simpa only [map_mul,map_pow] using power)
  let N : R→*K[X] := Algebra.norm K[X]
  have unit (tw : R) (non : tw≠0) : N tw≠0 :=
    (Algebra.norm_ne_zero_iff_of_basis (CoordinateRing.basis W)).mpr non
  have normed := congrArg N relation
  have q : (N (x W)).natDegree=2 := (length_norm (x_nonzero W)).symm.trans (length_x W)
  simp only [map_mul,map_pow] at normed
  have deg := congrArg (fun f : K[X]=>f.natDegree) normed
  change (N (x W) * N b.val ^ n).natDegree=(N a^n).natDegree at deg
  rw [natDegree_mul (unit _ (x_nonzero W)) (pow_ne_zero _ (unit _ b0)),natDegree_pow,natDegree_pow,q] at deg
  have d1 : n∣2+(N b.val).natDegree*n := by rw [mul_comm (N b.val).natDegree n,deg]; exact dvd_mul_right _ _
  have d2 : n∣(N b.val).natDegree*n := dvd_mul_left _ _
  have h2 : n∣2 := by simpa only [Nat.add_sub_cancel] using Nat.dvd_sub d1 d2
  exact (not_le_of_gt hn) (Nat.le_of_dvd (by decide) h2)
end Field

section Prime
variable {p : ℕ} [Fact p.Prime] (a b : ZMod p)

abbrev FieldAt := (curve a b).FunctionField

local instance fieldExpChar : ExpChar (FieldAt a b) p :=
  expChar_of_injective_ringHom (constantField (curve a b)).injective p

/-- The actual subfield of `p`th powers in the native function field. -/
def image : Subfield (FieldAt a b) := (frobenius (FieldAt a b) p).fieldRange

lemma mem_image_pow (z : FieldAt a b) : z^p∈image a b :=
  RingHom.mem_fieldRange.mpr ⟨z,rfl⟩

lemma const_mem_image (c : ZMod p) : constantField (curve a b) c∈image a b := by
  have e : (constantField (curve a b) c)^p=constantField (curve a b) c := by
    rw [←map_pow,ZMod.pow_card]
  exact e ▸ mem_image_pow a b (constantField (curve a b) c)

/-- The abscissa generates the actual function field over its Frobenius image. -/
theorem adjoin_abscissa (p2 : 2<p) :
    IntermediateField.adjoin (image a b) ({xField (curve a b)}:Set (FieldAt a b))=⊤ := by
  let W:=curve a b
  let E:=FieldAt a b
  let D:=image a b
  let L : IntermediateField D E := IntermediateField.adjoin D ({xField W}:Set E)
  let f : W.CoordinateRing→+*E := algebraMap _ _
  let X₀:=xField W
  let Y₀:=yField W
  have mx : X₀∈L := IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
  have lift (z : E) (hz : z∈D) : z∈L := L.algebraMap_mem ⟨z,hz⟩
  have const (c : ZMod p) : constantField W c∈L := lift _ (const_mem_image a b c)
  have ordinaryEq : Y₀^2=X₀^3+constantField W a*X₀+constantField W b := by
    have eq := congrArg f (equation a b)
    simpa only [map_pow,map_add,map_mul] using! eq
  have sq : Y₀^2∈L := by
    rw [ordinaryEq]
    exact L.add_mem (L.add_mem (pow_mem mx (3:ℕ)) (L.mul_mem (const a) mx)) (const b)
  have odd := Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two (by omega))
  have index : p=1+2*((p-1)/2) := by omega
  have my : Y₀∈L := by
    have h : Y₀^p=Y₀*(Y₀^2)^((p-1)/2) := by
      calc
        Y₀^p = Y₀^(1+2*((p-1)/2)) := congrArg (fun n : ℕ => Y₀^n) index
        _ = _ := by rw [pow_add,pow_one,pow_mul]
    have ny : Y₀≠0 := by
      intro hz
      exact y_nonzero W ((IsFractionRing.injective W.CoordinateRing E) (hz.trans f.map_zero.symm))
    have nc : (Y₀^2)^((p-1)/2)≠0 := pow_ne_zero _ (pow_ne_zero _ ny)
    have eq := (div_eq_iff nc).mpr h
    rw [←eq]
    exact L.div_mem (lift _ (mem_image_pow a b Y₀)) (pow_mem sq ((p-1)/2))
  have base_mem (P : (ZMod p)[X]) : f (base W P)∈L := by
    refine Polynomial.induction_on' P (fun P Q hp hq=>?_) (fun j c=>?_)
    · simpa only [map_add] using L.add_mem hp hq
    · rw [←C_mul_X_pow_eq_monomial,map_mul,map_pow,map_mul,map_pow,const_base]
      rw [←x_base]
      exact L.mul_mem (const c) (pow_mem mx j)
  have coord_mem (z : W.CoordinateRing) : f z∈L := by
    obtain ⟨P,Q,h⟩:=exists_smul_basis_eq z
    change write W P Q=z at h
    rw [←h,write_algebra,map_add,map_mul]
    exact L.add_mem (base_mem P) (L.mul_mem (base_mem Q) my)
  apply top_unique
  intro z _
  obtain ⟨⟨g,h⟩,eq⟩:=IsLocalization.surj (nonZeroDivisors W.CoordinateRing) z
  change z*f h.1=f g at eq
  have hn : h.val≠0 := mem_nonZeroDivisors_iff_ne_zero.mp h.2
  have fn : f h.val≠0 := fun e=>hn ((IsFractionRing.injective W.CoordinateRing E) (e.trans f.map_zero.symm))
  rw [←(div_eq_iff fn).mpr eq.symm]
  exact L.div_mem (coord_mem _) (coord_mem _)

/-- The Frobenius degree is exactly p on the actual short-model function
field. This uses the coordinate algebra and its norm, without an isogeny
hypothesis or a Tate module. -/
theorem degree (p2 : 2<p) : Module.finrank (image a b) (FieldAt a b)=p := by
  let D:=image a b
  let E:=FieldAt a b
  let w:=xField (curve a b)
  have dp : ExpChar D p := (Subfield.subtype D).expChar (Subfield.subtype D).injective p
  letI : ExpChar D p := dp
  have pure : IsPurelyInseparable D E := by
    rw [isPurelyInseparable_iff_pow_mem D p]
    intro z
    refine ⟨1,⟨z^p,mem_image_pow a b z⟩,?_⟩
    change z^p=z^(p^1)
    rw [pow_one]
  letI : IsPurelyInseparable D E := pure
  have wn : w∉D := by
    intro h
    obtain ⟨z,e⟩:=RingHom.mem_fieldRange.mp h
    exact x_not_power (curve a b) p2 z e
  have integral : IsIntegral D w := IsPurelyInseparable.isIntegral' D w
  obtain ⟨n,y,h⟩:=IsPurelyInseparable.minpoly_eq_X_pow_sub_C (F:=D) p w
  have n0 : 0<n := by
    by_contra! e
    have enz : n=0 := by omega
    have z := minpoly.aeval D w
    rw [h,enz,pow_zero,pow_one,map_sub,aeval_X,aeval_C,sub_eq_zero] at z
    exact wn (z.symm ▸ y.2)
  have lower : p≤p^n := by
    conv_lhs => rw [←pow_one p]
    exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos n0
  let v : D := ⟨w^p,mem_image_pow a b w⟩
  have poly : aeval w ((X:D[X])^p-C v)=0 := by
    rw [map_sub,map_pow,aeval_X,aeval_C]
    exact sub_self _
  have div := minpoly.dvd D w poly
  have bdeg := natDegree_le_of_dvd div (X_pow_sub_C_ne_zero (by omega : 0<p) v)
  rw [h,natDegree_X_pow_sub_C,natDegree_X_pow_sub_C] at bdeg
  have degree_exact : (minpoly D w).natDegree=p := by
    rw [h,natDegree_X_pow_sub_C]
    omega
  have eq := (IntermediateField.adjoin.finrank integral).trans degree_exact
  rw [show IntermediateField.adjoin D ({w}:Set E)=⊤ from adjoin_abscissa a b p2,
    IntermediateField.finrank_top'] at eq
  exact eq

end Prime
end EllipticFrobeniusDegree
set_option linter.hashCommand false in
#print axioms EllipticFrobeniusDegree.x_not_power
set_option linter.hashCommand false in
#print axioms EllipticFrobeniusDegree.degree
