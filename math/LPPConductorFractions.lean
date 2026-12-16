module

public import LPPPhysicalConductorCRT
public import LPPFiniteRingUnits

@[expose] public section

/-! Astra 6.2. Unit fractions respect the common primary decomposition
and removal of nilpotents. -/
noncomputable section
namespace LPPConductorFractions
open LPPFiniteRingRank LPPFiniteRingUnits
open scoped BigOperators
set_option maxHeartbeats 10000000
set_option maxRecDepth 13000

theorem ringEquiv {A B : Type*} [CommRing A] [CommRing B] (e : A≃+*B) :
    fraction A=fraction B := by
  unfold fraction
  rw [Nat.card_congr e.toEquiv,Nat.card_congr (Units.mapEquiv e.toMulEquiv).toEquiv]

def unitPi {I : Type*} (A : I→Type*) [∀ i,CommRing (A i)] :
    (∀ i,A i)ˣ ≃ ∀ i,(A i)ˣ where
  toFun u i :=
    { val := u.val i,
      inv := u.inv i,
      val_inv := congrFun u.val_inv i,
      inv_val := congrFun u.inv_val i }
  invFun u :=
    { val := fun i=>(u i).val,
      inv := fun i=>(u i).inv,
      val_inv := funext fun i=>(u i).val_inv,
      inv_val := funext fun i=>(u i).inv_val }
  left_inv _ := Units.ext rfl
  right_inv _ := funext fun _=>Units.ext rfl

theorem product {I : Type*} [Fintype I] (A : I→Type*) [∀ i,CommRing (A i)]
    [∀ i,Finite (A i)] : fraction (∀ i,A i)=∏ i,fraction (A i) := by
  classical
  letI (i : I) : Fintype (A i) := Fintype.ofFinite _
  letI (i : I) : Fintype (A i)ˣ := Fintype.ofFinite _
  unfold fraction
  rw [Nat.card_congr (unitPi A),Finset.prod_div_distrib,←Nat.cast_prod,←Nat.cast_prod]
  congr 2
  · simp only [Nat.card_eq_fintype_card,Fintype.card_pi]
  · simp only [Nat.card_eq_fintype_card,Fintype.card_pi]

theorem isUnit_iff {A B : Type*} [CommRing A] [CommRing B] (f : A→+*B) (onto : Function.Surjective f)
    (nil : ∀ x,f x=0→IsNilpotent x) (x : A) : IsUnit x ↔ IsUnit (f x) := by
  constructor
  · exact fun u=>u.map f.toMonoidHom
  · rintro ⟨u,hu⟩
    obtain ⟨y,hy⟩ := onto ((u⁻¹:Bˣ):B)
    have nilx := nil (x*y-1) (by
      rw [map_sub,map_mul,map_one,hy,←hu,Units.mul_inv,sub_self])
    have one := nilx.isUnit_add_one
    rw [sub_add_cancel] at one
    exact isUnit_of_mul_isUnit_left one

theorem nilpotent_kernel {A B : Type*} [CommRing A] [CommRing B] [Finite A] [Finite B]
    (f : A→+*B) (onto : Function.Surjective f) (nil : ∀ x,f x=0→IsNilpotent x) :
    fraction A=fraction B := by
  have u := isUnit_iff f onto nil
  let E := (unitSubEquiv A).trans ((Equiv.subtypeEquivRight u).trans
    ((restrictedFibreProduct f onto IsUnit).trans
      (Equiv.prodCongr (unitSubEquiv B).symm (Equiv.refl _))))
  have kernel : (Nat.card {x : A // f x=0}:ℝ)≠0 := by
    letI : Nonempty {x : A // f x=0} := ⟨⟨0,map_zero f⟩⟩
    exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  unfold fraction
  rw [Nat.card_congr E,Nat.card_congr (fibreProduct f onto),Nat.card_prod,Nat.card_prod,
    Nat.cast_mul,Nat.cast_mul,mul_div_mul_right _ _ kernel]

def reducedMap {A : Type*} [CommRing A] (B : Subring A) :
    B→+*B.map (LPPReducedIntersection.reduction (A:=A)) where
  toFun x:=⟨LPPReducedIntersection.reduction x.val,⟨x.val,x.property,rfl⟩⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

theorem subring_reduction {A : Type*} [CommRing A] [Finite A] (B : Subring A) :
    fraction B=fraction (B.map (LPPReducedIntersection.reduction (A:=A))) := by
  have onto : Function.Surjective (reducedMap B) := by
    rintro ⟨_,x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,rfl⟩
  haveI : Finite (B.map (LPPReducedIntersection.reduction (A:=A))) := Finite.of_surjective _ onto
  apply nilpotent_kernel (reducedMap B) onto
  intro x hx
  have h : x.val∈nilradical A := Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val hx)
  obtain ⟨m,hm⟩ := mem_nilradical.mp h
  exact ⟨m,Subtype.ext hm⟩

theorem reduction (A : Type*) [CommRing A] [Finite A] :
    fraction A=fraction (LPPReducedIntersection.Reduced A) := by
  letI : Finite (LPPReducedIntersection.Reduced A) := Finite.of_surjective
    (LPPReducedIntersection.reduction (A:=A)) Ideal.Quotient.mk_surjective
  apply nilpotent_kernel (LPPReducedIntersection.reduction (A:=A)) Ideal.Quotient.mk_surjective
  intro x hx
  exact mem_nilradical.mp (Ideal.Quotient.eq_zero_iff_mem.mp hx)

end LPPConductorFractions

set_option linter.hashCommand false in
#print axioms LPPConductorFractions.product

set_option linter.hashCommand false in
#print axioms LPPConductorFractions.subring_reduction
