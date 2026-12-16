module

public import LPPConductorElementary
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Ring.Pi

@[expose] public section

/-! Astra 6.2. LPP II (5.3) as an exact finite-ring count. The CRT is
applied to actual maximal ideals, so the formula includes nilpotent
and zero rings. -/
noncomputable section
namespace LPPFiniteRingUnits
open scoped BigOperators
set_option maxHeartbeats 4000000

variable (A : Type*) [CommRing A]

abbrev Max := {m : Ideal A // m.IsMaximal}
abbrev Residue (m : Max A) := A ⧸ m.val
abbrev Product := ∀m : Max A, Residue A m

noncomputable instance (m : Max A) : Field (Residue A m) := by
  letI : m.val.IsMaximal := m.property
  exact Ideal.Quotient.field m.val

instance maxFinite [Finite A] : Finite (Max A) := by
  letI : Finite (Ideal A) := Finite.of_injective (fun I : Ideal A=>(I:Set A)) SetLike.coe_injective
  infer_instance

noncomputable instance maxFintype [Finite A] : Fintype (Max A) := Fintype.ofFinite _

instance residueFinite [Finite A] (m : Max A) : Finite (Residue A m) :=
  Finite.of_surjective (Ideal.Quotient.mk m.val) Ideal.Quotient.mk_surjective

def fieldResidues : A→+* Product A where
  toFun x m := Ideal.Quotient.mk m.val x
  map_one' := funext fun m=>map_one (Ideal.Quotient.mk m.val)
  map_zero' := funext fun m=>map_zero (Ideal.Quotient.mk m.val)
  map_mul' x y := funext fun m=>map_mul (Ideal.Quotient.mk m.val) x y
  map_add' x y := funext fun m=>map_add (Ideal.Quotient.mk m.val) x y

theorem residues_surject [Finite A] : Function.Surjective (fieldResidues A) := by
  intro z
  obtain ⟨x,hx⟩ := Ideal.pi_quotient_surjective (I:=fun m : Max A=>m.val)
    (fun x y e=>Ideal.isCoprime_iff_sup_eq.mpr (x.property.coprime_of_ne y.property (fun h=>e (Subtype.ext h)))) z
  exact ⟨x,funext hx⟩

theorem unit_iff_all (x : A) :
    IsUnit x ↔ ∀ m : Max A,fieldResidues A x m≠0 := by
  constructor
  · intro u m
    exact (u.map (Ideal.Quotient.mk m.val).toMonoidHom).ne_zero
  · intro h
    by_contra bad
    obtain ⟨I,m,hx⟩ := exists_max_ideal_of_mem_nonunits bad
    exact h ⟨I,m⟩ (Ideal.Quotient.eq_zero_iff_mem.mpr hx)

variable {A} {B : Type*} [CommRing B]

def kernelTranslate (φ : A→+*B) (y : B) (z : A) (hz : φ z=y) :
    {x : A // φ x=0} ≃ {x : A // φ x=y} :=
  ⟨fun x=>⟨x.val+z,by rw [map_add,x.property,hz,zero_add]⟩,
    fun x=>⟨x.val-z,by rw [map_sub,x.property,hz,sub_self]⟩,
    fun x=>Subtype.ext (add_sub_cancel_right _ _),
    fun x=>Subtype.ext (sub_add_cancel _ _)⟩

def fibreProduct (φ : A→+*B) (onto : Function.Surjective φ) :
    A≃B × {x : A // φ x=0} :=
  (Equiv.sigmaFiberEquiv φ).symm.trans
    ((Equiv.sigmaCongrRight (fun y=>(kernelTranslate φ y (onto y).choose (onto y).choose_spec).symm)).trans
      (Equiv.sigmaEquivProd _ _))

def restrictedFibreProduct (φ : A→+*B) (onto : Function.Surjective φ) (P : B→Prop) :
    {x : A // P (φ x)} ≃ {y : B // P y} × {x : A // φ x=0} := by
  let assign := fun x : {x : A // P (φ x)} => (⟨φ x.val,x.property⟩ : {y : B // P y})
  let lift (y : {y : B // P y}) : {x : A // P (φ x)} :=
    ⟨(onto y.val).choose,(onto y.val).choose_spec.symm ▸ y.property⟩
  let E (y : {y : B // P y}) : {x : A // φ x=0} ≃ {x // assign x=y} :=
    (kernelTranslate φ y.val (lift y).val (onto y.val).choose_spec).trans
      ⟨fun x=>⟨⟨x.val,x.property.symm ▸ y.property⟩,Subtype.ext x.property⟩,
        fun x=>⟨x.val.val,congrArg Subtype.val x.property⟩,
        fun _=>rfl,fun _=>rfl⟩
  exact (Equiv.sigmaFiberEquiv assign).symm.trans
    ((Equiv.sigmaCongrRight (fun y=>(E y).symm)).trans (Equiv.sigmaEquivProd _ _))

variable (A)

def unitSubEquiv : Aˣ ≃ {x : A // IsUnit x} :=
  ⟨fun u=>⟨u,u.isUnit⟩,fun x=>x.property.unit,
    fun u=>Units.ext (IsUnit.unit_spec u.isUnit),fun x=>Subtype.ext (IsUnit.unit_spec x.property)⟩

def nonzeroEquiv :
    {x : Product A // ∀m,x m ≠ 0} ≃ ∀m : Max A,{x : Residue A m // x≠0} :=
  ⟨fun x m=>⟨x.val m,x.property m⟩,
    fun x=>⟨fun m=>(x m).val,fun m=>(x m).property⟩,
    fun _=>rfl,fun _=>rfl⟩

def goodProduct [Finite A] :
    Aˣ ≃ (∀m : Max A,{x : Residue A m // x≠0}) × {x : A // fieldResidues A x=0} :=
  (unitSubEquiv A).trans
    ((Equiv.subtypeEquivRight (fun x=>unit_iff_all A x)).trans
      ((restrictedFibreProduct (fieldResidues A) (residues_surject A) (fun x=>∀m,x m≠0)).trans
        (Equiv.prodCongr (nonzeroEquiv A) (Equiv.refl _))))

theorem nonzero_card (m : Max A) [Finite A] :
    Nat.card {x : Residue A m // x≠0}=Nat.card (Residue A m)-1 := by
  classical
  letI : Fintype (Residue A m) := Fintype.ofFinite _
  letI : Fintype {x : Residue A m // x=0} := Fintype.ofFinite _
  letI : Fintype {x : Residue A m // x≠0} := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  exact (Fintype.card_subtype_compl (fun x : Residue A m=>x=0)).trans
    (congrArg (Fintype.card (Residue A m)-·) (Fintype.card_subtype_eq 0))

theorem exact_count [Finite A] :
    Nat.card Aˣ * (∏m : Max A,Nat.card (Residue A m)) =
      Nat.card A * (∏m : Max A,(Nat.card (Residue A m)-1)) := by
  classical
  letI (m : Max A) : Fintype (Residue A m) := Fintype.ofFinite _
  letI (m : Max A) : Fintype {x : Residue A m // x≠0} := Fintype.ofFinite _
  letI : Fintype A := Fintype.ofFinite _
  letI : Fintype Aˣ := Fintype.ofFinite _
  letI : Fintype {x : A // fieldResidues A x=0} := Fintype.ofFinite _
  have all := Fintype.card_congr (fibreProduct (fieldResidues A) (residues_surject A))
  have good := Fintype.card_congr (goodProduct A)
  rw [Fintype.card_prod,Fintype.card_pi] at all good
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,all,good]
  simp only [←Nat.card_eq_fintype_card,nonzero_card]
  ring

theorem exact_ratio [Finite A] :
    (Nat.card Aˣ:ℝ)/Nat.card A =
      ∏m : Max A,(1-1/(Nat.card (Residue A m):ℝ)) := by
  classical
  have pos (m : Max A) : 0<Nat.card (Residue A m) := Nat.card_pos
  have e (m : Max A) : 1-1/(Nat.card (Residue A m):ℝ)=
      (((Nat.card (Residue A m)-1:ℕ):ℝ)/(Nat.card (Residue A m):ℝ)) := by
    rw [Nat.cast_sub (pos m),Nat.cast_one,sub_div,div_self (Nat.cast_ne_zero.mpr (pos m).ne')]
  have ap : (0:ℝ)<Nat.card A := Nat.cast_pos.mpr Nat.card_pos
  have mp : (0:ℝ)<∏m : Max A,(Nat.card (Residue A m):ℝ) :=
    Finset.prod_pos (fun m _=>Nat.cast_pos.mpr (pos m))
  calc
    _ = (∏m : Max A,((Nat.card (Residue A m)-1:ℕ):ℝ)) /
        (∏m : Max A,(Nat.card (Residue A m):ℝ)) := by
      apply (div_eq_div_iff ap.ne' mp.ne').mpr
      exact_mod_cast (exact_count A).trans (Nat.mul_comm _ _)
    _ = _ := by
      rw [←Finset.prod_div_distrib]
      exact Finset.prod_congr rfl (fun m _=>(e m).symm)

end LPPFiniteRingUnits

set_option linter.hashCommand false in
#print axioms LPPFiniteRingUnits.exact_ratio
