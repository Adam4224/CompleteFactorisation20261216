module

public import LPPConductorPicardLattice
public import Mathlib.NumberTheory.NumberField.ClassNumber

@[expose] public section

/-! Astra 6.2. Extend the physical quartic ideal classes to the maximal
order of the actual quartic field. Conductor lattices extend to the unit
ideal, so the two physical class maps form a complex. -/
noncomputable section
namespace LPPConductorPicardExtension
open NumberField LPPActualPicard LPPActualConductor LPPIntegralClass
open LPPWeilBox LPPWeilFieldModel LPPQuarticRealSubfield LPPTraceField
open LPPPicardNormKernel LPPActualIdealClassGroups LPPConductorPicardLattice
open scoped Polynomial Pointwise nonZeroDivisors
set_option maxHeartbeats 12000000
set_option maxRecDepth 15800
set_option synthInstance.maxHeartbeats 1700000
set_option synthInstance.maxSize 255
set_option autoImplicit false

variable {p : ℕ} {a b : ℤ}
  [Fact (Irreducible (Quartic p a b))] [Fact (Irreducible (TracePolynomial a b))]
variable (R : Regular p a b)

local notation "F" => QuarticField p a b
local notation "O" => 𝓞 F
local notation "Q" => ConductorAlgebra R

def outCM : CM p a b→+*F :=
  (quarticEquiv R.large R.box R.regular).symm.toRingEquiv.toRingHom

theorem out_toCM (x : O) : outCM R (toCM R x)=algebraMap O F x := by
  let E := quarticEquiv R.large R.box R.regular
  change E.symm (E (algebraMap O F x))=algebraMap O F x
  exact E.symm_apply_apply _

def extend (I : RSpace p a b) : Submodule O F :=
  Submodule.span O ((outCM R) '' (I : Set (CM p a b)))

def contract (J : Submodule O F) : RSpace p a b where
  carrier := {x | outCM R x∈J}
  zero_mem' := by change outCM R 0∈J; rw [map_zero]; exact J.zero_mem
  add_mem' := by
    intro x y hx hy
    change outCM R (x+y)∈J
    rw [map_add]
    exact J.add_mem hx hy
  smul_mem' := by
    intro r x h
    change outCM R (r • x)∈J
    rw [Algebra.smul_def,map_mul,←toCM_order R r,out_toCM,←Algebra.smul_def]
    exact J.smul_mem (liftOrder R r) h

theorem extend_mem (I : RSpace p a b) (x : CM p a b) (hx : x∈I) : outCM R x∈extend R I :=
  Submodule.subset_span ⟨x,hx,rfl⟩

theorem extend_le_iff (I : RSpace p a b) (J : Submodule O F) :
    extend R I≤J ↔ I≤contract R J := by
  constructor
  · intro h x hx
    exact h (extend_mem R I x hx)
  · intro h
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    exact h hx

theorem extend_mul (I J : RSpace p a b) : extend R (I*J)=extend R I*extend R J := by
  apply le_antisymm
  · apply (extend_le_iff R _ _).mpr
    apply Submodule.mul_le.mpr
    intro x hx y hy
    change outCM R (x*y)∈extend R I*extend R J
    rw [map_mul]
    exact Submodule.mul_mem_mul (extend_mem R I x hx) (extend_mem R J y hy)
  · unfold extend
    rw [Submodule.span_mul_span]
    apply Submodule.span_mono
    rintro _ ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨x*y,Submodule.mul_mem_mul hx hy,map_mul _ _ _⟩

theorem extend_principal (x : CM p a b) :
    extend R (principal x)=Submodule.span O {outCM R x} := by
  apply le_antisymm
  · apply (extend_le_iff R _ _).mpr
    intro y hy
    obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hy
    change outCM R (r • x) ∈ Submodule.span O {outCM R x}
    rw [Algebra.smul_def,map_mul,←toCM_order R r,out_toCM,←Algebra.smul_def]
    exact Submodule.smul_mem _ (liftOrder R r) (Submodule.subset_span (Set.mem_singleton _))
  · apply Submodule.span_le.mpr
    intro y hy
    obtain rfl := Set.mem_singleton_iff.mp hy
    exact extend_mem R (principal x) x (Submodule.subset_span (Set.mem_singleton _))

theorem extend_one : extend R (1:RSpace p a b)=1 := by
  rw [←principal_one,extend_principal,map_one,Submodule.one_eq_span]

def extendIdeal : Ideals p a b→*(Submodule O F)ˣ :=
  Units.map {toFun := extend R, map_one' := extend_one R, map_mul' := extend_mul R}

def asFractional (I : (Submodule O F)ˣ) : FractionalIdeal O⁰ F :=
  ⟨(I:Submodule O F),FractionalIdeal.isFractional_of_fg (Submodule.fg_unit I)⟩

def fractionalUnits : (Submodule O F)ˣ→*(FractionalIdeal O⁰ F)ˣ where
  toFun I := Units.mkOfMulEqOne (asFractional I) (asFractional I⁻¹) (by
    apply FractionalIdeal.coeToSubmodule_injective
    change ((asFractional I*asFractional I⁻¹:FractionalIdeal O⁰ F):Submodule O F)=
      ((1:FractionalIdeal O⁰ F):Submodule O F)
    rw [FractionalIdeal.coe_mul,FractionalIdeal.coe_one]
    exact I.val_inv)
  map_one' := by
    apply Units.ext
    apply FractionalIdeal.coeToSubmodule_injective
    change (asFractional (1:(Submodule O F)ˣ):Submodule O F)=
      ((1:FractionalIdeal O⁰ F):Submodule O F)
    rw [FractionalIdeal.coe_one]
    rfl
  map_mul' I J := by
    apply Units.ext
    apply FractionalIdeal.coeToSubmodule_injective
    change (asFractional (I*J):Submodule O F)=
      ((asFractional I*asFractional J:FractionalIdeal O⁰ F):Submodule O F)
    rw [FractionalIdeal.coe_mul]
    rfl

def classAfterExtension : Ideals p a b→*ClassGroup O :=
  (ClassGroup.mk F).comp (fractionalUnits.comp (extendIdeal R))

theorem principal_extension_trivial (x : (CM p a b)ˣ) :
    classAfterExtension R (principalHom p a b x)=1 := by
  change ClassGroup.mk F (fractionalUnits (extendIdeal R (principalHom p a b x)))=1
  apply ClassGroup.mk_eq_one_iff.mpr
  exact ⟨⟨outCM R (x:CM p a b),extend_principal R _⟩⟩

def classExtension : PicGroup p a b→*ClassGroup O :=
  QuotientGroup.lift (principalHom p a b).range (classAfterExtension R) (by
    rintro _ ⟨x,rfl⟩
    exact principal_extension_trivial R x)

theorem extend_lattice (u : Qˣ) : extend R (lattice R u)=1 := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨x,_,rfl⟩,rfl⟩
    rw [out_toCM]
    exact Submodule.algebraMap_mem x
  · apply Submodule.one_le.mpr
    let J : Ideal O := Submodule.comap (Algebra.linearMap O F) (extend R (lattice R u))
    have le : Ideal.span {x : O | admissible R u x}≤J := by
      apply Ideal.span_le.mpr
      intro x hx
      change algebraMap O F x∈extend R (lattice R u)
      rw [←out_toCM R x]
      exact extend_mem R _ _ (lift_mem_lattice R u x hx)
    have h : (1:O)∈J := le (by simp only [spans_maximal,Submodule.mem_top])
    change algebraMap O F (1:O)∈extend R (lattice R u) at h
    simpa only [map_one] using h

theorem extension_classMap_trivial (u : Qˣ) : classExtension R (classMap R u)=1 := by
  change classExtension R ((idealMap R u : Ideals p a b):PicGroup p a b)=1
  rw [classExtension,QuotientGroup.lift_mk]
  change ClassGroup.mk F (fractionalUnits (extendIdeal R (idealMap R u)))=1
  apply ClassGroup.mk_eq_one_iff.mpr
  refine ⟨⟨1,?_⟩⟩
  change extend R (lattice R u)=Submodule.span O ({1}:Set F)
  rw [extend_lattice,Submodule.one_eq_span]

theorem conductor_range_le_ker : (classMap R).range≤(classExtension R).ker := by
  rintro _ ⟨u,rfl⟩
  exact extension_classMap_trivial R u

end LPPConductorPicardExtension

set_option linter.hashCommand false in
#print axioms LPPConductorPicardExtension.conductor_range_le_ker
