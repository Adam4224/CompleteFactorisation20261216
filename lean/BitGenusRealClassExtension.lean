module

public import BitGenusInputRealConductorUnits
public import BitGenusInputNarrowClasses
public import Mathlib.NumberTheory.NumberField.ClassNumber

@[expose] public section

/-! Astra 6.2. Extension of the actual trace-order ideal classes to
the quadratic maximal order, with principal ideals and normalized
representatives made explicit. -/
noncomputable section
namespace BitGenusRealClassExtension

open NumberField LPPActualIdealClassGroups LPPIntegralTrace LPPTraceField
open LPPCMMajorOrder LPPWeilFieldModel LPPOrderIndex BitGenusInputRealConductorUnits
open BitGenusInputNarrowClasses
open scoped Polynomial Pointwise nonZeroDivisors
set_option maxHeartbeats 10000000
set_option maxRecDepth 15000
set_option synthInstance.maxHeartbeats 1500000
set_option synthInstance.maxSize 255
set_option autoImplicit false

variable {a b : ℤ} [Fact (Irreducible (TracePolynomial a b))]

local notation "F" => TraceOrder a b
local notation "O" => 𝓞 F
local notation "A" => RealOrder a b
local instance : Algebra A F := realScalars a b

theorem traceLift_commutes (r : A) :
    algebraMap O F (traceLift a b r)=algebraMap A F r := rfl

def extend (I : Submodule A F) : Submodule O F := Submodule.span O (I : Set F)

theorem extend_mem {I : Submodule A F} {x : F} (hx : x∈I) : x∈extend I :=
  Submodule.subset_span hx

theorem extend_mul (I J : Submodule A F) : extend (I*J)=extend I*extend J := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro z hz
    exact Submodule.mul_induction_on (C := fun z => z∈extend I*extend J) hz
      (fun x hx y hy => Submodule.mul_mem_mul (extend_mem hx) (extend_mem hy))
      (fun _ _ hx hy => Submodule.add_mem _ hx hy)
  · unfold extend
    rw [Submodule.span_mul_span]
    apply Submodule.span_mono
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact Submodule.mul_mem_mul hx hy

theorem extend_principal (w : F) : extend (Submodule.span A {w})=Submodule.span O {w} := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro z hz
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp hz
    apply Submodule.mem_span_singleton.mpr
    exact ⟨traceLift a b r,by
      rw [Algebra.smul_def,traceLift_commutes,←Algebra.smul_def]
      exact hr⟩
  · apply Submodule.span_le.mpr
    exact Set.singleton_subset_iff.mpr (extend_mem (Submodule.mem_span_singleton_self w))

theorem extend_one : extend (1:Submodule A F)=1 := by
  rw [Submodule.one_eq_span,extend_principal,Submodule.one_eq_span]

def extendIdeal : RealIdeals a b→*(Submodule O F)ˣ :=
  Units.map {toFun := extend, map_one' := extend_one, map_mul' := extend_mul}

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

def classAfterExtension : RealIdeals a b→*ClassGroup O :=
  (ClassGroup.mk F).comp (fractionalUnits.comp extendIdeal)

theorem principal_extension_trivial (x : Fˣ) :
    classAfterExtension (realPrincipalHom a b x)=1 := by
  change ClassGroup.mk _ (fractionalUnits (extendIdeal (realPrincipalHom a b x)))=1
  apply ClassGroup.mk_eq_one_iff.mpr
  exact ⟨⟨(x:F),extend_principal (x:F)⟩⟩

instance ordinaryNormal : (realPrincipalHom a b).range.Normal where
  conj_mem x hx y := by
    have e : y*x*y⁻¹=x := by rw [mul_comm y x,mul_assoc]; simp
    exact e.symm ▸ hx

instance ordinaryGroup : Group (ordinaryClasses a b) :=
  @QuotientGroup.Quotient.group (RealIdeals a b) Units.instGroup (realPrincipalHom a b).range ordinaryNormal

def classExtension : ordinaryClasses a b→*ClassGroup O :=
  QuotientGroup.lift (realPrincipalHom a b).range classAfterExtension (by
    rintro _ ⟨x,rfl⟩
    exact principal_extension_trivial x)

theorem normalized (z : classExtension.ker) :
    ∃ J : RealIdeals a b, (J:ordinaryClasses a b)=z.val ∧ extend (J:Submodule A F)=1 := by
  obtain ⟨I,hI⟩ := QuotientGroup.mk_surjective z.val
  have hz : classExtension (I:ordinaryClasses a b)=1 := hI.symm ▸ z.property
  have extClass : ClassGroup.mk _ (fractionalUnits (extendIdeal I))=1 := by
    simpa only [classExtension, QuotientGroup.lift_mk, classAfterExtension, MonoidHom.comp_apply] using hz
  obtain ⟨w,hw⟩ := ClassGroup.mk_eq_one_iff.mp extClass
  change extend (I:Submodule A F)=Submodule.span O {w} at hw
  have w0 : w≠0 := by
    intro zero
    rw [zero,Submodule.span_zero_singleton] at hw
    have h := extend_mul (I:Submodule A F) (↑I⁻¹:Submodule A F)
    have inv : (I:Submodule A F)*(↑I⁻¹:Submodule A F)=1 := I.val_inv
    rw [inv,extend_one,hw,Submodule.bot_mul] at h
    have mem : (1:F)∈(1:Submodule O F) := Submodule.one_le.mp le_rfl
    rw [h] at mem
    exact one_ne_zero ((Submodule.mem_bot O).mp mem)
  let u := Units.mk0 w w0
  let J := realPrincipalHom a b u⁻¹ * I
  refine ⟨J,?_,?_⟩
  · change QuotientGroup.mk' (realPrincipalHom a b).range (realPrincipalHom a b u⁻¹ * I)=_
    have hu : QuotientGroup.mk' (realPrincipalHom a b).range (realPrincipalHom a b u⁻¹)=1 :=
      (QuotientGroup.eq_one_iff (N := (realPrincipalHom a b).range) _).mpr ⟨u⁻¹,rfl⟩
    rw [map_mul,hu,one_mul]
    exact hI
  · change extend (Submodule.span A {(↑u⁻¹:F)}*(I:Submodule A F))=1
    rw [extend_mul,extend_principal,hw,Submodule.span_mul_span,Set.singleton_mul_singleton]
    change Submodule.span O {w⁻¹*w}=1
    rw [inv_mul_cancel₀ w0,Submodule.one_eq_span]

end BitGenusRealClassExtension

set_option linter.hashCommand false in
#print axioms BitGenusRealClassExtension.normalized
