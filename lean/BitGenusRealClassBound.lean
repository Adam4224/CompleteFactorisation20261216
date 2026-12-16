module

public import BitGenusRealResidueLattices

@[expose] public section

/-! Astra 6.2. The upper bound for the real trace-order class number
needed in the relative Picard estimate. The class-extension kernel
injects into the residue unit quotient. An upper bound needs neither
surjectivity of class extension nor realization of every residue class. -/
noncomputable section
namespace BitGenusRealClassBound

open NumberField LPPActualPicard LPPActualConductor LPPActualIdealClassGroups
open LPPIntegralTrace LPPTraceField LPPCMMajorOrder LPPWeilFieldModel LPPWeilBox
open BitGenusInputNarrowClasses BitGenusInputRealConductorUnits
open BitGenusRealClassExtension BitGenusRealResidueLattices
open scoped Polynomial nonZeroDivisors
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 1500000
set_option synthInstance.maxSize 255
set_option autoImplicit false

variable {p : ℕ} {a b : ℤ}
  [Fact (Irreducible (Quartic p a b))] [Fact (Irreducible (TracePolynomial a b))]
variable (R : Regular p a b)

local notation "F" => TraceOrder a b
local notation "O" => 𝓞 F
local notation "A" => RealOrder a b
local notation "B" => (realIntegers R)
local notation "C" => (realResidues R)
local notation "Q" => ConductorAlgebra R
local notation "ι" => algebraMap O F
local instance : Algebra A F := realScalars a b
local instance : Algebra C B := (residueInclusion R).toAlgebra

def maximalUnits : Oˣ→*Bˣ := Units.map (reduce R).toMonoidHom

def residueUnits : Cˣ→*Bˣ := Units.map (residueInclusion R).toMonoidHom

def denominator : Subgroup Bˣ := (maximalUnits R).range ⊔ (residueUnits R).range

private theorem scaled_mem (w u : Bˣ) (d : Cˣ) (x : B) :
    (w:B)*x∈Submodule.span C {(w*residueUnits R d*u:Bˣ).val} ↔
      x∈Submodule.span C {(u:B)} := by
  let f := algebraMap C B
  have val : (w*residueUnits R d*u:Bˣ).val=(w:B)*f (d:C)*(u:B) := rfl
  simp only [Submodule.mem_span_singleton,Algebra.smul_def,val]
  constructor
  · rintro ⟨c,h⟩
    refine ⟨c*(d:C),w.isUnit.mul_left_cancel ?_⟩
    rw [map_mul]
    calc
      (w:B)*(f c*f (d:C)*(u:B)) = f c*((w:B)*f (d:C)*(u:B)) := by ring
      _ = _ := h
  · rintro ⟨c,h⟩
    have cancel : f (↑d⁻¹:C)*f (d:C)=1 := by rw [←map_mul,d.inv_mul,map_one]
    refine ⟨c*(↑d⁻¹:C),?_⟩
    rw [map_mul]
    calc
      f c*f (↑d⁻¹:C)*((w:B)*f (d:C)*(u:B)) =
          (f (↑d⁻¹:C)*f (d:C))*((w:B)*(f c*(u:B))) := by ring
      _ = _ := by rw [cancel,one_mul,h]

theorem class_eq_of_generators (I J : RealIdeals a b)
    (iOne : extend (I:Submodule A F)=1) (jOne : extend (J:Submodule A F)=1)
    (u v : Bˣ) (iRes : residues R (I:Submodule A F)=Submodule.span C {(u:B)})
    (jRes : residues R (J:Submodule A F)=Submodule.span C {(v:B)})
    (e : (u : Bˣ ⧸ denominator R) = (v : Bˣ ⧸ denominator R)) :
    (I:ordinaryClasses a b)=(J:ordinaryClasses a b) := by
  have eqQuot : QuotientGroup.mk' (denominator R) (v*u⁻¹)=1 := by
    rw [map_mul,map_inv,QuotientGroup.mk'_apply,QuotientGroup.mk'_apply,e]
    exact mul_inv_cancel _
  have belongs := (QuotientGroup.eq_one_iff (N := denominator R) _).mp eqQuot
  obtain ⟨_,⟨w,rfl⟩,_,⟨d,rfl⟩,factor⟩ := Subgroup.mem_sup.mp belongs
  have vEq : v=maximalUnits R w*residueUnits R d*u := by
    rw [factor,mul_assoc]
    have cancel : u⁻¹*u=1 := inv_mul_cancel u
    rw [cancel,mul_one]
  have step (x : O) : ι ((w:O)*x)∈(J:Submodule A F) ↔ ι x∈(I:Submodule A F) := by
    rw [←residue_mem_iff R _ jOne,←residue_mem_iff R _ iOne,jRes,iRes,map_mul,vEq]
    exact scaled_mem R (maximalUnits R w) u d (reduce R x)
  let wF := Units.map (algebraMap O F).toMonoidHom w
  have rep : (J:Submodule A F)=Submodule.span A {(wF:F)}*(I:Submodule A F) := by
    ext y
    rw [Submodule.mem_span_singleton_mul]
    constructor
    · intro hy
      obtain ⟨z,hz⟩ := integral_of_normalized _ jOne hy
      let x := (↑w⁻¹:O)*z
      have wx : (w:O)*x=z := by simp [x,←mul_assoc]
      have xi : ι x∈(I:Submodule A F) := (step x).mp (by rw [wx,hz]; exact hy)
      exact ⟨ι x,xi,by change ι (w:O)*ι x=y; rw [←map_mul,wx,hz]⟩
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨z,hz⟩ := integral_of_normalized _ iOne hx
      have zj := (step z).mpr (hz.symm ▸ hx)
      rw [map_mul,hz] at zj
      exact zj
  have j : J=realPrincipalHom a b wF * I := Units.ext rep
  rw [j]
  change (I:ordinaryClasses a b)=QuotientGroup.mk' (realPrincipalHom a b).range
    (realPrincipalHom a b wF * I)
  have principal : QuotientGroup.mk' (realPrincipalHom a b).range (realPrincipalHom a b wF)=1 :=
    (QuotientGroup.eq_one_iff (N := (realPrincipalHom a b).range) _).mpr ⟨wF,rfl⟩
  rw [map_mul,principal,one_mul]
  rfl

def kernelGenerators (z : (classExtension (a:=a) (b:=b)).ker) : Bˣ :=
  (residue_unit_generator R (normalized z).choose (normalized z).choose_spec.2).choose

theorem kernel_injection : Function.Injective
    (fun z : (classExtension (a:=a) (b:=b)).ker => (kernelGenerators R z:Bˣ ⧸ denominator R)) := by
  intro z w eq
  obtain ⟨iz,zOne⟩ := (normalized z).choose_spec
  obtain ⟨iw,wOne⟩ := (normalized w).choose_spec
  have e := class_eq_of_generators R (normalized z).choose (normalized w).choose zOne wOne _ _
    (residue_unit_generator R _ zOne).choose_spec (residue_unit_generator R _ wOne).choose_spec eq
  exact Subtype.ext (iz.symm.trans (e.trans iw))

theorem denominator_card : Nat.card (denominator R) =
    Nat.card Cˣ * (traceOrderUnits a b).range.index := by
  let f : Bˣ→*Qˣ := Units.map (realIntegers R).subtype.toMonoidHom
  have inj : Function.Injective f := fun _ _ e => Units.ext (Subtype.val_injective (congrArg Units.val e))
  have map : (denominator R).map f =
      (realMaximalReduction R).range ⊔ (realOrderReduction R).range := by
    unfold denominator
    rw [Subgroup.map_sup,MonoidHom.map_range,MonoidHom.map_range]
    have aeq : f.comp (maximalUnits R)=realMaximalReduction R :=
      MonoidHom.ext (fun _ => Units.ext rfl)
    have beq : f.comp (residueUnits R)=realOrderReduction R :=
      MonoidHom.ext (fun _ => Units.ext rfl)
    rw [aeq,beq]
  rw [←subgroup_cardinality R,←map]
  exact Nat.card_congr ((denominator R).equivMapOfInjective f inj).toEquiv

theorem upper : Nat.card (ordinaryClasses a b) * (traceOrderUnits a b).range.index * Nat.card Cˣ ≤
    Nat.card (ClassGroup O) * Nat.card Bˣ := by
  letI : Finite Q := quotientFinite R
  letI : Finite B := Finite.of_injective Subtype.val Subtype.val_injective
  have cap : Nat.card (classExtension (a:=a) (b:=b)).ker ≤ (denominator R).index :=
    Nat.card_le_card_of_injective _ (kernel_injection R)
  have h := (classExtension (a:=a) (b:=b)).ker.card_mul_index
  rw [Subgroup.index_ker] at h
  have rangeCap : Nat.card (Set.range (classExtension (a:=a) (b:=b))) ≤ Nat.card (ClassGroup O) :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have bound : Nat.card (ordinaryClasses a b) ≤ (denominator R).index * Nat.card (ClassGroup O) :=
    h.symm.trans_le (Nat.mul_le_mul cap rangeCap)
  calc
    _ = Nat.card (ordinaryClasses a b) * Nat.card (denominator R) := by rw [denominator_card]; ac_rfl
    _ ≤ ((denominator R).index * Nat.card (ClassGroup O))*Nat.card (denominator R) :=
      Nat.mul_le_mul_right _ bound
    _ = Nat.card (ClassGroup O)*(Nat.card (denominator R)*(denominator R).index) := by ac_rfl
    _ = _ := by rw [Subgroup.card_mul_index]

include R in
theorem finite_classes : Finite (ordinaryClasses a b) := by
  letI : Finite Q := quotientFinite R
  letI : Finite B := Finite.of_injective Subtype.val Subtype.val_injective
  let f := classExtension (a:=a) (b:=b)
  letI : Finite f.ker := Finite.of_injective _ (kernel_injection R)
  have ker : 0 < Nat.card f.ker := Nat.card_pos_iff.mpr ⟨⟨⟨1,map_one f⟩⟩,inferInstance⟩
  have image : 0 < Nat.card (Set.range f) :=
    Nat.card_pos_iff.mpr ⟨⟨⟨f 1,⟨1,rfl⟩⟩⟩,inferInstance⟩
  have h := f.ker.card_mul_index
  rw [Subgroup.index_ker] at h
  exact (Nat.card_pos_iff.mp (h ▸ Nat.mul_pos ker image)).2

theorem upper_over_units : (Nat.card (ordinaryClasses a b):ℝ) ≤
    (classNumber F:ℝ)*Nat.card Bˣ / ((traceOrderUnits a b).range.index*Nat.card Cˣ) := by
  letI : Finite Q := quotientFinite R
  letI : Finite C := Finite.of_injective Subtype.val Subtype.val_injective
  have u : (0:ℝ) < (traceOrderUnits a b).range.index := Nat.cast_pos.mpr (traceUnit_index_pos R)
  have c : (0:ℝ) < Nat.card Cˣ := by exact_mod_cast (Nat.card_pos : 0 < Nat.card Cˣ)
  apply (le_div_iff₀ (mul_pos u c)).mpr
  rw [←mul_assoc]
  have cls : Nat.card (ClassGroup O)=classNumber F := by rw [classNumber,Nat.card_eq_fintype_card]
  exact_mod_cast (cls ▸ upper R)

end BitGenusRealClassBound

set_option linter.hashCommand false in
#print axioms BitGenusRealClassBound.upper
