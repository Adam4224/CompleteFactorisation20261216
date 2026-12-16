module

public import BitGenusInputFiniteLattice

@[expose] public section

/-! Astra 6.2. The residues of a normalized conductor lattice and its
inverse multiply to the residue order. The resulting unit generator
recovers the lattice and proves exactness at the quartic class group. -/
noncomputable section
namespace BitGenusInputConductorExact

open NumberField LPPActualPicard LPPActualConductor LPPIntegralClass
open LPPWeilBox LPPWeilFieldModel LPPQuarticRealSubfield LPPTraceField
open LPPPicardNormKernel LPPActualIdealClassGroups LPPConductorPicardLattice
open LPPConductorPicardExtension LPPConductorPicardRecovery
open scoped Polynomial nonZeroDivisors
set_option maxHeartbeats 13000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 1700000
set_option synthInstance.maxSize 255
set_option autoImplicit false

variable {p : ℕ} {a b : ℤ}
  [Fact (Irreducible (Quartic p a b))] [Fact (Irreducible (TracePolynomial a b))]
variable (R : Regular p a b)

local notation "F" => QuarticField p a b
local notation "O" => 𝓞 F
local notation "Q" => ConductorAlgebra R
local notation "C" => (fullResidues R)

def residue (I : RSpace p a b) : Submodule C Q where
  carrier := {z | ∃ x : O, toCM R x ∈ I ∧ proj R x=z}
  zero_mem' := ⟨0,by rw [map_zero]; exact I.zero_mem,map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨x+y,by rw [map_add]; exact I.add_mem hx hy,map_add _ _ _⟩
  smul_mem' := by
    rintro c _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,hyc⟩ := c.property
    obtain ⟨r,hr⟩ := hy
    change liftOrder R r=y at hr
    refine ⟨y*x,?_,?_⟩
    · rw [map_mul,←hr,toCM_order,←Algebra.smul_def]
      exact I.smul_mem r hx
    · rw [Algebra.smul_def]
      change proj R (y*x)=(c:Q)*proj R x
      rw [map_mul,hyc]

theorem residue_mul_inv (I : Ideals p a b) (one : extend R (I:RSpace p a b)=1) :
    residue R (I:RSpace p a b)*residue R (↑I⁻¹:RSpace p a b)=1 := by
  have oneInv := inverse_extend_one R I one
  have inv : (I:RSpace p a b)*(↑I⁻¹:RSpace p a b)=1 := I.val_inv
  apply le_antisymm
  · apply Submodule.mul_le.mpr
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    have mem : toCM R (x*y) ∈ (1:RSpace p a b) := by
      rw [map_mul,←inv]
      exact Submodule.mul_mem_mul hx hy
    obtain ⟨r,hr⟩ := Submodule.mem_one.mp mem
    have e : liftOrder R r=x*y := toCM_injective R ((toCM_order R r).trans hr)
    have h : proj R (x*y) ∈ fullResidues R := (mem_fullResidues_iff R _).mpr
      (e ▸ liftOrder_mem R r)
    exact Submodule.mem_one.mpr ⟨⟨proj R (x*y),h⟩,map_mul (proj R) x y⟩
  · apply Submodule.one_le.mpr
    have mem : (1:CM p a b) ∈ (I:RSpace p a b)*(↑I⁻¹:RSpace p a b) := by
      rw [inv]
      exact Submodule.one_le.mp le_rfl
    have reduce (z : CM p a b)
        (hz : z∈(I:RSpace p a b)*(↑I⁻¹:RSpace p a b)) :
        ∃ x : O, toCM R x=z ∧ proj R x ∈
          residue R (I:RSpace p a b)*residue R (↑I⁻¹:RSpace p a b) := by
      refine Submodule.mul_induction_on hz ?_ ?_
      · intro m hm n hn
        obtain ⟨u,hu⟩ := integral_of_extend_one R _ one m hm
        obtain ⟨v,hv⟩ := integral_of_extend_one R _ oneInv n hn
        refine ⟨u*v,by rw [map_mul,hu,hv],?_⟩
        rw [map_mul]
        exact Submodule.mul_mem_mul ⟨u,hu.symm ▸ hm,rfl⟩ ⟨v,hv.symm ▸ hn,rfl⟩
      · rintro m n ⟨x,hx,hrx⟩ ⟨y,hy,hry⟩
        refine ⟨x+y,by rw [map_add,hx,hy],?_⟩
        rw [map_add]
        exact Submodule.add_mem _ hrx hry
    obtain ⟨x,hx,hr⟩ := reduce 1 mem
    have x1 : x=1 := toCM_injective R (hx.trans (map_one _).symm)
    simpa only [x1,map_one] using hr

theorem recover (I : Ideals p a b) (one : extend R (I:RSpace p a b)=1) :
    ∃ u : Qˣ, lattice R u=(I:RSpace p a b) := by
  letI : Finite Q := quotientFinite R
  letI : Finite C := Finite.of_injective Subtype.val Subtype.val_injective
  have inj : Function.Injective (algebraMap C Q) := Subtype.val_injective
  obtain ⟨u,gen⟩ := BitGenusInputFiniteLattice.unitGenerator inj _ _ (residue_mul_inv R I one)
  refine ⟨u,eq_lattice_of_residue_image R _ one u ?_⟩
  intro x
  change admissible R u x ↔ proj R x ∈ residue R (I:RSpace p a b)
  rw [gen,Submodule.mem_span_singleton]
  simp_rw [Algebra.smul_def]
  change (↑u⁻¹:Q)*proj R x ∈ fullResidues R ↔ ∃ c : C,(c:Q)*(u:Q)=proj R x
  constructor
  · intro h
    refine ⟨⟨_,h⟩,?_⟩
    rw [mul_right_comm,Units.inv_mul,one_mul]
  · rintro ⟨c,hc⟩
    rw [←hc,mul_left_comm,Units.inv_mul,mul_one]
    exact c.property

theorem exact_at_class : (classMap R).range=(classExtension R).ker := by
  apply le_antisymm (conductor_range_le_ker R)
  intro z hz
  obtain ⟨I,rfl⟩ := QuotientGroup.mk_surjective z
  have extClass : ClassGroup.mk _ (fractionalUnits (extendIdeal R I))=1 := by
    change classExtension R (I:PicGroup p a b)=1 at hz
    simpa only [classExtension, QuotientGroup.lift_mk, classAfterExtension, MonoidHom.comp_apply] using hz
  obtain ⟨w,hw⟩ := ClassGroup.mk_eq_one_iff.mp extClass
  change extend R (I:RSpace p a b)=Submodule.span O {w} at hw
  have w0 : w≠0 := by
    intro zero
    rw [zero,Submodule.span_zero_singleton] at hw
    have h := extend_mul R (I:RSpace p a b) (↑I⁻¹:RSpace p a b)
    have inv : (I:RSpace p a b)*(↑I⁻¹:RSpace p a b)=1 := I.val_inv
    rw [inv,extend_one,hw,Submodule.bot_mul] at h
    have mem : (1:F)∈(1:Submodule O F) := Submodule.one_le.mp le_rfl
    rw [h] at mem
    exact one_ne_zero ((Submodule.mem_bot O).mp mem)
  let e := quarticEquiv R.large R.box R.regular
  let wCM := Units.map e.toRingEquiv.toRingHom.toMonoidHom (Units.mk0 w w0)
  let J := principalHom p a b wCM⁻¹ * I
  have jOne : extend R (J:RSpace p a b)=1 := by
    change extend R (principal (↑wCM⁻¹:CM p a b)*(I:RSpace p a b))=1
    rw [extend_mul,extend_principal,hw,Submodule.span_mul_span,Set.singleton_mul_singleton]
    have equiv : outCM R (↑wCM⁻¹:CM p a b)=(w:F)⁻¹ := e.symm_apply_apply _
    rw [equiv,inv_mul_cancel₀ w0,Submodule.one_eq_span]
  obtain ⟨u,recovered⟩ := recover R J jOne
  refine ⟨u,?_⟩
  have ideal_eq : idealMap R u=J := Units.ext recovered
  change ((idealMap R u:Ideals p a b):PicGroup p a b)=(I:PicGroup p a b)
  rw [ideal_eq]
  change QuotientGroup.mk' _ (principalHom p a b wCM⁻¹ * I)=_
  have principal_trivial : ((principalHom p a b wCM⁻¹:Ideals p a b):PicGroup p a b)=1 :=
    (QuotientGroup.eq_one_iff (N := (principalHom p a b).range) _).mpr ⟨wCM⁻¹,rfl⟩
  rw [map_mul,show QuotientGroup.mk' (principalHom p a b).range
    (principalHom p a b wCM⁻¹)=1 from principal_trivial,one_mul]
  rfl

end BitGenusInputConductorExact

set_option linter.hashCommand false in
#print axioms BitGenusInputConductorExact.exact_at_class
