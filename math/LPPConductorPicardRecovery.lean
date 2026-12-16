module

public import LPPConductorPicardExtension

@[expose] public section

/-! Astra 6.2. A quartic fractional lattice whose maximal extension is
the unit ideal is integral and contains the physical conductor. Such a
lattice is recovered exactly from its image modulo the conductor. -/
noncomputable section
namespace LPPConductorPicardRecovery
open NumberField LPPActualPicard LPPActualConductor LPPIntegralClass
open LPPWeilBox LPPWeilFieldModel LPPQuarticRealSubfield LPPTraceField
open LPPCMMajorOrder LPPPicardNormKernel LPPActualIdealClassGroups
open LPPConductorPicardLattice LPPConductorPicardExtension
open scoped Polynomial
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

theorem integral_of_extend_one (I : RSpace p a b) (one : extend R I=1)
    (x : CM p a b) (hx : x∈I) : ∃ y : O,toCM R y=x := by
  have h := extend_mem R I x hx
  rw [one] at h
  obtain ⟨y,hy⟩ := Submodule.mem_one.mp h
  refine ⟨y,?_⟩
  let E := quarticEquiv R.large R.box R.regular
  apply E.symm.injective
  change outCM R (toCM R y)=outCM R x
  rw [out_toCM]
  exact hy

theorem conductor_subset_of_extend_one (I : RSpace p a b) (one : extend R I=1)
    (x : O) (hx : proj R x=0) : toCM R x∈I := by
  let E := quarticEquiv R.large R.box R.regular
  have w : (1:F)∈extend R I := by
    rw [one]
    exact Submodule.one_le.mp le_rfl
  have lift (z : F) (hz : z∈extend R I) :
      ∀ k : O,proj R k=0 → toCM R k*E z∈I := by
    unfold extend at hz
    refine Submodule.span_induction
      (p := fun z _ => ∀ k : O, proj R k = 0 → toCM R k * E z ∈ I) ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨y,hy,rfl⟩ k hk
      have mem : k∈fullOrder R := conductorContained R (Ideal.Quotient.eq_zero_iff_mem.mp hk)
      obtain ⟨r,hr⟩ := mem
      change liftOrder R r=k at hr
      change toCM R k*E (E.symm y)∈I
      rw [←hr,toCM_order,E.apply_symm_apply,←Algebra.smul_def]
      exact I.smul_mem _ hy
    · intro k _
      rw [map_zero,mul_zero]
      exact I.zero_mem
    · intro y z _ _ hy hz k hk
      rw [map_add,mul_add]
      exact I.add_mem (hy k hk) (hz k hk)
    · intro r y _ hy k hk
      rw [Algebra.smul_def,map_mul]
      change toCM R k*(toCM R r*E y)∈I
      rw [←mul_assoc,←map_mul]
      exact hy (k*r) (by rw [map_mul,hk,zero_mul])
  simpa only [map_one,mul_one] using lift 1 w x hx

theorem inverse_extend_one (I : Ideals p a b) (one : extend R (I:RSpace p a b)=1) :
    extend R (↑I⁻¹:RSpace p a b)=1 := by
  have h := congrArg (extend R) I.val_inv
  change extend R ((I:RSpace p a b)*(↑I⁻¹:RSpace p a b))=extend R 1 at h
  rwa [extend_mul,one,one_mul,extend_one] at h

theorem eq_lattice_of_residue_image (I : RSpace p a b) (one : extend R I=1) (u : Qˣ)
    (image : ∀ x : O,admissible R u x ↔ ∃ y : O,toCM R y∈I ∧ proj R y=proj R x) :
    lattice R u=I := by
  apply Submodule.ext
  intro z
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨y,hy,eq⟩ := (image x).mp hx
    have h : proj R (x-y)=0 := by rw [map_sub,eq,sub_self]
    have step := conductor_subset_of_extend_one R I one (x-y) h
    rw [map_sub] at step
    have sum := I.add_mem step hy
    rwa [sub_add_cancel] at sum
  · intro hz
    obtain ⟨x,rfl⟩ := integral_of_extend_one R I one z hz
    exact lift_mem_lattice R u x ((image x).mpr ⟨x,hz,rfl⟩)

end LPPConductorPicardRecovery

set_option linter.hashCommand false in
#print axioms LPPConductorPicardRecovery.eq_lattice_of_residue_image
