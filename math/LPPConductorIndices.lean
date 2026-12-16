module

public import LPPActualConductor

@[expose] public section

/-! Astra 6.2. The actual relative indices of the two finite additive
conductor quotients in the proof of LPP II 6.4. -/
noncomputable section
namespace LPPConductorIndices
open LPPActualPicard LPPWeilBox LPPWeilFieldModel LPPQuarticRealSubfield
open LPPIntegralTrace LPPQuadraticOrder LPPTraceField LPPIntegralDiscriminant
open LPPCMMajorOrder LPPCMCoefficients LPPOrderIndex LPPConductorActual LPPActualConductor
open NumberField
open scoped Polynomial
set_option maxHeartbeats 9500000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 1300000
set_option synthInstance.maxSize 250

variable {p : ℕ} {a b : ℤ}
  [Fact (Irreducible (Quartic p a b))] [Fact (Irreducible (TracePolynomial a b))]
local notation "O" => (𝓞 (QuarticField p a b))
local notation "Oplus" => (𝓞 (TraceOrder a b))

def fullSubmodule (R : Regular p a b) : Submodule ℤ (ConductorAlgebra R) :=
  AddSubgroup.toIntSubmodule (fullResidues R).toAddSubgroup

def projectedRealSubmodule (R : Regular p a b) : Submodule ℤ (realIntegers R) where
  carrier := {x | (x:ConductorAlgebra R)∈realResidues R}
  add_mem' := (realResidues R).add_mem
  zero_mem' := (realResidues R).zero_mem
  smul_mem' := by
    intro c x hx
    exact (realResidues R).zsmul_mem hx c

theorem fullIndex_eq (R : Regular p a b) :
    Nat.card (ConductorAlgebra R ⧸ fullSubmodule R)=fullIndex R := by
  let f := (fullSubmodule R).mkQ.comp (proj R).toIntAlgHom.toLinearMap
  have onto : Function.Surjective f := (Submodule.mkQ_surjective _).comp
    (projection_surj (QuarticField p a b) (fullIndex R))
  have ker : LinearMap.ker f=lattice (fullBasis (p:ℤ) a b) (fullMap R) := by
    ext x
    rw [LinearMap.mem_ker]
    change (fullSubmodule R).mkQ (proj R x)=0 ↔ x∈fullOrder R
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    change proj R x∈fullResidues R ↔ _
    constructor
    · rintro ⟨y,hy,h⟩
      have mem : x-y∈Ideal.span {(fullIndex R:O)} := Ideal.Quotient.eq.mp h.symm
      have hxy := conductorContained R mem
      simpa only [sub_add_cancel] using (fullOrder R).add_mem hxy hy
    · intro h
      exact ⟨x,h,rfl⟩
  let E := f.quotKerEquivOfSurjective onto
  have card := Nat.card_congr E.toAddEquiv.toEquiv
  rw [ker] at card
  exact card.symm

def realProjection (R : Regular p a b) : Oplus →ₗ[ℤ] realIntegers R :=
  (((proj R).comp (integerEmbed R).toRingHom).toIntAlgHom.toLinearMap).codRestrict
    (AddSubgroup.toIntSubmodule (realIntegers R).toAddSubgroup)
    (fun x=>⟨(integerEmbed R) x,⟨x,rfl⟩,rfl⟩)

theorem realProjection_onto (R : Regular p a b) : Function.Surjective (realProjection R) := by
  rintro ⟨z,⟨y,⟨x,rfl⟩,rfl⟩⟩
  exact ⟨x,rfl⟩

theorem realIndex_eq (R : Regular p a b) :
    Nat.card ((realIntegers R) ⧸ projectedRealSubmodule R)=realIndex a b R.regular := by
  let f := (projectedRealSubmodule R).mkQ.comp (realProjection R)
  have onto : Function.Surjective f := (Submodule.mkQ_surjective _).comp (realProjection_onto R)
  have ker : LinearMap.ker f=lattice (basis a b) (realMap a b) := by
    ext x
    rw [LinearMap.mem_ker]
    change (projectedRealSubmodule R).mkQ (realProjection R x)=0 ↔ _
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    change proj R (integerEmbed R x)∈realResidues R ↔ ∃u,realLinear a b u=x
    rw [←intersect_after]
    constructor
    · rintro ⟨_,⟨y,hy,e⟩⟩
      have mem : integerEmbed R x-y∈Ideal.span {(fullIndex R:O)} := Ideal.Quotient.eq.mp e.symm
      have hxy := conductorContained R mem
      have hin : integerEmbed R x∈fullOrder R := by
        simpa only [sub_add_cancel] using (fullOrder R).add_mem hxy hy
      have both : integerEmbed R x ∈ realIntegerOrder R ⊓ fullOrder R := ⟨⟨x,rfl⟩,hin⟩
      rw [intersect_before] at both
      obtain ⟨u,hu⟩ := both
      refine ⟨u,?_⟩
      apply RingOfIntegers.ext
      apply (traceEmbed R.large R.box R.regular).injective
      exact congrArg (algebraMap O (QuarticField p a b)) hu
    · rintro ⟨u,rfl⟩
      refine ⟨⟨_,⟨_,rfl⟩,rfl⟩,_,?_,rfl⟩
      exact ⟨rMap (p:ℤ) a b u,RingOfIntegers.ext (real_commutes R u)⟩
  let E := f.quotKerEquivOfSurjective onto
  have card := Nat.card_congr E.toAddEquiv.toEquiv
  rw [ker] at card
  exact card.symm

end LPPConductorIndices

set_option linter.hashCommand false in
#print axioms LPPConductorIndices.fullIndex_eq
set_option linter.hashCommand false in
#print axioms LPPConductorIndices.realIndex_eq
