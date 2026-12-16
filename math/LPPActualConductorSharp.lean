module

public import LPPConductorRankTwo
public import LPPConductorIndices
public import LPPActualClassNumber

@[expose] public section

/-! Astra 6.2. Unit-count normalization and exact arithmetic support in
the finite conductor diagram. LPP II Corollary 5.8 and the explicit
prime product 5.9 remain separate their named external inputs. -/
noncomputable section
namespace LPPActualConductorSharp
open LPPActualPicard LPPWeilBox LPPWeilFieldModel LPPQuarticRealSubfield
open LPPIntegralTrace LPPQuadraticOrder LPPTraceField LPPCMMajorOrder
open LPPActualClassNumber LPPActualConductor LPPConductorIndices LPPConductorRankTwo
open LPPPrintedFibres LPPActualIndexData
open NumberField
open scoped Polynomial BigOperators
set_option maxHeartbeats 11000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 1500000
set_option synthInstance.maxSize 250

section Local
variable {p : ℕ} {a b : ℤ}
  [Fact (Irreducible (Quartic p a b))] [Fact (Irreducible (TracePolynomial a b))]

private theorem submoduleCard {G : Type*} [AddCommGroup G] (S : Submodule ℤ G) :
    Nat.card S*Nat.card (G ⧸ S)=Nat.card G := S.toAddSubgroup.card_mul_index

def realResiduesEquiv (R : Regular p a b) : projectedRealSubmodule R ≃ realResidues R where
  toFun x := ⟨x.1,x.2⟩
  invFun x := ⟨⟨x.1,(by
    let x₀ : ConductorAlgebra R := x
    have hx : x₀∈realIntegers R ⊓ fullResidues R :=
      (congrArg (fun S : Subring (ConductorAlgebra R)=>x₀∈S) (intersect_after R)).mpr x.property
    exact hx.1)⟩,x.property⟩
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl

theorem cardFull (R : Regular p a b) :
    Nat.card (fullResidues R)*fullIndex R=Nat.card (ConductorAlgebra R) := by
  have H := submoduleCard (fullSubmodule R)
  rw [fullIndex_eq R] at H
  exact H

theorem cardReal (R : Regular p a b) :
    Nat.card (realResidues R)*realIndex a b R.regular=Nat.card (realIntegers R) := by
  have H := submoduleCard (projectedRealSubmodule R)
  rwa [realIndex_eq R,Nat.card_congr (realResiduesEquiv R)] at H

def exactUnitsRatio (R : Regular p a b) : ℝ :=
  ((Nat.card (ConductorAlgebra R)ˣ:ℝ)*Nat.card (realResidues R)ˣ)/
    ((Nat.card (realIntegers R)ˣ:ℝ)*Nat.card (fullResidues R)ˣ)

theorem units_normalize (R : Regular p a b) :
    exactUnitsRatio R=indexRatio R*actualFraction R := by
  letI := quotientFinite R
  letI : Nonempty (realIntegers R) := ⟨0⟩
  letI : Nonempty (fullResidues R) := ⟨0⟩
  letI : Nonempty (realResidues R) := ⟨0⟩
  have a0 : (Nat.card (ConductorAlgebra R):ℝ)≠0 := (Nat.cast_pos.mpr Nat.card_pos).ne'
  have b0 : (Nat.card (realIntegers R):ℝ)≠0 := (Nat.cast_pos.mpr Nat.card_pos).ne'
  have c0 : (Nat.card (fullResidues R):ℝ)≠0 := (Nat.cast_pos.mpr Nat.card_pos).ne'
  have d0 : (Nat.card (realResidues R):ℝ)≠0 := (Nat.cast_pos.mpr Nat.card_pos).ne'
  have i0 : (realIndex a b R.regular:ℝ)≠0 := (Nat.cast_pos.mpr (realIndex_pos a b R.regular)).ne'
  have bu0 : ((Nat.card (realIntegers R)ˣ:ℕ):ℝ)≠0 := (Nat.cast_pos.mpr Nat.card_pos).ne'
  have cu0 : ((Nat.card (fullResidues R)ˣ:ℕ):ℝ)≠0 := (Nat.cast_pos.mpr Nat.card_pos).ne'
  have A := congrArg (fun n : ℕ=>(n:ℝ)) (cardFull R)
  have B := congrArg (fun n : ℕ=>(n:ℝ)) (cardReal R)
  push_cast at A B
  unfold exactUnitsRatio indexRatio actualFraction LPPFiniteRingRank.fraction
  field_simp [a0,b0,c0,d0,i0,bu0,cu0]
  rw [←A,←B]
  ring

end Local

def primeProduct (n : ℕ) : ℝ := ∏ q∈n.primeFactors, (1-1/(q:ℝ))

/-- Exact specialization of the sharp finite-ring Corollary 5.8,
with the two-generator hypothesis supplied by the actual lattice. -/
def FiniteRingInput : Prop :=
  ∀ (p : ℕ) (a b : ℤ) (R : Regular p a b),
    letI : Fact (Irreducible (Quartic p a b)) :=
      ⟨LPPWeilIrreducible.actual R.large R.box R.regular⟩
    letI : Fact (Irreducible (TracePolynomial a b)) := ⟨traceIrreducible R.regular⟩
    (∃ v : Fin 2→(ConductorAlgebra R ⧸ image R),
      ∀ x,∃ c : Fin 2→ℤ,∑ j,c j • v j=x) →
    indexRatio R*(primeProduct (Nat.card (ConductorAlgebra R ⧸ fullSubmodule R)))^2 ≤ exactUnitsRatio R

/-- LPP II Lemma 5.9 with its exact cutoff 6000 and constant √5.
This square-specialized version is equivalent on the actual nonnegative product. -/
def PrimeProductInput : Prop :=
  ∀ n : ℕ, 0<n →
    1/(5*(Real.log (Real.log (max ((∏ p∈n.primeFactors,p : ℕ):ℝ) 6000)))^2)≤(primeProduct n)^2

theorem sharp (finite : FiniteRingInput) (product : PrimeProductInput) : ConductorInput := by
  intro p a b R
  letI : Fact (Irreducible (Quartic p a b)) :=
    ⟨LPPWeilIrreducible.actual R.large R.box R.regular⟩
  letI : Fact (Irreducible (TracePolynomial a b)) := ⟨traceIrreducible R.regular⟩
  have H := finite p a b R (two_generators R)
  rw [units_normalize R,fullIndex_eq R] at H
  have pos : 0 < indexRatio R := by
    unfold indexRatio
    exact div_pos (Nat.cast_pos.mpr (fullIndex_pos R)) (Nat.cast_pos.mpr (realIndex_pos a b R.regular))
  have hb := (mul_le_mul_iff_right₀ pos).mp H
  exact (product _ (fullIndex_pos R)).trans hb

theorem published (stark : StarkInput) (finite : FiniteRingInput) (product : PrimeProductInput)
    (picard : PicardFormulaInput) (geometry : LPPGeometryTransfer.PlaneInput) :
    GuardedCantorRecognition.PublishedFibres :=
  LPPActualClassNumber.published stark (sharp finite product) picard geometry

end LPPActualConductorSharp

set_option linter.hashCommand false in
#print axioms LPPActualConductorSharp.units_normalize
set_option linter.hashCommand false in
#print axioms LPPActualConductorSharp.sharp
set_option linter.hashCommand false in
#print axioms LPPActualConductorSharp.published
