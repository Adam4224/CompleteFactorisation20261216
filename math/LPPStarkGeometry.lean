module

public import LPPActualClassNumber
public import LPPWeilPrimitive

@[expose] public section

/-! Astra 6.2. Every field hypothesis of the quartic specialization of
LPP II Proposition 4.2 on the actual Weil algebra. -/
noncomputable section
namespace LPPStarkGeometry
open LPPActualPicard LPPWeilBox LPPWeilFieldModel LPPQuarticRealSubfield
open LPPTraceField LPPCMMajorOrder LPPActualClassNumber
open scoped Polynomial
set_option maxHeartbeats 9000000
set_option maxRecDepth 14000
set_option synthInstance.maxHeartbeats 1400000
set_option synthInstance.maxSize 240

variable {p : ℕ} {a b : ℤ}
  [Fact (Irreducible (Quartic p a b))] [Fact (Irreducible (TracePolynomial a b))]

abbrev L (p : ℕ) (a b : ℤ) := QuarticField p a b
abbrev K (a b : ℤ) := TraceOrder a b

/-- The real-field inclusion is the one sending the quadratic generator
to the integral Frobenius trace. -/
def relativeAlgebra (R : Regular p a b) : Algebra (K a b) (L p a b) :=
  (traceEmbed R.large R.box R.regular).toRingHom.toAlgebra

theorem relativeRank (R : Regular p a b) :
    letI := relativeAlgebra R
    Module.finrank (K a b) (L p a b)=2 := by
  letI := relativeAlgebra R
  letI : IsScalarTower ℚ (K a b) (L p a b) := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  letI : FiniteDimensional (K a b) (L p a b) := FiniteDimensional.right ℚ (K a b) (L p a b)
  have H := Module.finrank_mul_finrank ℚ (K a b) (L p a b)
  change Module.finrank ℚ (TraceOrder a b)*Module.finrank (K a b) (L p a b)=
    Module.finrank ℚ (QuarticField p a b) at H
  rw [finrankTrace,finrankQuartic] at H
  change Module.finrank (K a b) (L p a b)=2
  omega

theorem allReal (R : Regular p a b) (f : K a b →ₐ[ℚ] ℂ) (x : K a b) :
    (f x).im=0 := by
  letI := relativeAlgebra R
  letI : IsScalarTower ℚ (K a b) (L p a b) := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  letI : FiniteDimensional (K a b) (L p a b) := FiniteDimensional.right ℚ (K a b) (L p a b)
  letI : Algebra (K a b) ℂ := f.toRingHom.toAlgebra
  letI : IsScalarTower ℚ (K a b) ℂ := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let F : L p a b →ₐ[K a b] ℂ := IsAlgClosed.lift
  let g : L p a b →ₐ[ℚ] ℂ := F.restrictScalars ℚ
  have eq : g (traceEmbed R.large R.box R.regular x)=f x := F.commutes x
  rw [←eq]
  exact imageReal R.large R.box R.regular g ⟨x,rfl⟩

structure Conditions (R : Regular p a b) : Prop where
  realDegree : Module.finrank ℚ (K a b)=2
  relativeDegree : letI := relativeAlgebra R; Module.finrank (K a b) (L p a b)=2
  totallyReal : ∀ (f : K a b→ₐ[ℚ]ℂ) (x : K a b),(f x).im=0
  totallyImaginary : ∀ (f : L p a b→ₐ[ℚ]ℂ), ∃ x,(f x).im≠0
  everyQuadraticReal :
    ∀ (S : IntermediateField ℚ (L p a b)),Module.finrank ℚ S=2 →
      ∀ f : L p a b→ₐ[ℚ]ℂ,∀ x∈S,(f x).im=0

theorem actual (R : Regular p a b) (reg : ¬∃d : ℤ,d^2=deltaTwo p a b) : Conditions R := by
  refine ⟨finrankTrace a b,relativeRank R, allReal R,?_,?_⟩
  · intro f
    exact ⟨pi p a b,piNonreal R.large R.box f⟩
  · intro S hS f x hx
    have same := LPPWeilPrimitive.uniqueQuadratic R.large R.box R.regular reg f S hS
    exact (memRealSubfield f x).mp (same ▸ hx)

/-- The displayed quartic corollary to Proposition 4.2. The caller
supplies the analytic bound only on fields carrying its true hypotheses. -/
def Proposition42 : Prop :=
  ∀ (p : ℕ) (a b : ℤ) (R : Regular p a b),
    letI : Fact (Irreducible (Quartic p a b)) :=
      ⟨LPPWeilIrreducible.actual R.large R.box R.regular⟩
    letI : Fact (Irreducible (TracePolynomial a b)) := ⟨traceIrreducible R.regular⟩
    Conditions R → sqrtRatio R/((21.243*4.270*5:ℝ)*logDisc R)≤actualRatio R

theorem stark (H : Proposition42) : StarkInput := by
  intro p a b R reg
  letI : Fact (Irreducible (Quartic p a b)) :=
    ⟨LPPWeilIrreducible.actual R.large R.box R.regular⟩
  letI : Fact (Irreducible (TracePolynomial a b)) := ⟨traceIrreducible R.regular⟩
  exact H p a b R (actual R reg)

end LPPStarkGeometry

set_option linter.hashCommand false in
#print axioms LPPStarkGeometry.actual
set_option linter.hashCommand false in
#print axioms LPPStarkGeometry.stark
