module

public import LPPStarkGeometry
public import Mathlib.FieldTheory.Normal.Basic

@[expose] public section

/-! Astra 6.2. The two steps of the actual quartic tower are normal,
as required by the tower case of Stark's exceptional-zero descent. -/
noncomputable section
namespace BitGenusAnalyticNormalTower
open Module Polynomial FiniteDimensional LPPActualPicard LPPWeilFieldModel
open LPPTraceField LPPQuarticRealSubfield LPPStarkGeometry

theorem normal_of_rank_two (F E : Type*) [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] (rank : finrank F E=2) : Normal F E := by
  letI : Algebra.IsQuadraticExtension F E := { toFree := inferInstance, finrank_eq_two' := rank }
  exact Algebra.IsQuadraticExtension.normal F E

theorem tower {p : ℕ} {a b : ℤ} [Fact (Irreducible (Quartic p a b))]
    [Fact (Irreducible (TracePolynomial a b))] (R : Regular p a b) :
    letI := relativeAlgebra R
    Normal ℚ (K a b) ∧ Normal (K a b) (L p a b) := by
  letI := relativeAlgebra R
  letI : IsScalarTower ℚ (K a b) (L p a b) := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  letI : FiniteDimensional (K a b) (L p a b) := FiniteDimensional.right ℚ (K a b) (L p a b)
  exact ⟨normal_of_rank_two _ _ (finrankTrace a b), normal_of_rank_two _ _ (relativeRank R)⟩
end BitGenusAnalyticNormalTower
set_option linter.hashCommand false in
#print axioms BitGenusAnalyticNormalTower.tower
