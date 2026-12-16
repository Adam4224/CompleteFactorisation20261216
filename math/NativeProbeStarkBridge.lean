module

public import NativeProbeInitializedSupply
public import Mathlib.FieldTheory.IntermediateField.Algebraic

@[expose] public section

/-! Astra 6.2. Stark's quadratic-subfield conclusion supplies the exact
exceptional-zero gap in the actual odd-degree initialized base field. -/
noncomputable section
namespace NativeProbeStarkBridge

open NativeInitializedField
open scoped NumberField Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

variable {N n : ℕ} (P : Proposal N n)

theorem no_quadratic_subfield (odd : Odd (n+2)) (E : IntermediateField ℚ P.K) :
    Module.finrank ℚ E ≠ 2 := by
  intro two
  have mul := Module.finrank_mul_finrank ℚ E P.K
  rw [two, NativePrintedProbeBook.degreeK P] at mul
  obtain ⟨j,hj⟩ := odd
  omega

theorem stark_gap (odd : Odd (n+2)) (β : Option ProbeExceptionalMass.Zero)
    (Stark : ∀ b : ProbeExceptionalMass.Zero, β=some b →
      1-(b:ℝ) < 1/(4*((n+2).factorial : ℝ)*Real.log ((NumberField.discr P.K).natAbs : ℝ)) →
      ∃ E : IntermediateField ℚ P.K, Module.finrank ℚ E=2) :
    ∀ b : ProbeExceptionalMass.Zero, β=some b →
      1/(4*((n+2).factorial : ℝ)*Real.log ((NumberField.discr P.K).natAbs : ℝ)) ≤ 1-(b:ℝ) := by
  intro b he
  by_contra! tooNear
  obtain ⟨E,hE⟩ := Stark b he tooNear
  exact no_quadratic_subfield P odd E hE

end NativeProbeStarkBridge
