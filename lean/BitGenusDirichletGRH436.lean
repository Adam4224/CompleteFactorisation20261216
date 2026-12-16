module

public import BitGenusDirichletGRHImport
public import Mathlib.NumberTheory.LSeries.DirichletContinuation

@[expose] public section

/-! The two all-character statements from Alpöge–Claude, Statements.lean.
Keep these as propositions until the upstream proofs are imported.
The bridge uses the Dirichlet L-function in the pinned Lean 4.36 Mathlib. -/
namespace BitGenusDirichletGRHImport

set_option autoImplicit false

def DirichletLNonvanishingRightOfHalf : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0

def DirichletLZerosOnLine : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

theorem ofDirichletLFunction (nonvanishing : DirichletLNonvanishingRightOfHalf)
    (zeros : DirichletLZerosOnLine) : CharacterAbel.GRH :=
  ofAlpogeClaude (fun _ _ χ => DirichletCharacter.LFunction χ)
    (fun _ _ _ h => DirichletCharacter.differentiable_LFunction h)
    (fun _ _ χ _ h => χ.LFunction_eq_LSeries h) nonvanishing zeros

end BitGenusDirichletGRHImport

set_option linter.hashCommand false in
#print axioms BitGenusDirichletGRHImport.ofDirichletLFunction
