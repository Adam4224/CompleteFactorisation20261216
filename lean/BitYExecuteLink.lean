module

public import BitYExecuteRoute
public import BitYReduced

@[expose] public section

/-! Identify the emitted program beneath the seed bindings. The
higher-order continuation is exactly the seven-argument private call. -/
namespace BitYExecute
open BitXCode BitYCost BitYSeedBuild BitYSparseCode BitYFeasible
open BitYReaders (Reads Reply Tags somePair)
open BitXCode (index)
open BitYBaseCalls (Coefficients)
open BitYArithmetic (primeCode)
noncomputable section
set_option maxRecDepth 40000
set_option maxHeartbeats 10500000

noncomputable def compute :=
  (((((((((YPrograms.code.BitNumericalSetupCursor.run.app (index 21)).app (index 20)).app
    (index 14)).app (index 13)).app T.nil.literal).app (index 7)).app (index 6)).app (index
    5)).app (index 1))
noncomputable def next :=
  ((((((((((((((YPrograms.code.BitXUncut.continued.app (index 24)).app (index 23)).app (index
    17)).app (index 16)).app T.nil.literal).app (index 7)).app (index 6)).app T.nil.literal).app
    T.nil.literal).app (index 5)).app T.nil.literal).app (index 3)).app T.nil.literal).app
    (index 0))
noncomputable def dataExpr :=
  ((((((((((((((YPrograms.code.RoughSourcedProbeCursor.data.app (index 16)).app (index
    15)).app (index 9)).app (index 8)).app T.nil.literal).app (index 4)).app (index 3)).app
    T.nil.literal).app T.nil.literal).app T.nil.literal).app T.nil.literal).app
    T.nil.literal).app (index 2)).app T.nil.literal)
noncomputable def cost :=
  (((((((((((((((((((YPrograms.code.BitChargedSetup.charged.app (index 17)).app (index
    16)).app (index 10)).app (index 9)).app T.nil.literal).app (index 5)).app (index 4)).app
    T.nil.literal).app T.nil.literal).app T.nil.literal).app T.nil.literal).app
    T.nil.literal).app T.nil.literal).app T.nil.literal).app (index 3)).app T.nil.literal).app
    (num 0).literal).app (index 2)).app next.lam.lam.lam.lam.lam.lam.lam)
noncomputable def hook :=
  ((T.arg.fst.lam.app cost).lam.app dataExpr)

noncomputable def program := expr compute hook

theorem identical : BitYReduced.dispatch = program := rfl

theorem data_cost (ρ : T) : Visits dataExpr ρ 3000 := by
  have r := within_eval% dataExpr at ρ using []
  exact ⟨_,r.mono (by decide)⟩

end
end BitYExecute
#print axioms BitYExecute.identical
#print axioms BitYExecute.data_cost
