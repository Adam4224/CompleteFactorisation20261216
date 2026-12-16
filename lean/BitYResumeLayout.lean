module

public import BitYFixedCall
public import BitYPreAuto

@[expose] public section

/-! Recover the closures captured by the emitted sourced data object.
The main and auxiliary seeds are the original values, and the auxiliary
tape function uses the auxiliary record list in that same frame. -/
namespace BitYResume
open BitXCode BitYCost BitYSeedBuild BitYSparseCode
open BitXCode (index)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 7400000

open BitYSetup (get)
noncomputable def src :=
  ((((((((((((((YPrograms.code.RoughSourcedProbeCursor.data.app (index 16)).app (index 15)).app
    (index 9)).app (index 8)).app T.nil.literal).app (index 4)).app (index 3)).app
    T.nil.literal).app T.nil.literal).app T.nil.literal).app T.nil.literal).app T.nil.literal).app
    (index 2)).app T.nil.literal)
noncomputable def fromList :=
  ((getListCall.fst.lam.lam.app (T.arg.snd.lam.app (index 2))).app ((T.arg.lam.lam.app
    T.nil.literal).app (index 0)))
noncomputable def tape :=
  ((T.outer.fst.lam.lam.app ((YPrograms.code.RoughReachedSetupData.tape.app (index 14)).app
    ((index 5).app (index 0)))).app T.nil.literal)

def last (d : T) := d.right.right.right.right.right.right.right.left

theorem retained {ρ d : T} (h : Eval src ρ d) :
    d.left = get ρ 4 ∧ d.right.left = get ρ 3 ∧
    ∃ γ, last d = .pair tape γ ∧ ∃ δ, get γ 4 = .pair fromList δ ∧ get δ 1 = get ρ 2 := by
  have r := within_eval% src at ρ using []
  rw [BitYProbeCount.evaluation_unique h r.value]
  exact ⟨rfl,rfl,_,rfl,_,rfl,rfl⟩

end
end BitYResume
#print axioms BitYResume.retained
