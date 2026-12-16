module

public import BitYPacketBody
public import BitYPreCutoff

@[expose] public section

/-! Both field readers as installed curried callbacks, uniform over
the unused parts of their captures. -/
namespace BitYReaders
open BitXCode BitYCost BitYSeedBuild BitYSparseCode BitYFeasible
open BitXCode (index)
open BitYSetup.Field.Guard (pass failed factor)
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 7000000
open BitYBaseCalls (Coefficients)
open BitYSeed (unary_count binary_count fast_mainHeight fast_mainScale fast_auxiliaryHeight fast_auxScale)
open BitSeedSelection.IntegerSchedule (mainHeight auxiliaryHeight mainDegree auxiliaryDegree)
open BitNumericalSetupCursor (mainScale auxScale)
open BitYArithmetic (primeCode)

def firstSix (p : T) := p.right.right.right.right.right.right
def closure6 (p : T) (k N n : ℕ) (τ x ρ : T) :=
  T.pair (firstSix p).right (put [num k,num N,num n,.nil,.pair primeCode.right τ,x] p ρ)

variable {k N n : ℕ} [NeZero N] {x : T}

noncomputable def mainPrice (k N n : ℕ) :=
  price N n (mainHeight N) (mainScale k N) + 38*N.size +
  (N.size+2)^BitYSeed.exp fast_mainHeight +
  (k+N.size+2)^BitYSeed.exp fast_mainScale + 300

theorem mainCall (k : ℕ) (seed : Coefficients N n x) (τ ρ : T) (w : List Bool) :
    ∃ v, Call (closure6 YPrograms.code.BitNumericalSetupCursor.main k N n τ x ρ)
      (.bits w) v (mainPrice k N n) ∧ Reply v := by
  let p := YPrograms.code.BitNumericalSetupCursor.main
  let e := T.pair (.bits w) (closure6 p k N n τ x ρ)
  have u := idx 6 (num k) (env:=e) rfl
  have v := idx 5 (num N) (env:=e) rfl
  have d := idx 4 (num n) (env:=e) rfl
  have t := idx 2 (.pair primeCode.right τ) (env:=e) rfl
  have bits := idx 0 (.bits w) (env:=e) rfl
  obtain ⟨y,step,rel⟩ := body (mainHeight N) (mainScale k N) τ (γ:=e) seed rfl rfl w e
  have a := unary_count fast_mainHeight v
  have b := binary_count fast_mainScale u v
  have m := BitYPre.size_apply v
  refine ⟨y,Call.body ?_,rel⟩
  exact (Within.app (.app (.app (.app (.app (.app (.app (.app (.app .lam v .lam)
    d .lam) a .lam) m .lam) b .lam) .literal .lam) t .lam) .lam .lam)
    bits step).mono (by unfold mainPrice; omega)

noncomputable def auxiliaryPrice (k N n : ℕ) :=
  price N n (auxiliaryHeight k N) (auxScale N) + 38*N.size +
  (N.size+2)^BitYSeed.exp fast_auxScale +
  (k+N.size+2)^BitYSeed.exp fast_auxiliaryHeight + 300

theorem auxiliaryCall (k : ℕ) (seed : Coefficients N n x) (τ ρ : T) (w : List Bool) :
    ∃ v, Call (closure6 YPrograms.code.BitNumericalSetupCursor.auxiliary k N n τ x ρ)
      (.bits w) v (auxiliaryPrice k N n) ∧ Reply v := by
  let p := YPrograms.code.BitNumericalSetupCursor.auxiliary
  let e := T.pair (.bits w) (closure6 p k N n τ x ρ)
  have u := idx 6 (num k) (env:=e) rfl
  have v := idx 5 (num N) (env:=e) rfl
  have d := idx 4 (num n) (env:=e) rfl
  have t := idx 2 (.pair primeCode.right τ) (env:=e) rfl
  have bits := idx 0 (.bits w) (env:=e) rfl
  obtain ⟨y,step,rel⟩ := body (auxiliaryHeight k N) (auxScale N) τ (γ:=e) seed rfl rfl w e
  have a := binary_count fast_auxiliaryHeight u v
  have b := unary_count fast_auxScale v
  have m := BitYPre.size_apply v
  refine ⟨y,Call.body ?_,rel⟩
  exact (Within.app (.app (.app (.app (.app (.app (.app (.app (.app .lam v .lam)
    d .lam) a .lam) m .lam) b .lam) .literal .lam) t .lam) .lam .lam)
    bits step).mono (by unfold auxiliaryPrice; omega)

end
end BitYReaders
#print axioms BitYReaders.mainCall
#print axioms BitYReaders.auxiliaryCall
