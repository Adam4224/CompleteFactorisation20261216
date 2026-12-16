module

public import BitYPacketShell
public import BitYAffinePrice
public import BitYGaussianPrice
public import BitYPrePrimitives

@[expose] public section

/-! Account for the two reader invocations at the exact slots used by
the compiled packet. All four affine outcomes are allowed. -/
namespace BitYReaders
open BitXCode BitYCost BitYSeedBuild BitYSparseCode BitYFeasible
open BitXCode (index)
open BitYSetup.Field.Guard (pass failed factor)
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 7000000

open BitYBaseCalls (Coefficients initBody)
open BitYSetup.Field (headValue OutcomeR Strong)
open BitYSetup (get)
open BitYArithmetic (primeCode powCost)

noncomputable def first := (((((((YPrograms.code.BitNumericalRationalSetup.run.app (index 8)).app (index 6)).app
    ((powCode.app (index 5)).app (num 3).literal)).app ((powCode.app (index 5)).app (num
    2).literal)).app T.nil.literal).app (index 2)).app (index 0))
noncomputable def finish := ((((((YPrograms.code.BitNumericalFieldSetup.finish.app (index 15)).app (index 14)).app
    T.nil.literal).app (index 8)).app (index 5)).app (index 1))
noncomputable def next := ((((YPrograms.code.RoughDyadicCoefficientCursor.run.app (index 8)).app (index 9)).app
    ((addCode.app (index 11)).app (num 2).literal)).app (index 1))
noncomputable def packet := shell first finish next

theorem installed :
    YPrograms.code.BitNumericalSetupCursor.packet = curry 9 packet := rfl

def Tags (h : T) : Prop := h.left = .tag 0 ∨ h.left = .tag 1 ∨ h.left = .tag 2
def Reply (v : T) : Prop :=
  v=.nil ∨ ∃ h t, v=somePair h (.bits t) ∧ Tags h

theorem tagged {N n : ℕ} {v : T} {out : MainInternalChildLoop.Outcome N
    (RoughInitializedSetupPacket.Accepted n)} (r : OutcomeR N (Strong n) out v) :
    Tags v := by
  cases out with
  | failed => exact .inl r.1
  | row => exact .inr (.inl r.1)
  | factor => exact .inr (.inr r.1)

noncomputable def ctx (N n M σ : ℕ) (τ γ : T) (w : List Bool) (ρ : T) :=
  put [num N,num n,num M,num N.size,num σ,.nil,.pair primeCode.right τ,
    .pair (.lam BitYBaseCalls.initBody) γ,.bits w] YPrograms.code.BitNumericalSetupCursor.packet ρ

noncomputable def firstPrice (N M : ℕ) :=
  powCost N.size 3+powCost N.size 2+BitYAffine.cost N M+100

theorem start (N n M σ : ℕ) [NeZero N] (τ γ : T) (w : List Bool) (ρ : T) :
    Within first (ctx N n M σ τ γ w ρ)
      (BitYAffine.encode (BitNumericalRationalSetup.run N M (N.size^3) (N.size^2)
        NativeLiteralPrimeTest.test w)) (firstPrice N M) := by
  let e := ctx N n M σ τ γ w ρ
  have d := idx 5 (num N.size) (env:=e) rfl
  have h := BitYAffine.prefix_counted (N:=N) (M:=M)
    (idx 8 (num N) (env:=e) rfl) (idx 6 (num M) (env:=e) rfl)
    (BitYPre.pow_apply d (Within.literal (y:=num 3)))
    (BitYPre.pow_apply d (Within.literal (y:=num 2))) .literal
    (idx 2 (.pair primeCode.right τ) (env:=e) rfl) (idx 0 (.bits w) (env:=e) rfl)
  exact h.mono (by unfold firstPrice; omega)

noncomputable def nextPrice (N n σ : ℕ) :=
  BitYGaussian.price σ N.size (n+2)+15*(n+2).size+300

noncomputable def mid (N n M σ Q r : ℕ) (τ γ : T) (w t : List Bool) (ρ : T) :=
  frame finish next (headValue Q r) (.bits t) (ctx N n M σ τ γ w ρ)

theorem second (N n M σ Q r : ℕ) (τ γ : T) (w t : List Bool) (ρ : T) :
    Within next (mid N n M σ Q r τ γ w t ρ)
      (BitYGaussian.output (RoughDyadicCoefficientCursor.run σ N.size (n+2) t))
      (nextPrice N n σ) := by
  let e := mid N n M σ Q r τ γ w t ρ
  have h := BitYGaussian.counted (idx 8 (num σ) (env:=e) rfl)
    (idx 9 (num N.size) (env:=e) rfl) (offset_cost (idx 11 (num n) (env:=e) rfl))
    (idx 1 (.bits t) (env:=e) rfl)
  exact h.mono (by unfold nextPrice; omega)

end
end BitYReaders
#print axioms BitYReaders.installed
#print axioms BitYReaders.start
#print axioms BitYReaders.second
