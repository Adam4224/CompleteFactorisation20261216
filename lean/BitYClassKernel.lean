module

public import BitYClassPaid
public import BitYRetainTest

@[expose] public section

/-! The remaining rectangle computation starts on three bounded prime
lists, after all random draws, argument projections and thinning. -/
namespace BitYClassBox
open BitXCode BitYCost BitYSeedBuild BitYSparseCode
open BitXCode (index nums)
open BitYClassInner (Job)
open BitYRetainProduct (yes yes_eq test_job productFee)
open KalaiOuterAcceptance (scale)
open KalaiBinaryClassCursor (Limits)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 7400000
variable {N K : ℕ} {ρ : T} {L : Limits}

noncomputable def core :=
  YPrograms.code.KalaiCarriedFactors.runFactored.right.right.right.right.right.right.right.right.right

theorem core_eq : YPrograms.code.KalaiCarriedFactors.runFactored = curry 9 core := rfl

noncomputable def args (N : ℕ) (L : Limits) (d u v : List ℕ) (ρ : T) :=
  put [num N,nums d,nums u,nums v,.nil,.nil,.nil,num L.blocks,num L.trials] (curry 9 core) ρ

def Good (N : ℕ) (ps : List ℕ) :=
  (∀ p ∈ ps,p.Prime) ∧ ps.prod ≤ 2^(scale N+1)

def Kernel (N : ℕ) (L : Limits) (K : ℕ) :=
  ∀ d u v, Good N d → Good N u → Good N v → ∀ ρ, Job core (args N L d u v ρ) K

def charged (N : ℕ) (L : Limits) (K : ℕ) :=
  BitYBandBudget.budget N L (K+200+productFee (scale N+2))

theorem kernel_paid (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (h : Kernel N L K) (ρ : T) : BitYClassProposal.Boxes N L ρ (charged N L K) := by
  apply boxes rh grh
  intro i j le x y z hx hy hz a lt
  let e := lastEnv ρ N L i j x y z a
  have size : a.size ≤ scale N+2 :=
    (Nat.size_le.mpr lt).trans (by omega)
  apply test_job (idx 0 (num a) (env:=e) rfl) size hx (idx 3 x (env:=e) rfl)
  obtain ⟨d,rfl,hd,bd⟩ := hx
  obtain ⟨u,rfl,hu,bu⟩ := hy
  obtain ⟨v,rfl,hv,bv⟩ := hz
  obtain ⟨f,make,run⟩ := h d u v ⟨hd,bd⟩ ⟨hu,bu⟩ ⟨hv,bv⟩ e
  refine ⟨f,?_,fun b => ?_⟩
  · have n := idx 8 (num N) (env:=e) rfl
    have l := idx 4 (BitYPrivate.drawLimitTree L) (env:=e) rfl
    have d' := idx 3 (.pair (nums d) (.pair .nil .nil)) (env:=e) rfl
    have u' := idx 2 (.pair (nums u) (.pair .nil .nil)) (env:=e) rfl
    have v' := idx 1 (.pair (nums v) (.pair .nil .nil)) (env:=e) rfl
    rw [yes_eq,core_eq]
    exact (Within.app (.app (.app (.app (.app (.app (.app (.app (.app .lam n .lam)
      (.app .lam d' Within.arg.left) .lam) (.app .lam u' Within.arg.left) .lam)
      (.app .lam v' Within.arg.left) .lam) .literal .lam) .literal .lam) .literal .lam)
      (.app .lam l Within.arg.fst) .lam) (.app .lam l Within.arg.snd.snd.snd.fst) make).mono (by omega)
  · obtain ⟨o,t⟩ := run b
    exact ⟨o,t.mono (by omega)⟩
end
end BitYClassBox
#print axioms BitYClassBox.kernel_paid
