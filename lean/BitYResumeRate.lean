module

public import BitYResumeForward
public import BitYExecuteRate

@[expose] public section

/-! A sufficient rate on the priced inputs to the private and public
drivers. The uniform exponential envelope eliminates dependence on
the captured environment without assuming a maximum is attained. -/
namespace BitYResume
open BitXCode BitYCost BitYSeedBuild BitYSparseCode
open BitXCode (index)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 7400000
open BitYFlag (RData AuxCalls PricedProbe)
open BitYFamily (Lookups)
open BitYProbeCount (access)
open BitYSetup (Installed σ)
open BitYBaseCalls (Coefficients)
open LateOpenedProbePayoff (Data)
open RoughFieldProbeComposition (Records)
open BitIntegerProbeCursor (recordForm)
open BitYBackend (Rate Cost)
open Filter

open BitYDispatch (ceiling History)
open BitSeedSelection.IntegerSchedule (mainDegree auxiliaryDegree mainDegree_eq auxiliaryDegree_eq)
open IntegerInputScales

variable {k : ℕ} {rh : RiemannHypothesis} {grh : CharacterAbel.GRH}

def Remaining (k : ℕ) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) : Prop :=
  ∃ (a : ℝ) (f : Cost (Request k)), a < ceiling k ∧ Rate a f ∧
    ∀ᶠ N : ℕ in atTop, ∀ q : Request k N, q.rh=rh → q.grh=grh → q.Paid (f N q)

theorem reduce (work : Remaining k rh grh) : BitYExecute.Remaining k rh grh := by
  obtain ⟨a,f,gap,fast,h⟩ := work
  obtain ⟨b,lo,hi⟩ := exists_between gap
  let F := fun N => ⌊Real.exp (b*H N)⌋₊
  have pos := fast.sign.trans lo.le
  let D := fun _ : ℕ => 0
  have ub : Rate (X:=History k rh grh D) b (fun N _ => F N) := by
    refine ⟨pos,fun η plus => ?_⟩
    filter_upwards [FifthOwnRationalPopulation.timeTop.eventually_ge_atTop 0] with N nonneg
    intro _
    exact (Nat.floor_le (Real.exp_pos _).le).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right plus.le) nonneg))
  refine ⟨D,b,_,hi,ub.add ((Rate.c 500).widen pos),?_⟩
  filter_upwards [h,fast.bound (b-a) (by linarith)] with N run bound
  intro z ρ x y _ _ inst P
  have d : mainDegree N-2=BitPublicAttempt.mainIndex N :=
    congrArg (fun i : ℕ => i-2) (mainDegree_eq z.pos)
  have e : auxiliaryDegree k N-2=BitPublicAttempt.auxiliaryIndex k N :=
    congrArg (fun i : ℕ => i-2) (auxiliaryDegree_eq (k:=k) z.pos)
  refine forward (A:=F N) z.yes ?_ ((congrArg (fun i => i+2) d).trans (BitPublicAttempt.mainDegree_exact N))
    ((congrArg (fun i => i+2) e).trans (BitPublicAttempt.auxiliaryDegree_exact k N)) P rh grh
  intro q
  obtain ⟨y,v⟩ := run q (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  have le := bound q
  rw [show a+(b-a)=b by ring] at le
  exact ⟨y,v.mono (Nat.le_floor le)⟩

theorem sufficient (work : ∃ᶠ k : ℕ in atTop, Remaining k rh grh) :
    ∃ᶠ k : ℕ in atTop, BitYRate.Rate BitYMachine.code k rh grh :=
  BitYExecute.sufficient (work.mono fun _ h => reduce h)

end
end BitYResume
#print axioms BitYResume.sufficient
