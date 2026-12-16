module

public import BitYExecutePrepared
public import BitYBatchFits

@[expose] public section

/-! The full pre-private cost, including probe computation, has rate
at most one half. Only paid calls after probe success remain. -/
namespace BitYExecute
open BitXCode BitYCost BitYSeedBuild BitYSparseCode BitYFeasible
open BitYReaders (Reads Reply Tags somePair)
open BitXCode (index)
open BitYBaseCalls (Coefficients)
open BitYArithmetic (primeCode)
noncomputable section
set_option maxRecDepth 40000
set_option maxHeartbeats 10500000
open BitYSetup (get Produced RSeed)
open LateOpenedFieldColumns (Seed)
open FifthIncomingNormalization (M)
open LateAuxiliarySchedule (fieldHeight)
open RoughFieldProbeComposition (Records)
open NativeLiteralPrimeTest (test)
open BitYVisits (unique reached)
open BitPublicAttempt (Ready)
open BitDenseSeededWatchdog (Runtime)
open ReachedVerifiedFactorOutput (Factor)
open LateOpenedProbePayoff (Data)
open BitIntegerProbeCursor (recordForm)
open RoughSourcedProbeCursor (initial)
open BitYSetup (Continue)
open BitYBaseCalls (c e)
open BitSeedSelection.IntegerSchedule (mainDegree auxiliaryDegree mainDegree_eq auxiliaryDegree_eq)
open BitYDispatch (History)
open Filter IntegerInputScales

open BitYBackend (Cost Rate)
open BitYDispatch (ceiling)
open Filter

theorem prefix_rate (X : ℕ → Type) (k : ℕ) :
    Rate (X:=X) (1/2) (fun N _ => fee k N) := by
  have zero : (0:ℝ) ≤ 1/2 := by norm_num
  have family : Rate (X:=X) (1/2) (fun N _ => probes N) := by
    refine ⟨zero,fun η pos => ?_⟩
    filter_upwards [FifthOwnRationalPopulation.timeTop.eventually_ge_atTop 0] with N nonneg
    intro _
    exact (Nat.floor_le (Real.exp_pos _).le).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right pos.le) nonneg))
  obtain ⟨m,h⟩ := BitYReaders.total_small k
  have u := (Rate.bits (X:=X)).add (.c 2)
  have v : Rate (X:=X) 0 (fun N _ =>
      BitYReaders.total k N (mainDegree N-2) (auxiliaryDegree k N-2)) :=
    (u.pow m).mono (Eventually.of_forall (fun N _ => h N))
  have s := (family.add ((u.pow (BitYSeed.exp BitYSetup.sizeFast)).widen zero)).add
    ((Rate.c 4500).widen zero)
  exact ((v.widen zero).add s).add ((Rate.c 1800).widen zero)

def Remaining (k : ℕ) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) : Prop :=
  ∃ (D : ℕ → ℕ) (a : ℝ) (f : Cost (History k rh grh D)),
    a < ceiling k ∧ Rate a f ∧
      ∀ᶠ N : ℕ in atTop, ∀ z : History k rh grh D N, OnPath z (f N z)

theorem reduce {k : ℕ} {rh : RiemannHypothesis} {grh : CharacterAbel.GRH} (late : 15 ≤ k)
    (r : Remaining k rh grh) : BitYReduced.Remaining k rh grh := by
  obtain ⟨D,a,f,gap,rate,pay⟩ := r
  have h : 1/2 < ceiling k := by
    unfold ceiling
    linarith only [BitYBatchFits.pivot_lower late,BitYCutoff.e_pos k]
  exact ⟨D,max (1/2) a,_,max_lt h gap,((prefix_rate _ k).widen (le_max_left _ _)).add
    (rate.widen (le_max_right _ _)),prepared late pay⟩

theorem sufficient {rh : RiemannHypothesis} {grh : CharacterAbel.GRH}
    (steps : ∃ᶠ k : ℕ in atTop, Remaining k rh grh) :
    ∃ᶠ k : ℕ in atTop, BitYRate.Rate BitYMachine.code k rh grh :=
  BitYReduced.sufficient ((steps.and_eventually (eventually_ge_atTop 15)).mono
    fun _ h => reduce h.2 h.1)

end
end BitYExecute
#print axioms BitYExecute.prefix_rate
#print axioms BitYExecute.sufficient
