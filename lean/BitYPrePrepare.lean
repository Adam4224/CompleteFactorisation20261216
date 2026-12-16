module

public import BitYPreAuto
public import BitYPreAdvance
public import BitYPreDivisor
public import BitYPrePower

@[expose] public section

/-! Visits in the actual reached cofactor dispatcher, including the
materialized trial-divisor search and perfect-power search. -/
namespace BitYPre

open BitXCode BitYCost SmallFactorLiteralPrepare
open BitYArithmetic (primePrice)

set_option maxRecDepth 12000
set_option maxHeartbeats 3500000

def prepareTree {a : ℕ} : SmallFactorPreparation.Step a → T
  | .one _ => .pair (.tag 0) (.pair .nil .nil)
  | .prime _ => .pair (.tag 1) (.pair .nil .nil)
  | .divide d => .pair (.tag 2) (.pair (num d.val) .nil)
  | .compress w => .pair (.tag 3) (.pair (powerTree w) .nil)
  | .curves _ _ => .pair (.tag 4) (.pair .nil (.pair .nil .nil))

def powerSearchCost (w : ℕ) : ℕ := rangeCost w+w*(tryPowerCost w+32)+38*w+38
def prepareCost (a z : ℕ) : ℕ := trialDivisorCost a z+primePrice a.size+powerSearchCost a.size+1100

theorem prepare_counted (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {A Z ρ : T} {a z i j : ℕ} (pos : 0<a)
    (ha : Within A ρ (num a) i) (hz : Within Z ρ (num z) j) :
    Within (.app (.app (.app (.app (.app YPrograms.code.SmallFactorLiteralPrepare.prepareWith
      YPrograms.code.NativeLiteralPrimeTest.test) (.literal .nil)) A) Z) (.literal .nil)) ρ
      (prepareTree (prepareWith NativeLiteralPrimeTest.test (NativeLiteralPrimeTest.correct rh grh) a z pos))
      (i+j+prepareCost a z) := by
  let p := T.app (.app (.app (.app (.app YPrograms.code.SmallFactorLiteralPrepare.prepareWith
    YPrograms.code.NativeLiteralPrimeTest.test) (.literal .nil)) A) Z) (.literal .nil)
  change Within p ρ _ _
  have eqNat {A B ρ : T} {i j : ℕ} (x : Within A ρ (num a) i) (one : Within B ρ (num 1) j) :
      Within (.app (.app eqCode A) B) ρ (.bit (decide (a=1))) (i+j+176) :=
    (eq_apply x one).mono (by
      have h : min a.size (1:ℕ).size ≤ 1 := (min_le_right _ _).trans (by decide)
      omega)
  by_cases one : a=1
  · have cmp {A B ρ : T} {i j : ℕ} (x : Within A ρ (num a) i) (oneRep : Within B ρ (num 1) j) :
        Within (.app (.app eqCode A) B) ρ (.bit true) (i+j+176) := by
      simpa only [decide_eq_true one] using eqNat x oneRep
    rw [prepareWith,dite_eq_left one]
    have run := within_eval% p at ρ using [ha,hz,cmp]
    exact run.mono (by unfold prepareCost; omega)
  · have cmp {A B ρ : T} {i j : ℕ} (x : Within A ρ (num a) i) (oneRep : Within B ρ (num 1) j) :
        Within (.app (.app eqCode A) B) ρ (.bit false) (i+j+176) := by
      simpa only [decide_eq_false one] using eqNat x oneRep
    rw [prepareWith,dite_eq_right one]
    have prime {cap : T} :
        Within (BitYArithmetic.testBody NativeLiteralPrimeTest.constant) (.pair (num a) cap)
          (.bit (NativeLiteralPrimeTest.test a)) (primePrice a.size) := by
      obtain ⟨i,le,run⟩ := BitYArithmetic.test_counted NativeLiteralPrimeTest.constant a cap
      exact ⟨i,by unfold primePrice; omega,run⟩
    have division {X Y env : T} {i j : ℕ} (x : Within X env (num a) i) (y : Within Y env (num z) j) :=
      trial_divisor_counted x y
    have search {X env : T} {i : ℕ} (x : Within X env (num a) i) :
        Within (.app YPrograms.code.SmallFactorPreparation.power X) env
          (optionTree ((SmallFactorPreparation.power a).map powerTree)) (i+powerSearchCost a.size) := by
      simpa only [powerSearchCost,Nat.add_assoc] using first_power_counted x
    cases div : SmallFactorPreparation.trialDivisor a z <;>
      cases pow : SmallFactorPreparation.power a <;>
      by_cases tested : NativeLiteralPrimeTest.test a=true
    all_goals
      have notFalse : NativeLiteralPrimeTest.test a = decide (NativeLiteralPrimeTest.test a=true) := by
        cases NativeLiteralPrimeTest.test a <;> rfl
      have prime' := @prime
      rw [notFalse] at prime'
      simp only [div] at division
      simp only [pow] at search
      first
      | simp only [decide_eq_true tested] at prime'
      | simp only [decide_eq_false tested] at prime'
      first | rw [dite_eq_left tested] | rw [dite_eq_right tested] | skip
      try rw [pow]
      have run := within_eval% p at ρ using [ha,hz,cmp,division,prime',search]
      exact run.mono (by unfold prepareCost; omega)
end BitYPre
