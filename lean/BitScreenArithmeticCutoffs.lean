module

public import BitSeedSelection
public import BitPrivateBandTest
public import LatePrivateCutoffs
public import Batteries.Tactic.OpenPrivate
import all BitSeedSelection

@[expose] public section

/-! Astra 6.2. Evaluate the two exact five-screen cutoffs through the
already certified integer schedule. -/
namespace BitScreenArithmeticCutoffs
open BitSeedSelection.IntegerSchedule
open private auxiliaryDigit_eq mainTime_eq from BitSeedSelection
set_option maxHeartbeats 340000
set_option maxRecDepth 2400

def target (N : ℕ) (j : Fin 5) : ℕ :=
  2^BitPrivateBandTest.tag N j

def base (k N : ℕ) : ℕ :=
  2^⌈((auxiliaryDigit k:ℚ)/(baseDenominator k:ℚ))*mainTime N/(83/100)⌉₊

def baseCutoff (k N : ℕ) (j : Fin 5) : ℕ := min (base k N) (target N j)

theorem target_eq {N : ℕ} (pos : 0<N) (j : Fin 5) :
    target N j=MainPrivateScreenReports.cutoff N j := by
  rw [target,MainPrivateScreenReports.cutoff,BitPrivateBandTest.tag_eq pos]

theorem base_eq (k : ℕ) {N : ℕ} (pos : 0<N) :
    base k N=LatePrivateCutoffs.base k N := by
  unfold base LatePrivateCutoffs.base LatePrivateCutoffs.units LatePrivateCutoffs.baseQ
  rw [auxiliaryDigit_eq,LatePrivateCutoffs.digit_eq,mainTime_eq pos]; rfl

theorem base_cutoff_eq (k : ℕ) {N : ℕ} (pos : 0<N) (j : Fin 5) :
    baseCutoff k N j=LatePrivateCutoffs.baseCutoff k N j := by
  rw [baseCutoff,base_eq k pos,target_eq pos,LatePrivateCutoffs.baseCutoff]

end BitScreenArithmeticCutoffs

set_option linter.hashCommand false in
#print axioms BitScreenArithmeticCutoffs.target_eq
set_option linter.hashCommand false in
#print axioms BitScreenArithmeticCutoffs.base_cutoff_eq
