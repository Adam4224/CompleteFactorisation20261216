module

public import BitYPreAddAdapter
public import BitYPreScan

@[expose] public section

/-! The reached dense stage bound holds at every reduced point returned by
the preceding stage of the same genus-two curve. -/
noncomputable section
namespace BitYPre

open BitXCode BitYCost GuardedCantorArithmetic
open BitCantorDenseCoefficients (Dense poly)
open BitCantorDenseStep (Pair)
open BitYArithmetic (primePrice primePrice_bound)

def primeCap (w : ℕ) : ℕ :=
  1000000 * (NativeLiteralPrimeTest.constant+NativeLiteralPrimeTest.constant.size+1) * (w+1)^8

noncomputable def genusStageFee (n cap : ℕ) : ℕ :=
  primeCap cap.size+scalarCost n.size+8+identityCost n 8+(2*n.size+6)*(2*(curveAddPrice n+1)+85)+416

theorem genus_stage_priced {n p cap : ℕ} [NeZero n] [Fact (1<n)] [Fact p.Prime]
    {f : Dense (ZMod n)} {fTree : T} (hp : p∣n) (fr : RL (RZ n) f fTree) (fSize : f.length≤7)
    (monic : (poly f).Monic) (degree : (poly f).natDegree=5) :
    StagePrice (stageAdvanceCode curveAddCode) f fTree (SmallPoint hp f) cap (genusStageFee n cap) := by
  intro left l a aTree positive limit valid rep
  let env := scanEnv (stageAdvanceCode curveAddCode) n fTree left l aTree
  have hn : Within (.fst .outer) env (num n) 4 := Within.outer.left
  have hf : Within (.snd .outer) env fTree 4 := Within.outer.right
  have hl : Within (.fst (.snd .arg)) env (num l) 4 := Within.arg.right.left
  have ha : Within (.snd (.snd .arg)) env aTree 4 := Within.arg.right.right
  have big : 1<n := Fact.out
  have operations := curve_approach big fSize fr (fun a (h : SmallPoint hp f a) => h.2)
  obtain ⟨y,run,spec⟩ := advance_program_counted hn hf hl ha rep (by omega : 0<n) valid
    (identity_small hp f) (small_addition_closed hp monic degree) operations
  have limit : l.size≤cap.size := Nat.size_le_size (by omega)
  have pCap : primePrice l.size≤primeCap cap.size :=
    (primePrice_bound _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  exact ⟨y,run.mono (by unfold advanceCost genusStageFee; omega),spec⟩

theorem genus_scan_counted {n p cap left l : ℕ} [NeZero n] [Fact (1<n)] [Fact p.Prime]
    {f : Dense (ZMod n)} {a : Pair n} {fTree aTree : T} (hp : p∣n) (fr : RL (RZ n) f fTree)
    (ar : PairRel n a aTree) (fSize : f.length≤7) (monic : (poly f).Monic) (degree : (poly f).natDegree=5)
    (valid : SmallPoint hp f a) (limit : l+left≤cap) :
    ∃ y, Within (scanLoop (stageAdvanceCode curveAddCode))
      (scanEnv (stageAdvanceCode curveAddCode) n fTree left l aTree) y
      (left*scanRound (genusStageFee n cap) cap+12) ∧ RResult (PairRel n) (BitCantorStageCursor.scan f left l a) y :=
  scan_counted (genus_stage_priced hp fr fSize monic degree)
    (fun _ _ _ ha hit => stage_small hp monic degree ha _ hit) limit valid ar

end BitYPre
