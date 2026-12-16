module

public import RecognitionSchedule
public import RecognitionScale

@[expose] public section

/-! Astra 6.2. Uniform eventual numerical hypotheses for the actual ceiling-selected
prime interval and all log smoothness cutoffs in the recognition envelope. -/
noncomputable section
namespace RecognitionReady
open Real Filter RecognitionSchedule PrimeStripTransfer
open scoped Topology Classical

structure Ready (V Y C : ℝ) : Prop where
  large : 16≤V
  pos : 0<V
  even : Even (length V Y)
  two : 2≤length V Y
  count : (length V Y:ℝ)≤V
  equals : (length V Y:ℝ)*centre V Y=V
  widthPos : 2≤width V Y
  narrow : width V Y≤centre V Y/100
  within : centre V Y≤V
  minPrime : 2≤Real.exp (centre V Y-width V Y)
  maxPrime : Real.exp (centre V Y+width V Y)<(⌊Real.exp Y⌋₊:ℝ)+1
  dominates : (1040+8*constant C)*(V+1)^2≤Real.exp (centre V Y/100)
  exponential : 1048576*(8*V)≤Real.exp (V/20)
  power : 64*(8*V)≤(2:ℝ)^(length V Y)
  period : (8*V)^2≤Real.exp (3*V/100)

theorem eventuallyReady (C : ℝ) :
    ∀ᶠ V : ℝ in atTop, ∀Y : ℝ,root V≤Y → Y≤(root V)^2 → Ready V Y C := by
  have base := eventuallySetup
  have slow := expDominates (1040+8*constant C) (1/300) (by norm_num) 2
  have big := expDominates 8388608 (1/20) (by norm_num) 1
  have power := expDominates 512 (1/2) (by norm_num) 1
  have period := expDominates 64 (3/100) (by norm_num) 2
  filter_upwards [base,slow,big,power,period,eventually_ge_atTop (16:ℝ)] with V base slow big power period large
  intro Y yl yh
  obtain ⟨v₁,logLarge,r₀,lr⟩ := base
  obtain ⟨even,two,eq,kr,br,bv,wp,wb,top,_⟩ := setup v₁ logLarge r₀ lr yl yh
  have vp : 0<V := by linarith only [large]
  have rp : 0≤root V := by linarith only [r₀]
  have rr : 0≤(root V)^2-1 := by nlinarith only [r₀,sq_nonneg (root V-1)]
  have rv : root V≤V := by nlinarith only [rootCube vp.le,mul_nonneg rp rr]
  have kp : 0≤(length V Y:ℝ) := Nat.cast_nonneg _
  have kv : (length V Y:ℝ)≤V := by
    nlinarith only [mul_nonneg kp (show 0≤centre V Y-1 by linarith only [br,r₀]),eq]
  have small : 2≤Real.exp (centre V Y-width V Y) := by
    linarith only [Real.add_one_le_exp (centre V Y-width V Y),wb,wp]
  have upper := (Real.exp_le_exp.mpr top).trans_lt (Nat.lt_floor_add_one (Real.exp Y))
  refine ⟨large,vp,even,two,kv,eq,wp,wb,bv,small,upper,slow.trans (Real.exp_le_exp.mpr ?_),?_,?_,?_⟩
  · linarith only [br]
  · apply le_trans _ (big.trans (Real.exp_le_exp.mpr (show 1/20*root V≤V/20 by linarith only [rv])))
    norm_num;linarith
  · rw [←Real.exp_log (by norm_num : (0:ℝ)<2),←Real.exp_nat_mul]
    apply le_trans _ (power.trans (Real.exp_le_exp.mpr ?_))
    · norm_num;linarith
    · nlinarith only [mul_nonneg kp (show 0≤Real.log 2-1/2 by linarith only [RecognitionScale.log2lower]),kr]
  · apply le_trans _ (period.trans (Real.exp_le_exp.mpr (show 3/100*root V≤3*V/100 by linarith only [rv])))
    nlinarith only [vp]

end RecognitionReady
#print axioms RecognitionReady.eventuallyReady
