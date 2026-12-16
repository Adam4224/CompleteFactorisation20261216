module

public import OriginalMainRootedResidual
public import Mathlib.Data.Nat.Size
public import MainRoutedMarked

@[expose] public section

/-! Astra 6.2. Termination at the printed square-root switch, measured
in the input's second binary length. -/
noncomputable section
namespace MainActualDescentDepth
open Filter Real IntegerInputScales FifthWindowCase FifthIncoming MainInternalPhysicalEndpoint
open OriginalMainRootedResidual
open scoped Topology

def step (N e : ℕ) := next N e (printedTheta N e)

theorem half : ∀ᶠ N : ℕ in atTop, ∀ e : ℕ, baseBits N≤e → e≤firstBits N →
    2*(step N e-baseBits N)≤e-baseBits N := by
  filter_upwards [FifthHighBoxes.highRanges, MainInternalPhysicalScale.bounds,
    FifthOwnRationalPopulation.timeTop.eventually_ge_atTop 1000] with N high scale enough
  intro e lo hi
  have lp : 0<log (2:ℝ) := log_pos (by norm_num)
  have one : log (2:ℝ)≤1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have tp : 200≤timeBits N := by
    have x := mul_le_mul_of_nonneg_left one (Nat.cast_nonneg (timeBits N) : (0:ℝ)≤timeBits N)
    exact_mod_cast (show (200:ℝ)≤timeBits N by linarith only [scale.timeLow,x,enough])
  by_cases active : ⌈sqrt (mainDegree N:ℝ)⌉₊*timeBits N<e
  · have b := (high e (Or.inl active) hi).smoothHigh
    simp only [FifthHighBoxes.nextCutoff,Nat.cast_pow,Nat.cast_ofNat,log_pow,FifthHighBoxes.E] at b
    have m : (2:ℝ)*(FifthHighBoxes.nextBits N e:ℝ)≤e := by
      apply (mul_le_mul_iff_left₀ lp).mp
      nlinarith only [b,mul_nonneg (Nat.cast_nonneg e : (0:ℝ)≤e) lp.le]
    have m' : 2*FifthHighBoxes.nextBits N e≤e := by exact_mod_cast m
    simp only [step,printedTheta,if_pos active]
    change 2*(FifthHighBoxes.nextBits N e-baseBits N)≤e-baseBits N
    omega
  · have b := (ShortDescent.lowStep N e tp).1
    have nonneg := Nat.cast_nonneg (α:=ℝ) (ShortDescent.excess N e)
    have m : 2*ShortDescent.excess N (ShortDescent.low N e)≤ShortDescent.excess N e := by
      exact_mod_cast (show (2:ℝ)*(ShortDescent.excess N (ShortDescent.low N e):ℝ)≤ShortDescent.excess N e by
        linarith only [b,nonneg])
    simpa only [step,printedTheta,if_neg active,next,ShortDescent.low,ShortDescent.excess] using m

theorem starts : ∀ᶠ N : ℕ in atTop, firstBits N≤N.size := by
  filter_upwards [MainRoutedMarked.initialStep,MainRoutedMarked.earlyDecreases] with N init dec
  have h : firstBits N≤topBits N := by rw [←init]; exact dec 0 (by decide)
  exact h.trans ((Nat.sub_le _ _).trans ((Nat.div_le_self _ _).trans (Nat.sub_le _ _)))

/-- The level is carried at the base for any surplus fuel. -/
def capAt (N e : ℕ) := ShortDescent.run (step N) e

theorem bounds : ∀ᶠ N : ℕ in atTop,∀ e : ℕ,baseBits N≤e → e≤firstBits N → ∀ h : ℕ,
    baseBits N≤capAt N e h ∧ capAt N e h≤e ∧
    2^h*(capAt N e h-baseBits N)≤e-baseBits N := by
  filter_upwards [half,printedStep] with N shrink cut
  intro e elo ehi h
  induction h with
  | zero => simpa [capAt,ShortDescent.run] using And.intro elo (Nat.le_refl e)
  | succ h ih =>
    let b := capAt N e h
    have low : baseBits N≤step N b := le_max_left _ _
    have ub : step N b≤b := (cut b ih.1 (ih.2.1.trans ehi)).2.2.1
    refine ⟨low,ub.trans ih.2.1,?_⟩
    change 2^(h+1)*(step N b-baseBits N)≤e-baseBits N
    rw [pow_succ,Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ (shrink b ih.1 (ih.2.1.trans ehi))).trans ih.2.2

theorem terminal : ∀ᶠ N : ℕ in atTop,∀ e : ℕ,baseBits N≤e → e≤firstBits N →
    capAt N e N.size.size=baseBits N := by
  filter_upwards [bounds,starts] with N bound hN
  intro e elo ehi
  have b := bound e elo ehi N.size.size
  have small : e-baseBits N<2^N.size.size := (Nat.sub_le _ _).trans_lt ((ehi.trans hN).trans_lt (Nat.lt_size_self _))
  have zero : capAt N e N.size.size-baseBits N=0 := by
    by_contra nz
    have one : 1≤capAt N e N.size.size-baseBits N := Nat.pos_of_ne_zero nz
    have long := Nat.mul_le_mul_left (2^N.size.size) one
    omega
  omega
end MainActualDescentDepth
#print axioms MainActualDescentDepth.terminal
