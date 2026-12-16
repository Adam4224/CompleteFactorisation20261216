module

public import NativeLateMainBands
public import NativeLateMainIncoming

@[expose] public section

/-! Astra 6.2. The fixed Section 5 main local search and the rounded
limiting main local search differ on every sufficiently large input. -/
noncomputable section
namespace NativeLateMainNoFreeze

open Filter Real FifthWindowCase
open NativeLateMainSchedule
open scoped Topology
set_option maxRecDepth 9000
set_option maxHeartbeats 3500000

private theorem timeBig (B : ℕ) : ∀ᶠ N : ℕ in atTop,B≤timeBits N := by
  filter_upwards [(InputDegreeScale.sizeTop.comp InputDegreeScale.sizeTop).eventually_ge_atTop B]
    with N big
  change B≤N.size.size at big
  have d : 0<mainDegree N := ((by decide : 0<3).trans_le (ActualFieldDegree.rounding _).2.1)
  exact big.trans (Nat.le_mul_of_pos_left _ d)

theorem baseDifference {k : ℕ} (late : 15≤k) {N : ℕ} :
    ((FifthWindowCase.baseBits N:ℝ)+(timeBits N:ℝ)/83000000-1)≤
      (NativeLateMainSchedule.baseBits k N:ℝ) := by
  have h := mul_le_mul_of_nonneg_right (tightBase late).1 (Nat.cast_nonneg (timeBits N))
  have z := Nat.le_ceil (A k*timeBits N/(83/100:ℝ))
  have o := Nat.ceil_lt_add_one (show 0≤(9614997/10000000:ℝ)*timeBits N/(83/100:ℝ) by positivity)
  change _≤(NativeLateMainSchedule.baseBits k N:ℝ) at z
  change (FifthWindowCase.baseBits N:ℝ)<_ at o
  linarith only [h,z,o]

theorem topWidthDifference {k : ℕ} (late : 15≤k) {N : ℕ} :
    (boxBits (topBits N) (FifthWindowCase.baseBits N):ℝ)+timeBits N/200000000-2≤
      (widthBits k N (topBits N):ℝ) := by
  have t := (widthRound (topBits N) (NativeLateMainSchedule.baseBits k N)).1
  have v := (widthRound (topBits N) (FifthWindowCase.baseBits N)).2
  have e := baseDifference (N:=N) late
  unfold widthBits
  linarith only [v,e,t,(Nat.cast_nonneg (timeBits N) : (0:ℝ)≤timeBits N)]

theorem differentTop {k : ℕ} (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop,parentV N<width k N (topBits N) := by
  filter_upwards [timeBig 1000000000] with N big
  have b : (1000000000:ℝ)≤timeBits N := by exact_mod_cast big
  have h := topWidthDifference (N:=N) late
  have lt : boxBits (topBits N) (FifthWindowCase.baseBits N)<widthBits k N (topBits N) := by
    exact_mod_cast (show (boxBits (topBits N) (FifthWindowCase.baseBits N):ℝ)<widthBits k N (topBits N) by
      linarith only [b,h])
  unfold parentV width
  exact Nat.pow_lt_pow_right (by decide) lt

theorem differentFirstChild {k : ℕ} (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop,MainRoutedSchedule.levelBits N 1<levelBits k N 1 := by
  filter_upwards [agreeHigh late,timeBig 1000000000] with N eq tBig
  rw [eq 1 (by decide)]
  let b := FifthWindowCase.baseBits N
  let B := NativeLateMainSchedule.baseBits k N
  let e := topBits N
  let t := timeBits N
  let x := ((5001/10000:ℝ)*e+(5099/10000:ℝ)*b+FifthWindowCase.interior*t)/(61/50:ℝ)
  let X := proposal k N e (61/50)
  have tL : (1000000000:ℝ)≤t := by dsimp only [t];exact_mod_cast tBig
  have bL : (b:ℝ)+(t:ℝ)/83000000-1≤B := baseDifference (N:=N) late
  have bd : b<B := by exact_mod_cast (show (b:ℝ)<B by linarith only [tL,bL])
  have i := (reserveRange late).1
  have it : -(1/1000000000:ℝ)*t≤(NativeLateMainSchedule.interior k-FifthWindowCase.interior)*t := by
    have h : -(1/1000000000:ℝ)≤NativeLateMainSchedule.interior k-FifthWindowCase.interior := by
      unfold NativeLateMainSchedule.interior FifthWindowCase.interior
      linarith only [i]
    exact mul_le_mul_of_nonneg_right h (Nat.cast_nonneg t)
  have xd : x+1<X := by
    dsimp only [x,X,proposal,e,b,B,t] at *
    rw [sub_mul] at it
    linarith only [tL,bL,it]
  have o : 0≤x := by
    dsimp only [x]
    have h : 0≤FifthWindowCase.interior := by norm_num [FifthWindowCase.interior]
    exact div_nonneg (add_nonneg (by positivity) (mul_nonneg h (Nat.cast_nonneg t))) (by norm_num)
  have xl : ⌈x⌉₊<⌈X⌉₊ := by
    exact_mod_cast ((Nat.ceil_lt_add_one o).trans_le (xd.le.trans (Nat.le_ceil X)))
  change max b ⌈x⌉₊<max B ⌈X⌉₊
  exact max_lt (bd.trans_le (le_max_left _ _)) (xl.trans_le (le_max_right _ _))

end NativeLateMainNoFreeze
