module

public import LateAuxiliarySchedule
public import MainRoutedSchedule

@[expose] public section

/-! Astra 6.2. The actual rounded main recurrence at a fixed limiting index.
The auxiliary and main terminal cutoffs use the same rounded integer. -/
noncomputable section
namespace NativeLateMainSchedule

open Filter Real FifthWindowCase
open MainRoutedSchedule (route)
open scoped Topology

set_option maxRecDepth 7000
set_option maxHeartbeats 1600000

abbrev A := LateAuxiliarySchedule.base
abbrev reserve := LateAuxiliarySchedule.reserve

def baseBits (j N : ℕ) := AuxiliaryPrintedScales.bits (83/100) (A j) N

def interior (j : ℕ) : ℝ := (1+(5001/10000)/(359/415))*(83/100:ℝ)⁻¹^3+reserve j

def theta (N e : ℕ) : ℝ :=
  if ⌈sqrt (mainDegree N:ℝ)⌉₊*timeBits N<e then 61/50 else 69/20

def proposal (j N e : ℕ) (θ : ℝ) : ℝ :=
  ((5001/10000:ℝ)*e+(5099/10000:ℝ)*baseBits j N+interior j*timeBits N)/θ

def step (j N e : ℕ) (θ : ℝ) :=
  max (baseBits j N) ⌈proposal j N e θ⌉₊

def nextBits (j N e : ℕ) := step j N e (theta N e)

def levelBits (j N : ℕ) : ℕ → ℕ
  | 0 => topBits N
  | i+1 => nextBits j N (levelBits j N i)

def highBits (j N : ℕ) : ℕ → ℕ
  | 0 => topBits N
  | i+1 => step j N (highBits j N i) (61/50)

def widthBits (j N e : ℕ) := boxBits e (baseBits j N)

def width (j N e : ℕ) : ℕ := 2^widthBits j N e

def sourceWidth (j N : ℕ) (i : Fin 5) := width j N (levelBits j N (route i))

def sourceCeiling (j N : ℕ) (i : Fin 5) : ℕ := 2^levelBits j N (route i)

def childCeiling (j N : ℕ) (i : Fin 5) : ℕ := 2^levelBits j N (route i+1)

def sigma (j N : ℕ) := (width j N (topBits N))^2*N.size^10

theorem terminal (j N : ℕ) : 2^baseBits j N=LateAuxiliarySchedule.baseCut j N := rfl

theorem baseFormula (j N : ℕ) :
    baseBits j N=⌈A j*timeBits N/(83/100)⌉₊ := rfl

theorem tightBase {j : ℕ} (late : 15≤j) :
    (96149971/100000000:ℝ)≤A j ∧ A j≤96149973/100000000 := by
  open LateAuxiliarySchedule in
  have r0 : 0≤root := rpow_nonneg (by norm_num) _
  have lo : (961499711/1000000000:ℝ)≤root := by
    by_contra! bad
    have z := pow_lt_pow_left₀ bad r0 (by decide : (3:ℕ)≠0)
    rw [cubeRoot] at z
    norm_num at z
  have hi : root≤(96149973/100000000:ℝ) := by
    by_contra! bad
    have z := pow_lt_pow_left₀ bad (by norm_num : (0:ℝ)≤96149973/100000000)
      (by decide : (3:ℕ)≠0)
    rw [cubeRoot] at z
    norm_num at z
  have s : (1000000000:ℝ)≤LateAuxiliarySchedule.denominator j := by
    exact_mod_cast (show 1000000000≤LateAuxiliarySchedule.denominator j from
      (by decide : 1000000000≤2^30).trans
      (Nat.pow_le_pow_right (by decide) (by omega : 30≤3*j+1)))
  open LateAuxiliarySchedule in
  have p : 0<(denominator j:ℝ) := by linarith only [s]
  open LateAuxiliarySchedule in
  have F : (denominator j:ℝ)*root<(baseDigit j:ℝ)+1 :=
    Nat.lt_floor_add_one ((denominator j:ℝ)*root)
  open LateAuxiliarySchedule in
  have G : (baseDigit j:ℝ)≤(denominator j:ℝ)*root :=
    Nat.floor_le (mul_nonneg p.le r0)
  open LateAuxiliarySchedule in
  change _≤(baseDigit j:ℝ)/denominator j ∧ (baseDigit j:ℝ)/denominator j≤_
  exact ⟨(le_div_iff₀ p).mpr (by nlinarith only [F,mul_le_mul_of_nonneg_left lo p.le,s]),
    (div_le_iff₀ p).mpr (G.trans (by simpa only [mul_comm] using (mul_le_mul_of_nonneg_left hi p.le)))⟩

theorem reserveRange {j : ℕ} (late : 15≤j) : 0≤reserve j ∧ reserve j≤1/1000000000 := by
  have big : (32768:ℝ)≤((2^j:ℕ):ℝ) := by
    exact_mod_cast (show 32768≤2^j from Nat.pow_le_pow_right (by decide : (0:ℕ)<2) late)
  have p : (0:ℝ)<((2^j:ℕ):ℝ) := by positivity
  have t : (1:ℝ)/((2^j:ℕ):ℝ)≤1/32768 := by
    apply (div_le_iff₀ p).mpr
    linarith only [big]
  change 0≤(1/((2^j:ℕ):ℝ))^2 ∧ (1/((2^j:ℕ):ℝ))^2≤_
  exact ⟨sq_nonneg _,(pow_le_pow_left₀ (by positivity) t 2).trans (by norm_num)⟩

theorem interiorRange {j : ℕ} (late : 15≤j) :
    0≤ interior j ∧ interior j≤2761/1000 := by
  have z := reserveRange late
  norm_num [interior]
  constructor <;> linarith only [z.1,z.2]

theorem baseRange {j N : ℕ} (late : 15≤j) (tp : 1≤timeBits N) :
    (96149971/83000000:ℝ)*timeBits N≤(baseBits j N:ℝ) ∧
    (baseBits j N:ℝ)≤3*timeBits N := by
  obtain ⟨al,au⟩ := tightBase late
  have tn : (0:ℝ)≤timeBits N := Nat.cast_nonneg _
  have t : (1:ℝ)≤timeBits N := by exact_mod_cast tp
  have l := mul_le_mul_of_nonneg_right al tn
  have u := mul_le_mul_of_nonneg_right au tn
  rw [baseFormula]
  have z0 : 0≤A j*timeBits N/(83/100:ℝ) := div_nonneg
    (mul_nonneg (al.trans' (by norm_num)) tn) (by norm_num)
  exact ⟨by linarith only [l,Nat.le_ceil (A j*timeBits N/(83/100:ℝ))],
    by linarith only [u,Nat.ceil_lt_add_one z0,t]⟩

theorem widthRound (e b : ℕ) :
    (5001/10000:ℝ)*e+(5099/10000:ℝ)*b≤boxBits e b ∧
    (boxBits e b:ℝ)≤(5001/10000:ℝ)*e+(5099/10000:ℝ)*b+1 := by
  have lo : 5001*e+5099*b≤10000*boxBits e b := by unfold boxBits;omega
  have hi : 10000*boxBits e b≤5001*e+5099*b+10000 := by unfold boxBits;omega
  have l : (5001:ℝ)*e+5099*(b:ℝ)≤10000*(boxBits e b:ℝ) := by exact_mod_cast lo
  have h : (10000:ℝ)*boxBits e b≤5001*(e:ℝ)+5099*(b:ℝ)+10000 := by exact_mod_cast hi
  exact ⟨by linarith only [l],by linarith only [h]⟩

theorem baseSmall {j N : ℕ} (late : 15≤j)
    (T : (timeBits N:ℝ)≤(topBits N:ℝ)/100000000) :
    (baseBits j N:ℝ)≤(topBits N:ℝ)/10000000 := by
  by_cases h : 1≤timeBits N
  · have b := (baseRange late h).2
    linarith only [T,b,(Nat.cast_nonneg (topBits N) : (0:ℝ)≤topBits N)]
  · have z : timeBits N=0 := by omega
    rw [baseFormula,z]
    simp only [Nat.cast_zero,mul_zero,zero_div,Nat.ceil_zero]
    positivity

theorem nextApprox {j N e : ℕ} (late : 15≤j) (Ebig : 100000000≤topBits N)
    (T : (timeBits N:ℝ)≤(topBits N:ℝ)/100000000)
    (B : (baseBits j N:ℝ)≤(topBits N:ℝ)/10000000) :
    MainRoutedSchedule.slope*(e:ℝ)≤step j N e (61/50) ∧
    (step j N e (61/50):ℝ)≤MainRoutedSchedule.slope*e+(topBits N:ℝ)/1000000 := by
  have I := interiorRange late
  have t0 : (0:ℝ)≤timeBits N := Nat.cast_nonneg _
  have b0 : (0:ℝ)≤baseBits j N := Nat.cast_nonneg _
  have e0 : (0:ℝ)≤topBits N := Nat.cast_nonneg _
  have i0 := mul_nonneg I.1 t0
  have iU := mul_le_mul_of_nonneg_right I.2 t0
  let z := proposal j N e (61/50)
  have hzL : MainRoutedSchedule.slope*(e:ℝ)≤z := by dsimp only [z,proposal,MainRoutedSchedule.slope]; linarith only [b0,i0]
  have hzU : z≤MainRoutedSchedule.slope*e+(topBits N:ℝ)/10000000 := by
    dsimp only [z,proposal,MainRoutedSchedule.slope]; linarith only [B,T,iU,e0]
  have z0 : 0≤z := (mul_nonneg (by norm_num [MainRoutedSchedule.slope]) (Nat.cast_nonneg e)).trans hzL
  change _≤((max (baseBits j N) ⌈z⌉₊:ℕ):ℝ) ∧
    ((max (baseBits j N) ⌈z⌉₊:ℕ):ℝ)≤_
  constructor
  · exact hzL.trans ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _)))
  · rw [Nat.cast_max]
    apply max_le
    · linarith only [B,e0,(mul_nonneg (by norm_num [MainRoutedSchedule.slope] : (0:ℝ)≤MainRoutedSchedule.slope)
        (Nat.cast_nonneg e))]
    · have big : (100000000:ℝ)≤topBits N := by exact_mod_cast Ebig
      linarith only [hzU,(Nat.ceil_lt_add_one z0).le,big]

theorem widthApprox {j N e : ℕ} (Ebig : 100000000≤topBits N)
    (B : (baseBits j N:ℝ)≤(topBits N:ℝ)/10000000) :
    (5001/10000:ℝ)*e≤widthBits j N e ∧
    (widthBits j N e:ℝ)≤(5001/10000:ℝ)*e+(topBits N:ℝ)/1000000 := by
  unfold widthBits
  have r := widthRound e (baseBits j N)
  have t : (100000000:ℝ)≤topBits N := by exact_mod_cast Ebig
  exact ⟨by linarith only [r.1,(Nat.cast_nonneg (baseBits j N) : (0:ℝ)≤baseBits j N)],
    by linarith only [r.2,t,B]⟩

end NativeLateMainSchedule
