module

public import NativeLateMainBands

@[expose] public section

/-! Astra 6.2. Integer cutoff, contraction and width checks for both
regimes of the printed limiting main descent. -/
noncomputable section
namespace NativeLateMainSchedule

open Filter Real FifthWindowCase
open scoped Topology

set_option maxRecDepth 5000
set_option maxHeartbeats 1700000

def threshold (N : ℕ) : ℕ := ⌈sqrt (mainDegree N:ℝ)⌉₊*timeBits N

def excess (k N e : ℕ) := e-baseBits k N

theorem proposalNonneg {k N e : ℕ} (late : 15≤k) {θ : ℝ} (θ0 : 0≤θ) :
    0≤proposal k N e θ := by
  have I := (interiorRange late).1
  unfold proposal
  exact div_nonneg (add_nonneg (by positivity) (mul_nonneg I (Nat.cast_nonneg _))) θ0

theorem highHalf {k N e : ℕ} (late : 15≤k) (tp : 1≤timeBits N)
    (active : 100*timeBits N≤e) : (step k N e (61/50):ℝ)≤(e:ℝ)/2 := by
  have act : (100:ℝ)*timeBits N≤e := by exact_mod_cast active
  have t : (1:ℝ)≤timeBits N := by exact_mod_cast tp
  have b := (baseRange late tp).2
  let z := proposal k N e (61/50)
  have hi := Nat.ceil_lt_add_one (proposalNonneg (N:=N) (e:=e) late (by norm_num : 0≤(61/50:ℝ)))
  have iv := mul_le_mul_of_nonneg_right (interiorRange late).2 (Nat.cast_nonneg (timeBits N))
  change (↑(max (baseBits k N) ⌈z⌉₊):ℝ)≤_
  rw [Nat.cast_max,max_le_iff]
  change (⌈z⌉₊:ℝ)<z+1 at hi
  change _<( (5001/10000:ℝ)*e+(5099/10000:ℝ)*baseBits k N+interior k*timeBits N)/(61/50)+1 at hi
  exact ⟨by linarith only [b,act,t],by linarith only [hi,b,iv,act,t]⟩

theorem lowContract {k N e : ℕ} (late : 15≤k) (tp : 200≤timeBits N) :
    (excess k N (step k N e (69/20)):ℝ)≤(29/200:ℝ)*excess k N e ∧
      ((excess k N e:ℝ)≤(timeBits N:ℝ)/100 → step k N e (69/20)=baseBits k N) := by
  have t : (200:ℝ)≤timeBits N := by exact_mod_cast tp
  have b := (baseRange (N:=N) late (by omega)).1
  let z := proposal k N e (69/20)
  have ht := Nat.ceil_lt_add_one (proposalNonneg (N:=N) (e:=e) late (by norm_num : 0≤(69/20:ℝ)))
  have iv := mul_le_mul_of_nonneg_right (interiorRange late).2 (Nat.cast_nonneg (timeBits N))
  have init : (e:ℝ)≤(excess k N e:ℝ)+baseBits k N := by
    exact_mod_cast (show e≤excess k N e+baseBits k N by dsimp [excess];omega)
  have raw : (⌈z⌉₊:ℝ)≤(baseBits k N:ℝ)+(29/200:ℝ)*excess k N e-(timeBits N:ℝ)/100 := by
    have zcheap : z+1≤(baseBits k N:ℝ)+(29/200:ℝ)*excess k N e-(timeBits N:ℝ)/100 := by
      dsimp only [z,proposal]
      linarith only [iv,init,b,t,(Nat.cast_nonneg (excess k N e) : (0:ℝ)≤excess k N e)]
    exact ht.le.trans zcheap
  change (excess k N (max (baseBits k N) ⌈z⌉₊):ℝ)≤_ ∧ (_ → max (baseBits k N) ⌈z⌉₊=baseBits k N)
  constructor
  · by_cases h : ⌈z⌉₊≤baseBits k N
    · rw [max_eq_left h];simp [excess]
    · rw [max_eq_right (le_of_not_ge h)]
      dsimp only [excess]
      rw [Nat.cast_sub (le_of_not_ge h)]
      change _≤(29/200:ℝ)*(excess k N e:ℝ)
      linarith only [raw,t]
  · intro small
    apply max_eq_left
    exact_mod_cast (show (⌈z⌉₊:ℝ)≤baseBits k N by linarith only [raw,small,t])

theorem widthGap {k N e : ℕ} (late : 15≤k) (tp : 200≤timeBits N)
    (lower : baseBits k N≤e) (thresholdSize : 100*timeBits N≤threshold N) :
    nextBits k N e + 1 ≤ widthBits k N e := by
  have b := (baseRange (N:=N) late (by omega)).1
  have t : (200:ℝ)≤timeBits N := by exact_mod_cast tp
  have lo : (baseBits k N:ℝ)≤e := Nat.cast_le.mpr lower
  let W : ℝ := (5001/10000:ℝ)*e+(5099/10000:ℝ)*baseBits k N
  have widthL : W≤(widthBits k N e:ℝ) := (widthRound e (baseBits k N)).1
  have iv := mul_le_mul_of_nonneg_right (interiorRange late).2 (Nat.cast_nonneg (timeBits N))
  have baseGap : (baseBits k N:ℝ)+1≤W := by
    dsimp only [W]
    linarith only [b,t,lo]
  by_cases h : threshold N<e
  · have act : (100:ℝ)*timeBits N≤e := by exact_mod_cast thresholdSize.trans h.le
    have hi := Nat.ceil_lt_add_one
      (proposalNonneg (N:=N) (e:=e) late (by norm_num : 0≤(61/50:ℝ)))
    have propGap : (⌈proposal k N e (61/50)⌉₊:ℝ)+1≤W := by
      change _< (W+interior k*timeBits N)/(61/50:ℝ)+1 at hi
      have w : (50:ℝ)*timeBits N≤W := by
        dsimp only [W]
        linarith only [act,(Nat.cast_nonneg (baseBits k N) : (0:ℝ)≤baseBits k N)]
      have bound : (W+interior k*timeBits N)/(61/50:ℝ)+2≤W := by dsimp only [W] at w ⊢; linarith only [w,iv,t]
      linarith only [hi,bound]
    unfold nextBits theta
    rw [if_pos (show ⌈sqrt (mainDegree N:ℝ)⌉₊*timeBits N<e from h)]
    unfold step
    rw [←max_add_add_right, max_le_iff]
    exact ⟨by exact_mod_cast baseGap.trans widthL,by exact_mod_cast propGap.trans widthL⟩
  · have hi := Nat.ceil_lt_add_one
      (proposalNonneg (N:=N) (e:=e) late (by norm_num : 0≤(69/20:ℝ)))
    have propGap : (⌈proposal k N e (69/20)⌉₊:ℝ)+1≤W := by
      change _<(W+interior k*timeBits N)/(69/20:ℝ)+1 at hi
      have w : (101/100:ℝ)*(baseBits k N:ℝ)≤W := by dsimp only [W];linarith only [lo]
      linarith only [hi,w,b,iv,t]
    unfold nextBits theta
    rw [if_neg (show ¬⌈sqrt (mainDegree N:ℝ)⌉₊*timeBits N<e from h)]
    unfold step
    rw [←max_add_add_right, max_le_iff]
    exact ⟨by exact_mod_cast baseGap.trans widthL,by exact_mod_cast propGap.trans widthL⟩

theorem stepDrop {k N e : ℕ} (late : 15≤k) (tp : 200≤timeBits N)
    (lower : baseBits k N≤e) (thresholdSize : 100*timeBits N≤threshold N) :
    baseBits k N≤nextBits k N e ∧
    nextBits k N e≤e ∧ (baseBits k N<e → nextBits k N e<e) := by
  refine ⟨le_max_left _ _,?_⟩
  by_cases h : threshold N<e
  · have active := thresholdSize.trans h.le
    have s := highHalf late (by omega : 1≤timeBits N) active
    have ep : (0:ℝ)<e := Nat.cast_pos.mpr (by omega)
    have cut : step k N e (61/50)<e := by exact_mod_cast (show (step k N e (61/50):ℝ)<e by linarith only [s,ep])
    unfold nextBits theta
    rw [if_pos (show ⌈sqrt (mainDegree N:ℝ)⌉₊*timeBits N<e from h)]
    exact ⟨cut.le,fun _ => cut⟩
  · unfold nextBits theta
    rw [if_neg (show ¬⌈sqrt (mainDegree N:ℝ)⌉₊*timeBits N<e from h)]
    have s := lowContract (e:=e) late tp
    obtain same | strict := lower.eq_or_lt
    · have z : excess k N e=0 := by unfold excess; omega
      have eq := s.2 (by simpa only [z,Nat.cast_zero] using (div_nonneg
        (Nat.cast_nonneg (timeBits N)) (by norm_num : (0:ℝ)≤100)))
      simp [eq,same]
    · have old : (0:ℝ)<(excess k N e:ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt strict)
      have cut : excess k N (step k N e (69/20))<excess k N e := by
        exact_mod_cast (show (excess k N (step k N e (69/20)):ℝ)<excess k N e by linarith only [s.1,old])
      have c : step k N e (69/20)<e := by unfold excess at cut; omega
      exact ⟨c.le,fun _ => c⟩

end NativeLateMainSchedule
