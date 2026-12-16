module

public import NativeLateMainBands
public import MainRoutedRational

@[expose] public section

/-! Astra 6.2. Arithmetic gates for the exact late routed rational bands. -/
noncomputable section
namespace NativeLateMainSchedule

open Filter Real Finset IntegerInputScales FifthWindowCase
open FifthOwnRationalPopulation (workScale workTop scaleTop mainRanges fieldHeight rationalCutoff)
open FifthHighBoxes (E)
open MainRoutedSchedule (Bands xfracRange windowBounds)
open MainRoutedRational (lowEdge)
open scoped Topology Classical
set_option maxRecDepth 8000
set_option maxHeartbeats 2300000
structure Gates (k N : ℕ) (j : Fin 5) (s : ℕ) : Prop where
  fieldLarge : 32≤fieldHeight N
  fieldLog : workScale N≤log (fieldHeight N:ℝ)
  widthLarge : 32≤sourceWidth k N j
  widthCap : sourceWidth k N j^2≤fieldHeight N
  widthPrime : sourceWidth k N j≤3*fieldHeight N/4
  upperTag : 2*lowEdge s≤3*fieldHeight N/4
  tagAboveSmooth : rationalCutoff N≤lowEdge s
  childAboveTag : childCeiling k N j<lowEdge s
  childUnderWidth : childCeiling k N j≤sourceWidth k N j/2

theorem actualGuards {k : ℕ} (late : 15≤k) : ∀ᶠ N : ℕ in atTop,∀j s,Bands N j s → Gates k N j s := by
  filter_upwards [actualBands late,windowBounds,mainRanges,MainInternalPhysicalScale.bounds,
    workTop.eventually_ge_atTop 10000,scaleTop.eventually_ge_atTop 1000000000,FifthOwnRationalPopulation.timeTop.eventually_gt_atTop 0]
    with N bands win main phys Wbig xBig Hpos
  intro j s hs
  let V := sourceWidth k N j
  let M := fieldHeight N
  let P := lowEdge s
  let W := workScale N
  have Wp : 0<W := by linarith only [Wbig]
  have WH : 1000000000*H N≤W := mul_le_mul_of_nonneg_right xBig Hpos.le
  have vp : 0<(V:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have pp : 0<(P:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have ml : W≤log (M:ℝ) := main.2.2.2.2.1
  have mp : 0<(M:ℝ) := by
    by_contra! hp
    have z := le_antisymm hp (Nat.cast_nonneg M)
    rw [z,log_zero] at ml
    exact (not_le.mpr Wp) ml
  have v := bands j s hs
  have vl : (3/500:ℝ)*W≤log (V:ℝ) := by
    have z := v.widthLarge
    have w : (3/5:ℝ)*W≤E (topBits N) := main.1
    linarith only [z,w]
  have vu : log (V:ℝ)≤(350/1000:ℝ)*W := by
    have z := v.widthSmall
    have w : E (topBits N)≤(698/1000:ℝ)*W := phys.top
    linarith only [z,w,Wp]
  have pl : (1/100:ℝ)*W≤log (P:ℝ) := by
    have x := mul_le_mul_of_nonneg_right (xfracRange j).1
      (show (0:ℝ)≤topBits N by exact Nat.cast_nonneg _)
    have l := (win j s hs).1
    have z : (1/40:ℝ)*(topBits N:ℝ)≤((s-1:ℕ):ℝ) := by
      linarith only [x,l,(Nat.cast_nonneg (topBits N) : (0:ℝ)≤topBits N)]
    have pay := mul_le_mul_of_nonneg_right z (log_pos (by norm_num : (1:ℝ)<2)).le
    have logP : log (P:ℝ)=((s-1:ℕ):ℝ)*log 2 := by simp [P,lowEdge,log_pow]
    rw [logP]
    have w : (3/5:ℝ)*W≤E (topBits N) := main.1
    linarith only [pay,w,Wp,show (1/40:ℝ)*(topBits N:ℝ)*log 2=E (topBits N)/40 by unfold E;ring]
  have pu : log (P:ℝ)≤(7/10:ℝ)*W := by
    have rz := (win j s hs).2
    have x := mul_le_mul_of_nonneg_right (xfracRange j).2
      (show (0:ℝ)≤topBits N by exact Nat.cast_nonneg _)
    have a : ((s-1:ℕ):ℝ)≤s := Nat.cast_le.mpr (Nat.sub_le _ _)
    have z : ((s-1:ℕ):ℝ)≤topBits N := by
      linarith only [rz,x,a,(Nat.cast_nonneg (topBits N) : (0:ℝ)≤topBits N)]
    have pay := mul_le_mul_of_nonneg_right z (log_pos (by norm_num : (1:ℝ)<2)).le
    have logP : log (P:ℝ)=((s-1:ℕ):ℝ)*log 2 := by simp [P,lowEdge,log_pow]
    rw [logP]
    have w : E (topBits N)≤(698/1000:ℝ)*W := phys.top
    exact pay.trans (le_trans w (by linarith only [Wp]))
  have m32 : 32≤M := by
    have b32 : log (32:ℝ)≤31 := by
      simpa only [show (32:ℝ)-1=31 by norm_num] using log_le_sub_one_of_pos (by norm_num : (0:ℝ)<32)
    exact_mod_cast (log_le_log_iff (by norm_num : (0:ℝ)<32) mp).mp (by linarith only [b32,ml,Wbig])
  have v32 : 32≤V := by
    have b32 : log (32:ℝ)≤31 := by
      simpa only [show (32:ℝ)-1=31 by norm_num] using log_le_sub_one_of_pos (by norm_num : (0:ℝ)<32)
    exact_mod_cast (log_le_log_iff (by norm_num : (0:ℝ)<32) vp).mp (by linarith only [b32,vl,Wbig])
  have vCap : V^2≤M := by
    have logCap : log ((V:ℝ)^2)≤log (M:ℝ) := by rw [log_pow];norm_num;linarith only [vu,ml,Wp]
    exact_mod_cast (log_le_log_iff (sq_pos_of_pos vp) mp).mp logCap
  have vPrime : V≤3*M/4 := by
    have two : 2*V≤V^2 := by
      rw [pow_two]
      exact Nat.mul_le_mul_right V (by omega)
    omega
  have pCap : 4*P≤M := by
    have quad : 0<(4:ℝ)*(P:ℝ) := mul_pos (by norm_num) pp
    have l : log ((4:ℝ)*(P:ℝ))≤log (M:ℝ) := by
      rw [log_mul (by norm_num) pp.ne']
      linarith only [pu,ml,Wbig,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
    exact_mod_cast (log_le_log_iff quad mp).mp l
  have yP : rationalCutoff N≤P := by
    have yp : 0<(rationalCutoff N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
    have yl : log (rationalCutoff N:ℝ)≤1100*H N := main.2.2.2.2.2.2.2
    exact_mod_cast (log_le_log_iff yp pp).mp (by linarith only [yl,pl,WH,Hpos])
  exact ⟨m32,ml,v32,vCap,vPrime,by omega,yP,v.routeLow,v.rootFits⟩



end NativeLateMainSchedule
