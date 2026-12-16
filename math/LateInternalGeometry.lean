module

public import NativeLateMainLimits
public import Batteries.Tactic.OpenPrivate
public import PhysicalLateMainCalibration
public import NativeLateMainNoFreeze
public import NativeLateMainDescent
public import NativeLateMainAnchors
import all NativeLateMainNoFreeze

@[expose] public section

/-! Astra 6.2. True widths, incoming root cap and rounded child cutoff for
all internal levels of a fixed late schedule, including its last genuine box. -/
noncomputable section
namespace LateInternalGeometry

open Filter Real IntegerInputScales FifthWindowCase
open NativeLateMainSchedule
open FifthIncomingNormalization (M)
open FifthOwnRationalPopulation (rootScale scaleTop workScale workTop timeTop mainRanges)
open FifthHighBoxes (E)
open scoped Topology
set_option maxRecDepth 18000
set_option maxHeartbeats 7200000
open private timeBig from NativeLateMainNoFreeze

abbrev lower (k N : ℕ) := NativeLateMainSchedule.baseBits k N
abbrev upper (k N : ℕ) := levelBits k N 1
abbrev cut (k N e : ℕ) := nextBits k N e

theorem Emono {x y : ℕ} (h : x≤y) : E x≤E y :=
  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (log_nonneg (by norm_num))

theorem widthLog (k N e : ℕ) : log (width k N e:ℝ)=E (widthBits k N e) := by
  simp only [width,E,Nat.cast_pow,Nat.cast_ofNat,log_pow]

theorem eToWidth (k N e : ℕ) : E e≤2*log (width k N e:ℝ) := by
  rw [widthLog]
  have h : e≤2*widthBits k N e := by unfold widthBits boxBits;omega
  simpa only [E,Nat.cast_mul,Nat.cast_ofNat,mul_assoc] using Emono h

theorem widthMonotone (k N : ℕ) : Monotone (width k N) := by
  intro e f ef
  unfold width widthBits boxBits
  exact Nat.pow_le_pow_right (by decide)
    (Nat.div_le_div_right (Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ ef) _) _))

theorem baseWidth {k N e : ℕ} (h : lower k N≤e) :
    (101/100:ℝ)*E (lower k N)≤log (width k N e:ℝ) := by
  rw [widthLog]
  have w := (widthRound e (lower k N)).1
  have z := mul_le_mul_of_nonneg_right w (log_nonneg (by norm_num : (1:ℝ)≤2))
  have lo := mul_le_mul_of_nonneg_left (Emono h) (by norm_num : (0:ℝ)≤5001/10000)
  change (101/100:ℝ)*((lower k N:ℝ)*log 2)≤(boxBits e (lower k N):ℝ)*log 2
  unfold E at lo
  linarith only [z,lo]

theorem reserveReady {k : ℕ} (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop,
      200≤timeBits N ∧ 100*timeBits N≤threshold N ∧ 64≤lower k N ∧
      lower k N<upper k N ∧ upper k N≤topBits N ∧
      (24/25:ℝ)*H N≤E (lower k N) ∧ E (upper k N)≤workScale N/3 := by
  have h := NativeLateMainLimits.actualLevel late (by decide : 1≤5)
  have c : MainRoutedSchedule.slope^1*(250/359:ℝ)<1/3 := by norm_num [MainRoutedSchedule.slope]
  filter_upwards [timeBig 200,scaleTop.eventually_ge_atTop 20000,MainInternalPhysicalScale.bounds,
    FifthNumericalDebit.bitsTop.eventually_ge_atTop 64,
    MainInternalRational.terminalLog,agreeHigh late,
    highAssumption late,h.eventually (gt_mem_nhds c),
    workTop.eventually_gt_atTop 0] with N time aBig phy bits term agree high hi Wp
  have dl : (10000:ℝ)≤mainDegree N := by linarith only [phy.degreeLow,aBig]
  have apex : (100:ℝ)≤sqrt (mainDegree N:ℝ) := (le_sqrt (by norm_num) (Nat.cast_nonneg _)).mpr (by simpa only [show (100:ℝ)^2=10000 by norm_num] using dl)
  have T : 100*timeBits N≤threshold N :=
    Nat.mul_le_mul_right _ (Nat.cast_le.mp (apex.trans (Nat.le_ceil _)))
  have B := (NativeLateMainIncoming.baseMonotone late N)
  have C := Emono B
  have bits' := bits.trans B
  have topOver : threshold N<topBits N := by
    have v := high 0 (by decide)
    exact v
  have bTop : lower k N<topBits N := by
    have BL := (baseRange (N:=N) late (by omega)).2
    have z : (100*timeBits N:ℝ)<topBits N := by exact_mod_cast T.trans_lt topOver
    have u : (0:ℝ)<timeBits N := by exact_mod_cast (show 0<timeBits N by omega)
    exact Nat.cast_lt.mp (by linarith only [BL,z,u] : (lower k N:ℝ)<topBits N)
  have highOne : threshold N<upper k N := by
    rw [show upper k N=highBits k N 1 from agree 1 (by decide)]
    exact high 1 (by decide)
  have b1 : lower k N<upper k N := by
    have low := (baseRange (N:=N) late (by omega)).2
    have v : (100*timeBits N:ℝ)<upper k N := by exact_mod_cast T.trans_lt highOne
    have u : (0:ℝ)<timeBits N := by exact_mod_cast (show 0<timeBits N by omega)
    exact Nat.cast_lt.mp (by linarith only [low,v,u] : (lower k N:ℝ)<upper k N)
  refine ⟨time,T,bits',b1,?_,?_,?_⟩
  · exact (stepDrop late time bTop.le T).2.1
  · have l : (24/25:ℝ)*H N≤E (FifthWindowCase.baseBits N) := by
      simpa only [E,Nat.cast_pow,Nat.cast_ofNat,log_pow] using term
    exact l.trans C
  · have z : E (upper k N)/workScale N<1/3 := hi
    have t : E (upper k N)<(1/3:ℝ)*workScale N := by
      have p := mul_lt_mul_of_pos_right z Wp
      rw [div_mul_cancel₀ _ Wp.ne'] at p
      exact p
    exact t.le.trans_eq (by ring)

theorem deepest {k : ℕ} (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop,∃i : ℕ,0< i ∧
      lower k N<levelBits k N i ∧ levelBits k N i≤upper k N ∧
      theta N (levelBits k N i)=69/20 ∧ levelBits k N (i+1)=lower k N := by
  filter_upwards [reserveReady late] with N g
  obtain ⟨time,th,_,strict,_,_,_⟩:=g
  have next (e : ℕ) (lo : lower k N≤e) := stepDrop late time lo th
  have atDepth (i : ℕ) : lower k N≤levelBits k N (i+1) ∧ levelBits k N (i+1)≤upper k N := by
    induction i with
    | zero => exact ⟨strict.le,le_rfl⟩
    | succ i ih =>
      have step := next _ ih.1
      exact ⟨step.1,step.2.1.trans ih.2⟩
  have hitting (d : ℕ) : ∀i : ℕ,levelBits k N (i+1)-lower k N=d →
      ∃j : ℕ,i≤j ∧ levelBits k N (j+1)=lower k N := by
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro i di
      by_cases eq : levelBits k N (i+1)=lower k N
      · exact ⟨i,le_rfl,eq⟩
      · have lo := (atDepth i).1
        have s := (next _ lo).2.2 (lt_of_le_of_ne lo (Ne.symm eq))
        have l := (atDepth (i+1)).1
        have step : levelBits k N (i+1+1)<levelBits k N (i+1) := s
        have dec : levelBits k N (i+1+1)-lower k N<d := by omega
        obtain ⟨j,kj,he⟩ := ih _ dec (i+1) rfl
        exact ⟨j,(Nat.le_succ i).trans kj,he⟩
  have ex : ∃i : ℕ,levelBits k N (i+1)=lower k N :=
    (hitting _ 0 rfl).imp (fun _ h=>h.2)
  let j := Nat.find ex
  have cle : levelBits k N (j+1)=lower k N := Nat.find_spec ex
  have pos : 0<j := by
    by_contra! h
    have z : j=0 := Nat.eq_zero_of_le_zero h
    rw [z] at cle
    exact strict.ne' cle
  let i:=j-1
  have jEq : i+1=j := Nat.sub_add_cancel pos
  have ns : levelBits k N (i+1)≠lower k N := fun h=>Nat.find_min ex (Nat.sub_lt pos (by decide)) h
  let e:=levelBits k N j
  have pe : lower k N<e := by
    dsimp only [e]
    rw [←jEq]
    exact lt_of_le_of_ne (atDepth i).1 (Ne.symm ns)
  have eU : e≤upper k N := by dsimp only [e];rw [←jEq];exact (atDepth i).2
  have loTheta : theta N e=69/20 := by
    by_contra! no
    have active : threshold N<e := by
      by_contra h
      exact no (if_neg h)
    have t1 : (1:ℝ)≤timeBits N := by exact_mod_cast (show 1≤timeBits N by omega)
    have bT := (baseRange (N:=N) late (by omega)).2
    have h : (100:ℝ)*timeBits N≤e := by exact_mod_cast th.trans active.le
    have new : NativeLateMainSchedule.baseBits k N<step k N e (61/50) := by
      have t : proposal k N e (61/50)≤(step k N e (61/50):ℝ):=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
      have q : (0:ℝ)≤NativeLateMainSchedule.interior k*timeBits N :=
        mul_nonneg (interiorRange late).1 (Nat.cast_nonneg _)
      have g : (lower k N:ℝ)≤3*timeBits N := bT
      have b0 : (0:ℝ)≤lower k N := Nat.cast_nonneg _
      change ((5001/10000:ℝ)*e+(5099/10000:ℝ)*lower k N+
        NativeLateMainSchedule.interior k*timeBits N)/(61/50)≤_ at t
      exact Nat.cast_lt.mp (show (lower k N:ℝ)<step k N e (61/50) by linarith only [g,h,t,t1,b0,q])
    have sn : cut k N e=step k N e (61/50) := by
      change step k N e (theta N e)=_
      unfold theta
      rw [if_pos (show ⌈sqrt (mainDegree N:ℝ)⌉₊*timeBits N<e from active)]
    exact new.ne' (sn.symm.trans cle)
  exact ⟨j,pos,pe,eU,loTheta,cle⟩

end LateInternalGeometry
#print axioms LateInternalGeometry.deepest
