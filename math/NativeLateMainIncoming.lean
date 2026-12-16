module

public import NativeLateMainOwn
public import MainRoutedPoolPrices

@[expose] public section

/-! Astra 6.2. Exact late incoming prime range and uniform cofactor scale. -/
noncomputable section
namespace NativeLateMainIncoming

open Filter Finset Real IntegerInputScales FifthWindowCase
open NativeLateMainSchedule NativeLateMainOwn
open MainRoutedSchedule (Bands Tagged route xfrac centre windowBounds)
open FifthOwnRationalPopulation (mainRanges workScale workTop rationalCutoff fieldHeight)
open FifthIncomingNormalization (M y)
open FifthHighBoxes (E)
open scoped Classical BigOperators Topology
set_option maxRecDepth 12000
set_option maxHeartbeats 4200000

def pool (k N : ℕ) :=
  (Ioc (2^(NativeLateMainSchedule.baseBits k N)) (2^(levelBits k N 1))).filter Nat.Prime

abbrev Incoming (k N : ℕ) := {q : ℕ // q∈pool k N}

theorem incomingData {k N : ℕ} (q : Incoming k N) :
    q.val.Prime ∧ 2^(NativeLateMainSchedule.baseBits k N)<q.val ∧ q.val≤2^(levelBits k N 1) := by
  obtain ⟨h,p⟩ := mem_filter.mp q.property
  exact ⟨p,(mem_Ioc.mp h).1,(mem_Ioc.mp h).2⟩

theorem baseMonotone {k : ℕ} (late : 15≤k) (N : ℕ) :
    FifthWindowCase.baseBits N≤NativeLateMainSchedule.baseBits k N := by
  unfold FifthWindowCase.baseBits
  rw [baseFormula]
  apply Nat.ceil_mono
  gcongr
  exact (by norm_num : (9614997/10000000:ℝ)≤96149971/100000000).trans (tightBase late).1

theorem rootLogRanges {k : ℕ} (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop,∀q : Incoming k N,
      H N/2≤log (q.val:ℝ) ∧ log (q.val:ℝ)≤workScale N/3 := by
  filter_upwards [FifthIncomingAllPrimes.baseLog,actualBands late,MainInternalPhysicalScale.bounds,
    workTop.eventually_ge_atTop 0] with N base bands scale w0
  intro q
  obtain ⟨p,lo,hi⟩ := incomingData q
  have qp : 0<(q.val:ℝ) := Nat.cast_pos.mpr p.pos
  have m : (2^FifthWindowCase.baseBits N:ℕ)<q.val :=
    (Nat.pow_le_pow_right (by decide) (baseMonotone late N)).trans_lt lo
  have lower := base.trans (log_le_log (Nat.cast_pos.mpr (Nat.pow_pos (by decide))) (Nat.cast_le.mpr m.le))
  have tag : Bands N 4 (centre N 4) := mem_Icc.mpr ⟨Nat.sub_le _ _,Nat.le_add_right _ _⟩
  have cap := (bands 4 (centre N 4) tag).rootSmall
  have up : log (q.val:ℝ)≤log ((childCeiling k N 4:ℕ):ℝ) :=
    log_le_log qp (Nat.cast_le.mpr (show q.val≤childCeiling k N 4 from hi))
  have t : E (topBits N)≤(698/1000:ℝ)*workScale N := scale.top
  exact ⟨lower, by linarith only [up,cap,t,w0]⟩

theorem cofactorLog {k : ℕ} (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop,∀(j : Fin 5) (p : ℕ),Tagged N j p →
      (37/50:ℝ)*workScale N≤log (divided k N j p:ℝ) := by
  filter_upwards [ownInputs late,windowBounds,MainInternalPhysicalScale.bounds,mainRanges,
    levelsApprox late,MainRoutedSchedule.smallTime,workTop.eventually_ge_atTop 2000]
    with N data edges phy base levels time big
  intro j p tag
  obtain ⟨m32,v32,_,_,_,_,_,_,_,_,_,_,_,shift,_⟩ := data j p tag
  obtain ⟨s,band,hp⟩ := tag.2
  let i := route j
  let V := sourceWidth k N j
  have fr : xfrac j-(5001/10000:ℝ)*MainRoutedSchedule.slope^i≤1/5 := by
    dsimp only [i]
    fin_cases j <;> norm_num [xfrac,route,MainRoutedSchedule.slope,Matrix.cons_val_succ]
  have il : i≤5 := by dsimp only [i];fin_cases j <;> decide
  have lv : log (V:ℝ)=E (widthBits k N (levelBits k N i)) := by
    simp [V,sourceWidth,width,E,log_pow,i]
  have w := (widthApprox (j:=k) (e:=levelBits k N i) time.1 (baseSmall late time.2.1)).1
  have wL := mul_le_mul_of_nonneg_left (levels i il).1 (by norm_num : (0:ℝ)≤5001/10000)
  have logV : (5001/10000:ℝ)*MainRoutedSchedule.slope^i*E (topBits N)≤log (V:ℝ) := by
    rw [lv]
    unfold E
    have mul := (mul_le_mul_of_nonneg_right (wL.trans w) (log_pos (by norm_num : (1:ℝ)<2)).le)
    simpa only [mul_assoc] using mul
  have pp := tag.1
  have pp0 : 0<(p:ℝ) := Nat.cast_pos.mpr pp.pos
  have pl := log_le_log pp0 (Nat.cast_le.mpr (mem_Ioc.mp hp).2)
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow] at pl
  have sup := mul_le_mul_of_nonneg_right (edges j s band).2 (log_nonneg (by norm_num : (1:ℝ)≤2))
  have logP : log (p:ℝ)≤xfrac j*E (topBits N) := by
    simpa only [E,mul_assoc] using pl.trans sup
  have e0 : 0≤E (topBits N) := mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by norm_num))
  have gain := mul_le_mul_of_nonneg_right fr e0
  have vp : 0<(V:ℝ) := Nat.cast_pos.mpr ((by decide : 0<32).trans_le v32)
  have mp : 0<(M N:ℝ) := Nat.cast_pos.mpr ((by decide : 0<32).trans_le m32)
  change log ((M N:ℝ)*(V:ℝ)/(8*p))-log 2≤log (divided k N j p:ℝ) at shift
  rw [log_div (mul_ne_zero mp.ne' vp.ne') (mul_ne_zero (by norm_num) pp0.ne'),
    log_mul mp.ne' vp.ne',log_mul (by norm_num) pp0.ne'] at shift
  rw [sub_mul] at gain
  have t : E (topBits N)≤(698/1000:ℝ)*workScale N := phy.top
  have m : workScale N≤log (M N:ℝ) := base.2.2.2.2.1
  linarith only [shift,logP,logV,gain,m,t,big,
    log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)]

end NativeLateMainIncoming
