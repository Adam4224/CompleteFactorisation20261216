module

public import MainRoutedTopProxy
public import NativeJointRoutedBound

@[expose] public section

/-! Astra 6.2. The fixed same-denominator density on both printed top
source octaves, calibrated at the actual child smoothness cutoff. -/
noncomputable section
namespace NativeMainTopDenominator
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming
open MainRoutedSchedule MainRoutedRational FifthIncomingNormalization
open FifthIncomingAllPrimes (Incoming incomingData)
open FifthSourcePositiveRows (boxDensity)
open scoped Classical Topology BigOperators
set_option maxHeartbeats 9500000
set_option maxRecDepth 18000

def edge (N q b : ℕ) : ℝ := ShortScorePhysicalWidth.outer N q (M N*V N) b 0

def density (N q b : ℕ) : ℝ := FifthRadialDensity.ρ N ⌊edge N q b⌋₊

def pointDensity (N q Q r : ℕ) (v : ℕ×ℕ) : ℝ :=
  FifthRadialDensity.ρ N ⌊FifthChildPairAtSearch.radius N q Q r v⌋₊

def cap (N q : ℕ) : ℝ := incomingDensity N q

def lowerWeight : ℝ := exp (-(1+1/4096))

def weight (N q b : ℕ) : ℝ := density N q b/cap N q

theorem weightPos : 0<lowerWeight := exp_pos _

theorem calibrate (rh : RiemannHypothesis) :
    ∀ᶠ N : ℕ in atTop,∀q : Incoming N,
      0<cap N q.val ∧
      ∀b∈childDenominators (V N),
        exp (-(1/4096:ℝ))*boxDensity N q.val≤density N q.val b ∧
        density N q.val b≤exp (1/4096:ℝ)*boxDensity N q.val ∧
        lowerWeight≤weight N q.val b ∧ |weight N q.val b|≤1 := by
  filter_upwards [FifthSourcePositiveRows.boxDensityNear rh (1/4096) (by norm_num),
    FifthIncomingPooledBudget.parentDenominatorLower rh,FifthIncomingPooledBudget.incomingDensityFloor rh,
    firstOctaveUnderParent]
    with N near pop dens width
  intro q
  let a := q.val
  have qp := (incomingData q).1.pos
  have qY := (incomingData q).2.2
  have qV : a≤V N := qY.trans (width.trans (Nat.div_le_self _ _))
  have Mp : 0<M N := (by decide : 0<32).trans_le pop.1
  have V2 : 2≤V N := (by decide : 2≤32).trans pop.2.1
  have Vp : 0<V N := (by decide : 0<2).trans_le V2
  have hp := Nat.mul_pos Mp Vp
  have cp : 0<cap N a := (exp_pos _).trans_le (dens a qp qY)
  refine ⟨cp,?_⟩
  intro b hb
  have cut : (V N:ℝ)/2≤b := by
    have z := (denominatorData hb).2.1
    have a : (V N:ℝ)≤2*(b:ℝ) := by exact_mod_cast (show V N≤2*b by omega)
    linarith only [a]
  have bd : q.val*1≤2*childY N*(V N)^2 := by
    rw [mul_one]
    exact qY.trans ((Nat.le_mul_of_pos_left _ (by decide : 0<(2:ℕ))).trans
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos Vp)))
  have tmp := near a (M N*V N) b 1 0 Mp V2 qp qV hp Nat.one_pos cut (denominatorLe hb)
    bd le_rfl zero_le_one (by rw [Nat.cast_mul];exact div_le_self (by positivity) (by norm_num)) le_rfl
  obtain ⟨d0,l,u⟩ := tmp
  have den0 : 0≤density N a b := (mul_pos (exp_pos _) d0).le.trans l
  refine ⟨l,u,?_,?_⟩
  · apply (le_div_iff₀ cp).mpr
    change exp (-(1+1/4096:ℝ))*(exp 1*boxDensity N a)≤density N a b
    rw [←mul_assoc,←exp_add,show -(1+1/4096:ℝ)+1= -(1/4096:ℝ) by norm_num]
    exact l
  · change |density N a b/cap N a|≤1
    rw [abs_of_nonneg (div_nonneg den0 cp.le)]
    apply (div_le_iff₀ cp).mpr
    rw [one_mul]
    exact u.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by norm_num)) d0.le)

theorem shift (rh : RiemannHypothesis) :
    ∀ᶠ N : ℕ in atTop,∀q : Incoming N,∀(P Q r : ℕ) (t : ZMod q.val),
      Q∈fieldPrimes (M N) → r∈offsets (M N) →
      ∀v∈sourcePoints q.val (y N) (M N) (V N) P Q r t,
        |pointDensity N q.val Q r v-density N q.val v.2|≤density N q.val v.2/256 := by
  filter_upwards [calibrate rh,FifthSourcePositiveRows.sourcePointDensityNear rh (1/4096) (by norm_num),
    firstOctaveUnderParent] with N cal points width
  intro q P Q r t hQ hr v hv
  let a := q.val
  have qp := (incomingData q).1.pos
  have qV : a≤V N := (incomingData q).2.2.trans (width.trans (Nat.div_le_self _ _))
  have hb : v.2∈childDenominators (V N) := (sourcePointGeometry t hQ hr hv).2.2.2.2.1
  have ⟨l,u,_,_⟩ := (cal q).2 v.2 hb
  obtain ⟨d,L,U⟩ := points a P Q r (y N) t qp qV hQ hr v hv
  let R := density N a v.2
  let S := pointDensity N a Q r v
  let X := boxDensity N a
  have lower : exp (-(1/4096:ℝ))*X≤S := L
  have upper : S≤exp (1/4096:ℝ)*X := U
  have pair {A B : ℝ} (ua : A≤exp (1/4096:ℝ)*X) (lb : exp (-(1/4096:ℝ))*X≤B) :
      A≤exp (1/2048:ℝ)*B := by
    apply ua.trans
    have h := mul_le_mul_of_nonneg_left lb (exp_pos (1/2048:ℝ)).le
    rwa [←mul_assoc,←exp_add,show (1/2048:ℝ)+ -(1/4096:ℝ)=1/4096 by norm_num] at h
  have f : exp (1/2048:ℝ)≤1+1/1024 :=
    (exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ)≤1/2048) (by norm_num : (1/2048:ℝ)<1)).trans (by norm_num)
  have Rp : 0≤R := (mul_pos (exp_pos _) d).le.trans l
  have Sp : 0≤S := (mul_pos (exp_pos _) d).le.trans lower
  have forward := (pair upper l).trans (mul_le_mul_of_nonneg_right f Rp)
  have backward := (pair u lower).trans (mul_le_mul_of_nonneg_right f Sp)
  have b : R-S≤R/256 := by
    have h := mul_le_mul_of_nonneg_left forward (by norm_num : (0:ℝ)≤1/1024)
    linarith only [h,backward,Rp]
  change |S-R|≤R/256
  exact abs_le.mpr ⟨by linarith only [b],by linarith only [forward,Rp]⟩

end NativeMainTopDenominator
