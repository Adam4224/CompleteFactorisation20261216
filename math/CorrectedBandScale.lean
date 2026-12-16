module

public import SignedEnergyOnCell
public import PhysicalUnitCorrection

@[expose] public section

/-! Astra 6.2. Compare the actual unit-corrected band reference to the
uncorrected one and charge the worst determinant content by a polynomial
in the saddle index, uniformly over every admissible parent. -/
noncomputable section
namespace CorrectedBandScale
open Filter Finset Real ScaleUnitSieve FixedContentBand PhysicalPointTest SignedPhysicalScore
open TiltedPrimeBand TiltedLimits ScalarContentBounds PhysicalContentSource
open scoped BigOperators Classical Topology

theorem point (A : ℝ) (az : 0≤A) : ∀ᶠ u : ℝ in atTop,∀(h y z : ℕ) (β ρ : ℝ),
    0<h → 0<z → z≤y → u^10≤(z:ℝ) → log z≤21*L u → (h.size:ℝ)≤u^4 →
    1/2≤β → β≤1 → 1-β≤A/u → 0≤ρ →
    ρ≤2*SaddleFormula.corrected ρ β h y := by
  filter_upwards [polylog (400*A) 1 (by norm_num : (0:ℝ)<1),eventually_ge_atTop (32:ℝ),TiltedPhysicalBand.parameters]
    with u tiny u32 par
  intro h y z β ρ hp zp zy zl zh bits half bo tilt rz
  rw [pow_one,Real.rpow_one] at tiny
  have up : 0<u := by linarith only [u32]
  have u1 : 1≤u := by linarith only [u32]
  have small := tail u1 zl bits (show -β≤ -(1/2:ℝ) by linarith only [half])
  have sz := tail u1 zl bits (show (-1:ℝ)≤ -(1/2:ℝ) by norm_num)
  rw [Real.rpow_neg_one,←div_eq_mul_inv] at sz
  have ui : u^(-1:ℝ)≤1/32 := by rw [Real.rpow_neg_one,←one_div];exact one_div_le_one_div_of_le (by norm_num) u32
  have l1 := par.2.1
  have log4 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)
  have h0 : 0≤log (z:ℝ) := log_natCast_nonneg _
  have v0 : 0≤log (z:ℝ)+log 4 := add_nonneg h0 (log_nonneg (by norm_num))
  have b := mul_le_mul tilt (by linarith only [l1,zh,log4] : log (z:ℝ)+log 4≤25*L u) v0 (div_nonneg az up.le)
  have e : 4*(1-β)*(log (z:ℝ)+log 4)≤1/4 := by
    have p := mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ)≤4)
    have q : 4*(A/u*(25*L u))≤1/4 := by
      rw [show 4*(A/u*(25*L u))=(100*A*L u)/u by ring]
      apply (div_le_iff₀ up).mpr;linarith only [tiny]
    nlinarith only [p,q]
  have size := sz.trans ui
  have fit : (1-β)*log z≤1 := by
    have x := mul_le_mul_of_nonneg_left (Real.log_nonneg (by norm_num : (1:ℝ)≤4)) (sub_nonneg.mpr bo)
    nlinarith only [e,x]
  rcases rz.eq_or_lt with zero|pos
  · rw [←zero,SaddleFormula.corrected];simp
  have val := PhysicalUnitCorrection.relative h y z hp zp zy pos (by linarith only [half]) bo fit (by linarith only [size])
  have lo := (abs_le.mp val).1
  have rel : 1/2≤SaddleFormula.corrected ρ β h y/ρ := by linarith only [lo,e,size,small.trans ui]
  linarith only [(le_div_iff₀ pos).mp rel]

theorem reference (A : ℝ) (az : 0≤A) : ∀ᶠ u : ℝ in atTop,∀(e x h z : ℕ) (o : Request e),
    0<h → 0<z → z≤2^e → u^10≤(z:ℝ) → log z≤21*L u → (h.size:ℝ)≤u^4 →
    (∀p∈parents o h,1/2≤beta e x p ∧ beta e x p≤1 ∧ 1-beta e x p≤A/u) →
    ref o x h≤2*correctedRef o h x := by
  filter_upwards [point A az] with u one
  intro e x h z o hp zp zy zl zh bits par
  have per (p) (pj : p∈parents o h) := one h (2^e) z (beta e x p) (dens e x p) hp zp zy zl zh bits
    (par p pj).1 (par p pj).2.1 (par p pj).2.2 (div_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
  cases o with
  | ordinary => simpa [ref,correctedRef,parents,rate] using per 1 (by simp [parents])
  | band P ω w above pos wt =>
    dsimp only [ref,correctedRef,parents]
    rw [ScalarContentBounds.reference,mul_sum]
    apply sum_le_sum
    intro p pj
    have wz := div_nonneg (pos.le.trans (wt p (mem_filter.mp pj).1).1) (Nat.cast_nonneg p)
    have l := mul_le_mul_of_nonneg_left (per p pj) wz
    dsimp only [rate];convert l using 1 <;> ring

theorem cap {e : ℕ} (o : Request e) (h K x : ℕ) (G γ u A : ℝ) (u1 : 1≤u) (gz : 0≤G)
    (bits : (h.size:ℝ)≤u^4) (kb : (K.size:ℝ)≤u^4) (yb : ((2^e:ℕ).log2+2:ℕ)≤u^4)
    (tilt : G^γ≤u^A) (factor : AllAnglePointCount.factor o K≤2*u^8)
    (ref : PhysicalPointTest.ref o x h≤2*correctedRef o h x) :
    AllAnglePointCount.cap o h K x G γ≤240*u^(A+20)*correctedRef o h x := by
  have up := zero_lt_one.trans_le u1
  have c := refNonneg o x h
  have cz : 0≤correctedRef o h x := by linarith only [ref,c]
  have f : 0≤AllAnglePointCount.factor o K := by
    cases o with
    | ordinary => exact zero_le_one
    | band P ω w y op wt => dsimp only [AllAnglePointCount.factor,CompleteBandMoment.multiplier];positivity
  have h4 := one_le_pow₀ (n := 4) u1
  have mesh : (1+4*((2^e:ℕ).log2+2:ℕ):ℝ)≤5*u^4 := by push_cast at yb ⊢;linarith only [yb,h4]
  have a := mul_le_mul bits kb (Nat.cast_nonneg K.size) (pow_nonneg up.le _)
  have influx := mul_le_mul tilt mesh (by positivity) (Real.rpow_nonneg up.le _)
  have wr := mul_le_mul factor ref c (mul_nonneg (by norm_num) (pow_nonneg up.le _))
  have p1 := mul_le_mul_of_nonneg_left a (by norm_num : (0:ℝ)≤2)
  have p2 := mul_le_mul_of_nonneg_left influx (by norm_num : (0:ℝ)≤6)
  change 2*(h.size:ℝ)*K.size*(6*G^γ*(1+4*((2^e:ℕ).log2+2:ℕ))*(AllAnglePointCount.factor o K*PhysicalPointTest.ref o x h))≤_
  rw [mul_assoc 2,mul_assoc 6]
  have p3 := mul_le_mul p2 wr (mul_nonneg f c) (by positivity)
  have raw := mul_le_mul p1 p3 (by positivity) (by positivity)
  exact raw.trans_eq (by rw [Real.rpow_add up,show u^(20:ℝ)=u^(20:ℕ) from Real.rpow_natCast _ 20];ring)

end CorrectedBandScale
#print axioms CorrectedBandScale.reference
#print axioms CorrectedBandScale.cap
