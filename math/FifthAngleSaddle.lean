module

public import AllAngleGaussianField
public import FifthRadialDensity

@[expose] public section

/-! Astra 6.2. The ordinary arbitrary-angle row saddle at the physical
fifth source. A length-dependent power of the child cutoff pays only
a fixed polynomial at this saddle. -/
noncomputable section
namespace FifthAngleSaddle
set_option maxRecDepth 5000
open Real Filter Finset IntegerInputScales FifthWindowCase
open scoped Topology BigOperators Classical

theorem calibrated (T : ℝ) : ∀ᶠ N : ℕ in atTop,∀ (X : ℕ) (G : ℝ),
    log (N:ℝ)/64≤log (X:ℝ) → log (X:ℝ)≤4*log (N:ℝ) →
    0<G → log G≤40*ShortDescent.smoothLog N →
    let e := firstBits N
    let u := ShortDescent.index N X
    let γ := FifthRadialDensity.γ N X
    AllAnglePointCount.Parameters T G γ e X 1 ∧
      0≤γ ∧ G^γ≤(8*u)^1280 := by
  obtain ⟨umin,shape⟩ := eventually_atTop.mp TiltedPhysicalBand.parameters
  let u₀ := max T (max umin (exp 81))
  have grows := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp Dtop
  filter_upwards [ShortDescent.inputIndex,ShortDescent.scoreShifts,grows.eventually_ge_atTop (4096*u₀)] with N ix shift big
  intro X G xl xh Gp shiftG e u γ
  obtain ⟨low,_high,uY,Yu,id⟩ := ix X xl xh
  change 4096*u₀≤ShortDescent.scale N at big
  change ShortDescent.scale N≤4096*u at low
  have base : u₀≤u := by linarith only [low,big]
  have uT : T≤u := (le_max_left _ _).trans base
  have um : umin≤u := (le_max_left _ _).trans ((le_max_right _ _).trans base)
  have large : exp 81≤u := (le_max_right _ _).trans ((le_max_right _ _).trans base)
  obtain ⟨u2,L1,slow⟩ := shape u um
  have up := (exp_pos _).trans_le large
  have cut : log (childY N:ℝ)=ShortDescent.smoothLog N := by simp [childY,ShortDescent.smoothLog,log_pow]
  have exactI : FixedContentBand.index e X 1=u := by
    change log ((X:ℝ)/((1:ℕ):ℝ))/log (childY N:ℝ)=_
    simp only [Nat.cast_one,div_one,cut]
    rfl
  have betaI : FixedContentBand.beta e X 1=SmoothRatios.saddle e (log (X:ℝ)) := by simp [FixedContentBand.beta]
  have exactY : u*log (childY N:ℝ)=log (X:ℝ) := by rw [cut];exact id
  obtain ⟨bL,bU,pressure⟩ := TiltedPhysicalPrefix.saddleAt e shift.2.2.2 u2 slow (cut.symm ▸ uY)
  let β := SmoothRatios.saddle e (log (X:ℝ))
  change 3/4≤SmoothRatios.saddle e (u*log (childY N:ℝ)) at bL
  change SmoothRatios.saddle e (u*log (childY N:ℝ))≤1 at bU
  change DyadicSaddle.pressure (childY N) (SmoothRatios.saddle e (u*log (childY N:ℝ)))=u*log (childY N:ℝ) at pressure
  rw [exactY] at bL bU
  have pr : DyadicSaddle.pressure (childY N) β=u*log (childY N:ℝ) := by
    symm;simpa only [exactY,β] using (show u*log (childY N:ℝ)=_ from pressure.symm)
  have steep := (DyadicSaddle.steep e shift.2.2.2 u β u2 (by linarith only [bL]) bU pr).1
  change γ*log (childY N:ℝ)≤32*TiltedPrimeBand.L u at steep
  rw [cut] at steep
  have γ0 : 0≤γ := sub_nonneg.mpr bU
  have ll := log_le_log (exp_pos 81) (large.trans (le_mul_of_one_le_left up.le (by norm_num : (1:ℝ)≤8)))
  rw [log_exp] at ll
  change 81≤TiltedPrimeBand.L u at ll
  have growth := le_self_pow₀ L1 (by decide : 5≠0)
  have Yp : 0<ShortDescent.smoothLog N := up.trans_le uY
  have ceil := mul_le_mul_of_nonneg_left (show 80≤(TiltedPrimeBand.L u)^5 by linarith only [ll,growth]) Yp.le
  constructor
  · constructor
    · rw [exactI];exact uT
    · rw [exactI];change u≤log (childY N:ℝ);rwa [cut]
    · rw [exactI];change log (childY N:ℝ)≤u^4;rwa [cut]
    · rw [exactI];change log G≤log (childY N:ℝ)*(TiltedPrimeBand.L u)^5/2
      rw [cut];linarith only [ceil,shiftG]
    · rw [betaI];exact le_refl _
  · refine ⟨γ0,?_⟩
    have tilt := mul_le_mul_of_nonneg_left shiftG γ0
    have expPow : exp ((1280:ℕ)*log (8*u)) = (8*u)^1280 := by
      rw [exp_nat_mul,exp_log (mul_pos (by norm_num : (0:ℝ)<8) up)]
    rw [rpow_def_of_pos Gp,←expPow,exp_le_exp]
    push_cast
    change γ*ShortDescent.smoothLog N≤32*log (8*u) at steep
    nlinarith only [tilt,steep]

/-- The input bit length and determinant scale pay the width price for
every angle at the actual fifth cutoffs. -/
theorem actualBudget : ∀ᶠ N : ℕ in atTop,
    let A := (N.size:ℝ)
    let V := (parentV N:ℝ)
    let y := (childY N:ℝ)
    0<256*A^10*y*V^2 ∧ log (256*A^10*y*V^2)≤40*ShortDescent.smoothLog N := by
  filter_upwards [ShortDescent.determinantSize,ShortDescent.scoreShifts,eventually_gt_atTop (0:ℕ)] with N det shift np
  intro A V y
  have dp : 1≤mainDegree N := (by decide : 1≤3).trans (ActualFieldDegree.rounding _).2.1
  have sn := Nat.size_pos.mpr np
  have st : N.size.size≤timeBits N := by
    simpa only [timeBits,one_mul] using Nat.mul_le_mul_right N.size.size dp
  have tn := (Nat.size_pos.mpr sn).trans_le st
  have br := (ShortDescent.baseRange N tn).1
  have fb : (baseBits N:ℝ)≤firstBits N := by exact_mod_cast (le_max_left (baseBits N) _)
  have sz : N.size.size≤firstBits N := by
    exact_mod_cast (show (N.size.size:ℝ)≤(firstBits N:ℝ) by
      linarith only [br,fb,(Nat.cast_le.mpr st : (N.size.size:ℝ)≤timeBits N),(Nat.cast_nonneg (timeBits N) : (0:ℝ)≤timeBits N)])
  have aa : N.size≤childY N := (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide : 0<2) sz)
  have byte : 256≤childY N := (show 256=2^8 by decide) ▸ Nat.pow_le_pow_right (by decide : 0<2) (show 8≤firstBits N by linarith only [shift.2.2.2])
  have vp : 0<parentV N := Nat.pow_pos (by decide : 0<2)
  have ap : 0<A := Nat.cast_pos.mpr sn
  have yp : 0<y := Nat.cast_pos.mpr (Nat.pow_pos (by decide : 0<2))
  have vv : 0<V := Nat.cast_pos.mpr vp
  have dd := (det ((parentV N)^2) (pow_pos vp 2) (by omega)).1
  rw [Nat.cast_pow] at dd
  have da := log_le_log ap (Nat.cast_le.mpr aa)
  have byte' : (256:ℝ)≤y := by change (256:ℝ)≤(childY N:ℝ);exact_mod_cast byte
  have dc := log_le_log (by norm_num : (0:ℝ)<256) byte'
  have ye : log y=ShortDescent.smoothLog N := by simp [y,childY,ShortDescent.smoothLog,log_pow]
  change log A≤log y at da
  rw [ye] at da dc
  have nonneg := log_nonneg ((by norm_num : (1:ℝ)≤256).trans byte')
  rw [ye] at nonneg
  have pos := mul_pos (by norm_num : 0<(256:ℝ)) (pow_pos ap 10)
  refine ⟨mul_pos (mul_pos pos yp) (pow_pos vv 2),?_⟩
  rw [log_mul (mul_pos pos yp).ne' (pow_pos vv 2).ne',
    log_mul pos.ne' yp.ne',log_mul (by norm_num) (pow_pos ap 10).ne',log_pow,ye]
  norm_num only [Nat.cast_ofNat]
  change log (V^2)≤22*ShortDescent.smoothLog N at dd
  linarith only [dd,da,dc,nonneg]

/-- The polynomial saddle loss for the actual upper bound from both
arbitrary-angle counting intervals. -/
theorem physical (T : ℝ) : ∀ᶠ N : ℕ in atTop, ∀ X : ℕ,
    log (N:ℝ)/64≤log (X:ℝ) → log (X:ℝ)≤4*log (N:ℝ) →
    let G := 256*(N.size:ℝ)^10*(childY N:ℝ)*(parentV N:ℝ)^2
    let γ := FifthRadialDensity.γ N X
    AllAnglePointCount.Parameters T G γ (firstBits N) X 1 ∧
    G^γ≤(2048*ShortDescent.scale N)^1280 := by
  filter_upwards [calibrated T,actualBudget,ShortDescent.inputIndex,geometry] with N cal bud ix geo
  intro X lo hi G γ
  obtain ⟨par,_,price⟩ := cal X G lo hi bud.1 bud.2
  have limits := ix X lo hi
  have p : 0≤ShortDescent.scale N := rpow_nonneg (zero_le_one.trans geo.1) _
  have low : 0≤8*ShortDescent.index N X := by linarith only [p,limits.1]
  have hi' : 8*ShortDescent.index N X≤2048*ShortDescent.scale N := by linarith only [limits.2.1]
  exact ⟨par,price.trans (pow_le_pow_left₀ low hi' _)⟩

end FifthAngleSaddle
#print axioms FifthAngleSaddle.calibrated
#print axioms FifthAngleSaddle.actualBudget


#print axioms FifthAngleSaddle.physical
