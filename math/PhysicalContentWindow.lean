module

public import UnitSieveDecay

@[expose] public section

/-! Astra 6.2. Discharge the Bonferroni and Euler estimates from physical
size inequalities. The cutoff and the sieve order may vary throughout
the indicated ranges, including their integer rounding. -/
noncomputable section
namespace PhysicalContentWindow
open Finset Filter Real SmoothRatios TiltedPrimeBand TiltedLimits
open FixedContentBand ScaleUnitSieve
open scoped Classical Topology

theorem calibrate (u₀ : ℝ) :
    ∀ᶠ u : ℝ in atTop,∀(e x len h p a z b : ℕ) (γ : ℝ),64≤e → 0<a →
    index e x p=u →
    let y : ℕ := 2^e
    let Y := log y
    u≤Y → Y≤u^4 → exp (-(eta u))≤(len:ℝ)/x → (len:ℝ)/x≤1/u →
    u^10≤(z:ℝ) → (z:ℝ)≤u^20 → (h.size:ℝ)≤u^4 →
    (L u)^2≤(b:ℝ) → (b:ℝ)≤100*(L u)^2 →
    log (a:ℝ)≤Y*(L u)^4 → 32*L u≤γ*Y →
    (h.size:ℝ)/(y:ℝ)≤1/2 ∧ Window u₀ γ e x len h p a := by
  filter_upwards [UnitSieveDecay.uniform,TiltedPhysicalBand.parameters,eventually_ge_atTop u₀,TiltedLimits.setup,
    eventually_ge_atTop (2048:ℝ),polylog 2100 3 (by norm_num : (0:ℝ)<1),
    polylog 672 2 (by norm_num : (0:ℝ)<1)] with u err setup ut allScales ul budget mid
  intro e x len h p a z b γ wide ap eq y Y uy yu r0 r1 zl zh bits order orderTop amax tilt
  have up : 0<u := by linarith only [ul]
  have u8 : 8≤u := by linarith only [ul]
  have yp : 0<Y := up.trans_le uy
  have yr : 0<(y:ℝ) := Nat.cast_pos.mpr (pow_pos (by decide : (0:ℕ)<2) e)
  have since : u*Y=log ((x:ℝ)/p) := by rw [←eq];exact div_mul_cancel₀ _ yp.ne'
  have s := TiltedPhysicalPrefix.saddleAt e wide ul setup.2.2 uy
  have low : 3/4≤beta e x p := by change 3/4≤saddle e (log ((x:ℝ)/p));rw [←since];exact s.1
  have one : beta e x p≤1 := by change saddle e (log ((x:ℝ)/p))≤1;rw [←since];exact s.2.1
  have press : DyadicSaddle.pressure y (beta e x p)=u*Y := by
    dsimp only [beta];rw [←since];exact s.2.2
  have slope := (DyadicSaddle.steep e wide u (beta e x p) ul
    (by linarith only [low]) one press).1
  change (1-beta e x p)*Y≤32*L u at slope
  have tight : 1-beta e x p≤γ := (le_of_mul_le_mul_right (slope.trans tilt) yp)
  obtain ⟨zp,_,loghi,tp,ts,sc⟩ := cutoff u8 zl zh
  have l1 := setup.2.1
  have ll : 2≤L u := by linarith only [allScales.2.1]
  rw [Real.rpow_one] at budget mid
  have slog : log (z:ℝ)≤21*L u := (log_le_log (Nat.cast_pos.mpr zp) (by nlinarith only [(Nat.cast_nonneg z : (0:ℝ)≤z)] : (z:ℝ)≤2*z)).trans loghi
  have lognon := Real.log_natCast_nonneg z
  have zd : (z:ℝ)^b≤y := by
    apply (Real.log_le_log_iff (pow_pos (Nat.cast_pos.mpr zp) _) yr).mp
    rw [log_pow]
    have price := mul_le_mul orderTop slog lognon (by positivity : 0≤100*(L u)^2)
    change _≤Y
    nlinarith only [price,budget,uy]
  have zyn : z^b≤y := by exact_mod_cast zd
  have allowed : log ((a*max (z^b) y:ℕ):ℝ)≤Y*(L u)^5 := by
    rw [max_eq_right zyn,Nat.cast_mul,log_mul (Nat.cast_pos.mpr ap).ne' yr.ne']
    have one4 : 1≤(L u)^4 := one_le_pow₀ (n := 4) l1
    have h4 := mul_le_mul_of_nonneg_right ll (pow_nonneg (zero_le_one.trans l1) 4)
    have expand : Y+Y*(L u)^4≤Y*(L u)^5 := by
      have := mul_le_mul_of_nonneg_left (show 1+(L u)^4≤(L u)^5 by nlinarith only [h4,one4]) yp.le
      nlinarith only [this]
    change log (a:ℝ)+Y≤_
    linarith only [amax,expand]
  have btilt : 1-beta e x p≤tau z := by
    have logp : 0<log (2*(z:ℝ)) := log_pos (by exact_mod_cast (show 1<2*z by omega))
    apply (le_div_iff₀ logp).mpr
    apply (mul_le_mul_iff_left₀ yp).mp
    have a1 := mul_le_mul_of_nonneg_right slope logp.le
    have a2 := mul_le_mul_of_nonneg_left loghi (show 0≤32*L u by linarith only [l1])
    nlinarith only [a1,a2,mid,uy]
  have big : 2*(h.size:ℝ)≤(y:ℝ) := by
    have lower := Real.pow_div_factorial_le_exp u up.le 5
    norm_num [Nat.factorial] at lower
    have ylo := exp_le_exp.mpr uy
    dsimp only [Y] at ylo
    rw [exp_log yr] at ylo
    have factor := mul_le_mul_of_nonneg_right (show 240≤u by linarith only [ul]) (pow_nonneg up.le 4)
    nlinarith only [lower,ylo,factor,bits]
  refine ⟨(div_le_iff₀ yr).mpr (by linarith only [big]),?_⟩
  constructor
  · rwa [eq]
  · rwa [eq]
  · rwa [eq]
  · rwa [eq]
  · rwa [eq]
  · exact tight
  · exact one
  · refine ⟨z,b,tau z,1,zp,tp,ts,btilt,sc.le,?_,?_⟩
    · rwa [eq]
    · rw [eq];exact err h z b _ zl zh bits order (by linarith only [low])

end PhysicalContentWindow
#print axioms PhysicalContentWindow.calibrate
