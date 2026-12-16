module

public import TiltedPrimeBand

@[expose] public section

/-! Astra 6.2. Uniform decay of the actual Euler characteristic over all
intermediate frequencies at the physical dyadic saddle. -/
noncomputable section
namespace TiltedPhysicalBand
open Real Filter Finset TiltedPrimeBand TiltedEuler TiltedDamping DyadicSaddle
open scoped Classical BigOperators Topology

theorem parameters : ∀ᶠ u : ℝ in atTop,2048≤u ∧ 1≤L u ∧ 256*L u≤u := by
  have little := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1)).bound
    (by norm_num : (0:ℝ)<1/1024)
  filter_upwards [eventually_ge_atTop (4096:ℝ),little,Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with u up small large
  have uz : 0<u := by linarith only [up]
  change ‖Real.log u‖≤1/1024*‖u^(1:ℝ)‖ at small
  simp only [Real.rpow_one,Real.norm_eq_abs,abs_of_pos uz,abs_of_nonneg (zero_le_one.trans large)] at small
  have l8 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)
  have p8 := Real.log_nonneg (by norm_num : (1:ℝ)≤8)
  rw [L,Real.log_mul (by norm_num) uz.ne']
  exact ⟨by linarith only [up],by linarith only [large,p8],by linarith only [l8,small,up]⟩

theorem polynomial (C : ℝ) : ∀ᶠ Y : ℝ in atTop,C*(Y+1)^2≤Real.exp (Y/200) := by
  have h := (isLittleO_pow_exp_pos_mul_atTop 2 (by norm_num : (0:ℝ)<1/200)).bound
    (one_div_pos.mpr (show 0<4*|C|+1 by positivity))
  filter_upwards [h,eventually_ge_atTop (1:ℝ)] with Y small one
  have K : 0<4*|C|+1 := by positivity
  change ‖Y^2‖≤1/(4*|C|+1)*‖Real.exp (1/200*Y)‖ at small
  simp only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg Y),abs_of_pos (Real.exp_pos _)] at small
  have budget := mul_le_mul_of_nonneg_left small K.le
  rw [show (4*|C|+1)*(1/(4*|C|+1)*Real.exp (1/200*Y))=Real.exp (Y/200) by
    rw [show (1:ℝ)/200*Y=Y/200 by ring];field_simp [K.ne']] at budget
  apply le_trans _ budget
  have hq := pow_le_pow_left₀ (by linarith only [one] : 0≤Y+1) (by linarith only [one] : Y+1≤2*Y) 2
  nlinarith only [mul_le_mul_of_nonneg_left hq (abs_nonneg C),
    mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg (Y+1)),sq_nonneg Y]

theorem bandData (rh : RiemannHypothesis) :
    ∀ᶠ u : ℝ in atTop,∀(y : ℕ),0<y →
      let Y := Real.log y
      let w := width Y u
      let b := Y-w
      let a := ⌊Real.exp (b-w)⌋₊
      let S := Real.exp (b/100)
      u≤Y → 1≤w ∧ 8388608*(Y+1)^2≤S ∧ 8≤S ∧
        ∀v:ℝ,|v|≤Real.exp Y → ‖bandSum a y w b v-(PrimeIntervalSupply.sinc (w*v):ℂ)‖≤1/S^46 := by
  let K := 16+8*PrimeStripTransfer.constant DiscStripSource.scale
  let C := 8388608+|K|
  obtain ⟨Y₀,poly⟩ := eventually_atTop.1 (polynomial C)
  filter_upwards [parameters,eventually_ge_atTop Y₀] with u data threshold
  intro y yp Y w b a S uy
  obtain ⟨big,l1,ls⟩ := data
  have yone : 1≤Y := by linarith only [big,uy]
  have ql : q u≤1/256 := by
    dsimp only [q];apply one_div_le_one_div_of_le (by norm_num);linarith only [l1]
  have wc : w≤Y/256 := by
    have p := mul_le_mul_of_nonneg_left ql (zero_le_one.trans yone)
    change Y*q u≤Y/256;linarith only [p]
  have wp : 1≤w := by
    change 1≤Y*(1/(256*L u))
    rw [←div_eq_mul_one_div,le_div_iff₀ (by positivity : 0<256*L u)]
    linarith only [ls,uy]
  have half : Y/200≤b/100 := by dsimp only [b];linarith only [wc,yone]
  have dom := (poly Y (threshold.trans uy)).trans (Real.exp_le_exp.mpr half)
  have kc : K≤C := by dsimp only [C];linarith only [le_abs_self K]
  have kpoly := (mul_le_mul_of_nonneg_right kc (sq_nonneg (Y+1))).trans dom
  have bigpoly : 8388608*(Y+1)^2≤S := (mul_le_mul_of_nonneg_right
    (show (8388608:ℝ)≤C by dsimp only [C];linarith only [abs_nonneg K]) (sq_nonneg (Y+1))).trans dom
  have s8 : 8≤S := by nlinarith only [bigpoly,yone,sq_nonneg Y]
  have wb : w≤b/100 := by dsimp only [b];linarith only [wc,yone]
  have bv : b≤Y := by dsimp only [b];linarith only [wp]
  have sum : b+w=Y := sub_add_cancel _ _
  have upper : ⌊Real.exp (b+w)⌋₊=y := by
    rw [sum,Real.exp_log (show 0<(y:ℝ) by exact_mod_cast yp)];simp
  have band (t : ℝ) (tr : |t|≤Real.exp Y) :
      ‖bandSum a y w b t-(PrimeIntervalSupply.sinc (w*t):ℂ)‖≤1/S^46 := by
    have est := fromZeros rh yone wp wb bv (by rw [sum];linarith only [yone]) s8 kpoly tr
    dsimp only at est
    rwa [upper] at est
  exact ⟨wp,bigpoly,s8,band⟩

theorem fromRH (rh : RiemannHypothesis) :
    ∀ᶠ u : ℝ in atTop,∀(e : ℕ) (β v : ℝ),64≤e →
      let y : ℕ := 2^e
      let Y := Real.log y
      u≤Y → 1/2≤β → β≤1 → pressure y β=u*Y → 1≤|v| *Y → |v|≤Real.exp Y →
      ‖characteristic y β v‖≤Real.exp (-u/(8589934592*(L u)^3)) := by
  filter_upwards [parameters,bandData rh] with u data allBand
  intro e β v e64 y Y uy bp bo sad frlo frhi
  obtain ⟨big,l1,ls⟩ := data
  have lp : 0<L u := zero_lt_one.trans_le l1
  have yp : 0<y := pow_pos (by decide) _
  have yone : 1≤Y := by linarith only [big,uy]
  have yl : L u≤Y := by linarith only [lp,ls,uy]
  let w := width Y u
  let b := Y-w
  let a := ⌊Real.exp (b-w)⌋₊
  let S := Real.exp (b/100)
  have qp : 0<q u := one_div_pos.mpr (by positivity)
  have ql : q u≤1/256 := by
    dsimp only [q];apply one_div_le_one_div_of_le (by norm_num);linarith only [l1]
  obtain ⟨wp,bigpoly,s8,band⟩ := allBand y yp uy
  change 1≤w at wp
  change 8≤S at s8
  change 8388608*(Y+1)^2≤S at bigpoly
  change ∀v:ℝ,|v|≤Real.exp Y → ‖bandSum a y w b v-(PrimeIntervalSupply.sinc (w*v):ℂ)‖≤1/S^46 at band
  have zero := band 0 (by rw [abs_zero];exact (Real.exp_pos _).le)
  rw [mul_zero,show PrimeIntervalSupply.sinc 0=1 by simp [PrimeIntervalSupply.sinc],Complex.ofReal_one] at zero
  have alg := steep e e64 u β big bp bo sad
  have limit := endpoint yp bp bo (dyadicScales e e64).2.2.2 sad
  have weight := compareWeight lp bo (zero_lt_one.trans_le yone) limit alg.1
  have lower : q u≤|w*v| := by
    rw [abs_mul,abs_of_pos (zero_lt_one.trans_le wp)]
    change q u≤Y*q u*|v|
    nlinarith only [mul_le_mul_of_nonneg_right frlo qp.le]
  have small : 128*(1/S^46)≤(q u)^2 := by
    have sp := zero_lt_one.trans_le (show 1≤S by linarith only [s8])
    have spow : S≤S^46 := by simpa using pow_le_pow_right₀ (show 1≤S by linarith only [s8]) (by decide : 1≤46)
    have lpowers := pow_le_pow_left₀ lp.le (yl.trans (by linarith only [yone] : Y≤Y+1)) 2
    have num : 128*(256*L u)^2≤S^46 := by nlinarith only [lpowers,bigpoly,spow]
    rw [q,one_div_pow,mul_one_div,div_le_div_iff₀ (pow_pos sp _) (by positivity : 0<(256*L u)^2)]
    linarith only [num]
  have same : b-w=Y-2*w := by dsimp only [b];ring
  have sub : PrimeCharacteristic.primes a y⊆(y+1).primesBelow := by
    intro p hp
    obtain ⟨mem,pp⟩ := mem_filter.mp hp
    exact Nat.mem_primesBelow.mpr ⟨Nat.lt_succ_of_le (mem_Ioc.mp mem).2,pp⟩
  have weight' : ∀p : PrimeCharacteristic.primes a y,
      (u*q u/8)*PrimeIntervalCount.logWeight w p≤atom β p := by
    dsimp only [a];rw [same];exact weight
  have use := TiltedFrequencies.middle (show 0<β by linarith only [bp])
    (show 0≤u*q u/8 by positivity) qp (show q u≤1 by linarith only [ql]) lower small sub
    weight' zero (band v frhi)
  apply use.trans_eq
  congr 1;unfold q;ring

end TiltedPhysicalBand
#print axioms TiltedPhysicalBand.fromRH
