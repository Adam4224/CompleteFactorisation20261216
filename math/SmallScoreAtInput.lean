module

public import IntegerPhaseDenominator

@[expose] public section

/-! Astra 6.2. At the actual input N the small-score Rankin bound
has an exponential in the twelfth power of the logarithmic scale. -/
noncomputable section
namespace SmallScoreAtInput
open Real Filter RoundedScoreCutoffs IntegerInputScales ScaleUnitSieve
open scoped Topology

theorem printed : ∀ᶠ N : ℕ in atTop,
    let ℒ := L N;let z := IntegerPhaseDenominator.z N;let v := down (ℒ^16)
    let t := tau z;let b := ℒ^12/20000
    0<z ∧ 0<v ∧ 0<t ∧ t≤1/2 ∧ t*log (2*(z:ℝ))≤1 ∧
    log (z:ℝ)≤ℒ^16 ∧ log (v:ℝ)≤ℒ^16 ∧ 0≤b ∧ b≤ℒ^16/2 ∧
    (v:ℝ)^(-t)*SmoothEuler.euler z (-1+t)≤exp (-b) := by
  filter_upwards [IntegerInputScales.schedule 0,bits,Ltop.eventually_ge_atTop (100000000:ℝ)] with N data bits large
  intro ℒ z v t b
  have l1 : 1≤ℒ := by linarith only [large]
  have lz := zero_le_one.trans l1
  have p1 (j : ℕ) := one_le_pow₀ (n := j) l1
  have cmp {i j : ℕ} (ij : i≤j) := pow_le_pow_right₀ l1 ij
  have D1 : 1≤D N := (by norm_num : (1:ℝ)≤8000000).trans data.1
  have B1 := data.2.2.2.2.1
  have dl := log_nonneg D1
  have DL : log (D N)≤ℒ := log_le_log (zero_lt_one.trans_le D1) (by linarith only [D1] : D N≤2*D N)
  let a := IntegerPhaseDenominator.a N
  have az : 0≤a := mul_nonneg (by linarith only [B1]) dl
  obtain ⟨zp,za,zh⟩ := ceilLog az
  have Zp : 0<(z:ℝ) := Nat.cast_pos.mpr zp
  have z1 : (1:ℝ)≤z := by exact_mod_cast zp
  let Q := log (2*(z:ℝ))
  have Qp : 0<Q := log_pos (by linarith only [z1] : 1<2*(z:ℝ))
  have lg := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have Qeq : Q=log 2+log z := log_mul (by norm_num) Zp.ne'
  have ub := mul_le_mul bits DL dl (by positivity)
  have Qhi : Q≤4100*ℒ^4 := by
    change log (z:ℝ)≤8*B N*log (D N)+log 2 at zh
    change B N*log (D N)≤512*ℒ^3*ℒ at ub
    nlinarith only [ub,zh,Qeq,lg,p1 4]
  have vcut := floorLog (by linarith only [lg,p1 16] : log 2≤ℒ^16)
  have vp : 0<v := vcut.1
  have vpos : 0<(v:ℝ) := Nat.cast_pos.mpr vp
  have three := log_le_log (by norm_num : (0:ℝ)<16) (by linarith only [data.1] : 16≤D N)
  have log16 : 2≤log (16:ℝ) := by
    rw [show (16:ℝ)=2^4 by norm_num,log_pow];norm_num
    have lo : (1/2:ℝ)≤log 2 := (show (1/2:ℝ)<0.6931471803 by norm_num).le.trans Real.log_two_gt_d9.le
    linarith only [lo]
  have low := mul_le_mul_of_nonneg_right B1 dl
  have Q2 : 2≤Q := by
    change 8*B N*log (D N)≤log (z:ℝ) at za
    nlinarith only [low,za,three,log16,Qeq,log_nonneg (by norm_num : (1:ℝ)≤2)]
  have tp : 0<t := one_div_pos.mpr Qp
  have th : t≤1/2 := one_div_le_one_div_of_le (by norm_num) Q2
  have scale : t*log (2*(z:ℝ))≤1 := (one_div_mul_cancel Qp.ne').le
  have el := SmoothEuler.tilted z tp th scale
  let k := SmoothEuler.tiltConstant 1
  have ec : k*log (1+Q)≤1025*ℒ^5 := by
    have q := log_le_sub_one_of_pos (by linarith only [Qp] : 0<1+Q)
    have bound := mul_le_mul data.2.2.2.2.2.2.2.2.2 (by linarith only [q,Qhi] : log (1+Q)≤4100*ℒ^4)
      (log_nonneg (by linarith only [Qp])) (by linarith only [lz] : 0≤ℒ/4)
    exact bound.trans_eq (by ring)
  have cost : k*log (1+Q)≤b := by
    have a := mul_le_mul_of_nonneg_right large (pow_nonneg lz 5)
    have h : ℒ^6≤ℒ^12 := cmp (by decide)
    dsimp only [b];nlinarith only [a,h,ec,pow_nonneg lz 5]
  have cut : ℒ^12/10000≤t*log v := by
    change _≤(1/Q)*log v;rw [one_div_mul_eq_div];apply (le_div_iff₀ Qp).mpr
    have k := mul_le_mul_of_nonneg_left Qhi (by positivity : 0≤ℒ^12/10000)
    have v := vcut.2.1
    change ℒ^16-log 2≤_ at v
    nlinarith only [k,v,lg,p1 16,le_self_pow₀ l1 (by decide : 16≠0),large]
  have zp16 : log (z:ℝ)≤ℒ^16 := by
    have q := mul_le_mul_of_nonneg_right large (pow_nonneg lz 4)
    nlinarith only [q,Qhi,Qeq,cmp (by decide : 5≤16),log_nonneg (by norm_num : (1:ℝ)≤2),pow_nonneg lz 4]
  refine ⟨zp,vp,tp,th,scale,zp16,vcut.2.2,by positivity,?_,?_⟩
  · dsimp [b];nlinarith only [cmp (by decide : 12≤16),pow_nonneg lz 12]
  · apply (mul_le_mul_of_nonneg_left el (rpow_nonneg vpos.le _)).trans
    have recip : 1/t=Q := by dsimp only [t,tau,Q];simp
    rw [recip,rpow_def_of_pos vpos,rpow_def_of_pos (by linarith only [Qp] : 0<1+Q),←exp_add]
    apply exp_le_exp.mpr
    change _+log (1+Q)*k≤ -b
    dsimp only [b] at cost ⊢
    nlinarith only [cost,cut]

end SmallScoreAtInput
#print axioms SmallScoreAtInput.printed
