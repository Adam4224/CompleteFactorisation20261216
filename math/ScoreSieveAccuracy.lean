module

public import UnitSieveDecay

@[expose] public section

/-! Astra 6.2. Uniform relative accuracy of the actual scalar
score sieve with a growing cutoff. The allowed logarithm of the
cutoff is a fifth power of the log of the saddle index, covering
the score modulus in the signed argument. -/
noncomputable section
namespace ScoreSieveAccuracy
open Filter Finset Real ScaleUnitSieve TiltedPrimeBand TiltedLimits
open scoped Topology BigOperators Classical

theorem envelope : ∃A : ℝ,∃j : ℕ,1≤A ∧ ∀ᶠ u : ℝ in atTop,∀h z : ℕ,
    u^10≤(z:ℝ) → log (2*(z:ℝ))≤(L u)^5 → (h.size:ℝ)≤u^4 →
    let T := UniformPattern.cap (tau z) 1
    let G := SaddleProducts.global h z (tau z) 1
    1≤T ∧ T≤G ∧ G≤A*(L u)^j := by
  let k := ⌈SmoothEuler.tiltConstant 1⌉₊
  let A := (2:ℝ)^k*exp (1/baseline)
  have a1 : 1≤A := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := k) (by norm_num))
    (one_le_exp (one_div_nonneg.mpr baselinePos.le))
  refine ⟨A,5*k,a1,?_⟩
  filter_upwards [eventually_ge_atTop (8:ℝ),TiltedPhysicalBand.parameters] with u u8 par
  intro h z zl zh bits T G
  have u1 : 1≤u := by linarith only [u8]
  have z8 := u8.trans ((le_self_pow₀ u1 (by decide : 10≠0)).trans zl)
  have lg2 : (1/2:ℝ)<log 2 := (show (1/2:ℝ)<0.6931471803 by norm_num).trans Real.log_two_gt_d9
  have lo : 2≤log (2*(z:ℝ)) := by
    have h1 := log_le_log (by norm_num : (0:ℝ)<2^4) (by nlinarith only [z8] : (2:ℝ)^4≤2*z)
    rw [log_pow] at h1;norm_num at h1;linarith only [h1,lg2]
  have ts : tau z≤1/2 := one_div_le_one_div_of_le (by norm_num) lo
  have l1 := par.2.1
  have base : 1≤1+log (2*(z:ℝ)) := by linarith only [lo]
  have expz : 0≤SmoothEuler.tiltConstant 1 := div_nonneg (exp_pos _).le baselinePos.le
  have val : T=(1+log (2*(z:ℝ)))^(SmoothEuler.tiltConstant 1) := by simp [T,UniformPattern.cap,tau]
  have t1 : 1≤T := val ▸ Real.one_le_rpow base expz
  have lb : 1≤(L u)^5 := one_le_pow₀ (n := _) l1
  have tb : T≤(2:ℝ)^k*(L u)^(5*k) := by
    rw [val,pow_mul,←mul_pow]
    apply (Real.rpow_le_rpow_of_exponent_le base (Nat.le_ceil _)).trans
    rw [Real.rpow_natCast]
    exact pow_le_pow_left₀ (zero_le_one.trans base) (by linarith only [lb,zh]) _
  have tail' := tail u1 zl bits (show -1+tau z≤ -(1/2:ℝ) by linarith only [ts])
  have tail1 : (h.size:ℝ)*(z:ℝ)^(-1+tau z)≤1 := tail'.trans (by rw [Real.rpow_neg_one];exact inv_le_one_of_one_le₀ u1)
  have cost := div_le_div_of_nonneg_right tail1 baselinePos.le
  have ez : 0≤(h.size:ℝ)*(z:ℝ)^(-1+tau z)/baseline := by
    apply div_nonneg _ baselinePos.le;positivity
  have id : G=T*exp ((h.size:ℝ)*(z:ℝ)^(-1+tau z)/baseline) := rfl
  rw [id]
  refine ⟨t1,(le_mul_of_one_le_right (zero_le_one.trans t1) (one_le_exp ez)),?_⟩
  exact (mul_le_mul tb (exp_le_exp.mpr cost) (exp_pos _).le (by positivity)).trans_eq (by dsimp only [A];ring)

theorem factorialPrice : ∀ᶠ u : ℝ in atTop,∀(k : ℕ) (G : ℝ), (L u)^2≤(k:ℝ) →
    1≤G → G≤u → (log G)^k/(k.factorial:ℝ)≤1/u := by
  filter_upwards [eventually_ge_atTop (exp (exp 2+2)),eventually_ge_atTop (8:ℝ)] with u gr u8
  intro k G kg g1 gu
  have up : 0<u := by linarith only [u8]
  have h := log_le_log (exp_pos _) gr
  rw [log_exp] at h
  have l : log u≤L u := by
    rw [L,log_mul (by norm_num) up.ne'];linarith only [log_nonneg (by norm_num : (1:ℝ)≤8)]
  have l1 : 1≤L u := by linarith only [h,l,(exp_pos (2:ℝ))]
  have hg := (log_le_log (zero_lt_one.trans_le g1) gu).trans l
  have small : exp 1*log G≤(k:ℝ)*exp (-(1:ℝ)) := by
    rw [exp_neg,←div_eq_mul_inv]
    apply (le_div_iff₀ (exp_pos (1:ℝ))).mpr
    have id : exp 1*log G*exp 1=exp 2*log G := by rw [show (2:ℝ)=1+1 by norm_num,exp_add];ring
    rw [id]
    nlinarith only [mul_le_mul_of_nonneg_left hg (exp_pos (2:ℝ)).le,
      mul_le_mul_of_nonneg_right (show exp 2≤L u by linarith only [h,l]) (zero_le_one.trans l1),kg]
  have kp := Nat.cast_pos.mp ((sq_pos_of_pos (zero_lt_one.trans_le l1)).trans_le kg)
  have f := PhysicalSieveRates.exponential k kp (log_nonneg g1) small
  apply f.trans;rw [←exp_log up,one_div,←exp_neg]
  apply exp_le_exp.mpr
  have lk := (le_self_pow₀ l1 (by decide : 2≠0)).trans kg
  linarith only [lk,l]

theorem relative (A₀ : ℝ) (az : 0≤A₀) :
    ∃C : ℝ,∃j : ℕ,0<C ∧ ∀ᶠ u : ℝ in atTop,∀(h z k ν U len : ℕ) (β ε : ℝ),
    u^10≤(z:ℝ) → log (2*(z:ℝ))≤(L u)^5 → (h.size:ℝ)≤u^4 → 1/2≤β →
    (L u)^2≤(k:ℝ) → (L u)^2≤(ν:ℝ) → 0≤ε → ε≤A₀*(L u)^12/u →
    (1+(z:ℝ))^(ν+1)*((h:ℝ)*U/len)≤1/u →
    2*(ShortFormula.error h z k β ε (tau z) 1+UniformPattern.error z ν h U len (tau z) 1)≤C*(L u)^j/u := by
  obtain ⟨A,j,a1,global⟩ := envelope
  let B := A+A₀
  let m := j+12
  have b1 : 1≤B := by dsimp [B];linarith only [a1,az]
  refine ⟨18*B^3,m*3,by positivity,?_⟩
  filter_upwards [global,factorialPrice,polylog B m (by norm_num : (0:ℝ)<1),TiltedPhysicalBand.parameters,
    eventually_ge_atTop (8:ℝ)] with u glob fact poly par u8
  intro h z k ν U len β ε zl zh bits half order order' ez eps edge
  let P := B*(L u)^m
  have l1 := par.2.1
  have u1 : 1≤u := by linarith only [u8]
  have up := zero_lt_one.trans_le u1
  have lb : 1≤(L u)^m := one_le_pow₀ (n := _) l1
  have p1 : 1≤P := one_le_mul_of_one_le_of_one_le b1 lb
  have pu : P≤u := by simpa only [Real.rpow_one] using poly
  have cap := glob h z zl zh bits
  have gm := cap.2.2.trans (mul_le_mul (show A≤B by dsimp only [B];linarith only [az])
    (pow_le_pow_right₀ l1 (show j≤m by dsimp only [m];omega)) (pow_nonneg (zero_le_one.trans l1) _) (zero_le_one.trans b1))
  have tB := cap.2.1.trans gm
  have g1 := cap.1.trans cap.2.1
  have es : ε≤P*(1/u) := eps.trans (by
    rw [div_eq_mul_inv,one_div];apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr up.le)
    exact mul_le_mul (show A₀≤B by dsimp only [B];linarith only [a1])
      (pow_le_pow_right₀ l1 (show 12≤m by dsimp only [m];omega)) (pow_nonneg (zero_le_one.trans l1) _) (zero_le_one.trans b1))
  have tail' := tail u1 zl bits (show -β≤ -(1/2:ℝ) by linarith only [half])
  rw [Real.rpow_neg_one,←one_div] at tail'
  have bound := PhysicalSieveRates.normalized h z k ν U len β ε (tau z) 1 P (1/u) p1 (one_div_nonneg.mpr up.le)
    (by simpa using one_div_le_one_div_of_le zero_lt_one u1) ez es g1 gm cap.1 tB
    (fact k _ order g1 (gm.trans pu)) (fact ν _ order' cap.1 (tB.trans pu)) tail' edge
  apply bound.trans_eq
  dsimp only [P];rw [mul_pow,pow_mul];ring

end ScoreSieveAccuracy
#print axioms ScoreSieveAccuracy.relative
