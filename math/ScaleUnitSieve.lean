module

public import FixedContentBand

@[expose] public section

/-! Astra 6.2. The determinant tilt and sieve tilt are separate numbers.
For z of order a fixed power of u, the larger sieve tilt keeps the
entire Euler factor polylogarithmic on the actual divided intervals. -/
noncomputable section
namespace ScaleUnitSieve
open Finset Filter Real SmoothRatios TiltedPrimeBand TiltedLimits
open scoped BigOperators Classical Topology

def tau (z : ℕ) : ℝ := 1/log (2*(z:ℝ))
def baseline := 1-(2:ℝ)^(-(1/2:ℝ))

theorem baselinePos : 0<baseline := sub_pos.mpr
  (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))

theorem cutoff {u : ℝ} (u8 : 8≤u) {z : ℕ} (zl : u^10≤(z:ℝ)) (zh : (z:ℝ)≤u^20) :
    0<z ∧ 2≤log (2*(z:ℝ)) ∧ log (2*(z:ℝ))≤21*L u ∧ 0<tau z ∧ tau z≤1/2 ∧
    tau z*log (2*(z:ℝ))=1 := by
  have u1 : 1≤u := by linarith
  have up := zero_lt_one.trans_le u1
  have z8 : (8:ℝ)≤z := u8.trans ((le_self_pow₀ u1 (by decide : 10≠0)).trans zl)
  have zp : 0<(z:ℝ) := by linarith
  have lp := Real.log_pos (by linarith : 1<2*(z:ℝ))
  have two : 2≤log (2*(z:ℝ)) := by
    have step : (2:ℝ)<log 16 := by
      have h2 : (1/2:ℝ)<log 2 := (show (1/2:ℝ)<0.6931471803 by norm_num).trans Real.log_two_gt_d9
      have eq : (16:ℝ)=2^4 := by norm_num
      rw [eq,Real.log_pow];norm_num;linarith only [h2]
    exact step.le.trans (Real.log_le_log (by norm_num) (by linarith only [z8]))
  have hi := Real.log_le_log zp zh
  rw [Real.log_pow] at hi
  norm_num at hi
  have le2 := Real.log_le_log (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≤8)
  have h8 := Real.log_nonneg (by norm_num : (1:ℝ)≤8)
  have hu := Real.log_nonneg u1
  have large : log (2*(z:ℝ))≤21*L u := by
    rw [L,Real.log_mul (by norm_num) up.ne',Real.log_mul (by norm_num) zp.ne']
    linarith only [hi,le2,h8,hu]
  exact ⟨Nat.cast_pos.mp zp,two,large,one_div_pos.mpr lp,one_div_le_one_div_of_le (by norm_num) two,one_div_mul_cancel lp.ne'⟩

theorem tail {u : ℝ} (u1 : 1≤u) {z h : ℕ} (zl : u^10≤(z:ℝ)) (bits : (h.size:ℝ)≤u^4)
    {s : ℝ} (sSmall : s≤ -(1/2:ℝ)) : (h.size:ℝ)*(z:ℝ)^s≤u^(-1:ℝ) := by
  have up := zero_lt_one.trans_le u1
  have large : 1≤(z:ℝ) := (one_le_pow₀ (n := 10) u1).trans zl
  have p := Real.rpow_le_rpow_of_exponent_le large sSmall
  have d := Real.rpow_le_rpow_of_nonpos (pow_pos up 10) zl (by norm_num : -(1/2:ℝ)≤0)
  have eq : (u^10)^(-(1/2):ℝ)=u^(-5:ℝ) := by
    rw [←Real.rpow_natCast u 10,←Real.rpow_mul up.le];norm_num
  have prod := mul_le_mul bits (p.trans (d.trans_eq eq)) (Real.rpow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg up.le _)
  exact prod.trans_eq (by rw [←Real.rpow_natCast u 4,←Real.rpow_add up];norm_num)

theorem global : ∀ᶠ u : ℝ in atTop,∀(h z : ℕ),u^10≤(z:ℝ) → (z:ℝ)≤u^20 → (h.size:ℝ)≤u^4 →
    1≤SaddleProducts.global h z (tau z) 1 ∧ SaddleProducts.global h z (tau z) 1≤u^(1/8:ℝ) := by
  let k := ⌈SmoothEuler.tiltConstant 1⌉₊
  let C := (22:ℝ)^k*exp (1/baseline)
  filter_upwards [polylog C k (by norm_num : (0:ℝ)<1/8),eventually_ge_atTop (8:ℝ),
    TiltedPhysicalBand.parameters] with u tiny u8 frame
  intro h z zl zh bits
  obtain ⟨_,loglo,loghi,_,ts,_⟩ := cutoff u8 zl zh
  have u1 : 1≤u := by linarith only [u8]
  have l1 := frame.2.1
  have one : 1≤1+log (2*(z:ℝ)) := by linarith only [loglo]
  have nonneg : 0≤SmoothEuler.tiltConstant 1 := div_nonneg (exp_pos _).le baselinePos.le
  have capEq : UniformPattern.cap (tau z) 1=(1+log (2*(z:ℝ)))^(SmoothEuler.tiltConstant 1) := by
    simp [UniformPattern.cap,tau]
  have capOne : 1≤UniformPattern.cap (tau z) 1 := by rw [capEq]; exact Real.one_le_rpow one nonneg
  have capBound : UniformPattern.cap (tau z) 1≤(22*L u)^k := by
    rw [capEq]
    calc _≤(1+log (2*(z:ℝ)))^(k:ℝ) := Real.rpow_le_rpow_of_exponent_le one (Nat.le_ceil _)
         _≤_ := by rw [Real.rpow_natCast];exact pow_le_pow_left₀ (by linarith only [one]) (by linarith only [loghi,l1]) k
  have tail' := tail u1 zl bits (show -1+tau z≤ -(1/2:ℝ) by linarith only [ts])
  have ui : u^(-1:ℝ)≤1 := by rw [Real.rpow_neg_one];exact inv_le_one_of_one_le₀ u1
  have tail1 := tail'.trans ui
  have cost : (h.size:ℝ)*(z:ℝ)^(-1+tau z)/baseline≤1/baseline :=
    div_le_div_of_nonneg_right tail1 baselinePos.le
  have ez : 0≤(h.size:ℝ)*(z:ℝ)^(-1+tau z)/baseline := div_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) baselinePos.le
  change 1≤UniformPattern.cap (tau z) 1*exp _ ∧ _≤_
  constructor
  · exact one_le_mul_of_one_le_of_one_le capOne (one_le_exp ez)
  · change UniformPattern.cap (tau z) 1*exp (_/baseline)≤_
    have val := mul_le_mul capBound (exp_le_exp.mpr cost) (exp_pos _).le (pow_nonneg (by linarith only [l1] : 0≤22*L u) k)
    apply val.trans
    rw [mul_pow]
    dsimp only [C] at tiny
    linarith only [tiny,mul_comm (L u^k) (exp (1 / baseline)),show
      (22:ℝ)^k*(L u)^k*exp (1/baseline)=((22:ℝ)^k*exp (1/baseline))*(L u)^k by ring]

end ScaleUnitSieve
#print axioms ScaleUnitSieve.global
