module

public import LateRecursiveBandAssembly
public import OriginalWeightedExcess

@[expose] public section

/-! Astra 6.2. Price the literal late main rates before iterating through the input-dependent number of fields' internal levels. -/
noncomputable section
namespace LateRecursiveRates
open Filter Finset Real IntegerInputScales FifthWindowCase FifthIncoming
open LateRecursiveBandAssembly
open scoped Classical Topology BigOperators
set_option maxRecDepth 16000
set_option maxHeartbeats 4500000

def tail (N : ℕ) := (D N)^(-(7/2:ℝ)*B N)

theorem original : ∀ᶠ N : ℕ in atTop,
    8≤D N ∧ factor≤D N ∧
    3*(65536/(1-NumericalPrimeBands.ratio))*exp (-(H N)/8)≤D N*tail N ∧
    |LateInternalPhysicalOwnPrice.directRate N|≤D N*tail N ∧
    sqrt (LateInternalPhysicalExchangePrice.errorRate N)≤D N*tail N := by
  let t : ℝ := 3*(65536/(1-NumericalPrimeBands.ratio))
  let z := LateInternalRealizedTail.charge
  let c := 8*LateInternalCountTail.charge
  filter_upwards [Dtop.eventually_ge_atTop 8,Dtop.eventually_ge_atTop factor,Dtop.eventually_ge_atTop t,
    Dtop.eventually_ge_atTop (3*(48+|z|)),Dtop.eventually_ge_atTop (sqrt |c|),
    OriginalWeightedExcess.exponentialReserve (7/2) 0 (1/8) (by norm_num) (by norm_num) (by norm_num),
    OriginalWeightedExcess.exponentialReserve (7/2) 0 (969/1000) (by norm_num) (by norm_num) (by norm_num),
    OriginalWeightedExcess.reserveTop.eventually_ge_atTop 0] with N d8 fac num ch sq ne de B0
  let d:=D N
  have d1 : 1≤d := by linarith only [d8]
  have dp := zero_lt_one.trans_le d1
  have r0 : 0≤tail N := rpow_nonneg dp.le _
  have a : exp (-(H N)/8)≤tail N := by
    rw [show -(H N)/8=-(1/8:ℝ)*H N by ring]
    exact ne.trans_eq (by unfold tail;congr 1;ring)
  have b : exp (-(969/1000:ℝ)*H N)≤tail N := de.trans_eq (by unfold tail;congr 1;ring)
  have s0 : 0≤d^(-7*B N) := rpow_nonneg dp.le _
  have s : d^(-7*B N)≤tail N := rpow_le_rpow_of_exponent_le d1 (by linarith only [B0])
  have ab : |48*exp (-(969/1000:ℝ)*H N)+z*d^(-7*B N)|≤(48+|z|)*tail N := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤48),abs_of_pos (exp_pos _),abs_of_nonneg s0,add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left b (by norm_num)) (mul_le_mul_of_nonneg_left s (abs_nonneg z))
  have rate : |LateInternalPhysicalOwnPrice.directRate N|≤d*tail N := by
    rw [LateInternalPhysicalOwnPrice.directRate,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤3)]
    exact (mul_le_mul_of_nonneg_left ab (by norm_num : (0:ℝ)≤3)).trans
      (by rw [←mul_assoc];exact mul_le_mul_of_nonneg_right ch r0)
  have se : sqrt (d^(-7*B N))=tail N := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul dp.le]
    congr 1
    ring
  have rt : sqrt (c*d^(-7*B N))≤d*tail N := by
    refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (le_abs_self c) s0)).trans ?_
    rw [Real.sqrt_mul (abs_nonneg c),se]
    exact mul_le_mul_of_nonneg_right sq r0
  exact ⟨d8,fac,mul_le_mul num a (exp_pos _).le dp.le,rate,rt⟩

theorem multiplier : ∀ᶠ N : ℕ in atTop,
    (N.size.size:ℝ)*((D N)^40)^N.size.size≤(D N)^(B N/4) := by
  filter_upwards [Dtop.eventually_ge_atTop 2,
    (InputDegreeScale.sizeTop.comp InputDegreeScale.sizeTop).eventually_ge_atTop 200] with N d2 many
  let h:=N.size.size
  let d:=D N
  have d1 : 1≤d := by linarith only [d2]
  have dp:=zero_lt_one.trans_le d1
  have hh : (h:ℝ)≤d^h := (show (h:ℝ)≤(2:ℝ)^h by exact_mod_cast (Nat.lt_two_pow_self (n := h)).le).trans
    (pow_le_pow_left₀ (by norm_num) d2 h)
  have h0 : 0≤(h:ℝ) := Nat.cast_nonneg _
  have big : (200:ℝ)≤h := by exact_mod_cast many
  have h2 : 200*(h:ℝ)≤(h:ℝ)^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr big) h0]
  have ex : 41*(h:ℝ)≤B N/4 := by
    change _≤(10+(h:ℝ))^3/4
    nlinarith only [h2,h0,pow_nonneg h0 3]
  calc
    _ ≤ d^h*(d^40)^h := mul_le_mul_of_nonneg_right hh (pow_nonneg (pow_nonneg dp.le _) _)
    _ = (d^41)^h := by rw [←mul_pow];congr 1;ring
    _ = d^((41:ℝ)*(h:ℝ)) := by rw [rpow_mul dp.le,rpow_natCast];norm_cast
    _ ≤ _ := rpow_le_rpow_of_exponent_le d1 ex

end LateRecursiveRates
set_option linter.hashCommand false in
#print axioms LateRecursiveRates.original
set_option linter.hashCommand false in
#print axioms LateRecursiveRates.multiplier
