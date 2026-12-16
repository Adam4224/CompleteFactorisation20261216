module

public import ArithmeticStripSource
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

/-! Astra 6.2. The genuine fixed-strip prefix bound is sufficient at the
floored prime endpoints of both recognition meshes. -/
noncomputable section
namespace RecognitionStripError
open Real Finset PrimeStripTransfer
open scoped Classical

theorem expScale (b : ℝ) (n : ℕ) : Real.exp ((n:ℝ)*b/100)=(Real.exp (b/100))^n := by
  rw [←Real.exp_nat_mul];congr 1;ring

theorem endpoints {b w : ℝ} (wb : w≤b/100) (s2 : 2≤Real.exp (b/100)) :
    let S := Real.exp (b/100)
    let a := ⌊Real.exp (b-w)⌋₊
    let c := ⌊Real.exp (b+w)⌋₊
    S^98≤(a:ℝ) ∧ S^49≤Real.sqrt a ∧ (c:ℝ)^(3*MangoldtStrip.d)≤S := by
  intro S a c
  have sz : 0<S := Real.exp_pos _
  have one : 1≤S := by linarith only [s2]
  have e : S^99≤Real.exp (b-w) := by
    rw [←expScale b 99,Real.exp_le_exp];norm_num;linarith only [wb]
  have lower : S^98≤(a:ℝ) := by
    have gap := Nat.lt_floor_add_one (Real.exp (b-w))
    change Real.exp (b-w)<(a:ℝ)+1 at gap
    have one98 := one_le_pow₀ (n := 98) one
    have mul := mul_le_mul_of_nonneg_left s2 (pow_nonneg sz.le 98)
    rw [show (99:ℕ)=98+1 by decide,pow_succ] at e
    nlinarith only [e,gap,mul,one98]
  have rt : S^49≤Real.sqrt a := by
    apply (Real.le_sqrt (pow_nonneg sz.le _) (Nat.cast_nonneg _)).mpr
    simpa only [←pow_mul] using lower
  have upper := Nat.floor_le (Real.exp_pos (b+w)).le
  have dpos : 0≤3*MangoldtStrip.d := by norm_num [MangoldtStrip.d,SmoothPrefixTransfer.eta]
  have bz : 0≤b := by
    have h : Real.exp 0 ≤ Real.exp (b/100) := by simpa only [Real.exp_zero] using one
    linarith only [Real.exp_le_exp.mp h]
  have c' := Real.rpow_le_rpow (Nat.cast_nonneg c) (show (c:ℝ)≤Real.exp (b+w) from upper) dpos
  apply And.intro lower (And.intro rt (c'.trans ?_))
  rw [←Real.exp_mul,Real.exp_le_exp]
  norm_num [MangoldtStrip.d,SmoothPrefixTransfer.eta]
  linarith only [wb,bz]

set_option maxRecDepth 2000 in
theorem error {S W : ℝ} {a c : ℕ} {w : ℝ} (s8 : 8≤S) (wp : 1≤w)
    (amin : S^98≤(a:ℝ)) (sqmin : S^49≤Real.sqrt a)
    (upper : W+(Nat.log 2 c:ℝ)*Real.log c≤S^2) :
    (4*(W+(Nat.log 2 c:ℝ)*Real.log c)*PrimeAbel.recip a+3/(a:ℝ))/(2*w) ≤ 1/S^46 := by
  have sp : 0<S := by linarith
  have so : 1≤S := by linarith
  have inv := one_div_le_one_div_of_le (pow_pos sp 49) sqmin
  have ai := div_le_div_of_nonneg_left (show (0:ℝ)≤3 by norm_num) (pow_pos sp 98) amin
  have big2 : S^47≤S^98 := pow_le_pow_right₀ so (by omega)
  have three : 3/S^98≤3/S^47 := div_le_div_of_nonneg_left (by norm_num) (pow_pos sp _) big2
  have scaled := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left upper (by norm_num : (0:ℝ)≤4))
    (one_div_nonneg.mpr (Real.sqrt_nonneg (a:ℝ)))
  have four := mul_le_mul_of_nonneg_left inv (show 0≤4*S^2 by positivity)
  have d : 4*S^2*(1/S^49)=4/S^47 := by field_simp [sp.ne'] <;> ring
  apply (div_le_iff₀ (by linarith : 0<2*w)).mpr
  have ratio : 7/S^47≤1/S^46 := by
    rw [div_le_div_iff₀ (pow_pos sp 47) (pow_pos sp 46),one_mul,
      show (47:ℕ)=46+1 by decide,pow_succ S 46]
    exact mul_le_mul_of_nonneg_right (by linarith : (7:ℝ)≤S) (pow_nonneg sp.le _) |>.trans_eq (mul_comm _ _)
  have den : 1/S^46≤1/S^46*(2*w) := le_mul_of_one_le_right (by positivity) (by linarith)
  change 4*_*(1/Real.sqrt (a:ℝ))+3/(a:ℝ)≤_
  apply le_trans _ (ratio.trans den)
  linarith only [scaled,four,d,ai,three,show 4/S^47+3/S^47=7/S^47 by ring]

set_option maxRecDepth 2000 in
theorem actual {C b w T δ V : ℝ} (cz : 0≤C) (tz : 0≤T) (wp : 1≤w) (wb : w≤b/100)
    (bv : b≤V) (s8 : 8≤Real.exp (b/100)) (mesh : T*δ≤Real.exp (-2*V))
    :
    let S := Real.exp (b/100)
    let a := ⌊Real.exp (b-w)⌋₊
    let c := ⌊Real.exp (b+w)⌋₊
    let e := (4*(PrimeStripTransfer.W C T c+(Nat.log 2 c:ℝ)*Real.log c)*PrimeAbel.recip a+3/(a:ℝ))/(2*w)
    3+2*constant C*(2+Real.log (2+T))+(Nat.log 2 c:ℝ)*Real.log c≤S →
    0≤e ∧ e≤1/S^46 ∧ e+T*δ*(1+e)≤1/S^45 := by
  intro S a c e poly
  have sp : 0<S := Real.exp_pos _
  have so : 1≤S := by linarith only [s8]
  obtain ⟨aa,rt,cc⟩ := endpoints wb (show 2≤Real.exp (b/100) by linarith)
  have ap : 0<(a:ℝ) := (pow_pos sp 98).trans_le aa
  have lc : 0≤Real.log (c:ℝ) := Real.log_natCast_nonneg c
  have k0 : 0≤constant C := by
    have := MangoldtStrip.dpos;have := MangoldtStrip.growthPos;unfold constant;positivity
  have lg := Real.log_nonneg (show 1≤2+T by linarith)
  let K := 2*constant C*(2+Real.log (2+T))
  have kz : 0≤K := by dsimp [K];positivity
  let P := (Nat.log 2 c:ℝ)*Real.log c
  have pz : 0≤P := mul_nonneg (Nat.cast_nonneg _) lc
  have full : PrimeStripTransfer.W C T c+P≤S^2 := by
    have price : (3+K+P)*S≤S*S := mul_le_mul_of_nonneg_right poly sp.le
    have hit := mul_le_mul_of_nonneg_left cc kz
    have small := mul_nonneg (show 0≤3+P by linarith only [pz]) (sub_nonneg.mpr so)
    change 3+K*(c:ℝ)^(3*MangoldtStrip.d)+P≤S^2
    nlinarith only [price,hit,small]
  have ez : 0≤e := by
    have wn := Wnonneg cz tz c
    have recip : 0≤PrimeAbel.recip a := one_div_nonneg.mpr (Real.sqrt_nonneg _)
    dsimp only [e];positivity
  have eb := error s8 wp aa rt full
  have eb' : e≤1/S^46 := eb
  have eone : e≤1 := eb'.trans ((one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ (n := 46) so)).trans_eq (by norm_num))
  have m : T*δ≤1/S^46 := by
    apply mesh.trans
    rw [←expScale b 46,one_div,←Real.exp_neg,Real.exp_le_exp]
    have bz : 0≤b := by linarith only [wp,wb]
    norm_num;linarith only [bv,bz]
  have round := mul_le_mul m (show 1+e≤2 by linarith) (by linarith only [ez]) (one_div_nonneg.mpr (pow_nonneg sp.le _))
  refine ⟨ez,eb',?_⟩
  have three : 3/S^46≤1/S^45 := by
    rw [div_le_div_iff₀ (pow_pos sp 46) (pow_pos sp 45),one_mul,show (46:ℕ)=45+1 by decide,pow_succ S 45]
    exact (mul_le_mul_of_nonneg_right (by linarith only [s8] : (3:ℝ)≤S) (pow_nonneg sp.le _)).trans_eq (mul_comm _ _)
  apply le_trans _ three
  linarith only [eb',round,show 1/S^46+(1/S^46)*2=3/S^46 by ring]

end RecognitionStripError
#print axioms RecognitionStripError.endpoints
#print axioms RecognitionStripError.actual
