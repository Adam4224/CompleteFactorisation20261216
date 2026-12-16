module

public import MainActualRecursiveTree
public import OriginalWeightedExcess

@[expose] public section

/-! Astra 6.2. Cost of all printed same-field levels at the actual input scales. -/
noncomputable section
namespace MainRecursivePrice
open Filter Real IntegerInputScales FifthWindowCase FifthIncoming MainActualRecursiveMass
open MainActualRecursiveTree MainParentChildExchange MainActualDescentDepth
open scoped Topology Classical
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
theorem multiplier : ∀ᶠ N : ℕ in atTop,
    (N.size.size:ℝ)*(gain N)^N.size.size≤(D N)^(B N/4) := by
  filter_upwards [Dtop.eventually_ge_atTop (max 2 (1+chargeConstant)),
    (InputDegreeScale.sizeTop.comp InputDegreeScale.sizeTop).eventually_ge_atTop 100000] with N huge many
  let d := D N
  let h := N.size.size
  have d2 : 2≤d := (le_max_left _ _).trans huge
  have d1 : 1≤d := by linarith only [d2]
  have dp : 0<d := zero_lt_one.trans_le d1
  have g0 : 0≤gain N := zero_le_one.trans (gainOne dp.le)
  have dx : 1+chargeConstant≤d := (le_max_right _ _).trans huge
  have p1 : 1≤d^(17135:ℝ) := one_le_rpow d1 (by norm_num)
  have cheap : gain N≤d^(17136:ℝ) := calc
    _ ≤ (1+chargeConstant)*d^(17135:ℝ) := by
      change 1+chargeConstant*d^(17135:ℝ)≤_
      linarith only [p1]
    _ ≤ d*d^(17135:ℝ) := mul_le_mul_of_nonneg_right dx (rpow_nonneg dp.le _)
    _ = d^(17136:ℝ) := by
      nth_rw 1 [←rpow_one d]
      rw [←rpow_add dp];norm_num
  have hh : (h:ℝ)≤d^h := (show (h:ℝ)≤(2:ℝ)^h by exact_mod_cast (Nat.lt_two_pow_self (n := h)).le).trans
    (pow_le_pow_left₀ (by norm_num) d2 h)
  have big : (100000:ℝ)≤h := by exact_mod_cast many
  have h0 : (0:ℝ)≤h := Nat.cast_nonneg _
  have h2 : 100000*(h:ℝ)≤(h:ℝ)^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr big) h0]
  have h3 : 0≤(h:ℝ)^3 := pow_nonneg h0 _
  have ex : 17137*(h:ℝ)≤B N/4 := by
    change _≤(10+(h:ℝ))^3/4
    nlinarith only [h2,h3,h0]
  calc
    _ ≤ d^h*(d^(17136:ℝ))^h := mul_le_mul hh (pow_le_pow_left₀ g0 cheap h)
      (pow_nonneg g0 _) (pow_nonneg dp.le _)
    _ = (d^(17137:ℝ))^h := by
      rw [←mul_pow]
      congr 1
      nth_rw 1 [←rpow_one d]
      rw [←rpow_add dp];norm_num
    _ = d^(17137*(h:ℝ)) := by rw [rpow_mul dp.le,rpow_natCast]
    _ ≤ d^(B N/4) := rpow_le_rpow_of_exponent_le d1 ex
private theorem topLog : ∀ᶠ N : ℕ in atTop,1+log ((2^firstBits N:ℕ):ℝ)≤(D N)^(3:ℝ) := by
  filter_upwards [MainActualDescentDepth.starts,geometry,Dtop.eventually_ge_atTop 4,
    eventually_gt_atTop (0:ℕ)] with N start geom d4 N0
  let d := D N
  have d0 : 0≤d := zero_le_one.trans geom.1
  have l0 : 0<lam N := zero_lt_one.trans_le geom.2.1
  have size := logSize N0
  have lN : log (N:ℝ)=d*lam N := (div_mul_cancel₀ _ l0.ne').symm
  rw [lN] at size
  have ll := mul_le_mul_of_nonneg_left geom.2.2.2.2 d0
  have lo : log (2:ℝ)≤1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have e : (firstBits N:ℝ)≤N.size := Nat.cast_le.mpr start
  have hb := mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg (firstBits N) : (0:ℝ)≤firstBits N)
  have hd := mul_le_mul_of_nonneg_right d4 (sq_nonneg d)
  have dc : 4≤d^2 := by nlinarith only [sq_nonneg (d-2),d4]
  simp only [Nat.cast_pow,Nat.cast_ofNat,log_pow]
  change 1+_≤d^(3:ℝ)
  rw [show (3:ℝ)=((3:ℕ):ℝ) by norm_num,rpow_natCast]
  nlinarith only [size,e,hb,ll,hd,dc]

theorem additive : ∀ᶠ N : ℕ in atTop,unitCost N (firstBits N)≤(D N)^(-(13/4:ℝ)*B N) := by
  let a : ℝ := 3*(65536/(1-NumericalPrimeBands.ratio))
  let b : ℝ := 3+2*MainMarkedGridException.constant
  filter_upwards [topLog,OriginalWeightedExcess.exponentialReserve (7/2) 0 (1/8)
    (by norm_num) (by norm_num) (by norm_num), Dtop.eventually_ge_atTop 4,
    Dtop.eventually_ge_atTop a,Dtop.eventually_ge_atTop b,Dtop.eventually_ge_atTop chargeConstant]
    with N lg expb d4 aD bD cD
  let d := D N
  have d1 : 1≤d := by linarith only [d4]
  have dp := zero_lt_one.trans_le d1
  let r := d^(-(7/2:ℝ)*B N)
  have r0 : 0≤r := rpow_nonneg dp.le _
  have er : exp (-(H N)/8)≤r := by
    dsimp only [r,d]
    convert expb using 1 <;> congr 1 <;> ring
  have bign : 1000≤B N := by
    have n0 : (0:ℝ)≤N.size.size := Nat.cast_nonneg _
    have sq := sq_nonneg (N.size.size:ℝ)
    have cu := pow_nonneg n0 3
    unfold B
    nlinarith only [n0,sq,cu]
  have poly (x : ℝ) (hx : x≤138) := rpow_le_rpow_of_exponent_le d1 hx
  have p138 : d≤d^(138:ℝ) := (rpow_one d).symm.trans_le (poly 1 (by norm_num))
  have recognition_bound : recognitionCost N≤d^(138:ℝ)*r :=
    mul_le_mul (aD.trans p138) er (exp_pos _).le (rpow_nonneg dp.le _)
  have rr : d^(-6*B N)≤r := rpow_le_rpow_of_exponent_le d1 (by linarith only [bign])
  have l0 : 0≤1+log ((2^firstBits N:ℕ):ℝ) :=
    add_nonneg zero_le_one (log_nonneg (Nat.one_le_cast.mpr (Nat.one_le_pow' _ 1)))
  have g := mul_le_mul (mul_le_mul bD rr (rpow_nonneg dp.le _) dp.le) lg l0 (mul_nonneg dp.le r0)
  have gr : gridCost N (firstBits N)≤d^(138:ℝ)*r := calc
    _ ≤ (d*r)*d^(3:ℝ) := g
    _ = d^(4:ℝ)*r := by
      rw [show d^(4:ℝ)=d*d^(3:ℝ) by nth_rw 2 [←rpow_one d]; rw [←rpow_add dp]; norm_num]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (poly 4 (by norm_num)) r0
  have res : residualCost N≤d^(138:ℝ)*r := by
    have h := mul_le_mul_of_nonneg_right cD (rpow_nonneg dp.le (137:ℝ))
    have eq : d*d^(137:ℝ)=d^(138:ℝ) := by nth_rw 1 [←rpow_one d]; rw [←rpow_add dp]; norm_num
    exact mul_le_mul_of_nonneg_right (h.trans_eq eq) r0
  have sum : unitCost N (firstBits N)≤3*(d^(138:ℝ)*r) := by
    dsimp only [unitCost]
    linarith only [recognition_bound,gr,res]
  calc
    _ ≤ d*(d^(138:ℝ)*r) := sum.trans (mul_le_mul_of_nonneg_right
      (show (3:ℝ)≤d by linarith only [d4]) (mul_nonneg (rpow_nonneg dp.le _) r0))
    _ = d^(139-(7/2:ℝ)*B N) := by
      dsimp only [r]
      nth_rw 1 [←rpow_one d]
      rw [←rpow_add dp,←rpow_add dp]
      congr 1
      ring
    _ ≤ _ := rpow_le_rpow_of_exponent_le d1 (by linarith only [bign])

theorem cumulative (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀ n e : ℕ,n+2=mainDegree N → baseBits N≤e → e≤firstBits N →
    (∀p : ℕ,p.Prime → p≤FifthOwnSeparated.roughCutoff N → ¬p∣N) →
    ∀(A : OriginalMainLocalCount.BaseFamily N n) (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N),
      total e (FifthIncomingPublic.originalSampler N large sp) A (failedTree A N.size.size e)≤(D N)^(-3*B N) := by
  filter_upwards [allLevels rh grh,multiplier,additive,geometry] with N levels price err geom
  intro n e deg elo ehi rough A large sp
  have dp := zero_lt_one.trans_le geom.1
  refine (levels n e deg elo ehi rough A large sp).trans ((mul_le_mul price err
    (unitNonneg dp.le) (rpow_nonneg dp.le _)).trans_eq ?_)
  rw [←rpow_add dp]
  congr 1
  ring

end MainRecursivePrice
#print axioms MainRecursivePrice.multiplier
#print axioms MainRecursivePrice.additive
#print axioms MainRecursivePrice.cumulative
