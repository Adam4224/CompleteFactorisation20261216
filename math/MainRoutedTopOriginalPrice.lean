module

public import MainRoutedTopOriginalSquare

@[expose] public section

/-! Astra 6.2. Pay the diagonal, nearly parallel pairs and separated
pairs on the original two upper windows of the displayed schedule. -/
noncomputable section
namespace MainRoutedTopOriginalPrice
open Real Filter IntegerInputScales FifthOwnRationalPopulation FifthIncomingNormalization
open FifthWindowCase MainRoutedSchedule FifthIncomingAllPrimes
open MainRoutedTopResidual (nearPrice)
open MainRoutedEarlyResidual (closePrice)
open scoped Classical Topology
set_option maxRecDepth 12000
set_option maxHeartbeats 2300000

private theorem powerBudget {e : ℝ} (hp : 13/100<e) (A : ℝ) :
    ∀ᶠ N : ℕ in atTop,A*ShortDescent.rate N≤(D N)^e := by
  filter_upwards [Dtop.eventually ((tendsto_rpow_atTop (sub_pos.mpr hp)).eventually_ge_atTop A),
    geometry] with N grow geom
  have dp:=zero_lt_one.trans_le geom.1
  have z := mul_le_mul_of_nonneg_right grow (rpow_nonneg dp.le (13/100:ℝ))
  rw [←rpow_add dp,sub_add_cancel] at z
  exact z

private theorem scaleBudget :
    ∀ᶠ N : ℕ in atTop,76*ShortDescent.rate N≤H N/2 ∧ exp (78*ShortDescent.rate N)≤(mesh N:ℝ) := by
  filter_upwards [powerBudget (by norm_num : (13/100:ℝ)<1/3) 152,
    powerBudget (by norm_num : (13/100:ℝ)<1/6) 78,geometry] with N a b geom
  have dp:=zero_lt_one.trans_le geom.1
  have h:=(le_mul_of_one_le_right (rpow_nonneg dp.le (1/3:ℝ)) geom.2.1)
  have k:=(le_mul_of_one_le_right (rpow_nonneg dp.le (1/6:ℝ)) (one_le_pow₀ (n := 2) geom.2.1))
  exact ⟨by change _≤((D N)^(1/3:ℝ)*lam N)/2;linarith only [a,h],
    (exp_le_exp.mpr (b.trans k)).trans (Nat.le_ceil _)⟩

private theorem nearBudget : ∀ᶠ N : ℕ in atTop,nearPrice N≤exp (ShortDescent.rate N) := by
  filter_upwards [geometry,eventually_gt_atTop (0:ℕ),Dtop.eventually_ge_atTop 3,
    Dtop.eventually_ge_atTop (exp 1),Dtop.eventually (TiltedLimits.logBudget 92400 (by norm_num : (0:ℝ)<13/100))]
    with N g np d3 big budget
  have dp:=zero_lt_one.trans_le g.1
  let x:=D N
  have bit:=logSize np
  have logN : log (N:ℝ)=x*lam N := (div_mul_cancel₀ _ (zero_lt_one.trans_le g.2.1).ne').symm
  have bits : (N.size:ℝ)≤3*x^2 := by
    nlinarith only [bit,logN,mul_le_mul_of_nonneg_left g.2.2.2.2 dp.le,one_le_pow₀ (n := 2) g.1]
  have b3 : (N.size:ℝ)≤x^3 := bits.trans (by nlinarith only [mul_le_mul_of_nonneg_right d3 (sq_nonneg x)])
  have h := pow_le_pow_left₀ (Nat.cast_nonneg N.size : (0:ℝ)≤_) b3 30760
  rw [←pow_mul] at h
  have bpow : (N.size:ℝ)^30760≤x^(92280:ℝ) := by
    rw [show (92280:ℝ)=(92280:ℕ) by norm_num,Real.rpow_natCast]
    exact h
  have qpow : (x^(193:ℝ))^2≤x^(92280:ℝ) := by
    rw [pow_two,←rpow_add dp]
    exact rpow_le_rpow_of_exponent_le g.1 (by norm_num)
  have one : 1≤x^(92280:ℝ):=one_le_rpow g.1 (by norm_num)
  have est : nearPrice N≤56*x^(92280:ℝ) := by
    change 4*(12*(N.size:ℝ)^30760+1)+(2*x^(193:ℝ))^2≤_
    linarith only [bpow,qpow,one,show (2*x^(193:ℝ))^2=4*(x^(193:ℝ))^2 by ring]
  have lp : 1≤log x:=(log_exp (1:ℝ)).symm.trans_le (log_le_log (exp_pos _) big)
  have po:=rpow_pos_of_pos dp (92280:ℝ)
  apply est.trans
  apply (log_le_log_iff (mul_pos (by norm_num) po) (exp_pos _)).mp
  rw [log_mul (by norm_num) po.ne',log_rpow dp,log_exp]
  change 92400*log x≤ShortDescent.rate N at budget
  linarith only [lp,budget,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<56)]

theorem prices (rh : RiemannHypothesis) : ∀ᶠ N : ℕ in atTop,
    ∀(j : Fin 5) (b : ℕ),route j=0 → Bands N j b → ∀q : Incoming N,
      let m:=pool N q.val (MainRoutedRational.lowEdge b)
      let c:=incomingDensity N q.val
      81*m+3*(nearPrice N*c^2)*(closePrice*m^2/(mesh N:ℝ))+
          156*exp (-(76*ShortDescent.rate N))*(m*c)^2 ≤
          exp (-(70*ShortDescent.rate N))*(m*c)^2 := by
  let A:=237+3*closePrice
  have ap : 0<A := by dsimp only [A,closePrice];norm_num
  have a0 : 0≤closePrice := by dsimp only [closePrice];norm_num
  filter_upwards [scaleBudget,nearBudget,MainRoutedTopBudget.diagonalBudgets rh,MainRoutedTopBudget.qRanges,
    MainRoutedTopBudget.poolLog rh,geometry,Dtop.eventually ((tendsto_rpow_atTop
      (by norm_num :(0:ℝ)<13/100)).eventually_ge_atTop (log A))] with N scales nearP diag range floor geom big
  intro j b top band q m c
  let R:=ShortDescent.rate N
  have rp : 0≤R:=rpow_nonneg (zero_le_one.trans geom.1) _
  have qpos : 0<(q.val:ℝ) := Nat.cast_pos.mpr (incomingData q).1.pos
  have qm:= (diag j b top band q).1
  have mp : 0<m := (floor j b top band q).1
  have cash : exp (76*R)≤m*c^2 := by
    have l:=exp_le_exp.mpr (scales.1.trans (range q).1)
    rw [exp_log qpos] at l
    exact l.trans qm
  have diagPaid : m≤exp (-(76*R))*(m*c)^2 := by
    rw [exp_neg,inv_mul_eq_div]
    apply (le_div_iff₀ (exp_pos _)).mpr
    exact (mul_le_mul_of_nonneg_left cash mp.le).trans_eq (by ring)
  have mesh0 : 0<(mesh N:ℝ):=(exp_pos _).trans_le scales.2
  have closePaid : nearPrice N/(mesh N:ℝ)≤exp (-(76*R)) := by
    apply (div_le_iff₀ mesh0).mpr
    have h := mul_le_mul_of_nonneg_left scales.2 (exp_pos (-(76*R))).le
    rw [←exp_add,show -(76*R)+78*R=2*R by ring] at h
    exact nearP.trans ((exp_le_exp.mpr (by linarith only [rp] : R≤2*R)).trans h)
  have z := mul_le_mul_of_nonneg_right closePaid (sq_nonneg (m*c))
  have nearTerm : 3*(nearPrice N*c^2)*(closePrice*m^2/(mesh N:ℝ))≤
      (3*closePrice)*(exp (-(76*R))*(m*c)^2) := by
    calc _ = (3*closePrice)*((nearPrice N/(mesh N:ℝ))*(m*c)^2) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left z (mul_nonneg (by norm_num) a0)
  have aExp : A≤exp R := (exp_log ap).symm.le.trans (exp_le_exp.mpr big)
  have mult:=mul_le_mul_of_nonneg_right aExp (exp_pos (-(76*R))).le
  rw [←exp_add] at mult
  have final := mul_le_mul_of_nonneg_right (mult.trans (exp_le_exp.mpr
    (by linarith only [rp] : R+ -(76*R) ≤ -(70*R)))) (sq_nonneg (m*c))
  apply le_trans _ final
  dsimp only [A]
  linarith only [nearTerm,mul_le_mul_of_nonneg_left diagPaid (by norm_num : (0:ℝ)≤81),
    show (237+3*closePrice)*exp (-(76*R))*(m*c)^2 =
      81*(exp (-(76*R))*(m*c)^2)+(3*closePrice)*(exp (-(76*R))*(m*c)^2)+156*exp (-(76*R))*(m*c)^2 by ring]
end MainRoutedTopOriginalPrice
#print axioms MainRoutedTopOriginalPrice.prices
