module

public import PhysicalSmoothWindow

@[expose] public section

/-! Astra 6.2. Width and shift budgets for the fixed-schedule scales
D=n/log n, d=D^(1/3), H=d log n and W=d^2 log n. -/
noncomputable section
namespace PhysicalWindowBudget
open Real Filter TiltedPrimeBand TiltedLimits
open scoped Topology

def loss (A : ℝ) := 4+3*|Real.log A|+Real.log 2

theorem logarithms {A u d lamN : ℝ} (A1 : 1≤A) (u1 : 1≤u) (d1 : 1≤d) (du : d≤A*u)
    (rel : Real.exp lamN=lamN*d^3) (lam : 2≤lamN) (L1 : 1≤L u) :
    Real.log (2*d^3)≤loss A*L u ∧ lamN≤2*Real.log (2*d^3) := by
  have ap := zero_lt_one.trans_le A1
  have up := zero_lt_one.trans_le u1
  have dp := zero_lt_one.trans_le d1
  have lp : 0<lamN := by linarith only [lam]
  have l2 := Real.log_nonneg (by norm_num : (1:ℝ)≤2)
  have ld := Real.log_le_log dp du
  rw [Real.log_mul ap.ne' up.ne'] at ld
  have lu : Real.log u≤L u := by
    rw [L,Real.log_mul (by norm_num) up.ne'];linarith only [Real.log_nonneg (by norm_num : (1:ℝ)≤8)]
  have eq := congrArg Real.log rel
  rw [Real.log_exp,Real.log_mul lp.ne' (pow_pos dp 3).ne',Real.log_pow] at eq
  have ll : Real.log lamN≤lamN/2 := by
    have bd := Real.log_le_sub_one_of_pos (half_pos lp)
    rw [Real.log_div lp.ne' (by norm_num)] at bd
    linarith only [bd,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  rw [Real.log_mul (by norm_num) (pow_pos dp 3).ne',Real.log_pow]
  norm_num at eq ⊢
  refine ⟨?_,by linarith only [ll,l2,eq]⟩
  dsimp only [loss]
  have p := mul_le_mul_of_nonneg_left L1 (show 0≤3*|Real.log A|+Real.log 2 by positivity)
  nlinarith only [p,le_abs_self (Real.log A),lu,ld,L1]

/-- The constants may depend on the fixed schedule. The bounds hold
uniformly across its ordinary centres and all of its marked centres. -/
theorem ranges (A : ℝ) (A1 : 1≤A) :
    ∀ᶠ u : ℝ in atTop,∀(d lamN Y r J : ℝ),1≤d → 2≤lamN → A^2≤lamN →
      d≤A*u → u≤A*d → Real.exp lamN=lamN*d^3 →
      d*lamN/A≤Y → Y≤A*d^2*lamN → 0<r →
      Real.sqrt d/A≤Real.log (1/r) →
      Real.log (1/r)≤A*(Real.sqrt d*lamN^2+(Real.log (2*d^3))^4) →
      |J|≤A*Y*(1+Real.log (2*d^3))^4 →
      u≤Y ∧ Y≤u^4 ∧ Real.exp (-(eta u))≤r ∧ r≤1/u ∧ |J|≤Y*(L u)^5/2 := by
  let K := loss A
  let C := A*(4*Real.sqrt A*K^2+K^4)
  have ap := zero_lt_one.trans_le A1
  have tend : Tendsto L atTop atTop := by
    unfold L;exact Real.tendsto_log_atTop.comp (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<8))
  filter_upwards [eventually_ge_atTop (1:ℝ),tend.eventually_ge_atTop (max 1 (2*A*(1+K)^4)),
    polylog C 4 (by norm_num : (0:ℝ)<1/10),polylog (2*A^3*K) 1 (by norm_num : (0:ℝ)<2),
    logBudget (A*Real.sqrt A) (by norm_num : (0:ℝ)<1/2)] with u u1 big tiny size low
  intro d lamN Y r J d1 lam la du ud rel ylow yhigh rp bot top jmax
  have up := zero_lt_one.trans_le u1
  have dp := zero_lt_one.trans_le d1
  have lp : 0<lamN := by linarith only [lam]
  have l1 := (le_max_left _ _).trans big
  have lz := zero_le_one.trans l1
  have lu := (logarithms A1 u1 d1 du rel lam l1).1
  have lamax := (logarithms A1 u1 d1 du rel lam l1).2.trans (mul_le_mul_of_nonneg_left lu (by norm_num))
  let B := Real.log (2*d^3)
  have bz : 0≤B := Real.log_nonneg (by nlinarith only [one_le_pow₀ (n := 3) d1] : 1≤2*d^3)
  have sqrtU : 1≤Real.sqrt u := by simpa using Real.sqrt_le_sqrt u1
  have sqrtD : Real.sqrt d≤Real.sqrt A*Real.sqrt u := (Real.sqrt_le_sqrt du).trans_eq (Real.sqrt_mul ap.le _)
  have l4 : (L u)^2≤(L u)^4 := pow_le_pow_right₀ l1 (by decide)
  have lamN2 : lamN^2≤4*K^2*(L u)^4 := (pow_le_pow_left₀ lp.le lamax 2).trans (by
    calc (2*(loss A*L u))^2 = 4*K^2*(L u)^2 := by dsimp only [K];ring
         _ ≤ 4*K^2*(L u)^4 := mul_le_mul_of_nonneg_left l4 (by positivity))
  have B4 : B^4≤K^4*(L u)^4 := (pow_le_pow_left₀ bz lu 4).trans_eq (mul_pow _ _ _)
  have right : B^4≤Real.sqrt u*(K^4*(L u)^4) :=
    B4.trans ((one_mul _).symm.le.trans (mul_le_mul_of_nonneg_right sqrtU (by positivity)))
  have rt := mul_le_mul sqrtD lamN2 (sq_nonneg _) (by positivity)
  have cap : Real.log (1/r)≤Real.sqrt u*(C*(L u)^4) := top.trans (by
    change A*(Real.sqrt d*lamN^2+B^4)≤_
    exact (mul_le_mul_of_nonneg_left (add_le_add rt right) ap.le).trans_eq (by dsimp only [C];ring))
  have rtiny := mul_le_mul_of_nonneg_left tiny (Real.sqrt_nonneg u)
  rw [Real.sqrt_eq_rpow,←Real.rpow_add up,show (1/2:ℝ)+1/10=3/5 by norm_num] at rtiny
  rw [←Real.sqrt_eq_rpow] at rtiny
  have rb : Real.exp (-(eta u))≤r := by
    rw [←Real.exp_log rp];apply Real.exp_le_exp.mpr
    rw [Real.log_div one_ne_zero rp.ne',Real.log_one,zero_sub] at cap
    exact neg_le.mp (show -Real.log r≤eta u from cap.trans rtiny)
  have sqrtLower := Real.sqrt_le_sqrt ud
  rw [Real.sqrt_mul ap.le] at sqrtLower
  rw [←Real.sqrt_eq_rpow] at low
  have lo : Real.log u≤Real.sqrt d/A := by
    apply (le_div_iff₀ ap).mpr
    have z := low.trans sqrtLower
    apply (mul_le_mul_iff_right₀ (Real.sqrt_pos.mpr ap)).mp
    linarith only [z,show Real.sqrt A*(Real.log u*A)=A*Real.sqrt A*Real.log u by ring]
  have ru : r≤1/u := by
    have v := lo.trans bot
    rw [Real.log_div one_ne_zero rp.ne',Real.log_one,zero_sub] at v
    apply (Real.log_le_log_iff rp (one_div_pos.mpr up)).mp
    rw [Real.log_div one_ne_zero up.ne',Real.log_one];linarith only [v]
  have mid : A*d≤d*lamN/A := (le_div_iff₀ ap).mpr (by nlinarith only [mul_le_mul_of_nonneg_left la dp.le])
  have uy : u≤Y := (ud.trans mid).trans ylow
  have d2 := pow_le_pow_left₀ dp.le du 2
  rw [pow_one,Real.rpow_two] at size
  have ycap := mul_le_mul (mul_le_mul_of_nonneg_left d2 ap.le) lamax lp.le (by positivity)
  have yu : Y≤u^4 := yhigh.trans (ycap.trans (by
    change A*(A*u)^2*(2*(K*L u))≤_
    calc _ = u^2*((2*A^3*K)*L u) := by ring
         _ ≤ u^2*u^2 := mul_le_mul_of_nonneg_left size (sq_nonneg _)
         _ = _ := by ring))
  have oneB : 1+B≤(1+K)*L u := by linarith only [l1,lu,show (1+K)*L u=L u+K*L u by ring]
  have Bpow := pow_le_pow_left₀ (by linarith only [bz] : 0≤1+B) oneB 4
  rw [mul_pow] at Bpow
  have Jb := jmax.trans (mul_le_mul_of_nonneg_left Bpow (mul_nonneg ap.le (up.le.trans uy)))
  have paid := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans big) (mul_nonneg (up.le.trans uy) (pow_nonneg lz 4))
  exact ⟨uy,yu,rb,ru,Jb.trans (by nlinarith only [paid])⟩

end PhysicalWindowBudget
#print axioms PhysicalWindowBudget.ranges
