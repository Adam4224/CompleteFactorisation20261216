module

public import PrintedDeterminantEnergy

@[expose] public section

/-! Astra 6.2. Exponentially accurate sieve denominator on every
compatible phase, also when the coefficient period contains the
determinant. All size assumptions are stated on the order and the
logarithmic physical width. -/
noncomputable section
namespace PhasePatternBudget
open Real

theorem prices (z k m U len : ℕ) (τ A r : ℝ)
    (kp : 0<k) (mp : 0<m) (Up : 0<U) (lp : 0<len)
    (C1 : 1≤UniformPattern.cap τ A)
    (order : exp 1*log (UniformPattern.cap τ A)≤(k:ℝ)*exp (-1))
    (pay : r+log (16*UniformPattern.cap τ A)≤(k:ℝ))
    (width : r+log (16*UniformPattern.cap τ A)+((k:ℝ)+1)*log (1+(z:ℝ))+log (U:ℝ)
      ≤log ((len:ℝ)/m)) :
    let C := UniformPattern.cap τ A
    let e := UniformPattern.error z k m U len τ A
    let b := (1+(z:ℝ))^(k+1)*((m:ℝ)*U/len)
    b≤exp (-r)/(16*C) ∧ e≤3*exp (-r)/16 ∧ 2*(e+(m:ℝ)/len)≤exp (-r)/2 := by
  intro C e b
  have Cp : 0<C := zero_lt_one.trans_le C1
  have C16 : 0<16*C := mul_pos (by norm_num) Cp
  have cr : 0≤log C := log_nonneg C1
  have mr : 0<(m:ℝ) := Nat.cast_pos.mpr mp
  have ur : 0<(U:ℝ) := Nat.cast_pos.mpr Up
  have lr : 0<(len:ℝ) := Nat.cast_pos.mpr lp
  have base : 0<1+(z:ℝ) := by positivity
  have bp : 0<b := mul_pos (pow_pos base _) (div_pos (mul_pos mr ur) lr)
  have ep := exp_pos (-r)
  have bnd : b≤exp (-r)/(16*C) := by
    apply (log_le_log_iff bp (div_pos ep C16)).mp
    change log ((1+(z:ℝ))^(k+1)*((m:ℝ)*U/len))≤_
    rw [log_mul (pow_pos base _).ne' (div_pos (mul_pos mr ur) lr).ne',log_pow,
      log_div (mul_pos mr ur).ne' lr.ne',log_mul mr.ne' ur.ne',log_div ep.ne' C16.ne',log_exp]
    rw [log_div lr.ne' mr.ne'] at width
    push_cast
    change r+log (16*C)+((k:ℝ)+1)*log (1+(z:ℝ))+log (U:ℝ)≤_ at width
    linarith only [width]
  have fac := PhysicalSieveRates.exponential k kp cr (b:=1) order
  rw [mul_one] at fac
  have fk : exp (-(k:ℝ))≤exp (-r)/(16*C) := by
    rw [←exp_log C16,←exp_sub]
    apply exp_le_exp.mpr
    change r+log (16*C)≤_ at pay
    linarith only [pay]
  have fpaid := fac.trans fk
  have tmp : e≤(3*(exp (-r)/(16*C)))*C := by
    apply mul_le_mul_of_nonneg_right _ Cp.le
    change 2*(log C)^k/(k.factorial:ℝ)+b≤_
    rw [mul_div_assoc]
    linarith only [bnd,fpaid]
  have ecost : e≤3*exp (-r)/16 := by
    apply tmp.trans_eq
    field_simp [Cp.ne']
  have u1 : (1:ℝ)≤U := by exact_mod_cast Up
  have b1 := one_le_pow₀ (n := (k+1)) (le_add_of_nonneg_right (Nat.cast_nonneg z) : (1:ℝ)≤1+z)
  have ml := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left u1 mr.le) lr.le
  rw [mul_one] at ml
  have bpos := mul_le_mul_of_nonneg_right b1 (div_nonneg (mul_nonneg mr.le ur.le) lr.le)
  rw [one_mul] at bpos
  have Cg : (16:ℝ)≤16*C := by linarith only [C1]
  have ratio := div_le_div_of_nonneg_left ep.le (by norm_num : (0:ℝ)<16) Cg
  have mesh := ml.trans (bpos.trans (bnd.trans ratio))
  exact ⟨bnd,ecost,by linarith only [ecost,mesh]⟩

end PhasePatternBudget
#print axioms PhasePatternBudget.prices
