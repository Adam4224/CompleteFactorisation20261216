module

public import PrintedPhaseOrder
public import PhysicalRectangleBudget

@[expose] public section

/-! Astra 6.2. The signed phase error with its full determinant period.
Both the Dirichlet character discrepancy and the sieve denominator
are charged in the normalization of the original physical test. -/
noncomputable section
namespace SignedPhaseNumeric
open Real PhysicalSignedPhase PhysicalPhaseBudget PhysicalProgressionMargin PositiveRetainedRectangle
open SignedCellTransport

theorem discrepancyPrice {k h K e : ℕ} {w : Window k} (c : Cell w h K e) (C : ℝ) (cz : 0≤C) :
    discrepancy (PhysicalPointTest.test c.ask) C w.period c.x w.len*((w.period:ℝ)/w.len)≤2*C*exp (-c.debt) := by
  let o := PhysicalPointTest.test c.ask
  have lr : 0<(w.len:ℝ) := Nat.cast_pos.mpr ((Nat.mul_pos (by decide : 0<2) w.pp).trans_le w.wide)
  have mr : 0<(w.period:ℝ) := Nat.cast_pos.mpr w.pp
  have xr : 0<((c.x+w.len:ℕ):ℝ) := Nat.cast_pos.mpr (by have := c.positive;omega)
  have tr := zero_lt_one.trans_le c.angleOne
  have pr : 0<(parent o:ℝ) := Nat.cast_pos.mpr (parentPos o)
  have margin := c.saving
  rw [log_mul mr.ne' tr.ne'] at margin
  have a := log_le_log xr c.endpoint
  have expo : log (w.period:ℝ)/32+17*log ((c.x+w.len:ℕ):ℝ)/32+15*log (parent o:ℝ)/32+
       log (w.period:ℝ)-log (w.len:ℝ) ≤ -c.debt := by
    dsimp only [o] at *
    linarith only [a,margin,c.length,log_nonneg c.angleOne]
  apply le_trans _ (mul_le_mul_of_nonneg_left (exp_le_exp.mpr expo) (by linarith only [cz] : (0:ℝ)≤2*C))
  apply le_of_eq
  change discrepancy o C _ _ _*_ = _
  rw [discrepancy,surcharge,SmoothPrefixTransfer.loss,show (1/2+1/32:ℝ)=17/32 by norm_num,
      Real.rpow_def_of_pos mr,Real.rpow_def_of_pos xr,Real.rpow_def_of_pos pr,
      exp_sub,exp_add,exp_add,exp_add,exp_log mr,exp_log lr]
  ring_nf

theorem errorPrice {k h K e : ℕ} {w : Window k} (s : Cell w h K e) {C M c ε t : ℝ}
    (cz : 0≤C) (mz : 0≤M) (cp : 0≤c) (tz : 0≤t) (t1 : t≤1) (ez : 0≤ε) (es : ε≤t/2)
    (mesh : (w.period:ℝ)/w.len≤t) (debt : exp (-s.debt)≤c*t) :
    0≤price (PhysicalPointTest.test s.ask) C M c ε w.period s.x w.len ∧
    price (PhysicalPointTest.test s.ask) C M c ε w.period s.x w.len≤(4*C*c+4*M+4*c)*t := by
  let o := PhysicalPointTest.test s.ask
  have u := discrepancyPrice s C cz
  have lpos : 0<(w.len:ℝ) := Nat.cast_pos.mpr ((Nat.mul_pos (by decide : 0<2) w.pp).trans_le w.wide)
  have mpos : 0<(w.period:ℝ) := Nat.cast_pos.mpr w.pp
  have ep : 0<1-ε := by linarith only [es,t1]
  have qz : 0≤o.surcharge := by rw [surcharge];positivity
  have st : 0≤discrepancy o C w.period s.x w.len := by dsimp only [discrepancy];positivity
  have theta : 2*ε/(1-ε)≤2*t := (div_le_iff₀ ep).mpr (by
    nlinarith only [es,mul_le_mul_of_nonneg_left (es.trans (div_le_div_of_nonneg_right t1 (by norm_num : (0:ℝ)≤2))) tz])
  have tbound := mul_le_mul_of_nonneg_right theta (by linarith only [cp] : 0≤2*c)
  have endb := mul_le_mul_of_nonneg_left debt (by linarith only [cz] : (0:ℝ)≤2*C)
  have ud := u.trans endb
  have meshb := mul_le_mul_of_nonneg_left mesh mz
  change 0≤price o C M c ε w.period s.x w.len ∧ _
  constructor
  · unfold price;positivity
  · have id : (discrepancy o C w.period s.x w.len+2*M)/((w.len:ℝ)/w.period/2)
        = 2*(discrepancy o C w.period s.x w.len*((w.period:ℝ)/w.len))+4*(M*((w.period:ℝ)/w.len)) := by
      field_simp [lpos.ne',mpos.ne'] <;> ring
    change (discrepancy o C w.period s.x w.len+2*M)/((w.len:ℝ)/w.period/2)+(2*ε/(1-ε))*(2*c)≤_
    rw [id]
    change discrepancy o _ _ _ _*_≤_ at ud
    nlinarith only [ud,meshb,tbound]

end SignedPhaseNumeric
#print axioms SignedPhaseNumeric.discrepancyPrice
#print axioms SignedPhaseNumeric.errorPrice
