module

public import SaddleProducts

@[expose] public section

/-! Astra 6.2. The quantitative ratio of the physical smooth numerator
and its physical prime-power denominator. All prime factors of the unit
modulus and every saturated score prime are kept distinct. -/
namespace SaddleFormula
open Finset ContentProjection ScalarPopulations SmoothIntervals SmoothPatternCounts SmoothSieveTransfer
open SaddleProducts DeterminantExceptions ProgressionSieve
open scoped BigOperators Classical

def smallUnit (h y : ℕ) := h.primeFactors.filter (·≤y)
noncomputable def corrected (ρ β : ℝ) (h y : ℕ) :=
  ρ*signed (smallUnit h y) β/((h.totient:ℝ)/h)
noncomputable def shape (ρ β : ℝ) (h y Q s : ℕ) :=
  corrected ρ β h y*(s:ℝ)^(1-β)*signed (Q/s).primeFactors β/density (Q/s).primeFactors

theorem primes (y h Q s p : ℕ) (he : p∈forbidden y h Q s) : p.Prime := by
  rcases mem_union.mp he with a|b
  · exact Nat.prime_of_mem_primeFactors (mem_filter.mp a).1
  · exact Nat.prime_of_mem_primeFactors b

theorem signedPos (E : Finset ℕ) (pr : ∀p∈E,p.Prime) {β : ℝ} (bp : 0<β) : 0<signed E β :=
  prod_pos fun p hp => SmoothEuler.localPositive (pr p hp) (neg_lt_zero.mpr bp)

theorem factorShape (ρ β : ℝ) (h y Q s len : ℕ) (hp : 0<h) (qp : 0<Q) (sq : s∣Q)
    (cop : h.Coprime Q) :
    (len:ℝ)*ρ*(s:ℝ)^(-β)*signed (forbidden y h Q s) β =
      (((h.totient:ℝ)*len/h)*UnitCellPattern.probability Q s)*shape ρ β h y Q s := by
  have sp : 0<(s:ℝ) := by exact_mod_cast Nat.pos_of_dvd_of_pos sq qp
  have hp' : (h:ℝ)≠0 := by exact_mod_cast hp.ne'
  have ph : (h.totient:ℝ)≠0 := by exact_mod_cast (Nat.totient_pos.mpr hp).ne'
  have den := PatternFrequency.densityPositive (Q/s).primeFactors fun p ph => Nat.prime_of_mem_primeFactors ph
  have dis : Disjoint (smallUnit h y) (Q/s).primeFactors := by
    apply disjoint_left.mpr
    intro p p1 p2
    have pp := Nat.prime_of_mem_primeFactors p2
    have d1 := Nat.dvd_of_mem_primeFactors (mem_filter.mp p1).1
    have d2 := (Nat.dvd_of_mem_primeFactors p2).trans (Nat.div_dvd_of_dvd sq)
    exact (pp.coprime_iff_not_dvd.mp (Nat.Coprime.coprime_dvd_left d1 cop)) d2
  have bound : signed (forbidden y h Q s) β=signed (smallUnit h y) β*signed (Q/s).primeFactors β := prod_union dis
  dsimp only [UnitCellPattern.probability,shape,corrected]
  rw [bound,sub_eq_add_neg,Real.rpow_add sp,Real.rpow_one]
  field_simp [sp.ne',hp',ph,den.ne'] <;> ring

theorem envelopeRelative (y h Q s z cut : ℕ) (κ ε B β τ γ L : ℝ)
    (hp : 0<h) (zp : 0<z) (sq : s∣Q) (qs : smooth z Q)
    (kz : 0≤κ) (ez : 0≤ε) (bz : 0≤B) (tz : 0≤τ) (gp : 0<γ)
    (gs : γ≤1/2) (sc : γ*Real.log (2*(z:ℝ))≤L) (ex : -β+τ≤ -1+γ) :
    let E := forbidden y h Q s
    let G := global h z γ L
    envelope E κ ε B β τ cut ≤ (κ*signed E β)*(G^2*(ε+(B+1)*(cut:ℝ)^(-τ))) := by
  intro E G
  have pr (p) (ph : p∈E) := primes y h Q s p ph
  have sn := signedPos E pr (by linarith : 0<β)
  have upper := allFactors y h Q s z hp zp sq qs gp gs sc
  have one {r : ℝ} (le : r≤ -1+γ) : positive E r≤G :=
    ((positiveToReciprocal E pr (by linarith : r<0)).trans
      (reciprocalMonotone E pr le (by linarith))).trans upper
  have invEq : (signed E β)⁻¹=reciprocal E (-β) := by simp only [signed,reciprocal,prod_inv_distrib]
  have invb : (signed E β)⁻¹≤G := invEq ▸ ((reciprocalMonotone E pr (by linarith : -β≤ -1+γ) (by linarith)).trans upper)
  have gz := (inv_pos.mpr sn).le.trans invb
  have paid : 1≤G*signed E β := by
    have m := mul_le_mul_of_nonneg_right invb sn.le
    rwa [inv_mul_cancel₀ sn.ne'] at m
  let tilt := (cut:ℝ)^(-τ)
  have tp : 0≤tilt := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have b := mul_le_mul_of_nonneg_left (one (by linarith : -β≤ -1+γ)) (mul_nonneg kz ez)
  have c := mul_le_mul_of_nonneg_left (one ex) (mul_nonneg (mul_nonneg kz (show 0≤B+1 by linarith)) tp)
  let total := κ*(ε+(B+1)*tilt)*G
  have tz' : 0≤total := mul_nonneg (mul_nonneg kz (add_nonneg ez (mul_nonneg (by linarith) tp))) gz
  have mt := mul_le_mul_of_nonneg_left paid tz'
  change κ*ε*positive E (-β)+κ*(B+1)*tilt*positive E (-β+τ)≤_
  dsimp only [total] at mt
  change _ ≤ κ*signed E β*(G^2*(ε+(B+1)*tilt))
  nlinarith only [b,c,mt]

theorem quotientError (A C D M ε η : ℝ) (dp : 0<D) (mz : 0≤M) (ez : 0≤ε)
    (hz : 0≤η) (small : η≤1/2) (num : |A-D*M|≤D*M*ε) (den : |C-D|≤D*η) :
    |A/C-M|≤2*(ε+η)*M := by
  obtain ⟨e,cp⟩ := PhaseProxy.centered dp mz ez hz small num den
  rw [show A/C-M=(A-C*M)/C by field_simp [cp.ne'],abs_div,abs_of_pos cp,div_le_iff₀ cp]
  exact e.trans_eq (mul_comm _ _)

theorem conditionalMean (y x len h Q s : ℕ) :
    mean (cell x len h) (fun n => n.gcd Q) (ordinary y) s =
      ((numerator y x len h Q s).card:ℝ) / (((cell x len h).filter (fun n => n.gcd Q=s)).card:ℝ) := by
  unfold mean ordinary
  rw [ContentProjection.sumInd,one_mul]
  rfl


/-- Conditional expectation on a score fibre commutes with retention at U. -/
theorem retained (x len h Q U s : ℕ) (f : ℕ → ℝ) :
    mean (cell x len h) (fun n => n.gcd Q) (fun n => if n.gcd Q≤U then f n else 0) s =
      if s≤U then mean (cell x len h) (fun n => n.gcd Q) f s else 0 := by
  classical
  unfold mean
  let F := (cell x len h).filter (fun n => n.gcd Q=s)
  by_cases yes : s≤U
  · rw [if_pos yes]
    congr 1
    exact sum_congr rfl (fun n hn => if_pos ((mem_filter.mp hn).2.le.trans yes))
  · rw [if_neg yes]
    have empty : (∑ n∈F,if n.gcd Q≤U then f n else 0)=0 :=
      sum_eq_zero (fun n hn => if_neg (fun e => yes ((mem_filter.mp hn).2.ge.trans e)))
    rw [empty,zero_div]

theorem scoreQuotient (y x len z h s U k : ℕ) (ρ β η γ L A : ℝ)
    (hp : 0<h) (lp : 0<len) (sq : s∣modulus z h) (su : s≤U)
    (rz : 0≤ρ) (bp : 0<β) (nn : 0≤η) (gp : 0<γ) (gs : γ≤1/2) (sc : γ*Real.log (2*(z:ℝ))≤L) :
    let Q := modulus z h
    let E := forbidden y h Q s
    let κ := (len:ℝ)*ρ*(s:ℝ)^(-β)
    let δ := UniformPattern.error z k h U len γ L
    |A-κ*signed E β|≤κ*signed E β*η → δ≤1/2 →
    |A/(((cell x len h).filter (fun n => n.gcd Q=s)).card:ℝ)-shape ρ β h y Q s|≤
      2*(η+δ)*shape ρ β h y Q s := by
  intro Q E κ δ num small
  have qp : 0<Q := modulusPos z h
  have sp := Nat.pos_of_dvd_of_pos sq qp
  have sp' : 0<(s:ℝ) := by exact_mod_cast sp
  have cop : h.Coprime Q := modulusCoprime z h
  have kp : 0≤κ := mul_nonneg (mul_nonneg (Nat.cast_nonneg len) rz) (Real.rpow_nonneg sp'.le _)
  let D := (h.totient:ℝ)*len/h*UnitCellPattern.probability Q s
  let M := shape ρ β h y Q s
  have pd := PatternFrequency.densityPositive (Q/s).primeFactors fun _ ph => Nat.prime_of_mem_primeFactors ph
  have dp : 0<D := by
    dsimp only [D,UnitCellPattern.probability]
    exact mul_pos (div_pos (mul_pos (by exact_mod_cast Nat.totient_pos.mpr hp) (by exact_mod_cast lp))
      (by exact_mod_cast hp)) (mul_pos (div_pos zero_lt_one sp') pd)
  have shapeId : κ*signed E β=D*M := factorShape ρ β h y Q s len hp qp sq cop
  have ps := signedPos E (primes y h Q s) bp
  have mz : 0≤M := nonneg_of_mul_nonneg_right (shapeId ▸ mul_nonneg kp ps.le) dp
  rw [shapeId] at num
  have den := UnitCellPattern.rawDenominator x len h z s U k hp lp sq su gp gs sc
  have ep : 0≤δ := by
    have b := UniformPattern.costs z ∅ (empty_subset _) gp gs sc
    have logp : 0≤Real.log (UniformPattern.cap γ L) := by simpa only [sum_empty] using b.2.1
    have capz : 0≤UniformPattern.cap γ L := by dsimp [UniformPattern.cap]; positivity
    dsimp only [δ,UniformPattern.error]; positivity
  exact quotientError _ _ D M η δ dp mz nn ep small num den

set_option maxHeartbeats 700000 in
/-- The numerator may use a divided interval and a different reference
density. The physical denominator stays on the original interval. -/
theorem dividedRatio (y x len xn ln z h s U cut k : ℕ) (ρ β ε B τ γ L : ℝ)
    (hp : 0<h) (zp : 0<z) (lp : 0<len) (cp : 0<cut) (zy : z≤y)
    (sq : s∣modulus z h) (su : s≤U) (rz : 0≤ρ) (ez : 0≤ε) (bz : 0≤B)
    (tp : 0<τ) (gp : 0<γ) (gs : γ≤1/2) (sc : γ*Real.log (2*(z:ℝ))≤L) (ex : -β+τ≤ -1+γ) :
    let Q := modulus z h
    let E := forbidden y h Q s
    let κ := (len:ℝ)*ρ*(s:ℝ)^(-β)
    let raw (v : Finset ℕ) := ((segment y xn ln (s*divisor v)).card:ℝ)
    let w (v : Finset ℕ) := ((divisor v:ℕ):ℝ)^(-β)
    let δ := UniformPattern.error z k h U len γ L
    let η := (global h z γ L)^2*(ε+(B+1)*(cut:ℝ)^(-τ))
    (∀ v∈E.powerset, divisor v≤cut → |raw v-κ*w v|≤κ*ε*w v) →
    (∀ v∈E.powerset, cut<divisor v → raw v≤B*κ*w v) →
    δ≤1/2 →
    |((numerator y xn ln h Q s).card:ℝ)/(((cell x len h).filter (fun n => n.gcd Q=s)).card:ℝ) - shape ρ β h y Q s| ≤
      2*(η+δ)*shape ρ β h y Q s := by
  intro Q E κ raw w δ η short upper small
  have qp : 0<Q := modulusPos z h
  have sp := Nat.pos_of_dvd_of_pos sq qp
  have sp' : 0<(s:ℝ) := by exact_mod_cast sp
  have cop : h.Coprime Q := modulusCoprime z h
  have cs := (Nat.Coprime.coprime_dvd_right sq cop).symm
  have qs : smooth y Q := Nat.mem_smoothNumbers'.mpr fun p pp dv =>
    (Nat.mem_smoothNumbers'.mp (modulusSmooth z h) p pp dv).trans_le (Nat.succ_le_succ zy)
  have kp : 0≤κ := mul_nonneg (mul_nonneg (Nat.cast_nonneg len) rz) (Real.rpow_nonneg sp'.le _)
  have ratio := numeratorError y xn ln h Q s cut κ ε B β τ hp qp sq cs qs cp tp kp ez bz short upper
  have use := envelopeRelative y h Q s z cut κ ε B β τ γ L hp zp sq (modulusSmooth z h) kp ez bz tp.le gp gs sc ex
  have num := ratio.trans use
  change |((numerator y xn ln h Q s).card:ℝ)-κ*signed E β|≤κ*signed E β*η at num
  have qz : 0≤η := mul_nonneg (sq_nonneg _) (add_nonneg ez
    (mul_nonneg (add_nonneg bz zero_le_one) (Real.rpow_nonneg (Nat.cast_nonneg cut) (-τ))))
  have bp : 0<β := by linarith only [tp,gs,ex]
  exact scoreQuotient y x len z h s U k ρ β η γ L _ hp lp sq su rz bp qz gp gs sc num small


set_option maxHeartbeats 700000 in
/-- Equation (5) for the ordinary test. The two inputs are estimates for
unconditional ordinary smooth counts on *actual divided intervals*. Neither
a conditional density nor a transfer or moment statement is assumed. -/
theorem ordinaryRatio (y x len z h s U cut k : ℕ) (ρ β ε B τ γ L : ℝ)
    (hp : 0<h) (zp : 0<z) (lp : 0<len) (cp : 0<cut) (zy : z≤y)
    (sq : s∣modulus z h) (su : s≤U) (rz : 0≤ρ) (ez : 0≤ε) (bz : 0≤B)
    (tp : 0<τ) (gp : 0<γ) (gs : γ≤1/2) (sc : γ*Real.log (2*(z:ℝ))≤L) (ex : -β+τ≤ -1+γ) :
    let Q := modulus z h
    let E := forbidden y h Q s
    let κ := (len:ℝ)*ρ*(s:ℝ)^(-β)
    let raw (v : Finset ℕ) := ((segment y x len (s*divisor v)).card:ℝ)
    let w (v : Finset ℕ) := ((divisor v:ℕ):ℝ)^(-β)
    let δ := UniformPattern.error z k h U len γ L
    let η := (global h z γ L)^2*(ε+(B+1)*(cut:ℝ)^(-τ))
    (∀ v∈E.powerset, divisor v≤cut → |raw v-κ*w v|≤κ*ε*w v) →
    (∀ v∈E.powerset, cut<divisor v → raw v≤B*κ*w v) →
    δ≤1/2 →
    |mean (cell x len h) (fun n => n.gcd Q) (ordinary y) s - shape ρ β h y Q s| ≤
      2*(η+δ)*shape ρ β h y Q s := by
  intro Q E κ raw w δ η short upper small
  rw [conditionalMean]
  exact dividedRatio y x len x len z h s U cut k ρ β ε B τ γ L hp zp lp cp zy sq su rz ez bz
    tp gp gs sc ex short upper small

end SaddleFormula
#print axioms SaddleFormula.factorShape
#print axioms SaddleFormula.envelopeRelative
#print axioms SaddleFormula.quotientError
#print axioms SaddleFormula.scoreQuotient
#print axioms SaddleFormula.dividedRatio
#print axioms SaddleFormula.ordinaryRatio
