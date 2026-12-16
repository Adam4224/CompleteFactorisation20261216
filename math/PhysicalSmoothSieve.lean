module

public import PhysicalSmoothWindow
public import SmoothShortSieve
public import ShortFormula

@[expose] public section

/-! Astra 6.2. The parameter-specific RH theorem supplies every physical
ordinary count in the finite sieve, on the same normalization after division. -/
noncomputable section
namespace PhysicalSmoothSieve
open Real Filter SmoothRatios TiltedPrimeBand TiltedLimits ScalarPopulations SmoothShortSieve SmoothPatternCounts SmoothIntervals
open scoped Classical Topology

theorem segmentFrom (rh : RiemannHypothesis) :
    ∀ᶠ u : ℝ in atTop,∀(e x len a : ℕ),64≤e → 0<x → 0<a →
      let y : ℕ := 2^e
      let Y := Real.log y
      let β := saddle e (Real.log x)
      let r := (len:ℝ)/(x:ℝ)
      let B := r*Ψ y x*(a:ℝ)^(-β)
      u*Y=Real.log x → u≤Y → Y≤u^4 →
      Real.exp (-(eta u))≤r → r≤1/u → Real.log a≤Y*(L u)^5 →
      |((segment y x len a).card:ℝ)-B|≤B*PhysicalSmoothWindow.precision u := by
  filter_upwards [PhysicalSmoothWindow.fromRH rh] with u window
  intro e x len a wide xp ap y Y β r B eq uy yu r0 r1 cut
  have ar : 0<(a:ℝ) := Nat.cast_pos.mpr ap
  have xr : 0<(x:ℝ) := Nat.cast_pos.mpr xp
  have h := (window e r (Real.log a) wide uy yu r0 r1
    ((abs_of_nonneg (Real.log_natCast_nonneg a)).le.trans cut)).2
  change |(Ψ y ((1+r)*Real.exp (u*Y)*Real.exp (-(Real.log a)))-Ψ y (Real.exp (u*Y)*Real.exp (-(Real.log a))))-
    r*Ψ y (Real.exp (u*Y))*Real.exp (-(saddle e (u*Y))*Real.log a)|≤_ at h
  rw [eq,Real.exp_log xr,Real.exp_neg,Real.exp_log ar,←div_eq_mul_inv,←div_eq_mul_inv] at h
  have endp : (1+r)*(x:ℝ)=((x+len:ℕ):ℝ) := by dsimp only [r];push_cast;field_simp [xr.ne']
  have power : Real.exp (-β*Real.log a)=(a:ℝ)^(-β) := by rw [Real.rpow_def_of_pos ar,mul_comm]
  change |(Ψ y ((1+r)*(x:ℝ)/(a:ℝ))-Ψ y ((x:ℝ)/(a:ℝ)))-r*Ψ y x*Real.exp (-β*Real.log a)|≤_ at h
  rw [endp,power,←actualInterval] at h;exact h

theorem numerator (rh : RiemannHypothesis) :
    ∀ᶠ u : ℝ in atTop,∀(e x len h Q s z k : ℕ),64≤e → 0<x → 0<h → 0<Q → s∣Q → s.Coprime h → 0<z →
      let y : ℕ := 2^e
      let Y := Real.log y
      let β := saddle e (Real.log x)
      let r := (len:ℝ)/(x:ℝ)
      let κ := r*Ψ y x*(s:ℝ)^(-β)
      let ε := PhysicalSmoothWindow.precision u
      let E := forbidden y h Q s
      let S := E.filter (·≤z)
      smooth y Q → u*Y=Real.log x → u≤Y → Y≤u^4 →
      Real.exp (-(eta u))≤r → r≤1/u → Real.log (s*(max (z^k) y))≤Y*(L u)^5 →
      |((SmoothPatternCounts.numerator y x len h Q s).card:ℝ)-κ*SmoothSieveTransfer.signed E β|≤κ*rawError S (E\S) β ε k := by
  filter_upwards [segmentFrom rh,TiltedPhysicalBand.parameters] with u piece par
  intro e x len h Q s z k wide xp hp qp sq cs zp y Y β r κ ε E S smoothQ eq uy yu r0 r1 cut
  obtain ⟨ul,l1,slow⟩ := par
  have sp := Nat.pos_of_dvd_of_pos sq qp
  have b := TiltedPhysicalPrefix.saddleAt e wide ul slow uy
  change 3/4≤saddle e (u*Y) ∧ _ at b
  rw [eq] at b
  have bp : 0<β := lt_of_lt_of_le (by norm_num : (0:ℝ)<3/4) b.1
  have εz : 0≤ε := by
    dsimp only [ε,PhysicalSmoothWindow.precision,PhysicalSmoothWindow.constant,TiltedCentralScale.errorConst,TiltedCentralScale.k4]
    have := TiltedMoments.constantNonneg 3;positivity
  have κz : 0≤κ := mul_nonneg (mul_nonneg ((Real.exp_pos _).le.trans r0) (Nat.cast_nonneg _)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  apply numeratorShort y x len h Q s z k κ ε β hp qp sq cs smoothQ zp bp κz εz
  intro d dp cap
  have sd := Nat.mul_pos sp dp
  have size := (Real.log_le_log (Nat.cast_pos.mpr sd) (by exact_mod_cast Nat.mul_le_mul_left s cap)).trans cut
  have source := piece e x len (s*d) wide xp sd eq uy yu r0 r1 size
  have mulpow : ((s*d:ℕ):ℝ)^(-β)=(s:ℝ)^(-β)*(d:ℝ)^(-β) := by
    rw [Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  change |((segment y x len (s*d)).card:ℝ)-r*Ψ y x*((s*d:ℕ):ℝ)^(-β)|≤_ at source
  rw [mulpow,←mul_assoc] at source
  apply source.trans_eq
  dsimp only [κ,ε];ring

end PhysicalSmoothSieve
#print axioms PhysicalSmoothSieve.segmentFrom
#print axioms PhysicalSmoothSieve.numerator
