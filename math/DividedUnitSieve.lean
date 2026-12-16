module

public import DividedUnitContent
public import PhysicalSmoothProjection

@[expose] public section

/-! Astra 6.2. Root-conditioned counts after both exact divisions. The
ordinary case takes p=1. A marked parent uses its own physical saddle
at x/p. The auxiliary integer a is the remaining obligatory divisor. -/
noncomputable section
namespace DividedUnitSieve
open Finset Filter Real SmoothRatios TiltedPrimeBand TiltedLimits
open ScalarPopulations SmoothIntervals SmoothPatternCounts SmoothShortSieve
open PhysicalSmoothProjection ContentProjection
open scoped Classical BigOperators Topology

def count (y x len p a h : ℕ) :=
  ((cell (x/(p*a)) (MarkedSaddle.width x len (p*a)) h).filter (smooth y)).card

theorem fromRH (rh : RiemannHypothesis) :
    ∀ᶠ u : ℝ in atTop,∀(e x len p a h z b : ℕ) (γ B : ℝ),64≤e → 0<x →
      0<p → 0<a → 0<h → 0<z → 0<γ → γ≤1/2 → γ*log (2*(z:ℝ))≤B →
      let y : ℕ := 2^e
      let Y := log y
      let X := (x:ℝ)/p
      let r := (len:ℝ)/x
      let β := saddle e (log X)
      let ε := PhysicalSmoothWindow.precision u
      let M := (len:ℝ)*(density y X/p)*(a:ℝ)^(-β)*
        SmoothSieveTransfer.signed (SaddleFormula.smallUnit h y) β
      u*Y=log X → u≤Y → Y≤u^4 → exp (-(eta u))≤r → r≤1/u →
      log ((a*max (z^b) y:ℕ):ℝ)≤Y*(L u)^5 → -β≤ -1+γ →
      |(count y x len p a h:ℝ)-M|≤M*ShortFormula.error h z b β ε γ B := by
  filter_upwards [parentSegment rh,eventually_ge_atTop (1:ℝ)] with u sample ul
  intro e x len p a h z b γ B wide xp pp ap hp zp gp gs sc y Y X r β ε M eq uy yu r0 r1 cut tilt
  let κ := (len:ℝ)*(density y X/p)*(a:ℝ)^(-β)
  let xx := x/(p*a)
  let ll := MarkedSaddle.width x len (p*a)
  have ez : 0≤ε := nonnegPrecision (zero_lt_one.trans_le ul)
  have bp : 0<β := by linarith only [gs,tilt]
  have den : 0≤density y X := div_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have kz : 0≤κ := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (div_nonneg den (Nat.cast_nonneg _))) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have sm (w : ℕ) : smooth w 1 := Nat.mem_smoothNumbers'.mpr (fun q pr dv => (pr.ne_one (Nat.eq_one_of_dvd_one dv)).elim)
  have est := numeratorShort y xx ll h 1 1 z b κ ε β hp (by decide) dvd_rfl (Nat.coprime_one_left _) (sm y) zp bp kz ez
  have per (d : ℕ) (dp : 0<d) (dc : d≤max (z^b) y) :
      |((segment y xx ll (1*d)).card:ℝ)-κ*(d:ℝ)^(-β)|≤κ*ε*(d:ℝ)^(-β) := by
    have ad := Nat.mul_pos ap dp
    have size := (Real.log_le_log (Nat.cast_pos.mpr ad) (by exact_mod_cast Nat.mul_le_mul_left a dc)).trans cut
    have src := sample e x len p (a*d) wide xp pp ad eq uy yu r0 r1 size
    change |((segment y x len (p*(a*d))).card:ℝ)-(len:ℝ)*(density y X/p)*((a*d:ℕ):ℝ)^(-β)|≤_ at src
    rw [Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg d),←mul_assoc ((len:ℝ)*(density y X/p))] at src
    rw [one_mul,show segment y xx ll d=segment y x len (p*(a*d)) by
      dsimp only [xx,ll];rw [MarkedSaddle.dividedSegment,Nat.mul_assoc]]
    exact src.trans_eq (by dsimp only [κ,ε];ring)
  specialize est per
  have bd := ShortFormula.bounded y h 1 1 z b β ε γ B hp zp dvd_rfl (sm z) ez gp gs sc tilt
  have main := est.trans (mul_le_mul_of_nonneg_left bd kz)
  have sets : numerator y xx ll h 1 1 = (cell xx ll h).filter (smooth y) := by
    ext j; simp [numerator]
  have obs : forbidden y h 1 1=SaddleFormula.smallUnit h y := by
    simp [forbidden,SaddleFormula.smallUnit]
  rw [sets,obs] at main
  simpa only [count,xx,ll,M,κ,mul_assoc] using main

theorem unitLower (x len h : ℕ) (hp : 0<h) (wide : 2*h≤len) :
    ((len:ℝ)/2)*((h.totient:ℝ)/h) ≤ (cell x len h).card := by
  have h1 := (CellPeriods.unitFrequency x len h hp).1
  have h2 := Nat.mul_le_mul_right h.totient wide
  have num : len*h.totient ≤ 2*(h*(cell x len h).card) := by
    nlinarith only [h1,h2,show (2*h)*h.totient=2*(h*h.totient) by ring]
  have hr : 0<(h:ℝ) := Nat.cast_pos.mpr hp
  rw [←mul_div_assoc]
  apply (div_le_iff₀ hr).mpr
  have cast : (len:ℝ)*h.totient≤2*((h:ℝ)*(cell x len h).card) := by exact_mod_cast num
  linarith only [cast, show ((len:ℝ)/2)*h.totient=(len*h.totient)/2 by ring,
    mul_comm (h:ℝ) ((cell x len h).card:ℝ)]

end DividedUnitSieve
#print axioms DividedUnitSieve.fromRH
#print axioms DividedUnitSieve.unitLower
