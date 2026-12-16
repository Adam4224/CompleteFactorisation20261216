module

public import DividedMarkedCount
public import UnitTailBound

@[expose] public section

/-! Astra 6.2. Positive scalar estimates on the original finite integer
cell conditional on the full determinant content. Each parent uses its
own prefix density. Constants are independent of the unit modulus. -/
noncomputable section
namespace FixedContentCharge
open Finset Filter Real SmoothRatios SmoothIntervals ScalarPopulations
open TiltedPrimeBand TiltedLimits PhysicalSmoothProjection ContentProjection
open CellPeriods DividedUnitContent DividedMarkedCount
open scoped BigOperators Classical Topology
theorem ordinaryCard (x len h K t y : ℕ) (kp : 0<K) (ht : t∣K) (hk : h.Coprime K) :
    ((fibre x len h K t).filter (smooth y)).card≤
      DividedUnitSieve.count y x len 1 t (cofactorModulus h K t) := by
  rw [fibreImage _ _ _ _ _ kp ht hk]
  have sub : ((unitCell x len h K t).image (t*·)).filter (smooth y)⊆
      ((unitCell x len h K t).filter (smooth y)).image (t*·) := by
    intro n hn
    obtain ⟨inIm,sm⟩ := mem_filter.mp hn
    obtain ⟨j,mem,eq⟩ := mem_image.mp inIm
    exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem,Nat.mem_smoothNumbers_of_dvd sm
      (eq ▸ dvd_mul_left j t)⟩,eq⟩
  simpa only [DividedUnitSieve.count,one_mul,unitCell] using (card_le_card sub).trans card_image_le

private theorem normalize {D F C B V T : ℝ} (tz : 0≤T) (fp : 0≤F)
    (num : C≤4*B*D) (den : V*D≤2*T*F) (x : ℝ) (xz : 0≤x) (scale : B=V*x) :
    C/F≤8*T*x := by
  rcases fp.eq_or_lt with z|pos
  · rw [←z,div_zero];positivity
  · apply (div_le_iff₀ pos).mpr
    calc C≤4*B*D := num
         _=4*x*(V*D) := by rw [scale];ring
         _≤4*x*(2*T*F) := mul_le_mul_of_nonneg_left den (by positivity)
         _=_ := by ring

theorem charged (rh : RiemannHypothesis) :
    ∀ᶠ u : ℝ in atTop,∀(e x len h K t p a z b : ℕ) (γ A : ℝ),64≤e → 0<x →
      0<h → 0<K → t∣K → h.Coprime K → 2*(h*K)≤len → 0<p → 0<a → 0<z →
      0<γ → γ≤1/2 → γ*log (2*(z:ℝ))≤A →
      let m := cofactorModulus h K t
      let y : ℕ := 2^e
      let Y := log y
      let X := (x:ℝ)/p
      let r := (len:ℝ)/x
      let β := saddle e (log X)
      let ε := PhysicalSmoothWindow.precision u
      u*Y=log X → u≤Y → Y≤u^4 → exp (-(eta u))≤r → r≤1/u →
      log ((a*max (z^b) y:ℕ):ℝ)≤Y*(L u)^5 → -β≤ -1+γ → β≤1 →
      (m.size:ℝ)/(y:ℝ)≤1/2 → ShortFormula.error m z b β ε γ A≤1 →
      ((DividedUnitSieve.count y x len p a m:ℝ)/(fibre x len h K t).card)≤
        8*(t:ℝ)*((density y X/p)*(a:ℝ)^(-β)) := by
  filter_upwards [DividedUnitSieve.fromRH rh] with u sample
  intro e x len h K t p a z b γ A wide xp hp kp ht hk w pp ap zp gp gs sc m y Y X r β ε eq uy yu r0 r1 cut tilt bo size small
  have tp := Nat.pos_of_dvd_of_pos ht kp
  have mp : 0<m := Nat.mul_pos hp (Nat.div_pos (Nat.le_of_dvd kp ht) tp)
  have bp : 0<β := by linarith only [gs,tilt]
  have sign := SaddleFormula.signedPos (SaddleFormula.smallUnit m y)
    (fun q sqm => Nat.prime_of_mem_primeFactors (mem_filter.mp sqm).1) bp
  have normz : 0≤density y X := div_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have nz : 0≤((density y X/p)*(a:ℝ)^(-β)) := mul_nonneg (div_nonneg normz (Nat.cast_nonneg _)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  let B := (len:ℝ)*((density y X/p)*(a:ℝ)^(-β))
  have bz : 0≤B := mul_nonneg (Nat.cast_nonneg _) nz
  let S := SmoothSieveTransfer.signed (SaddleFormula.smallUnit m y) β
  have eqB : (len:ℝ)*(density y X/p)*(a:ℝ)^(-β)=B := mul_assoc _ _ _
  have prec := sample e x len p a m z b γ A wide xp pp ap mp zp gp gs sc eq uy yu r0 r1 cut tilt
  change |(DividedUnitSieve.count y x len p a m:ℝ)-(len:ℝ)*(density y X/p)*(a:ℝ)^(-β)*S|≤_ at prec
  rw [eqB] at prec
  have up := (abs_le.mp prec).2.trans (mul_le_of_le_one_right (mul_nonneg bz sign.le) small)
  have tail := UnitTailBound.upper m y mp (pow_pos (by decide : 0<(2:ℕ)) e) bp bo size
  have num : (DividedUnitSieve.count y x len p a m:ℝ)≤4*B*((m.totient:ℝ)/m) := by
    nlinarith only [up,mul_le_mul_of_nonneg_left tail bz]
  exact normalize (Nat.cast_nonneg t) (Nat.cast_nonneg _) num (denominator _ _ _ _ _ hp kp ht hk w)
    _ nz rfl

end FixedContentCharge
#print axioms FixedContentCharge.charged
