module

public import PhysicalAllAngle
public import ScalarContentBounds
public import MarkedSaddle

@[expose] public section

/-! Astra 6.2. Arbitrarily placed divided intervals and determinant
content, retaining integer rounding and the parent already forced by a content. -/
noncomputable section
namespace PhysicalContentSource
open Finset Filter Real SmoothRatios SmoothIntervals ScalarPopulations PhysicalSmoothProjection
open TiltedPrimeBand TiltedLimits ScalarContentBounds ContentProjection
open scoped Classical BigOperators Topology

theorem rounding (x len a : ℕ) (ap : 0<a) (long : 2*a≤len) :
    let b := MarkedSaddle.width x len a
    0<b ∧ (len:ℝ)/(2*(a:ℝ))≤b ∧ (b:ℝ)≤2*(len:ℝ)/a := by
  intro b
  have eq := MarkedSaddle.endPoint x len a
  change x/a+b=(x+len)/a at eq
  have e1 := Nat.mod_add_div x a
  have e2 := Nat.mod_add_div (x+len) a
  rw [←eq,Nat.mul_add] at e2
  have balance : a*b+(x+len)%a=len+x%a := by omega
  have ir : (a:ℝ)*(b:ℝ)+((x+len)%a:ℕ)=(len:ℝ)+(x%a:ℕ) := by exact_mod_cast balance
  have a0 : 0<(a:ℝ) := Nat.cast_pos.mpr ap
  have sz : 2*(a:ℝ)≤len := by exact_mod_cast long
  have r1 : ((x%a:ℕ):ℝ)<a := by exact_mod_cast Nat.mod_lt x ap
  have r2 : (((x+len)%a:ℕ):ℝ)<a := by exact_mod_cast Nat.mod_lt (x+len) ap
  have rem₁ : (0:ℝ)≤((x%a:ℕ):ℝ) := Nat.cast_nonneg _
  have rem₂ : (0:ℝ)≤(((x+len)%a:ℕ):ℝ) := Nat.cast_nonneg _
  have low : (len:ℝ)/(2*(a:ℝ))≤b := (div_le_iff₀ (by positivity)).mpr (by nlinarith only [ir,r2,sz,rem₁])
  exact ⟨Nat.cast_pos.mp ((div_pos (by linarith only [sz,a0]) (by positivity)).trans_le low),
    low,(le_div_iff₀ a0).mpr (by nlinarith only [ir,r1,sz,rem₂])⟩

def inflation (y : ℕ) (G γ : ℝ) := 6*G^γ*(1+4*(y.log2+2:ℕ))

theorem divided (rh : RiemannHypothesis) :
    ∀ᶠ u : ℝ in atTop,∀(e x len a : ℕ) (G γ : ℝ),64≤e → 0<a → 2*a≤len →
      let y : ℕ := 2^e
      let Y := Real.log y
      let X := Real.exp (u*Y)
      let β := saddle e (u*Y)
      u≤Y → Y≤u^4 → 4*(len:ℝ)/a≤X → 2*X*(y:ℝ)*(a:ℝ)/len≤G →
      Real.log G≤Y*(L u)^5/2 → 1-β≤γ →
      ((segment y x len a).card:ℝ)≤((len:ℝ)/a)*(inflation y G γ*density y X) := by
  filter_upwards [PhysicalAllAngle.fromRH rh,TiltedPhysicalBand.parameters] with u src setup
  intro e x len a G γ wide ap long y Y X β uy yu fit upper shift slope
  have ar : 0<(a:ℝ) := Nat.cast_pos.mpr ap
  have lr : 0<(len:ℝ) := Nat.cast_pos.mpr (by omega)
  let b := MarkedSaddle.width x len a
  obtain ⟨bp,bl,bu⟩ := rounding x len a ap long
  have br : 0<(b:ℝ) := Nat.cast_pos.mpr bp
  have xp : 0<X := Real.exp_pos _
  have yp : 1≤(y:ℝ) := by exact_mod_cast Nat.one_le_of_lt (pow_pos (by decide : 0<(2:ℕ)) e)
  let v := X*(y:ℝ)/(b:ℝ)
  have vp : 0<v := div_pos (mul_pos xp (zero_lt_one.trans_le yp)) br
  have bfit : 2*(b:ℝ)≤X := (mul_le_mul_of_nonneg_left bu (by norm_num : (0:ℝ)≤2)).trans (by convert fit using 1; ring)
  have bv : v≤G := le_trans (b:=2*X*(y:ℝ)*(a:ℝ)/len) ((div_le_iff₀ br).mpr (by
    have pay := (div_le_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) ar)).mp bl
    rw [div_mul_eq_mul_div,le_div_iff₀ lr]
    nlinarith only [mul_le_mul_of_nonneg_left pay (mul_nonneg xp.le (Nat.cast_nonneg y))])) upper
  have one : 1≤v := (one_le_div br).mpr ((by linarith only [bfit,br] : (b:ℝ)≤X).trans
    ((mul_one X).symm.le.trans (mul_le_mul_of_nonneg_left yp xp.le)))
  have bz : 0≤1-β := sub_nonneg.mpr (TiltedPhysicalPrefix.saddleAt e wide setup.1 setup.2.2 uy).2.1
  have tilt := (Real.rpow_le_rpow vp.le bv bz).trans (Real.rpow_le_rpow_of_exponent_le (one.trans bv) slope)
  have cell := src e (x/a) b wide bp uy yu bfit ((Real.log_le_log vp bv).trans shift)
  have cellEq : candidates y (x/a) b=segment y x len a := by
    unfold candidates ScalarPopulations.segment;rw [MarkedSaddle.endPoint];rfl
  rw [cellEq] at cell
  have rz : 0≤density y X := div_nonneg (Nat.cast_nonneg _) xp.le
  have kz : 0≤(1+4*(y.log2+2:ℕ):ℝ) := by positivity
  have t := mul_le_mul tilt bu (Nat.cast_nonneg _) (Real.rpow_nonneg (vp.le.trans bv) _)
  apply cell.trans
  change (3*density y X*v^(1-β))*(b:ℝ)*(1+4*(y.log2+2:ℕ))≤_
  have paid := mul_le_mul_of_nonneg_left t (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤3) rz) kz)
  dsimp only [inflation];convert paid using 1 <;> ring

end PhysicalContentSource
#print axioms PhysicalContentSource.divided
