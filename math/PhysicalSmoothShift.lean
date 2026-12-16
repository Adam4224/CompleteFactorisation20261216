module

public import PhysicalSmoothDensity
public import PhysicalSmoothProjection

@[expose] public section

/-! Astra 6.2. The actual smooth prefix at shifted physical centres.
The reference saddle is kept fixed throughout the shift and the prefix
tail is normalized at the shifted endpoint. -/
noncomputable section
namespace PhysicalSmoothShift
open Real Filter DyadicSaddle SmoothRatios TiltedPrimeBand TiltedLimits TiltedUnweight TiltedIntervalMass
open TiltedPhysicalDensity TiltedLocalCount TiltedPrefix TiltedPhysicalPrefix PhysicalSmoothProjection
open scoped Classical Topology

theorem ratio (rh : RiemannHypothesis) :
    ∀ᶠ u : ℝ in atTop,∀(e : ℕ) (J : ℝ),64≤e →
      let y : ℕ := 2^e
      let Y := Real.log y
      let t := u*Y
      let β := saddle e t
      let P := Ψ y (Real.exp t)
      let factor := Real.exp (-β*J)
      u≤Y → Y≤u^4 → |J|≤Y*(L u)^5/2 →
      |Ψ y (Real.exp (t-J))/(P*factor)-1|≤4*tolerance u := by
  filter_upwards [TiltedPhysicalPrefix.fromRH rh,TiltedPhysicalPrefix.shifted rh,TiltedPhysicalBand.parameters,
    TiltedLimits.setup,PhysicalSmoothWindow.tolerable] with u prefixBd shiftedBd par setup tol
  intro e J wide y Y t β P factor uy yu Jb
  obtain ⟨ul,_,slow⟩ := par
  obtain ⟨_,_,_,_,_,_,_,log4,_,_⟩ := setup
  have up : 0<u := by linarith only [ul]
  have lu := Real.log_nonneg (by linarith only [ul] : 1≤u)
  have rad := Real.exp_le_exp.mpr (by linarith only [lu,log4] : -(eta u)≤ -Real.log u)
  rw [Real.exp_neg (Real.log u),Real.exp_log up,←one_div] at rad
  obtain ⟨bb,bo,sad⟩ := saddleAt e wide ul slow uy
  have bp : 1/2≤β := by linarith only [bb]
  let s := Real.sqrt (curvature y β)
  let A := target y β s t
  have base := prefixBd e β (1/u) wide uy yu bp bo sad rad le_rfl
  have z := shiftedBd e β (1/u) J wide uy yu bp bo sad Jb rad le_rfl
  change |P-A|≤A*tolerance u at base
  have Arel : target y β s (t-J)=A*factor := by
    rw [sub_eq_add_neg,shiftA];dsimp only [factor,A];rw [neg_mul,mul_neg]
  change |Ψ y (Real.exp (t-J))-target y β s (t-J)|≤target y β s (t-J)*tolerance u at z
  rw [Arel] at z
  have fp : 0<factor := Real.exp_pos _
  have PP : 0<P := positive (Real.one_le_exp (mul_nonneg up.le (up.trans_le uy).le))
  have cv := (show 0<u*Y^2/128 by have yp := up.trans_le uy;positivity).trans_le (steep e wide u β ul bp bo sad).2
  have Ap : 0<A := targetPos y (by linarith only [bp]) (Real.sqrt_pos.mpr cv) t
  have bp' : |P*factor-A*factor|≤A*factor*tolerance u := by
    rw [←sub_mul,abs_mul,abs_of_pos fp]
    exact (mul_le_mul_of_nonneg_right base fp.le).trans_eq (by ring)
  have tz : 0≤tolerance u := add_nonneg (errorNonneg up) (by positivity)
  have main := PhysicalSmoothWindow.ledger (mul_pos Ap fp) tz tz (le_refl 0) tol le_rfl (by rw [sub_self,mul_zero]) z bp'
  rw [show Ψ y (Real.exp (t-J))/(P*factor)-1=(Ψ y (Real.exp (t-J))-P*factor)/(P*factor) by field_simp [(mul_pos PP fp).ne'],
    abs_div,abs_of_pos (mul_pos PP fp),div_le_iff₀ (mul_pos PP fp)]
  exact main.trans_eq (by ring)

theorem logRatio (rh : RiemannHypothesis) :
    ∀ᶠ u : ℝ in atTop,∀(e : ℕ) (J : ℝ),64≤e →
      let y : ℕ := 2^e
      let Y := Real.log y
      let t := u*Y
      let β := saddle e t
      u≤Y → Y≤u^4 → |J|≤Y*(L u)^5/2 →
      |Real.log (density y (Real.exp (t-J))/density y (Real.exp t))-(1-β)*J|≤8*tolerance u := by
  let K := TiltedCentralScale.errorConst+42
  filter_upwards [ratio rh,polylog (16*K) 12 (by norm_num : (0:ℝ)<1),eventually_ge_atTop (192:ℝ)] with u est tiny big
  intro e J wide y Y t β uy yu Jb
  have up : 0<u := by linarith only [big]
  have rad := est e J wide uy yu Jb
  have small : 4*tolerance u≤1/2 := by
    rw [Real.rpow_one,mul_assoc] at tiny
    change 4*(K*(L u)^12/u+9/u+3/u)≤1/2
    rw [←add_div,←add_div,←mul_div_assoc,div_le_iff₀ up]
    calc
      4*(K*(L u)^12+9+3) = (16*(K*(L u)^12))/4+48 := by ring
      _ ≤ u/4+u/4 := add_le_add (div_le_div_of_nonneg_right tiny (by norm_num))
        ((le_div_iff₀ (by norm_num : (0:ℝ)<4)).mpr (by norm_num;exact big))
      _ = _ := by ring
  let X := Real.exp t
  let X' := Real.exp (t-J)
  let P := Ψ y X
  let P' := Ψ y X'
  let factor := Real.exp (-β*J)
  have rp := (abs_le.mp rad).1
  change -(4*tolerance u)≤P'/(P*factor)-1 at rp
  have ratioPos : 0<P'/(P*factor) := by linarith only [rp,small]
  have PP : 0<P := positive (Real.one_le_exp (mul_nonneg up.le (up.trans_le uy).le))
  have fp : 0<factor := Real.exp_pos _
  have Pp' := pos_of_mul_pos_left (show 0<P'*(P*factor)⁻¹ from ratioPos) (inv_nonneg.mpr (mul_pos PP fp).le)
  have val := LocalSmoothCounts.logRelative ratioPos small rad
  have xp : 0<X := Real.exp_pos _
  have xp' : 0<X' := Real.exp_pos _
  have id : Real.log (density y X'/density y X)-(1-β)*J=Real.log (P'/(P*factor)) := by
    change Real.log ((P'/X')/(P/X))-(1-β)*J=_
    rw [Real.log_div (div_pos Pp' xp').ne' (div_pos PP xp).ne',Real.log_div Pp'.ne' xp'.ne',
      Real.log_div PP.ne' xp.ne',Real.log_div Pp'.ne' (mul_pos PP fp).ne',Real.log_mul PP.ne' fp.ne']
    dsimp only [X,X',factor];rw [Real.log_exp,Real.log_exp,Real.log_exp];ring
  rw [show Real.log (density y (Real.exp (t-J))/density y (Real.exp t))-(1-β)*J=_ from id]
  exact val.trans_eq (by ring)

end PhysicalSmoothShift
#print axioms PhysicalSmoothShift.ratio
#print axioms PhysicalSmoothShift.logRatio
