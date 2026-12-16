module

public import PhysicalSmoothShift
public import SmoothIntervals

@[expose] public section

/-! Astra 6.2. The upper bound for a smooth interval at arbitrary position,
with only ordinary RH and the finite physical range of divisor endpoints. -/
noncomputable section
namespace PhysicalAllAngle
open Filter Finset Real SmoothRatios SmoothIntervals PhysicalSmoothProjection
open TiltedPrimeBand TiltedLimits TiltedPhysicalPrefix
open scoped Classical Topology

theorem fromRH (rh : RiemannHypothesis) :
    ∀ᶠ u : ℝ in atTop,∀(e start len : ℕ),64≤e → 0<len →
      let y : ℕ := 2^e
      let Y := Real.log y
      let t := u*Y
      let X := Real.exp t
      let β := saddle e t
      let v := X*(y:ℝ)/(len:ℝ)
      u≤Y → Y≤u^4 → 2*(len:ℝ)≤X → Real.log v≤Y*(L u)^5/2 →
      ((candidates y start len).card:ℝ)≤
        (3*density y X*v^(1-β))*(len:ℝ)*(1+4*(y.log2+2:ℕ)) := by
  filter_upwards [PhysicalSmoothShift.ratio rh,PhysicalSmoothWindow.tolerable,TiltedPhysicalBand.parameters] with u shift tol par
  obtain ⟨big,_,slow⟩ := par
  intro e start len wide lp y Y t X β v uy yu fit short
  have up : 0<u := by linarith only [big]
  have xp : 0<X := Real.exp_pos _
  have lpos : (0:ℝ)<len := Nat.cast_pos.mpr lp
  have yp : 1≤y := Nat.one_le_of_lt (pow_pos (by decide : 0<(2:ℕ)) e)
  have yr : (0:ℝ)<y := Nat.cast_pos.mpr yp
  have vp : 0<v := div_pos (mul_pos xp yr) lpos
  have bo := (saddleAt e wide big slow uy).2.1
  have gamma : 0≤1-β := sub_nonneg.mpr bo
  have PP : 0<Ψ y X := positive (Real.one_le_exp (mul_nonneg up.le (up.trans_le uy).le))
  have ρz : 0≤density y X := (div_pos PP xp).le
  apply fromPrefix _ _ _ yp lp _ (mul_nonneg (mul_nonneg (by norm_num) ρz) (Real.rpow_nonneg vp.le _))
  intro j jhi jlo
  have jp : 0<j := Nat.pos_of_ne_zero (fun hz => by rw [hz,zero_mul] at jlo;omega)
  have jr : (0:ℝ)<j := Nat.cast_pos.mpr jp
  have high : (j:ℝ)≤X := (by exact_mod_cast jhi : (j:ℝ)≤2*(len:ℝ)) |>.trans fit
  have low : (X/(j:ℝ))≤v := by
    dsimp only [v];apply (div_le_div_iff₀ jr lpos).mpr
    have bound : (len:ℝ)≤(j:ℝ)*(y:ℝ) := by exact_mod_cast jlo
    exact (mul_le_mul_of_nonneg_left bound xp.le).trans_eq (by ring)
  let J := Real.log (X/(j:ℝ))
  have Jz : 0≤J := Real.log_nonneg ((one_le_div jr).mpr high)
  have Jmax : |J|≤Y*(L u)^5/2 := (abs_of_nonneg Jz).le.trans ((Real.log_le_log (div_pos xp jr) low).trans short)
  have val := (abs_le.mp (shift e J wide uy yu Jmax)).2
  have ej : Real.exp J=X/(j:ℝ) := Real.exp_log (div_pos xp jr)
  have ex : Real.exp (t-J)=(j:ℝ) := by rw [Real.exp_sub,ej];change X/(X/(j:ℝ))=_;field_simp [xp.ne',jr.ne']
  have tilt : Real.exp (-β*J)=((X/(j:ℝ))^(1-β))*((j:ℝ)/X) := by
    rw [←ej,←show Real.exp (-J)=(j:ℝ)/X by rw [Real.exp_neg,ej,inv_div],←Real.exp_mul,←Real.exp_add];congr 1;ring
  change Ψ y (Real.exp (t-J))/(Ψ y X*Real.exp (-β*J))-1≤4*TiltedPrefix.tolerance u at val
  rw [ex] at val
  have dom : Ψ y (j:ℝ)≤3*(Ψ y X*Real.exp (-β*J)) :=
    (div_le_iff₀ (mul_pos PP (Real.exp_pos _))).mp (by linarith only [val,tol])
  have corr := Real.rpow_le_rpow (div_nonneg xp.le jr.le) low gamma
  rw [tilt] at dom
  have eq : Ψ y (j:ℝ)=(smoothCount y j:ℝ) := by simp [Ψ,smoothCount]
  rw [←eq]
  calc
    _ ≤ _ := dom
    _ = (3*density y X*(X/(j:ℝ))^(1-β))*(j:ℝ) := by unfold density;ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left corr (mul_nonneg (by norm_num) ρz)) jr.le

end PhysicalAllAngle
#print axioms PhysicalAllAngle.fromRH
