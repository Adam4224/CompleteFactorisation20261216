module

public import OriginalUniformCellGeometry
public import Mathlib.Data.Nat.Size

@[expose] public section

/-! Astra 6.2. The original volume and angle guards follow from the
same untrimmed field margin that pays the scalar progression. -/
noncomputable section
namespace OriginalUniformGaussianEnvelope

open Filter Real IntegerInputScales OriginalUniformSignedScales
open scoped Topology

private theorem thetaTwo : GaussianFibres.thetaError 2≤1/2 := by
  let v := exp (-Real.pi*(2:ℝ)^2)
  have piOne : 1≤Real.pi := by linarith only [Real.pi_gt_three]
  have v4 : v≤exp (-4) := exp_le_exp.mpr (by norm_num;linarith only [piOne])
  have five : (5:ℝ)≤exp 4 := by linarith only [add_one_le_exp (4:ℝ)]
  have s : v≤1/5 := by
    have p := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<5) five
    rw [one_div,←exp_neg] at p
    exact v4.trans p
  change 2*(v/(1-v))≤1/2
  rw [←mul_div_assoc]
  apply (div_le_iff₀ (by linarith only [s] : 0<1-v)).mpr
  linarith only [s]

theorem axis (κ C : ℝ) (κ0 : 0<κ) (C0 : 256≤C) :
    ∀ᶠ N : ℕ in atTop,∀(e m P : ℕ) (T τ : ℝ),
    0<m → 0<P → 0<T → 0<τ → τ≤1 → (24/25:ℝ)*H N≤levelY e →
    let X := 8*(N.size:ℝ)^11*T
    κ*(ShortDescent.work N+(D N)^(1/3:ℝ)*levelY e)≤
      15*log X-33*log ((m:ℝ)/τ)-15*log (P:ℝ) →
    let L := 2*X/(((2^e:ℕ):ℝ)^C)
    0≤L ∧ (N.size:ℝ)*T≤X/2 ∧
    GaussianFibres.thetaError (1*T/m)≤1/2 ∧ GaussianFibres.thetaError (τ*T/m)≤1/2 ∧
    8*((m:ℝ)+2*L)/T≤exp (-(100*H N)) := by
  have top := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp Dtop
  filter_upwards [geometry,top.eventually_ge_atTop (4000/κ),
    InputDegreeScale.logTop.eventually_ge_atTop 1,eventually_gt_atTop (0:ℕ)]
    with N g large logN np
  intro e m P T τ mp _pp Tp τp τ1 cut X strict L
  let a := (D N)^(1/3:ℝ)
  let Y := levelY e
  let W := ShortDescent.work N
  have dp := zero_lt_one.trans_le g.1
  have ap : 0<a := rpow_pos_of_pos dp _
  have h1 : 1≤H N := one_le_mul_of_one_le_of_one_le (one_le_rpow g.1 (by norm_num)) g.2.1
  have Hp := zero_lt_one.trans_le h1
  have Yp : 0<Y := (mul_pos (by norm_num : (0:ℝ)<24/25) Hp).trans_le cut
  have js : 0<(N.size:ℝ) := Nat.cast_pos.mpr (Nat.size_pos.mpr np)
  have j1 : (1:ℝ)≤N.size := Nat.one_le_cast.mpr (Nat.size_pos.mpr np)
  have jlog : log (N.size:ℝ)≤3*lam N := by
    change 1≤log (N:ℝ) at logN
    have b := logSize np
    have jBound : (N.size:ℝ)≤3*log (N:ℝ) := by linarith only [b,logN]
    have a := log_le_log js jBound
    rw [log_mul (by norm_num) (zero_lt_one.trans_le logN).ne'] at a
    change log (N.size:ℝ)≤log 3+lam N at a
    linarith only [a,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3),g.2.1]
  have lamH : lam N≤H N := le_mul_of_one_le_left (zero_le_one.trans g.2.1)
    (one_le_rpow g.1 (by norm_num : (0:ℝ)≤1/3))
  have z8 : 0<8*(N.size:ℝ)^11 := mul_pos (by norm_num) (pow_pos js 11)
  have z32 : 0<32*(N.size:ℝ)^11 := mul_pos (by norm_num) (pow_pos js 11)
  have w8 : log (8*(N.size:ℝ)^11)≤40*H N := by
    rw [log_mul (by norm_num) (pow_pos js 11).ne',log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [jlog,lamH,h1,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)]
  have w32 : log (32*(N.size:ℝ)^11)≤64*H N := by
    rw [log_mul (by norm_num) (pow_pos js 11).ne',log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [jlog,lamH,h1,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<32)]
  have mr : 0<(m:ℝ) := Nat.cast_pos.mpr mp
  have mt : 1≤(m:ℝ)/τ := (one_le_div τp).mpr (τ1.trans (Nat.one_le_cast.mpr mp))
  have mtlog := log_nonneg mt
  have logX : log X=log (8*(N.size:ℝ)^11)+log T := log_mul z8.ne' Tp.ne'
  have aDebt : 4000≤κ*a := by
    have b : 4000/κ≤a := large
    rw [mul_comm κ a]
    exact (div_le_iff₀ κ0).mp b
  have excess : 4000*H N≤κ*W := by
    change 4000*H N≤κ*(a*H N)
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right aDebt Hp.le
  have trim0 := mul_nonneg κ0.le (mul_nonneg ap.le Yp.le)
  have pay : log ((m:ℝ)/(τ*T))≤ -(200*H N) := by
    rw [←div_div,log_div (div_pos mr τp).ne' Tp.ne']
    change κ*(W+a*Y)≤15*log X-33*log ((m:ℝ)/τ)-15*log (P:ℝ) at strict
    rw [mul_add] at strict
    nlinarith only [excess,trim0,strict,mtlog,logX,w8,log_natCast_nonneg P,h1,mul_assoc κ a Y]
  have small : (m:ℝ)/(τ*T)≤exp (-(200*H N)) := (log_le_iff_le_exp (div_pos mr (mul_pos τp Tp))).mp pay
  have two : 2≤τ*T/m := by
    have eg := exp_le_exp.mpr (show -(200*H N)≤ -log 2 by
      linarith only [h1,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])
    rw [exp_neg (log 2),exp_log (by norm_num : (0:ℝ)<2),inv_eq_one_div] at eg
    have t := (div_le_iff₀ (mul_pos τp Tp)).mp (small.trans eg)
    exact (le_div_iff₀ mr).mpr (by linarith only [t])
  have two' := two.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right τ1 Tp.le) mr.le)
  have ym : 0<(((2^e:ℕ):ℝ)) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have den := rpow_pos_of_pos ym C
  have lp : 0<L := div_pos (mul_pos (by norm_num) (mul_pos z8 Tp)) den
  have scalar : (m:ℝ)/T≤exp (-(200*H N)) :=
    (div_le_div_of_nonneg_left mr.le (mul_pos τp Tp) (mul_le_of_le_one_left Tp.le τ1)).trans small
  have dilute : 2*L/T≤exp (-(160*H N)) := by
    rw [show 2*L/T=32*(N.size:ℝ)^11/(((2^e:ℕ):ℝ)^C) by
      dsimp only [L,X];field_simp [Tp.ne',den.ne'] <;> ring]
    apply (log_le_iff_le_exp (div_pos z32 den)).mp
    rw [log_div z32.ne' den.ne',log_rpow ym]
    change log (32*(N.size:ℝ)^11)-C*Y≤_
    change (24/25:ℝ)*H N≤Y at cut
    nlinarith only [w32,cut,h1,mul_le_mul_of_nonneg_right C0 Yp.le]
  have cap : 16*exp (-(160*H N))≤exp (-(100*H N)) := by
    rw [←log_le_log_iff (mul_pos (by norm_num) (exp_pos _)) (exp_pos _),log_mul (by norm_num) (exp_pos _).ne',
      log_exp,log_exp]
    linarith only [h1,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<16)]
  have tail : 8*((m:ℝ)+2*L)/T≤exp (-(100*H N)) := by
    have s := scalar.trans (exp_le_exp.mpr (by linarith only [h1] : -(200*H N)≤ -(160*H N)))
    rw [mul_div_assoc,add_div]
    linarith only [s,dilute,cap]
  have base : (N.size:ℝ)≤(N.size:ℝ)^11 := le_self_pow₀ j1 (by decide : 11≠0)
  have outer : (N.size:ℝ)*T≤X/2 := by
    have p := mul_le_mul_of_nonneg_right base Tp.le
    have b := mul_nonneg (pow_nonneg js.le 11) Tp.le
    change _≤8*(N.size:ℝ)^11*T/2
    linarith only [p,b]
  exact ⟨lp.le,outer,(GaussianFibres.thetaErrorAntitone (by norm_num) two').trans thetaTwo,
    (GaussianFibres.thetaErrorAntitone (by norm_num) two).trans thetaTwo,tail⟩

/-- The literal long-schedule mesh pays for Gaussian oscillation on the
original separation grid. Its two angle factors cancel exactly. -/
theorem angular (Cg : ℝ) (Cg1 : 1≤Cg) :
    ∀ᶠ N : ℕ in atTop,∀(g : BinaryCoefficientLaw.Geometry) (n : ℕ) (d : ℝ),
    1≤d → |(g.a:ℝ)/g.b|≤11/12 → |(g.A:ℝ)/g.B|≤11/12 →
    1/(ShortDescent.angleBins N:ℝ)≤|(g.A:ℝ)/g.B-(g.a:ℝ)/g.b| →
    let R := 32*(N.size:ℝ)^11
    let δ := 16*(N.size:ℝ)^11*exp (-(printedMeshCost N Cg d))
    let η := 2*(Real.pi*(10*R*δ/(PhysicalCoefficientGrid.sinAngle g n)^2))
    η≤1/2 ∧ η≤(D N)^(-8*B N) := by
  filter_upwards [geometry,Dtop.eventually_ge_atTop 16000000,
    eventually_gt_atTop (0:ℕ)] with N geo large np
  intro g n d d1 s0 t0 gap R δ η
  let s := (g.a:ℝ)/g.b
  let t := (g.A:ℝ)/g.B
  let θ := ShortDescent.angleScale N
  let J := ShortDescent.angleBins N
  let r := exp (-(printedMeshCost N Cg d))
  let a := PhysicalCoefficientGrid.sinAngle g n
  let m := (N.size:ℝ)
  have dp := zero_lt_one.trans_le geo.1
  have θ1 : 1≤θ := one_le_exp (mul_nonneg (rpow_nonneg dp.le _) (sq_nonneg _))
  have θp := zero_lt_one.trans_le θ1
  have jp : 0<(J:ℝ) := θp.trans_le (Nat.le_ceil θ)
  have jb := Nat.ceil_lt_add_one θp.le
  change (J:ℝ)<θ+1 at jb
  have jj : (J:ℝ)≤2*θ := by linarith only [jb,θ1]
  have different : 0 < |t-s| := (div_pos zero_lt_one jp).trans_le gap
  have st : s≠t := by intro eq;rw [eq,sub_self,abs_zero] at different;exact (lt_irrefl _ different)
  have angle := EvaluationPlane.reciprocalSine n s0 t0 st
  change a⁻¹ ≤ 8 / |t-s| at angle
  have invgap := one_div_le_one_div_of_le (div_pos zero_lt_one jp) gap
  rw [one_div_one_div] at invgap
  change 1 / |t-s| ≤ (J:ℝ) at invgap
  have apos := (PhysicalPairOmission.angles g n).1
  change 0<a at apos
  have aa : a⁻¹≤16*θ := by rw [div_eq_mul_one_div] at angle;linarith only [angle,invgap,jj]
  have cost0 : 0≤log (Cg*d) := log_nonneg (one_le_mul_of_one_le_of_one_le Cg1 d1)
  have cancel : r*θ^2≤(D N)^(-10*B N) := by
    rw [rpow_def_of_pos dp]
    dsimp only [r,θ,ShortDescent.angleScale,printedMeshCost]
    rw [←exp_nat_mul,←exp_add,exp_le_exp]
    push_cast
    linarith only [cost0,mul_assoc (2:ℝ) ((D N)^(1/6:ℝ)) ((lam N)^2)]
  have mz : 0≤m := Nat.cast_nonneg _
  have z : 0≤r*θ^2 := mul_nonneg (exp_pos _).le (sq_nonneg _)
  have angles := pow_le_pow_left₀ (inv_pos.mpr apos).le aa 2
  have osc : η≤16000000*m^22*(r*θ^2) := by
    change 2*(Real.pi*(10*(32*m^11)*(16*m^11*r)/a^2))≤_
    rw [div_eq_mul_inv,←inv_pow]
    have a₁ := mul_le_mul_of_nonneg_left angles
      (show 0≤20*Real.pi*(32*m^11)*(16*m^11*r) by positivity)
    have a₂ := mul_le_mul_of_nonneg_right pi_le_four
      (show 0≤2621440*m^22*(r*θ^2) by positivity)
    have pos := mul_nonneg (pow_nonneg mz 22) z
    nlinarith only [a₁,a₂,pos]
  have id : log (N:ℝ)=D N*lam N :=
    (div_mul_cancel₀ _ (zero_lt_one.trans_le geo.2.1).ne').symm
  have cap := IntegerInputScales.logSize np
  have lam := mul_le_mul_of_nonneg_left geo.2.2.2.2 dp.le
  have mcap : m≤3*(D N)^2 := by nlinarith only [cap,id,lam,geo.1,sq_nonneg (D N-1)]
  have h3 : (3:ℝ)≤D N := (by norm_num : (3:ℝ)≤16000000).trans large
  have m3 : m≤(D N)^3 := by nlinarith only [mcap,mul_le_mul_of_nonneg_right h3 (sq_nonneg (D N))]
  have pay : 16000000*m^22≤(D N)^67 := by
    have t := mul_le_mul large (pow_le_pow_left₀ mz m3 22) (pow_nonneg mz 22) dp.le
    exact t.trans_eq (show D N*((D N)^3)^22=(D N)^67 by ring)
  have Blarge : 1000≤B N := by
    unfold B
    have b := (Nat.cast_nonneg N.size.size : (0:ℝ)≤N.size.size)
    calc
      (1000:ℝ) ≤ (10:ℝ)^3 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith only [b]) 3
  have delta : (D N)^67*(D N)^(-10*B N)≤(D N)^(-8*B N) := by
    rw [←rpow_natCast,←rpow_add dp]
    apply rpow_le_rpow_of_exponent_le geo.1
    norm_num only [Nat.cast_ofNat]
    linarith only [Blarge]
  have h := (osc.trans (mul_le_mul_of_nonneg_left cancel
    (mul_nonneg (by norm_num) (pow_nonneg mz 22)))).trans
      ((mul_le_mul_of_nonneg_right pay (rpow_nonneg dp.le _)).trans delta)
  have q2 : (D N)^(-8*B N)≤1/2 := by
    have e : -8*B N≤(-1:ℝ) := by linarith only [Blarge]
    have d2 : (2:ℝ)≤D N := (by norm_num : (2:ℝ)≤3).trans h3
    simpa only [rpow_neg_one,inv_eq_one_div] using
      ((rpow_le_rpow_of_exponent_le geo.1 e).trans
        (by simpa only [rpow_neg_one,inv_eq_one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) d2))
  exact ⟨h.trans q2,h⟩

end OriginalUniformGaussianEnvelope

#print axioms OriginalUniformGaussianEnvelope.axis
#print axioms OriginalUniformGaussianEnvelope.angular
