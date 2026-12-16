module

public import TiltedPartitionCost
public import PhysicalSmoothWindow
public import LocalSmoothCounts

@[expose] public section

/-! Astra 6.2. The leading logarithmic smoothness density for the same
range of dyadic bounds and actual integer prefixes, directly under RH. -/
noncomputable section
namespace PhysicalSmoothDensity
open Real Filter Finset SmoothRatios DyadicSaddle TiltedEuler TiltedPrimeBand TiltedLimits
open TiltedUnweight TiltedPhysicalDensity TiltedPhysicalPrefix
open scoped Classical BigOperators Topology

theorem saddleLog {u V : ℝ} (up : 0<u) (lp : 1≤L u) (lo : u/8≤Real.exp V) (hi : Real.exp V≤512*u*L u) :
    |Real.log u-V|≤512+Real.log (L u) := by
  have Lp := zero_lt_one.trans_le lp
  have l := Real.log_le_log (div_pos up (by norm_num)) lo
  rw [Real.log_div up.ne' (by norm_num),Real.log_exp] at l
  have h := Real.log_le_log (Real.exp_pos _) hi
  rw [Real.log_exp,Real.log_mul (mul_ne_zero (by norm_num) up.ne') Lp.ne',Real.log_mul (by norm_num) up.ne'] at h
  have a := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<512)
  have b := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)
  rw [abs_le];constructor <;> linarith only [l,h,a,b,Real.log_nonneg lp]

theorem fromRH (rh : RiemannHypothesis) :
    ∀ᶠ u : ℝ in atTop,∀e : ℕ,64≤e →
      let y : ℕ := 2^e
      let Y := Real.log y
      let X := Real.exp (u*Y)
      u≤Y → Y≤u^4 →
      |Real.log (Ψ y X/X)+u*Real.log u|≤u*(530+Real.log (L u)) := by
  filter_upwards [TiltedPhysicalBand.parameters,TiltedLimits.setup,TiltedSaddleSize.fromRH rh,TiltedPartitionCost.fromRH rh,
    TiltedPhysicalPrefix.fromRH rh,PhysicalSmoothWindow.tolerable] with u par setup size part pre tol
  intro e wide y Y X uy yu
  obtain ⟨big,l1,slow⟩ := par
  obtain ⟨_,_,_,_,_,_,_,log4,c1,_⟩ := setup
  have up : 0<u := by linarith only [big]
  have u1 : 1≤u := by linarith only [big]
  have yp := up.trans_le uy
  let t := u*Y
  let β := saddle e t
  let s := Real.sqrt (curvature y β)
  let A := TiltedPrefix.target y β s t
  let Z := partition y β
  have ⟨bp,bo,sad⟩ := saddleAt e wide big slow uy
  have half : 1/2≤β := by linarith only [bp]
  have bpos : 0<β := by linarith only [half]
  have pz := partitionPos y bpos
  have vmin := (steep e wide u β big half bo sad).2
  have v1 : 1≤curvature y β := by
    have yl : 1≤Y := u1.trans uy
    have sq := one_le_pow₀ (n := 2) yl
    nlinarith only [vmin,mul_le_mul_of_nonneg_left sq up.le,big]
  have sp1 : 1≤s := (Real.le_sqrt (by norm_num) (zero_le_one.trans v1)).mpr (by simpa using v1)
  have sp := zero_lt_one.trans_le sp1
  have sm := varianceBound y half u1 yu (by linarith only [c1]) (Real.sq_sqrt (zero_le_one.trans v1)) sad
  have lu := Real.log_nonneg u1
  have ell := Real.log_le_sub_one_of_pos up
  have us : Real.log u≤eta u := by linarith only [log4,lu]
  have radius := Real.exp_le_exp.mpr (neg_le_neg us)
  rw [Real.exp_neg (Real.log u),Real.exp_log up,←one_div] at radius
  have interval := pre e β (1/u) wide uy yu half bo sad radius le_rfl
  change |Ψ y X-A|≤A*TiltedPrefix.tolerance u at interval
  have Ap : 0<A := TiltedPrefix.targetPos y bpos sp t
  have xp : 0<X := Real.exp_pos _
  have Pp := positive (y:=y) (x:=X) (Real.one_le_exp (mul_nonneg up.le yp.le))
  have rel : |Ψ y X/A-1|≤TiltedPrefix.tolerance u := by
    rw [show Ψ y X/A-1=(Ψ y X-A)/A by field_simp [Ap.ne'],abs_div,abs_of_pos Ap,div_le_iff₀ Ap,mul_comm];exact interval
  have localLog := (LocalSmoothCounts.logRelative (div_pos Pp Ap) tol rel).trans (by linarith only [tol] : 2*TiltedPrefix.tolerance u≤1)
  obtain ⟨tl,tu⟩ := size e wide uy
  have tiltlog := mul_le_mul_of_nonneg_left (saddleLog up l1 tl tu) up.le
  have costs := part e wide uy yu
  change 0≤Real.log Z ∧ Real.log Z≤3*u at costs
  let k := Real.sqrt (2*Real.pi)
  have k1 : 1≤k := (Real.le_sqrt (by norm_num) (by positivity : 0≤2*Real.pi)).mpr (by linarith only [Real.pi_gt_three])
  have k3 : k≤3 := (Real.sqrt_le_left (by norm_num)).mpr (by linarith only [Real.pi_le_four])
  have kp := zero_lt_one.trans_le k1
  have lk : 0≤Real.log k ∧ Real.log k≤3 := ⟨Real.log_nonneg k1,(Real.log_le_sub_one_of_pos kp).trans (by linarith only [k3])⟩
  have sLog := Real.log_le_log sp sm
  rw [Real.log_pow] at sLog
  have bLog : -1≤Real.log β ∧ Real.log β≤0 := by
    have lo := Real.log_le_log (by norm_num : (0:ℝ)<1/2) half
    rw [Real.log_div (by norm_num) (by norm_num),Real.log_one] at lo
    exact ⟨by linarith only [lo,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)],Real.log_nonpos bpos.le bo⟩
  have eqA : Real.log A=Real.log Z+β*t-Real.log k-Real.log s-Real.log β := by
    change Real.log ((Z*Real.exp (β*t))*(1/(k*s))/β)=_
    rw [Real.log_div (mul_ne_zero (mul_ne_zero pz.ne' (Real.exp_pos _).ne') (one_div_ne_zero (mul_ne_zero kp.ne' sp.ne'))) bpos.ne',
      Real.log_mul (mul_ne_zero pz.ne' (Real.exp_pos _).ne') (one_div_ne_zero (mul_ne_zero kp.ne' sp.ne')),
      Real.log_mul pz.ne' (Real.exp_pos _).ne',Real.log_exp,one_div,Real.log_inv,Real.log_mul kp.ne' sp.ne'];ring
  have id : Real.log (Ψ y X/X)+u*Real.log u=
    Real.log (Ψ y X/A)+Real.log Z-Real.log k-Real.log s-Real.log β+u*(Real.log u-(1-β)*Y) := by
    rw [Real.log_div Pp.ne' xp.ne',Real.log_div Pp.ne' Ap.ne',eqA];change Real.log (Ψ y X)-Real.log (Real.exp (u*Y))+_=_
    rw [Real.log_exp];dsimp only [t];ring
  rw [id,abs_le]
  change u*|Real.log u-(1-β)*Y|≤u*(512+Real.log (L u)) at tiltlog
  have signed : |u*(Real.log u-(1-β)*Y)|≤u*(512+Real.log (L u)) := by
    rw [abs_mul,abs_of_pos up];exact tiltlog
  obtain ⟨tmin,tmax⟩ := abs_le.mp signed
  norm_num only [Nat.cast_ofNat] at sLog
  constructor <;> linarith only [(abs_le.mp localLog).1,(abs_le.mp localLog).2,tmin,tmax,
    costs.1,costs.2,lk.1,lk.2,Real.log_nonneg sp1,sLog,bLog.1,bLog.2,ell,up,u1]

end PhysicalSmoothDensity
#print axioms PhysicalSmoothDensity.fromRH
