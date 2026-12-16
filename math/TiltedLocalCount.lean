module

public import TiltedIntervalMass
public import TiltedUnweight

@[expose] public section

/-! Astra 6.2. Ordinary RH implies the actual smooth-number block
asymptotic throughout the divided sieve windows, with endpoint floors. -/
noncomputable section
namespace TiltedLocalCount
open Real Filter Set DyadicSaddle TiltedPrimeBand TiltedLimits TiltedFourier TiltedEuler
open TiltedSandwich TiltedUnweight TiltedIntervalMass TiltedPhysicalDensity
open scoped Classical Topology

def error (u : ℝ) := budget u+9/u
def reference (y : ℕ) (β l w s : ℝ) := multiple y β l*(w*scale s)

theorem errorNonneg {u : ℝ} (up : 0<u) : 0≤error u := by
  have pos : 0≤TiltedCentralScale.errorConst := by dsimp [TiltedCentralScale.errorConst,TiltedCentralScale.k4];have := TiltedMoments.constantNonneg 3;positivity
  dsimp only [error,budget];positivity

theorem errorSmall : ∀ᶠ u : ℝ in atTop,error u≤1/2 := by
  let K := TiltedCentralScale.errorConst+42
  filter_upwards [polylog (4*K) 12 (by norm_num : (0:ℝ)<1),eventually_ge_atTop (36:ℝ)] with u h hu
  rw [Real.rpow_one] at h
  have up : 0<u := by linarith only [hu]
  change K*(L u)^12/u+9/u≤1/2
  rw [←add_div,div_le_iff₀ up]
  have one : K*(L u)^12≤u/4 := (le_div_iff₀ (by norm_num : (0:ℝ)<4)).mpr (by
    convert h using 1;ring)
  have two : (9:ℝ)≤u/4 := (le_div_iff₀ (by norm_num : (0:ℝ)<4)).mpr (by norm_num;exact hu)
  exact (add_le_add one two).trans_eq (by ring)

theorem convertCount (y : ℕ) {β l w s u : ℝ} (bp : 0<β) (bo : β≤1) (sp : 0<s)
    (u1 : 1≤u) (wp : 0<w) (wu : w≤1/u) (small : error u≤1/2)
    (prob : |mass y β l (l+w)-w*scale s|≤w*scale s*(budget u+5/u)) :
    |count y l (l+w)-reference y β l w s|≤reference y β l w s*error u := by
  let c := scale s
  let m := multiple y β l
  let ε := budget u+5/u
  have up := zero_lt_one.trans_le u1
  have cp : 0<c := one_div_pos.mpr (mul_pos (Real.sqrt_pos.mpr (by positivity)) sp)
  have mp : 0<m := mul_pos (partitionPos y bp) (Real.exp_pos _)
  have ep : ε≤1 := by change budget u+9/u≤1/2 at small;dsimp only [ε];linarith only [small,show 0≤1/u by positivity,show 9/u=9*(1/u) by ring,show 5/u=5*(1/u) by ring]
  change |mass y β l (l+w)-w*c|≤w*c*ε at prob
  have lohi := abs_le.mp prob
  obtain ⟨lo,hi⟩ := counts y bp (by linarith only [wp] : l≤l+w)
  have mulid : multiple y β (l+w)=m*Real.exp (β*w) := by
    dsimp only [m,multiple];rw [mul_add,Real.exp_add];ring
  have cost : Real.exp (β*w)≤1+2/u := by
    have a := (mul_le_of_le_one_left wp.le bo).trans wu
    have az := mul_nonneg bp.le wp.le
    have ab : |β*w|≤1 := by rw [abs_of_nonneg az];exact a.trans ((div_le_iff₀ up).mpr (by simpa using u1))
    have z := (le_abs_self (Real.exp (β*w)-1)).trans (Real.abs_exp_sub_one_le ab)
    rw [abs_of_nonneg az] at z;linarith only [a,z,show (2:ℝ)/u=2*(1/u) by ring]
  have ζ : 0≤w*c := mul_nonneg wp.le cp.le
  have p : mass y β l (l+w)≤w*c*(1+ε) := by linarith only [lohi.2,show w*c*(1+ε)=w*c+w*c*ε by ring]
  have mn : 0≤mass y β l (l+w) := by rw [finiteMass];exact Finset.sum_nonneg (fun m _ => nonnegative y bp m)
  rw [mulid] at hi
  have hu := mul_le_mul (mul_le_mul_of_nonneg_left cost mp.le) p mn (by positivity : 0≤m*(1+2/u))
  have price : (1+2/u)*(1+ε)≤1+error u := by
    have scaled := mul_le_mul_of_nonneg_left ep (show 0≤2/u by positivity)
    unfold error;dsimp only [ε] at scaled ⊢
    nlinarith only [scaled,show 9/u=5/u+2/u+2/u by ring]
  have high := (hi.trans hu).trans (show m*(1+2/u)*(w*c*(1+ε))≤m*(w*c)*(1+error u) by
    convert mul_le_mul_of_nonneg_left price (mul_nonneg mp.le ζ) using 1;ring)
  have low := mul_le_mul_of_nonneg_left lohi.1 mp.le
  change |count y l (l+w)-m*(w*c)|≤m*(w*c)*error u
  change m*mass y β l (l+w)≤_ at lo
  change m* -(w*c*ε)≤m*(mass y β l (l+w)-w*c) at low
  have mono : ε≤error u := by dsimp only [ε,error];linarith only [show 0≤1/u by positivity,show 9/u=9*(1/u) by ring,show 5/u=5*(1/u) by ring]
  have pay := mul_le_mul_of_nonneg_left mono (mul_nonneg mp.le ζ)
  exact abs_le.mpr ⟨by nlinarith only [low,lo,pay],by nlinarith only [high]⟩

theorem fromRH (rh : RiemannHypothesis) :
    ∀ᶠ u : ℝ in atTop,∀(e : ℕ) (β r z : ℝ),64≤e →
      let y : ℕ := 2^e
      let Y := Real.log y
      let s := Real.sqrt (curvature y β)
      let w := Real.log (1+r)
      let l := u*Y-z
      u≤Y → Y≤u^4 → 1/2≤β → β≤1 → pressure y β=u*Y →
      |z|≤Y*(L u)^5 → Real.exp (-(eta u))≤r → r≤1/u →
      |count y l (l+w)-reference y β l w s|≤reference y β l w s*error u := by
  filter_upwards [TiltedLimits.setup,TiltedPhysicalDensity.fromRH rh,errorSmall] with u setup den err
  obtain ⟨ul,Ll,_,_,_,_,_,log4,c1,_⟩ := setup
  have up : 0<u := by linarith only [ul]
  have u1 : 1≤u := by linarith only [ul]
  intro e β r z wide y Y s w l uy yu bp bo sad shift rlo rhi
  have ypos := up.trans_le uy
  have bpos : 0<β := by linarith only [bp]
  have lower := (steep e wide u β ul bp bo sad).2
  have cv : 0<curvature y β := (show 0<u*Y^2/128 by positivity).trans_le lower
  have sp : 0<s := Real.sqrt_pos.mpr cv
  have cast : s^2=curvature y β := Real.sq_sqrt cv.le
  have sv := varianceBound y bp u1 yu (by linarith only [c1]) cast sad
  obtain ⟨wp,wr,rhalf,hfit⟩ := widths (by linarith only [ul] : 2≤u) log4 rlo rhi
  let δ := w/u
  let h := w/u^3
  let d := h^2/2
  have wu : w≤1/u := wr.trans rhi
  have wo : w≤1 := wu.trans ((div_le_iff₀ up).mpr (by simpa using u1))
  have ho : h≤1 := (div_le_iff₀ (pow_pos up _)).mpr (by simpa only [one_mul] using wo.trans (one_le_pow₀ (n := 3) u1))
  have dp : 0<d := by dsimp only [d];positivity
  have dz : 0≤δ := div_nonneg wp.le up.le
  have dw : 2*δ≤w := by
    change 2*(w/u)≤w
    rw [←mul_div_assoc,div_le_iff₀ up];nlinarith only [mul_le_mul_of_nonneg_right (by linarith only [ul] : 2≤u) wp.le]
  have cz : 0≤scale s := one_div_nonneg.mpr (mul_nonneg (Real.sqrt_nonneg _) sp.le)
  have pos : 0≤TiltedCentralScale.errorConst := by dsimp [TiltedCentralScale.errorConst,TiltedCentralScale.k4];have := TiltedMoments.constantNonneg 3;positivity
  have bz : 0≤budget u := by dsimp only [budget];positivity
  have be : budget u≤1 := by change budget u+9/u≤1/2 at err;linarith only [err,show 0≤9/u by positivity]
  have localBd (v : ℝ) (hv : v∈Ioc (l-δ) (l+w+δ)) :
      |density y β d v-scale s|≤scale s*budget u := by
    have dd : |l-v|≤w+δ := abs_le.mpr ⟨by linarith only [hv.2],by linarith only [hv.1,wp]⟩
    have zr : |u*Y-v|≤Y*(L u)^5+2 := by
      have ex : u*Y-v=z+(l-v) := by dsimp only [l];ring
      rw [ex];apply (abs_add_le _ _).trans;linarith only [shift,dd,dw,wo,dz]
    have physical := den e β (u*Y-v) h wide uy yu bp bo sad zr hfit ho
    rwa [sub_sub_cancel] at physical
  have main := short y bpos dp cz bz dz dw localBd
  have tail := riskBound ul sp sv wp (rlo.trans (by linarith only [rhalf]))
  have final := main.trans (add_le_add_right tail _)
  have step := mul_le_mul_of_nonneg_left be (mul_nonneg (by norm_num : (0:ℝ)≤2) dz)
  have eprice : scale s*(w*budget u+2*δ*(1+budget u))+scale s*w/u≤w*scale s*(budget u+5/u) := by
    have one : 2*δ*(1+budget u)≤4*δ := by nlinarith only [step]
    have m := mul_le_mul_of_nonneg_left one cz
    dsimp only [δ] at m ⊢
    nlinarith only [m,show scale s*(w*budget u)+scale s*(4*(w/u))+scale s*w/u=w*scale s*(budget u+5/u) by ring]
  exact convertCount y bpos bo sp u1 wp wu err (final.trans eprice)

end TiltedLocalCount
#print axioms TiltedLocalCount.fromRH
