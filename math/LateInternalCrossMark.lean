module

public import LateInternalProfile
public import LateInternalDenominatorSpread
public import MainNativeBandCalibration
import all MainNativeBandCalibration

@[expose] public section

/-! Astra 6.2. The long saddle shift between the actual rounded ordinary
parent anchor and its divided occurrence under an incoming child mark. -/
noncomputable section
namespace LateInternalCrossMark
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming
open NativeLateMainSchedule LateInternalGeometry LateInternalProfile
open LateInternalDenominator (edge)
open LateInternalAnchors (dividedAnchors)
open FifthIncomingNormalization (M)
open FifthOwnRationalPopulation (rootScale workScale)
open OriginalUniformSignedScales FixedContentBand
open scoped Classical Topology
open private floorReference from MainNativeBandCalibration
set_option maxHeartbeats 8000000
set_option maxRecDepth 21000

def density (k N e p : ℕ) := dens (cut k N e) ⌊edge k N e p (width k N e)⌋₊ 1

private theorem halfFloor {x : ℝ} (hp : 0<⌊x⌋₊) : x/2≤(⌊x⌋₊:ℝ) := by
  have h : (1:ℝ)≤(⌊x⌋₊:ℝ):=Nat.one_le_cast.mpr hp
  linarith only [Nat.lt_floor_add_one x,h]

theorem divided (rh : RiemannHypothesis) {k : ℕ} (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop,∀ (e p l q : ℕ),eligible k N e → 0<p → p≤2^e → 0<l → l≤2^e → p≤2*l → l≤2*p →
      4≤q → q≤2^cut k N e →
      dens (cut k N e) ⌊edge k N e q (width k N e)⌋₊ p≤(D N)^(22:ℝ)*density k N e l := by
  obtain ⟨u₀,radial⟩ := RadialReferenceCharge.scalar rh
  filter_upwards [dividedAnchors late rh 0 (by norm_num),LateInternalProfile.actual late,
    saddleScale 20 (max u₀ 64) (by norm_num),
    FifthIncomingPooledBudget.parentDenominatorLower rh,geometry,
    Dtop.eventually_ge_atTop (exp 3000)] with N anchors profile saddle fields geo huge
  intro e p l q ok pp ph lp lh pl ll q4 qh
  let V:=width k N e
  let X:=edge k N e l V
  let x:=edge k N e q V
  let R:=edge k N e 1 V
  let A:=⌊X⌋₊
  let C:=⌊x/(p:ℝ)⌋₊
  let f:=cut k N e
  let u:=index f A 1
  let Y:=levelY f
  let J:=log ((A:ℝ)/C)
  obtain ⟨step,_wide,yl,yh,_⟩ := profile e ok
  have qpos : 0<q := (by decide : 0<4).trans_le q4
  have qE : q≤2^e := qh.trans (Nat.pow_le_pow_right (by decide) step)
  have Vp : 0<V := Nat.pow_pos (by decide)
  have Np : 0<M N := (by decide : 0<32).trans_le fields.1
  have hp : 0<M N*V := Nat.mul_pos Np Vp
  have L : (V:ℝ)/2≤V := div_le_self (Nat.cast_nonneg _) (by norm_num)
  have Rpos : 0≤R := by dsimp only [R,edge,NativeLateMainDenominator.outer]; positivity
  have Xform : X=R/(l:ℝ) := by simp only [X,R,edge,NativeLateMainDenominator.outer,Nat.cast_one,div_one]
  have xform : x=R/(q:ℝ) := by simp only [x,R,edge,NativeLateMainDenominator.outer,Nat.cast_one,div_one]
  have edge0 (s : ℕ) : 0≤edge k N e s V := by unfold edge NativeLateMainDenominator.outer; positivity
  have data (s t : ℕ) (sp : 0<s) (sh : s≤2^e) (tp : 0<t) (th : t≤2^e) :=
    anchors e s (M N*V) V t 0 (edge k N e s V) ok.1 ok.2 step sp sh hp le_rfl L le_rfl
      le_rfl zero_le_one tp th
      (by rw [rpow_zero,mul_one];exact div_le_self (edge0 s) (by norm_num)) le_rfl
  obtain ⟨Ap,_,lo,hi,_⟩ := data l 1 lp lh (by decide) (Nat.pow_pos (by decide))
  change 0<A at Ap
  change rootScale N≤10*u at lo
  change u≤(289/100:ℝ)*rootScale N at hi
  have pX : p≤⌊x⌋₊ := (data q p qpos qE pp ph).2.1
  have pr : 0<(p:ℝ) := Nat.cast_pos.mpr pp
  have qr : 0<(q:ℝ) := Nat.cast_pos.mpr qpos
  have quo : (1:ℝ)≤x/(p:ℝ) :=
    (one_le_div pr).mpr ((Nat.cast_le.mpr pX).trans (Nat.floor_le (edge0 q)))
  have Cp : 0<C := by
    by_contra! h
    have cz : C=0 := Nat.eq_zero_of_le_zero h
    have bound := Nat.lt_floor_add_one (x/(p:ℝ))
    change x/(p:ℝ)<(C:ℝ)+1 at bound
    simp only [cz,Nat.cast_zero,zero_add] at bound
    exact (not_lt_of_ge quo) bound
  have ar : 0<(A:ℝ) := Nat.cast_pos.mpr Ap
  have cr : 0<(C:ℝ) := Nat.cast_pos.mpr Cp
  have Alb : R/(2*(l:ℝ))≤A := calc
    _ = X/2 := by rw [Xform]; ring
    _ ≤ _ := halfFloor (x:=X) Ap
  have Aub : (A:ℝ)≤R/(l:ℝ) := (Nat.floor_le (edge0 l)).trans_eq Xform
  have Clb : R/(2*(q:ℝ)*p)≤C := calc
    _ = (x/(p:ℝ))/2 := by rw [xform]; ring
    _ ≤ _ := halfFloor (x:=x/(p:ℝ)) Cp
  have Cub : (C:ℝ)≤R/((q:ℝ)*p) := calc
    _ ≤ x/(p:ℝ) := Nat.floor_le (div_nonneg (edge0 q) pr.le)
    _ = _ := by rw [xform,div_div]
  have plr : (p:ℝ)≤2*l := by exact_mod_cast pl
  have llr : (l:ℝ)≤2*p := by exact_mod_cast ll
  have ratioLower : (q:ℝ)/4≤(A:ℝ)/C := by
    apply (le_div_iff₀ cr).mpr
    calc
      _ ≤ (q:ℝ)/4*(R/((q:ℝ)*p)) := mul_le_mul_of_nonneg_left Cub (div_nonneg qr.le (by norm_num))
      _ = R/(4*(p:ℝ)) := by field_simp [qr.ne',pr.ne'] <;> ring
      _ ≤ R/(2*(l:ℝ)) := div_le_div_of_nonneg_left Rpos (by positivity) (by linarith only [llr])
      _ ≤ _ := Alb
  have ratioUpper : (A:ℝ)/C≤4*(q:ℝ) := by
    apply (div_le_iff₀ cr).mpr
    calc
      _ ≤ R/(l:ℝ) := Aub
      _ ≤ R/((p:ℝ)/2) := div_le_div_of_nonneg_left Rpos (half_pos pr) (by linarith only [plr])
      _ = (4*(q:ℝ))*(R/(2*(q:ℝ)*p)) := by field_simp [qr.ne',pr.ne'] <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left Clb (by positivity)
  have qge : (1:ℝ)≤(q:ℝ)/4 := (le_div_iff₀ (by norm_num)).mpr
    (by rw [one_mul]; exact_mod_cast q4)
  have j0 : 0≤J := log_nonneg (qge.trans ratioLower)
  have qlog : log (q:ℝ)≤Y := log_le_log qr (Nat.cast_le.mpr qh)
  have Y4 : log (4:ℝ)≤Y := (log_le_log (by norm_num) (Nat.cast_le.mpr q4)).trans qlog
  have y0 : 0<Y := (log_pos (by norm_num : (1:ℝ)<4)).trans_le Y4
  have Jy : J≤2*Y := by
    have t:=log_le_log (div_pos ar cr) ratioUpper
    rw [log_mul (by norm_num : (4:ℝ)≠0) qr.ne'] at t
    linarith only [t,qlog,Y4]
  have a0 : 0≤rootScale N := rpow_nonneg (zero_le_one.trans geo.1) _
  have hg : H N≤20*Y := by nlinarith only [yl,y0]
  have wg : Y≤20*ShortDescent.work N := by
    change Y≤20*workScale N
    linarith only [yh,y0]
  obtain ⟨wide,large,uY,Yu,_,beta,tilt⟩ := saddle f u (by change rootScale N≤20*u; linarith only [lo,a0])
    (by change u≤20*rootScale N; linarith only [hi,a0]) hg wg
  have u64 : 64≤u := (le_max_right _ _).trans large
  have lg : 2≤TiltedPrimeBand.L u := by
    have t:=log_le_log (by norm_num : (0:ℝ)<512) (show 512≤8*u by linarith only [u64])
    rw [show (512:ℝ)=2^9 by norm_num,log_pow] at t
    norm_num only [Nat.cast_ofNat] at t
    exact (show (2:ℝ)≤9*0.6931471803 by norm_num).trans
      ((mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (by norm_num : (0:ℝ)≤9)).trans t)
  have span : |J|≤Y*(TiltedPrimeBand.L u)^5/2 := by
    rw [abs_of_nonneg j0]
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) lg 5) y0.le
    nlinarith only [Jy,h,y0]
  have eqβ : SmoothRatios.saddle f (u*levelY f)=FixedContentBand.beta f A 1 := by
    unfold FixedContentBand.beta
    congr 1
    change (log ((A:ℝ)/((1:ℕ):ℝ))/Y)*Y=log ((A:ℝ)/((1:ℕ):ℝ))
    exact div_mul_cancel₀ _ y0.ne'
  rw [eqβ] at beta tilt
  have g0 : 0≤1-FixedContentBand.beta f A 1 := sub_nonneg.mpr beta
  have tbound : (1-FixedContentBand.beta f A 1)*J≤64*TiltedPrimeBand.L u := by
    have h := mul_le_mul_of_nonneg_left Jy g0
    change (1-FixedContentBand.beta f A 1)*Y≤32*TiltedPrimeBand.L u at tilt
    nlinarith only [h,tilt]
  have r : RadialReferenceCharge.RangeAt u₀ J (64*TiltedPrimeBand.L u) f A C 1 :=
    ⟨by decide,Cp,(le_max_left _ _).trans large,uY,Yu,span,tbound⟩
  have upper:=radial f A C 1 (64*TiltedPrimeBand.L u) wide Ap Cp r
  have dp := zero_lt_one.trans_le geo.1
  have ylog : TiltedPrimeBand.L u≤log 24+(1/3:ℝ)*log (D N) := by
    have t : 8*u≤24*(D N)^(1/3:ℝ) := by
      change 8*u≤24*rootScale N
      linarith only [hi,a0]
    have h:=log_le_log (by positivity : 0<8*u) t
    rw [log_mul (by norm_num : (24:ℝ)≠0) (rpow_pos_of_pos dp _).ne'] at h
    change log (8*u)≤log 24+log ((D N)^(1/3:ℝ)) at h
    rwa [log_rpow dp] at h
  have dlarge : 3000≤log (D N) := by
    have h:=log_le_log (exp_pos 3000) huge
    rwa [log_exp] at h
  have cost : exp (4+64*TiltedPrimeBand.L u)≤(D N)^(22:ℝ) := by
    rw [rpow_def_of_pos dp,exp_le_exp]
    have h:=log_le_sub_one_of_pos (by norm_num : (0:ℝ)<24)
    nlinarith only [h,ylog,dlarge]
  exact (floorReference f p x Cp).trans (upper.trans
    (mul_le_mul_of_nonneg_right cost (PhysicalPointTest.refNonneg (.ordinary : PhysicalPointTest.Request f) A 1)))

end LateInternalCrossMark
