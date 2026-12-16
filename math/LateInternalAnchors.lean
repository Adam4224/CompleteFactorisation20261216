module

public import LateInternalEndpoint
public import OriginalMainCalibration

@[expose] public section

/-! Astra 6.2. Divided smoothness anchors at the actual deep main radius
for every prime in a complete physical parent band. -/
noncomputable section
namespace LateInternalAnchors

open Filter Real IntegerInputScales FifthWindowCase
open FifthIncomingNormalization (M)
open FifthOwnRationalPopulation (rootScale scaleTop workScale workTop timeTop)
open FifthHighBoxes (E)
open NativeLateMainSchedule LateInternalGeometry LateInternalEndpoint
open NativeLateMainDenominator (outer)
open scoped Topology
set_option maxRecDepth 20000
set_option maxHeartbeats 7000000

theorem dividedAnchors {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (C : ℝ) (C0 : 0≤C) :
    ∀ᶠ N : ℕ in atTop,∀(e q h b p : ℕ) (t l : ℝ),
    lower k N≤e → e≤upper k N → cut k N e≤e →
    0<q → q≤2^e → 0<h → h≤M N*width k N e →
    (width k N e:ℝ)/2≤b → b≤width k N e → 0≤t → t≤1 →
    0<p → p≤2^e →
    let X := outer k N q h b t
    let z := ⌊l⌋₊
    X/(2*(((2^cut k N e:ℕ):ℝ)^C))≤l → l≤X →
    let u := FixedContentBand.index (cut k N e) z p
    0<z ∧ p≤z ∧ rootScale N≤10*u ∧ u≤(289/100:ℝ)*rootScale N ∧
    exp (-(9655/10000:ℝ)*H N)≤FixedContentBand.dens (cut k N e) z p := by
  filter_upwards [outerRange late,cutBounds late,MainInternalSharpDensity.density rh,
    reserveReady late,scaleTop.eventually_ge_atTop (1000*(C+10)),
    timeTop.eventually_ge_atTop 4000] with N physical cuts density ready aBig hBig
  intro e q h b p t l elo ehi nextLe qp qY hp hV bL bU t0 t1 pp pY X z lo hi u
  let e' := cut k N e
  let Y := E (cut k N e)
  let a := rootScale N
  let v : ℝ := (z:ℝ)/p
  let s : ℕ := ⌊v⌋₊
  obtain ⟨Xp,XL,_,XU⟩ := physical e q h b t elo ehi nextLe qp qY hp hV bL bU t0 t1
  obtain ⟨YL,YU,form⟩ := cuts e nextLe ehi
  have Y1 : 1≤Y := by
    change (24/25:ℝ)*H N≤Y at YL
    linarith only [YL,hBig]
  have Yp := zero_lt_one.trans_le Y1
  have yEq : log ((2^e':ℕ):ℝ)=Y := by simp only [E,Y,e',Nat.cast_pow,Nat.cast_ofNat,log_pow]
  have yp : 0<(((2^e':ℕ):ℝ)) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have lp : 0<l := (div_pos Xp (mul_pos (by norm_num) (rpow_pos_of_pos yp C))).trans_le lo
  have lLog := log_le_log (div_pos Xp (mul_pos (by norm_num) (rpow_pos_of_pos yp C))) lo
  rw [log_div Xp.ne' (mul_pos (by norm_num) (rpow_pos_of_pos yp C)).ne',
    log_mul (by norm_num) (rpow_pos_of_pos yp C).ne',log_rpow yp,yEq] at lLog
  change log X-(log 2+C*Y)≤log l at lLog
  change (a/4)*Y≤log X at XL
  change log X≤(289/100:ℝ)*a*Y at XU
  change 1000*(C+10)≤a at aBig
  have slack : 20*(C+10)≤a := by linarith only [C0,aBig]
  have kY := mul_le_mul_of_nonneg_right slack Yp.le
  have log2 : log 2≤1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have l2 : 2≤l := (log_le_log_iff (by norm_num) lp).mp (by
    nlinarith only [lLog,XL,kY,mul_le_mul_of_nonneg_left Y1 (by norm_num : (0:ℝ)≤10),C0,log2])
  have zHalf : l/2≤(z:ℝ) := by
    have b := Nat.lt_floor_add_one l
    change l<(z:ℝ)+1 at b
    linarith only [l2,b]
  have zr := (half_pos lp).trans_le zHalf
  have zlog := log_le_log (half_pos lp) zHalf
  rw [log_div lp.ne' (by norm_num)] at zlog
  have pr : 0<(p:ℝ) := Nat.cast_pos.mpr pp
  have pLog : log (p:ℝ)≤7*Y := by
    have a := log_le_log pr (Nat.cast_le.mpr pY)
    rw [Nat.cast_pow,Nat.cast_ofNat,log_pow] at a
    have l0 := log_nonneg (by norm_num : (1:ℝ)≤2)
    have θhi : theta N e≤69/20 := by unfold theta;split <;> norm_num
    have first := mul_le_mul_of_nonneg_right θhi Yp.le
    change theta N e*Y≤(69/20:ℝ)*Y at first
    have b₁ : 0≤((5099/10000:ℝ)*lower k N)*log 2 := mul_nonneg (by positivity) l0
    have b₂ : 0≤(NativeLateMainSchedule.interior k*(timeBits N:ℝ))*log 2 :=
      mul_nonneg (mul_nonneg (interiorRange late).1 (Nat.cast_nonneg _)) l0
    change ((5001/10000:ℝ)*e+(5099/10000:ℝ)*lower k N+NativeLateMainSchedule.interior k*timeBits N)*log 2≤theta N e*Y at form
    nlinarith only [a,b₁,b₂,first,form,Yp.le]
  have vp : 0<v := div_pos zr pr
  have vLog : log v=log (z:ℝ)-log (p:ℝ) := log_div zr.ne' pr.ne'
  have v2 : 2≤v := (log_le_log_iff (by norm_num) vp).mp (by
    nlinarith only [zlog,lLog,XL,kY,pLog,vLog,Y1,log2,mul_nonneg C0 Yp.le])
  have sHalf : v/2≤(s:ℝ) := by
    have b := Nat.lt_floor_add_one v
    change v<(s:ℝ)+1 at b
    linarith only [b,v2]
  have sr := (half_pos vp).trans_le sHalf
  have slog := log_le_log (half_pos vp) sHalf
  rw [log_div vp.ne' (by norm_num)] at slog
  have low : (a/10)*Y≤log (s:ℝ) := by
    nlinarith only [slog,zlog,lLog,XL,kY,pLog,vLog,Y1,log2,mul_nonneg C0 Yp.le]
  have zs : (z:ℝ)≤X := (Nat.floor_le lp.le).trans hi
  have zx := log_le_log zr zs
  have vlogU : log v≤(289/100:ℝ)*a*Y := by
    linarith only [XU,zx,vLog,log_natCast_nonneg p]
  have les := log_le_log sr (Nat.floor_le vp.le)
  have high : log (s:ℝ)≤(289/100:ℝ)*a*Y := les.trans vlogU
  have su : 0<s := Nat.cast_pos.mp sr
  have zx' : 0<z := Nat.cast_pos.mp zr
  have bit : 64≤e' := ready.2.2.1.trans (le_max_left _ _)
  let u' := log (s:ℝ)/Y
  have id : u'*Y=log (s:ℝ) := div_mul_cancel₀ _ Yp.ne'
  have lower : a≤10*u' := le_of_mul_le_mul_right (by linarith only [id,low,mul_assoc (10:ℝ) u' Y]) Yp
  have upper : u'≤(289/100:ℝ)*a := le_of_mul_le_mul_right (by linarith only [id,high]) Yp
  have word : (s:ℝ)=exp (u'*log (((2^e':ℕ):ℝ))) := by
    rw [yEq]
    rw [id,exp_log sr]
  have source := density e' s u' bit su lower upper (by rw [yEq];exact YL) (by rw [yEq];exact YU) word
  have floors : SmoothRatios.Ψ (2^e') s=SmoothRatios.Ψ (2^e') v := by simp [SmoothRatios.Ψ,s]
  rw [floors] at source
  have densityV : exp (-(965/1000:ℝ)*H N)/2≤SmoothRatios.Ψ (2^e') v/v := by
    have b := mul_le_mul_of_nonneg_left sHalf (exp_pos (-(965/1000:ℝ)*H N)).le
    exact (le_div_iff₀ vp).mpr (by linarith only [b,(le_div_iff₀ sr).mp source])
  have loss : exp (-(9655/10000:ℝ)*H N)≤exp (-(965/1000:ℝ)*H N)/2 := by
    rw [←exp_log (by norm_num : (0:ℝ)<2),←exp_sub,exp_le_exp]
    linarith only [log2,hBig]
  have ueq : u*Y=log v := by
    change (log v/log ((2^e':ℕ):ℝ))*Y=log v
    rw [yEq]
    exact div_mul_cancel₀ _ Yp.ne'
  have few : p≤z := Nat.cast_le.mp ((one_le_div pr).mp (v2.trans' (by norm_num : (1:ℝ)≤2)))
  refine ⟨zx',few,?_,?_,loss.trans densityV⟩
  · have between : u'≤u := le_of_mul_le_mul_right (by linarith only [id,ueq,les]) Yp
    exact lower.trans (mul_le_mul_of_nonneg_left between (by norm_num : (0:ℝ)≤10))
  · exact le_of_mul_le_mul_right (by linarith only [ueq,vlogU]) Yp


end LateInternalAnchors
#print axioms LateInternalAnchors.dividedAnchors
