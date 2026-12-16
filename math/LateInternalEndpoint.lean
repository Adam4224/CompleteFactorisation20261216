module

public import LateInternalGeometry
public import LateInternalSizeReserve
public import MainInternalSharpDensity

@[expose] public section

/-! Astra 6.2. Actual uniform radius and retained ordinary density for
every internal depth of the rounded late schedule. -/
noncomputable section
namespace LateInternalEndpoint

open Filter Real IntegerInputScales FifthWindowCase
open FifthIncomingNormalization (M)
open FifthOwnRationalPopulation (rootScale scaleTop workScale workTop timeTop)
open FifthHighBoxes (E)
open NativeLateMainSchedule LateInternalGeometry
open NativeLateMainDenominator (outer)
open scoped Topology
set_option maxRecDepth 20000
set_option maxHeartbeats 7000000

theorem sigmaLog (k : ℕ) {N : ℕ} (large : 64≤N.size) :
    log (sigma k N:ℝ)=2*log (width k N (topBits N):ℝ)+10*log (N.size:ℝ) := by
  unfold sigma
  push_cast
  have w : 0<(width k N (topBits N):ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have j : 0<(N.size:ℝ) := Nat.cast_pos.mpr ((by decide : 0<64).trans_le large)
  rw [log_mul (pow_pos w 2).ne' (pow_pos j 10).ne',log_pow,log_pow]
  norm_num

theorem widthCaps (k N e : ℕ) :
    log (width k N e:ℝ)≤((5001/10000:ℝ)*e+(5099/10000:ℝ)*lower k N+1)*log 2 ∧
    E e≤2*log (width k N e:ℝ) := by
  refine ⟨?_,eToWidth k N e⟩
  rw [widthLog]
  exact mul_le_mul_of_nonneg_right (widthRound e (lower k N)).2 (log_nonneg (by norm_num))

theorem cutBounds {k : ℕ} (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop,∀e : ℕ,cut k N e≤e → e≤upper k N →
      (24/25:ℝ)*H N≤E (cut k N e) ∧ E (cut k N e)≤workScale N ∧
      ((5001/10000:ℝ)*e+(5099/10000:ℝ)*lower k N+
        NativeLateMainSchedule.interior k*timeBits N)*log 2≤theta N e*E (cut k N e) := by
  filter_upwards [reserveReady late,workTop.eventually_ge_atTop 0] with N ready wp
  intro e he hU
  have b : lower k N≤cut k N e:=le_max_left _ _
  have hi := ready.2.2.2.2.2.2
  refine ⟨ready.2.2.2.2.2.1.trans (Emono b),
    (Emono (he.trans hU)).trans (hi.trans (by linarith only [wp])),?_⟩
  have p : 0<theta N e:=by unfold theta;split <;> norm_num
  have L : proposal k N e (theta N e)≤(cut k N e:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have A := (div_le_iff₀ p).mp L
  have R := mul_le_mul_of_nonneg_right A (log_nonneg (by norm_num : 1≤(2:ℝ)))
  change _≤_ at R
  unfold E
  exact R.trans_eq (by ring)

theorem outerRange {k : ℕ} (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop,∀(e q h b : ℕ) (t : ℝ),lower k N≤e → e≤upper k N →
    cut k N e≤e → 0<q → q≤2^e → 0<h → h≤M N*width k N e →
    (width k N e:ℝ)/2≤b → b≤width k N e → 0≤t → t≤1 →
    let X := outer k N q h b t
    let Y := E (cut k N e)
    0<X ∧ (rootScale N/4)*Y≤log X ∧
      log X≤(mainDegree N:ℝ)*(theta N e*Y) ∧ log X≤((289/100:ℝ)*rootScale N)*Y := by
  filter_upwards [MainInternalPhysicalScale.bounds,cutBounds late,LateInternalSizeReserve.paid late,scaleTop.eventually_ge_atTop 10000,timeTop.eventually_ge_atTop 10000,
    InputDegreeScale.sizeTop.eventually_ge_atTop 64] with N data cuts paid ax Hbig large
  intro e q h b t _lo hi ne qp qhi hp hh bL bU t0 t1 X Y
  let x := rootScale N
  let W := workScale N
  let d : ℝ := mainDegree N
  let V := width k N e
  have xp : 0<x := by linarith only [ax]
  have wp : 0<W := mul_pos xp (by linarith only [Hbig] : 0<H N)
  have v0 : 0<(V:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have bp : 0<b := Nat.cast_pos.mp ((half_pos v0).trans_le bL)
  have b0 : 0<(b:ℝ) := Nat.cast_pos.mpr bp
  have q0 : 0<(q:ℝ) := Nat.cast_pos.mpr qp
  have h0 : 0<(h:ℝ) := Nat.cast_pos.mpr hp
  have mp : 0<(M N:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (fun hz => by rw [hz,zero_mul] at hh;exact not_le_of_gt hp hh))
  have dp : 0<mainDegree N := (by decide : 0<3).trans_le (ActualFieldDegree.rounding _).2.1
  have d1 : 1≤d := Nat.one_le_cast.mpr dp
  have l0 := log_nonneg (by norm_num : (1:ℝ)≤2)
  have l1 : log 2≤1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have leQ : log (q:ℝ)≤(e:ℝ)*log 2 := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat,log_pow] using log_le_log q0 (Nat.cast_le.mpr qhi)
  obtain ⟨Ylo,_,rec⟩ := cuts e ne hi
  change (24/25:ℝ)*H N≤Y at Ylo
  change _≤theta N e*Y at rec
  have Yp : 0<Y := by linarith only [Ylo,Hbig]
  have htop := log_le_log h0 (Nat.cast_le.mpr hh)
  rw [Nat.cast_mul,log_mul mp.ne' v0.ne'] at htop
  have bh := log_le_log b0 (Nat.cast_le.mpr bU)
  have bl := log_le_log (half_pos v0) bL
  rw [log_div v0.ne' (by norm_num)] at bl
  have r1 := FifthHighEndpoint.rowLower dp t
  have rl := log_nonneg r1
  have ru := log_le_log (zero_lt_one.trans_le r1) (FifthHighEndpoint.rowUpper dp t0 t1)
  have ⟨Xp,exactX⟩ := NativeLateMainDenominator.outerLog (k:=k) large hp bp qp (t:=t)
  rw [Nat.cast_sub dp,Nat.cast_one] at exactX
  change log X=log 8+11*log (N.size:ℝ)+log (sigma k N:ℝ)+log (h:ℝ)+(d-1)*log (b:ℝ)+
    log ‖EvaluationPlane.row (mainDegree N) t‖-log (q:ℝ) at exactX
  have cap := mul_le_mul_of_nonneg_left bh (sub_nonneg.mpr d1)
  have floor := mul_le_mul_of_nonneg_left bl (sub_nonneg.mpr d1)
  have wh := widthCaps k N e
  have vcap := mul_le_mul_of_nonneg_left wh.1 (zero_le_one.trans d1)
  have qlog := leQ.trans wh.2
  have yy : Y≤2*log (V:ℝ) := (Emono ne).trans wh.2
  have dt : 3≤d := Nat.cast_le.mpr (ActualFieldDegree.rounding _).2.1
  have yr := mul_le_mul_of_nonneg_left yy (sub_nonneg.mpr dt)
  have pv : 0≤log (width k N (topBits N):ℝ) := log_nonneg (Nat.one_le_cast.mpr (Nat.pow_pos (by decide)))
  have ls : 0≤log (N.size:ℝ) := log_nonneg (Nat.one_le_cast.mpr ((by decide : 1≤64).trans large))
  have lq := log_nonneg (Nat.one_le_cast.mpr qp)
  have lh := log_nonneg (Nat.one_le_cast.mpr hp)
  have xY := mul_le_mul_of_nonneg_right data.degreeLow Yp.le
  have xBigY := mul_le_mul_of_nonneg_right ax Yp.le
  have xBigH := mul_le_mul_of_nonneg_left Hbig xp.le
  have xYlo := mul_le_mul_of_nonneg_left Ylo xp.le
  have dlog := mul_le_mul_of_nonneg_left l1 (zero_le_one.trans d1)
  have dl : (mainDegree N:ℝ)=d := rfl
  rw [sigmaLog k large] at exactX
  refine ⟨Xp,?_,?_⟩
  · nlinarith only [floor,yr,rl,qlog,exactX,pv,ls,lh,log_nonneg (by norm_num : (1:ℝ)≤8),
      xY,dl,data.degreeHigh,xBigY,xBigH,xYlo,dlog,l0]
  · have pay := mul_le_mul_of_nonneg_left rec (zero_le_one.trans d1)
    have θhi : theta N e≤69/20 := by unfold theta;split <;> norm_num
    have tmax := mul_le_mul_of_nonneg_right θhi Yp.le
    have dmax := mul_le_mul_of_nonneg_left tmax (zero_le_one.trans d1)
    have maxi := mul_le_mul_of_nonneg_right data.degreeHigh Yp.le
    change d*Y≤(8301/10000:ℝ)*x*Y at maxi
    change log ‖EvaluationPlane.row (mainDegree N) t‖≤log d at ru
    change (d-1)*log (b:ℝ)≤(d-1)*log (V:ℝ) at cap
    have baseBound : log X≤(log 8+21*log (N.size:ℝ)+log d)+2*log (width k N (topBits N):ℝ)+
        log (M N:ℝ)+d*log (V:ℝ) := by
      linarith only [exactX,ru,lq,htop,cap]
    have recurrence : d*log (V:ℝ)≤d*(theta N e*Y)-d*NativeLateMainSchedule.interior k*E (timeBits N)+d*log 2 := by
      unfold E at *
      linarith only [vcap,pay]
    have sharp : log X≤d*(theta N e*Y) := by
      change log 8+21*log (N.size:ℝ)+log d+d*log 2+2*log (width k N (topBits N):ℝ)+
        log (M N:ℝ)≤d*NativeLateMainSchedule.interior k*E (timeBits N) at paid
      linarith only [baseBound,recurrence,paid]
    refine ⟨sharp,?_⟩
    linarith only [sharp,dmax,maxi,(mul_pos xp Yp).le]
/-- For a fixed radial depth, all integer cell endpoints and the outer
anchor have the sharp ordinary density floor; the next exponent is the printed ceiling. -/
theorem retained {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (C : ℝ) (C0 : 0≤C) : ∀ᶠ N : ℕ in atTop,
    ∀(e q h b : ℕ) (t l : ℝ),lower k N≤e → e≤upper k N → cut k N e≤e →
    0<q → q≤2^e → 0<h → h≤M N*width k N e →
    (width k N e:ℝ)/2≤b → b≤width k N e → 0≤t → t≤1 →
    let X := outer k N q h b t
    let Y := E (cut k N e)
    let y : ℕ := 2^cut k N e
    X/(2*(y:ℝ)^C)≤l → l≤X →
    let z := ⌊l⌋₊
    let u := log (z:ℝ)/Y
    13≤z ∧ rootScale N/10≤u ∧ u≤(289/100:ℝ)*rootScale N ∧
      exp (-(965/1000:ℝ)*H N)≤SmoothRatios.Ψ y z/z := by
  filter_upwards [outerRange late,cutBounds late,MainInternalSharpDensity.density rh,
    reserveReady late,scaleTop.eventually_ge_atTop (1000*(C+1)),
    timeTop.eventually_ge_atTop 100] with N physical cuts density ready big Hbig
  intro e q h b t l lo hi ne qp qhi hp hhi bL bU t0 t1 X Y y near far z u
  obtain ⟨Xp,first,_,last⟩ := physical e q h b t lo hi ne qp qhi hp hhi bL bU t0 t1
  obtain ⟨Yl,Yh,_⟩ := cuts e ne hi
  let a := rootScale N
  have Ylarge : 50≤Y := by linarith only [Yl,Hbig]
  have Yp : 0<Y := by linarith only [Ylarge]
  have ye : log (y:ℝ)=Y := by simp only [y,Y,E,Nat.cast_pow,Nat.cast_ofNat,log_pow]
  have yp : 0<(y:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide : 0<2))
  have p := mul_pos (by norm_num : (0:ℝ)<2) (rpow_pos_of_pos yp C)
  have lp := (div_pos Xp p).trans_le near
  have lbound := log_le_log (div_pos Xp p) near
  rw [log_div Xp.ne' p.ne',log_mul (by norm_num) (rpow_pos_of_pos yp C).ne',log_rpow yp,ye] at lbound
  change log X-(log 2+C*Y)≤log l at lbound
  have l1 : log 2≤1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have bige := mul_le_mul_of_nonneg_right big Yp.le
  have cy := mul_nonneg C0 Yp.le
  change a/4*Y≤log X at first
  change 1000*(C+1)*Y≤a*Y at bige
  have two : 2≤l := (log_le_log_iff (by norm_num) lp).mp (by nlinarith only [first,lbound,bige,cy,Ylarge,l1])
  have half : l/2≤(z:ℝ) := by
    have h := Nat.lt_floor_add_one l
    change l<(z:ℝ)+1 at h
    linarith only [two,h]
  have zpos := (half_pos lp).trans_le half
  have low := log_le_log (half_pos lp) half
  rw [log_div lp.ne' (by norm_num)] at low
  have lg : a/10*Y≤log (z:ℝ) := by nlinarith only [low,first,lbound,bige,cy,Ylarge,l1]
  have z13 : (13:ℝ)≤z := (log_le_log_iff (by norm_num) zpos).mp (by
    nlinarith only [lg,bige,cy,Ylarge,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<13)])
  have lower : a/10≤u := (le_div_iff₀ Yp).mpr lg
  have upper : u≤(289/100:ℝ)*a := (div_le_iff₀ Yp).mpr
    ((log_le_log zpos ((Nat.floor_le lp.le).trans far)).trans last)
  have indexId : (z:ℝ)=exp (u*Y) := by
    change (z:ℝ)=exp ((log (z:ℝ)/Y)*Y)
    rw [div_mul_cancel₀ _ Yp.ne',exp_log zpos]
  exact ⟨by exact_mod_cast z13,lower,upper,density (cut k N e) z u (ready.2.2.1.trans (le_max_left _ _))
    (Nat.cast_pos.mp zpos) (by linarith only [lower]) upper (by rw [ye];exact Yl) (by rw [ye];exact Yh) (by rw [ye];exact indexId)⟩


end LateInternalEndpoint
#print axioms LateInternalEndpoint.retained
