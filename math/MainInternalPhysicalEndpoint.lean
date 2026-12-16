module

public import MainInternalPhysicalScale
public import Mathlib.Data.Nat.Size
public import MainInternalSharpDensity
public import FifthHighEndpoint

@[expose] public section

/-! Astra 6.2. Actual retained algebraic endpoints of the original high and low main boxes. -/
noncomputable section
namespace MainInternalPhysicalEndpoint
open Filter Real IntegerInputScales FifthWindowCase FifthIncomingNormalization MainInternalRational MainInternalPhysicalScale
open FifthOwnRationalPopulation (rootScale workScale scaleTop workTop timeTop)
open scoped Classical Topology
set_option maxRecDepth 7000
set_option maxHeartbeats 1400000

def next (N e : ℕ) (θ : ℝ) := ShortDescent.proposed N e θ
def logCut (N e : ℕ) (θ : ℝ) := log (((2^next N e θ:ℕ):ℝ))

private theorem widthLog {N e : ℕ} :
    log (internalWidth N e:ℝ)≤((5001/10000:ℝ)*e+(5099/10000:ℝ)*baseBits N+1)*log 2 ∧
    (e:ℝ)*log 2≤2*log (internalWidth N e:ℝ) := by
  let b := boxBits e (baseBits N)
  have up : 10000*b≤5001*e+5099*baseBits N+10000 := by dsimp [b,boxBits];omega
  have lo : e≤2*b := by dsimp [b,boxBits];omega
  have ru : (10000:ℝ)*b≤5001*(e:ℝ)+5099*(baseBits N:ℝ)+10000 := by exact_mod_cast up
  have rl : (e:ℝ)≤2*(b:ℝ) := by exact_mod_cast lo
  have id : log (internalWidth N e:ℝ)=(b:ℝ)*log 2 := by simp only [internalWidth,FifthHighBoxes.width,b,Nat.cast_pow,Nat.cast_ofNat,log_pow]
  rw [id]
  have l0 := log_nonneg (by norm_num : (1:ℝ)≤2)
  exact ⟨mul_le_mul_of_nonneg_right (by linarith only [ru]) l0,
    (mul_le_mul_of_nonneg_right rl l0).trans_eq (by ring)⟩

theorem cutBounds : ∀ᶠ N : ℕ in atTop,∀e : ℕ,∀θ : ℝ, 0<θ → next N e θ≤e → e≤firstBits N →
    (24/25:ℝ)*H N≤logCut N e θ ∧ logCut N e θ≤workScale N ∧
    ((5001/10000:ℝ)*e+(5099/10000:ℝ)*baseBits N+FifthWindowCase.interior*timeBits N)*log 2≤θ*logCut N e θ := by
  filter_upwards [terminalLog,FifthChildRationalPopulation.childExponent,workTop.eventually_ge_atTop 1] with N bot child large
  intro e θ θ0 le hi
  let b := next N e θ
  have p : 0<((2^baseBits N:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have blo : baseBits N≤b := le_max_left _ _
  have btop : b≤firstBits N := le.trans hi
  have Bp : 0<((2^b:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have low := bot.trans (log_le_log p (Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide : 0<2) blo)))
  have upper := (log_le_log Bp (Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide : 0<2) btop))).trans child.2.1
  refine ⟨low,upper.trans (by linarith only [large]),?_⟩
  let F := (5001/10000:ℝ)*e+(5099/10000:ℝ)*baseBits N+FifthWindowCase.interior*timeBits N
  have z : F/θ≤(b:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have z' := mul_le_mul_of_nonneg_right ((div_le_iff₀ θ0).mp z) (log_nonneg (by norm_num : (1:ℝ)≤2))
  have id : logCut N e θ=(b:ℝ)*log 2 := by simp only [logCut,b,Nat.cast_pow,Nat.cast_ofNat,log_pow]
  rw [id]
  exact z'.trans_eq (by ring)

theorem outerRange :
    ∀ᶠ N : ℕ in atTop,∀(e q h b : ℕ) (θ t : ℝ),baseBits N≤e → e≤firstBits N →
    0<θ → θ≤69/20 → next N e θ≤e → 0<q → q≤2^e → 0<h → h≤M N*internalWidth N e →
    (internalWidth N e:ℝ)/2≤b → b≤ internalWidth N e → 0≤t → t≤1 →
    let X := ShortScorePhysicalWidth.outer N q h b t
    let Y := logCut N e θ
    0<X ∧ (rootScale N/4)*Y≤log X ∧ log X≤((289/100:ℝ)*rootScale N)*Y := by
  filter_upwards [bounds,cutBounds,scaleTop.eventually_ge_atTop 10000,timeTop.eventually_ge_atTop 10000,
    baseTop.eventually_ge_atTop 32,eventually_gt_atTop (0:ℕ)] with N data cuts ax Hbig bot np
  intro e q h b θ t lo hi θp θhi ne qp qhi hp hh bL bU t0 t1 X Y
  let x := rootScale N
  let W := workScale N
  let d : ℝ := mainDegree N
  let V := internalWidth N e
  have xp : 0<x := by linarith only [ax]
  have wp : 0<W := mul_pos xp (by linarith only [Hbig] : 0<H N)
  have v32 : 32≤V := bot.trans (widthRange lo hi).1
  have v0 : 0<(V:ℝ) := Nat.cast_pos.mpr ((by decide : 0<32).trans_le v32)
  have bp : 0<b := Nat.cast_pos.mp ((half_pos v0).trans_le bL)
  have b0 : 0<(b:ℝ) := Nat.cast_pos.mpr bp
  have q0 : 0<(q:ℝ) := Nat.cast_pos.mpr qp
  have h0 : 0<(h:ℝ) := Nat.cast_pos.mpr hp
  have mp : 0<(M N:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (fun hz => by rw [hz,zero_mul] at hh;omega))
  have dp : 0<mainDegree N := (by decide : 0<3).trans_le (ActualFieldDegree.rounding _).2.1
  have d1 : 1≤d := Nat.one_le_cast.mpr dp
  have l0 := log_nonneg (by norm_num : (1:ℝ)≤2)
  have l1 : log 2≤1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have leQ : log (q:ℝ)≤(e:ℝ)*log 2 := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat,log_pow] using log_le_log q0 (Nat.cast_le.mpr qhi)
  obtain ⟨Ylo,_,rec⟩ := cuts e θ θp ne hi
  change (24/25:ℝ)*H N≤Y at Ylo
  change _≤θ*Y at rec
  have Yp : 0<Y := by linarith only [Ylo,Hbig]
  have htop := log_le_log h0 (Nat.cast_le.mpr hh)
  rw [Nat.cast_mul,log_mul mp.ne' v0.ne'] at htop
  have bh := log_le_log b0 (Nat.cast_le.mpr bU)
  have bl := log_le_log (half_pos v0) bL
  rw [log_div v0.ne' (by norm_num)] at bl
  have r1 := FifthHighEndpoint.rowLower dp t
  have rl := log_nonneg r1
  have ru := log_le_log (zero_lt_one.trans_le r1) (FifthHighEndpoint.rowUpper dp t0 t1)
  have ⟨Xp,exactX⟩ := FifthHighEndpoint.outerLog (N:=N) np qp hp bp (t:=t)
  rw [Nat.cast_sub dp,Nat.cast_one] at exactX
  change log X=log 8+21*log (N.size:ℝ)+2*log (parentV N:ℝ)+log (h:ℝ)+(d-1)*log (b:ℝ)+
    log ‖EvaluationPlane.row (mainDegree N) t‖-log (q:ℝ) at exactX
  have cap := mul_le_mul_of_nonneg_left bh (sub_nonneg.mpr d1)
  have floor := mul_le_mul_of_nonneg_left bl (sub_nonneg.mpr d1)
  have wh := widthLog (N:=N) (e:=e)
  have vcap := mul_le_mul_of_nonneg_left wh.1 (zero_le_one.trans d1)
  have qlog := leQ.trans wh.2
  have yy : Y≤2*log (V:ℝ) := by
    have bnd := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ne : (next N e θ:ℝ)≤(e:ℝ)) l0
    change log (((2^next N e θ:ℕ):ℝ))≤_
    rw [Nat.cast_pow,Nat.cast_ofNat,log_pow]
    exact bnd.trans wh.2
  have dt : 3≤d := Nat.cast_le.mpr (ActualFieldDegree.rounding _).2.1
  have yr := mul_le_mul_of_nonneg_left yy (sub_nonneg.mpr dt)
  have pv : 0≤log (parentV N:ℝ) := log_nonneg (Nat.one_le_cast.mpr (Nat.pow_pos (by decide)))
  have ls : 0≤log (N.size:ℝ) := log_nonneg (Nat.one_le_cast.mpr (Nat.size_pos.mpr np))
  have lq := log_nonneg (Nat.one_le_cast.mpr qp)
  have lh := log_nonneg (Nat.one_le_cast.mpr hp)
  have xY := mul_le_mul_of_nonneg_right data.degreeLow Yp.le
  have xBigY := mul_le_mul_of_nonneg_right ax Yp.le
  have xBigH := mul_le_mul_of_nonneg_left Hbig xp.le
  have xYlo := mul_le_mul_of_nonneg_left Ylo xp.le
  have dlog := mul_le_mul_of_nonneg_left l1 (zero_le_one.trans d1)
  have dl : (mainDegree N:ℝ)=d := rfl
  refine ⟨Xp,?_,?_⟩
  · nlinarith only [floor,yr,rl,qlog,exactX,pv,ls,lh,log_nonneg (by norm_num : (1:ℝ)≤8),
      xY,dl,data.degreeHigh,xBigY,xBigH,xYlo,dlog,l0]
  · have pay := mul_le_mul_of_nonneg_left rec (zero_le_one.trans d1)
    have tmax := mul_le_mul_of_nonneg_right θhi Yp.le
    have dmax := mul_le_mul_of_nonneg_left tmax (zero_le_one.trans d1)
    have maxi := mul_le_mul_of_nonneg_right data.degreeHigh Yp.le
    have iCost := data.interiorCost
    have extra := data.overhead
    change (19008/10000:ℝ)*(x*H N)≤d*FifthWindowCase.interior*((timeBits N:ℝ)*log 2) at iCost
    change d*Y≤(8301/10000:ℝ)*x*Y at maxi
    change log 8+21*log (N.size:ℝ)+log d+d*log 2≤(2/1000:ℝ)*W at extra
    change log ‖EvaluationPlane.row (mainDegree N) t‖≤log d at ru
    change (d-1)*log (b:ℝ)≤(d-1)*log (V:ℝ) at cap
    have baseBound : log X≤(log 8+21*log (N.size:ℝ)+log d)+2*log (parentV N:ℝ)+log (M N:ℝ)+d*log (V:ℝ) := by
      linarith only [exactX,ru,lq,htop,cap]
    have recurrence : d*log (V:ℝ)≤d*(θ*Y)-d*FifthWindowCase.interior*((timeBits N:ℝ)*log 2)+d*log 2 := by
      linarith only [vcap,pay]
    have price : (log 8+21*log (N.size:ℝ)+log d+d*log 2)+2*log (parentV N:ℝ)+log (M N:ℝ)≤(1912/1000:ℝ)*W := by
      linarith only [extra,data.width,data.height]
    change (19008/10000:ℝ)*W≤_ at iCost
    have reduced : log X≤d*(θ*Y)+(112/10000:ℝ)*W := by linarith only [baseBound,recurrence,price,iCost]
    change log X≤d*(θ*Y)+(112/10000:ℝ)*(x*H N) at reduced
    change log X≤((289/100:ℝ)*x)*Y
    linarith only [reduced,dmax,maxi,xYlo,(mul_pos xp Yp).le]

/-- For a fixed radial depth, all integer cell endpoints and the outer
anchor have the sharp ordinary density floor; the next exponent is the printed ceiling. -/
theorem retained (rh : RiemannHypothesis) (C : ℝ) (C0 : 0≤C) : ∀ᶠ N : ℕ in atTop,
    ∀(e q h b : ℕ) (θ t l : ℝ),baseBits N≤e → e≤firstBits N → 0<θ → θ≤69/20 → next N e θ≤e →
    0<q → q≤2^e → 0<h → h≤M N*internalWidth N e →
    (internalWidth N e:ℝ)/2≤b → b≤ internalWidth N e → 0≤t → t≤1 →
    let X := ShortScorePhysicalWidth.outer N q h b t
    let Y := logCut N e θ
    let y : ℕ := 2^next N e θ
    X/(2*(y:ℝ)^C)≤l → l≤X →
    let z := ⌊l⌋₊
    let u := log (z:ℝ)/Y
    13≤z ∧ rootScale N/10≤u ∧ u≤(289/100:ℝ)*rootScale N ∧
      exp (-(965/1000:ℝ)*H N)≤SmoothRatios.Ψ y z/z := by
  filter_upwards [outerRange,cutBounds,MainInternalSharpDensity.density rh,
    FifthNumericalDebit.bitsTop.eventually_ge_atTop 64,scaleTop.eventually_ge_atTop (1000*(C+1)),
    timeTop.eventually_ge_atTop 100] with N physical cuts density bits big Hbig
  intro e q h b θ t l lo hi θp θhi ne qp qhi hp hhi bL bU t0 t1 X Y y near far z u
  obtain ⟨Xp,first,last⟩ := physical e q h b θ t lo hi θp θhi ne qp qhi hp hhi bL bU t0 t1
  obtain ⟨Yl,Yh,_⟩ := cuts e θ θp ne hi
  let a := rootScale N
  have Ylarge : 50≤Y := by linarith only [Yl,Hbig]
  have Yp : 0<Y := by linarith only [Ylarge]
  have yp : 0<(y:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide : 0<2))
  have p := mul_pos (by norm_num : (0:ℝ)<2) (rpow_pos_of_pos yp C)
  have lp := (div_pos Xp p).trans_le near
  have lbound := log_le_log (div_pos Xp p) near
  rw [log_div Xp.ne' p.ne',log_mul (by norm_num) (rpow_pos_of_pos yp C).ne',log_rpow yp] at lbound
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
  exact ⟨by exact_mod_cast z13,lower,upper,density (next N e θ) z u (bits.trans (le_max_left _ _))
    (Nat.cast_pos.mp zpos) (by linarith only [lower]) upper Yl Yh indexId⟩

end MainInternalPhysicalEndpoint
#print axioms MainInternalPhysicalEndpoint.retained
#print axioms MainInternalPhysicalEndpoint.outerRange
