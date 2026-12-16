module

public import LateInternalEndpoint
public import MainInternalSpectral

@[expose] public section

/-! Astra 6.2. Physical progression prices for the rounded late internal
boxes, with the actual parent incoming ceiling and no assumed angle. -/
noncomputable section
namespace LateInternalSpectrum

open Filter Real IntegerInputScales FifthWindowCase
open FifthIncomingNormalization (M)
open FifthOwnRationalPopulation (rootScale scaleTop workScale workTop timeTop)
open FifthHighBoxes (E)
open NativeLateMainSchedule LateInternalGeometry LateInternalEndpoint
open NativeLateMainDenominator (outer)
open scoped Topology
set_option maxRecDepth 18000
set_option maxHeartbeats 6900000

theorem sourceWidth {k : ℕ} (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop,(69/100:ℝ)*workScale N≤2*log (width k N (topBits N):ℝ) := by
  filter_upwards [MainInternalSpectral.sourceWidth] with N old
  have le : parentV N≤width k N (topBits N) := by
    unfold parentV width widthBits
    apply Nat.pow_le_pow_right (by decide)
    have h := NativeLateMainIncoming.baseMonotone late N
    unfold boxBits
    omega
  exact old.trans (mul_le_mul_of_nonneg_left
    (log_le_log (Nat.cast_pos.mpr (Nat.pow_pos (by decide))) (Nat.cast_le.mpr le)) (by norm_num))

theorem margin {k : ℕ} (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop,∀(e q h b P : ℕ) (t K : ℝ),lower k N≤e → e≤upper k N →
    cut k N e≤e → 0<q → q≤2^e → 0<h → h≤M N*width k N e →
    (width k N e:ℝ)/2≤b → b≤width k N e → 0≤t → t≤1 →
    0<P → P≤2^e → 0<K → K≤8*(width k N e:ℝ)^2 →
    (workScale N+rootScale N*E (cut k N e))/10 ≤
    15*log (outer k N q h b t)-33*log ((h:ℝ)*K)-15*log (P:ℝ) := by
  filter_upwards [MainInternalPhysicalScale.bounds,sourceWidth late,reserveReady late,scaleTop.eventually_ge_atTop 100000,
    timeTop.eventually_ge_atTop 100000,InputDegreeScale.sizeTop.eventually_ge_atTop 64]
    with N data src recent ax Hg large
  intro e q h b P t K elo _ehi nextLe qp qhi hp hh bL bU t0 t1 Pp Phi Kp Kcap
  let x := rootScale N
  let d : ℝ := mainDegree N
  let W := workScale N
  let Y := E (cut k N e)
  let V := width k N e
  let X := outer k N q h b t
  have xp : 0<x := by linarith only [ax]
  have wp : 0<W := mul_pos xp (by linarith only [Hg] : 0<H N)
  have vp : 0<(V:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have v1 : 1≤(V:ℝ) := Nat.one_le_cast.mpr (Nat.pow_pos (by decide))
  have vLog := log_nonneg v1
  have bp : 0<b := Nat.cast_pos.mp ((half_pos vp).trans_le bL)
  have h0 : 0<(h:ℝ) := Nat.cast_pos.mpr hp
  have q0 : 0<(q:ℝ) := Nat.cast_pos.mpr qp
  have mp : 0<(M N:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (fun hz => by rw [hz,zero_mul] at hh;exact not_le_of_gt hp hh))
  have dp : 0<mainDegree N := (by decide : 0<3).trans_le (ActualFieldDegree.rounding _).2.1
  have d1 : 1≤d := Nat.one_le_cast.mpr dp
  have rl := log_nonneg (FifthHighEndpoint.rowLower dp t)
  have ns := log_nonneg (Nat.one_le_cast.mpr ((by decide : 1≤64).trans large))
  have l2 := log_nonneg (by norm_num : (1:ℝ)≤2)
  have l1 : log 2≤1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have l8 : log 8≤7 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)]
  have htop := log_le_log h0 (Nat.cast_le.mpr hh)
  rw [Nat.cast_mul,log_mul mp.ne' vp.ne'] at htop
  have bbot := log_le_log (half_pos vp) bL
  rw [log_div vp.ne' (by norm_num)] at bbot
  have bpow := mul_le_mul_of_nonneg_left bbot (sub_nonneg.mpr d1)
  obtain ⟨_,eq⟩ := NativeLateMainDenominator.outerLog (k:=k) large hp bp qp (t:=t)
  rw [Nat.cast_sub dp,Nat.cast_one,sigmaLog k large] at eq
  have spec := log_le_log Kp Kcap
  rw [log_mul (by norm_num) (sq_pos_of_pos vp).ne',log_pow,Nat.cast_ofNat] at spec
  have Vlow : (24/25:ℝ)*H N≤log (V:ℝ) := recent.2.2.2.2.2.1.trans
    ((le_mul_of_one_le_left (show 0≤E (lower k N) from
      mul_nonneg (Nat.cast_nonneg _) l2) (by norm_num : (1:ℝ)≤101/100)).trans (baseWidth elo))
  have vse : E e≤2*log (V:ℝ) := eToWidth k N e
  have qL : log (q:ℝ)≤2*log (V:ℝ) := (show log (q:ℝ)≤E e by
    simpa only [E,Nat.cast_pow,Nat.cast_ofNat,log_pow] using log_le_log q0 (Nat.cast_le.mpr qhi)).trans vse
  have pl := (log_le_log (Nat.cast_pos.mpr Pp : 0<(P:ℝ)) (Nat.cast_le.mpr Phi))
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow] at pl
  have ey : Y≤2*log (V:ℝ) := (Emono nextLe).trans vse
  have geo : 30*log (width k N (topBits N):ℝ)-18*log (M N:ℝ)+(15*d-159)*log (V:ℝ)-15*d*log 2-33*log 8≤
      15*log X-33*log ((h:ℝ)*K)-15*log (P:ℝ) := by
    rw [log_mul h0.ne' Kp.ne']
    change log X=log 8+11*log (N.size:ℝ)+(2*log (width k N (topBits N):ℝ)+10*log (N.size:ℝ))+log (h:ℝ)+(d-1)*log (b:ℝ)+
      log ‖EvaluationPlane.row (mainDegree N) t‖-log (q:ℝ) at eq
    linarith only [eq,bpow,spec,htop,rl,ns,qL,pl.trans vse,l2,log_nonneg (by norm_num : (1:ℝ)≤8)]
  have dc : (124/10:ℝ)*x≤15*d-159 := by linarith only [data.degreeLow,ax]
  have reserve := mul_le_mul_of_nonneg_right dc vLog
  have keep := mul_le_mul_of_nonneg_left ey xp.le
  have pay := mul_le_mul_of_nonneg_left Vlow xp.le
  have dlog := mul_le_mul_of_nonneg_left l1 (zero_le_one.trans d1)
  have budget := mul_le_mul_of_nonneg_left Hg xp.le
  change x*100000≤W at budget
  change x*((24/25:ℝ)*H N)≤x*log (V:ℝ) at pay
  have paid : (24/25:ℝ)*W≤x*log (V:ℝ) := by
    change (24/25:ℝ)*(x*H N)≤_
    linarith only [pay]
  change (W+x*Y)/10≤_
  apply le_trans _ geo
  change (69/100:ℝ)*W≤2*log (width k N (topBits N):ℝ) at src
  have height := data.height
  change log (M N:ℝ)≤(121/100:ℝ)*W at height
  linarith only [src,height,reserve,keep,paid,dlog,budget,l8,data.degreeHigh,ax]


end LateInternalSpectrum
#print axioms LateInternalSpectrum.margin
