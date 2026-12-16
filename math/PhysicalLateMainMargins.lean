module

public import PhysicalLateMainSourceBounds
public import NativeLateMainAnchors

@[expose] public section

/-! Astra 6.2. Scalar moduli and both determinant progression prices on the actual late main source boxes. -/
noncomputable section
namespace PhysicalLateMainMargins
open Filter Real Finset IntegerInputScales FifthWindowCase
open FifthOwnRationalPopulation (rootScale workScale scaleTop workTop timeTop rootIdentity fieldHeight)
open NativeLateMainSchedule
open NativeLateMainGeometry (childExponent sourceExponent)
open NativeLateMainDenominator (outer)
open OriginalUniformSignedScales (levelY)
open PhysicalLateMainSourceBounds (profile)
open scoped Classical Topology
set_option maxHeartbeats 3700000
set_option maxRecDepth 13000

private theorem scaleEq (e : ℕ) : levelY e=FifthHighBoxes.E e:=by
  simp [levelY,FifthHighBoxes.E,log_pow]

theorem integers {k : ℕ} (late : 15≤k) : ∀ᶠ N : ℕ in atTop,∀(i : Fin 5) (h K P : ℕ),
    0<h → h≤fieldHeight N*sourceWidth k N i → 0<K → K≤2*(sourceWidth k N i)^2 →
    0<P → P≤sourceCeiling k N i →
    let Y:=levelY (childExponent k N i)
    h≤N ∧ K≤N ∧ log (K:ℝ)≤10*Y ∧ log (P:ℝ)≤7*Y:=by
  filter_upwards [PhysicalLateMainSourceBounds.ranges late,NativeLateMainGeometry.actual late,geometry,
    scaleTop.eventually_ge_atTop 100,workTop.eventually_ge_atTop 1000,
    eventually_gt_atTop (0:ℕ)] with N bounds sc geo a100 w1000 np
  intro i h K P hp hU kp kU pp pU Y
  let V:=sourceWidth k N i
  let M:=fieldHeight N
  have vr : 0<(V:ℝ):=Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have mr : 0<(M:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (fun z=>by change h≤M*V at hU;rw [z,zero_mul] at hU;omega))
  have hh:=log_le_log (Nat.cast_pos.mpr hp : (0:ℝ)<h) (Nat.cast_le.mpr hU)
  change log (h:ℝ)≤log ((M*V:ℕ):ℝ) at hh
  rw [Nat.cast_mul,log_mul mr.ne' vr.ne'] at hh
  have kk:=log_le_log (Nat.cast_pos.mpr kp : (0:ℝ)<K) (Nat.cast_le.mpr kU)
  change log (K:ℝ)≤log ((2*V^2:ℕ):ℝ) at kk
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,log_mul (by norm_num) (pow_pos vr 2).ne',log_pow,Nat.cast_ofNat] at kk
  have vH : log (V:ℝ)≤(350/1000:ℝ)*workScale N:=(bounds i).widthHigh
  have mH : log (M:ℝ)≤(121/100:ℝ)*workScale N:=(bounds i).heightCap
  have yv : log (V:ℝ)≤123/100*Y:=by simpa only [Y,scaleEq] using (sc i).widthUpper
  have ys : workScale N/200≤Y:=by simpa only [Y,scaleEq] using (sc i).childLarge
  have ps := log_le_log (Nat.cast_pos.mpr pp : (0:ℝ)<P) (Nat.cast_le.mpr pU)
  have pt : log (P:ℝ)≤3*Y:=by
    have src : log (sourceCeiling k N i:ℝ)=FifthHighBoxes.E (sourceExponent k N i):=scaleEq _
    rw [src] at ps
    simpa only [Y,scaleEq] using ps.trans (sc i).parentRatio
  have wP : 0≤workScale N:=by linarith only [w1000]
  have prod:=mul_le_mul_of_nonneg_right a100 wP
  rw [rootIdentity geo.1 geo.2.1] at prod
  have l2 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have cmp (n : ℕ) (z : 0<n) (pr : log (n:ℝ)≤log (N:ℝ)) : n≤N:=
    Nat.cast_le.mp ((log_le_log_iff (Nat.cast_pos.mpr z) (Nat.cast_pos.mpr np)).mp pr)
  exact ⟨cmp _ hp (by linarith only [hh,vH,mH,prod,wP]),cmp _ kp (by linarith only [kk,vH,prod,l2,w1000]),
    by linarith only [kk,yv,ys,w1000,l2],by linarith only [pt,ys,wP]⟩

theorem spectrum {k : ℕ} (late : 15≤k) : ∀ᶠ N : ℕ in atTop,∀(i : Fin 5) (q h b P : ℕ) (t K : ℝ),
    0<q → q≤childCeiling k N i → 0<h → h≤fieldHeight N*sourceWidth k N i →
    (sourceWidth k N i:ℝ)/2≤b → b≤sourceWidth k N i → 0≤t → t≤1 →
    0<P → P≤sourceCeiling k N i → 0<K → K≤8*(sourceWidth k N i:ℝ)^2 →
    (workScale N+rootScale N*levelY (childExponent k N i))/10 ≤
      15*log (outer k N q h b t)-33*log ((h:ℝ)*K)-15*log (P:ℝ):=by
  filter_upwards [PhysicalLateMainSourceBounds.ranges late,NativeLateMainGeometry.actual late,
    NativeLateMainDenominator.outerRange late,scaleTop.eventually_ge_atTop 100000,
    workTop.eventually_ge_atTop 1000] with N bounds sc extent aBig wBig
  intro i q h b P t K qp qY hp hV bl bu t0 t1 pp pU kp kV
  let V:=sourceWidth k N i
  let M:=fieldHeight N
  let Y:=levelY (childExponent k N i)
  let X:=outer k N q h b t
  have vr : 0<(V:ℝ):=Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have mr : 0<(M:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (fun z=>by change h≤M*V at hV;rw [z,zero_mul] at hV;omega))
  have hh:=log_le_log (Nat.cast_pos.mpr hp : (0:ℝ)<h) (Nat.cast_le.mpr hV)
  change log (h:ℝ)≤log ((M*V:ℕ):ℝ) at hh
  rw [Nat.cast_mul,log_mul mr.ne' vr.ne'] at hh
  have kk:=log_le_log kp kV
  rw [log_mul (by norm_num) (sq_pos_of_pos vr).ne',log_pow,Nat.cast_ofNat] at kk
  have hpr:=log_le_log (Nat.cast_pos.mpr pp : (0:ℝ)<P) (Nat.cast_le.mpr pU)
  have pt : log (P:ℝ)≤(698/1000:ℝ)*workScale N:=hpr.trans (bounds i).parentTop
  have wh : log (V:ℝ)≤(350/1000:ℝ)*workScale N:=(bounds i).widthHigh
  have mh : log (M:ℝ)≤(121/100:ℝ)*workScale N:=(bounds i).heightCap
  have yL : workScale N/200≤Y:=by simpa only [Y,scaleEq] using (sc i).childLarge
  have y0 : 0≤Y:=by linarith only [wBig,yL]
  have R := mul_le_mul_of_nonneg_right aBig y0
  have lower : (rootScale N/4)*Y≤log X:=by simpa only [Y,scaleEq] using (extent i q h b t qp qY hp hV bl bu t0 t1).2.1
  change (workScale N+rootScale N*Y)/10 ≤ 15*log X-33*log ((h:ℝ)*K)-15*log (P:ℝ)
  rw [log_mul (Nat.cast_pos.mpr hp).ne' kp.ne']
  linarith only [hh,kk,wh,mh,pt,R,lower,yL,wBig,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)]
end PhysicalLateMainMargins
#print axioms PhysicalLateMainMargins.integers
#print axioms PhysicalLateMainMargins.spectrum
