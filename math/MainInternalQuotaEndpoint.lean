module

public import MainInternalSharpQuota

@[expose] public section

/-! Astra 6.2. The actual integer recurrence pays the full scalar endpoint. -/
noncomputable section
namespace MainInternalQuotaEndpoint
open Filter Real IntegerInputScales FifthWindowCase FifthIncomingNormalization MainInternalRational
open MainInternalPhysicalEndpoint
open FifthOwnRationalPopulation (rootScale workScale scaleTop workTop timeTop)
open scoped Topology
set_option maxRecDepth 9000
set_option maxHeartbeats 1800000

theorem outer : ∀ᶠ N : ℕ in atTop,∀(e q h b : ℕ) (θ t : ℝ), e≤firstBits N →
    0<θ → MainInternalPhysicalEndpoint.next N e θ≤e → 0<q → 0<h → h≤M N*internalWidth N e →
    0<b → b≤ internalWidth N e → 0≤t → t≤1 →
    log (ShortScorePhysicalWidth.outer N q h b t)≤(mainDegree N:ℝ)*(θ*logCut N e θ) := by
  filter_upwards [MainInternalSharpQuota.paid,cutBounds,eventually_gt_atTop (0:ℕ)] with N paid cuts np
  intro e q h b θ t hi θp ne qp hp hh bp bU t0 t1
  let d : ℝ := mainDegree N
  let V := internalWidth N e
  have mp : 0<(M N:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (fun hz=>by rw [hz,zero_mul] at hh;omega))
  have vp : 0<(V:ℝ) := Nat.cast_pos.mpr (bp.trans_le bU)
  have dp : 0<mainDegree N := (by decide : 0<3).trans_le (ActualFieldDegree.rounding _).2.1
  have d1 : 1≤d := Nat.one_le_cast.mpr dp
  have ht := log_le_log (Nat.cast_pos.mpr hp) (Nat.cast_le.mpr hh)
  rw [Nat.cast_mul,log_mul mp.ne' vp.ne'] at ht
  have hb := log_le_log (Nat.cast_pos.mpr bp) (Nat.cast_le.mpr bU)
  have cap := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr d1)
  have ru := log_le_log (zero_lt_one.trans_le (FifthHighEndpoint.rowLower dp t)) (FifthHighEndpoint.rowUpper dp t0 t1)
  have exactX := (FifthHighEndpoint.outerLog (t:=t) np qp hp bp).2
  rw [Nat.cast_sub dp,Nat.cast_one] at exactX
  have lq := log_nonneg (Nat.one_le_cast.mpr qp)
  have w : 10000*boxBits e (baseBits N)≤5001*e+5099*baseBits N+10000 := by unfold boxBits;omega
  have rw' : (10000:ℝ)*(boxBits e (baseBits N):ℝ)≤5001*(e:ℝ)+5099*(baseBits N:ℝ)+10000 := by exact_mod_cast w
  have wup : log (V:ℝ)≤((5001/10000:ℝ)*e+(5099/10000:ℝ)*baseBits N+1)*log 2 := by
    change log (((2^boxBits e (baseBits N):ℕ):ℝ))≤_
    rw [Nat.cast_pow,Nat.cast_ofNat,log_pow]
    exact mul_le_mul_of_nonneg_right (by linarith only [rw']) (log_nonneg (by norm_num))
  have wc := mul_le_mul_of_nonneg_left wup (zero_le_one.trans d1)
  have rc := mul_le_mul_of_nonneg_left (cuts e θ θp ne hi).2.2 (zero_le_one.trans d1)
  change log _=log 8+21*log (N.size:ℝ)+2*log (parentV N:ℝ)+log (h:ℝ)+(d-1)*log (b:ℝ)+log ‖EvaluationPlane.row (mainDegree N) t‖-log (q:ℝ) at exactX
  change log (h:ℝ)≤log (M N:ℝ)+log (V:ℝ) at ht
  change (d-1)*log (b:ℝ)≤(d-1)*log (V:ℝ) at cap
  change log ‖EvaluationPlane.row (mainDegree N) t‖≤log d at ru
  change log 8+21*log (N.size:ℝ)+log d+d*log 2+2*log (parentV N:ℝ)+log (M N:ℝ)≤d*FifthWindowCase.interior*((timeBits N:ℝ)*log 2) at paid
  change _≤d*(θ*logCut N e θ)
  linarith only [exactX,ht,cap,ru,lq,wc,rc,paid]

end MainInternalQuotaEndpoint
#print axioms MainInternalQuotaEndpoint.outer
