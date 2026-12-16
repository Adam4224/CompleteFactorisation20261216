module

public import AuxiliaryUniformDensity
public import AuxiliaryPrintedEndpoint

@[expose] public section

/-! Astra 6.2. True RH density at the floored, divided and radially
cropped endpoints of every fixed auxiliary box. -/
noncomputable section
namespace AuxiliaryCroppedDensity
open Filter Real IntegerInputScales ActualFieldDegree AuxiliaryPrintedScales AuxiliaryPrintedEndpoint
open FifthOwnRationalPopulation (rootScale workScale scaleTop workTop timeTop floorExpLog)
open scoped Topology
set_option maxRecDepth 6500
set_option maxHeartbeats 1100000

theorem cutoffWork (δ T : ℝ) (dp : 0<δ) (tp : 0<T) :
    Tendsto (fun N => log (alphabet δ T N:ℝ)/workScale N) atTop (𝓝 0) := by
  have s := (alphabetScale δ T dp tp).mul timeFraction
  rw [mul_zero] at s
  apply s.congr'
  filter_upwards [timeTop.eventually_gt_atTop 0] with N hp
  change (log (alphabet δ T N:ℝ)/H N)*(H N/workScale N)=_
  field_simp [hp.ne']

theorem endpointDensity (rh : RiemannHypothesis) (δ E δc T K C ε : ℝ)
    (dp : 0<δ) (ep : 0<E) (dc : 0<δc) (tp : 0<T) (_Cp : 0≤C) (slack : 0<ε) :
    ∀ᶠ N : ℕ in atTop,∀ (q h b p : ℕ) (t l : ℝ),
    0<q → 0<p → 0<h → (height δ N:ℝ)*(alphabet δ E N:ℝ)/8≤h →
    (h:ℝ)≤(height δ N:ℝ)*(alphabet δ E N:ℝ) →
    (alphabet δ E N:ℝ)/2≤b → b≤alphabet δ E N → 0≤t → t≤1 →
    log (q:ℝ)≤K*H N → log (p:ℝ)≤K*H N →
    let y := alphabet δc T N
    let X := outer δ N q h b t/(p:ℝ)
    X/(2*(y:ℝ)^C)≤l → l≤X →
    0<⌊l⌋₊ ∧ exp (-(((1/δ+δ*E)/(3*T)+ε)*H N))≤SmoothRatios.Ψ y ⌊l⌋₊/(⌊l⌋₊:ℕ) := by
  let a := 1/δ+δ*E
  have a0 : 0<a := add_pos (one_div_pos.mpr dp) (mul_pos dp ep)
  let L := fun N => center δ E N-cost δ K N-(2*log 2+C*log (alphabet δc T N:ℝ))
  let U := fun N => center δ E N+cost δ K N
  have c := centerScale δ E dp ep
  have k := costScale δ K dp
  have small := (workTop.inv_tendsto_atTop.const_mul (2*log 2)).add ((cutoffWork δc T dc tp).const_mul C)
  have low := (c.sub k).sub small
  have high := c.add k
  simp only [sub_zero,add_zero,mul_zero] at low high
  have lo : Tendsto (fun N=>L N/workScale N) atTop (𝓝 a) := low.congr (fun N => by simp only [L,Pi.inv_apply];ring)
  have hi : Tendsto (fun N=>U N/workScale N) atTop (𝓝 a) := high.congr (fun N => by dsimp only [U];ring)
  have yScale := alphabetScale δc T dc tp
  have price := AuxiliaryUniformDensity.density rh a T ε a0 tp slack L U (bits δc T) lo hi yScale
  filter_upwards [price,lo.eventually (lt_mem_nhds a0),workTop.eventually_gt_atTop 0,eventually_gt_atTop (0:ℕ)]
    with N pay Lp wp np
  intro q h b p t l qp pp hp hL hU bL bU t0 t1 qhi phi y X retained lU
  have mp : 0<height δ N := by
    by_contra! no
    have mz : height δ N=0 := Nat.eq_zero_of_le_zero no
    rw [mz,Nat.cast_zero,zero_mul] at hU
    exact (not_le_of_gt (Nat.cast_pos.mpr hp : (0 : ℝ) < h)) hU
  obtain ⟨xp,debt⟩ := endpoint np mp qp pp hp hL hU bL bU t0 t1 qhi phi
  change 0<X at xp
  change |log X-center δ E N|≤cost δ K N at debt
  have lowX := (abs_le.mp debt).1
  have highX := (abs_le.mp debt).2
  have yp : 0<(y:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have yc := rpow_pos_of_pos yp C
  have den := mul_pos (by norm_num : (0:ℝ)<2) yc
  have lp := (div_pos xp den).trans_le retained
  have bot := log_le_log (div_pos xp den) retained
  rw [log_div xp.ne' den.ne',log_mul (by norm_num) yc.ne',log_rpow yp] at bot
  have top := log_le_log lp lU
  have l0 : 0<L N := by
    simpa only [zero_mul] using (lt_div_iff₀ wp).mp Lp
  change 0<center δ E N-cost δ K N-(2*log 2+C*log (y:ℝ)) at l0
  have lbig : log 2≤log l := by linarith only [l0,lowX,bot]
  have z := floorExpLog lbig
  rw [exp_log lp] at z
  obtain ⟨pos,fl,fu⟩ := z
  have lowz : L N≤log (⌊l⌋₊:ℕ) := by
    change center δ E N-cost δ K N-(2*log 2+C*log (y:ℝ))≤_
    linarith only [lowX,bot,fl]
  have highz : log (⌊l⌋₊:ℕ)≤U N := by dsimp only [U];linarith only [highX,top,fu]
  exact ⟨pos,pay (⌊l⌋₊:ℕ) (Nat.cast_pos.mpr pos) lowz highz⟩

end AuxiliaryCroppedDensity
#print axioms AuxiliaryCroppedDensity.endpointDensity
