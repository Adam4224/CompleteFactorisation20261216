module

public import PhysicalLateAuxiliaryCalibration
public import OriginalMainNearScale

@[expose] public section

/-! Astra 6.2. The actual central-row cap at every angle and each
generated late auxiliary width. -/
noncomputable section
namespace LateAuxiliaryNearScale
open Finset Filter Real IntegerInputScales ActualFieldDegree FifthIncoming
open AuxiliaryPrintedScales AuxiliaryPrintedEndpoint
open LateAuxiliarySchedule LateAuxiliaryDensity LateAuxiliaryWindow
open OriginalUniformSignedScales OriginalMainCalibration PhysicalPointTest
open FifthOwnRationalPopulation (rootScale workScale timeTop)
open scoped Topology Classical

set_option maxHeartbeats 6500000
set_option maxRecDepth 16000

theorem capAtOuter (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {idx : ℕ}
    (late : 12≤ idx) {R : Row} (row : R∈table idx)
    (T ω : ℝ) (P₀ : ℕ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀(q h b K len : ℕ) (t G : ℝ) (o : Mode (parentExp idx R N) (exponent idx R N) ω ω0),
    0<q → q≤alphabet mainD 2048 N → 0<h →
    (fieldHeight idx N:ℝ)*(widthAt idx R N:ℝ)/8≤h → h≤fieldHeight idx N*widthAt idx R N →
    (widthAt idx R N:ℝ)/2≤b → b≤widthAt idx R N → 0≤t → t≤1 →
    0<K → K≤2*(widthAt idx R N)^2 → 0<G →
    let Y := levelY (exponent idx R N)
    let X := ⌊outer (du idx) N q h b t⌋₊
    let γ := tilt (exponent idx R N) (FixedContentBand.index (exponent idx R N) X o.edge)
    let b₀ := ref o.ask X h
    log G≤2048*Y → rootScale N*Y≤2048*log (len:ℝ) →
    64≤exponent idx R N ∧ 13≤X ∧ exp (-H N)≤b₀ ∧ AllAnglePointCount.ready o.ask T P₀ h K X len G γ ∧
      AllAnglePointCount.cap o.ask h K X G γ≤(D N)^(300000:ℝ)*b₀ := by
  filter_upwards [OriginalMainNearScale.capFromIndices T ω P₀ ω0,
    PhysicalLateAuxiliaryScaleBounds.actual late row,atBox rh late row 0 1 zero_lt_one,
    PhysicalLateAuxiliaryCalibration.bandFloor rh grh late row 0 ω (1/1000) (by norm_num) ω0 (by norm_num),
    (AuxiliaryRationalReference.alphTop mainD 2048 (by norm_num [mainD]) (by norm_num)).eventually_ge_atTop 13,
    timeTop.eventually_gt_atTop 0,geometry] with N cap param anchor floor thirteen Hp geo
  intro q h b K len t G o qp qc hp hL hU bL bU t0 t1 Kp KU Gp Y X γ b₀ Glog long
  let Z := outer (du idx) N q h b t
  let v : BoxSite idx R N := ⟨h,b,t,hp,hL,hU,bL,bU,t0,t1⟩
  have Z0 : 0≤Z := by dsimp only [Z,outer];positivity
  have range : Z/(2*(childAt idx R N:ℝ)^(0:ℝ))≤Z := by
    rw [rpow_zero,mul_one];exact div_le_self Z0 (by norm_num)
  obtain ⟨Ylo,Yhi,_,_,parent,plog,klog,hN⟩ := param
  have A (p : ℕ) (pp : 0<p) (pu : p≤alphabet mainD 2048 N) :=
    anchor q p qp qc pp pu v Z range le_rfl
  have X13 := (A 13 (by decide) thirteen).2.1
  obtain ⟨_,_,lo,hi,_⟩ := A o.edge o.edgeBounds.1 (o.edgeBounds.2.trans parent)
  have density := (floor q h b t Z o qp qc hp hL hU bL bU t0 t1 range le_rfl).2
  have ratBound := (ratioBounds late row).2
  have cf : ratio idx R/3+1/1000≤1 := by linarith only [ratBound]
  have bl : exp (-H N)≤b₀ := (exp_le_exp.mpr (by
    linarith only [mul_le_mul_of_nonneg_right cf Hp.le] :
      -H N≤-((ratio idx R/3+1/1000)*H N))).trans density
  obtain ⟨lk,KN⟩ := klog K Kp KU
  have root0 : 0≤rootScale N := rpow_nonneg (zero_le_one.trans geo.1) _
  have bound := cap _ _ h K X len G o hp (hU.trans hN) Kp KN X13 Gp Ylo Yhi
    (by linarith only [lo,root0]) hi plog bl Glog lk long
  exact ⟨bound.1,X13,bl,bound.2⟩

theorem angleBudget {idx : ℕ} (late : 12≤ idx) {R : Row} (row : R∈table idx) : ∀ᶠ N : ℕ in atTop,∀ξ : ℝ,
    0<ξ → ξ≤8*(widthAt idx R N:ℝ)^2 →
    let Y := levelY (exponent idx R N)
    let G := 16*(N.size:ℝ)^11*(((2^exponent idx R N:ℕ):ℝ))*ξ
    0<G ∧ log G≤2048*Y := by
  filter_upwards [PhysicalLateAuxiliaryScaleBounds.actual late row,geometry,InputDegreeScale.logTop.eventually_ge_atTop 2,
    timeTop.eventually_ge_atTop 100,eventually_gt_atTop (0:ℕ)] with N par geo input big np
  intro ξ ξp ξb Y G
  let V := widthAt idx R N
  have Vp : 0<V := Nat.pow_pos (by decide)
  have Vr := (Nat.cast_pos.mpr Vp : (0:ℝ)<V)
  have k := (par.2.2.2.2.2.2.1 (2*V^2) (Nat.mul_pos (by decide) (Nat.pow_pos Vp)) le_rfl).1
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,log_mul (by norm_num : (2:ℝ)≠0) (pow_ne_zero 2 Vr.ne'),log_pow] at k
  have xp := log_le_log ξp ξb
  change log ξ≤log (8*(V:ℝ)^2) at xp
  rw [log_mul (by norm_num : (8:ℝ)≠0) (pow_ne_zero _ Vr.ne'),log_pow] at xp
  have Rp : (0:ℝ)<N.size := Nat.cast_pos.mpr (Nat.size_pos.mpr np)
  have L := log_le_log Rp (show (N.size:ℝ)≤3*log (N:ℝ) by linarith only [logSize np,input])
  rw [log_mul (by norm_num : (3:ℝ)≠0) (by linarith only [input] : log (N:ℝ)≠0)] at L
  change log (N.size:ℝ)≤log 3+lam N at L
  have lm : lam N≤H N := le_mul_of_one_le_left (zero_le_one.trans geo.2.1)
    (one_le_rpow geo.1 (by norm_num : (0:ℝ)≤1/3))
  have yp : (0:ℝ)<((2^exponent idx R N:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have rp := mul_pos (by norm_num : (0:ℝ)<16) (pow_pos Rp 11)
  refine ⟨mul_pos (mul_pos rp yp) ξp,?_⟩
  dsimp only [G]
  rw [log_mul (mul_pos rp yp).ne' ξp.ne',log_mul rp.ne' yp.ne',log_mul (by norm_num) (pow_pos Rp 11).ne',log_pow]
  norm_num only [Nat.cast_ofNat] at *
  change log 16+11*log (N.size:ℝ)+Y+log ξ≤2048*Y
  have yl : (24/25:ℝ)*H N≤Y := par.1
  linarith only [k,xp,L,lm,yl,big,log_nonneg (by norm_num : (1:ℝ)≤2),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ)<16),log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]


end LateAuxiliaryNearScale
#print axioms LateAuxiliaryNearScale.capAtOuter
#print axioms LateAuxiliaryNearScale.angleBudget
