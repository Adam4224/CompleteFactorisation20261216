module

public import LateAuxiliaryDensity
public import AuxiliaryOuterReferences

@[expose] public section

/-! Astra 6.2. Scales and actual conditioned scalar indices for every
generated late auxiliary box. -/
noncomputable section
namespace LateAuxiliaryWindow
open Filter Real IntegerInputScales ActualFieldDegree AuxiliaryPrintedScales
open AuxiliaryPrintedEndpoint LateAuxiliarySchedule LateAuxiliaryMargins LateAuxiliaryDensity
open OriginalUniformSignedScales AuxiliaryOuterReferences
open FifthOwnRationalPopulation (rootScale workScale scaleTop workTop timeTop floorExpLog)
open scoped Topology

set_option maxHeartbeats 7200000
set_option maxRecDepth 12000

def exponent (j : ℕ) (r : Row) := bits (childD j r) r.child

def parentExp (j : ℕ) (r : Row) := bits (if r.source then mainD else du j) r.parent

def ratio (j : ℕ) (r : Row) := (1/du j+du j*r.width)/r.child

def BoxSite (j : ℕ) (r : Row) (N : ℕ) :=
  Site (fieldHeight j N) (widthAt j r N)

def radius {j : ℕ} {r : Row} {N : ℕ} (q : ℕ) (v : BoxSite j r N) :=
  outer (du j) N q v.h v.b v.t

theorem alphabetEq (j : ℕ) (r : Row) (N : ℕ) :
    (2:ℕ)^exponent j r N=childAt j r N := (childEq j r N).symm

theorem baseSharp {j : ℕ} (late : 12≤j) : (24/25:ℝ)<base j := by
  have b0 : 0≤root := rpow_nonneg (by norm_num) _
  have lo : (961/1000:ℝ)≤root := by
    by_contra! s
    have z := pow_lt_pow_left₀ s b0 (by decide : (3:ℕ)≠0)
    rw [cubeRoot] at z
    norm_num at z
  have E := epsilonSmall late
  have e0 := (epsilonPos j).le
  have s : epsilon j^3≤1/4096 := (pow_le_pow_left₀ e0 E 3).trans (by norm_num)
  linarith only [lo,(gap j).2,s]

theorem ratioBounds {j : ℕ} (late : 12≤j) {r : Row} (mem : r∈table j) :
    1≤ratio j r ∧ ratio j r≤5/2 := by
  obtain ⟨b0,d0,_⟩ := scalePos late r
  have m := LateAuxiliaryRows.all late r mem
  have T0 := b0.trans_le m.childLower
  have ap : 0<1/du j := one_div_pos.mpr d0
  have dl : 1≤du j := by
    unfold du
    linarith only [(baseRange late).1]
  have e := epsilonSmall late
  have rs := (LateAuxiliaryRows.reservePos j).le
  have sr := (lossDefect late).1
  unfold defect at sr
  have rl : (1/du j+du j*r.width)/(3*r.child)≤3*base j/4+epsilon j := by
    have h := m.loss
    unfold totalLoss charge at h
    linarith only [h,sr,rs]
  have ru : ratio j r≤9*base j/4+3*epsilon j := by
    have id : ratio j r=3*((1/du j+du j*r.width)/(3*r.child)) := by
      unfold ratio
      ring
    rw [id]
    linarith only [rl]
  constructor
  · apply (le_div_iff₀ T0).mpr
    rw [one_mul]
    have rt := mul_le_mul_of_nonneg_left m.room.le d0.le
    have td := mul_le_mul_of_nonneg_right dl T0.le
    linarith only [rt,td,ap,one_mul r.child]
  · exact ru.trans (by linarith only [(baseRange late).2,e])

theorem scales {j : ℕ} (late : 12≤j) {r : Row} (mem : r∈table j) :
    ∀ᶠ N : ℕ in atTop,
      (24/25:ℝ)*H N≤levelY (exponent j r N) ∧ levelY (exponent j r N)≤workScale N ∧
      (1:ℝ)≤fieldDegree j N ∧ (fieldDegree j N:ℝ)≤2*rootScale N ∧
      parentAt j r N≤alphabet mainD 2048 N ∧ fieldHeight j N*widthAt j r N≤N := by
  obtain ⟨b0,d0,dc0⟩ := scalePos late r
  have m := LateAuxiliaryRows.all late r mem
  have tp := b0.trans_le m.childLower
  have pp := tp.trans m.drop
  have wp := tp.trans m.room
  have md : 0<mainD := by norm_num [mainD]
  let δ := if r.source then mainD else du j
  have dp : 0<δ := by dsimp [δ]; split <;> assumption
  have cut : (24/25:ℝ)<r.child := (baseSharp late).trans_le m.childLower
  have beta := alphabetScale (childD j r) r.child dc0 tp
  have vw := AuxiliaryCroppedDensity.cutoffWork (du j) r.width d0 wp
  have tw := AuxiliaryCroppedDensity.cutoffWork (childD j r) r.child dc0 tp
  have dg := (ActualFieldDegree.scale d0).1.eventually (gt_mem_nhds
    (show du j<2 from by unfold du;linarith only [(baseRange late).2]))
  filter_upwards [beta.eventually (lt_mem_nhds cut),tw.eventually (gt_mem_nhds zero_lt_one),
      dg,AuxiliaryTwentyReferences.compare dp pp md (by norm_num : (0:ℝ)<2048)
        (m.parentUpper.trans_lt (by norm_num [sourceCut] : sourceCut<2048)),
      AuxiliaryFieldGeometry.logHeightBound (du j) d0,
      vw.eventually (gt_mem_nhds zero_lt_one),
      (AuxiliaryFieldGeometry.heightTop (du j) d0).eventually_ge_atTop 1,
      geometry,scaleTop.eventually_ge_atTop (max 1 (1/du j+2)),
      timeTop.eventually_gt_atTop 0,workTop.eventually_gt_atTop 0,eventually_gt_atTop (0:ℕ)]
    with N yl yh dg cap Mh Vh Mpos geo top Hn Wn Npos
  have eqY : levelY (exponent j r N)=log (alphabet (childD j r) r.child N:ℝ) := rfl
  have YL : (24/25:ℝ)*H N≤levelY (exponent j r N) := by
    rw [eqY]
    exact ((lt_div_iff₀ Hn).mp yl).le
  have YU : levelY (exponent j r N)≤workScale N := by
    rw [eqY]
    exact ((div_lt_iff₀ Wn).mp yh).le.trans_eq (one_mul _)
  have an : 0<rootScale N := zero_lt_one.trans_le ((le_max_left _ _).trans top)
  have Dn : (1:ℝ)≤fieldDegree j N :=
    Nat.one_le_cast.mpr ((by decide : 1≤3).trans (ActualFieldDegree.rounding _).2.1)
  have Dhi : (fieldDegree j N:ℝ)≤2*rootScale N := ((div_lt_iff₀ an).mp dg).le
  let M := fieldHeight j N
  let V := widthAt j r N
  have Mp : 0<(M:ℝ) := Nat.cast_pos.mpr Mpos
  have Vp : 0<(V:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have Nr : 0<(N:ℝ) := Nat.cast_pos.mpr Npos
  have id : rootScale N*workScale N=log (N:ℝ) :=
    ShortDescent.workIdentity N (zero_lt_one.trans_le geo.1) (zero_lt_one.trans_le geo.2.1)
  refine ⟨YL,YU,Dn,Dhi,cap,?_⟩
  apply (Nat.cast_le (α:=ℝ)).mp
  rw [Nat.cast_mul]
  apply (log_le_log_iff (mul_pos Mp Vp) Nr).mp
  rw [log_mul Mp.ne' Vp.ne',←id]
  have logV := ((div_lt_iff₀ Wn).mp Vh).le
  change log (V:ℝ)≤1*workScale N at logV
  have logM := Mh.2.2
  change log (M:ℝ)≤(1/du j+1)*workScale N at logM
  exact (add_le_add logM logV).trans_eq (by ring) |>.trans
    (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans top) Wn.le)

theorem atBox (rh : RiemannHypothesis) {j : ℕ} (late : 12≤j) {r : Row} (mem : r∈table j)
    (C η : ℝ) (ep : 0<η) :
    ∀ᶠ N : ℕ in atTop,∀q p : ℕ,0<q → q≤alphabet mainD 2048 N →
      0<p → p≤alphabet mainD 2048 N → ∀v : BoxSite j r N,∀l : ℝ,
      radius q v/(2*(childAt j r N:ℝ)^C)≤l → l≤radius q v →
      let x := ⌊l⌋₊
      let u := FixedContentBand.index (exponent j r N) x p
      0<x ∧ p≤x ∧ rootScale N≤2*u ∧ u≤3*rootScale N ∧
        exp (-((ratio j r/3+η)*H N))≤FixedContentBand.dens (exponent j r N) x p := by
  let δ := du j
  let E := r.width
  let T := r.child
  let A := 1/δ+δ*E
  obtain ⟨b0,d0,dc0⟩ := scalePos late r
  have m := LateAuxiliaryRows.all late r mem
  have tp := b0.trans_le m.childLower
  have wp := tp.trans m.room
  have ap := add_pos (one_div_pos.mpr d0) (mul_pos d0 wp)
  let L := fun N=>center δ E N-cost δ 2049 N-(2*log 2+C*log (childAt j r N:ℝ)+2049*H N)
  let U := fun N=>center δ E N+cost δ 2049 N
  have chi := centerScale δ E d0 wp
  have costLimit := costScale δ 2049 d0
  have cut : Tendsto (fun N=>log (childAt j r N:ℝ)/workScale N) atTop (𝓝 0) := by
    simpa only [childEq] using AuxiliaryCroppedDensity.cutoffWork (childD j r) T dc0 tp
  have small := ((workTop.inv_tendsto_atTop.const_mul (2*log 2)).add (cut.const_mul C)).add
    (timeFraction.const_mul 2049)
  have low := (chi.sub costLimit).sub small
  have high := chi.add costLimit
  simp only [mul_zero,add_zero,sub_zero] at low high
  have lo : Tendsto (fun N=>L N/workScale N) atTop (𝓝 A) :=
    low.congr (fun N=>by dsimp only [L,Pi.inv_apply];ring)
  have hi : Tendsto (fun N=>U N/workScale N) atTop (𝓝 A) :=
    high.congr (fun N=>by dsimp only [U,Pi.inv_apply];ring)
  have alph := alphabetScale (childD j r) T dc0 tp
  have bounds := AuxiliaryUniformDensity.axesBoth A T (1/10) 0 ap tp (by norm_num) L U (exponent j r) lo hi alph
  have smooth := AuxiliaryUniformDensity.density rh A T η ap tp ep L U (exponent j r) lo hi alph
  have cap := AuxiliaryPointDensity.cap mainD 2048 (by norm_num [mainD]) (by norm_num)
  filter_upwards [bounds,smooth,cap,lo.eventually (lt_mem_nhds ap),workTop.eventually_gt_atTop 0,
    timeTop.eventually_gt_atTop 0,scaleTop.eventually_gt_atTop 0,eventually_gt_atTop (0:ℕ)]
    with N rng pay cap Lbig wn hn xn np
  intro q P qp qc Pp Pc v l bot top z u
  have mp : 0<height δ N := by
    by_contra! bad
    have vo := v.high
    change v.h≤height δ N*alphabet δ E N at vo
    rw [Nat.eq_zero_of_le_zero bad,zero_mul] at vo
    exact (Nat.not_lt_of_ge vo) v.pos
  have ql := cap q qp qc
  have pl := cap P Pp Pc
  norm_num only [show (2048:ℝ)+1=2049 by norm_num] at ql pl
  obtain ⟨xp,debt⟩ := endpoint (δ:=δ) (E:=E) (K:=2049) (p:=1) np mp qp (by decide) v.pos
    v.low (by exact_mod_cast v.high) v.left v.right v.t0 v.t1 ql
    (by simp only [Nat.cast_one,log_one];positivity)
  simp only [Nat.cast_one,div_one] at xp debt
  let X := radius q v
  let y := childAt j r N
  change 0<X at xp
  change |log X-center δ E N|≤cost δ 2049 N at debt
  have yp : 0<(y:ℝ) := by
    rw [show y=alphabet (childD j r) T N from childEq j r N]
    exact Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have divp := div_pos xp (mul_pos (by norm_num : (0:ℝ)<2) (rpow_pos_of_pos yp C))
  have lp := divp.trans_le bot
  have lb := log_le_log divp bot
  rw [log_div xp.ne' (mul_pos (by norm_num : (0:ℝ)<2) (rpow_pos_of_pos yp C)).ne',log_mul
    (by norm_num : (2:ℝ)≠0) (rpow_pos_of_pos yp C).ne',log_rpow yp] at lb
  have ub := log_le_log lp top
  obtain ⟨lX,hX⟩ := abs_le.mp debt
  have Lp : 0<L N := by
    simpa only [zero_mul] using (lt_div_iff₀ wn).mp Lbig
  change 0<center δ E N-cost δ 2049 N-(2*log 2+C*log (y:ℝ)+2049*H N) at Lp
  have l2 : log 2≤log l := by linarith only [Lp,lX,lb,hn]
  obtain ⟨zp,zl,zu⟩ := (exp_log lp) ▸ floorExpLog l2
  change 0<z at zp
  have zr : 0<(z:ℝ) := Nat.cast_pos.mpr zp
  have pr : 0<(P:ℝ) := Nat.cast_pos.mpr Pp
  let B := (z:ℝ)/P
  have bp : 0<B := div_pos zr pr
  have eqn : log B=log (z:ℝ)-log (P:ℝ) := log_div zr.ne' pr.ne'
  change log l-log 2≤log (z:ℝ) at zl
  change log (z:ℝ)≤log l at zu
  have A₁ : L N≤log B := by
    rw [eqn]
    change center δ E N-cost δ 2049 N-(2*log 2+C*log (y:ℝ)+2049*H N)≤_
    linarith only [zl,lX,lb,pl]
  have A₂ : log B≤U N := by
    rw [eqn]
    change _≤center δ E N+cost δ 2049 N
    linarith only [zu,ub,hX,log_natCast_nonneg P]
  obtain ⟨left,_,_,right,_,_,_⟩ := rng B bp A₁ A₂
  have b1 : 1<B := (log_pos_iff bp.le).mp (Lp.trans_le A₁)
  have Plz : P≤z := Nat.cast_le.mp ((one_le_div pr).mp b1.le)
  have rb := ratioBounds late mem
  change ratio j r/2*rootScale N≤u at left
  change u≤(ratio j r+1/10)*rootScale N at right
  have lft : rootScale N≤2*u := by
    have hl := mul_le_mul_of_nonneg_right rb.1 xn.le
    nlinarith only [left,hl]
  have up : ratio j r+1/10≤3 := by linarith only [rb.2]
  have dfrac : A/(3*T)=ratio j r/3 := by dsimp only [A,E,T,δ,ratio];ring
  have sg := pay B bp A₁ A₂
  rw [dfrac] at sg
  exact ⟨zp,Plz,lft,right.trans (mul_le_mul_of_nonneg_right up xn.le),sg⟩

end LateAuxiliaryWindow
#print axioms LateAuxiliaryWindow.ratioBounds
#print axioms LateAuxiliaryWindow.scales
#print axioms LateAuxiliaryWindow.atBox
