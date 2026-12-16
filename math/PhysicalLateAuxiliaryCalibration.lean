module

public import PhysicalLateAuxiliaryScaleBounds
public import LateAuxiliaryWeight
public import AuxiliaryCellCalibration

@[expose] public section

/-! Astra 6.2. Retained rectangle and radial calibration at every generated limiting auxiliary row. -/
noncomputable section
namespace PhysicalLateAuxiliaryCalibration
open Finset Filter Real IntegerInputScales ActualFieldDegree FifthIncoming
open FifthOwnRationalPopulation (rootScale scaleTop timeTop workScale workTop)
open AuxiliaryPrintedScales AuxiliaryPrintedEndpoint
open LateAuxiliarySchedule LateAuxiliaryWindow
open OriginalUniformSignedScales OriginalMainCalibration PhysicalPointTest
open scoped Topology Classical
set_option maxHeartbeats 4100000
set_option maxRecDepth 13500
theorem parameters (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {j : ℕ} (late : 12≤j) {R : Row} (row : R∈table j)
    (C Cg ω : ℝ) (_C0 : 0≤C) (Cg1 : 1≤Cg) (ω0 : 0<ω) :
    ∃J : ℝ,0≤J ∧ ∀(v T u₀ : ℝ) (P₀ : ℕ),∀ᶠ N : ℕ in atTop,
    ∀(q h b k K : ℕ) (t l : ℝ) (w : SignedCellTransport.Window k)
      (m : Mode (parentExp j R N) (exponent j R N) ω ω0)
      (c : PositiveRetainedRectangle.Cell w h K (exponent j R N)),
    0<q → q≤alphabet mainD 2048 N → 0<h →
    (fieldHeight j N:ℝ)*(widthAt j R N:ℝ)/8≤h → h≤fieldHeight j N*widthAt j R N →
    (widthAt j R N:ℝ)/2≤b → b≤widthAt j R N → 0≤t → t≤1 →
    0<K → K≤2*(widthAt j R N)^2 → c.ask=m.ask → c.x=⌊l⌋₊ →
    let X := outer (du j) N q h b t
    let Y := levelY (exponent j R N)
    let y := childAt j R N
    let r := exp (-(printedMeshCost N Cg (fieldDegree j N)))
    X/(2*(y:ℝ)^C)≤l → l≤X →
    r/4≤(w.len:ℝ)/c.x → (w.len:ℝ)/c.x≤2*r →
    rootScale N*Y≤2048*log ((w.len:ℝ)/w.period) → workScale N/2048≤c.debt →
    let u := FixedContentBand.index (exponent j R N) c.x m.edge
    u₀≤u ∧ 8≤u ∧ Nonempty (ScheduledSignedWindow.Parameters c N u Y
      (maxTilt 2048) J (power 2048) 2 v T P₀) := by
  obtain ⟨J,J0,law⟩ := retainedParameters rh grh Cg ω Cg1 ω0
  refine ⟨J,J0,?_⟩
  intro v T u₀ P₀
  filter_upwards [law v T u₀ P₀,atBox rh late row C (1/1000) (by norm_num),PhysicalLateAuxiliaryScaleBounds.actual late row,
    scaleTop.eventually_gt_atTop 0,timeTop.eventually_gt_atTop 0] with N use points bounds xp hp
  intro q h b k K t l w m c qp qc hh hlo hhi bl bu t0 t1 kp kv same cx X Y y r low high rL rU long debt u
  obtain ⟨yl,yh,d1,du,parent,plog,kprice,mcap⟩ := bounds
  have ps := kprice K kp kv
  have hn := hhi.trans mcap
  apply use (parentExp j R N) (exponent j R N) (fieldDegree j N) h k K w m c hh kp hn ps.2 same yl yh d1 du plog _ rL rU ps.1 long debt
  intro P Pp edge
  let site : BoxSite j R N:=⟨h,b,t,hh,hlo,hhi,bl,bu,t0,t1⟩
  obtain ⟨zx,_,ul,uh,density⟩ := points q P qp qc Pp (edge.trans parent) site l low high
  rw [←cx] at zx ul uh density
  have zpos : 0<2*FixedContentBand.index (exponent j R N) c.x P:=xp.trans_le ul
  have rate : ratio j R/3+1/1000≤966/1000 := by linarith only [(ratioBounds late row).2]
  exact ⟨zx,by linarith only [ul,zpos],uh,
    by simpa only [neg_mul] using (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right rate hp.le))).trans density⟩

theorem radial (rh : RiemannHypothesis) {j : ℕ} (late : 12≤j) {R : Row} (row : R∈table j)
    (C vr : ℝ) (C0 : 0≤C) :
    ∀ᶠ N : ℕ in atTop,∀(q h b p x : ℕ) (t : ℝ),0<q → q≤alphabet mainD 2048 N → 0<h →
    (fieldHeight j N:ℝ)*(widthAt j R N:ℝ)/8≤h → h≤fieldHeight j N*widthAt j R N →
    (widthAt j R N:ℝ)/2≤b → b≤widthAt j R N → 0≤t → t≤1 →
    0<p → p≤parentAt j R N →
    let X := outer (du j) N q h b t
    let y := childAt j R N
    X/(2*(y:ℝ)^C)≤(x:ℝ) → (x:ℝ)≤X →
    0<⌊X⌋₊ ∧ RadialReferenceCharge.RangeAt vr (log (((⌊X⌋₊:ℕ):ℝ)/x))
      (32*(C+1)*L N) (exponent j R N) ⌊X⌋₊ x p := by
  filter_upwards [radialFromIndices C vr C0,atBox rh late row C 1 zero_lt_one,PhysicalLateAuxiliaryScaleBounds.actual late row,
    scaleTop.eventually_gt_atTop 0] with N use points bounds xp
  intro q h b p x t qp qc hh hlo hhi bl bu t0 t1 pp pe X y low high
  obtain ⟨yl,yh,_,_,cap,_,_,_⟩ := bounds
  let site : BoxSite j R N:=⟨h,b,t,hh,hlo,hhi,bl,bu,t0,t1⟩
  have help (l : ℝ) := points q p qp qc pp (pe.trans cap) site l
  have yp : (1:ℝ)≤y := by
    change (1:ℝ)≤(childAt j R N:ℝ)
    rw [←alphabetEq]
    exact Nat.one_le_cast.mpr (Nat.pow_pos (by decide))
  have size : 1≤2*(y:ℝ)^C := (by norm_num : (1:ℝ)≤2).trans (le_mul_of_one_le_right (by norm_num) (one_le_rpow yp C0))
  have Xn : 0≤X := (Nat.cast_nonneg x).trans high
  obtain ⟨zp,_,uL,uH,_⟩ := help X (div_le_self Xn size) le_rfl
  obtain ⟨xxp,px,_,_,_⟩ := help x low high
  have zpos : 0<X := (Nat.cast_pos.mpr (by simpa using xxp : 0<x)).trans_le high
  have up : rootScale N≤10*FixedContentBand.index (exponent j R N) ⌊X⌋₊ p:=by
    change rootScale N≤2*FixedContentBand.index (exponent j R N) ⌊X⌋₊ p at uL
    linarith only [uL,xp]
  have low1 : X/(2*(((2:ℕ)^exponent j R N:ℕ):ℝ)^C)≤(x:ℝ):=by
    rw [alphabetEq];exact low
  refine ⟨zp,use (exponent j R N) x p X zpos (by simpa using xxp) pp (by simpa using px) yl yh
    up uH low1 high⟩


theorem bandFloor (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {j : ℕ} (late : 12≤j) {R : Row} (row : R∈table j)
    (C ω ε : ℝ) (C0 : 0≤C) (ω0 : 0<ω) (ep : 0<ε) :
    ∀ᶠ N : ℕ in atTop,∀(q h b : ℕ) (t l : ℝ) (m : Mode (parentExp j R N) (exponent j R N) ω ω0),
    0<q → q≤alphabet mainD 2048 N → 0<h →
    (fieldHeight j N:ℝ)*(widthAt j R N:ℝ)/8≤h → h≤fieldHeight j N*widthAt j R N →
    (widthAt j R N:ℝ)/2≤b → b≤widthAt j R N → 0≤t → t≤1 →
    let X:=outer (du j) N q h b t
    let y:=childAt j R N
    X/(2*(y:ℝ)^C)≤l → l≤X →
    0<⌊l⌋₊ ∧ exp (-((ratio j R/3+ε)*H N))≤ref m.ask ⌊l⌋₊ h:=by
  filter_upwards [LateAuxiliaryWeight.floor rh grh late row C ω ε C0 ω0 ep] with N all
  intro q h b t l m qp qc hh hlo hhi bl bu t0 t1 X y low high
  exact all q qp qc ⟨h,b,t,hh,hlo,hhi,bl,bu,t0,t1⟩ l m low high

end PhysicalLateAuxiliaryCalibration
#print axioms PhysicalLateAuxiliaryCalibration.parameters
#print axioms PhysicalLateAuxiliaryCalibration.radial
#print axioms PhysicalLateAuxiliaryCalibration.bandFloor
