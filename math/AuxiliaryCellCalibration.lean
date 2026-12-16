module

public import AuxiliarySignedScales

@[expose] public section

/-! Astra 6.2. Instantiate the retained signed-window and radial
comparison theorems with auxiliary integer cutoffs and original widths. -/
noncomputable section
namespace AuxiliaryCellCalibration
open Finset Filter Real IntegerInputScales ActualFieldDegree FifthIncoming FifthOwnRationalPopulation
open AuxiliaryPrintedScales AuxiliaryPrintedProfile AuxiliaryTwentyReferences AuxiliaryPrintedEndpoint
open AuxiliaryDividedAnchors AuxiliarySignedScales OriginalUniformSignedScales OriginalMainCalibration
open PhysicalPointTest
open scoped Topology Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 8500

theorem parameters (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {R : Row} (row : R∈table)
    (C Cg ω : ℝ) (C0 : 0≤C) (Cg1 : 1≤Cg) (ω0 : 0<ω) :
    ∃J : ℝ,0≤J ∧ ∀(v T u₀ : ℝ) (P₀ : ℕ),∀ᶠ N : ℕ in atTop,
    ∀(q h b k K : ℕ) (t l : ℝ) (w : SignedCellTransport.Window k)
      (m : Mode (parentExp R N) (exponent R N) ω ω0)
      (c : PositiveRetainedRectangle.Cell w h K (exponent R N)),
    0<q → q≤alphabet mainD 2048 N → 0<h →
    (height d N:ℝ)*(alphabet d (value R.width) N:ℝ)/8≤h → h≤height d N*alphabet d (value R.width) N →
    (alphabet d (value R.width) N:ℝ)/2≤b → b≤alphabet d (value R.width) N → 0≤t → t≤1 →
    0<K → K≤2*(alphabet d (value R.width) N)^2 → c.ask=m.ask → c.x=⌊l⌋₊ →
    let X := outer d N q h b t
    let Y := levelY (exponent R N)
    let y := childCap R N
    let r := exp (-(printedMeshCost N Cg (degree d N)))
    X/(2*(y:ℝ)^C)≤l → l≤X →
    r/4≤(w.len:ℝ)/c.x → (w.len:ℝ)/c.x≤2*r →
    rootScale N*Y≤2048*log ((w.len:ℝ)/w.period) → workScale N/2048≤c.debt →
    let u := FixedContentBand.index (exponent R N) c.x m.edge
    u₀≤u ∧ 8≤u ∧ Nonempty (ScheduledSignedWindow.Parameters c N u Y
      (maxTilt 2048) J (power 2048) 2 v T P₀) := by
  obtain ⟨J,J0,law⟩ := retainedParameters rh grh Cg ω Cg1 ω0
  refine ⟨J,J0,?_⟩
  intro v T u₀ P₀
  filter_upwards [law v T u₀ P₀,window rh row C (1/1000) 0 C0 (by norm_num),AuxiliarySignedScales.scales row,
    scaleTop.eventually_gt_atTop 0,timeTop.eventually_gt_atTop 0] with N use points bounds xp hp
  intro q h b k K t l w m c qp qc hh hlo hhi bl bu t0 t1 kp kv same cx X Y y r low high rL rU long debt u
  obtain ⟨yl,yh,d1,du,parent,plog,kprice,mcap⟩ := bounds
  have ps := kprice K kp kv
  have hn := hhi.trans mcap
  apply use (parentExp R N) (exponent R N) (degree d N) h k K w m c hh kp hn ps.2 same yl yh d1 du plog _ rL rU ps.1 long debt
  intro P Pp edge
  obtain ⟨zx,_,ul,uh,_,_,density⟩ := points q h b P t l qp hh Pp qc (edge.trans parent) hlo
    (by exact_mod_cast hhi) bl bu t0 t1 low high
  rw [←cx] at zx ul uh density
  have zpos := xp.trans_le ul
  have rate : ratio R/3+1/1000≤966/1000 := by linarith only [(ratioBounds row).2.1]
  exact ⟨zx,ul.trans ((le_mul_of_one_le_left zpos.le (by norm_num : (1:ℝ)≤10))),uh,
    by simpa only [neg_mul] using (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right rate hp.le))).trans density⟩

theorem radial (rh : RiemannHypothesis) {R : Row} (row : R∈table)
    (C vr : ℝ) (C0 : 0≤C) :
    ∀ᶠ N : ℕ in atTop,∀(q h b p x : ℕ) (t : ℝ),0<q → q≤alphabet mainD 2048 N → 0<h →
    (height d N:ℝ)*(alphabet d (value R.width) N:ℝ)/8≤h → h≤height d N*alphabet d (value R.width) N →
    (alphabet d (value R.width) N:ℝ)/2≤b → b≤alphabet d (value R.width) N → 0≤t → t≤1 →
    0<p → p≤parentCap R N →
    let X := outer d N q h b t
    let y := childCap R N
    X/(2*(y:ℝ)^C)≤(x:ℝ) → (x:ℝ)≤X →
    0<⌊X⌋₊ ∧ RadialReferenceCharge.RangeAt vr (log (((⌊X⌋₊:ℕ):ℝ)/x))
      (32*(C+1)*L N) (exponent R N) ⌊X⌋₊ x p := by
  filter_upwards [radialFromIndices C vr C0,window rh row C 1 0 C0 zero_lt_one,AuxiliarySignedScales.scales row,
    scaleTop.eventually_gt_atTop 0] with N use points bounds xp
  intro q h b p x t qp qc hh hlo hhi bl bu t0 t1 pp pe X y low high
  obtain ⟨yl,yh,_,_,cap,_,_,_⟩ := bounds
  have help (l : ℝ) := points q h b p t l qp hh pp qc (pe.trans cap) hlo (by exact_mod_cast hhi) bl bu t0 t1
  have yp : (1:ℝ)≤y := Nat.one_le_cast.mpr (Nat.pow_pos (by decide))
  have size : 1≤2*(y:ℝ)^C := (by norm_num : (1:ℝ)≤2).trans (le_mul_of_one_le_right (by norm_num) (one_le_rpow yp C0))
  have Xn : 0≤X := (Nat.cast_nonneg x).trans high
  obtain ⟨zp,_,uL,uH,_,_,_⟩ := help X (div_le_self Xn size) le_rfl
  obtain ⟨xxp,px,_,_,_,_,_⟩ := help x low high
  have zpos : 0<X := (Nat.cast_pos.mpr (by simpa using xxp : 0<x)).trans_le high
  refine ⟨zp,use (exponent R N) x p X zpos (by simpa using xxp) pp (by simpa using px) yl yh
    (uL.trans (le_mul_of_one_le_left (xp.trans_le uL).le (by norm_num : (1:ℝ)≤10))) uH low high⟩

theorem bandFloor (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {R : Row} (row : R∈table)
    (C ω ε : ℝ) (C0 : 0≤C) (ω0 : 0<ω) (ep : 0<ε) :
    ∀ᶠ N : ℕ in atTop,∀(q h b : ℕ) (t l : ℝ) (m : Mode (parentExp R N) (exponent R N) ω ω0),
    0<q → q≤alphabet mainD 2048 N → 0<h →
    (height d N:ℝ)*(alphabet d (value R.width) N:ℝ)/8≤h → h≤height d N*alphabet d (value R.width) N →
    (alphabet d (value R.width) N:ℝ)/2≤b → b≤alphabet d (value R.width) N → 0≤t → t≤1 →
    let X := outer d N q h b t
    let y := childCap R N
    X/(2*(y:ℝ)^C)≤l → l≤X → 0<⌊l⌋₊ ∧
    exp (-((ratio R/3+ε)*H N))≤PhysicalPointTest.ref m.ask ⌊l⌋₊ h := by
  let α := ratio R/3+ε/2
  obtain ⟨he,hs⟩ : 0<ε/2 ∧ α+ε/2=ratio R/3+ε := ⟨half_pos ep,by dsimp [α];ring⟩
  filter_upwards [window rh row C (ε/2) 0 C0 he,scales row,
    bandReference rh grh 2048 ω α (ε/2) (by norm_num) ω0 he,
    timeTop.eventually_gt_atTop 0,workTop.eventually_gt_atTop 0] with N points bounds refcap Hp Wp
  intro q h b t l m qp qcap hh hlo hhi bl bu t0 t1 X y low high
  obtain ⟨yl,yh,_,_,cap,plog,_,mN⟩ := bounds
  have raw (p : ℕ) (pp : 0<p) (pe : p≤parentCap R N) := points q h b p t l qp hh pp qcap (pe.trans cap)
    hlo (by exact_mod_cast hhi) bl bu t0 t1 low high
  have one : 1≤parentCap R N := Nat.pow_pos (by decide)
  obtain ⟨pos,_,_,_,_,_,ob⟩ := raw 1 (by decide) one
  refine ⟨pos,?_⟩
  cases m with
  | ordinary =>
    change _≤FixedContentBand.dens _ _ _
    apply le_trans _ ob
    apply exp_le_exp.mpr
    exact neg_le_neg (mul_le_mul_of_nonneg_right (by linarith only [ep] : ratio R/3+ε/2≤ratio R/3+ε) Hp.le)
  | octave P w lo hi wt =>
    have yp : 0≤levelY (exponent R N) := (mul_nonneg (by norm_num : (0:ℝ)≤24/25) Hp.le).trans yl
    have hY : H N≤2048*levelY (exponent R N) := by linarith only [yl,yp]
    have pp : 0<2*P := Nat.mul_pos (by decide) ((Nat.pow_pos (by decide : 0<(2:ℕ))).trans_le lo)
    have ppL := (plog (2*P) pp hi).trans (mul_le_mul_of_nonneg_left yh (by norm_num : (0:ℝ)≤7))
    have capL := ppL.trans (mul_le_mul_of_nonneg_right (by norm_num : (7:ℝ)≤2048) Wp.le)
    have z := refcap (exponent R N) ⌊l⌋₊ h P w lo wt hh (hhi.trans mN) hY capL (by
      intro p pj
      have pm := (mem_filter.mp (mem_filter.mp pj).1).1
      obtain ⟨lower,upper⟩ := mem_Ioc.mp pm
      exact (raw p ((Nat.zero_le _).trans_lt lower) (upper.trans hi)).2.2.2.2.2.2)
    rw [hs] at z
    exact z

theorem weightedRoom (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {R : Row} (row : R∈table)
    (C ω : ℝ) (C0 : 0≤C) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀(q p Q r : ℕ),0<p → (q=1 ∨ q.Prime ∧ alphabet mainD a N≤q) →
    requests R N q p → Q∈fieldPrimes (height d N) → r∈offsets (height d N) → ∀s : ZMod q,
    ∀v∈AuxiliaryTaggedPoints.points q p (alphabet mainD a N) (height d N) (alphabet d (value R.width) N) Q r s,
    ∀(l : ℝ) (m : Mode (parentExp R N) (exponent R N) ω ω0),
    let X := AuxiliaryPointDensity.radius d N q Q r v
    let y := childCap R N
    X/(2*(y:ℝ)^C)≤l → l≤X → exp ((1/10^9:ℝ)*H N)≤
      AuxiliaryTwentyReferences.ref R N q p*PhysicalPointTest.ref m.ask ⌊l⌋₊ (FifthSourceUnit.step Q r v).natAbs := by
  let ε : ℝ := 1/(4*10^9)
  have ep : 0<ε := by norm_num [ε]
  filter_upwards [bandFloor rh grh row C ω ε C0 ω0 ep,rational rh row ε ep,requestCaps row,timeTop.eventually_gt_atTop 0]
    with N floorPop rationalPop caps Hn
  intro q p Q r pp cond req hQ hr s v hv l m X y low high
  let M := height d N
  let V := alphabet d (value R.width) N
  let h := (FifthSourceUnit.step Q r v).natAbs
  have qp : 0<q := cond.elim (fun e=>e ▸ (by decide)) (fun z=>z.1.pos)
  have vv : FifthChildAlgebra.PointData q (M*V) M V Q r s v := by
    with_reducible exact FifthChildAlgebra.pointData s hQ hr (AuxiliaryTaggedPoints.physical s pp hQ hr hv)
  have heq : h=2*FifthSourceIdealPair.rationalHeight Q r v := by
    rw [show h=(FifthSourceUnit.step Q r v).natAbs from rfl,FifthChildAlgebra.stepHeight vv,Int.natAbs_mul];rfl
  have hc : M*V≤8*h := by rw [heq];have z := vv.heightLower;omega
  have hlow : (M:ℝ)*(V:ℝ)/8≤h := (div_le_iff₀ (by norm_num)).mpr (by
    have z : (M:ℝ)*(V:ℝ)≤8*(h:ℝ) := by exact_mod_cast hc
    linarith only [z])
  obtain ⟨bL,t0,t1⟩ := FifthChildPairAtSearch.strip vv
  have band := (floorPop q h v.2 ((v.1:ℝ)/v.2) l m qp (caps q p qp pp req).2.1
    (Int.natAbs_pos.mpr (FifthChildAlgebra.stepPositive vv).ne') hlow (FifthChildAlgebra.stepBound vv) bL
    (denominatorLe vv.denominator) t0 (t1.trans (by norm_num)) low high).2
  have rational := rationalPop q p pp cond req
  have product := mul_le_mul rational band (exp_pos _).le ((exp_pos _).le.trans rational)
  rw [←exp_add] at product
  apply le_trans (exp_le_exp.mpr ?_) product
  rw [←neg_mul,←add_mul]
  apply mul_le_mul_of_nonneg_right _ Hn.le
  have g := (realRow row).2.2.2.2.2.2
  have eq : ratio R/3=(1/d+d*value R.width)/(3*value R.child) := by dsimp only [ratio];ring
  rw [eq]
  let A := 2*value R.width-z R-1/d/(3*a)
  let B := (1/d+d*value R.width)/(3*value R.child)
  change (2/10^9:ℝ)<A-B at g
  change 1/10^9≤A-ε+ -(B+ε)
  have coarse : (1/10^9:ℝ)+2*ε≤2/10^9 := by norm_num [ε]
  calc
    (1/10^9:ℝ) ≤ (2/10^9:ℝ)-2*ε := (le_sub_iff_add_le).mpr coarse
    _ ≤ (A-B)-2*ε := sub_le_sub_right g.le _
    _ = A-ε+ -(B+ε) := by ring

end AuxiliaryCellCalibration
#print axioms AuxiliaryCellCalibration.bandFloor
#print axioms AuxiliaryCellCalibration.weightedRoom
#print axioms AuxiliaryCellCalibration.parameters
#print axioms AuxiliaryCellCalibration.radial
