module

public import PhysicalAuxiliaryCountLaw
public import AuxiliaryObservedHalfTail
import all AuxiliaryPrintedNativeMoments

@[expose] public section

/-! Astra 6.2. Positivity and a uniform relative floor for the actual
bounded count at every supported auxiliary rational/root address. -/
noncomputable section
namespace NativeAuxiliaryAcceptedInputs

open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic FifthChildAlgebra
open ActualFieldDegree AuxiliaryPrintedProfile AuxiliaryPrintedScales AuxiliaryTwentyReferences
open AuxiliaryOriginalMoment AuxiliaryTaggedEnergy AuxiliaryOuterReferences
open AuxiliaryDividedAnchors AuxiliarySignedScales PhysicalPointTest OriginalMainCalibration
open FifthOwnRationalPopulation (timeTop)
open AuxiliaryFiniteTransfer (finite)
open AuxiliarySquareExpansion (mass)
open AuxiliaryPrintedNativeMoments (hits weight lowerConstant lowerConstant_pos)
open scoped Classical BigOperators Topology
open private admissibleLabel from AuxiliaryPrintedNativeMoments
set_option maxHeartbeats 13000000
set_option maxRecDepth 15000

theorem pointFloor (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {R : Row} (row : R∈table)
    (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀q p : ℕ,0<q → q≤alphabet mainD 2048 N → 0<p →
    ∀(o : Mode (parentExp R N) (exponent R N) ω ω0)
      (Q r : ℕ) (s : ZMod q) (v : ℕ×ℕ),
      Q∈fieldPrimes (height d N) → r∈offsets (height d N) →
      v∈AuxiliaryTaggedPoints.points q p (alphabet mainD a N)
        (height d N) (alphabet d (value R.width) N) Q r s →
      exp (-H N)≤AuxiliaryLocalCount.density N q Q r o.ask v := by
  filter_upwards [AuxiliaryCellCalibration.bandFloor rh grh row 0 ω (1/1000) (by norm_num) ω0 (by norm_num),
    timeTop.eventually_ge_atTop 0] with N density hp
  intro q p qp qY pp o Q r s v hQ hr hv
  let M:=height d N
  let V:=alphabet d (value R.width) N
  let y:=alphabet mainD a N
  let h := (FifthSourceUnit.step Q r v).natAbs
  let X := AuxiliaryPointDensity.radius d N q Q r v
  let τ := (v.1:ℝ)/v.2
  have vv : PointData q (max y p) M V Q r s v := by
    with_reducible exact pointData s hQ hr (AuxiliaryTaggedPoints.physicalWithTag s pp hQ hr hv)
  have hh : 0<h := Int.natAbs_pos.mpr (stepPositive vv).ne'
  have hlo : (M:ℝ)*(V:ℝ)/8≤h := AuxiliaryOriginalPair.stepLower vv
  have hhi : h≤M*V := stepBound vv
  obtain ⟨blo,t0,t1⟩ := FifthChildPairAtSearch.strip vv
  have t1' : τ≤1 := t1.trans (by norm_num)
  have bU := denominatorLe vv.denominator
  have X0 : 0≤X := by dsimp only [X,AuxiliaryPointDensity.radius,AuxiliaryPrintedEndpoint.outer];positivity
  have z := density q h v.2 τ X o qp qY hh hlo hhi blo bU t0 t1'
    (by simpa only [rpow_zero,mul_one] using! div_le_self X0 (by norm_num : (1:ℝ)≤2)) le_rfl
  have rate : AuxiliaryDividedAnchors.ratio R/3+1/1000≤(1:ℝ) := by linarith only [(ratioBounds row).2.1]
  have low : exp (-H N)≤exp (-((AuxiliaryDividedAnchors.ratio R/3+1/1000)*H N)) := by
    apply exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_right rate hp]
  exact low.trans z.2

theorem labelData (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {R : Row} (row : R∈table) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀(n q p : ℕ) [NeZero q],n+2=degree d N → 0<p → N.Coprime p →
    (q=1 ∨ q.Prime ∧ alphabet mainD a N≤q) → requests R N q p →
    (∀l : ℕ,l.Prime → l≤alphabet mainD a N → ¬l∣N) →
    ∀(B₂ : Polynomial (ZMod 2)),B₂.Monic → Irreducible B₂ → B₂.natDegree=n+2 →
    ∀(base : BaseFamily N n (height d N) B₂) (o : Mode (parentExp R N) (exponent R N) ω ω0),
    let M := height d N
    let f := base.form
    let Z := hits R N p f o.ask
    let V := alphabet d (value R.width) N
    let y := alphabet mainD a N
    ∀ Q∈fieldPrimes M, ∀ t∈labels q M Q,
      0<mass (Q:=Q) (r:=t.1) N (f Q t.1) t.2 ∧
      (1:ℝ)/4≤weight N f Q t ∧ weight N f Q t≤3 ∧
      (lowerConstant*exp (-H N))*count q p y M V Q t≤
        finite (Q:=Q) (r:=t.1) N (f Q t.1) t.2 (Z Q t.1 t.2) := by
  filter_upwards [AuxiliaryPrintedNativeMoments.meanAt rh grh row ω ω0,pointFloor rh grh row ω ω0,
    AuxiliaryFiniteTransfer.original row,requestCaps row,
    (AuxiliaryRationalReference.alphTop mainD a constants.2.2.1 constants.2.1).eventually_gt_atTop 2]
    with N one floor tape caps qmin
  intro n q p inst deg pp tag kind req rough B₂ mon irr bd base o M f Z V y Q hQ t ht
  have hr : t.1∈offsets M := (mem_product.mp (mem_filter.mp ht).1).1
  have adm := admissibleLabel (kind.imp_right And.left) ht
  have qcap := (caps q p (NeZero.pos q) pp req).2.1
  have so := tape n q Q t.1 deg qcap (kind.imp_right (fun z=>⟨z.1,qmin.trans_le z.2⟩))
    (f Q t.1) t.2 adm (fun _=>0) (by simp)
  have qp : 0<(q:ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have mp : 0<mass (Q:=Q) (r:=t.1) N (f Q t.1) t.2 := by
    have e : (0:ℝ)<1/(4*q) := by positivity
    exact e.trans_le so.1
  have wge : (1:ℝ)/4≤weight N f Q t := by
    have z := mul_le_mul_of_nonneg_left so.1 qp.le
    change (q:ℝ)*(1/(4*(q:ℝ)))≤weight N f Q t at z
    convert z using 1
    field_simp [qp.ne']
  refine ⟨mp,wge,so.2.1,?_⟩
  let P := AuxiliaryTaggedPoints.points q p y M V Q t.1 t.2
  have comp (v : ℕ×ℕ) (hv : v∈P) : lowerConstant*exp (-H N)≤
      finite (Q:=Q) (r:=t.1) N (f Q t.1) t.2
        (fun x=>(test o.ask).read (FifthChildPointCase.value q Q t.1 (f Q t.1) v x)) :=
    (mul_le_mul_of_nonneg_left (floor q p (NeZero.pos q) qcap pp o Q t.1 t.2 v hQ hr hv) lowerConstant_pos.le).trans
      (one n q p deg pp tag kind req rough B₂ mon irr bd base o Q hQ t.1 hr t.2 adm v hv)
  have sm := sum_le_sum (s:=P) comp
  simp only [sum_const,nsmul_eq_mul] at sm
  rw [←AuxiliarySquareExpansion.sum (Q:=Q) (r:=t.1) N (f Q t.1) t.2 P
    (fun v x=>(test o.ask).read (FifthChildPointCase.value q Q t.1 (f Q t.1) v x))] at sm
  exact (mul_comm _ _).le.trans sm

end NativeAuxiliaryAcceptedInputs
