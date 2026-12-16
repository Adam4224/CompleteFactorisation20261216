module

public import AuxiliaryNativeWeights

@[expose] public section

/-! Astra 6.2. Price the exact auxiliary stored envelope and the true
ordinary mean by a predetermined legal reference site. -/
noncomputable section
namespace AuxiliarySearchCalibration
open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic FifthChildAlgebra
open ActualFieldDegree AuxiliaryPrintedScales AuxiliaryPrintedProfile AuxiliaryTwentyReferences
open AuxiliaryDividedAnchors AuxiliarySignedScales AuxiliaryPrintedEndpoint
open OriginalMainCalibration PhysicalPointTest
open AuxiliaryNativeWeights (anchor reference own site)
open AuxiliaryPrintedNativeMoments (hits lowerConstant)
open AuxiliaryFiniteTransfer (finite)
open FifthOwnRationalPopulation (timeTop rootScale)
open scoped Topology Classical BigOperators
set_option maxHeartbeats 4900000
set_option maxRecDepth 12000

theorem anchorEnvelope (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {R : Row} (row : R∈table)
    (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀(q p : ℕ) [NeZero q], 0<p →
    (q=1 ∨ q.Prime ∧ alphabet mainD a N≤q) → requests R N q p →
    ∀o : Mode (parentExp R N) (exponent R N) ω ω0,
    let M := height d N
    let V := alphabet d (value R.width) N
    let x := ⌊anchor R N q⌋₊
    let d₀ := ref o.ask x (M*V)
    let m := AuxiliaryTwentyReferences.ref R N q p
    exp ((1/10^9:ℝ)*H N)≤m*d₀ ∧
    AuxiliaryLocalCount.envelope R N q p o.ask≤AuxiliaryOuterBand.factor ω*d₀ ∧
    ∀Q∈fieldPrimes M,∀r∈offsets M,∀s : ZMod q,
      ∀v∈AuxiliaryTaggedPoints.points q p (alphabet mainD a N) M V Q r s,
      d₀≤AuxiliaryOuterBand.factor ω*AuxiliaryLocalCount.density N q Q r o.ask v := by
  let ε : ℝ := 1/(4*10^9)
  have ep : 0<ε := by norm_num [ε]
  filter_upwards [AuxiliaryCellCalibration.bandFloor rh grh row 0 ω ε (by norm_num) ω0 ep,
    AuxiliaryTwentyReferences.rational rh row ε ep,AuxiliaryActualBudget.trueReference rh row,
    requestCaps row,AuxiliaryOuterBand.original rh grh row ω ω0,
    (AuxiliaryFieldGeometry.heightTop d constants.1).eventually_gt_atTop 0,
    timeTop.eventually_gt_atTop 0] with N floor pop floorM caps compare Mp Hn
  intro q p inst pp cond req o M V x d₀ m
  let C := AuxiliaryOuterBand.factor ω
  have qp := NeZero.pos q
  have qcap := (caps q p qp pp req).2.1
  let U := site M V Mp (Nat.pow_pos (by decide))
  have b := (floor q U.h U.b U.t (anchor R N q) o qp qcap U.pos U.low U.high U.left U.right U.t0 U.t1
    (by rw [rpow_zero,mul_one];exact div_le_self (AuxiliaryNativeWeights.anchorNonneg R N q) (by norm_num)) le_rfl).2
  have r := pop q p pp cond req
  have mp : 0<m := (exp_pos _).trans_le (floorM q p pp cond req)
  have mult := mul_le_mul r b (exp_pos _).le mp.le
  rw [←exp_add] at mult
  have low : exp ((1/10^9:ℝ)*H N)≤m*d₀ := by
    apply le_trans (exp_le_exp.mpr ?_) mult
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
    linarith only [g,coarse]
  have c1 : 1≤C := (one_le_exp (by norm_num)).trans (le_max_left _ _)
  have vsite {Q r : ℕ} (hQ : Q∈fieldPrimes M) (hr : r∈offsets M) (s : ZMod q) {v : ℕ×ℕ}
      (hv : v∈AuxiliaryTaggedPoints.points q p (alphabet mainD a N) M V Q r s) :
      PointData q (max (alphabet mainD a N) p) M V Q r s v := by
    with_reducible exact pointData s hQ hr (AuxiliaryTaggedPoints.physicalWithTag s pp hQ hr hv)
  refine ⟨low,?_,?_⟩
  · apply Finset.max'_le
    intro z hz
    rcases mem_insert.mp hz with eq | hz
    · subst z
      exact ((div_le_iff₀ mp).mpr (low.trans_eq (mul_comm _ _))).trans
        (le_mul_of_one_le_left (refNonneg _ _ _) c1)
    · obtain ⟨Q,hQ,ys⟩ := mem_biUnion.mp hz
      obtain ⟨r,hr,ts⟩ := mem_biUnion.mp ys
      obtain ⟨s,_,vs⟩ := mem_biUnion.mp ts
      obtain ⟨v,hv,eq⟩ := mem_image.mp vs
      subst z
      exact compare q U (AuxiliaryEnvelopeAtPoint.site (vsite hQ hr s hv)) o qp qcap
  · intro Q hQ r hr s v hv
    exact compare q (AuxiliaryEnvelopeAtPoint.site (vsite hQ hr s hv)) U o qp qcap

def meanFloorConstant : ℝ := lowerConstant/(2*AuxiliaryOuterBand.factor 1)

theorem meanFloorConstant_pos : 0<meanFloorConstant :=
  div_pos AuxiliaryPrintedNativeMoments.lowerConstant_pos
    (mul_pos (by norm_num) ((exp_pos _).trans_le (le_max_left _ _)))

theorem ordinaryMean (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {R : Row} (row : R∈table) :
    ∀ᶠ N : ℕ in atTop,∀(n q p : ℕ) [NeZero q],n+2=degree d N → 0<p → N.Coprime p →
    (q=1 ∨ q.Prime ∧ alphabet mainD a N≤q) → requests R N q p →
    (∀l : ℕ,l.Prime → l≤alphabet mainD a N → ¬l∣N) →
    ∀(B₂ : Polynomial (ZMod 2)),B₂.Monic → Irreducible B₂ → B₂.natDegree=n+2 →
    ∀(base : FifthIncomingPublic.BaseFamily N n (height d N) B₂),
    let M := height d N
    let V := alphabet d (value R.width) N
    let y := alphabet mainD a N
    let m := AuxiliaryTwentyReferences.ref R N q p
    let f := base.form
    let Z := hits (q:=q) R N p f (.ordinary (e:=exponent R N))
    let μ := fun Q r (s : ZMod q)=>finite (Q:=Q) (r:=r) N (f Q r) s (Z Q r s)
    exp ((1/10^9:ℝ)*H N)≤own R N q p ∧
    ∀Q∈fieldPrimes M,∀r∈offsets M,∀s : ZMod q,(q=1 ∨ admissible q Q r s) →
      m/2≤(AuxiliaryTaggedPoints.points q p y M V Q r s).card → meanFloorConstant*own R N q p≤μ Q r s := by
  filter_upwards [anchorEnvelope rh grh row 1 zero_lt_one,AuxiliaryPrintedNativeMoments.meanAt rh grh row 1 zero_lt_one]
    with N refLaw point
  intro n q p inst deg pp tag cond req rough B₂ mon irr bd base M V y m f Z μ
  let o : Mode (parentExp R N) (exponent R N) 1 zero_lt_one := .ordinary
  let C := AuxiliaryOuterBand.factor 1
  let α := lowerConstant
  have Cp : 0<C := (exp_pos _).trans_le (le_max_left _ _)
  have α0 := AuxiliaryPrintedNativeMoments.lowerConstant_pos.le
  have data := refLaw q p pp cond req o
  refine ⟨data.1,?_⟩
  intro Q hQ r hr s adm pop
  let P := AuxiliaryTaggedPoints.points q p y M V Q r s
  let δ := AuxiliaryLocalCount.density N q Q r o.ask
  let vref := reference R N q
  have ref0 : 0≤vref := refNonneg o.ask ⌊anchor R N q⌋₊ (M*V)
  have l := sum_le_sum (s:=P) (fun v hv=>point n q p deg pp tag cond req rough B₂ mon irr bd base o Q hQ r hr s adm v hv)
  rw [←mul_sum,←AuxiliarySquareExpansion.sum] at l
  change α*(∑v∈P,δ v)≤μ Q r s at l
  have near := sum_le_sum (s:=P) (fun v hv=>data.2.2 Q hQ r hr s v hv)
  simp only [sum_const,nsmul_eq_mul,←mul_sum] at near
  change (P.card:ℝ)*vref≤C*(∑v∈P,δ v) at near
  have lower : m/2*vref≤C*(∑v∈P,δ v) := (mul_le_mul_of_nonneg_right pop ref0).trans near
  have u : α*(m/2*vref)/C≤(∑v∈P,δ v)*α := (div_le_iff₀ Cp).mpr ((mul_le_mul_of_nonneg_left lower α0).trans_eq (by ring))
  have eq : meanFloorConstant*own R N q p=α*(m/2*vref)/C := by
    dsimp only [meanFloorConstant,own,C,α,m,vref]
    ring
  rw [eq]
  exact (u.trans_eq (mul_comm _ _)).trans l

end AuxiliarySearchCalibration
#print axioms AuxiliarySearchCalibration.anchorEnvelope
#print axioms AuxiliarySearchCalibration.ordinaryMean
