module

public import AuxiliaryOuterBand

@[expose] public section

/-! Astra 6.2. Price the actual deterministic envelope against each
realized physical-site reference, on the original marked or unmarked law. -/
noncomputable section
namespace AuxiliaryEnvelopeAtPoint
open Filter Real Finset IntegerInputScales FifthIncoming FifthChildAlgebra FifthIncomingPublic
open OriginalMainCalibration ActualFieldDegree AuxiliaryPrintedScales AuxiliaryPrintedProfile
open AuxiliaryTwentyReferences AuxiliaryDividedAnchors AuxiliaryTaggedPoints AuxiliaryOuterReferences
open AuxiliarySignedScales
open scoped Topology Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

def site {q y M V Q r : ℕ} {s : ZMod q} {v : ℕ×ℕ} (vv : PointData q y M V Q r s v) :
    Site M V where
  h := (FifthSourceUnit.step Q r v).natAbs
  b := v.2
  t := (v.1:ℝ)/v.2
  pos := Int.natAbs_pos.mpr (stepPositive vv).ne'
  low := AuxiliaryOriginalPair.stepLower vv
  high := stepBound vv
  left := (FifthChildPairAtSearch.strip vv).1
  right := FifthIncoming.denominatorLe vv.denominator
  t0 := (FifthChildPairAtSearch.strip vv).2.1
  t1 := (FifthChildPairAtSearch.strip vv).2.2.trans (by norm_num)

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {R : Row} (row : R∈table)
    (ω : ℝ) (ω0 : 0<ω) : ∀ᶠ N : ℕ in atTop,∀(q p : ℕ) [NeZero q],
    0<p → (q=1 ∨ q.Prime ∧ alphabet mainD a N≤q) → requests R N q p →
    ∀(o : Mode (parentExp R N) (exponent R N) ω ω0),
    let M := height d N
    let V := alphabet d (value R.width) N
    let y := alphabet mainD a N
    ∀Q∈fieldPrimes M,∀r∈offsets M,∀s : ZMod q,∀v∈points q p y M V Q r s,
      AuxiliaryLocalCount.envelope R N q p o.ask≤
        AuxiliaryOuterBand.factor ω*AuxiliaryLocalCount.density N q Q r o.ask v := by
  filter_upwards [AuxiliaryOuterBand.original rh grh row ω ω0,AuxiliaryCellCalibration.weightedRoom rh grh row 0 ω
    (by norm_num) ω0,AuxiliaryActualBudget.trueReference rh row,requestCaps row] with N comp room floor caps
  intro q p inst pp cond req o M V y Q Qm r rm s v vm
  have mp := (exp_pos _).trans_le (floor q p pp cond req)
  have qc := (caps q p (NeZero.pos q) pp req).2.1
  have data {Q r : ℕ} (hq : Q∈fieldPrimes M) (hr : r∈offsets M) (s : ZMod q) {v : ℕ×ℕ}
      (hv : v∈points q p y M V Q r s) : PointData q (max y p) M V Q r s v := by
    with_reducible exact pointData s hq hr (physicalWithTag s pp hq hr hv)
  let X := AuxiliaryPointDensity.radius d N q Q r v
  have X0 : 0≤X := by dsimp only [X,AuxiliaryPointDensity.radius,AuxiliaryPrintedEndpoint.outer];positivity
  have rr := room q p Q r pp cond req Qm rm s v vm X o
    (by rw [rpow_zero,mul_one];exact div_le_self X0 (by norm_num)) le_rfl
  apply Finset.max'_le
  intro z hz
  rcases mem_insert.mp hz with eq | mem
  · subst z
    have lb : exp ((1/10^9:ℝ)*H N)/AuxiliaryTwentyReferences.ref R N q p≤AuxiliaryLocalCount.density N q Q r o.ask v :=
      (div_le_iff₀ mp).mpr (by rw [mul_comm (AuxiliaryLocalCount.density N q Q r o.ask v)];exact rr)
    have fc : 1≤AuxiliaryOuterBand.factor ω := (one_le_exp (by norm_num)).trans (le_max_left _ _)
    exact lb.trans (le_mul_of_one_le_left (PhysicalPointTest.refNonneg _ _ _) fc)
  · obtain ⟨Q',hm,rs⟩ := mem_biUnion.mp mem
    obtain ⟨r',hr,ss⟩ := mem_biUnion.mp rs
    obtain ⟨s',_,vs⟩ := mem_biUnion.mp ss
    obtain ⟨w,hw,eq⟩ := mem_image.mp vs
    subst z
    exact comp q (site (data Qm rm s vm)) (site (data hm hr s' hw)) o (NeZero.pos q) qc

end AuxiliaryEnvelopeAtPoint
#print axioms AuxiliaryEnvelopeAtPoint.original
