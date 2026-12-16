module

public import AuxiliaryPricedCell

@[expose] public section

/-! Astra 6.2. Wire literal auxiliary ordinary cell probabilities to
each of the three printed stopped counts. -/
noncomputable section
namespace AuxiliaryCellSearch
open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic FifthChildAlgebra
open ActualFieldDegree AuxiliaryPrintedScales AuxiliaryPrintedProfile AuxiliaryTwentyReferences
open AuxiliaryDividedAnchors AuxiliarySignedScales OriginalMainCalibration PhysicalPointTest
open FifthChildRationalPopulation (rankSpace rawBox)
open AuxiliaryPrintedNativeMoments (hits lowerConstant lowerConstant_pos)
open AuxiliaryFiniteTransfer (finite)
open AuxiliarySearchCalibration (meanFloorConstant meanFloorConstant_pos)
open scoped Topology Classical BigOperators
set_option maxHeartbeats 8000000
set_option maxRecDepth 15000

theorem actual (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {R : Row} (row : R∈table) :
    ∀ᶠ N : ℕ in atTop,∀(n q p : ℕ) [NeZero q],n+2=degree d N → 0<p → N.Coprime p →
    (q=1 ∨ q.Prime ∧ alphabet mainD a N≤q) → requests R N q p →
    (∀l : ℕ,l.Prime → l≤alphabet mainD a N → ¬l∣N) →
    ∀(B₂ : Polynomial (ZMod 2)),B₂.Monic → Irreducible B₂ → B₂.natDegree=n+2 →
    ∀(base : FifthIncomingPublic.BaseFamily N n (height d N) B₂),
    ∀Q∈fieldPrimes (height d N),∀r∈offsets (height d N),∀s : ZMod q,(q=1 ∨ admissible q Q r s) →
    let V := alphabet d (value R.width) N
    let P := AuxiliaryTaggedPoints.points q p (alphabet mainD a N) (height d N) V Q r s
    let μ := finite (Q:=Q) (r:=r) N (base.form Q r) s (hits R N p base.form (.ordinary (e:=exponent R N)) Q r s)
    AuxiliaryTwentyReferences.ref R N q p/2≤(P.card:ℝ) →
    ∀D Z C : Finset (ℕ×ℕ), μ/4≤(C.card:ℝ) → (Z.card:ℝ)≤3*μ/2 →
    (rankSpace D.card:ℝ)≤4*((V:ℝ)^2/((p:ℝ)*q))+2 →
    P.card≤4*AuxiliaryStoppedQuota.inverse N*C.card ∧ Z.card≤16*C.card ∧
      rankSpace D.card≤256*AuxiliaryStoppedQuota.inverse N*C.card := by
  let c := meanFloorConstant
  let K := 4/c
  have cp : 0<c := meanFloorConstant_pos
  have Kp : 0<K := div_pos (by norm_num) cp
  filter_upwards [AuxiliaryRankPrice.rawDensity rh grh row K Kp,
    AuxiliarySearchCalibration.ordinaryMean rh grh row,
    AuxiliarySearchCalibration.anchorEnvelope rh grh row 1 zero_lt_one,
    AuxiliaryPrintedNativeMoments.meanAt rh grh row 1 zero_lt_one] with N dens mean reg lo
  intro n q p inst deg pp tag cond req rough B₂ mon irr bd base Q hQ r hr s adm V P μ enough D Z C good upper rank
  let o : Mode (parentExp R N) (exponent R N) 1 zero_lt_one := .ordinary
  let δ := AuxiliaryNativeWeights.reference R N q
  let A := AuxiliaryOuterBand.factor 1
  let I := AuxiliaryStoppedQuota.inverse N
  let m := AuxiliaryTwentyReferences.ref R N q p
  have Ap : 0<A := (exp_pos _).trans_le (le_max_left _ _)
  have b := mean n q p deg pp tag cond req rough B₂ mon irr bd base
  have low : c*(m*δ)≤μ := b.2 Q hQ r hr s adm enough
  have μp : 0<μ := (mul_pos cp ((exp_pos _).trans_le b.1)).trans_le low
  have envelope := (reg q p pp cond req o).2.2 Q hQ r hr s
  have sumlo := sum_le_sum (s:=P) (fun v hv => lo n q p deg pp tag cond req rough B₂ mon irr bd base o Q hQ r hr s adm v hv)
  rw [←mul_sum,←AuxiliarySquareExpansion.sum] at sumlo
  change lowerConstant*(∑v∈P,AuxiliaryLocalCount.density N q Q r o.ask v)≤μ at sumlo
  have near := sum_le_sum (s:=P) (fun v hv => envelope v hv)
  simp only [sum_const,nsmul_eq_mul,←mul_sum] at near
  change (P.card:ℝ)*δ≤A*(∑v∈P,AuxiliaryLocalCount.density N q Q r o.ask v) at near
  have count : (2*c)*((P.card:ℝ)*δ)≤μ := by
    have e : 2*c*A=lowerConstant := by
      dsimp only [c,meanFloorConstant,A] at Ap ⊢
      field_simp [Ap.ne'] <;> ring
    have g := mul_le_mul_of_nonneg_left near (mul_nonneg (by norm_num : (0:ℝ)≤2) cp.le)
    calc
      _ ≤ (2*c)*(A*(∑v∈P,AuxiliaryLocalCount.density N q Q r o.ask v)) := g
      _ = lowerConstant*(∑v∈P,AuxiliaryLocalCount.density N q Q r o.ask v) := by rw [←mul_assoc,e]
      _ ≤ _ := sumlo
  have a := dens q p (NeZero.pos q) pp cond req
  have ref : 1≤(I:ℝ)*((2*c)*δ) := by
    have e : K*(2*c)=8 := by dsimp only [K];field_simp [cp.ne'] <;> ring
    have b := mul_le_mul_of_nonneg_right a.2 (mul_nonneg (by norm_num : (0:ℝ)≤2) cp.le)
    rw [e] at b
    exact (by norm_num : (1:ℝ)≤8).trans (by convert b using 1;ring)
  exact AuxiliaryPricedCell.prices (Nat.pow_pos (by decide)) μp low count a.1 ref good upper rank

end AuxiliaryCellSearch
#print axioms AuxiliaryCellSearch.actual
