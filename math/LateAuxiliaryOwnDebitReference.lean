module

public import LateAuxiliaryIncomingBudget
public import LateAuxiliaryExecutionCounts

@[expose] public section

/-! Astra 6.2. The reference used to debit a loss of clean candidates is
below the true original coefficient mean whenever the physical box is populated. -/
noncomputable section
namespace LateAuxiliaryOwnDebitReference
open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic
open LateAuxiliarySchedule LateAuxiliaryDensity LateAuxiliaryWindow
open LateAuxiliaryReciprocalDensity (anchor scalar)
open LateAuxiliaryIncomingBudget (own c cp)
open LateAuxiliaryPhysicalQuota (mean ordinary)
open AuxiliaryPrintedNativeMoments (lowerConstant lowerConstant_pos)
open scoped Classical Topology BigOperators
set_option autoImplicit false
set_option maxHeartbeats 7500000
set_option maxRecDepth 19500

def floorConstant : ℝ := lowerConstant/(2*c)
theorem fp : 0<floorConstant := div_pos lowerConstant_pos (mul_pos (by norm_num) cp)

def lossFactor : ℝ := 4/floorConstant
theorem lp : 0<lossFactor := div_pos (by norm_num) fp

theorem physical (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {j : ℕ} (late : 12≤j)
    {R : Row} (row : R∈table j) :
    ∀ᶠ N : ℕ in atTop,∀(n q p : ℕ) [NeZero q],n+2=fieldDegree j N →
      0<p → N.Coprime p → (q=1 ∨ q.Prime ∧ baseCut j N≤q) → requests j R N q p →
      (∀l : ℕ,l.Prime → l≤baseCut j N → ¬l∣N) →
      ∀(F : Polynomial (ZMod 2)),F.Monic → Irreducible F → F.natDegree=n+2 →
      ∀(base : BaseFamily N n (fieldHeight j N) F) (jp : 0<N.size),
    0<own j R N q p ∧
      ∀Q∈fieldPrimes (fieldHeight j N),∀r∈offsets (fieldHeight j N),¬Q∣N →
      ∀s : ZMod q,(q=1 ∨ admissible q Q r s) →
      reference j R N q p/2≤((AuxiliaryTaggedPoints.points q p (baseCut j N)
        (fieldHeight j N) (widthAt j R N) Q r s).card:ℝ) →
      floorConstant*own j R N q p≤mean (j:=j) (r:=R) p Q r s (base.form Q r) jp := by
  have dp := (scalePos late R).2.1
  filter_upwards [LateAuxiliaryOuterComparison.boundedParent rh late row,LateAuxiliaryRealizedFloor.original rh grh late row
    1 zero_lt_one,LateAuxiliaryWindow.atBox rh late row 0 1 zero_lt_one,LateAuxiliaryDensity.rational rh late row 1 zero_lt_one,
    requestCaps late row,(AuxiliaryFieldGeometry.heightTop (du j) dp).eventually_gt_atTop 0]
    with N compare floors scalarFloor rationals caps Mp
  intro n q p inst deg pp tag kind req rough F mon irr bd base jp
  let o:=ordinary j N R
  let M:=fieldHeight j N
  let V:=widthAt j R N
  let w:=AuxiliaryNativeWeights.site M V Mp (Nat.pow_pos (by decide))
  let s₀:=scalar j R N q
  let m:=reference j R N q p
  have qp : 0<q := NeZero.pos q
  have qcap := (caps q p qp pp req).2.1
  have one : 1≤AuxiliaryPrintedScales.alphabet mainD 2048 N := Nat.pow_pos (by decide)
  have raw := scalarFloor q 1 qp qcap (by decide) one w (anchor j R N q)
    (by rw [rpow_zero,mul_one];exact div_le_self (LateAuxiliaryReciprocalDensity.anchorNonneg j R N q) (by norm_num))
    le_rfl
  have sp : 0<s₀ := (exp_pos _).trans_le raw.2.2.2.2
  have mp : 0<m := (exp_pos _).trans_le (rationals q p pp kind req)
  refine ⟨mul_pos mp sp,?_⟩
  intro Q hQ r hr alive s root nPop
  let P:=AuxiliaryTaggedPoints.points q p (baseCut j N) M V Q r s
  let d:=LateAuxiliaryWeight.actualDensity q Q r o.ask
  let μ:=mean (j:=j) (r:=R) p Q r s (base.form Q r) jp
  have low := (floors n q p deg pp tag kind req rough F mon irr bd base o Q hQ r hr alive s root jp).2.2.1
  have field (v : ℕ×ℕ) (hv : v∈P) : s₀≤c*d v := by
    let site := LateAuxiliaryWeight.pointSite (j:=j) (r:=R) pp hQ hr s hv
    exact compare q 1 1 site w qp qcap (by decide) one (by decide) one (by decide) (by decide)
  have sum : (P.card:ℝ)*s₀≤c*(∑v∈P,d v) := by
    rw [mul_sum]
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s:=P) field
  have cc : lowerConstant*(∑v∈P,d v)≤μ := by
    change lowerConstant*(if Q∣N then 0 else ∑v∈P,d v)≤μ at low
    rwa [if_neg alive] at low
  have pop : m/2*s₀≤(P.card:ℝ)*s₀ := mul_le_mul_of_nonneg_right nPop sp.le
  apply (mul_le_mul_iff_right₀ cp).mp
  calc
    _ = lowerConstant*(m/2*s₀) := by unfold floorConstant own; dsimp only [m,s₀]; field_simp [cp.ne'] <;> ring
    _ ≤ lowerConstant*((P.card:ℝ)*s₀) := mul_le_mul_of_nonneg_left pop lowerConstant_pos.le
    _ ≤ lowerConstant*(c*(∑v∈P,d v)) := mul_le_mul_of_nonneg_left sum lowerConstant_pos.le
    _ = c*(lowerConstant*(∑v∈P,d v)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left cc cp.le

end LateAuxiliaryOwnDebitReference
set_option linter.hashCommand false in
#print axioms LateAuxiliaryOwnDebitReference.physical
