module

public import LateAuxiliaryRealizedFloor
public import AuxiliaryExecutedCellPrice

@[expose] public section

/-! Astra 6.2. Exact relative volume and dyadic probabilities for the
actual counter quotas at every generated late auxiliary row. -/
noncomputable section
namespace LateAuxiliaryRawQuota
open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic
open ActualFieldDegree AuxiliaryPrintedScales LateAuxiliarySchedule LateAuxiliaryDensity
open LateAuxiliaryWindow OriginalMainCalibration PhysicalPointTest
open FifthOwnRationalPopulation (timeTop)
open scoped Topology Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 6900000
set_option maxRecDepth 17000

def inverse (j N : ℕ) : ℕ := alphabet (du j) (charge j) N

def raw (j N : ℕ) : ℕ :=
  4096*(128*FifthPrintedRawQuota.repeats N+FifthPrintedRawQuota.repeats N)*inverse j N

def algebraic (j N : ℕ) : ℕ := 4096*inverse j N*FifthPrintedRawQuota.repeats N

def verified (N : ℕ) : ℕ := 128*FifthPrintedRawQuota.repeats N

theorem inverseLower {j : ℕ} (late : 12≤j) {c : ℝ} (room : c<charge j) :
    ∀ᶠ N : ℕ in atTop,exp (c*H N)≤(inverse j N:ℝ) := by
  have bp := (scalePos late (first j)).1
  have dp := (scalePos late (first j)).2.1
  have cp : 0<charge j := add_pos bp (LateAuxiliaryMargins.epsilonPos j)
  filter_upwards [(alphabetScale (du j) (charge j) dp cp).eventually (lt_mem_nhds room),
    timeTop.eventually_gt_atTop 0] with N limit H0
  exact exp_le_exp.mpr ((lt_div_iff₀ H0).mp limit).le |>.trans_eq
    (exp_log (Nat.cast_pos.mpr (Nat.pow_pos (by decide : 0<(2:ℕ)))))

theorem rationalRelative (rh : RiemannHypothesis) {j : ℕ} (late : 12≤j)
    {R : Row} (row : R∈table j) (ε : ℝ) (ep : 0<ε) (small : rationalLoss j+ε/2<base j) :
    ∀ᶠ N : ℕ in atTop,∀q p : ℕ,0<q → 0<p →
      (q=1 ∨ q.Prime ∧ baseCut j N≤q) → requests j R N q p →
    let V:=widthAt j R N
    (V:ℝ)^2/((p:ℝ)*q)*exp (-((rationalLoss j+ε)*H N))≤LateAuxiliaryDensity.reference j R N q p := by
  let η := ε/2
  have ηp := half_pos ep
  obtain ⟨bp,dp,_⟩:=scalePos late R
  have margin:=LateAuxiliaryRows.all late R row
  have ep' := (bp.trans_le margin.childLower).trans margin.room
  have md : 0<mainD := by norm_num [mainD]
  have sEq : 1/du j/(3*base j)=rationalLoss j := by
    unfold rationalLoss
    rw [div_div]
    ring
  have enough : 1/du j/(3*base j)+η<base j := by rw [sEq]; exact small
  filter_upwards [AuxiliaryTaggedPopulation.numerator rh (du j) R.width mainD (base j) mainD 2048 η
    dp ep' md bp md (by norm_num) ηp enough,
    (AuxiliaryRationalReference.alphTop (du j) R.width dp ep').eventually (AuxiliaryTaggedPopulation.den rh),
    (AuxiliaryRationalReference.alphTop (du j) R.width dp ep').eventually_gt_atTop 1,
    (AuxiliaryFieldGeometry.heightTop (du j) dp).eventually_gt_atTop 0,requestCaps late row,
    AuxiliaryRationalReference.logDenCost (du j) R.width η dp ep' ηp] with
    N num den Vp Mp caps logCost
  intro q p qp pp cond req V
  obtain ⟨zp,A⟩ := num q p pp (caps q p qp pp req).2.2 cond
  have b := AuxiliaryRationalReference.finiteVolume (ρ:=exp (-((1/du j/(3*base j)+η)*H N)))
    qp pp Mp Vp (exp_pos _).le zp A (den q p)
  have ℓ := exp_le_exp.mpr logCost
  rw [exp_log (mul_pos (by norm_num) (log_pos (Nat.one_lt_cast.mpr Vp)))] at ℓ
  have qr : 0<(q:ℝ) := Nat.cast_pos.mpr qp
  have pr : 0<(p:ℝ) := Nat.cast_pos.mpr pp
  have ld : 0<log (V:ℝ) := log_pos (Nat.one_lt_cast.mpr Vp)
  have h : 8192*(p:ℝ)*q*log (V:ℝ)≤((p:ℝ)*q)*exp (η*H N) := by
    change 8192*(p:ℝ)*q*log (alphabet (du j) R.width N:ℝ)≤_
    convert mul_le_mul_of_nonneg_left ℓ (mul_nonneg pr.le qr.le) using 1; ring
  apply le_trans _ ((div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) (exp_pos _).le)
    (mul_pos (mul_pos (mul_pos (by norm_num) pr) qr) ld) h).trans b)
  have eq : exp (-((rationalLoss j+ε)*H N))=exp (-((1/du j/(3*base j)+η)*H N))/exp (η*H N) := by
    rw [←exp_sub,sEq]
    congr 1
    dsimp only [η]
    ring
  dsimp only [V,widthAt]
  rw [eq]
  apply le_of_eq
  ring

end LateAuxiliaryRawQuota
set_option linter.hashCommand false in
#print axioms LateAuxiliaryRawQuota.inverseLower
set_option linter.hashCommand false in
#print axioms LateAuxiliaryRawQuota.rationalRelative
