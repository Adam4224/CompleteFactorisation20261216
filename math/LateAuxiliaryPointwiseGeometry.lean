module

public import LateAuxiliaryTailAtFibre

@[expose] public section

/-! Astra 6.2. The unweighted rational grid bounds the deterministic sum of
site densities and the density-weighted number of nearly parallel pairs. -/
noncomputable section
namespace LateAuxiliaryPointwiseGeometry
open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic
open AuxiliaryPrintedScales AuxiliaryOriginalMoment
open LateAuxiliarySchedule LateAuxiliaryDensity LateAuxiliaryWindow LateAuxiliaryWeight
open LateAuxiliaryProjectionReference LateAuxiliaryWeightedThin
open LateAuxiliaryPhysicalCentre (siteSum points)
open OriginalMainCalibration (Mode)
open PhysicalPointTest
open FifthOwnRationalPopulation (mesh)
open scoped Topology Classical BigOperators
set_option maxHeartbeats 6800000
set_option maxRecDepth 18500

theorem localCaps (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {j : ℕ} (late : 12≤j)
    {r : Row} (row : r∈table j) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀ q p : ℕ,0<p → (q=1 ∨ q.Prime ∧ baseCut j N≤q) →
      requests j r N q p → ∀o : Mode (parentExp j r N) (exponent j r N) ω ω0,
      ∀Q∈fieldPrimes (fieldHeight j N),∀a∈offsets (fieldHeight j N),¬Q∣N →
      ∀s : ZMod q,∀L : ℝ,0≤L →
      let V:=widthAt j r N
      let M:=fieldHeight j N
      let y:=baseCut j N
      let m:=reference j r N q p
      let d:=weightedReference q p o.ask
      count q p y M V Q (a,s)≤L*m →
      AuxiliaryClosePairs.count N q p y M V Q (a,s)≤L*m^2/sqrt (mesh N:ℝ) →
      0≤siteSum q p Q a s o.ask ∧ siteSum q p Q a s o.ask≤(2*capFactor*L)*d ∧
      closeWeight q p Q o.ask (a,s)≤((2*capFactor)^2*L)*d^2/sqrt (mesh N:ℝ) := by
  filter_upwards [pointCap rh grh late row ω ω0,LateAuxiliaryWeightedProjection.mLower rh late row] with N caps ml
  intro q p pp kind req o Q hQ a ha branch s L L0 V M y m d nodes near
  let μ:=meanDensity q p o.ask
  let c:=2*capFactor*μ
  have C0 : 0≤2*capFactor := mul_nonneg (by norm_num) (exp_pos _).le
  obtain ⟨μ0,md,atPoint⟩:=caps q p pp kind req o
  have m0 : 0<m := (exp_pos _).trans_le (ml q p pp kind req)
  have c0 : 0≤c := mul_nonneg C0 μ0
  let U:=points (j:=j) (r:=r) (N:=N) q p Q a s
  let f:=actualDensity q Q a o.ask
  have atSite (v : ℕ×ℕ) (hv:v∈U) : 0≤f v ∧ f v≤c := atPoint Q hQ a ha s v hv
  have S0 : 0≤siteSum q p Q a s o.ask := by
    rw [siteSum,if_neg branch]
    exact sum_nonneg (fun v hv=>(atSite v hv).1)
  have sumCap : siteSum q p Q a s o.ask≤(U.card:ℝ)*c := by
    rw [siteSum,if_neg branch]
    exact (sum_le_sum (fun v hv=>(atSite v hv).2)).trans_eq (by rw [sum_const,nsmul_eq_mul])
  have cCount : closeWeight q p Q o.ask (a,s)≤c^2*AuxiliaryClosePairs.count N q p y M V Q (a,s) := by
    unfold closeWeight AuxiliaryClosePairs.count
    simp only [mul_comm (c^2),←nsmul_eq_mul,←sum_const]
    apply sum_le_sum
    intro z hz
    obtain ⟨v,w⟩:=mem_product.mp (mem_filter.mp hz).1
    rw [pow_two]
    exact mul_le_mul (atSite _ v).2 (atSite _ w).2 (atSite _ w).1 c0
  have eS : (L*m)*c=(2*capFactor*L)*(m*μ) := by dsimp only [c];ring
  have eC : c^2*(L*m^2/sqrt (mesh N:ℝ))=((2*capFactor)^2*L)*(m*μ)^2/sqrt (mesh N:ℝ) := by dsimp only [c];ring
  refine ⟨S0,sumCap.trans ((mul_le_mul_of_nonneg_right nodes c0).trans
    (eS.le.trans (mul_le_mul_of_nonneg_left md (mul_nonneg C0 L0)))),?_⟩
  exact cCount.trans ((mul_le_mul_of_nonneg_left near (sq_nonneg c)).trans (eC.le.trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg m0.le μ0) md 2)
      (mul_nonneg (sq_nonneg _) L0)) (sqrt_nonneg _))))

end LateAuxiliaryPointwiseGeometry
