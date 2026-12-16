module

public import LateAuxiliaryPhysicalCentre

@[expose] public section

/-! Astra 6.2. Arbitrarily accurate full squared comparison of the physical
site sum with the deterministic rational reference, on the original mark. -/
noncomputable section
namespace LateAuxiliaryPhysicalCentreL2
open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic
open LateAuxiliarySchedule LateAuxiliaryDensity LateAuxiliaryWindow LateAuxiliaryWeight
open LateAuxiliaryProjectionReference LateAuxiliaryWeightedProjection LateAuxiliaryWeightedProjectionGuarded
open AuxiliaryPrintedScales AuxiliaryOriginalMoment AuxiliaryTaggedEnergy
open OriginalMainCalibration (Mode)
open PhysicalPointTest
open FifthOwnRationalPopulation (workScale)
open scoped Topology Classical BigOperators
set_option maxHeartbeats 7400000
set_option maxRecDepth 17000

def gapSq {j : ℕ} {r : Row} {N : ℕ} (q p Q a : ℕ) (s : ZMod q)
    (o : Request (exponent j r N)) : ℝ :=
  (LateAuxiliaryPhysicalCentre.siteSum q p Q a s o/weightedReference q p o-bias (fieldHeight j N) Q)^2

def rationalError (j N : ℕ) : ℝ :=
  2*exp (-(reserve j/2)*H N)+8*exp (-workScale N/16)+4*exp (-workScale N/4)

private theorem compare {x y b η : ℝ} (η0 : 0≤η) (b0 : 0≤b) (b2 : b≤2)
    (h : |x-y|≤η*y) :
    (x-b)^2 ≤ 16*η^2+(2+4*η^2)*(y-b)^2 := by
  have u := pow_le_pow_left₀ (abs_nonneg (x-y)) h 2
  rw [sq_abs,mul_pow] at u
  have v : (x-b)^2≤2*(x-y)^2+2*(y-b)^2 := by nlinarith only [sq_nonneg ((x-y)-(y-b))]
  have w : y^2≤2*(y-b)^2+8 := by
    have t := pow_le_pow_left₀ b0 b2 2
    nlinarith only [sq_nonneg ((y-b)-b),t]
  have m := mul_le_mul_of_nonneg_left w (sq_nonneg η)
  nlinarith only [u,v,m,η0]

theorem prospective (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {j : ℕ} (late : 12≤j) {r : Row} (row : r∈table j) (ω : ℝ) (ω0 : 0<ω) (η : ℝ) (ep : 0<η) :
    ∀ᶠ N : ℕ in atTop,∀(q p : ℕ) [NeZero q],0<p → p.Coprime q →
      (q=1 ∨ q.Prime ∧ baseCut j N≤q) → requests j r N q p →
      ∀o : Mode (parentExp j r N) (exponent j r N) ω ω0,
      avg q (fieldHeight j N) (fun Q t=>gapSq q p Q t.1 t.2 o.ask) ≤
        16*η^2+(2+4*η^2)*rationalError j N := by
  have ht := AuxiliaryFieldGeometry.heightTop (du j) (scalePos late r).2.1
  filter_upwards [LateAuxiliaryWeightedProjectionGuarded.prospective rh grh late row ω ω0,
    LateAuxiliaryProjectionReference.component rh grh late row ω ω0,
    LateAuxiliaryPhysicalCentre.siteCompare rh grh late row ω η ω0 ep,
    ht.eventually_ge_atTop 32,ht.eventually AuxiliaryFieldGeometry.priceSmall] with N raw component sites M32 Mprice
  intro q p inst pp pc cond req o
  let M := fieldHeight j N
  let m := weightedReference q p o.ask
  have m0 : 0<m := (exp_pos _).trans_le (component q p pp cond req o)
  have env : 0<envSize M := (div_pos
    (sq_pos_of_pos (Nat.cast_pos.mpr ((by decide : 0<32).trans_le M32)))
    (mul_pos (by norm_num) (log_pos (Nat.one_lt_cast.mpr ((by decide : 1<32).trans_le M32))))).trans_le
      (FifthOwnRationalPopulation.envLower rh M32 Mprice)
  have h (Q : ℕ) (hQ : Q∈fieldPrimes M) (t : ℕ×ZMod q) (ht : t∈labels q M Q) :
      gapSq q p Q t.1 t.2 o.ask≤16*η^2+(2+4*η^2)*guardedError q p Q o.ask t := by
    obtain ⟨a,s⟩ := t
    have ha := (mem_product.mp (mem_filter.mp ht).1).1
    let x := LateAuxiliaryPhysicalCentre.siteSum q p Q a s o.ask/m
    let y := LateAuxiliaryPhysicalCentre.weightedSum q p Q a s o.ask/m
    let b := bias M Q
    have wb : |x-y|≤η*y := by
      dsimp only [x,y]
      rw [←sub_div,abs_div,abs_of_pos m0,←mul_div_assoc]
      exact div_le_div_of_nonneg_right (sites q p (NeZero.pos q) pp req o Q hQ a ha s) m0.le
    have id : guardedError q p Q o.ask (a,s)=(y-b)^2 := by
      dsimp only [y,b]
      unfold guardedError LateAuxiliaryPhysicalCentre.weightedSum
      by_cases h : Q∣N
      · simp [h,M]
      · rw [if_neg h,if_neg h]
        rfl
    rw [id]
    exact compare ep.le (biasCap M32 hQ).1 (biasCap M32 hQ).2 wb
  have z := avgMono (q:=q) (M:=M) h
  rw [avgAdd,avgScale q M (2+4*η^2) (fun Q t=>guardedError q p Q o.ask t)] at z
  exact z.trans (add_le_add (avgConst (mul_nonneg (by norm_num) (sq_nonneg η)) env)
    (mul_le_mul_of_nonneg_left (raw q p pp pc cond req o) (by positivity)))

theorem marked (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {j : ℕ} (late : 12≤j) {r : Row} (row : r∈table j) (ω : ℝ) (ω0 : 0<ω) (η : ℝ) (ep : 0<η) :
    ∀ᶠ N : ℕ in atTop,∀(n q p : ℕ) [Fact q.Prime],n+2=fieldDegree j N →
      0<p → p.Coprime q → baseCut j N≤q → requests j r N q p →
      ∀(large : 64≤N.size) (f : ℕ→ℕ→FieldIncidences.Form (n+2))
        (o : Mode (parentExp j r N) (exponent j r N) ω ω0),
      let M := fieldHeight j N
      let u := AuxiliaryActualRootLaw.sampler N large
      let mass := markedMean u M f (fun _ _ (_ : ZMod q) _=>1)
      1/8≤mass ∧ mass≤3 ∧
      markedMean u M f (fun Q a s _=>gapSq q p Q a s o.ask)/mass≤
        384*η^2+24*(2+4*η^2)*rationalError j N := by
  filter_upwards [prospective rh grh late row ω ω0 η ep,requestCaps late row,
    LateAuxiliaryMarkNormalization.original rh late] with N raw caps mark
  intro n q p inst deg pp pc yq req large f o M u mass
  have qc := (caps q p inst.out.pos pp req).2.1
  obtain ⟨lo,up,g⟩ := mark n q deg yq qc large f
  have z := g (fun Q t=>gapSq q p Q t.1 t.2 o.ask) (fun Q _ t _=>sq_nonneg _)
  have l := mul_le_mul_of_nonneg_left (raw q p pp pc (Or.inr ⟨inst.out,yq⟩) req o)
    (by norm_num : (0:ℝ)≤24)
  exact ⟨lo,up,z.trans (l.trans_eq (by ring))⟩

end LateAuxiliaryPhysicalCentreL2
#print axioms LateAuxiliaryPhysicalCentreL2.marked
