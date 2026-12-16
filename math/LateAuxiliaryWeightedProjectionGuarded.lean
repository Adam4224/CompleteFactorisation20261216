module

public import LateAuxiliaryWeightedProjectionOnTape
public import LateAuxiliaryBadField

@[expose] public section

/-! Astra 6.2. The original complete weighted rational projection
includes the terminal rational factor branch with zero observed count. -/
noncomputable section
namespace LateAuxiliaryWeightedProjectionGuarded
open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic
open LateAuxiliarySchedule LateAuxiliaryDensity LateAuxiliaryWindow LateAuxiliaryWeightedProjection
open AuxiliaryOriginalMoment AuxiliaryTaggedEnergy
open FifthOwnRationalPopulation (workScale)
open OriginalMainCalibration (Mode)
open PhysicalPointTest
open scoped Topology Classical BigOperators

set_option maxHeartbeats 5300000
set_option maxRecDepth 15000

def guardedError {j : ℕ} {r : Row} {N : ℕ} (q p Q : ℕ)
    (o : Request (exponent j r N)) (t : ℕ×ZMod q) : ℝ :=
  if Q∣N then (bias (fieldHeight j N) Q)^2 else error q p Q o t

theorem prospective (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {j : ℕ} (late : 12≤j) {r : Row} (row : r∈table j) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀(q p : ℕ) [NeZero q],0<p → p.Coprime q →
      (q=1 ∨ q.Prime ∧ baseCut j N≤q) → requests j r N q p →
      ∀o : Mode (parentExp j r N) (exponent j r N) ω ω0,
      avg q (fieldHeight j N) (fun Q t=>guardedError q p Q o.ask t)≤
        2*exp (-(reserve j/2)*H N)+8*exp (-workScale N/16)+4*exp (-workScale N/4) := by
  have d0 := (scalePos late r).2.1
  filter_upwards [LateAuxiliaryWeightedProjection.prospective rh grh late row ω ω0,
    LateAuxiliaryBadField.prospective rh late,(AuxiliaryFieldGeometry.heightTop (du j) d0).eventually_ge_atTop 32]
    with N raw bad M32
  intro q p inst pp pc cond req o
  let M := fieldHeight j N
  have cmp : avg q M (fun Q t=>guardedError q p Q o.ask t)≤
      avg q M (fun Q t=>error q p Q o.ask t+4*LateAuxiliaryBadField.test N Q) := by
    apply avgMono
    intro Q hQ t _
    unfold guardedError LateAuxiliaryBadField.test
    by_cases h : Q∣N
    · rw [if_pos h,if_pos h,mul_one]
      have hb := biasCap M32 hQ
      have z := pow_le_pow_left₀ hb.1 hb.2 2
      norm_num at z
      exact z.trans (le_add_of_nonneg_left (sq_nonneg _))
    · simp only [if_neg h,mul_zero,add_zero,le_refl]
  rw [avgAdd,avgScale] at cmp
  exact cmp.trans (add_le_add (raw q p pp pc cond req o)
    (mul_le_mul_of_nonneg_left (bad q) (by norm_num)))

theorem marked (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {j : ℕ} (late : 12≤j) {r : Row} (row : r∈table j) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀(n q p : ℕ) [Fact q.Prime],n+2=fieldDegree j N →
      0<p → p.Coprime q → baseCut j N≤q → requests j r N q p →
      ∀(large : 64≤N.size) (f : ℕ→ℕ→FieldIncidences.Form (n+2))
        (o : Mode (parentExp j r N) (exponent j r N) ω ω0),
      let M := fieldHeight j N
      let u := AuxiliaryActualRootLaw.sampler N large
      let mass := markedMean u M f (fun _ _ (_ : ZMod q) _=>1)
      1/8≤mass ∧ mass≤3 ∧
      markedMean u M f (fun Q a s _=>guardedError q p Q o.ask (a,s))/mass≤
        48*exp (-(reserve j/2)*H N)+192*exp (-workScale N/16)+96*exp (-workScale N/4) := by
  filter_upwards [prospective rh grh late row ω ω0,requestCaps late row,
    LateAuxiliaryMarkNormalization.original rh late] with N raw caps mark
  intro n q p inst deg pp pc yq req large f o M u mass
  have qc := (caps q p inst.out.pos pp req).2.1
  have h := raw q p pp pc (Or.inr ⟨inst.out,yq⟩) req o
  obtain ⟨lo,up,g⟩ := mark n q deg yq qc large f
  have nn (Q : ℕ) (_hQ : Q∈fieldPrimes M) (t : ℕ×ZMod q) (_ht : t∈labels q M Q) :
      0≤guardedError q p Q o.ask t := by
    unfold guardedError
    split <;> exact sq_nonneg _
  have z := g (fun Q t=>guardedError q p Q o.ask t) nn
  refine ⟨lo,up,z.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤24)).trans_eq (by ring)

end LateAuxiliaryWeightedProjectionGuarded
#print axioms LateAuxiliaryWeightedProjectionGuarded.prospective
#print axioms LateAuxiliaryWeightedProjectionGuarded.marked
