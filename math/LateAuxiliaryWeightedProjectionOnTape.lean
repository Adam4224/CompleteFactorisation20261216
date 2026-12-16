module

public import LateAuxiliaryWeightedProjection
public import LateAuxiliaryMarkNormalization

@[expose] public section

/-! Astra 6.2. The deterministic denominator-weighted rational projection
on each original late auxiliary field draw, marked and unmarked. -/
noncomputable section
namespace LateAuxiliaryWeightedProjectionOnTape
open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic
open LateAuxiliarySchedule LateAuxiliaryDensity LateAuxiliaryWindow LateAuxiliaryWeightedProjection
open AuxiliaryPrintedScales AuxiliaryOriginalMoment AuxiliaryTaggedEnergy
open FifthOwnRationalPopulation (workScale)
open OriginalMainCalibration (Mode)
open scoped Topology Classical BigOperators

set_option maxHeartbeats 5100000
set_option maxRecDepth 14800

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
      markedMean u M f (fun Q a s _=>error q p Q o.ask (a,s))/mass≤
        48*exp (-(reserve j/2)*H N)+192*exp (-workScale N/16) := by
  filter_upwards [prospective rh grh late row ω ω0,requestCaps late row,
    LateAuxiliaryMarkNormalization.original rh late] with N raw caps mark
  intro n q p inst deg pp pc yq req large f o M u mass
  have qc := (caps q p inst.out.pos pp req).2.1
  have h := raw q p pp pc (Or.inr ⟨inst.out,yq⟩) req o
  obtain ⟨lo,up,g⟩ := mark n q deg yq qc large f
  refine ⟨lo,up,(g (fun Q t=>error q p Q o.ask t) (fun _ _ _ _=>sq_nonneg _)).trans ?_⟩
  exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤24)).trans_eq (by ring)

theorem unmarked (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {j : ℕ} (late : 12≤j) {r : Row} (row : r∈table j) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀p : ℕ,0<p → requests j r N 1 p →
      ∀o : Mode (parentExp j r N) (exponent j r N) ω ω0,
      originalMean (fieldHeight j N) (fun Q a=>error 1 p Q o.ask (a,0))≤
        2*exp (-(reserve j/2)*H N)+8*exp (-workScale N/16) := by
  filter_upwards [prospective rh grh late row ω ω0] with N h
  intro p pp req o
  let M := fieldHeight j N
  have z := h 1 p pp (Nat.coprime_one_right p) (Or.inl rfl) req o
  have unfiltered (Q : ℕ) : labels 1 M Q=(offsets M) ×ˢ (univ : Finset (ZMod 1)) := by
    unfold labels
    apply filter_true_of_mem
    intro t _
    have eq : ((t.1:ZMod 1)-(Q:ZMod 1)*t.2)=1 := Subsingleton.elim _ _
    rw [eq]
    exact isUnit_one
  have eq : avg 1 M (fun Q t=>error 1 p Q o.ask t)=
      originalMean M (fun Q a=>error 1 p Q o.ask (a,0)) := by
    unfold avg originalMean
    simp only [unfiltered,sum_product,Nat.cast_one,mul_one]
    simp only [show ∀s : ZMod 1,s=0 from fun _=>Subsingleton.elim _ _,
      sum_const,card_univ,ZMod.card,nsmul_eq_mul,one_mul,Nat.cast_one]
  exact eq ▸ z

end LateAuxiliaryWeightedProjectionOnTape
#print axioms LateAuxiliaryWeightedProjectionOnTape.marked
#print axioms LateAuxiliaryWeightedProjectionOnTape.unmarked
