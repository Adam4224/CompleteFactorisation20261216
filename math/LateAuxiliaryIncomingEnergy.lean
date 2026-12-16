module

public import PhysicalLateAuxiliaryActual
public import AuxiliaryChildDebit

@[expose] public section

/-! Astra 6.2. The count square used by incoming incidence is taken
over the entire original marked tape, including deficient fibres. -/
noncomputable section
namespace LateAuxiliaryIncomingEnergy
open Filter Real Finset FifthIncoming FifthIncomingPublic
open LateAuxiliarySchedule LateAuxiliaryDensity LateAuxiliaryWindow
open LateAuxiliaryProjectionReference (weightedReference)
open LateAuxiliaryWeightedProjection (bias biasCap)
open OriginalMainCalibration (Mode)
open PhysicalPointTest
open AuxiliaryChildDebit (Mask childMass masked)
open scoped Classical Topology BigOperators
set_option autoImplicit false
set_option maxHeartbeats 7800000
set_option maxRecDepth 20000

def count {j N q n : ℕ} {R : Row} (p : ℕ) (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (o : Request (exponent j R N)) (Q r : ℕ) (s : ZMod q) (xs : List (Option ℤ)) : ℝ :=
  LateAuxiliaryCountDecomposition.hits p Q r s (f Q r) o (PhysicalFiniteSampler.decode (n+2) xs)

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {j : ℕ} (late : 12≤j)
    {R : Row} (row : R∈table j) :
    ∀ᶠ N : ℕ in atTop,∀(n q p : ℕ) [Fact q.Prime],n+2=fieldDegree j N → 0<p → p.Coprime q → N.Coprime p →
    baseCut j N≤q → requests j R N q p → (∀l : ℕ,l.Prime → l≤baseCut j N → ¬l∣N) →
    ∀(B₂ : Polynomial (ZMod 2)),Irreducible B₂ → B₂.Monic → B₂.natDegree=n+2 →
    ∀(base : BaseFamily N n (fieldHeight j N) B₂) (large : 64≤N.size)
    (o : Mode (parentExp j R N) (exponent j R N) 1 zero_lt_one),
    let M:=fieldHeight j N
    let d:=weightedReference q p o.ask
    let μ:=markedMean (AuxiliaryActualRootLaw.sampler N large) M base.form (q:=q)
    let Z:=count (q:=q) p base.form o.ask
    0<d ∧ μ (fun Q r s xs=>(Z Q r s xs)^2)≤(125*d)^2 := by
  have dp := (scalePos late R).2.1
  filter_upwards [PhysicalLateAuxiliaryActual.marked rh grh late row 1 zero_lt_one 1 zero_lt_one,
    (AuxiliaryFieldGeometry.heightTop (du j) dp).eventually_ge_atTop 32] with N law M32
  intro n q p inst deg pp pq tag yq req rough B₂ irr mon bd base large o M d μ Z
  let E := fun Q r s xs=>(Z Q r s xs/d-bias M Q)^2
  obtain ⟨hp,ml,mu,_,sq⟩:=law n q p deg pp pq tag yq req rough B₂ irr mon bd base large o
  have mass : 0<μ (fun _ _ _ _=>1) := (by norm_num : (0:ℝ)<1/8).trans_le ml
  have b : μ E≤3 := by
    have u := (div_le_iff₀ mass).mp sq
    change μ E≤1*μ (fun _ _ _ _=>1) at u
    exact u.trans ((one_mul _).le.trans mu)
  have K := orderedOnMarks (AuxiliaryActualRootLaw.sampler N large) M base.form
    (fun Q r s xs=>(Z Q r s xs)^2) (fun Q r s xs=>2*d^2*E Q r s xs+8*d^2*(1:ℝ)) (by
      intro Q hQ r _ s xs _
      let z := Z Q r s xs
      let v := bias M Q
      have c := biasCap M32 hQ
      have vs : v^2≤4 := (pow_le_pow_left₀ c.1 c.2 2).trans_eq (by norm_num)
      have equiv : d^2*(z/d-v)^2=(z-d*v)^2 := by field_simp [show d ≠ 0 from hp.ne'] <;> ring
      have norm : z^2≤2*d^2*(z/d-v)^2+2*d^2*v^2 := calc
        _ ≤ 2*(z-d*v)^2+2*d^2*v^2 := by nlinarith only [sq_nonneg (z-2*d*v)]
        _ = _ := by rw [←equiv]; ring
      change z^2≤2*d^2*(z/d-v)^2+8*d^2*1
      exact norm.trans (add_le_add_right
        ((mul_le_mul_of_nonneg_left vs (by positivity : 0≤2*d^2)).trans_eq (by ring)) _))
  change μ (fun Q r s xs=>(Z Q r s xs)^2)≤μ (fun Q r s xs=>2*d^2*E Q r s xs+8*d^2*(1:ℝ)) at K
  have form : μ (fun Q r s xs=>2*d^2*E Q r s xs+8*d^2*(1:ℝ)) =
      (2*d^2)*μ E+(8*d^2)*μ (fun _ _ _ _=>1) := by
    dsimp only [μ]
    rw [addOnMarks,scaleOnMarks,scaleOnMarks]
  rw [form] at K
  refine ⟨hp,K.trans ?_⟩
  have t := add_le_add (mul_le_mul_of_nonneg_left b (by positivity : 0≤2*d^2))
    (mul_le_mul_of_nonneg_left mu (by positivity : 0≤8*d^2))
  exact t.trans (by nlinarith only [sq_nonneg d])

end LateAuxiliaryIncomingEnergy
set_option linter.hashCommand false in
#print axioms LateAuxiliaryIncomingEnergy.original
