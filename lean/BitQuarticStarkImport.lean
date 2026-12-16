module

public import BitGenusDirichletFibreCount
public import QuarticStarkContract
public import Mathlib.Analysis.Analytic.Order

@[expose] public section

/-! Apply the quartic Stark contract to the native class-number and fibre bound. -/

noncomputable section
namespace BitQuarticStarkImport

open Set Filter LPPActualPicard LPPActualClassNumber LPPCMMajorOrder LPPWeilFieldModel
open LPPQuarticRealSubfield LPPTraceField BitGenusAnalyticTestValue BitGenusQuarticEstimates
open scoped Polynomial Topology

set_option synthInstance.maxHeartbeats 1400000
set_option maxHeartbeats 5000000

local instance intermediateNumberField (K : Type*) [Field K] [NumberField K]
    (S : IntermediateField ℚ K) : NumberField S where
  to_charZero := inferInstance
  to_finiteDimensional := inferInstance

/-- The separate quadratic Euler identities are stated on the convergent real ray
for the actual ideal series. -/
def QuadraticFactors (K : Type*) [Field K] [NumberField K] : Prop :=
  ∀ S : IntermediateField ℚ K, Module.finrank ℚ S = 2 →
    ∃ (m : ℕ) (_ : 0 < m) (χ : CharacterPhases.Character m), χ ≠ 1 ∧ DirichletCharacter.IsPrimitive χ ∧
      ∀ x : ℝ, 1 < x → (BitGenusIdealZeta.value S x : ℂ) =
        riemannZeta (x : ℂ) * CharacterAbel.continued χ (x : ℂ)

private theorem continued_factor {Z : ℂ → ℂ}
    (hZ : DifferentiableOn ℂ Z ({1}ᶜ : Set ℂ))
    {m : ℕ} (hm : 0 < m) (χ : CharacterPhases.Character m) (nc : χ ≠ 1)
    (ray : ∀ x : ℝ, 1 < x → Z (x : ℂ) =
      riemannZeta (x : ℂ) * CharacterAbel.continued χ (x : ℂ))
    {β : ℝ} (lo : 0 < β) (hi : β < 1) :
    Z (β : ℂ) = riemannZeta (β : ℂ) * CharacterAbel.continued χ (β : ℂ) := by
  let F (z : ℂ) := riemannZeta z * CharacterAbel.continued χ z
  have dF {z : ℂ} (pos : 0 < z.re) (off : z ≠ 1) : DifferentiableAt ℂ F z :=
    (differentiableAt_riemannZeta off).mul (CharacterAbel.regular hm χ nc pos)
  let V := {z : ℂ | 1 < z.re}
  have opV : IsOpen V := isOpen_lt continuous_const Complex.continuous_re
  have offV {z : ℂ} (hz : z ∈ V) : z ∈ ({1}ᶜ : Set ℂ) := by
    intro he
    have hre : z.re = 1 := by simpa using congrArg Complex.re (show z = 1 from he)
    exact (ne_of_gt (show 1 < z.re from hz)) hre
  have dZV : DifferentiableOn ℂ Z V := hZ.mono (fun _ hz => offV hz)
  have dFV : DifferentiableOn ℂ F V := fun z hz =>
    (dF (zero_lt_one.trans (show 1 < z.re from hz)) (offV hz)).differentiableWithinAt
  have path : Tendsto (Complex.ofReal : ℝ → ℂ) (𝓝[>] (2 : ℝ)) (𝓝[≠] (2 : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa only [Complex.ofReal_ofNat] using Complex.continuous_ofReal.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (2 : ℝ) ≤ 𝓝 2)
    · filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (2 : ℝ))] with x hx
      intro e
      exact (ne_of_gt (show 2 < x from hx)) (by simpa using congrArg Complex.re e)
  have eqV : EqOn Z F V := by
    have convexV : Convex ℝ V := (convex_Ioi (1 : ℝ)).linear_preimage Complex.reCLM.toLinearMap
    apply (dZV.analyticOnNhd opV).eqOn_of_preconnected_of_frequently_eq (dFV.analyticOnNhd opV)
      convexV.isPreconnected (z₀ := (2 : ℂ))
      (by change (1 : ℝ) < (2 : ℂ).re; norm_num)
    apply path.frequently
    apply Filter.Eventually.frequently
    filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (2 : ℝ))] with x hx
    exact ray x (lt_trans (by norm_num : (1 : ℝ) < 2) hx)
  let f : ℂ →L[ℝ] ℝ := Complex.reCLM - Complex.imCLM
  let U : Set ℂ := {z | 0 < z.re} ∩ {z | f z < 1}
  have opU : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt f.continuous continuous_const)
  have rightConvex : Convex ℝ {z : ℂ | 0 < z.re} :=
    (convex_Ioi (0 : ℝ)).linear_preimage Complex.reCLM.toLinearMap
  have leftConvex : Convex ℝ {z : ℂ | f z < 1} :=
    (convex_Iio (1 : ℝ)).linear_preimage f.toLinearMap
  have conn : IsPreconnected U := (rightConvex.inter leftConvex).isPreconnected
  have offU {z : ℂ} (hz : z ∈ U) : z ∈ ({1}ᶜ : Set ℂ) := by
    intro he
    have eq : z = 1 := he
    have h : f 1 < 1 := eq ▸ hz.2
    norm_num [f, ContinuousLinearMap.sub_apply] at h
  have dZU : DifferentiableOn ℂ Z U := hZ.mono (fun _ hz => offU hz)
  have dFU : DifferentiableOn ℂ F U := fun _ hz => (dF hz.1 (offU hz)).differentiableWithinAt
  let base : ℂ := 2 + 2 * Complex.I
  have baseU : base ∈ U := by
    change 0 < base.re ∧ f base < 1
    norm_num [base, f, ContinuousLinearMap.sub_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im]
  have baseV : base ∈ V := by
    change (1 : ℝ) < base.re
    norm_num [base, Complex.add_re, Complex.mul_re]
  have eqU := (dZU.analyticOnNhd opU).eqOn_of_preconnected_of_eventuallyEq (dFU.analyticOnNhd opU)
    conn baseU (Filter.eventually_of_mem (opV.mem_nhds baseV) eqV)
  apply eqU
  change 0 < (β : ℂ).re ∧ f (β : ℂ) < 1
  simpa [f, ContinuousLinearMap.sub_apply] using And.intro lo hi

variable {p : ℕ} {a b : ℤ} [Fact (Irreducible (Quartic p a b))]
  [Fact (Irreducible (TracePolynomial a b))]

theorem classBound (R : Regular p a b) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (stark : QuarticStarkContract.Holds (IntermediateField ℚ (QuarticField p a b))
      (fun S => Module.finrank ℚ S) (fullDisc R)
      (maximalInvariant (QuarticField p a b)) (BitGenusIdealZeta.value (QuarticField p a b))
      (fun S => BitGenusIdealZeta.value S)
      (fun G _ z => analyticOrderNatAt G z))
    (quadratic : QuadraticFactors (QuarticField p a b))
    (χ : CharacterPhases.Character (realDisc a b R.regular)) (nonprincipal : χ ≠ 1)
    (traceClassFormula : maximalInvariant (TraceOrder a b) =
      Real.sqrt (realDisc a b R.regular)/4 * (CharacterAbel.continued χ 1).re) :
    sqrtRatio R/((21.243*4.270*5:ℝ)*logDisc R) ≤ actualRatio R := by
  obtain ⟨G, hG, B, Z, functional, _, _, product, canonical, residue, continuation, descent⟩ := stark
  have logNonzero : Real.log (fullDisc R : ℝ) ≠ 0 := by
    have h := BitGenusQuarticDiscriminant.log_fullDisc_gt_two R
    exact (zero_lt_two.trans h).ne'
  have cutoff : cut (fullDisc R)/4 = 1 / (16 * Real.log (fullDisc R : ℝ)) := by
    unfold cut
    field_simp [logNonzero]
    ring
  apply BitGenusDirichletFibreCount.classBound R rh grh
  refine {
    G := G
    entire := hG
    agree := product
    functional := functional
    constant := B
    canonical := canonical
    quarticResidue := residue
    subfieldZeta := Z
    zeroDescent := ?_
    quadraticFactors := ?_
    traceCharacter := χ
    nonprincipal := nonprincipal
    traceClassFormula := traceClassFormula }
  · intro β zero low high
    rw [cutoff] at low
    exact descent β zero low high
  · intro S degree
    obtain ⟨m, hm, ψ, nc, primitive, series⟩ := quadratic S degree
    obtain ⟨regular, realAgreement⟩ := continuation S
    refine ⟨m, hm, ψ, nc, primitive, fun β lo hi => ?_⟩
    exact continued_factor regular hm ψ nc
      (fun x hx => (realAgreement x hx).trans (series x hx)) (by linarith only [lo]) hi

end BitQuarticStarkImport

set_option linter.hashCommand false in
#print axioms BitQuarticStarkImport.classBound
