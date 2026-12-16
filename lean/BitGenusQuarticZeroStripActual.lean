module

public import BitGenusQuarticZeroStripIdeal

@[expose] public section

/-! Astra 6.2. Specialize exact zero confinement to the actual quartic
completion, with its nonzero value at one justified by the residue. -/
noncomputable section
namespace BitGenusQuarticZeroStripActual

open Filter NumberField LPPActualClassNumber LPPActualPicard LPPCMMajorOrder
open LPPWeilFieldModel LPPQuarticRealSubfield BitGenusQuarticEstimates
open LPPTraceField (TracePolynomial traceIrreducible)
open BitGenusQuarticZeroStripBoundary
open scoped Topology Polynomial

variable {p : ℕ} {a b : ℤ} [Fact (Irreducible (Quartic p a b))]
local notation "L" => QuarticField p a b

theorem at_one (R : Regular p a b) (G : ℂ→ℂ) (continuous : ContinuousAt G 1)
    (agree : ∀ x : ℝ, 1<x → G (x:ℂ)=BitGenusQuarticCompletionMatch.product R x)
    (residue : Tendsto (fun s : ℝ => (s-1)*BitGenusIdealZeta.value L s)
      (𝓝[>] 1) (𝓝 (((2*Real.pi)^2 / Real.sqrt (fullDisc R))*maximalInvariant L))) :
    G 1≠0 := by
  letI : Fact (Irreducible (TracePolynomial a b)) := ⟨traceIrreducible R.regular⟩
  have hG : Tendsto (fun s : ℝ => G (s:ℂ)) (𝓝[>] 1) (𝓝 (G 1)) := by
    have h := continuous.comp (x:=(1:ℝ)) Complex.continuous_ofReal.continuousAt
    have ht := h.tendsto
    change Tendsto (fun s : ℝ => G (s:ℂ)) (𝓝 (1:ℝ)) (𝓝 (G ((1:ℝ):ℂ))) at ht
    rw [Complex.ofReal_one] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  have hF := ((BitGenusResidueEndpoint.quartic_limit R residue).const_mul (2:ℝ))
  have hC := (Complex.continuous_ofReal.tendsto (2*maximalInvariant L)).comp hF
  have other : Tendsto (fun s : ℝ => G (s:ℂ)) (𝓝[>] 1)
      (𝓝 (((2:ℝ)*maximalInvariant L : ℝ):ℂ)) := by
    apply hC.congr'
    filter_upwards [self_mem_nhdsWithin (s:=Set.Ioi (1:ℝ))] with s hs
    exact ((agree s hs).trans (BitGenusQuarticCompletionMatch.product_eq R s)).symm
  have h : G 1 = (((2:ℝ)*maximalInvariant L : ℝ):ℂ) := tendsto_nhds_unique hG other
  have cls : 0 < classNumber L := Fintype.card_pos
  have reg := BitGenusRealRankOneRegulator.regulator_pos L (BitGenusRealCMPlaces.quartic_rank R)
  have pos : 0 < maximalInvariant L :=
    div_pos (mul_pos (Nat.cast_pos.mpr cls) reg) (Nat.cast_pos.mpr (Units.torsionOrder_pos L))
  rw [h]
  exact_mod_cast (mul_pos (by norm_num : (0:ℝ)<2) pos).ne'

theorem strip (R : Regular p a b) (Z G : ℂ→ℂ) (continuous : ContinuousAt G 1)
    (symmetry : ∀ z, G (1-z)=G z)
    (agree : ∀ z : ℂ, 1≤z.re → z≠1 → G z=completionFactor (fullDisc R) z*Z z)
    (series : ∀ z : ℂ, 1<z.re → Z z=BitGenusQuarticZeroStripIdeal.value L z)
    (analytic : ∀ z : ℂ, 1≤z.re → z≠1 → DifferentiableAt ℂ Z z)
    (euler : ∀ z : ℂ, 1<z.re → HasProd
      (fun P : {P : Ideal (𝓞 L) // Prime P} => (1-((Ideal.absNorm P.val : ℝ):ℂ)^(-z))⁻¹) (Z z))
    (residue : Tendsto (fun s : ℝ => (s-1)*BitGenusIdealZeta.value L s)
      (𝓝[>] 1) (𝓝 (((2*Real.pi)^2 / Real.sqrt (fullDisc R))*maximalInvariant L)))
    {z : ℂ} (zero : G z=0) : 0<z.re ∧ z.re<1 := by
  have series_real (s : ℝ) (hs : 1<s) : Z (s:ℂ) = (BitGenusIdealZeta.value L s:ℂ) :=
    (series (s:ℂ) (by simpa using hs)).trans (BitGenusQuarticZeroStripIdeal.ofReal L s)
  have real_agree (s : ℝ) (hs : 1<s) :
      G (s:ℂ)=BitGenusQuarticCompletionMatch.product R s := by
    rw [agree _ (by simpa using hs.le) (by exact_mod_cast hs.ne'), series_real s hs]
    simp [completionFactor,BitGenusQuarticCompletionMatch.product]
  have endpoint := at_one R G continuous real_agree residue
  have D : (0:ℝ)<fullDisc R := by
    exact_mod_cast (Nat.zero_lt_of_lt (LPPActualIndexData.actual R).deltaK_gt_one)
  have simple : ∃ c : ℂ, Tendsto (fun s : ℝ => ((s-1:ℝ):ℂ)*Z (s:ℂ)) (𝓝[>] 1) (𝓝 c) := by
    let c := ((2*Real.pi)^2 / Real.sqrt (fullDisc R))*maximalInvariant L
    refine ⟨(c:ℂ), ?_⟩
    have h := (Complex.continuous_ofReal.tendsto c).comp residue
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin (s:=Set.Ioi (1:ℝ))] with s hs
    rw [Function.comp_apply,Complex.ofReal_mul,series_real s hs]
  have bounds := BitGenusQuarticZeroStripIdeal.three_four_one L Z euler
  exact exact_strip Z G D endpoint symmetry agree
    (fun _ h => BitGenusQuarticZeroStripEuler.right_of_threeFourOne Z bounds h)
    simple analytic bounds zero

end BitGenusQuarticZeroStripActual

set_option linter.hashCommand false in
#print axioms BitGenusQuarticZeroStripActual.strip
