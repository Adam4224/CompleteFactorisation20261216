module

public import BitGenusQuarticIdealContinuation
public import BitGenusQuarticZeroStripActual
public import BitGenusQuarticZeroStripIdealProduct

@[expose] public section

/-! Astra 6.2. Zero confinement for the actual quartic completion. -/
noncomputable section
namespace BitGenusQuarticPhysicalStrip
open Filter LPPActualClassNumber LPPActualPicard LPPCMMajorOrder
open LPPWeilFieldModel LPPQuarticRealSubfield BitGenusQuarticEstimates
open BitGenusQuarticZeroStripBoundary BitGenusQuarticIdealContinuation
open scoped Topology Polynomial

variable {p : ℕ} {a b : ℤ} [Fact (Irreducible (Quartic p a b))]

theorem strip (R : Regular p a b) {G : ℂ → ℂ} (entire : Differentiable ℂ G)
    (agree : ∀ s : ℝ, 1 < s → G s = BitGenusQuarticCompletionMatch.product R s)
    (functional : ∀ z, G (1-z) = G z)
    (residue : Tendsto (fun s : ℝ => (s-1)*BitGenusIdealZeta.value (QuarticField p a b) s)
      (𝓝[>] 1) (𝓝 (((2*Real.pi)^2 / Real.sqrt (fullDisc R))*maximalInvariant (QuarticField p a b))))
    {z : ℂ} (zero : G z = 0) : 0 < z.re ∧ z.re < 1 := by
  let Z := fun w => G w / completionFactor (fullDisc R) w
  have hD : (0 : ℝ) < fullDisc R := by
    exact_mod_cast Nat.zero_lt_of_lt (LPPActualIndexData.actual R).deltaK_gt_one
  have series (w : ℂ) (hw : 1 < w.re) : Z w = BitGenusQuarticZeroStripIdeal.value (QuarticField p a b) w := by
    have ne : w ≠ 1 := by
      rintro rfl
      norm_num at hw
    dsimp [Z]
    rw [half_plane R entire agree hw]
    field_simp [completionFactor_ne_zero hD hw.le ne]
  apply BitGenusQuarticZeroStripActual.strip R Z G entire.continuous.continuousAt functional _ series _ _ residue zero
  · intro w hw ne
    dsimp [Z]
    field_simp [completionFactor_ne_zero hD hw ne]
  · intro w hw ne
    exact (entire w).div (factor_diff hD (zero_lt_one.trans_le hw)) (completionFactor_ne_zero hD hw ne)
  · intro w hw
    rw [series w hw]
    exact BitGenusQuarticZeroStripIdealProduct.hasProd _ w hw
end BitGenusQuarticPhysicalStrip
set_option linter.hashCommand false in
#print axioms BitGenusQuarticPhysicalStrip.strip
