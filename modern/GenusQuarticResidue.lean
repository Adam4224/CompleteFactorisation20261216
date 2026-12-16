module
public import GenusQuarticAnalyticInputs
@[expose] public section

/-! Astra 6.2. Identify the physical unweighted ideal sum and its real residue. -/
noncomputable section
namespace GenusQuarticResidue
open RiemannJensen GenusWeilQuartic Filter NumberField NumberField.Units
open scoped Topology NumberField
variable (K : Type) [Field K] [NumberField K]

def realIdealSeries (s : ℝ) : ℝ :=
  ∑' I : {I : Ideal (𝓞 K) // I ≠ ⊥}, (Ideal.absNorm I.val : ℝ) ^ (-s)

theorem series {s : ℝ} (hs : 1 < s) :
    (realIdealSeries K s : ℂ) = NumberField.dedekindZeta K (s:ℂ) := by
  rw [realIdealSeries, Complex.ofReal_tsum,
    ← EulerProductBridge.P6B.ZetaNeZero.tsum_absNorm_cpow_eq_dedekindZeta K
      (show 1 < (s:ℂ).re from hs)]
  have hs₀ : -(s:ℂ) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hs).ne')
  calc
    _ = ∑' I : {I : Ideal (𝓞 K) // I ≠ ⊥}, (Ideal.absNorm I.val : ℂ)^(-(s:ℂ)) := by
      apply tsum_congr
      intro I
      rw [Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.ofReal_natCast, Complex.ofReal_neg]
    _ = _ := by
      apply tsum_subtype_eq_of_support_subset (s := {I : Ideal (𝓞 K) | I ≠ ⊥})
        (f := fun I : Ideal (𝓞 K) => (Ideal.absNorm I : ℂ)^(-(s:ℂ)))
      intro I hI h
      subst I
      simpa [Ideal.absNorm_bot, Complex.zero_cpow hs₀] using hI

def invariant := (NumberField.classNumber K : ℝ) * NumberField.Units.regulator K / NumberField.Units.torsionOrder K

theorem residue {p : ℕ} {a b : ℤ} [Fact (Irreducible (Quartic p a b))]
    (large : 8100 ≤ p) (box : InBox p a b) :
    let K := QuarticField p a b
    Tendsto (fun s : ℝ => (s-1) * realIdealSeries K s) (𝓝[>] 1)
      (𝓝 (((2 * Real.pi)^2 / Real.sqrt (dedekindDiscriminantAbs K)) * invariant K)) := by
  let K := QuarticField p a b
  have sig := signature (a:=a) (b:=b) large box
  have coefficient : dedekindZeta_residue K =
      (2 * Real.pi)^2 / Real.sqrt (dedekindDiscriminantAbs K) * invariant K := by
    rw [dedekindZeta_residue_def, sig.1, sig.2]
    simp only [invariant, dedekindDiscriminantAbs, pow_zero, one_mul]
    ring
  have h := Complex.continuous_re.continuousAt.tendsto.comp
    (NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K)
  change Tendsto (fun s : ℝ => (s-1) * realIdealSeries K s) _ (𝓝 _)
  rw [← coefficient]
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (1:ℝ))] with s hs
  simp only [Function.comp_apply, ← series K hs]
  simp [Complex.mul_re]

end GenusQuarticResidue
#print axioms GenusQuarticResidue.residue
