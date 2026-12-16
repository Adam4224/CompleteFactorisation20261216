module
public import GenusWeilQuartic
public import GenusQuarticHadamard
public import RiemannJensen.Dedekind.EulerProductBridge
@[expose] public section

/-! Astra 6.2. Completion and canonical zero sum on the original root-and-copy index. -/
noncomputable section
namespace GenusQuarticAnalyticInputs
open RiemannJensen GenusQuarticHadamard Complex.Hadamard GenusWeilQuartic
open scoped Topology

variable (K : Type) [Field K] [NumberField K]

abbrev RootCopies := Σ z : {z : ℂ // entireDedekindXi K z = 0},
  Fin (analyticOrderNatAt (entireDedekindXi K) z.val)

theorem count_eq (z : ℂ) :
    (MeromorphicOn.divisor (entireDedekindXi K) Set.univ z).toNat =
      analyticOrderNatAt (entireDedekindXi K) z := by
  rw [divisor_univ_eq_analyticOrderNatAt_int (entireDedekindXi_entire K)]
  simp

def copies : ZeroIndex K ≃ RootCopies K where
  toFun p := ⟨⟨zero K p, zero_at_index K p⟩, Fin.cast (count_eq K _) p.val.2⟩
  invFun p := ⟨⟨p.1.val, Fin.cast (count_eq K _).symm p.2⟩, fun e =>
    (GenusQuarticCompletion.endpoints K).1 ((congrArg (entireDedekindXi K) e.symm).trans p.1.property)⟩
  left_inv := by rintro ⟨⟨z,i⟩,h⟩; simp
  right_inv := by rintro ⟨⟨z,h⟩,i⟩; simp

theorem nonzero_right {p : ℕ} {a b : ℤ} [Fact (Irreducible (Quartic p a b))]
    (large : 8100 ≤ p) (box : InBox p a b) {s : ℂ} (hs : 1 < s.re) :
    entireDedekindXi (QuarticField p a b) s ≠ 0 := by
  rw [completion_product large box s hs]
  have s₀ : s ≠ 0 := by rintro rfl; norm_num at hs
  have s₁ : s ≠ 1 := by rintro rfl; norm_num at hs
  have dn := Complex.ofReal_ne_zero.mpr (dedekindDiscriminantAbs_pos (QuarticField p a b)).ne'
  have gn : Complex.Gammaℂ s ≠ 0 := by
    rw [Complex.Gammaℂ_def]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.cpow_ne_zero_iff.mpr (Or.inl
      (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))))
        (Complex.Gamma_ne_zero_of_re_pos (zero_lt_one.trans hs))
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero
    (div_ne_zero (mul_ne_zero s₀ (sub_ne_zero.mpr s₁)) (by norm_num))
      (Complex.cpow_ne_zero_iff.mpr (Or.inl dn))) (pow_ne_zero _ gn))
        (EulerProductBridge.P6B.ZetaNeZero.dedekindZeta_ne_zero _ hs)

/-- One constant works for both real rays and every root appears to its analytic multiplicity. -/
theorem canonical {p : ℕ} {a b : ℤ} [Fact (Irreducible (Quartic p a b))]
    (large : 8100 ≤ p) (box : InBox p a b) :
    let K := QuarticField p a b
    let G := entireDedekindXi K
    ∃ B : ℂ, ∀ s : ℝ, s < 0 ∨ 1 < s →
      HasSum (fun i : RootCopies K => ((s:ℂ)-i.1.val)⁻¹ + i.1.val⁻¹)
        (deriv G (s:ℂ) / G (s:ℂ) - B) := by
  dsimp only
  let K := QuarticField p a b
  obtain ⟨B,hB⟩ := logDeriv_hasSum K
  refine ⟨B, fun s hs => ?_⟩
  have nz : entireDedekindXi K (s:ℂ) ≠ 0 := by
    rcases hs with left|right
    · rw [← entireDedekindXi_functional K (s:ℂ)]
      exact nonzero_right large box (by simp; linarith)
    · exact nonzero_right large box (by simpa using right)
  apply (copies K).hasSum_iff.mp
  change HasSum (fun i : ZeroIndex K => ((s:ℂ) - zero K i)⁻¹ + (zero K i)⁻¹)
    (deriv (entireDedekindXi K) (s:ℂ) / entireDedekindXi K (s:ℂ) - B)
  simpa only [one_div, logDeriv_apply] using hB (s:ℂ) nz

end GenusQuarticAnalyticInputs
#print axioms GenusQuarticAnalyticInputs.canonical
