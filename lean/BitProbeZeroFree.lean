module

public import BitProbeArithmeticInput
public import Batteries.Tactic.OpenPrivate
public import BitGenusStarkTowerZero
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
import all BitGenusStarkTowerZero
import all BitProbeArithmeticInput

@[expose] public section

/-! Reduction of the probe source to a uniform weighted estimate and
the AxiomMath zero-free statement. The latter is an explicit premise. -/
noncomputable section
namespace BitProbeZeroFree
open BitProbeArithmeticInput ProbeExceptionalMass NumberField
open NativeInitializedField NativeProbeParameters NativeProbeKummer PublicFieldSquares
open scoped Classical NumberField Topology
open private continuation_unique from BitGenusStarkTowerZero
open private at_endpoints from BitProbeArithmeticInput
set_option autoImplicit false
set_option maxRecDepth 18500
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 5000

/-- Exact conclusion of DedekindZetaZeroFree.dedekindZeta_ne_zero. -/
def ZeroFree : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ f : ℂ → ℂ,
    DifferentiableOn ℂ f ({1}ᶜ : Set ℂ) ∧
    (∀ s : ℂ, 1 < s.re → f s = NumberField.dedekindZeta K s) ∧
    ∀ s : ℂ, 31 / 32 < s.re → s ≠ 1 → f s ≠ 0

/-- A real zero of a holomorphic continuation of the actual Dirichlet series. -/
def realZero : RealZero := fun K _ _ b =>
  ∃ f : ℂ → ℂ, DifferentiableOn ℂ f ({1}ᶜ : Set ℂ) ∧
    (∀ s : ℂ, 1 < s.re → f s = NumberField.dedekindZeta K s) ∧ f (b.val : ℂ) = 0

theorem gap (h : ZeroFree) (K : Type) [Field K] [NumberField K] (b : Zero)
    (z : realZero K b) : (1 : ℝ)/32 ≤ 1-b.val := by
  obtain ⟨f,hf,af,nz⟩ := h K
  obtain ⟨g,hg,ag,root⟩ := z
  have ne : (b.val : ℂ) ≠ 1 := by exact_mod_cast b.property.2.ne
  have eq := continuation_unique hf hg
    (fun s hs => (af s hs).trans (ag s hs).symm) (show (b.val : ℂ) ∈ ({1}ᶜ : Set ℂ) from ne)
  have r : b.val ≤ 31/32 := le_of_not_gt fun gt =>
    nz (b.val : ℂ) (by simpa using gt) ne (eq.trans root)
  linarith

private theorem radius (K : Type) [Field K] [NumberField K] (d : 3 ≤ Module.finrank ℚ K) :
    1 / (4 * ((Module.finrank ℚ K).factorial : ℝ) * logDiscr K) ≤ (1 : ℝ)/32 := by
  have a : (4 : ℝ) ≤ ((discr K).natAbs : ℝ) := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    calc
      (4 : ℝ) ≤ (4/9)*(3*Real.pi/4)^3 := by
        calc
          _ ≤ (4/9 : ℝ)*(3*3/4)^3 := by norm_num
          _ ≤ _ := by gcongr; exact Real.pi_gt_three.le
      _ ≤ (4/9)*(3*Real.pi/4)^Module.finrank ℚ K := by
        gcongr
        linarith [Real.pi_gt_three]
      _ ≤ _ := by exact_mod_cast NumberField.abs_discr_ge (K := K) (by omega)
  have l : 4/3 ≤ logDiscr K := by
    apply le_trans _ (Real.log_le_log (by norm_num) a)
    rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
    norm_num
    linarith [Real.log_two_gt_d9]
  have f : (6 : ℝ) ≤ (Module.finrank ℚ K).factorial := by
    exact_mod_cast (show 6 ≤ (Module.finrank ℚ K).factorial from Nat.factorial_le d)
  apply one_div_le_one_div_of_le (by norm_num)
  calc
    (32:ℝ) = 4*6*(4/3) := by norm_num
    _ ≤ _ := by gcongr

theorem stark (h : ZeroFree) : StarkDescent realZero := by
  intro K _ _ d b z close
  by_cases two : Module.finrank ℚ K = 2
  · exact ⟨⊤, by rw [IntermediateField.finrank_top', two]⟩
  exact False.elim ((not_lt_of_ge ((radius K (by omega)).trans (gap h K b z))) close)

/-- The existing precision is at least ten. A base zero therefore
always satisfies the far alternative, with no inheritance premise. -/
theorem sources (h : ZeroFree) (estimate : WeightedPrimeIdealTheorem realZero) :
    ∃ c : ℝ, 0 < c ∧ ProbeTowerAbsolutePool.Sources c := by
  obtain ⟨c,hc,bound⟩ := estimate
  refine ⟨c,hc,Filter.Eventually.of_forall ?_⟩
  intro N n P w odd wide
  let T := NativeProbeIdealField.prec P w
  have hT : 10 ≤ T :=
    (ProbePrintedWindow.precision_ge N.size (n+2) (H P) (Delta P) (D P) (G P) (V P w)).1
  have d := NativePrintedProbeBook.degreeK P
  have hn : 1 < Module.finrank ℚ P.K := by rw [d]; omega
  obtain ⟨β,bspec,best⟩ := bound P.K hn
  refine ⟨β,⟨odd,wide,?_,?_,?_⟩⟩
  · apply at_endpoints hT β _ best
    rw [d]
    exact NativeProbeInitializedSupply.base_cutoff P w
  · intro b hb close
    apply stark h P.K hn b ((bspec b).mp hb).1
    rwa [d]
  · intro u irr non kept
    let _ := irr
    let L := Extension u
    have degree : Module.finrank ℚ L = 2*(n+2) := by
      rw [← Module.finrank_mul_finrank ℚ P.K L, d, NativeProbeKummer.degree u, Nat.mul_comm]
    obtain ⟨γ,_,est⟩ := bound L (by rw [degree]; omega)
    refine ⟨γ, at_endpoints hT γ
      (NativeProbeInitializedSupply.extension_cutoff P w u non (NativeProbeParameters.supports P kept))
      est, Or.inr ?_⟩
    intro b hb
    apply le_trans _ (gap h P.K b ((bspec b).mp hb).1)
    apply one_div_le_one_div_of_le (by norm_num)
    have ht : (10:ℝ) ≤ T := by exact_mod_cast hT
    linarith

end BitProbeZeroFree
set_option linter.hashCommand false in
#print axioms BitProbeZeroFree.stark
set_option linter.hashCommand false in
#print axioms BitProbeZeroFree.sources
