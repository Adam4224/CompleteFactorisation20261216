module

public import ProbeTowerAbsolutePool

@[expose] public section

/-! Astra 6.2. Reduction of the absolute arithmetic source to the weighted
prime-ideal theorem, Stark descent, and inheritance of real zeros. -/

noncomputable section
namespace BitProbeArithmeticInput

open Finset NumberField Real
open NativeInitializedField NativeProbeParameters NativeProbeKummer PublicFieldSquares
open ProbeAbsoluteWindow ProbeActualPrimeSums ProbeExceptionalMass ProbeExactLOTransfer
open scoped Classical NumberField Topology

set_option maxHeartbeats 4000000
set_option maxRecDepth 18500
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 5000

abbrev RealZero := (F : Type) → [Field F] → [NumberField F] → Zero → Prop

def logDiscr (F : Type) [Field F] [NumberField F] : ℝ :=
  Real.log ((NumberField.discr F).natAbs : ℝ)

/-- Lagarias–Odlyzko (1.5) and Theorem 9.2 specialized to the trivial extension. -/
def WeightedPrimeIdealTheorem (zero : RealZero) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (F : Type) [Field F] [NumberField F],
    1 < Module.finrank ℚ F →
    ∃ e : Option Zero,
      (∀ b : Zero, e = some b ↔ zero F b ∧ 1-(b : ℝ) ≤ 1/(4*logDiscr F)) ∧
      ∀ y : ℕ, 2 ≤ y →
        4*(Module.finrank ℚ F : ℝ)*(logDiscr F)^2 ≤ Real.log y →
        |vonMangoldtPrefix (baseTerm (K := F)) y - ((y : ℝ)-value e y)| ≤
          loError c (Module.finrank ℚ F) y

/-- Stark's Lemma 8 at the factorial radius for arbitrary base fields. -/
def StarkDescent (zero : RealZero) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], 1 < Module.finrank ℚ F →
    ∀ b : Zero, zero F b →
      1-(b : ℝ) < 1/(4*((Module.finrank ℚ F).factorial : ℝ)*logDiscr F) →
      ∃ E : IntermediateField ℚ F, Module.finrank ℚ E = 2

/-- Zero inheritance after adjoining a nonsquare root, from the relative
quadratic Hecke factorization of the Dedekind zeta function. -/
def QuadraticInheritance (zero : RealZero) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (u : Kˣ) [Fact (Irreducible (quadratic u))],
    ∀ b : Zero, zero K b → zero (Extension u) b

private theorem discr_log_pos (F : Type) [Field F] [NumberField F]
    (degree : 1 < Module.finrank ℚ F) : 0 < logDiscr F := by
  have h : 2 < (NumberField.discr F).natAbs := by
    apply Int.ofNat_lt.mp
    rw [Int.natCast_natAbs]
    exact NumberField.abs_discr_gt_two (K := F) degree
  exact Real.log_pos (by exact_mod_cast (show 1 < (NumberField.discr F).natAbs by omega))

private theorem at_endpoints {F : Type} [Field F] [NumberField F] {c : ℝ} {T : ℕ}
    (hT : 10 ≤ T) (e : Option Zero)
    (cutoff : 4*(Module.finrank ℚ F : ℝ)*(logDiscr F)^2 ≤
      Real.log (ProbeEffectiveWindow.window T/2))
    (h : ∀ y : ℕ, 2 ≤ y →
      4*(Module.finrank ℚ F : ℝ)*(logDiscr F)^2 ≤ Real.log y →
      |vonMangoldtPrefix (baseTerm (K := F)) y - ((y : ℝ)-value e y)| ≤
        loError c (Module.finrank ℚ F) y) :
    Endpoints F c T e := by
  have half : 2 ≤ ProbePrintedWindow.xNat T/2 := by
    have bits : ProbeClassAllowance.bits (2*2) ≤ T := (by decide : ProbeClassAllowance.bits (2*2) ≤ 10).trans hT
    exact (ProbePrintedWindow.smaller_than_window hT bits).le
  have order : ProbePrintedWindow.xNat T/2 ≤ ProbePrintedWindow.xNat T := Nat.div_le_self _ _
  intro y hy
  have lower : ProbePrintedWindow.xNat T/2 ≤ y := by
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact order
    · rfl
  apply h y (half.trans lower)
  rw [← ProbePrintedWindow.cast_half_xNat hT] at cutoff
  exact cutoff.trans (Real.log_le_log (by exact_mod_cast (show 0 < ProbePrintedWindow.xNat T/2 by omega))
    (by exact_mod_cast lower))

theorem sources {zero : RealZero} (primeIdeal : WeightedPrimeIdealTheorem zero)
    (stark : StarkDescent zero) (inherit : QuadraticInheritance zero) :
    ∃ c : ℝ, 0 < c ∧ ProbeTowerAbsolutePool.Sources c := by
  obtain ⟨c, hc, uniformEstimate⟩ := primeIdeal
  refine ⟨c, hc, Filter.Eventually.of_forall ?_⟩
  intro N n P w odd wide
  let T := NativeProbeIdealField.prec P w
  have pg := ProbePrintedWindow.precision_ge N.size (n+2) (H P) (Delta P) (D P) (G P) (V P w)
  have hT : 10 ≤ T := pg.1
  have baseDegree := NativePrintedProbeBook.degreeK P
  have baseNontriv : 1 < Module.finrank ℚ P.K := by rw [baseDegree]; omega
  obtain ⟨β, βspec, baseEstimate⟩ := uniformEstimate P.K baseNontriv
  refine ⟨β, ⟨odd, wide, ?_, ?_, ?_⟩⟩
  · apply at_endpoints hT β _ baseEstimate
    rw [baseDegree]
    exact NativeProbeInitializedSupply.base_cutoff P w
  · intro b hb close
    apply stark P.K baseNontriv b ((βspec b).mp hb).1
    rw [baseDegree]
    exact close
  · intro u irr non kept
    letI := irr
    let L := Extension u
    have degree : Module.finrank ℚ L = 2*(n+2) := by
      rw [← Module.finrank_mul_finrank ℚ P.K L, baseDegree, NativeProbeKummer.degree u,
        Nat.mul_comm]
    have nontriv : 1 < Module.finrank ℚ L := by rw [degree]; omega
    have support := NativeProbeParameters.supports P kept
    obtain ⟨γ, γspec, extensionEstimate⟩ := uniformEstimate L nontriv
    refine ⟨γ, at_endpoints hT γ
      (NativeProbeInitializedSupply.extension_cutoff P w u non support) extensionEstimate, ?_⟩
    by_cases far : ∀ b : Zero, β = some b → 1/(4*(T : ℝ)) ≤ 1-(b : ℝ)
    · exact Or.inr far
    · push_neg at far
      obtain ⟨b, hb, close⟩ := far
      have discrPos : 0 < (NumberField.discr L).natAbs :=
        Int.natAbs_pos.mpr (NumberField.discr_ne_zero _)
      have discrLe : (NumberField.discr L).natAbs ≤ Delta P :=
        NativeProbeInitializedSupply.extension_discr_le P u non support
      have logUpper : logDiscr L ≤ (T : ℝ) := by
        apply (Real.log_le_log (by exact_mod_cast discrPos)
          (by exact_mod_cast discrLe : ((NumberField.discr L).natAbs : ℝ) ≤ Delta P)).trans
        exact (ProbePrintedWindow.termlog_below_threshold (discrPos.trans_le discrLe)
          pg.2.2.2.2.1).le
      have radius : 1/(4*(T : ℝ)) ≤ 1/(4*logDiscr L) :=
        one_div_le_one_div_of_le (mul_pos (by norm_num) (discr_log_pos L nontriv))
          (mul_le_mul_of_nonneg_left logUpper (by norm_num))
      have γeq := (γspec b).mpr ⟨inherit P.K u b ((βspec b).mp hb).1, close.le.trans radius⟩
      exact Or.inl (hb.trans γeq.symm)

end BitProbeArithmeticInput

set_option linter.hashCommand false in
#print axioms BitProbeArithmeticInput.sources
