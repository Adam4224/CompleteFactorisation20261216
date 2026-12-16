module

public import BitTapeRetryPrice

@[expose] public section

/-! End-to-end fixed-budget retry. One machine works at every unary
budget. The input and budget are already present at entry. -/
noncomputable section
namespace BitTape
open MeasureTheory BitZFair
open scoped ENNReal
variable {I Q : Type} (M : Machine I Cell Q) 

namespace Machine
variable (x : State I Cell Q)

theorem meanCap_offset (p n : ℕ) : M.meanCap (x.offset p) n = M.meanCap x n := by
  have h := lintegral_map (μ:=law) (M.truncated_measurable x n) (Fair.measurable_drop p)
  rw [Fair.drop_law] at h
  unfold meanCap truncated
  simp only [Watch.ticks_offset]
  exact h.symm

theorem expected_offset (p : ℕ) : M.expected (x.offset p) = M.expected x := by
  simp only [expected_eq,meanCap_offset]

theorem terminates_offset (p : ℕ) : law (M.terminates (x.offset p)) = law (M.terminates x) := by
  have e : M.terminates (x.offset p) = Fair.drop p ⁻¹' M.terminates x := by
    ext w
    simp only [Set.mem_preimage,terminates,Set.mem_ofPred_eq,after_offset]
    rfl
  have ms : MeasurableSet (M.terminates x) := by
    rw [←returns_all]
    exact returns_measurable _ _ _
  rw [e,←Measure.map_apply (Fair.measurable_drop _) ms,Fair.drop_law]

end Machine

namespace Retry
open Watch (start)
variable (accept : Q → Bool) (x : Watch.Inner I Q) (n : ℕ)

theorem success_offset (p : ℕ) :
    success M accept (x.offset p) n=success M accept x n := by
  have e : {w | good M accept (x.offset p) n w} =
      Fair.drop p ⁻¹' {w | good M accept x n w} := by
    ext w
    simp only [Set.mem_preimage,Set.mem_ofPred_eq,good,Machine.after_offset]
    rfl
  unfold success
  rw [e,measureReal_def,←Measure.map_apply (Fair.measurable_drop _) (good_measurable _ _ _ _),
    Fair.drop_law,measureReal_def]

def bound (q : ℝ) : ℝ := (4*(M.meanCap x n).toReal+3)/q

theorem expected_le (zero : x.cursor=0) {q : ℝ} (pos : 0<q) (ok : q≤success M accept x n) :
    (trial M accept x).expected (start x n) ≤ ENNReal.ofReal (bound M x n q) := by
  rw [Machine.expected_eq]
  apply iSup_le
  intro d
  have le := (mul_le_mul_of_nonneg_right ok ENNReal.toReal_nonneg).trans
    (cap_real M accept x n zero d)
  have real : ((trial M accept x).meanCap (start x n) d).toReal ≤ bound M x n q := (le_div_iff₀ pos).mpr (by rw [mul_comm];exact le)
  exact (ENNReal.le_ofReal_iff_toReal_le ((trial M accept x).meanCap_ne_top _ d) (by
    unfold bound;positivity)).mpr real

theorem summary (zero : x.cursor=0) {q : ℝ} (pos : 0<q) (ok : q≤success M accept x n) (p : ℕ) :
    let R := trial M accept x
    let init := (start x n).offset p
    law (R.terminates init)=1 ∧ R.expected init ≠ ∞ ∧
      (R.expected init).toReal ≤ (4*(M.meanCap x n).toReal+3)/q := by
  intro R init
  have h : R.expected init ≤ ENNReal.ofReal (bound M x n q) := by
    unfold init
    rw [Machine.expected_offset]
    exact expected_le M accept x n zero pos ok
  have finite := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  refine ⟨R.terminates_of_expected init finite,finite,?_⟩
  have real := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal (by unfold bound;positivity)] at real
  exact real

theorem fresh (zero : x.cursor=0) {q : ℝ} (pos : 0<q) (ok : q≤success M accept x n) (p : ℕ)
    {S : Set Stream} (hs : MeasurableSet S) :
    law ((trial M accept x).returnsTail ((start x n).offset p) (fun _ => Set.univ) S)=law S :=
  Machine.fair_suffix _ _ (summary M accept x n zero pos ok p).1 hs

end Retry
end BitTape
#print axioms BitTape.Retry.summary
#print axioms BitTape.Retry.fresh
