module

public import BitTapeRetryOffset

@[expose] public section

/-! Expected physical stopping time. The monotone truncation is an
actual transition deadline on a fixed machine. Nontermination has
duration infinity, so a finite bound implies almost-sure stopping. -/
noncomputable section
namespace BitTape.Machine
open MeasureTheory BitZFair
open scoped ENNReal
open Watch (ticks ticks_le ticks_mono ticks_measurable)
variable {I Q : Type} (M : Machine I Cell Q) (x : State I Cell Q)

def truncated (d : ℕ) (w : Stream) : ℝ≥0∞ := ticks M w x d
def meanCap (d : ℕ) := ∫⁻ w, M.truncated x d w ∂law
def elapsed (w : Stream) : ℝ≥0∞ := ⨆ d : ℕ, M.truncated x d w
def expected := ∫⁻ w, M.elapsed x w ∂law

theorem truncated_measurable (d : ℕ) : Measurable (M.truncated x d) :=
  (measurable_of_countable (fun n : ℕ => (n:ℝ≥0∞))).comp (ticks_measurable M x d)

theorem truncated_mono : Monotone (M.truncated x) := by
  intro a b le w
  exact Nat.cast_le.mpr (ticks_mono M w x le)

theorem elapsed_measurable : Measurable (M.elapsed x) :=
  Measurable.iSup (M.truncated_measurable x)

theorem expected_eq : M.expected x = ⨆ d, M.meanCap x d :=
  lintegral_iSup (M.truncated_measurable x) (M.truncated_mono x)

theorem meanCap_le (d : ℕ) : M.meanCap x d ≤ d := by
  calc
    _ ≤ (∫⁻ _ : Stream, (d : ℝ≥0∞) ∂law) :=
      lintegral_mono fun w => Nat.cast_le.mpr (ticks_le M w x d)
    _ = _ := by rw [lintegral_const,measure_univ,mul_one]

theorem meanCap_ne_top (d : ℕ) : M.meanCap x d ≠ ∞ :=
  ne_top_of_le_ne_top (by simp) (M.meanCap_le x d)

theorem elapsed_eq {w : Stream} {t : ℕ} (stop : M.stop (M.after x t w).control=true)
    (early : ∀ u<t,M.stop (M.after x u w).control=false) :
    M.elapsed x w=t := by
  have ht : ticks M w x t=t := by
    have le := ticks_le M w x t
    by_contra! ne
    have lt := lt_of_le_of_ne le ne
    exact absurd (Watch.ticks_early M w x lt) (by rw [early _ lt];decide)
  apply le_antisymm
  · exact iSup_le fun d => Nat.cast_le.mpr (Watch.ticks_min M w x stop)
  · apply le_iSup_of_le t
    rw [truncated,ht]

theorem elapsed_finite (w : Stream) : M.elapsed x w < ∞ ↔ w ∈ M.terminates x := by
  constructor
  · intro h
    by_contra late
    have all (d : ℕ) : ticks M w x d=d := by
      rcases Watch.ticks_exit M w x d with stop|eq
      · exact False.elim (late ⟨_,stop⟩)
      · exact eq
    unfold elapsed truncated at h
    simp only [all,ENNReal.iSup_natCast] at h
    exact lt_irrefl _ h
  · rintro ⟨t,hit⟩
    apply lt_of_le_of_lt (b:=(t:ℝ≥0∞)) _ (by simp)
    exact iSup_le fun d => Nat.cast_le.mpr (Watch.ticks_min M w x hit)

theorem terminates_of_expected (h : M.expected x ≠ ∞) : law (M.terminates x)=1 := by
  have ae := ae_lt_top (M.elapsed_measurable x) h
  have full : ∀ᵐ w ∂law, w ∈ M.terminates x :=
    ae.mono fun w hw => (M.elapsed_finite x w).mp hw
  have h' : M.terminates x =ᵐ[law] Set.univ :=
    full.mono fun w hw => iff_of_true hw (Set.mem_univ _)
  rw [measure_congr h',measure_univ]

end BitTape.Machine
#print axioms BitTape.Machine.terminates_of_expected
#print axioms BitTape.Machine.expected_eq
