module
public import RiemannJensen.Dedekind.ContinuedZeta
public import Mathlib.FieldTheory.Galois.Basic
import GenusStarkBiquadraticAPI
import GenusStarkCompletionGerm
import GenusStarkActualSimplicity
@[expose] public section

/-! Astra 6.2. A zero of the biquadratic Dedekind zeta function away from
the pole descends to one of its three quadratic subfields. -/
namespace GenusStarkNormalBiquadratic
open NumberField RiemannJensen IntermediateField

variable (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]

theorem generate (four : Module.finrank ℚ K = 4)
    (A B : IntermediateField ℚ K) (a2 : Module.finrank ℚ A = 2)
    (b2 : Module.finrank ℚ B = 2) (distinct : A ≠ B) : A ⊔ B = ⊤ := by
  have lower := finrank_dvd_of_le_right (show A ≤ A ⊔ B from le_sup_left)
  have upper := finrank_dvd_of_le_right (show A ⊔ B ≤ ⊤ from le_top)
  rw [a2] at lower
  rw [IntermediateField.finrank_top', four] at upper
  have four' : Module.finrank ℚ ↥(A ⊔ B) = 4 := by
    by_contra h
    have bound := Nat.le_of_dvd (by decide : 0 < 4) upper
    have pos : 0 < Module.finrank ℚ ↥(A ⊔ B) := Module.finrank_pos
    have two : Module.finrank ℚ ↥(A ⊔ B) = 2 := by omega
    have ha := eq_of_le_of_finrank_eq (show A ≤ A ⊔ B from le_sup_left) (a2.trans two.symm)
    have hb := eq_of_le_of_finrank_eq (show B ≤ A ⊔ B from le_sup_right) (b2.trans two.symm)
    exact distinct (ha.trans hb.symm)
  apply eq_of_le_of_finrank_eq le_top
  rwa [IntermediateField.finrank_top', four]

theorem inherits (four : Module.finrank ℚ K = 4)
    (A B : IntermediateField ℚ K) (a2 : Module.finrank ℚ A = 2)
    (b2 : Module.finrank ℚ B = 2) (distinct : A ≠ B) {s : ℂ} (off : s ≠ 1)
    (root : analyticDedekindZeta K s = 0) :
    ∃ S : IntermediateField ℚ K, Module.finrank ℚ S = 2 ∧ analyticDedekindZeta S s = 0 := by
  obtain ⟨C, c2, series⟩ :=
    GenusStarkBiquadraticAPI.identity ℚ K A B (generate K four A B a2 b2 distinct) four a2 b2
  have identity := continuation_unique_off_one
    (fun t => analyticDedekindZeta K t * analyticDedekindZeta ℚ t ^ 2)
    (fun t => analyticDedekindZeta A t * analyticDedekindZeta B t * analyticDedekindZeta C t)
    ((analyticDedekindZeta_holomorphic K).mul ((analyticDedekindZeta_holomorphic ℚ).pow 2))
    (((analyticDedekindZeta_holomorphic A).mul (analyticDedekindZeta_holomorphic B)).mul
      (analyticDedekindZeta_holomorphic C)) (by
      intro t ht
      simp only [analyticDedekindZeta_eq_raw _ t ht, rawDedekindZeta]
      exact series t ht)
  have value := (identity (show s ∈ ({1}ᶜ : Set ℂ) from off)).symm
  change analyticDedekindZeta A s * analyticDedekindZeta B s * analyticDedekindZeta C s =
    analyticDedekindZeta K s * analyticDedekindZeta ℚ s ^ 2 at value
  rw [root, zero_mul] at value
  rcases mul_eq_zero.mp value with ab | c
  · rcases mul_eq_zero.mp ab with a | b
    · exact ⟨A, a2, a⟩
    · exact ⟨B, b2, b⟩
  · exact ⟨C, c2, c⟩

theorem actual (four : Module.finrank ℚ K = 4)
    (A B : IntermediateField ℚ K) (a2 : Module.finrank ℚ A = 2)
    (b2 : Module.finrank ℚ B = 2) (distinct : A ≠ B) {β : ℝ}
    (lo : 1 - 1 / (16 * Real.log (dedekindDiscriminantAbs K)) ≤ β) (hi : β < 1)
    (root : entireDedekindXi K (β : ℂ) = 0) :
    ∃ S : IntermediateField ℚ K, Module.finrank ℚ S = 2 ∧
      analyticDedekindZeta S (β : ℂ) = 0 := by
  have logBound := GenusStarkActualSimplicity.log_discriminant K four.ge
  have small : 1 / (16 * Real.log (dedekindDiscriminantAbs K)) < 1 :=
    (div_lt_one (by positivity)).mpr (by linarith)
  have positive : 0 < β := by linarith
  have off : (β : ℂ) ≠ 1 := by
    intro h
    exact hi.ne (by simpa using congrArg Complex.re h)
  exact inherits K four A B a2 b2 distinct off
    ((GenusStarkCompletionGerm.xi_zero_iff K (s := (β : ℂ)) positive off).mp root)

end GenusStarkNormalBiquadratic
#print axioms GenusStarkNormalBiquadratic.actual
