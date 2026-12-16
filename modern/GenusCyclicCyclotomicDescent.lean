module
public import RiemannJensen.Dedekind.ContinuedZeta
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import GenusCyclicCharacterDescent
import GenusCyclicQuadraticSubfield
import GenusStarkTowerZero
public import GenusExactCyclotomicFilters
@[expose] public section

/-! Astra 6.2. The simple-real-zero descent for the cyclic degree-four
subfield in the actual cyclotomic character factorization. -/
namespace GenusCyclicCyclotomicDescent
open IntermediateField RiemannJensen NumberField GenusExactCyclotomicFilters
open scoped Cyclotomic BigOperators

variable (q : ℕ) [NeZero q] (L : Type) [Field L] [NumberField L]
  [IsCyclotomicExtension {q} ℚ L]

local notation "Aut" => (L ≃ₐ[ℚ] L)

noncomputable def characterHom (χ : DirichletCharacter ℂ q) : Aut →* ℂˣ :=
  χ.toUnitHom.comp (IsCyclotomicExtension.Rat.galEquivZMod q L).toMonoidHom

theorem mem_characters (F : IntermediateField ℚ L) (χ : DirichletCharacter ℂ q) :
    χ ∈ characters q L F ↔ F.fixingSubgroup ≤ (characterHom q L χ).ker := by
  classical
  simp only [characters,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro h σ hσ
    apply MonoidHom.mem_ker.mpr
    apply Units.ext
    exact h σ hσ
  · intro h σ hσ
    exact congrArg Units.val (MonoidHom.mem_ker.mp (h hσ))

theorem inverse_mem (F : IntermediateField ℚ L) (χ : DirichletCharacter ℂ q)
    (h : χ ∈ characters q L F) : χ⁻¹ ∈ characters q L F := by
  classical
  simp only [characters,Finset.mem_filter,Finset.mem_univ,true_and] at h ⊢
  intro σ hσ
  rw [MulChar.inv_apply_eq_inv',h σ hσ,inv_one]

theorem square_value (χ : DirichletCharacter ℂ q) (fix : χ⁻¹ = χ) (g : Aut) :
    characterHom q L χ g ^ 2 = 1 := by
  have square : χ^2 = 1 := by
    calc χ^2 = χ⁻¹*χ := by rw [fix,pow_two]
         _ = 1 := inv_mul_cancel χ
  have hh := congrArg (fun f : DirichletCharacter ℂ q => f (IsCyclotomicExtension.Rat.galEquivZMod q L g)) square
  simp only [MulChar.pow_apply_coe,MulChar.one_apply_coe] at hh
  apply Units.ext
  exact hh

include q in
theorem inherits (F : IntermediateField ℚ L) [IsGalois ℚ F] [IsCyclic (F ≃ₐ[ℚ] F)]
    (four : Module.finrank ℚ F = 4) {β : ℝ} (off : β ≠ 1)
    (zero : analyticDedekindZeta F (β:ℂ) = 0)
    (simple : deriv (analyticDedekindZeta F) (β:ℂ) ≠ 0) :
    ∃ U : IntermediateField ℚ F, Module.finrank ℚ U = 2 ∧ analyticDedekindZeta U (β:ℂ)=0 := by
  classical
  let : IsGalois ℚ L := IsCyclotomicExtension.isGalois {q} ℚ L
  obtain ⟨u, order⟩ := GenusCyclicQuadraticSubfield.generated_order_four (F ≃ₐ[ℚ] F)
    ((IsGaloisGroup.card_eq_finrank (F ≃ₐ[ℚ] F) ℚ F).trans four)
  let U := IntermediateField.fixedField (Subgroup.zpowers (u^2))
  let T : IntermediateField ℚ L := lift U
  let r : Aut →* (F ≃ₐ[ℚ] F) := AlgEquiv.restrictNormalHom F
  have hT : T.fixingSubgroup = (Subgroup.zpowers (u^2)).comap r := by
    change (U.map (IsScalarTower.toAlgHom ℚ F L)).fixingSubgroup = _
    rw [map_fixingSubgroup,show U.fixingSubgroup = Subgroup.zpowers (u^2) from fixingSubgroup_fixedField _]
  have hF : F.fixingSubgroup = r.ker := F.restrictNormalHom_ker.symm
  have fix (χ : DirichletCharacter ℂ q) (mem : χ∈characters q L F) (hχ : χ⁻¹=χ) :
      χ∈characters q L T := by
    rw [mem_characters,hT]
    apply GenusCyclicQuadraticSubfield.kills_square_subgroup r
      (AlgEquiv.restrictNormalHom_surjective (F:=ℚ) (K₁:=F) (E:=L)) u (characterHom q L χ)
    · rw [← hF]
      exact (mem_characters q L F χ).mp mem
    · exact square_value q L χ hχ
  have agreement (A : IntermediateField ℚ L) (s : ℂ) (hs : 1<s.re) :
      analyticDedekindZeta A s = GenusCyclicCharacterDescent.factors (characters q L A) s := by
    rw [analyticDedekindZeta_eq_raw A s hs]
    exact GenusExactCyclotomicFilters.factorization q L A s hs
  have vanish := GenusCyclicCharacterDescent.inherits (characters q L F) (characters q L T)
    (inverse_mem q L F) fix _ (analyticDedekindZeta_holomorphic F) (agreement F) off zero simple
  have atβ : (β:ℂ) ≠ 1 := by exact_mod_cast off
  have identity := continuation_unique_off_one _ _ (analyticDedekindZeta_holomorphic T)
    (GenusCyclicCharacterDescent.factors_differentiable (characters q L T)) (agreement T)
  have zT := (identity (show (β:ℂ) ∈ ({1}ᶜ : Set ℂ) from atβ)).trans vanish
  exact ⟨U,GenusCyclicQuadraticSubfield.fixedField_square_degree F four order,
    (GenusStarkTowerZero.equiv_zeta (liftAlgEquiv U) atβ).trans zT⟩

end GenusCyclicCyclotomicDescent

#print axioms GenusCyclicCyclotomicDescent.inherits
