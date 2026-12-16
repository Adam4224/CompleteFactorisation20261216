module
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Star
import RiemannJensen.Dedekind.ContinuationBridges
@[expose] public section

/-! Astra 6.2. The primitive L-functions attached to inverse Dirichlet
characters are complex conjugates at real arguments away from the pole. -/
namespace GenusCyclicCharacterConjugation
open scoped ComplexConjugate

noncomputable def primitiveL {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : ℂ → ℂ :=
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  χ.primitiveCharacter.LFunction

theorem differentiableOn {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    DifferentiableOn ℂ (primitiveL χ) ({1}ᶜ : Set ℂ) := by
  intro s hs
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  exact (χ.primitiveCharacter.differentiableAt_LFunction s (Or.inl hs)).differentiableWithinAt

private theorem changeLevel_cast {q m n : ℕ} (e : m=n)
    (hm : m∣q) (hn : n∣q) (φ : DirichletCharacter ℂ m) :
    DirichletCharacter.changeLevel hn (e ▸ φ) = DirichletCharacter.changeLevel hm φ := by
  subst n
  rfl

private theorem primitive_inv_cast {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ((DirichletCharacter.conductor_inv χ) ▸ (χ⁻¹).primitiveCharacter :
      DirichletCharacter ℂ χ.conductor) = χ.primitiveCharacter⁻¹ := by
  apply (DirichletCharacter.changeLevel_injective χ.conductor_dvd_level)
  rw [changeLevel_cast (DirichletCharacter.conductor_inv χ) (χ⁻¹).conductor_dvd_level,
    DirichletCharacter.changeLevel_primitiveCharacter, map_inv,
    DirichletCharacter.changeLevel_primitiveCharacter]

private theorem LFunction_cast {m n : ℕ} [NeZero m] [NeZero n]
    (e : m=n) (φ : DirichletCharacter ℂ m) :
    (e ▸ φ : DirichletCharacter ℂ n).LFunction = φ.LFunction := by
  subst n
  rfl

private theorem inv_LFunction (n : ℕ) [NeZero n] (χ : DirichletCharacter ℂ n)
    {s : ℂ} (off : s ≠ 1) : (χ⁻¹).LFunction s = conj (χ.LFunction (conj s)) := by
  let reflected : ℂ → ℂ := fun z => conj (χ.LFunction (conj z))
  have dr : DifferentiableOn ℂ reflected ({1}ᶜ : Set ℂ) := by
    intro z hz
    have hc : conj z ≠ 1 := fun e => hz (by simpa using congrArg (starRingEnd ℂ) e)
    have h := (χ.differentiableAt_LFunction (conj z) (Or.inl hc)).conj_conj
    apply DifferentiableAt.differentiableWithinAt
    simpa only [reflected, Function.comp_def, Complex.conj_conj] using h
  have di : DifferentiableOn ℂ (χ⁻¹).LFunction ({1}ᶜ : Set ℂ) :=
    fun z hz => ((χ⁻¹).differentiableAt_LFunction z (Or.inl hz)).differentiableWithinAt
  apply RiemannJensen.continuation_unique_off_one _ reflected di dr _ off
  intro z hz
  have hz' : 1 < (conj z).re := by simpa using hz
  rw [show reflected z = conj (χ.LFunction (conj z)) from rfl,
    DirichletCharacter.LFunction_eq_LSeries _ hz, DirichletCharacter.LFunction_eq_LSeries _ hz']
  unfold LSeries
  rw [Complex.conj_tsum]
  apply tsum_congr
  intro k
  by_cases k0 : k=0
  · simp [k0,LSeries.term]
  · simp only [LSeries.term,k0,ite_false,map_div₀]
    change χ⁻¹ (k:ZMod n)/(k:ℂ)^z = star (χ (k:ZMod n))/conj ((k:ℂ)^(conj z))
    rw [MulChar.star_apply']
    rw [← Complex.conj_cpow (k:ℂ) z (by rw [Complex.natCast_arg]; exact Real.pi_ne_zero.symm),
      Complex.conj_natCast]

theorem inv_value {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {β : ℝ} (off : β ≠ 1) :
    primitiveL χ⁻¹ (β:ℂ) = conj (primitiveL χ (β:ℂ)) := by
  let : NeZero (χ⁻¹).conductor := ⟨(χ⁻¹).conductor_ne_zero⟩
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have h := LFunction_cast (DirichletCharacter.conductor_inv χ) (χ⁻¹).primitiveCharacter
  rw [primitive_inv_cast] at h
  change (χ⁻¹).primitiveCharacter.LFunction (β:ℂ) = _
  rw [← h, inv_LFunction _ _ (by exact_mod_cast off),Complex.conj_ofReal]
  rfl

end GenusCyclicCharacterConjugation

#print axioms GenusCyclicCharacterConjugation.inv_value
