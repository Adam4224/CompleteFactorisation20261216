module
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.MulChar.Duality
import ArcsBound.Sottocampi
@[expose] public section

/-! Astra 6.2. The exact annihilator filter in the proved cyclotomic
Euler product, exposed independently of the proof of that product. -/
namespace GenusExactCyclotomicFilters
open scoped BigOperators

variable (q : ℕ) [NeZero q] (L : Type) [Field L] [NumberField L]
  [IsCyclotomicExtension {q} ℚ L]

noncomputable def characters (F : IntermediateField ℚ L) : Finset (DirichletCharacter ℂ q) := by
  classical
  letI : Fintype (DirichletCharacter ℂ q) := Fintype.ofFinite _
  exact Finset.univ.filter fun χ =>
    ∀ σ ∈ F.fixingSubgroup, χ (IsCyclotomicExtension.Rat.galEquivZMod q L σ) = 1

theorem factorization (F : IntermediateField ℚ L) (s : ℂ) (hs : 1 < s.re) :
    NumberField.dedekindZeta F s = ∏ χ ∈ characters q L F,
      (let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
       χ.primitiveCharacter.LFunction s) := by
  classical
  rw [ArcsBound.dedekindZeta_sottocampo q L F hs]
  apply Finset.prod_congr _ (fun _ _ => rfl)
  ext χ
  simp [characters]

end GenusExactCyclotomicFilters

#print axioms GenusExactCyclotomicFilters.factorization
