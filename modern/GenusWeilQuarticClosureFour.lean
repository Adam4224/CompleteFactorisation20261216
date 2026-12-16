module
public import GenusWeilConjugateGeometry
public import Mathlib.FieldTheory.Galois.IsGaloisGroup
public import Mathlib.GroupTheory.PGroup
@[expose] public section

/-! Astra 6.2. The degree-four splitting-field branch gives an abelian
Galois structure on the literal Weil quartic field. -/
noncomputable section
namespace GenusWeilQuarticClosureFour

open Polynomial GenusWeilQuartic GenusWeilConjugateGeometry

variable {p : ℕ} {a b : ℤ} [Fact (Irreducible (Quartic p a b))]

theorem rootField_eq_top (four : Module.finrank ℚ (Closure p a b) = 4) (x : Roots p a b) :
    rootField x = ⊤ := by
  apply IntermediateField.eq_of_le_of_finrank_le le_top
  rw [IntermediateField.finrank_top',four,root_field_degree]

def quarticEquivClosure (four : Module.finrank ℚ (Closure p a b) = 4) (x : Roots p a b) :
    QuarticField p a b ≃ₐ[ℚ] Closure p a b :=
  (rootFieldEquiv x).trans ((IntermediateField.equivOfEq (rootField_eq_top four x)).trans
    IntermediateField.topEquiv)

theorem galois (four : Module.finrank ℚ (Closure p a b) = 4) (x : Roots p a b) :
    IsGalois ℚ (QuarticField p a b) := by
  let : IsGalois ℚ (Closure p a b) :=
    IsGalois.of_separable_splitting_field (Fact.out : Irreducible (Quartic p a b)).separable
  exact IsGalois.of_algEquiv (quarticEquivClosure four x).symm

theorem commutative (four : Module.finrank ℚ (Closure p a b) = 4) (x : Roots p a b) :
    ∀ σ τ : QuarticField p a b ≃ₐ[ℚ] QuarticField p a b, σ * τ = τ * σ := by
  let K := QuarticField p a b
  let : IsGalois ℚ K := galois four x
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have fin : Module.finrank ℚ K = 4 :=
    (quarticEquivClosure four x).toLinearEquiv.finrank_eq.trans four
  have card : Nat.card (K ≃ₐ[ℚ] K) = 2^2 := by
    rw [IsGaloisGroup.card_eq_finrank (K ≃ₐ[ℚ] K) ℚ K,fin]
    decide
  exact (IsPGroup.isMulCommutative_of_card_eq_prime_sq card).is_comm.comm

end GenusWeilQuarticClosureFour

#print axioms GenusWeilQuarticClosureFour.galois
#print axioms GenusWeilQuarticClosureFour.commutative
