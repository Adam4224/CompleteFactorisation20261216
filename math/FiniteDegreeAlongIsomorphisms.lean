module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.Algebra.Tower

@[expose] public section

/-! Astra 6.2. Transport a finite field-extension degree along a pair of
commuting field isomorphisms, allowing both scalar and ambient fields to
change. -/
noncomputable section
namespace FiniteDegreeAlongIsomorphisms

theorem actual {A B C D : Type*} [Field A] [Field B] [Field C] [Field D]
    [Algebra A B] [Algebra C D]
    (f : A≃+*C) (g : B≃+*D)
    (compat : ∀ a, g (algebraMap A B a)=algebraMap C D (f a)) :
    Module.finrank A B = Module.finrank C D := by
  apply Algebra.finrank_eq_of_equiv_equiv f g
  ext a
  exact (compat a).symm

end FiniteDegreeAlongIsomorphisms
set_option linter.hashCommand false in
#print axioms FiniteDegreeAlongIsomorphisms.actual
