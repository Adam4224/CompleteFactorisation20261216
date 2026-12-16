module

public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import Mathlib.RingTheory.FractionalIdeal.Norm
public import Mathlib.RingTheory.DedekindDomain.Different

@[expose] public section

/-! Astra 6.2. The norm of the absolute different equals the absolute
field discriminant. -/

noncomputable section
open scoped NumberField BigOperators
open NumberField nonZeroDivisors

namespace ProbeAbsoluteDifferent

theorem absNorm_absolute_different (K : Type*) [Field K] [NumberField K] :
    Ideal.absNorm (differentIdeal ℤ (𝓞 K)) = (NumberField.discr K).natAbs :=
  NumberField.absNorm_differentIdeal K (𝓞 K)

end ProbeAbsoluteDifferent

#print axioms ProbeAbsoluteDifferent.absNorm_absolute_different
