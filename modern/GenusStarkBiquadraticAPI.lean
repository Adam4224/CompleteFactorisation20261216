module
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.FieldTheory.Galois.Basic
import GenusBiquadraticThirdField
@[expose] public section

/-! Astra 6.2. The biquadratic Dedekind identity with an arithmetic-only interface. -/
namespace GenusStarkBiquadraticAPI
theorem identity (K L : Type) [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [IsGalois K L] (A B : IntermediateField K L)
    (gen : A ⊔ B = ⊤) (four : Module.finrank K L = 4)
    (a2 : Module.finrank K A = 2) (b2 : Module.finrank K B = 2) :
    ∃ C : IntermediateField K L, Module.finrank K C = 2 ∧ ∀ s : ℂ, 1 < s.re →
      NumberField.dedekindZeta L s * NumberField.dedekindZeta K s ^ 2 =
        NumberField.dedekindZeta A s * NumberField.dedekindZeta B s * NumberField.dedekindZeta C s :=
  GenusBiquadraticThirdField.zeta_identity K L A B gen four a2 b2
end GenusStarkBiquadraticAPI
#print axioms GenusStarkBiquadraticAPI.identity
