module

public import QuadraticProbeExtension
public import ProbePolynomialDiscriminant

@[expose] public section

/-! Astra 6.2. The actual quadratic field attached to every nonidentity
square class of the initialized number field. -/
noncomputable section
namespace NativeProbeKummer

open Polynomial PublicFieldSquares
open scoped NumberField Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 100000

variable {K : Type*} [Field K] [NumberField K] (u : Kˣ)

def quadratic : K[X] := X^2 - C (u:K)

theorem irreducible (h : (QuotientGroup.mk u : SquareClass K) ≠ 1) :
    Irreducible (quadratic u) := by
  apply X_pow_sub_C_irreducible_of_prime Nat.prime_two
  intro t ht
  have hn : t ≠ 0 := fun hz => u.ne_zero (by rw [← ht,hz]; norm_num)
  let a := Units.mk0 t hn
  have eq : a^2=u := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val]
    exact ht
  exact h ((QuotientGroup.eq_one_iff u).mpr ⟨a,eq⟩)

abbrev Extension := AdjoinRoot (quadratic u)

theorem extendFinite (h : (QuotientGroup.mk u : SquareClass K) ≠ 1) :
    FiniteDimensional K (Extension u) :=
  (AdjoinRoot.powerBasis (irreducible u h).ne_zero).finite

instance [Fact (Irreducible (quadratic u))] : FiniteDimensional K (Extension u) :=
  (AdjoinRoot.powerBasis (Fact.out : Irreducible (quadratic u)).ne_zero).finite

instance [Fact (Irreducible (quadratic u))] : CharZero (Extension u) :=
  charZero_of_injective_algebraMap (algebraMap K (Extension u)).injective

instance [Fact (Irreducible (quadratic u))] : NumberField (Extension u) where
  to_charZero := inferInstance
  to_finiteDimensional := by
    letI : IsScalarTower ℚ K (Extension u) := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
    exact FiniteDimensional.trans ℚ K (Extension u)

instance [Fact (Irreducible (quadratic u))] : IsScalarTower ℚ K (Extension u) :=
  IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)

theorem degree [Fact (Irreducible (quadratic u))] : Module.finrank K (Extension u) = 2 := by
  rw [(AdjoinRoot.powerBasis (Fact.out : Irreducible (quadratic u)).ne_zero).finrank]
  change (quadratic u).natDegree = 2
  unfold quadratic
  compute_degree; exact one_ne_zero

def root : Extension u := AdjoinRoot.root (quadratic u)

theorem root_sq : (root u)^2 = algebraMap K (Extension u) (u:K) := by
  have h : aeval (root u) (quadratic u) = 0 := by
    rw [root, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  simp only [quadratic,map_sub,map_pow,aeval_X,aeval_C] at h
  exact sub_eq_zero.mp h

theorem generator : Algebra.adjoin K {root u} = ⊤ := AdjoinRoot.adjoinRoot_eq_top

end NativeProbeKummer
