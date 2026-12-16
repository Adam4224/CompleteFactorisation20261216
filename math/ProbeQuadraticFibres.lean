module

public import NativeProbeInitializedSupply
public import Batteries.Tactic.OpenPrivate
public import Mathlib.NumberTheory.RamificationInertia.Basic
public import Mathlib.RingTheory.RamificationInertia.Inertia
import all QuadraticInertProbe
import all QuadraticProbeExtension

@[expose] public section

/-! Astra 6.2. The exact relative prime-ideal fibre of a degree-one,
unramified probe in the original quadratic field. -/

set_option linter.hashCommand false
set_option maxHeartbeats 2200000

noncomputable section
namespace ProbeQuadraticFibres
open Ideal NumberField Finset Polynomial UniqueFactorizationMonoid IsDedekindDomain
open scoped NumberField Classical BigOperators
open private local_conductor_coprime from QuadraticInertProbe
open private tower relative_closure injective_integer_map from QuadraticProbeExtension

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
local notation "R" => (𝓞 K)
local notation "B" => (𝓞 L)

section Fibre
variable [FiniteDimensional K L] [Algebra.IsSeparable K L]

def above (P : Ideal R) : Finset (Ideal B) :=
  (factors (P.map (algebraMap R B))).toFinset

abbrev inertia (P : HeightOneSpectrum R) (Q : Ideal B) :=
  letI : P.asIdeal.IsMaximal := P.isMaximal
  Ideal.inertiaDeg' P.asIdeal Q

private theorem noetherianRelative [IsScalarTower R B L] [IsIntegralClosure B R L] :
    IsNoetherian R B := by
  letI : IsScalarTower R K L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact IsIntegralClosure.isNoetherian R K L B

attribute [local instance] Ideal.Quotient.field
set_option synthInstance.checkSynthOrder false
attribute [local instance] Ideal.Quotient.algebraQuotientOfRamificationIdxNeZero

private theorem relativeSum (P : HeightOneSpectrum R) :
    ∑ Q ∈ above (L:=L) P.asIdeal,
      Ideal.ramificationIdx' P.asIdeal Q * 
      inertia P Q = Module.finrank K L := by
  letI : IsScalarTower R B L := tower
  letI : IsScalarTower R K L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : IsIntegralClosure B R L := relative_closure
  letI : IsNoetherian R B := noetherianRelative
  letI : P.asIdeal.IsMaximal := P.isMaximal
  exact Ideal.sum_ramification_inertia B K L P.ne_bot

private theorem weightedPositive (P : HeightOneSpectrum R) (Q : above (L:=L) P.asIdeal) :
    0 < Ideal.ramificationIdx' P.asIdeal Q.val ∧
    0 < inertia (L:=L) P Q := by
  letI : IsScalarTower R B L := tower
  letI : IsIntegralClosure B R L := relative_closure
  letI : IsNoetherian R B := noetherianRelative
  letI : P.asIdeal.IsMaximal := P.isMaximal
  letI : Q.val.LiesOver P.asIdeal := Ideal.Factors.liesOver P.asIdeal Q
  exact ⟨Nat.pos_of_ne_zero (Ideal.Factors.ramificationIdx_ne_zero P.asIdeal Q),
    Ideal.inertiaDeg'_pos P.asIdeal Q.val⟩

theorem normOfAbove (P : HeightOneSpectrum R) (Q : above (L:=L) P.asIdeal) :
    Ideal.absNorm (Q : Ideal B) = Ideal.absNorm P.asIdeal ^
      inertia (L:=L) P Q := by
  letI : P.asIdeal.IsMaximal := P.isMaximal
  letI : Module.Finite R B := Module.Finite.of_restrictScalars_finite ℤ R B
  letI : Q.val.IsPrime := Ideal.Factors.isPrime P.asIdeal Q
  letI : Q.val.LiesOver P.asIdeal := Ideal.Factors.liesOver P.asIdeal Q
  letI : Q.val.IsMaximal :=
    (⟨Q.val, inferInstance, Ideal.Factors.ne_bot P.asIdeal Q⟩ : HeightOneSpectrum B).isMaximal
  rw [inertia, Ideal.inertiaDeg'_eq_inertiaDeg, Ideal.absNorm_pow_inertiaDeg]

private theorem scaledFactors {p : ℕ} [Fact p.Prime] (φ : R →+* ZMod p) (z : B) (a : R)
    (gen : Algebra.adjoin K {algebraMap B L z} = ⊤) (pol : minpoly R z = X^2-C a)
    (sq : z^2 = algebraMap R B a) (odd : p ≠ 2) (unit : φ a ≠ 0) :
    (∃ Q : Ideal B, factors (Ideal.map (algebraMap R B) (RingHom.ker φ)) = {Q}) ∨
    (∃ Q S : Ideal B, Q ≠ S ∧
      factors (Ideal.map (algebraMap R B) (RingHom.ker φ)) = {Q} + {S}) := by
  letI : IsScalarTower R B L := tower
  letI : IsIntegralClosure B R L := relative_closure
  letI : NoZeroSMulDivisors R B := by
    constructor
    intro scalar value zero
    rw [Algebra.smul_def, mul_eq_zero] at zero
    exact zero.imp_left (fun h => injective_integer_map (h.trans (map_zero _).symm))
  let P := (ProbeDegreeOne.primeOfReduction φ).asIdeal
  letI : P.IsMaximal := (ProbeDegreeOne.primeOfReduction φ).isMaximal
  let k := R ⧸ P
  let mk := Ideal.Quotient.mk P
  let a₀ := mk a
  let g := (minpoly R z).map mk
  let M := Ideal.map (algebraMap R B) P
  have gform : g = X^2-C a₀ := by simp [g, pol, a₀]
  have an : a₀ ≠ 0 := fun h => unit ((Ideal.Quotient.eq_zero_iff_mem).mp h)
  have tw : (2 : k) ≠ 0 := by
    let eq : (R ⧸ P) ≃+* ZMod p :=
      φ.quotientKerEquivOfSurjective (ProbeDegreeOne.reduction_surjective φ)
    intro hz
    have eqz := congrArg eq hz
    rw [map_ofNat, map_zero] at eqz
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp eqz
    exact odd (le_antisymm (Nat.le_of_dvd (by decide : 0 < 2) hd) (Fact.out : p.Prime).two_le)
  have cop := local_conductor_coprime φ z a gen pol sq odd unit
  have zi := IsIntegralClosure.isIntegral R L z
  have nz : P ≠ ⊥ := (ProbeDegreeOne.primeOfReduction φ).ne_bot
  let f := KummerDedekind.normalizedFactorsMapEquivNormalizedFactorsMinPolyMk
    (x := z) (I := P) (inferInstance : P.IsMaximal) nz cop zi
  let F : {d : k[X] // d ∈ normalizedFactors g} → Ideal B := fun d => (f.symm d).val
  have F_inj : Function.Injective F := fun v w h => f.symm.injective (Subtype.ext h)
  have fac : factors M = (normalizedFactors g).attach.map F := by
    rw [factors_eq_normalizedFactors]
    exact KummerDedekind.normalizedFactors_ideal_map_eq_normalizedFactors_min_poly_mk_map
      (inferInstance : P.IsMaximal) nz cop zi
  change (∃ Q : Ideal B, factors M = {Q}) ∨
    (∃ Q S : Ideal B, Q ≠ S ∧ factors M = {Q} + {S})
  by_cases ex : ∃ s : k, s^2 = a₀
  · obtain ⟨s, sroot⟩ := ex
    let l := (X-C s : k[X])
    let r := (X-C (-s) : k[X])
    have sn : s ≠ 0 := by intro he; simp [he] at sroot; exact an sroot.symm
    have ne : l ≠ r := by
      intro eq
      have hh := congrArg (fun t : k[X] => t.eval s) eq
      simp only [l, r, eval_sub, eval_X, eval_C, sub_self, sub_neg_eq_add, ← two_mul] at hh
      exact (mul_ne_zero tw sn) hh.symm
    have splitg : g = l*r := by
      rw [gform,←sroot,C_pow]
      dsimp only [l,r];rw [C_neg];ring
    have fs : normalizedFactors g = {l} + {r} := by
      have il : Irreducible l := irreducible_X_sub_C _
      have ir : Irreducible r := irreducible_X_sub_C _
      rw [splitg, normalizedFactors_mul il.ne_zero ir.ne_zero, normalizedFactors_irreducible il,
        normalizedFactors_irreducible ir, (monic_X_sub_C s).normalize_eq_self,
        (monic_X_sub_C (-s)).normalize_eq_self]
    have hl : l ∈ normalizedFactors g := by simp [fs]
    have hr : r ∈ normalizedFactors g := by simp [fs]
    have mult : (normalizedFactors g).attach = {⟨l,hl⟩} + {⟨r,hr⟩} := by
      apply Multiset.map_injective Subtype.val_injective
      simpa [Multiset.map_add] using fs
    right
    refine ⟨F ⟨l,hl⟩, F ⟨r,hr⟩, ?_, ?_⟩
    · exact fun h => ne (congrArg Subtype.val (F_inj h))
    · rw [fac, mult]; simp [Multiset.map_add]
  · have gi : Irreducible g := by
      rw [gform]
      exact X_pow_sub_C_irreducible_of_prime Nat.prime_two (fun r h => ex ⟨r,h⟩)
    have fs : normalizedFactors g = {g} := by
      rw [normalizedFactors_irreducible gi, show normalize g = g by
        rw [gform]; exact (monic_X_pow_sub_C a₀ (by decide : 2 ≠ 0)).normalize_eq_self]
    have hg : g ∈ normalizedFactors g := by simp [fs]
    have mult : (normalizedFactors g).attach = {⟨g,hg⟩} := by
      apply Multiset.map_injective Subtype.val_injective
      simpa using fs
    left
    exact ⟨F ⟨g,hg⟩, by rw [fac, mult]; simp⟩

end Fibre
end ProbeQuadraticFibres

#print axioms ProbeQuadraticFibres.normOfAbove
