-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0038
public import Mathlib.FieldTheory.AbsoluteGaloisGroup
public import DZ436.P0056
public import DZ436.P0007
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.Group.Subgroup
public import DZ436.P0204
public import ClassFieldTheory.Definitions.GlobalClassFieldTheory.IdeleClassConnectedQuotient
public import DZ436.P0213
public import DZ436.P0112
public import DZ436.P0116
public import DZ436.P0053
public import DZ436.P0062
public import DZ436.P0111
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
public import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.GroupTheory.Index
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Order.Filter.TendstoCofinite
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Tactic.Ring
public import ClassFieldTheory.AlgebraicNumberTheory.Ramification.FiniteRamifiedPrimes
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Data.ZMod.Basic
public import DZ436.P0119
public import DZ436.P0090
public import Mathlib.FieldTheory.Galois.IsGaloisGroup
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import Mathlib.RingTheory.RamificationInertia.Ramification
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.NumberTheory.RamificationInertia.Unramified
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
public import Mathlib.RingTheory.RamificationInertia.Inertia
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Data.Nat.ModEq
public import DZ436.P0093
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.Data.Finset.Card
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.NumberTheory.NumberField.Ideal.Basic
public import Mathlib.RingTheory.DedekindDomain.Factorization

@[expose] public section

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Galois.MathlibAbsoluteAbelianization
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Comparison with Mathlib's absolute Galois abelianization

Restriction from the algebraic closure to the separable closure identifies
Mathlib's absolute Galois group with the separable-closure model. The induced
map on topological abelianizations is a homeomorphism of groups, not merely
an abstract group isomorphism.
-/

noncomputable section

universe u

/-- Mathlib's absolute Galois abelianization and the separable-closure
topological abelianization are canonically isomorphic as topological groups. -/
noncomputable def absoluteGaloisGroupAbelianizationEquivSeparable
    (K : Type u) [Field K] :
    Field.absoluteGaloisGroupAbelianization K ≃ₜ*
      TopologicalAbelianization Gal(SeparableClosure K / K) :=
  LocalClassFieldTheory.topologicalAbelianizationCongr
    (RamificationTheory.Field.absoluteGaloisGroup.separableClosureContinuousMulEquiv K)

/-- The comparison sends an absolute Galois automorphism to its restriction
to the separable closure, also after passing to the abelianization. -/
@[simp]
theorem absoluteGaloisGroupAbelianizationEquivSeparable_mk
    (K : Type u) [Field K] (σ : Field.absoluteGaloisGroup K) :
    absoluteGaloisGroupAbelianizationEquivSeparable K
        (QuotientGroup.mk σ) =
      QuotientGroup.mk (AlgEquiv.separableClosure σ) :=
  LocalClassFieldTheory.topologicalAbelianizationCongr_mk
    (RamificationTheory.Field.absoluteGaloisGroup.separableClosureContinuousMulEquiv K) σ

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Galois.MathlibAbsoluteGaloisBaseEquiv
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Absolute Galois groups under an equivalence of base fields

A field equivalence extends to an equivalence of the chosen algebraic closures.
Conjugation then identifies the absolute Galois groups, including their Krull
topologies, and hence their topological abelianizations.
-/

noncomputable section

namespace ClassFieldTheory

universe u v w z

variable {K : Type u} {M : Type v} {Ω : Type w} {Ψ : Type z}
  [Field K] [Field M] [Field Ω] [Field Ψ]
  [Algebra K Ω] [Algebra M Ψ]

 theorem semilinear_symm_algebraMap (e : K ≃+* M) (E : Ω ≃+* Ψ)
    (hE : ∀ x : K, E (algebraMap K Ω x) = algebraMap M Ψ (e x))
    (y : M) :
    E.symm (algebraMap M Ψ y) = algebraMap K Ω (e.symm y) := by
  apply E.injective
  rw [E.apply_symm_apply, hE, e.apply_symm_apply]

 def semilinearGaloisConjugate (e : K ≃+* M) (E : Ω ≃+* Ψ)
    (hE : ∀ x : K, E (algebraMap K Ω x) = algebraMap M Ψ (e x))
    (σ : Gal(Ω/K)) : Gal(Ψ/M) where
  toRingEquiv := (E.symm.trans σ.toRingEquiv).trans E
  commutes' := by
    intro y
    change E (σ (E.symm (algebraMap M Ψ y))) = algebraMap M Ψ y
    rw [semilinear_symm_algebraMap e E hE y, σ.commutes, hE,
      e.apply_symm_apply]

 def semilinearGaloisEquiv (e : K ≃+* M) (E : Ω ≃+* Ψ)
    (hE : ∀ x : K, E (algebraMap K Ω x) = algebraMap M Ψ (e x)) :
    Gal(Ω/K) ≃* Gal(Ψ/M) where
  toFun := semilinearGaloisConjugate e E hE
  invFun := semilinearGaloisConjugate e.symm E.symm
    (semilinear_symm_algebraMap e E hE)
  left_inv σ := by
    apply AlgEquiv.ext
    intro x
    simp [semilinearGaloisConjugate]
  right_inv σ := by
    apply AlgEquiv.ext
    intro x
    simp [semilinearGaloisConjugate]
  map_mul' σ τ := by
    apply AlgEquiv.ext
    intro x
    simp [semilinearGaloisConjugate, AlgEquiv.mul_apply]

 def semilinearGaloisContinuousEquiv (e : K ≃+* M) (E : Ω ≃+* Ψ)
    (hE : ∀ x : K, E (algebraMap K Ω x) = algebraMap M Ψ (e x)) :
    Gal(Ω/K) ≃ₜ* Gal(Ψ/M) where
  toMulEquiv := semilinearGaloisEquiv e E hE
  continuous_toFun :=
    RamificationTheory.Field.absoluteGaloisGroup.semilinear_conjugation_continuous
      e E hE (semilinearGaloisEquiv e E hE).toMonoidHom (by intro σ; rfl)
  continuous_invFun :=
    RamificationTheory.Field.absoluteGaloisGroup.semilinear_conjugation_continuous
      e.symm E.symm (semilinear_symm_algebraMap e E hE)
      (semilinearGaloisEquiv e.symm E.symm
        (semilinear_symm_algebraMap e E hE)).toMonoidHom (by intro σ; rfl)

/-- A field equivalence identifies the Krull topological absolute Galois groups
of its source and target fields. -/
noncomputable def absoluteGaloisGroupEquivOfRingEquiv (e : K ≃+* M) :
    Field.absoluteGaloisGroup K ≃ₜ* Field.absoluteGaloisGroup M :=
  semilinearGaloisContinuousEquiv e
    (IsAlgClosure.equivOfEquiv (AlgebraicClosure K) (AlgebraicClosure M) e)
    (IsAlgClosure.equivOfEquiv_algebraMap
      (AlgebraicClosure K) (AlgebraicClosure M) e)

/-- The induced equivalence of Mathlib's topological abelianizations. -/
noncomputable def absoluteGaloisGroupAbelianizationEquivOfRingEquiv
    (e : K ≃+* M) :
    Field.absoluteGaloisGroupAbelianization K ≃ₜ*
      Field.absoluteGaloisGroupAbelianization M :=
  LocalClassFieldTheory.topologicalAbelianizationCongr
    (absoluteGaloisGroupEquivOfRingEquiv e)

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Idele.ClassGroup.ConnectedComponentQuotientCongr
section










/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/







set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

/-!
# Connected-component quotients under topological group equivalences

A topological group equivalence carries the connected component of one
onto the connected component of one. It therefore induces an equivalence
of the corresponding quotient topological groups.
-/

noncomputable section

namespace ClassFieldTheory

universe u v

variable {G : Type u} {H : Type v}
  [Group G] [Group H]
  [TopologicalSpace G] [TopologicalSpace H]
  [IsTopologicalGroup G] [IsTopologicalGroup H]

/-- A topological group equivalence maps the identity component exactly
onto the identity component. -/
theorem connectedComponentOfOne_map_equiv (e : G ≃ₜ* H) :
    (Subgroup.connectedComponentOfOne G).map e.toMulEquiv.toMonoidHom =
      Subgroup.connectedComponentOfOne H := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    change e x ∈ connectedComponent (1 : H)
    have h := e.continuous.mapsTo_connectedComponent (1 : G) hx
    change e x ∈ connectedComponent (e 1) at h
    simpa only [map_one] using h
  · intro hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    change e.symm y ∈ connectedComponent (1 : G)
    have h := e.symm.continuous.mapsTo_connectedComponent (1 : H) hy
    change e.symm y ∈ connectedComponent (e.symm 1) at h
    simpa only [map_one] using h

/-- An equivalence of topological groups descends to a
topological group equivalence modulo the identity components. -/
noncomputable def connectedComponentQuotientCongr (e : G ≃ₜ* H) :
    (G ⧸ Subgroup.connectedComponentOfOne G) ≃ₜ*
      (H ⧸ Subgroup.connectedComponentOfOne H) := by
  let G₀ := Subgroup.connectedComponentOfOne G
  let H₀ := Subgroup.connectedComponentOfOne H
  have he : G₀.map e.toMulEquiv.toMonoidHom = H₀ :=
    connectedComponentOfOne_map_equiv e
  let eQ : G ⧸ G₀ ≃* H ⧸ H₀ :=
    QuotientGroup.congr G₀ H₀ e.toMulEquiv he
  have hcont : Continuous eQ := by
    apply (QuotientGroup.isQuotientMap_mk G₀).continuous_iff.mpr
    have hcomp : Continuous (fun g : G => QuotientGroup.mk' H₀ (e g)) :=
      QuotientGroup.continuous_mk.comp e.continuous
    refine hcomp.congr ?_
    intro g
    exact (QuotientGroup.congr_mk' G₀ H₀ e.toMulEquiv he g).symm
  have hinv : Continuous eQ.symm := by
    apply (QuotientGroup.isQuotientMap_mk H₀).continuous_iff.mpr
    have hcomp : Continuous (fun h : H => QuotientGroup.mk' G₀ (e.symm h)) :=
      QuotientGroup.continuous_mk.comp e.symm.continuous
    refine hcomp.congr ?_
    intro h
    change QuotientGroup.mk' G₀ (e.symm h) =
      (QuotientGroup.congr G₀ H₀ e.toMulEquiv he).symm
        (QuotientGroup.mk' H₀ h)
    rfl
  exact
    { toMulEquiv := eQ
      continuous_toFun := hcont
      continuous_invFun := hinv }

/-- On representatives, the quotient equivalence applies the original map. -/
@[simp]
theorem connectedComponentQuotientCongr_mk
    (e : G ≃ₜ* H) (g : G) :
    connectedComponentQuotientCongr e
        (QuotientGroup.mk' (Subgroup.connectedComponentOfOne G) g) =
      QuotientGroup.mk' (Subgroup.connectedComponentOfOne H) (e g) :=
  QuotientGroup.congr_mk' _ _ _ (connectedComponentOfOne_map_equiv e) g

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.MathlibTopologicalGlobalReciprocity
section










/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/







set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

/-!
# Topological global reciprocity in Mathlib's groups

The existing maximal-abelian Artin isomorphism is transported through the
topological comparison of idèle class groups and the canonical comparison of
absolute Galois abelianizations. This module proves the small-universe case;
universe transport for the public statement is separate.
-/

open scoped NumberField

noncomputable section

namespace GlobalClassFieldTheory.Reciprocity

/-- The maximal-abelian Artin isomorphism, expressed entirely in Mathlib's
idèle-class and absolute-Galois groups, for a small number-field carrier. -/
noncomputable def mathlibIdeleClassConnectedQuotientEquivAbelianization
    (K : Type) [Field K] [NumberField K] :
    ClassFieldTheory.IdeleClassConnectedQuotient K ≃ₜ*
      Field.absoluteGaloisGroupAbelianization K := by
  let classEquiv : IdeleClassGroup K ≃ₜ*
      NumberField.IdeleClassGroup (𝓞 K) K :=
    IdeleGroup.ideleClassGroupContinuousMulEquivMathlib K
  let compEquiv := ClassFieldTheory.connectedComponentQuotientCongr classEquiv
  let e₁ : ClassFieldTheory.IdeleClassConnectedQuotient K ≃ₜ*
      ideleClassComponentQuotient K := compEquiv.symm
  let e₂ : ideleClassComponentQuotient K ≃ₜ*
      Gal(maximalAbelianExtension K / K) :=
    ideleClassComponentQuotientEquivMaximalAbelianGalois K
  let e₃ : TopologicalAbelianization Gal(SeparableClosure K / K) ≃ₜ*
      Gal(maximalAbelianExtension K / K) :=
    absoluteTopologicalAbelianizationEquivMaximalAbelianGalois K
  let e₄ : Field.absoluteGaloisGroupAbelianization K ≃ₜ*
      TopologicalAbelianization Gal(SeparableClosure K / K) :=
    absoluteGaloisGroupAbelianizationEquivSeparable K
  exact e₁.trans (e₂.trans (e₃.symm.trans e₄.symm))

end GlobalClassFieldTheory.Reciprocity

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Idele.ClassGroup.All
section





















/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/


















set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

/-!
# Idelic class groups

Public aggregate for the ordinary ideal class quotient of the ideles and its
base-change, norm-comparison, tower, and algebra-equivalence constructions.
-/

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.NumberField.IntegralPrimitiveElement
section











/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/








set_option autoImplicit false

/-!
# Integral primitive elements and their finite index

Every number field has an integral primitive element. Its order has full
integer rank, so its additive index is nonzero and lies in its conductor.
Consequently the exponent used in Kummer--Dedekind is nonzero.
-/

open scoped NumberField
open NumberField Module Polynomial

namespace AlgebraicNumberTheory.PrimeSelection

/-- A number field has a primitive element in its actual ring of integers. -/
theorem exists_integral_primitive_element
    (K : Type*) [Field K] [NumberField K] :
    ∃ θ : 𝓞 K, IntermediateField.adjoin ℚ ({(θ : K)} : Set K) = ⊤ := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ K
  have : Algebra.IsAlgebraic ℤ K :=
    IsFractionRing.comap_isAlgebraic_iff.mpr
      (inferInstance : Algebra.IsAlgebraic ℚ K)
  obtain ⟨m, hm, hmα⟩ :=
    (Algebra.IsAlgebraic.isAlgebraic α : IsAlgebraic ℤ α).exists_integral_multiple
  let θ : 𝓞 K := ⟨m • α, hmα⟩
  refine ⟨θ, top_le_iff.mp ?_⟩
  rw [← hα, IntermediateField.adjoin_simple_le_iff]
  have hθ : (θ : K) ∈ IntermediateField.adjoin ℚ ({(θ : K)} : Set K) :=
    IntermediateField.mem_adjoin_simple_self ℚ (θ : K)
  have hmQ : (m : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hm
  have hmul :=
    (IntermediateField.adjoin ℚ ({(θ : K)} : Set K)).smul_mem hθ
      (x := (m : ℚ)⁻¹)
  convert hmul using 1
  change α = (m : ℚ)⁻¹ • (m • α)
  rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul, inv_mul_cancel₀ hmQ, one_smul]

/-- The order of an integral primitive element has full integer rank. -/
theorem integralPrimitiveOrder_finrank
    (K : Type*) [Field K] [NumberField K]
    (θ : 𝓞 K)
    (hθ : IntermediateField.adjoin ℚ ({(θ : K)} : Set K) = ⊤) :
    Module.finrank ℤ (Algebra.adjoin ℤ ({θ} : Set (𝓞 K))) =
      Module.finrank ℤ (𝓞 K) := by
  have hpoly : minpoly ℚ (θ : K) = (minpoly ℤ θ).map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions ℚ K θ.isIntegral
  calc
    Module.finrank ℤ (Algebra.adjoin ℤ ({θ} : Set (𝓞 K))) =
        (minpoly ℤ θ).natDegree := (Algebra.adjoin.powerBasis' θ.isIntegral).finrank
    _ = (minpoly ℚ (θ : K)).natDegree := by
      rw [hpoly, (minpoly.monic θ.isIntegral).natDegree_map]
    _ = Module.finrank ℚ (IntermediateField.adjoin ℚ ({(θ : K)} : Set K)) :=
      (IntermediateField.adjoin.finrank
        (Algebra.IsSeparable.isIntegral ℚ (θ : K))).symm
    _ = Module.finrank ℚ K := by
      rw [hθ]
      exact IntermediateField.topEquiv.toLinearEquiv.finrank_eq
    _ = Module.finrank ℤ (𝓞 K) := (NumberField.RingOfIntegers.rank K).symm

/-- The Kummer--Dedekind exponent of an integral primitive element is nonzero. -/
theorem integralPrimitive_exponent_ne_zero
    (K : Type*) [Field K] [NumberField K]
    (θ : 𝓞 K)
    (hθ : IntermediateField.adjoin ℚ ({(θ : K)} : Set K) = ⊤) :
    RingOfIntegers.exponent θ ≠ 0 := by
  let N : Submodule ℤ (𝓞 K) := (Algebra.adjoin ℤ ({θ} : Set (𝓞 K))).toSubmodule
  have hRank : Module.finrank ℤ N = Module.finrank ℤ (𝓞 K) :=
    integralPrimitiveOrder_finrank K θ hθ
  have : Finite ((𝓞 K) ⧸ N) := Submodule.finiteQuotientOfFreeOfRankEq N hRank
  have : Finite ((𝓞 K) ⧸ N.toAddSubgroup) := by
    change Finite ((𝓞 K) ⧸ N)
    infer_instance
  have hIndex : N.toAddSubgroup.index ≠ 0 :=
    N.toAddSubgroup.index_ne_zero_of_finite
  have hmem : (N.toAddSubgroup.index : 𝓞 K) ∈ conductor ℤ θ := by
    rw [mem_conductor_iff]
    intro x
    simpa only [N, Submodule.mem_toAddSubgroup, Subalgebra.mem_toSubmodule,
      nsmul_eq_mul] using N.toAddSubgroup.nsmul_index_mem x
  change Ideal.absNorm (Ideal.under ℤ (conductor ℤ θ)) ≠ 0
  apply Ideal.absNorm_eq_zero_iff.not.mpr
  intro hbot
  have hm : (N.toAddSubgroup.index : ℤ) ∈
      Ideal.under ℤ (conductor ℤ θ) := by
    change algebraMap ℤ (𝓞 K) (N.toAddSubgroup.index : ℤ) ∈ conductor ℤ θ
    simpa only [map_natCast] using hmem
  rw [hbot, Ideal.mem_bot] at hm
  exact hIndex (Int.natCast_eq_zero.mp hm)

end AlgebraicNumberTheory.PrimeSelection

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.NumberField.SchurPrimeDivisors
section














/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/











set_option autoImplicit false

/-!
# New prime divisors of integer-polynomial values

A nonconstant integer polynomial has a nonzero value A. On any progression
through that argument with step A times the product P of forbidden primes,
its values have shape A * (1 + P*b). Finite fibres allow a value different
from 0, A and -A. A prime divisor of the second factor is therefore new.
This is the elementary Schur argument and does not invoke prime density.
-/

open scoped BigOperators

namespace AlgebraicNumberTheory.PrimeSelection

/-- A nonconstant integer polynomial has a nonzero value with a prime factor
outside any prescribed finite set of natural numbers. -/
theorem exists_prime_not_mem_dvd_eval
    (f : Polynomial ℤ) (hf : f.natDegree ≠ 0) (S : Finset ℕ) :
    ∃ q : ℕ, q.Prime ∧ q ∉ S ∧
      ∃ n : ℤ, f.eval n ≠ 0 ∧ (q : ℤ) ∣ f.eval n := by
  classical
  let : Filter.TendstoCofinite f.eval :=
    f.tendstoCofinite_of_natDegree_ne_zero hf
  obtain ⟨a, ha⟩ : ∃ a : ℤ, f.eval a ≠ 0 := by
    by_contra! h
    exact hf (by rw [Polynomial.zero_of_eval_zero f h]; rfl)
  let A := f.eval a
  let P : ℕ := ∏ q ∈ S.filter Nat.Prime, q
  have hP : P ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro q hq
    exact (Finset.mem_filter.mp hq).2.ne_zero
  have hAP : A * (P : ℤ) ≠ 0 := mul_ne_zero ha (Int.natCast_ne_zero.mpr hP)
  have hInjective : Function.Injective (fun t : ℤ => a + A * (P : ℤ) * t) := by
    intro s t h
    exact (mul_left_cancel₀ hAP) (add_left_cancel h)
  have hBad : (f.eval ⁻¹' ({0, A, -A} : Set ℤ)).Finite :=
    Filter.TendstoCofinite.finite_preimage f.eval (by simp)
  obtain ⟨x, ⟨t, rfl⟩, hx⟩ :=
    (Set.infinite_range_of_injective hInjective).exists_notMem_finite hBad
  have hx0 : f.eval (a + A * (P : ℤ) * t) ≠ 0 := by
    intro h
    exact hx (by simp only [Set.mem_preimage, h, Set.mem_insert_iff, Set.mem_singleton_iff,
      true_or])
  have hxA : f.eval (a + A * (P : ℤ) * t) ≠ A := by
    intro h
    exact hx (by simp only [Set.mem_preimage, h, Set.mem_insert_iff, Set.mem_singleton_iff,
      true_or, or_true])
  have hxNegA : f.eval (a + A * (P : ℤ) * t) ≠ -A := by
    intro h
    exact hx (by simp only [Set.mem_preimage, h, Set.mem_insert_iff, Set.mem_singleton_iff,
      or_true])
  have hdifference : A * (P : ℤ) ∣ f.eval (a + A * (P : ℤ) * t) - A := by
    apply dvd_trans (show A * (P : ℤ) ∣ (a + A * (P : ℤ) * t) - a from
      ⟨t, by ring⟩)
    exact Polynomial.sub_dvd_eval_sub _ a f
  obtain ⟨b, hb⟩ := hdifference
  let y : ℤ := 1 + (P : ℤ) * b
  have hy : f.eval (a + A * (P : ℤ) * t) = A * y := by
    calc
      f.eval (a + A * (P : ℤ) * t) =
          A + (f.eval (a + A * (P : ℤ) * t) - A) := by ring
      _ = A + A * (P : ℤ) * b := congrArg (A + ·) hb
      _ = A * y := by dsimp only [y]; ring
  have hyAbs : y.natAbs ≠ 1 := by
    intro h
    rcases Int.natAbs_eq_natAbs_iff.mp
      (show y.natAbs = (1 : ℤ).natAbs from h) with hyOne | hyNegOne
    · apply hxA
      rw [hy, hyOne, mul_one]
    · apply hxNegA
      rw [hy, hyNegOne, mul_neg_one]
  obtain ⟨q, hq, hqy⟩ := Nat.exists_prime_and_dvd hyAbs
  have hqyInt : (q : ℤ) ∣ y := Int.natCast_dvd.mpr hqy
  have hqS : q ∉ S := by
    intro hqS
    have hqP : q ∣ P := Finset.dvd_prod_of_mem (fun r : ℕ => r)
      (Finset.mem_filter.mpr ⟨hqS, hq⟩)
    have hqPb : (q : ℤ) ∣ (P : ℤ) * b :=
      dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hqP) b
    have hqOne : (q : ℤ) ∣ 1 := by
      simpa only [y, add_sub_cancel_right] using dvd_sub hqyInt hqPb
    exact hq.not_dvd_one (Int.natCast_dvd_natCast.mp hqOne)
  refine ⟨q, hq, hqS, a + A * (P : ℤ) * t, hx0, ?_⟩
  rw [hy]
  exact dvd_mul_of_dvd_right hqyInt A

/-- The prime divisors of nonzero values of a nonconstant integer polynomial
form an infinite set. -/
theorem infinite_primes_dvd_nonzero_eval
    (f : Polynomial ℤ) (hf : f.natDegree ≠ 0) :
    Set.Infinite {q : ℕ | q.Prime ∧ ∃ n : ℤ, f.eval n ≠ 0 ∧ (q : ℤ) ∣ f.eval n} := by
  intro hFinite
  obtain ⟨q, hq, hqS, n, hn, hqn⟩ :=
    exists_prime_not_mem_dvd_eval f hf hFinite.toFinset
  exact hqS (hFinite.mem_toFinset.mpr ⟨hq, n, hn, hqn⟩)

end AlgebraicNumberTheory.PrimeSelection

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.NumberField.DegreeOnePrimes
section











/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/








set_option autoImplicit false

open scoped NumberField
open NumberField IsDedekindDomain Polynomial

namespace AlgebraicNumberTheory.PrimeSelection

/-- A good prime divisor of a primitive polynomial value gives an actual
prime ideal whose residue degree is one. -/
theorem exists_degreeOnePrime_of_dvd_minpoly_eval
    (K : Type*) [Field K] [NumberField K]
    (θ : 𝓞 K) (q : ℕ) [Fact q.Prime]
    (hGood : ¬ q ∣ RingOfIntegers.exponent θ)
    (n : ℤ) (hn : (q : ℤ) ∣ (minpoly ℤ θ).eval n) :
    ∃ P : Ideal (𝓞 K), P.IsPrime ∧
      P.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) ∧
      P.inertiaDeg ℤ = 1 := by
  classical
  let f : (ZMod q)[X] := (minpoly ℤ θ).map (Int.castRingHom (ZMod q))
  have hf : f ≠ 0 := Polynomial.map_monic_ne_zero (minpoly.monic θ.isIntegral)
  have hn0 : f.eval (n : ZMod q) = 0 := by
    dsimp only [f]
    rw [Polynomial.eval_map]
    change (minpoly ℤ θ).eval₂ (Int.castRingHom (ZMod q))
      ((Int.castRingHom (ZMod q)) n) = 0
    rw [Polynomial.eval₂_at_apply]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hn
  have hFactor : X - C (n : ZMod q) ∈ RingOfIntegers.monicFactorsMod θ q := by
    change X - C (n : ZMod q) ∈ (UniqueFactorizationMonoid.normalizedFactors f).toFinset
    rw [Multiset.mem_toFinset, Polynomial.mem_normalizedFactors_iff hf]
    exact ⟨Polynomial.irreducible_X_sub_C _, Polynomial.monic_X_sub_C _,
      Polynomial.dvd_iff_isRoot.mpr hn0⟩
  let P := (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hGood).symm
    ⟨X - C (n : ZMod q), hFactor⟩
  refine ⟨P, P.prop.1, P.prop.2, ?_⟩
  simpa only [Polynomial.natDegree_X_sub_C] using
    NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
      hGood hFactor

/-- Every number field has an unramified prime of residue degree one above a
new rational prime, outside an arbitrary finite set. -/
theorem exists_unramified_degreeOnePrime_not_mem
    (K : Type*) [Field K] [NumberField K] (bad : Finset ℕ) :
    ∃ q : ℕ, q.Prime ∧ q ∉ bad ∧
      ∃ W : HeightOneSpectrum (𝓞 K),
        W.asIdeal.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) ∧
        W.asIdeal.inertiaDeg ℤ = 1 ∧ Algebra.IsUnramifiedAt ℤ W.asIdeal := by
  classical
  obtain ⟨θ, hθ⟩ := exists_integral_primitive_element K
  have hExp : RingOfIntegers.exponent θ ≠ 0 := integralPrimitive_exponent_ne_zero K θ hθ
  let : Algebra (FractionRing ℤ) (FractionRing (𝓞 K)) :=
    FractionRing.liftAlgebra ℤ (FractionRing (𝓞 K))
  have hRam := AlgebraicNumberTheory.Ramification.finite_ramified_heightOne_primes ℤ (𝓞 K)
  have hRamFinite := hRam.image
    (fun W : HeightOneSpectrum (𝓞 K) => Ideal.absNorm (W.asIdeal.under ℤ))
  let ram : Finset ℕ := hRamFinite.toFinset
  obtain ⟨q, hq, hqBad, n, _, hqn⟩ := exists_prime_not_mem_dvd_eval
    (minpoly ℤ θ) (minpoly.natDegree_pos θ.isIntegral).ne'
    (bad ∪ (RingOfIntegers.exponent θ).divisors ∪ ram)
  have : Fact q.Prime := ⟨hq⟩
  have hGood : ¬ q ∣ RingOfIntegers.exponent θ := by
    intro hdiv
    apply hqBad
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (Nat.mem_divisors.mpr ⟨hdiv, hExp⟩))
  obtain ⟨P, hP, hOver, hf⟩ := exists_degreeOnePrime_of_dvd_minpoly_eval K θ q hGood n hqn
  have : P.IsPrime := hP
  have : P.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) := hOver
  have : (Ideal.span ({(q : ℤ)} : Set ℤ)).IsMaximal := Int.ideal_span_isMaximal_of_prime q
  have : P.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal P (Ideal.span ({(q : ℤ)} : Set ℤ))
  let W : HeightOneSpectrum (𝓞 K) := ⟨P, hP, NeZero.ne P⟩
  refine ⟨q, hq, ?_, W, hOver, hf, ?_⟩
  · intro hqb
    exact hqBad (Finset.mem_union_left _ (Finset.mem_union_left _ hqb))
  · by_contra hU
    apply hqBad
    apply Finset.mem_union_right
    apply hRamFinite.mem_toFinset.mpr
    refine ⟨W, hU, ?_⟩
    change Ideal.absNorm (P.under ℤ) = q
    rw [← Ideal.over_def P (Ideal.span ({(q : ℤ)} : Set ℤ)),
      Ideal.absNorm_span_natCast, Module.finrank_self, pow_one]

end AlgebraicNumberTheory.PrimeSelection

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.NumberField.CompletelySplitPrimes
section












/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/









set_option autoImplicit false

open scoped NumberField Pointwise
open NumberField IsDedekindDomain HilbertRamification.Dedekind

namespace AlgebraicNumberTheory.PrimeSelection

/-- The canonical place of a rational prime is the principal prime ideal
in the actual ring of integers of ℚ. -/
theorem rationalPrimePlace_asIdeal (q : Nat.Primes) :
    ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm q).asIdeal =
      Ideal.span ({(q.val : 𝓞 ℚ)} : Set (𝓞 ℚ)) := by
  change (Ideal.span ({(q.val : ℤ)} : Set ℤ)).map
    (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).symm = _
  simp only [Ideal.map_span, Set.image_singleton, map_natCast]

private theorem under_rational_prime_eq_span
    (K : Type*) [Field K] [NumberField K] (q : ℕ)
    (W : HeightOneSpectrum (𝓞 K))
    (hOver : W.asIdeal.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ))) :
    W.asIdeal.under (𝓞 ℚ) = Ideal.span ({(q : 𝓞 ℚ)} : Set (𝓞 ℚ)) := by
  have : W.asIdeal.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) := hOver
  apply Ideal.comap_injective_of_surjective (algebraMap ℤ (𝓞 ℚ))
    (Rat.int_algebraMap_surjective (𝓞 ℚ))
  change (W.asIdeal.under (𝓞 ℚ)).under ℤ =
    (Ideal.span ({(q : 𝓞 ℚ)} : Set (𝓞 ℚ))).under ℤ
  rw [Ideal.under_under, ← Ideal.over_def W.asIdeal (Ideal.span ({(q : ℤ)} : Set ℤ))]
  have hMap : (Ideal.span ({(q : ℤ)} : Set ℤ)).map (algebraMap ℤ (𝓞 ℚ)) =
      Ideal.span ({(q : 𝓞 ℚ)} : Set (𝓞 ℚ)) := by
    simp only [Ideal.map_span, Set.image_singleton, map_natCast]
  rw [← hMap, Ideal.under_def,
    Ideal.comap_map_of_surjective _ (Rat.int_algebraMap_surjective (𝓞 ℚ)),
    Ideal.comap_bot_of_injective (f := algebraMap ℤ (𝓞 ℚ))
      (Rat.int_algebraMap_injective (𝓞 ℚ)), sup_bot_eq]

/-- A prime above q in a number field lies above the canonical rational
finite place of q. -/
theorem finitePlaceBelow_eq_rationalPrimePlace
    (K : Type*) [Field K] [NumberField K] (q : Nat.Primes)
    (W : HeightOneSpectrum (𝓞 K))
    (hOver : W.asIdeal.LiesOver (Ideal.span ({(q.val : ℤ)} : Set ℤ))) :
    finitePlaceBelow (K := ℚ) W =
      (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm q := by
  apply HeightOneSpectrum.ext
  exact (under_rational_prime_eq_span K q.val W hOver).trans
    (rationalPrimePlace_asIdeal q).symm

/-- For a finite Galois number field, an unramified degree-one prime
has trivial decomposition group, hence gives complete splitting. -/
theorem finitePlaceSplitsCompletely_of_unramified_degree_one
    (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (q : Nat.Primes) (W : HeightOneSpectrum (𝓞 K))
    (hOver : W.asIdeal.LiesOver (Ideal.span ({(q.val : ℤ)} : Set ℤ)))
    (hf : W.asIdeal.inertiaDeg ℤ = 1)
    (hU : Algebra.IsUnramifiedAt ℤ W.asIdeal) :
    FinitePlaceSplitsCompletely (K := ℚ) (L := K)
      ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm q) := by
  have : Fact q.val.Prime := ⟨q.prop⟩
  have : W.asIdeal.LiesOver (Ideal.span ({(q.val : ℤ)} : Set ℤ)) := hOver
  have : Algebra.IsUnramifiedAt ℤ W.asIdeal := hU
  have hq0 : Ideal.span ({(q.val : ℤ)} : Set ℤ) ≠ ⊥ := by
    exact mt Ideal.span_singleton_eq_bot.mp (Int.natCast_ne_zero.mpr q.prop.ne_zero)
  have hCard : Nat.card (decompositionGroup W.asIdeal Gal(K/ℚ)) = 1 := by
    rw [dedekindRamification_decomposition_card_eq_ramificationIdxIn_mul_inertiaDegIn
      (Ideal.span ({(q.val : ℤ)} : Set ℤ)) hq0 W.asIdeal Gal(K/ℚ),
      Ideal.ramificationIdxIn_eq_ramificationIdx
        (Ideal.span ({(q.val : ℤ)} : Set ℤ)) W.asIdeal Gal(K/ℚ),
      Ideal.inertiaDegIn_eq_inertiaDeg
        (Ideal.span ({(q.val : ℤ)} : Set ℤ)) W.asIdeal Gal(K/ℚ),
      Ideal.ramificationIdx_eq_one, hf, one_mul]
  have hBot : decompositionGroup W.asIdeal Gal(K/ℚ) = ⊥ :=
    Subgroup.eq_bot_of_card_eq _ hCard
  rw [finitePlaceSplitsCompletely_iff_stabilizer_eq_bot _ W
    (finitePlaceBelow_eq_rationalPrimePlace K q W hOver)]
  let := finitePlaceMulAction ℚ K
  apply le_antisymm ?_ bot_le
  intro σ hσ
  have hFix : finitePlaceEquiv ℚ K σ W = W := hσ
  have hIdeal := congrArg HeightOneSpectrum.asIdeal hFix
  rw [finitePlaceEquiv_asIdeal] at hIdeal
  have hmem : σ ∈ decompositionGroup W.asIdeal Gal(K/ℚ) := hIdeal
  simpa only [hBot] using hmem

/-- There is a completely split rational prime outside every finite set. -/
theorem exists_completelySplitPrime_not_mem
    (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (bad : Finset ℕ) :
    ∃ q : Nat.Primes, q.val ∉ bad ∧
      FinitePlaceSplitsCompletely (K := ℚ) (L := K)
        ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm q) := by
  obtain ⟨q, hq, hqBad, W, hOver, hf, hU⟩ :=
    exists_unramified_degreeOnePrime_not_mem K bad
  exact ⟨⟨q, hq⟩, hqBad,
    finitePlaceSplitsCompletely_of_unramified_degree_one K ⟨q, hq⟩ W hOver hf hU⟩

end AlgebraicNumberTheory.PrimeSelection

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.NumberField.CompletelySplitPrimesModFour
section















/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/












set_option autoImplicit false

open scoped NumberField
open NumberField IsDedekindDomain

namespace AlgebraicNumberTheory.PrimeSelection

/-- At an odd degree-one prime in a field containing i, reduction of i
makes -1 a square in the prime field, forcing q ≡ 1 mod 4. -/
theorem modFour_eq_one_of_degreeOnePrime_sq_neg_one
    (K : Type*) [Field K] [NumberField K]
    (q : ℕ) [Fact q.Prime] (hqTwo : q ≠ 2)
    (W : HeightOneSpectrum (𝓞 K))
    (hOver : W.asIdeal.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)))
    (hf : W.asIdeal.inertiaDeg ℤ = 1)
    (j : 𝓞 K) (hj : j ^ 2 = -1) : q % 4 = 1 := by
  let p : Ideal ℤ := Ideal.span ({(q : ℤ)} : Set ℤ)
  have : W.asIdeal.LiesOver p := hOver
  have : p.IsMaximal := Int.ideal_span_isMaximal_of_prime q
  let : Field (ℤ ⧸ p) := Ideal.Quotient.field p
  let : Field ((𝓞 K) ⧸ W.asIdeal) := Ideal.Quotient.field W.asIdeal
  have hRank : Module.finrank (ℤ ⧸ p) ((𝓞 K) ⧸ W.asIdeal) = 1 :=
    (Ideal.inertiaDeg_eq_of_isMaximal p W.asIdeal).symm.trans hf
  have hSurj : Function.Surjective
      (algebraMap (ℤ ⧸ p) ((𝓞 K) ⧸ W.asIdeal)) :=
    (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hRank).2
  obtain ⟨a, ha⟩ := hSurj (Ideal.Quotient.mk W.asIdeal j)
  have haSq : a ^ 2 = -1 := by
    apply (algebraMap (ℤ ⧸ p) ((𝓞 K) ⧸ W.asIdeal)).injective
    rw [map_pow, ha, ← map_pow, hj, map_neg, map_one, map_neg, map_one]
  have hRoot : ((Int.quotientSpanNatEquivZMod q) a) ^ 2 = (-1 : ZMod q) := by
    rw [← map_pow, haSq, map_neg, map_one]
  have hNeThree : q % 4 ≠ 3 := ZMod.mod_four_ne_three_of_sq_eq_neg_one hRoot
  have hOdd : q % 2 = 1 := Nat.odd_iff.mp ((Fact.out : q.Prime).odd_of_ne_two hqTwo)
  exact (Nat.odd_mod_four_iff.mp hOdd).resolve_right hNeThree

/-- Prime selection with complete splitting, the congruence q ≡ 1 mod 4,
and avoidance of an arbitrary finite set. The proof applies the elementary
polynomial prime-divisor argument to K(i), then contracts its degree-one
unramified prime to K. -/
theorem exists_completelySplitPrime_modFour_one_not_mem
    (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (bad : Finset ℕ) :
    ∃ q : Nat.Primes, q.val ∉ bad ∧ q.val % 4 = 1 ∧
      FinitePlaceSplitsCompletely (K := ℚ) (L := K)
        ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm q) := by
  classical
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq
    (-1 : AlgebraicClosure K) (by decide : 0 < 2)
  have haInt : IsIntegral K a := IsIntegral.of_pow (by decide : 0 < 2) (by
    rw [ha]
    exact isIntegral_one.neg)
  let L := IntermediateField.adjoin K ({a} : Set (AlgebraicClosure K))
  have : FiniteDimensional K L := IntermediateField.adjoin.finiteDimensional haInt
  have : NumberField L := NumberField.of_module_finite K L
  let j : L := ⟨a, IntermediateField.mem_adjoin_simple_self K a⟩
  have hj : j ^ 2 = -1 := Subtype.ext ha
  have hjInt : IsIntegral ℤ j := IsIntegral.of_pow (by decide : 0 < 2) (by
    rw [hj]
    exact isIntegral_one.neg)
  let jO : 𝓞 L := ⟨j, hjInt⟩
  have hjO : jO ^ 2 = -1 := NumberField.RingOfIntegers.ext hj
  obtain ⟨q, hq, hqBad, W, hOver, hf, hU⟩ :=
    exists_unramified_degreeOnePrime_not_mem L (insert 2 bad)
  have : Fact q.Prime := ⟨hq⟩
  have hqTwo : q ≠ 2 := fun h => hqBad (h ▸ Finset.mem_insert_self _ _)
  have hqFour : q % 4 = 1 :=
    modFour_eq_one_of_degreeOnePrime_sq_neg_one L q hqTwo W hOver hf jO hjO
  let V : HeightOneSpectrum (𝓞 K) := finitePlaceBelow (K := K) W
  have : W.asIdeal.LiesOver V.asIdeal := ⟨rfl⟩
  have : W.asIdeal.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) := hOver
  have hVOver : V.asIdeal.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) :=
    Ideal.LiesOver.tower_bot W.asIdeal V.asIdeal (Ideal.span ({(q : ℤ)} : Set ℤ))
  have hVf : V.asIdeal.inertiaDeg ℤ = 1 := by
    apply Nat.dvd_one.mp
    rw [← hf]
    exact Ideal.inertiaDeg_below_dvd (R := ℤ) V.asIdeal W.asIdeal
  have : Algebra.IsUnramifiedAt ℤ W.asIdeal := hU
  have hVU : Algebra.IsUnramifiedAt ℤ V.asIdeal :=
    Algebra.IsUnramifiedAt.of_liesOver ℤ V.asIdeal W.asIdeal
  exact ⟨⟨q, hq⟩, (fun h => hqBad (Finset.mem_insert_of_mem h)), hqFour,
    finitePlaceSplitsCompletely_of_unramified_degree_one K ⟨q, hq⟩ V hVOver hVf hVU⟩

end AlgebraicNumberTheory.PrimeSelection

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.NumberField.CompletelySplitFinset
section












/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/









set_option autoImplicit false

/-!
# A finite set of primes witnessing complete splitting

The Galois orbit of the centre of one actual extended finite place is free
when the rational prime splits completely. Its prime ideals form a finite
set of cardinality equal to the number-field degree.
-/

open scoped NumberField
open NumberField IsDedekindDomain

namespace AlgebraicNumberTheory.PrimeSelection

/-- A completely split rational prime gives exactly a field-degree-sized
finite set of distinct maximal ideals containing that rational prime. -/
theorem exists_finset_maximalIdeals_of_finitePlaceSplitsCompletely
    (F : Type) [Field F] [NumberField F] [IsGalois ℚ F]
    (q : Nat.Primes)
    (hsplit : FinitePlaceSplitsCompletely (K := ℚ) (L := F)
      ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm q)) :
    ∃ factors : Finset (Ideal (𝓞 F)),
      factors.card = Module.finrank ℚ F ∧
        ∀ P ∈ factors, P.IsMaximal ∧ (q.val : 𝓞 F) ∈ P := by
  classical
  let v : HeightOneSpectrum (𝓞 ℚ) :=
    (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm q
  let w := chosenFinitePlaceExtension (L := F) v
  let W : HeightOneSpectrum (𝓞 F) :=
    finitePlaceExtensionCentre (K := ℚ) (L := F) v w
  let := finitePlaceMulAction ℚ F
  have hStab : MulAction.stabilizer (F ≃ₐ[ℚ] F) W = ⊥ :=
    (finitePlaceSplitsCompletely_iff_centre_stabilizer_eq_bot
      (K := ℚ) (L := F) v w).mp hsplit
  have hOrbit : Function.Injective (fun σ : F ≃ₐ[ℚ] F =>
      finitePlaceEquiv ℚ F σ W) := by
    intro σ τ h
    change finitePlaceEquiv ℚ F σ W = finitePlaceEquiv ℚ F τ W at h
    have hFix : σ⁻¹ * τ ∈ MulAction.stabilizer (F ≃ₐ[ℚ] F) W := by
      change finitePlaceEquiv ℚ F (σ⁻¹ * τ) W = W
      rw [finitePlaceEquiv_mul, h.symm, ← finitePlaceEquiv_mul]
      simp
    have hOne : σ⁻¹ * τ = 1 := by
      simpa only [hStab, Subgroup.mem_bot] using hFix
    exact inv_mul_eq_one.mp hOne
  have hIdealOrbit : Function.Injective (fun σ : F ≃ₐ[ℚ] F =>
      (finitePlaceEquiv ℚ F σ W).asIdeal) := by
    intro σ τ h
    exact hOrbit (HeightOneSpectrum.ext h)
  have hBelow : finitePlaceBelow (K := ℚ) W = v :=
    finitePlaceBelow_finitePlaceExtensionCentre v w
  have hBase : (q.val : 𝓞 ℚ) ∈ v.asIdeal := by
    rw [rationalPrimePlace_asIdeal q]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hUnder : (q.val : 𝓞 ℚ) ∈
      (finitePlaceBelow (K := ℚ) W).asIdeal := by
    simpa only [hBelow] using hBase
  have hWq : (q.val : 𝓞 F) ∈ W.asIdeal := by
    change algebraMap (𝓞 ℚ) (𝓞 F) (q.val : 𝓞 ℚ) ∈ W.asIdeal at hUnder
    simpa only [map_natCast] using hUnder
  let : Fintype (F ≃ₐ[ℚ] F) := Fintype.ofFinite _
  refine ⟨Finset.univ.image (fun σ : F ≃ₐ[ℚ] F =>
    (finitePlaceEquiv ℚ F σ W).asIdeal), ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hIdealOrbit, Finset.card_univ,
      Fintype.card_eq_nat_card, IsGalois.card_aut_eq_finrank ℚ F]
  · intro P hP
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hP
    refine ⟨(finitePlaceEquiv ℚ F σ W).isMaximal, ?_⟩
    rw [finitePlaceEquiv_asIdeal]
    simpa only [map_natCast] using
      Ideal.mem_map_of_mem
        (NumberField.RingOfIntegers.mapAlgEquiv σ).toRingEquiv hWq

end AlgebraicNumberTheory.PrimeSelection

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.PowerResidueSymbols.FiniteField
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Power-residue symbols over finite fields

For a finite field `k` of cardinality `q` and `n ∣ q - 1`, the tame
power-residue symbol is

`u ↦ u ^ ((q - 1) / n)`.

Its kernel is exactly the subgroup of `n`-th powers.
-/

namespace AlgebraicNumberTheory
namespace PowerResidueSymbols

variable (k : Type*) [Field k] [Fintype k]

/-- The finite-field `n`-th power-residue symbol. -/
def finiteFieldPowerResidueSymbol
    (n : ℕ+) (hn : (n : ℕ) ∣ Fintype.card k - 1) :
    kˣ →* rootsOfUnity (n : ℕ) k where
  toFun u :=
    ⟨u ^ ((Fintype.card k - 1) / (n : ℕ)), by
      change (u ^ ((Fintype.card k - 1) / (n : ℕ))) ^ (n : ℕ) = 1
      rw [← pow_mul, Nat.div_mul_cancel hn]
      apply Units.ext
      exact FiniteField.pow_card_sub_one_eq_one
        (u : k) (Units.ne_zero u)⟩
  map_one' := by
    apply Subtype.ext
    simp
  map_mul' u v := by
    apply Subtype.ext
    simp [mul_pow]

@[simp]
theorem finiteFieldPowerResidueSymbol_apply
    (n : ℕ+) (hn : (n : ℕ) ∣ Fintype.card k - 1) (u : kˣ) :
    ((finiteFieldPowerResidueSymbol k n hn u :
        rootsOfUnity (n : ℕ) k) : kˣ) =
      u ^ ((Fintype.card k - 1) / (n : ℕ)) :=
  rfl

/-- The finite-field symbol is trivial exactly on `n`-th powers. -/
theorem finiteFieldPowerResidueSymbol_eq_one_iff
    (n : ℕ+) (hn : (n : ℕ) ∣ Fintype.card k - 1) (u : kˣ) :
    finiteFieldPowerResidueSymbol k n hn u = 1 ↔
      ∃ v : kˣ, v ^ (n : ℕ) = u := by
  classical
  let m := (Fintype.card k - 1) / (n : ℕ)
  let powerN : kˣ →* kˣ := powMonoidHom (n : ℕ)
  let powerM : kˣ →* kˣ := powMonoidHom m
  have hRange_le_ker : powerN.range ≤ powerM.ker := by
    rintro _ ⟨v, rfl⟩
    rw [MonoidHom.mem_ker]
    change (v ^ (n : ℕ)) ^ m = 1
    rw [← pow_mul]
    have hnm : (n : ℕ) * m = Fintype.card k - 1 := by
      rw [Nat.mul_comm]
      exact Nat.div_mul_cancel hn
    rw [hnm]
    apply Units.ext
    exact FiniteField.pow_card_sub_one_eq_one
      (v : k) (Units.ne_zero v)
  have hCard : Nat.card powerM.ker ≤ Nat.card powerN.range := by
    have hm : m ∣ Fintype.card k - 1 :=
      Nat.div_dvd_of_dvd hn
    have hUnitsCard : Nat.card kˣ = Fintype.card k - 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_units]
    dsimp only [powerM, powerN]
    rw [IsCyclic.card_powMonoidHom_ker,
      IsCyclic.card_powMonoidHom_range, hUnitsCard,
      Nat.gcd_eq_right hm, Nat.gcd_eq_right hn]
  have hRange_eq_ker : powerN.range = powerM.ker :=
    Subgroup.eq_of_le_of_card_ge hRange_le_ker hCard
  constructor
  · intro hsymbol
    have huPow : u ^ m = 1 := by
      have hval := congrArg
        (fun z : rootsOfUnity (n : ℕ) k => (z : kˣ)) hsymbol
      change
        u ^ ((Fintype.card k - 1) / (n : ℕ)) = (1 : kˣ) at hval
      simpa only [m] using hval
    have huKer : u ∈ powerM.ker := by
      rw [MonoidHom.mem_ker]
      exact huPow
    have huRange : u ∈ powerN.range := by
      rw [hRange_eq_ker]
      exact huKer
    rcases huRange with ⟨v, hv⟩
    exact ⟨v, hv⟩
  · rintro ⟨v, hv⟩
    have huRange : u ∈ powerN.range := ⟨v, hv⟩
    have huKer : u ∈ powerM.ker := by
      rw [← hRange_eq_ker]
      exact huRange
    apply Subtype.ext
    change u ^ m = 1
    simpa only [powerM, powMonoidHom_apply] using
      (MonoidHom.mem_ker.mp huKer)

end PowerResidueSymbols
end AlgebraicNumberTheory

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.PowerResidueSymbols.Ideal
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Power-residue symbols at prime ideals and integral ideals

Let `K` contain the `n`-th roots of unity and let `P` be a prime ideal
whose absolute norm is coprime to `n`.  Reduction identifies
`μₙ(𝓞 K)` with `μₙ(𝓞 K / P)`.  Pulling the finite-field symbol back along
this identification gives `(a/P)`.

For a nonzero integral ideal `I`, `(a/I)` is the finite product of
`(a/P)` raised to the multiplicity of `P` in `I`.
-/

open scoped NumberField Classical BigOperators
open NumberField IsDedekindDomain

noncomputable section

namespace AlgebraicNumberTheory
namespace PowerResidueSymbols

attribute [local instance] Ideal.Quotient.field

variable (K : Type*) [Field K] [NumberField K]

noncomputable local instance primeIdealResidueFintype
    (P : HeightOneSpectrum (𝓞 K)) :
    Fintype (𝓞 K ⧸ P.asIdeal) :=
  Fintype.ofFinite _

/-- Reduction of `n`-th roots of unity modulo an integral prime ideal. -/
def rootsOfUnityReduction
    (P : HeightOneSpectrum (𝓞 K)) (n : ℕ) :
    rootsOfUnity n (𝓞 K) →*
      rootsOfUnity n (𝓞 K ⧸ P.asIdeal) where
  toFun z :=
    ⟨Ideal.rootsOfUnityMapQuot P.asIdeal n z, by
      change Ideal.rootsOfUnityMapQuot P.asIdeal n (z ^ n) = 1
      rw [show z ^ n = 1 by exact Subtype.ext z.2, map_one]⟩
  map_one' := by
    apply Subtype.ext
    exact map_one (Ideal.rootsOfUnityMapQuot P.asIdeal n)
  map_mul' z w := by
    apply Subtype.ext
    exact map_mul (Ideal.rootsOfUnityMapQuot P.asIdeal n) z w

/-- Reduction on `μₙ` is injective away from `n`. -/
theorem rootsOfUnityReduction_injective
    (P : HeightOneSpectrum (𝓞 K)) (n : ℕ+)
    (hcoprime : (Ideal.absNorm P.asIdeal).Coprime (n : ℕ)) :
    Function.Injective (rootsOfUnityReduction K P (n : ℕ)) := by
  let : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  intro z w hzw
  exact
    Ideal.rootsOfUnityMapQuot_injective
      (I := P.asIdeal) (n : ℕ)
      (Ideal.absNorm_eq_one_iff.not.mpr P.isPrime.ne_top)
      hcoprime
      (congrArg Subtype.val hzw)

/-- If `K` contains `μₙ`, then `n` divides `N(P)-1` at every prime
`P ∤ n`. -/
theorem dvd_absNorm_sub_one_of_primitiveRoots
    (P : HeightOneSpectrum (𝓞 K)) (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (hcoprime : (Ideal.absNorm P.asIdeal).Coprime (n : ℕ)) :
    (n : ℕ) ∣ Ideal.absNorm P.asIdeal - 1 := by
  let : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  obtain ⟨zeta, hzeta⟩ := hmu
  have hzetaK : IsPrimitiveRoot zeta (n : ℕ) :=
    (mem_primitiveRoots n.pos).1 hzeta
  have hcard :
      Nat.card (rootsOfUnity (n : ℕ) (𝓞 K)) = (n : ℕ) :=
    hzetaK.toInteger_isPrimitiveRoot.card_rootsOfUnity
  have hinjective :
      Function.Injective
        (Ideal.rootsOfUnityMapQuot P.asIdeal (n : ℕ)) :=
    Ideal.rootsOfUnityMapQuot_injective
      (I := P.asIdeal) (n : ℕ)
      (Ideal.absNorm_eq_one_iff.not.mpr P.isPrime.ne_top)
      hcoprime
  have hdvd :=
    Subgroup.card_dvd_of_injective
      (Ideal.rootsOfUnityMapQuot P.asIdeal (n : ℕ)) hinjective
  rw [hcard, Nat.card_units] at hdvd
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  exact hdvd

/-- Away from `n`, reduction identifies the global integral `n`-th roots
of unity with the residue-field `n`-th roots of unity. -/
noncomputable def rootsOfUnityReductionEquiv
    (P : HeightOneSpectrum (𝓞 K)) (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (hcoprime : (Ideal.absNorm P.asIdeal).Coprime (n : ℕ)) :
    rootsOfUnity (n : ℕ) (𝓞 K) ≃*
      rootsOfUnity (n : ℕ) (𝓞 K ⧸ P.asIdeal) := by
  let : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  letI : Fintype (rootsOfUnity (n : ℕ) (𝓞 K)) :=
    Fintype.ofFinite _
  let f := rootsOfUnityReduction K P (n : ℕ)
  have hinjective : Function.Injective f :=
    rootsOfUnityReduction_injective K P n hcoprime
  let zeta := Classical.choose hmu
  have hzeta := Classical.choose_spec hmu
  have hzetaK : IsPrimitiveRoot zeta (n : ℕ) :=
    (mem_primitiveRoots n.pos).1 hzeta
  have hsource :
      Fintype.card (rootsOfUnity (n : ℕ) (𝓞 K)) = (n : ℕ) := by
    rw [← Nat.card_eq_fintype_card]
    exact hzetaK.toInteger_isPrimitiveRoot.card_rootsOfUnity
  have htarget_le :
      Fintype.card (rootsOfUnity (n : ℕ) (𝓞 K ⧸ P.asIdeal)) ≤
        (n : ℕ) := by
    rw [← Nat.card_eq_fintype_card]
    exact card_rootsOfUnity (𝓞 K ⧸ P.asIdeal) (n : ℕ)
  have hsource_le_target :
      Fintype.card (rootsOfUnity (n : ℕ) (𝓞 K)) ≤
        Fintype.card (rootsOfUnity (n : ℕ) (𝓞 K ⧸ P.asIdeal)) :=
    Fintype.card_le_of_injective f hinjective
  have htarget :
      Fintype.card (rootsOfUnity (n : ℕ) (𝓞 K ⧸ P.asIdeal)) =
        (n : ℕ) :=
    Nat.le_antisymm htarget_le (by simpa [hsource] using hsource_le_target)
  exact MulEquiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).2
      ⟨hinjective, hsource.trans htarget.symm⟩)

/-- The reduction equivalence acts by the canonical reduction homomorphism. -/
@[simp]
theorem rootsOfUnityReductionEquiv_apply
    (P : HeightOneSpectrum (𝓞 K)) (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (hcoprime : (Ideal.absNorm P.asIdeal).Coprime (n : ℕ))
    (zeta : rootsOfUnity (n : ℕ) (𝓞 K)) :
    rootsOfUnityReductionEquiv K P n hmu hcoprime zeta =
      rootsOfUnityReduction K P (n : ℕ) zeta :=
  rfl

/-- The cardinality of the residue field is the absolute norm of the
prime ideal. -/
theorem card_primeIdealResidueField
    (P : HeightOneSpectrum (𝓞 K)) :
    Fintype.card (𝓞 K ⧸ P.asIdeal) = Ideal.absNorm P.asIdeal := by
  rw [← Nat.card_eq_fintype_card, Ideal.absNorm_apply,
    Submodule.cardQuot_apply]

/-- An algebraic integer prime to `P`, regarded as a unit of the residue
field. -/
def primeIdealResidueUnit
    (P : HeightOneSpectrum (𝓞 K))
    (a : 𝓞 K) (ha : a ∉ P.asIdeal) :
    (𝓞 K ⧸ P.asIdeal)ˣ :=
  Units.mk0 (Ideal.Quotient.mk P.asIdeal a)
    (by
      rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem]
      exact ha)

@[simp]
theorem primeIdealResidueUnit_mul
    (P : HeightOneSpectrum (𝓞 K))
    (a b : 𝓞 K) (ha : a ∉ P.asIdeal) (hb : b ∉ P.asIdeal)
    (hab : a * b ∉ P.asIdeal) :
    primeIdealResidueUnit K P (a * b) hab =
      primeIdealResidueUnit K P a ha *
        primeIdealResidueUnit K P b hb := by
  apply Units.ext
  rfl

/-- The `n`-th power-residue symbol `(a/P)`, valued in the common group
`μₙ(𝓞 K)`. -/
noncomputable def primeIdealPowerResidueSymbol
    (P : HeightOneSpectrum (𝓞 K)) (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (hcoprime : (Ideal.absNorm P.asIdeal).Coprime (n : ℕ))
    (a : 𝓞 K) (ha : a ∉ P.asIdeal) :
    rootsOfUnity (n : ℕ) (𝓞 K) :=
  let hn : (n : ℕ) ∣ Fintype.card (𝓞 K ⧸ P.asIdeal) - 1 := by
    rw [card_primeIdealResidueField K P]
    exact dvd_absNorm_sub_one_of_primitiveRoots K P n hmu hcoprime
  (rootsOfUnityReductionEquiv K P n hmu hcoprime).symm
    (finiteFieldPowerResidueSymbol
      (𝓞 K ⧸ P.asIdeal) n hn
      (primeIdealResidueUnit K P a ha))

/-- Reduction sends `(a/P)` to the finite-field formula
`a^((N(P)-1)/n)`. -/
theorem rootsOfUnityReductionEquiv_primeIdealPowerResidueSymbol
    (P : HeightOneSpectrum (𝓞 K)) (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (hcoprime : (Ideal.absNorm P.asIdeal).Coprime (n : ℕ))
    (a : 𝓞 K) (ha : a ∉ P.asIdeal) :
    let hn : (n : ℕ) ∣ Fintype.card (𝓞 K ⧸ P.asIdeal) - 1 := by
      rw [card_primeIdealResidueField K P]
      exact dvd_absNorm_sub_one_of_primitiveRoots K P n hmu hcoprime
    rootsOfUnityReductionEquiv K P n hmu hcoprime
        (primeIdealPowerResidueSymbol K P n hmu hcoprime a ha) =
      finiteFieldPowerResidueSymbol
        (𝓞 K ⧸ P.asIdeal) n hn
        (primeIdealResidueUnit K P a ha) := by
  dsimp only [primeIdealPowerResidueSymbol]
  exact (rootsOfUnityReductionEquiv K P n hmu hcoprime).apply_symm_apply _

/-- The prime-ideal symbol is one exactly when `a` is an `n`-th power
modulo `P`. -/
theorem primeIdealPowerResidueSymbol_eq_one_iff
    (P : HeightOneSpectrum (𝓞 K)) (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (hcoprime : (Ideal.absNorm P.asIdeal).Coprime (n : ℕ))
    (a : 𝓞 K) (ha : a ∉ P.asIdeal) :
    primeIdealPowerResidueSymbol K P n hmu hcoprime a ha = 1 ↔
      ∃ u : (𝓞 K ⧸ P.asIdeal)ˣ,
        u ^ (n : ℕ) = primeIdealResidueUnit K P a ha := by
  let hn : (n : ℕ) ∣ Fintype.card (𝓞 K ⧸ P.asIdeal) - 1 := by
    rw [card_primeIdealResidueField K P]
    exact dvd_absNorm_sub_one_of_primitiveRoots K P n hmu hcoprime
  constructor
  · intro h
    have hred := congrArg
      (rootsOfUnityReductionEquiv K P n hmu hcoprime) h
    rw [rootsOfUnityReductionEquiv_primeIdealPowerResidueSymbol,
      map_one] at hred
    exact
      (finiteFieldPowerResidueSymbol_eq_one_iff
        (𝓞 K ⧸ P.asIdeal) n hn
        (primeIdealResidueUnit K P a ha)).1 hred
  · intro h
    apply (rootsOfUnityReductionEquiv K P n hmu hcoprime).injective
    rw [rootsOfUnityReductionEquiv_primeIdealPowerResidueSymbol, map_one]
    exact
      (finiteFieldPowerResidueSymbol_eq_one_iff
        (𝓞 K ⧸ P.asIdeal) n hn
        (primeIdealResidueUnit K P a ha)).2 h

/-- Multiplicativity of `(a/P)` in the numerator. -/
theorem primeIdealPowerResidueSymbol_mul
    (P : HeightOneSpectrum (𝓞 K)) (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (hcoprime : (Ideal.absNorm P.asIdeal).Coprime (n : ℕ))
    (a b : 𝓞 K) (ha : a ∉ P.asIdeal) (hb : b ∉ P.asIdeal) :
    primeIdealPowerResidueSymbol K P n hmu hcoprime (a * b)
        (by
          intro hab
          exact (P.isPrime.mem_or_mem hab).elim ha hb) =
      primeIdealPowerResidueSymbol K P n hmu hcoprime a ha *
        primeIdealPowerResidueSymbol K P n hmu hcoprime b hb := by
  let hab : a * b ∉ P.asIdeal := by
    intro h
    exact (P.isPrime.mem_or_mem h).elim ha hb
  let hn : (n : ℕ) ∣ Fintype.card (𝓞 K ⧸ P.asIdeal) - 1 := by
    rw [card_primeIdealResidueField K P]
    exact dvd_absNorm_sub_one_of_primitiveRoots K P n hmu hcoprime
  apply (rootsOfUnityReductionEquiv K P n hmu hcoprime).injective
  rw [map_mul]
  rw [rootsOfUnityReductionEquiv_primeIdealPowerResidueSymbol,
    rootsOfUnityReductionEquiv_primeIdealPowerResidueSymbol,
    rootsOfUnityReductionEquiv_primeIdealPowerResidueSymbol]
  rw [primeIdealResidueUnit_mul K P a b ha hb hab, map_mul]

/-- Multiplicity of `P` in the prime factorization of a nonzero integral
ideal. -/
def idealPrimeMultiplicity
    (P : HeightOneSpectrum (𝓞 K)) (I : Ideal (𝓞 K)) : ℕ :=
  (Associates.mk P.asIdeal).count (Associates.mk I).factors

/-- Prime-ideal multiplicities add under multiplication of nonzero
integral ideals. -/
theorem idealPrimeMultiplicity_mul
    (P : HeightOneSpectrum (𝓞 K))
    (I J : Ideal (𝓞 K)) (hI : I ≠ 0) (hJ : J ≠ 0) :
    idealPrimeMultiplicity K P (I * J) =
      idealPrimeMultiplicity K P I +
        idealPrimeMultiplicity K P J := by
  unfold idealPrimeMultiplicity
  rw [← Associates.mk_mul_mk]
  exact
    Associates.count_mul
      (Associates.mk_ne_zero.mpr hI)
      (Associates.mk_ne_zero.mpr hJ)
      P.associates_irreducible

/-- A prime not dividing a nonzero ideal has multiplicity zero in its
factorization. -/
theorem idealPrimeMultiplicity_eq_zero_of_not_dvd
    (P : HeightOneSpectrum (𝓞 K))
    (I : Ideal (𝓞 K)) (hI : I ≠ 0)
    (hP : ¬ P.asIdeal ∣ I) :
    idealPrimeMultiplicity K P I = 0 := by
  by_contra hne
  exact hP
    ((Associates.count_ne_zero_iff_dvd hI P.irreducible).mp hne)

/-- The finite set of height-one primes dividing a nonzero denominator ideal.

Naming this set keeps every finite-product presentation on the same subtype,
instead of asking typeclass inference to reconstruct definitionally equal
subtypes from separate predicate expressions. -/
def idealPrimeDivisors (I : Ideal (𝓞 K)) :
    Set (HeightOneSpectrum (𝓞 K)) :=
  {P | P.asIdeal ∣ I}

omit [NumberField K] in
/-- Membership in the named prime-divisor set is ordinary ideal divisibility. -/
@[simp]
theorem mem_idealPrimeDivisors
    (I : Ideal (𝓞 K)) (P : HeightOneSpectrum (𝓞 K)) :
    P ∈ idealPrimeDivisors K I ↔ P.asIdeal ∣ I :=
  Iff.rfl

/-- The prime divisors of a nonzero ideal form a finite set. -/
theorem idealPrimeDivisors_finite
    (I : Ideal (𝓞 K)) (hI : I ≠ 0) :
    (idealPrimeDivisors K I).Finite :=
  Ideal.finite_factors hI

/-- **Ideal power residue symbol.**  For `I = ∏ P ^ v_P(I)`, define

`(a/I) = ∏ (a/P) ^ v_P(I)`.

The hypotheses only concern the finitely many primes dividing `I`. -/
noncomputable def idealPowerResidueSymbol
    (I : Ideal (𝓞 K)) (hI : I ≠ 0)
    (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (a : 𝓞 K)
    (hcoprime :
      ∀ P : HeightOneSpectrum (𝓞 K),
        P.asIdeal ∣ I →
          (Ideal.absNorm P.asIdeal).Coprime (n : ℕ))
    (ha :
      ∀ P : HeightOneSpectrum (𝓞 K),
        P.asIdeal ∣ I → a ∉ P.asIdeal) :
    rootsOfUnity (n : ℕ) (𝓞 K) := by
  letI : Fintype
      (idealPrimeDivisors K I) :=
    (idealPrimeDivisors_finite K I hI).fintype
  exact
    ∏ P : idealPrimeDivisors K I,
      primeIdealPowerResidueSymbol K P.1 n hmu
          (hcoprime P.1 ((mem_idealPrimeDivisors K I P.1).mp P.2)) a
          (ha P.1 ((mem_idealPrimeDivisors K I P.1).mp P.2)) ^
        idealPrimeMultiplicity K P.1 I

/-- The prime-by-prime factor of the ideal power-residue symbol, extended
by `1` away from the prime divisors of the denominator. -/
noncomputable def idealPowerResidueFactor
    (I : Ideal (𝓞 K))
    (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (a : 𝓞 K)
    (hcoprime :
      ∀ P : HeightOneSpectrum (𝓞 K),
        P.asIdeal ∣ I →
          (Ideal.absNorm P.asIdeal).Coprime (n : ℕ))
    (ha :
      ∀ P : HeightOneSpectrum (𝓞 K),
        P.asIdeal ∣ I → a ∉ P.asIdeal)
    (P : HeightOneSpectrum (𝓞 K)) :
    rootsOfUnity (n : ℕ) (𝓞 K) :=
  if hP : P.asIdeal ∣ I then
    primeIdealPowerResidueSymbol K P n hmu
        (hcoprime P hP) a (ha P hP) ^
      idealPrimeMultiplicity K P I
  else
    1

/-- Only prime divisors of the denominator can contribute a nontrivial
factor. -/
theorem idealPowerResidueFactor_hasFiniteMulSupport
    (I : Ideal (𝓞 K)) (hI : I ≠ 0)
    (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (a : 𝓞 K)
    (hcoprime :
      ∀ P : HeightOneSpectrum (𝓞 K),
        P.asIdeal ∣ I →
          (Ideal.absNorm P.asIdeal).Coprime (n : ℕ))
    (ha :
      ∀ P : HeightOneSpectrum (𝓞 K),
        P.asIdeal ∣ I → a ∉ P.asIdeal) :
    Function.HasFiniteMulSupport
      (idealPowerResidueFactor K I n hmu a hcoprime ha) := by
  apply (Ideal.finite_factors hI).subset
  intro P hP
  by_contra hdiv
  have hnot : ¬ P.asIdeal ∣ I := by
    simpa using hdiv
  exact hP (by simp [idealPowerResidueFactor, hnot])

/-- Prime-by-prime multiplicativity in the denominator. -/
theorem idealPowerResidueFactor_mul
    (I J : Ideal (𝓞 K)) (hI : I ≠ 0) (hJ : J ≠ 0)
    (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (a : 𝓞 K)
    (hcoprime :
      ∀ P : HeightOneSpectrum (𝓞 K),
        P.asIdeal ∣ I ∨ P.asIdeal ∣ J →
          (Ideal.absNorm P.asIdeal).Coprime (n : ℕ))
    (ha :
      ∀ P : HeightOneSpectrum (𝓞 K),
        P.asIdeal ∣ I ∨ P.asIdeal ∣ J → a ∉ P.asIdeal)
    (P : HeightOneSpectrum (𝓞 K)) :
    let hcoprimeI :=
      fun P hP => hcoprime P (Or.inl hP)
    let hcoprimeJ :=
      fun P hP => hcoprime P (Or.inr hP)
    let hcoprimeIJ :=
      fun P hP => hcoprime P (P.prime.dvd_mul.mp hP)
    let haI :=
      fun P hP => ha P (Or.inl hP)
    let haJ :=
      fun P hP => ha P (Or.inr hP)
    let haIJ :=
      fun P hP => ha P (P.prime.dvd_mul.mp hP)
    idealPowerResidueFactor K (I * J) n hmu a
        hcoprimeIJ haIJ P =
      idealPowerResidueFactor K I n hmu a
          hcoprimeI haI P *
        idealPowerResidueFactor K J n hmu a
          hcoprimeJ haJ P := by
  dsimp only
  by_cases hPI : P.asIdeal ∣ I
  · have hPIJ : P.asIdeal ∣ I * J :=
      dvd_mul_of_dvd_left hPI J
    by_cases hPJ : P.asIdeal ∣ J
    · rw [idealPowerResidueFactor, dite_eq_left hPIJ,
        idealPowerResidueFactor, dite_eq_left hPI,
        idealPowerResidueFactor, dite_eq_left hPJ,
        idealPrimeMultiplicity_mul K P I J hI hJ,
        pow_add]
    · have hmJ :
          idealPrimeMultiplicity K P J = 0 :=
        idealPrimeMultiplicity_eq_zero_of_not_dvd
          K P J hJ hPJ
      rw [idealPowerResidueFactor, dite_eq_left hPIJ,
        idealPowerResidueFactor, dite_eq_left hPI,
        idealPowerResidueFactor, dite_eq_right hPJ,
        idealPrimeMultiplicity_mul K P I J hI hJ,
        hmJ, add_zero, mul_one]
  · by_cases hPJ : P.asIdeal ∣ J
    · have hPIJ : P.asIdeal ∣ I * J :=
        dvd_mul_of_dvd_right hPJ I
      have hmI :
          idealPrimeMultiplicity K P I = 0 :=
        idealPrimeMultiplicity_eq_zero_of_not_dvd
          K P I hI hPI
      rw [idealPowerResidueFactor, dite_eq_left hPIJ,
        idealPowerResidueFactor, dite_eq_right hPI,
        idealPowerResidueFactor, dite_eq_left hPJ,
        idealPrimeMultiplicity_mul K P I J hI hJ,
        hmI, zero_add, one_mul]
    · have hPIJ : ¬ P.asIdeal ∣ I * J := by
        intro h
        exact (P.prime.dvd_mul.mp h).elim hPI hPJ
      rw [idealPowerResidueFactor, dite_eq_right hPIJ,
        idealPowerResidueFactor, dite_eq_right hPI,
        idealPowerResidueFactor, dite_eq_right hPJ, one_mul]

/-- The subtype product defining the ideal symbol is equivalently the finite product
over all finite primes, with factor `1` away from the denominator. -/
theorem idealPowerResidueSymbol_eq_finprod
    (I : Ideal (𝓞 K)) (hI : I ≠ 0)
    (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (a : 𝓞 K)
    (hcoprime :
      ∀ P : HeightOneSpectrum (𝓞 K),
        P.asIdeal ∣ I →
          (Ideal.absNorm P.asIdeal).Coprime (n : ℕ))
    (ha :
      ∀ P : HeightOneSpectrum (𝓞 K),
        P.asIdeal ∣ I → a ∉ P.asIdeal) :
    idealPowerResidueSymbol K I hI n hmu a hcoprime ha =
      ∏ᶠ P : HeightOneSpectrum (𝓞 K),
        idealPowerResidueFactor K I n hmu a hcoprime ha P := by
  classical
  let : Fintype
      (idealPrimeDivisors K I) :=
    (idealPrimeDivisors_finite K I hI).fintype
  calc
    idealPowerResidueSymbol K I hI n hmu a hcoprime ha =
        ∏ P : idealPrimeDivisors K I,
          idealPowerResidueFactor K I n hmu a hcoprime ha P := by
            unfold idealPowerResidueSymbol
            apply Finset.prod_congr rfl
            intro P _
            have hP := (mem_idealPrimeDivisors K I P.1).mp P.2
            simp [idealPowerResidueFactor, hP]
    _ = ∏ᶠ P : idealPrimeDivisors K I,
          idealPowerResidueFactor K I n hmu a hcoprime ha P :=
      (finprod_eq_prod_of_fintype _).symm
    _ = ∏ᶠ (P : HeightOneSpectrum (𝓞 K))
          (_ : P.asIdeal ∣ I),
          idealPowerResidueFactor K I n hmu a hcoprime ha P :=
      finprod_subtype_eq_finprod_cond _
    _ = ∏ᶠ P : HeightOneSpectrum (𝓞 K),
          idealPowerResidueFactor K I n hmu a hcoprime ha P := by
      apply finprod_congr
      intro P
      by_cases hP : P.asIdeal ∣ I
      · simp [hP]
      · simp [idealPowerResidueFactor, hP]

/-- Multiplicativity of the ideal power residue symbol in the denominator ideal. -/
theorem idealPowerResidueSymbol_mul_denominator
    (I J : Ideal (𝓞 K)) (hI : I ≠ 0) (hJ : J ≠ 0)
    (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (a : 𝓞 K)
    (hcoprime :
      ∀ P : HeightOneSpectrum (𝓞 K),
        P.asIdeal ∣ I ∨ P.asIdeal ∣ J →
          (Ideal.absNorm P.asIdeal).Coprime (n : ℕ))
    (ha :
      ∀ P : HeightOneSpectrum (𝓞 K),
        P.asIdeal ∣ I ∨ P.asIdeal ∣ J → a ∉ P.asIdeal) :
    let hcoprimeI :=
      fun P hP => hcoprime P (Or.inl hP)
    let hcoprimeJ :=
      fun P hP => hcoprime P (Or.inr hP)
    let hcoprimeIJ :=
      fun P hP => hcoprime P (P.prime.dvd_mul.mp hP)
    let haI :=
      fun P hP => ha P (Or.inl hP)
    let haJ :=
      fun P hP => ha P (Or.inr hP)
    let haIJ :=
      fun P hP => ha P (P.prime.dvd_mul.mp hP)
    idealPowerResidueSymbol K (I * J) (mul_ne_zero hI hJ)
        n hmu a hcoprimeIJ haIJ =
      idealPowerResidueSymbol K I hI n hmu a hcoprimeI haI *
        idealPowerResidueSymbol K J hJ n hmu a hcoprimeJ haJ := by
  dsimp only
  rw [idealPowerResidueSymbol_eq_finprod,
    idealPowerResidueSymbol_eq_finprod,
    idealPowerResidueSymbol_eq_finprod]
  rw [← finprod_mul_distrib
    (idealPowerResidueFactor_hasFiniteMulSupport
      K I hI n hmu a _ _)
    (idealPowerResidueFactor_hasFiniteMulSupport
      K J hJ n hmu a _ _)]
  apply finprod_congr
  intro P
  exact idealPowerResidueFactor_mul
    K I J hI hJ n hmu a hcoprime ha P

/-- Unfolded finite-product form of the ideal power residue symbol. -/
theorem idealPowerResidueSymbol_eq_prod
    (I : Ideal (𝓞 K)) (hI : I ≠ 0)
    (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (a : 𝓞 K)
    (hcoprime :
      ∀ P : HeightOneSpectrum (𝓞 K),
        P.asIdeal ∣ I →
          (Ideal.absNorm P.asIdeal).Coprime (n : ℕ))
    (ha :
      ∀ P : HeightOneSpectrum (𝓞 K),
        P.asIdeal ∣ I → a ∉ P.asIdeal) :
    letI : Fintype
        (idealPrimeDivisors K I) :=
      (idealPrimeDivisors_finite K I hI).fintype
    idealPowerResidueSymbol K I hI n hmu a hcoprime ha =
      ∏ P : idealPrimeDivisors K I,
        primeIdealPowerResidueSymbol K P.1 n hmu
            (hcoprime P.1 ((mem_idealPrimeDivisors K I P.1).mp P.2)) a
            (ha P.1 ((mem_idealPrimeDivisors K I P.1).mp P.2)) ^
          idealPrimeMultiplicity K P.1 I :=
  rfl

/-- Multiplicativity of the ideal power residue symbol in the numerator. -/
theorem idealPowerResidueSymbol_mul
    (I : Ideal (𝓞 K)) (hI : I ≠ 0)
    (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (a b : 𝓞 K)
    (hcoprime :
      ∀ P : HeightOneSpectrum (𝓞 K),
        P.asIdeal ∣ I →
          (Ideal.absNorm P.asIdeal).Coprime (n : ℕ))
    (ha :
      ∀ P : HeightOneSpectrum (𝓞 K),
        P.asIdeal ∣ I → a ∉ P.asIdeal)
    (hb :
      ∀ P : HeightOneSpectrum (𝓞 K),
        P.asIdeal ∣ I → b ∉ P.asIdeal) :
    idealPowerResidueSymbol K I hI n hmu (a * b) hcoprime
        (fun P hP hab =>
          (P.isPrime.mem_or_mem hab).elim (ha P hP) (hb P hP)) =
      idealPowerResidueSymbol K I hI n hmu a hcoprime ha *
        idealPowerResidueSymbol K I hI n hmu b hcoprime hb := by
  classical
  let : Fintype
      (idealPrimeDivisors K I) :=
    (idealPrimeDivisors_finite K I hI).fintype
  unfold idealPowerResidueSymbol
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro P _
  rw [primeIdealPowerResidueSymbol_mul, mul_pow]

end PowerResidueSymbols
end AlgebraicNumberTheory

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.PowerResidueSymbols.All
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-! # Power residue symbols over finite fields and ideals -/

end
