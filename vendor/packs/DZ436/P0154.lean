-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0127
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Mathlib.SetTheory.Cardinal.Finite
public import DZ436.P0148
public import Mathlib.RingTheory.PowerSeries.Evaluation
public import DZ436.P0034
public import DZ436.P0036
public import DZ436.P0143
public import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
public import Mathlib.FieldTheory.SplittingField.Construction
public import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
public import Mathlib.RingTheory.PowerSeries.Ideal

@[expose] public section

-- Begin source: ClassFieldTheory.LubinTate.EqualCharacteristic.Existence.LaurentLocalField
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# The local-field structure on a finite-coefficient Laurent field

For a finite field `k`, the valuation ring in `k((T))` is the image of
`k[[T]]`.  With the coefficientwise product topology the latter is compact
by Tychonoff.  This file proves that its inclusion into the native Laurent
valuation topology is continuous, transfers compactness to the valuation
ring, and obtains local compactness of `k((T))`.  This supplies the genuine
`IsNonarchimedeanLocalField` input needed by the equal-characteristic
Lubin--Tate construction.
-/

noncomputable section


open Filter Set
open scoped PowerSeries LaurentSeries PowerSeries.WithPiTopology Topology Valued WithZero

namespace LubinTate
namespace EqualCharacteristic

open LocalFieldTheory.DiscreteValuationField

universe u v w

variable {k : Type u} [Field k]

/-- A valuation topology is the topology of its associated valuative
relation.  This is the universe-polymorphic form needed for the residue
field of a `LocalField`; the argument compares the two standard bases at
zero in both directions. -/
private theorem isValuativeTopology_of_valued_ofValuation'
    (L : Type u) (Γ : Type w) [Field L]
    [LinearOrderedCommGroupWithZero Γ] [MulArchimedean Γ]
    [Valued L Γ]
    [Valuation.IsNontrivial (Valued.v : Valuation L Γ)] :
    letI := ValuativeRel.ofValuation (Valued.v : Valuation L Γ)
    IsValuativeTopology L := by
  let vL : Valuation L Γ := Valued.v
  let : ValuativeRel L := ValuativeRel.ofValuation vL
  let : vL.Compatible := Valuation.Compatible.ofValuation vL
  let : ValuativeRel.IsNontrivial L :=
    (ValuativeRel.isNontrivial_iff_isNontrivial vL).2 inferInstance
  apply IsValuativeTopology.of_zero
  intro s
  rw [Valued.mem_nhds_zero]
  constructor
  · rintro ⟨δ, hδ⟩
    refine
      ⟨δ.mapEquiv
          (ValuativeRel.ValueGroupWithZero.orderMonoidIso vL).symm, ?_⟩
    intro z hz
    apply hδ
    exact
      (ValuativeRel.valuation_lt_symm_orderMonoidIso
        vL δ.1 z).1
        (by simpa using hz)
  · rintro ⟨γ, hγ⟩
    refine
      ⟨γ.mapEquiv
          (ValuativeRel.ValueGroupWithZero.orderMonoidIso vL), ?_⟩
    intro z hz
    apply hγ
    have hz' :
        vL.restrict z <
          (ValuativeRel.ValueGroupWithZero.orderMonoidIso vL)
            (γ : ValuativeRel.ValueGroupWithZero L) := by
      exact hz
    exact
      (ValuativeRel.restrict_lt_orderMonoidIso
        vL (γ : ValuativeRel.ValueGroupWithZero L) z).1 hz'

/-- The coefficientwise inclusion `k[[T]] → k((T))` is continuous when
`k` is discrete. -/
theorem continuous_laurentSeries_ofPowerSeries
    [TopologicalSpace k] [DiscreteTopology k] :
    Continuous (HahnSeries.ofPowerSeries ℤ k : k⟦X⟧ → k⸨X⸩) := by
  apply continuous_of_continuousAt_zero
    (HahnSeries.ofPowerSeries ℤ k).toAddMonoidHom
  unfold ContinuousAt
  simp only [map_zero]
  rw [(Valued.hasBasis_nhds_zero k⸨X⸩ ℤᵐ⁰).tendsto_right_iff]
  intro γ _
  let γ' : (ℤᵐ⁰)ˣ :=
    Units.map
      (MonoidWithZeroHom.ValueGroup₀.embedding
        (f := ((Valued.v : Valuation k⸨X⸩ ℤᵐ⁰) :
          k⸨X⸩ →*₀ ℤᵐ⁰))).toMonoidHom γ
  obtain ⟨N, hN⟩ := WithZero.exists_exp_neg_natCast_lt γ'.ne_zero
  let U : Set k⟦X⟧ :=
    ⋂ n ∈ Finset.range N, {f | PowerSeries.coeff n f = 0}
  have hU : U ∈ 𝓝 (0 : k⟦X⟧) := by
    dsimp [U]
    rw [Finset.iInter_mem_sets]
    intro n hn
    have hopen : IsOpen
        ((PowerSeries.coeff n : k⟦X⟧ → k) ⁻¹' ({0} : Set k)) :=
      (isOpen_discrete ({0} : Set k)).preimage
        (PowerSeries.WithPiTopology.continuous_coeff k n)
    exact hopen.mem_nhds (by simp)
  refine mem_of_superset hU ?_
  intro f hf
  have hcoeff : ∀ n : ℕ, n < N → PowerSeries.coeff n f = 0 := by
    intro n hn
    simp only [U, Set.mem_iInter, Set.mem_ofPred_eq] at hf
    exact hf n (Finset.mem_range.mpr hn)
  change (Valued.v : Valuation k⸨X⸩ ℤᵐ⁰).restrict
    ((f : k⟦X⟧) : k⸨X⸩) < γ.1
  rw [Valuation.restrict_lt_iff_lt_embedding]
  exact lt_of_le_of_lt
    ((LaurentSeries.intValuation_le_iff_coeff_lt_eq_zero k f).2 hcoeff)
    (by simpa [γ'] using hN)

/-- Power series as elements of the native Laurent valuation ring. -/
noncomputable def powerSeriesToLaurentInteger (k : Type u) [Field k] :
    k⟦X⟧ → Valued.integer k⸨X⸩ :=
  fun f => ⟨(f : k⸨X⸩),
    (LaurentSeries.val_le_one_iff_eq_coe k (f : k⸨X⸩)).2 ⟨f, rfl⟩⟩

/-- Embedding power series into the Laurent valuation ring is continuous. -/
theorem continuous_powerSeriesToLaurentInteger
    [TopologicalSpace k] [DiscreteTopology k] :
    Continuous (powerSeriesToLaurentInteger k) :=
  (continuous_laurentSeries_ofPowerSeries (k := k)).subtype_mk _

/-- Every integral Laurent series comes from a power series. -/
theorem powerSeriesToLaurentInteger_surjective :
    Function.Surjective (powerSeriesToLaurentInteger k) := by
  intro x
  obtain ⟨f, hf⟩ :=
    (LaurentSeries.val_le_one_iff_eq_coe k (x : k⸨X⸩)).1 x.property
  refine ⟨f, Subtype.ext ?_⟩
  exact hf

/-- The valuation ring of the native Laurent valuation is exactly the power
series ring.  This algebraic equivalence is also the source of its prime
element; compactness above only used its continuous underlying map. -/
noncomputable def powerSeriesEquivLaurentInteger
    (k : Type u) [Field k] :
    k⟦X⟧ ≃+* Valued.integer k⸨X⸩ where
  toFun := powerSeriesToLaurentInteger k
  invFun x := Classical.choose
    ((LaurentSeries.val_le_one_iff_eq_coe k (x : k⸨X⸩)).1 x.property)
  left_inv f := by
    exact (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := k))
      (Classical.choose_spec
        ((LaurentSeries.val_le_one_iff_eq_coe k
          ((powerSeriesToLaurentInteger k f :
            Valued.integer k⸨X⸩) : k⸨X⸩)).1
            (powerSeriesToLaurentInteger k f).property))
  right_inv x := by
    apply Subtype.ext
    exact Classical.choose_spec
      ((LaurentSeries.val_le_one_iff_eq_coe k (x : k⸨X⸩)).1 x.property)
  map_add' f g := by
    apply Subtype.ext
    exact map_add (HahnSeries.ofPowerSeries ℤ k) f g
  map_mul' f g := by
    apply Subtype.ext
    exact map_mul (HahnSeries.ofPowerSeries ℤ k) f g

/-- The power-series equivalence preserves the underlying Laurent series. -/
@[simp]
theorem powerSeriesEquivLaurentInteger_coe
    (f : k⟦X⟧) :
    ((powerSeriesEquivLaurentInteger k f :
      Valued.integer k⸨X⸩) : k⸨X⸩) = (f : k⸨X⸩) :=
  rfl

/-- The image of `X` is irreducible in the Laurent valuation ring. -/
theorem powerSeriesEquivLaurentInteger_X_irreducible :
    Irreducible
      (powerSeriesEquivLaurentInteger k (PowerSeries.X : k⟦X⟧)) :=
  PowerSeries.X_irreducible.map (powerSeriesEquivLaurentInteger k)

/-- The canonical integer ring attached to the valuative relation induced by
the Laurent valuation is the native valued-field integer ring. -/
noncomputable def laurentValuativeIntegerEquiv
    (k : Type u) [Field k] :
    letI : ValuativeRel k⸨X⸩ := ValuativeRel.ofValuation
      (Valued.v : Valuation k⸨X⸩ ℤᵐ⁰)
    (ValuativeRel.valuation k⸨X⸩).integer ≃+*
      Valued.integer k⸨X⸩ := by
  let L := k⸨X⸩
  let vL := (Valued.v : Valuation L ℤᵐ⁰)
  letI : ValuativeRel L := ValuativeRel.ofValuation vL
  letI : vL.Compatible := Valuation.Compatible.ofValuation vL
  let wL := ValuativeRel.valuation L
  exact
    { toFun := fun x => ⟨x, by
        have hxrel : (x : L) ≤ᵥ (1 : L) :=
          wL.vle_iff_le.mpr x.property
        show vL (x : L) ≤ 1
        simpa only [map_one] using vL.vle_iff_le.mp hxrel⟩
      invFun := fun x => ⟨x, by
        have hxv : vL (x : L) ≤ 1 := x.property
        have hxrel : (x : L) ≤ᵥ (1 : L) :=
          vL.vle_iff_le.mpr (by simpa only [map_one] using hxv)
        exact wL.vle_iff_le.mp hxrel⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl }

/-- Power series identify with the canonical integer ring of the valuative
relation generated by the native Laurent valuation. -/
noncomputable def powerSeriesEquivLaurentValuativeInteger
    (k : Type u) [Field k] :
    letI : ValuativeRel k⸨X⸩ := ValuativeRel.ofValuation
      (Valued.v : Valuation k⸨X⸩ ℤᵐ⁰)
    k⟦X⟧ ≃+* (ValuativeRel.valuation k⸨X⸩).integer := by
  letI : ValuativeRel k⸨X⸩ := ValuativeRel.ofValuation
    (Valued.v : Valuation k⸨X⸩ ℤᵐ⁰)
  exact (powerSeriesEquivLaurentInteger k).trans
    (laurentValuativeIntegerEquiv k).symm

/-- The image of `X` is irreducible in the valuative integer ring. -/
theorem powerSeriesEquivLaurentValuativeInteger_X_irreducible :
    letI : ValuativeRel k⸨X⸩ := ValuativeRel.ofValuation
      (Valued.v : Valuation k⸨X⸩ ℤᵐ⁰)
    Irreducible
      (powerSeriesEquivLaurentValuativeInteger k
        (PowerSeries.X : k⟦X⟧)) := by
  let : ValuativeRel k⸨X⸩ := ValuativeRel.ofValuation
    (Valued.v : Valuation k⸨X⸩ ℤᵐ⁰)
  exact PowerSeries.X_irreducible.map
    (powerSeriesEquivLaurentValuativeInteger k)

/-- The native valuation ring of a Laurent series field over a finite field
is compact. -/
theorem laurentSeriesIntegerCompactSpace
    (k : Type u) [Field k] [Finite k] :
    CompactSpace (Valued.integer k⸨X⸩) := by
  let : TopologicalSpace k := ⊥
  let : DiscreteTopology k := ⟨rfl⟩
  let : CompactSpace k := Finite.compactSpace
  let : CompactSpace k⟦X⟧ :=
    inferInstanceAs (CompactSpace ((Unit →₀ ℕ) → k))
  rw [← isCompact_univ_iff]
  have h := (isCompact_univ : IsCompact (Set.univ : Set k⟦X⟧)).image
    (continuous_powerSeriesToLaurentInteger (k := k))
  rw [Set.image_univ,
    Set.range_eq_univ.mpr (powerSeriesToLaurentInteger_surjective (k := k))] at h
  exact h

/-- A Laurent series field over a finite field is locally compact in its
native valuation topology. -/
theorem laurentSeriesLocallyCompactSpace
    (k : Type u) [Field k] [Finite k] :
    LocallyCompactSpace k⸨X⸩ := by
  let : CompactSpace (Valued.integer k⸨X⸩) :=
    laurentSeriesIntegerCompactSpace k
  have hcompact : IsCompact (X := k⸨X⸩) (Valued.integer k⸨X⸩) :=
    isCompact_iff_compactSpace.mpr inferInstance
  apply IsCompact.locallyCompactSpace_of_mem_nhds_of_addGroup hcompact
  rw [Valued.mem_nhds_zero]
  refine ⟨1, ?_⟩
  intro x hx
  change Valued.v x ≤ 1
  exact le_of_lt ((Valued.v :
    Valuation k⸨X⸩ ℤᵐ⁰).restrict_lt_one_iff.mp hx)

/-- The valuative relation used on the equal-characteristic Laurent field. -/
@[reducible] noncomputable def equalCharacteristicLaurentValuativeRel
    {K : Type u} [Field K] (F : LocalField.{u, v} K) :
    ValuativeRel F.residueField⸨X⸩ :=
  ValuativeRel.ofValuation
    (Valued.v : Valuation F.residueField⸨X⸩ ℤᵐ⁰)

/-- The genuine nonarchimedean local-field structure on the finite-residue
Laurent field used in the equal-characteristic Lubin--Tate construction. -/
theorem equalCharacteristicLaurentIsNonarchimedeanLocalField
    {K : Type u} [Field K] (F : LocalField.{u, v} K) :
    letI := equalCharacteristicLaurentValuativeRel F
    IsNonarchimedeanLocalField F.residueField⸨X⸩ := by
  let L := F.residueField⸨X⸩
  let vL := (Valued.v : Valuation L ℤᵐ⁰)
  let : ValuativeRel L := equalCharacteristicLaurentValuativeRel F
  let : vL.Compatible := Valuation.Compatible.ofValuation vL
  let x : L :=
    ((PowerSeries.X : F.residueField⟦X⟧) : F.residueField⸨X⸩)
  have hxv : vL x = WithZero.exp (-1 : ℤ) := by
    change (Valued.v : Valuation F.residueField⸨X⸩ ℤᵐ⁰)
      (((PowerSeries.X : F.residueField⟦X⟧) :
        F.residueField⸨X⸩)) = _
    simpa using LaurentSeries.valuation_X_pow F.residueField 1
  have hx0 : x ≠ 0 := by
    intro hx
    have : vL x = 0 := by rw [hx, map_zero]
    rw [hxv] at this
    exact WithZero.exp_ne_zero this
  have hxlt : vL x < 1 := by
    rw [hxv, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    omega
  let : vL.IsNontrivial :=
    (Valuation.isNontrivial_iff_exists_lt_one vL).2 ⟨x, hx0, hxlt⟩
  let : ValuativeRel.IsNontrivial L :=
    (ValuativeRel.isNontrivial_iff_isNontrivial vL).2 inferInstance
  let : IsValuativeTopology L :=
    isValuativeTopology_of_valued_ofValuation' L ℤᵐ⁰
  let : LocallyCompactSpace L :=
    laurentSeriesLocallyCompactSpace F.residueField
  exact
    { toIsValuativeTopology := inferInstance
      toLocallyCompactSpace := inferInstance
      toIsNontrivial := inferInstance }

end EqualCharacteristic
end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.EqualCharacteristic.Frobenius.CompletedUnramifiedField
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# The equal-characteristic completed-unramified construction: the completed maximal-unramified field in equal characteristic

For a finite field `k`, the equal-characteristic model of the completion of
the maximal unramified extension of `k((T))` is
`(AlgebraicClosure k)((T))`.  This file equips that field with the genuine
coefficientwise arithmetic Frobenius over `k((T))`.

This is the equal-characteristic specialization of the completed-unramified
source in the equal-characteristic completed-unramified construction.  In particular, the Frobenius below is an actual algebra
equivalence; it is not a theorem-shaped replacement for later theta
evaluation or norm-subgroup arguments.
-/

noncomputable section

open scoped LaurentSeries Polynomial PowerSeries PowerSeries.WithPiTopology
  Topology Valued WithZero

universe u v

namespace LubinTate
namespace EqualCharacteristic

variable (k : Type u) [Field k] [Finite k]

/-- The valuation balls in a valued integer ring, expressed as genuine
ideals, form its neighbourhood basis at zero. -/
theorem valuedInteger_hasBasis_ltIdeal
    {K : Type u} {Γ : Type v} [Field K]
    [LinearOrderedCommGroupWithZero Γ] [Valued K Γ] :
    (𝓝 (0 : Valued.integer K)).HasBasis
      (fun _ : (MonoidWithZeroHom.ValueGroup₀
        ((Valued.v : Valuation K Γ) : K →*₀ Γ))ˣ ↦ True)
      (fun γ ↦ (Valuation.ltIdeal (Valued.v : Valuation K Γ)
        (Units.map (MonoidWithZeroHom.ValueGroup₀.embedding
          (f := ((Valued.v : Valuation K Γ) : K →*₀ Γ))) γ) :
        Set (Valued.integer K))) := by
  rw [nhds_subtype]
  refine ((Valued.hasBasis_nhds_zero K Γ).comap
    ((↑) : Valued.integer K → K)).congr (fun _ ↦ Iff.rfl) ?_
  intro γ _
  ext x
  change (Valued.v : Valuation K Γ).restrict x < (γ.1 :
      MonoidWithZeroHom.ValueGroup₀
        ((Valued.v : Valuation K Γ) : K →*₀ Γ)) ↔
    (Valued.v : Valuation K Γ) (x : K) <
      ((Units.map (MonoidWithZeroHom.ValueGroup₀.embedding
        (f := ((Valued.v : Valuation K Γ) : K →*₀ Γ))) γ : Γˣ) : Γ)
  rw [Valuation.restrict_lt_iff_lt_embedding]
  simp

/-- The native topology on a valued integer ring is linear: its valuation
balls are ideals. -/
theorem valuedIntegerLinearTopology
    {K : Type u} {Γ : Type v} [Field K]
    [LinearOrderedCommGroupWithZero Γ] [Valued K Γ] :
    IsLinearTopology (Valued.integer K) (Valued.integer K) :=
  IsLinearTopology.mk_of_hasBasis (Valued.integer K)
    (valuedInteger_hasBasis_ltIdeal (K := K))

/-- A closed valued integer ring inherits completeness from its fraction
field. -/
theorem valuedIntegerCompleteSpace
    {K : Type u} {Γ : Type v} [Field K]
    [LinearOrderedCommGroupWithZero Γ] [Valued K Γ] [CompleteSpace K] :
    CompleteSpace (Valued.integer K) :=
  (Valued.isClosed_integer K).completeSpace_coe

/-- The induced uniformity on a valued integer ring is compatible with its
additive group. -/
theorem valuedIntegerIsUniformAddGroup
    {K : Type u} {Γ : Type v} [Field K]
    [LinearOrderedCommGroupWithZero Γ] [Valued K Γ] :
    IsUniformAddGroup (Valued.integer K) :=
  (Valued.integer K).toAddSubgroup.isUniformAddGroup

noncomputable local instance valuedIntegerLinearTopologyInstance
    {K : Type u} {Γ : Type v} [Field K]
    [LinearOrderedCommGroupWithZero Γ] [Valued K Γ] :
    IsLinearTopology (Valued.integer K) (Valued.integer K) :=
  valuedIntegerLinearTopology

noncomputable local instance valuedIntegerCompleteSpaceInstance
    {K : Type u} {Γ : Type v} [Field K]
    [LinearOrderedCommGroupWithZero Γ] [Valued K Γ] [CompleteSpace K] :
    CompleteSpace (Valued.integer K) :=
  valuedIntegerCompleteSpace

noncomputable local instance valuedIntegerIsUniformAddGroupInstance
    {K : Type u} {Γ : Type v} [Field K]
    [LinearOrderedCommGroupWithZero Γ] [Valued K Γ] :
    IsUniformAddGroup (Valued.integer K) :=
  valuedIntegerIsUniformAddGroup

omit [Finite k] in
noncomputable local instance equalCharacteristicCoefficientUniformSpace :
    UniformSpace (AlgebraicClosure k) := ⊥

/-- The fixed elements of arithmetic Frobenius in the algebraic closure are
exactly the embedded elements of the finite coefficient field. -/
theorem equalCharacteristicCoefficientFrobenius_fixed_iff
    (x : AlgebraicClosure k) :
    equalCharacteristicCoefficientFrobenius k x = x ↔
      x ∈ (algebraMap k (AlgebraicClosure k)).range := by
  constructor
  · intro hx
    have hxpow : x ^ Nat.card k = x := by
      simpa [equalCharacteristicCoefficientFrobenius_apply] using hx
    let : Fintype k := Fintype.ofFinite k
    have hxint : IsIntegral k x :=
      (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
    have hroot : Polynomial.aeval x
        (Polynomial.X ^ Nat.card k - Polynomial.X : k[X]) = 0 := by
      simpa using sub_eq_zero.mpr hxpow
    have hdiv : minpoly k x ∣
        (Polynomial.X ^ Nat.card k - Polynomial.X : k[X]) :=
      minpoly.dvd k x hroot
    have hsplit :
        (Polynomial.X ^ Nat.card k - Polynomial.X : k[X]).Splits := by
      rw [Nat.card_eq_fintype_card]
      simpa using (FiniteField.isSplittingField_sub k k).splits
    have hpolyne :
        (Polynomial.X ^ Nat.card k - Polynomial.X : k[X]) ≠ 0 := by
      rw [Nat.card_eq_fintype_card]
      exact FiniteField.X_pow_card_sub_X_ne_zero Fintype.one_lt_card
    have hminsplit : (minpoly k x).Splits :=
      hsplit.of_dvd hpolyne hdiv
    exact hxint.mem_range_algebraMap_of_minpoly_splits (K := k) (by
      simpa using hminsplit)
  · rintro ⟨a, rfl⟩
    exact (equalCharacteristicCoefficientFrobenius k).commutes a

/-- The equal-characteristic model of the completed maximal unramified
extension of `k((T))`. -/
def equalCharacteristicCompletedUnramifiedField :=
  (AlgebraicClosure k)⸨X⸩

/-- The completed unramified Laurent-series model is a field. -/
instance equalCharacteristicCompletedUnramifiedField_field :
    Field (equalCharacteristicCompletedUnramifiedField k) := by
  change Field ((AlgebraicClosure k)⸨X⸩)
  infer_instance

/-- The completed unramified field carries its Laurent-series valuation. -/
noncomputable instance equalCharacteristicCompletedUnramifiedField_valued :
    Valued (equalCharacteristicCompletedUnramifiedField k) ℤᵐ⁰ := by
  change Valued ((AlgebraicClosure k)⸨X⸩) ℤᵐ⁰
  infer_instance

/-- The completed unramified Laurent-series field is complete. -/
instance equalCharacteristicCompletedUnramifiedField_completeSpace :
    CompleteSpace (equalCharacteristicCompletedUnramifiedField k) := by
  change CompleteSpace ((AlgebraicClosure k)⸨X⸩)
  infer_instance

/-- Comparison with the Laurent-series model underlying the completed
unramified field. -/
def equalCharacteristicCompletedUnramifiedFieldEquivLaurentSeries :
    equalCharacteristicCompletedUnramifiedField k ≃+*
      (AlgebraicClosure k)⸨X⸩ :=
  RingEquiv.refl _

/-- Embed a Laurent series into the named completed-unramified field. -/
def equalCharacteristicCompletedUnramifiedFieldOfLaurentSeries :
    (AlgebraicClosure k)⸨X⸩ →+*
      equalCharacteristicCompletedUnramifiedField k :=
  (equalCharacteristicCompletedUnramifiedFieldEquivLaurentSeries k).symm.toRingHom

/-- Read a named completed-unramified element in its Laurent-series model. -/
def equalCharacteristicCompletedUnramifiedFieldToLaurentSeries :
    equalCharacteristicCompletedUnramifiedField k →+*
      (AlgebraicClosure k)⸨X⸩ :=
  (equalCharacteristicCompletedUnramifiedFieldEquivLaurentSeries k).toRingHom

omit [Finite k] in
/-- Converting a Laurent series into the named field and back returns the series. -/
@[simp]
theorem equalCharacteristicCompletedUnramifiedFieldToLaurentSeries_ofLaurentSeries
    (x : (AlgebraicClosure k)⸨X⸩) :
    equalCharacteristicCompletedUnramifiedFieldToLaurentSeries k
        (equalCharacteristicCompletedUnramifiedFieldOfLaurentSeries k x) = x :=
  rfl

/-- A single Laurent monomial in the named completed-unramified field. -/
def equalCharacteristicCompletedUnramifiedFieldSingle
    (m : ℤ) (a : AlgebraicClosure k) :
    equalCharacteristicCompletedUnramifiedField k :=
  equalCharacteristicCompletedUnramifiedFieldOfLaurentSeries k
    (HahnSeries.single m a)

/-- The coefficient of a named completed-unramified Laurent element. -/
def equalCharacteristicCompletedUnramifiedFieldCoeff
    (x : equalCharacteristicCompletedUnramifiedField k) (m : ℤ) :
    AlgebraicClosure k :=
  (equalCharacteristicCompletedUnramifiedFieldToLaurentSeries k x).coeff m

omit [Finite k] in
/-- Coefficients of an imported Laurent series agree with its original coefficients. -/
@[simp]
theorem equalCharacteristicCompletedUnramifiedFieldCoeff_ofLaurentSeries
    (x : (AlgebraicClosure k)⸨X⸩) (m : ℤ) :
    equalCharacteristicCompletedUnramifiedFieldCoeff k
        (equalCharacteristicCompletedUnramifiedFieldOfLaurentSeries k x) m =
      x.coeff m :=
  rfl

omit [Finite k] in
/-- Two named completed-unramified elements are equal when all Laurent
coefficients agree. -/
@[ext]
theorem equalCharacteristicCompletedUnramifiedField_ext
    {x y : equalCharacteristicCompletedUnramifiedField k}
    (h : ∀ m, equalCharacteristicCompletedUnramifiedFieldCoeff k x m =
      equalCharacteristicCompletedUnramifiedFieldCoeff k y m) :
    x = y := by
  apply (equalCharacteristicCompletedUnramifiedFieldEquivLaurentSeries k).injective
  ext m
  exact h m

/-- The completed unramified field is an algebra over algebraic-closure power series. -/
noncomputable instance equalCharacteristicCompletedUnramifiedPowerSeriesAlgebra :
    Algebra (AlgebraicClosure k)⟦X⟧
      (equalCharacteristicCompletedUnramifiedField k) := by
  change Algebra (AlgebraicClosure k)⟦X⟧ (AlgebraicClosure k)⸨X⸩
  infer_instance

/-- The completed unramified field is an algebra over the residue base field. -/
noncomputable instance equalCharacteristicCompletedUnramifiedCoefficientAlgebra :
    Algebra k (equalCharacteristicCompletedUnramifiedField k) := by
  change Algebra k (AlgebraicClosure k)⸨X⸩
  infer_instance

/-- The completed unramified field is an algebra over the Laurent-series base. -/
noncomputable instance equalCharacteristicCompletedUnramifiedAlgebra :
    Algebra k⸨X⸩ (equalCharacteristicCompletedUnramifiedField k) :=
  laurentSeriesCoefficientAlgebra

/-- The named completed-unramified Laurent field is the fraction field of its
power-series integer ring. -/
instance equalCharacteristicCompletedUnramifiedIsFractionRing :
    IsFractionRing (AlgebraicClosure k)⟦X⟧
      (equalCharacteristicCompletedUnramifiedField k) := by
  change IsFractionRing (AlgebraicClosure k)⟦X⟧
    (AlgebraicClosure k)⸨X⸩
  infer_instance

omit [Finite k] in
/-- A mapped power series has its original nonnegative coefficients. -/
@[simp]
theorem equalCharacteristicCompletedUnramifiedFieldCoeff_algebraMap_powerSeries
    (f : (AlgebraicClosure k)⟦X⟧) (n : ℕ) :
    equalCharacteristicCompletedUnramifiedFieldCoeff k
        (algebraMap (AlgebraicClosure k)⟦X⟧
          (equalCharacteristicCompletedUnramifiedField k) f) n =
      PowerSeries.coeff n f := by
  change ((f : (AlgebraicClosure k)⸨X⸩).coeff (Int.ofNat n)) =
    PowerSeries.coeff n f
  simp

omit [Finite k] in
/-- A mapped base Laurent series has coefficients embedded into the algebraic closure. -/
@[simp]
theorem equalCharacteristicCompletedUnramifiedFieldCoeff_algebraMap_laurentSeries
    (f : k⸨X⸩) (m : ℤ) :
    equalCharacteristicCompletedUnramifiedFieldCoeff k
        (algebraMap k⸨X⸩
          (equalCharacteristicCompletedUnramifiedField k) f) m =
      algebraMap k (AlgebraicClosure k) (f.coeff m) := by
  change
    (laurentSeriesCoefficientMap
      (algebraMap k (AlgebraicClosure k)) f).coeff m =
      algebraMap k (AlgebraicClosure k) (f.coeff m)
  rw [laurentSeriesCoefficientMap_coeff]

/-- Arithmetic Frobenius on the completed maximal-unramified Laurent field,
acting coefficientwise and fixing the Laurent-series base `k((T))`. -/
noncomputable def equalCharacteristicCompletedUnramifiedFrobenius :
    equalCharacteristicCompletedUnramifiedField k ≃ₐ[k⸨X⸩]
      equalCharacteristicCompletedUnramifiedField k :=
  laurentSeriesCoefficientAlgEquiv
    (equalCharacteristicCoefficientFrobenius k)

/-- Completed Frobenius applies coefficient Frobenius at every Laurent exponent. -/
@[simp]
theorem equalCharacteristicCompletedUnramifiedFrobenius_coeff
    (x : equalCharacteristicCompletedUnramifiedField k) (m : ℤ) :
    equalCharacteristicCompletedUnramifiedFieldCoeff k
        (equalCharacteristicCompletedUnramifiedFrobenius k x) m =
  equalCharacteristicCompletedUnramifiedFieldCoeff k x m ^
        Nat.card k := by
  change
    (laurentSeriesCoefficientAlgEquiv
        (equalCharacteristicCoefficientFrobenius k)
        (equalCharacteristicCompletedUnramifiedFieldToLaurentSeries k x)).coeff m =
      (equalCharacteristicCompletedUnramifiedFieldToLaurentSeries k x).coeff m ^
        Nat.card k
  rw [laurentSeriesCoefficientAlgEquiv_coeff,
    equalCharacteristicCoefficientFrobenius_apply]

/-- Coefficient Frobenius preserves the native Laurent valuation. -/
theorem equalCharacteristicCompletedUnramifiedFrobenius_valuation
    (x : equalCharacteristicCompletedUnramifiedField k) :
    Valued.v (equalCharacteristicCompletedUnramifiedFrobenius k x) =
      Valued.v x := by
  apply le_antisymm
  · by_cases hx : x = 0
    · simp [hx]
    have hxval : Valued.v x ≠ (0 : ℤᵐ⁰) :=
      (Valuation.ne_zero_iff (Valued.v :
        Valuation (equalCharacteristicCompletedUnramifiedField k) ℤᵐ⁰)).2 hx
    apply (LaurentSeries.valuation_le_iff_coeff_lt_log_eq_zero
      (AlgebraicClosure k) hxval).2
    intro n hn
    have hcoeff :=
      (LaurentSeries.valuation_le_iff_coeff_lt_log_eq_zero
        (AlgebraicClosure k) hxval).1 (le_refl (Valued.v x)) n hn
    change equalCharacteristicCompletedUnramifiedFieldCoeff k x n = 0 at hcoeff
    change equalCharacteristicCompletedUnramifiedFieldCoeff k
      (equalCharacteristicCompletedUnramifiedFrobenius k x) n = 0
    rw [equalCharacteristicCompletedUnramifiedFrobenius_coeff, hcoeff]
    exact zero_pow Nat.card_pos.ne'
  · by_cases hx : x = 0
    · simp [hx]
    have hfxne : equalCharacteristicCompletedUnramifiedFrobenius k x ≠ 0 :=
      (map_ne_zero (equalCharacteristicCompletedUnramifiedFrobenius k)).2 hx
    have hfxval :
        Valued.v (equalCharacteristicCompletedUnramifiedFrobenius k x) ≠
          (0 : ℤᵐ⁰) :=
      (Valuation.ne_zero_iff (Valued.v :
        Valuation (equalCharacteristicCompletedUnramifiedField k) ℤᵐ⁰)).2 hfxne
    apply (LaurentSeries.valuation_le_iff_coeff_lt_log_eq_zero
      (AlgebraicClosure k) hfxval).2
    intro n hn
    have hcoeff :=
      (LaurentSeries.valuation_le_iff_coeff_lt_log_eq_zero
        (AlgebraicClosure k) hfxval).1
          (le_refl (Valued.v
            (equalCharacteristicCompletedUnramifiedFrobenius k x))) n hn
    change equalCharacteristicCompletedUnramifiedFieldCoeff k
      (equalCharacteristicCompletedUnramifiedFrobenius k x) n = 0 at hcoeff
    rw [equalCharacteristicCompletedUnramifiedFrobenius_coeff] at hcoeff
    exact eq_zero_of_pow_eq_zero hcoeff

/-- Coefficient Frobenius is continuous for the Laurent valuation topology.
-/
theorem equalCharacteristicCompletedUnramifiedFrobenius_continuous :
    Continuous (equalCharacteristicCompletedUnramifiedFrobenius k) := by
  apply continuous_of_continuousAt_zero
    (equalCharacteristicCompletedUnramifiedFrobenius k).toAddMonoidHom
  simp_rw [ContinuousAt, map_zero,
    (Valued.hasBasis_nhds_zero
      (equalCharacteristicCompletedUnramifiedField k) ℤᵐ⁰).tendsto_iff
      (Valued.hasBasis_nhds_zero
        (equalCharacteristicCompletedUnramifiedField k) ℤᵐ⁰),
    true_and, forall_const]
  intro γ
  refine ⟨γ, fun x hx ↦ ?_⟩
  change (Valued.v :
      Valuation (equalCharacteristicCompletedUnramifiedField k) ℤᵐ⁰).restrict
        (equalCharacteristicCompletedUnramifiedFrobenius k x) < γ.1
  change (Valued.v :
      Valuation (equalCharacteristicCompletedUnramifiedField k) ℤᵐ⁰).restrict
        x < γ.1 at hx
  rw [Valuation.restrict_lt_iff_lt_embedding] at hx ⊢
  rw [equalCharacteristicCompletedUnramifiedFrobenius_valuation]
  exact hx

/-- On the integer ring `(AlgebraicClosure k)[[T]]`, Laurent Frobenius is
the coefficientwise power-series Frobenius constructed for theta. -/
theorem equalCharacteristicCompletedUnramifiedFrobenius_algebraMap_powerSeries
    (f : (AlgebraicClosure k)⟦X⟧) :
    equalCharacteristicCompletedUnramifiedFrobenius k
        (algebraMap ((AlgebraicClosure k)⟦X⟧)
          (equalCharacteristicCompletedUnramifiedField k) f) =
      algebraMap ((AlgebraicClosure k)⟦X⟧)
        (equalCharacteristicCompletedUnramifiedField k)
        (equalCharacteristicPowerSeriesFrobenius k f) := by
  have hcard : Nat.card k ≠ 0 := Nat.card_pos.ne'
  ext m
  cases m with
  | ofNat n =>
      rw [equalCharacteristicCompletedUnramifiedFrobenius_coeff]
      change
        ((f : (AlgebraicClosure k)⸨X⸩).coeff (Int.ofNat n)) ^
            Nat.card k =
          ((equalCharacteristicPowerSeriesFrobenius k f :
            (AlgebraicClosure k)⟦X⟧) :
              (AlgebraicClosure k)⸨X⸩).coeff (Int.ofNat n)
      rw [PowerSeries.coeff_coe, PowerSeries.coeff_coe,
        equalCharacteristicPowerSeriesFrobenius_coeff]
      simp [hcard]
  | negSucc n =>
      rw [equalCharacteristicCompletedUnramifiedFrobenius_coeff]
      change
        ((f : (AlgebraicClosure k)⸨X⸩).coeff (Int.negSucc n)) ^
            Nat.card k =
          ((equalCharacteristicPowerSeriesFrobenius k f :
            (AlgebraicClosure k)⟦X⟧) :
              (AlgebraicClosure k)⸨X⸩).coeff (Int.negSucc n)
      rw [PowerSeries.coeff_coe, PowerSeries.coeff_coe]
      simp [hcard]

/-- Every coefficient of a Frobenius-fixed completed Laurent series comes
from the original finite coefficient field. -/
theorem equalCharacteristicCompletedUnramified_fixed_coeff_mem_range
    (x : equalCharacteristicCompletedUnramifiedField k)
    (hx : equalCharacteristicCompletedUnramifiedFrobenius k x = x)
    (m : ℤ) :
    equalCharacteristicCompletedUnramifiedFieldCoeff k x m ∈
      (algebraMap k (AlgebraicClosure k)).range := by
  apply (equalCharacteristicCoefficientFrobenius_fixed_iff k
    (equalCharacteristicCompletedUnramifiedFieldCoeff k x m)).1
  rw [equalCharacteristicCoefficientFrobenius_apply]
  have hcoeff := congrArg
    (fun y : equalCharacteristicCompletedUnramifiedField k ↦
      equalCharacteristicCompletedUnramifiedFieldCoeff k y m) hx
  change equalCharacteristicCompletedUnramifiedFieldCoeff k
      (equalCharacteristicCompletedUnramifiedFrobenius k x) m =
    equalCharacteristicCompletedUnramifiedFieldCoeff k x m at hcoeff
  rw [equalCharacteristicCompletedUnramifiedFrobenius_coeff] at hcoeff
  exact hcoeff

/-- A chosen coefficient in `k` lifting one coefficient of a
Frobenius-fixed completed Laurent series. -/
noncomputable def equalCharacteristicCompletedUnramifiedFixedCoeff
    (x : equalCharacteristicCompletedUnramifiedField k)
    (hx : equalCharacteristicCompletedUnramifiedFrobenius k x = x)
    (m : ℤ) : k :=
  Classical.choose
    (equalCharacteristicCompletedUnramified_fixed_coeff_mem_range k x hx m)

/-- The chosen base coefficient embeds to the coefficient of the fixed series. -/
@[simp]
theorem algebraMap_equalCharacteristicCompletedUnramifiedFixedCoeff
    (x : equalCharacteristicCompletedUnramifiedField k)
    (hx : equalCharacteristicCompletedUnramifiedFrobenius k x = x)
    (m : ℤ) :
    algebraMap k (AlgebraicClosure k)
        (equalCharacteristicCompletedUnramifiedFixedCoeff k x hx m) =
      equalCharacteristicCompletedUnramifiedFieldCoeff k x m :=
  Classical.choose_spec
    (equalCharacteristicCompletedUnramified_fixed_coeff_mem_range k x hx m)

/-- A Frobenius-fixed series, descended coefficientwise to `k((T))`. -/
noncomputable def equalCharacteristicCompletedUnramifiedFixedPreimage
    (x : equalCharacteristicCompletedUnramifiedField k)
    (hx : equalCharacteristicCompletedUnramifiedFrobenius k x = x) :
    k⸨X⸩ :=
  HahnSeries.ofSuppBddBelow
    (fun m : ℤ ↦
      equalCharacteristicCompletedUnramifiedFixedCoeff k x hx m)
    (by
      refine ⟨x.order, ?_⟩
      intro m hm
      by_contra hnot
      have hxzero :
          equalCharacteristicCompletedUnramifiedFieldCoeff k x m = 0 := by
        exact HahnSeries.coeff_eq_zero_of_lt_order (not_le.mp hnot)
      apply hm
      apply (algebraMap k (AlgebraicClosure k)).injective
      rw [map_zero,
        algebraMap_equalCharacteristicCompletedUnramifiedFixedCoeff,
        hxzero])

/-- The descended Laurent series has the chosen fixed coefficients. -/
@[simp]
theorem equalCharacteristicCompletedUnramifiedFixedPreimage_coeff
    (x : equalCharacteristicCompletedUnramifiedField k)
    (hx : equalCharacteristicCompletedUnramifiedFrobenius k x = x)
    (m : ℤ) :
    (equalCharacteristicCompletedUnramifiedFixedPreimage k x hx).coeff m =
      equalCharacteristicCompletedUnramifiedFixedCoeff k x hx m := by
  rw [equalCharacteristicCompletedUnramifiedFixedPreimage]
  exact congrFun HahnSeries.coeff_ofSuppBddBelow m

/-- The fixed field of coefficientwise Frobenius is exactly the embedded
Laurent-series base `k((T))`. -/
theorem equalCharacteristicCompletedUnramifiedFrobenius_fixed_iff
    (x : equalCharacteristicCompletedUnramifiedField k) :
    equalCharacteristicCompletedUnramifiedFrobenius k x = x ↔
      x ∈ (algebraMap k⸨X⸩
        (equalCharacteristicCompletedUnramifiedField k)).range := by
  constructor
  · intro hx
    refine ⟨equalCharacteristicCompletedUnramifiedFixedPreimage k x hx, ?_⟩
    ext m
    exact algebraMap_equalCharacteristicCompletedUnramifiedFixedCoeff k x hx m
  · rintro ⟨y, rfl⟩
    exact (equalCharacteristicCompletedUnramifiedFrobenius k).commutes y

/-- The Frobenius fixes the Laurent uniformizer `T`. -/
@[simp]
theorem equalCharacteristicCompletedUnramifiedFrobenius_uniformizer :
    equalCharacteristicCompletedUnramifiedFrobenius k
        (equalCharacteristicCompletedUnramifiedFieldSingle k 1 1) =
      equalCharacteristicCompletedUnramifiedFieldSingle k 1 1 := by
  have hcard : Nat.card k ≠ 0 := Nat.card_pos.ne'
  ext m
  by_cases h : m = 1
  · subst m
    simp [equalCharacteristicCompletedUnramifiedFieldSingle]
  · simp [equalCharacteristicCompletedUnramifiedFieldSingle, h, hcard]

/-- Evaluation of an outer power series with coefficients in
`(AlgebraicClosure k)[[T]]` at a topologically nilpotent point of the
completed-unramified integer ring.  This is the analytic evaluation map
needed for the theta series in the completed theta-intertwining theorem. -/
noncomputable def equalCharacteristicPowerSeriesToCompletedInteger :
    (AlgebraicClosure k)⟦X⟧ →+*
      Valued.integer (equalCharacteristicCompletedUnramifiedField k) := by
  change (AlgebraicClosure k)⟦X⟧ →+*
    Valued.integer ((AlgebraicClosure k)⸨X⸩)
  exact
    (powerSeriesEquivLaurentInteger (AlgebraicClosure k)).toRingHom

omit [Finite k] in
/-- The embedding of power series into the completed valuation ring is continuous. -/
theorem equalCharacteristicPowerSeriesToCompletedInteger_continuous :
    Continuous (equalCharacteristicPowerSeriesToCompletedInteger k) := by
  change Continuous
    (powerSeriesEquivLaurentInteger (AlgebraicClosure k)).toRingHom
  exact continuous_powerSeriesToLaurentInteger

/-- Defines `equalCharacteristicCompletedIntegerEvaluation`. -/
noncomputable def equalCharacteristicCompletedIntegerEvaluation
    (a : Valued.integer (equalCharacteristicCompletedUnramifiedField k))
    (ha : PowerSeries.HasEval a) :
    ((AlgebraicClosure k)⟦X⟧)⟦X⟧ →+*
      Valued.integer (equalCharacteristicCompletedUnramifiedField k) := by
  letI : IsLinearTopology
      (Valued.integer (equalCharacteristicCompletedUnramifiedField k))
      (Valued.integer (equalCharacteristicCompletedUnramifiedField k)) :=
    valuedIntegerLinearTopology
  letI : CompleteSpace
      (Valued.integer (equalCharacteristicCompletedUnramifiedField k)) :=
    valuedIntegerCompleteSpace
  letI : IsUniformAddGroup
      (Valued.integer (equalCharacteristicCompletedUnramifiedField k)) :=
    valuedIntegerIsUniformAddGroup
  exact PowerSeries.eval₂Hom
    (equalCharacteristicPowerSeriesToCompletedInteger_continuous k) ha

/-- The Laurent uniformizer, viewed in the completed-unramified integer
ring. -/
noncomputable def equalCharacteristicCompletedIntegerUniformizer :
    Valued.integer (equalCharacteristicCompletedUnramifiedField k) :=
  equalCharacteristicPowerSeriesToCompletedInteger k PowerSeries.X

omit [Finite k] in
/-- The completed-unramified uniformizer is topologically nilpotent. -/
theorem equalCharacteristicCompletedIntegerUniformizer_hasEval :
    PowerSeries.HasEval
      (equalCharacteristicCompletedIntegerUniformizer k) := by
  have hX : PowerSeries.HasEval
      (PowerSeries.X : (AlgebraicClosure k)⟦X⟧) :=
    PowerSeries.HasEval.X
  exact hX.map
    (equalCharacteristicPowerSeriesToCompletedInteger_continuous k)

omit [Finite k] in
/-- Completed power-series evaluation sends `X` to the chosen integral element. -/
@[simp]
theorem equalCharacteristicCompletedIntegerEvaluation_X
    (a : Valued.integer (equalCharacteristicCompletedUnramifiedField k))
    (ha : PowerSeries.HasEval a) :
    equalCharacteristicCompletedIntegerEvaluation k a ha PowerSeries.X = a := by
  rw [equalCharacteristicCompletedIntegerEvaluation,
    PowerSeries.coe_eval₂Hom, PowerSeries.eval₂_X]

omit [Finite k] in
/-- Completed evaluation sends a constant series to its canonical embedded value. -/
@[simp]
theorem equalCharacteristicCompletedIntegerEvaluation_C
    (a : Valued.integer (equalCharacteristicCompletedUnramifiedField k))
    (ha : PowerSeries.HasEval a)
    (f : (AlgebraicClosure k)⟦X⟧) :
    equalCharacteristicCompletedIntegerEvaluation k a ha (PowerSeries.C f) =
      equalCharacteristicPowerSeriesToCompletedInteger k f := by
  rw [equalCharacteristicCompletedIntegerEvaluation,
    PowerSeries.coe_eval₂Hom, PowerSeries.eval₂_C]

end EqualCharacteristic
end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.EqualCharacteristic.Existence.LaurentUniformizerNormalization
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# normalization of the equal-characteristic parameter

The Laurent-series valuation sends `T` to `exp (-1)`.  The power-series
description of its integer ring makes `T` a genuine prime element, so the
canonical normalized additive valuation sends `T⁻¹` to `1`.
-/

noncomputable section

open scoped PowerSeries LaurentSeries ValuativeRel WithZero

namespace LubinTate
namespace EqualCharacteristic

open LocalFieldTheory.DiscreteValuationField

universe u v

variable {K : Type u} [Field K]

/-- The explicit Laurent parameter has Laurent-series value `exp (-1)`. -/
theorem equalCharacteristicLaurentUniformizer_laurentValuation
    (F : LocalField.{u, v} K) :
    (Valued.v : Valuation F.residueField⸨X⸩ ℤᵐ⁰)
        (equalCharacteristicLaurentUniformizer F) =
      WithZero.exp (-1 : ℤ) := by
  change (Valued.v : Valuation F.residueField⸨X⸩ ℤᵐ⁰)
      (((PowerSeries.X : F.residueField⟦X⟧) :
        F.residueField⸨X⸩)) = _
  simpa using LaurentSeries.valuation_X_pow F.residueField 1

/-- The Laurent parameter in the canonical integer ring determined by the
native Laurent valuation. -/
noncomputable def equalCharacteristicLaurentUniformizerInteger
    (F : LocalField.{u, v} K) :
    letI := equalCharacteristicLaurentValuativeRel F
    (ValuativeRel.valuation F.residueField⸨X⸩).integer := by
  letI : ValuativeRel F.residueField⸨X⸩ :=
    equalCharacteristicLaurentValuativeRel F
  exact powerSeriesEquivLaurentValuativeInteger F.residueField
    (PowerSeries.X : F.residueField⟦X⟧)

/-- States the theorem `equalCharacteristicLaurentUniformizerInteger_coe`. -/
@[simp]
theorem equalCharacteristicLaurentUniformizerInteger_coe
    (F : LocalField.{u, v} K) :
    letI := equalCharacteristicLaurentValuativeRel F
    (equalCharacteristicLaurentUniformizerInteger F).1 =
      equalCharacteristicLaurentUniformizer F := by
  let : ValuativeRel F.residueField⸨X⸩ :=
    equalCharacteristicLaurentValuativeRel F
  rfl

/-- The explicit Laurent parameter is a prime element of the canonical
integer ring. -/
theorem equalCharacteristicLaurentUniformizerInteger_irreducible
    (F : LocalField.{u, v} K) :
    letI := equalCharacteristicLaurentValuativeRel F
    Irreducible (equalCharacteristicLaurentUniformizerInteger F) := by
  let : ValuativeRel F.residueField⸨X⸩ :=
    equalCharacteristicLaurentValuativeRel F
  change Irreducible
    (powerSeriesEquivLaurentValuativeInteger F.residueField
      (PowerSeries.X : F.residueField⟦X⟧))
  exact PowerSeries.X_irreducible.map
    (powerSeriesEquivLaurentValuativeInteger F.residueField)

/-- The Laurent parameter as a nonzero field unit. -/
noncomputable def equalCharacteristicLaurentUniformizerUnit
    (F : LocalField.{u, v} K) : F.residueField⸨X⸩ˣ :=
  Units.mk0 (equalCharacteristicLaurentUniformizer F) (by
    intro hzero
    have hval := equalCharacteristicLaurentUniformizer_laurentValuation F
    rw [hzero, map_zero] at hval
    exact WithZero.exp_ne_zero hval.symm)

/-- States the theorem `equalCharacteristicLaurentUniformizerUnit_coe`. -/
@[simp]
theorem equalCharacteristicLaurentUniformizerUnit_coe
    (F : LocalField.{u, v} K) :
    (equalCharacteristicLaurentUniformizerUnit F).1 =
      equalCharacteristicLaurentUniformizer F :=
  rfl

/-- In the normalized additive convention used here, the inverse Laurent
parameter has value one. -/
theorem equalCharacteristicLaurentUniformizerUnit_inv_valuationMap
    (F : LocalField.{u, v} K) :
    letI := equalCharacteristicLaurentValuativeRel F
    letI := equalCharacteristicLaurentIsNonarchimedeanLocalField F
    LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap F.residueField⸨X⸩
      (Additive.ofMul (equalCharacteristicLaurentUniformizerUnit F)⁻¹) = 1 := by
  let L := F.residueField⸨X⸩
  let : ValuativeRel L := equalCharacteristicLaurentValuativeRel F
  let : IsNonarchimedeanLocalField L :=
    equalCharacteristicLaurentIsNonarchimedeanLocalField F
  rw [LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap_apply]
  exact LocalFieldTheory.v_integerRingIrreducibleFieldUnit_inv L
    (equalCharacteristicLaurentUniformizerInteger F)
    (equalCharacteristicLaurentUniformizerInteger_irreducible F)
    (equalCharacteristicLaurentUniformizerUnit F) (by
      change equalCharacteristicLaurentUniformizer F =
        equalCharacteristicLaurentUniformizer F
      rfl)

end EqualCharacteristic
end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.EqualCharacteristic.Existence.All
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Equal-characteristic Laurent model for Lubin--Tate theory

Public aggregate for the reusable Laurent-series model and its normalized
uniformizer.  Transport of the exact norm-subgroup calculation to an arbitrary
equal-characteristic local field uses finite local reciprocity and is exported
by `LocalClassFieldTheory.LubinTateApplication`.
-/

end

-- Begin source: ClassFieldTheory.LubinTate.EqualCharacteristic.CompletedLevel.CompletedLevel
section












/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/









set_option autoImplicit false

/-!
# The completed theta-intertwining theorem: a completed Lubin--Tate level field

Let `k` be the residue field and put `K∞ = (AlgebraicClosure k)((T))`.
This file base-changes the primitive Lubin--Tate polynomial to `K∞`, takes
its genuine splitting field, and equips that finite extension with the
spectral norm.  A chosen primitive root is proved to lie in the maximal ideal
of the resulting complete valued field, hence is an actual analytic
evaluation point for the theta series of the completed theta-intertwining theorem.
-/

noncomputable section

open Filter
open scoped LaurentSeries NNReal Polynomial PowerSeries Topology WithZero


universe u v

namespace LubinTate
namespace EqualCharacteristic

open LocalFieldTheory.DiscreteValuationField

variable {K : Type u} [Field K]

/-- The coefficientwise algebra structure
`k((T)) → (AlgebraicClosure k)((T))`. -/
noncomputable local instance equalCharacteristicCompletedLevelBaseAlgebra
    (F : LocalField.{u, v} K) :
    Algebra F.residueField⸨X⸩
      (equalCharacteristicCompletedUnramifiedField F.residueField) :=
  laurentSeriesCoefficientAlgebra

 instance equalCharacteristicCompletedLevelBaseCharP
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic] :
    CharP (equalCharacteristicCompletedUnramifiedField F.residueField)
      F.residueCharacteristic :=
  charP_of_injective_algebraMap
    (algebraMap F.residueField
      (equalCharacteristicCompletedUnramifiedField F.residueField)).injective
    F.residueCharacteristic

/-- The Laurent valuation on the completed maximal-unramified base is
nontrivial, witnessed by `T`. -/
theorem equalCharacteristicCompletedBaseValuationIsNontrivial
    (k : Type v) [Field k] :
    (Valued.v : Valuation
      (equalCharacteristicCompletedUnramifiedField k) ℤᵐ⁰).IsNontrivial := by
  let L := equalCharacteristicCompletedUnramifiedField k
  let x : L := equalCharacteristicCompletedUnramifiedFieldSingle k 1 1
  have hxv : (Valued.v : Valuation L ℤᵐ⁰) x =
      WithZero.exp (-1 : ℤ) := by
    change (Valued.v : Valuation (AlgebraicClosure k)⸨X⸩ ℤᵐ⁰)
      (HahnSeries.single 1 1) = WithZero.exp (-1 : ℤ)
    simpa using LaurentSeries.valuation_X_pow (AlgebraicClosure k) 1
  apply (Valuation.isNontrivial_iff_exists_lt_one
    (Valued.v : Valuation L ℤᵐ⁰)).2
  refine ⟨x, ?_, ?_⟩
  · intro hx
    have hzero : (Valued.v : Valuation L ℤᵐ⁰) x = 0 := by
      rw [hx, map_zero]
    rw [hxv] at hzero
    exact WithZero.exp_ne_zero hzero
  · rw [hxv, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    omega

noncomputable local instance equalCharacteristicCompletedBaseValuationIsNontrivialInstance
    (k : Type v) [Field k] :
    (Valued.v : Valuation
      (equalCharacteristicCompletedUnramifiedField k) ℤᵐ⁰).IsNontrivial :=
  equalCharacteristicCompletedBaseValuationIsNontrivial k

/-- The rank-one structure on the discrete Laurent valuation. -/
@[implicit_reducible]
noncomputable def equalCharacteristicCompletedBaseValuationRankOne
    (k : Type v) [Field k] :
    (Valued.v : Valuation
      (equalCharacteristicCompletedUnramifiedField k) ℤᵐ⁰).RankOne :=
  WithZeroValuation.rankOneOfUnitsIsCyclic
    (Valued.v : Valuation
      (equalCharacteristicCompletedUnramifiedField k) ℤᵐ⁰)

noncomputable local instance equalCharacteristicCompletedBaseValuationRankOneInstance
    (k : Type v) [Field k] :
    (Valued.v : Valuation
      (equalCharacteristicCompletedUnramifiedField k) ℤᵐ⁰).RankOne :=
  equalCharacteristicCompletedBaseValuationRankOne k

/-- The norm on the completed-unramified Laurent field induced by its
rank-one valuation. -/
@[reducible] noncomputable def equalCharacteristicCompletedBaseNormedField
    (k : Type v) [Field k] :
    NontriviallyNormedField
      (equalCharacteristicCompletedUnramifiedField k) :=
  Valued.toNontriviallyNormedField
    (L := equalCharacteristicCompletedUnramifiedField k) (Γ₀ := ℤᵐ⁰)

noncomputable local instance equalCharacteristicCompletedBaseNormedFieldInstance
    (k : Type v) [Field k] :
    NontriviallyNormedField
      (equalCharacteristicCompletedUnramifiedField k) :=
  equalCharacteristicCompletedBaseNormedField k

/-- The primitive level-`n+1` polynomial after coefficientwise base change
to `(AlgebraicClosure k)((T))`. -/
noncomputable def equalCharacteristicCompletedPrimitivePolynomial
    (F : LocalField.{u, v} K) (n : ℕ) :
    Polynomial (equalCharacteristicCompletedUnramifiedField F.residueField) :=
  (equalCharacteristicLubinTatePrimitivePolynomial F n).map
    (algebraMap F.residueField⸨X⸩
      (equalCharacteristicCompletedUnramifiedField F.residueField))

/-- The completed primitive polynomial is monic. -/
theorem equalCharacteristicCompletedPrimitivePolynomial_monic
    (F : LocalField.{u, v} K) (n : ℕ) :
    (equalCharacteristicCompletedPrimitivePolynomial F n).Monic :=
  (equalCharacteristicLubinTatePrimitivePolynomial_monic F n).map _

/-- The completed primitive polynomial has degree `(q - 1) * q ^ n`. -/
theorem equalCharacteristicCompletedPrimitivePolynomial_natDegree
    (F : LocalField.{u, v} K) (n : ℕ) :
    (equalCharacteristicCompletedPrimitivePolynomial F n).natDegree =
      (Nat.card F.residueField - 1) * Nat.card F.residueField ^ n := by
  rw [equalCharacteristicCompletedPrimitivePolynomial,
    (equalCharacteristicLubinTatePrimitivePolynomial_monic F n).natDegree_map,
    equalCharacteristicLubinTatePrimitivePolynomial_natDegree]

/-- The actual finite completed level field used to evaluate theta. -/
def equalCharacteristicCompletedLevelField
    (F : LocalField.{u, v} K) (n : ℕ) :=
  (equalCharacteristicCompletedPrimitivePolynomial F n).SplittingField

/-- The splitting field of the completed primitive polynomial is a field. -/
instance equalCharacteristicCompletedLevelField_field
    (F : LocalField.{u, v} K) (n : ℕ) :
    Field (equalCharacteristicCompletedLevelField F n) := by
  change Field (equalCharacteristicCompletedPrimitivePolynomial F n).SplittingField
  infer_instance

/-- The completed level field is an algebra over the completed unramified field. -/
noncomputable instance equalCharacteristicCompletedLevelField_algebra
    (F : LocalField.{u, v} K) (n : ℕ) :
    Algebra (equalCharacteristicCompletedUnramifiedField F.residueField)
      (equalCharacteristicCompletedLevelField F n) := by
  change Algebra (equalCharacteristicCompletedUnramifiedField F.residueField)
    (equalCharacteristicCompletedPrimitivePolynomial F n).SplittingField
  infer_instance

noncomputable local instance equalCharacteristicCompletedLevelLaurentAlgebra
    (F : LocalField.{u, v} K) (n : ℕ) :
    Algebra F.residueField⸨X⸩
      (equalCharacteristicCompletedLevelField F n) :=
  ((algebraMap (equalCharacteristicCompletedUnramifiedField F.residueField)
      (equalCharacteristicCompletedLevelField F n)).comp
    (algebraMap F.residueField⸨X⸩
      (equalCharacteristicCompletedUnramifiedField F.residueField))).toAlgebra

noncomputable local instance equalCharacteristicCompletedLevelScalarTower
    (F : LocalField.{u, v} K) (n : ℕ) :
    IsScalarTower F.residueField⸨X⸩
      (equalCharacteristicCompletedUnramifiedField F.residueField)
      (equalCharacteristicCompletedLevelField F n) :=
  IsScalarTower.of_algebraMap_eq' rfl

 instance equalCharacteristicCompletedLevelCharP
    (F : LocalField.{u, v} K) [CharP K F.residueCharacteristic]
    (n : ℕ) :
    CharP (equalCharacteristicCompletedLevelField F n)
      F.residueCharacteristic :=
  charP_of_injective_algebraMap
    (algebraMap (equalCharacteristicCompletedUnramifiedField F.residueField)
      (equalCharacteristicCompletedLevelField F n)).injective
    F.residueCharacteristic

section

local instance equalCharacteristicCompletedLevelField_module
    (F : LocalField.{u, v} K) (n : ℕ) :
    @Module (equalCharacteristicCompletedUnramifiedField F.residueField)
      (equalCharacteristicCompletedLevelField F n)
      (inferInstance : DivisionRing
        (equalCharacteristicCompletedUnramifiedField F.residueField)).toRing.toSemiring
      (inferInstance : AddCommGroup
        (equalCharacteristicCompletedLevelField F n)).toAddCommMonoid :=
  @Algebra.toModule
    (equalCharacteristicCompletedUnramifiedField F.residueField)
    (equalCharacteristicCompletedLevelField F n) _ _
    (equalCharacteristicCompletedLevelField_algebra F n)

/-- The completed level field is finite-dimensional over its completed base. -/
instance equalCharacteristicCompletedLevelField_finiteDimensionalInstance
    (F : LocalField.{u, v} K) (n : ℕ) :
    FiniteDimensional
      (equalCharacteristicCompletedUnramifiedField F.residueField)
      (equalCharacteristicCompletedLevelField F n) := by
  change FiniteDimensional
    (equalCharacteristicCompletedUnramifiedField F.residueField)
    (equalCharacteristicCompletedPrimitivePolynomial F n).SplittingField
  infer_instance

/-- The completed level field is algebraic over its completed base. -/
instance equalCharacteristicCompletedLevelField_isAlgebraic
    (F : LocalField.{u, v} K) (n : ℕ) :
    Algebra.IsAlgebraic
      (equalCharacteristicCompletedUnramifiedField F.residueField)
      (equalCharacteristicCompletedLevelField F n) :=
  @Algebra.IsAlgebraic.of_finite
    (equalCharacteristicCompletedUnramifiedField F.residueField)
    (equalCharacteristicCompletedLevelField F n) _ _ _
    (equalCharacteristicCompletedLevelField_algebra F n)
    (equalCharacteristicCompletedLevelField_finiteDimensionalInstance F n)

/-- Comparison with the library splitting-field model. -/
noncomputable def equalCharacteristicCompletedLevelFieldEquivSplittingField
    (F : LocalField.{u, v} K) (n : ℕ) :
    equalCharacteristicCompletedLevelField F n ≃ₐ[
      equalCharacteristicCompletedUnramifiedField F.residueField]
      (equalCharacteristicCompletedPrimitivePolynomial F n).SplittingField :=
  AlgEquiv.refl

/-- Construct a named completed-level element from the splitting-field
model. -/
noncomputable def equalCharacteristicCompletedLevelFieldOfSplittingField
    (F : LocalField.{u, v} K) (n : ℕ) :
    (equalCharacteristicCompletedPrimitivePolynomial F n).SplittingField →ₐ[
      equalCharacteristicCompletedUnramifiedField F.residueField]
      equalCharacteristicCompletedLevelField F n :=
  (equalCharacteristicCompletedLevelFieldEquivSplittingField F n).symm.toAlgHom

/-- The defining primitive polynomial splits over the named completed level
field. -/
theorem equalCharacteristicCompletedPrimitivePolynomial_splits
    (F : LocalField.{u, v} K) (n : ℕ) :
    ((equalCharacteristicCompletedPrimitivePolynomial F n).map
      (algebraMap (equalCharacteristicCompletedUnramifiedField F.residueField)
        (equalCharacteristicCompletedLevelField F n))).Splits := by
  exact Polynomial.SplittingField.splits
    (equalCharacteristicCompletedPrimitivePolynomial F n)

/-- The roots of the defining polynomial generate the named completed level
field. -/
theorem equalCharacteristicCompletedPrimitivePolynomial_adjoin_rootSet
    (F : LocalField.{u, v} K) (n : ℕ) :
    Algebra.adjoin
        (equalCharacteristicCompletedUnramifiedField F.residueField)
        ((equalCharacteristicCompletedPrimitivePolynomial F n).rootSet
          (equalCharacteristicCompletedLevelField F n) :
          Set (equalCharacteristicCompletedLevelField F n)) = ⊤ := by
  exact Polynomial.SplittingField.adjoin_rootSet
    (equalCharacteristicCompletedPrimitivePolynomial F n)

/-- The completed level field is finite-dimensional over the completed
maximal-unramified Laurent field. -/
theorem equalCharacteristicCompletedLevelField_finiteDimensional
    (F : LocalField.{u, v} K) (n : ℕ) :
    FiniteDimensional
      (equalCharacteristicCompletedUnramifiedField F.residueField)
      (equalCharacteristicCompletedLevelField F n) := by
  infer_instance

 theorem equalCharacteristicCompletedPrimitivePolynomial_map_degree_ne_zero
    (F : LocalField.{u, v} K) (n : ℕ) :
    ((equalCharacteristicCompletedPrimitivePolynomial F n).map
      (algebraMap (equalCharacteristicCompletedUnramifiedField F.residueField)
        (equalCharacteristicCompletedLevelField F n))).degree ≠ 0 := by
  have hmonic := (equalCharacteristicCompletedPrimitivePolynomial_monic F n).map
    (algebraMap (equalCharacteristicCompletedUnramifiedField F.residueField)
      (equalCharacteristicCompletedLevelField F n))
  rw [Polynomial.degree_eq_natDegree hmonic.ne_zero,
    (equalCharacteristicCompletedPrimitivePolynomial_monic F n).natDegree_map,
    equalCharacteristicCompletedPrimitivePolynomial_natDegree]
  exact_mod_cast (Nat.mul_pos
    (Nat.sub_pos_of_lt
      (Finite.one_lt_card : 1 < Nat.card F.residueField))
    (Nat.pow_pos Nat.card_pos)).ne'

/-- A chosen primitive root in the completed level field. -/
noncomputable def equalCharacteristicCompletedPrimitiveRoot
    (F : LocalField.{u, v} K) (n : ℕ) :
    equalCharacteristicCompletedLevelField F n :=
  equalCharacteristicCompletedLevelFieldOfSplittingField F n
    (Polynomial.rootOfSplits
      (Polynomial.SplittingField.splits
        (equalCharacteristicCompletedPrimitivePolynomial F n))
      (equalCharacteristicCompletedPrimitivePolynomial_map_degree_ne_zero F n))

/-- The chosen element is a root of the base-changed primitive polynomial.
-/
theorem equalCharacteristicCompletedPrimitiveRoot_isRoot
    (F : LocalField.{u, v} K) (n : ℕ) :
    ((equalCharacteristicCompletedPrimitivePolynomial F n).map
      (algebraMap (equalCharacteristicCompletedUnramifiedField F.residueField)
        (equalCharacteristicCompletedLevelField F n))).IsRoot
          (equalCharacteristicCompletedPrimitiveRoot F n) := by
  exact Polynomial.eval_rootOfSplits
    (Polynomial.SplittingField.splits
      (equalCharacteristicCompletedPrimitivePolynomial F n))
    (equalCharacteristicCompletedPrimitivePolynomial_map_degree_ne_zero F n)

/-- The spectral norm on the finite completed level field. -/
@[reducible] noncomputable def equalCharacteristicCompletedLevelNormedField
    (F : LocalField.{u, v} K) (n : ℕ) :
    NontriviallyNormedField (equalCharacteristicCompletedLevelField F n) :=
  spectralNorm.nontriviallyNormedField
    (equalCharacteristicCompletedUnramifiedField F.residueField)
    (equalCharacteristicCompletedLevelField F n)

noncomputable local instance equalCharacteristicCompletedLevelNormedFieldInstance
    (F : LocalField.{u, v} K) (n : ℕ) :
    NontriviallyNormedField (equalCharacteristicCompletedLevelField F n) :=
  equalCharacteristicCompletedLevelNormedField F n

/-- The spectral norm is nonarchimedean. -/
theorem equalCharacteristicCompletedLevelIsUltrametric
    (F : LocalField.{u, v} K) (n : ℕ) :
    IsUltrametricDist (equalCharacteristicCompletedLevelField F n) :=
  ⟨fun x y z ↦ by
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
    rw [← sub_add_sub_cancel x y z]
    exact isNonarchimedean_spectralNorm
      (K := equalCharacteristicCompletedUnramifiedField F.residueField)
      (L := equalCharacteristicCompletedLevelField F n)
      (x - y) (y - z)⟩

noncomputable local instance equalCharacteristicCompletedLevelIsUltrametricInstance
    (F : LocalField.{u, v} K) (n : ℕ) :
    IsUltrametricDist (equalCharacteristicCompletedLevelField F n) :=
  equalCharacteristicCompletedLevelIsUltrametric F n

/-- Finite dimensionality makes the spectral level field complete. -/
theorem equalCharacteristicCompletedLevelCompleteSpace
    (F : LocalField.{u, v} K) (n : ℕ) :
    CompleteSpace (equalCharacteristicCompletedLevelField F n) :=
  spectralNorm.completeSpace
    (equalCharacteristicCompletedUnramifiedField F.residueField)
    (equalCharacteristicCompletedLevelField F n)

noncomputable local instance equalCharacteristicCompletedLevelCompleteSpaceInstance
    (F : LocalField.{u, v} K) (n : ℕ) :
    CompleteSpace (equalCharacteristicCompletedLevelField F n) :=
  equalCharacteristicCompletedLevelCompleteSpace F n

/-- The valuation attached to the spectral norm. -/
@[reducible] noncomputable def equalCharacteristicCompletedLevelValued
    (F : LocalField.{u, v} K) (n : ℕ) :
    Valued (equalCharacteristicCompletedLevelField F n) ℝ≥0 :=
  NormedField.toValued (K := equalCharacteristicCompletedLevelField F n)

noncomputable local instance equalCharacteristicCompletedLevelValuedInstance
    (F : LocalField.{u, v} K) (n : ℕ) :
    Valued (equalCharacteristicCompletedLevelField F n) ℝ≥0 :=
  equalCharacteristicCompletedLevelValued F n

/-- The Laurent parameter in the completed maximal-unramified base. -/
noncomputable def equalCharacteristicCompletedBaseUniformizer
    (F : LocalField.{u, v} K) :
    equalCharacteristicCompletedUnramifiedField F.residueField :=
  equalCharacteristicCompletedUnramifiedFieldSingle F.residueField 1 1

/-- Coefficientwise base change fixes the Laurent parameter. -/
theorem equalCharacteristicCompletedBase_algebraMap_uniformizer
    (F : LocalField.{u, v} K) :
    algebraMap F.residueField⸨X⸩
        (equalCharacteristicCompletedUnramifiedField F.residueField)
        (equalCharacteristicLaurentUniformizer F) =
      equalCharacteristicCompletedBaseUniformizer F := by
  apply
    (equalCharacteristicCompletedUnramifiedFieldEquivLaurentSeries
      F.residueField).injective
  change
    laurentSeriesCoefficientMap
        (algebraMap F.residueField (AlgebraicClosure F.residueField))
        (equalCharacteristicLaurentUniformizer F) =
      HahnSeries.single 1 1
  ext m
  cases m with
  | ofNat i =>
      by_cases hi : i = 1
      · subst i
        simp [equalCharacteristicLaurentUniformizer,
          laurentSeriesCoefficientMap]
      · simp [equalCharacteristicLaurentUniformizer,
          laurentSeriesCoefficientMap, HahnSeries.coeff_single_of_ne, hi]
  | negSucc i =>
    simp [equalCharacteristicLaurentUniformizer,
      laurentSeriesCoefficientMap]

/-- The completed-base Laurent parameter has norm strictly less than one.
-/
theorem equalCharacteristicCompletedBaseUniformizer_norm_lt_one
    (F : LocalField.{u, v} K) :
    ‖equalCharacteristicCompletedBaseUniformizer F‖ < 1 := by
  rw [Valued.toNormedField.norm_lt_one_iff,
    equalCharacteristicCompletedBaseUniformizer]
  have hxv :
      (Valued.v : Valuation
        (equalCharacteristicCompletedUnramifiedField F.residueField) ℤᵐ⁰)
          (equalCharacteristicCompletedUnramifiedFieldSingle
            F.residueField 1 1) = WithZero.exp (-1 : ℤ) := by
    change (Valued.v :
      Valuation (AlgebraicClosure F.residueField)⸨X⸩ ℤᵐ⁰)
        (HahnSeries.single 1 1) = WithZero.exp (-1 : ℤ)
    simpa using
      LaurentSeries.valuation_X_pow (AlgebraicClosure F.residueField) 1
  rw [hxv, ← WithZero.exp_zero, WithZero.exp_lt_exp]
  omega

/-- The image of `T` in the completed level field. -/
noncomputable def equalCharacteristicCompletedLevelUniformizer
    (F : LocalField.{u, v} K) (n : ℕ) :
    equalCharacteristicCompletedLevelField F n :=
  algebraMap (equalCharacteristicCompletedUnramifiedField F.residueField)
    (equalCharacteristicCompletedLevelField F n)
    (equalCharacteristicCompletedBaseUniformizer F)

/-- The spectral norm extends the norm of the completed-unramified base. -/
theorem equalCharacteristicCompletedLevelUniformizer_norm
    (F : LocalField.{u, v} K) (n : ℕ) :
    ‖equalCharacteristicCompletedLevelUniformizer F n‖ =
      ‖equalCharacteristicCompletedBaseUniformizer F‖ := by
  change spectralNorm
      (equalCharacteristicCompletedUnramifiedField F.residueField)
      (equalCharacteristicCompletedLevelField F n)
      (algebraMap (equalCharacteristicCompletedUnramifiedField F.residueField)
        (equalCharacteristicCompletedLevelField F n)
        (equalCharacteristicCompletedBaseUniformizer F)) = _
  exact spectralNorm_extends _

/-- The completed level uniformizer has norm strictly below one. -/
theorem equalCharacteristicCompletedLevelUniformizer_norm_lt_one
    (F : LocalField.{u, v} K) (n : ℕ) :
    ‖equalCharacteristicCompletedLevelUniformizer F n‖ < 1 := by
  rw [equalCharacteristicCompletedLevelUniformizer_norm]
  exact equalCharacteristicCompletedBaseUniformizer_norm_lt_one F

/-- The chosen root satisfies the genuine primitive Lubin--Tate equation
over the completed-unramified base. -/
theorem equalCharacteristicCompletedPrimitiveRoot_equation
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) :
    equalCharacteristicLubinTateAmbientPiIterate F
        (equalCharacteristicCompletedLevelUniformizer F n) n
        (equalCharacteristicCompletedPrimitiveRoot F n) ^
          (Nat.card F.residueField - 1) +
      equalCharacteristicCompletedLevelUniformizer F n = 0 := by
  have hroot := equalCharacteristicCompletedPrimitiveRoot_isRoot F n
  change Polynomial.eval
      (equalCharacteristicCompletedPrimitiveRoot F n)
      (((equalCharacteristicLubinTatePrimitivePolynomial F n).map
        (algebraMap F.residueField⸨X⸩
          (equalCharacteristicCompletedUnramifiedField F.residueField))).map
        (algebraMap (equalCharacteristicCompletedUnramifiedField F.residueField)
          (equalCharacteristicCompletedLevelField F n))) = 0 at hroot
  rw [Polynomial.map_map, Polynomial.eval_map,
    equalCharacteristicLubinTatePrimitivePolynomial_eval₂] at hroot
  have ht :
      ((algebraMap (equalCharacteristicCompletedUnramifiedField F.residueField)
        (equalCharacteristicCompletedLevelField F n)).comp
          (algebraMap F.residueField⸨X⸩
            (equalCharacteristicCompletedUnramifiedField F.residueField)))
        (equalCharacteristicLaurentUniformizer F) =
      equalCharacteristicCompletedLevelUniformizer F n := by
    rw [RingHom.comp_apply,
      equalCharacteristicCompletedBase_algebraMap_uniformizer]
    rfl
  rwa [ht] at hroot

/-- The original separable-closure level field embeds into the completed
level field, sending its primitive generator to the chosen completed root.
-/
noncomputable def equalCharacteristicLubinTateLevelFieldToCompleted
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) :
    equalCharacteristicLubinTateLevelField F n →ₐ[F.residueField⸨X⸩]
      equalCharacteristicCompletedLevelField F n := by
  have hrootAeval : Polynomial.aeval
      (equalCharacteristicCompletedPrimitiveRoot F n)
      (minpoly F.residueField⸨X⸩
        (chosenEqualCharacteristicLubinTatePrimitiveRoot F n)) = 0 := by
    rw [← equalCharacteristicLubinTatePrimitivePolynomial_eq_minpoly]
    rw [Polynomial.aeval_def,
      IsScalarTower.algebraMap_eq F.residueField⸨X⸩
        (equalCharacteristicCompletedUnramifiedField F.residueField)
        (equalCharacteristicCompletedLevelField F n)]
    have hc := equalCharacteristicCompletedPrimitiveRoot_isRoot F n
    change Polynomial.eval
      (equalCharacteristicCompletedPrimitiveRoot F n)
      (((equalCharacteristicLubinTatePrimitivePolynomial F n).map
        (algebraMap F.residueField⸨X⸩
          (equalCharacteristicCompletedUnramifiedField F.residueField))).map
        (algebraMap (equalCharacteristicCompletedUnramifiedField F.residueField)
          (equalCharacteristicCompletedLevelField F n))) = 0 at hc
    rwa [Polynomial.map_map, Polynomial.eval_map] at hc
  let baseHom :
      F.residueField⸨X⸩ →ₐ[F.residueField⸨X⸩]
        equalCharacteristicCompletedLevelField F n :=
    Algebra.ofId F.residueField⸨X⸩
      (equalCharacteristicCompletedLevelField F n)
  have hroot :
      Polynomial.eval₂ baseHom
          (equalCharacteristicCompletedPrimitiveRoot F n)
          (minpoly F.residueField⸨X⸩
            (chosenEqualCharacteristicLubinTatePrimitiveRoot F n)) = 0 := by
    simpa only [baseHom, Polynomial.aeval_def, Algebra.toRingHom_ofId] using hrootAeval
  let lift :
      AdjoinRoot (minpoly F.residueField⸨X⸩
        (chosenEqualCharacteristicLubinTatePrimitiveRoot F n)) →ₐ[F.residueField⸨X⸩]
          equalCharacteristicCompletedLevelField F n :=
    AdjoinRoot.liftAlgHom _ baseHom
      (equalCharacteristicCompletedPrimitiveRoot F n) hroot
  exact lift.comp
    (IntermediateField.adjoinRootEquivAdjoin F.residueField⸨X⸩
      (chosenEqualCharacteristicLubinTatePrimitiveRoot_isIntegral F n)).symm.toAlgHom

/-- The canonical finite-level embedding sends its simple-extension generator
to the chosen primitive root in the completed level field. -/
@[simp]
theorem equalCharacteristicLubinTateLevelFieldToCompleted_generator
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) :
    equalCharacteristicLubinTateLevelFieldToCompleted F n
        (IntermediateField.AdjoinSimple.gen F.residueField⸨X⸩
          (chosenEqualCharacteristicLubinTatePrimitiveRoot F n)) =
      equalCharacteristicCompletedPrimitiveRoot F n := by
  rw [equalCharacteristicLubinTateLevelFieldToCompleted, AlgHom.comp_apply]
  have hgen :
      (IntermediateField.adjoinRootEquivAdjoin F.residueField⸨X⸩
          (chosenEqualCharacteristicLubinTatePrimitiveRoot_isIntegral F n)).symm.toAlgHom
          (IntermediateField.AdjoinSimple.gen F.residueField⸨X⸩
            (chosenEqualCharacteristicLubinTatePrimitiveRoot F n)) =
        AdjoinRoot.root
          (minpoly F.residueField⸨X⸩
            (chosenEqualCharacteristicLubinTatePrimitiveRoot F n)) :=
    IntermediateField.adjoinRootEquivAdjoin_symm_apply_gen
      F.residueField⸨X⸩
      (chosenEqualCharacteristicLubinTatePrimitiveRoot_isIntegral F n)
  rw [hgen, AdjoinRoot.liftAlgHom_root]

/-- If `x` has norm at least one, then `e(x) = x^q + Tx` has the
same norm as its leading term. -/
private theorem equalCharacteristicCompletedAmbientPiEnd_norm_of_one_le
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) (x : equalCharacteristicCompletedLevelField F n)
    (hx : 1 ≤ ‖x‖) :
    ‖equalCharacteristicLubinTateAmbientPiEnd F
        (equalCharacteristicCompletedLevelUniformizer F n) x‖ =
      ‖x‖ ^ Nat.card F.residueField := by
  have hxpos : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one hx
  have hqpos : 0 < Nat.card F.residueField := Nat.card_pos
  have hself : ‖x‖ ≤ ‖x‖ ^ Nat.card F.residueField := by
    calc
      ‖x‖ = 1 * ‖x‖ := (one_mul _).symm
      _ ≤ ‖x‖ ^ (Nat.card F.residueField - 1) * ‖x‖ :=
        mul_le_mul_of_nonneg_right
          (by
            exact one_le_pow₀ hx)
          (norm_nonneg x)
      _ = ‖x‖ ^ Nat.card F.residueField := by
        rw [← pow_succ,
          Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hqpos.ne')]
  have hterms :
      ‖equalCharacteristicCompletedLevelUniformizer F n * x‖ <
        ‖x ^ Nat.card F.residueField‖ := by
    rw [norm_mul, norm_pow]
    calc
      ‖equalCharacteristicCompletedLevelUniformizer F n‖ * ‖x‖ <
          1 * ‖x‖ :=
        mul_lt_mul_of_pos_right
          (equalCharacteristicCompletedLevelUniformizer_norm_lt_one F n)
          hxpos
      _ = ‖x‖ := one_mul _
      _ ≤ ‖x‖ ^ Nat.card F.residueField := hself
  rw [equalCharacteristicLubinTateAmbientPiEnd_apply,
    IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt hterms),
    max_eq_left hterms.le, norm_pow]

/-- Above the unit sphere, every Lubin--Tate iterate has the norm of its
leading `q`-power term. -/
private theorem equalCharacteristicCompletedAmbientPiIterate_norm_of_one_le
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (level i : ℕ) (x : equalCharacteristicCompletedLevelField F level)
    (hx : 1 ≤ ‖x‖) :
    ‖equalCharacteristicLubinTateAmbientPiIterate F
        (equalCharacteristicCompletedLevelUniformizer F level) i x‖ =
      ‖x‖ ^ (Nat.card F.residueField ^ i) := by
  induction i generalizing x with
  | zero =>
      rw [equalCharacteristicLubinTateAmbientPiIterate]
      rw [pow_zero]
      rw [pow_zero]
      rw [pow_one]
      rfl
  | succ i ih =>
      have hend := equalCharacteristicCompletedAmbientPiEnd_norm_of_one_le
        F level x hx
      have hnext : 1 ≤
          ‖equalCharacteristicLubinTateAmbientPiEnd F
            (equalCharacteristicCompletedLevelUniformizer F level) x‖ := by
        rw [hend]
        exact one_le_pow₀ hx
      rw [equalCharacteristicLubinTateAmbientPiIterate_succ,
        ih _ hnext, hend, ← pow_mul]
      congr 1
      rw [pow_succ, Nat.mul_comm]

/-- The primitive root lies strictly inside the unit ball.  This follows
directly from its Lubin--Tate equation and the spectral norm. -/
theorem equalCharacteristicCompletedPrimitiveRoot_norm_lt_one
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) :
    ‖equalCharacteristicCompletedPrimitiveRoot F n‖ < 1 := by
  by_contra hnot
  have hrootge : 1 ≤ ‖equalCharacteristicCompletedPrimitiveRoot F n‖ :=
    le_of_not_gt hnot
  let z : equalCharacteristicCompletedLevelField F n :=
    equalCharacteristicLubinTateAmbientPiIterate F
      (equalCharacteristicCompletedLevelUniformizer F n) n
      (equalCharacteristicCompletedPrimitiveRoot F n)
  have hznorm : ‖z‖ =
      ‖equalCharacteristicCompletedPrimitiveRoot F n‖ ^
        (Nat.card F.residueField ^ n) :=
    equalCharacteristicCompletedAmbientPiIterate_norm_of_one_le
      F n n (equalCharacteristicCompletedPrimitiveRoot F n) hrootge
  have hzge : 1 ≤ ‖z‖ := by
    rw [hznorm]
    exact one_le_pow₀ hrootge
  have hzpowge : 1 ≤ ‖z ^ (Nat.card F.residueField - 1)‖ := by
    rw [norm_pow]
    exact one_le_pow₀ hzge
  have heq := equalCharacteristicCompletedPrimitiveRoot_equation F n
  change z ^ (Nat.card F.residueField - 1) +
      equalCharacteristicCompletedLevelUniformizer F n = 0 at heq
  have hnormeq : ‖z ^ (Nat.card F.residueField - 1)‖ =
      ‖equalCharacteristicCompletedLevelUniformizer F n‖ := by
    rw [eq_neg_of_add_eq_zero_left heq, norm_neg]
  rw [hnormeq] at hzpowge
  exact (not_le_of_gt
    (equalCharacteristicCompletedLevelUniformizer_norm_lt_one F n)) hzpowge

/-- The primitive root lifted to the spectral valuation ring. -/
noncomputable def equalCharacteristicCompletedPrimitiveRootInteger
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) :
    Valued.integer (equalCharacteristicCompletedLevelField F n) :=
  ⟨equalCharacteristicCompletedPrimitiveRoot F n, by
    change ‖equalCharacteristicCompletedPrimitiveRoot F n‖₊ ≤ 1
    exact_mod_cast
      (equalCharacteristicCompletedPrimitiveRoot_norm_lt_one F n).le⟩

/-- Coercing the integral primitive root returns the underlying completed root. -/
@[simp]
theorem equalCharacteristicCompletedPrimitiveRootInteger_coe
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) :
    ((equalCharacteristicCompletedPrimitiveRootInteger F n :
      Valued.integer (equalCharacteristicCompletedLevelField F n)) :
        equalCharacteristicCompletedLevelField F n) =
      equalCharacteristicCompletedPrimitiveRoot F n :=
  rfl

/-- The integral primitive root belongs to the maximal ideal. -/
theorem equalCharacteristicCompletedPrimitiveRootInteger_mem_maximalIdeal
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) :
    equalCharacteristicCompletedPrimitiveRootInteger F n ∈
      Valued.maximalIdeal (equalCharacteristicCompletedLevelField F n) := by
  change equalCharacteristicCompletedPrimitiveRootInteger F n ∈
    IsLocalRing.maximalIdeal
      (Valued.integer (equalCharacteristicCompletedLevelField F n))
  apply (Valuation.mem_maximalIdeal_iff
    (equalCharacteristicCompletedLevelField F n)
    (Valued.v : Valuation (equalCharacteristicCompletedLevelField F n) ℝ≥0)).2
  change ‖equalCharacteristicCompletedPrimitiveRoot F n‖₊ < 1
  exact_mod_cast equalCharacteristicCompletedPrimitiveRoot_norm_lt_one F n

/-- The primitive root is a genuine analytic evaluation point for outer
power series over the completed level integer ring. -/
theorem equalCharacteristicCompletedPrimitiveRootInteger_hasEval
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) :
    PowerSeries.HasEval
      (equalCharacteristicCompletedPrimitiveRootInteger F n) := by
  change Tendsto
    (fun i : ℕ ↦ equalCharacteristicCompletedPrimitiveRootInteger F n ^ i)
    atTop (nhds 0)
  apply tendsto_pow_atTop_nhds_zero_of_norm_lt_one
  change ‖equalCharacteristicCompletedPrimitiveRoot F n‖ < 1
  exact equalCharacteristicCompletedPrimitiveRoot_norm_lt_one F n

end

end EqualCharacteristic
end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.EqualCharacteristic.Theta.ThetaEvaluation
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Analytic evaluation for theta

The theta series of the completed theta-intertwining theorem has coefficients in
`(AlgebraicClosure k)[[T]]`.  This file evaluates it at a topologically
nilpotent element of the valued integer ring of the completed unramified
Laurent field.  The value is accompanied by its convergent coefficient sum,
and the formal intertwining identity is transported through this genuine
analytic evaluation map.
-/

noncomputable section

open scoped LaurentSeries PowerSeries PowerSeries.WithPiTopology Topology Valued WithZero


universe u

namespace LubinTate
namespace EqualCharacteristic

variable (k : Type u) [Field k] [Finite k]

omit [Finite k] in
noncomputable local instance equalCharacteristicThetaEvaluationCoefficientUniformSpace :
    UniformSpace (AlgebraicClosure k) := ⊥

noncomputable local instance equalCharacteristicThetaEvaluationLinearTopology :
    IsLinearTopology
      (Valued.integer (equalCharacteristicCompletedUnramifiedField k))
      (Valued.integer (equalCharacteristicCompletedUnramifiedField k)) :=
  valuedIntegerLinearTopology

noncomputable local instance equalCharacteristicThetaEvaluationCompleteSpace :
    CompleteSpace
      (Valued.integer (equalCharacteristicCompletedUnramifiedField k)) :=
  valuedIntegerCompleteSpace

noncomputable local instance equalCharacteristicThetaEvaluationUniformAddGroup :
    IsUniformAddGroup
      (Valued.integer (equalCharacteristicCompletedUnramifiedField k)) :=
  valuedIntegerIsUniformAddGroup

/-- The analytic value of the theta series at a topologically nilpotent
element of the completed-unramified integer ring. -/
noncomputable def equalCharacteristicCompletedThetaValue
    (u : k⟦X⟧ˣ)
    (a : Valued.integer (equalCharacteristicCompletedUnramifiedField k))
    (ha : PowerSeries.HasEval a) :
    Valued.integer (equalCharacteristicCompletedUnramifiedField k) :=
  equalCharacteristicCompletedIntegerEvaluation k a ha
    (equalCharacteristicThetaSeries u)

/-- The defining coefficient series for the analytic theta value converges.
This records every natural degree, including the zero coefficients away from
the additive exponents `q^j`. -/
theorem equalCharacteristicCompletedThetaValue_hasSum
    (u : k⟦X⟧ˣ)
    (a : Valued.integer (equalCharacteristicCompletedUnramifiedField k))
    (ha : PowerSeries.HasEval a) :
    HasSum
      (fun n : ℕ ↦
        equalCharacteristicPowerSeriesToCompletedInteger k
            (PowerSeries.coeff n (equalCharacteristicThetaSeries u)) *
          a ^ n)
      (equalCharacteristicCompletedThetaValue k u a ha) := by
  rw [equalCharacteristicCompletedThetaValue,
    equalCharacteristicCompletedIntegerEvaluation,
    PowerSeries.coe_eval₂Hom]
  exact PowerSeries.hasSum_eval₂
    (equalCharacteristicPowerSeriesToCompletedInteger_continuous k)
    ha (equalCharacteristicThetaSeries u)

/-- Analytic evaluation of the theta intertwining identity.  The right-hand
formal composition is evaluated explicitly as
`theta(a)^q + T * theta(a)` in the completed-unramified integer ring. -/
theorem equalCharacteristicThetaSeries_intertwines_evaluated
    (u : k⟦X⟧ˣ)
    (a : Valued.integer (equalCharacteristicCompletedUnramifiedField k))
    (ha : PowerSeries.HasEval a) :
    equalCharacteristicCompletedIntegerEvaluation k a ha
        (PowerSeries.subst
          (equalCharacteristicCompletedLubinTateSeries (k := k)
            (equalCharacteristicCompletedSourceUniformizer u))
          (equalCharacteristicThetaSeriesFrobenius u)) =
      equalCharacteristicCompletedThetaValue k u a ha ^ Nat.card k +
        equalCharacteristicCompletedIntegerUniformizer k *
          equalCharacteristicCompletedThetaValue k u a ha := by
  rw [equalCharacteristicThetaSeries_intertwines u]
  have htheta := equalCharacteristicThetaSeries_hasSubst u
  rw [equalCharacteristicCompletedLubinTateSeries,
    ← PowerSeries.smul_eq_C_mul,
    PowerSeries.subst_add htheta,
    PowerSeries.subst_pow htheta,
    PowerSeries.subst_smul htheta,
    PowerSeries.subst_X htheta,
    PowerSeries.smul_eq_C_mul]
  simp only [map_add, map_pow, map_mul,
    equalCharacteristicCompletedIntegerEvaluation_C,
    equalCharacteristicCompletedThetaValue,
    equalCharacteristicCompletedIntegerUniformizer]

end EqualCharacteristic
end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.EqualCharacteristic.Frobenius.All
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# Frobenius in equal-characteristic Lubin--Tate theory

Public aggregate for coefficient Frobenius, Laurent-series Frobenius, and the
completed unramified field.
-/

end

-- Begin source: ClassFieldTheory.LubinTate.EqualCharacteristic.CompletedLevel.CompletedPrimitiveIrreducible
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# The completed theta-intertwining theorem: irreducibility after completed unramified base change

The primitive Lubin--Tate polynomial remains Eisenstein after replacing the
finite residue field `κ` by its algebraic closure.  Consequently it remains
irreducible over `(AlgebraicClosure κ)((T))`.  This is the algebraic input
needed to prescribe the image of a primitive point when arithmetic Frobenius
is extended to the completed level field.
-/

noncomputable section

open scoped LaurentSeries Polynomial PowerSeries


universe u v

namespace LubinTate
namespace EqualCharacteristic

open LocalFieldTheory.DiscreteValuationField

variable {K : Type u} [Field K]

noncomputable local instance equalCharacteristicCompletedPrimitiveIrreducibleBaseAlgebra
    (F : LocalField.{u, v} K) :
    Algebra F.residueField⸨X⸩
      (equalCharacteristicCompletedUnramifiedField F.residueField) :=
  laurentSeriesCoefficientAlgebra

/-- Coefficientwise extension of the integral primitive polynomial from
`κ[[T]]` to `(AlgebraicClosure κ)[[T]]`. -/
noncomputable def equalCharacteristicCompletedIntegralPrimitivePolynomial
    (F : LocalField.{u, v} K) (n : ℕ) :
    Polynomial (AlgebraicClosure F.residueField)⟦X⟧ :=
  (equalCharacteristicLubinTateIntegralPrimitivePolynomial F n).map
    (PowerSeries.map
      (algebraMap F.residueField (AlgebraicClosure F.residueField)))

/-- States the theorem `equalCharacteristicCompletedIntegralPrimitivePolynomial_monic`. -/
theorem equalCharacteristicCompletedIntegralPrimitivePolynomial_monic
    (F : LocalField.{u, v} K) (n : ℕ) :
    (equalCharacteristicCompletedIntegralPrimitivePolynomial F n).Monic := by
  exact (equalCharacteristicLubinTateIntegralPrimitivePolynomial_monic F n).map _

/-- States the theorem `equalCharacteristicCompletedIntegralPrimitivePolynomial_natDegree`. -/
theorem equalCharacteristicCompletedIntegralPrimitivePolynomial_natDegree
    (F : LocalField.{u, v} K) (n : ℕ) :
    (equalCharacteristicCompletedIntegralPrimitivePolynomial F n).natDegree =
      (Nat.card F.residueField - 1) * Nat.card F.residueField ^ n := by
  rw [equalCharacteristicCompletedIntegralPrimitivePolynomial,
    (equalCharacteristicLubinTateIntegralPrimitivePolynomial_monic F n).natDegree_map,
    equalCharacteristicLubinTateIntegralPrimitivePolynomial_natDegree]

/-- The power-series coefficient map commutes with passage to Laurent
series. -/
theorem equalCharacteristicPowerSeriesLaurent_baseChange_commutes
    (F : LocalField.{u, v} K) :
    (algebraMap (AlgebraicClosure F.residueField)⟦X⟧
        (equalCharacteristicCompletedUnramifiedField F.residueField)).comp
        (PowerSeries.map
          (algebraMap F.residueField (AlgebraicClosure F.residueField))) =
      (algebraMap F.residueField⸨X⸩
          (equalCharacteristicCompletedUnramifiedField F.residueField)).comp
        (algebraMap F.residueField⟦X⟧ F.residueField⸨X⸩) := by
  ext f m
  cases m with
  | ofNat i =>
      simp [RingHom.comp_apply]
  | negSucc i =>
      simp only [RingHom.comp_apply]
      change
        ((↑(PowerSeries.map
              (algebraMap F.residueField (AlgebraicClosure F.residueField)) f) :
            (AlgebraicClosure F.residueField)⸨X⸩).coeff (Int.negSucc i)) =
          algebraMap F.residueField (AlgebraicClosure F.residueField)
            ((↑f : F.residueField⸨X⸩).coeff (Int.negSucc i))
      rw [PowerSeries.coeff_coe, PowerSeries.coeff_coe]
      simp

/-- Passing the integral polynomial to the Laurent fraction field gives
exactly the completed primitive polynomial. -/
theorem equalCharacteristicCompletedIntegralPrimitivePolynomial_map
    (F : LocalField.{u, v} K) (n : ℕ) :
    (equalCharacteristicCompletedIntegralPrimitivePolynomial F n).map
        (algebraMap (AlgebraicClosure F.residueField)⟦X⟧
          (equalCharacteristicCompletedUnramifiedField F.residueField)) =
      equalCharacteristicCompletedPrimitivePolynomial F n := by
  rw [equalCharacteristicCompletedIntegralPrimitivePolynomial,
    Polynomial.map_map,
    equalCharacteristicPowerSeriesLaurent_baseChange_commutes,
    ← Polynomial.map_map,
    equalCharacteristicLubinTateIntegralPrimitivePolynomial_map]
  rfl

/-- Reduction modulo `T` is the single leading monomial. -/
theorem equalCharacteristicCompletedIntegralPrimitivePolynomial_map_constantCoeff
    (F : LocalField.{u, v} K) (n : ℕ) :
    (equalCharacteristicCompletedIntegralPrimitivePolynomial F n).map
        (PowerSeries.constantCoeff
          (R := AlgebraicClosure F.residueField)) =
      Polynomial.X ^
        ((Nat.card F.residueField - 1) * Nat.card F.residueField ^ n) := by
  rw [equalCharacteristicCompletedIntegralPrimitivePolynomial,
    Polynomial.map_map]
  have hcomp :
      (PowerSeries.constantCoeff
          (R := AlgebraicClosure F.residueField)).comp
          (PowerSeries.map
            (algebraMap F.residueField (AlgebraicClosure F.residueField))) =
        (algebraMap F.residueField (AlgebraicClosure F.residueField)).comp
          (PowerSeries.constantCoeff (R := F.residueField)) := by
    ext f
    simp only [RingHom.comp_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_map]
  rw [hcomp, ← Polynomial.map_map,
    equalCharacteristicLubinTateIntegralPrimitivePolynomial_map_constantCoeff]
  simp

/-- States the theorem `equalCharacteristicCompletedIntegralPrimitivePolynomial_coeff_zero`. -/
theorem equalCharacteristicCompletedIntegralPrimitivePolynomial_coeff_zero
    (F : LocalField.{u, v} K) (n : ℕ) :
    (equalCharacteristicCompletedIntegralPrimitivePolynomial F n).coeff 0 =
      (PowerSeries.X : (AlgebraicClosure F.residueField)⟦X⟧) := by
  rw [equalCharacteristicCompletedIntegralPrimitivePolynomial,
    Polynomial.coeff_map,
    equalCharacteristicLubinTateIntegralPrimitivePolynomial_coeff_zero,
    PowerSeries.map_X]

/-- The completed integral primitive polynomial is Eisenstein at `(T)`. -/
theorem equalCharacteristicCompletedIntegralPrimitivePolynomial_isEisensteinAt
    (F : LocalField.{u, v} K) (n : ℕ) :
    (equalCharacteristicCompletedIntegralPrimitivePolynomial F n).IsEisensteinAt
      (Ideal.span
        ({PowerSeries.X} :
          Set (AlgebraicClosure F.residueField)⟦X⟧)) := by
  let Q := equalCharacteristicCompletedIntegralPrimitivePolynomial F n
  let d := (Nat.card F.residueField - 1) * Nat.card F.residueField ^ n
  have hmonic : Q.Monic :=
    equalCharacteristicCompletedIntegralPrimitivePolynomial_monic F n
  refine hmonic.isEisensteinAt_of_mem_of_notMem
    PowerSeries.span_X_isPrime.ne_top ?_ ?_
  · intro i hi
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
    have hcoeff :
        PowerSeries.constantCoeff
            ((equalCharacteristicCompletedIntegralPrimitivePolynomial F n).coeff i) =
          (Polynomial.X ^ d :
            Polynomial (AlgebraicClosure F.residueField)).coeff i := by
      simpa only [Polynomial.coeff_map, d] using
        congrArg
          (fun p : Polynomial (AlgebraicClosure F.residueField) ↦ p.coeff i)
          (equalCharacteristicCompletedIntegralPrimitivePolynomial_map_constantCoeff
            F n)
    have hid : i < d := by
      simpa [Q, d,
        equalCharacteristicCompletedIntegralPrimitivePolynomial_natDegree] using hi
    simpa [d, Polynomial.coeff_X_pow, ne_of_lt hid] using hcoeff
  · rw [equalCharacteristicCompletedIntegralPrimitivePolynomial_coeff_zero]
    exact powerSeries_X_notMem_span_X_sq
      (AlgebraicClosure F.residueField)

/-- States the theorem `equalCharacteristicCompletedIntegralPrimitivePolynomial_irreducible`. -/
theorem equalCharacteristicCompletedIntegralPrimitivePolynomial_irreducible
    (F : LocalField.{u, v} K) (n : ℕ) :
    Irreducible (equalCharacteristicCompletedIntegralPrimitivePolynomial F n) := by
  apply
    (equalCharacteristicCompletedIntegralPrimitivePolynomial_isEisensteinAt F n).irreducible
      PowerSeries.span_X_isPrime
      (equalCharacteristicCompletedIntegralPrimitivePolynomial_monic F n).isPrimitive
  rw [equalCharacteristicCompletedIntegralPrimitivePolynomial_natDegree]
  exact Nat.mul_pos
    (Nat.sub_pos_of_lt
      (Finite.one_lt_card : 1 < Nat.card F.residueField))
    (Nat.pow_pos Nat.card_pos)

/-- The primitive polynomial remains irreducible over the completed maximal
unramified Laurent field. -/
theorem equalCharacteristicCompletedPrimitivePolynomial_irreducible
    (F : LocalField.{u, v} K) (n : ℕ) :
    Irreducible (equalCharacteristicCompletedPrimitivePolynomial F n) := by
  have hmap :
      Irreducible
        ((equalCharacteristicCompletedIntegralPrimitivePolynomial F n).map
          (algebraMap (AlgebraicClosure F.residueField)⟦X⟧
            (equalCharacteristicCompletedUnramifiedField F.residueField))) :=
    (equalCharacteristicCompletedIntegralPrimitivePolynomial_monic F n).irreducible_iff_irreducible_map_fraction_map.mp
      (equalCharacteristicCompletedIntegralPrimitivePolynomial_irreducible F n)
  rwa [equalCharacteristicCompletedIntegralPrimitivePolynomial_map] at hmap

end EqualCharacteristic
end LubinTate

end

end
