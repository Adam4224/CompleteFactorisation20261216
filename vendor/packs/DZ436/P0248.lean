-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0053
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import DZ436.P0238
public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.RingTheory.Complex
public import DZ436.P0242
public import DZ436.P0219
public import Mathlib.Algebra.Order.Archimedean.Real.Hom

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Adeles.RestrictedProduct.LocalTopology
section






/-
The separability and restricted-product countability recipes are adapted from
ImperialCollegeLondon/FLT, commit `f6c6a2fe9796d6d89cd2a0d24e8a453729d881ff`,
`FLT/Mathlib/RingTheory/DedekindDomain/AdicValuation.lean` (Kevin Buzzard and
Salvatore Mercuri, copyright 2025) and
`FLT/Mathlib/Topology/Algebra/RestrictedProduct/TopologicalSpace.lean`
(Matthew Jasper et al., copyright 2025), released under Apache 2.0.
-/

noncomputable section
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.KPAdelicTopology

variable (F : Type) [Field F] [NumberField F]

abbrev FiniteAdeles := FiniteAdeleRing (RingOfIntegers F) F
abbrev Adeles := AdeleRing (RingOfIntegers F) F

def integralAdeles : AddSubgroup (FiniteAdeles F) where
  carrier := {a | ∀ v : HeightOneSpectrum (RingOfIntegers F), a v ∈ v.adicCompletionIntegers F}
  zero_mem' := by intro v; exact (v.adicCompletionIntegers F).zero_mem
  add_mem' := by
    intro a b ha hb v
    exact (v.adicCompletionIntegers F).toSubring.add_mem (ha v) (hb v)
  neg_mem' := by
    intro a ha v
    exact (v.adicCompletionIntegers F).toSubring.neg_mem (ha v)

@[simp]
theorem integralAdeles_mem_iff (a : FiniteAdeles F) :
    a ∈ integralAdeles F ↔
      ∀ v : HeightOneSpectrum (RingOfIntegers F), a v ∈ v.adicCompletionIntegers F := Iff.rfl

theorem completionIntegers_isCompact (v : HeightOneSpectrum (RingOfIntegers F)) :
    IsCompact (v.adicCompletionIntegers F : Set (v.adicCompletion F)) := by
  change IsCompact ((Valued.integer (v.adicCompletion F)) : Set (v.adicCompletion F))
  exact isCompact_iff_compactSpace.mpr
    (Valued.integer.properSpace_iff_compactSpace_integer.mp inferInstance)

theorem completionIntegers_isOpen (v : HeightOneSpectrum (RingOfIntegers F)) :
    IsOpen (v.adicCompletionIntegers F : Set (v.adicCompletion F)) := by
  exact Valued.isOpen_valuationSubring _

set_option backward.isDefEq.respectTransparency false in
theorem integralAdeles_isCompact : IsCompact (integralAdeles F : Set (FiniteAdeles F)) := by
  letI : ∀ v : HeightOneSpectrum (RingOfIntegers F), CompactSpace (v.adicCompletionIntegers F) :=
    fun v => isCompact_iff_compactSpace.mp (completionIntegers_isCompact F v)
  change IsCompact {a : RestrictedProduct
    (fun v : HeightOneSpectrum (RingOfIntegers F) => v.adicCompletion F)
    (fun v => (v.adicCompletionIntegers F : Set _)) Filter.cofinite | ∀ v, a.1 v ∈ v.adicCompletionIntegers F}
  have h := isCompact_range (RestrictedProduct.isEmbedding_structureMap
      (R := fun v : HeightOneSpectrum (RingOfIntegers F) => v.adicCompletion F)
      (A := fun v => (v.adicCompletionIntegers F : Set _)) (𝓕 := Filter.cofinite)).continuous
  rw [RestrictedProduct.range_structureMap] at h
  convert h using 1 <;> rfl

theorem integralAdeles_isOpen : IsOpen (integralAdeles F : Set (FiniteAdeles F)) := by
  exact RestrictedProduct.isOpen_forall_mem (completionIntegers_isOpen F)

instance finiteAdeles_t2Space : T2Space (FiniteAdeles F) := by
  exact inferInstanceAs (T2Space (RestrictedProduct
    (fun v : HeightOneSpectrum (RingOfIntegers F) => v.adicCompletion F)
    (fun v => (v.adicCompletionIntegers F : Set (v.adicCompletion F))) Filter.cofinite))

instance finiteAdeles_locallyCompactSpace : LocallyCompactSpace (FiniteAdeles F) := by
  letI : Fact (∀ v : HeightOneSpectrum (RingOfIntegers F),
    IsOpen (v.adicCompletionIntegers F : Set (v.adicCompletion F))) :=
    ⟨completionIntegers_isOpen F⟩
  letI : IsTopologicalAddGroup (FiniteAdeles F) := inferInstanceAs
    (IsTopologicalAddGroup (RestrictedProduct
      (fun v : HeightOneSpectrum (RingOfIntegers F) => v.adicCompletion F)
      (fun v => (v.adicCompletionIntegers F : Set _)) Filter.cofinite))
  exact (integralAdeles_isCompact F).locallyCompactSpace_of_mem_nhds_of_addGroup
    ((integralAdeles_isOpen F).mem_nhds (integralAdeles F).zero_mem)

instance finiteAdeles_secondCountableTopology : SecondCountableTopology (FiniteAdeles F) := by
  classical
  letI : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  letI : Countable (RingOfIntegers F) :=
    Function.Injective.countable RingOfIntegers.coe_injective
  letI : Countable (Ideal (RingOfIntegers F)) := by
    have h : Function.Surjective (fun s : Finset (RingOfIntegers F) =>
        Ideal.span (↑s : Set (RingOfIntegers F))) := by
      intro I
      exact IsNoetherian.noetherian I
    exact h.countable
  letI : Countable (HeightOneSpectrum (RingOfIntegers F)) :=
    Function.Injective.countable (fun _ _ h => HeightOneSpectrum.ext h)
  letI : ∀ v : HeightOneSpectrum (RingOfIntegers F),
      SecondCountableTopology (v.adicCompletion F) := fun v => by
    letI : TopologicalSpace.SeparableSpace (v.adicCompletion F) :=
      ⟨⟨Set.range (algebraMap F (v.adicCompletion F)), Set.countable_range _,
        HeightOneSpectrum.denseRange_algebraMap F v⟩⟩
    infer_instance
  let X := fun v : HeightOneSpectrum (RingOfIntegers F) => v.adicCompletion F
  let C := fun v : HeightOneSpectrum (RingOfIntegers F) => (v.adicCompletionIntegers F : Set (X v))
  let f (s : Finset (HeightOneSpectrum (RingOfIntegers F))) :=
    RestrictedProduct.inclusion X C (Filter.le_principal_iff.mpr s.finite_toSet.compl_mem_cofinite)
  change SecondCountableTopology (RestrictedProduct X C Filter.cofinite)
  let U (s : Finset (HeightOneSpectrum (RingOfIntegers F))) : Set (RestrictedProduct X C Filter.cofinite) :=
    Set.range (f s)
  have hf (s : Finset (HeightOneSpectrum (RingOfIntegers F))) : Topology.IsOpenEmbedding (f s) :=
    RestrictedProduct.isOpenEmbedding_inclusion_principal (completionIntegers_isOpen F) _
  letI (s : Finset (HeightOneSpectrum (RingOfIntegers F))) :
      SecondCountableTopology (RestrictedProduct X C (Filter.principal (↑s : Set _)ᶜ)) :=
    RestrictedProduct.isEmbedding_coe_of_principal.secondCountableTopology
  letI : ∀ s : Finset (HeightOneSpectrum (RingOfIntegers F)), SecondCountableTopology (U s) :=
    fun s => (hf s).toIsEmbedding.toHomeomorph.symm.secondCountableTopology
  apply TopologicalSpace.secondCountableTopology_of_countable_cover (U := U) (fun s => (hf s).isOpen_range)
  apply Set.eq_univ_of_forall
  intro a
  have ha : {v | a v ∉ v.adicCompletionIntegers F}.Finite := a.2
  apply Set.mem_iUnion_of_mem ha.toFinset
  refine Set.mem_range.mpr ⟨⟨a.1, ?_⟩, rfl⟩
  intro v hv
  change a v ∈ v.adicCompletionIntegers F
  simpa using hv

instance adeles_t2Space : T2Space (Adeles F) := by
  letI : T2Space (InfiniteAdeleRing F) := inferInstanceAs
    (T2Space ((v : InfinitePlace F) → v.Completion))
  exact inferInstanceAs (T2Space (InfiniteAdeleRing F × FiniteAdeles F))

instance adeles_locallyCompactSpace : LocallyCompactSpace (Adeles F) := by
  exact inferInstanceAs (LocallyCompactSpace (InfiniteAdeleRing F × FiniteAdeles F))

instance adeles_secondCountableTopology : SecondCountableTopology (Adeles F) := by
  letI : ∀ v : InfinitePlace F, SecondCountableTopology v.Completion := fun v => by
    rcases v.isReal_or_isComplex with hv | hv
    · exact (InfinitePlace.Completion.isometryEquivRealOfIsReal hv).toHomeomorph.isEmbedding.secondCountableTopology
    · exact (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hv).toHomeomorph.isEmbedding.secondCountableTopology
  letI : SecondCountableTopology (InfiniteAdeleRing F) := inferInstanceAs
    (SecondCountableTopology ((v : InfinitePlace F) → v.Completion))
  exact inferInstanceAs (SecondCountableTopology (InfiniteAdeleRing F × FiniteAdeles F))

instance finiteAdeles_measurableSpace : MeasurableSpace (FiniteAdeles F) := borel _

instance finiteAdeles_borelSpace : BorelSpace (FiniteAdeles F) := ⟨rfl⟩

instance adeles_measurableSpace : MeasurableSpace (Adeles F) := borel _

instance adeles_borelSpace : BorelSpace (Adeles F) := ⟨rfl⟩

instance completion_measurableSpace (v : HeightOneSpectrum (RingOfIntegers F)) :
    MeasurableSpace (v.adicCompletion F) := borel _

instance completion_borelSpace (v : HeightOneSpectrum (RingOfIntegers F)) :
    BorelSpace (v.adicCompletion F) := ⟨rfl⟩

end DedekindZetaZeroFree.KPAdelicTopology

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Characters.FractionalIdealOpenKernels
section








noncomputable section

open NumberField IsDedekindDomain Filter Topology
open scoped nonZeroDivisors Classical

namespace DedekindZetaZeroFree.KPAdelicCharacter

def idealExponent (F : Type) [Field F] [NumberField F]
    (T : Finset (HeightOneSpectrum (RingOfIntegers F)))
    (k : T → ℤ) (v : HeightOneSpectrum (RingOfIntegers F)) : ℤ :=
  if h : v ∈ T then k ⟨v, h⟩ else 0

def finiteIdealNeighborhood (F : Type) [Field F] [NumberField F]
    (T : Finset (HeightOneSpectrum (RingOfIntegers F)))
    (k : T → ℤ) : Set (KPAdelicTopology.FiniteAdeles F) :=
  {a | ∀ v : HeightOneSpectrum (RingOfIntegers F),
    Valued.v (a v) ≤ WithZero.exp (-idealExponent F T k v)}

def diagonalIdealFiber (F : Type) [Field F] [NumberField F]
    (T : Finset (HeightOneSpectrum (RingOfIntegers F)))
    (k : T → ℤ) : Set F :=
  {r | algebraMap F (KPAdelicTopology.FiniteAdeles F) r ∈
    finiteIdealNeighborhood F T k}

set_option backward.isDefEq.respectTransparency false
set_option allowUnsafeReducibility true in
attribute [local reducible] IsDedekindDomain.FiniteAdeleRing NumberField.AdeleRing

variable (F : Type) [Field F] [NumberField F]
private lemma ball_open (v : HeightOneSpectrum (𝓞 F)) (k : ℤ) :
    IsOpen {x : v.adicCompletion F | Valued.v x ≤ WithZero.exp (-k)} := by
  obtain ⟨a, ha⟩ := HeightOneSpectrum.valuedAdicCompletion_surjective F v (WithZero.exp (-k))
  have hn : (Valued.v.restrict a) ≠ 0 := by
    intro h
    have ha0 : a = 0 := (Valued.v.restrict.map_eq_zero_iff).mp h
    exact WithZero.exp_ne_zero (ha.symm.trans (by simp [ha0]))
  convert Valued.isOpen_closedBall (v.adicCompletion F) hn using 1
  ext x
  simp only [Set.mem_setOf_eq, Valuation.restrict_le_iff, ha]

private lemma exponent_nonneg (T : Finset (HeightOneSpectrum (𝓞 F))) (k : T → ℕ) (v) :
    0 ≤ idealExponent F T (fun w => k w) v := by
  unfold idealExponent
  split <;> positivity

private lemma bound_le_one (T : Finset (HeightOneSpectrum (𝓞 F))) (k : T → ℕ) (v) :
    WithZero.exp (-idealExponent F T (fun w => k w) v) ≤ 1 := by
  rw [← WithZero.exp_zero, WithZero.exp_le_exp]
  exact neg_nonpos.mpr (exponent_nonneg F T k v)

lemma finiteIdealNeighborhood_open_nat (T : Finset (HeightOneSpectrum (𝓞 F))) (k : T → ℕ) :
    IsOpen (finiteIdealNeighborhood F T (fun w => k w)) := by
  let s : Set (KPAdelicTopology.FiniteAdeles F) :=
    {a | ∀ v : T, Valued.v (a v.val) ≤ WithZero.exp (-(k v : ℤ))}
  have hs : IsOpen s := by
    convert isOpen_iInter_of_finite (fun v : T => (ball_open F v.val (k v)).preimage
      (RestrictedProduct.continuous_eval v.val)) using 1
    ext a
    simp [s]
  have he : finiteIdealNeighborhood F T (fun w => k w) =
      s ∩ (KPAdelicTopology.integralAdeles F : Set _) := by
    ext a
    constructor
    · intro ha
      refine ⟨?_, ?_⟩
      · intro v
        simpa [finiteIdealNeighborhood, idealExponent, v.prop] using ha v.val
      · intro v
        exact (ha v).trans (bound_le_one F T k v)
    · rintro ⟨ha, hi⟩ v
      by_cases hv : v ∈ T
      · simpa [idealExponent, hv] using ha ⟨v, hv⟩
      · simpa [idealExponent, hv, HeightOneSpectrum.mem_adicCompletionIntegers] using hi v
  rw [he]
  exact hs.inter (KPAdelicTopology.integralAdeles_isOpen F)

lemma finiteIdealNeighborhood_basis_nat {U : Set (KPAdelicTopology.FiniteAdeles F)}
    (hU : U ∈ 𝓝 0) :
    ∃ (T : Finset (HeightOneSpectrum (𝓞 F))) (k : T → ℕ),
      finiteIdealNeighborhood F T (fun w => k w) ⊆ U := by
  let s := RestrictedProduct.structureMap
    (fun v : HeightOneSpectrum (𝓞 F) => v.adicCompletion F)
    (fun v => (v.adicCompletionIntegers F : Set _)) cofinite
  have hm : 𝓝 (0 : KPAdelicTopology.FiniteAdeles F) = map s (𝓝 0) := by
    have hzero : s 0 = 0 := by
      apply RestrictedProduct.ext
      intro i
      rfl
    rw [← hzero]
    exact RestrictedProduct.nhds_zero_eq_map_structureMap _
      (KPAdelicTopology.completionIntegers_isOpen F)
  rw [hm, Filter.mem_map, nhds_pi] at hU
  obtain ⟨T, t, ht, hts⟩ := Filter.mem_pi'.mp hU
  have hh (v : T) : ∃ n : ℕ,
      ∀ x : v.val.adicCompletionIntegers F, Valued.v (x : v.val.adicCompletion F) ≤
        WithZero.exp (-(n : ℤ)) → x ∈ t v.val := by
    have htv := ht v.val
    rw [nhds_subtype_eq_comap, Filter.mem_comap] at htv
    obtain ⟨W, hW, hWt⟩ := htv
    obtain ⟨γ, hγ⟩ := Valued.mem_nhds_zero.mp hW
    have hn : MonoidWithZeroHom.ValueGroup₀.embedding γ.val ≠ 0 := by
      simpa using γ.ne_zero
    obtain ⟨n, hn'⟩ := WithZero.exists_exp_neg_natCast_lt hn
    refine ⟨n, fun x hx => hWt (hγ ?_)⟩
    rw [Set.mem_setOf_eq, Valuation.restrict_lt_iff_lt_embedding]
    exact hx.trans_lt hn'
  choose k hk using hh
  refine ⟨T, k, ?_⟩
  intro a ha
  have hi : ∀ v, a v ∈ v.adicCompletionIntegers F := by
    intro v
    exact (ha v).trans (bound_le_one F T k v)
  let x : (v : HeightOneSpectrum (𝓞 F)) → v.adicCompletionIntegers F := fun v => ⟨a v, hi v⟩
  have hx : x ∈ Set.pi (↑T) t := by
    intro v hv
    apply hk ⟨v, hv⟩
    simpa [x, idealExponent, Finset.mem_coe.mp hv] using ha v
  have hsx : s x = a := by
    apply RestrictedProduct.ext
    intro i
    rfl
  rw [← hsx]
  exact hts hx

 def fiberSubmodule (T : Finset (HeightOneSpectrum (𝓞 F))) (k : T → ℕ) :
    Submodule (𝓞 F) F where
  carrier := diagonalIdealFiber F T (fun w => k w)
  zero_mem' := by
    intro v
    change Valued.v (0 : v.adicCompletion F) ≤ _
    simp
  add_mem' := by
    intro a b ha hb v
    change Valued.v (algebraMap F (v.adicCompletion F) (a + b)) ≤ _
    rw [map_add]
    exact (Valued.v.map_add _ _).trans (max_le (ha v) (hb v))
  smul_mem' := by
    intro r a ha v
    change Valued.v (algebraMap F (v.adicCompletion F) ((algebraMap (𝓞 F) F r) * a)) ≤ _
    rw [map_mul, Valuation.map_mul]
    apply le_trans (mul_le_of_le_one_left zero_le ?_) (ha v)
    simpa only [← IsScalarTower.algebraMap_apply (𝓞 F) F (v.adicCompletion F),
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation,
      HeightOneSpectrum.valuation_of_algebraMap] using v.intValuation_le_one r

lemma diagonalIdealFiber_fractional_nat (T : Finset (HeightOneSpectrum (𝓞 F))) (k : T → ℕ) :
    ∃ I : (FractionalIdeal (𝓞 F)⁰ F)ˣ,
      (I : Set F) = diagonalIdealFiber F T (fun w => k w) := by
  let M := fiberSubmodule F T k
  have hM : M ≤ (1 : Submodule (𝓞 F) F) := by
    intro a ha
    apply Submodule.mem_one.mpr
    apply HeightOneSpectrum.mem_integers_of_valuation_le_one F a
    intro v
    rw [← HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    exact (ha v).trans (bound_le_one F T k v)
  let I : FractionalIdeal (𝓞 F)⁰ F := ⟨M, FractionalIdeal.isFractional_of_le_one M hM⟩
  have hI : I ≠ 0 := by
    let J : Ideal (𝓞 F) := ∏ v : T, v.val.asIdeal ^ k v
    have hJ : J ≠ ⊥ := by
      exact Finset.prod_ne_zero_iff.mpr (fun v _ => pow_ne_zero _ v.val.ne_bot)
    obtain ⟨a, ha, hane⟩ := (Submodule.ne_bot_iff J).mp hJ
    have hIa : algebraMap (𝓞 F) F a ∈ I := by
      intro v
      change Valued.v (algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F a)) ≤ _
      rw [← IsScalarTower.algebraMap_apply (𝓞 F) F (v.adicCompletion F),
        HeightOneSpectrum.valuedAdicCompletion_eq_valuation,
        HeightOneSpectrum.valuation_of_algebraMap]
      by_cases hv : v ∈ T
      · simp only [idealExponent, dif_pos hv]
        apply (v.intValuation_le_pow_iff_mem a (k ⟨v,hv⟩)).mpr
        exact (Ideal.prod_le_inf.trans (Finset.inf_le (Finset.mem_univ ⟨v,hv⟩))) ha
      · simpa [idealExponent, hv] using v.intValuation_le_one a
    intro hz
    have hz' : algebraMap (𝓞 F) F a = 0 := by simpa [hz] using hIa
    exact hane ((IsFractionRing.injective (𝓞 F) F).eq_iff.mp (by simpa using hz'))
  exact ⟨Units.mk0 I hI, rfl⟩

end KPAdelicCharacter

theorem kp_adelic_character_open_kernel (F : Type) [Field F] [NumberField F]
    (χ : AddChar (KPAdelicTopology.Adeles F) Circle) (hχ : Continuous χ) :
    ∃ (T : Finset (HeightOneSpectrum (RingOfIntegers F))) (k : T → ℤ)
      (I : (FractionalIdeal (RingOfIntegers F)⁰ F)ˣ),
      IsOpen (KPAdelicCharacter.finiteIdealNeighborhood F T k) ∧
      (∀ a : KPAdelicTopology.FiniteAdeles F,
        a ∈ KPAdelicCharacter.finiteIdealNeighborhood F T k → χ (0, a) = 1) ∧
      (I : FractionalIdeal (RingOfIntegers F)⁰ F) ≠ 0 ∧
      (I : Set F) = KPAdelicCharacter.diagonalIdealFiber F T k ∧
      DiscreteTopology (NumberField.mixedEmbedding.idealLattice F I) ∧
      IsZLattice ℝ (NumberField.mixedEmbedding.idealLattice F I) := by
  have he : ∀ᶠ x : KPAdelicTopology.FiniteAdeles F in 𝓝 0,
      χ (0, x) ∈ Circle.centeredArc (Real.pi / 2) := by
    apply (hχ.comp (continuous_const.prodMk continuous_id)).continuousAt.eventually
    apply (Circle.isOpen_centeredArc _).mem_nhds
    change χ (0, 0) ∈ Circle.centeredArc (Real.pi / 2)
    rw [show χ (0, 0) = 1 by exact χ.map_zero_eq_one,
      Circle.mem_centeredArc (by linarith [Real.pi_pos])]
    simp [Real.pi_pos]
  obtain ⟨T, k, hk⟩ := KPAdelicCharacter.finiteIdealNeighborhood_basis_nat F he
  obtain ⟨I, hI⟩ := KPAdelicCharacter.diagonalIdealFiber_fractional_nat F T k
  refine ⟨T, (fun v => k v), I, KPAdelicCharacter.finiteIdealNeighborhood_open_nat F T k,
    ?_, Units.ne_zero I, hI, inferInstance, inferInstance⟩
  intro a ha
  apply Circle.eq_one_of_forall_pow_mem_centeredArc_pi_div_two
  intro n _
  have hn : ∀ m : ℕ, m • a ∈ KPAdelicCharacter.finiteIdealNeighborhood F T (fun v => k v) := by
    intro m
    induction m with
    | zero =>
      rw [zero_nsmul]
      intro v
      change Valued.v (0 : v.adicCompletion F) ≤ _
      simp
    | succ m hm =>
      intro v
      rw [succ_nsmul]
      change Valued.v ((m • a) v + a v) ≤ _
      exact (Valued.v.map_add _ _).trans (max_le (hm v) (ha v))
  have he' := hk (hn n)
  have heq : ((0, n • a) : KPAdelicTopology.Adeles F) = n • ((0, a) : KPAdelicTopology.Adeles F) := by
    apply Prod.ext <;> simp
  change χ (0, n • a) ∈ Circle.centeredArc (Real.pi / 2) at he'
  rw [heq] at he'
  exact (χ.map_nsmul_eq_pow n ((0, a) : KPAdelicTopology.Adeles F)) ▸ he'

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.LocalFields.SixthPowerCongruenceSubgroups
section







namespace DedekindZetaZeroFree.ThetaFiniteCutoff.PhaseSublevels

open NumberField IsDedekindDomain
open scoped ValuativeRel
open LocalFieldTheory LocalFieldTheory.IsNonarchimedeanLocalField

theorem small_sixth_power_congruence
    (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (RingOfIntegers F))
    (V : Set (v.adicCompletion F)ˣ) (hV : IsOpen V)
    (h1 : (1 : (v.adicCompletion F)ˣ) ∈ V) :
    ∃ (H : AddSubgroup (v.adicCompletion F))
      (U : Subgroup (v.adicCompletion F)ˣ),
      IsCompact (H : Set (v.adicCompletion F)) ∧
      IsOpen (H : Set (v.adicCompletion F)) ∧
      IsCompact (U : Set (v.adicCompletion F)ˣ) ∧
      IsOpen (U : Set (v.adicCompletion F)ˣ) ∧
      (U : Set (v.adicCompletion F)ˣ) ⊆ V ∧
      U ≤ (powMonoidHom 6).range ∧
      (∀ y ∈ U, (y : v.adicCompletion F) ∈ v.adicCompletionIntegers F ∧
        ((y⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) ∈
          v.adicCompletionIntegers F) ∧
      ∀ y : (v.adicCompletion F)ˣ,
        y ∈ U ↔ (y : v.adicCompletion F) - 1 ∈ H := by
  classical
  let K := v.adicCompletion F
  letI : ValuativeRel K := ClassFieldTheory.finitePlaceCompletionValuativeRel F v
  letI : IsNonarchimedeanLocalField K := ClassFieldTheory.finitePlaceCompletionIsNonarchimedeanLocalField F v
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  letI : (Valued.v : Valuation K (WithZero (Multiplicative ℤ))).Compatible :=
    Valuation.Compatible.ofValuation _
  have hO : (ValuativeRel.valuation K).integer = (v.adicCompletionIntegers F).toSubring := by
    ext x
    change ValuativeRel.valuation K x ≤ 1 ↔ (Valued.v : Valuation K (WithZero (Multiplicative ℤ))) x ≤ 1
    rw [← Valuation.vle_one_iff, ← Valuation.vle_one_iff]
  obtain ⟨E, hE⟩ := LocalClassFieldTheory.exists_finiteGalois_normSubgroup_le_powMonoidHom_range K ⟨6, by norm_num⟩ (by norm_num)
  let L := E.toIntermediateField
  letI : FiniteDimensional K L := E.finiteDimensional
  letI : IsGalois K L := E.isGalois
  have hnorm := LocalClassFieldTheory.localNormSubgroup_isOpen K L
  let W : Set Kˣ := V ∩ (localNormSubgroup K L : Set Kˣ)
  have hW : IsOpen W := hV.inter hnorm
  have hW1 : (1 : Kˣ) ∈ W := ⟨h1, (localNormSubgroup K L).one_mem⟩
  obtain ⟨B, hB, hWB⟩ := Units.isEmbedding_val₀.isOpen_iff.mp hW
  have hB1 : (1 : K) ∈ B := by
    have : (1 : Kˣ) ∈ Units.val ⁻¹' B := hWB.symm ▸ hW1
    exact this
  let s : Set 𝒪[K] := {a | (a : K) + 1 ∈ B}
  have hs : s ∈ nhds (0 : 𝒪[K]) := by
    apply (hB.preimage (continuous_subtype_val.add continuous_const)).mem_nhds
    simpa [s] using hB1
  obtain ⟨N, hN⟩ := exists_maximalIdeal_pow_subset_nhds_zero K s hs
  let n := N + 1
  let I : Ideal 𝒪[K] := 𝓂[K] ^ n
  let H : AddSubgroup K := I.toAddSubgroup.map (ValuativeRel.valuation K).integer.subtype.toAddMonoidHom
  let U : Subgroup Kˣ := (principalUnits K n).map (integerUnitsToFieldUnits K)
  have hmem (y : Kˣ) : y ∈ U ↔ (y : K) - 1 ∈ H := by
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨(u : 𝒪[K]) - 1, (mem_principalUnits_iff K u n).mp hu, ?_⟩
      change ((u : 𝒪[K]) : K) - 1 = ((u : 𝒪[K]) : K) - 1
      rfl
    · rintro ⟨a, ha, hea⟩
      have hau : IsUnit (1 + a) := isUnit_one_add_of_mem_maximalIdeal_pow K (Nat.succ_pos N) a ha
      obtain ⟨u, hu⟩ := hau
      refine ⟨u, ?_, ?_⟩
      · apply (mem_principalUnits_iff K u n).mpr
        rw [hu]
        simpa using ha
      · apply Units.ext
        change ((u : 𝒪[K]) : K) = (y : K)
        rw [hu]
        change (1 : K) + (a : K) = (y : K)
        change (a : K) = (y : K) - 1 at hea
        rw [hea]
        ring
  have hIc : IsCompact (I : Set 𝒪[K]) := (isClosed_maximalIdeal_pow K n).isCompact
  have hIo : IsOpen (I : Set 𝒪[K]) := I.toAddSubgroup.isOpen_of_mem_nhds (maximalIdeal_pow_mem_nhds_zero K n)
  have hHc : IsCompact (H : Set K) := by
    exact hIc.image continuous_subtype_val
  have hHo : IsOpen (H : Set K) := by
    exact (Valuation.isOpen_integer (v := ValuativeRel.valuation K)).isOpenMap_subtype_val _ hIo
  have hUc : IsCompact (U : Set Kˣ) := by
    have hpc : IsCompact (principalUnits K n : Set (𝒪[K]ˣ)) := by
      apply IsClosed.isCompact
      exact (isClosed_maximalIdeal_pow K n).preimage (Units.continuous_val.sub continuous_const)
    exact hpc.image (Units.continuous_map continuous_subtype_val)
  have hUo : IsOpen (U : Set Kˣ) := by
    have heq : (U : Set Kˣ) = (fun y : Kˣ => (y : K) - 1) ⁻¹' (H : Set K) := Set.ext hmem
    rw [heq]
    exact hHo.preimage (Units.continuous_val.sub continuous_const)
  have hUW : (U : Set Kˣ) ⊆ W := by
    rintro y ⟨u, hu, rfl⟩
    have huI := (mem_principalUnits_iff K u n).mp hu
    have hs' := hN (Ideal.pow_le_pow_right (Nat.le_succ N) huI)
    have hB' : (((u : 𝒪[K]) : K)) ∈ B := by simpa [s] using hs'
    rw [← hWB]
    exact hB'
  refine ⟨H, U, hHc, hHo, hUc, hUo, fun y hy => (hUW hy).1, fun y hy => hE (hUW hy).2, ?_, hmem⟩
  rintro y ⟨u, hu, rfl⟩
  constructor
  · change (((u : 𝒪[K]) : K)) ∈ (v.adicCompletionIntegers F).toSubring
    rw [← hO]
    exact (u : 𝒪[K]).property
  · change ((((u⁻¹ : 𝒪[K]ˣ) : 𝒪[K]) : K)) ∈ (v.adicCompletionIntegers F).toSubring
    rw [← hO]
    exact (u⁻¹ : 𝒪[K]ˣ).val.property

end DedekindZetaZeroFree.ThetaFiniteCutoff.PhaseSublevels

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.Additive.CompactOpenBasis
section






namespace DedekindZetaZeroFree.AdelicSeparation

open scoped NumberField
open NumberField IsDedekindDomain

theorem finiteAdeles_compactOpen_basis_zero
    (F : Type) [Field F] [NumberField F]
    (U : Set (FiniteAdeleRing (𝓞 F) F)) (hU : U ∈ nhds (0 : FiniteAdeleRing (𝓞 F) F)) :
    ∃ K : AddSubgroup (FiniteAdeleRing (𝓞 F) F),
      IsCompact (K : Set (FiniteAdeleRing (𝓞 F) F)) ∧
      IsOpen (K : Set (FiniteAdeleRing (𝓞 F) F)) ∧
      (K : Set (FiniteAdeleRing (𝓞 F) F)) ⊆ U := by
  classical
  obtain ⟨T, k, hTU⟩ := KPAdelicCharacter.finiteIdealNeighborhood_basis_nat F hU
  let K : AddSubgroup (FiniteAdeleRing (𝓞 F) F) :=
    { carrier := KPAdelicCharacter.finiteIdealNeighborhood F T (fun w => k w)
      zero_mem' := by
        intro v
        change Valued.v (0 : v.adicCompletion F) ≤ _
        simp
      add_mem' := by
        intro a b ha hb v
        change Valued.v (a v + b v) ≤ _
        exact (Valued.v.map_add _ _).trans (max_le (ha v) (hb v))
      neg_mem' := by
        intro a ha v
        change Valued.v (-a v) ≤ _
        simpa only [Valuation.map_neg] using ha v }
  have hKo : IsOpen (K : Set (FiniteAdeleRing (𝓞 F) F)) :=
    KPAdelicCharacter.finiteIdealNeighborhood_open_nat F T k
  have hKi : (K : Set (FiniteAdeleRing (𝓞 F) F)) ⊆
      (KPAdelicTopology.integralAdeles F : Set _) := by
    intro a ha v
    apply (ha v).trans
    change WithZero.exp (-KPAdelicCharacter.idealExponent F T (fun w => k w) v) ≤ 1
    rw [← WithZero.exp_zero, WithZero.exp_le_exp]
    apply neg_nonpos.mpr
    unfold KPAdelicCharacter.idealExponent
    split <;> positivity
  refine ⟨K, ?_, hKo, hTU⟩
  exact (KPAdelicTopology.integralAdeles_isCompact F).of_isClosed_subset
    (K.isClosed_of_isOpen hKo) hKi

end DedekindZetaZeroFree.AdelicSeparation

end

-- Begin source: DedekindZetaZeroFree.Adeles.Characters.ArchimedeanTraceCharacter
section








noncomputable section

namespace DedekindZetaZeroFree

open NumberField

@[instance_reducible]
noncomputable def archCompletionAlgebra {F : Type*} [Field F] [NumberField F]
    (v : InfinitePlace F) : Algebra ℝ v.Completion := by
  classical
  by_cases hv : v.IsReal
  · exact (InfinitePlace.Completion.ringEquivRealOfIsReal hv).symm.toRingHom.toAlgebra
  · have hw : v.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp hv
    exact (((InfinitePlace.Completion.ringEquivComplexOfIsComplex hw).symm.toRingHom).comp
      Complex.ofRealHom).toAlgebra

noncomputable def archTrace {F : Type*} [Field F] [NumberField F]
    (v : InfinitePlace F) :
    letI : Algebra ℝ v.Completion := archCompletionAlgebra v
    v.Completion →ₗ[ℝ] ℝ := by
  classical
  letI : Algebra ℝ v.Completion := archCompletionAlgebra v
  refine {
    toFun := fun z => if hv : v.IsReal then
        InfinitePlace.Completion.ringEquivRealOfIsReal hv z
      else
        Algebra.trace ℝ ℂ
          (InfinitePlace.Completion.ringEquivComplexOfIsComplex
            (InfinitePlace.not_isReal_iff_isComplex.mp hv) z)
    map_add' := ?_
    map_smul' := ?_ }
  · intro x y
    by_cases hv : v.IsReal
    · simp [hv, map_add]
    · simp [hv, map_add]
  · intro r z
    by_cases hv : v.IsReal
    · simp only [dif_pos hv]
      have ha : archCompletionAlgebra v =
          (InfinitePlace.Completion.ringEquivRealOfIsReal hv).symm.toRingHom.toAlgebra := by
        simp [archCompletionAlgebra, hv]
      have hr : (algebraMap ℝ v.Completion) r =
          (InfinitePlace.Completion.ringEquivRealOfIsReal hv).symm r := by
        change @algebraMap ℝ v.Completion _ _ (archCompletionAlgebra v) r = _
        rw [ha]
        rfl
      simp only [Algebra.smul_def, hr]
      simp [map_mul]
    · simp only [dif_neg hv]
      have ha : archCompletionAlgebra v =
          (((InfinitePlace.Completion.ringEquivComplexOfIsComplex
            (InfinitePlace.not_isReal_iff_isComplex.mp hv)).symm.toRingHom).comp
              Complex.ofRealHom).toAlgebra := by
        simp [archCompletionAlgebra, hv]
      have hr : (algebraMap ℝ v.Completion) r =
          (InfinitePlace.Completion.ringEquivComplexOfIsComplex
            (InfinitePlace.not_isReal_iff_isComplex.mp hv)).symm (r : ℂ) := by
        change @algebraMap ℝ v.Completion _ _ (archCompletionAlgebra v) r = _
        rw [ha]
        rfl
      simp only [Algebra.smul_def, hr]
      rw [map_mul, RingEquiv.apply_symm_apply]
      simpa [Algebra.smul_def] using
        (Algebra.trace ℝ ℂ).map_smul r
          (InfinitePlace.Completion.ringEquivComplexOfIsComplex
            (InfinitePlace.not_isReal_iff_isComplex.mp hv) z)

theorem continuous_archTrace {F : Type*} [Field F] [NumberField F]
    (v : InfinitePlace F) : Continuous (archTrace v : v.Completion → ℝ) := by
  classical
  by_cases hv : v.IsReal
  · simpa [archTrace, hv] using
      (InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal hv).continuous
  · simp only [archTrace, dif_neg hv, LinearMap.coe_mk, AddHom.coe_mk,
      Algebra.trace_complex_apply, InfinitePlace.Completion.ringEquivComplexOfIsComplex_apply]
    exact continuous_const.mul (Complex.continuous_re.comp
      (InfinitePlace.Completion.isometry_extensionEmbedding v).continuous)

noncomputable def archTraceCharacter {F : Type*} [Field F] [NumberField F]
    (v : InfinitePlace F) : AddChar v.Completion Circle where
  toFun z := Circle.exp (2 * Real.pi * archTrace v z)
  map_zero_eq_one' := by simp
  map_add_eq_mul' := by
    intro x y
    rw [map_add, mul_add, Circle.exp_add]

theorem continuous_archTraceCharacter {F : Type*} [Field F] [NumberField F]
    (v : InfinitePlace F) : Continuous (archTraceCharacter v : v.Completion → Circle) := by
  exact Circle.exp.continuous.comp (continuous_const.mul (continuous_archTrace v))

theorem archTrace_of_isReal {F : Type*} [Field F] [NumberField F]
    (v : InfinitePlace F) (hv : v.IsReal) (z : v.Completion) :
    archTrace v z = InfinitePlace.Completion.ringEquivRealOfIsReal hv z := by
  classical
  simp [archTrace, hv]

theorem archTrace_of_isComplex {F : Type*} [Field F] [NumberField F]
    (v : InfinitePlace F) (hv : v.IsComplex) (z : v.Completion) :
    archTrace v z =
      2 * (InfinitePlace.Completion.ringEquivComplexOfIsComplex hv z).re := by
  classical
  simp [archTrace, InfinitePlace.not_isReal_iff_isComplex.mpr hv,
    Algebra.trace_complex_apply]

theorem archTraceCharacter_of_isComplex {F : Type*} [Field F] [NumberField F]
    (v : InfinitePlace F) (hv : v.IsComplex) (z : v.Completion) :
    archTraceCharacter v z = Circle.exp
      (2 * Real.pi * (2 * (InfinitePlace.Completion.ringEquivComplexOfIsComplex hv z).re)) := by
  change Circle.exp (2 * Real.pi * archTrace v z) = _
  rw [archTrace_of_isComplex v hv]

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.LocalFields.ArchimedeanTraceDecomposition
section






noncomputable section

namespace DedekindZetaZeroFree

open NumberField

theorem archTrace_algebraMap {F : Type*} [Field F] [NumberField F]
    (v : InfinitePlace F) (t : F) :
    archTrace v (algebraMap F v.Completion t) =
      (v.mult : ℝ) * (v.embedding t).re := by
  rcases InfinitePlace.isReal_or_isComplex v with hv | hv
  · rw [archTrace_of_isReal v hv]
    rw [InfinitePlace.Completion.ringEquivRealOfIsReal_apply]
    rw [InfinitePlace.Completion.algebraMap_apply]
    rw [show ((t : v.Completion)) =
        ((WithAbs.toAbs v.1 t : WithAbs v.1) : v.Completion) from rfl]
    rw [InfinitePlace.Completion.extensionEmbeddingOfIsReal_coe]
    simp only [WithAbs.equiv_apply, WithAbs.ofAbs_toAbs]
    rw [hv.mult_eq_one]
    rw [← InfinitePlace.embedding_of_isReal_apply hv t]
    simp only [Complex.ofReal_re]
    ring
  · rw [archTrace_of_isComplex v hv]
    rw [InfinitePlace.Completion.ringEquivComplexOfIsComplex_apply]
    rw [InfinitePlace.Completion.algebraMap_apply]
    rw [show ((t : v.Completion)) =
        ((WithAbs.toAbs v.1 t : WithAbs v.1) : v.Completion) from rfl]
    rw [InfinitePlace.Completion.extensionEmbedding_coe]
    simp only [WithAbs.equiv_apply, WithAbs.ofAbs_toAbs]
    rw [hv.mult_eq_two]
    ring

theorem trace_eq_sum_archTrace {F : Type*} [Field F] [NumberField F] (t : F) :
    (Algebra.trace ℚ F t : ℝ) =
      ∑ v : InfinitePlace F, archTrace v (algebraMap F v.Completion t) := by
  classical
  have htrace := trace_eq_sum_embeddings (K := ℚ) (L := F) (E := ℂ) (x := t)
  have hre : (Algebra.trace ℚ F t : ℝ) = ∑ σ : F →ₐ[ℚ] ℂ, (σ t).re := by
    have := congrArg Complex.re htrace
    simpa using this
  rw [hre]

  have hsum : (∑ σ : F →ₐ[ℚ] ℂ, (σ t).re) = ∑ φ : F →+* ℂ, (φ t).re := by
    refine Fintype.sum_equiv (RingHom.equivRatAlgHom F ℂ).symm _ _ ?_
    intro σ
    simp
  rw [hsum]

  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := fun φ : F →+* ℂ => InfinitePlace.mk φ) (fun φ _ => Finset.mem_univ _)
      (fun φ : F →+* ℂ => (φ t).re)]
  apply Finset.sum_congr rfl
  intro v _

  have hfiber : ∀ φ ∈ Finset.univ.filter (fun φ : F →+* ℂ => InfinitePlace.mk φ = v),
      (φ t).re = (v.embedding t).re := by
    intro φ hφ
    rw [Finset.mem_filter] at hφ
    have hmk : InfinitePlace.mk φ = InfinitePlace.mk (v.embedding) := by
      rw [InfinitePlace.mk_embedding]; exact hφ.2
    rcases (InfinitePlace.mk_eq_iff (K := F)).mp hmk with h | h
    · rw [h]
    · rw [← h, ComplexEmbedding.conjugate_coe_eq]
      simp [Complex.conj_re]
  have hcard : (Finset.univ.filter (fun φ : F →+* ℂ => InfinitePlace.mk φ = v)).card = v.mult :=
    InfinitePlace.card_filter_mk_eq v
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, hcard, nsmul_eq_mul]
  exact (archTrace_algebraMap v t).symm

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.LocalFields.TraceDecomposition
section








noncomputable section

namespace DedekindZetaZeroFree

open NumberField IsDedekindDomain
open scoped NumberField

namespace PlaceTraceAdapter

theorem prime_eq_of_above (F : Type) [Field F] [NumberField F]
    (p : Nat.Primes)
    (v : FinitePlacesAbove ℚ F (Rat.HeightOneSpectrum.primesEquiv.symm p)) :
    prime F v.val = p := by
  change Rat.HeightOneSpectrum.primesEquiv (finitePlaceBelow (K := ℚ) v.val) = p
  rw [v.property]
  exact Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply p

def traceAbove (F : Type) [Field F] [NumberField F] (p : Nat.Primes)
    (v : FinitePlacesAbove ℚ F (Rat.HeightOneSpectrum.primesEquiv.symm p))
    (x : v.val.adicCompletion F) : ℚ_[p] :=
  cast (congrArg (fun q : Nat.Primes => ℚ_[q]) (prime_eq_of_above F p v))
    (trace F v.val x)

private theorem trace_cast_eq (F : Type) [Field F] [NumberField F]
    (w : HeightOneSpectrum (𝓞 ℚ)) (p : Nat.Primes)
    (hp : Rat.HeightOneSpectrum.primesEquiv w = p)
    (v : FinitePlacesAbove ℚ F w) (t : F) :
    letI : Algebra (w.adicCompletion ℚ) (v.val.adicCompletion F) :=
      (finitePlaceAdicCompletionMap ℚ F w v).toAlgebra
    cast (congrArg (fun q : Nat.Primes => ℚ_[q])
      (show prime F v.val = p from by
        change Rat.HeightOneSpectrum.primesEquiv (finitePlaceBelow v.val) = p
        rw [v.property, hp]))
      (trace F v.val (algebraMap F (v.val.adicCompletion F) t)) =
      cast (congrArg (fun q : Nat.Primes => ℚ_[q]) hp)
      (Rat.HeightOneSpectrum.adicCompletion.padicEquiv w
        (Algebra.trace (w.adicCompletion ℚ) (v.val.adicCompletion F)
          (algebraMap F (v.val.adicCompletion F) t))) := by
  rcases v with ⟨v, hv⟩
  dsimp only
  rw [trace_algebraMap]
  dsimp only [rationalPlace, localTrace, rationalCompletionEquiv, completionMap]
  cases hv
  subst p
  rfl

end PlaceTraceAdapter

private theorem trace_eq_sum_transported (F : Type) [Field F] [NumberField F]
    (t : F) (w : HeightOneSpectrum (𝓞 ℚ)) (p : Nat.Primes)
    (hp : Rat.HeightOneSpectrum.primesEquiv w = p) :
    letI : Fintype (FinitePlacesAbove ℚ F w) := finitePlacesAboveFintype ℚ F w
    letI : ∀ v : FinitePlacesAbove ℚ F w,
        Algebra (w.adicCompletion ℚ) (v.val.adicCompletion F) :=
      fun v => (finitePlaceAdicCompletionMap ℚ F w v).toAlgebra
    algebraMap ℚ ℚ_[p] (Algebra.trace ℚ F t) =
      ∑ v : FinitePlacesAbove ℚ F w,
        cast (congrArg (fun q : Nat.Primes => ℚ_[q]) hp)
          (Rat.HeightOneSpectrum.adicCompletion.padicEquiv w
            (Algebra.trace (w.adicCompletion ℚ) (v.val.adicCompletion F)
              (algebraMap F (v.val.adicCompletion F) t))) := by
  classical
  subst p
  letI : Fintype (FinitePlacesAbove ℚ F w) := finitePlacesAboveFintype ℚ F w
  letI : ∀ v : FinitePlacesAbove ℚ F w,
      Algebra (w.adicCompletion ℚ) (v.val.adicCompletion F) :=
    fun v => (finitePlaceAdicCompletionMap ℚ F w v).toAlgebra
  simp only [cast_eq]
  rw [← map_sum]
  rw [← adicCompletion_trace_eq_sum ℚ F w t]
  letI : Algebra ℚ (w.adicCompletion ℚ) :=
    HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ w
  exact (Rat.HeightOneSpectrum.adicCompletion.padicEquiv w).commutes _ |>.symm

theorem trace_eq_sum_localTrace_padic (F : Type) [Field F] [NumberField F]
    (t : F) (p : Nat.Primes) :
    letI : Fintype (FinitePlacesAbove ℚ F (Rat.HeightOneSpectrum.primesEquiv.symm p)) :=
      finitePlacesAboveRationalPrimeFintype F p
    algebraMap ℚ ℚ_[p] (Algebra.trace ℚ F t) =
      ∑ v : FinitePlacesAbove ℚ F (Rat.HeightOneSpectrum.primesEquiv.symm p),
        PlaceTraceAdapter.traceAbove F p v
          (algebraMap F (v.val.adicCompletion F) t) := by
  classical
  letI : Fintype (FinitePlacesAbove ℚ F (Rat.HeightOneSpectrum.primesEquiv.symm p)) :=
    finitePlacesAboveRationalPrimeFintype F p
  rw [trace_eq_sum_transported F t (Rat.HeightOneSpectrum.primesEquiv.symm p) p
    (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply p)]
  refine Finset.sum_congr rfl fun v _ => ?_
  exact (PlaceTraceAdapter.trace_cast_eq F _ p
    (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply p) v t).symm

theorem trace_eq_sum_localTrace_infinite (F : Type) [Field F] [NumberField F]
    (t : F) :
    (Algebra.trace ℚ F t : ℝ) =
      ∑ v : InfinitePlace F, archTrace v (algebraMap F v.Completion t) := by
  exact trace_eq_sum_archTrace t

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Characters.TraceProductFormula
section








noncomputable section

open scoped NumberField BigOperators
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree

variable (F : Type) [Field F] [NumberField F]

private theorem finiteCharacter_support (a : FiniteAdeleRing (𝓞 F) F) :
    Function.HasFiniteMulSupport (fun v => localFiniteCharacter F v (a v)) := by
  change {v | ¬localFiniteCharacter F v (a v) = 1}.Finite
  rw [← Filter.eventually_cofinite]
  filter_upwards [a.cofinite_mem_adicCompletionIntegers] with v hv
  exact localFiniteCharacter_eq_one_of_mem_integers F v (a v) hv

theorem localFiniteCharacter_diagonal_hasFiniteMulSupport (t : F) :
    Function.HasFiniteMulSupport
      (fun v : HeightOneSpectrum (𝓞 F) =>
        localFiniteCharacter F v (algebraMap F (v.adicCompletion F) t)) := by
  exact finiteCharacter_support F (algebraMap F (FiniteAdeleRing (𝓞 F) F) t)

theorem localFiniteCharacter_adele_hasFiniteMulSupport
    (x : AdeleRing (𝓞 F) F) :
    Function.HasFiniteMulSupport
      (fun v : HeightOneSpectrum (𝓞 F) => localFiniteCharacter F v (x.2 v)) := by
  exact finiteCharacter_support F x.2

private theorem character_sum {A ι : Type*} [AddCommMonoid A]
    (χ : AddChar A Circle) (s : Finset ι) (f : ι → A) :
    χ (∑ i ∈ s, f i) = ∏ i ∈ s, χ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi, χ.map_add_eq_mul, ih]

private theorem character_cast (p q : Nat.Primes) (h : p = q) (x : ℚ_[p]) :
    rationalPadicCharacter p x = rationalPadicCharacter q
      (cast (congrArg (fun r : Nat.Primes => ℚ_[r]) h) x) := by
  subst q
  rfl

private theorem fiber_character_product (t : F) (p : Nat.Primes) :
    letI := finitePlacesAboveRationalPrimeFintype F p
    (∏ v : FinitePlacesAbove ℚ F (Rat.HeightOneSpectrum.primesEquiv.symm p),
      localFiniteCharacter F v.val (algebraMap F (v.val.adicCompletion F) t)) =
        rationalPadicCharacter p (algebraMap ℚ ℚ_[p] (Algebra.trace ℚ F t)) := by
  letI := finitePlacesAboveRationalPrimeFintype F p
  rw [trace_eq_sum_localTrace_padic F t p, character_sum]
  apply Finset.prod_congr rfl
  intro v hv
  rw [localFiniteCharacter_apply]
  exact character_cast _ p (PlaceTraceAdapter.prime_eq_of_above F p v) _

private theorem finite_character_product (t : F) :
    (∏ᶠ v : HeightOneSpectrum (𝓞 F),
      localFiniteCharacter F v (algebraMap F (v.adicCompletion F) t)) =
    (∏ᶠ p : Nat.Primes,
      rationalPadicCharacter p (algebraMap ℚ ℚ_[p] (Algebra.trace ℚ F t))) := by
  classical
  let g := fun v : HeightOneSpectrum (𝓞 F) =>
    localFiniteCharacter F v (algebraMap F (v.adicCompletion F) t)
  have hg := localFiniteCharacter_diagonal_hasFiniteMulSupport F t
  rw [finprod_eq_prod _ hg]
  rw [← finprod_prod_filter (PlaceTraceAdapter.prime F) hg.toFinset g]
  apply finprod_congr
  intro p
  letI := finitePlacesAboveRationalPrimeFintype F p
  rw [← fiber_character_product F t p]
  rw [← finprod_eq_prod_of_fintype]
  change (∏ y ∈ hg.toFinset with PlaceTraceAdapter.prime F y = p, g y) =
    ∏ᶠ i : {v : HeightOneSpectrum (𝓞 F) //
      finitePlaceBelow (K := ℚ) v = Rat.HeightOneSpectrum.primesEquiv.symm p}, g i.val
  rw [finprod_subtype_eq_finprod_cond]
  symm
  apply finprod_cond_eq_prod_of_cond_iff
  intro v hv
  rw [Finset.mem_filter]
  have hmem : v ∈ hg.toFinset := hg.mem_toFinset.mpr hv
  simp only [hmem, true_and]
  change finitePlaceBelow (K := ℚ) v = Rat.HeightOneSpectrum.primesEquiv.symm p ↔
    Rat.HeightOneSpectrum.primesEquiv (finitePlaceBelow (K := ℚ) v) = p
  exact Rat.HeightOneSpectrum.primesEquiv.apply_eq_iff_eq_symm_apply.symm

private theorem arch_character_product (t : F) :
    (∏ v : InfinitePlace F, archTraceCharacter v (algebraMap F v.Completion t)) =
      Circle.exp (2 * Real.pi * (Algebra.trace ℚ F t : ℝ)) := by
  classical
  rw [trace_eq_sum_localTrace_infinite F t, Finset.mul_sum]
  have h : ∀ (s : Finset (InfinitePlace F)),
      (∏ v ∈ s, archTraceCharacter v (algebraMap F v.Completion t)) =
        Circle.exp (∑ v ∈ s, 2 * Real.pi * archTrace v (algebraMap F v.Completion t)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert v s hv ih =>
      rw [Finset.prod_insert hv, Finset.sum_insert hv, ih, Circle.exp_add]
      rfl
  exact h Finset.univ

theorem traceCharacter_diagonal_product_formula (t : F) :
    (∏ v : InfinitePlace F,
      archTraceCharacter v (algebraMap F v.Completion t)) *
      (∏ᶠ v : HeightOneSpectrum (𝓞 F),
        localFiniteCharacter F v (algebraMap F (v.adicCompletion F) t)) = 1 := by
  rw [arch_character_product F t, finite_character_product F t]
  exact rational_diagonal_additive_product (Algebra.trace ℚ F t)

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Characters.FiniteTraceCharacterContinuity
section






noncomputable section
open scoped NumberField BigOperators Classical
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.RepresentationTheory.AdelicTraceCharacterHelpers

variable (F : Type) [Field F] [NumberField F]

theorem finiteCharacter_product_continuous :
    Continuous (fun a : FiniteAdeleRing (𝓞 F) F =>
      ∏ᶠ v, localFiniteCharacter F v (a v)) := by
  classical
  apply RestrictedProduct.continuous_dom.mpr
  intro S hS
  have hfin : Sᶜ.Finite := Filter.mem_cofinite.mp (Filter.le_principal_iff.mp hS)
  have heq : (fun a : RestrictedProduct (fun v : HeightOneSpectrum (𝓞 F) => v.adicCompletion F) (fun v => (v.adicCompletionIntegers F : Set (v.adicCompletion F))) (Filter.principal S) => ∏ᶠ v, localFiniteCharacter F v
      (RestrictedProduct.inclusion _ _ hS a v)) =
      (fun a => ∏ v ∈ hfin.toFinset, localFiniteCharacter F v (a v)) := by
    funext a
    apply finprod_eq_prod_of_mulSupport_subset
    intro v hv
    change v ∈ hfin.toFinset
    rw [Set.Finite.mem_toFinset]
    by_contra h
    have ha := a.2
    have hav : a v ∈ v.adicCompletionIntegers F := (Filter.eventually_principal.mp ha) v (by simpa using h)
    exact hv (localFiniteCharacter_eq_one_of_mem_integers F v (a v) hav)
  change Continuous (fun a => ∏ᶠ v, localFiniteCharacter F v (RestrictedProduct.inclusion _ _ hS a v))
  rw [heq]
  apply continuous_finsetProd
  intro v hv
  exact (continuous_localFiniteCharacter F v).comp (RestrictedProduct.continuous_eval v)

end DedekindZetaZeroFree.RepresentationTheory.AdelicTraceCharacterHelpers

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Characters.TraceCharacter
section






noncomputable section

open scoped NumberField BigOperators Classical
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree

variable (F : Type) [Field F] [NumberField F]

def adelicTraceCharacter : AddChar (AdeleRing (𝓞 F) F) Circle where
  toFun x :=
    (∏ v : InfinitePlace F, archTraceCharacter v (x.1 v)) *
      (∏ᶠ v : HeightOneSpectrum (𝓞 F), localFiniteCharacter F v (x.2 v))
  map_zero_eq_one' := by
    change (∏ v : InfinitePlace F, archTraceCharacter v (0 : v.Completion)) *
      (∏ᶠ v : HeightOneSpectrum (𝓞 F), localFiniteCharacter F v (0 : v.adicCompletion F)) = 1
    simp
  map_add_eq_mul' := by
    intro x y
    change (∏ v : InfinitePlace F, archTraceCharacter v (x.1 v + y.1 v)) *
      (∏ᶠ v : HeightOneSpectrum (𝓞 F), localFiniteCharacter F v (x.2 v + y.2 v)) = _
    simp only [AddChar.map_add_eq_mul]
    rw [Finset.prod_mul_distrib, finprod_mul_distrib
      (localFiniteCharacter_adele_hasFiniteMulSupport F x)
      (localFiniteCharacter_adele_hasFiniteMulSupport F y)]
    ac_rfl

theorem adelicTraceCharacter_apply (x : AdeleRing (𝓞 F) F) :
    adelicTraceCharacter F x =
      (∏ v : InfinitePlace F, archTraceCharacter v (x.1 v)) *
        (∏ᶠ v : HeightOneSpectrum (𝓞 F), localFiniteCharacter F v (x.2 v)) := by
  rfl

theorem continuous_adelicTraceCharacter :
    Continuous (adelicTraceCharacter F : AdeleRing (𝓞 F) F → Circle) := by
  change Continuous (fun x : InfiniteAdeleRing F × FiniteAdeleRing (𝓞 F) F => _)
  apply Continuous.mul
  · apply continuous_finsetProd
    intro v hv
    exact (continuous_archTraceCharacter v).comp
      ((continuous_apply v).comp continuous_fst)
  · exact (RepresentationTheory.AdelicTraceCharacterHelpers.finiteCharacter_product_continuous F).comp
      continuous_snd

theorem adelicTraceCharacter_arch_single (v : InfinitePlace F)
    (z : v.Completion) :
    adelicTraceCharacter F ((Pi.single v z, 0) : AdeleRing (𝓞 F) F) =
      archTraceCharacter v z := by
  set_option backward.isDefEq.respectTransparency false in
    rw [adelicTraceCharacter_apply]
  change (∏ w : InfinitePlace F, archTraceCharacter w (Pi.single v z w)) *
    (∏ᶠ w : HeightOneSpectrum (𝓞 F),
      localFiniteCharacter F w (0 : w.adicCompletion F)) = _
  simp only [AddChar.map_zero_eq_one, finprod_one, mul_one]
  rw [Finset.prod_eq_single v]
  · simp
  · intro w hw hwv
    simp [Pi.single_eq_of_ne hwv]
  · simp

theorem adelicTraceCharacter_finite_single (v : HeightOneSpectrum (𝓞 F))
    (z : v.adicCompletion F) :
    adelicTraceCharacter F
      ((0, RestrictedProduct.single (fun w : HeightOneSpectrum (𝓞 F) =>
        w.adicCompletionIntegers F) v z) : AdeleRing (𝓞 F) F) =
      localFiniteCharacter F v z := by
  set_option backward.isDefEq.respectTransparency false in
    rw [adelicTraceCharacter_apply]
  change (∏ w : InfinitePlace F, archTraceCharacter w (0 : w.Completion)) *
    (∏ᶠ w : HeightOneSpectrum (𝓞 F), localFiniteCharacter F w
      (RestrictedProduct.single (fun w : HeightOneSpectrum (𝓞 F) =>
        w.adicCompletionIntegers F) v z w)) = _
  simp only [AddChar.map_zero_eq_one, Finset.prod_const_one, one_mul]
  rw [finprod_eq_single _ v]
  · simp
  · intro w hw
    simp [RestrictedProduct.single_eq_of_ne _ _ hw]

theorem adelicTraceCharacter_diagonal (t : F) :
    adelicTraceCharacter F (algebraMap F (AdeleRing (𝓞 F) F) t) = 1 := by
  exact traceCharacter_diagonal_product_formula F t

def adelicTraceQuotientCharacter :
    AddChar (AdeleRing (𝓞 F) F ⧸ AdeleRing.principalSubgroup (𝓞 F) F) Circle :=
  AddChar.toAddMonoidHomEquiv.symm
    (QuotientAddGroup.lift (AdeleRing.principalSubgroup (𝓞 F) F)
      (adelicTraceCharacter F).toAddMonoidHom (by
          intro x hx
          obtain ⟨t, rfl⟩ := hx
          change adelicTraceCharacter F (algebraMap F (AdeleRing (𝓞 F) F) t) = 1
          exact adelicTraceCharacter_diagonal F t))

theorem adelicTraceQuotientCharacter_mk (x : AdeleRing (𝓞 F) F) :
    adelicTraceQuotientCharacter F
      (QuotientAddGroup.mk' (AdeleRing.principalSubgroup (𝓞 F) F) x) =
      adelicTraceCharacter F x := by
  rfl

theorem continuous_adelicTraceQuotientCharacter :
    Continuous (adelicTraceQuotientCharacter F :
      (AdeleRing (𝓞 F) F ⧸ AdeleRing.principalSubgroup (𝓞 F) F) → Circle) := by
  apply (QuotientAddGroup.isQuotientMap_mk
    (AdeleRing.principalSubgroup (𝓞 F) F)).continuous_iff.mpr
  change Continuous (adelicTraceCharacter F : AdeleRing (𝓞 F) F → Circle)
  exact continuous_adelicTraceCharacter F

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Characters.TraceCharacterNondegeneracy
section






noncomputable section

open scoped NumberField
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree

theorem archTraceCharacter_nondegenerate {F : Type*} [Field F] [NumberField F]
    (v : InfinitePlace F) (x : v.Completion) :
    (∀ y : v.Completion, archTraceCharacter v (x * y) = 1) ↔ x = 0 := by
  classical
  constructor
  · intro h
    by_contra hx
    by_cases hv : v.IsReal
    · let e := InfinitePlace.Completion.ringEquivRealOfIsReal hv
      have he := h (e.symm (1 / 2) / x)
      rw [mul_div_cancel₀ _ hx] at he
      have ht : archTrace v (e.symm (1 / 2)) = 1 / 2 := by
        rw [archTrace_of_isReal v hv]
        exact e.apply_symm_apply _
      change Circle.exp (2 * Real.pi * archTrace v (e.symm (1 / 2))) = 1 at he
      rw [ht] at he
      have hp : 2 * Real.pi * (1 / 2) = Real.pi := by ring
      exact Circle.exp_pi_ne_one (hp ▸ he)
    · have hv' : v.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp hv
      let e := InfinitePlace.Completion.ringEquivComplexOfIsComplex hv'
      have he := h (e.symm (1 / 4) / x)
      rw [mul_div_cancel₀ _ hx] at he
      have ht : archTrace v (e.symm (1 / 4)) = 1 / 2 := by
        rw [archTrace_of_isComplex v hv']
        change 2 * (e (e.symm (1 / 4))).re = 1 / 2
        rw [e.apply_symm_apply]
        norm_num
      change Circle.exp (2 * Real.pi * archTrace v (e.symm (1 / 4))) = 1 at he
      rw [ht] at he
      have hp : 2 * Real.pi * (1 / 2) = Real.pi := by ring
      exact Circle.exp_pi_ne_one (hp ▸ he)
  · rintro rfl y
    simp

theorem localFiniteCharacter_nondegenerate (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (x : v.adicCompletion F) :
    (∀ y : v.adicCompletion F, localFiniteCharacter F v (x * y) = 1) ↔
      x = 0 := by
  constructor
  · intro h
    by_contra hx
    let K := ℚ_[PlaceTraceAdapter.prime F v]
    let L := v.adicCompletion F
    let n := Module.finrank K L
    have hn : (n : K) ≠ 0 := by
      apply Nat.cast_ne_zero.mpr
      exact ne_of_gt (Module.finrank_pos (R := K) (M := L))
    let s : K := (PlaceTraceAdapter.prime F v : K)⁻¹
    have he := h (algebraMap K L (s / n) / x)
    rw [mul_div_cancel₀ _ hx, localFiniteCharacter_apply] at he
    have ht : PlaceTraceAdapter.trace F v (algebraMap K L (s / n)) = s := by
      change Algebra.trace K L (algebraMap K L (s / n)) = s
      rw [Algebra.trace_algebraMap]
      change n • (s / (n : K)) = s
      rw [nsmul_eq_mul]
      exact mul_div_cancel₀ s hn
    rw [ht] at he
    exact rationalPadicCharacter_inv_prime_ne_one (PlaceTraceAdapter.prime F v) he
  · rintro rfl y
    simp

theorem adelicTraceCharacter_nondegenerate (F : Type) [Field F] [NumberField F]
    (x : AdeleRing (𝓞 F) F) :
    (∀ y : AdeleRing (𝓞 F) F, adelicTraceCharacter F (x * y) = 1) ↔
      x = 0 := by
  classical
  constructor
  · intro h
    apply Prod.ext
    · funext v
      apply (archTraceCharacter_nondegenerate v (x.1 v)).mp
      intro z
      let y : AdeleRing (𝓞 F) F := (Pi.single v z, 0)
      have he := h y
      have hm : x * y =
          ((Pi.single v (x.1 v * z), 0) : AdeleRing (𝓞 F) F) := by
        apply Prod.ext
        · exact (Pi.single_mul_right z).symm
        · exact mul_zero _
      rw [hm, adelicTraceCharacter_arch_single] at he
      exact he
    · apply RestrictedProduct.ext
      intro v
      apply (localFiniteCharacter_nondegenerate F v (x.2 v)).mp
      intro z
      let a := fun w : HeightOneSpectrum (𝓞 F) => w.adicCompletionIntegers F
      let y : AdeleRing (𝓞 F) F := (0, RestrictedProduct.single a v z)
      have he := h y
      have hm : x * y =
          ((0, RestrictedProduct.single a v (x.2 v * z)) : AdeleRing (𝓞 F) F) := by
        apply Prod.ext
        · exact mul_zero _
        · exact (RestrictedProduct.mul_single a v z x.2).symm
      rw [hm, adelicTraceCharacter_finite_single] at he
      exact he
  · rintro rfl y
    simp

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Characters.RationalNormalizationAndIntegralModels
section






section

noncomputable section

open scoped RestrictedProduct

open IsDedekindDomain

namespace DedekindZetaZeroFree.RationalCharacterNormalization

instance instFactPrimeIntegralModelComparisonNatPrimes (p : Nat.Primes) : Fact p.1.Prime := ⟨p.2⟩

end DedekindZetaZeroFree.RationalCharacterNormalization

end

end

section

noncomputable section

open scoped NumberField Classical

open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree

instance instFactPrimeRationalNormalizationNatPrimes (p : Nat.Primes) : Fact p.1.Prime := ⟨p.2⟩

end DedekindZetaZeroFree

end

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Characters.TracePairingNondegeneracy
section






noncomputable section

open scoped NumberField
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree

variable (F : Type) [Field F] [NumberField F]

theorem localFiniteCharacter_left_nondegenerate (v : HeightOneSpectrum (𝓞 F))
    (x : v.adicCompletion F) (hx : x ≠ 0) :
    ∃ y : v.adicCompletion F, localFiniteCharacter F v (x * y) ≠ 1 := by
  have hn : (Module.finrank ℚ_[PlaceTraceAdapter.prime F v] (v.adicCompletion F) :
      ℚ_[PlaceTraceAdapter.prime F v]) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Module.finrank_pos
      (R := ℚ_[PlaceTraceAdapter.prime F v]) (M := v.adicCompletion F)))
  let t : ℚ_[PlaceTraceAdapter.prime F v] :=
    ((PlaceTraceAdapter.prime F v).1 : ℚ_[PlaceTraceAdapter.prime F v])⁻¹ /
      (Module.finrank ℚ_[PlaceTraceAdapter.prime F v] (v.adicCompletion F) :
        ℚ_[PlaceTraceAdapter.prime F v])
  refine ⟨x⁻¹ * algebraMap ℚ_[PlaceTraceAdapter.prime F v] (v.adicCompletion F) t, ?_⟩
  rw [← mul_assoc, mul_inv_cancel₀ hx, one_mul, localFiniteCharacter_apply]
  change rationalPadicCharacter (PlaceTraceAdapter.prime F v)
    (Algebra.trace ℚ_[PlaceTraceAdapter.prime F v] (v.adicCompletion F)
      (algebraMap ℚ_[PlaceTraceAdapter.prime F v] (v.adicCompletion F) t)) ≠ 1
  rw [Algebra.trace_algebraMap, nsmul_eq_mul]
  have ht : (Module.finrank ℚ_[PlaceTraceAdapter.prime F v] (v.adicCompletion F) :
      ℚ_[PlaceTraceAdapter.prime F v]) * t =
      ((PlaceTraceAdapter.prime F v).1 : ℚ_[PlaceTraceAdapter.prime F v])⁻¹ := by
    dsimp [t]
    exact mul_div_cancel₀ _ hn
  rw [ht]
  exact rationalPadicCharacter_inv_prime_ne_one (PlaceTraceAdapter.prime F v)

theorem localFiniteCharacter_right_nondegenerate (v : HeightOneSpectrum (𝓞 F))
    (y : v.adicCompletion F) (hy : y ≠ 0) :
    ∃ x : v.adicCompletion F, localFiniteCharacter F v (x * y) ≠ 1 := by
  obtain ⟨x, hx⟩ := localFiniteCharacter_left_nondegenerate F v y hy
  exact ⟨x, by simpa only [mul_comm] using hx⟩

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Characters.RationalTracePullback
section







noncomputable section

open scoped NumberField BigOperators Classical TensorProduct

open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree

variable (F : Type) [Field F] [NumberField F]

instance instFactPrimeTracePullbackNatPrimes (p : Nat.Primes) : Fact p.1.Prime := ⟨p.2⟩

end DedekindZetaZeroFree

end

end
