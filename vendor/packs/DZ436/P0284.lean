-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0238
public import Mathlib.NumberTheory.NumberField.InfiniteAdeleRing
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.RingTheory.DedekindDomain.SInteger
public import DZ436.P0248
public import DZ436.P0242
public import DZ436.P0249
public import Mathlib.Analysis.Fourier.FourierTransform

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.SupportedIdeleNormSurjectivity
section






set_option autoImplicit false

open NumberField IsDedekindDomain
open scoped NumberField

namespace DedekindZetaZeroFree

theorem supportedAt_le_relativeNorm_range
    (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] [FiniteDimensional F L] [IsAbelianGalois F L]
    (S_f : Finset (HeightOneSpectrum (𝓞 F)))
    (hSplit : ∀ v ∈ S_f, _root_.FinitePlaceSplitsCompletely (K := F) (L := L) v)
    (hAway : ∀ v ∉ S_f, _root_.ChosenFinitePlaceIsUnramified (K := F) (L := L) v)
    (hInf : ∀ w : InfinitePlace F,
      _root_.infiniteTensorNormSubgroup (K := F) (L := L) w = ⊤) :
    IdeleGroup.supportedAt (K := F) (S_f : Set (HeightOneSpectrum (𝓞 F))) ≤
      (RelativeIdeleGroup.norm F L).range := by
  intro u hu
  apply (_root_.mem_relativeIdeleNorm_range_iff_localTensorNorms
    (K := F) (L := L) u).2
  constructor
  · intro w
    rw [hInf w]
    exact Subgroup.mem_top _
  · intro v
    rw [_root_.finitePlaceLocalTensorNorm_range_eq_chosenLocalNormSubgroup
      (K := F) (L := L) v]
    by_cases hv : v ∈ S_f
    · rw [_root_.chosenFinitePlaceLocalNormSubgroup_eq_top_of_splitsCompletely
        (K := F) (L := L) v (hSplit v hv)]
      exact Subgroup.mem_top _
    · apply _root_.adicCompletionIntegerUnits_le_chosenFinitePlaceLocalNormSubgroup
        (K := F) (L := L) v (hAway v hv)
      exact (IdeleGroup.mem_supportedAt_iff
        (K := F) (S_f : Set (HeightOneSpectrum (𝓞 F))) u).mp hu v
          (by simpa using hv)

theorem ideleClassNorm_range_top_and_finrank_eq_one_of_supportedAt
    (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] [FiniteDimensional F L] [IsAbelianGalois F L]
    (S_f : Finset (HeightOneSpectrum (𝓞 F)))
    (hSplit : ∀ v ∈ S_f, _root_.FinitePlaceSplitsCompletely (K := F) (L := L) v)
    (hAway : ∀ v ∉ S_f, _root_.ChosenFinitePlaceIsUnramified (K := F) (L := L) v)
    (hInf : ∀ w : InfinitePlace F,
      _root_.infiniteTensorNormSubgroup (K := F) (L := L) w = ⊤)
    (hLarge :
      IdeleGroup.supportedAt (K := F) (S_f : Set (HeightOneSpectrum (𝓞 F))) ⊔
        IdeleGroup.principalSubgroup F = ⊤) :
    (_root_.ideleClassNorm F L).range = ⊤ ∧ Module.finrank F L = 1 := by
  have hRelative :
      (RelativeIdeleGroup.Cohomology.ideleClassNorm F L).range = ⊤ := by
    apply top_unique
    intro c _
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective
      (IdeleGroup.principalSubgroup F) c
    have ha : a ∈
        IdeleGroup.supportedAt (K := F) (S_f : Set (HeightOneSpectrum (𝓞 F))) ⊔
          IdeleGroup.principalSubgroup F := by
      rw [hLarge]
      exact Subgroup.mem_top _
    rcases Subgroup.mem_sup.mp ha with ⟨u, hu, q, hq, huq⟩
    obtain ⟨z, hz⟩ := supportedAt_le_relativeNorm_range
      F L S_f hSplit hAway hInf hu
    refine ⟨QuotientGroup.mk' (RelativeIdeleGroup.principalSubgroup F L) z, ?_⟩
    rw [RelativeIdeleGroup.Cohomology.ideleClassNorm_mk, hz]
    change QuotientGroup.mk' (IdeleGroup.principalSubgroup F) u =
      QuotientGroup.mk' (IdeleGroup.principalSubgroup F) a
    have hqOne : QuotientGroup.mk' (IdeleGroup.principalSubgroup F) q = 1 :=
      (QuotientGroup.eq_one_iff q).mpr hq
    rw [← huq, map_mul, hqOne]
    exact (mul_one (QuotientGroup.mk' (IdeleGroup.principalSubgroup F) u :
      IdeleClassGroup F)).symm
  have hOrdinary : (_root_.ideleClassNorm F L).range = ⊤ := by
    rw [_root_.ordinaryIdeleClassNorm_range_eq_relative (K := F) (L := L)]
    exact hRelative
  refine ⟨hOrdinary, ?_⟩
  rw [← GlobalClassFieldTheory.Reciprocity.ideleClassNorm_index_eq_finrank_abelian F L,
    hOrdinary, Subgroup.index_top]

end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Adeles.Lattices.SIntegerLocalProduct
section








noncomputable section

namespace DedekindZetaZeroFree

open NumberField IsDedekindDomain

abbrev SLocalProduct (F : Type*) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F))) :=
  InfiniteAdeleRing F × ((v : S) → v.1.adicCompletion F)

def sLocalDiagonal (F : Type*) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F))) :
    F →+* SLocalProduct F S :=
  algebraMap F (SLocalProduct F S)

@[simp] theorem sLocalDiagonal_infinite (F : Type*) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F)))
    (t : F) (v : InfinitePlace F) :
    (sLocalDiagonal F S t).1 v = algebraMap F v.Completion t := by
  simp only [sLocalDiagonal]
  rw [AbsoluteValue.Completion.algebraMap_def, WithAbs.algebraMap_right_apply,
    Algebra.algebraMap_self_apply]
  exact InfiniteAdeleRing.algebraMap_apply F t v

@[simp] theorem sLocalDiagonal_finite (F : Type*) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F))) (t : F) (v : S) :
    (sLocalDiagonal F S t).2 v = algebraMap F (v.1.adicCompletion F) t := by
  rfl

abbrev sIntegerRing (F : Type*) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F))) : Subring F :=
  ((S : Set (HeightOneSpectrum (RingOfIntegers F))).integer F).toSubring

private theorem valued_algebraMap_adicCompletion (F : Type*) [Field F] [NumberField F]
    (v : HeightOneSpectrum (RingOfIntegers F)) (t : F) :
    Valued.v (algebraMap F (v.adicCompletion F) t) = v.valuation F t := by
  rw [show algebraMap F (v.adicCompletion F) t = (t : v.adicCompletion F) from rfl]
  exact IsDedekindDomain.HeightOneSpectrum.adicCompletion.valued_coe F v t

private theorem mem_sIntegerRing_iff_valuation (F : Type*) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F))) (t : F) :
    t ∈ sIntegerRing F S ↔
      ∀ v : HeightOneSpectrum (RingOfIntegers F), v ∉ S → v.valuation F t ≤ 1 := by
  rw [sIntegerRing, Set.integer_eq]
  simp only [Subring.mem_iInf, ValuationSubring.mem_toSubring, Valuation.mem_valuationSubring_iff,
    Finset.mem_coe]

theorem mem_sIntegerRing_iff (F : Type*) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F))) (t : F) :
    t ∈ sIntegerRing F S ↔
      ∀ v : HeightOneSpectrum (RingOfIntegers F), v ∉ S →
        algebraMap F (v.adicCompletion F) t ∈ v.adicCompletionIntegers F := by
  rw [mem_sIntegerRing_iff_valuation]
  constructor
  · intro h v hv
    rw [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers,
      valued_algebraMap_adicCompletion]
    exact h v hv
  · intro h v hv
    have := h v hv
    rwa [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers,
      valued_algebraMap_adicCompletion] at this

def sIntegerDiagonal (F : Type*) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F))) :
    sIntegerRing F S →+* SLocalProduct F S :=
  (sLocalDiagonal F S).comp (sIntegerRing F S).subtype

@[simp] theorem sIntegerDiagonal_apply (F : Type*) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F))) (t : sIntegerRing F S) :
    sIntegerDiagonal F S t = sLocalDiagonal F S (t : F) := by
  rfl

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Characters.SLocalTraceRestriction
section







noncomputable section

open scoped NumberField BigOperators Classical
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree

variable (F : Type) [Field F] [NumberField F]
variable (S : Finset (HeightOneSpectrum (𝓞 F)))

def zeroExtendS : SLocalProduct F S →+ AdeleRing (𝓞 F) F where
  toFun x := (x.1, ∑ v : S, RestrictedProduct.single
    (fun w : HeightOneSpectrum (𝓞 F) => w.adicCompletionIntegers F) v.1 (x.2 v))
  map_zero' := by
    apply Prod.ext
    · rfl
    · change (∑ v : S, RestrictedProduct.single
        (fun w : HeightOneSpectrum (𝓞 F) => w.adicCompletionIntegers F) v.1 0) = 0
      simp
  map_add' := by
    intro x y
    apply Prod.ext
    · rfl
    · change (∑ v : S, RestrictedProduct.single
        (fun w : HeightOneSpectrum (𝓞 F) => w.adicCompletionIntegers F) v.1
        (x.2 v + y.2 v)) = _ + _
      simp only [RestrictedProduct.single_add, Finset.sum_add_distrib]
      rfl

@[simp] theorem zeroExtendS_infinite (x : SLocalProduct F S) (v : InfinitePlace F) :
    (zeroExtendS F S x).1 v = x.1 v := by
  rfl

@[simp] theorem zeroExtendS_finite (x : SLocalProduct F S) (v : S) :
    (zeroExtendS F S x).2 v.1 = x.2 v := by
  change (∑ w : S, RestrictedProduct.single
    (fun u : HeightOneSpectrum (𝓞 F) => u.adicCompletionIntegers F) w.1 (x.2 w)) v.1 = _
  rw [show (∑ w : S, RestrictedProduct.single
      (fun u : HeightOneSpectrum (𝓞 F) => u.adicCompletionIntegers F) w.1 (x.2 w)) v.1 =
      ∑ w : S, (RestrictedProduct.single
        (fun u : HeightOneSpectrum (𝓞 F) => u.adicCompletionIntegers F) w.1 (x.2 w)) v.1
    from map_sum (RestrictedProduct.evalAddMonoidHom _ v.1) _ _]
  rw [Finset.sum_eq_single v]
  · exact RestrictedProduct.single_eq_same _ _ _
  · intro w hw hne
    exact RestrictedProduct.single_eq_of_ne _ _ (fun h => hne (Subtype.ext h.symm))
  · simp

@[simp] theorem zeroExtendS_finite_of_not_mem (x : SLocalProduct F S)
    (v : HeightOneSpectrum (𝓞 F)) (hv : v ∉ S) :
    (zeroExtendS F S x).2 v = 0 := by
  change (∑ w : S, RestrictedProduct.single
    (fun u : HeightOneSpectrum (𝓞 F) => u.adicCompletionIntegers F) w.1 (x.2 w)) v = 0
  rw [show (∑ w : S, RestrictedProduct.single
      (fun u : HeightOneSpectrum (𝓞 F) => u.adicCompletionIntegers F) w.1 (x.2 w)) v =
      ∑ w : S, (RestrictedProduct.single
        (fun u : HeightOneSpectrum (𝓞 F) => u.adicCompletionIntegers F) w.1 (x.2 w)) v
    from map_sum (RestrictedProduct.evalAddMonoidHom _ v) _ _]
  apply Finset.sum_eq_zero
  intro w hw
  exact RestrictedProduct.single_eq_of_ne _ _ (fun h => hv (h ▸ w.2))

private theorem continuous_finite_single (v : HeightOneSpectrum (𝓞 F)) :
    Continuous (RestrictedProduct.single
      (fun w : HeightOneSpectrum (𝓞 F) => w.adicCompletionIntegers F) v) := by
  let t : v.adicCompletion F → RestrictedProduct
      (fun w : HeightOneSpectrum (𝓞 F) => w.adicCompletion F)
      (fun w : HeightOneSpectrum (𝓞 F) => (w.adicCompletionIntegers F : Set (w.adicCompletion F)))
      (Filter.principal {v}ᶜ) :=
    fun z => ⟨Pi.single v z, by
      intro w hw
      have hwv : w ≠ v := hw
      change Pi.single v z w ∈ w.adicCompletionIntegers F
      rw [Pi.single_eq_of_ne hwv]
      exact (w.adicCompletionIntegers F).zero_mem⟩
  have ht : Continuous t := by
    apply RestrictedProduct.continuous_rng_of_principal.mpr
    apply continuous_pi
    intro w
    change Continuous (fun z : v.adicCompletion F => Pi.single v z w)
    by_cases hw : w = v
    · subst w
      rw [show (fun z : v.adicCompletion F => Pi.single v z v) = id from
        funext (fun z => Pi.single_eq_same v z)]
      exact continuous_id
    · simpa only [Pi.single_eq_of_ne hw] using
        (continuous_const : Continuous (fun _ : v.adicCompletion F => (0 : w.adicCompletion F)))
  have h : Filter.cofinite ≤ Filter.principal ({v}ᶜ : Set (HeightOneSpectrum (𝓞 F))) := by
    simp
  exact (RestrictedProduct.continuous_inclusion h).comp ht

theorem continuous_zeroExtendS :
    Continuous (zeroExtendS F S : SLocalProduct F S → AdeleRing (𝓞 F) F) := by
  change Continuous (fun x : SLocalProduct F S => (x.1, ∑ v : S,
    RestrictedProduct.single
      (fun w : HeightOneSpectrum (𝓞 F) => w.adicCompletionIntegers F) v.1 (x.2 v)))
  letI : ContinuousAdd (RestrictedProduct
      (fun w : HeightOneSpectrum (𝓞 F) => w.adicCompletion F)
      (fun w : HeightOneSpectrum (𝓞 F) => (w.adicCompletionIntegers F : Set (w.adicCompletion F)))
      Filter.cofinite) := inferInstanceAs (ContinuousAdd (FiniteAdeleRing (𝓞 F) F))
  apply Continuous.prodMk continuous_fst
  apply continuous_finsetSum
  intro v hv
  exact (continuous_finite_single F v.1).comp ((continuous_apply v).comp continuous_snd)

def sLocalTraceCharacter : AddChar (SLocalProduct F S) Circle :=
  (adelicTraceCharacter F).compAddMonoidHom (zeroExtendS F S)

theorem sLocalTraceCharacter_zeroExtend (x : SLocalProduct F S) :
    sLocalTraceCharacter F S x = adelicTraceCharacter F (zeroExtendS F S x) := by
  rfl

theorem sLocalTraceCharacter_apply (x : SLocalProduct F S) :
    sLocalTraceCharacter F S x =
      (∏ v : InfinitePlace F, archTraceCharacter v (x.1 v)) *
        (∏ v : S, localFiniteCharacter F v.1 (x.2 v)) := by
  rw [sLocalTraceCharacter_zeroExtend, adelicTraceCharacter_apply]
  simp only [zeroExtendS_infinite]
  congr 1
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := S) (by
    intro v hv
    by_contra hvm
    have hzero := zeroExtendS_finite_of_not_mem F S x v hvm
    exact hv (by
      dsimp only
      rw [hzero]
      exact (localFiniteCharacter F v).map_zero_eq_one))]
  rw [← Finset.prod_coe_sort]
  apply Finset.prod_congr rfl
  intro v hv
  rw [zeroExtendS_finite]

theorem continuous_sLocalTraceCharacter :
    Continuous (sLocalTraceCharacter F S : SLocalProduct F S → Circle) := by
  exact (continuous_adelicTraceCharacter F).comp (continuous_zeroExtendS F S)

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Characters.SIntegerTraceAnnihilation
section







noncomputable section

open scoped NumberField
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree

variable (F : Type) [Field F] [NumberField F]
variable (S : Finset (HeightOneSpectrum (𝓞 F)))

theorem sLocalTraceCharacter_sIntegerDiagonal_eq_one
    (hS : localDifferentSupport F ⊆ (S : Set (HeightOneSpectrum (𝓞 F))))
    (t : sIntegerRing F S) :
    sLocalTraceCharacter F S (sIntegerDiagonal F S t) = 1 := by

  have hfinite : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S →
      localFiniteCharacter F v (algebraMap F (v.adicCompletion F) (t : F)) = 1 :=
    fun v hv =>
      localFiniteCharacter_eq_one_of_mem_integers F v _
        ((mem_sIntegerRing_iff F S (t : F)).1 t.2 v hv)

  have hsub : Function.mulSupport
      (fun v : HeightOneSpectrum (𝓞 F) =>
        localFiniteCharacter F v (algebraMap F (v.adicCompletion F) (t : F)))
      ⊆ (S : Set (HeightOneSpectrum (𝓞 F))) :=
    Function.mulSupport_subset_iff'.2 fun v hv => hfinite v hv
  have hfin :
      (∏ᶠ v : HeightOneSpectrum (𝓞 F),
        localFiniteCharacter F v (algebraMap F (v.adicCompletion F) (t : F))) =
      ∏ v ∈ S, localFiniteCharacter F v (algebraMap F (v.adicCompletion F) (t : F)) :=
    finprod_eq_prod_of_mulSupport_subset _ hsub
  have hcoe :
      (∏ v : S, localFiniteCharacter F v.1 (algebraMap F (v.1.adicCompletion F) (t : F))) =
      ∏ v ∈ S, localFiniteCharacter F v (algebraMap F (v.adicCompletion F) (t : F)) :=
    (Finset.prod_subtype S (fun _ => Iff.rfl)
      (fun w => localFiniteCharacter F w (algebraMap F (w.adicCompletion F) (t : F)))).symm
  have hdiag := traceCharacter_diagonal_product_formula F (t : F)
  rw [sLocalTraceCharacter_apply]
  simp only [sIntegerDiagonal_apply, sLocalDiagonal_infinite, sLocalDiagonal_finite]
  rw [hcoe, ← hfin]
  exact hdiag

theorem sLocalTraceCharacter_sIntegerDiagonal_mul_eq_one
    (hS : localDifferentSupport F ⊆ (S : Set (HeightOneSpectrum (𝓞 F))))
    (m n : sIntegerRing F S) :
    sLocalTraceCharacter F S
      (sIntegerDiagonal F S m * sIntegerDiagonal F S n) = 1 := by
  rw [← map_mul]
  exact sLocalTraceCharacter_sIntegerDiagonal_eq_one F S hS (m * n)

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Archimedean.MixedEmbeddingComparison
section







noncomputable section

namespace DedekindZetaZeroFree

theorem sArchModel_comparison (F : Type*) [Field F] [NumberField F] :
    Continuous (NumberField.InfiniteAdeleRing.ringEquiv_mixedSpace F) ∧
      Continuous (NumberField.InfiniteAdeleRing.ringEquiv_mixedSpace F).symm ∧
      ∀ x : F,
        NumberField.InfiniteAdeleRing.ringEquiv_mixedSpace F
            ((algebraMap F (NumberField.InfiniteAdeleRing F)) x) =
          NumberField.mixedEmbedding F x := by
  classical
  let e : NumberField.InfiniteAdeleRing F ≃ₜ NumberField.mixedEmbedding.mixedSpace F :=
    (Homeomorph.piEquivPiSubtypeProd (fun v : NumberField.InfinitePlace F => v.IsReal)
      (fun v => v.Completion)).trans
      (Homeomorph.prodCongr
        (Homeomorph.piCongrRight fun v =>
          (NumberField.InfinitePlace.Completion.isometryEquivRealOfIsReal v.2).toHomeomorph)
        ((Homeomorph.piCongrRight fun v =>
          (NumberField.InfinitePlace.Completion.isometryEquivComplexOfIsComplex
            (NumberField.InfinitePlace.not_isReal_iff_isComplex.mp v.2)).toHomeomorph).trans
          (Homeomorph.piCongrLeft (Y := fun _ => ℂ)
            (Equiv.subtypeEquivRight fun _ =>
              NumberField.InfinitePlace.not_isReal_iff_isComplex))))
  refine ⟨?_, ?_, ?_⟩
  · exact e.continuous
  · exact e.symm.continuous
  · intro x
    exact (NumberField.InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp F).symm

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Characters.RationalFrequencyNontriviality
section







noncomputable section

open scoped NumberField Classical
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree

variable (F : Type) [Field F] [NumberField F]

def adelicRationalFrequencyCharacter (t : F) :
    AddChar (AdeleRing (𝓞 F) F) Circle :=
  (adelicTraceCharacter F).compAddMonoidHom
    (AddMonoidHom.mulLeft (algebraMap F (AdeleRing (𝓞 F) F) t))

theorem continuous_adelicRationalFrequencyCharacter (t : F) :
    Continuous (adelicRationalFrequencyCharacter F t :
      AdeleRing (𝓞 F) F → Circle) := by
  exact (continuous_adelicTraceCharacter F).comp (continuous_const.mul continuous_id)

theorem adelicRationalFrequencyCharacter_diagonal (t a : F) :
    adelicRationalFrequencyCharacter F t
      (algebraMap F (AdeleRing (𝓞 F) F) a) = 1 := by
  change adelicTraceCharacter F (algebraMap F (AdeleRing (𝓞 F) F) t *
    algebraMap F (AdeleRing (𝓞 F) F) a) = 1
  rw [← map_mul]
  exact adelicTraceCharacter_diagonal F (t * a)

def adelicRationalFrequencyQuotientCharacter (t : F) :
    AddChar (AdeleRing (𝓞 F) F ⧸ AdeleRing.principalSubgroup (𝓞 F) F) Circle := by
  exact AddChar.toAddMonoidHomEquiv.symm
    (QuotientAddGroup.lift (AdeleRing.principalSubgroup (𝓞 F) F)
      (adelicRationalFrequencyCharacter F t).toAddMonoidHom (by
        rintro x ⟨a, rfl⟩
        exact adelicRationalFrequencyCharacter_diagonal F t a))

theorem adelicRationalFrequencyQuotientCharacter_mk (t : F)
    (x : AdeleRing (𝓞 F) F) :
    adelicRationalFrequencyQuotientCharacter F t
      (QuotientAddGroup.mk' (AdeleRing.principalSubgroup (𝓞 F) F) x) =
        adelicTraceCharacter F (algebraMap F (AdeleRing (𝓞 F) F) t * x) := by
  rfl

theorem continuous_adelicRationalFrequencyQuotientCharacter (t : F) :
    Continuous (adelicRationalFrequencyQuotientCharacter F t :
      (AdeleRing (𝓞 F) F ⧸ AdeleRing.principalSubgroup (𝓞 F) F) → Circle) := by
  apply (QuotientAddGroup.isQuotientMap_mk
    (AdeleRing.principalSubgroup (𝓞 F) F)).continuous_iff.mpr
  exact continuous_adelicRationalFrequencyCharacter F t

theorem adelicRationalFrequencyQuotientCharacter_eq_one_iff (t : F) :
    adelicRationalFrequencyQuotientCharacter F t = 1 ↔ t = 0 := by
  constructor
  · intro h
    have ht : algebraMap F (AdeleRing (𝓞 F) F) t = 0 := by
      apply (adelicTraceCharacter_nondegenerate F _).mp
      intro x
      have he := congrArg (fun χ => χ
        (QuotientAddGroup.mk' (AdeleRing.principalSubgroup (𝓞 F) F) x)) h
      simpa only [adelicRationalFrequencyQuotientCharacter_mk, AddChar.one_apply] using he
    exact (map_eq_zero (algebraMap F (AdeleRing (𝓞 F) F))).mp ht
  · rintro rfl
    apply AddChar.ext
    intro x
    induction x using QuotientAddGroup.induction_on with
    | H x =>
      change adelicRationalFrequencyQuotientCharacter F 0
        (QuotientAddGroup.mk' (AdeleRing.principalSubgroup (𝓞 F) F) x) = 1
      rw [adelicRationalFrequencyQuotientCharacter_mk]
      simp

theorem adelicRationalFrequencyQuotientCharacter_ne_one_iff (t : F) :
    adelicRationalFrequencyQuotientCharacter F t ≠ 1 ↔ t ≠ 0 := by
  exact not_congr (adelicRationalFrequencyQuotientCharacter_eq_one_iff F t)

theorem adelicRationalFrequencyQuotientCharacter_one :
    adelicRationalFrequencyQuotientCharacter F 1 =
      adelicTraceQuotientCharacter F := by
  apply AddChar.ext
  intro x
  induction x using QuotientAddGroup.induction_on with
  | H x =>
    change adelicRationalFrequencyQuotientCharacter F 1
      (QuotientAddGroup.mk' (AdeleRing.principalSubgroup (𝓞 F) F) x) =
        adelicTraceQuotientCharacter F
          (QuotientAddGroup.mk' (AdeleRing.principalSubgroup (𝓞 F) F) x)
    rw [adelicRationalFrequencyQuotientCharacter_mk, adelicTraceQuotientCharacter_mk]
    simp

theorem adelicTraceQuotientCharacter_ne_one :
    adelicTraceQuotientCharacter F ≠ 1 := by
  rw [← adelicRationalFrequencyQuotientCharacter_one,
    adelicRationalFrequencyQuotientCharacter_ne_one_iff]
  exact one_ne_zero

end DedekindZetaZeroFree

end

section

noncomputable section

open scoped NumberField Classical
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree

variable (F : Type) [Field F] [NumberField F]

theorem adelicTraceCharacter_ne_one :
    adelicTraceCharacter F ≠ 1 := by
  intro h
  have hz : (1 : AdeleRing (𝓞 F) F) = 0 := by
    apply (adelicTraceCharacter_nondegenerate F 1).mp
    intro y
    simp [h]
  exact one_ne_zero hz

end DedekindZetaZeroFree

end
end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Fourier.LocalFields.BallAnnihilators
section








noncomputable section

open scoped NumberField Classical WithZero Topology
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree

variable (F : Type) [Field F] [NumberField F]

theorem localDifferent_ne_bot (v : HeightOneSpectrum (𝓞 F)) :
    localDifferent F v ≠ ⊥ := by
  exact RamificationTheory.DiscreteValuationField.ValuedExtension.differentIdealOfFiniteSeparable_ne_bot
    (LocalConductor.base F v) (LocalConductor.target F v)

theorem exists_localDifferentExponent (v : HeightOneSpectrum (𝓞 F)) :
    ∃ d : ℕ, localDifferent F v =
      IsLocalRing.maximalIdeal (LocalConductor.target F v).valuationSubring ^ d := by
  letI := (LocalConductor.target F v).valuationSubring_isDiscreteValuationRing
  exact exists_maximalIdeal_pow_eq_of_principal _ (inferInstance) _ (localDifferent_ne_bot F v)

def localDifferentExponent (v : HeightOneSpectrum (𝓞 F)) : ℕ :=
  Classical.choose (exists_localDifferentExponent F v)

theorem localDifferent_eq_maximalIdeal_pow (v : HeightOneSpectrum (𝓞 F)) :
    localDifferent F v =
      IsLocalRing.maximalIdeal (LocalConductor.target F v).valuationSubring ^
        localDifferentExponent F v := by
  exact Classical.choose_spec (exists_localDifferentExponent F v)

def localDifferentNorm (v : HeightOneSpectrum (𝓞 F)) : ℕ :=
  Ideal.absNorm v.asIdeal ^ localDifferentExponent F v

 def re (v : HeightOneSpectrum (𝓞 F)) :
    (LocalConductor.target F v).valuationSubring ≃+* Valued.integer (v.adicCompletion F) where
  toFun x := ⟨x, (Set.ext_iff.mp (LocalConductor.target_integerRing_eq F v) x).mp x.property⟩
  invFun x := ⟨x, (Set.ext_iff.mp (LocalConductor.target_integerRing_eq F v) x).mpr x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
private theorem inte (v : HeightOneSpectrum (𝓞 F)) :
    (Valued.v : Valuation (v.adicCompletion F) ℤᵐ⁰).Integers (LocalConductor.target F v).valuationSubring where
  hom_inj := Subtype.val_injective
  map_le_one x := (re F v x).property
  exists_of_le_one {x} hx := ⟨(re F v).symm ⟨x,hx⟩,rfl⟩
 def pi (v : HeightOneSpectrum (𝓞 F)) : (LocalConductor.target F v).valuationSubring :=
  (re F v).symm ⟨finiteCompletionUniformizer F v, by
    change Valued.v (finiteCompletionUniformizer F v) ≤ 1
    simp [finiteCompletionUniformizer_valuation]⟩
private theorem pi_irr (v : HeightOneSpectrum (𝓞 F)) : Irreducible (pi F v) := by
  apply IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal (pi F v)
  · exact fun h => finiteCompletionUniformizer_ne_zero F v (congrArg Subtype.val h)
  · ext a
    rw [← SetLike.mem_coe (p := Ideal.span {pi F v}),
      Valuation.Integers.coe_span_singleton_eq_setOfPred_le_v_algebraMap (inte F v)]
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, (inte F v).isUnit_iff_valuation_eq_one]
    change Valued.v (a : v.adicCompletion F) ≠ 1 ↔ Valued.v (a : v.adicCompletion F) ≤ Valued.v (finiteCompletionUniformizer F v)
    rw [finiteCompletionUniformizer_valuation]
    have ha : Valued.v (a : v.adicCompletion F) ≤ 1 := (inte F v).map_le_one a
    generalize Valued.v (a : v.adicCompletion F) = g at *
    induction g using WithZero.expRecOn with
    | zero => simp
    | exp i =>
      have hi : i ≤ 0 := by simpa using ha
      have hh : WithZero.exp i ≠ 1 ↔ i < 0 := by
        rw [ne_iff_lt_iff_le.mpr ha]
        simp
      rw [hh, WithZero.exp_le_exp]
      omega
private theorem pow_mem (v : HeightOneSpectrum (𝓞 F)) (d : ℕ) (a : (LocalConductor.target F v).valuationSubring) :
    a ∈ IsLocalRing.maximalIdeal (LocalConductor.target F v).valuationSubring ^ d ↔
    (a : v.adicCompletion F) ∈ finiteCompletionBall F v d := by
  letI := (LocalConductor.target F v).valuationSubring_isDiscreteValuationRing
  rw [← SetLike.mem_coe, (inte F v).maximalIdeal_pow_eq_setOfPred_le_v_algebraMap_pow (pi_irr F v)]
  change Valued.v (a : v.adicCompletion F) ≤ Valued.v (finiteCompletionUniformizer F v) ^ d ↔ _
  rw [finiteCompletionUniformizer_valuation, ← WithZero.exp_nsmul]
  simp
private theorem coe_pow (v : HeightOneSpectrum (𝓞 F)) (d : ℕ) :
    (IsLocalization.coeSubmodule (v.adicCompletion F)
      (IsLocalRing.maximalIdeal (LocalConductor.target F v).valuationSubring ^ d) : Set (v.adicCompletion F)) =
    (finiteCompletionBall F v d : Set (v.adicCompletion F)) := by
  ext x
  change x ∈ IsLocalization.coeSubmodule (v.adicCompletion F)
    (IsLocalRing.maximalIdeal (LocalConductor.target F v).valuationSubring ^ d) ↔
    x ∈ finiteCompletionBall F v d
  rw [IsLocalization.mem_coeSubmodule]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact (pow_mem F v d a).mp ha
  · intro hx
    have h0 : x ∈ finiteCompletionBall F v 0 :=
      ((finiteCompletionBall_le_iff F v 0 d).mpr (by omega)) hx
    have ha : x ∈ v.adicCompletionIntegers F := by
      rw [finiteCompletionBall_zero] at h0
      exact h0
    let a := (re F v).symm ⟨x,ha⟩
    exact ⟨a, (pow_mem F v d a).mpr hx, rfl⟩
private theorem inv_pow (v : HeightOneSpectrum (𝓞 F)) (d : ℕ) :
    ((1 / IsLocalization.coeSubmodule (v.adicCompletion F)
      (IsLocalRing.maximalIdeal (LocalConductor.target F v).valuationSubring ^ d) :
      Submodule (LocalConductor.target F v).valuationSubring (v.adicCompletion F)) : Set (v.adicCompletion F)) =
    (finiteCompletionBall F v (-(d : ℤ)) : Set (v.adicCompletion F)) := by
  have h1 (x : v.adicCompletion F) :
      x ∈ (1 : Submodule (LocalConductor.target F v).valuationSubring (v.adicCompletion F)) ↔
      x ∈ finiteCompletionBall F v 0 := by
    rw [Submodule.mem_one]
    constructor
    · rintro ⟨a,rfl⟩
      exact (inte F v).map_le_one a
    · intro hx
      exact (inte F v).exists_of_le_one hx
  ext x
  change x ∈ (1 / IsLocalization.coeSubmodule (v.adicCompletion F)
    (IsLocalRing.maximalIdeal (LocalConductor.target F v).valuationSubring ^ d) :
    Submodule (LocalConductor.target F v).valuationSubring (v.adicCompletion F)) ↔
    x ∈ finiteCompletionBall F v (-(d : ℤ))
  rw [Submodule.mem_div_iff_forall_mul_mem]
  simp_rw [h1]
  change (∀ y, y ∈ IsLocalization.coeSubmodule (v.adicCompletion F)
    (IsLocalRing.maximalIdeal (LocalConductor.target F v).valuationSubring ^ d) →
    x * y ∈ finiteCompletionBall F v 0) ↔ _
  simp_rw [← SetLike.mem_coe, coe_pow]
  constructor
  · intro h
    have hh := h (finiteCompletionUniformizer F v ^ (d : ℤ))
      (by simpa using finiteCompletionUniformizer_mul_mem_ball F v d 1)
    change Valued.v (x * finiteCompletionUniformizer F v ^ (d : ℤ)) ≤ 1 at hh
    rw [map_mul, map_zpow₀, finiteCompletionUniformizer_valuation, ← WithZero.exp_zsmul] at hh
    simp only [zsmul_eq_mul, mul_neg, mul_one] at hh
    have hh' := (le_inv_mul_iff₀' WithZero.exp_pos).mpr hh
    simpa [← WithZero.exp_neg] using hh'
  · intro hx y hy
    change Valued.v x ≤ WithZero.exp (-(-(d : ℤ))) at hx
    change Valued.v y ≤ WithZero.exp (-(d : ℤ)) at hy
    change Valued.v (x * y) ≤ 1
    rw [map_mul]
    have h := mul_le_mul' hx hy
    simpa [← WithZero.exp_add] using h

theorem localFiniteAnnihilator_finiteCompletionBall
    (v : HeightOneSpectrum (𝓞 F)) (n : ℤ) :
    localFiniteAnnihilator F v (finiteCompletionBall F v n) =
      finiteCompletionBall F v (-n - (localDifferentExponent F v : ℤ)) := by
  have hc : localIntegerAnnihilator F v =
      (finiteCompletionBall F v (-(localDifferentExponent F v : ℤ)) : Set (v.adicCompletion F)) := by
    rw [localIntegerAnnihilator_eq_inverse_different, localDifferent_eq_maximalIdeal_pow, inv_pow]
  ext y
  have hs : y ∈ localFiniteAnnihilator F v (finiteCompletionBall F v n) ↔
      finiteCompletionUniformizer F v ^ n * y ∈ localIntegerAnnihilator F v := by
    rw [mem_localFiniteAnnihilator]
    change (∀ u, u ∈ finiteCompletionBall F v n → localFiniteCharacter F v (u * y) = 1) ↔
      ∀ a, a ∈ v.adicCompletionIntegers F →
        localFiniteCharacter F v ((finiteCompletionUniformizer F v ^ n * y) * a) = 1
    constructor
    · intro h a ha
      have hmem : finiteCompletionUniformizer F v ^ n * a ∈ finiteCompletionBall F v n := by
        rw [← SetLike.mem_coe, finiteCompletionBall_eq_uniformizer_image F v _
          (finiteCompletionUniformizer_valuation F v)]
        exact ⟨a,ha,rfl⟩
      simpa [mul_assoc, mul_comm, mul_left_comm] using h _ hmem
    · intro h u hu
      obtain ⟨a,ha,rfl⟩ := (Set.ext_iff.mp
        (finiteCompletionBall_eq_uniformizer_image F v _
          (finiteCompletionUniformizer_valuation F v) n) u).mp hu
      simpa [mul_assoc, mul_comm, mul_left_comm] using h a ha
  rw [hs, hc]
  change Valued.v (finiteCompletionUniformizer F v ^ n * y) ≤
    WithZero.exp (-(-(localDifferentExponent F v : ℤ))) ↔ _
  rw [map_mul, map_zpow₀, finiteCompletionUniformizer_valuation, ← WithZero.exp_zsmul]
  simp only [zsmul_eq_mul, mul_neg, mul_one]
  rw [← le_inv_mul_iff₀ WithZero.exp_pos, ← WithZero.exp_neg, ← WithZero.exp_add]
  simp [add_comm]

theorem localFiniteAnnihilator_localFiniteAnnihilator_finiteCompletionBall
    (v : HeightOneSpectrum (𝓞 F)) (n : ℤ) :
    localFiniteAnnihilator F v
        (localFiniteAnnihilator F v (finiteCompletionBall F v n)) =
      finiteCompletionBall F v n := by
  rw [localFiniteAnnihilator_finiteCompletionBall, localFiniteAnnihilator_finiteCompletionBall]
  congr 1
  omega

theorem isLocallyConstant_localFiniteCharacter (v : HeightOneSpectrum (𝓞 F)) :
    IsLocallyConstant (localFiniteCharacter F v : v.adicCompletion F → Circle) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have hn : {y : v.adicCompletion F | y - x ∈ finiteCompletionBall F v 0} ∈ 𝓝 x :=
    (isOpen_finiteCompletionBall_coset F v x 0).mem_nhds (by simp)
  filter_upwards [hn] with y hy
  have hi : y - x ∈ v.adicCompletionIntegers F := by
    rw [finiteCompletionBall_zero] at hy
    exact hy
  have ht := localFiniteCharacter_eq_one_of_mem_integers F v (y - x) hi
  have he := localFiniteCharacter_add F v (y - x) x
  simpa [ht] using he

theorem isLocallyConstant_localFiniteCharacter_neg_mul
    (v : HeightOneSpectrum (𝓞 F)) (b : v.adicCompletion F) :
    IsLocallyConstant (fun y : v.adicCompletion F =>
      (localFiniteCharacter F v (-b * y) : ℂ)) := by
  exact ((isLocallyConstant_localFiniteCharacter F v).comp_continuous
    (by fun_prop : Continuous (fun y : v.adicCompletion F => -b * y))).comp
    (fun z : Circle => (z : ℂ))

theorem localDifferentExponent_eq_zero_of_not_mem
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hS : localDifferentSupport F ⊆ (S : Set (HeightOneSpectrum (𝓞 F))))
    (v : HeightOneSpectrum (𝓞 F)) (hv : v ∉ S) :
    localDifferentExponent F v = 0 := by
  have hv' : ¬v.asIdeal ∣ differentIdeal ℤ (𝓞 F) := by
    intro h
    exact hv (hS h)
  have heq := localDifferent_eq_maximalIdeal_pow F v
  rw [localDifferent_eq_top_of_not_dvd_different F v hv'] at heq
  have h := (Ideal.pow_eq_top_iff.mp heq.symm)
  rcases h with hh | hh
  · exact False.elim ((IsLocalRing.maximalIdeal.isMaximal _).ne_top hh)
  · exact hh

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Lattices.ArchimedeanIntegerLattice
section






noncomputable section

open scoped NumberField

namespace DedekindZetaZeroFree

 def archHomeomorph (F : Type*) [Field F] [NumberField F] :
    NumberField.InfiniteAdeleRing F ≃ₜ NumberField.mixedEmbedding.mixedSpace F :=
  { (NumberField.InfiniteAdeleRing.ringEquiv_mixedSpace F).toEquiv with
    continuous_toFun := (sArchModel_comparison F).1
    continuous_invFun := (sArchModel_comparison F).2.1 }

private theorem mixedInteger_mem (F : Type*) [Field F] [NumberField F]
    (x : NumberField.mixedEmbedding.mixedSpace F) :
    x ∈ NumberField.mixedEmbedding.integerLattice F ↔
      ∃ a : 𝓞 F, NumberField.mixedEmbedding F (a : F) = x := by
  rfl

theorem sArchDomain_exists (F : Type*) [Field F] [NumberField F] :
    ∃ B W : Set (NumberField.InfiniteAdeleRing F),
      IsCompact B ∧ IsOpen W ∧ (0 : NumberField.InfiniteAdeleRing F) ∈ W ∧
      (∀ x : NumberField.InfiniteAdeleRing F, ∃ a : 𝓞 F,
        x - algebraMap F (NumberField.InfiniteAdeleRing F) (a : F) ∈ B) ∧
      (∀ a : 𝓞 F,
        algebraMap F (NumberField.InfiniteAdeleRing F) (a : F) ∈ W ↔ a = 0) := by
  classical
  let e := archHomeomorph F
  let L := NumberField.mixedEmbedding.integerLattice F
  have hzero : IsOpen ({0} : Set L) := isOpen_discrete _
  obtain ⟨U, hU, hUzero⟩ := isOpen_induced_iff.mp hzero
  refine ⟨e.symm '' parallelepiped (NumberField.mixedEmbedding.latticeBasis F),
    e ⁻¹' U, ?_, hU.preimage e.continuous, ?_, ?_, ?_⟩
  · exact (NumberField.mixedEmbedding.latticeBasis F).parallelepiped.isCompact.image
      e.symm.continuous
  · have hz : (0 : NumberField.mixedEmbedding.mixedSpace F) ∈ U := by
      have : (0 : L) ∈ Subtype.val ⁻¹' U := by
        rw [hUzero]
        exact Set.mem_singleton 0
      exact this
    change NumberField.InfiniteAdeleRing.ringEquiv_mixedSpace F 0 ∈ U
    rw [map_zero]
    exact hz
  · intro x
    obtain ⟨v, hv, _⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain
      (NumberField.mixedEmbedding.latticeBasis F) (e x)
    have hvL : (v : NumberField.mixedEmbedding.mixedSpace F) ∈ L :=
      (NumberField.mixedEmbedding.mem_span_latticeBasis F).mp v.property
    obtain ⟨a, ha⟩ := (mixedInteger_mem F _).mp hvL
    refine ⟨-a, ?_⟩
    refine ⟨(v : NumberField.mixedEmbedding.mixedSpace F) + e x,
      ZSpan.fundamentalDomain_subset_parallelepiped _ hv, ?_⟩
    apply e.injective
    rw [e.apply_symm_apply]
    change _ = NumberField.InfiniteAdeleRing.ringEquiv_mixedSpace F
      (x - algebraMap F (NumberField.InfiniteAdeleRing F) ((-a : 𝓞 F) : F))
    change _ = NumberField.InfiniteAdeleRing.ringEquiv_mixedSpace F
      (x - algebraMap F (NumberField.InfiniteAdeleRing F)
        (algebraMap (𝓞 F) F (-a)))
    rw [map_neg, map_neg, sub_neg_eq_add, map_add,
      ← NumberField.InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp]
    rw [ha, add_comm]
    rfl
  · intro a
    have haL : NumberField.mixedEmbedding F (a : F) ∈ L :=
      (mixedInteger_mem F _).mpr ⟨a, rfl⟩
    have hiff : NumberField.mixedEmbedding F (a : F) ∈ U ↔
        NumberField.mixedEmbedding F (a : F) = 0 := by
      change (⟨NumberField.mixedEmbedding F (a : F), haL⟩ : L) ∈
          Subtype.val ⁻¹' U ↔ _
      rw [hUzero]
      simp only [Set.mem_singleton_iff, Subtype.ext_iff, ZeroMemClass.coe_zero]
    change NumberField.InfiniteAdeleRing.ringEquiv_mixedSpace F
      (algebraMap F (NumberField.InfiniteAdeleRing F) (a : F)) ∈ U ↔ _
    rw [← NumberField.InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp, hiff]
    rw [map_eq_zero_iff _ (NumberField.mixedEmbedding_injective F)]
    change algebraMap (𝓞 F) F a = 0 ↔ a = 0
    exact map_eq_zero_iff _ NumberField.RingOfIntegers.coe_injective

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Lattices.SIntegerDiagonalClosedDiscrete
section






noncomputable section

open scoped NumberField
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree

def sIntegerDiagonalSubgroup (F : Type*) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) : AddSubgroup (SLocalProduct F S) :=
  (sIntegerDiagonal F S).toAddMonoidHom.range

theorem sIntegerDiagonalSubgroup_exists_open_zero (F : Type*) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    ∃ W : Set (SLocalProduct F S), IsOpen W ∧ (0 : SLocalProduct F S) ∈ W ∧
      W ∩ (sIntegerDiagonalSubgroup F S : Set (SLocalProduct F S)) = {0} := by
  classical
  obtain ⟨B, U, _, hU, h0, _, hsep⟩ := sArchDomain_exists F
  let W : Set (SLocalProduct F S) := Prod.fst ⁻¹' U ∩
    ⋂ v : S, (fun x : SLocalProduct F S => x.2 v) ⁻¹' (v.1.adicCompletionIntegers F : Set (v.1.adicCompletion F))
  have hW : IsOpen W := hU.preimage continuous_fst |>.inter
    (isOpen_iInter_of_finite fun v => (Valued.isOpen_valuationSubring (v.1.adicCompletion F)).preimage
      ((continuous_apply v).comp continuous_snd))
  have hW0 : (0 : SLocalProduct F S) ∈ W := by
    refine ⟨h0, Set.mem_iInter.mpr fun v => ?_⟩
    change (0 : v.1.adicCompletion F) ∈ v.1.adicCompletionIntegers F
    exact zero_mem _
  refine ⟨W, hW, hW0, Set.Subset.antisymm ?_ ?_⟩
  · rintro x ⟨hxW, hxL⟩
    obtain ⟨m, rfl⟩ := hxL
    have hm : ∀ v : HeightOneSpectrum (𝓞 F), v.valuation F (m : F) ≤ 1 := by
      intro v
      have hvint : algebraMap F (v.adicCompletion F) (m : F) ∈
          v.adicCompletionIntegers F := by
        by_cases hv : v ∈ S
        · have hvW := Set.mem_iInter.mp hxW.2 ⟨v, hv⟩
          exact hvW
        · exact (mem_sIntegerRing_iff F S (m : F)).mp m.property v hv
      rw [HeightOneSpectrum.mem_adicCompletionIntegers] at hvint
      change Valued.v ((m : F) : v.adicCompletion F) ≤ 1 at hvint
      rwa [HeightOneSpectrum.adicCompletion.valued_coe] at hvint
    obtain ⟨a, ha⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one F (m : F) hm
    change (a : F) = (m : F) at ha
    have harch : algebraMap F (InfiniteAdeleRing F) (a : F) ∈ U := by
      rw [ha]
      exact hxW.1
    have ha0 := (hsep a).mp harch
    have hm0 : (m : F) = 0 := by
      rw [← ha, ha0]
      exact map_zero _
    have : m = 0 := Subtype.ext hm0
    simp [this]
  · intro x hx
    have hx0 : x = 0 := Set.mem_singleton_iff.mp hx
    subst x
    exact ⟨hW0, (sIntegerDiagonalSubgroup F S).zero_mem⟩

theorem sIntegerDiagonalSubgroup_discreteTopology (F : Type*) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    DiscreteTopology (sIntegerDiagonalSubgroup F S) := by
  obtain ⟨W, hW, _, hsep⟩ := sIntegerDiagonalSubgroup_exists_open_zero F S
  apply discreteTopology_of_isOpen_singleton_zero
  have heq : (Subtype.val : sIntegerDiagonalSubgroup F S → SLocalProduct F S) ⁻¹' W = {0} := by
    ext x
    have hx : (x : SLocalProduct F S) ∈ sIntegerDiagonalSubgroup F S := x.property
    have he : (x : SLocalProduct F S) ∈ W ↔ (x : SLocalProduct F S) = 0 := by
      have := Set.ext_iff.mp hsep (x : SLocalProduct F S)
      simpa [hx] using this
    simpa only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff, ZeroMemClass.coe_zero] using he
  rw [← heq]
  exact hW.preimage continuous_subtype_val

theorem sIntegerDiagonalSubgroup_isClosed (F : Type*) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    IsClosed (sIntegerDiagonalSubgroup F S : Set (SLocalProduct F S)) := by
  letI := sIntegerDiagonalSubgroup_discreteTopology F S
  exact AddSubgroup.isClosed_of_discreteTopology

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Lattices.SIntegerDiscreteness
section






noncomputable section

open scoped NumberField
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree

theorem sIntegerDiagonal_injective (F : Type*) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    Function.Injective (sIntegerDiagonal F S) := by
  intro m n h

  have h1 : sLocalDiagonal F S (m : F) = sLocalDiagonal F S (n : F) := by
    simpa only [sIntegerDiagonal_apply] using h
  have h2 : (sLocalDiagonal F S (m : F)).1 = (sLocalDiagonal F S (n : F)).1 := by rw [h1]
  obtain ⟨v⟩ := (inferInstance : Nonempty (InfinitePlace F))
  have hv : algebraMap F v.Completion (m : F) = algebraMap F v.Completion (n : F) := by
    have := congrFun h2 v
    simpa only [sLocalDiagonal_infinite] using this
  refine Subtype.ext ?_
  exact (RingHom.injective_iff_ker_eq_bot (algebraMap F v.Completion)).mpr (by
    rcases (Ideal.eq_bot_or_top (RingHom.ker (algebraMap F v.Completion))) with hh | hh
    · exact hh
    · exact absurd hh (RingHom.ker_ne_top _)) hv

theorem sIntegerDiagonal_finite_preimage_of_isCompact
    (F : Type*) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (C : Set (SLocalProduct F S)) (hC : IsCompact C) :
    Set.Finite {m : sIntegerRing F S | sIntegerDiagonal F S m ∈ C} := by

  haveI hdisc : DiscreteTopology (sIntegerDiagonalSubgroup F S) :=
    sIntegerDiagonalSubgroup_discreteTopology F S
  have hcl : IsClosed (sIntegerDiagonalSubgroup F S : Set (SLocalProduct F S)) :=
    sIntegerDiagonalSubgroup_isClosed F S
  have hcomp : IsCompact (Subtype.val ⁻¹' C : Set (sIntegerDiagonalSubgroup F S)) :=
    hcl.isClosedEmbedding_subtypeVal.isCompact_preimage hC
  have hfin : (Subtype.val ⁻¹' C : Set (sIntegerDiagonalSubgroup F S)).Finite :=
    IsCompact.finite_of_discrete hcomp
  let f : sIntegerRing F S → sIntegerDiagonalSubgroup F S :=
    fun m => ⟨sIntegerDiagonal F S m, ⟨m, rfl⟩⟩
  have hinj : Function.Injective f := by
    intro x y h
    exact (sIntegerDiagonal_injective F S) (Subtype.ext_iff.mp h)
  convert hfin.preimage hinj.injOn using 1
  ext m
  simp only [Set.mem_preimage, Set.mem_setOf_eq]
  rfl

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.LocalDifferentNormalization
section






noncomputable section

open scoped NumberField Classical
open NumberField IsDedekindDomain MeasureTheory TopologicalSpace

namespace DedekindZetaZeroFree

variable (F : Type) [Field F] [NumberField F]

local instance completionMeasurable (v : HeightOneSpectrum (𝓞 F)) :
    MeasurableSpace (v.adicCompletion F) := borel _

local instance completionBorel (v : HeightOneSpectrum (𝓞 F)) :
    BorelSpace (v.adicCompletion F) := ⟨rfl⟩

def finiteCompletionIntegersPositiveCompacts (v : HeightOneSpectrum (𝓞 F)) :
    PositiveCompacts (v.adicCompletion F) :=
  ⟨⟨(v.adicCompletionIntegers F : Set (v.adicCompletion F)), by
    have h := isCompact_finiteCompletionBall F v 0
    rw [finiteCompletionBall_zero] at h
    exact h⟩, by
    have h : IsOpen (v.adicCompletionIntegers F : Set (v.adicCompletion F)) := by
      have h := isOpen_finiteCompletionBall F v 0
      rw [finiteCompletionBall_zero] at h
      exact h
    rw [h.interior_eq]
    exact ⟨0, (v.adicCompletionIntegers F).zero_mem⟩⟩

@[simp] theorem coe_finiteCompletionIntegersPositiveCompacts
    (v : HeightOneSpectrum (𝓞 F)) :
    (finiteCompletionIntegersPositiveCompacts F v : Set (v.adicCompletion F)) =
      (v.adicCompletionIntegers F : Set (v.adicCompletion F)) := rfl

def localHalfDifferentFactor (v : HeightOneSpectrum (𝓞 F)) : ℝ :=
  (Ideal.absNorm v.asIdeal : ℝ) ^ (-(localDifferentExponent F v : ℝ) / 2)

theorem localHalfDifferentFactor_pos (v : HeightOneSpectrum (𝓞 F)) :
    0 < localHalfDifferentFactor F v := by
  have h : 0 < (Ideal.absNorm v.asIdeal : ℝ) := by
    have := finiteCompletion_residueCard_gt_one F v
    exact_mod_cast (lt_trans Nat.zero_lt_one this)
  exact Real.rpow_pos_of_pos h _

def localNormalizedHaar (v : HeightOneSpectrum (𝓞 F)) :
    Measure (v.adicCompletion F) :=
  ENNReal.ofReal (localHalfDifferentFactor F v) •
    Measure.addHaarMeasure (finiteCompletionIntegersPositiveCompacts F v)

instance localNormalizedHaar_isAddHaarMeasure (v : HeightOneSpectrum (𝓞 F)) :
    (localNormalizedHaar F v).IsAddHaarMeasure := by
  unfold localNormalizedHaar
  apply Measure.IsAddHaarMeasure.smul
  · rw [ENNReal.ofReal_ne_zero_iff]; exact localHalfDifferentFactor_pos F v
  · exact ENNReal.ofReal_ne_top

instance localNormalizedHaar_regular (v : HeightOneSpectrum (𝓞 F)) :
    (localNormalizedHaar F v).Regular := by
  unfold localNormalizedHaar
  exact Measure.Regular.smul ENNReal.ofReal_ne_top

instance localNormalizedHaar_sigmaFinite (v : HeightOneSpectrum (𝓞 F)) :
    SigmaFinite (localNormalizedHaar F v) := by
  unfold localNormalizedHaar
  haveI : IsFiniteMeasureOnCompacts
      (ENNReal.ofReal (localHalfDifferentFactor F v) •
        Measure.addHaarMeasure (finiteCompletionIntegersPositiveCompacts F v)) :=
    IsFiniteMeasureOnCompacts.smul _ ENNReal.ofReal_ne_top
  infer_instance

theorem localNormalizedHaar_integerRing (v : HeightOneSpectrum (𝓞 F)) :
    localNormalizedHaar F v (v.adicCompletionIntegers F : Set (v.adicCompletion F)) =
      ENNReal.ofReal (localHalfDifferentFactor F v) := by
  rw [localNormalizedHaar, Measure.smul_apply, smul_eq_mul]
  have h : Measure.addHaarMeasure (finiteCompletionIntegersPositiveCompacts F v)
      (v.adicCompletionIntegers F : Set (v.adicCompletion F)) = 1 := by
    rw [← coe_finiteCompletionIntegersPositiveCompacts, Measure.addHaarMeasure_self]
  rw [h, mul_one]

theorem localNormalizedHaar_integerRing_toReal (v : HeightOneSpectrum (𝓞 F)) :
    (localNormalizedHaar F v
      (v.adicCompletionIntegers F : Set (v.adicCompletion F))).toReal =
      localHalfDifferentFactor F v := by
  rw [localNormalizedHaar_integerRing F v,
    ENNReal.toReal_ofReal (localHalfDifferentFactor_pos F v).le]

theorem localHalfDifferentFactor_eq_norm_rpow (v : HeightOneSpectrum (𝓞 F)) :
    localHalfDifferentFactor F v =
      (localDifferentNorm F v : ℝ) ^ (-(1 : ℝ) / 2) := by
  have hq : 0 ≤ (Ideal.absNorm v.asIdeal : ℝ) := by
    have := finiteCompletion_residueCard_gt_one F v
    exact_mod_cast (le_of_lt (lt_trans Nat.zero_lt_one this))
  rw [localHalfDifferentFactor, localDifferentNorm, Nat.cast_pow, ← Real.rpow_natCast,
    ← Real.rpow_mul hq]
  congr 1
  ring

theorem localHalfDifferentFactor_eq_inv_sqrt (v : HeightOneSpectrum (𝓞 F)) :
    localHalfDifferentFactor F v = 1 / Real.sqrt (localDifferentNorm F v : ℝ) := by
  rw [localHalfDifferentFactor_eq_norm_rpow F v]
  have h0 : 0 ≤ (localDifferentNorm F v : ℝ) := by positivity
  rw [show (-(1 : ℝ) / 2) = -(1 / 2) by norm_num, Real.rpow_neg h0, ← Real.sqrt_eq_rpow,
    inv_eq_one_div]

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Fourier.LocalSchwartzIntegral
section







noncomputable section

open scoped NumberField Classical
open NumberField IsDedekindDomain MeasureTheory

namespace DedekindZetaZeroFree

variable (F : Type) [Field F] [NumberField F]

 local instance fourierCompletionMeasurable (v : HeightOneSpectrum (𝓞 F)) :
    MeasurableSpace (v.adicCompletion F) := borel _

 local instance fourierCompletionBorel (v : HeightOneSpectrum (𝓞 F)) :
    BorelSpace (v.adicCompletion F) := ⟨rfl⟩

def localFourierIntegral (v : HeightOneSpectrum (𝓞 F))
    (f : v.adicCompletion F → ℂ) : v.adicCompletion F → ℂ :=
  Fourier.fourierIntegral (localFiniteCharacter F v) (localNormalizedHaar F v) f

theorem localFourierIntegral_apply (v : HeightOneSpectrum (𝓞 F))
    (f : v.adicCompletion F → ℂ) (y : v.adicCompletion F) :
    localFourierIntegral F v f y =
      ∫ x : v.adicCompletion F,
        f x * (localFiniteCharacter F v (-x * y) : ℂ) ∂localNormalizedHaar F v := by
  rw [localFourierIntegral, Fourier.fourierIntegral_def]
  apply integral_congr_ae
  filter_upwards with x
  rw [Circle.smul_def, smul_eq_mul, neg_mul, mul_comm]

@[simp] theorem localFourierIntegral_zero (v : HeightOneSpectrum (𝓞 F)) :
    localFourierIntegral F v (0 : v.adicCompletion F → ℂ) = 0 := by
  simpa [localFourierIntegral] using
    Fourier.fourierIntegral_const_smul (localFiniteCharacter F v) (localNormalizedHaar F v)
      (0 : v.adicCompletion F → ℂ) (0 : ℂ)

theorem localFourierIntegral_smul (v : HeightOneSpectrum (𝓞 F))
    (a : ℂ) (f : v.adicCompletion F → ℂ) :
    localFourierIntegral F v (a • f) = a • localFourierIntegral F v f := by
  simpa only [localFourierIntegral] using
    Fourier.fourierIntegral_const_smul (localFiniteCharacter F v) (localNormalizedHaar F v) f a

theorem localFourierIntegral_add (v : HeightOneSpectrum (𝓞 F))
    (f g : v.adicCompletion F → ℂ)
    (hf : f ∈ localSchwartz F v) (hg : g ∈ localSchwartz F v) :
    localFourierIntegral F v (f + g) =
      localFourierIntegral F v f + localFourierIntegral F v g := by
  obtain ⟨h1f, h2f⟩ := hf
  obtain ⟨h1g, h2g⟩ := hg
  have hfi : Integrable f (localNormalizedHaar F v) :=
    h1f.continuous.integrable_of_hasCompactSupport h2f
  have hgi : Integrable g (localNormalizedHaar F v) :=
    h1g.continuous.integrable_of_hasCompactSupport h2g
  simp only [localFourierIntegral]
  exact VectorFourier.fourierIntegral_add (continuous_localFiniteCharacter F v)
    (by simpa only [LinearMap.mul_apply_apply] using continuous_mul) hfi hgi

theorem localFourierIntegral_finset_sum_smul (v : HeightOneSpectrum (𝓞 F))
    {ι : Type*} (T : Finset ι) (a : ι → ℂ) (f : ι → v.adicCompletion F → ℂ)
    (hf : ∀ i ∈ T, f i ∈ localSchwartz F v) :
    localFourierIntegral F v (∑ i ∈ T, a i • f i) =
      ∑ i ∈ T, a i • localFourierIntegral F v (f i) := by
  classical
  refine Finset.induction_on (motive := fun s => (∀ i ∈ s, f i ∈ localSchwartz F v) →
    localFourierIntegral F v (∑ i ∈ s, a i • f i) =
      ∑ i ∈ s, a i • localFourierIntegral F v (f i)) T ?_ ?_ hf
  · intro _
    simp [localFourierIntegral_zero]
  · intro b T hb ih hf'
    rw [Finset.sum_insert hb]
    have hfa : a b • f b ∈ localSchwartz F v :=
      (localSchwartz F v).smul_mem (a b) (hf' b (Finset.mem_insert_self b T))
    have hsum : (∑ i ∈ T, a i • f i) ∈ localSchwartz F v :=
      (localSchwartz F v).sum_mem fun i hi => (localSchwartz F v).smul_mem (a i)
        (hf' i (Finset.mem_insert_of_mem hi))
    rw [localFourierIntegral_add F v (a b • f b) (∑ i ∈ T, a i • f i) hfa hsum,
      localFourierIntegral_smul F v (a b) (f b),
      ih fun i hi => hf' i (Finset.mem_insert_of_mem hi)]
    rw [Finset.sum_insert hb]

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.LocalBallMasses
section






noncomputable section

open scoped NumberField Classical
open NumberField IsDedekindDomain MeasureTheory

namespace DedekindZetaZeroFree

variable (F : Type) [Field F] [NumberField F]

local instance ballMassCompletionMeasurable (v : HeightOneSpectrum (𝓞 F)) :
    MeasurableSpace (v.adicCompletion F) := borel _

local instance ballMassCompletionBorel (v : HeightOneSpectrum (𝓞 F)) :
    BorelSpace (v.adicCompletion F) := ⟨rfl⟩

def localBallMass (v : HeightOneSpectrum (𝓞 F)) (n : ℤ) : ℝ :=
  (Ideal.absNorm v.asIdeal : ℝ) ^
    (-(n : ℝ) - (localDifferentExponent F v : ℝ) / 2)

private lemma absNorm_cast_pos (v : HeightOneSpectrum (𝓞 F)) :
    0 < (Ideal.absNorm v.asIdeal : ℝ) := by
  have h1 : 0 < Ideal.absNorm v.asIdeal :=
    Nat.zero_lt_one.trans (finiteCompletion_residueCard_gt_one F v)
  exact_mod_cast h1

theorem localBallMass_pos (v : HeightOneSpectrum (𝓞 F)) (n : ℤ) :
    0 < localBallMass F v n := by
  rw [localBallMass]
  exact Real.rpow_pos_of_pos (absNorm_cast_pos F v) _

private lemma localBallMass_mul_absNorm (v : HeightOneSpectrum (𝓞 F)) (n : ℤ) :
    localBallMass F v (n + 1) * (Ideal.absNorm v.asIdeal : ℝ) = localBallMass F v n := by
  have hQ := absNorm_cast_pos F v
  have key : (Ideal.absNorm v.asIdeal : ℝ) ^
        (-(↑(n+1) : ℝ) - (localDifferentExponent F v : ℝ) / 2 + 1) =
      (Ideal.absNorm v.asIdeal : ℝ) ^
          (-(↑(n+1) : ℝ) - (localDifferentExponent F v : ℝ) / 2) *
        (Ideal.absNorm v.asIdeal : ℝ) ^ (1 : ℝ) := Real.rpow_add hQ _ _
  rw [Real.rpow_one] at key
  rw [localBallMass, localBallMass, ← key]
  congr 1
  push_cast
  ring

private lemma absNorm_mul_localBallMass_pred (v : HeightOneSpectrum (𝓞 F)) (n : ℤ) :
    (Ideal.absNorm v.asIdeal : ℝ) * localBallMass F v n = localBallMass F v (n - 1) := by
  have hQ := absNorm_cast_pos F v
  have key : (Ideal.absNorm v.asIdeal : ℝ) ^
        (1 + (-(↑n : ℝ) - (localDifferentExponent F v : ℝ) / 2)) =
      (Ideal.absNorm v.asIdeal : ℝ) ^ (1 : ℝ) *
        (Ideal.absNorm v.asIdeal : ℝ) ^ (-(↑n : ℝ) - (localDifferentExponent F v : ℝ) / 2) :=
    Real.rpow_add hQ _ _
  rw [Real.rpow_one] at key
  rw [localBallMass, localBallMass, ← key]
  congr 1
  push_cast
  ring

private lemma localNormalizedHaar_finiteCompletionBall_succ
    (v : HeightOneSpectrum (𝓞 F)) (n : ℤ) :
    localNormalizedHaar F v (finiteCompletionBall F v n : Set (v.adicCompletion F)) =
      ENNReal.ofReal (Ideal.absNorm v.asIdeal : ℝ) *
        localNormalizedHaar F v (finiteCompletionBall F v (n+1) : Set (v.adicCompletion F)) := by
  obtain ⟨r, hrmem, hrdisj, hrunion⟩ := finiteCompletionBall_disjoint_coset_decomposition F v n
  have hmeasB : MeasurableSet (finiteCompletionBall F v (n+1) : Set (v.adicCompletion F)) :=
    (isCompact_finiteCompletionBall F v (n+1)).isClosed.measurableSet
  have hpre (i : Fin (Ideal.absNorm v.asIdeal)) :
      {x : v.adicCompletion F | x - r i ∈ finiteCompletionBall F v (n+1)} =
        (fun x => -(r i) + x) ⁻¹' (finiteCompletionBall F v (n+1) : Set (v.adicCompletion F)) := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_preimage, SetLike.mem_coe]
    have h : x - r i = -(r i) + x := by abel
    rw [h]
  have hmeas : ∀ i, MeasurableSet
      {x : v.adicCompletion F | x - r i ∈ finiteCompletionBall F v (n+1)} := by
    intro i
    rw [hpre i]
    exact hmeasB.preimage (by fun_prop)
  have hcoset : ∀ i, localNormalizedHaar F v
      {x : v.adicCompletion F | x - r i ∈ finiteCompletionBall F v (n+1)} =
      localNormalizedHaar F v (finiteCompletionBall F v (n+1) : Set (v.adicCompletion F)) := by
    intro i
    rw [hpre i, measure_preimage_add]
  rw [hrunion]
  rw [measure_iUnion hrdisj hmeas]
  simp_rw [hcoset]
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [nsmul_eq_mul, ENNReal.ofReal_natCast]

private lemma localNormalizedHaar_finiteCompletionBall_zero
    (v : HeightOneSpectrum (𝓞 F)) :
    localNormalizedHaar F v (finiteCompletionBall F v 0 : Set (v.adicCompletion F)) =
      ENNReal.ofReal (localBallMass F v 0) := by
  have hset : (finiteCompletionBall F v 0 : Set (v.adicCompletion F)) =
      (v.adicCompletionIntegers F : Set (v.adicCompletion F)) := by
    rw [finiteCompletionBall_zero]; rfl
  rw [hset, localNormalizedHaar_integerRing]
  have h0 : localBallMass F v 0 = localHalfDifferentFactor F v := by
    rw [localBallMass, localHalfDifferentFactor]
    congr 1
    push_cast
    ring
  rw [h0]

theorem localNormalizedHaar_finiteCompletionBall
    (v : HeightOneSpectrum (𝓞 F)) (n : ℤ) :
    localNormalizedHaar F v (finiteCompletionBall F v n : Set (v.adicCompletion F)) =
      ENNReal.ofReal (localBallMass F v n) := by
  have hQpos := absNorm_cast_pos F v
  have hQne : ENNReal.ofReal (Ideal.absNorm v.asIdeal : ℝ) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr hQpos
  have hfwd : ∀ k : ℕ,
      localNormalizedHaar F v (finiteCompletionBall F v (k:ℤ) : Set (v.adicCompletion F)) =
        ENNReal.ofReal (localBallMass F v (k:ℤ)) := by
    intro k
    induction k with
    | zero => simpa using localNormalizedHaar_finiteCompletionBall_zero F v
    | succ k ih =>
      have hrec := localNormalizedHaar_finiteCompletionBall_succ F v (k:ℤ)
      have hk : ((k:ℤ) + 1) = ((k+1:ℕ):ℤ) := by push_cast; ring
      rw [hk] at hrec
      have hreal : localBallMass F v (k:ℤ) =
          localBallMass F v ((k+1:ℕ):ℤ) * (Ideal.absNorm v.asIdeal : ℝ) := by
        have h := localBallMass_mul_absNorm F v (k:ℤ)
        rw [hk] at h
        exact h.symm
      have hof : ENNReal.ofReal (localBallMass F v (k:ℤ)) =
          ENNReal.ofReal (Ideal.absNorm v.asIdeal : ℝ) *
            ENNReal.ofReal (localBallMass F v ((k+1:ℕ):ℤ)) := by
        rw [hreal,
          ENNReal.ofReal_mul (le_of_lt (localBallMass_pos F v ((k+1:ℕ):ℤ))), mul_comm]
      have key : ENNReal.ofReal (Ideal.absNorm v.asIdeal : ℝ) *
            localNormalizedHaar F v
              (finiteCompletionBall F v ((k+1:ℕ):ℤ) : Set (v.adicCompletion F))
          = ENNReal.ofReal (Ideal.absNorm v.asIdeal : ℝ) *
            ENNReal.ofReal (localBallMass F v ((k+1:ℕ):ℤ)) := by
        rw [← hrec, ih, hof]
      exact (ENNReal.mul_right_inj hQne ENNReal.ofReal_ne_top).mp key
  have hbwd : ∀ k : ℕ,
      localNormalizedHaar F v (finiteCompletionBall F v (-(k:ℤ)) : Set (v.adicCompletion F)) =
        ENNReal.ofReal (localBallMass F v (-(k:ℤ))) := by
    intro k
    induction k with
    | zero => simpa using localNormalizedHaar_finiteCompletionBall_zero F v
    | succ k ih =>
      have hrec := localNormalizedHaar_finiteCompletionBall_succ F v (-((k+1:ℕ):ℤ))
      have hk : (-((k+1:ℕ):ℤ)) + 1 = -(k:ℤ) := by push_cast; ring
      rw [hk] at hrec
      have hstep : localBallMass F v (-((k+1:ℕ):ℤ)) =
          (Ideal.absNorm v.asIdeal : ℝ) * localBallMass F v (-(k:ℤ)) := by
        have h := absNorm_mul_localBallMass_pred F v (-(k:ℤ))
        rw [show (-(k:ℤ) - 1) = -((k+1:ℕ):ℤ) by push_cast; ring] at h
        exact h.symm
      rw [hrec, ih, hstep, ENNReal.ofReal_mul (le_of_lt hQpos)]
  obtain ⟨k, (rfl | rfl)⟩ := n.eq_nat_or_neg
  · exact hfwd k
  · exact hbwd k

theorem localNormalizedHaar_finiteCompletionBall_coset
    (v : HeightOneSpectrum (𝓞 F)) (b : v.adicCompletion F) (n : ℤ) :
    localNormalizedHaar F v {x : v.adicCompletion F | x - b ∈ finiteCompletionBall F v n} =
      ENNReal.ofReal (localBallMass F v n) := by
  have hset : {x : v.adicCompletion F | x - b ∈ finiteCompletionBall F v n} =
      (fun x => -b + x) ⁻¹' (finiteCompletionBall F v n : Set (v.adicCompletion F)) := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_preimage, SetLike.mem_coe]
    have h : x - b = -b + x := by abel
    rw [h]
  rw [hset, measure_preimage_add, localNormalizedHaar_finiteCompletionBall]

theorem localNormalizedHaar_finiteCompletionBall_toReal
    (v : HeightOneSpectrum (𝓞 F)) (n : ℤ) :
    (localNormalizedHaar F v
      (finiteCompletionBall F v n : Set (v.adicCompletion F))).toReal =
        localBallMass F v n := by
  rw [localNormalizedHaar_finiteCompletionBall,
    ENNReal.toReal_ofReal (le_of_lt (localBallMass_pos F v n))]

theorem localBallMass_mul_dual (v : HeightOneSpectrum (𝓞 F)) (n : ℤ) :
    localBallMass F v n *
      localBallMass F v (-n - (localDifferentExponent F v : ℤ)) = 1 := by
  have hQ := absNorm_cast_pos F v
  have hsum : (-(↑n : ℝ) - (localDifferentExponent F v : ℝ) / 2) +
      (-(↑(-n - (localDifferentExponent F v : ℤ)) : ℝ) -
        (localDifferentExponent F v : ℝ) / 2) = 0 := by
    push_cast
    ring
  rw [localBallMass, localBallMass, ← Real.rpow_add hQ, hsum, Real.rpow_zero]

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Tate.FiniteAdditiveHaarScaling
section






namespace DedekindZetaZeroFree.TateSLocalMeasurability
noncomputable section
open scoped Classical NumberField ENNReal
open NumberField IsDedekindDomain MeasureTheory

variable (F : Type) [Field F] [NumberField F]

local instance completionMeasurable (v : HeightOneSpectrum (𝓞 F)) :
    MeasurableSpace (v.adicCompletion F) := borel _
local instance completionBorel (v : HeightOneSpectrum (𝓞 F)) :
    BorelSpace (v.adicCompletion F) := ⟨rfl⟩

private theorem pi_measure_smul {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : (i : ι) → Measure (X i))
    [∀ i, SigmaFinite (μ i)] (c : ι → ENNReal) (hc : ∀ i, c i ≠ ∞) :
    Measure.pi (fun i => c i • μ i) = (∏ i, c i) • Measure.pi μ := by
  letI : ∀ i, SigmaFinite (c i • μ i) := fun i => by
    rw [← ENNReal.coe_toNNReal (hc i)]
    exact SMul.sigmaFinite _
  apply Measure.pi_eq
  intro t _
  simp only [Measure.smul_apply, smul_eq_mul, Measure.pi_pi, Finset.prod_mul_distrib]

theorem finite_map_mul (S : Finset (HeightOneSpectrum (𝓞 F)))
    (g : ((v : S) → v.val.adicCompletion F)ˣ) :
    Measure.map (fun x : ((v : S) → v.val.adicCompletion F) => g.val * x)
        (Measure.pi (fun v : S => localNormalizedHaar F v.val)) =
      (ENNReal.ofReal (∏ v : S, ‖g.val v‖))⁻¹ •
        Measure.pi (fun v : S => localNormalizedHaar F v.val) := by
  have hgv (v : S) : g.val v * (↑g⁻¹ : (v : S) → v.val.adicCompletion F) v = 1 := by
    have h := congr_fun (Units.mul_inv g) v
    simpa using h
  have hne (v : S) : g.val v ≠ 0 := fun h0 => by
    have := hgv v
    rw [h0, zero_mul] at this
    exact one_ne_zero this.symm
  let c : (v : S) → (v.val.adicCompletion F)ˣ := fun v => Units.mk0 (g.val v) (hne v)
  haveI : ∀ v : S, SigmaFinite
      ((localNormalizedHaar F v.val).map (fun x => g.val v * x)) :=
    fun v => (Homeomorph.mulLeft₀ (g.val v) (hne v)).toMeasurableEquiv.sigmaFinite_map
  rw [show (fun x : ((v : S) → v.val.adicCompletion F) => g.val * x)
        = (fun x v => g.val v * x v) from rfl]
  rw [Measure.pi_map_pi
    (μ := fun v : S => localNormalizedHaar F v.val)
    (f := fun v x => g.val v * x)
    (fun v => (continuous_const.mul continuous_id).measurable.aemeasurable)]
  simp_rw [show ∀ v : S, (localNormalizedHaar F v.val).map (fun x => g.val v * x) =
      (ENNReal.ofReal ‖g.val v‖)⁻¹ • localNormalizedHaar F v.val from fun v =>
    CompletionHaarModule.map_mul F v.val (localNormalizedHaar F v.val) (c v)]
  rw [pi_measure_smul (fun v : S => localNormalizedHaar F v.val)
    (fun v : S => (ENNReal.ofReal ‖g.val v‖)⁻¹) (fun v => ENNReal.inv_ne_top.mpr (by
      rw [ENNReal.ofReal_ne_zero_iff]
      exact norm_pos_iff.mpr (hne v)))]
  have hinv : (∏ v : S, (ENNReal.ofReal ‖g.val v‖)⁻¹) =
      (∏ v : S, ENNReal.ofReal ‖g.val v‖)⁻¹ := by
    simpa using (ENNReal.prod_inv_distrib (s := Finset.univ)
      (f := fun v : S => ENNReal.ofReal ‖g.val v‖)
      (fun i _ j _ _ => Or.inl (ENNReal.ofReal_ne_zero_iff.mpr
        (norm_pos_iff.mpr (hne i))))).symm
  have hscalar : (∏ v : S, (ENNReal.ofReal ‖g.val v‖)⁻¹) =
      (ENNReal.ofReal (∏ v : S, ‖g.val v‖))⁻¹ := by
    rw [hinv, ← ENNReal.ofReal_prod_of_nonneg (fun v _ => norm_nonneg (g.val v))]
  rw [hscalar]

end
end DedekindZetaZeroFree.TateSLocalMeasurability

end
