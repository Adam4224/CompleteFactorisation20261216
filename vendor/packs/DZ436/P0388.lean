-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0349
public import DZ436.P0372
public import DZ436.P0255
public import DZ436.P0381
public import DZ436.P0292
public import DZ436.P0323
public import DZ436.P0270
public import DZ436.P0284
public import DZ436.P0248
public import DZ436.P0385
public import DZ436.P0380
public import DZ436.P0305
public import DZ436.P0370

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Adeles.Characters.AdditiveQuotient.PointSeparation
section







namespace DedekindZetaZeroFree.AdelicSeparation

open scoped NumberField
open NumberField IsDedekindDomain

theorem additiveAdeleQuotient_characters_separate
    (F : Type) [Field F] [NumberField F]
    (x y : AdeleRing (𝓞 F) F ⧸ AdeleRing.principalSubgroup (𝓞 F) F) (hxy : x ≠ y) :
    ∃ χ : AddChar (AdeleRing (𝓞 F) F ⧸ AdeleRing.principalSubgroup (𝓞 F) F) Circle,
      Continuous χ ∧ χ x ≠ χ y := by
  obtain ⟨K, hKc, hKo, hKxy⟩ := nonzero_survives_finiteLevel F (x - y)
    (sub_ne_zero.mpr hxy)
  let p := QuotientAddGroup.mk' (finiteLevelImage K)
  have hp : p x ≠ p y := by
    intro h
    apply hKxy
    change p (x - y) = 0
    rw [map_sub, h, sub_self]
  obtain ⟨e⟩ := (finiteLevel_single_torus K hKc hKo).2.2.2
  obtain ⟨ψ, hψ, hψxy⟩ := unitAddTorus_characters_separate (e (p x)) (e (p y))
    (fun h => hp (e.injective h))
  let χ := ψ.compAddMonoidHom (e.toAddEquiv.toAddMonoidHom.comp p)
  refine ⟨χ, ?_, hψxy⟩
  exact hψ.comp (e.continuous.comp (QuotientAddGroup.continuous_mk (N := finiteLevelImage K)))

end DedekindZetaZeroFree.AdelicSeparation

end

-- Begin source: DedekindZetaZeroFree.Adeles.Characters.CompactAbelianAndAdelicUniqueness
section







section

open scoped NumberField nonZeroDivisors
set_option backward.isDefEq.respectTransparency false
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.KPCompactFourierSeparation
noncomputable section
set_option allowUnsafeReducibility true in
attribute [local reducible] NumberField.AdeleRing
 def archIn (F : Type) [Field F] [NumberField F] :
    InfiniteAdeleRing F →+ AdeleRing (𝓞 F) F where
  toFun x := (x, 0)
  map_zero' := rfl
  map_add' _ _ := by simp

private theorem archIn_cont (F : Type) [Field F] [NumberField F] :
    Continuous (archIn F) := continuous_id.prodMk continuous_const

private theorem diagonal_decomp (F : Type) [Field F] [NumberField F] (a : F) :
    algebraMap F (AdeleRing (𝓞 F) F) a =
      archIn F (algebraMap F (InfiniteAdeleRing F) a) +
        ((0, algebraMap F (FiniteAdeleRing (𝓞 F) F) a) : AdeleRing (𝓞 F) F) := by
  apply Prod.ext <;> simp [archIn]

private theorem character_rational_arch
    (F : Type) [Field F] [NumberField F]
    (χ : AddChar (AdeleRing (𝓞 F) F) Circle) (hc : Continuous χ)
    (hF : ∀ t : F, χ (algebraMap F (AdeleRing (𝓞 F) F) t) = 1) :
    ∃ a : F, ∀ x : InfiniteAdeleRing F,
      χ (x, 0) = Circle.exp (2 * Real.pi * KPArchTrace.infiniteTracePairing F x
        (algebraMap F (InfiniteAdeleRing F) a)) := by
  let χa := χ.compAddMonoidHom (archIn F)
  have hca : Continuous χa := hc.comp (archIn_cont F)
  obtain ⟨y, hy, _⟩ := KPArchTrace.infinite_character_classification F χa hca
  obtain ⟨T, k, I, _, hker, hI, hIfiber, _, _⟩ := kp_adelic_character_open_kernel F χ hc
  have hdiag : ∀ a : F, a ∈ (I : FractionalIdeal (𝓞 F)⁰ F) →
      χa (algebraMap F (InfiniteAdeleRing F) a) = 1 := by
    intro a ha
    have haf : algebraMap F (FiniteAdeleRing (𝓞 F) F) a ∈
        KPAdelicCharacter.finiteIdealNeighborhood F T k := by
      have : a ∈ (I : Set F) := ha
      rwa [hIfiber] at this
    have h := hF a
    rw [diagonal_decomp F a, AddChar.map_add_eq_mul, hker _ haf, mul_one] at h
    exact h
  obtain ⟨a, _, ha⟩ := KPArchTrace.infinite_character_parameter_mem_inverseDifferent
    F (I : FractionalIdeal (𝓞 F)⁰ F) hI χa hca y hy hdiag
  refine ⟨a, ?_⟩
  intro x
  simpa only [ha, χa, AddChar.compAddMonoidHom_apply, archIn, AddMonoidHom.coe_mk, ZeroHom.coe_mk] using hy x

private theorem characters_eq_of_arch_eq
    (F : Type) [Field F] [NumberField F]
    (χ η : AddChar (AdeleRing (𝓞 F) F) Circle)
    (hc : Continuous χ) (he : Continuous η)
    (hχF : ∀ t : F, χ (algebraMap F (AdeleRing (𝓞 F) F) t) = 1)
    (hηF : ∀ t : F, η (algebraMap F (AdeleRing (𝓞 F) F) t) = 1)
    (ha : ∀ x : InfiniteAdeleRing F, χ (x, 0) = η (x, 0)) : χ = η := by
  have hf : ∀ z : FiniteAdeleRing (𝓞 F) F, χ (0, z) = η (0, z) := by
    have hh : (fun z : FiniteAdeleRing (𝓞 F) F => χ (0, z)) = (fun z => η (0, z)) := by
      apply (finiteAdele_dense F).equalizer
        (hc.comp (continuous_const.prodMk continuous_id))
        (he.comp (continuous_const.prodMk continuous_id))
      funext t
      have h1 := hχF t
      have h2 := hηF t
      rw [diagonal_decomp F t, AddChar.map_add_eq_mul] at h1 h2
      change χ (_, 0) * _ = 1 at h1
      change η (_, 0) * _ = 1 at h2
      rw [ha] at h1
      exact mul_left_cancel (h1.trans h2.symm)
    exact congrFun hh
  apply AddChar.ext
  intro x
  have hx : x = ((x.1, 0) : AdeleRing (𝓞 F) F) + ((0, x.2) : AdeleRing (𝓞 F) F) := by
    apply Prod.ext <;> simp
  rw [hx, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, ha, hf]

private theorem pairing_scale
    (F : Type) [Field F] [NumberField F]
    (x : InfiniteAdeleRing F) (a t : F) :
    KPArchTrace.infiniteTracePairing F
      (algebraMap F (InfiniteAdeleRing F) t * x)
      (algebraMap F (InfiniteAdeleRing F) a) =
    KPArchTrace.infiniteTracePairing F x
      (algebraMap F (InfiniteAdeleRing F) (t * a)) := by
  simp only [KPArchTrace.infiniteTracePairing, KPArchTrace.infiniteToSpace,
    PoissonArch.tracePairing, ContinuousLinearEquiv.apply_symm_apply, map_mul]
  congr 1
  · apply Finset.sum_congr rfl
    intro v _
    simp only [Prod.fst_mul, Pi.mul_apply]
    ring
  · congr 1
    apply Finset.sum_congr rfl
    intro v _
    simp only [Prod.snd_mul, Pi.mul_apply]
    congr 1
    ring

theorem adelic_annihilator_scalar
      (F : Type) [Field F] [NumberField F]
      (ψ : AddChar (NumberField.AdeleRing (𝓞 F) F) Circle)
      (hψcont : Continuous ψ) (hψne : ψ ≠ 1)
      (hψF : ∀ t : F, ψ (algebraMap F (NumberField.AdeleRing (𝓞 F) F) t) = 1)
      (φ : AddChar (NumberField.AdeleRing (𝓞 F) F) Circle)
      (hφcont : Continuous φ)
      (hφF : ∀ t : F, φ (algebraMap F (NumberField.AdeleRing (𝓞 F) F) t) = 1) :
      ∃ t : F, ∀ x : NumberField.AdeleRing (𝓞 F) F,
        φ x = ψ (algebraMap F (NumberField.AdeleRing (𝓞 F) F) t * x) := by
  classical
  obtain ⟨a, ha⟩ := character_rational_arch F ψ hψcont hψF
  obtain ⟨b, hb⟩ := character_rational_arch F φ hφcont hφF
  have hane : a ≠ 0 := by
    intro hzero
    apply hψne
    apply characters_eq_of_arch_eq F ψ 1 hψcont continuous_const hψF
      (by intro t; rfl)
    intro x
    rw [ha, hzero, map_zero]
    have hz : KPArchTrace.infiniteTracePairing F x 0 = 0 := by
      unfold KPArchTrace.infiniteTracePairing KPArchTrace.infiniteToSpace
      rw [map_zero, map_zero]
      simp [PoissonArch.tracePairing]
    rw [hz, mul_zero, Circle.exp_zero]
    rfl
  let t := b / a
  let η := ψ.mulShift (algebraMap F (AdeleRing (𝓞 F) F) t)
  have hη : Continuous η := hψcont.comp (continuous_const.mul continuous_id)
  have hηF : ∀ r : F, η (algebraMap F (AdeleRing (𝓞 F) F) r) = 1 := by
    intro r
    simpa [η, AddChar.mulShift_apply, ← map_mul] using hψF (t * r)
  have heq : φ = η := characters_eq_of_arch_eq F φ η hφcont hη hφF hηF (by
    intro x
    change φ (x, 0) = ψ (algebraMap F (AdeleRing (𝓞 F) F) t *
      ((x, 0) : AdeleRing (𝓞 F) F))
    have hm : algebraMap F (AdeleRing (𝓞 F) F) t * ((x, 0) : AdeleRing (𝓞 F) F) =
        ((algebraMap F (InfiniteAdeleRing F) t * x, 0) : AdeleRing (𝓞 F) F) := by
      apply Prod.ext <;> simp [mul_comm]
    rw [hm, ha, hb, pairing_scale]
    dsimp [t]
    rw [div_mul_cancel₀ b hane])
  refine ⟨t, ?_⟩
  intro x
  rw [heq]
  simp [η, AddChar.mulShift_apply, mul_comm]
end
end DedekindZetaZeroFree.KPCompactFourierSeparation

end

section

namespace DedekindZetaZeroFree.KPCompactFourierSeparation

theorem scalar_character_injective
    {F : Type*} [Field F] {A : Type*} [CommRing A] [Algebra F A]
    {M : Type*} [Group M] (ψ : AddChar A M) (hψne : ψ ≠ 1) :
    Function.Injective (fun t : F => fun x : A => ψ (algebraMap F A t * x)) := by
  intro t s hts
  have hfun : (fun x : A => ψ (algebraMap F A t * x))
      = fun x : A => ψ (algebraMap F A s * x) := hts
  by_contra hne
  have hu : t - s ≠ 0 := sub_ne_zero.mpr hne
  have key : ∀ x : A, ψ (algebraMap F A (t - s) * x) = 1 := by
    intro x
    have hx := congrFun hfun x
    have hsub : algebraMap F A (t - s) * x = algebraMap F A t * x - algebraMap F A s * x := by
      rw [map_sub, sub_mul]
    rw [hsub, sub_eq_add_neg, AddChar.map_add_eq_mul, hx, AddChar.map_neg_eq_inv, mul_inv_cancel]
  obtain ⟨y, hy⟩ := AddChar.ne_one_iff.mp hψne
  refine hy ?_
  have h := key (algebraMap F A (t - s)⁻¹ * y)
  rwa [← mul_assoc, ← map_mul, mul_inv_cancel₀ hu, map_one, one_mul] at h

end DedekindZetaZeroFree.KPCompactFourierSeparation

end

section

namespace DedekindZetaZeroFree

open MeasureTheory
open scoped NumberField

namespace KPCompactFourier

open MeasureTheory Set
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]

 noncomputable def charMap (χ : {χ : AddChar X Circle // Continuous χ}) : C(X, ℂ) :=
  ⟨fun x => (χ.val x : ℂ), continuous_subtype_val.comp χ.property⟩

 noncomputable def charAlgebra : StarSubalgebra ℂ C(X, ℂ) where
  toSubalgebra := Algebra.adjoin ℂ (range (charMap (X := X)))
  star_mem' := by
    change Algebra.adjoin ℂ (range (charMap (X := X))) ≤
      star (Algebra.adjoin ℂ (range (charMap (X := X))))
    refine Algebra.adjoin_le ?_
    rintro _ ⟨⟨χ, hc⟩, rfl⟩
    refine Algebra.subset_adjoin ⟨⟨χ⁻¹, hc.comp continuous_neg⟩, ?_⟩
    ext x
    simpa only [charMap, ContinuousMap.star_apply, ContinuousMap.coe_mk,
      AddChar.inv_apply, AddChar.map_neg_eq_inv, Complex.star_def] using Circle.coe_inv_eq_conj (χ x)

private theorem charAlgebra_span : (charAlgebra (X := X)).toSubalgebra.toSubmodule =
    Submodule.span ℂ (range (charMap (X := X))) := by
  apply Algebra.adjoin_eq_span_of_subset
  refine Subset.trans ?_ Submodule.subset_span
  intro x hx
  refine Submonoid.closure_induction (fun _ => id) ?_ ?_ hx
  · refine ⟨⟨1, continuous_const⟩, ?_⟩
    ext x
    simp [charMap]
  · rintro _ _ _ _ ⟨⟨χ, hc⟩, rfl⟩ ⟨⟨ψ, hd⟩, rfl⟩
    refine ⟨⟨χ * ψ, hc.mul hd⟩, ?_⟩
    ext x
    simp [charMap]

private theorem char_span_dense
    (hsep : ∀ x y : X, x ≠ y → ∃ χ : AddChar X Circle, Continuous χ ∧ χ x ≠ χ y) :
    (Submodule.span ℂ (range (charMap (X := X)))).topologicalClosure = ⊤ := by
  rw [← charAlgebra_span]
  have hA : (charAlgebra (X := X)).SeparatesPoints := by
    intro x y hxy
    obtain ⟨χ, hc, hn⟩ := hsep x y hxy
    refine ⟨_, ⟨charMap ⟨χ, hc⟩, Algebra.subset_adjoin ⟨⟨χ, hc⟩, rfl⟩, rfl⟩, ?_⟩
    exact fun h => hn (Subtype.coe_injective h)
  exact congrArg (fun A : StarSubalgebra ℂ C(X, ℂ) => A.toSubalgebra.toSubmodule)
    (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
      (charAlgebra (X := X)) hA)

variable (μ : Measure X) [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]

 theorem int_cont (f : C(X, ℂ)) : Integrable f μ :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

 noncomputable def integralFunctional (u : C(X, ℂ)) : C(X, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ x, u x * f x ∂μ
      map_add' := by
        intro f g
        simp only [ContinuousMap.add_apply, mul_add]
        exact integral_add (int_cont μ (u * f)) (int_cont μ (u * g))
      map_smul' := by
        intro c f
        simp only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply]
        simp_rw [mul_left_comm (u _) c]
        exact integral_const_mul c _ }
    ‖u‖ (by
      intro f
      calc
        ‖∫ x, u x * f x ∂μ‖ ≤ ‖u‖ * ‖f‖ := by
          simpa using norm_integral_le_of_norm_le_const
            (μ := μ) (Filter.Eventually.of_forall (fun x => by
              rw [norm_mul]
              exact mul_le_mul (ContinuousMap.norm_coe_le_norm u x)
                (ContinuousMap.norm_coe_le_norm f x) (norm_nonneg _) (norm_nonneg _))))

theorem char_integral_zero (χ : AddChar X Circle) (hne : χ ≠ 1) :
    (∫ x, (χ x : ℂ) ∂μ) = 0 := by
  obtain ⟨z, hz⟩ : ∃ z, χ z ≠ 1 := by
    by_contra! h
    apply hne
    apply DFunLike.ext
    intro z
    exact h z
  have heq := integral_add_left_eq_self (μ := μ) (fun x => (χ x : ℂ)) z
  simp only [χ.map_add_eq_mul, Circle.coe_mul, integral_const_mul] at heq
  have hc : (χ z : ℂ) ≠ 1 := fun h => hz (Circle.coe_eq_one.mp h)
  by_contra hI
  exact hc ((mul_eq_right₀ hI).mp heq)

theorem uniqueness_of_characters_separate
    (hsep : ∀ x y : X, x ≠ y → ∃ χ : AddChar X Circle, Continuous χ ∧ χ x ≠ χ y)
    (h : X → ℂ) (hh : Continuous h)
    (hfourier : ∀ χ : AddChar X Circle, Continuous χ → χ ≠ 1 →
      (∫ x, h x * (χ x : ℂ) ∂μ) = 0) :
    ∀ x, h x = ∫ y, h y ∂μ := by
  let u : C(X, ℂ) := ⟨fun x => h x - ∫ y, h y ∂μ, hh.sub continuous_const⟩
  let L := integralFunctional μ u
  have hgen : ∀ f ∈ range (charMap (X := X)), f ∈ L.ker := by
    rintro _ ⟨⟨χ, hc⟩, rfl⟩
    change (∫ x, (h x - ∫ y, h y ∂μ) * (χ x : ℂ) ∂μ) = 0
    simp_rw [sub_mul]
    rw [integral_sub]
    · by_cases hn : χ = 1
      · subst χ
        simp
      · rw [hfourier χ hc hn, integral_const_mul, char_integral_zero μ χ hn]
        simp
    · exact int_cont μ (⟨h, hh⟩ * charMap ⟨χ, hc⟩)
    · exact (int_cont μ (charMap ⟨χ, hc⟩)).const_mul _
  have hspan : Submodule.span ℂ (range (charMap (X := X))) ≤ L.ker :=
    Submodule.span_le.mpr hgen
  have htop : (⊤ : Submodule ℂ C(X, ℂ)) ≤ L.ker := by
    rw [← char_span_dense hsep]
    exact Submodule.topologicalClosure_minimal _ hspan L.isClosed_ker
  have hzero : ∫ x, u x * star (u x) ∂μ = 0 := by
    have hm := htop (Submodule.mem_top (x := star u))
    exact hm
  have hreal : ∫ x, ‖u x‖ ^ 2 ∂μ = 0 := by
    have h := hzero
    simp_rw [Complex.star_def, Complex.mul_conj'] at h
    simp_rw [← Complex.ofReal_pow] at h
    rw [integral_complex_ofReal] at h
    exact Complex.ofReal_injective h
  have hae : (fun x => ‖u x‖ ^ 2) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _)
      ((u.continuous.norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))).mp hreal
  have hu : (u : X → ℂ) = 0 := by
    apply MeasureTheory.Measure.eq_of_ae_eq (μ := μ) _ u.continuous continuous_const
    filter_upwards [hae] with x hx
    change u x = 0
    exact norm_eq_zero.mp ((sq_eq_zero_iff).mp hx)
  intro x
  have hx := congrFun hu x
  exact sub_eq_zero.mp hx

end KPCompactFourier

namespace KPCompactFourier

abbrev AdditiveQuotient (F : Type) [Field F] [NumberField F] :=
  NumberField.AdeleRing (𝓞 F) F ⧸ NumberField.AdeleRing.principalSubgroup (𝓞 F) F

noncomputable instance quotientMeasurableSpace (F : Type) [Field F] [NumberField F] :
    MeasurableSpace (AdditiveQuotient F) := borel (AdditiveQuotient F)

instance quotientBorelSpace (F : Type) [Field F] [NumberField F] :
    BorelSpace (AdditiveQuotient F) := ⟨rfl⟩

end KPCompactFourier

theorem kp_adelic_character_exhaustion
    (F : Type) [Field F] [NumberField F]
    (ψ : AddChar (NumberField.AdeleRing (𝓞 F) F) Circle)
    (hψcont : Continuous ψ) (hψne : ψ ≠ 1)
    (hψF : ∀ t : F, ψ (algebraMap F (NumberField.AdeleRing (𝓞 F) F) t) = 1)
    (χ : AddChar (KPCompactFourier.AdditiveQuotient F) Circle)
    (hχcont : Continuous χ) (hχne : χ ≠ 1) :
    ∃! t : F, t ≠ 0 ∧ ∀ x : NumberField.AdeleRing (𝓞 F) F,
      χ (QuotientAddGroup.mk x) =
        ψ (algebraMap F (NumberField.AdeleRing (𝓞 F) F) t * x) := by
  let A := NumberField.AdeleRing (𝓞 F) F
  let S := NumberField.AdeleRing.principalSubgroup (𝓞 F) F
  let φ : AddChar A Circle := χ.compAddMonoidHom (QuotientAddGroup.mk' S)
  have hφ (x : A) : φ x = χ (QuotientAddGroup.mk x) := rfl
  have hφcont : Continuous φ := hχcont.comp QuotientAddGroup.continuous_mk
  have hφF (r : F) : φ (algebraMap F A r) = 1 := by
    rw [hφ]
    have hr : (QuotientAddGroup.mk (algebraMap F A r) : KPCompactFourier.AdditiveQuotient F) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr ⟨r, rfl⟩
    rw [hr, χ.map_zero_eq_one]
  obtain ⟨t, ht⟩ := KPCompactFourierSeparation.adelic_annihilator_scalar
    F ψ hψcont hψne hψF φ hφcont hφF
  have hformula (x : A) : χ (QuotientAddGroup.mk x) = ψ (algebraMap F A t * x) := ht x
  have htne : t ≠ 0 := by
    intro hzero
    apply hχne
    apply DFunLike.ext
    intro q
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    simpa [hzero] using hformula x
  refine ⟨t, ⟨htne, hformula⟩, ?_⟩
  intro s hs
  apply KPCompactFourierSeparation.scalar_character_injective ψ hψne
  funext x
  exact (hs.2 x).symm.trans (hformula x)

end DedekindZetaZeroFree

end

section

namespace DedekindZetaZeroFree

open MeasureTheory
open scoped NumberField

namespace KPCompactFourier

open MeasureTheory Set
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]

variable (μ : Measure X) [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]

end KPCompactFourier

namespace KPCompactFourier

noncomputable def representative (F : Type) [Field F] [NumberField F] :
    AdditiveQuotient F → NumberField.AdeleRing (𝓞 F) F := Quotient.out

noncomputable def unipotentFiber
    (F : Type) [Field F] [NumberField F] {G : Type*} [Group G]
    (n : AddChar (NumberField.AdeleRing (𝓞 F) F) G) (θ : G → ℂ) (g : G)
    (x : AdditiveQuotient F) : ℂ :=
  θ (n (representative F x) * g)

noncomputable def fourierPeriod
    (F : Type) [Field F] [NumberField F] {G : Type*} [Group G]
    (μ : Measure (AdditiveQuotient F))
    (ψ : AddChar (NumberField.AdeleRing (𝓞 F) F) Circle)
    (n : AddChar (NumberField.AdeleRing (𝓞 F) F) G) (θ : G → ℂ) (g : G) : ℂ :=
  ∫ x, unipotentFiber F n θ g x * (ψ (representative F x) : ℂ) ∂μ

end KPCompactFourier

theorem kp_adelic_scaled_character
    (F : Type) [Field F] [NumberField F]
    (ψ : AddChar (NumberField.AdeleRing (𝓞 F) F) Circle)
    (hψcont : Continuous ψ) (hψne : ψ ≠ 1)
    (hψF : ∀ t : F, ψ (algebraMap F (NumberField.AdeleRing (𝓞 F) F) t) = 1)
    (t : F) (ht : t ≠ 0) :
    ∃! χ : AddChar (KPCompactFourier.AdditiveQuotient F) Circle,
      Continuous χ ∧ χ ≠ 1 ∧ ∀ x : NumberField.AdeleRing (𝓞 F) F,
        χ (QuotientAddGroup.mk x) =
          ψ (algebraMap F (NumberField.AdeleRing (𝓞 F) F) t * x) := by
  let A := NumberField.AdeleRing (𝓞 F) F
  let S := NumberField.AdeleRing.principalSubgroup (𝓞 F) F
  let m : A →+ A :=
    { toFun := fun x => algebraMap F A t * x
      map_zero' := mul_zero _
      map_add' := mul_add _ }
  let φ := ψ.compAddMonoidHom m
  have hS : S ≤ φ.toAddMonoidHom.ker := by
    rintro x ⟨r, rfl⟩
    change Additive.ofMul (ψ (algebraMap F A t * algebraMap F A r)) = 0
    rw [← map_mul, hψF]
    rfl
  let χ : AddChar (KPCompactFourier.AdditiveQuotient F) Circle :=
    AddChar.toAddMonoidHomEquiv.symm (QuotientAddGroup.lift S φ.toAddMonoidHom hS)
  have hχ : ∀ x : A, χ (QuotientAddGroup.mk x) = ψ (algebraMap F A t * x) := by
    intro x
    change Additive.toMul ((QuotientAddGroup.lift S φ.toAddMonoidHom hS)
      (QuotientAddGroup.mk x)) = _
    rw [QuotientAddGroup.lift_mk']
    rfl
  refine ⟨χ, ⟨?_, ?_, hχ⟩, ?_⟩
  · apply (QuotientAddGroup.isQuotientMap_mk S).continuous_iff.mpr
    change Continuous (fun x : A => χ (QuotientAddGroup.mk x))
    simp_rw [hχ]
    exact hψcont.comp (continuous_const.mul continuous_id)
  · intro heq
    apply hψne
    apply DFunLike.ext
    intro x
    have hx := hχ (algebraMap F A t⁻¹ * x)
    rw [heq] at hx
    have hinv : algebraMap F A t * algebraMap F A t⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ ht, map_one]
    simpa [← mul_assoc, hinv] using hx.symm
  · intro χ' hχ'
    apply DFunLike.ext
    intro q
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    exact (hχ'.2.2 x).trans (hχ x).symm

theorem kp_additive_adelic_fourier_uniqueness
    (F : Type) [Field F] [NumberField F]
    [CompactSpace (KPCompactFourier.AdditiveQuotient F)]
    [T2Space (KPCompactFourier.AdditiveQuotient F)]
    (μ : Measure (KPCompactFourier.AdditiveQuotient F))
    [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]
    (h : KPCompactFourier.AdditiveQuotient F → ℂ) (hh : Continuous h)
    (hfourier : ∀ χ : AddChar (KPCompactFourier.AdditiveQuotient F) Circle,
      Continuous χ → χ ≠ 1 → (∫ x, h x * (χ x : ℂ) ∂μ) = 0) :
    ∀ x, h x = ∫ y, h y ∂μ := by
  exact KPCompactFourier.uniqueness_of_characters_separate μ
    (AdelicSeparation.additiveAdeleQuotient_characters_separate F) h hh hfourier

theorem kp_right_translate_periods_force_constant
    (F : Type) [Field F] [NumberField F]
    [CompactSpace (KPCompactFourier.AdditiveQuotient F)]
    [T2Space (KPCompactFourier.AdditiveQuotient F)]
    (μ : Measure (KPCompactFourier.AdditiveQuotient F))
    [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]
    (ψ : AddChar (NumberField.AdeleRing (𝓞 F) F) Circle)
    (hψcont : Continuous ψ) (hψne : ψ ≠ 1)
    (hψF : ∀ t : F, ψ (algebraMap F (NumberField.AdeleRing (𝓞 F) F) t) = 1)
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (n : AddChar (NumberField.AdeleRing (𝓞 F) F) G) (hncont : Continuous n)
    (a : Fˣ → G)
    (hconj : ∀ (t : Fˣ) (x : NumberField.AdeleRing (𝓞 F) F),
      n x * a t = a t * n (algebraMap F (NumberField.AdeleRing (𝓞 F) F) (↑t⁻¹ : F) * x))
    (θ : G → ℂ) (hθcont : Continuous θ)
    (hθn : ∀ (t : F) (g : G),
      θ (n (algebraMap F (NumberField.AdeleRing (𝓞 F) F) t) * g) = θ g)
    (hθa : ∀ (t : Fˣ) (g : G), θ (a t * g) = θ g)
    (hperiod : ∀ g, KPCompactFourier.fourierPeriod F μ ψ n θ g = 0) :
    ∀ (g : G) (x : KPCompactFourier.AdditiveQuotient F),
      KPCompactFourier.unipotentFiber F n θ g x =
        ∫ y, KPCompactFourier.unipotentFiber F n θ g y ∂μ := by
  let A := NumberField.AdeleRing (𝓞 F) F
  let S := NumberField.AdeleRing.principalSubgroup (𝓞 F) F
  let Q := KPCompactFourier.AdditiveQuotient F
  have hfiber (g : G) (z : A) :
      KPCompactFourier.unipotentFiber F n θ g (QuotientAddGroup.mk z) = θ (n z * g) := by
    obtain ⟨r, hr⟩ := QuotientAddGroup.mk_out_eq_add S z
    obtain ⟨s, hs⟩ := r.property
    change θ (n (Quotient.out (QuotientAddGroup.mk z)) * g) = _
    rw [hr, ← hs, add_comm, n.map_add_eq_mul, mul_assoc, hθn]
  have hfcont (g : G) : Continuous (KPCompactFourier.unipotentFiber F n θ g) := by
    apply (QuotientAddGroup.isQuotientMap_mk S).continuous_iff.mpr
    change Continuous (fun z : A => KPCompactFourier.unipotentFiber F n θ g
      (QuotientAddGroup.mk z))
    simp_rw [hfiber]
    exact hθcont.comp (hncont.mul continuous_const)
  intro g
  apply kp_additive_adelic_fourier_uniqueness F μ _ (hfcont g)
  intro χ hχcont hχne
  obtain ⟨t, ⟨ht, hχ⟩, _⟩ :=
    kp_adelic_character_exhaustion F ψ hψcont hψne hψF χ hχcont hχne
  let u : Fˣ := Units.mk0 t ht
  let m : A →+ A :=
    { toFun := fun z => algebraMap F A t * z
      map_zero' := mul_zero _
      map_add' := mul_add _ }
  have hS : S ≤ ((QuotientAddGroup.mk' S).comp m).ker := by
    rintro z ⟨s, rfl⟩
    change QuotientAddGroup.mk (algebraMap F A t * algebraMap F A s) = 0
    rw [← map_mul]
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨t * s, rfl⟩
  let D : Q →+ Q := QuotientAddGroup.lift S ((QuotientAddGroup.mk' S).comp m) hS
  have hD (z : A) : D (QuotientAddGroup.mk z) =
      QuotientAddGroup.mk (algebraMap F A t * z) := QuotientAddGroup.lift_mk' S hS z
  have hDcont : Continuous D := by
    apply (QuotientAddGroup.isQuotientMap_mk S).continuous_iff.mpr
    change Continuous (fun z : A => D (QuotientAddGroup.mk z))
    simp_rw [hD]
    exact QuotientAddGroup.continuous_mk.comp (continuous_const.mul continuous_id)
  have hinv : algebraMap F A t * algebraMap F A t⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ ht, map_one]
  have hDsurj : Function.Surjective D := by
    intro q
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective q
    refine ⟨QuotientAddGroup.mk (algebraMap F A t⁻¹ * z), ?_⟩
    rw [hD, ← mul_assoc, hinv, one_mul]
  have hDmp : MeasurePreserving D μ μ := D.measurePreserving hDcont hDsurj rfl
  have htransform (q : Q) :
      KPCompactFourier.unipotentFiber F n θ (a u * g) (D q) *
        (ψ (KPCompactFourier.representative F (D q)) : ℂ) =
      KPCompactFourier.unipotentFiber F n θ g q * (χ q : ℂ) := by
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective q
    rw [hD, hfiber, hfiber]
    have hrep : ψ (KPCompactFourier.representative F
        (QuotientAddGroup.mk (algebraMap F A t * z))) = ψ (algebraMap F A t * z) := by
      obtain ⟨r, hr⟩ := QuotientAddGroup.mk_out_eq_add S (algebraMap F A t * z)
      obtain ⟨s, hs⟩ := r.property
      change ψ (Quotient.out _) = _
      rw [hr, ← hs, ψ.map_add_eq_mul, hψF, mul_one]
    rw [hrep, hχ]
    congr 1
    rw [← mul_assoc, hconj, mul_assoc, hθa]
    congr 2
    apply congrArg n
    change algebraMap F A t⁻¹ * (algebraMap F A t * z) = z
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ ht, map_one, one_mul]
  obtain ⟨χψ, ⟨hχψcont, _, hχψ⟩, _⟩ :=
    kp_adelic_scaled_character F ψ hψcont hψne hψF 1 one_ne_zero
  have hχψrep (q : Q) : χψ q = ψ (KPCompactFourier.representative F q) := by
    have hr := hχψ (KPCompactFourier.representative F q)
    simpa [KPCompactFourier.representative, map_one, Quotient.out_eq'] using hr
  have hintcont : Continuous (fun q : Q =>
      KPCompactFourier.unipotentFiber F n θ (a u * g) q *
        (ψ (KPCompactFourier.representative F q) : ℂ)) := by
    simp_rw [← hχψrep]
    exact (hfcont _).mul (continuous_subtype_val.comp hχψcont)
  have hint := integral_map_of_stronglyMeasurable (μ := μ)
    hDcont.measurable hintcont.stronglyMeasurable
  rw [hDmp.map_eq] at hint
  simp_rw [htransform] at hint
  exact hint.symm.trans (hperiod (a u * g))

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.GenericityAndPeriodNonvanishing
section






open MeasureTheory
open scoped NumberField MatrixGroups

namespace DedekindZetaZeroFree.KPGlobalGenericity

theorem split_root_invariance {G : Type*} [Group G]
    (j : SL(2, ℂ) →* G) (θ : G → ℂ)
    (hupper : ∀ (z : ℂ) (g : G),
      θ (j (Matrix.SpecialLinearGroup.transvection (i := 0) (j := 1) (by decide) z) * g) = θ g)
    (hlower : ∀ (z : ℂ) (g : G),
      θ (j (Matrix.SpecialLinearGroup.transvection (i := 1) (j := 0) (by decide) z) * g) = θ g) :
    ∀ s g, θ (j s * g) = θ g := by
  intro s
  apply Matrix.SL2.transvection_induction
      (fun s => ∀ g, θ (j s * g) = θ g) ?_ ?_ s
  · intro i k hik z
    fin_cases i <;> fin_cases k
    · exact (hik rfl).elim
    · exact hupper z
    · exact hlower z
    · exact (hik rfl).elim
  · intro A B hA hB g
    rw [map_mul, mul_assoc, hA, hB]

theorem unipotentFiber_eq
    (F : Type) [Field F] [NumberField F]
    {G : Type*} [Group G]
    (n : AddChar (NumberField.AdeleRing (𝓞 F) F) G) (θ : G → ℂ)
    (hθn : ∀ (t : F) (g : G),
      θ (n (algebraMap F (NumberField.AdeleRing (𝓞 F) F) t) * g) = θ g)
    (g : G) (x : NumberField.AdeleRing (𝓞 F) F) :
    KPCompactFourier.unipotentFiber F n θ g (QuotientAddGroup.mk x) = θ (n x * g) := by
  let r := KPCompactFourier.representative F (QuotientAddGroup.mk x)
  have hr : (QuotientAddGroup.mk r : KPCompactFourier.AdditiveQuotient F) = QuotientAddGroup.mk x :=
    Quotient.out_eq' _
  have hm : r - x ∈ NumberField.AdeleRing.principalSubgroup (𝓞 F) F :=
    QuotientAddGroup.eq_iff_sub_mem.mp hr
  obtain ⟨t, ht⟩ := hm
  have hr' : r = algebraMap F (NumberField.AdeleRing (𝓞 F) F) t + x := by
    rw [ht]; abel
  change θ (n r * g) = _
  rw [hr', AddChar.map_add_eq_mul, mul_assoc, hθn]

end DedekindZetaZeroFree.KPGlobalGenericity

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.AdditiveCompactness
section








noncomputable section

namespace DedekindZetaZeroFree.KPAdelicQuotient

open NumberField KPAdelicTopology KPAdelicDiagonal

variable (F : Type) [Field F] [NumberField F]

def quotientMap : Adeles F →+ (Adeles F ⧸ principalSubgroup F) :=
  QuotientAddGroup.mk' (principalSubgroup F)

instance quotient_t2Space : T2Space (Adeles F ⧸ principalSubgroup F) := by
  letI : IsClosed (principalSubgroup F : Set (Adeles F)) := principalSubgroup_isClosed F
  infer_instance

theorem exists_compact_infinite_cover :
    ∃ C : Set (InfiniteAdeleRing F), IsCompact C ∧
      (quotientMap F) ''
        (C ×ˢ (integralAdeles F : Set (FiniteAdeles F))) = Set.univ := by
  classical
  let b := mixedEmbedding.latticeBasis F
  let e : InfiniteAdeleRing F ≃ₜ mixedEmbedding.mixedSpace F :=
    (PoissonArch.infiniteAdeleToSpace F).toHomeomorph.trans
      (mixedEmbedding.euclidean.toMixed F).toHomeomorph
  have he (x : InfiniteAdeleRing F) :
      e x = InfiniteAdeleRing.ringEquiv_mixedSpace F x :=
    PoissonArch.infiniteAdeleToSpace_coordinates F x
  let C : Set (InfiniteAdeleRing F) := e ⁻¹' (b.parallelepiped : Set _)
  refine ⟨C, e.isCompact_preimage.mpr b.parallelepiped.isCompact, ?_⟩
  apply Set.eq_univ_of_forall
  intro q
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective (principalSubgroup F) q
  obtain ⟨r, hr⟩ := exists_integral_remainder F a.2
  let y := e (a.1 - algebraMap F (InfiniteAdeleRing F) r)
  have hf : (ZSpan.floor b y : mixedEmbedding.mixedSpace F) ∈
      mixedEmbedding.integerLattice F :=
    (mixedEmbedding.mem_span_latticeBasis F).mp (ZSpan.floor b y).property
  obtain ⟨s, hs⟩ := hf
  let z : F := r + (s : F)
  refine ⟨a - algebraMap F (Adeles F) z, ⟨?_, ?_⟩, ?_⟩
  · change e (a.1 - algebraMap F (InfiniteAdeleRing F) z) ∈
      (b.parallelepiped : Set _)
    have hs' : mixedEmbedding F (s : F) = (ZSpan.floor b y : mixedEmbedding.mixedSpace F) := hs
    have hmap (x : InfiniteAdeleRing F) (t : F) :
        e (x - algebraMap F (InfiniteAdeleRing F) t) = e x - mixedEmbedding F t := by
      simp only [he, map_sub, ← InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp]
    have hfrac : e (a.1 - algebraMap F (InfiniteAdeleRing F) z) = ZSpan.fract b y := by
      rw [ZSpan.fract_apply, ← hs']
      change e (a.1 - algebraMap F (InfiniteAdeleRing F) (r + (s : F))) =
        e (a.1 - algebraMap F (InfiniteAdeleRing F) r) - mixedEmbedding F (s : F)
      rw [hmap, hmap, map_add]
      abel
    rw [hfrac]
    exact ZSpan.fundamentalDomain_subset_parallelepiped b
      (ZSpan.fract_mem_fundamentalDomain b y)
  · change a.2 - algebraMap F (FiniteAdeles F) z ∈ integralAdeles F
    have hsfin : algebraMap F (FiniteAdeles F) (s : F) ∈ integralAdeles F := by
      intro v
      exact IsDedekindDomain.HeightOneSpectrum.coe_algebraMap_mem (RingOfIntegers F) F v s
    dsimp [z]
    rw [map_add, ← sub_sub]
    exact (integralAdeles F).sub_mem hr hsfin
  · change QuotientAddGroup.mk (a - algebraMap F (Adeles F) z) = QuotientAddGroup.mk a
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    have hz : algebraMap F (Adeles F) z ∈ principalSubgroup F := ⟨z, rfl⟩
    simpa only [sub_sub_cancel_left] using (principalSubgroup F).neg_mem hz

instance quotient_compactSpace : CompactSpace (Adeles F ⧸ principalSubgroup F) := by
  obtain ⟨C, hC, hcover⟩ := exists_compact_infinite_cover F
  apply isCompact_univ_iff.mp
  rw [← hcover]
  exact (hC.prod (integralAdeles_isCompact F)).image QuotientAddGroup.continuous_mk

end DedekindZetaZeroFree.KPAdelicQuotient

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Poisson.AdditivePeriodization
section








noncomputable section

namespace DedekindZetaZeroFree.KPChamberAdditivePeriodization

open MeasureTheory NumberField
open scoped ENNReal NNReal

variable (F : Type) [Field F] [NumberField F]

 abbrev A := NumberField.AdeleRing (𝓞 F) F
 abbrev Q := A F ⧸ NumberField.AdeleRing.principalSubgroup (𝓞 F) F

def CompatibleHaar (dx : Measure (A F)) (dq : Measure (Q F)) : Prop :=
  ∃ domain : Set (A F), MeasurableSet domain ∧
    IsAddFundamentalDomain
      (NumberField.AdeleRing.principalSubgroup (𝓞 F) F) domain dx ∧
    dx domain = 1 ∧ dq = (dx.restrict domain).map
      (QuotientAddGroup.mk' (NumberField.AdeleRing.principalSubgroup (𝓞 F) F))

def nonnegativePeriod (h : A F → ℝ≥0∞) (q : Q F) : ℝ≥0∞ :=
  ∑' t : F, h (algebraMap F (A F) t + Quotient.out q)

def normPeriod (h : A F → ℂ) (q : Q F) : ℝ≥0∞ :=
  nonnegativePeriod F (fun a => ENNReal.ofReal ‖h a‖) q

def complexPeriod (h : A F → ℂ) (q : Q F) : ℂ :=
  ∑' t : F, h (algebraMap F (A F) t + Quotient.out q)

theorem nonnegativePeriod_eq_sum (h : A F → ℝ≥0∞) (x : A F) :
    nonnegativePeriod F h (QuotientAddGroup.mk x) =
      ∑' t : F, h (algebraMap F (A F) t + x) := by
  classical
  have hout : (QuotientAddGroup.mk (Quotient.out (QuotientAddGroup.mk x : Q F)) : Q F) =
      QuotientAddGroup.mk x := Quotient.out_eq _
  obtain ⟨s, hs⟩ := (QuotientAddGroup.eq_iff_sub_mem.mp hout)
  have hx : Quotient.out (QuotientAddGroup.mk x : Q F) = algebraMap F (A F) s + x := by
    rw [hs]
    abel
  unfold nonnegativePeriod
  rw [hx]
  convert (Equiv.addRight s).tsum_eq (fun t : F => h (algebraMap F (A F) t + x)) using 1
  simp only [Equiv.coe_addRight, map_add, add_assoc]

theorem complexPeriod_eq_sum (h : A F → ℂ) (x : A F) :
    complexPeriod F h (QuotientAddGroup.mk x) =
      ∑' t : F, h (algebraMap F (A F) t + x) := by
  classical
  have hout : (QuotientAddGroup.mk (Quotient.out (QuotientAddGroup.mk x : Q F)) : Q F) =
      QuotientAddGroup.mk x := Quotient.out_eq _
  obtain ⟨s, hs⟩ := (QuotientAddGroup.eq_iff_sub_mem.mp hout)
  have hx : Quotient.out (QuotientAddGroup.mk x : Q F) = algebraMap F (A F) s + x := by
    rw [hs]
    abel
  unfold complexPeriod
  rw [hx]
  convert (Equiv.addRight s).tsum_eq (fun t : F => h (algebraMap F (A F) t + x)) using 1
  simp only [Equiv.coe_addRight, map_add, add_assoc]

private theorem adele_polish : PolishSpace (A F) := by
  letI := IsTopologicalAddGroup.rightUniformSpace (A F)
  letI := isUniformAddGroup_of_addCommGroup (G := A F)
  letI := IsRightUniformAddGroup.completeSpace_of_weaklyLocallyCompactSpace (A F)
  letI := IsUniformAddGroup.uniformity_countably_generated (α := A F)
  infer_instance

private theorem measurable_nonnegativePeriod (h : A F → ℝ≥0∞) (hh : Measurable h) :
    Measurable (nonnegativePeriod F h) := by
  letI : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  letI := adele_polish F
  have hm : Measurable (QuotientAddGroup.mk' (AdeleRing.principalSubgroup (𝓞 F) F)) :=
    QuotientAddGroup.continuous_mk.measurable
  apply (hm.measurable_comp_iff_of_surjective
    (QuotientAddGroup.mk'_surjective _)).mp
  change Measurable (fun x : A F => nonnegativePeriod F h (QuotientAddGroup.mk x))
  simp_rw [nonnegativePeriod_eq_sum]
  exact Measurable.tsum fun t => hh.comp (measurable_const.add measurable_id)

private theorem measurable_complexPeriod (h : A F → ℂ) (hh : Measurable h) :
    Measurable (complexPeriod F h) := by
  letI : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  letI := adele_polish F
  have hm : Measurable (QuotientAddGroup.mk' (AdeleRing.principalSubgroup (𝓞 F) F)) :=
    QuotientAddGroup.continuous_mk.measurable
  apply (hm.measurable_comp_iff_of_surjective
    (QuotientAddGroup.mk'_surjective _)).mp
  change Measurable (fun x : A F => complexPeriod F h (QuotientAddGroup.mk x))
  simp_rw [complexPeriod_eq_sum]
  exact Measurable.tsum fun t => hh.comp (measurable_const.add measurable_id)

theorem lintegral_nonnegativePeriod (dx : Measure (A F)) (dq : Measure (Q F))
    [dx.IsAddHaarMeasure] [dq.IsAddHaarMeasure] [IsProbabilityMeasure dq]
    (hnorm : CompatibleHaar F dx dq) (h : A F → ℝ≥0∞)
    (hh : Measurable h) :
    ∫⁻ q, nonnegativePeriod F h q ∂dq = ∫⁻ x, h x ∂dx := by
  letI : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  let e := KPAdelicDiagonal.diagonalAddEquiv F
  letI : Countable (AdeleRing.principalSubgroup (𝓞 F) F) := e.toEquiv.countable_iff.mp inferInstance
  obtain ⟨domain, hd, hfd, _hmass, rfl⟩ := hnorm
  have hm : Measurable (QuotientAddGroup.mk' (AdeleRing.principalSubgroup (𝓞 F) F)) :=
    QuotientAddGroup.continuous_mk.measurable
  rw [lintegral_map (measurable_nonnegativePeriod F h hh) hm]
  change (∫⁻ x in domain, nonnegativePeriod F h (QuotientAddGroup.mk x) ∂dx) = _
  simp_rw [nonnegativePeriod_eq_sum]
  have ht : ∀ t : F, AEMeasurable (fun x : A F => h (algebraMap F (A F) t + x)) (dx.restrict domain) :=
    fun t => (hh.comp (measurable_const.add measurable_id)).aemeasurable
  rw [lintegral_tsum ht]
  rw [hfd.lintegral_eq_tsum'' h]
  exact e.toEquiv.tsum_eq (fun t => ∫⁻ x in domain, h (t +ᵥ x) ∂dx)

theorem integral_complexPeriod (dx : Measure (A F)) (dq : Measure (Q F))
    [dx.IsAddHaarMeasure] [dq.IsAddHaarMeasure] [IsProbabilityMeasure dq]
    (hnorm : CompatibleHaar F dx dq) (h : A F → ℂ)
    (hh : Measurable h)
    (hfinite : ∫⁻ q, normPeriod F h q ∂dq < ⊤) :
    Integrable h dx ∧
      (∀ᵐ q ∂dq, Summable (fun t : F => h (algebraMap F (A F) t + Quotient.out q))) ∧
      Integrable (complexPeriod F h) dq ∧
      ∫ q, complexPeriod F h q ∂dq = ∫ x, h x ∂dx := by
  letI : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  have hnormmeas : Measurable (normPeriod F h) :=
    measurable_nonnegativePeriod F _ hh.norm.ennreal_ofReal
  have hup : Integrable h dx := by
    refine ⟨hh.aestronglyMeasurable, ?_⟩
    have hid := lintegral_nonnegativePeriod F dx dq hnorm _ hh.norm.ennreal_ofReal
    change (∫⁻ x, ‖h x‖ₑ ∂dx) < ⊤
    simpa only [normPeriod, ← ofReal_norm_eq_enorm, hid] using hfinite
  have hsum : ∀ᵐ q ∂dq, Summable (fun t : F => h (algebraMap F (A F) t + Quotient.out q)) := by
    filter_upwards [ae_lt_top hnormmeas hfinite.ne] with q hq
    apply Summable.of_norm
    apply (ENNReal.tsum_coe_ne_top_iff_summable_coe (f := fun t : F => ‖h (algebraMap F (A F) t + Quotient.out q)‖₊)).mp
    simpa only [normPeriod, nonnegativePeriod, ofReal_norm_eq_enorm, enorm_eq_nnnorm] using hq.ne
  have hcp := measurable_complexPeriod F h hh
  have hdown : Integrable (complexPeriod F h) dq := by
    refine ⟨hcp.aestronglyMeasurable, lt_of_le_of_lt ?_ hfinite⟩
    apply lintegral_mono
    intro q
    simpa only [complexPeriod, normPeriod, nonnegativePeriod, ofReal_norm_eq_enorm]
      using (enorm_tsum_le_tsum_enorm (f := fun t : F => h (algebraMap F (A F) t + Quotient.out q)))
  refine ⟨hup, hsum, hdown, ?_⟩
  let e := KPAdelicDiagonal.diagonalAddEquiv F
  letI : Countable (AdeleRing.principalSubgroup (𝓞 F) F) := e.toEquiv.countable_iff.mp inferInstance
  obtain ⟨domain, hd, hfd, _hmass, rfl⟩ := hnorm
  have hm : Measurable (QuotientAddGroup.mk' (AdeleRing.principalSubgroup (𝓞 F) F)) :=
    QuotientAddGroup.continuous_mk.measurable
  rw [integral_map hm.aemeasurable hcp.aestronglyMeasurable]
  change (∫ x in domain, complexPeriod F h (QuotientAddGroup.mk x) ∂dx) = _
  simp_rw [complexPeriod_eq_sum]
  have ht : ∀ t : F, AEStronglyMeasurable
      (fun x : A F => h (algebraMap F (A F) t + x)) (dx.restrict domain) :=
    fun t => (hh.comp (measurable_const.add measurable_id)).aestronglyMeasurable
  rw [integral_tsum ht]
  · rw [hfd.integral_eq_tsum'' h hup]
    exact e.toEquiv.tsum_eq (fun t => ∫ x in domain, h (t +ᵥ x) ∂dx)
  · have he := e.toEquiv.tsum_eq (fun t => ∫⁻ x in domain, ‖h (t +ᵥ x)‖ₑ ∂dx)
    have hid := hfd.lintegral_eq_tsum'' (fun x => ‖h x‖ₑ)
    have hn : (∑' t : F, ∫⁻ x in domain, ‖h (algebraMap F (A F) t + x)‖ₑ ∂dx) =
        ∫⁻ x, ‖h x‖ₑ ∂dx := he.trans hid.symm
    rw [hn]
    exact hup.2.ne

end DedekindZetaZeroFree.KPChamberAdditivePeriodization

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.Borel.RootFibersAndHaar
section









noncomputable section
open scoped NumberField
open NumberField IsDedekindDomain MeasureTheory
namespace DedekindZetaZeroFree.KPWildRawSourceConstruction

def sourceFiber (F : Type) [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (b : KPGlobalTorusFunctionData.borel F ζ hζ) :
    (KPGlobalTorusFunctionData.G F ζ hζ → ℂ) →ₗ[ℂ]
      (KPCompactFourier.AdditiveQuotient F → ℂ) where
  toFun θ x := θ (KPGlobalTorusFunctionData.N F ζ hζ
    (KPCompactFourier.representative F x) * b.val)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end DedekindZetaZeroFree.KPWildRawSourceConstruction

namespace DedekindZetaZeroFree.KPWildKernelSource

def rawBorelRootFiber (F : Type) [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (θ : KPGlobalTorusFunctionData.G F ζ hζ → ℂ)
    (b : KPGlobalTorusFunctionData.borel F ζ hζ)
    (x : KPCompactFourier.AdditiveQuotient F) : ℂ :=
  θ (KPGlobalTorusFunctionData.N F ζ hζ (KPCompactFourier.representative F x) * b.val)

end DedekindZetaZeroFree.KPWildKernelSource

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Fourier.UniformRationalCoefficientMajorant
section









noncomputable section
namespace DedekindZetaZeroFree.ThetaRationalFourierSummation

open NumberField IsDedekindDomain MeasureTheory
open scoped NumberField Classical

def rationalFrequency (F : Type) [Field F] [NumberField F]
    (ψ : ContinuousAddChar (KPAdditiveQuotient F)) (ν : F)
    (q : KPAdditiveQuotient F) : ℂ :=
  ψ.toAddChar (QuotientAddGroup.mk
    (-(algebraMap F (KPAdeles F) ν * Quotient.out q)))

theorem rationalFrequency_mk (F : Type) [Field F] [NumberField F]
    (ψ : ContinuousAddChar (KPAdditiveQuotient F)) (ν : F) (x : KPAdeles F) :
    rationalFrequency F ψ ν (QuotientAddGroup.mk x) =
      ψ.toAddChar (QuotientAddGroup.mk (-(algebraMap F (KPAdeles F) ν * x))) := by
  unfold rationalFrequency
  obtain ⟨r, hr⟩ := QuotientAddGroup.mk_out_eq_add
    (NumberField.AdeleRing.principalSubgroup (𝓞 F) F) x
  obtain ⟨s, hs⟩ := r.property
  rw [hr]
  apply congrArg ψ.toAddChar
  apply QuotientAddGroup.eq.mpr
  refine ⟨ν * s, ?_⟩
  rw [map_mul, hs]
  ring

theorem rationalFrequency_add (F : Type) [Field F] [NumberField F]
    (ψ : ContinuousAddChar (KPAdditiveQuotient F)) (ν : F)
    (q r : KPAdditiveQuotient F) :
    rationalFrequency F ψ ν (q + r) =
      rationalFrequency F ψ ν q * rationalFrequency F ψ ν r := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective r
  rw [← QuotientAddGroup.mk_add, rationalFrequency_mk, rationalFrequency_mk,
    rationalFrequency_mk, mul_add, neg_add, QuotientAddGroup.mk_add,
    ψ.toAddChar.map_add_eq_mul]

theorem rationalFrequency_continuous (F : Type) [Field F] [NumberField F]
    (ψ : ContinuousAddChar (KPAdditiveQuotient F)) (ν : F) :
    Continuous (rationalFrequency F ψ ν) := by
  apply (QuotientAddGroup.isQuotientMap_mk
    (AdeleRing.principalSubgroup (𝓞 F) F)).continuous_iff.mpr
  change Continuous (fun x : KPAdeles F => rationalFrequency F ψ ν (QuotientAddGroup.mk x))
  simp_rw [rationalFrequency_mk]
  exact ψ.continuous_toFun.comp (QuotientAddGroup.continuous_mk.comp
    ((continuous_const.mul continuous_id).neg))

theorem compactTorus_family_derivative_bound {d P : Type*} [Fintype d]
    [TopologicalSpace P] [CompactSpace P]
    (f : P → C(UnitAddTorus d, ℂ)) (N : ℕ)
    (hderivatives : ∀ k ≤ N, Continuous (fun z : P × (d → ℝ) =>
      iteratedFDeriv ℝ k (compactTorusLift (f z.1)) z.2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p k, k ≤ N → ∀ x : d → ℝ,
      ‖iteratedFDeriv ℝ k (compactTorusLift (f p)) x‖ ≤ C := by
  classical
  have htranslate (p : P) (m : d → ℤ) :
      (fun x : d → ℝ => compactTorusLift (f p) (x + fun i => (m i : ℝ))) =
        compactTorusLift (f p) := by
    funext x
    apply congrArg (f p)
    funext i
    simp only [Pi.add_apply, AddCircle.coe_add]
    have hz : ((m i : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_eq_zero_iff]
      exact ⟨m i, by simp⟩
    simp [hz]
  have hjettranslate (p : P) (m : d → ℤ) (k : ℕ) (x : d → ℝ) :
      iteratedFDeriv ℝ k (compactTorusLift (f p)) (x + fun i => (m i : ℝ)) =
        iteratedFDeriv ℝ k (compactTorusLift (f p)) x := by
    rw [← iteratedFDeriv_comp_add_right, htranslate]
  have hc : IsCompact ((Set.univ : Set P) ×ˢ Set.Icc (0 : d → ℝ) 1) :=
    isCompact_univ.prod isCompact_Icc
  have hb : ∀ k : Fin (N + 1), ∃ C : ℝ, ∀ z ∈
      ((Set.univ : Set P) ×ˢ Set.Icc (0 : d → ℝ) 1),
      ‖iteratedFDeriv ℝ k (compactTorusLift (f z.1)) z.2‖ ≤ C := by
    intro k
    obtain ⟨C, hC⟩ := hc.bddAbove_image
      ((hderivatives k (Nat.le_of_lt_succ k.isLt)).norm.continuousOn)
    exact ⟨C, fun z hz => hC (Set.mem_image_of_mem _ hz)⟩
  choose B hB using hb
  refine ⟨max 0 (Finset.univ.sup' Finset.univ_nonempty B), le_max_left _ _, ?_⟩
  intro p k hk x
  let y : d → ℝ := fun i => Int.fract (x i)
  have hy : y ∈ Set.Icc (0 : d → ℝ) 1 :=
    ⟨fun i => Int.fract_nonneg _, fun i => (Int.fract_lt_one _).le⟩
  have hx : x = y + fun i => (Int.floor (x i) : ℝ) := by
    funext i
    exact (Int.fract_add_floor (x i)).symm
  rw [hx, hjettranslate]
  exact (hB ⟨k, Nat.lt_succ_of_le hk⟩ (p, y) ⟨Set.mem_univ _, hy⟩).trans
    ((Finset.le_sup' B (Finset.mem_univ _)).trans (le_max_right _ _))

private theorem majorant_lattice_coordinates {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {d : Type*} [Fintype d] (b : Module.Basis d ℤ L) :
    ∃ (c : E ≃L[ℝ] (d → ℝ)) (t : (E ⧸ L.toAddSubgroup) ≃ₜ+ UnitAddTorus d),
      ∀ x, t (QuotientAddGroup.mk x) = fun i => (c x i : UnitAddCircle) := by
  let c := b.ofZLatticeBasis ℝ
  let f : E →+ UnitAddTorus d :=
    { toFun := fun x i => (c.equivFun x i : UnitAddCircle)
      map_zero' := by ext i; simp
      map_add' := by intros x y; ext i; simp }
  have hf : Continuous f := by
    apply continuous_pi
    intro i
    exact QuotientAddGroup.continuous_mk.comp
      ((continuous_apply i).comp c.equivFun.toContinuousLinearEquiv.continuous)
  have hs : Function.Surjective f := by
    intro y
    have hy (i : d) : ∃ r : ℝ, (r : UnitAddCircle) = y i :=
      QuotientAddGroup.mk_surjective (y i)
    choose r hr using hy
    refine ⟨c.equivFun.symm r, ?_⟩
    ext i
    change (c.equivFun (c.equivFun.symm r) i : UnitAddCircle) = y i
    rw [LinearEquiv.apply_symm_apply]
    exact hr i
  have hk : L.toAddSubgroup = f.ker := by
    ext x
    change x ∈ L ↔ f x = 0
    rw [← b.ofZLatticeBasis_span ℝ, c.mem_span_iff_repr_mem ℤ]
    constructor
    · intro hx
      ext i
      obtain ⟨n, hn⟩ := hx i
      apply (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr
      exact ⟨n, by simpa [c, f, Module.Basis.equivFun_apply] using hn⟩
    · intro hx i
      have hi : (c.equivFun x i : UnitAddCircle) = 0 := congrFun hx i
      obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hi
      exact ⟨n, by simpa [Module.Basis.equivFun_apply] using hn⟩
  let e := QuotientAddGroup.liftEquiv L.toAddSubgroup hs hk
  have he : Continuous e := by
    apply (QuotientAddGroup.isQuotientMap_mk L.toAddSubgroup).continuous_iff.mpr
    exact hf
  have hcomp : CompactSpace (E ⧸ L.toAddSubgroup) := by
    apply isCompact_univ_iff.mp
    have hp := IsZLattice.isCompact_range_of_periodic L
      (QuotientAddGroup.mk : E → E ⧸ L.toAddSubgroup)
      QuotientAddGroup.continuous_mk (by
        intro z w hw
        rw [QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff w).mpr hw, add_zero])
    simpa only [Set.range_eq_univ.mpr QuotientAddGroup.mk_surjective] using hp
  letI := hcomp
  exact ⟨c.equivFun.toContinuousLinearEquiv,
    { e with continuous_toFun := he
             continuous_invFun := he.homeoOfEquivCompactToT2.continuous_invFun }, fun x => rfl⟩

set_option backward.isDefEq.respectTransparency false in
open ThetaAdditiveFourier.FiniteLevelDescent in
theorem exists_uniform_smooth_coordinates
    (F : Type) [Field F] [NumberField F]
    {P : Type*} [TopologicalSpace P] [CompactSpace P]
    (K : AddSubgroup (FiniteAdeleRing (𝓞 F) F))
    (hc : IsCompact (K : Set (FiniteAdeleRing (𝓞 F) F)))
    (ho : IsOpen (K : Set (FiniteAdeleRing (𝓞 F) F)))
    (f : P × KPAdditiveQuotient F → ℂ)
    (hl : ∀ p, HasSmoothAdditiveLevel K (fun q => f (p, q)))
    (B : (n : ℕ) → (Fin n → mixedEmbedding.mixedSpace F) → ℝ)
    (hs : IsUniformArchSmoothFamily f B) :
    ∃ e : finiteLevelAdditiveQuotient K ≃ₜ+ UnitAddTorus (Fin (Module.finrank ℚ F)),
      (∀ p, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (compactTorusLift (torusFamily K e f p))) ∧
      ∀ n, Continuous (fun z : P × (Fin (Module.finrank ℚ F) → ℝ) =>
        iteratedFDeriv ℝ n (compactTorusLift (torusFamily K e f z.1)) z.2) := by
  letI := finiteLevelLattice_discrete K hc ho
  obtain ⟨hL, hrank⟩ := finiteLevelLattice_full_rank K hc ho
  letI := hL
  letI := ZLattice.module_finite ℝ (finiteLevelLattice K)
  letI := ZLattice.module_free ℝ (finiteLevelLattice K)
  obtain ⟨c, t, ht⟩ := majorant_lattice_coordinates (finiteLevelLattice K)
    (Module.finBasisOfFinrankEq ℤ (finiteLevelLattice K) hrank)
  obtain ⟨a, ha⟩ := finiteLevel_torus_homeomorph K hc ho
  let e := a.symm.trans t
  have heq (p : P) : compactTorusLift (torusFamily K e f p) =
      (fun x => f (p, smoothArchInclusion F (c.symm x))) := by
    funext x
    have hx := ht (c.symm x)
    simp only [ContinuousLinearEquiv.apply_symm_apply] at hx
    change descend K (fun q => f (p, q)) (e.symm (fun i => (x i : UnitAddCircle))) = _
    rw [← hx]
    change descend K (fun q => f (p, q))
      (a (t.symm (t (QuotientAddGroup.mk (c.symm x))))) = _
    rw [t.symm_apply_apply, ha]
    exact descend_mk K _ (hl p) _
  have hf (p : P) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x => f (p, smoothArchInclusion F x)) := by
    simpa only [zero_add] using (hs.2.1 p).2.1 0
  have hjet (p : P) (n : ℕ) (x : mixedEmbedding.mixedSpace F) :
      iteratedFDeriv ℝ n (fun x => f (p, smoothArchInclusion F x)) x =
        smoothArchJet n (fun q => f (p, q)) (smoothArchInclusion F x) := by
    unfold smoothArchJet
    have hi (y : mixedEmbedding.mixedSpace F) :
        smoothArchInclusion F (x + y) = smoothArchInclusion F x + smoothArchInclusion F y := by
      let i : mixedEmbedding.mixedSpace F →+ KPAdeles F :=
        { toFun := fun x => ((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm x, 0)
          map_zero' := by
            change (_, _) = ((0, 0) : InfiniteAdeleRing F × _)
            exact Prod.ext (map_zero _) rfl
          map_add' := by
            intro x y
            change (_, _) = ((_, _) + (_, _) : InfiniteAdeleRing F × _)
            exact Prod.ext (map_add _ x y) (zero_add _).symm }
      exact ((QuotientAddGroup.mk' (AdeleRing.principalSubgroup (𝓞 F) F)).comp i).map_add x y
    simp_rw [← hi]
    simpa only [add_zero] using (iteratedFDeriv_comp_add_left n x 0
      (f := fun x => f (p, smoothArchInclusion F x))).symm
  have hinc : Continuous (smoothArchInclusion F) := by
    let m : InfiniteAdeleRing F ≃ₜ mixedEmbedding.mixedSpace F :=
      (Homeomorph.piEquivPiSubtypeProd (fun v : InfinitePlace F => InfinitePlace.IsReal v)
        (fun v => v.Completion)).trans
        ((Homeomorph.prodCongr
          (Homeomorph.piCongrRight (fun v =>
            (InfinitePlace.Completion.isometryEquivRealOfIsReal v.2).toHomeomorph))
          ((Homeomorph.piCongrRight (fun v =>
            (InfinitePlace.Completion.isometryEquivComplexOfIsComplex
              (InfinitePlace.not_isReal_iff_isComplex.mp v.2)).toHomeomorph)).trans
            (Homeomorph.piCongrLeft (Y := fun _ => ℂ)
              (Equiv.subtypeEquivRight (fun _ => InfinitePlace.not_isReal_iff_isComplex))))))
    exact QuotientAddGroup.continuous_mk.comp
      ((m.symm.continuous.congr (fun _ => rfl)).prodMk continuous_const)
  refine ⟨e, ?_, ?_⟩
  · intro p
    rw [heq]
    exact (hf p).comp c.symm.contDiff
  · intro n
    simp_rw [heq]
    have hj : Continuous (fun z : P × (Fin (Module.finrank ℚ F) → ℝ) =>
        iteratedFDeriv ℝ n (fun x => f (z.1, smoothArchInclusion F x)) (c.symm z.2)) := by
      simp_rw [hjet]
      exact (hs.2.2.1 n).comp
        (continuous_fst.prodMk (hinc.comp (c.symm.continuous.comp continuous_snd)))
    have he (p : P) (x) := c.symm.toContinuousLinearMap.iteratedFDeriv_comp_right
      (hf p) x (i := n) (by exact_mod_cast (show (n : ℕ∞) ≤ ⊤ from le_top))
    convert (ContinuousMultilinearMap.compContinuousLinearMapL
      (fun _ : Fin n => c.symm.toContinuousLinearMap)).continuous.comp hj using 1
    funext z
    exact he z.1 z.2

theorem rationalFrequency_injective (F : Type) [Field F] [NumberField F]
    (ψ : ContinuousAddChar (KPAdditiveQuotient F))
    (hψ : KPReflectionSpec.NontrivialCharacter ψ) :
    Function.Injective (rationalFrequency F ψ) := by
  intro ν η h
  by_contra hne
  obtain ⟨q, hq⟩ := hψ
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
  have hd : ν - η ≠ 0 := sub_ne_zero.mpr hne
  let y : KPAdeles F := -(algebraMap F (KPAdeles F) (ν - η)⁻¹ * x)
  have hh := congrFun h (QuotientAddGroup.mk y)
  simp only [rationalFrequency_mk] at hh
  have hz : ψ.toAddChar (QuotientAddGroup.mk
      (-(algebraMap F (KPAdeles F) (ν - η) * y))) = 1 := by
    have he : -(algebraMap F (KPAdeles F) (ν - η) * y) =
        -(algebraMap F (KPAdeles F) ν * y) -
          -(algebraMap F (KPAdeles F) η * y) := by rw [map_sub]; ring
    rw [he, QuotientAddGroup.mk_sub, ψ.toAddChar.map_sub_eq_div, hh]
    exact div_self (by
      intro hz
      have hn := ψ.unitary (QuotientAddGroup.mk (-(algebraMap F (KPAdeles F) η * y)))
      change ‖ψ.toAddChar _‖ = 1 at hn
      rw [hz, norm_zero] at hn
      norm_num at hn)
  have he : -(algebraMap F (KPAdeles F) (ν - η) * y) = x := by
    dsimp [y]
    rw [mul_neg, neg_neg, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hd, map_one, one_mul]
  rw [he] at hz
  exact hq hz

private theorem unitary_character_integral {Q : Type*} [AddCommGroup Q]
    [TopologicalSpace Q] [IsTopologicalAddGroup Q]
    [MeasurableSpace Q] [BorelSpace Q]
    (μ : Measure Q) [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]
    (χ : Q → ℂ) (hadd : ∀ q r, χ (q + r) = χ q * χ r) :
    (∫ q, χ q ∂μ) = if (∀ q, χ q = 1) then 1 else 0 := by
  classical
  split_ifs with h
  · simp_rw [h]
    simp
  · obtain ⟨q, hq⟩ := not_forall.mp h
    have hi := integral_add_right_eq_self (μ := μ) χ q
    simp_rw [hadd] at hi
    rw [integral_mul_const] at hi
    by_contra hn
    exact hq ((mul_eq_left₀ hn).mp hi)

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private theorem mFourier_add_point {d : Type*} [Fintype d]
    (n : d → ℤ) (q r : UnitAddTorus d) :
    UnitAddTorus.mFourier n (q + r) =
      UnitAddTorus.mFourier n q * UnitAddTorus.mFourier n r := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.add_apply,
    fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul,
    Finset.prod_mul_distrib]

private theorem mFourier_norm_point {d : Type*} [Fintype d]
    (n : d → ℤ) (q : UnitAddTorus d) : ‖UnitAddTorus.mFourier n q‖ = 1 := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourier_apply,
    norm_prod, Circle.norm_coe, Finset.prod_const_one]

theorem uniform_majorant_partial_matching {I J P : Type*}
    (R : I → J → Prop) (hunique : ∀ i j k, R i j → R i k → j = k)
    (c : P → I → ℂ) (b : I → ℝ) (hb : Summable b)
    (hpos : ∀ i, 0 ≤ b i) (hbound : ∀ p i, ‖c p i‖ ≤ b i) :
    ∃ B : J → ℝ, Summable B ∧ (∀ j, 0 ≤ B j) ∧
      ∀ p j, ‖∑' i, if R i j then c p i else 0‖ ≤ B j := by
  classical
  let g : I → Option J := fun i => if h : ∃ j, R i j then some h.choose else none
  have hg (i : I) (j : J) : g i = some j ↔ R i j := by
    dsimp [g]
    split_ifs with h
    · constructor
      · intro he
        have hh := Option.some.inj he
        exact hh ▸ h.choose_spec
      · intro hr
        exact congrArg some (hunique i _ _ h.choose_spec hr)
    · simp only [Option.noConfusion, false_iff]
      exact fun hr => h ⟨j, hr⟩
  have hp := (summable_partition (show 0 ≤ b from hpos)
    (s := fun j : Option J => g ⁻¹' {j}) (by
      intro i
      exact ⟨g i, rfl, fun j hj => hj.symm⟩)).mp hb
  let B : J → ℝ := fun j => ∑' i : {i // g i = some j}, b i
  refine ⟨B, hp.2.comp_injective (Option.some_injective J), ?_, ?_⟩
  · intro j
    exact tsum_nonneg (fun _ => hpos _)
  · intro p j
    have hi : Summable (fun i => if R i j then b i else 0) :=
      hb.of_nonneg_of_le (fun i => by split_ifs; exact hpos i; rfl)
        (fun i => by split_ifs; rfl; exact hpos i)
    have hn : Summable (fun i => ‖if R i j then c p i else 0‖) :=
      hi.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => by
        split_ifs; exact hbound p i; simp)
    have he : B j = ∑' i, if R i j then b i else 0 := by
      change (∑' i : ({i | g i = some j} : Set I), b i) = _
      rw [tsum_subtype]
      congr 1
      funext i
      simp only [Set.indicator, Set.mem_setOf_eq, hg]
    rw [he]
    exact (norm_tsum_le_tsum_norm hn).trans
      (hn.tsum_le_tsum (fun i => by split_ifs; exact hbound p i; simp) hi)

theorem rational_fourier_uniform_majorant
    (F : Type) [Field F] [NumberField F]
    (ψ : ContinuousAddChar (KPAdditiveQuotient F))
    (hψ : KPReflectionSpec.NontrivialCharacter ψ)
    [MeasurableSpace (KPAdditiveQuotient F)] [BorelSpace (KPAdditiveQuotient F)]
    (μ : Measure (KPAdditiveQuotient F))
    [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]
    {P : Type*} [TopologicalSpace P] [CompactSpace P]
    (K : AddSubgroup (FiniteAdeleRing (𝓞 F) F))
    (hKcompact : IsCompact (K : Set (FiniteAdeleRing (𝓞 F) F)))
    (hKopen : IsOpen (K : Set (FiniteAdeleRing (𝓞 F) F)))
    (f : P × KPAdditiveQuotient F → ℂ)
    (hlevel : ∀ p, HasSmoothAdditiveLevel K (fun q => f (p, q)))
    (B : (n : ℕ) → (Fin n → mixedEmbedding.mixedSpace F) → ℝ)
    (hsmooth : IsUniformArchSmoothFamily f B) :
    ∃ b : F → ℝ, Summable b ∧ (∀ ν, 0 ≤ b ν) ∧
      ∀ p ν, ‖∫ q, f (p, q) *
        ψ.toAddChar (QuotientAddGroup.mk
          (-(algebraMap F (KPAdeles F) ν * Quotient.out q))) ∂μ‖ ≤ b ν := by
  classical
  open ThetaAdditiveFourier.FiniteLevelDescent in
  obtain ⟨e, he, hj⟩ := exists_uniform_smooth_coordinates F K hKcompact hKopen f hlevel B hsmooth
  let d := Fin (Module.finrank ℚ F)
  let π : KPAdditiveQuotient F →+ UnitAddTorus d :=
    ThetaAdditiveFourier.FiniteLevelDescent.coordinateMap K e
  have hπ : Continuous π := e.continuous.comp QuotientAddGroup.continuous_mk
  have hπsur : Function.Surjective π := e.surjective.comp QuotientAddGroup.mk_surjective
  let u : P → C(UnitAddTorus d, ℂ) := fun p =>
    ⟨ThetaAdditiveFourier.FiniteLevelDescent.torusFamily K e f p,
      (ThetaAdditiveFourier.FiniteLevelDescent.continuous_torusFamily K e f hlevel
        hsmooth.1).comp (continuous_const.prodMk continuous_id)⟩
  have hu : ∀ p q, u p (π q) = f (p, q) := by
    intro p q
    exact ThetaAdditiveFourier.FiniteLevelDescent.torusFamily_mk K e f hlevel p q
  have huc : Continuous (fun z : P × UnitAddTorus d => u z.1 z.2) :=
    ThetaAdditiveFourier.FiniteLevelDescent.continuous_torusFamily K e f hlevel hsmooth.1
  have hreg : ∀ p, ContDiff ℝ (2 * (Fintype.card d + 1) : ℕ) (compactTorusLift (u p)) := by
    intro p
    let N : ℕ := 2 * (Fintype.card d + 1)
    have hn : (N : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞) := by
      exact_mod_cast (show (N : ℕ∞) ≤ ⊤ from le_top)
    exact (he p).of_le hn
  have hder : ∀ k ≤ 2 * (Fintype.card d + 1), Continuous
      (fun z : P × (d → ℝ) => iteratedFDeriv ℝ k (compactTorusLift (u z.1)) z.2) :=
    fun k _ => hj k
  obtain ⟨⟨b, hb, hbpos, hbnd⟩, hs, _, _, _⟩ := compactTorus_parametric_mFourier
    u huc hreg hder (compactTorus_family_derivative_bound u _ hder)
  let c : P → (d → ℤ) → ℂ := fun p n => UnitAddTorus.mFourierCoeff (u p) n
  let a : (d → ℤ) → KPAdditiveQuotient F → ℂ :=
    fun n q => UnitAddTorus.mFourier n (π q)
  have ha (n : d → ℤ) : Continuous (a n) :=
    (UnitAddTorus.mFourier n).continuous.comp hπ
  have han (n : d → ℤ) (q) : ‖a n q‖ = 1 := mFourier_norm_point n _
  let R : (d → ℤ) → F → Prop :=
    fun n ν => ∀ q, a n q * rationalFrequency F ψ ν q = 1
  have hR : ∀ n ν η, R n ν → R n η → ν = η := by
    intro n ν η hν hη
    apply rationalFrequency_injective F ψ hψ
    funext q
    have hh := (hν q).trans (hη q).symm
    exact mul_left_cancel₀ (by
      intro hz
      have hn := han n q
      rw [hz, norm_zero] at hn
      norm_num at hn) hh
  have hcoeff (p : P) (ν : F) :
      (∫ q, f (p, q) * rationalFrequency F ψ ν q ∂μ) =
        ∑' n, if R n ν then c p n else 0 := by
    let t : (d → ℤ) → KPAdditiveQuotient F → ℂ :=
      fun n q => c p n * a n q * rationalFrequency F ψ ν q
    have ht (n : d → ℤ) : Integrable (t n) μ := by
      apply integrableOn_univ.mp
      exact ((continuous_const.mul (ha n)).mul
        (rationalFrequency_continuous F ψ ν)).continuousOn.integrableOn_compact isCompact_univ
    have htn (n : d → ℤ) (q) : ‖t n q‖ = ‖c p n‖ := by
      simp only [t, norm_mul, han, mul_one]
      have hr : ‖rationalFrequency F ψ ν q‖ = 1 := ψ.unitary _
      rw [hr, mul_one]
    have hsn : Summable (fun n => ‖c p n‖) := (hs p).norm
    have hti : Summable (fun n => ∫ q, ‖t n q‖ ∂μ) := by
      simpa only [htn, integral_const, probReal_univ, one_smul] using hsn
    have hsum (q : KPAdditiveQuotient F) :
        (∑' n, t n q) = f (p, q) * rationalFrequency F ψ ν q := by
      exact ((UnitAddTorus.hasSum_mFourier_series_apply_of_summable (hs p) (π q)).mul_right
        (rationalFrequency F ψ ν q)).tsum_eq.trans (by rw [hu])
    rw [← integral_congr_ae (Filter.Eventually.of_forall hsum),
      ← integral_tsum_of_summable_integral_norm ht hti]
    apply tsum_congr
    intro n
    simp only [t, mul_assoc]

    rw [integral_const_mul, unitary_character_integral μ
      (fun q => a n q * rationalFrequency F ψ ν q) (by
        intro q r
        dsimp [a]
        rw [map_add, mFourier_add_point, rationalFrequency_add]
        ring)]
    change c p n * (if R n ν then 1 else 0) = _
    split_ifs <;> simp
  obtain ⟨b', hb', hbpos', hbnd'⟩ := uniform_majorant_partial_matching R hR c b hb hbpos hbnd
  refine ⟨b', hb', hbpos', ?_⟩
  intro p ν
  change ‖∫ q, f (p, q) * rationalFrequency F ψ ν q ∂μ‖ ≤ b' ν
  rw [hcoeff]
  exact hbnd' p ν

end DedekindZetaZeroFree.ThetaRationalFourierSummation

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Characters.QuotientParametrizationAndAnnihilator
section









noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace DedekindZetaZeroFree.KPAdelicQuotient

open NumberField KPAdelicTopology KPAdelicDiagonal

variable (F : Type) [Field F] [NumberField F]

def rationalTraceQuotientCharacter (t : F) :
    AddChar (Adeles F ⧸ principalSubgroup F) Circle :=
  AddChar.toAddMonoidHomEquiv.symm
    (QuotientAddGroup.lift (principalSubgroup F)
      ((adelicTraceCharacter F).mulShift
        (algebraMap F (Adeles F) t)).toAddMonoidHom (by
            intro a ha
            obtain ⟨r, rfl⟩ := ha
            change adelicTraceCharacter F (algebraMap F (Adeles F) t *
              algebraMap F (Adeles F) r) = 1
            rw [← map_mul, adelicTraceCharacter_diagonal]))

theorem rationalTraceQuotientCharacter_mk (t : F) (a : Adeles F) :
    rationalTraceQuotientCharacter F t (quotientMap F a) =
      adelicTraceCharacter F (algebraMap F (Adeles F) t * a) := by
  rfl

theorem continuous_rationalTraceQuotientCharacter (t : F) :
    Continuous (rationalTraceQuotientCharacter F t :
      (Adeles F ⧸ principalSubgroup F) → Circle) := by
  apply (QuotientAddGroup.isQuotientMap_mk (principalSubgroup F)).continuous_iff.mpr
  change Continuous (fun a : Adeles F =>
    adelicTraceCharacter F (algebraMap F (Adeles F) t * a))
  exact (continuous_adelicTraceCharacter F).comp (continuous_const.mul continuous_id)

end DedekindZetaZeroFree.KPAdelicQuotient

end

section

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace DedekindZetaZeroFree.KPAdelicQuotient

open NumberField KPAdelicTopology KPAdelicDiagonal

variable (F : Type) [Field F] [NumberField F]

private theorem arch_pairing (x y : InfiniteAdeleRing F) :
    adelicTraceCharacter F ((x * y, 0) : Adeles F) =
      Circle.exp (2 * Real.pi * KPArchTrace.infiniteTracePairing F x y) := by
  classical
  have hp : KPArchTrace.infiniteTracePairing F x y =
      ∑ w : InfinitePlace F, archTrace w (x w * y w) := by
    unfold KPArchTrace.infiniteTracePairing KPArchTrace.infiniteToSpace
    rw [PoissonArch.tracePairing]
    simp only [ContinuousLinearEquiv.apply_symm_apply]
    rw [InfiniteAdeleRing.ringEquiv_mixedSpace_apply F x,
      InfiniteAdeleRing.ringEquiv_mixedSpace_apply F y]
    rw [← Fintype.sum_subtype_add_sum_subtype (fun w : InfinitePlace F => w.IsReal)
      (fun w => archTrace w (x w * y w))]
    congr 1
    · apply Finset.sum_congr rfl
      intro v _
      simp only [archTrace_of_isReal v.1 v.2, map_mul]
      rfl
    · rw [← Fintype.sum_equiv
        (Equiv.subtypeEquivRight (fun v => (InfinitePlace.not_isReal_iff_isComplex).symm))
        (fun v : {v : InfinitePlace F // v.IsComplex} => archTrace v.1 (x v.1 * y v.1))
        (fun v : {v : InfinitePlace F // ¬ v.IsReal} => archTrace v.1 (x v.1 * y v.1))
        (fun _ => rfl)]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      simp only [archTrace_of_isComplex v.1 v.2, map_mul]
      rfl
  have hprod : ∀ (s : Finset (InfinitePlace F)) (f : InfinitePlace F → ℝ),
      Circle.exp (∑ w ∈ s, f w) = ∏ w ∈ s, Circle.exp (f w) := by
    intro s
    induction s using Finset.induction with
    | empty => intro f; simp
    | insert a s ha ih =>
        intro f
        rw [Finset.sum_insert ha, Finset.prod_insert ha, Circle.exp_add, ih]
  rw [hp, adelicTraceCharacter_apply, Finset.mul_sum, hprod]
  have hf : (∏ᶠ v : IsDedekindDomain.HeightOneSpectrum (𝓞 F),
      localFiniteCharacter F v ((0 : FiniteAdeles F) v)) = 1 := by
    change (∏ᶠ v : IsDedekindDomain.HeightOneSpectrum (𝓞 F),
      localFiniteCharacter F v 0) = 1
    simp
  rw [hf, mul_one]
  rfl

private theorem frequency_unique (s t : F)
    (h : ∀ a : Adeles F, adelicTraceCharacter F (algebraMap F (Adeles F) s * a) =
      adelicTraceCharacter F (algebraMap F (Adeles F) t * a)) : s = t := by
  apply AdeleRing.algebraMap_injective (RingOfIntegers F) F
  apply sub_eq_zero.mp
  apply (adelicTraceCharacter_nondegenerate F _).mp
  intro a
  rw [sub_mul, (adelicTraceCharacter F).map_sub_eq_div]
  change adelicTraceCharacter F (algebraMap F (Adeles F) s * a) /
    adelicTraceCharacter F (algebraMap F (Adeles F) t * a) = 1
  rw [h, div_self']

theorem character_parametrization (χ : AddChar (Adeles F) Circle)
    (hχ : Continuous (χ : Adeles F → Circle))
    (hχF : ∀ r : F, χ (algebraMap F (Adeles F) r) = 1) :
    ∃! t : F, ∀ a : Adeles F,
      χ a = adelicTraceCharacter F (algebraMap F (Adeles F) t * a) := by
  classical
  obtain ⟨T, k, I, _, hker, hI, hIfiber, _, _⟩ :=
    kp_adelic_character_open_kernel F χ hχ
  let chiArch := χ.compAddMonoidHom (AddMonoidHom.inl (InfiniteAdeleRing F) (FiniteAdeles F))
  have hchiArch : Continuous chiArch := hχ.comp (continuous_id.prodMk continuous_const)
  obtain ⟨y, hy, _⟩ := KPArchTrace.infinite_character_classification F chiArch hchiArch
  have hIχ : ∀ a : F, a ∈ (I : KPArchTrace.FractionalOIdeal F) →
      chiArch (algebraMap F (InfiniteAdeleRing F) a) = 1 := by
    intro a ha
    have hfa : algebraMap F (FiniteAdeles F) a ∈
        KPAdelicCharacter.finiteIdealNeighborhood F T k := by
      change a ∈ (I : Set F) at ha
      rw [hIfiber] at ha
      exact ha
    have hh := hχF a
    have hsplit : algebraMap F (Adeles F) a =
        (algebraMap F (InfiniteAdeleRing F) a, 0) +
        (0, algebraMap F (FiniteAdeles F) a) := by
      apply Prod.ext <;> simp [Adeles, AdeleRing]
    rw [hsplit, χ.map_add_eq_mul, hker _ hfa, mul_one] at hh
    exact hh
  obtain ⟨t, _, ht⟩ := KPArchTrace.infinite_character_parameter_mem_inverseDifferent
    F I hI chiArch hchiArch y hy hIχ
  have harch : ∀ x : InfiniteAdeleRing F, χ (x, 0) =
      adelicTraceCharacter F (Mul.mul (α := Adeles F) (algebraMap F (Adeles F) t) (x, 0)) := by
    intro x
    have hh := hy x
    rw [← ht] at hh
    change χ (x, 0) = _ at hh
    rw [hh]
    have hm : Mul.mul (α := Adeles F) (algebraMap F (Adeles F) t) (x, 0) =
        (x * algebraMap F (InfiniteAdeleRing F) t, 0) := by
      apply Prod.ext
      · change algebraMap F (InfiniteAdeleRing F) t * x =
          x * algebraMap F (InfiniteAdeleRing F) t
        exact mul_comm _ _
      · change algebraMap F (FiniteAdeles F) t * 0 = 0
        exact mul_zero _
    rw [hm, arch_pairing]
  let ψ := (adelicTraceCharacter F).mulShift (algebraMap F (Adeles F) t)
  have hψ : Continuous ψ := (continuous_adelicTraceCharacter F).comp
    (continuous_const.mul continuous_id)
  have hψF : ∀ r : F, ψ (algebraMap F (Adeles F) r) = 1 := by
    intro r
    change adelicTraceCharacter F (algebraMap F (Adeles F) t *
      algebraMap F (Adeles F) r) = 1
    rw [← map_mul, adelicTraceCharacter_diagonal]
  have hfinite : ∀ b : FiniteAdeles F, χ (0, b) = ψ (0, b) := by
    have heq : (fun b : FiniteAdeles F => χ (0, b)) =
        (fun b : FiniteAdeles F => ψ (0, b)) := by
      apply (finiteAdeles_diagonal_denseRange F).equalizer
        (hχ.comp (continuous_const.prodMk continuous_id))
        (hψ.comp (continuous_const.prodMk continuous_id))
      funext r
      have hc := hχF r
      have hp := hψF r
      have hd : algebraMap F (Adeles F) r =
          (algebraMap F (InfiniteAdeleRing F) r, 0) +
          (0, algebraMap F (FiniteAdeles F) r) := by apply Prod.ext <;> simp [Adeles, AdeleRing]
      rw [hd, χ.map_add_eq_mul] at hc
      rw [hd, ψ.map_add_eq_mul] at hp
      have ha := harch (algebraMap F (InfiniteAdeleRing F) r)
      change χ (algebraMap F (InfiniteAdeleRing F) r, 0) =
        ψ (algebraMap F (InfiniteAdeleRing F) r, 0) at ha
      rw [ha] at hc
      exact mul_left_cancel (hc.trans hp.symm)
    exact fun b => congrFun heq b
  have hall : ∀ a : Adeles F, χ a = ψ a := by
    intro a
    have hd : a = (a.1, 0) + (0, a.2) := by apply Prod.ext <;> simp [Adeles, AdeleRing]
    conv_lhs => rw [hd, χ.map_add_eq_mul]
    conv_rhs => rw [hd, ψ.map_add_eq_mul]
    rw [hfinite, harch]
    rfl
  refine ⟨t, hall, ?_⟩
  intro s hs
  exact frequency_unique F s t (fun a => (hs a).symm.trans (hall a))

theorem quotient_character_parametrization
    (χ : AddChar (Adeles F ⧸ principalSubgroup F) Circle)
    (hχ : Continuous (χ : (Adeles F ⧸ principalSubgroup F) → Circle)) :
    ∃! t : F, χ = rationalTraceQuotientCharacter F t := by
  let χA := χ.compAddMonoidHom (quotientMap F)
  have hχA : Continuous χA := hχ.comp QuotientAddGroup.continuous_mk
  have hχAF : ∀ r : F, χA (algebraMap F (Adeles F) r) = 1 := by
    intro r
    change χ (quotientMap F (algebraMap F (Adeles F) r)) = 1
    have hz : quotientMap F (algebraMap F (Adeles F) r) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr ⟨r, rfl⟩
    rw [hz, χ.map_zero_eq_one]
  obtain ⟨t, ht, hu⟩ := character_parametrization F χA hχA hχAF
  refine ⟨t, ?_, ?_⟩
  · apply AddChar.ext
    intro q
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective (principalSubgroup F) q
    exact ht a
  · intro s hs
    apply hu s
    intro a
    change χ (quotientMap F a) = _
    rw [hs, rationalTraceQuotientCharacter_mk]

end DedekindZetaZeroFree.KPAdelicQuotient

end
end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.Borel.RootFiberContinuity
section






noncomputable section
open scoped NumberField
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.KPWildKernelSource

theorem rawBorelRootFiber_continuous
    (F : Type) [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (θ : KPGlobalTorusFunctionData.G F ζ hζ → ℂ)
    (hcont : Continuous θ)
    (hrational : ∀ (γ : KPRationalAdelicSplitting.RationalPGL2 F) g,
      θ (KPRationalAdelicSplitting.rationalPGLHom F ζ hζ γ * g) = θ g)
    (b : KPGlobalTorusFunctionData.borel F ζ hζ) :
    Continuous (rawBorelRootFiber F ζ hζ θ b) := by
  letI : ∀ v : KPHilbert.Place F, TopologicalSpace (KPLocalCover.CubicGL2Raw F ζ hζ v) :=
    KPAdelicCoverRestrictedProduct.localTopology F ζ hζ
  letI : TopologicalSpace (KPAdelicCoverRestrictedProduct.RestrictedCover F ζ hζ) :=
    KPAdelicCoverRestrictedProduct.restrictedTopology F ζ hζ
  letI : IsTopologicalGroup (KPGlobalTorusFunctionData.G F ζ hζ) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
  have hcoord (v : KPHilbert.Place F) :
      Continuous (fun x : KPGlobalTorusFunctionData.Adeles F =>
        KPStandardLocalRootLifts.N F ζ hζ v
          (KPAdelicCoverRestrictedProduct.adeleEval F v x)) := by
    cases v with
    | inl w =>
      exact (KPStandardLocalRootLifts.complex_N_continuous F ζ hζ w).comp
        ((continuous_apply w).comp continuous_fst)
    | inr q =>
      exact (KPStandardLocalRootLifts.finite_N_continuous F ζ hζ q _
        (KPAdelicCoverRestrictedProduct.depth_admissible F ζ hζ q)).comp
        ((RestrictedProduct.continuous_eval q).comp continuous_snd)
  let U : Set (KPGlobalTorusFunctionData.Adeles F) :=
    {x | ∀ q, ¬ KPAdelicCoverRestrictedProduct.Bad F q →
      x.2 q ∈ q.adicCompletionIntegers F}
  have hU : IsOpen U :=
    (RestrictedProduct.isOpen_forall_imp_mem
      (fun q : HeightOneSpectrum (𝓞 F) => Valued.isOpen_valuationSubring
        (q.adicCompletion F))).preimage continuous_snd
  have h0 : (0 : KPGlobalTorusFunctionData.Adeles F) ∈ U := by
    intro q hq
    exact zero_mem _
  let S : Set (KPHilbert.Place F) :=
    {v | match v with | .inl _ => True | .inr q => ¬ KPAdelicCoverRestrictedProduct.Bad F q}
  have hS : Filter.cofinite ≤ Filter.principal S := by
    rw [Filter.le_principal_iff]
    change ∀ᶠ v in Filter.cofinite, v ∈ S
    rw [Filter.eventually_cofinite, ← Set.finite_preimage_inl_and_inr]
    exact ⟨Set.toFinite _, by simpa [S] using KPAdelicCoverRestrictedProduct.bad_finite F⟩
  have hmem (x : U) (v : KPHilbert.Place F) (hv : v ∈ S) :
      KPStandardLocalRootLifts.N F ζ hζ v
        (KPAdelicCoverRestrictedProduct.adeleEval F v x) ∈
          KPAdelicCoverRestrictedProduct.compact F ζ hζ v := by
    cases v with
    | inl w => exact Subgroup.mem_top _
    | inr q =>
      have hi (t : q.adicCompletion F) :
          t ∈ KPTameCompact.O F q ↔ t ∈ q.adicCompletionIntegers F := by
        letI : ValuativeRel (q.adicCompletion F) :=
          ClassFieldTheory.finitePlaceCompletionValuativeRel F q
        change (ValuativeRel.valuation (q.adicCompletion F)) t ≤ 1 ↔ Valued.v t ≤ 1
        rw [← Valuation.vle_one_iff]
        letI : Valued.v.Compatible := Valuation.Compatible.ofValuation
          (Valued.v : Valuation (q.adicCompletion F) (WithZero (Multiplicative ℤ)))
        exact Valuation.vle_one_iff Valued.v
      have hx : x.val.2 q ∈ KPTameCompact.O F q := (hi _).mpr (x.property q hv)
      simp only [KPAdelicCoverRestrictedProduct.compact,
        KPAdelicCoverRestrictedProduct.finiteCompact, dif_neg hv]
      refine ⟨KPStandardLocalRootLifts.integralN F q ⟨_, hx⟩, ?_⟩
      exact (KPStandardLocalRootLifts.N_eq_compact F ζ hζ q
        (fun h3 => hv (Or.inr h3)) ⟨_, hx⟩).symm
  let f : U → RestrictedProduct (fun v => KPLocalCover.CubicGL2Raw F ζ hζ v)
      (fun v => (KPAdelicCoverRestrictedProduct.compact F ζ hζ v : Set _))
      (Filter.principal S) :=
    fun x => ⟨fun v => KPStandardLocalRootLifts.N F ζ hζ v
      (KPAdelicCoverRestrictedProduct.adeleEval F v x), hmem x⟩
  have hf : Continuous f := RestrictedProduct.continuous_rng_of_principal.mpr
    (continuous_pi (fun v => (hcoord v).comp continuous_subtype_val))
  have hrt : ContinuousAt (KPGlobalTorusFunctionData.rootTuple F ζ hζ) 0 := by
    have hr : Continuous (U.domRestrict (KPGlobalTorusFunctionData.rootTuple F ζ hζ)) :=
      (RestrictedProduct.continuous_inclusion hS).comp hf
    exact (continuousOn_iff_continuous_restrict.mpr hr).continuousAt (hU.mem_nhds h0)
  have hN : Continuous (KPGlobalTorusFunctionData.N F ζ hζ) := by
    have hh : Continuous (KPGlobalTorusFunctionData.Nhom F ζ hζ) := by
      apply continuous_of_continuousAt_one
      exact QuotientGroup.continuous_mk.continuousAt.comp
        (QuotientGroup.continuous_mk.continuousAt.comp hrt)
    exact hh
  let A := NumberField.AdeleRing (𝓞 F) F
  let R := NumberField.AdeleRing.principalSubgroup (𝓞 F) F
  have hrat (s : F) (g : KPGlobalTorusFunctionData.G F ζ hζ) :
      θ (KPGlobalTorusFunctionData.N F ζ hζ (algebraMap F A s) * g) = θ g := by
    have hn : KPGlobalTorusFunctionData.N F ζ hζ (algebraMap F A s) =
        KPRationalAdelicSplitting.rationalPGLHom F ζ hζ
          (KPRationalAdelicSplitting.rationalPGLQuotient F (KubotaRankTwo.n F s)) := by
      change KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
        (KPRationalAdelicSplitting.N F ζ hζ (algebraMap F A s)) = _
      rw [KPRationalAdelicSplitting.N_rational]
      rfl
    rw [hn]
    exact hrational _ _
  have hfiber (z : A) : rawBorelRootFiber F ζ hζ θ b (QuotientAddGroup.mk z) =
      θ (KPGlobalTorusFunctionData.N F ζ hζ z * b.val) := by
    obtain ⟨r, hr⟩ := QuotientAddGroup.mk_out_eq_add R z
    obtain ⟨s, hs⟩ := r.property
    change θ (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out (QuotientAddGroup.mk z)) * b.val) = _
    rw [hr, ← hs, add_comm, KPGlobalTorusFunctionData.N_add, mul_assoc, hrat]
  apply (QuotientAddGroup.isQuotientMap_mk R).continuous_iff.mpr
  change Continuous (fun z : A => rawBorelRootFiber F ζ hζ θ b (QuotientAddGroup.mk z))
  simp_rw [hfiber]
  exact hcont.comp (hN.mul continuous_const)

end DedekindZetaZeroFree.KPWildKernelSource

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Fourier.RationalFourierExpansion
section






noncomputable section
namespace DedekindZetaZeroFree.ThetaRationalFourierSummation

open NumberField IsDedekindDomain MeasureTheory
open scoped NumberField Classical

def freq (F : Type) [Field F] [NumberField F]
    (ψ : ContinuousAddChar (KPAdditiveQuotient F)) (ν : F) (q : KPAdditiveQuotient F) : ℂ :=
  ψ.toAddChar (QuotientAddGroup.mk (-(algebraMap F (KPAdeles F) ν * Quotient.out q)))

private theorem freq_mk (F : Type) [Field F] [NumberField F]
    (ψ : ContinuousAddChar (KPAdditiveQuotient F)) (ν : F) (x : KPAdeles F) :
    freq F ψ ν (QuotientAddGroup.mk x) =
      ψ.toAddChar (QuotientAddGroup.mk (-(algebraMap F (KPAdeles F) ν * x))) := by
  unfold freq
  obtain ⟨r, hr⟩ := QuotientAddGroup.mk_out_eq_add
    (NumberField.AdeleRing.principalSubgroup (𝓞 F) F) x
  obtain ⟨s, hs⟩ := r.property
  rw [hr]
  apply congrArg ψ.toAddChar
  apply QuotientAddGroup.eq.mpr
  refine ⟨ν * s, ?_⟩
  rw [map_mul, hs]
  ring

private theorem freq_add (F : Type) [Field F] [NumberField F]
    (ψ : ContinuousAddChar (KPAdditiveQuotient F)) (ν : F) (q r : KPAdditiveQuotient F) :
    freq F ψ ν (q + r) = freq F ψ ν q * freq F ψ ν r := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective r
  rw [← QuotientAddGroup.mk_add, freq_mk, freq_mk, freq_mk, mul_add, neg_add,
    QuotientAddGroup.mk_add, ψ.toAddChar.map_add_eq_mul]

private theorem freq_zero_scalar (F : Type) [Field F] [NumberField F]
    (ψ : ContinuousAddChar (KPAdditiveQuotient F)) (q : KPAdditiveQuotient F) :
    freq F ψ 0 q = 1 := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
  simp only [freq_mk, map_zero, zero_mul, neg_zero, QuotientAddGroup.mk_zero,
    ψ.toAddChar.map_zero_eq_one]

private theorem freq_zero (F : Type) [Field F] [NumberField F]
    (ψ : ContinuousAddChar (KPAdditiveQuotient F)) (ν : F) : freq F ψ ν 0 = 1 := by
  simpa only [mul_zero, neg_zero, QuotientAddGroup.mk_zero,
    ψ.toAddChar.map_zero_eq_one] using
    freq_mk F ψ ν (0 : KPAdeles F)

private theorem norm_freq (F : Type) [Field F] [NumberField F]
    (ψ : ContinuousAddChar (KPAdditiveQuotient F)) (ν : F) (q : KPAdditiveQuotient F) :
    ‖freq F ψ ν q‖ = 1 := ψ.unitary _

private theorem freq_continuous (F : Type) [Field F] [NumberField F]
    (ψ : ContinuousAddChar (KPAdditiveQuotient F)) (ν : F) : Continuous (freq F ψ ν) := by
  apply (QuotientAddGroup.isQuotientMap_mk
    (NumberField.AdeleRing.principalSubgroup (𝓞 F) F)).continuous_iff.mpr
  change Continuous (fun x : KPAdeles F => freq F ψ ν (QuotientAddGroup.mk x))
  simp_rw [freq_mk]
  exact ψ.continuous_toFun.comp
    (QuotientAddGroup.continuous_mk.comp ((continuous_const.mul continuous_id).neg))

private theorem freq_add_scalar (F : Type) [Field F] [NumberField F]
    (ψ : ContinuousAddChar (KPAdditiveQuotient F)) (ν η : F) (q : KPAdditiveQuotient F) :
    freq F ψ (ν + η) q = freq F ψ ν q * freq F ψ η q := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
  rw [freq_mk, freq_mk, freq_mk, map_add, add_mul, neg_add, QuotientAddGroup.mk_add,
    ψ.toAddChar.map_add_eq_mul]

private theorem freq_integral_zero (F : Type) [Field F] [NumberField F]
    (ψ : ContinuousAddChar (KPAdditiveQuotient F))
    (hψ : KPReflectionSpec.NontrivialCharacter ψ)
    [MeasurableSpace (KPAdditiveQuotient F)] [BorelSpace (KPAdditiveQuotient F)]
    (μ : Measure (KPAdditiveQuotient F)) [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]
    (ν : F) (hν : ν ≠ 0) :
    (∫ q, freq F ψ ν q ∂μ) = 0 := by
  obtain ⟨q, hq⟩ := hψ
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
  let y : KPAdeles F := -(algebraMap F (KPAdeles F) ν⁻¹ * x)
  have hy : freq F ψ ν (QuotientAddGroup.mk y) ≠ 1 := by
    rw [freq_mk]
    have heq : -(algebraMap F (KPAdeles F) ν * y) = x := by
      dsimp [y]
      rw [mul_neg, neg_neg, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hν, map_one, one_mul]
    rw [heq]
    exact hq
  have hi := integral_add_right_eq_self (μ := μ) (freq F ψ ν) (QuotientAddGroup.mk y)
  simp_rw [freq_add] at hi
  rw [integral_mul_const] at hi
  by_contra hn
  exact hy ((mul_eq_left₀ hn).mp hi)

private theorem freq_exhaustion (F : Type) [Field F] [NumberField F]
    (ψ : ContinuousAddChar (KPAdditiveQuotient F))
    (hψ : KPReflectionSpec.NontrivialCharacter ψ)
    (χ : AddChar (KPAdditiveQuotient F) Circle)
    (hc : Continuous χ) (hne : χ ≠ 1) :
    ∃ ν : F, ν ≠ 0 ∧ ∀ q, (χ q : ℂ) = freq F ψ ν q := by
  let S := NumberField.AdeleRing.principalSubgroup (𝓞 F) F
  let ψA : AddChar (KPAdeles F) Circle :=
    { toFun := fun x => ⟨ψ.toAddChar (QuotientAddGroup.mk x),
        mem_sphere_zero_iff_norm.mpr (ψ.unitary (QuotientAddGroup.mk x))⟩
      map_zero_eq_one' := by ext; simp
      map_add_eq_mul' := by
        intros x y
        ext
        change ψ.toAddChar (QuotientAddGroup.mk (x + y)) =
          ψ.toAddChar (QuotientAddGroup.mk x) * ψ.toAddChar (QuotientAddGroup.mk y)
        rw [QuotientAddGroup.mk_add, ψ.toAddChar.map_add_eq_mul] }
  have hcont : Continuous ψA :=
    (ψ.continuous_toFun.comp QuotientAddGroup.continuous_mk).subtype_mk _
  have hnA : ψA ≠ 1 := by
    obtain ⟨q, hq⟩ := hψ
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    intro h
    exact hq (congrArg (fun f : AddChar (KPAdeles F) Circle => (f x : ℂ)) h)
  have hF (t : F) : ψA (algebraMap F (KPAdeles F) t) = 1 := by
    have hz : (QuotientAddGroup.mk (algebraMap F (KPAdeles F) t) : KPAdditiveQuotient F) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr ⟨t, rfl⟩
    ext
    change ψ.toAddChar (QuotientAddGroup.mk (algebraMap F (KPAdeles F) t)) = 1
    rw [hz, ψ.toAddChar.map_zero_eq_one]
  obtain ⟨t, ⟨ht, hf⟩, _⟩ := kp_adelic_character_exhaustion F ψA hcont hnA hF χ hc hne
  refine ⟨-t, neg_ne_zero.mpr ht, ?_⟩
  intro q
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
  rw [freq_mk, map_neg, neg_mul, neg_neg]
  exact congrArg (fun z : Circle => (z : ℂ)) (hf x)

private theorem series_integral (F : Type) [Field F] [NumberField F]
    (ψ : ContinuousAddChar (KPAdditiveQuotient F))
    (hψ : KPReflectionSpec.NontrivialCharacter ψ)
    [MeasurableSpace (KPAdditiveQuotient F)] [BorelSpace (KPAdditiveQuotient F)]
    (μ : Measure (KPAdditiveQuotient F)) [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]
    (c : F → ℂ) (hs : Summable (fun ν => ‖c ν‖)) (η : F) :
    (∫ q, (∑' ν, c ν * freq F ψ (-ν) q) * freq F ψ η q ∂μ) = c η := by
  letI : Countable F := (Module.finBasis ℚ F).repr.injective.countable
  let t : F → KPAdditiveQuotient F → ℂ := fun ν q =>
    c ν * freq F ψ (-ν) q * freq F ψ η q
  have htc (ν : F) : Continuous (t ν) :=
    (continuous_const.mul (freq_continuous F ψ _)).mul (freq_continuous F ψ _)
  have hti (ν : F) : Integrable (t ν) μ :=
    integrableOn_univ.mp ((htc ν).continuousOn.integrableOn_compact isCompact_univ)
  have hnorm (ν : F) (q : KPAdditiveQuotient F) : ‖t ν q‖ = ‖c ν‖ := by
    simp only [t, norm_mul, norm_freq, mul_one]
  have hn : Summable (fun ν => ∫ q, ‖t ν q‖ ∂μ) := by
    simpa only [hnorm, integral_const, probReal_univ, one_smul] using hs
  have hsum (q : KPAdditiveQuotient F) :
      (∑' ν, t ν q) = (∑' ν, c ν * freq F ψ (-ν) q) * freq F ψ η q := by
    have hp : Summable (fun ν => c ν * freq F ψ (-ν) q) :=
      hs.of_norm_bounded (fun ν => by
        simp only [norm_mul, norm_freq, mul_one]; exact le_rfl)
    exact hp.tsum_mul_right _
  rw [← integral_congr_ae (Filter.Eventually.of_forall hsum),
    ← integral_tsum_of_summable_integral_norm hti hn]
  have hm (ν : F) : (∫ q, t ν q ∂μ) = if ν = η then c η else 0 := by
    simp_rw [t, mul_assoc, ← freq_add_scalar, integral_const_mul]
    by_cases h : ν = η
    · subst ν
      simp only [neg_add_cancel, freq_zero_scalar, integral_const, probReal_univ,
        one_smul, mul_one, if_pos rfl, ↓reduceIte]
    · rw [freq_integral_zero F ψ hψ μ _ (by
        intro hh
        exact h (sub_eq_zero.mp (by simpa only [neg_add_eq_sub] using hh)).symm)]
      simp [h]
  simp_rw [hm]
  rw [tsum_eq_single η (fun ν hν => by simp [hν])]
  simp

theorem hasSum_of_summable_coefficients (F : Type) [Field F] [NumberField F]
    (ψ : ContinuousAddChar (KPAdditiveQuotient F))
    (hψ : KPReflectionSpec.NontrivialCharacter ψ)
    [MeasurableSpace (KPAdditiveQuotient F)] [BorelSpace (KPAdditiveQuotient F)]
    (μ : Measure (KPAdditiveQuotient F)) [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]
    (f : KPAdditiveQuotient F → ℂ) (hf : Continuous f)
    (hs : Summable (fun ν : F => ‖∫ q, f q * freq F ψ ν q ∂μ‖)) :
    HasSum (fun ν : F => ∫ q, f q * freq F ψ ν q ∂μ) (f 0) := by
  let c : F → ℂ := fun ν => ∫ q, f q * freq F ψ ν q ∂μ
  let s : KPAdditiveQuotient F → ℂ := fun q => ∑' ν, c ν * freq F ψ (-ν) q
  have hscont : Continuous s := continuous_tsum
    (fun ν => continuous_const.mul (freq_continuous F ψ _)) hs
    (fun ν q => by simp only [norm_mul, norm_freq, mul_one]; exact le_rfl)
  have hi (η : F) : (∫ q, (f q - s q) * freq F ψ η q ∂μ) = 0 := by
    have hfint : Integrable (fun q => f q * freq F ψ η q) μ :=
      integrableOn_univ.mp ((hf.mul (freq_continuous F ψ η)).continuousOn.integrableOn_compact
        isCompact_univ)
    have hsint : Integrable (fun q => s q * freq F ψ η q) μ :=
      integrableOn_univ.mp ((hscont.mul (freq_continuous F ψ η)).continuousOn.integrableOn_compact
        isCompact_univ)
    simp_rw [sub_mul]
    rw [integral_sub hfint hsint, series_integral F ψ hψ μ c hs η]
    exact sub_self _
  have huniq := KPCompactFourier.uniqueness_of_characters_separate μ
    (AdelicSeparation.additiveAdeleQuotient_characters_separate F)
    (fun q => f q - s q) (hf.sub hscont) (by
      intro χ hc hn
      obtain ⟨ν, hν, hχ⟩ := freq_exhaustion F ψ hψ χ hc hn
      simp_rw [hχ]
      exact hi ν)
  have hmean : (∫ q, f q - s q ∂μ) = 0 := by
    simpa only [freq_zero_scalar, mul_one] using hi 0
  have hval := huniq 0
  rw [hmean, sub_eq_zero] at hval
  have heq : s 0 = ∑' ν, c ν := by
    simp only [s, freq_zero, mul_one]
  rw [heq] at hval
  exact hval.symm ▸ hs.of_norm.hasSum

end DedekindZetaZeroFree.ThetaRationalFourierSummation

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.RationalDilation
section







noncomputable section
open scoped NumberField
open NumberField IsDedekindDomain MeasureTheory

namespace DedekindZetaZeroFree.KPAdditiveRationalDilation

variable (F : Type) [Field F] [NumberField F]

def dilation (t : Fˣ) (x : AdeleRing (𝓞 F) F) : AdeleRing (𝓞 F) F :=
  algebraMap F (AdeleRing (𝓞 F) F) (t : F) * x

theorem dilation_inverse (t : Fˣ) :
    Function.LeftInverse (dilation F t⁻¹) (dilation F t) ∧
    Function.RightInverse (dilation F t⁻¹) (dilation F t) := by
  constructor <;> intro x <;> simp [dilation, ← mul_assoc, ← map_mul]

theorem dilation_diagonal (t : Fˣ) (a : F) :
    dilation F t (algebraMap F (AdeleRing (𝓞 F) F) a) =
      algebraMap F (AdeleRing (𝓞 F) F) ((t : F) * a) := by
  exact (map_mul (algebraMap F (AdeleRing (𝓞 F) F)) _ _).symm

theorem dilation_principal_image (t : Fˣ) :
    dilation F t '' (AdeleRing.principalSubgroup (𝓞 F) F : Set _) =
      (AdeleRing.principalSubgroup (𝓞 F) F : Set _) := by
  ext x
  constructor
  · rintro ⟨y, ⟨a, rfl⟩, rfl⟩
    exact ⟨(t : F) * a, (dilation_diagonal F t a).symm⟩
  · rintro ⟨a, rfl⟩
    refine ⟨algebraMap F (AdeleRing (𝓞 F) F) ((↑t⁻¹ : F) * a),
      ⟨(↑t⁻¹ : F) * a, rfl⟩, ?_⟩
    rw [dilation_diagonal]
    simp [← mul_assoc]

def dilationHom (t : Fˣ) : AdeleRing (𝓞 F) F →+ AdeleRing (𝓞 F) F where
  toFun := dilation F t
  map_zero' := by exact mul_zero _
  map_add' := by intro x y; exact mul_add _ _ _

def quotientDilation (t : Fˣ) :
    (AdeleRing (𝓞 F) F ⧸ AdeleRing.principalSubgroup (𝓞 F) F) →+
      (AdeleRing (𝓞 F) F ⧸ AdeleRing.principalSubgroup (𝓞 F) F) :=
  QuotientAddGroup.map _ _ (dilationHom F t) (by
    intro x hx
    change dilation F t x ∈ AdeleRing.principalSubgroup (𝓞 F) F
    change dilation F t x ∈ (AdeleRing.principalSubgroup (𝓞 F) F : Set _)
    rw [← dilation_principal_image F t]
    exact Set.mem_image_of_mem _ hx)

theorem quotientDilation_is_additive_homeomorphism (t : Fˣ) :
    ∃ e : (AdeleRing (𝓞 F) F ⧸ AdeleRing.principalSubgroup (𝓞 F) F) ≃ₜ+
        (AdeleRing (𝓞 F) F ⧸ AdeleRing.principalSubgroup (𝓞 F) F),
      ∀ q, e q = quotientDilation F t q := by
  have hcont (u : Fˣ) : Continuous (quotientDilation F u) := by
    apply (QuotientAddGroup.isQuotientMap_mk
      (AdeleRing.principalSubgroup (𝓞 F) F)).continuous_iff.mpr
    change Continuous (fun x => QuotientAddGroup.mk
      (dilation F u x))
    exact QuotientAddGroup.continuous_mk.comp (continuous_const.mul continuous_id)
  have hinv (u : Fˣ) : Function.LeftInverse
      (quotientDilation F u⁻¹) (quotientDilation F u) := by
    intro x
    induction x using Quotient.inductionOn with
    | h x =>
      change QuotientAddGroup.mk (dilation F u⁻¹ (dilation F u x)) = QuotientAddGroup.mk x
      rw [(dilation_inverse F u).1 x]
  refine ⟨{
    toFun := quotientDilation F t
    invFun := quotientDilation F t⁻¹
    left_inv := hinv t
    right_inv := ?_
    map_add' := (quotientDilation F t).map_add
    continuous_toFun := hcont t
    continuous_invFun := hcont t⁻¹ }, fun _ => rfl⟩
  intro x
  simpa only [inv_inv] using hinv t⁻¹ x

local instance quotientMeasurable :
    MeasurableSpace (AdeleRing (𝓞 F) F ⧸ AdeleRing.principalSubgroup (𝓞 F) F) :=
  borel _

theorem quotientDilation_measurePreserving (t : Fˣ)
    (μ : Measure (AdeleRing (𝓞 F) F ⧸ AdeleRing.principalSubgroup (𝓞 F) F))
    [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] :
    MeasurePreserving (quotientDilation F t) μ μ := by
  letI : BorelSpace (AdeleRing (𝓞 F) F ⧸ AdeleRing.principalSubgroup (𝓞 F) F) := ⟨rfl⟩
  letI := KPAdditiveFundamentalDomain.quotient_compactSpace F
  obtain ⟨e, he⟩ := quotientDilation_is_additive_homeomorphism F t
  apply (quotientDilation F t).measurePreserving
  · have hef : (e : _ → _) = quotientDilation F t := funext he
    rw [← hef]
    exact e.continuous
  · have hef : (e : _ → _) = quotientDilation F t := funext he
    rw [← hef]
    exact e.surjective
  · rfl

end DedekindZetaZeroFree.KPAdditiveRationalDilation

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.CuspDisintegration.WeightedSections
section






noncomputable section
open scoped Classical NumberField ENNReal
open MeasureTheory

namespace DedekindZetaZeroFree.KPMsFixedHaar.WeightedSectionGlobalization

open _root_.DedekindZetaZeroFree.KPMsFixedHaar renaming weighted_section_measure → weighted_section_measure
open _root_.DedekindZetaZeroFree.KPMsFixedHaar renaming angular_measurable → angular_measurable
open _root_.DedekindZetaZeroFree.KPMsFixedHaar renaming cross_section_inclusion_measurable → cross_section_inclusion_measurable
open _root_.DedekindZetaZeroFree.KPMsFixedHaar.ActualCuspLabelPort renaming actualCuspLabel → actualCuspLabel
open _root_.DedekindZetaZeroFree.KPMsFixedHaar.ActualCuspLabelPort renaming actualCuspLabel_preimage → actualCuspLabel_preimage
open _root_.DedekindZetaZeroFree.KPMsFixedHaar.ActualCuspLabelPort renaming cuspCorrection → cuspCorrection
open _root_.DedekindZetaZeroFree.KPMsFixedHaar.ActualCuspLabelPort renaming coarseLabel_mem → coarseLabel_mem
open _root_.DedekindZetaZeroFree.KPMsFixedHaar.ActualCuspLabelPort renaming actual_weighted_pinned_cusp_degree_balance → actual_weighted_pinned_cusp_degree_balance
open _root_.DedekindZetaZeroFree.KPMsFixedHaar.ActualCuspLabelPort renaming actual_label_transition → actual_label_transition
open _root_.DedekindZetaZeroFree.KPMsFixedHaar.ActualCuspLabelPort renaming actual_transition_degree → actual_transition_degree
open _root_.DedekindZetaZeroFree.KPMsFixedHaar.ActualCuspLabelPort renaming cuspCorrection_formula → cuspCorrection_formula
open _root_.DedekindZetaZeroFree.KPMsFixedHaar.PinnedRadialCharts renaming pinned_cusp_chart → pinned_cusp_chart
open _root_.DedekindZetaZeroFree.KPMsFixedHaar.PinnedRadialCharts renaming pinned_cusp_chart_formula → pinned_cusp_chart_formula

open _root_.DedekindZetaZeroFree.KPMsFixedHaar.NormOneTransition renaming crossCoordinate_continuous → crossCoordinate_continuous

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
  {hF : NumberField.InfinitePlace.nrRealPlaces F = 0} {V U : Level F ζ hζ}

structure ComponentMatching (AV : KPFiniteCuspAtlas.Atlas F ζ hζ hF V)
    (AU : KPFiniteCuspAtlas.Atlas F ζ hζ hF U) where
  component : Fin AV.componentCount → Fin AU.componentCount
  rational : Fin AV.componentCount → KPCuspArithmetic.PGL2 F
  central : Fin AV.componentCount → rootsOfUnity 3 F
  level : Fin AV.componentCount → U.toOpenSubgroup
  formula : ∀ i, AU.representative (component i) =
    KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ (rational i) *
      KPCuspGenuineMonodromy.central F ζ hζ (central i) * AV.representative i * level i

variable {AV : KPFiniteCuspAtlas.Atlas F ζ hζ hF V}
  {AU : KPFiniteCuspAtlas.Atlas F ζ hζ hF U}

abbrev weightedSectionMeasure (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF V)
    (w : Fin A.componentCount → ℝ≥0∞) : Measure (CrossSection A) :=
  weighted_section_measure A w

def cuspLabel (M : ComponentMatching AV AU) : CuspIndex AV → CuspIndex AU :=
  actualCuspLabel AV AU M.component M.rational

def correction (M : ComponentMatching AV AU) (j : CuspIndex AV) :
    KPCuspGenuineMonodromy.Component F ζ hζ U (AU.representative (cuspLabel M j).1) :=
  cuspCorrection
    (KPCuspGenuineMonodromy.Component F ζ hζ U (AU.representative (cuspLabel M j).1))
    ((AU.cuspAtlas (cuspLabel M j).1).cusp (cuspLabel M j).2)
    (M.rational j.1 • (AV.cuspAtlas j.1).cusp j.2)
    (coarseLabel_mem _ _ (AU.cuspAtlas (M.component j.1)).exhaustive _)

def transition (M : ComponentMatching AV AU) (j : CuspIndex AV) :
    KPCuspArithmetic.PGL2 F :=
  ((AU.cuspAtlas (cuspLabel M j).1).representative (cuspLabel M j).2)⁻¹ *
    ((correction M j).val⁻¹ * M.rational j.1) * (AV.cuspAtlas j.1).representative j.2

structure NormOneMatrix (M : ComponentMatching AV AU) (j : CuspIndex AV) where
  matrix : Matrix.GeneralLinearGroup (Fin 2) F
  ratio : Fˣ
  upper : (matrix : Matrix (Fin 2) (Fin 2) F) 1 0 = 0
  ratio_formula : (matrix : Matrix (Fin 2) (Fin 2) F) 0 0 =
    (ratio : F) * (matrix : Matrix (Fin 2) (Fin 2) F) 1 1
  projective_formula : Matrix.ProjGenLinGroup.mk matrix = transition M j
  sum_log_zero : ∑ i : Fin (KPCuspLogShape.dimension F),
    Real.log ((KPCusp.complexPlace F i) (ratio : F)) = 0

 theorem transition_properties
    (h : V.toOpenSubgroup.toSubgroup ≤ U.toOpenSubgroup.toSubgroup)
    (M : ComponentMatching AV AU) (j : CuspIndex AV) :
    let S := KPCuspArithmetic.conjugatedStabilizer F
      (KPCuspGenuineMonodromy.Component F ζ hζ V (AV.representative j.1))
      ((AV.cuspAtlas j.1).cusp j.2) ((AV.cuspAtlas j.1).representative j.2)
    let k := cuspLabel M j
    let T := KPCuspArithmetic.conjugatedStabilizer F
      (KPCuspGenuineMonodromy.Component F ζ hζ U (AU.representative k.1))
      ((AU.cuspAtlas k.1).cusp k.2) ((AU.cuspAtlas k.1).representative k.2)
    S.map (MulAut.conj (transition M j)).toMonoidHom ≤ T ∧
      ((S.map (MulAut.conj (transition M j)).toMonoidHom).subgroupOf T).FiniteIndex := by
  exact (actual_label_transition h AV AU M.component M.rational M.central M.level M.formula j).2

private theorem sum_sigma_fiber {I K : Type*} [Fintype I] [Fintype K] [DecidableEq K]
    {B : I → Type*} [∀ i, Fintype (B i)] {E : Type*} [AddCommMonoid E]
    (m : I → K) (k : K) (p : ∀ i, B i → Prop) [∀ i, DecidablePred (p i)]
    (f : (Σ i, B i) → E) :
    (∑ j : (Σ i, B i), if m j.1 = k ∧ p j.1 j.2 then f j else 0) =
      ∑ i : {i : I // m i = k}, ∑ b : {b : B i.val // p i.val b}, f ⟨i.val,b.val⟩ := by
  classical
  rw [Fintype.sum_sigma]
  rw [← Finset.sum_subtype (Finset.univ.filter (fun i => m i = k)) (by simp)
    (fun i => ∑ b : {b : B i // p i b}, f ⟨i,b.val⟩), Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : m i = k
  · simp only [hi, true_and, if_true]
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype (Finset.univ.filter (p i)) (by simp) (fun b => f ⟨i,b⟩)
  · simp [hi]

private theorem cuspLabel_eq_iff (M : ComponentMatching AV AU)
    (i : Fin AV.componentCount) (b : Fin (AV.cuspAtlas i).cuspCount)
    (k : Fin AU.componentCount) (a : Fin (AU.cuspAtlas k).cuspCount) :
    cuspLabel M ⟨i,b⟩ = ⟨k,a⟩ ↔ M.component i = k ∧
      M.rational i • (AV.cuspAtlas i).cusp b ∈
        MulAction.orbit (KPCuspGenuineMonodromy.Component F ζ hζ U (AU.representative k))
          ((AU.cuspAtlas k).cusp a) := by
  constructor
  · intro he
    have hk : M.component i = k := congrArg Sigma.fst he
    subst k
    exact ⟨rfl, (actualCuspLabel_preimage AV AU M.component M.rational i a b).mp he⟩
  · rintro ⟨hk,hb⟩
    subst k
    exact (actualCuspLabel_preimage AV AU M.component M.rational i a b).mpr hb

def degree (M : ComponentMatching AV AU) (j : CuspIndex AV) : ℕ :=
  ((KPCuspArithmetic.conjugatedStabilizer F
    (KPCuspGenuineMonodromy.Component F ζ hζ V (AV.representative j.1))
    ((AV.cuspAtlas j.1).cusp j.2) ((AV.cuspAtlas j.1).representative j.2)).map
      (MulAut.conj (transition M j)).toMonoidHom).relIndex
    (KPCuspArithmetic.conjugatedStabilizer F
      (KPCuspGenuineMonodromy.Component F ζ hζ U (AU.representative (cuspLabel M j).1))
      ((AU.cuspAtlas (cuspLabel M j).1).cusp (cuspLabel M j).2)
      ((AU.cuspAtlas (cuspLabel M j).1).representative (cuspLabel M j).2))

private theorem degree_eq_shifted (M : ComponentMatching AV AU) (j : CuspIndex AV) :
    degree M j =
      (((KPCuspGenuineMonodromy.Component F ζ hζ V (AV.representative j.1)).map
        (MulAut.conj (M.rational j.1)).toMonoidHom) ⊓
          MulAction.stabilizer (KPCuspArithmetic.PGL2 F)
            (M.rational j.1 • (AV.cuspAtlas j.1).cusp j.2)).relIndex
      ((KPCuspGenuineMonodromy.Component F ζ hζ U (AU.representative (M.component j.1))) ⊓
          MulAction.stabilizer (KPCuspArithmetic.PGL2 F)
            (M.rational j.1 • (AV.cuspAtlas j.1).cusp j.2)) := by
  exact actual_transition_degree _ _ _ _ _ _ _ (correction M j)
    (cuspCorrection_formula _ _ _ _)

theorem exists_matching_degree_balance
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : SphericalTransport F ζ hζ)
    (h : V.toOpenSubgroup.toSubgroup ≤ U.toOpenSubgroup.toSubgroup)
    (DV : GeometricDisintegration AV R P) (DU : GeometricDisintegration AU R P) :
    ∃ M : ComponentMatching AV AU, ∀ k : CuspIndex AU,
      (∑ j : CuspIndex AV, if cuspLabel M j = k then
        DV.componentWeight j.1 * (degree M j : ℝ≥0∞) else 0) = DU.componentWeight k.1 := by
  obtain ⟨m,δ,ε,u,hc,hbal⟩ := actual_weighted_pinned_cusp_degree_balance R P h AV AU DV DU
  let M : ComponentMatching AV AU := ⟨m,δ,ε,u,hc⟩
  refine ⟨M,?_⟩
  rintro ⟨k,a⟩
  change (∑ j : CuspIndex AV, if cuspLabel M ⟨j.1,j.2⟩ = ⟨k,a⟩ then
    DV.componentWeight j.1 * (degree M j : ℝ≥0∞) else 0) = _
  simp_rw [cuspLabel_eq_iff]
  rw [sum_sigma_fiber M.component k
    (fun i b => M.rational i • (AV.cuspAtlas i).cusp b ∈
      MulAction.orbit (KPCuspGenuineMonodromy.Component F ζ hζ U (AU.representative k))
        ((AU.cuspAtlas k).cusp a))
    (fun j => DV.componentWeight j.1 * (degree M j : ℝ≥0∞))]
  convert hbal k a using 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro b _
  congr 1
  rw [degree_eq_shifted]
  rw [actual_transition_degree _ _ _ _ _ _ _ _ (cuspCorrection_formula _ _ _ _)]
  have hi : m i.val = k := i.property
  simp only [M, hi]

 theorem regroup_smul {I K : Type*} [Fintype I] [Fintype K] [DecidableEq K]
    {E : Type*} [AddCommMonoid E] [Module ℝ≥0∞ E]
    (l : I → K) (c : I → ℝ≥0∞) (μ : K → E) :
    (∑ j, c j • μ (l j)) =
      ∑ k, (∑ j, if l j = k then c j else 0) • μ k := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ l (fun j => c j • μ (l j))]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Finset.sum_filter, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro j hj
  rw [(Finset.mem_filter.mp hj).2]

end DedekindZetaZeroFree.KPMsFixedHaar.WeightedSectionGlobalization

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.CuspDisintegration.RadialRescaling
section






noncomputable section
open scoped Classical NumberField
namespace DedekindZetaZeroFree.KPMsFixedHaar.RadiusShift

open _root_.DedekindZetaZeroFree.KPMsFixedHaar.AllLevelGeometry renaming coordinate_transition → coordinate_transition

variable {F : Type} [Field F] [NumberField F]

 def logRatio (u : Fˣ) : ℝ :=
  ∑ i : Fin (KPCuspLogShape.dimension F),
    Real.log ((KPCusp.complexPlace F i) (u : F))

 def radiusMultiplier (u : Fˣ) : ℝ := Real.exp (2 * logRatio u)

 theorem radiusMultiplier_pos (u : Fˣ) : 0 < radiusMultiplier u :=
  Real.exp_pos _

private theorem radiusMultiplier_eq_prod (u : Fˣ) :
    radiusMultiplier u = ∏ i : Fin (KPCuspLogShape.dimension F),
      ‖(KPCusp.complexPlace F i).embedding (u : F)‖ ^ 2 := by
  unfold radiusMultiplier logRatio
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl, Real.exp_nat_mul,
    Real.exp_sum, Finset.prod_pow]
  apply congrArg (fun x : ℝ => x ^ 2)
  apply Finset.prod_congr rfl
  intro i _
  rw [Real.exp_log ((KPCusp.complexPlace F i).pos_iff.mpr (Units.ne_zero u)),
    NumberField.InfinitePlace.norm_embedding_eq]

 def shapeShift (hd : 0 < KPCuspLogShape.dimension F) (u : Fˣ) :
    KPCuspCharts.Shape F :=
  ⟨fun i => Real.log ((KPCusp.complexPlace F i) (u : F)) -
    logRatio u / (KPCuspLogShape.dimension F : ℝ), by
    have hd0 : (KPCuspLogShape.dimension F : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt hd)
    change (∑ i : Fin (KPCuspLogShape.dimension F),
      (Real.log ((KPCusp.complexPlace F i) (u : F)) -
        logRatio u / (KPCuspLogShape.dimension F : ℝ))) = 0
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    change logRatio u - (KPCuspLogShape.dimension F : ℝ) *
      (logRatio u / (KPCuspLogShape.dimension F : ℝ)) = 0
    field_simp
    ring⟩

 def crossCoordinate (hd : 0 < KPCuspLogShape.dimension F)
    (u : Fˣ) (v : F) (p : KPCuspCharts.Cross F) : KPCuspCharts.Cross F :=
  (fun i => (KPCusp.complexPlace F i).embedding (u : F) * p.1 i +
    (KPCusp.complexPlace F i).embedding v, p.2 + shapeShift hd u)

open _root_.DedekindZetaZeroFree.KPCuspCharts renaming upper_action → upper_action

 theorem crossCoordinate_action
    (hd : 0 < KPCuspLogShape.dimension F)
    (A : Matrix.GeneralLinearGroup (Fin 2) F)
    (hA : (A : Matrix (Fin 2) (Fin 2) F) 1 0 = 0) (u : Fˣ)
    (hr : (A : Matrix (Fin 2) (Fin 2) F) 0 0 =
      (u : F) * (A : Matrix (Fin 2) (Fin 2) F) 1 1)
    (p : KPCuspCharts.Cross F) (t : ℝ) :
    Matrix.ProjGenLinGroup.mk A • KPCuspCharts.toArch F (p,t) =
      KPCuspCharts.toArch F
        (crossCoordinate hd u (A 0 1 / A 1 1) p,
          t + logRatio u / (KPCuspLogShape.dimension F : ℝ)) := by
  change KPCuspSiegel.action F (Matrix.ProjGenLinGroup.mk A) _ = _
  rw [KPCuspSiegel.action_mk]
  funext i
  let w := KPCusp.complexPlace F i
  have hz : (Matrix.GeneralLinearGroup.map w.embedding A) 1 0 = 0 := by
    change w.embedding ((A : Matrix (Fin 2) (Fin 2) F) 1 0) = 0
    rw [hA, map_zero]
  have hratio : (Matrix.GeneralLinearGroup.map w.embedding A) 0 0 =
      w.embedding (u : F) * (Matrix.GeneralLinearGroup.map w.embedding A) 1 1 := by
    change w.embedding ((A : Matrix (Fin 2) (Fin 2) F) 0 0) = _
    rw [hr, map_mul]
    rfl
  change KPArch.action (Matrix.GeneralLinearGroup.map w.embedding A) _ = _
  rw [upper_action _ hz _ ((map_ne_zero _).mpr (Units.ne_zero u)) hratio]
  apply Prod.ext
  · simp [KPCuspCharts.toArch, crossCoordinate, Matrix.GeneralLinearGroup.map,
      Matrix.map_apply, map_div₀, w]
  · simp only [KPCuspCharts.toArch, crossCoordinate, shapeShift,
      Submodule.coe_add, Pi.add_apply, NumberField.InfinitePlace.norm_embedding_eq]
    change t + (p.2 : Fin (KPCuspLogShape.dimension F) → ℝ) i +
      Real.log (w (u : F)) =
        (t + logRatio u / (KPCuspLogShape.dimension F : ℝ)) +
          ((p.2 : Fin (KPCuspLogShape.dimension F) → ℝ) i +
            (Real.log (w (u : F)) - logRatio u / (KPCuspLogShape.dimension F : ℝ)))
    ring

open _root_.DedekindZetaZeroFree.KPCuspChart.SectionConstruction renaming horizontalLinear → horizontalLinear
open _root_.DedekindZetaZeroFree.KPCuspChart.SectionConstruction renaming horizontal_det → horizontal_det
open MeasureTheory
open scoped ENNReal

private theorem horizontal_map_volume (u : Fˣ) (v : F) :
    Measure.map (fun x : KPCuspCharts.Horizontal F => fun i =>
      (KPCusp.complexPlace F i).embedding (u : F) * x i +
        (KPCusp.complexPlace F i).embedding v) volume =
      ENNReal.ofReal (radiusMultiplier u)⁻¹ • volume := by
  let a := fun i : Fin (KPCuspLogShape.dimension F) =>
    (KPCusp.complexPlace F i).embedding (u : F)
  have hd : (horizontalLinear a).det = radiusMultiplier u := by
    rw [horizontal_det, radiusMultiplier_eq_prod]
  have hm : Measure.map (horizontalLinear a) volume =
      ENNReal.ofReal (radiusMultiplier u)⁻¹ • volume := by
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume
      (by rw [hd]; exact (radiusMultiplier_pos u).ne'), hd,
      abs_of_pos (inv_pos.mpr (radiusMultiplier_pos u)),
      ENNReal.ofReal_inv_of_pos (radiusMultiplier_pos u)]
  have ht : (fun x : KPCuspCharts.Horizontal F => fun i =>
      (KPCusp.complexPlace F i).embedding (u : F) * x i +
        (KPCusp.complexPlace F i).embedding v) =
      (fun x : KPCuspCharts.Horizontal F => x + KPCuspCharts.embedding F v) ∘
        horizontalLinear a := rfl
  rw [ht, ← Measure.map_map (by fun_prop)
    (horizontalLinear a).continuous_of_finiteDimensional.measurable,
    hm, Measure.map_smul _ (by fun_prop), map_add_right_eq_self]

private theorem logHeight_scaled (hd : 0 < KPCuspLogShape.dimension F)
    (u : Fˣ) (r : ℝ) (hr : 0 < r) :
    logHeight (F := F) (radiusMultiplier u * r) =
      logHeight (F := F) r + logRatio u / (KPCuspLogShape.dimension F : ℝ) := by
  have hd0 : (KPCuspLogShape.dimension F : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  unfold logHeight radiusMultiplier
  rw [Real.log_mul (Real.exp_pos _).ne' hr.ne', Real.log_exp]
  field_simp
  ring

open _root_.DedekindZetaZeroFree.KPMsFixedHaar.PinnedRadialCharts renaming actual_coordinate_relation → actual_coordinate_relation

 def crossTransition
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {S T : Subgroup (KPCuspArithmetic.PGL2 F)}
    {DS : KPCuspCharts.ParabolicData F S} {DT : KPCuspCharts.ParabolicData F T}
    (GS : KPCuspCharts.ChartOutput F hF S DS)
    (GT : KPCuspCharts.ChartOutput F hF T DT)
    (A : Matrix.GeneralLinearGroup (Fin 2) F)
    (hA : (A : Matrix (Fin 2) (Fin 2) F) 1 0 = 0) (u : Fˣ)
    (hr : (A : Matrix (Fin 2) (Fin 2) F) 0 0 =
      (u : F) * (A : Matrix (Fin 2) (Fin 2) F) 1 1)
    (h : S.map (MulAut.conj (Matrix.ProjGenLinGroup.mk A)).toMonoidHom ≤ T) :
    KPCuspCharts.CrossQuotient F S → KPCuspCharts.CrossQuotient F T :=
  Quotient.lift (fun p => Quotient.mk _
    (crossCoordinate GS.positive_dimension u (A 0 1 / A 1 1) p)) (by
    intro p q hpq
    have hsource : KPCuspCharts.totalRelation F S (p,0) (q,0) := by
      obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hpq)
      exact ⟨g,hg⟩
    have htarget : KPCuspCharts.totalRelation F T
        (crossCoordinate GS.positive_dimension u (A 0 1 / A 1 1) p,
          logRatio u / (KPCuspLogShape.dimension F : ℝ))
        (crossCoordinate GS.positive_dimension u (A 0 1 / A 1 1) q,
          logRatio u / (KPCuspLogShape.dimension F : ℝ)) := by
      obtain ⟨g,hg⟩ := hsource
      refine ⟨⟨Matrix.ProjGenLinGroup.mk A * g.val * (Matrix.ProjGenLinGroup.mk A)⁻¹,
        h ⟨g.val,g.property,rfl⟩⟩, ?_⟩
      rw [← zero_add (logRatio u / (KPCuspLogShape.dimension F : ℝ))]
      rw [← crossCoordinate_action GS.positive_dimension A hA u hr,
        ← crossCoordinate_action GS.positive_dimension A hA u hr]
      change (Matrix.ProjGenLinGroup.mk A * g.val * (Matrix.ProjGenLinGroup.mk A)⁻¹) •
        (Matrix.ProjGenLinGroup.mk A • KPCuspCharts.toArch F (q,0)) = _
      simp only [mul_smul, inv_smul_smul]
      exact congrArg (fun x => Matrix.ProjGenLinGroup.mk A • x) hg
    obtain ⟨g,hg⟩ := (actual_coordinate_relation GT _ _).mp htarget
    have he := congrArg Prod.fst hg
    apply Quotient.sound
    apply MulAction.orbitRel_apply.mpr
    apply MulAction.mem_orbit_iff.mpr
    have hh : KPCuspCharts.totalRelation F T
        (crossCoordinate GS.positive_dimension u (A 0 1 / A 1 1) p,0)
        (crossCoordinate GS.positive_dimension u (A 0 1 / A 1 1) q,0) :=
      (actual_coordinate_relation GT _ _).mpr ⟨g, Prod.ext he rfl⟩
    obtain ⟨g', hg'⟩ := hh
    exact ⟨g',hg'⟩)

private theorem crossTransition_continuous
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {S T : Subgroup (KPCuspArithmetic.PGL2 F)}
    {DS : KPCuspCharts.ParabolicData F S} {DT : KPCuspCharts.ParabolicData F T}
    (GS : KPCuspCharts.ChartOutput F hF S DS)
    (GT : KPCuspCharts.ChartOutput F hF T DT)
    (A : Matrix.GeneralLinearGroup (Fin 2) F)
    (hA : (A : Matrix (Fin 2) (Fin 2) F) 1 0 = 0) (u : Fˣ)
    (hr : (A : Matrix (Fin 2) (Fin 2) F) 0 0 =
      (u : F) * (A : Matrix (Fin 2) (Fin 2) F) 1 1)
    (h : S.map (MulAut.conj (Matrix.ProjGenLinGroup.mk A)).toMonoidHom ≤ T) :
    Continuous (crossTransition GS GT A hA u hr h) := by
  apply isQuotientMap_quotient_mk'.continuous_iff.mpr
  apply continuous_quotient_mk'.comp
  exact (continuous_pi fun i => (continuous_const.mul
    ((continuous_apply i).comp continuous_fst)).add continuous_const).prodMk
      (continuous_snd.add continuous_const)

private theorem sectionShape_mul
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (w : NumberField.InfinitePlace F) (a r : Radius) :
    sectionShape F hF w ⟨a.val * r.val, mul_pos a.property r.property⟩ =
      sectionShape F hF w a + sectionShape F hF w r := by
  apply Subtype.ext
  funext i
  simp only [sectionShape, Real.log_mul a.property.ne' r.property.ne',
    Submodule.coe_add, Pi.add_apply]
  split_ifs <;> ring

 def pinnedCrossCoordinate
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (hd : 0 < KPCuspLogShape.dimension F) (w : NumberField.InfinitePlace F)
    (u : Fˣ) (v : F) (p : KPCuspCharts.Cross F) : KPCuspCharts.Cross F :=
  ((crossCoordinate hd u v p).1,
    (crossCoordinate hd u v p).2 -
      sectionShape F hF w ⟨radiusMultiplier u, radiusMultiplier_pos u⟩)

private theorem pinnedCoordinate_action
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (hd : 0 < KPCuspLogShape.dimension F) (w : NumberField.InfinitePlace F)
    (A : Matrix.GeneralLinearGroup (Fin 2) F)
    (hA : (A : Matrix (Fin 2) (Fin 2) F) 1 0 = 0) (u : Fˣ)
    (hr : (A : Matrix (Fin 2) (Fin 2) F) 0 0 =
      (u : F) * (A : Matrix (Fin 2) (Fin 2) F) 1 1)
    (p : KPCuspCharts.Cross F) (r : Radius) :
    Matrix.ProjGenLinGroup.mk A • KPCuspCharts.toArch F
        ((p.1, p.2 + sectionShape F hF w r), logHeight (F := F) r.val) =
      KPCuspCharts.toArch F
        (((pinnedCrossCoordinate hF hd w u (A 0 1 / A 1 1) p).1,
          (pinnedCrossCoordinate hF hd w u (A 0 1 / A 1 1) p).2 +
            sectionShape F hF w
              ⟨radiusMultiplier u * r.val, mul_pos (radiusMultiplier_pos u) r.property⟩),
          logHeight (F := F) (radiusMultiplier u * r.val)) := by
  rw [crossCoordinate_action hd A hA u hr,
    logHeight_scaled hd u r.val r.property]
  apply congrArg (KPCuspCharts.toArch F)
  apply Prod.ext
  · apply Prod.ext
    · rfl
    · change (p.2 + sectionShape F hF w r) + shapeShift hd u = _
      rw [show (⟨radiusMultiplier u * r.val,
        mul_pos (radiusMultiplier_pos u) r.property⟩ : Radius) =
        ⟨(⟨radiusMultiplier u, radiusMultiplier_pos u⟩ : Radius).val * r.val,
          mul_pos (radiusMultiplier_pos u) r.property⟩ from rfl,
        sectionShape_mul]
      change (p.2 + sectionShape F hF w r) + shapeShift hd u =
        (p.2 + shapeShift hd u - sectionShape F hF w _) +
          (sectionShape F hF w _ + sectionShape F hF w r)
      abel
  · rfl

open _root_.DedekindZetaZeroFree.KPMsFixedHaar.PinnedRadialCharts renaming actual_shape_translation → actual_shape_translation
open _root_.DedekindZetaZeroFree.KPMsFixedHaar.PinnedRadialCharts renaming actual_shape_translation_formula → actual_shape_translation_formula
open _root_.DedekindZetaZeroFree.KPMsFixedHaar.PinnedRadialCharts renaming pinned_cusp_chart → pinned_cusp_chart
open _root_.DedekindZetaZeroFree.KPMsFixedHaar.PinnedRadialCharts renaming pinned_cusp_chart_formula → pinned_cusp_chart_formula
open _root_.DedekindZetaZeroFree.KPMsFixedHaar.AllLevelGeometry renaming actual_full_chart_commutes → actual_full_chart_commutes
open _root_.DedekindZetaZeroFree.KPMsFixedHaar.AllLevelGeometry renaming coordinate_transition_formula → coordinate_transition_formula

 def pinnedCrossTransition
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {S T : Subgroup (KPCuspArithmetic.PGL2 F)}
    {DS : KPCuspCharts.ParabolicData F S} {DT : KPCuspCharts.ParabolicData F T}
    (GS : KPCuspCharts.ChartOutput F hF S DS)
    (GT : KPCuspCharts.ChartOutput F hF T DT)
    (w : NumberField.InfinitePlace F)
    (A : Matrix.GeneralLinearGroup (Fin 2) F)
    (hA : (A : Matrix (Fin 2) (Fin 2) F) 1 0 = 0) (u : Fˣ)
    (hr : (A : Matrix (Fin 2) (Fin 2) F) 0 0 =
      (u : F) * (A : Matrix (Fin 2) (Fin 2) F) 1 1)
    (h : S.map (MulAut.conj (Matrix.ProjGenLinGroup.mk A)).toMonoidHom ≤ T) :
    KPCuspCharts.CrossQuotient F S → KPCuspCharts.CrossQuotient F T :=
  (actual_shape_translation GT
    (-sectionShape F hF w ⟨radiusMultiplier u, radiusMultiplier_pos u⟩)) ∘
      crossTransition GS GT A hA u hr h

private theorem pinnedCrossTransition_formula
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {S T : Subgroup (KPCuspArithmetic.PGL2 F)}
    {DS : KPCuspCharts.ParabolicData F S} {DT : KPCuspCharts.ParabolicData F T}
    (GS : KPCuspCharts.ChartOutput F hF S DS)
    (GT : KPCuspCharts.ChartOutput F hF T DT)
    (w : NumberField.InfinitePlace F)
    (A : Matrix.GeneralLinearGroup (Fin 2) F)
    (hA : (A : Matrix (Fin 2) (Fin 2) F) 1 0 = 0) (u : Fˣ)
    (hr : (A : Matrix (Fin 2) (Fin 2) F) 0 0 =
      (u : F) * (A : Matrix (Fin 2) (Fin 2) F) 1 1)
    (h : S.map (MulAut.conj (Matrix.ProjGenLinGroup.mk A)).toMonoidHom ≤ T)
    (p : KPCuspCharts.Cross F) :
    pinnedCrossTransition GS GT w A hA u hr h (Quotient.mk _ p) =
      Quotient.mk _ (pinnedCrossCoordinate hF GS.positive_dimension w u (A 0 1 / A 1 1) p) := by
  unfold pinnedCrossTransition
  simp only [Function.comp_apply]
  change actual_shape_translation GT _ (Quotient.mk _ _) = _
  rw [actual_shape_translation_formula]
  rfl

private theorem pinnedCrossTransition_continuous
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {S T : Subgroup (KPCuspArithmetic.PGL2 F)}
    {DS : KPCuspCharts.ParabolicData F S} {DT : KPCuspCharts.ParabolicData F T}
    (GS : KPCuspCharts.ChartOutput F hF S DS)
    (GT : KPCuspCharts.ChartOutput F hF T DT)
    (w : NumberField.InfinitePlace F)
    (A : Matrix.GeneralLinearGroup (Fin 2) F)
    (hA : (A : Matrix (Fin 2) (Fin 2) F) 1 0 = 0) (u : Fˣ)
    (hr : (A : Matrix (Fin 2) (Fin 2) F) 0 0 =
      (u : F) * (A : Matrix (Fin 2) (Fin 2) F) 1 1)
    (h : S.map (MulAut.conj (Matrix.ProjGenLinGroup.mk A)).toMonoidHom ≤ T) :
    Continuous (pinnedCrossTransition GS GT w A hA u hr h) :=
  (actual_shape_translation GT _).continuous.comp
    (crossTransition_continuous GS GT A hA u hr h)

private theorem actual_shifted_pinned_chart_commutes
    {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0} {V U : Level F ζ hζ}
    (P : SphericalTransport F ζ hζ)
    (h : V.toOpenSubgroup.toSubgroup ≤ U.toOpenSubgroup.toSubgroup)
    (AV : KPFiniteCuspAtlas.Atlas F ζ hζ hF V)
    (AU : KPFiniteCuspAtlas.Atlas F ζ hζ hF U) (j : CuspIndex AV) (k : CuspIndex AU)
    (δ : KPCuspArithmetic.PGL2 F)
    (η : KPCuspGenuineMonodromy.Component F ζ hζ U (AU.representative k.1))
    (ε : rootsOfUnity 3 F) (v : U.toOpenSubgroup)
    (hc : AU.representative k.1 = KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ δ *
      KPCuspGenuineMonodromy.central F ζ hζ ε * AV.representative j.1 * v)
    (A : Matrix.GeneralLinearGroup (Fin 2) F)
    (ht : Matrix.ProjGenLinGroup.mk A = ((AU.cuspAtlas k.1).representative k.2)⁻¹ *
      (η.val⁻¹ * δ) * (AV.cuspAtlas j.1).representative j.2)
    (hA : (A : Matrix (Fin 2) (Fin 2) F) 1 0 = 0) (u : Fˣ)
    (hr : (A : Matrix (Fin 2) (Fin 2) F) 0 0 =
      (u : F) * (A : Matrix (Fin 2) (Fin 2) F) 1 1)
    (hpar : (KPCuspArithmetic.conjugatedStabilizer F
      (KPCuspGenuineMonodromy.Component F ζ hζ V (AV.representative j.1))
      ((AV.cuspAtlas j.1).cusp j.2) ((AV.cuspAtlas j.1).representative j.2)).map
        (MulAut.conj (Matrix.ProjGenLinGroup.mk A)).toMonoidHom ≤
      KPCuspArithmetic.conjugatedStabilizer F
        (KPCuspGenuineMonodromy.Component F ζ hζ U (AU.representative k.1))
        ((AU.cuspAtlas k.1).cusp k.2) ((AU.cuspAtlas k.1).representative k.2))
    (w : NumberField.InfinitePlace F) (YV YU : ℝ) (hYV : 0 < YV) (hYU : 0 < YU)
    (x : KPCuspCharts.CrossQuotient F
      (KPCuspArithmetic.conjugatedStabilizer F
        (KPCuspGenuineMonodromy.Component F ζ hζ V (AV.representative j.1))
        ((AV.cuspAtlas j.1).cusp j.2) ((AV.cuspAtlas j.1).representative j.2)))
    (r : Set.Ioi YV) (hhigh : YU < radiusMultiplier u * r.val) :
    P.forget V U h (pinned_cusp_chart AV w YV hYV (⟨j,x⟩,r)) =
      pinned_cusp_chart AU w YU hYU
        (⟨k,pinnedCrossTransition (Geometry AV j) (Geometry AU k) w A hA u hr hpar x⟩,
          ⟨radiusMultiplier u * r.val,hhigh⟩) := by
  induction x using Quotient.inductionOn with
  | h p =>
    rw [pinnedCrossTransition_formula, pinned_cusp_chart_formula, pinned_cusp_chart_formula]
    have he := actual_full_chart_commutes P h AV AU j k δ η ε v hc
      ((p.1, p.2 + sectionShape F hF w ⟨r.val, lt_trans hYV r.property⟩),
        logHeight (F := F) r.val)
    rw [← ht, coordinate_transition_formula,
      pinnedCoordinate_action hF (Geometry AV j).positive_dimension w A hA u hr p
        ⟨r.val,lt_trans hYV r.property⟩] at he
    exact he

 def crossCoordinateHomeomorph (hd : 0 < KPCuspLogShape.dimension F)
    (u : Fˣ) (v : F) :
    KPCuspCharts.Cross F ≃ₜ KPCuspCharts.Cross F where
  toFun := crossCoordinate hd u v
  invFun := fun p =>
    (fun i => (p.1 i - (KPCusp.complexPlace F i).embedding v) /
      (KPCusp.complexPlace F i).embedding (u : F), p.2 - shapeShift hd u)
  left_inv := by
    intro p
    apply Prod.ext
    · funext i
      dsimp [crossCoordinate]
      rw [add_sub_cancel_right, mul_div_cancel_left₀ _
        ((map_ne_zero _).mpr (Units.ne_zero u))]
    · exact add_sub_cancel_right p.2 (shapeShift hd u)
  right_inv := by
    intro p
    apply Prod.ext
    · funext i
      dsimp [crossCoordinate]
      rw [mul_div_cancel₀ _ ((map_ne_zero _).mpr (Units.ne_zero u)), sub_add_cancel]
    · exact sub_add_cancel p.2 (shapeShift hd u)
  continuous_toFun := by
    unfold crossCoordinate
    fun_prop
  continuous_invFun :=
    (continuous_pi fun i =>
      (((continuous_apply i).comp continuous_fst).sub continuous_const).div_const _).prodMk
        (continuous_snd.sub continuous_const)

private theorem crossCoordinate_map_product (hd : 0 < KPCuspLogShape.dimension F)
    (u : Fˣ) (v : F) (μ : Measure (KPCuspCharts.Shape F)) [μ.IsAddHaarMeasure] :
    Measure.map (crossCoordinate hd u v) (volume.prod μ) =
      ENNReal.ofReal (radiusMultiplier u)⁻¹ • (volume.prod μ) := by
  change Measure.map (Prod.map
    (fun x : KPCuspCharts.Horizontal F => fun i =>
      (KPCusp.complexPlace F i).embedding (u : F) * x i +
        (KPCusp.complexPlace F i).embedding v)
    (fun b : KPCuspCharts.Shape F => b + shapeShift hd u)) (volume.prod μ) = _
  rw [← Measure.map_prod_map volume μ (by fun_prop) (by fun_prop),
    horizontal_map_volume, map_add_right_eq_self, Measure.prod_smul_left]

private theorem crossCoordinate_map_restrict (hd : 0 < KPCuspLogShape.dimension F)
    (u : Fˣ) (v : F) (μ : Measure (KPCuspCharts.Shape F)) [μ.IsAddHaarMeasure]
    (E : Set (KPCuspCharts.Cross F)) :
    Measure.map (crossCoordinate hd u v) ((volume.prod μ).restrict E) =
      ENNReal.ofReal (radiusMultiplier u)⁻¹ •
        (volume.prod μ).restrict (crossCoordinate hd u v '' E) := by
  have he := (crossCoordinateHomeomorph hd u v).measurableEmbedding.restrict_map
    (volume.prod μ) (crossCoordinate hd u v '' E)
  change (Measure.map (crossCoordinate hd u v) (volume.prod μ)).restrict
    (crossCoordinate hd u v '' E) =
    Measure.map (crossCoordinate hd u v) ((volume.prod μ).restrict
      ((crossCoordinate hd u v) ⁻¹' (crossCoordinate hd u v '' E))) at he
  rw [Set.preimage_image_eq E (show Function.Injective (crossCoordinate hd u v) from
      (crossCoordinateHomeomorph hd u v).injective),
    crossCoordinate_map_product, Measure.restrict_smul] at he
  exact he.symm

open _root_.DedekindZetaZeroFree.KPMsFixedHaar.NormOneTransition renaming shapeMeasure_eq → shapeMeasure_eq
open _root_.DedekindZetaZeroFree.KPMsFixedHaar.NormOneTransition renaming crossAction_toArch → crossAction_toArch
open _root_.DedekindZetaZeroFree.KPMsFixedHaar.NormOneTransition.IndexPort renaming integral_index → integral_index

private theorem crossAction_toArch_height
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {S : Subgroup (KPCuspArithmetic.PGL2 F)} {D : KPCuspCharts.ParabolicData F S}
    (G : KPCuspCharts.ChartOutput F hF S D) (g : S) (p : KPCuspCharts.Cross F) (t : ℝ) :
    g.val • KPCuspCharts.toArch F (p,t) = KPCuspCharts.toArch F (G.crossAction g p,t) := by
  obtain ⟨M,hM,hc⟩ := D.upper g.val g.property
  change KPCuspSiegel.action F g.val _ = _
  rw [G.actual_action g M hM hc, G.crossAction_formula g M hM hc]
  rfl

private theorem crossTransition_section_measure
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {S T : Subgroup (KPCuspArithmetic.PGL2 F)}
    {DS : KPCuspCharts.ParabolicData F S}
    (GS : KPCuspCharts.ChartOutput F hF S DS)
    {DT : KPCuspCharts.ParabolicData F T}
    (GT : KPCuspCharts.ChartOutput F hF T DT)
    (A : Matrix.GeneralLinearGroup (Fin 2) F)
    (hA : (A : Matrix (Fin 2) (Fin 2) F) 1 0 = 0) (u : Fˣ)
    (hr : (A : Matrix (Fin 2) (Fin 2) F) 0 0 =
      (u : F) * (A : Matrix (Fin 2) (Fin 2) F) 1 1)
    (h : S.map (MulAut.conj (Matrix.ProjGenLinGroup.mk A)).toMonoidHom ≤ T) :
    Measure.map (crossTransition GS GT A hA u hr h) GS.sectionMeasure =
      ENNReal.ofReal (radiusMultiplier u)⁻¹ •
        Measure.map (Quotient.mk (KPCuspCharts.crossRelation F T))
        ((volume.prod GS.shapeMeasure).restrict
          (crossCoordinate GS.positive_dimension u (A 0 1 / A 1 1) '' GS.fundamentalDomain)) := by
  letI := GS.haar_shapeMeasure
  have hm : Measurable (crossTransition GS GT A hA u hr h) := by
    apply measurable_from_quotient.mpr
    exact measurable_quotient_mk''.comp (crossCoordinateHomeomorph GS.positive_dimension u _).continuous.measurable
  rw [GS.sectionMeasure_formula, Measure.map_map hm measurable_quotient_mk'']
  have he : crossTransition GS GT A hA u hr h ∘
      Quotient.mk (KPCuspCharts.crossRelation F S) =
      Quotient.mk (KPCuspCharts.crossRelation F T) ∘
        crossCoordinate GS.positive_dimension u (A 0 1 / A 1 1) := rfl
  rw [he]
  change Measure.map (Quotient.mk (KPCuspCharts.crossRelation F T) ∘
    crossCoordinate GS.positive_dimension u (A 0 1 / A 1 1)) _ = _
  rw [← Measure.map_map measurable_quotient_mk''
    (show Measurable (crossCoordinate GS.positive_dimension u (A 0 1 / A 1 1)) from
      (crossCoordinateHomeomorph GS.positive_dimension u _).continuous.measurable),
    crossCoordinate_map_restrict GS.positive_dimension u _ GS.shapeMeasure,
    Measure.map_smul _ measurable_quotient_mk''.aemeasurable]

private theorem inclusion_image_fd
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {S T : Subgroup (KPCuspArithmetic.PGL2 F)}
    {DS : KPCuspCharts.ParabolicData F S} {DT : KPCuspCharts.ParabolicData F T}
    (GS : KPCuspCharts.ChartOutput F hF S DS) (GT : KPCuspCharts.ChartOutput F hF T DT)
    (A : Matrix.GeneralLinearGroup (Fin 2) F)
    (hA : (A : Matrix (Fin 2) (Fin 2) F) 1 0 = 0) (u : Fˣ)
    (hr : (A : Matrix (Fin 2) (Fin 2) F) 0 0 =
      (u : F) * (A : Matrix (Fin 2) (Fin 2) F) 1 1)
    (h : S.map (MulAut.conj (Matrix.ProjGenLinGroup.mk A)).toMonoidHom ≤ T) :
    letI := KPCuspCharts.homeomorphAction GT.crossAction
    IsFundamentalDomain
      ((S.map (MulAut.conj (Matrix.ProjGenLinGroup.mk A)).toMonoidHom).subgroupOf T)
      (crossCoordinate GS.positive_dimension u (A 0 1 / A 1 1) '' GS.fundamentalDomain)
      (volume.prod GT.shapeMeasure) := by
  letI := KPCuspCharts.homeomorphAction GS.crossAction
  letI := KPCuspCharts.homeomorphAction GT.crossAction
  letI := GS.haar_shapeMeasure
  let t := Matrix.ProjGenLinGroup.mk A
  let C := S.map (MulAut.conj t).toMonoidHom
  let H := C.subgroupOf T
  let e : S ≃* H := ((MulAut.conj t).subgroupMap S).trans
    (Subgroup.subgroupOfEquivOfLe h).symm
  let f := (crossCoordinateHomeomorph GS.positive_dimension u (A 0 1 / A 1 1)).toMeasurableEquiv
  rw [← shapeMeasure_eq GS GT]
  have hq := f.quasiMeasurePreserving_symm (volume.prod GS.shapeMeasure)
  rw [show Measure.map f (volume.prod GS.shapeMeasure) =
    ENNReal.ofReal (radiusMultiplier u)⁻¹ • (volume.prod GS.shapeMeasure) from
      crossCoordinate_map_product GS.positive_dimension u _ GS.shapeMeasure] at hq
  have hq' := hq.mono_left (Measure.absolutelyContinuous_smul
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr (radiusMultiplier_pos u))).ne')
  refine GS.isFundamentalDomain.image_of_equiv f.toEquiv hq' e.symm.toEquiv ?_
  intro g p
  change crossCoordinate GS.positive_dimension u (A 0 1 / A 1 1) (GS.crossAction (e.symm g) p) =
    GT.crossAction g.val (crossCoordinate GS.positive_dimension u (A 0 1 / A 1 1) p)
  have hp : (crossCoordinate GS.positive_dimension u (A 0 1 / A 1 1)
        (GS.crossAction (e.symm g) p),
        logRatio u / (KPCuspLogShape.dimension F : ℝ)) =
      (GT.crossAction g.val (crossCoordinate GS.positive_dimension u (A 0 1 / A 1 1) p),
        logRatio u / (KPCuspLogShape.dimension F : ℝ)) := by
    apply (KPCuspCharts.toArchHomeomorph F GS.positive_dimension).injective
    change KPCuspCharts.toArch F (_,_) = KPCuspCharts.toArch F (_,_)
    have ha (p' : KPCuspCharts.Cross F) :=
      crossCoordinate_action GS.positive_dimension A hA u hr p' 0
    simp only [zero_add] at ha
    rw [← ha, ← crossAction_toArch_height GT, ← crossAction_toArch_height GS, ← ha]
    have he : t * (e.symm g).val * t⁻¹ = g.val.val := by
      have hx := congrArg (fun x : H => x.val.val) (e.apply_symm_apply g)
      exact hx
    change t • ((e.symm g).val • _) = g.val.val • (t • _)
    rw [← he]
    simp only [mul_smul, inv_smul_smul]
  exact congrArg Prod.fst hp

private theorem crossTransition_section_measure_index
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {S T : Subgroup (KPCuspArithmetic.PGL2 F)}
    {DS : KPCuspCharts.ParabolicData F S} {DT : KPCuspCharts.ParabolicData F T}
    (GS : KPCuspCharts.ChartOutput F hF S DS) (GT : KPCuspCharts.ChartOutput F hF T DT)
    (A : Matrix.GeneralLinearGroup (Fin 2) F)
    (hA : (A : Matrix (Fin 2) (Fin 2) F) 1 0 = 0) (u : Fˣ)
    (hr : (A : Matrix (Fin 2) (Fin 2) F) 0 0 =
      (u : F) * (A : Matrix (Fin 2) (Fin 2) F) 1 1)
    (h : S.map (MulAut.conj (Matrix.ProjGenLinGroup.mk A)).toMonoidHom ≤ T)
    [((S.map (MulAut.conj (Matrix.ProjGenLinGroup.mk A)).toMonoidHom).subgroupOf T).FiniteIndex] :
    Measure.map (crossTransition GS GT A hA u hr h) GS.sectionMeasure =
      ENNReal.ofReal (radiusMultiplier u)⁻¹ •
        (((S.map (MulAut.conj (Matrix.ProjGenLinGroup.mk A)).toMonoidHom).subgroupOf T).index •
          GT.sectionMeasure) := by
  letI : Countable F := (Module.finBasis ℚ F).repr.injective.countable
  letI : Countable (Matrix (Fin 2) (Fin 2) F) := inferInstanceAs (Countable (Fin 2 → Fin 2 → F))
  letI : Countable (Matrix.GeneralLinearGroup (Fin 2) F) := Units.val_injective.countable
  letI : Countable (KPCuspArithmetic.PGL2 F) := Matrix.ProjGenLinGroup.mk_surjective.countable
  letI := KPCuspCharts.homeomorphAction GT.crossAction
  letI : MeasurableConstSMul T (KPCuspCharts.Cross F) :=
    ⟨fun g => (GT.crossAction g).continuous.measurable⟩
  letI : SMulInvariantMeasure T (KPCuspCharts.Cross F) (volume.prod GT.shapeMeasure) :=
    ⟨fun g E hE => by
      change (volume.prod GT.shapeMeasure) ((GT.crossAction g) ⁻¹' E) = _
      rw [← Measure.map_apply (GT.crossAction g).continuous.measurable hE, GT.measure_invariant]⟩
  rw [crossTransition_section_measure GS GT A hA u hr h, shapeMeasure_eq GS GT]
  congr 1
  rw [GT.sectionMeasure_formula]
  ext E hE
  have hm : Measurable (Quotient.mk (KPCuspCharts.crossRelation F T)) := measurable_quotient_mk''
  rw [Measure.smul_apply, Measure.map_apply hm hE, Measure.map_apply hm hE,
    Measure.restrict_apply (hm hE), Measure.restrict_apply (hm hE)]
  have hi := integral_index (volume.prod GT.shapeMeasure)
    ((S.map (MulAut.conj (Matrix.ProjGenLinGroup.mk A)).toMonoidHom).subgroupOf T)
    (inclusion_image_fd GS GT A hA u hr h) GT.isFundamentalDomain
    (((Quotient.mk (KPCuspCharts.crossRelation F T)) ⁻¹' E).indicator (fun _ => (1 : ℝ≥0∞)))
    (by
      classical
      intro g p
      have hq : Quotient.mk (KPCuspCharts.crossRelation F T) (GT.crossAction g p) =
          Quotient.mk (KPCuspCharts.crossRelation F T) p := by
        apply Quotient.sound
        apply MulAction.orbitRel_apply.mpr
        exact MulAction.mem_orbit_iff.mpr ⟨g, crossAction_toArch GT g p⟩
      change ((Quotient.mk (KPCuspCharts.crossRelation F T)) ⁻¹' E).indicator (fun _ => (1 : ℝ≥0∞))
        (GT.crossAction g p) = _
      unfold Set.indicator
      change (if Quotient.mk (KPCuspCharts.crossRelation F T) (GT.crossAction g p) ∈ E
        then 1 else 0) = (if Quotient.mk (KPCuspCharts.crossRelation F T) p ∈ E then 1 else 0)
      rw [hq])
  simpa only [lintegral_indicator (hm hE), setLIntegral_one,
    Measure.restrict_apply (hm hE), Set.inter_comm, nsmul_eq_mul] using hi

 theorem logLattice_refinement
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {S T : Subgroup (KPCuspArithmetic.PGL2 F)}
    {DS : KPCuspCharts.ParabolicData F S} {DT : KPCuspCharts.ParabolicData F T}
    (GS : KPCuspCharts.ChartOutput F hF S DS) (GT : KPCuspCharts.ChartOutput F hF T DT)
    (A : Matrix.GeneralLinearGroup (Fin 2) F)
    (hA : (A : Matrix (Fin 2) (Fin 2) F) 1 0 = 0) (u : Fˣ)
    (hr : (A : Matrix (Fin 2) (Fin 2) F) 0 0 =
      (u : F) * (A : Matrix (Fin 2) (Fin 2) F) 1 1)
    (h : S.map (MulAut.conj (Matrix.ProjGenLinGroup.mk A)).toMonoidHom ≤ T) :
    (KPCuspLogShape.logLattice F hF DS.E DS.integralUnits).toAddSubgroup ≤
      (KPCuspLogShape.logLattice F hF DT.E DT.integralUnits).toAddSubgroup := by
  rintro b ⟨v,rfl⟩
  let z : KPCuspCharts.Torus F DS.L := QuotientAddGroup.mk 0
  obtain ⟨x,hx⟩ := QuotientAddGroup.mk_surjective (GS.torusAction v.toMul z)
  have he := (GS.atlas.orbit_equivalence z (GS.torusAction v.toMul z) 0
    (KPCuspLogShape.logarithm F hF DS.E DS.integralUnits v)).mpr
      ⟨v.toMul,rfl,by simp⟩
  rw [← hx] at he
  have he' : (Quotient.mk (KPCuspCharts.crossRelation F S)
      (0, (0 : KPCuspCharts.Shape F))) =
      Quotient.mk _ (x, KPCuspLogShape.logarithm F hF DS.E DS.integralUnits v) := by
    simpa only [z, GS.atlas.lift_formula] using he
  have hp := congrArg (fun y => GT.atlas.projection (crossTransition GS GT A hA u hr h y)) he'
  change GT.atlas.projection (Quotient.mk _ (crossCoordinate GS.positive_dimension u (A 0 1 / A 1 1) (0,0))) =
    GT.atlas.projection (Quotient.mk _ (crossCoordinate GS.positive_dimension u (A 0 1 / A 1 1)
      (x, KPCuspLogShape.logarithm F hF DS.E DS.integralUnits v))) at hp
  rw [GT.atlas.projection_formula, GT.atlas.projection_formula] at hp
  change (QuotientAddGroup.mk ((0 : KPCuspCharts.Shape F) + shapeShift GS.positive_dimension u) :
      KPCuspCharts.Base F hF DT.E DT.integralUnits) =
    QuotientAddGroup.mk (KPCuspLogShape.logarithm F hF DS.E DS.integralUnits v + shapeShift GS.positive_dimension u) at hp
  simp only [zero_add, QuotientAddGroup.mk_add] at hp
  have hb : (QuotientAddGroup.mk (KPCuspLogShape.logarithm F hF DS.E DS.integralUnits v) :
      KPCuspCharts.Base F hF DT.E DT.integralUnits) = 0 := by
    exact add_right_cancel (show _ + QuotientAddGroup.mk (shapeShift GS.positive_dimension u) =
      0 + QuotientAddGroup.mk (shapeShift GS.positive_dimension u) from hp.symm.trans (zero_add _).symm)
  exact (QuotientAddGroup.eq_zero_iff _).mp hb

 def angularTransition
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {S T : Subgroup (KPCuspArithmetic.PGL2 F)}
    {DS : KPCuspCharts.ParabolicData F S} {DT : KPCuspCharts.ParabolicData F T}
    (GS : KPCuspCharts.ChartOutput F hF S DS) (GT : KPCuspCharts.ChartOutput F hF T DT)
    (A : Matrix.GeneralLinearGroup (Fin 2) F)
    (hA : (A : Matrix (Fin 2) (Fin 2) F) 1 0 = 0) (u : Fˣ)
    (hr : (A : Matrix (Fin 2) (Fin 2) F) 0 0 =
      (u : F) * (A : Matrix (Fin 2) (Fin 2) F) 1 1)
    (h : S.map (MulAut.conj (Matrix.ProjGenLinGroup.mk A)).toMonoidHom ≤ T) :
    KPCuspCharts.Base F hF DS.E DS.integralUnits → KPCuspCharts.Base F hF DT.E DT.integralUnits :=
  fun b => QuotientAddGroup.map _ _ (AddMonoidHom.id _)
    (logLattice_refinement GS GT A hA u hr h) b + QuotientAddGroup.mk (shapeShift GS.positive_dimension u)

private theorem angularTransition_continuous
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {S T : Subgroup (KPCuspArithmetic.PGL2 F)}
    {DS : KPCuspCharts.ParabolicData F S} {DT : KPCuspCharts.ParabolicData F T}
    (GS : KPCuspCharts.ChartOutput F hF S DS) (GT : KPCuspCharts.ChartOutput F hF T DT)
    (A : Matrix.GeneralLinearGroup (Fin 2) F)
    (hA : (A : Matrix (Fin 2) (Fin 2) F) 1 0 = 0) (u : Fˣ)
    (hr : (A : Matrix (Fin 2) (Fin 2) F) 0 0 =
      (u : F) * (A : Matrix (Fin 2) (Fin 2) F) 1 1)
    (h : S.map (MulAut.conj (Matrix.ProjGenLinGroup.mk A)).toMonoidHom ≤ T) :
    Continuous (angularTransition GS GT A hA u hr h) := by
  apply isQuotientMap_quotient_mk'.continuous_iff.mpr
  change Continuous (fun b : KPCuspCharts.Shape F =>
    (QuotientAddGroup.mk b : KPCuspCharts.Base F hF DT.E DT.integralUnits) +
      QuotientAddGroup.mk (shapeShift GS.positive_dimension u))
  have hc : Continuous (fun b : KPCuspCharts.Shape F =>
      (QuotientAddGroup.mk b : KPCuspCharts.Base F hF DT.E DT.integralUnits)) :=
    continuous_quotient_mk'
  exact hc.add continuous_const

open _root_.DedekindZetaZeroFree.KPMsFixedHaar.PinnedRadialCharts renaming actual_shape_translation → actual_shape_translation
open _root_.DedekindZetaZeroFree.KPMsFixedHaar.PinnedRadialCharts renaming actual_shape_translation_formula → actual_shape_translation_formula
open _root_.DedekindZetaZeroFree.KPMsFixedHaar.NormOneTransition renaming sectionMeasure_alt_domain → sectionMeasure_alt_domain

private theorem actual_shape_translation_measurable
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {S : Subgroup (KPCuspArithmetic.PGL2 F)} {D : KPCuspCharts.ParabolicData F S}
    (G : KPCuspCharts.ChartOutput F hF S D) (b : KPCuspCharts.Shape F) :
    Measurable (actual_shape_translation G b) := by
  apply measurable_from_quotient.mpr
  exact measurable_quotient_mk''.comp
    ((Homeomorph.prodCongr (Homeomorph.refl (KPCuspCharts.Horizontal F))
      (Homeomorph.addRight b)).continuous.measurable)

private theorem sectionMeasure_shape_translation
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {S : Subgroup (KPCuspArithmetic.PGL2 F)} {D : KPCuspCharts.ParabolicData F S}
    (G : KPCuspCharts.ChartOutput F hF S D) (b : KPCuspCharts.Shape F) :
    Measure.map (actual_shape_translation G b) G.sectionMeasure = G.sectionMeasure := by
  letI := G.haar_shapeMeasure
  letI : Countable F := (Module.finBasis ℚ F).repr.injective.countable
  letI : Countable (Matrix (Fin 2) (Fin 2) F) := inferInstanceAs (Countable (Fin 2 → Fin 2 → F))
  letI : Countable (Matrix.GeneralLinearGroup (Fin 2) F) := Units.val_injective.countable
  letI : Countable (KPCuspArithmetic.PGL2 F) := Matrix.ProjGenLinGroup.mk_surjective.countable
  letI := KPCuspCharts.homeomorphAction G.crossAction
  let e : KPCuspCharts.Cross F ≃ₜ KPCuspCharts.Cross F :=
    Homeomorph.prodCongr (Homeomorph.refl _) (Homeomorph.addRight b)
  have hmap : Measure.map e (volume.prod G.shapeMeasure) = volume.prod G.shapeMeasure := by
    change Measure.map (Prod.map (fun x : KPCuspCharts.Horizontal F => x)
      (fun y : KPCuspCharts.Shape F => y + b)) (volume.prod G.shapeMeasure) = _
    rw [← Measure.map_prod_map volume G.shapeMeasure (by fun_prop) (by fun_prop),
      map_add_right_eq_self]
    exact congrArg (fun μ : Measure (KPCuspCharts.Horizontal F) => μ.prod G.shapeMeasure)
      (Measure.map_id (μ := volume))
  have hfd : IsFundamentalDomain S (e '' G.fundamentalDomain)
      (volume.prod G.shapeMeasure) := by
    apply G.isFundamentalDomain.image_of_equiv e.toEquiv
      (MeasurePreserving.symm e.toMeasurableEquiv
        ⟨e.continuous.measurable, hmap⟩).quasiMeasurePreserving
      (MulEquiv.refl S).toEquiv
    intro g p
    obtain ⟨A,hA,hc⟩ := D.upper g.val g.property
    have hf := G.crossAction_formula g A hA hc
    change e (G.crossAction g p) = G.crossAction g (e p)
    rw [hf, G.crossAction_formula g A hA hc]
    apply Prod.ext
    · rfl
    · change p.2 + KPCuspLogShape.logarithm F hF D.E D.integralUnits
        (Additive.ofMul (D.ratio g)) + b =
        (p.2 + b) + KPCuspLogShape.logarithm F hF D.E D.integralUnits
        (Additive.ofMul (D.ratio g))
      abel
  rw [G.sectionMeasure_formula, Measure.map_map
    (actual_shape_translation_measurable G b) measurable_quotient_mk'']
  have hc : actual_shape_translation G b ∘ Quotient.mk (KPCuspCharts.crossRelation F S) =
      Quotient.mk (KPCuspCharts.crossRelation F S) ∘ e := by
    funext x
    exact actual_shape_translation_formula G b x
  rw [hc, ← Measure.map_map measurable_quotient_mk'' e.continuous.measurable]
  have he := e.measurableEmbedding.restrict_map (volume.prod G.shapeMeasure) (e '' G.fundamentalDomain)
  change (Measure.map e (volume.prod G.shapeMeasure)).restrict (e '' G.fundamentalDomain) =
    Measure.map e ((volume.prod G.shapeMeasure).restrict (e ⁻¹' (e '' G.fundamentalDomain))) at he
  rw [Set.preimage_image_eq G.fundamentalDomain e.injective, hmap] at he
  rw [he.symm]
  exact (sectionMeasure_alt_domain G _ hfd).trans G.sectionMeasure_formula

private theorem pinnedCrossTransition_section_measure_index
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {S T : Subgroup (KPCuspArithmetic.PGL2 F)}
    {DS : KPCuspCharts.ParabolicData F S} {DT : KPCuspCharts.ParabolicData F T}
    (GS : KPCuspCharts.ChartOutput F hF S DS) (GT : KPCuspCharts.ChartOutput F hF T DT)
    (w : NumberField.InfinitePlace F) (A : Matrix.GeneralLinearGroup (Fin 2) F)
    (hA : (A : Matrix (Fin 2) (Fin 2) F) 1 0 = 0) (u : Fˣ)
    (hr : (A : Matrix (Fin 2) (Fin 2) F) 0 0 =
      (u : F) * (A : Matrix (Fin 2) (Fin 2) F) 1 1)
    (h : S.map (MulAut.conj (Matrix.ProjGenLinGroup.mk A)).toMonoidHom ≤ T)
    [((S.map (MulAut.conj (Matrix.ProjGenLinGroup.mk A)).toMonoidHom).subgroupOf T).FiniteIndex] :
    Measure.map (pinnedCrossTransition GS GT w A hA u hr h) GS.sectionMeasure =
      ENNReal.ofReal (radiusMultiplier u)⁻¹ •
        (((S.map (MulAut.conj (Matrix.ProjGenLinGroup.mk A)).toMonoidHom).subgroupOf T).index •
          GT.sectionMeasure) := by
  rw [pinnedCrossTransition, ← Measure.map_map
    (actual_shape_translation_measurable GT _)
    (by
      apply measurable_from_quotient.mpr
      exact measurable_quotient_mk''.comp
        (crossCoordinateHomeomorph GS.positive_dimension u _).continuous.measurable),
    crossTransition_section_measure_index GS GT A hA u hr h,
    Measure.map_smul _ (actual_shape_translation_measurable GT _).aemeasurable,
    Measure.map_smul _ (actual_shape_translation_measurable GT _).aemeasurable,
    sectionMeasure_shape_translation]

namespace Globalization
open WeightedSectionGlobalization
open _root_.DedekindZetaZeroFree.KPMsFixedHaar.WeightedSectionGlobalization renaming transition_properties → transition_properties
open _root_.DedekindZetaZeroFree.KPMsFixedHaar.WeightedSectionGlobalization renaming regroup_smul → regroup_smul
open _root_.DedekindZetaZeroFree.KPMsFixedHaar.ActualCuspLabelPort renaming actual_label_transition → actual_label_transition
open _root_.DedekindZetaZeroFree.KPMsFixedHaar.PinnedRadialCharts renaming pinned_cusp_chart → pinned_cusp_chart
open _root_.DedekindZetaZeroFree.KPMsFixedHaar.PinnedRadialCharts renaming pinned_cusp_chart_formula → pinned_cusp_chart_formula
open _root_.DedekindZetaZeroFree.KPMsFixedHaar renaming weighted_section_measure → weighted_section_measure
open _root_.DedekindZetaZeroFree.KPMsFixedHaar renaming cross_section_inclusion_measurable → cross_section_inclusion_measurable
open _root_.DedekindZetaZeroFree.KPMsFixedHaar renaming angular_measurable → angular_measurable
open _root_.DedekindZetaZeroFree.KPCuspArithmetic renaming fixes_infinity_upper → fixes_infinity_upper

variable {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
  {hF : NumberField.InfinitePlace.nrRealPlaces F = 0} {V U : Level F ζ hζ}
  {AV : KPFiniteCuspAtlas.Atlas F ζ hζ hF V} {AU : KPFiniteCuspAtlas.Atlas F ζ hζ hF U}

 structure UpperMatrix (M : ComponentMatching AV AU) (j : CuspIndex AV) where
  matrix : Matrix.GeneralLinearGroup (Fin 2) F
  ratio : Fˣ
  upper : (matrix : Matrix (Fin 2) (Fin 2) F) 1 0 = 0
  ratio_formula : (matrix : Matrix (Fin 2) (Fin 2) F) 0 0 =
    (ratio : F) * (matrix : Matrix (Fin 2) (Fin 2) F) 1 1
  projective_formula : Matrix.ProjGenLinGroup.mk matrix = transition M j

 theorem exists_upperMatrix
    (h : V.toOpenSubgroup.toSubgroup ≤ U.toOpenSubgroup.toSubgroup)
    (M : ComponentMatching AV AU) (j : CuspIndex AV) : Nonempty (UpperMatrix M j) := by
  have ht := (actual_label_transition h AV AU M.component M.rational
    M.central M.level M.formula j).1
  obtain ⟨A,hA,hup⟩ := fixes_infinity_upper F (transition M j) ht
  have hn : A 0 0 ≠ 0 ∧ A 1 1 ≠ 0 := by
    constructor <;> intro hz <;>
      exact A.det_ne_zero (by simp [Matrix.det_fin_two, hup, hz])
  let u : Fˣ := Units.mk0 (A 0 0 / A 1 1) (div_ne_zero hn.1 hn.2)
  refine ⟨⟨A,u,hup,?_,hA⟩⟩
  exact (div_mul_cancel₀ _ hn.2).symm

 def upperMatrix
    (h : V.toOpenSubgroup.toSubgroup ≤ U.toOpenSubgroup.toSubgroup)
    (M : ComponentMatching AV AU) (j : CuspIndex AV) : UpperMatrix M j :=
  Classical.choice (exists_upperMatrix h M j)

 abbrev cuspGroup (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF V) (j : CuspIndex A) :=
  KPCuspArithmetic.conjugatedStabilizer F
    (KPCuspGenuineMonodromy.Component F ζ hζ V (A.representative j.1))
    ((A.cuspAtlas j.1).cusp j.2) ((A.cuspAtlas j.1).representative j.2)

 theorem matrix_inclusion
    (h : V.toOpenSubgroup.toSubgroup ≤ U.toOpenSubgroup.toSubgroup)
    (M : ComponentMatching AV AU) (j : CuspIndex AV) (N : UpperMatrix M j) :
    (cuspGroup AV j).map (MulAut.conj (Matrix.ProjGenLinGroup.mk N.matrix)).toMonoidHom ≤
      (cuspGroup AU (cuspLabel M j)) := by
  rw [N.projective_formula]
  exact (transition_properties h M j).1

 def crossMap
    (h : V.toOpenSubgroup.toSubgroup ≤ U.toOpenSubgroup.toSubgroup)
    (M : ComponentMatching AV AU) (w : NumberField.InfinitePlace F) :
    CrossSection AV → CrossSection AU := fun x =>
  let N := upperMatrix h M x.1
  ⟨cuspLabel M x.1, pinnedCrossTransition (Geometry AV x.1) (Geometry AU (cuspLabel M x.1))
    w N.matrix N.upper N.ratio N.ratio_formula (matrix_inclusion h M x.1 N) x.2⟩

private theorem crossMap_continuous
    (h : V.toOpenSubgroup.toSubgroup ≤ U.toOpenSubgroup.toSubgroup)
    (M : ComponentMatching AV AU) (w : NumberField.InfinitePlace F) :
    Continuous (crossMap h M w) := by
  apply continuous_sigma
  intro j
  exact (continuous_sigmaMk (i := cuspLabel M j)).comp
    (pinnedCrossTransition_continuous (Geometry AV j) (Geometry AU (cuspLabel M j)) w
      (upperMatrix h M j).matrix (upperMatrix h M j).upper (upperMatrix h M j).ratio
      (upperMatrix h M j).ratio_formula (matrix_inclusion h M j _))

 def scale
    (h : V.toOpenSubgroup.toSubgroup ≤ U.toOpenSubgroup.toSubgroup)
    (M : ComponentMatching AV AU) (j : CuspIndex AV) : ℝ :=
  radiusMultiplier (upperMatrix h M j).ratio

 theorem scale_pos
    (h : V.toOpenSubgroup.toSubgroup ≤ U.toOpenSubgroup.toSubgroup)
    (M : ComponentMatching AV AU) (j : CuspIndex AV) : 0 < scale h M j :=
  radiusMultiplier_pos _

private theorem crossMap_section_index
    (h : V.toOpenSubgroup.toSubgroup ≤ U.toOpenSubgroup.toSubgroup)
    (M : ComponentMatching AV AU) (w : NumberField.InfinitePlace F) (j : CuspIndex AV) :
    Measure.map (fun x => crossMap h M w (⟨j,x⟩ : CrossSection AV)) (Geometry AV j).sectionMeasure =
      (ENNReal.ofReal (scale h M j))⁻¹ • ((degree M j : ℝ≥0∞) • Measure.map
        (fun x => (⟨cuspLabel M j,x⟩ : CrossSection AU)) (Geometry AU (cuspLabel M j)).sectionMeasure) := by
  let N := upperMatrix h M j
  have hidx := (transition_properties h M j).2
  rw [← N.projective_formula] at hidx
  letI := hidx
  have he := pinnedCrossTransition_section_measure_index (Geometry AV j)
    (Geometry AU (cuspLabel M j)) w N.matrix N.upper N.ratio N.ratio_formula
    (matrix_inclusion h M j N)
  have hdeg : (((cuspGroup AV j).map (MulAut.conj
      (Matrix.ProjGenLinGroup.mk N.matrix)).toMonoidHom).subgroupOf
        (cuspGroup AU (cuspLabel M j))).index = degree M j := by
    rw [N.projective_formula]
    rfl
  rw [hdeg, ENNReal.ofReal_inv_of_pos (radiusMultiplier_pos N.ratio)] at he
  have hm : Measurable (pinnedCrossTransition (Geometry AV j) (Geometry AU (cuspLabel M j))
      w N.matrix N.upper N.ratio N.ratio_formula (matrix_inclusion h M j N)) := by
    apply measurable_from_quotient.mpr
    have hp : pinnedCrossTransition (Geometry AV j) (Geometry AU (cuspLabel M j))
      w N.matrix N.upper N.ratio N.ratio_formula (matrix_inclusion h M j N) ∘
      Quotient.mk (KPCuspCharts.crossRelation F (cuspGroup AV j)) =
        Quotient.mk (KPCuspCharts.crossRelation F (cuspGroup AU (cuspLabel M j))) ∘
          pinnedCrossCoordinate hF (Geometry AV j).positive_dimension w N.ratio
            (N.matrix 0 1 / N.matrix 1 1) := by
      funext p
      exact pinnedCrossTransition_formula _ _ _ _ _ _ _ _ _
    rw [hp]
    apply measurable_quotient_mk''.comp
    unfold pinnedCrossCoordinate crossCoordinate
    fun_prop
  change Measure.map ((fun x => (⟨cuspLabel M j,x⟩ : CrossSection AU)) ∘
    pinnedCrossTransition (Geometry AV j) (Geometry AU (cuspLabel M j)) w N.matrix
      N.upper N.ratio N.ratio_formula (matrix_inclusion h M j N)) _ = _
  rw [← Measure.map_map (cross_section_inclusion_measurable AU (cuspLabel M j)) hm, he,
    Measure.map_smul _ (cross_section_inclusion_measurable AU (cuspLabel M j)).aemeasurable,
    Measure.map_smul _ (cross_section_inclusion_measurable AU (cuspLabel M j)).aemeasurable]
  ext E hE
  simp only [Measure.smul_apply, smul_eq_mul, nsmul_eq_mul]
  rfl

 def scaledSectionMeasure
    (h : V.toOpenSubgroup.toSubgroup ≤ U.toOpenSubgroup.toSubgroup)
    (M : ComponentMatching AV AU) (wV : Fin AV.componentCount → ℝ≥0∞) :
    Measure (CrossSection AV) :=
  ∑ j : CuspIndex AV,
    (ENNReal.ofReal (scale h M j) * wV j.1 /
      ENNReal.ofReal (2 * (KPCuspLogShape.dimension F : ℝ))) •
      Measure.map (fun x => (⟨j,x⟩ : CrossSection AV)) (Geometry AV j).sectionMeasure

private theorem crossMap_scaled_section
    (h : V.toOpenSubgroup.toSubgroup ≤ U.toOpenSubgroup.toSubgroup)
    (M : ComponentMatching AV AU) (w : NumberField.InfinitePlace F)
    (wV : Fin AV.componentCount → ℝ≥0∞) (wU : Fin AU.componentCount → ℝ≥0∞)
    (hbalance : ∀ k : CuspIndex AU, (∑ j : CuspIndex AV, if cuspLabel M j = k then
      wV j.1 * (degree M j : ℝ≥0∞) else 0) = wU k.1) :
    Measure.map (crossMap h M w) (scaledSectionMeasure h M wV) =
      weighted_section_measure AU wU := by
  have hc := (crossMap_continuous h M w).measurable
  unfold scaledSectionMeasure weighted_section_measure
  rw [Measure.map_finset_sum hc.aemeasurable]
  have he : (∑ j : CuspIndex AV, Measure.map (crossMap h M w)
      ((ENNReal.ofReal (scale h M j) * wV j.1 /
        ENNReal.ofReal (2 * (KPCuspLogShape.dimension F : ℝ))) •
        Measure.map (fun x => (⟨j,x⟩ : CrossSection AV)) (Geometry AV j).sectionMeasure)) =
      ∑ j : CuspIndex AV,
        (wV j.1 * (degree M j : ℝ≥0∞) /
          ENNReal.ofReal (2 * (KPCuspLogShape.dimension F : ℝ))) •
          Measure.map (fun x => (⟨cuspLabel M j,x⟩ : CrossSection AU))
            (Geometry AU (cuspLabel M j)).sectionMeasure := by
    apply Finset.sum_congr rfl
    intro j _
    rw [Measure.map_smul _ hc.aemeasurable,
      Measure.map_map hc (cross_section_inclusion_measurable AV j)]
    dsimp only [Function.comp_def]
    rw [crossMap_section_index, smul_smul, smul_smul]
    congr 1
    simp only [div_eq_mul_inv]
    have hcancel : ENNReal.ofReal (scale h M j) * (ENNReal.ofReal (scale h M j))⁻¹ = 1 :=
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (scale_pos h M j)).ne' ENNReal.ofReal_ne_top
    calc
      _ = (ENNReal.ofReal (scale h M j) * (ENNReal.ofReal (scale h M j))⁻¹) *
        (wV j.1 * (degree M j : ℝ≥0∞) *
          (ENNReal.ofReal (2 * (KPCuspLogShape.dimension F : ℝ)))⁻¹) := by ring
      _ = _ := by rw [hcancel, one_mul]
  rw [he, regroup_smul (cuspLabel M)
    (fun j => wV j.1 * (degree M j : ℝ≥0∞) /
      ENNReal.ofReal (2 * (KPCuspLogShape.dimension F : ℝ)))
    (fun k => Measure.map (fun x => (⟨k,x⟩ : CrossSection AU))
      (Geometry AU k).sectionMeasure)]
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  rw [← hbalance k, ENNReal.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> simp

 def angularMap
    (h : V.toOpenSubgroup.toSubgroup ≤ U.toOpenSubgroup.toSubgroup)
    (M : ComponentMatching AV AU) (w : NumberField.InfinitePlace F) : Omega AV → Omega AU := fun ω =>
  let N := upperMatrix h M ω.1
  ⟨cuspLabel M ω.1,
    angularTransition (Geometry AV ω.1) (Geometry AU (cuspLabel M ω.1))
      N.matrix N.upper N.ratio N.ratio_formula (matrix_inclusion h M ω.1 N) ω.2 -
      QuotientAddGroup.mk (sectionShape F hF w ⟨scale h M ω.1,scale_pos h M ω.1⟩)⟩

private theorem angularMap_continuous
    (h : V.toOpenSubgroup.toSubgroup ≤ U.toOpenSubgroup.toSubgroup)
    (M : ComponentMatching AV AU) (w : NumberField.InfinitePlace F) :
    Continuous (angularMap h M w) := by
  apply continuous_sigma
  intro j
  have hc := (angularTransition_continuous (Geometry AV j) (Geometry AU (cuspLabel M j))
    (upperMatrix h M j).matrix (upperMatrix h M j).upper (upperMatrix h M j).ratio
    (upperMatrix h M j).ratio_formula (matrix_inclusion h M j _)).sub
      (continuous_const (y := (QuotientAddGroup.mk (sectionShape F hF w
        ⟨scale h M j,scale_pos h M j⟩) : KPCuspCharts.Base F hF
          (Parabolic AU (cuspLabel M j)).E (Parabolic AU (cuspLabel M j)).integralUnits)))
  exact (continuous_sigmaMk (i := cuspLabel M j)).comp hc

private theorem projection_commutes
    (h : V.toOpenSubgroup.toSubgroup ≤ U.toOpenSubgroup.toSubgroup)
    (M : ComponentMatching AV AU) (w : NumberField.InfinitePlace F) (x : CrossSection AV) :
    angularProjection AU (crossMap h M w x) = angularMap h M w (angularProjection AV x) := by
  rcases x with ⟨j,x⟩
  induction x using Quotient.inductionOn with
  | h p =>
    apply congrArg (Sigma.mk (cuspLabel M j))
    change (Geometry AU (cuspLabel M j)).atlas.projection
      (pinnedCrossTransition (Geometry AV j) (Geometry AU (cuspLabel M j)) w
        (upperMatrix h M j).matrix (upperMatrix h M j).upper (upperMatrix h M j).ratio
        (upperMatrix h M j).ratio_formula (matrix_inclusion h M j _) (Quotient.mk _ p)) = _
    dsimp only [angularProjection, Sigma.fst, Sigma.snd]
    rw [pinnedCrossTransition_formula, (Geometry AU (cuspLabel M j)).atlas.projection_formula,
      (Geometry AV j).atlas.projection_formula]
    let B := KPCuspCharts.Base F hF (Parabolic AU (cuspLabel M j)).E
      (Parabolic AU (cuspLabel M j)).integralUnits
    let s := shapeShift (Geometry AV j).positive_dimension (upperMatrix h M j).ratio
    let z := sectionShape F hF w ⟨scale h M j,scale_pos h M j⟩
    change (QuotientAddGroup.mk ((p.2 + s) - z) : B) =
      ((QuotientAddGroup.mk p.2 : B) + (QuotientAddGroup.mk s : B)) -
        (QuotientAddGroup.mk z : B)
    rw [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_add]

private theorem chart_commutes
    (P : SphericalTransport F ζ hζ)
    (h : V.toOpenSubgroup.toSubgroup ≤ U.toOpenSubgroup.toSubgroup)
    (M : ComponentMatching AV AU) (w : NumberField.InfinitePlace F)
    (YV YU : ℝ) (hV : 0 < YV) (hU : 0 < YU) (x : CrossSection AV)
    (r : Set.Ioi YV) (hr : YU < scale h M x.1 * r.val) :
    P.forget V U h (pinned_cusp_chart AV w YV hV (x,r)) =
      pinned_cusp_chart AU w YU hU
        (crossMap h M w x,⟨scale h M x.1 * r.val,hr⟩) := by
  exact actual_shifted_pinned_chart_commutes P h AV AU x.1 (cuspLabel M x.1)
    (M.rational x.1.1) (correction M x.1) (M.central x.1.1) (M.level x.1.1)
    (M.formula x.1.1) (upperMatrix h M x.1).matrix (upperMatrix h M x.1).projective_formula
    (upperMatrix h M x.1).upper (upperMatrix h M x.1).ratio
    (upperMatrix h M x.1).ratio_formula (matrix_inclusion h M x.1 _) w YV YU hV hU x.2 r hr

private theorem scale_cross_measurable
    (h : V.toOpenSubgroup.toSubgroup ≤ U.toOpenSubgroup.toSubgroup)
    (M : ComponentMatching AV AU) : Measurable (fun x : CrossSection AV => ENNReal.ofReal (scale h M x.1)) := by
  have hc : Continuous (fun x : CrossSection AV => ENNReal.ofReal (scale h M x.1)) := by
    apply continuous_sigma
    intro j
    exact (continuous_const (y := ENNReal.ofReal (scale h M j)) :
      Continuous (fun _ : KPCuspCharts.CrossQuotient F (cuspGroup AV j) =>
        ENNReal.ofReal (scale h M j)))
  exact hc.measurable

private theorem scale_angular_measurable
    (h : V.toOpenSubgroup.toSubgroup ≤ U.toOpenSubgroup.toSubgroup)
    (M : ComponentMatching AV AU) : Measurable (fun ω : Omega AV => ENNReal.ofReal (scale h M ω.1)) := by
  have hc : Continuous (fun ω : Omega AV => ENNReal.ofReal (scale h M ω.1)) := by
    apply continuous_sigma
    intro j
    exact (continuous_const (y := ENNReal.ofReal (scale h M j)) :
      Continuous (fun _ : KPCuspCharts.Base F hF (Parabolic AV j).E
        (Parabolic AV j).integralUnits => ENNReal.ofReal (scale h M j)))
  exact hc.measurable

private theorem scaledSectionMeasure_eq_density
    (h : V.toOpenSubgroup.toSubgroup ≤ U.toOpenSubgroup.toSubgroup)
    (M : ComponentMatching AV AU) (wV : Fin AV.componentCount → ℝ≥0∞) :
    scaledSectionMeasure h M wV = (weighted_section_measure AV wV).withDensity
      (fun x => ENNReal.ofReal (scale h M x.1)) := by
  ext E hE
  rw [withDensity_apply _ hE]
  rw [← lintegral_indicator hE]
  simp only [scaledSectionMeasure, weighted_section_measure, Measure.finsetSum_apply,
    Measure.smul_apply, smul_eq_mul, lintegral_finsetSum_measure, lintegral_smul_measure]
  apply Finset.sum_congr rfl
  intro j _
  rw [lintegral_map (by exact (scale_cross_measurable h M).indicator hE)
    (cross_section_inclusion_measurable AV j)]
  have hi : (fun x => E.indicator (fun x => ENNReal.ofReal (scale h M x.1))
      (⟨j,x⟩ : CrossSection AV)) =
    (fun x => ENNReal.ofReal (scale h M j) *
      (((fun x => (⟨j,x⟩ : CrossSection AV)) ⁻¹' E).indicator (fun _ => 1)) x) := by
    funext x
    by_cases hx : (⟨j,x⟩ : CrossSection AV) ∈ E <;> simp [hx]
  rw [hi, lintegral_const_mul _ (by
    exact (measurable_const (a := (1 : ℝ≥0∞))).indicator
      ((cross_section_inclusion_measurable AV j) hE)), lintegral_indicator
      ((cross_section_inclusion_measurable AV j) hE), setLIntegral_one,
    Measure.map_apply (cross_section_inclusion_measurable AV j) hE]
  simp only [div_eq_mul_inv]
  ring

open _root_.DedekindZetaZeroFree.KPMsFixedHaar.AllLevelMeasureTransport renaming beta_eq_marginal → beta_eq_marginal
open _root_.DedekindZetaZeroFree.KPMsFixedHaar renaming weighted_angular_measure → weighted_angular_measure

private theorem scaledAngular_eq_marginal
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : SphericalTransport F ζ hζ)
    (h : V.toOpenSubgroup.toSubgroup ≤ U.toOpenSubgroup.toSubgroup)
    (M : ComponentMatching AV AU) (DV : GeometricDisintegration AV R P) :
    Measure.map (angularProjection AV) (scaledSectionMeasure h M DV.componentWeight) =
      DV.beta.withDensity (fun ω => ENNReal.ofReal (scale h M ω.1)) := by
  rw [scaledSectionMeasure_eq_density, ← beta_eq_marginal AV DV]
  unfold weighted_angular_measure
  ext E hE
  rw [Measure.map_apply (angular_measurable AV) hE, withDensity_apply _ ((angular_measurable AV) hE),
    withDensity_apply _ hE]
  rw [← lintegral_indicator hE, lintegral_map
    ((scale_angular_measurable h M).indicator hE) (angular_measurable AV)]
  rw [← lintegral_indicator ((angular_measurable AV) hE)]
  apply lintegral_congr
  intro x
  by_cases hx : angularProjection AV x ∈ E
  · rw [Set.indicator_of_mem (show x ∈ angularProjection AV ⁻¹' E from hx),
      Set.indicator_of_mem hx]
    rfl
  · rw [Set.indicator_of_notMem (show x ∉ angularProjection AV ⁻¹' E from hx),
      Set.indicator_of_notMem hx]

private theorem angularMap_scaled_beta
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : SphericalTransport F ζ hζ)
    (h : V.toOpenSubgroup.toSubgroup ≤ U.toOpenSubgroup.toSubgroup)
    (M : ComponentMatching AV AU) (w : NumberField.InfinitePlace F)
    (DV : GeometricDisintegration AV R P) (DU : GeometricDisintegration AU R P)
    (hbalance : ∀ k : CuspIndex AU, (∑ j : CuspIndex AV, if cuspLabel M j = k then
      DV.componentWeight j.1 * (degree M j : ℝ≥0∞) else 0) = DU.componentWeight k.1) :
    Measure.map (angularMap h M w)
      (DV.beta.withDensity (fun ω => ENNReal.ofReal (scale h M ω.1))) = DU.beta := by
  rw [← scaledAngular_eq_marginal R P h M DV,
    Measure.map_map (angularMap_continuous h M w).measurable (angular_measurable AV)]
  have hc : angularMap h M w ∘ angularProjection AV = angularProjection AU ∘ crossMap h M w := by
    funext x
    exact (projection_commutes h M w x).symm
  rw [hc, ← Measure.map_map (angular_measurable AU) (crossMap_continuous h M w).measurable,
    crossMap_scaled_section h M w _ _ hbalance]
  exact beta_eq_marginal AU DU

open _root_.DedekindZetaZeroFree.KPMsFixedHaar.AllLevelMeasureTransport renaming section_lintegral → section_lintegral
open _root_.DedekindZetaZeroFree.KPMsFixedHaar renaming probability_map → probability_map
open _root_.DedekindZetaZeroFree.KPMsFixedHaar renaming kernel_angular_lintegral → kernel_angular_lintegral

private theorem fiber_label_ae
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : SphericalTransport F ζ hζ) (DV : GeometricDisintegration AV R P) (ω : Omega AV) :
    ∀ᵐ x ∂DV.unipotent ω, x.1 = ω.1 := by
  letI := DV.probability_unipotent ω
  have hm : Measurable (fun z : Omega AV => if z.1 = ω.1 then (1 : ℝ≥0∞) else 0) := by
    have hc : Continuous (fun z : Omega AV => if z.1 = ω.1 then (1 : ℝ≥0∞) else 0) := by
      apply continuous_sigma
      intro j
      exact (continuous_const (y := if j = ω.1 then (1 : ℝ≥0∞) else 0) :
        Continuous (fun _ : KPCuspCharts.Base F hF (Parabolic AV j).E
          (Parabolic AV j).integralUnits => if j = ω.1 then (1 : ℝ≥0∞) else 0))
    exact hc.measurable
  have hmc := hm.comp (angular_measurable AV)
  have hs : MeasurableSet {x : CrossSection AV | x.1 = ω.1} := by
    have hp := hmc (measurableSet_singleton (1 : ℝ≥0∞))
    convert hp using 1
    ext x
    by_cases hx : x.1 = ω.1 <;> simp [angularProjection, hx]
  have he := kernel_angular_lintegral AV DV.toFiberKernel ω
    (fun z => if z.1 = ω.1 then (1 : ℝ≥0∞) else 0) hm
  have hfun : (fun x : CrossSection AV =>
      if (angularProjection AV x).1 = ω.1 then (1 : ℝ≥0∞) else 0) =
    {x : CrossSection AV | x.1 = ω.1}.indicator (fun _ => (1 : ℝ≥0∞)) := by
    funext x
    by_cases hx : x.1 = ω.1
    · rw [Set.indicator_of_mem (show x ∈ {x : CrossSection AV | x.1 = ω.1} from hx)]
      simp only [angularProjection, hx, if_true]
    · rw [Set.indicator_of_notMem (show x ∉ {x : CrossSection AV | x.1 = ω.1} from hx)]
      simp only [angularProjection, hx, if_false]
  change (∫⁻ x, (if (angularProjection AV x).1 = ω.1 then (1 : ℝ≥0∞) else 0)
    ∂DV.unipotent ω) = _ at he
  rw [hfun, lintegral_indicator hs, setLIntegral_one] at he
  have hprob : (DV.unipotent ω) {x : CrossSection AV | x.1 = ω.1} = 1 := by
    simpa using he
  exact (mem_ae_iff_prob_eq_one hs).mpr hprob

private theorem kernel_scaled_section
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : SphericalTransport F ζ hζ)
    (h : V.toOpenSubgroup.toSubgroup ≤ U.toOpenSubgroup.toSubgroup)
    (M : ComponentMatching AV AU) (DV : GeometricDisintegration AV R P)
    (f : CrossSection AV → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f x ∂scaledSectionMeasure h M DV.componentWeight) =
      ∫⁻ ω, ENNReal.ofReal (scale h M ω.1) * ∫⁻ x, f x ∂DV.unipotent ω ∂DV.beta := by
  rw [scaledSectionMeasure_eq_density,
    lintegral_withDensity_eq_lintegral_mul _ (scale_cross_measurable h M) hf]
  rw [section_lintegral AV DV _ ((scale_cross_measurable h M).mul hf)]
  apply lintegral_congr
  intro ω
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  filter_upwards [fiber_label_ae R P DV ω] with x hx
  dsimp only [Pi.mul_apply]
  rw [hx]

private theorem induced_kernel
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : SphericalTransport F ζ hζ)
    (h : V.toOpenSubgroup.toSubgroup ≤ U.toOpenSubgroup.toSubgroup)
    (M : ComponentMatching AV AU) (w : NumberField.InfinitePlace F)
    (DV : GeometricDisintegration AV R P) (DU : GeometricDisintegration AU R P)
    (hbalance : ∀ k : CuspIndex AU, (∑ j : CuspIndex AV, if cuspLabel M j = k then
      DV.componentWeight j.1 * (degree M j : ℝ≥0∞) else 0) = DU.componentWeight k.1)
    (f : CrossSection AU → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ ω, ENNReal.ofReal (scale h M ω.1) *
      ∫⁻ x, f (crossMap h M w x) ∂DV.unipotent ω ∂DV.beta) =
      ∫⁻ ω, ∫⁻ x, f x ∂DU.unipotent ω ∂DU.beta := by
  have hf' : Measurable (fun x : CrossSection AV => f (crossMap h M w x)) :=
    hf.comp (crossMap_continuous h M w).measurable
  have hk := kernel_scaled_section R P h M DV (fun x => f (crossMap h M w x)) hf'
  rw [← hk,
    ← section_lintegral AU DU, ← crossMap_scaled_section h M w _ _ hbalance,
    lintegral_map hf (crossMap_continuous h M w).measurable]
  exact hf

private theorem induced_probability
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : SphericalTransport F ζ hζ)
    (h : V.toOpenSubgroup.toSubgroup ≤ U.toOpenSubgroup.toSubgroup)
    (M : ComponentMatching AV AU) (w : NumberField.InfinitePlace F)
    (DV : GeometricDisintegration AV R P) (DU : GeometricDisintegration AU R P)
    (hbalance : ∀ k : CuspIndex AU, (∑ j : CuspIndex AV, if cuspLabel M j = k then
      DV.componentWeight j.1 * (degree M j : ℝ≥0∞) else 0) = DU.componentWeight k.1) :
    Measure.map (angularMap h M w)
      (probability AV (DV.beta.withDensity (fun ω => ENNReal.ofReal (scale h M ω.1)))) =
      probability AU DU.beta := by
  exact probability_map AV AU _ _ _ (angularMap_continuous h M w).measurable
    (angularMap_scaled_beta R P h M w DV DU hbalance)

private theorem coefficient
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : SphericalTransport F ζ hζ)
    (h : V.toOpenSubgroup.toSubgroup ≤ U.toOpenSubgroup.toSubgroup)
    (M : ComponentMatching AV AU) (w : NumberField.InfinitePlace F)
    (DV : GeometricDisintegration AV R P) (DU : GeometricDisintegration AU R P)
    (hbalance : ∀ k : CuspIndex AU, (∑ j : CuspIndex AV, if cuspLabel M j = k then
      DV.componentWeight j.1 * (degree M j : ℝ≥0∞) else 0) = DU.componentWeight k.1) :
    kappa AU R P DU =
      ((DV.beta.withDensity (fun ω => ENNReal.ofReal (scale h M ω.1))) Set.univ).toReal := by
  have he := angularMap_scaled_beta R P h M w DV DU hbalance
  have hm : (DV.beta.withDensity (fun ω => ENNReal.ofReal (scale h M ω.1))) Set.univ = DU.beta Set.univ := by
    rw [← he, Measure.map_apply (angularMap_continuous h M w).measurable
      MeasurableSet.univ, Set.preimage_univ]
  exact congrArg ENNReal.toReal hm.symm

private theorem geometric_chart_eq_pinned
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : SphericalTransport F ζ hζ) (DV : GeometricDisintegration AV R P)
    (Y : ℝ) (hY : AdmissibleCutoff AV Y) (x : CrossSection AV) (r : Set.Ioi Y) :
    DV.chart Y hY (x,r) = pinned_cusp_chart AV DV.radial.slot Y hY.1 (x,r) := by
  rcases x with ⟨j,x⟩
  induction x using Quotient.inductionOn with
  | h p =>
    rw [DV.chart_formula Y hY j p r]
    exact (pinned_cusp_chart_formula AV DV.radial.slot Y hY.1 j p r).symm

private theorem actual_chart_commutes
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : SphericalTransport F ζ hζ)
    (h : V.toOpenSubgroup.toSubgroup ≤ U.toOpenSubgroup.toSubgroup)
    (M : ComponentMatching AV AU)
    (DV : GeometricDisintegration AV R P) (DU : GeometricDisintegration AU R P)
    (hslot : DV.radial.slot = DU.radial.slot)
    (YV YU : ℝ) (hV : AdmissibleCutoff AV YV) (hU : AdmissibleCutoff AU YU)
    (x : CrossSection AV) (r : Set.Ioi YV) (hr : YU < scale h M x.1 * r.val) :
    P.forget V U h (DV.chart YV hV (x,r)) =
      DU.chart YU hU (crossMap h M DV.radial.slot x,⟨scale h M x.1 * r.val,hr⟩) := by
  rw [geometric_chart_eq_pinned R P DV, geometric_chart_eq_pinned R P DU, ← hslot]
  exact chart_commutes P h M DV.radial.slot YV YU hV.1 hU.1 x r hr

 theorem exists_actual_compatibility_laws
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : SphericalTransport F ζ hζ)
    (h : V.toOpenSubgroup.toSubgroup ≤ U.toOpenSubgroup.toSubgroup)
    (DV : GeometricDisintegration AV R P) (DU : GeometricDisintegration AU R P)
    (hslot : DV.radial.slot = DU.radial.slot) :
    ∃ (l : CuspIndex AV → CuspIndex AU) (rho : CuspIndex AV → Radius)
      (c : CrossSection AV → CrossSection AU) (a : Omega AV → Omega AU),
      Measurable c ∧ Measurable a ∧
      (∀ x, (c x).1 = l x.1) ∧ (∀ ω, (a ω).1 = l ω.1) ∧
      (∀ x, angularProjection AU (c x) = a (angularProjection AV x)) ∧
      (Measure.map a (DV.beta.withDensity (fun ω => ENNReal.ofReal (rho ω.1).val)) = DU.beta) ∧
      (Measure.map a (probability AV (DV.beta.withDensity
        (fun ω => ENNReal.ofReal (rho ω.1).val))) = probability AU DU.beta) ∧
      (kappa AU R P DU = ((DV.beta.withDensity
        (fun ω => ENNReal.ofReal (rho ω.1).val)) Set.univ).toReal) ∧
      (∀ f : CrossSection AU → ℝ≥0∞, Measurable f →
        (∫⁻ ω, ENNReal.ofReal (rho ω.1).val * ∫⁻ x, f (c x) ∂DV.unipotent ω ∂DV.beta) =
          ∫⁻ ω, ∫⁻ x, f x ∂DU.unipotent ω ∂DU.beta) ∧
      (∀ YV YU (hV : AdmissibleCutoff AV YV) (hU : AdmissibleCutoff AU YU)
        (x : CrossSection AV) (r : Set.Ioi YV) (hr : YU < (rho x.1).val * r.val),
        P.forget V U h (DV.chart YV hV (x,r)) = DU.chart YU hU
          (c x,⟨(rho x.1).val * r.val,hr⟩)) := by
  obtain ⟨M,hbalance⟩ := exists_matching_degree_balance R P h DV DU
  refine ⟨cuspLabel M,fun j => ⟨scale h M j,scale_pos h M j⟩,
    crossMap h M DV.radial.slot,angularMap h M DV.radial.slot,
    (crossMap_continuous h M DV.radial.slot).measurable,(angularMap_continuous h M DV.radial.slot).measurable,
    fun _ => rfl,fun _ => rfl,projection_commutes h M DV.radial.slot,
    angularMap_scaled_beta R P h M DV.radial.slot DV DU hbalance,
    induced_probability R P h M DV.radial.slot DV DU hbalance,
    coefficient R P h M DV.radial.slot DV DU hbalance,?_,?_⟩
  · exact induced_kernel R P h M DV.radial.slot DV DU hbalance
  · exact actual_chart_commutes R P h M DV DU hslot

end Globalization

end DedekindZetaZeroFree.KPMsFixedHaar.RadiusShift

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.CoherentPinnedCuspGeometry
section








section

noncomputable section
set_option maxHeartbeats 800000
open scoped NumberField Classical NNReal
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.KPMsFixedHaar.ActualRadialSection
open KPContinuation.ChamberOutgoingSource
open _root_.DedekindZetaZeroFree.KPContinuation.ChamberOutgoingSource renaming archSlot → archSlot
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
 def logarithmicSlots (w : InfinitePlace F) (r : Radius) : InfinitePlace F → ℝ :=
  fun v => if v = w then Real.log r.val / 2 else 0
 def ell (w : InfinitePlace F) (r : Radius) : KPGlobalTorusFunctionData.Ideles F :=
  archDiagonalIdele F ζ hζ (logarithmicSlots F w r)
private theorem exp_log_half (r : Radius) : Real.exp (Real.log r.val / 2) = Real.sqrt r.val := by
  have he : Real.exp (Real.log r.val / 2) ^ 2 = r.val := by
    rw [← Real.exp_nat_mul]
    convert Real.exp_log r.property using 1
    congr 1
    ring
  have hs := Real.sq_sqrt r.property.le
  nlinarith [Real.exp_pos (Real.log r.val / 2), Real.sqrt_nonneg r.val]
omit [NumberField F] in
private theorem exp_slots (w v : InfinitePlace F) (r : Radius) :
    (Real.exp (logarithmicSlots F w r v) : ℂ) = positiveSlots F w r v := by
  by_cases hv : v = w
  · simp [logarithmicSlots, positiveSlots, hv, exp_log_half]
  · simp [logarithmicSlots, positiveSlots, hv]
private theorem archSlot_continuous : Continuous (archSlot F ζ hζ) := by
  apply continuous_pi_iff.mpr
  intro w
  apply Units.continuous_iff.mpr
  have he := (InfinitePlace.Completion.isometryEquivComplexOfIsComplex
    (KPHilbert.infinite_isComplex F ζ hζ w)).symm.continuous
  constructor
  · exact he.comp (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_apply w)))
  · change Continuous (fun u : InfinitePlace F → ℝ =>
      (InfinitePlace.Completion.ringEquivComplexOfIsComplex
        (KPHilbert.infinite_isComplex F ζ hζ w)).symm ((Real.exp (u w) : ℂ)⁻¹))
    simp_rw [← Complex.ofReal_inv, ← Real.exp_neg]
    exact he.comp (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_apply w).neg))
private theorem archIdele_continuous : Continuous (archDiagonalIdele F ζ hζ) := by
  apply Units.continuous_iff.mpr
  constructor
  · exact ((continuous_pi fun w => Units.continuous_val.comp
      ((continuous_pi_iff.mp (archSlot_continuous F ζ hζ)) w)).prodMk continuous_const)
  · change Continuous (fun u : InfinitePlace F → ℝ =>
      (((fun w => ((archSlot F ζ hζ u w)⁻¹).val),1) : KPGlobalTorusFunctionData.Adeles F))
    exact ((continuous_pi fun w => Units.continuous_val.comp
      (continuous_inv.comp ((continuous_pi_iff.mp (archSlot_continuous F ζ hζ)) w))).prodMk continuous_const)
omit [NumberField F] in
private theorem logarithmicSlots_continuous (w : InfinitePlace F) :
    Continuous (logarithmicSlots F w) := by
  apply continuous_pi
  intro v
  by_cases hv : v = w
  · simp only [logarithmicSlots, hv, ↓reduceIte]
    exact (continuous_subtype_val.log (fun r => r.property.ne')).div_const 2
  · simp only [logarithmicSlots, hv, ↓reduceIte]
    exact continuous_const
 theorem ell_continuous (w : InfinitePlace F) : Continuous (ell F ζ hζ w) :=
  (archIdele_continuous F ζ hζ).comp (logarithmicSlots_continuous F w)
private theorem archIdele_add (u v : InfinitePlace F → ℝ) :
    archDiagonalIdele F ζ hζ (u + v) = archDiagonalIdele F ζ hζ u * archDiagonalIdele F ζ hζ v := by
  apply Units.ext
  apply Prod.ext
  · funext w
    change (InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (KPHilbert.infinite_isComplex F ζ hζ w)).symm (Real.exp (u w + v w) : ℂ) = _
    rw [Real.exp_add, Complex.ofReal_mul, map_mul]
    rfl
  · exact (one_mul _).symm
private theorem archIdele_zero : archDiagonalIdele F ζ hζ 0 = 1 := by
  apply Units.ext
  apply Prod.ext
  · funext w
    change (InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (KPHilbert.infinite_isComplex F ζ hζ w)).symm (Real.exp 0 : ℂ) = 1
    simp
  · rfl
 theorem ell_one (w : InfinitePlace F) : ell F ζ hζ w ⟨1,by norm_num⟩ = 1 := by
  unfold ell
  rw [show logarithmicSlots F w ⟨1,by norm_num⟩ = 0 by ext; simp [logarithmicSlots],archIdele_zero]
 theorem ell_mul (w : InfinitePlace F) (r s : Radius) :
    ell F ζ hζ w ⟨r.val*s.val,mul_pos r.property s.property⟩ = ell F ζ hζ w r * ell F ζ hζ w s := by
  unfold ell
  rw [show logarithmicSlots F w ⟨r.val*s.val,mul_pos r.property s.property⟩ =
      logarithmicSlots F w r + logarithmicSlots F w s by
    ext v; simp only [logarithmicSlots, Pi.add_apply, Real.log_mul r.property.ne' s.property.ne']
    split_ifs <;> ring, archIdele_add]
 theorem ell_cube (w : InfinitePlace F) (r : Radius) :
    ∃ u : KPGlobalTorusFunctionData.Ideles F, u^3 = ell F ζ hζ w r := by
  refine ⟨archDiagonalIdele F ζ hζ (fun v => logarithmicSlots F w r v / 3),?_⟩
  rw [pow_succ,pow_two,← archIdele_add,← archIdele_add]
  congr 1
  ext v
  simp only [Pi.add_apply]
  ring
 theorem ell_slots (w : InfinitePlace F) (r : Radius) (v : InfinitePlace F) :
    KPAdelicCoverRestrictedProduct.adeleEval F (Sum.inl v) (ell F ζ hζ w r : KPAdeles F) =
      (InfinitePlace.Completion.ringEquivComplexOfIsComplex
        (KPHilbert.infinite_isComplex F ζ hζ v)).symm (positiveSlots F w r v) := by
  change (InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (KPHilbert.infinite_isComplex F ζ hζ v)).symm
      (Real.exp (logarithmicSlots F w r v) : ℂ) = _
  rw [exp_slots]
 theorem ell_norm (w : InfinitePlace F) (r : Radius) :
    ((KPGlobalTorusFunctionData.ideleAbs F (ell F ζ hζ w r) : ℝ≥0) : ℝ) = r.val := by
  rw [ell,KPGlobalResidualConstruction.PositiveArchCharacter.archDiagonalIdele_ideleAbs]
  simp only [logarithmicSlots, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  convert Real.exp_log r.property using 1
  congr 1
  ring
 theorem ell_finite (w : InfinitePlace F) (r : Radius) (q : HeightOneSpectrum (𝓞 F)) :
    KPAdelicCoverRestrictedProduct.adeleEval F (Sum.inr q) (ell F ζ hζ w r : KPAdeles F) = 1 := by
  rfl
 theorem lift_ratio (w : InfinitePlace F) (r : Radius) :
    KPGlobalTorusFunctionData.p F ζ hζ
      (KPGlobalTorusFunctionData.torusArchChart F ζ hζ (positiveSlots F w r)) = ell F ζ hζ w r := by
  have he (v : KPHilbert.Place F) :
      KPGlobalTorusFunctionData.archDiagonalTuple F ζ hζ (positiveSlots F w r) v =
        KPStandardLocalRootLifts.A F ζ hζ v
          (KPGlobalCubicIdelePairing.ideleEval F v (ell F ζ hζ w r)) := by
    cases v with
    | inl v =>
      have hn : positiveSlots F w r v ≠ 0 := by
        by_cases hv : v = w
        · simpa [positiveSlots, hv] using
            (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr r.property))
        · simp [positiveSlots, hv]
      change KPStandardLocalRootLifts.A F ζ hζ (Sum.inl v)
        (if h : positiveSlots F w r v = 0 then 1 else
          Units.mk0 ((InfinitePlace.Completion.ringEquivComplexOfIsComplex
            (KPHilbert.infinite_isComplex F ζ hζ v)).symm (positiveSlots F w r v)) _) = _
      rw [dite_eq_right hn]
      congr 1
      apply Units.ext
      simp only [KPGlobalCubicIdelePairing.ideleEval, Units.val_mk0]
      exact (ell_slots F ζ hζ w r v).symm
    | inr q =>
      change 1 = KPStandardLocalRootLifts.A F ζ hζ (Sum.inr q) 1
      rw [KPStandardLocalRootLifts.A_one]
  obtain ⟨t, ht, hp⟩ :=
    KPGlobalCenterRationalCharacterExtension.CubeDiagonalProduct.standard_diagonal_torus_ratio
      F ζ hζ (ell F ζ hζ w r)
      (KPGlobalTorusFunctionData.archDiagonalTuple F ζ hζ (positiveSlots F w r)) he
  have hh : t = KPGlobalTorusFunctionData.torusArchChart F ζ hζ (positiveSlots F w r) := Subtype.ext ht
  exact hh ▸ hp
private theorem archTuple_continuous :
    Continuous (fun u : InfinitePlace F → ℝ =>
      KPGlobalTorusFunctionData.archDiagonalTuple F ζ hζ (fun v => (Real.exp (u v) : ℂ))) := by
  let := KPAdelicCoverRestrictedProduct.localTopology F ζ hζ
  let S : Set (KPHilbert.Place F) := Set.range Sum.inr
  let f : (InfinitePlace F → ℝ) → RestrictedProduct
      (KPLocalCover.CubicGL2Raw F ζ hζ) (fun v => (KPAdelicCoverRestrictedProduct.compact F ζ hζ v : Set _))
      (Filter.principal S) := fun u =>
    ⟨(KPGlobalTorusFunctionData.archDiagonalTuple F ζ hζ (fun v => (Real.exp (u v) : ℂ))).val,
      Filter.eventually_principal.mpr (by rintro v ⟨q,rfl⟩; exact Subgroup.one_mem _)⟩
  have hf : Continuous f := by
    apply RestrictedProduct.continuous_rng_of_principal_iff_forall.mpr
    intro v
    cases v with
    | inl v =>
      change Continuous (fun u : InfinitePlace F → ℝ =>
        KPStandardLocalRootLifts.A F ζ hζ (Sum.inl v)
          (if h : (Real.exp (u v) : ℂ) = 0 then 1 else
            Units.mk0 ((InfinitePlace.Completion.ringEquivComplexOfIsComplex
              (KPHilbert.infinite_isComplex F ζ hζ v)).symm (Real.exp (u v) : ℂ)) _))
      have he : (fun u : InfinitePlace F → ℝ =>
        (if h : (Real.exp (u v) : ℂ) = 0 then (1 : v.Completionˣ) else
            Units.mk0 ((InfinitePlace.Completion.ringEquivComplexOfIsComplex
              (KPHilbert.infinite_isComplex F ζ hζ v)).symm (Real.exp (u v) : ℂ))
              ((map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _))))) =
          fun u => archSlot F ζ hζ u v := by
        funext u
        simp only [Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _), ↓reduceDIte]
        apply Units.ext
        rfl
      simp_rw [show ∀ u, (if h : (Real.exp (u v) : ℂ) = 0 then (1 : v.Completionˣ) else
            Units.mk0 ((InfinitePlace.Completion.ringEquivComplexOfIsComplex
              (KPHilbert.infinite_isComplex F ζ hζ v)).symm (Real.exp (u v) : ℂ))
              ((map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)))) =
            archSlot F ζ hζ u v from fun u => congrFun he u]
      exact (KPStandardLocalRootLifts.complex_A_continuous F ζ hζ v).comp
        (continuous_pi_iff.mp (archSlot_continuous F ζ hζ) v)
    | inr q => exact continuous_const
  have hs : Filter.cofinite ≤ Filter.principal S := by
    apply Filter.le_principal_iff.mpr
    apply Filter.mem_cofinite.mpr
    have he : Sᶜ = Set.range Sum.inl := by ext v; cases v <;> simp [S]
    rw [he]
    exact Set.finite_range _
  exact (RestrictedProduct.continuous_inclusion hs).comp hf
 theorem section_continuous (w : InfinitePlace F) :
    Continuous (radialSection F ζ hζ w) := by
  have hq : Continuous ((KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ).comp
      (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ)) :=
    QuotientGroup.continuous_mk.comp QuotientGroup.continuous_mk
  have he : radialSection F ζ hζ w = fun r =>
      KPGlobalTorusFunctionData.archDiagonalLift F ζ hζ
        (fun v => (Real.exp (logarithmicSlots F w r v) : ℂ)) := by
    funext r
    unfold radialSection
    congr 1
    funext v
    exact (exp_slots F w v r).symm
  rw [he]
  exact hq.comp ((archTuple_continuous F ζ hζ).comp (logarithmicSlots_continuous F w))
open _root_.DedekindZetaZeroFree.KPStandardLocalRootLifts renaming d_mul_matrix → d_mul_matrix
private theorem archTuple_add (u v : InfinitePlace F → ℝ) :
    KPGlobalTorusFunctionData.archDiagonalTuple F ζ hζ (fun w => (Real.exp ((u+v) w) : ℂ)) =
      KPGlobalTorusFunctionData.archDiagonalTuple F ζ hζ (fun w => (Real.exp (u w) : ℂ)) *
        KPGlobalTorusFunctionData.archDiagonalTuple F ζ hζ (fun w => (Real.exp (v w) : ℂ)) := by
  apply RestrictedProduct.ext
  intro w
  cases w with
  | inl w =>
    have he (t : InfinitePlace F → ℝ) :
        KPGlobalTorusFunctionData.archDiagonalTuple F ζ hζ (fun w => (Real.exp (t w) : ℂ)) (Sum.inl w) =
          KPStandardLocalRootLifts.A F ζ hζ (Sum.inl w) (archSlot F ζ hζ t w) := by
      change KPStandardLocalRootLifts.A F ζ hζ (Sum.inl w)
        (if h : (Real.exp (t w) : ℂ) = 0 then 1 else
          Units.mk0 ((InfinitePlace.Completion.ringEquivComplexOfIsComplex
            (KPHilbert.infinite_isComplex F ζ hζ w)).symm (Real.exp (t w) : ℂ)) _) = _
      simp only [Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _), ↓reduceDIte]
      congr 1
      apply Units.ext
      rfl
    change _ = KPGlobalTorusFunctionData.archDiagonalTuple F ζ hζ _ (Sum.inl w) *
      KPGlobalTorusFunctionData.archDiagonalTuple F ζ hζ _ (Sum.inl w)
    rw [he,he,he]
    have hs : archSlot F ζ hζ (u+v) w = archSlot F ζ hζ u w * archSlot F ζ hζ v w := by
      apply Units.ext
      change (InfinitePlace.Completion.ringEquivComplexOfIsComplex
        (KPHilbert.infinite_isComplex F ζ hζ w)).symm (Real.exp (u w+v w) : ℂ) = _
      rw [Real.exp_add,Complex.ofReal_mul,map_mul]
      rfl
    rw [hs]
    unfold KPStandardLocalRootLifts.A
    rw [KPLocalCover.sectionMap_mul,KPLocalChartTopology.complex_sigmaTwo_eq_one,
      map_one,one_mul,d_mul_matrix]
  | inr q =>
    change (1 : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr q)) = 1*1
    rw [one_mul]
private theorem archLift_add (u v : InfinitePlace F → ℝ) :
    KPGlobalTorusFunctionData.archDiagonalLift F ζ hζ (fun w => (Real.exp ((u+v) w) : ℂ)) =
      KPGlobalTorusFunctionData.archDiagonalLift F ζ hζ (fun w => (Real.exp (u w) : ℂ)) *
        KPGlobalTorusFunctionData.archDiagonalLift F ζ hζ (fun w => (Real.exp (v w) : ℂ)) := by
  simp only [KPGlobalTorusFunctionData.archDiagonalLift,archTuple_add,map_mul]
private theorem archLift_zero :
    KPGlobalTorusFunctionData.archDiagonalLift F ζ hζ (fun _ => (1 : ℂ)) = 1 := by
  have he : KPGlobalTorusFunctionData.archDiagonalTuple F ζ hζ (fun _ => (1 : ℂ)) = 1 := by
    apply RestrictedProduct.ext
    intro v
    cases v with
    | inl w =>
      change KPStandardLocalRootLifts.A F ζ hζ (Sum.inl w)
        (if h : (1 : ℂ) = 0 then 1 else
          Units.mk0 ((InfinitePlace.Completion.ringEquivComplexOfIsComplex
            (KPHilbert.infinite_isComplex F ζ hζ w)).symm 1) _) = 1
      simp only [one_ne_zero, ↓reduceDIte,map_one, Units.mk0_one,KPStandardLocalRootLifts.A_one]
    | inr q => rfl
  simp only [KPGlobalTorusFunctionData.archDiagonalLift,he,map_one]
 theorem section_one (w : InfinitePlace F) :
    radialSection F ζ hζ w ⟨1,by norm_num⟩ = 1 := by
  change KPGlobalTorusFunctionData.archDiagonalLift F ζ hζ (positiveSlots F w ⟨1,by norm_num⟩) = 1
  rw [show positiveSlots F w ⟨1,by norm_num⟩ = fun _ => (1 : ℂ) by ext; simp [positiveSlots],archLift_zero]
 theorem section_mul (w : InfinitePlace F) (r s : Radius) :
    radialSection F ζ hζ w ⟨r.val*s.val,mul_pos r.property s.property⟩ =
      radialSection F ζ hζ w r * radialSection F ζ hζ w s := by
  have he (t : Radius) : radialSection F ζ hζ w t =
      KPGlobalTorusFunctionData.archDiagonalLift F ζ hζ
        (fun v => (Real.exp (logarithmicSlots F w t v) : ℂ)) := by
    unfold radialSection
    congr 1
    ext v
    exact (exp_slots F w v t).symm
  rw [he,he,he]
  rw [show logarithmicSlots F w ⟨r.val*s.val,mul_pos r.property s.property⟩ =
      logarithmicSlots F w r + logarithmicSlots F w s by
    ext v; simp only [logarithmicSlots, Pi.add_apply, Real.log_mul r.property.ne' s.property.ne']
    split_ifs <;> ring]
  exact archLift_add F ζ hζ _ _

def radialData (w : InfinitePlace F) : RadialData F ζ hζ where
  slot := w
  ell := ell F ζ hζ w
  continuous_ell := ell_continuous F ζ hζ w
  ell_one := ell_one F ζ hζ w
  ell_mul := ell_mul F ζ hζ w
  ell_cube := ell_cube F ζ hζ w
  ell_slots := ell_slots F ζ hζ w
  ell_finite := ell_finite F ζ hζ w
  ell_norm := ell_norm F ζ hζ w
  lift_ratio := lift_ratio F ζ hζ w
  continuous_section := section_continuous F ζ hζ w
  section_one := section_one F ζ hζ w
  section_mul := section_mul F ζ hζ w
@[simp] theorem radialData_slot (w : InfinitePlace F) : (radialData F ζ hζ w).slot = w := rfl

end DedekindZetaZeroFree.KPMsFixedHaar.ActualRadialSection

end

end

section

noncomputable section
open scoped Classical NumberField ENNReal
open MeasureTheory

open _root_.DedekindZetaZeroFree.KPMsFixedHaar.FixedLevelGeometry renaming actual_fixed_level_geometry → actual_fixed_level_geometry
open _root_.DedekindZetaZeroFree.KPMsFixedHaar.RadiusShift.Globalization renaming exists_actual_compatibility_laws → exists_actual_compatibility_laws

namespace DedekindZetaZeroFree.KPMsFixedHaar.ActualAllLevels

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

def atlas (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (U : Level F ζ hζ) : KPFiniteCuspAtlas.Atlas F ζ hζ hF U :=
  Classical.choice (by
    obtain ⟨hF', _, hA⟩ := kp_cont_finite_cusp_atlas F ζ hζ U
    exact hA)

theorem exists_geometry
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : SphericalTransport F ζ hζ)
    (kernels : ∀ (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
      (U : Level F ζ hζ) (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U), FiberKernel A) :
    ∃ (hF : NumberField.InfinitePlace.nrRealPlaces F = 0) (B : RadialData F ζ hζ)
      (D : ∀ U, GeometricDisintegration (atlas F ζ hζ hF U) R P),
      (∀ U, (D U).radial = B) ∧
      (∀ U, (D U).toFiberKernel = kernels hF U (atlas F ζ hζ hF U)) := by
  letI := primitive12_totallyComplex F ζ hζ
  let hF := NumberField.IsTotallyComplex.nrRealPlaces_eq_zero F
  let B := ActualRadialSection.radialData F ζ hζ
    (Classical.arbitrary (NumberField.InfinitePlace F))
  have hD := fun U : Level F ζ hζ => actual_fixed_level_geometry
    (atlas F ζ hζ hF U) R P B (kernels hF U (atlas F ζ hζ hF U))
  choose D hrad hkernel using hD
  exact ⟨hF, B, D, hrad, hkernel⟩

theorem exists_geometry_and_actual_transport
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : SphericalTransport F ζ hζ)
    (kernels : ∀ (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
      (U : Level F ζ hζ) (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U), FiberKernel A) :
    ∃ (hF : NumberField.InfinitePlace.nrRealPlaces F = 0) (B : RadialData F ζ hζ)
      (D : ∀ U, GeometricDisintegration (atlas F ζ hζ hF U) R P),
      (∀ U, (D U).radial = B) ∧
      (∀ U, (D U).toFiberKernel = kernels hF U (atlas F ζ hζ hF U)) ∧
      (∀ U, RadialIntegration (atlas F ζ hζ hF U) R P (D U)) ∧
      ∀ (V U : Level F ζ hζ)
        (h : V.toOpenSubgroup.toSubgroup ≤ U.toOpenSubgroup.toSubgroup),
      let AV := atlas F ζ hζ hF V
      let AU := atlas F ζ hζ hF U
      ∃ (l : CuspIndex AV → CuspIndex AU) (rho : CuspIndex AV → Radius)
        (c : CrossSection AV → CrossSection AU) (a : Omega AV → Omega AU),
        Measurable c ∧ Measurable a ∧
        (∀ x, (c x).1 = l x.1) ∧ (∀ ω, (a ω).1 = l ω.1) ∧
        (∀ x, angularProjection AU (c x) = a (angularProjection AV x)) ∧
        (Measure.map a ((D V).beta.withDensity
          (fun ω => ENNReal.ofReal (rho ω.1).val)) = (D U).beta) ∧
        (Measure.map a (probability AV ((D V).beta.withDensity
          (fun ω => ENNReal.ofReal (rho ω.1).val))) = probability AU (D U).beta) ∧
        (kappa AU R P (D U) = (((D V).beta.withDensity
          (fun ω => ENNReal.ofReal (rho ω.1).val)) Set.univ).toReal) ∧
        ((D V).radial.slot = (D U).radial.slot) ∧
        (∀ f : CrossSection AU → ℝ≥0∞, Measurable f →
          (∫⁻ ω, ENNReal.ofReal (rho ω.1).val *
            ∫⁻ x, f (c x) ∂(D V).unipotent ω ∂(D V).beta) =
            ∫⁻ ω, ∫⁻ x, f x ∂(D U).unipotent ω ∂(D U).beta) ∧
        (∀ YV YU (hV : AdmissibleCutoff AV YV) (hU : AdmissibleCutoff AU YU)
          (x : CrossSection AV) (r : Set.Ioi YV) (hr : YU < (rho x.1).val * r.val),
          P.forget V U h ((D V).chart YV hV (x,r)) =
            (D U).chart YU hU (c x,⟨(rho x.1).val * r.val,hr⟩)) := by
  obtain ⟨hF, B, D, hrad, hk⟩ := exists_geometry F ζ hζ R P kernels
  refine ⟨hF, B, D, hrad, hk,
    fun U => fixed_haar_radial_integration (atlas F ζ hζ hF U) R P (D U), ?_⟩
  intro V U h
  have hslot : (D V).radial.slot = (D U).radial.slot := by rw [hrad V, hrad U]
  obtain ⟨l,rho,c,a,hc,ha,hcl,hal,hcomm,hbeta,hprob,hcoeff,hkernel,hchart⟩ :=
    exists_actual_compatibility_laws R P h (D V) (D U) hslot
  exact ⟨l,rho,c,a,hc,ha,hcl,hal,hcomm,hbeta,hprob,hcoeff,hslot,hkernel,hchart⟩

end DedekindZetaZeroFree.KPMsFixedHaar.ActualAllLevels

namespace DedekindZetaZeroFree.KPMsFixedHaar

theorem coherent_cusp_geometry
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : SphericalTransport F ζ hζ)
    (kernels : ∀ (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
      (U : Level F ζ hζ) (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U), FiberKernel A) :
    ∃ D : AllLevels F ζ hζ R P,
      ∀ U, (D.disintegration U).toFiberKernel = kernels D.totallyComplex U (D.atlas U) := by
  obtain ⟨hF, B, D, hrad, hk, hRI, hcompat⟩ :=
    ActualAllLevels.exists_geometry_and_actual_transport F ζ hζ R P kernels
  let L : AllLevels F ζ hζ R P := {
    totallyComplex := hF
    atlas := ActualAllLevels.atlas F ζ hζ hF
    disintegration := D
    compatible := by
      intro V U h
      obtain ⟨l, rho, c, a, hc, ha, hcl, hal, hcomm, hbeta, hprob,
        hcoeff, hslot, hkernel, hchart⟩ := hcompat V U h
      exact ⟨{
        cuspForget := l
        radiusScale := rho
        angularForget := a
        measurable_angularForget := ha
        angular_label := hal
        crossForget := c
        measurable_crossForget := hc
        cross_label := hcl
        projection_commutes := hcomm
        induced_angular := hbeta
        induced_probability := hprob
        coefficient := hcoeff
        common_slot := hslot
        chart_commutes := hchart
        induced_kernel := hkernel }⟩ }
  exact ⟨L, hk⟩

end DedekindZetaZeroFree.KPMsFixedHaar

end

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Torus.BorelTwistCompatibility
section







open scoped NumberField Classical NNReal BigOperators Pointwise
open NumberField IsDedekindDomain MeasureTheory

namespace DedekindZetaZeroFree.KPGlobalTorusBorelTwistCompatibility
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 2000
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 100000

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

abbrev G := KPGlobalTorusFunctionData.G F ζ hζ
abbrev E := KPGlobalTorusFunctionData.E F ζ hζ

abbrev ModelData := KPGlobalTorusPeriodizationInverse.ModelData F ζ hζ

abbrev Polarization := KPGlobalTorusFunctionData.Polarization F ζ hζ

def normPower (s : ℂ) (t : E F ζ hζ) : ℂ :=
  Complex.exp (s * (Real.log (((KPGlobalTorusFunctionData.delta F ζ hζ t : ℝ≥0) : ℝ)) : ℂ))

theorem normPower_mul (s : ℂ) (a b : E F ζ hζ) :
    normPower F ζ hζ s (a * b) = normPower F ζ hζ s a * normPower F ζ hζ s b := by
  unfold normPower
  rw [map_mul, Units.val_mul, NNReal.coe_mul, Real.log_mul]
  · simp only [Complex.ofReal_add, mul_add, Complex.exp_add]
  · exact_mod_cast Units.ne_zero (KPGlobalTorusFunctionData.delta F ζ hζ a)
  · exact_mod_cast Units.ne_zero (KPGlobalTorusFunctionData.delta F ζ hζ b)

 theorem normPower_neg (s : ℂ) (a : E F ζ hζ) :
    normPower F ζ hζ (-s) a = (normPower F ζ hζ s a)⁻¹ := by
  simp only [normPower, neg_mul, Complex.exp_neg]

 theorem normPower_continuous (s : ℂ) : Continuous (normPower F ζ hζ s) := by
  have hd : Continuous (fun t : E F ζ hζ =>
      (((KPGlobalTorusFunctionData.delta F ζ hζ t : ℝ≥0) : ℝ))) := by
    have h : (fun t : E F ζ hζ =>
        (((KPGlobalTorusFunctionData.delta F ζ hζ t : ℝ≥0) : ℝ))) =
        (fun t => (((KPGlobalCenterRationalCharacter.nu F ζ hζ t : ℝ≥0) : ℝ)) ^ 6) := by
      funext t
      simp only [KPGlobalCenterRationalCharacter.nu, MonoidHom.comp_apply,
        KPGlobalCenterRationalCharacter.sixthPower, Units.coe_map, NNReal.rpowMonoidHom_apply,
        NNReal.coe_rpow]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (NNReal.coe_nonneg _)]
      norm_num
    rw [h]
    exact (NNReal.continuous_coe.comp (Units.continuous_val.comp
      (KPGlobalCenterRationalCharacter.nu_continuous F ζ hζ))).pow 6
  have hn : ∀ t : E F ζ hζ,
      (((KPGlobalTorusFunctionData.delta F ζ hζ t : ℝ≥0) : ℝ)) ≠ 0 := by
    intro t
    exact_mod_cast Units.ne_zero (KPGlobalTorusFunctionData.delta F ζ hζ t)
  exact Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp (hd.log hn)))

def normCharacter (s : ℂ) : E F ζ hζ →ₜ* ℂˣ where
  toFun t := Units.mk0 (normPower F ζ hζ s t) (Complex.exp_ne_zero _)
  map_one' := by
    apply Units.val_injective
    change normPower F ζ hζ s 1 = 1
    simp [normPower]
  map_mul' := by
    intro a b
    apply Units.val_injective
    exact normPower_mul F ζ hζ s a b
  continuous_toFun := by
    apply Units.continuous_iff.mpr
    constructor
    · exact normPower_continuous F ζ hζ s
    · change Continuous (fun t => (normPower F ζ hζ s t)⁻¹)
      simp only [← normPower_neg]
      exact normPower_continuous F ζ hζ (-s)

 theorem delta_rational (y : Fˣ) :
    KPGlobalTorusFunctionData.delta F ζ hζ (KPGlobalTorusFunctionData.s F ζ hζ y) = 1 := by
  apply Units.val_injective
  apply NNReal.rpow_left_injective (show (1 / 6 : ℝ) ≠ 0 by norm_num)
  change (KPGlobalCenterRationalCharacter.nu F ζ hζ
      (KPGlobalTorusFunctionData.s F ζ hζ y) : ℝ≥0) = (1 : ℝ≥0) ^ (1 / 6 : ℝ)
  rw [show KPGlobalCenterRationalCharacter.nu F ζ hζ
      (KPGlobalTorusFunctionData.s F ζ hζ y) = 1 from
    KPGlobalTorusPeriodizationInverse.rational_representative_norm F ζ hζ y]
  simp

 theorem normCharacter_rational (s : ℂ) (y : Fˣ) :
    normCharacter F ζ hζ s (KPGlobalTorusFunctionData.s F ζ hζ y) = 1 := by
  apply Units.val_injective
  change normPower F ζ hζ s (KPGlobalTorusFunctionData.s F ζ hζ y) = 1
  simp [normPower, delta_rational]

def twist (P : Polarization F ζ hζ) (s : ℂ) : Polarization F ζ hζ where
  H := P.H
  closed := P.closed
  abelian := P.abelian
  contains_center := P.contains_center
  character := P.character * (normCharacter F ζ hζ s).comp
    ⟨P.H.subtype, continuous_subtype_val⟩

abbrev Smooth (P : Polarization F ζ hζ) :=
  KPGlobalTorusFunctionData.TorusSmoothUnion F ζ hζ P

local instance smoothTopology (P : Polarization F ζ hζ) :
    TopologicalSpace (Smooth F ζ hζ P) :=
  KPGlobalTorusFunctionData.torusSmoothTopology F ζ hζ P

abbrev rationalModel := KPGlobalTorusPeriodizationInverse.rationalModel F ζ hζ

abbrev GroupArch := InfinitePlace F → Fin 3 → ℂ

def groupArchDomain : Set (GroupArch F) := {z | ∀ w, z w 1 ≠ 0}

def groupArchTuple (z : GroupArch F) : KPAdelicCoverRestrictedProduct.RestrictedCover F ζ hζ := by
  refine ⟨fun v => ?_, ?_⟩
  · cases v with
    | inl w =>
      let e := InfinitePlace.Completion.ringEquivComplexOfIsComplex
        (KPHilbert.infinite_isComplex F ζ hζ w)
      let y : w.Completionˣ := if h : z w 1 = 0 then 1
        else Units.mk0 (e.symm (z w 1)) (by
          intro h0
          apply h
          simpa using congrArg e h0)
      exact KPStandardLocalRootLifts.LowerN F ζ hζ (Sum.inl w) (e.symm (z w 0)) *
        KPStandardLocalRootLifts.A F ζ hζ (Sum.inl w) y *
        KPStandardLocalRootLifts.N F ζ hζ (Sum.inl w) (e.symm (z w 2))
    | inr q => exact 1
  · apply Filter.Eventually.of_forall
    intro v
    cases v with
    | inl w => exact Subgroup.mem_top _
    | inr q => exact Subgroup.one_mem _

def groupArchChart (z : GroupArch F) : G F ζ hζ :=
  KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
    (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ (groupArchTuple F ζ hζ z))

 theorem groupArchDomain_open : IsOpen (groupArchDomain F) := by
  rw [groupArchDomain, Set.setOf_forall]
  apply isOpen_iInter_of_finite
  intro w
  exact isOpen_ne_fun (show Continuous (fun z : GroupArch F => z w (1 : Fin 3)) by fun_prop)
    continuous_const

def InducedFunctions (P : Polarization F ζ hζ) :
    Submodule ℂ (G F ζ hζ → Smooth F ζ hζ P) where
  carrier := {f | ∀ (t : E F ζ hζ) (x : KPGlobalTorusFunctionData.Adeles F) (g : G F ζ hζ),
    f ((t.val * KPGlobalTorusFunctionData.N F ζ hζ x) * g) =
      KPGlobalTorusFunctionData.deltaHalf F ζ hζ t •
        KPGlobalTorusPeriodizationInverse.rightAction F ζ hζ P t (f g)}
  zero_mem' := by
    intros
    simp
  add_mem' := by
    intro f k hf hk t x g
    simp only [Pi.add_apply, hf t x g, hk t x g, map_add, smul_add]
  smul_mem' := by
    intro c f hf t x g
    simp only [Pi.smul_apply, hf t x g, map_smul]
    exact smul_comm c _ _

def InducedLevel (P : Polarization F ζ hζ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) :
    Submodule ℂ (InducedFunctions F ζ hζ P) where
  carrier := {f | (∀ g, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z => (f.val (groupArchChart F ζ hζ z * g)).val.val 1) (groupArchDomain F)) ∧
    ∀ (g : G F ζ hζ) (j : KPGlobalTorusFunctionData.globalLevel F ζ hζ J),
      f.val (g * j.val) = f.val g}
  zero_mem' := by
    constructor
    · intro g; exact contDiffOn_const
    · intros; rfl
  add_mem' := by
    intro f k hf hk
    constructor
    · intro g; exact (hf.1 g).add (hk.1 g)
    · intro g j; change f.val (g * j.val) + k.val (g * j.val) = _
      rw [hf.2 g j, hk.2 g j]
      rfl
  smul_mem' := by
    intro c f hf
    constructor
    · intro g; exact contDiffOn_const.smul (hf.1 g)
    · intro g j; change c • f.val (g * j.val) = _
      rw [hf.2 g j]
      rfl

def Induced (P : Polarization F ζ hζ) : Submodule ℂ (InducedFunctions F ζ hζ P) :=
  ⨆ J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ, InducedLevel F ζ hζ P J

local instance inducedFunctionsAddGroup (P : Polarization F ζ hζ) :
    AddCommGroup (InducedFunctions F ζ hζ P) := @Submodule.addCommGroup ℂ (G F ζ hζ → Smooth F ζ hζ P)
      inferInstance inferInstance inferInstance (InducedFunctions F ζ hζ P)

local instance inducedLevelAddGroup (P : Polarization F ζ hζ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) :
    AddCommGroup (InducedLevel F ζ hζ P J) := @Submodule.addCommGroup ℂ (InducedFunctions F ζ hζ P)
      inferInstance inferInstance inferInstance (InducedLevel F ζ hζ P J)

local instance inducedAddGroup (P : Polarization F ζ hζ) :
    AddCommGroup (Induced F ζ hζ P) := @Submodule.addCommGroup ℂ (InducedFunctions F ζ hζ P)
      inferInstance inferInstance inferInstance (Induced F ζ hζ P)

def inducedJetBound (P : Polarization F ζ hζ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
    (g : G F ζ hζ) (n : ℕ)
    (K : KPGlobalTorusFunctionData.JetCompact (groupArchDomain F))
    (f : InducedLevel F ζ hζ P J) : ℝ :=
  sSup ((fun z => ‖iteratedFDerivWithin ℝ n
    (fun y => (f.val.val (groupArchChart F ζ hζ y * g)).val.val 1)
    (groupArchDomain F) z‖) '' K.set)

theorem jet_image_bdd (P : Polarization F ζ hζ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
    (g : G F ζ hζ) (n : ℕ)
    (K : KPGlobalTorusFunctionData.JetCompact (groupArchDomain F))
    (f : InducedLevel F ζ hζ P J) :
    BddAbove ((fun z => ‖iteratedFDerivWithin ℝ n
      (fun y => (f.val.val (groupArchChart F ζ hζ y * g)).val.val 1)
      (groupArchDomain F) z‖) '' K.set) := by
  apply K.compact.bddAbove_image
  apply ContinuousOn.mono _ K.inside
  exact ((f.property.1 g).continuousOn_iteratedFDerivWithin (by simp)
    (groupArchDomain_open F).uniqueDiffOn).norm

theorem inducedJetBound_add_le (P : Polarization F ζ hζ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
    (g : G F ζ hζ) (n : ℕ)
    (K : KPGlobalTorusFunctionData.JetCompact (groupArchDomain F))
    (f h : InducedLevel F ζ hζ P J) :
    inducedJetBound F ζ hζ P J g n K (f + h) ≤
      inducedJetBound F ζ hζ P J g n K f + inducedJetBound F ζ hζ P J g n K h := by
  by_cases hK : K.set.Nonempty
  · apply csSup_le (hK.image _)
    rintro r ⟨z, hz, rfl⟩
    have hzU := K.inside hz
    change ‖iteratedFDerivWithin ℝ n
      ((fun y => (f.val.val (groupArchChart F ζ hζ y * g)).val.val 1) +
       (fun y => (h.val.val (groupArchChart F ζ hζ y * g)).val.val 1))
      (groupArchDomain F) z‖ ≤ _
    rw [iteratedFDerivWithin_add_apply
      ((f.property.1 g z hzU).of_le (by simp))
      ((h.property.1 g z hzU).of_le (by simp))
      (groupArchDomain_open F).uniqueDiffOn hzU]
    exact (norm_add_le _ _).trans (add_le_add
      (le_csSup (jet_image_bdd F ζ hζ P J g n K f) (Set.mem_image_of_mem _ hz))
      (le_csSup (jet_image_bdd F ζ hζ P J g n K h) (Set.mem_image_of_mem _ hz)))
  · have hE : K.set = ∅ := Set.not_nonempty_iff_eq_empty.mp hK
    simp [inducedJetBound, hE, Real.sSup_empty]

private theorem norm_jet_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {s : Set V} {v : V} {n : ℕ} {f : V → ℂ} (c : ℂ)
    (hf : ContDiffWithinAt ℝ n f s v) (hs : UniqueDiffOn ℝ s) (hv : v ∈ s) :
    ‖iteratedFDerivWithin ℝ n (c • f) s v‖ =
      ‖c‖ * ‖iteratedFDerivWithin ℝ n f s v‖ := by
  rw [iteratedFDerivWithin_const_smul_apply (R := ℂ) hf hs hv, norm_smul]

theorem inducedJetBound_smul (P : Polarization F ζ hζ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
    (g : G F ζ hζ) (n : ℕ)
    (K : KPGlobalTorusFunctionData.JetCompact (groupArchDomain F))
    (c : ℂ) (f : InducedLevel F ζ hζ P J) :
    inducedJetBound F ζ hζ P J g n K (c • f) = ‖c‖ * inducedJetBound F ζ hζ P J g n K f := by
  unfold inducedJetBound
  have hEq : (fun z => ‖iteratedFDerivWithin ℝ n
      (fun y => ((c • f).val.val (groupArchChart F ζ hζ y * g)).val.val 1)
      (groupArchDomain F) z‖) '' K.set =
      ‖c‖ • ((fun z => ‖iteratedFDerivWithin ℝ n
      (fun y => (f.val.val (groupArchChart F ζ hζ y * g)).val.val 1)
      (groupArchDomain F) z‖) '' K.set) := by
    change _ = (fun r : ℝ => ‖c‖ • r) '' ((fun z => ‖iteratedFDerivWithin ℝ n
      (fun y => (f.val.val (groupArchChart F ζ hζ y * g)).val.val 1)
      (groupArchDomain F) z‖) '' K.set)
    rw [Set.image_image]
    apply Set.image_congr
    intro z hz
    change ‖iteratedFDerivWithin ℝ n
      (c • (fun y => (f.val.val (groupArchChart F ζ hζ y * g)).val.val 1))
      (groupArchDomain F) z‖ = ‖c‖ * ‖iteratedFDerivWithin ℝ n
      (fun y => (f.val.val (groupArchChart F ζ hζ y * g)).val.val 1)
      (groupArchDomain F) z‖
    exact norm_jet_smul c
      ((f.property.1 g z (K.inside hz)).of_le (by simp))
      (groupArchDomain_open F).uniqueDiffOn (K.inside hz)
  rw [hEq]
  exact Real.sSup_smul_of_nonneg (α := ℝ) (norm_nonneg c) _

def inducedJet (P : Polarization F ζ hζ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
    (g : G F ζ hζ) (n : ℕ)
    (K : KPGlobalTorusFunctionData.JetCompact (groupArchDomain F)) :
    Seminorm ℂ (InducedLevel F ζ hζ P J) :=
  Seminorm.of (inducedJetBound F ζ hζ P J g n K)
    (inducedJetBound_add_le F ζ hζ P J g n K) (inducedJetBound_smul F ζ hζ P J g n K)

def inducedLevelTopology (P : Polarization F ζ hζ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) :
    TopologicalSpace (InducedLevel F ζ hζ P J) :=
  (SeminormFamily.moduleFilterBasis
    (fun i : G F ζ hζ × ℕ × KPGlobalTorusFunctionData.JetCompact (groupArchDomain F) =>
      inducedJet F ζ hζ P J i.1 i.2.1 i.2.2)).topology

def inducedStageInclusion (P : Polarization F ζ hζ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) :
    InducedLevel F ζ hζ P J →ₗ[ℂ] Induced F ζ hζ P :=
  Submodule.inclusion (le_iSup (fun J => InducedLevel F ζ hζ P J) J)

def inducedFinalSeminorms (P : Polarization F ζ hζ) :=
  {q : Seminorm ℂ (Induced F ζ hζ P) // ∀ J,
    @Continuous (InducedLevel F ζ hζ P J) ℝ
      (inducedLevelTopology F ζ hζ P J) inferInstance
      (q ∘ inducedStageInclusion F ζ hζ P J)}

def inducedTopology (P : Polarization F ζ hζ) : TopologicalSpace (Induced F ζ hζ P) :=
  (SeminormFamily.moduleFilterBasis
    (fun q : inducedFinalSeminorms F ζ hζ P => q.val)).topology

local instance inducedTop (P : Polarization F ζ hζ) : TopologicalSpace (Induced F ζ hζ P) :=
  inducedTopology F ζ hζ P

theorem finitePart_normal : (KPGlobalTorusFunctionData.finitePart F ζ hζ).Normal := by
  unfold KPGlobalTorusFunctionData.finitePart
  apply Subgroup.Normal.map (Subgroup.normal_iInf_normal fun w => inferInstance)
  change Function.Surjective (fun x => KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
    (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ x))
  exact (QuotientGroup.mk'_surjective _).comp (QuotientGroup.mk'_surjective _)

def scalarSection (P : Polarization F ζ hζ) :
    Induced F ζ hζ P →ₗ[ℂ] KPGlobalTorusFunctionData.BorelFunctions F ζ hζ P := by
  refine { toFun := fun f => ⟨fun g => (f.val.val g).val.val 1, ?_⟩
           map_add' := ?_
           map_smul' := ?_ }
  · rename_i f
    intro h x g
    have hf := f.val.property h.val x g
    have he := congrArg (fun v : Smooth F ζ hζ P => v.val.val 1) hf
    change (f.val.val ((h.val.val * KPGlobalTorusFunctionData.N F ζ hζ x) * g)).val.val 1 = _ at he
    change _ = KPGlobalTorusFunctionData.deltaHalf F ζ hζ h.val *
      (KPGlobalTorusPeriodizationInverse.rightAction F ζ hζ P h.val (f.val.val g)).val.val 1 at he
    rw [KPGlobalTorusPeriodizationInverse.rightAction_formula, one_mul] at he
    change (f.val.val ((h.val.val * KPGlobalTorusFunctionData.N F ζ hζ x) * g)).val.val 1 =
      KPGlobalTorusFunctionData.deltaHalf F ζ hζ h.val * (P.character h : ℂ) *
        (f.val.val g).val.val 1
    rw [he]
    have hc := (f.val.val g).val.property h 1
    simp only [mul_one] at hc
    change _ * (f.val.val g).val.val h.val = _
    rw [hc]
    exact (mul_assoc _ _ _).symm
  · intros; rfl
  · intros; rfl

theorem scalarSection_formula (P : Polarization F ζ hζ)
    (f : Induced F ζ hζ P) (g : G F ζ hζ) :
    (scalarSection F ζ hζ P f).val g = (f.val.val g).val.val 1 := by
  unfold scalarSection
  rfl

 theorem scalar_transitivity (P : Polarization F ζ hζ)
    (f : Induced F ζ hζ P) (g : G F ζ hζ) (t : E F ζ hζ) :
    (f.val.val g).val.val t = (KPGlobalTorusFunctionData.deltaHalf F ζ hζ t)⁻¹ *
      (scalarSection F ζ hζ P f).val (t.val * g) := by
  have hN : KPGlobalTorusFunctionData.N F ζ hζ (0 : KPGlobalTorusFunctionData.Adeles F) = 1 :=
    (KPGlobalTorusFunctionData.Nhom F ζ hζ).map_one
  have hf := f.val.property t 0 g
  simp only [hN, mul_one] at hf
  have he := congrArg (fun v : Smooth F ζ hζ P => v.val.val 1) hf
  change _ = KPGlobalTorusFunctionData.deltaHalf F ζ hζ t *
    (KPGlobalTorusPeriodizationInverse.rightAction F ζ hζ P t (f.val.val g)).val.val 1 at he
  rw [KPGlobalTorusPeriodizationInverse.rightAction_formula, one_mul] at he
  rw [scalarSection_formula, he]
  change _ = _⁻¹ * (_ * _)
  have hp : (0 : ℝ) < (((KPGlobalTorusFunctionData.delta F ζ hζ t : ℝ≥0) : ℝ)) := by
    exact_mod_cast (Units.ne_zero (KPGlobalTorusFunctionData.delta F ζ hζ t)) |> pos_iff_ne_zero.mpr
  have hn : KPGlobalTorusFunctionData.deltaHalf F ζ hζ t ≠ 0 := by
    unfold KPGlobalTorusFunctionData.deltaHalf
    exact_mod_cast (Real.sqrt_pos.2 hp).ne'
  rw [← mul_assoc, inv_mul_cancel₀ hn, one_mul]

def levelRestriction (P : Polarization F ζ hζ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) (K : Subgroup (G F ζ hζ)) :
    InducedLevel F ζ hζ P J →ₗ[ℂ] (K → Smooth F ζ hζ P) where
  toFun f k := f.val.val k.val
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def CompactLevel (P : Polarization F ζ hζ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) (K : Subgroup (G F ζ hζ)) :
    Submodule ℂ (K → Smooth F ζ hζ P) := (levelRestriction F ζ hζ P J K).range

def restrictLevel (P : Polarization F ζ hζ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) (K : Subgroup (G F ζ hζ)) :
    InducedLevel F ζ hζ P J →ₗ[ℂ] CompactLevel F ζ hζ P J K :=
  (levelRestriction F ζ hζ P J K).rangeRestrict

def compactLevelTopology (P : Polarization F ζ hζ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) (K : Subgroup (G F ζ hζ)) :
    TopologicalSpace (CompactLevel F ζ hζ P J K) :=
  TopologicalSpace.coinduced (restrictLevel F ζ hζ P J K) (inducedLevelTopology F ζ hζ P J)

local instance compactTop (P : Polarization F ζ hζ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) (K : Subgroup (G F ζ hζ)) :
    TopologicalSpace (CompactLevel F ζ hζ P J K) := compactLevelTopology F ζ hζ P J K

local instance inducedLevelTop (P : Polarization F ζ hζ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) :
    TopologicalSpace (InducedLevel F ζ hζ P J) := inducedLevelTopology F ζ hζ P J

def upperRoot (x : KPGlobalTorusFunctionData.Adeles F) :
    KPAdelicCoverRestrictedProduct.AdelicGL2 F :=
  Matrix.GeneralLinearGroup.transvection 0 1 (by decide) x
private theorem upperRoot_entries (x : KPGlobalTorusFunctionData.Adeles F) (i j : Fin 2) :
    upperRoot F x i j = (!![1, x; 0, 1]) i j := by
  fin_cases i <;> fin_cases j <;> simp [upperRoot, Matrix.transvection]
private theorem adele_ext (a b : KPGlobalTorusFunctionData.Adeles F)
    (h : ∀ v, KPAdelicCoverRestrictedProduct.adeleEval F v a = KPAdelicCoverRestrictedProduct.adeleEval F v b) : a = b := by
  apply Prod.ext
  · funext w
    exact h (Sum.inl w)
  · apply Subtype.ext
    funext q
    exact h (Sum.inr q)
 theorem projected_root (x : KPGlobalTorusFunctionData.Adeles F) :
    KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ (KPGlobalTorusFunctionData.N F ζ hζ x) =
      QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F) (upperRoot F x) := by
  change QuotientGroup.mk' _ (KPAdelicCoverRestrictedProduct.restrictedProjection F ζ hζ
    (KPGlobalTorusFunctionData.rootTuple F ζ hζ x)) = _
  congr 1
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  apply adele_ext F
  intro v
  have h := KPAdelicCoverRestrictedProduct.restrictedProjection_eval F ζ hζ
    (KPGlobalTorusFunctionData.rootTuple F ζ hζ x) v
  have he := congrArg (fun A : KPLocalCover.LocalGL2 F v => A i j) h
  change KPAdelicCoverRestrictedProduct.adeleEval F v
    ((KPAdelicCoverRestrictedProduct.restrictedProjection F ζ hζ
      (KPGlobalTorusFunctionData.rootTuple F ζ hζ x)) i j) = _ at he
  rw [he]
  fin_cases i <;> fin_cases j <;>
    simp [KPGlobalTorusFunctionData.rootTuple, KPStandardLocalRootLifts.N,
      KPLocalCover.projection_apply, KPLocalCover.sectionMap, KubotaRankTwo.n,
      upperRoot_entries]
private theorem upper_unit {R : Type*} [CommRing R] (A : Matrix.GeneralLinearGroup (Fin 2) R) (h10 : A 1 0 = 0) :
    IsUnit (A 0 0) := by
  have h : IsUnit (Matrix.det (A : Matrix (Fin 2) (Fin 2) R)) :=
    (Matrix.GeneralLinearGroup.det (n := Fin 2) (R := R) A).isUnit
  have hd : Matrix.det (A : Matrix (Fin 2) (Fin 2) R) = A 0 0 * A 1 1 := by
    simp only [Matrix.det_fin_two, h10, mul_zero, sub_zero]
  exact isUnit_of_mul_isUnit_left (hd ▸ h)
private theorem upper_diagonal {R : Type*} [CommRing R]
    (A : Matrix.GeneralLinearGroup (Fin 2) R) (h10 : A 1 0 = 0)
    (x : R) (hx : A 0 0 * x = A 0 1) :
    ((A * Matrix.GeneralLinearGroup.transvection (R := R) 0 1 (by decide) (-x) : Matrix.GeneralLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 ∧
    ((A * Matrix.GeneralLinearGroup.transvection (R := R) 0 1 (by decide) (-x) : Matrix.GeneralLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 0 1 = 0 := by
  constructor <;>
    simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transvection, h10, hx]

 theorem actual_borel_factorization (b : KPGlobalTorusFunctionData.borel F ζ hζ) :
    ∃ (t : E F ζ hζ) (x : KPGlobalTorusFunctionData.Adeles F),
      b.val = t.val * KPGlobalTorusFunctionData.N F ζ hζ x := by
  obtain ⟨A, hA, h10⟩ := b.property
  let u := (upper_unit A h10).unit
  let x : KPGlobalTorusFunctionData.Adeles F := ↑u⁻¹ * A 0 1
  have hx : A 0 0 * x = A 0 1 := by
    change A 0 0 * (↑u⁻¹ * A 0 1) = _
    have hu : (u : KPGlobalTorusFunctionData.Adeles F) = A 0 0 := (upper_unit A h10).unit_spec
    rw [← hu, ← mul_assoc, Units.mul_inv, one_mul]
  have ht : b.val * KPGlobalTorusFunctionData.N F ζ hζ (-x) ∈ E F ζ hζ := by
    change ∃ D : KPAdelicCoverRestrictedProduct.AdelicGL2 F,
      QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F) D =
        KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ
          (b.val * KPGlobalTorusFunctionData.N F ζ hζ (-x)) ∧ D 1 0 = 0 ∧ D 0 1 = 0
    refine ⟨A * upperRoot F (-x), ?_, upper_diagonal A h10 x hx⟩
    simp only [map_mul, projected_root, hA]
  refine ⟨⟨b.val * KPGlobalTorusFunctionData.N F ζ hζ (-x), ht⟩, x, ?_⟩
  have hn : KPGlobalTorusFunctionData.N F ζ hζ (-x) * KPGlobalTorusFunctionData.N F ζ hζ x = 1 := by
    rw [← KPGlobalTorusFunctionData.N_add, neg_add_cancel]
    exact (KPGlobalTorusFunctionData.Nhom F ζ hζ).map_one
  change b.val = (b.val * KPGlobalTorusFunctionData.N F ζ hζ (-x)) * KPGlobalTorusFunctionData.N F ζ hζ x
  rw [mul_assoc, hn, mul_one]

 theorem upper_units {R : Type*} [CommRing R]
    (A : Matrix.GeneralLinearGroup (Fin 2) R) (h10 : A 1 0 = 0) :
    IsUnit (A 0 0) ∧ IsUnit (A 1 1) := by
  have h : IsUnit (Matrix.det (A : Matrix (Fin 2) (Fin 2) R)) :=
    (Matrix.GeneralLinearGroup.det (n := Fin 2) (R := R) A).isUnit
  have hd : Matrix.det (A : Matrix (Fin 2) (Fin 2) R) = A 0 0 * A 1 1 := by
    simp only [Matrix.det_fin_two, h10, mul_zero, sub_zero]
  exact ⟨isUnit_of_mul_isUnit_left (hd ▸ h), isUnit_of_mul_isUnit_right (hd ▸ h)⟩
 def ratio {R : Type*} [CommRing R]
    (A : Matrix.GeneralLinearGroup (Fin 2) R) (h10 : A 1 0 = 0) : Rˣ :=
  (upper_units A h10).1.unit * ((upper_units A h10).2.unit)⁻¹
private theorem upper_product {R : Type*} [CommRing R]
    (A B : Matrix.GeneralLinearGroup (Fin 2) R) (hA : A 1 0 = 0) (hB : B 1 0 = 0) :
    ((A * B : Matrix.GeneralLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 := by
  simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hA, hB]
private theorem ratio_mul {R : Type*} [CommRing R]
    (A B : Matrix.GeneralLinearGroup (Fin 2) R) (hA : A 1 0 = 0) (hB : B 1 0 = 0) :
    ratio (A * B) (upper_product A B hA hB) = ratio A hA * ratio B hB := by
  have h0 : (upper_units (A * B) (upper_product A B hA hB)).1.unit =
      (upper_units A hA).1.unit * (upper_units B hB).1.unit := by
    apply Units.ext
    simp [IsUnit.unit_spec, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hB]
  have h1 : (upper_units (A * B) (upper_product A B hA hB)).2.unit =
      (upper_units A hA).2.unit * (upper_units B hB).2.unit := by
    apply Units.ext
    simp [IsUnit.unit_spec, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hA]
  simp only [ratio, h0, h1]
  simp only [mul_inv_rev]; ac_rfl
private theorem ratio_eq (A B : KPAdelicCoverRestrictedProduct.AdelicGL2 F)
    (hA : A 1 0 = 0) (hB : B 1 0 = 0)
    (h : QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F) A =
      QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F) B) :
    ratio A hA = ratio B hB := by
  have hm := QuotientGroup.eq.mp h
  obtain ⟨z, hz⟩ := hm
  have he : B = A * Matrix.GeneralLinearGroup.scalar (Fin 2) z := by
    change Matrix.GeneralLinearGroup.scalar (Fin 2) z = A⁻¹ * B at hz
    rw [hz]
    group
  have h0 : (upper_units B hB).1.unit = (upper_units A hA).1.unit * z := by
    apply Units.ext
    simp only [IsUnit.unit_spec, Units.val_mul]
    rw [he]
    simp [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.scalar]
  have h1 : (upper_units B hB).2.unit = (upper_units A hA).2.unit * z := by
    apply Units.ext
    simp only [IsUnit.unit_spec, Units.val_mul]
    rw [he]
    simp [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.scalar]
  simp only [ratio, h0, h1]
  simp [mul_inv_rev, mul_assoc, mul_left_comm, mul_comm]

private theorem root_upper (x : KPGlobalTorusFunctionData.Adeles F) :
    upperRoot F x 1 0 = 0 := by rw [upperRoot_entries]; rfl

 def borelRatio (b : KPGlobalTorusFunctionData.borel F ζ hζ) : KPGlobalTorusFunctionData.Ideles F :=
  ratio (Classical.choose b.property) (Classical.choose_spec b.property).2

private theorem borelRatio_formula (b : KPGlobalTorusFunctionData.borel F ζ hζ)
    (A : KPAdelicCoverRestrictedProduct.AdelicGL2 F)
    (hA : QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F) A =
      KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ b.val) (h10 : A 1 0 = 0) :
    borelRatio F ζ hζ b = ratio A h10 := by
  apply ratio_eq F
  exact (Classical.choose_spec b.property).1.trans hA.symm

 theorem borelRatio_mul (b c : KPGlobalTorusFunctionData.borel F ζ hζ) :
    borelRatio F ζ hζ (b * c) = borelRatio F ζ hζ b * borelRatio F ζ hζ c := by
  let A := Classical.choose b.property
  let B := Classical.choose c.property
  have hA := Classical.choose_spec b.property
  have hB := Classical.choose_spec c.property
  rw [borelRatio_formula F ζ hζ (b * c) (A * B) (by
    change _ = KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ (b.val * c.val)
    exact (map_mul _ A B).trans ((congrArg₂ (fun a b => a * b) hA.1 hB.1).trans (map_mul _ b.val c.val).symm)) (upper_product A B hA.2 hB.2)]
  exact ratio_mul A B hA.2 hB.2

 theorem borel_torus (t : E F ζ hζ) : t.val ∈ KPGlobalTorusFunctionData.borel F ζ hζ := by
  obtain ⟨A, hA, h10, h01⟩ := t.property
  exact ⟨A, hA, h10⟩

 theorem borel_root (x : KPGlobalTorusFunctionData.Adeles F) :
    KPGlobalTorusFunctionData.N F ζ hζ x ∈ KPGlobalTorusFunctionData.borel F ζ hζ :=
  ⟨upperRoot F x, (projected_root F ζ hζ x).symm, root_upper F x⟩

 def borelElement (t : E F ζ hζ) (x : KPGlobalTorusFunctionData.Adeles F) :
    KPGlobalTorusFunctionData.borel F ζ hζ :=
  ⟨t.val * KPGlobalTorusFunctionData.N F ζ hζ x,
    Subgroup.mul_mem _ (borel_torus F ζ hζ t) (borel_root F ζ hζ x)⟩

 theorem borelRatio_torus (t : E F ζ hζ) :
    borelRatio F ζ hζ ⟨t.val, borel_torus F ζ hζ t⟩ = KPGlobalTorusFunctionData.p F ζ hζ t := by
  let A := Classical.choose t.property
  have hA := Classical.choose_spec t.property
  rw [borelRatio_formula F ζ hζ _ A hA.1 hA.2.1]
  apply Units.ext
  have hh := KPGlobalTorusFunctionData.ratio_formula F
    ⟨KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ t.val, t.property⟩ A hA.1 hA.2.1 hA.2.2
  change (ratio A hA.2.1 : KPGlobalTorusFunctionData.Adeles F) =
    ((KPGlobalTorusFunctionData.torusRatio F)
      ⟨KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ t.val, t.property⟩ : KPGlobalTorusFunctionData.Adeles F)
  rw [hh]
  unfold ratio
  simp only [Units.val_mul]

private theorem borelRatio_root (x : KPGlobalTorusFunctionData.Adeles F) :
    borelRatio F ζ hζ ⟨KPGlobalTorusFunctionData.N F ζ hζ x, borel_root F ζ hζ x⟩ = 1 := by
  rw [borelRatio_formula F ζ hζ _ (upperRoot F x) (projected_root F ζ hζ x).symm (root_upper F x)]
  have h0 : (upper_units (upperRoot F x) (root_upper F x)).1.unit = 1 := by
    apply Units.ext
    simp only [IsUnit.unit_spec, upperRoot_entries, Units.val_one]
    rfl
  have h1 : (upper_units (upperRoot F x) (root_upper F x)).2.unit = 1 := by
    apply Units.ext
    simp only [IsUnit.unit_spec, upperRoot_entries, Units.val_one]
    rfl
  simp only [ratio, h0, h1, inv_one, mul_one]

private theorem borelRatio_element (t : E F ζ hζ) (x : KPGlobalTorusFunctionData.Adeles F) :
    borelRatio F ζ hζ (borelElement F ζ hζ t x) = KPGlobalTorusFunctionData.p F ζ hζ t := by
  change borelRatio F ζ hζ (⟨t.val, borel_torus F ζ hζ t⟩ *
    ⟨KPGlobalTorusFunctionData.N F ζ hζ x, borel_root F ζ hζ x⟩) = _
  rw [borelRatio_mul, borelRatio_torus, borelRatio_root, mul_one]

 def borelRatioHom : KPGlobalTorusFunctionData.borel F ζ hζ →* KPGlobalTorusFunctionData.Ideles F where
  toFun := borelRatio F ζ hζ
  map_one' := by
    have h := borelRatio_torus F ζ hζ 1
    have he : (⟨(1 : E F ζ hζ).val, borel_torus F ζ hζ 1⟩ : KPGlobalTorusFunctionData.borel F ζ hζ) = 1 := Subtype.ext rfl
    rw [he, map_one] at h
    exact h
  map_mul' := borelRatio_mul F ζ hζ

 def borelDelta : KPGlobalTorusFunctionData.borel F ζ hζ →* (ℝ≥0)ˣ :=
  (KPGlobalTorusFunctionData.ideleAbs F).comp (borelRatioHom F ζ hζ)

private theorem borelDelta_element (t : E F ζ hζ) (x : KPGlobalTorusFunctionData.Adeles F) :
    borelDelta F ζ hζ (borelElement F ζ hζ t x) = KPGlobalTorusFunctionData.delta F ζ hζ t := by
  change KPGlobalTorusFunctionData.ideleAbs F (borelRatio F ζ hζ (borelElement F ζ hζ t x)) = _
  rw [borelRatio_element]
  rfl

structure IwasawaData where
  K : Subgroup (G F ζ hζ)
  compact : IsCompact (K : Set (G F ζ hζ))
  decomposition : ∀ g : G F ζ hζ,
    ∃ (t : E F ζ hζ) (x : KPGlobalTorusFunctionData.Adeles F) (k : K),
      g = (t.val * KPGlobalTorusFunctionData.N F ζ hζ x) * k.val
  overlap : ∀ (t : E F ζ hζ) (x : KPGlobalTorusFunctionData.Adeles F),
    t.val * KPGlobalTorusFunctionData.N F ζ hζ x ∈ K →
      KPGlobalTorusFunctionData.delta F ζ hζ t = 1

def iwasawaNorm (D : IwasawaData F ζ hζ) (g : G F ζ hζ) : (ℝ≥0)ˣ :=
  KPGlobalTorusFunctionData.delta F ζ hζ (Classical.choose (D.decomposition g))

 theorem iwasawaNorm_formula (D : IwasawaData F ζ hζ)
    (t : E F ζ hζ) (x : KPGlobalTorusFunctionData.Adeles F) (k : D.K) :
    iwasawaNorm F ζ hζ D ((t.val * KPGlobalTorusFunctionData.N F ζ hζ x) * k.val) =
      KPGlobalTorusFunctionData.delta F ζ hζ t := by
  let g := (t.val * KPGlobalTorusFunctionData.N F ζ hζ x) * k.val
  let u := Classical.choose (D.decomposition g)
  let y := Classical.choose (Classical.choose_spec (D.decomposition g))
  let l := Classical.choose (Classical.choose_spec (Classical.choose_spec (D.decomposition g)))
  have hl : g = (u.val * KPGlobalTorusFunctionData.N F ζ hζ y) * l.val :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (D.decomposition g)))
  let b := borelElement F ζ hζ u y
  let c := borelElement F ζ hζ t x
  have he : (b⁻¹ * c).val = l.val * k.val⁻¹ := by
    have h : c.val * k.val = b.val * l.val := hl
    change b.val⁻¹ * c.val = _
    calc
      b.val⁻¹ * c.val = b.val⁻¹ * ((c.val * k.val) * k.val⁻¹) := by group
      _ = b.val⁻¹ * ((b.val * l.val) * k.val⁻¹) := by rw [h]
      _ = l.val * k.val⁻¹ := by group
  obtain ⟨v, z, hv⟩ := actual_borel_factorization F ζ hζ (b⁻¹ * c)
  have hK : v.val * KPGlobalTorusFunctionData.N F ζ hζ z ∈ D.K := by
    rw [← hv, he]
    exact D.K.mul_mem l.property (D.K.inv_mem k.property)
  have hd : borelDelta F ζ hζ (b⁻¹ * c) = 1 := by
    have hb : b⁻¹ * c = borelElement F ζ hζ v z := Subtype.ext hv
    rw [hb, borelDelta_element]
    exact D.overlap v z hK
  rw [map_mul, map_inv] at hd
  have hb := borelDelta_element F ζ hζ u y
  have hc := borelDelta_element F ζ hζ t x
  change (borelDelta F ζ hζ b)⁻¹ * borelDelta F ζ hζ c = 1 at hd
  rw [hb, hc] at hd
  change KPGlobalTorusFunctionData.delta F ζ hζ u = KPGlobalTorusFunctionData.delta F ζ hζ t
  exact inv_mul_eq_one.mp hd

theorem iwasawaNorm_right_compact (D : IwasawaData F ζ hζ)
    (g : G F ζ hζ) (k : D.K) :
    iwasawaNorm F ζ hζ D (g * k.val) = iwasawaNorm F ζ hζ D g := by
  obtain ⟨t, x, l, rfl⟩ := D.decomposition g
  have he : ((t.val * KPGlobalTorusFunctionData.N F ζ hζ x) * l.val) * k.val =
      (t.val * KPGlobalTorusFunctionData.N F ζ hζ x) * (l * k).val := by
    simp [mul_assoc]
  rw [he, iwasawaNorm_formula, iwasawaNorm_formula]

theorem iwasawaNorm_borel_mul (D : IwasawaData F ζ hζ)
    (t : E F ζ hζ) (x : KPGlobalTorusFunctionData.Adeles F) (g : G F ζ hζ) :
    iwasawaNorm F ζ hζ D ((t.val * KPGlobalTorusFunctionData.N F ζ hζ x) * g) =
      KPGlobalTorusFunctionData.delta F ζ hζ t * iwasawaNorm F ζ hζ D g := by
  obtain ⟨u, y, k, rfl⟩ := D.decomposition g
  let b := borelElement F ζ hζ t x * borelElement F ζ hζ u y
  obtain ⟨v, z, hv⟩ := actual_borel_factorization F ζ hζ b
  have hd : KPGlobalTorusFunctionData.delta F ζ hζ v =
      KPGlobalTorusFunctionData.delta F ζ hζ t * KPGlobalTorusFunctionData.delta F ζ hζ u := by
    have hb : b = borelElement F ζ hζ v z := Subtype.ext hv
    have hm := (borelDelta F ζ hζ).map_mul (borelElement F ζ hζ t x) (borelElement F ζ hζ u y)
    change borelDelta F ζ hζ b = _ at hm
    rw [hb, borelDelta_element, borelDelta_element, borelDelta_element] at hm
    exact hm
  have he : (t.val * KPGlobalTorusFunctionData.N F ζ hζ x) *
      ((u.val * KPGlobalTorusFunctionData.N F ζ hζ y) * k.val) =
      (v.val * KPGlobalTorusFunctionData.N F ζ hζ z) * k.val := by
    rw [← hv]
    change _ = ((t.val * KPGlobalTorusFunctionData.N F ζ hζ x) *
      (u.val * KPGlobalTorusFunctionData.N F ζ hζ y)) * k.val
    exact (mul_assoc _ _ _).symm
  rw [he, iwasawaNorm_formula, iwasawaNorm_formula, hd]

theorem iwasawaNorm_compact (D : IwasawaData F ζ hζ) (k : D.K) :
    iwasawaNorm F ζ hζ D k.val = 1 := by
  have hn : KPGlobalTorusFunctionData.N F ζ hζ 0 = 1 :=
    (KPGlobalTorusFunctionData.Nhom F ζ hζ).map_one
  have h := iwasawaNorm_formula F ζ hζ D 1 0 k
  simpa [hn] using h

end
end DedekindZetaZeroFree.KPGlobalTorusBorelTwistCompatibility

section

open scoped NumberField Classical NNReal BigOperators Pointwise
open NumberField IsDedekindDomain MeasureTheory

namespace DedekindZetaZeroFree.KPGlobalTorusBorelTwistCompatibility
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 2000
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 100000

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

attribute [local instance] smoothTopology inducedFunctionsAddGroup inducedLevelAddGroup
  inducedAddGroup inducedTop compactTop inducedLevelTop

 theorem normPower_entire (t : E F ζ hζ) :
    Differentiable ℂ (fun s => normPower F ζ hζ s t) := by
  exact Complex.differentiable_exp.comp (differentiable_id.mul_const _)

def normTwist (P : Polarization F ζ hζ) (s : ℂ) :
    Smooth F ζ hζ P ≃L[ℂ] Smooth F ζ hζ (twist F ζ hζ P s) := by
  exact KPGlobalTorusBorelNormTwistTransport.normTwist F ζ hζ P s

 theorem normTwist_formula (P : Polarization F ζ hζ) (s : ℂ)
    (f : Smooth F ζ hζ P) (t : E F ζ hζ) :
    (normTwist F ζ hζ P s f).val.val t = normPower F ζ hζ s t * f.val.val t := by
  exact KPGlobalTorusBorelNormTwistTransport.normTwist_formula F ζ hζ P s f t

 theorem normTwist_inverse_formula (P : Polarization F ζ hζ) (s : ℂ)
    (f : Smooth F ζ hζ (twist F ζ hζ P s)) (t : E F ζ hζ) :
    ((normTwist F ζ hζ P s).symm f).val.val t =
      normPower F ζ hζ (-s) t * f.val.val t := by
  have hf := normTwist_formula F ζ hζ P s ((normTwist F ζ hζ P s).symm f) t
  rw [ContinuousLinearEquiv.apply_symm_apply] at hf
  rw [normPower_neg, hf]
  have hn : normPower F ζ hζ s t ≠ 0 := Complex.exp_ne_zero _
  rw [← mul_assoc, inv_mul_cancel₀ hn, one_mul]

private theorem normTwist_rightAction (P : Polarization F ζ hζ) (s : ℂ)
    (a : E F ζ hζ) (f : Smooth F ζ hζ P) :
    KPGlobalTorusPeriodizationInverse.rightAction F ζ hζ (twist F ζ hζ P s) a
        (normTwist F ζ hζ P s f) =
      normPower F ζ hζ s a • normTwist F ζ hζ P s
        (KPGlobalTorusPeriodizationInverse.rightAction F ζ hζ P a f) := by
  apply Subtype.ext
  apply Subtype.ext
  funext t
  change _ = normPower F ζ hζ s a * _
  simp only [KPGlobalTorusPeriodizationInverse.rightAction_formula, normTwist_formula,
    normPower_mul]
  ring

abbrev productModel (C : ModelData F ζ hζ) :=
  KPGlobalTorusPeriodizationInverse.productModel F ζ hζ C
abbrev Rational (s : ℂ) := Smooth F ζ hζ (twist F ζ hζ (rationalModel F ζ hζ) s)
abbrev Product (C : ModelData F ζ hζ) (s : ℂ) :=
  Smooth F ζ hζ (twist F ζ hζ (productModel F ζ hζ C) s)

def twistedP (C : ModelData F ζ hζ) (s : ℂ) :
    Product F ζ hζ C s →L[ℂ] Rational F ζ hζ s :=
  (normTwist F ζ hζ (rationalModel F ζ hζ) s).toContinuousLinearMap.comp
    ((KPGlobalTorusPeriodizationInverse.periodization F ζ hζ C).comp
      (normTwist F ζ hζ (productModel F ζ hζ C) s).symm.toContinuousLinearMap)

def twistedQ (C : ModelData F ζ hζ) (s : ℂ) :
    Rational F ζ hζ s →L[ℂ] Product F ζ hζ C s :=
  (normTwist F ζ hζ (productModel F ζ hζ C) s).toContinuousLinearMap.comp
    ((KPGlobalTorusPeriodizationInverse.averaging F ζ hζ C).comp
      (normTwist F ζ hζ (rationalModel F ζ hζ) s).symm.toContinuousLinearMap)

 theorem twistedP_twistedQ (C : ModelData F ζ hζ) (s : ℂ) (f : Rational F ζ hζ s) :
    twistedP F ζ hζ C s (twistedQ F ζ hζ C s f) = f := by
  simp only [twistedP, twistedQ, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
  rw [KPGlobalTorusPeriodizationInverse.periodization_averaging F ζ hζ C]
  exact ContinuousLinearEquiv.apply_symm_apply _ _

 theorem twistedQ_twistedP (C : ModelData F ζ hζ) (s : ℂ) (f : Product F ζ hζ C s) :
    twistedQ F ζ hζ C s (twistedP F ζ hζ C s f) = f := by
  simp only [twistedP, twistedQ, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
  rw [KPGlobalTorusPeriodizationInverse.averaging_periodization F ζ hζ C]
  exact ContinuousLinearEquiv.apply_symm_apply _ _

 theorem twistedP_transport (C : ModelData F ζ hζ) (s : ℂ)
    (f : Smooth F ζ hζ (productModel F ζ hζ C)) :
    twistedP F ζ hζ C s (normTwist F ζ hζ (productModel F ζ hζ C) s f) =
      normTwist F ζ hζ (rationalModel F ζ hζ) s
        (KPGlobalTorusPeriodizationInverse.periodization F ζ hζ C f) := by
  simp [twistedP]

 theorem twistedQ_transport (C : ModelData F ζ hζ) (s : ℂ)
    (f : Smooth F ζ hζ (rationalModel F ζ hζ)) :
    twistedQ F ζ hζ C s (normTwist F ζ hζ (rationalModel F ζ hζ) s f) =
      normTwist F ζ hζ (productModel F ζ hζ C) s
        (KPGlobalTorusPeriodizationInverse.averaging F ζ hζ C f) := by
  simp [twistedQ]

 theorem twistedP_intertwines (C : ModelData F ζ hζ) (s : ℂ)
    (a : E F ζ hζ) (f : Product F ζ hζ C s) :
    twistedP F ζ hζ C s
        (KPGlobalTorusPeriodizationInverse.rightAction F ζ hζ
          (twist F ζ hζ (productModel F ζ hζ C) s) a f) =
      KPGlobalTorusPeriodizationInverse.rightAction F ζ hζ
        (twist F ζ hζ (rationalModel F ζ hζ) s) a (twistedP F ζ hζ C s f) := by
  obtain ⟨u, rfl⟩ := (normTwist F ζ hζ (productModel F ζ hζ C) s).surjective f
  rw [normTwist_rightAction, map_smul, twistedP_transport, twistedP_transport,
    normTwist_rightAction, KPGlobalTorusPeriodizationInverse.periodization_intertwines]

 theorem twistedQ_intertwines (C : ModelData F ζ hζ) (s : ℂ)
    (a : E F ζ hζ) (f : Rational F ζ hζ s) :
    twistedQ F ζ hζ C s
        (KPGlobalTorusPeriodizationInverse.rightAction F ζ hζ
          (twist F ζ hζ (rationalModel F ζ hζ) s) a f) =
      KPGlobalTorusPeriodizationInverse.rightAction F ζ hζ
        (twist F ζ hζ (productModel F ζ hζ C) s) a (twistedQ F ζ hζ C s f) := by
  obtain ⟨u, rfl⟩ := (normTwist F ζ hζ (rationalModel F ζ hζ) s).surjective f
  rw [normTwist_rightAction, map_smul, twistedQ_transport, twistedQ_transport,
    normTwist_rightAction, KPGlobalTorusPeriodizationInverse.averaging_intertwines]

 theorem twistedP_rational_formula (C : ModelData F ζ hζ) (s : ℂ)
    (r : KPGlobalTorusPeriodizationInverse.PeriodizationRepresentatives F ζ hζ C)
    (hr : ∀ a, ∃ y : Fˣ, r.lift a = KPGlobalTorusPeriodizationInverse.rationalLift F ζ hζ y)
    (f : Product F ζ hζ C s) (t : E F ζ hζ) :
    (twistedP F ζ hζ C s f).val.val t = ∑' a, f.val.val ((r.lift a).val * t) := by
  change (normTwist F ζ hζ (rationalModel F ζ hζ) s
    (KPGlobalTorusPeriodizationInverse.periodization F ζ hζ C
      ((normTwist F ζ hζ (productModel F ζ hζ C) s).symm f))).val.val t = _
  rw [normTwist_formula, KPGlobalTorusPeriodizationInverse.periodization_rational_formula
    F ζ hζ C r hr, ← tsum_mul_left]
  apply tsum_congr
  intro a
  rw [normTwist_inverse_formula, normPower_mul]
  obtain ⟨y, hy⟩ := hr a
  have hn : normPower F ζ hζ (-s) (r.lift a).val = 1 := by
    rw [hy]
    simp [KPGlobalTorusPeriodizationInverse.rationalLift, normPower, delta_rational]
  rw [hn, one_mul, normPower_neg]
  have ht : normPower F ζ hζ s t ≠ 0 := Complex.exp_ne_zero _
  rw [← mul_assoc, mul_inv_cancel₀ ht, one_mul]

def twistedIntegrand (C : ModelData F ζ hζ) (s : ℂ)
    (r : KPGlobalTorusPeriodizationInverse.AveragingRepresentatives F ζ hζ C)
    (f : Rational F ζ hζ s) (t : E F ζ hζ)
    (x : KPGlobalTorusPeriodizationInverse.CompactIndex F ζ hζ C) : ℂ :=
  (((twist F ζ hζ (productModel F ζ hζ C) s).character (r.lift x))⁻¹ : ℂˣ) *
    f.val.val ((r.lift x).val * t)

private theorem twistedIntegrand_transport (C : ModelData F ζ hζ) (s : ℂ)
    (r : KPGlobalTorusPeriodizationInverse.AveragingRepresentatives F ζ hζ C)
    (f : Rational F ζ hζ s) (t : E F ζ hζ)
    (x : KPGlobalTorusPeriodizationInverse.CompactIndex F ζ hζ C) :
    twistedIntegrand F ζ hζ C s r f t x = normPower F ζ hζ s t *
      KPGlobalTorusPeriodizationInverse.averagingIntegrand F ζ hζ C r
        ((normTwist F ζ hζ (rationalModel F ζ hζ) s).symm f) t x := by
  have hf := normTwist_formula F ζ hζ (rationalModel F ζ hζ) s
    ((normTwist F ζ hζ (rationalModel F ζ hζ) s).symm f) ((r.lift x).val * t)
  rw [ContinuousLinearEquiv.apply_symm_apply] at hf
  unfold twistedIntegrand KPGlobalTorusPeriodizationInverse.averagingIntegrand
  rw [hf, normPower_mul]
  simp only [twist]
  unfold normCharacter
  change ((((productModel F ζ hζ C).character (r.lift x) *
      Units.mk0 (normPower F ζ hζ s (r.lift x).val) (Complex.exp_ne_zero _))⁻¹ : ℂˣ) : ℂ) * _ = _
  simp only [mul_inv_rev, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
  have hn := Complex.exp_ne_zero
    (s * (Real.log (((KPGlobalTorusFunctionData.delta F ζ hζ (r.lift x).val : ℝ≥0) : ℝ)) : ℂ))
  change normPower F ζ hζ s (r.lift x).val ≠ 0 at hn
  field_simp
  simp only [productModel, KPGlobalTorusPeriodizationInverse.productModel]
  change normPower F ζ hζ s (r.lift x).val * normPower F ζ hζ s t *
      ((normTwist F ζ hζ (rationalModel F ζ hζ) s).symm f).val.val ((r.lift x).val * t) * _ =
    normPower F ζ hζ s (r.lift x).val * _ * normPower F ζ hζ s t *
      ((normTwist F ζ hζ (rationalModel F ζ hζ) s).symm f).val.val ((r.lift x).val * t)
  ring_nf
  rfl

 theorem twistedIntegrand_independent (C : ModelData F ζ hζ) (s : ℂ)
    (r r' : KPGlobalTorusPeriodizationInverse.AveragingRepresentatives F ζ hζ C)
    (f : Rational F ζ hζ s) (t : E F ζ hζ) :
    twistedIntegrand F ζ hζ C s r f t = twistedIntegrand F ζ hζ C s r' f t := by
  funext x
  simp only [twistedIntegrand_transport]
  rw [KPGlobalTorusPeriodizationInverse.averagingIntegrand_independent F ζ hζ C r r']

 theorem twistedIntegrand_integrable (C : ModelData F ζ hζ) (s : ℂ)
    (r : KPGlobalTorusPeriodizationInverse.AveragingRepresentatives F ζ hζ C)
    (f : Rational F ζ hζ s) (t : E F ζ hζ) :
    Integrable (twistedIntegrand F ζ hζ C s r f t)
      (KPGlobalTorusPeriodizationInverse.probabilityHaar F ζ hζ C) := by
  have he : twistedIntegrand F ζ hζ C s r f t = (fun x => normPower F ζ hζ s t *
      KPGlobalTorusPeriodizationInverse.averagingIntegrand F ζ hζ C r
        ((normTwist F ζ hζ (rationalModel F ζ hζ) s).symm f) t x) := by
    funext x
    exact twistedIntegrand_transport F ζ hζ C s r f t x
  rw [he]
  exact (KPGlobalTorusPeriodizationInverse.averagingIntegrand_integrable F ζ hζ C r
    ((normTwist F ζ hζ (rationalModel F ζ hζ) s).symm f) t).const_mul _

 theorem twistedQ_formula (C : ModelData F ζ hζ) (s : ℂ)
    (r : KPGlobalTorusPeriodizationInverse.AveragingRepresentatives F ζ hζ C)
    (f : Rational F ζ hζ s) (t : E F ζ hζ) :
    (twistedQ F ζ hζ C s f).val.val t =
      ∫ x, twistedIntegrand F ζ hζ C s r f t
        x ∂KPGlobalTorusPeriodizationInverse.probabilityHaar F ζ hζ C := by
  simp only [twistedQ, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    normTwist_formula, twistedIntegrand_transport]
  rw [KPGlobalTorusPeriodizationInverse.averaging_formula F ζ hζ C r, integral_const_mul]

def borelP (C : ModelData F ζ hζ) (s : ℂ) :
    Induced F ζ hζ (twist F ζ hζ (productModel F ζ hζ C) s) →L[ℂ]
      Induced F ζ hζ (twist F ζ hζ (rationalModel F ζ hζ) s) := by
  exact KPGlobalTorusBorelNormTwistTransport.borelP F ζ hζ C s

def borelQ (C : ModelData F ζ hζ) (s : ℂ) :
    Induced F ζ hζ (twist F ζ hζ (rationalModel F ζ hζ) s) →L[ℂ]
      Induced F ζ hζ (twist F ζ hζ (productModel F ζ hζ C) s) := by
  exact KPGlobalTorusBorelNormTwistTransport.borelQ F ζ hζ C s

 theorem borelP_fiberwise (C : ModelData F ζ hζ) (s : ℂ)
    (f : Induced F ζ hζ (twist F ζ hζ (productModel F ζ hζ C) s)) (g : G F ζ hζ) :
    (borelP F ζ hζ C s f).val.val g = twistedP F ζ hζ C s (f.val.val g) := by
  exact KPGlobalTorusBorelNormTwistTransport.borelP_fiberwise F ζ hζ C s f g

 theorem borelQ_fiberwise (C : ModelData F ζ hζ) (s : ℂ)
    (f : Induced F ζ hζ (twist F ζ hζ (rationalModel F ζ hζ) s)) (g : G F ζ hζ) :
    (borelQ F ζ hζ C s f).val.val g = twistedQ F ζ hζ C s (f.val.val g) := by
  exact KPGlobalTorusBorelNormTwistTransport.borelQ_fiberwise F ζ hζ C s f g

 theorem borelP_borelQ (C : ModelData F ζ hζ) (s : ℂ)
    (f : Induced F ζ hζ (twist F ζ hζ (rationalModel F ζ hζ) s)) :
    borelP F ζ hζ C s (borelQ F ζ hζ C s f) = f := by
  apply Subtype.ext
  apply Subtype.ext
  funext g
  rw [borelP_fiberwise, borelQ_fiberwise, twistedP_twistedQ]

 theorem borelQ_borelP (C : ModelData F ζ hζ) (s : ℂ)
    (f : Induced F ζ hζ (twist F ζ hζ (productModel F ζ hζ C) s)) :
    borelQ F ζ hζ C s (borelP F ζ hζ C s f) = f := by
  apply Subtype.ext
  apply Subtype.ext
  funext g
  rw [borelQ_fiberwise, borelP_fiberwise, twistedQ_twistedP]

private def finiteConj (a : G F ζ hζ) :
    KPGlobalTorusFunctionData.finitePart F ζ hζ ≃ₜ KPGlobalTorusFunctionData.finitePart F ζ hζ := by
  letI := finitePart_normal F ζ hζ
  letI := (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
  refine ⟨(MulAut.conjNormal a).toEquiv, ?_, ?_⟩
  · apply Continuous.subtype_mk
    change Continuous (fun x : KPGlobalTorusFunctionData.finitePart F ζ hζ => a * x.val * a⁻¹)
    exact (continuous_const.mul continuous_subtype_val).mul continuous_const
  · apply Continuous.subtype_mk
    have he : (MulAut.conjNormal (H := KPGlobalTorusFunctionData.finitePart F ζ hζ) a).symm = MulAut.conjNormal a⁻¹ := by
      change (MulAut.conjNormal (H := KPGlobalTorusFunctionData.finitePart F ζ hζ) a)⁻¹ = _
      rw [map_inv]
    change Continuous (fun x : KPGlobalTorusFunctionData.finitePart F ζ hζ => ((MulAut.conjNormal a).symm x).val)
    rw [he]
    simp only [MulAut.conjNormal_apply, inv_inv]
    exact (continuous_const.mul continuous_subtype_val).mul continuous_const

private def conjLevel (a : G F ζ hζ) (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) :
    KPGlobalTorusFunctionData.FiniteLevel F ζ hζ := by
  letI := finitePart_normal F ζ hζ
  exact ⟨J.toOpenSubgroup.comap (MulAut.conjNormal a⁻¹).toMonoidHom (by
      change Continuous (finiteConj F ζ hζ a⁻¹)
      exact (finiteConj F ζ hζ a⁻¹).continuous),
    (finiteConj F ζ hζ a⁻¹).isCompact_preimage.mpr J.isCompact⟩

 def inducedFunctionsTranslation (P : Polarization F ζ hζ) :
    Representation ℂ (G F ζ hζ) (InducedFunctions F ζ hζ P) where
  toFun a :=
    { toFun := fun f => ⟨fun g => f.val (g * a), by
        intro t x g
        simpa only [mul_assoc] using f.property t x (g * a)⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  map_one' := by ext f g; simp
  map_mul' := by intros; ext f g; simp [mul_assoc]

private theorem induced_translate_level (P : Polarization F ζ hζ)
    (a : G F ζ hζ) (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
    (f : InducedFunctions F ζ hζ P) (hf : f ∈ InducedLevel F ζ hζ P J) :
    inducedFunctionsTranslation F ζ hζ P a f ∈
      InducedLevel F ζ hζ P (conjLevel F ζ hζ a J) := by
  constructor
  · intro g
    change ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z => (f.val ((groupArchChart F ζ hζ z * g) * a)).val.val 1) _
    simpa only [mul_assoc] using hf.1 (g * a)
  · intro g j
    have hj : a⁻¹ * j.val * a ∈ KPGlobalTorusFunctionData.globalLevel F ζ hζ J := by
      obtain ⟨k, hk, he⟩ := j.property
      have hk' : a⁻¹ * k.val * a ∈ KPGlobalTorusFunctionData.globalLevel F ζ hζ J := by
        letI := finitePart_normal F ζ hζ
        apply Subgroup.mem_map.mpr
        exact ⟨MulAut.conjNormal a⁻¹ k, hk, by simp only [Subgroup.subtype_apply, MulAut.conjNormal_apply, inv_inv]⟩
      change k.val = j.val at he
      rw [← he]
      exact hk'
    have hh := hf.2 (g * a) ⟨a⁻¹ * j.val * a, hj⟩
    change f.val ((g * j.val) * a) = f.val (g * a)
    have he : (g * a) * (a⁻¹ * j.val * a) = (g * j.val) * a := by group
    change f.val ((g * a) * (a⁻¹ * j.val * a)) = f.val (g * a) at hh
    rwa [he] at hh

 theorem induced_translate_union (P : Polarization F ζ hζ) (a : G F ζ hζ)
    (f : InducedFunctions F ζ hζ P) (hf : f ∈ Induced F ζ hζ P) :
    inducedFunctionsTranslation F ζ hζ P a f ∈ Induced F ζ hζ P := by
  have hle : Induced F ζ hζ P ≤ (Induced F ζ hζ P).comap
      (inducedFunctionsTranslation F ζ hζ P a) := by
    apply iSup_le
    intro J x hx
    exact Submodule.mem_iSup_of_mem (conjLevel F ζ hζ a J)
      (induced_translate_level F ζ hζ P a J x hx)
  exact hle hf

def inducedRightAction (P : Polarization F ζ hζ) :
    Representation ℂ (G F ζ hζ) (Induced F ζ hζ P) where
  toFun a := (inducedFunctionsTranslation F ζ hζ P a).restrict
    (induced_translate_union F ζ hζ P a)
  map_one' := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    apply Subtype.ext
    funext g
    change f.val.val (g * 1) = f.val.val g
    exact congrArg f.val.val (mul_one g)
  map_mul' a b := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    apply Subtype.ext
    funext g
    change f.val.val (g * (a * b)) = f.val.val ((g * a) * b)
    exact congrArg f.val.val (mul_assoc g a b).symm

 theorem inducedRightAction_formula (P : Polarization F ζ hζ)
    (a g : G F ζ hζ) (f : Induced F ζ hζ P) :
    (inducedRightAction F ζ hζ P a f).val.val g = f.val.val (g * a) := by rfl

 theorem borelP_intertwines (C : ModelData F ζ hζ) (s : ℂ) (a : G F ζ hζ)
    (f : Induced F ζ hζ (twist F ζ hζ (productModel F ζ hζ C) s)) :
    borelP F ζ hζ C s
        (inducedRightAction F ζ hζ (twist F ζ hζ (productModel F ζ hζ C) s) a f) =
      inducedRightAction F ζ hζ (twist F ζ hζ (rationalModel F ζ hζ) s) a
        (borelP F ζ hζ C s f) := by
  apply Subtype.ext
  apply Subtype.ext
  funext g
  simp only [borelP_fiberwise, inducedRightAction_formula]

 theorem borelQ_intertwines (C : ModelData F ζ hζ) (s : ℂ) (a : G F ζ hζ)
    (f : Induced F ζ hζ (twist F ζ hζ (rationalModel F ζ hζ) s)) :
    borelQ F ζ hζ C s
        (inducedRightAction F ζ hζ (twist F ζ hζ (rationalModel F ζ hζ) s) a f) =
      inducedRightAction F ζ hζ (twist F ζ hζ (productModel F ζ hζ C) s) a
        (borelQ F ζ hζ C s f) := by
  apply Subtype.ext
  apply Subtype.ext
  funext g
  simp only [borelQ_fiberwise, inducedRightAction_formula]

 theorem induced_smooth (P : Polarization F ζ hζ)
    (f : Induced F ζ hζ P) (g : G F ζ hζ) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z => (f.val.val (groupArchChart F ζ hζ z * g)).val.val 1)
      (groupArchDomain F) := by
  have hf := f.property
  change f.val ∈ ⨆ J, InducedLevel F ζ hζ P J at hf
  exact Submodule.iSup_induction (motive := fun x : InducedFunctions F ζ hζ P =>
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z => (x.val (groupArchChart F ζ hζ z * g)).val.val 1)
      (groupArchDomain F)) (fun J => InducedLevel F ζ hζ P J) hf
      (fun J x hx => hx.1 g) contDiffOn_const (fun x y hx hy => hx.add hy)

 theorem induced_mem_level (P : Polarization F ζ hζ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) (f : Induced F ζ hζ P)
    (hf : ∀ (g : G F ζ hζ) (j : KPGlobalTorusFunctionData.globalLevel F ζ hζ J),
      f.val.val (g * j.val) = f.val.val g) :
    f.val ∈ InducedLevel F ζ hζ P J :=
  ⟨induced_smooth F ζ hζ P f, hf⟩

 def inducedLevelMap (P Q : Polarization F ζ hζ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
    (m : Induced F ζ hζ P →ₗ[ℂ] Induced F ζ hζ Q)
    (hm : ∀ f : InducedLevel F ζ hζ P J, ∀ (g : G F ζ hζ)
      (j : KPGlobalTorusFunctionData.globalLevel F ζ hζ J),
      (m (inducedStageInclusion F ζ hζ P J f)).val.val (g * j.val) =
      (m (inducedStageInclusion F ζ hζ P J f)).val.val g) :
    InducedLevel F ζ hζ P J →ₗ[ℂ] InducedLevel F ζ hζ Q J :=
  ((Induced F ζ hζ Q).subtype.comp (m.comp (inducedStageInclusion F ζ hζ P J))).codRestrict
    (InducedLevel F ζ hζ Q J) (fun f =>
      induced_mem_level F ζ hζ Q J (m (inducedStageInclusion F ζ hζ P J f)) (hm f))

def borelPLevel (C : ModelData F ζ hζ) (s : ℂ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) :
    InducedLevel F ζ hζ (twist F ζ hζ (productModel F ζ hζ C) s) J →ₗ[ℂ]
      InducedLevel F ζ hζ (twist F ζ hζ (rationalModel F ζ hζ) s) J :=
  inducedLevelMap F ζ hζ (twist F ζ hζ (productModel F ζ hζ C) s)
    (twist F ζ hζ (rationalModel F ζ hζ) s) J (borelP F ζ hζ C s).toLinearMap (by
    intro f g j
    let f' := inducedStageInclusion F ζ hζ (twist F ζ hζ (productModel F ζ hζ C) s) J f
    exact (borelP_fiberwise F ζ hζ C s f' (g * j.val)).trans
      ((congrArg (twistedP F ζ hζ C s) (f.property.2 g j)).trans
        (borelP_fiberwise F ζ hζ C s f' g).symm))

def borelQLevel (C : ModelData F ζ hζ) (s : ℂ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) :
    InducedLevel F ζ hζ (twist F ζ hζ (rationalModel F ζ hζ) s) J →ₗ[ℂ]
      InducedLevel F ζ hζ (twist F ζ hζ (productModel F ζ hζ C) s) J :=
  inducedLevelMap F ζ hζ (twist F ζ hζ (rationalModel F ζ hζ) s)
    (twist F ζ hζ (productModel F ζ hζ C) s) J (borelQ F ζ hζ C s).toLinearMap (by
    intro f g j
    let f' := inducedStageInclusion F ζ hζ (twist F ζ hζ (rationalModel F ζ hζ) s) J f
    exact (borelQ_fiberwise F ζ hζ C s f' (g * j.val)).trans
      ((congrArg (twistedQ F ζ hζ C s) (f.property.2 g j)).trans
        (borelQ_fiberwise F ζ hζ C s f' g).symm))

 theorem borelPLevel_formula (C : ModelData F ζ hζ) (s : ℂ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
    (f : InducedLevel F ζ hζ (twist F ζ hζ (productModel F ζ hζ C) s) J) (g : G F ζ hζ) :
    (borelPLevel F ζ hζ C s J f).val.val g = twistedP F ζ hζ C s (f.val.val g) := by
  exact borelP_fiberwise F ζ hζ C s
    (inducedStageInclusion F ζ hζ _ J f) g

 theorem borelQLevel_formula (C : ModelData F ζ hζ) (s : ℂ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
    (f : InducedLevel F ζ hζ (twist F ζ hζ (rationalModel F ζ hζ) s) J) (g : G F ζ hζ) :
    (borelQLevel F ζ hζ C s J f).val.val g = twistedQ F ζ hζ C s (f.val.val g) := by
  exact borelQ_fiberwise F ζ hζ C s
    (inducedStageInclusion F ζ hζ _ J f) g

theorem inducedStageContinuous (P : Polarization F ζ hζ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) :
    @Continuous _ _ (inducedLevelTopology F ζ hζ P J) (inducedTopology F ζ hζ P)
      (inducedStageInclusion F ζ hζ P J) := by
  letI := inducedLevelTopology F ζ hζ P J
  have hp : WithSeminorms (fun i : G F ζ hζ × ℕ × KPGlobalTorusFunctionData.JetCompact (groupArchDomain F) =>
      inducedJet F ζ hζ P J i.1 i.2.1 i.2.2) := ⟨rfl⟩
  letI := hp.isTopologicalAddGroup
  have hq : WithSeminorms (fun q : inducedFinalSeminorms F ζ hζ P => q.val) := ⟨rfl⟩
  apply WithSeminorms.continuous_of_continuous_comp
    (𝕝 := ℂ) (𝕝₂ := ℂ) (τ₁₂ := RingHom.id ℂ) hq
    (inducedStageInclusion F ζ hζ P J)
  intro q
  exact q.property J

private def unionJetBound (P : Polarization F ζ hζ)
    (g : G F ζ hζ) (n : ℕ)
    (K : KPGlobalTorusFunctionData.JetCompact (groupArchDomain F))
    (f : Induced F ζ hζ P) : ℝ :=
  sSup ((fun z => ‖iteratedFDerivWithin ℝ n
    (fun y => (f.val.val (groupArchChart F ζ hζ y * g)).val.val 1)
    (groupArchDomain F) z‖) '' K.set)

private theorem unionJet_bdd (P : Polarization F ζ hζ)
    (g : G F ζ hζ) (n : ℕ)
    (K : KPGlobalTorusFunctionData.JetCompact (groupArchDomain F))
    (f : Induced F ζ hζ P) :
    BddAbove ((fun z => ‖iteratedFDerivWithin ℝ n
      (fun y => (f.val.val (groupArchChart F ζ hζ y * g)).val.val 1)
      (groupArchDomain F) z‖) '' K.set) := by
  apply K.compact.bddAbove_image
  apply ContinuousOn.mono _ K.inside
  exact ((induced_smooth F ζ hζ P f g).continuousOn_iteratedFDerivWithin (by simp)
    (groupArchDomain_open F).uniqueDiffOn).norm

private theorem unionJet_add (P : Polarization F ζ hζ)
    (g : G F ζ hζ) (n : ℕ)
    (K : KPGlobalTorusFunctionData.JetCompact (groupArchDomain F))
    (f h : Induced F ζ hζ P) :
    unionJetBound F ζ hζ P g n K (f + h) ≤
      unionJetBound F ζ hζ P g n K f + unionJetBound F ζ hζ P g n K h := by
  by_cases hK : K.set.Nonempty
  · apply csSup_le (hK.image _)
    rintro r ⟨z, hz, rfl⟩
    have hzU := K.inside hz
    change ‖iteratedFDerivWithin ℝ n
      ((fun y => (f.val.val (groupArchChart F ζ hζ y * g)).val.val 1) +
       (fun y => (h.val.val (groupArchChart F ζ hζ y * g)).val.val 1))
      (groupArchDomain F) z‖ ≤ _
    rw [iteratedFDerivWithin_add_apply
      ((induced_smooth F ζ hζ P f g z hzU).of_le (by simp))
      ((induced_smooth F ζ hζ P h g z hzU).of_le (by simp))
      (groupArchDomain_open F).uniqueDiffOn hzU]
    exact (norm_add_le _ _).trans (add_le_add
      (le_csSup (unionJet_bdd F ζ hζ P g n K f) (Set.mem_image_of_mem _ hz))
      (le_csSup (unionJet_bdd F ζ hζ P g n K h) (Set.mem_image_of_mem _ hz)))
  · have hE : K.set = ∅ := Set.not_nonempty_iff_eq_empty.mp hK
    simp [unionJetBound, hE, Real.sSup_empty]

private theorem norm_union_jet_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {s : Set V} {v : V} {n : ℕ} {f : V → ℂ} (c : ℂ)
    (hf : ContDiffWithinAt ℝ n f s v) (hs : UniqueDiffOn ℝ s) (hv : v ∈ s) :
    ‖iteratedFDerivWithin ℝ n (c • f) s v‖ =
      ‖c‖ * ‖iteratedFDerivWithin ℝ n f s v‖ := by
  rw [iteratedFDerivWithin_const_smul_apply (R := ℂ) hf hs hv, norm_smul]

private theorem unionJet_smul (P : Polarization F ζ hζ)
    (g : G F ζ hζ) (n : ℕ)
    (K : KPGlobalTorusFunctionData.JetCompact (groupArchDomain F))
    (c : ℂ) (f : Induced F ζ hζ P) :
    unionJetBound F ζ hζ P g n K (c • f) = ‖c‖ * unionJetBound F ζ hζ P g n K f := by
  unfold unionJetBound
  have hEq : (fun z => ‖iteratedFDerivWithin ℝ n
      (fun y => ((c • f).val.val (groupArchChart F ζ hζ y * g)).val.val 1)
      (groupArchDomain F) z‖) '' K.set =
      ‖c‖ • ((fun z => ‖iteratedFDerivWithin ℝ n
      (fun y => (f.val.val (groupArchChart F ζ hζ y * g)).val.val 1)
      (groupArchDomain F) z‖) '' K.set) := by
    change _ = (fun r : ℝ => ‖c‖ • r) '' ((fun z => ‖iteratedFDerivWithin ℝ n
      (fun y => (f.val.val (groupArchChart F ζ hζ y * g)).val.val 1)
      (groupArchDomain F) z‖) '' K.set)
    rw [Set.image_image]
    apply Set.image_congr
    intro z hz
    change ‖iteratedFDerivWithin ℝ n
      (c • (fun y => (f.val.val (groupArchChart F ζ hζ y * g)).val.val 1))
      (groupArchDomain F) z‖ = ‖c‖ * ‖iteratedFDerivWithin ℝ n
      (fun y => (f.val.val (groupArchChart F ζ hζ y * g)).val.val 1)
      (groupArchDomain F) z‖
    exact norm_union_jet_smul c
      ((induced_smooth F ζ hζ P f g z (K.inside hz)).of_le (by simp))
      (groupArchDomain_open F).uniqueDiffOn (K.inside hz)
  rw [hEq]
  exact Real.sSup_smul_of_nonneg (α := ℝ) (norm_nonneg c) _

private def unionJet (P : Polarization F ζ hζ)
    (g : G F ζ hζ) (n : ℕ)
    (K : KPGlobalTorusFunctionData.JetCompact (groupArchDomain F)) :
    Seminorm ℂ (Induced F ζ hζ P) :=
  Seminorm.of (unionJetBound F ζ hζ P g n K)
    (unionJet_add F ζ hζ P g n K) (unionJet_smul F ζ hζ P g n K)

private theorem unionJet_continuous (P : Polarization F ζ hζ)
    (g : G F ζ hζ) (n : ℕ)
    (K : KPGlobalTorusFunctionData.JetCompact (groupArchDomain F)) :
    Continuous (unionJet F ζ hζ P g n K) := by
  have hp : WithSeminorms (fun q : inducedFinalSeminorms F ζ hζ P => q.val) := ⟨rfl⟩
  apply hp.continuous_seminorm ⟨unionJet F ζ hζ P g n K, ?_⟩
  intro J
  letI := inducedLevelTopology F ζ hζ P J
  have hJ : WithSeminorms (fun i : G F ζ hζ × ℕ ×
      KPGlobalTorusFunctionData.JetCompact (groupArchDomain F) =>
      inducedJet F ζ hζ P J i.1 i.2.1 i.2.2) := ⟨rfl⟩
  exact hJ.continuous_seminorm (g, n, K)

private theorem levelMap_continuous (P Q : Polarization F ζ hζ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
    (m : Induced F ζ hζ P →L[ℂ] Induced F ζ hζ Q)
    (l : InducedLevel F ζ hζ P J →ₗ[ℂ] InducedLevel F ζ hζ Q J)
    (hl : ∀ f, inducedStageInclusion F ζ hζ Q J (l f) =
      m (inducedStageInclusion F ζ hζ P J f)) :
    @Continuous _ _ (inducedLevelTopology F ζ hζ P J)
      (inducedLevelTopology F ζ hζ Q J) l := by
  letI := inducedLevelTopology F ζ hζ P J
  letI := inducedLevelTopology F ζ hζ Q J
  have hp : WithSeminorms (fun i : G F ζ hζ × ℕ ×
      KPGlobalTorusFunctionData.JetCompact (groupArchDomain F) =>
      inducedJet F ζ hζ P J i.1 i.2.1 i.2.2) := ⟨rfl⟩
  letI := hp.isTopologicalAddGroup
  have hq : WithSeminorms (fun i : G F ζ hζ × ℕ ×
      KPGlobalTorusFunctionData.JetCompact (groupArchDomain F) =>
      inducedJet F ζ hζ Q J i.1 i.2.1 i.2.2) := ⟨rfl⟩
  apply WithSeminorms.continuous_of_continuous_comp hq l
  intro i
  have he : (inducedJet F ζ hζ Q J i.1 i.2.1 i.2.2).comp l =
      unionJet F ζ hζ Q i.1 i.2.1 i.2.2 ∘ m ∘ inducedStageInclusion F ζ hζ P J := by
    funext f
    change unionJet F ζ hζ Q i.1 i.2.1 i.2.2
      (inducedStageInclusion F ζ hζ Q J (l f)) = _
    exact congrArg (unionJet F ζ hζ Q i.1 i.2.1 i.2.2) (hl f)
  rw [he]
  exact (unionJet_continuous F ζ hζ Q i.1 i.2.1 i.2.2).comp
    (m.continuous.comp (inducedStageContinuous F ζ hζ P J))

 theorem borelPLevel_continuous (C : ModelData F ζ hζ) (s : ℂ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) :
    @Continuous _ _
      (inducedLevelTopology F ζ hζ (twist F ζ hζ (productModel F ζ hζ C) s) J)
      (inducedLevelTopology F ζ hζ (twist F ζ hζ (rationalModel F ζ hζ) s) J)
      (borelPLevel F ζ hζ C s J) := by
  apply levelMap_continuous F ζ hζ _ _ J (borelP F ζ hζ C s)
  intro f
  apply Subtype.ext
  apply Subtype.ext
  rfl

 theorem borelQLevel_continuous (C : ModelData F ζ hζ) (s : ℂ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) :
    @Continuous _ _
      (inducedLevelTopology F ζ hζ (twist F ζ hζ (rationalModel F ζ hζ) s) J)
      (inducedLevelTopology F ζ hζ (twist F ζ hζ (productModel F ζ hζ C) s) J)
      (borelQLevel F ζ hζ C s J) := by
  apply levelMap_continuous F ζ hζ _ _ J (borelQ F ζ hζ C s)
  intro f
  apply Subtype.ext
  apply Subtype.ext
  rfl

def compactP (C : ModelData F ζ hζ) (s : ℂ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) (K : Subgroup (G F ζ hζ)) :
    CompactLevel F ζ hζ (twist F ζ hζ (productModel F ζ hζ C) s) J K →L[ℂ]
      CompactLevel F ζ hζ (twist F ζ hζ (rationalModel F ζ hζ) s) J K := by
  let m : CompactLevel F ζ hζ (twist F ζ hζ (productModel F ζ hζ C) s) J K →ₗ[ℂ]
      CompactLevel F ζ hζ (twist F ζ hζ (rationalModel F ζ hζ) s) J K :=
    { toFun := fun f => ⟨fun k => twistedP F ζ hζ C s (f.val k), by
        rcases f.property with ⟨h, hh⟩
        refine ⟨borelPLevel F ζ hζ C s J h, ?_⟩
        funext k
        change (borelPLevel F ζ hζ C s J h).val.val k.val = _
        rw [borelPLevel_formula]
        exact congrArg (twistedP F ζ hζ C s) (congrFun hh k)⟩
      map_add' := by
        intro f h
        apply Subtype.ext
        funext k
        exact (twistedP F ζ hζ C s).map_add (f.val k) (h.val k)
      map_smul' := by
        intro c f
        apply Subtype.ext
        funext k
        exact (twistedP F ζ hζ C s).map_smul c (f.val k) }
  refine ⟨m, ?_⟩
  change @Continuous _ _ (compactLevelTopology F ζ hζ _ J K)
    (compactLevelTopology F ζ hζ _ J K) m
  apply continuous_coinduced_dom.mpr
  have heq : (m ∘ restrictLevel F ζ hζ (twist F ζ hζ (productModel F ζ hζ C) s) J K) =
      (restrictLevel F ζ hζ (twist F ζ hζ (rationalModel F ζ hζ) s) J K ∘
        borelPLevel F ζ hζ C s J) := by
    funext f
    apply Subtype.ext
    funext k
    exact (borelPLevel_formula F ζ hζ C s J f k.val).symm
  rw [heq]
  exact continuous_coinduced_rng.comp (borelPLevel_continuous F ζ hζ C s J)

def compactQ (C : ModelData F ζ hζ) (s : ℂ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) (K : Subgroup (G F ζ hζ)) :
    CompactLevel F ζ hζ (twist F ζ hζ (rationalModel F ζ hζ) s) J K →L[ℂ]
      CompactLevel F ζ hζ (twist F ζ hζ (productModel F ζ hζ C) s) J K := by
  let m : CompactLevel F ζ hζ (twist F ζ hζ (rationalModel F ζ hζ) s) J K →ₗ[ℂ]
      CompactLevel F ζ hζ (twist F ζ hζ (productModel F ζ hζ C) s) J K :=
    { toFun := fun f => ⟨fun k => twistedQ F ζ hζ C s (f.val k), by
        rcases f.property with ⟨h, hh⟩
        refine ⟨borelQLevel F ζ hζ C s J h, ?_⟩
        funext k
        change (borelQLevel F ζ hζ C s J h).val.val k.val = _
        rw [borelQLevel_formula]
        exact congrArg (twistedQ F ζ hζ C s) (congrFun hh k)⟩
      map_add' := by
        intro f h
        apply Subtype.ext
        funext k
        exact (twistedQ F ζ hζ C s).map_add (f.val k) (h.val k)
      map_smul' := by
        intro c f
        apply Subtype.ext
        funext k
        exact (twistedQ F ζ hζ C s).map_smul c (f.val k) }
  refine ⟨m, ?_⟩
  change @Continuous _ _ (compactLevelTopology F ζ hζ _ J K)
    (compactLevelTopology F ζ hζ _ J K) m
  apply continuous_coinduced_dom.mpr
  have heq : (m ∘ restrictLevel F ζ hζ (twist F ζ hζ (rationalModel F ζ hζ) s) J K) =
      (restrictLevel F ζ hζ (twist F ζ hζ (productModel F ζ hζ C) s) J K ∘
        borelQLevel F ζ hζ C s J) := by
    funext f
    apply Subtype.ext
    funext k
    exact (borelQLevel_formula F ζ hζ C s J f k.val).symm
  rw [heq]
  exact continuous_coinduced_rng.comp (borelQLevel_continuous F ζ hζ C s J)

 theorem compactP_formula (C : ModelData F ζ hζ) (s : ℂ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) (K : Subgroup (G F ζ hζ))
    (f : CompactLevel F ζ hζ (twist F ζ hζ (productModel F ζ hζ C) s) J K) (k : K) :
    (compactP F ζ hζ C s J K f).val k = twistedP F ζ hζ C s (f.val k) := by rfl

 theorem compactQ_formula (C : ModelData F ζ hζ) (s : ℂ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) (K : Subgroup (G F ζ hζ))
    (f : CompactLevel F ζ hζ (twist F ζ hζ (rationalModel F ζ hζ) s) J K) (k : K) :
    (compactQ F ζ hζ C s J K f).val k = twistedQ F ζ hζ C s (f.val k) := by rfl

 theorem compactP_restriction_square (C : ModelData F ζ hζ) (s : ℂ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) (K : Subgroup (G F ζ hζ))
    (f : InducedLevel F ζ hζ (twist F ζ hζ (productModel F ζ hζ C) s) J) :
    restrictLevel F ζ hζ (twist F ζ hζ (rationalModel F ζ hζ) s) J K
        (borelPLevel F ζ hζ C s J f) =
      compactP F ζ hζ C s J K
        (restrictLevel F ζ hζ (twist F ζ hζ (productModel F ζ hζ C) s) J K f) := by
  apply Subtype.ext
  funext k
  change (borelPLevel F ζ hζ C s J f).val.val k.val = _
  simp only [compactP_formula]
  exact borelPLevel_formula F ζ hζ C s J f k.val

 theorem compactQ_restriction_square (C : ModelData F ζ hζ) (s : ℂ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) (K : Subgroup (G F ζ hζ))
    (f : InducedLevel F ζ hζ (twist F ζ hζ (rationalModel F ζ hζ) s) J) :
    restrictLevel F ζ hζ (twist F ζ hζ (productModel F ζ hζ C) s) J K
        (borelQLevel F ζ hζ C s J f) =
      compactQ F ζ hζ C s J K
        (restrictLevel F ζ hζ (twist F ζ hζ (rationalModel F ζ hζ) s) J K f) := by
  apply Subtype.ext
  funext k
  change (borelQLevel F ζ hζ C s J f).val.val k.val = _
  simp only [compactQ_formula]
  exact borelQLevel_formula F ζ hζ C s J f k.val

 theorem compactP_compactQ (C : ModelData F ζ hζ) (s : ℂ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) (K : Subgroup (G F ζ hζ))
    (f : CompactLevel F ζ hζ (twist F ζ hζ (rationalModel F ζ hζ) s) J K) :
    compactP F ζ hζ C s J K (compactQ F ζ hζ C s J K f) = f := by
  apply Subtype.ext
  funext k
  rw [compactP_formula, compactQ_formula, twistedP_twistedQ]

 theorem compactQ_compactP (C : ModelData F ζ hζ) (s : ℂ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) (K : Subgroup (G F ζ hζ))
    (f : CompactLevel F ζ hζ (twist F ζ hζ (productModel F ζ hζ C) s) J K) :
    compactQ F ζ hζ C s J K (compactP F ζ hζ C s J K f) = f := by
  apply Subtype.ext
  funext k
  rw [compactQ_formula, compactP_formula, twistedQ_twistedP]

def transportedP (C : ModelData F ζ hζ) (s : ℂ) :
    Smooth F ζ hζ (productModel F ζ hζ C) →L[ℂ] Smooth F ζ hζ (rationalModel F ζ hζ) :=
  (normTwist F ζ hζ (rationalModel F ζ hζ) s).symm.toContinuousLinearMap.comp
    ((twistedP F ζ hζ C s).comp
      (normTwist F ζ hζ (productModel F ζ hζ C) s).toContinuousLinearMap)

def transportedQ (C : ModelData F ζ hζ) (s : ℂ) :
    Smooth F ζ hζ (rationalModel F ζ hζ) →L[ℂ] Smooth F ζ hζ (productModel F ζ hζ C) :=
  (normTwist F ζ hζ (productModel F ζ hζ C) s).symm.toContinuousLinearMap.comp
    ((twistedQ F ζ hζ C s).comp
      (normTwist F ζ hζ (rationalModel F ζ hζ) s).toContinuousLinearMap)

 theorem transportedP_eq (C : ModelData F ζ hζ) (s : ℂ) :
    transportedP F ζ hζ C s = KPGlobalTorusPeriodizationInverse.periodization F ζ hζ C := by
  ext f
  simp [transportedP, twistedP]

 theorem transportedQ_eq (C : ModelData F ζ hζ) (s : ℂ) :
    transportedQ F ζ hζ C s = KPGlobalTorusPeriodizationInverse.averaging F ζ hζ C := by
  ext f
  simp [transportedQ, twistedQ]

 theorem finite_stage_P_holomorphic (C : ModelData F ζ hζ)
    (U : Submodule ℂ (Smooth F ζ hζ (productModel F ζ hζ C)))
    (V : Submodule ℂ (Smooth F ζ hζ (rationalModel F ζ hζ)))
    {ι κ : Type} [Fintype ι] [Fintype κ]
    (bU : Module.Basis ι ℂ U) (bV : Module.Basis κ ℂ V)
    (hUV : ∀ s u, u ∈ U → transportedP F ζ hζ C s u ∈ V) (i : κ) (j : ι) :
    Differentiable ℂ (fun s => bV.repr
      ⟨transportedP F ζ hζ C s (bU j).val, hUV s _ (bU j).property⟩ i) := by
  have hc : (fun s : ℂ => bV.repr
      ⟨transportedP F ζ hζ C s (bU j).val, hUV s _ (bU j).property⟩ i) =
      (fun _ : ℂ => bV.repr
      ⟨transportedP F ζ hζ C 0 (bU j).val, hUV 0 _ (bU j).property⟩ i) := by
    funext s
    congr 2
    apply Subtype.ext
    simp only [transportedP_eq]
  rw [hc]
  exact differentiable_const _

 theorem finite_stage_Q_holomorphic (C : ModelData F ζ hζ)
    (U : Submodule ℂ (Smooth F ζ hζ (rationalModel F ζ hζ)))
    (V : Submodule ℂ (Smooth F ζ hζ (productModel F ζ hζ C)))
    {ι κ : Type} [Fintype ι] [Fintype κ]
    (bU : Module.Basis ι ℂ U) (bV : Module.Basis κ ℂ V)
    (hUV : ∀ s u, u ∈ U → transportedQ F ζ hζ C s u ∈ V) (i : κ) (j : ι) :
    Differentiable ℂ (fun s => bV.repr
      ⟨transportedQ F ζ hζ C s (bU j).val, hUV s _ (bU j).property⟩ i) := by
  have hc : (fun s : ℂ => bV.repr
      ⟨transportedQ F ζ hζ C s (bU j).val, hUV s _ (bU j).property⟩ i) =
      (fun _ : ℂ => bV.repr
      ⟨transportedQ F ζ hζ C 0 (bU j).val, hUV 0 _ (bU j).property⟩ i) := by
    funext s
    congr 2
    apply Subtype.ext
    simp only [transportedQ_eq]
  rw [hc]
  exact differentiable_const _

 theorem twist_pointwise_holomorphic (P : Polarization F ζ hζ)
    (f : Smooth F ζ hζ P) (t : E F ζ hζ) :
    Differentiable ℂ (fun s => (normTwist F ζ hζ P s f).val.val t) := by
  simp only [normTwist_formula]
  exact (normPower_entire F ζ hζ t).mul_const _

theorem iwasawaUpperUnits (A : KPAdelicCoverRestrictedProduct.AdelicGL2 F) (h10 : A 1 0 = 0) : IsUnit (A 0 0) ∧ IsUnit (A 1 1) := by
  have h : IsUnit (Matrix.det (A : Matrix (Fin 2) (Fin 2) (KPGlobalTorusFunctionData.Adeles F))) := (Matrix.GeneralLinearGroup.det A).isUnit
  have hd : Matrix.det (A : Matrix (Fin 2) (Fin 2) (KPGlobalTorusFunctionData.Adeles F)) = A 0 0 * A 1 1 := by simp [Matrix.det_fin_two, h10]
  exact ⟨isUnit_of_mul_isUnit_left (hd ▸ h), isUnit_of_mul_isUnit_right (hd ▸ h)⟩
def iwasawaUpperRatio (A : KPAdelicCoverRestrictedProduct.AdelicGL2 F) (h10 : A 1 0 = 0) : KPGlobalTorusFunctionData.Ideles F :=
  (iwasawaUpperUnits F A h10).1.unit * (iwasawaUpperUnits F A h10).2.unit⁻¹
theorem iwasawaUpperRatio_scalar (A B : KPAdelicCoverRestrictedProduct.AdelicGL2 F)
    (hA : A 1 0 = 0) (hB : B 1 0 = 0)
    (he : QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F) A = QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F) B) : iwasawaUpperRatio F A hA = iwasawaUpperRatio F B hB := by
  obtain ⟨C, hC, he⟩ := (QuotientGroup.mk'_eq_mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F)).mp he
  obtain ⟨c, rfl⟩ := hC
  have he00 := congrArg (fun M : KPAdelicCoverRestrictedProduct.AdelicGL2 F => M 0 0) he
  have he11 := congrArg (fun M : KPAdelicCoverRestrictedProduct.AdelicGL2 F => M 1 1) he
  simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply] at he00 he11
  have hu00 : (iwasawaUpperUnits F A hA).1.unit * c = (iwasawaUpperUnits F B hB).1.unit := by
    apply Units.ext
    simpa only [Units.val_mul, IsUnit.unit_spec] using he00
  have hu11 : (iwasawaUpperUnits F A hA).2.unit * c = (iwasawaUpperUnits F B hB).2.unit := by
    apply Units.ext
    simpa only [Units.val_mul, IsUnit.unit_spec] using he11
  unfold iwasawaUpperRatio
  rw [← hu00, ← hu11]
  group
theorem iwasawaUpperMul_zero (A B : KPAdelicCoverRestrictedProduct.AdelicGL2 F) (hA : A 1 0 = 0) (hB : B 1 0 = 0) : (A * B : KPAdelicCoverRestrictedProduct.AdelicGL2 F) 1 0 = 0 := by
  simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hA, hB]
theorem iwasawaUpperRatio_mul (A B : KPAdelicCoverRestrictedProduct.AdelicGL2 F) (hA : A 1 0 = 0) (hB : B 1 0 = 0) : iwasawaUpperRatio F (A * B) (iwasawaUpperMul_zero F A B hA hB) = iwasawaUpperRatio F A hA * iwasawaUpperRatio F B hB := by
  have hu00 : (iwasawaUpperUnits F (A * B) (iwasawaUpperMul_zero F A B hA hB)).1.unit = (iwasawaUpperUnits F A hA).1.unit * (iwasawaUpperUnits F B hB).1.unit := by
    apply Units.ext
    simp [IsUnit.unit_spec, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hB]
  have hu11 : (iwasawaUpperUnits F (A * B) (iwasawaUpperMul_zero F A B hA hB)).2.unit = (iwasawaUpperUnits F A hA).2.unit * (iwasawaUpperUnits F B hB).2.unit := by
    apply Units.ext
    simp [IsUnit.unit_spec, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hA]
  unfold iwasawaUpperRatio
  rw [hu00, hu11]
  simp only [mul_inv_rev]
  ac_rfl

private theorem upperRoot_zero (x : KPGlobalTorusFunctionData.Adeles F) :
    upperRoot F x 1 0 = 0 := by simp [upperRoot_entries]

private theorem upperRoot_ratio (x : KPGlobalTorusFunctionData.Adeles F) :
    iwasawaUpperRatio F (upperRoot F x) (upperRoot_zero F x) = 1 := by
  have h00 : (iwasawaUpperUnits F (upperRoot F x) (upperRoot_zero F x)).1.unit = 1 := by
    apply Units.ext
    simp [IsUnit.unit_spec, upperRoot_entries]
  have h11 : (iwasawaUpperUnits F (upperRoot F x) (upperRoot_zero F x)).2.unit = 1 := by
    apply Units.ext
    simp [IsUnit.unit_spec, upperRoot_entries]
  simp [iwasawaUpperRatio, h00, h11]

theorem iwasawaUpperRatio_torus (t : E F ζ hζ)
    (A : KPAdelicCoverRestrictedProduct.AdelicGL2 F) (h10 : A 1 0 = 0) (h01 : A 0 1 = 0)
    (hA : QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F) A =
      KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ t.val) :
    iwasawaUpperRatio F A h10 = KPGlobalTorusFunctionData.p F ζ hζ t := by
  apply Units.ext
  change _ = (KPGlobalTorusFunctionData.torusRatio F
    ⟨KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ t.val, t.property⟩ : KPGlobalTorusFunctionData.Adeles F)
  rw [KPGlobalTorusFunctionData.ratio_formula F _ A hA h10 h01]
  rfl

theorem iwasawaUpperRatio_torus_root (t : E F ζ hζ)
    (x : KPGlobalTorusFunctionData.Adeles F)
    (B : KPAdelicCoverRestrictedProduct.AdelicGL2 F) (hB : B 1 0 = 0)
    (he : QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F) B =
      KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ
        (t.val * KPGlobalTorusFunctionData.N F ζ hζ x)) :
    iwasawaUpperRatio F B hB = KPGlobalTorusFunctionData.p F ζ hζ t := by
  obtain ⟨A, hA, h10, h01⟩ := t.property
  have hrep : QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F)
      (A * upperRoot F x) = QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F) B := by
    rw [map_mul, hA, ← projected_root F ζ hζ x, ← map_mul, ← he]
  rw [← iwasawaUpperRatio_scalar F (A * upperRoot F x) B
    (iwasawaUpperMul_zero F A (upperRoot F x) h10 (upperRoot_zero F x)) hB hrep,
    iwasawaUpperRatio_mul F A (upperRoot F x) h10 (upperRoot_zero F x),
    upperRoot_ratio, mul_one]
  exact iwasawaUpperRatio_torus F ζ hζ t A h10 h01 hA

 theorem twist_zero (P : Polarization F ζ hζ) : twist F ζ hζ P 0 = P := by
  unfold twist
  congr 1
  ext h
  change (P.character h : ℂ) * normPower F ζ hζ 0 h.val = (P.character h : ℂ)
  simp [normPower]
private theorem inducedCastValue (P Q P' Q' : Polarization F ζ hζ)
    (hP : P = P') (hQ : Q = Q')
    (A : Induced F ζ hζ P →L[ℂ] Induced F ζ hζ Q)
    (f : Induced F ζ hζ P') (g : G F ζ hζ) (t : E F ζ hζ) :
    (((congrArg₂ (fun R S => Induced F ζ hζ R →L[ℂ] Induced F ζ hζ S) hP hQ).mp A f).val.val g).val.val t =
      ((A ((congrArg (fun R => Induced F ζ hζ R) hP).mpr f)).val.val g).val.val t := by
  cases hP
  cases hQ
  rfl
private theorem inducedCastFiber (P P' : Polarization F ζ hζ)
    (hP : P = P') (f : Induced F ζ hζ P') (g : G F ζ hζ) :
    ((congrArg (fun R => Induced F ζ hζ R) hP).mpr f).val.val g =
      (congrArg (fun R => Smooth F ζ hζ R) hP).mpr (f.val.val g) := by
  cases hP
  rfl
private theorem smoothCastValue (P P' : Polarization F ζ hζ)
    (hP : P = P') (f : Smooth F ζ hζ P') (t : E F ζ hζ) :
    ((congrArg (fun R => Smooth F ζ hζ R) hP).mpr f).val.val t = f.val.val t := by
  cases hP
  rfl
private theorem normTwistZero (P : Polarization F ζ hζ) (f : Smooth F ζ hζ P) :
    (congrArg (fun R => Smooth F ζ hζ R) (twist_zero F ζ hζ P)).mpr f = normTwist F ζ hζ P 0 f := by
  apply Subtype.ext
  apply Subtype.ext
  funext t
  rw [smoothCastValue F ζ hζ _ _ (twist_zero F ζ hζ P) f t, normTwist_formula]
  simp [normPower]

def originalBorelP (C : ModelData F ζ hζ) :
    Induced F ζ hζ (productModel F ζ hζ C) →L[ℂ] Induced F ζ hζ (rationalModel F ζ hζ) := by
  let T := fun (P Q : Polarization F ζ hζ) => Induced F ζ hζ P →L[ℂ] Induced F ζ hζ Q
  exact (congrArg₂ T (twist_zero F ζ hζ (productModel F ζ hζ C))
    (twist_zero F ζ hζ (rationalModel F ζ hζ))).mp (borelP F ζ hζ C 0)

def originalBorelQ (C : ModelData F ζ hζ) :
    Induced F ζ hζ (rationalModel F ζ hζ) →L[ℂ] Induced F ζ hζ (productModel F ζ hζ C) := by
  let T := fun (P Q : Polarization F ζ hζ) => Induced F ζ hζ P →L[ℂ] Induced F ζ hζ Q
  exact (congrArg₂ T (twist_zero F ζ hζ (rationalModel F ζ hζ))
    (twist_zero F ζ hζ (productModel F ζ hζ C))).mp (borelQ F ζ hζ C 0)

 theorem originalBorelP_formula (C : ModelData F ζ hζ)
    (f : Induced F ζ hζ (productModel F ζ hζ C)) (g : G F ζ hζ) :
    (originalBorelP F ζ hζ C f).val.val g =
      KPGlobalTorusPeriodizationInverse.periodization F ζ hζ C (f.val.val g) := by
  apply Subtype.ext
  apply Subtype.ext
  funext t
  unfold originalBorelP
  rw [inducedCastValue F ζ hζ _ _ _ _ (twist_zero F ζ hζ _) (twist_zero F ζ hζ _)]
  rw [borelP_fiberwise, inducedCastFiber F ζ hζ _ _ (twist_zero F ζ hζ _)]
  rw [normTwistZero, twistedP_transport, normTwist_formula]
  simp [normPower]

 theorem originalBorelQ_formula (C : ModelData F ζ hζ)
    (f : Induced F ζ hζ (rationalModel F ζ hζ)) (g : G F ζ hζ) :
    (originalBorelQ F ζ hζ C f).val.val g =
      KPGlobalTorusPeriodizationInverse.averaging F ζ hζ C (f.val.val g) := by
  apply Subtype.ext
  apply Subtype.ext
  funext t
  unfold originalBorelQ
  rw [inducedCastValue F ζ hζ _ _ _ _ (twist_zero F ζ hζ _) (twist_zero F ζ hζ _)]
  rw [borelQ_fiberwise, inducedCastFiber F ζ hζ _ _ (twist_zero F ζ hζ _)]
  rw [normTwistZero, twistedQ_transport, normTwist_formula]
  simp [normPower]

private theorem compactCastValue (P Q P' Q' : Polarization F ζ hζ)
    (hP : P = P') (hQ : Q = Q')
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) (K : Subgroup (G F ζ hζ))
    (A : CompactLevel F ζ hζ P J K →L[ℂ] CompactLevel F ζ hζ Q J K)
    (f : CompactLevel F ζ hζ P' J K) (k : K) (t : E F ζ hζ) :
    (((congrArg₂ (fun R S => CompactLevel F ζ hζ R J K →L[ℂ]
      CompactLevel F ζ hζ S J K) hP hQ).mp A f).val k).val.val t =
      ((A ((congrArg (fun R => CompactLevel F ζ hζ R J K) hP).mpr f)).val k).val.val t := by
  cases hP
  cases hQ
  rfl

private theorem compactCastFiber (P P' : Polarization F ζ hζ)
    (hP : P = P') (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
    (K : Subgroup (G F ζ hζ)) (f : CompactLevel F ζ hζ P' J K) (k : K) :
    ((congrArg (fun R => CompactLevel F ζ hζ R J K) hP).mpr f).val k =
      (congrArg (fun R => Smooth F ζ hζ R) hP).mpr (f.val k) := by
  cases hP
  rfl

def originalCompactP (C : ModelData F ζ hζ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) (K : Subgroup (G F ζ hζ)) :
    CompactLevel F ζ hζ (productModel F ζ hζ C) J K →L[ℂ]
      CompactLevel F ζ hζ (rationalModel F ζ hζ) J K := by
  let T := fun (P Q : Polarization F ζ hζ) => CompactLevel F ζ hζ P J K →L[ℂ]
    CompactLevel F ζ hζ Q J K
  exact (congrArg₂ T (twist_zero F ζ hζ (productModel F ζ hζ C))
    (twist_zero F ζ hζ (rationalModel F ζ hζ))).mp (compactP F ζ hζ C 0 J K)

def originalCompactQ (C : ModelData F ζ hζ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) (K : Subgroup (G F ζ hζ)) :
    CompactLevel F ζ hζ (rationalModel F ζ hζ) J K →L[ℂ]
      CompactLevel F ζ hζ (productModel F ζ hζ C) J K := by
  let T := fun (P Q : Polarization F ζ hζ) => CompactLevel F ζ hζ P J K →L[ℂ]
    CompactLevel F ζ hζ Q J K
  exact (congrArg₂ T (twist_zero F ζ hζ (rationalModel F ζ hζ))
    (twist_zero F ζ hζ (productModel F ζ hζ C))).mp (compactQ F ζ hζ C 0 J K)

 theorem originalCompactP_formula (C : ModelData F ζ hζ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) (K : Subgroup (G F ζ hζ))
    (f : CompactLevel F ζ hζ (productModel F ζ hζ C) J K) (k : K) :
    (originalCompactP F ζ hζ C J K f).val k =
      KPGlobalTorusPeriodizationInverse.periodization F ζ hζ C (f.val k) := by
  apply Subtype.ext
  apply Subtype.ext
  funext t
  unfold originalCompactP
  rw [compactCastValue F ζ hζ _ _ _ _ (twist_zero F ζ hζ _) (twist_zero F ζ hζ _)]
  rw [compactP_formula, compactCastFiber F ζ hζ _ _ (twist_zero F ζ hζ _)]
  rw [normTwistZero, twistedP_transport, normTwist_formula]
  simp [normPower]

 theorem originalCompactQ_formula (C : ModelData F ζ hζ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) (K : Subgroup (G F ζ hζ))
    (f : CompactLevel F ζ hζ (rationalModel F ζ hζ) J K) (k : K) :
    (originalCompactQ F ζ hζ C J K f).val k =
      KPGlobalTorusPeriodizationInverse.averaging F ζ hζ C (f.val k) := by
  apply Subtype.ext
  apply Subtype.ext
  funext t
  unfold originalCompactQ
  rw [compactCastValue F ζ hζ _ _ _ _ (twist_zero F ζ hζ _) (twist_zero F ζ hζ _)]
  rw [compactQ_formula, compactCastFiber F ζ hζ _ _ (twist_zero F ζ hζ _)]
  rw [normTwistZero, twistedQ_transport, normTwist_formula]
  simp [normPower]

end
end DedekindZetaZeroFree.KPGlobalTorusBorelTwistCompatibility

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Torus.GlobalInduction
section






open scoped NumberField Classical NNReal BigOperators
open NumberField IsDedekindDomain MeasureTheory

namespace DedekindZetaZeroFree.KPGlobalTorusInducingPlan
noncomputable section
set_option autoImplicit false
attribute [local instance] KPGlobalProductPolarizationCharacter.localCoverTopology

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

abbrev ModelData := KPGlobalTorusPeriodizationInverse.ModelData F ζ hζ

local instance torusTop (H : KPGlobalTorusFunctionData.Polarization F ζ hζ) :
    TopologicalSpace (KPGlobalTorusFunctionData.TorusSmoothUnion F ζ hζ H) :=
  KPGlobalTorusFunctionData.torusSmoothTopology F ζ hζ H

local instance compactTop (H : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
    (K : Subgroup (KPGlobalTorusFunctionData.G F ζ hζ)) :
    TopologicalSpace (KPGlobalTorusBorelTwistCompatibility.CompactLevel F ζ hζ H J K) :=
  KPGlobalTorusBorelTwistCompatibility.compactLevelTopology F ζ hζ H J K

end
end DedekindZetaZeroFree.KPGlobalTorusInducingPlan

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.BorelModulusAndIwasawaContinuity
section






section

namespace DedekindZetaZeroFree.KPMsResidualTailRestoration.OutgoingTailL2.CoordinateDescent

open scoped Pointwise

theorem continuous_of_closed_compact_factor
    {G Z : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace Z] {B K : Set G} {f : G → Z}
    (hB : IsClosed B) (hK : IsCompact K)
    (hfactor : ∀ g : G, ∃ b ∈ B, ∃ k ∈ K, g = b * k)
    (hinvariant : ∀ b ∈ B, ∀ k ∈ K, f (b * k) = f b)
    (hf : ContinuousOn f B) : Continuous f := by
  rw [continuous_iff_isClosed]
  intro s hs
  have hpre : f ⁻¹' s = (B ∩ f ⁻¹' s) * K := by
    ext g
    constructor
    · intro hg
      obtain ⟨b, hb, k, hk, rfl⟩ := hfactor g
      refine Set.mem_mul.mpr ⟨b, ⟨hb, ?_⟩, k, hk, rfl⟩
      change f b ∈ s
      change f (b * k) ∈ s at hg
      rwa [hinvariant b hb k hk] at hg
    · intro hg
      obtain ⟨b, ⟨hb, hbs⟩, k, hk, rfl⟩ := Set.mem_mul.mp hg
      change f (b * k) ∈ s
      rwa [hinvariant b hb k hk]
  rw [hpre]
  exact (hf.preimage_isClosed_of_isClosed hB hs).mul_right_of_isCompact hK

end DedekindZetaZeroFree.KPMsResidualTailRestoration.OutgoingTailL2.CoordinateDescent

end

section

noncomputable section
open scoped Classical NumberField NNReal
namespace DedekindZetaZeroFree.KPMsResidualTailRestoration.OutgoingTailL2.CoordinateDescent
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
open KPAdelicCoverRestrictedProduct

theorem fullCusp_isClosed_ordinaryBorel :
    IsClosed (KPGlobalTorusFunctionData.ordinaryBorel F : Set (AdelicPGL2 F)) := by
  letI : IsTopologicalGroup (AdelicGL2 F) := inferInstance
  rw [← (QuotientGroup.isQuotientMap_mk (scalarSubgroup F)).isClosed_preimage]
  have he : (QuotientGroup.mk (s := scalarSubgroup F)) ⁻¹'
      (KPGlobalTorusFunctionData.ordinaryBorel F : Set (AdelicPGL2 F)) =
      {A : AdelicGL2 F | A 1 0 = 0} := by
    ext A
    constructor
    · rintro ⟨B,hB,h10⟩
      have hm := QuotientGroup.eq.mp hB
      obtain ⟨z,hz⟩ := hm
      have he : A = B * Matrix.GeneralLinearGroup.scalar (Fin 2) z := by
        change Matrix.GeneralLinearGroup.scalar (Fin 2) z = B⁻¹ * A at hz
        rw [hz]
        group
      rw [he]
      simp [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.scalar, h10]
    · intro h
      exact ⟨A,rfl,h⟩
  rw [he]
  exact isClosed_eq (by fun_prop) continuous_const
theorem fullCusp_isClosed_borel :
    IsClosed (KPGlobalTorusFunctionData.borel F ζ hζ : Set (KPGlobalTorusFunctionData.G F ζ hζ)) := by
  exact (fullCusp_isClosed_ordinaryBorel F).preimage
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.2.continuous

theorem fullCusp_iwasawaNorm_continuous_of_borel
    (D : KPGlobalTorusBorelTwistCompatibility.IwasawaData F ζ hζ)
    (hcont : ContinuousOn (fun g =>
      (((KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ D g : ℝ≥0) : ℝ)))
      (KPGlobalTorusFunctionData.borel F ζ hζ : Set _)) :
    Continuous (fun g =>
      (((KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ D g : ℝ≥0) : ℝ))) := by
  letI : IsTopologicalGroup (KPGlobalTorusFunctionData.G F ζ hζ) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
  let raw : KPGlobalTorusBorelNormTwistTransport.IwasawaData F ζ hζ :=
    { K := D.K, compact := D.compact, decomposition := D.decomposition, overlap := D.overlap }
  apply continuous_of_closed_compact_factor (fullCusp_isClosed_borel F ζ hζ) D.compact
  · intro g
    obtain ⟨t,x,k,hg⟩ := D.decomposition g
    refine ⟨t.val * KPGlobalTorusFunctionData.N F ζ hζ x, ?_, k.val, k.property, hg⟩
    have ht : t.val ∈ KPGlobalTorusFunctionData.borel F ζ hζ := by
      obtain ⟨A,hA,h10,h01⟩ := t.property
      exact ⟨A,hA,h10⟩
    apply Subgroup.mul_mem _ ht
    refine ⟨KPAdelicCoverRestrictedProduct.restrictedProjection F ζ hζ
      (KPGlobalTorusFunctionData.rootTuple F ζ hζ x), rfl, ?_⟩
    apply Prod.ext
    · funext w
      simp [KPAdelicCoverRestrictedProduct.restrictedProjection,
        KPAdelicCoverRestrictedProduct.matrixValue, KPAdelicCoverRestrictedProduct.matrixEntry,
        KPGlobalTorusFunctionData.rootTuple, KPStandardLocalRootLifts.N]
      rfl
    · apply RestrictedProduct.ext
      intro q
      simp [KPAdelicCoverRestrictedProduct.restrictedProjection,
        KPAdelicCoverRestrictedProduct.matrixValue, KPAdelicCoverRestrictedProduct.matrixEntry,
        KPGlobalTorusFunctionData.rootTuple, KPStandardLocalRootLifts.N]
      rfl
  · intro b hb k hk
    obtain ⟨t,x,hb⟩ := KPGlobalTorusBorelNormTwistTransport.actual_borel_factorization F ζ hζ ⟨b,hb⟩
    change b = t.val * KPGlobalTorusFunctionData.N F ζ hζ x at hb
    rw [hb]
    have hk' := KPGlobalTorusBorelNormTwistTransport.iwasawaNorm_formula F ζ hζ raw t x ⟨k,hk⟩
    have h1 := KPGlobalTorusBorelNormTwistTransport.iwasawaNorm_formula F ζ hζ raw t x 1
    simp only [OneMemClass.coe_one, mul_one] at h1
    change KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ D
      (t.val * KPGlobalTorusFunctionData.N F ζ hζ x * k) = _ at hk'
    change KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ D
      (t.val * KPGlobalTorusFunctionData.N F ζ hζ x) = _ at h1
    rw [hk',h1]
  · exact hcont

end DedekindZetaZeroFree.KPMsResidualTailRestoration.OutgoingTailL2.CoordinateDescent

end

end

section

noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open scoped Classical NumberField NNReal
namespace DedekindZetaZeroFree.KPMsResidualTailRestoration.OutgoingTailL2.CoordinateDescent
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
open KPAdelicCoverRestrictedProduct
open KPGlobalTorusBorelNormTwistTransport

private theorem upperRatio_det (A : AdelicGL2 F) (h : A 1 0 = 0) :
    iwasawaUpperRatio F A h = (iwasawaUpperUnits F A h).1.unit ^ 2 * (Matrix.GeneralLinearGroup.det A)⁻¹ ∧
    (iwasawaUpperRatio F A h)⁻¹ = (iwasawaUpperUnits F A h).2.unit ^ 2 * (Matrix.GeneralLinearGroup.det A)⁻¹ := by
  have hd : Matrix.GeneralLinearGroup.det A =
      (iwasawaUpperUnits F A h).1.unit * (iwasawaUpperUnits F A h).2.unit := by
    apply Units.ext
    change (A : Matrix (Fin 2) (Fin 2) (Adeles F)).det = _
    simp [Matrix.det_fin_two, h, IsUnit.unit_spec]
  rw [hd]
  unfold iwasawaUpperRatio
  constructor <;> simp [pow_two, mul_inv_rev, mul_assoc, mul_comm, mul_left_comm]

private theorem upperRatio_continuous :
    Continuous (fun A : {A : AdelicGL2 F | A 1 0 = 0} => iwasawaUpperRatio F A.val A.property) := by
  apply Units.continuous_iff.mpr
  have hc (i j : Fin 2) : Continuous (fun A : {A : AdelicGL2 F | A 1 0 = 0} => A.val i j) :=
    (Units.continuous_val.comp continuous_subtype_val).matrix_elem i j
  have hd : Continuous (fun A : {A : AdelicGL2 F | A 1 0 = 0} =>
      ((Matrix.GeneralLinearGroup.det A.val)⁻¹ : (Adeles F)ˣ).val) := by
    exact Units.continuous_coe_inv.comp (Matrix.GeneralLinearGroup.continuous_det.comp continuous_subtype_val)
  constructor
  · have he : (fun A : {A : AdelicGL2 F | A 1 0 = 0} =>
        (iwasawaUpperRatio F A.val A.property).val) =
        fun A => (A.val 0 0)^2 * ((Matrix.GeneralLinearGroup.det A.val)⁻¹ : (Adeles F)ˣ).val := by
      funext A
      rw [(upperRatio_det F A.val A.property).1]
      simp only [Units.val_mul, Units.val_pow_eq_pow_val, IsUnit.unit_spec]
    change Continuous (fun A : {A : AdelicGL2 F | A 1 0 = 0} => (iwasawaUpperRatio F A.val A.property).val)
    rw [he]
    exact (hc 0 0).pow 2 |>.mul hd
  · have he : (fun A : {A : AdelicGL2 F | A 1 0 = 0} =>
        ((iwasawaUpperRatio F A.val A.property)⁻¹).val) =
        fun A => (A.val 1 1)^2 * ((Matrix.GeneralLinearGroup.det A.val)⁻¹ : (Adeles F)ˣ).val := by
      funext A
      rw [(upperRatio_det F A.val A.property).2]
      simp only [Units.val_mul, Units.val_pow_eq_pow_val, IsUnit.unit_spec]
    rw [he]
    exact (hc 1 1).pow 2 |>.mul hd

 def ordinaryUpperRatio (b : KPGlobalTorusFunctionData.ordinaryBorel F) : (Adeles F)ˣ :=
  iwasawaUpperRatio F (Classical.choose b.property) (Classical.choose_spec b.property).2

private theorem ordinaryUpperRatio_formula (b : KPGlobalTorusFunctionData.ordinaryBorel F)
    (A : AdelicGL2 F) (hA : QuotientGroup.mk' (scalarSubgroup F) A = b.val) (h : A 1 0 = 0) :
    ordinaryUpperRatio F b = iwasawaUpperRatio F A h := by
  apply iwasawaUpperRatio_scalar
  exact (Classical.choose_spec b.property).1.trans hA.symm

private theorem upper_preimage_zero (A : AdelicGL2 F)
    (h : QuotientGroup.mk' (scalarSubgroup F) A ∈ KPGlobalTorusFunctionData.ordinaryBorel F) :
    A 1 0 = 0 := by
  obtain ⟨B,hB,h10⟩ := h
  have hm := QuotientGroup.eq.mp hB
  obtain ⟨z,hz⟩ := hm
  have he : A = B * Matrix.GeneralLinearGroup.scalar (Fin 2) z := by
    change Matrix.GeneralLinearGroup.scalar (Fin 2) z = B⁻¹ * A at hz
    rw [hz]; group
  rw [he]
  simp [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.scalar, h10]

private theorem ordinaryUpperRatio_continuous : Continuous (ordinaryUpperRatio F) := by
  let q : AdelicGL2 F → AdelicPGL2 F := QuotientGroup.mk' (scalarSubgroup F)
  let S : Set (AdelicPGL2 F) := KPGlobalTorusFunctionData.ordinaryBorel F
  have hq : IsOpenQuotientMap q := QuotientGroup.isOpenQuotientMap_mk (N := scalarSubgroup F)
  apply (hq.restrictPreimage S).isQuotientMap.continuous_iff.mpr
  let u : (q ⁻¹' S) → {A : AdelicGL2 F | A 1 0 = 0} :=
    fun A => ⟨A.val, upper_preimage_zero F A.val A.property⟩
  have he : (ordinaryUpperRatio F) ∘ S.restrictPreimage q =
      (fun A : {A : AdelicGL2 F | A 1 0 = 0} => iwasawaUpperRatio F A.val A.property) ∘ u := by
    funext A
    exact ordinaryUpperRatio_formula F _ _ rfl (u A).property
  rw [he]
  exact (upperRatio_continuous F).comp (continuous_subtype_val.subtype_mk _)

private theorem fullCusp_ideleAbs_continuous : Continuous (KPGlobalTorusFunctionData.ideleAbs F) := by
  have hfinite : Continuous (FiniteIdeleGroup.absoluteNorm (K := F)) := by
    apply continuous_of_continuousAt_one
    apply (continuousAt_const (y := (1 : ℝ≥0ˣ))).congr_of_eventuallyEq
    have ho : IsOpen (FiniteIdeleGroup.integralSubgroup (K := F) : Set (FiniteIdeleGroup F)) := by
      simpa only [Finset.coe_empty, FiniteIdeleGroup.supportedAt_empty] using
        (FiniteIdeleGroup.isOpen_supportedAt (K := F) ∅)
    filter_upwards [ho.mem_nhds (Subgroup.one_mem _)] with a ha
    exact IdeleGroup.finite_absoluteNorm_eq_one_of_integral a ha
  have hidele : Continuous (IdeleGroup.absoluteNorm (K := F)) :=
    (hfinite.comp continuous_snd).mul
      ((InfiniteIdeleGroup.continuous_archimedeanNorm.comp continuous_fst).inv)
  exact (hidele.comp (IdeleGroup.equivAdeleRingUnitsContinuousMulEquiv F).symm.continuous).inv

theorem fullCusp_iwasawaNorm_continuousOn_borel
    (D : KPGlobalTorusBorelTwistCompatibility.IwasawaData F ζ hζ) :
    ContinuousOn (fun g =>
      (((KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ D g : ℝ≥0) : ℝ)))
      (KPGlobalTorusFunctionData.borel F ζ hζ : Set _) := by
  apply continuousOn_iff_continuous_restrict.mpr
  let proj : KPGlobalTorusFunctionData.borel F ζ hζ → KPGlobalTorusFunctionData.ordinaryBorel F :=
    fun b => ⟨pglProjection F ζ hζ b.val, b.property⟩
  have hp : Continuous proj :=
    ((adelic_pgl_topological_cover F ζ hζ).2.2.2.continuous.comp
      continuous_subtype_val).subtype_mk _
  have he : (KPGlobalTorusFunctionData.borel F ζ hζ : Set _).domRestrict (fun g =>
      (((KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ D g : ℝ≥0) : ℝ))) =
      fun b => (((KPGlobalTorusFunctionData.ideleAbs F (ordinaryUpperRatio F (proj b)) : ℝ≥0) : ℝ)) := by
    funext b
    obtain ⟨t,x,hb⟩ := actual_borel_factorization F ζ hζ b
    obtain ⟨B,hB,h10⟩ := b.property
    have hr := iwasawaUpperRatio_torus_root F ζ hζ t x B h10 (hB.trans (congrArg (pglProjection F ζ hζ) hb))
    have hf := KPGlobalTorusBorelTwistCompatibility.iwasawaNorm_formula F ζ hζ D t x 1
    simp only [OneMemClass.coe_one, mul_one] at hf
    change (((KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ D b.val : ℝ≥0) : ℝ)) = _
    rw [hb, hf, ordinaryUpperRatio_formula F (proj b) B hB h10, hr]
    rfl
  rw [he]
  exact NNReal.continuous_coe.comp (Units.continuous_val.comp
    ((fullCusp_ideleAbs_continuous F).comp ((ordinaryUpperRatio_continuous F).comp hp)))

theorem fullCusp_iwasawaNorm_continuous
    (D : KPGlobalTorusBorelTwistCompatibility.IwasawaData F ζ hζ) :
    Continuous (fun g =>
      (((KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ D g : ℝ≥0) : ℝ))) :=
  fullCusp_iwasawaNorm_continuous_of_borel F ζ hζ D
    (fullCusp_iwasawaNorm_continuousOn_borel F ζ hζ D)

end DedekindZetaZeroFree.KPMsResidualTailRestoration.OutgoingTailL2.CoordinateDescent

end

end

end
