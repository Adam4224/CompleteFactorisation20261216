-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DedekindZetaZeroFree.Arithmetic.RayClasses.Character
public import DZ436.P0394
public import DZ436.P0385
public import DZ436.P0397
public import DZ436.P0383
public import DZ436.P0379
public import DZ436.P0228
public import DZ436.P0292
public import DZ436.P0230
public import DZ436.P0238
public import DZ436.P0318
public import DZ436.P0284
public import DZ436.P0248
public import DZ436.P0409
public import DZ436.P0319
public import DZ436.P0302
public import DZ436.P0140
public import DZ436.P0131
public import DZ436.P0225
public import DZ436.P0205
public import DZ436.P0219

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Arithmetic.LocalFields.TotallyComplexQuadraticSignature
section






namespace DedekindZetaZeroFree.LargeSieve

open scoped NumberField Classical

theorem quadraticExtension_signature
    (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [FiniteDimensional F E]
    (hF : NumberField.IsTotallyComplex F) (hdeg : Module.finrank F E = 2) :
    NumberField.IsTotallyComplex E ∧
      NumberField.InfinitePlace.nrComplexPlaces E =
        2 * NumberField.InfinitePlace.nrComplexPlaces F := by
  haveI hFc : NumberField.IsTotallyComplex F := hF
  haveI : NumberField.IsTotallyComplex E :=
    NumberField.isTotallyComplex_of_algebra F E
  refine ⟨inferInstance, ?_⟩
  have hE := NumberField.IsTotallyComplex.finrank E
  have hF' := NumberField.IsTotallyComplex.finrank F
  have hmult : Module.finrank ℚ E =
      Module.finrank ℚ F * Module.finrank F E :=
    (Module.finrank_mul_finrank ℚ F E).symm
  rw [hdeg, hF'] at hmult
  have h2 : 2 * NumberField.InfinitePlace.nrComplexPlaces E =
      2 * (2 * NumberField.InfinitePlace.nrComplexPlaces F) := by
    rw [← hE, hmult]
    ring
  exact Nat.mul_left_cancel (by norm_num) h2

end DedekindZetaZeroFree.LargeSieve

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.PoleClearedQuadraticFactorization
section









namespace DedekindZetaZeroFree.LargeSieve

noncomputable section
open scoped NumberField Classical Topology
open Filter IsDedekindDomain

private theorem norm_le_one_of_cube {F : Type} [Field F] [NumberField F]
    {f : Ideal (𝓞 F)} (η : DedekindZetaZeroFree.RayClassCharacter F f)
    (hq : ∀ I : Ideal (𝓞 F), η I ^ 3 = η I) (I : Ideal (𝓞 F)) : ‖η I‖ ≤ 1 := by
  have hfac : η I * (η I ^ 2 - 1) = 0 := by
    have : η I * (η I ^ 2 - 1) = η I ^ 3 - η I := by ring
    rw [this, hq I, sub_self]
  rcases mul_eq_zero.mp hfac with h0 | h1
  · simp [h0]
  · have hsq : η I ^ 2 = 1 := sub_eq_zero.mp h1
    have h2 : ‖η I‖ * ‖η I‖ = 1 := by
      rw [← norm_mul, ← pow_two, hsq]; simp
    nlinarith [norm_nonneg (η I)]

private theorem quadratic_idealHeckeL_factorization_aux
    (F : Type) [Field F] [NumberField F]
    (hF : NumberField.IsTotallyComplex F)
    (f : Ideal (𝓞 F)) (hf : f ≠ ⊥)
    (η : DedekindZetaZeroFree.RayClassCharacter F f)
    (hq : ∀ I : Ideal (𝓞 F), η I ^ 3 = η I)
    (hn : ¬ η.IsPrincipal) (hp : η.IsPrimitive)
    (d : QuadraticRayExtensionData η) (s : ℂ) (hs : 1 < s.re) :
    idealHeckeL (principalUnitRayCharacter d.extension) s =
      idealHeckeL (principalUnitRayCharacter F) s * idealHeckeL η s := by
  have hη : ∀ I, ‖η I‖ ≤ 1 := fun I => norm_le_one_of_cube η hq I
  have hgrouped := principal_idealHeckeL_euler_finite_fibers_grouped F d.extension s hs
  have hbase := (principal_idealHeckeL_absolute_euler_product F s hs).2.1
  have heta := (idealHeckeL_absolute_euler_product η s hf hη hs).2
  have hprod := hbase.mul heta
  have hfun : (fun p : HeightOneSpectrum (𝓞 F) =>
        ∏' Q : {Q : HeightOneSpectrum (𝓞 d.extension) //
          Q.asIdeal.LiesOver p.asIdeal},
          (1 - (Ideal.absNorm Q.val.asIdeal : ℂ) ^ (-s))⁻¹) =
      (fun p : HeightOneSpectrum (𝓞 F) =>
        (1 - (Ideal.absNorm p.asIdeal : ℂ) ^ (-s))⁻¹ *
          (1 - η p.asIdeal * (Ideal.absNorm p.asIdeal : ℂ) ^ (-s))⁻¹) := by
    funext p
    exact quadratic_local_euler_factors F hF f hf η hq hn hp d p s hs
  exact HasProd.unique hgrouped.2 (hfun.symm ▸ hprod)

private theorem poleCleared_agrees_on_halfplane
    (F : Type) [Field F] [NumberField F]
    (hF : NumberField.IsTotallyComplex F)
    (f : Ideal (𝓞 F)) (hf : f ≠ ⊥)
    (η : DedekindZetaZeroFree.RayClassCharacter F f)
    (hq : ∀ I : Ideal (𝓞 F), η I ^ 3 = η I)
    (hn : ¬ η.IsPrincipal) (hp : η.IsPrimitive)
    (d : QuadraticRayExtensionData η)
    (pF : PrincipalHeckeWitness (principalUnitRayCharacter F))
    (pE : PrincipalHeckeWitness (principalUnitRayCharacter d.extension))
    (w : EntireHeckeWitness η) :
    ∀ s : ℂ, 1 < s.re →
      pE.Λ s = heckeCompletionFactor d.extension ⊤ s *
        idealHeckeL (principalUnitRayCharacter d.extension) s := by
  intro s hs
  refine HasSum.unique (pE.hasSum s hs) ?_
  exact ((principal_idealHeckeL_absolute_euler_product d.extension s hs).1.hasSum).mul_left _

private theorem poleCleared_base_series
    (F : Type) [Field F] [NumberField F]
    (pF : PrincipalHeckeWitness (principalUnitRayCharacter F)) :
    ∀ s : ℂ, 1 < s.re →
      pF.Λ s = heckeCompletionFactor F ⊤ s *
        idealHeckeL (principalUnitRayCharacter F) s := by
  intro s hs
  refine HasSum.unique (pF.hasSum s hs) ?_
  exact ((principal_idealHeckeL_absolute_euler_product F s hs).1.hasSum).mul_left _

private theorem poleCleared_eta_series
    {F : Type} [Field F] [NumberField F]
    {f : Ideal (𝓞 F)} (hf : f ≠ ⊥)
    (η : DedekindZetaZeroFree.RayClassCharacter F f)
    (hη : ∀ I, ‖η I‖ ≤ 1)
    (w : EntireHeckeWitness η) :
    ∀ s : ℂ, 1 < s.re →
      w.Λ s = heckeCompletionFactor F f s * idealHeckeL η s := by
  intro s hs
  refine HasSum.unique (w.hasSum s hs) ?_
  exact ((idealHeckeL_absolute_euler_product η s hf hη hs).1.hasSum).mul_left _

private theorem eq_of_agrees_on_halfplane {A B : ℂ → ℂ}
    (hA : Differentiable ℂ A) (hB : Differentiable ℂ B)
    (h : ∀ s : ℂ, 1 < s.re → A s = B s) : ∀ s : ℂ, A s = B s := by
  have hA' : AnalyticOnNhd ℂ A Set.univ :=
    Complex.analyticOnNhd_univ_iff_differentiable.mpr hA
  have hB' : AnalyticOnNhd ℂ B Set.univ :=
    Complex.analyticOnNhd_univ_iff_differentiable.mpr hB
  have hU : IsOpen {s : ℂ | 1 < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hmem : (2 : ℂ) ∈ {s : ℂ | 1 < s.re} := by norm_num
  have hev : A =ᶠ[𝓝 (2 : ℂ)] B := by
    filter_upwards [hU.mem_nhds hmem] with s hs using h s hs
  have hEq := AnalyticOnNhd.eq_of_eventuallyEq hA' hB' hev
  exact fun s => congr_fun hEq s

theorem poleClearedHecke_factorization
    (F : Type) [Field F] [NumberField F]
    (hF : NumberField.IsTotallyComplex F)
    (f : Ideal (𝓞 F)) (hf : f ≠ ⊥)
    (η : DedekindZetaZeroFree.RayClassCharacter F f)
    (hq : ∀ I : Ideal (𝓞 F), η I ^ 3 = η I)
    (hn : ¬ η.IsPrincipal) (hp : η.IsPrimitive)
    (d : QuadraticRayExtensionData η)
    (pF : PrincipalHeckeWitness (principalUnitRayCharacter F))
    (pE : PrincipalHeckeWitness (principalUnitRayCharacter d.extension))
    (w : EntireHeckeWitness η) :
    ∀ s : ℂ, pE.U s =
      Complex.exp ((heckeCompletionLogScale F d.extension f : ℂ) * s) *
        pF.U s * w.Λ s := by
  have hη : ∀ I, ‖η I‖ ≤ 1 := fun I => norm_le_one_of_cube η hq I
  have hsig := quadraticExtension_signature F d.extension hF d.degree_two
  have hexp : Differentiable ℂ (fun s : ℂ =>
      Complex.exp ((heckeCompletionLogScale F d.extension f : ℂ) * s)) :=
    Complex.differentiable_exp.comp
      ((differentiable_const (c := (heckeCompletionLogScale F d.extension f : ℂ))).mul
        differentiable_id)
  have hB : Differentiable ℂ (fun s : ℂ =>
      Complex.exp ((heckeCompletionLogScale F d.extension f : ℂ) * s) * pF.U s * w.Λ s) :=
    (hexp.mul pF.differentiable_U).mul w.differentiable
  refine eq_of_agrees_on_halfplane pE.differentiable_U hB ?_
  intro s hs
  have hE := poleCleared_agrees_on_halfplane F hF f hf η hq hn hp d pF pE w s hs
  have hFb := poleCleared_base_series F pF s hs
  have hW := poleCleared_eta_series hf η hη w s hs
  have hzeta := quadratic_idealHeckeL_factorization_aux F hF f hf η hq hn hp d s hs
  have hscale := heckeCompletionFactor_scaling F d.extension f hf hsig.2 s
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs; norm_num at hs
  have hs1 : s ≠ 1 := by intro h; rw [h] at hs; norm_num at hs
  have hU_E := pE.poleClearing s hs0 hs1
  have hU_F := pF.poleClearing s hs0 hs1
  rw [hU_E, hU_F, hE, hFb, hW, hzeta, hscale]
  ring

end

end DedekindZetaZeroFree.LargeSieve

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.QuadraticRootNumber
section










namespace DedekindZetaZeroFree.LargeSieve

open scoped NumberField Classical

theorem quadratic_entireHeckeWitness_root_number
    {F : Type} [Field F] [NumberField F]
    (hF : NumberField.IsTotallyComplex F)
    {f : Ideal (𝓞 F)} (hf : f ≠ ⊥)
    (η : DedekindZetaZeroFree.RayClassCharacter F f)
    (hp : η.IsPrimitive)
    (hq : ∀ I : Ideal (𝓞 F), η I ^ 3 = η I)
    (hn : ¬ η.IsPrincipal)
    (w : EntireHeckeWitness η) :
    w.Λdual = w.Λ ∧ w.W = 1 ∧
      (∀ s : ℂ, w.Λ s = w.Λ (1 - s)) ∧ w.Λ (2 : ℂ) ≠ 0 := by

  have hdual : w.Λdual = w.Λ := w.dual_eq_self hq

  obtain ⟨d⟩ := exists_quadraticRayExtensionData F hF f hf η hq hn

  have hsig := quadraticExtension_signature F d.extension hF d.degree_two
  haveI : NumberField.IsTotallyComplex d.extension := hsig.1

  obtain ⟨pF⟩ := exists_principalUnitHeckeWitness F hF
  obtain ⟨pE⟩ := exists_principalUnitHeckeWitness d.extension hsig.1

  have hfactor := poleClearedHecke_factorization F hF f hf η hq hn hp d pF pE w

  have hW1 : w.W = 1 :=
    rootNumber_eq_one_of_positive_scaling (heckeCompletionLogScale F d.extension f)
      pE.U pF.U w.Λ w.W
      (fun s => PrincipalHeckeWitness.U_reflection pE s)
      (fun s => PrincipalHeckeWitness.U_reflection pF s)
      hfactor
      (fun s => w.selfdual_functionalEquation hq s)
      w.norm_W
      (principalUnitHeckeWitness_U_two_ne_zero d.extension pE)

  have hL2 : w.Λ (2 : ℂ) ≠ 0 := by
    have hpE2 := principalUnitHeckeWitness_U_two_ne_zero d.extension pE
    intro hw0
    refine hpE2 ?_
    rw [hfactor 2, hw0]
    ring
  refine ⟨hdual, hW1, fun s => ?_, hL2⟩
  rw [w.selfdual_functionalEquation hq s, hW1, one_mul]

end DedekindZetaZeroFree.LargeSieve

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Ideals.FinitePrimeSupportDecomposition
section






noncomputable section
open scoped NumberField Classical

namespace DedekindZetaZeroFree.LargeSieve.Bilinear

variable {F : Type} [Field F] [NumberField F]

def badPrimes (q : Ideal (𝓞 F)) : Finset (Ideal (𝓞 F)) :=
  (UniqueFactorizationMonoid.normalizedFactors q).toFinset

def badPart (q I : Ideal (𝓞 F)) : Ideal (𝓞 F) :=
  ((UniqueFactorizationMonoid.normalizedFactors I).filter
    (fun p => p ∈ badPrimes q)).prod

def goodPart (q I : Ideal (𝓞 F)) : Ideal (𝓞 F) :=
  ((UniqueFactorizationMonoid.normalizedFactors I).filter
    (fun p => p ∉ badPrimes q)).prod

def squarefreeBadPool (q : Ideal (𝓞 F)) : Finset (Ideal (𝓞 F)) :=
  (badPrimes q).powerset.image (fun s => ∏ p ∈ s, p)

theorem mem_badPrimes {q p : Ideal (𝓞 F)} (hq : q ≠ ⊥) :
    p ∈ badPrimes q ↔ Prime p ∧ p ∣ q := by
  simpa only [badPrimes, Multiset.mem_toFinset] using
    (UniqueFactorizationMonoid.mem_normalizedFactors_iff hq :
      p ∈ UniqueFactorizationMonoid.normalizedFactors q ↔ Prime p ∧ p ∣ q)

private theorem factors_bad (q I : Ideal (𝓞 F)) :
    UniqueFactorizationMonoid.normalizedFactors (badPart q I) =
      (UniqueFactorizationMonoid.normalizedFactors I).filter (fun p => p ∈ badPrimes q) := by
  apply UniqueFactorizationMonoid.normalizedFactors_prod_eq_self_of_subset
  intro p hp
  exact (Multiset.mem_filter.mp hp).1

private theorem factors_good (q I : Ideal (𝓞 F)) :
    UniqueFactorizationMonoid.normalizedFactors (goodPart q I) =
      (UniqueFactorizationMonoid.normalizedFactors I).filter (fun p => p ∉ badPrimes q) := by
  apply UniqueFactorizationMonoid.normalizedFactors_prod_eq_self_of_subset
  intro p hp
  exact (Multiset.mem_filter.mp hp).1

theorem bad_good_factorization {q I : Ideal (𝓞 F)}
    (hq : q ≠ ⊥) (hI : I ≠ ⊥) :
    badPart q I ≠ ⊥ ∧ goodPart q I ≠ ⊥ ∧
      I = badPart q I * goodPart q I ∧ goodPart q I ⊔ q = ⊤ ∧
      (∀ p : Ideal (𝓞 F), Prime p → p ∣ badPart q I → p ∣ q) := by
  let s := UniqueFactorizationMonoid.normalizedFactors I
  have he : badPart q I ≠ ⊥ := by
    apply UniqueFactorizationMonoid.prod_ne_zero_of_subset_normalizedFactors
    intro p hp
    exact (Multiset.mem_filter.mp hp).1
  have hz : goodPart q I ≠ ⊥ := by
    apply UniqueFactorizationMonoid.prod_ne_zero_of_subset_normalizedFactors
    intro p hp
    exact (Multiset.mem_filter.mp hp).1
  have hprod : I = badPart q I * goodPart q I := by
    conv_lhs => rw [← Ideal.prod_normalizedFactors_eq_self hI]
    simp only [badPart, goodPart, ← Multiset.prod_add,
      Multiset.filter_add_not (fun p : Ideal (𝓞 F) => p ∈ badPrimes q)
        (UniqueFactorizationMonoid.normalizedFactors I)]
  have hsup : goodPart q I ⊔ q = ⊤ := by
    rw [Ideal.sup_eq_prod_inf_factors hz hq, factors_good]
    have hh : (s.filter (fun p => p ∉ badPrimes q)) ∩
        UniqueFactorizationMonoid.normalizedFactors q = 0 := by
      apply Multiset.eq_zero_of_forall_notMem
      intro p hp
      have hp' := (Multiset.mem_inter.mp hp)
      exact (Multiset.mem_filter.mp hp'.1).2 (Multiset.mem_toFinset.mpr hp'.2)
    change (s.filter (fun p => p ∉ badPrimes q) ∩
      UniqueFactorizationMonoid.normalizedFactors q).prod = ⊤
    rw [hh, Multiset.prod_zero]
    exact Ideal.one_eq_top
  refine ⟨he, hz, hprod, hsup, ?_⟩
  intro p hp hpe
  have hmem := (UniqueFactorizationMonoid.mem_normalizedFactors_iff he).mpr ⟨hp, hpe⟩
  rw [factors_bad] at hmem
  exact (mem_badPrimes hq).mp (Multiset.mem_filter.mp hmem).2 |>.2

theorem bad_good_unique {q I e z : Ideal (𝓞 F)}
    (hq : q ≠ ⊥) (hI : I ≠ ⊥) (he : e ≠ ⊥) (hz : z ≠ ⊥)
    (hIz : I = e * z) (hzq : z ⊔ q = ⊤)
    (heq : ∀ p : Ideal (𝓞 F), Prime p → p ∣ e → p ∣ q) :
    e = badPart q I ∧ z = goodPart q I := by
  have hcop : IsRelPrime z q := (Ideal.isCoprime_iff_sup_eq.mpr hzq).isRelPrime
  have hfe : (UniqueFactorizationMonoid.normalizedFactors e).filter
      (fun p => p ∈ badPrimes q) = UniqueFactorizationMonoid.normalizedFactors e := by
    apply Multiset.filter_eq_self.mpr
    intro p hp
    exact (mem_badPrimes hq).mpr
      ⟨UniqueFactorizationMonoid.prime_of_normalized_factor p hp,
        heq p (UniqueFactorizationMonoid.prime_of_normalized_factor p hp)
          (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hp)⟩
  have hfz : (UniqueFactorizationMonoid.normalizedFactors z).filter
      (fun p => p ∈ badPrimes q) = 0 := by
    apply Multiset.eq_zero_of_forall_notMem
    intro p hp
    obtain ⟨hpz, hpq⟩ := Multiset.mem_filter.mp hp
    have hprime := UniqueFactorizationMonoid.prime_of_normalized_factor p hpz
    exact hprime.not_isUnit (hcop
      (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hpz) ((mem_badPrimes hq).mp hpq).2)
  have heb : e = badPart q I := by
    rw [badPart, hIz, UniqueFactorizationMonoid.normalizedFactors_mul he hz,
      Multiset.filter_add, hfe, hfz, add_zero, Ideal.prod_normalizedFactors_eq_self he]
  refine ⟨heb, ?_⟩
  apply mul_left_cancel₀ he
  rw [← hIz, heb]
  exact (bad_good_factorization hq hI).2.2.1

theorem squarefree_bad_good {q I : Ideal (𝓞 F)}
    (hq : q ≠ ⊥) (hI : I ≠ ⊥) (hsf : Squarefree I) :
    Squarefree (badPart q I) ∧ Squarefree (goodPart q I) := by
  rw [(bad_good_factorization hq hI).2.2.1] at hsf
  exact ⟨hsf.of_mul_left, hsf.of_mul_right⟩

private theorem factors_prod_subset {q : Ideal (𝓞 F)} (hq : q ≠ ⊥)
    {s : Finset (Ideal (𝓞 F))} (hs : s ⊆ badPrimes q) :
    UniqueFactorizationMonoid.normalizedFactors (∏ p ∈ s, p) = s.val := by
  rw [Finset.prod_eq_multiset_prod]
  simp only [Multiset.map_id']
  apply UniqueFactorizationMonoid.normalizedFactors_prod_of_prime
  intro p hp
  exact ((mem_badPrimes hq).mp (hs (Finset.mem_def.mpr hp))).1

private theorem supported_subset {q e : Ideal (𝓞 F)} (hq : q ≠ ⊥) (he : e ≠ ⊥)
    (hsf : Squarefree e) (hsup : ∀ p : Ideal (𝓞 F), Prime p → p ∣ e → p ∣ q) :
    ∃! s : Finset (Ideal (𝓞 F)), s ⊆ badPrimes q ∧ e = ∏ p ∈ s, p := by
  let s := (UniqueFactorizationMonoid.normalizedFactors e).toFinset
  have hn := (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors he).mp hsf
  have hv : s.val = UniqueFactorizationMonoid.normalizedFactors e := by
    exact (Multiset.toFinset_val _).trans (Multiset.dedup_eq_self.mpr hn)
  have hs : s ⊆ badPrimes q := by
    intro p hp
    have hp' : p ∈ UniqueFactorizationMonoid.normalizedFactors e := Multiset.mem_toFinset.mp hp
    have hprime := UniqueFactorizationMonoid.prime_of_normalized_factor p hp'
    exact (mem_badPrimes hq).mpr ⟨hprime, hsup p hprime
      (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hp')⟩
  refine ⟨s, ⟨hs, ?_⟩, ?_⟩
  · rw [Finset.prod_eq_multiset_prod]
    simp only [Multiset.map_id', hv, Ideal.prod_normalizedFactors_eq_self he]
  · intro t ht
    apply Finset.val_injective
    rw [hv, ht.2, factors_prod_subset hq ht.1]

theorem mem_squarefreeBadPool {q e : Ideal (𝓞 F)} (hq : q ≠ ⊥) :
    e ∈ squarefreeBadPool q ↔ e ≠ ⊥ ∧ Squarefree e ∧
      (∀ p : Ideal (𝓞 F), Prime p → p ∣ e → p ∣ q) := by
  constructor
  · intro he
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp he
    have hs' : s ⊆ badPrimes q := Finset.mem_powerset.mp hs
    have hne : (∏ p ∈ s, p) ≠ ⊥ := by
      change (∏ p ∈ s, p) ≠ 0
      rw [Finset.prod_ne_zero_iff]
      intro p hp
      exact ((mem_badPrimes hq).mp (hs' hp)).1.ne_zero
    refine ⟨hne, ?_, ?_⟩
    · exact (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hne).mpr
        (by rw [factors_prod_subset hq hs']; exact s.nodup)
    · intro p hprime hp
      have hmem := (UniqueFactorizationMonoid.mem_normalizedFactors_iff hne).mpr
        ⟨hprime, hp⟩
      rw [factors_prod_subset hq hs'] at hmem
      exact ((mem_badPrimes hq).mp (hs' (Finset.mem_def.mpr hmem))).2
  · rintro ⟨he, hsf, hsup⟩
    obtain ⟨s, ⟨hs, rfl⟩, _⟩ := supported_subset hq he hsf hsup
    exact Finset.mem_image.mpr ⟨s, Finset.mem_powerset.mpr hs, rfl⟩

theorem badPart_mem_squarefreeBadPool {q I : Ideal (𝓞 F)}
    (hq : q ≠ ⊥) (hI : I ≠ ⊥) (hsf : Squarefree I) :
    badPart q I ∈ squarefreeBadPool q := by
  exact (mem_squarefreeBadPool hq).mpr ⟨(bad_good_factorization hq hI).1,
    (squarefree_bad_good hq hI hsf).1, (bad_good_factorization hq hI).2.2.2.2⟩

end DedekindZetaZeroFree.LargeSieve.Bilinear

end

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Bilinear.SigmaFourKernelsAndReindexing
section










section

noncomputable section
open scoped NumberField Classical
namespace DedekindZetaZeroFree.LargeSieve.WeightedSeries.Sigma4
variable {F : Type} [Field F] [NumberField F]

def primeToSquarefreeKernel (c I : Ideal (𝓞 F)) : Ideal (𝓞 F) :=
  ∏ p ∈ (UniqueFactorizationMonoid.normalizedFactors
    (DedekindZetaZeroFree.LargeSieve.Sieve.squarefreeKernel I)).toFinset.filter (fun p => ¬ p ∣ c), p

def sc (c I : Ideal (𝓞 F)) : ℝ :=
  (Ideal.absNorm (primeToSquarefreeKernel c I) : ℝ)

def HasRapidDecayAtInfinity (h : ℝ → ℂ) : Prop :=
  ∀ A : ℝ, 0 ≤ A → ∃ C R : ℝ, 0 ≤ C ∧ 1 ≤ R ∧
    ∀ t : ℝ, R ≤ t → ‖h t‖ ≤ C * Real.rpow t (-A)

def S4Term (c m : Ideal (𝓞 F)) (K : ℝ) (h : ℝ → ℂ) (X : ℝ)
    {f : Ideal (𝓞 F)} (η : DedekindZetaZeroFree.RayClassCharacter F f)
    (I : Ideal (𝓞 F)) : ℂ :=
  if I ≠ ⊥ ∧ I ⊔ m = ⊤ ∧ sc c I ≤ K then
    h ((Ideal.absNorm I : ℝ) / X) * η I else 0

def S4 (c m : Ideal (𝓞 F)) (K : ℝ) (h : ℝ → ℂ) (X : ℝ)
    {f : Ideal (𝓞 F)} (η : DedekindZetaZeroFree.RayClassCharacter F f) : ℂ :=
  ∑' I, S4Term c m K h X η I

def S4allTerm (m : Ideal (𝓞 F)) (h : ℝ → ℂ) (X : ℝ)
    {f : Ideal (𝓞 F)} (η : DedekindZetaZeroFree.RayClassCharacter F f)
    (I : Ideal (𝓞 F)) : ℂ :=
  if I ≠ ⊥ ∧ I ⊔ m = ⊤ then h ((Ideal.absNorm I : ℝ) / X) * η I else 0

def S4all (m : Ideal (𝓞 F)) (h : ℝ → ℂ) (X : ℝ)
    {f : Ideal (𝓞 F)} (η : DedekindZetaZeroFree.RayClassCharacter F f) : ℂ :=
  ∑' I, S4allTerm m h X η I

def S4finite (c m : Ideal (𝓞 F)) (K : ℝ) (h : ℝ → ℂ) (X R : ℝ)
    {f : Ideal (𝓞 F)} (η : DedekindZetaZeroFree.RayClassCharacter F f) : ℂ :=
  ∑ I ∈ DedekindZetaZeroFree.LargeSieve.boundedNormIdeals F (R * X), S4Term c m K h X η I

def weightedSquareSeries (m : Ideal (𝓞 F)) (h : ℝ → ℂ) (X : ℝ)
    {f : Ideal (𝓞 F)} (η : DedekindZetaZeroFree.RayClassCharacter F f)
    (a : Ideal (𝓞 F)) : ℂ :=
  ∑' b : Ideal (𝓞 F), if b ≠ ⊥ ∧ b ⊔ (m * f) = ⊤ then
    h ((Ideal.absNorm a : ℝ) * (Ideal.absNorm b : ℝ) ^ 2 / X) * (η b) ^ 2 else 0

def squareWeightSeries (m f : Ideal (𝓞 F)) (h : ℝ → ℂ) (X : ℝ)
    (a : Ideal (𝓞 F)) : ℂ :=
  ∑' b : Ideal (𝓞 F), if b ≠ ⊥ ∧ b ⊔ (m * f) = ⊤ then
    h ((Ideal.absNorm a : ℝ) * (Ideal.absNorm b : ℝ) ^ 2 / X) else 0

end DedekindZetaZeroFree.LargeSieve.WeightedSeries.Sigma4

end

end

section

noncomputable section
open scoped NumberField Classical
namespace DedekindZetaZeroFree.LargeSieve.WeightedSeries.Sigma4
variable {F : Type} [Field F] [NumberField F]

private theorem upper_support_bound (h : ℝ → ℂ) (hh : HasCompactSupport h) :
    ∃ R : ℝ, 0 < R ∧ ∀ t : ℝ, h t ≠ 0 → t ≤ R := by
  obtain ⟨B, hB⟩ := hh.bddAbove
  refine ⟨max B 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro t ht
  exact le_trans (hB (subset_closure ht)) (le_max_left _ _)

private theorem term_norm_bound {c m f : Ideal (𝓞 F)} (K : ℝ)
    (h : ℝ → ℂ) {X R : ℝ} (hX : 0 < X)
    (hR : ∀ t : ℝ, h t ≠ 0 → t ≤ R)
    (η : DedekindZetaZeroFree.RayClassCharacter F f) (I : Ideal (𝓞 F))
    (hI : S4Term c m K h X η I ≠ 0) : (Ideal.absNorm I : ℝ) ≤ R * X := by
  have hw : h ((Ideal.absNorm I : ℝ) / X) ≠ 0 := by
    by_cases hc : I ≠ ⊥ ∧ I ⊔ m = ⊤ ∧ sc c I ≤ K
    · exact (mul_ne_zero_iff.mp (by simpa [S4Term, hc] using hI)).1
    · simp [S4Term, hc] at hI
  exact (div_le_iff₀ hX).mp (hR _ hw)

private theorem allterm_norm_bound {m f : Ideal (𝓞 F)}
    (h : ℝ → ℂ) {X R : ℝ} (hX : 0 < X)
    (hR : ∀ t : ℝ, h t ≠ 0 → t ≤ R)
    (η : DedekindZetaZeroFree.RayClassCharacter F f) (I : Ideal (𝓞 F))
    (hI : S4allTerm m h X η I ≠ 0) : (Ideal.absNorm I : ℝ) ≤ R * X := by
  have hw : h ((Ideal.absNorm I : ℝ) / X) ≠ 0 := by
    by_cases hc : I ≠ ⊥ ∧ I ⊔ m = ⊤
    · exact (mul_ne_zero_iff.mp (by simpa [S4allTerm, hc] using hI)).1
    · simp [S4allTerm, hc] at hI
  exact (div_le_iff₀ hX).mp (hR _ hw)

theorem compact_support_api :
    (∀ {c m f : Ideal (𝓞 F)} (K : ℝ)
    (h : ℝ → ℂ) (hh : HasCompactSupport h) {X : ℝ} (hX : 0 < X)
    (η : DedekindZetaZeroFree.RayClassCharacter F f),
    (Function.support (S4Term c m K h X η)).Finite) ∧
    (∀ {m f : Ideal (𝓞 F)}
    (h : ℝ → ℂ) (hh : HasCompactSupport h) {X : ℝ} (hX : 0 < X)
    (η : DedekindZetaZeroFree.RayClassCharacter F f),
    (Function.support (S4allTerm m h X η)).Finite) ∧
    (∀ {c m f : Ideal (𝓞 F)} (K : ℝ)
    (h : ℝ → ℂ) (hh : HasCompactSupport h) {X : ℝ} (hX : 0 < X)
    (η : DedekindZetaZeroFree.RayClassCharacter F f),
    ∃ R : ℝ, 0 < R ∧ (∀ t : ℝ, h t ≠ 0 → t ≤ R) ∧
      S4 c m K h X η = S4finite c m K h X R η) ∧
    (∀ (h : ℝ → ℂ) (hh : HasCompactSupport h),
    HasRapidDecayAtInfinity h) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c m f K h hh X hX η
    obtain ⟨R, _, hR⟩ := upper_support_bound h hh
    exact (DedekindZetaZeroFree.LargeSieve.finite_ideals_absNorm_le F (R * X)).subset
      (fun I hI => term_norm_bound K h hX hR η I hI)
  · intro m f h hh X hX η
    obtain ⟨R, _, hR⟩ := upper_support_bound h hh
    exact (DedekindZetaZeroFree.LargeSieve.finite_ideals_absNorm_le F (R * X)).subset
      (fun I hI => allterm_norm_bound h hX hR η I hI)
  · intro c m f K h hh X hX η
    obtain ⟨R, hR0, hR⟩ := upper_support_bound h hh
    refine ⟨R, hR0, hR, ?_⟩
    apply tsum_eq_sum'
    intro I hI
    exact DedekindZetaZeroFree.LargeSieve.mem_boundedNormIdeals.mpr (term_norm_bound K h hX hR η I hI)
  · intro h hh A hA
    obtain ⟨R, hR0, hR⟩ := upper_support_bound h hh
    refine ⟨0, max 1 (R + 1), le_refl 0, le_max_left _ _, ?_⟩
    intro t ht
    have hz : h t = 0 := by
      by_contra hn
      have := hR t hn
      have := le_trans (le_max_right 1 (R + 1)) ht
      linarith
    simp [hz]

end DedekindZetaZeroFree.LargeSieve.WeightedSeries.Sigma4

end

end

section

noncomputable section
open scoped NumberField Classical
namespace DedekindZetaZeroFree.LargeSieve.WeightedSeries.Sigma4
variable {F : Type} [Field F] [NumberField F]

theorem kernel_algebra :
    (∀ (c a b : Ideal (𝓞 F)) (ha : a ≠ ⊥) (hb : b ≠ ⊥),
    sc c (a * b ^ 2) = sc c a) ∧
    (∀ {c m a : Ideal (𝓞 F)} (hc : c ≠ ⊥)
    (hm : m ≠ ⊥) (hcm : c.radical ∣ m) (ha : Squarefree a) (ham : a ⊔ m = ⊤),
    sc c a = (Ideal.absNorm a : ℝ)) := by
  classical
  constructor
  · intro c a b ha hb
    have hab : a * b ^ 2 ≠ ⊥ := mul_ne_zero ha (pow_ne_zero _ hb)
    have hkernel : DedekindZetaZeroFree.LargeSieve.Sieve.squarefreeKernel (a * b ^ 2) =
        DedekindZetaZeroFree.LargeSieve.Sieve.squarefreeKernel a := by
      unfold DedekindZetaZeroFree.LargeSieve.Sieve.squarefreeKernel
      rw [if_neg hab, if_neg ha,
        UniqueFactorizationMonoid.normalizedFactors_mul ha (pow_ne_zero _ hb),
        UniqueFactorizationMonoid.normalizedFactors_pow]
      congr 1
      ext p
      simp only [Finset.mem_filter, Multiset.mem_toFinset, Multiset.mem_add,
        Multiset.count_add, two_nsmul, Multiset.count_add]
      constructor
      · intro hp
        have hcount : (UniqueFactorizationMonoid.normalizedFactors a).count p % 2 = 1 := by
          omega
        exact ⟨Multiset.count_pos.mp (by omega), hcount⟩
      · intro hp
        exact ⟨Or.inl hp.1, by omega⟩
    simp only [sc, primeToSquarefreeKernel, hkernel]
  · intro c m a hc hm hcm ha ham
    have hcopc : a ⊔ c = ⊤ := by
      by_contra hne
      obtain ⟨p, hp_max, hp_le⟩ := Ideal.exists_le_maximal (a ⊔ c) hne
      have hp_prime : p.IsPrime := hp_max.isPrime
      have ha_le : a ≤ p := le_trans le_sup_left hp_le
      have hc_le : c ≤ p := le_trans le_sup_right hp_le
      have hm_le : m ≤ p :=
        le_trans (Ideal.dvd_iff_le.mp hcm)
          ((Ideal.IsPrime.radical_le_iff hp_prime).mpr hc_le)
      have htop : (⊤ : Ideal (𝓞 F)) ≤ p := by
        rw [← ham]
        exact sup_le ha_le hm_le
      exact hp_prime.ne_top (top_le_iff.mp htop)
    have hfilter : ∀ p ∈ (UniqueFactorizationMonoid.normalizedFactors a).toFinset,
        ¬ p ∣ c := by
      intro p hp hpc
      have hpmem := Multiset.mem_toFinset.mp hp
      have hpprime := UniqueFactorizationMonoid.prime_of_normalized_factor p hpmem
      have hpdvd := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hpmem
      have htop : (⊤ : Ideal (𝓞 F)) ≤ p := by
        rw [← hcopc]
        exact sup_le (Ideal.dvd_iff_le.mp hpdvd) (Ideal.dvd_iff_le.mp hpc)
      exact hpprime.not_isUnit (Ideal.isUnit_iff.mpr (top_le_iff.mp htop))
    have hnodup :=
      (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors ha.ne_zero).mp ha
    rw [sc, primeToSquarefreeKernel, DedekindZetaZeroFree.LargeSieve.Sieve.squarefreeKernel_eq_self ha,
      Finset.filter_true_of_mem hfilter, Finset.prod_eq_multiset_prod,
      Multiset.map_id', Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup,
      Ideal.prod_normalizedFactors_eq_self ha.ne_zero]

end DedekindZetaZeroFree.LargeSieve.WeightedSeries.Sigma4

end

end

section

noncomputable section
open scoped NumberField Classical
namespace DedekindZetaZeroFree.LargeSieve.WeightedSeries.Sigma4
variable {F : Type} [Field F] [NumberField F]

private lemma norm_one_le {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) :
    (1 : ℝ) ≤ (Ideal.absNorm I : ℝ) := by
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (fun h => hI (Ideal.absNorm_eq_zero_iff.mp h))

private lemma rapid_summable (h : ℝ → ℂ) (hh : HasRapidDecayAtInfinity h)
    (t : Ideal (𝓞 F) → ℝ) (u : ℝ) (hu : 0 < u)
    (ht : ∀ I, I ≠ ⊥ → u * (Ideal.absNorm I : ℝ) ≤ t I) :
    Summable (fun I => if I = ⊥ then (0 : ℝ) else ‖h (t I)‖) := by
  obtain ⟨C, R, hC, hR, hdec⟩ := hh 2 (by norm_num)
  let s := DedekindZetaZeroFree.LargeSieve.boundedNormIdeals F (R / u)
  let g : Ideal (𝓞 F) → ℝ := fun I => if I = ⊥ then 0 else ‖h (t I)‖
  have hsmall : Summable (fun I => if I ∈ s then g I else 0) := by
    apply summable_of_ne_finset_zero (s := s)
    intro I hI
    simp [hI]
  have hmajor : Summable (fun I : Ideal (𝓞 F) =>
      C * u ^ (-(2 : ℝ)) * (if I = ⊥ then 0 else (Ideal.absNorm I : ℝ) ^ (-(2 : ℝ)))) :=
    (DedekindZetaZeroFree.LargeSieve.summable_ideal_inverse_power F 2 (by norm_num)).mul_left _
  refine Summable.of_nonneg_of_le (g := g) (fun I => by dsimp [g]; split <;> positivity)
      ?_ (hsmall.add hmajor)
  intro I
  by_cases hI : I = ⊥
  · simp [g, hI]
  by_cases hmem : I ∈ s
  · simp only [if_pos hmem, if_neg hI]
    exact le_add_of_nonneg_right (by positivity)
  · simp only [if_neg hmem, if_neg hI, zero_add]
    have hN : 0 < (Ideal.absNorm I : ℝ) := lt_of_lt_of_le zero_lt_one (norm_one_le hI)
    have hlt : R / u < (Ideal.absNorm I : ℝ) :=
      lt_of_not_ge (fun hn => hmem (DedekindZetaZeroFree.LargeSieve.mem_boundedNormIdeals.mpr hn))
    have hRt : R ≤ t I := le_trans (le_of_lt ((div_lt_iff₀ hu).mp hlt))
      (by simpa [mul_comm] using ht I hI)
    dsimp only [g]
    rw [if_neg hI]
    calc
      ‖h (t I)‖ ≤ C * (t I) ^ (-(2 : ℝ)) := hdec _ hRt
      _ ≤ C * (u * (Ideal.absNorm I : ℝ)) ^ (-(2 : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ hC
        exact Real.rpow_le_rpow_of_nonpos (mul_pos hu hN) (ht I hI) (by norm_num)
      _ = C * u ^ (-(2 : ℝ)) * (Ideal.absNorm I : ℝ) ^ (-(2 : ℝ)) := by
        rw [Real.mul_rpow hu.le hN.le]
        ring

theorem rapid_convergence_api :
    (∀ {m f : Ideal (𝓞 F)} (hf : f ≠ ⊥)
    (h : ℝ → ℂ) (hh : HasRapidDecayAtInfinity h) {X : ℝ} (hX : 0 < X)
    (η : DedekindZetaZeroFree.RayClassCharacter F f),
    Summable (fun I => ‖S4allTerm m h X η I‖)) ∧
    (∀ {c m f : Ideal (𝓞 F)} (hf : f ≠ ⊥) (K : ℝ)
    (h : ℝ → ℂ) (hh : HasRapidDecayAtInfinity h) {X : ℝ} (hX : 0 < X)
    (η : DedekindZetaZeroFree.RayClassCharacter F f),
    Summable (fun I => ‖S4Term c m K h X η I‖)) ∧
    (∀ {m f a : Ideal (𝓞 F)}
    (hf : f ≠ ⊥) (ha : a ≠ ⊥) (h : ℝ → ℂ) (hh : HasRapidDecayAtInfinity h)
    {X : ℝ} (hX : 0 < X) (η : DedekindZetaZeroFree.RayClassCharacter F f),
    Summable (fun b : Ideal (𝓞 F) => ‖if b ≠ ⊥ ∧ b ⊔ (m * f) = ⊤ then
      h ((Ideal.absNorm a : ℝ) * (Ideal.absNorm b : ℝ) ^ 2 / X) * (η b) ^ 2 else 0‖) ∧
    Summable (fun b : Ideal (𝓞 F) => ‖if b ≠ ⊥ ∧ b ⊔ (m * f) = ⊤ then
      h ((Ideal.absNorm a : ℝ) * (Ideal.absNorm b : ℝ) ^ 2 / X) else 0‖)) := by
  have hlinear (h : ℝ → ℂ) (hh : HasRapidDecayAtInfinity h) (X : ℝ) (hX : 0 < X) :
      Summable (fun I : Ideal (𝓞 F) => if I = ⊥ then (0 : ℝ) else
        ‖h ((Ideal.absNorm I : ℝ) / X)‖) := by
    apply rapid_summable h hh _ X⁻¹ (inv_pos.mpr hX)
    intro I _
    simp [div_eq_mul_inv, mul_comm]
  refine ⟨?_, ?_, ?_⟩
  · intro m f hf h hh X hX η
    apply Summable.of_nonneg_of_le (fun I => norm_nonneg _) _ (hlinear h hh X hX)
    intro I
    simp only [S4allTerm]
    by_cases hI : I ≠ ⊥ ∧ I ⊔ m = ⊤
    · rw [if_pos hI, if_neg hI.1, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _)
        (DedekindZetaZeroFree.LargeSieve.RayOperations.norm_le_one η I)
    · simp only [if_neg hI, norm_zero]
      split <;> positivity
  · intro c m f hf K h hh X hX η
    apply Summable.of_nonneg_of_le (fun I => norm_nonneg _) _ (hlinear h hh X hX)
    intro I
    simp only [S4Term]
    by_cases hI : I ≠ ⊥ ∧ I ⊔ m = ⊤ ∧ sc c I ≤ K
    · rw [if_pos hI, if_neg hI.1, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _)
        (DedekindZetaZeroFree.LargeSieve.RayOperations.norm_le_one η I)
    · simp only [if_neg hI, norm_zero]
      split <;> positivity
  · intro m f a hf ha h hh X hX η
    have hA : 0 < (Ideal.absNorm a : ℝ) := lt_of_lt_of_le zero_lt_one (norm_one_le ha)
    have hs := rapid_summable h hh
      (fun b : Ideal (𝓞 F) => (Ideal.absNorm a : ℝ) * (Ideal.absNorm b : ℝ) ^ 2 / X)
      ((Ideal.absNorm a : ℝ) / X) (div_pos hA hX) (by
        intro b hb
        have hb1 := norm_one_le hb
        have hb2 : (Ideal.absNorm b : ℝ) ≤ (Ideal.absNorm b : ℝ) ^ 2 := by nlinarith
        simpa [div_mul_eq_mul_div] using
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb2 hA.le) hX.le)
    constructor
    · apply Summable.of_nonneg_of_le (fun b => norm_nonneg _) _ hs
      intro b
      by_cases hb : b ≠ ⊥ ∧ b ⊔ (m * f) = ⊤
      · rw [if_pos hb, if_neg hb.1, norm_mul, norm_pow]
        have hη := DedekindZetaZeroFree.LargeSieve.RayOperations.norm_le_one η b
        exact mul_le_of_le_one_right (norm_nonneg _) (by nlinarith [norm_nonneg (η b)])
      · simp only [if_neg hb, norm_zero]
        split <;> positivity
    · apply Summable.of_nonneg_of_le (fun b => norm_nonneg _) _ hs
      intro b
      split_ifs with hb <;> simp_all

end DedekindZetaZeroFree.LargeSieve.WeightedSeries.Sigma4

end

end

section

noncomputable section
open scoped NumberField Classical
namespace DedekindZetaZeroFree.LargeSieve.WeightedSeries.Sigma4
variable {F : Type} [Field F] [NumberField F]

 abbrev SfIdeals (F : Type) [Field F] [NumberField F] :=
  {a : Ideal (𝓞 F) // a ≠ ⊥ ∧ Squarefree a}

 abbrev NzIdeals (F : Type) [Field F] [NumberField F] :=
  {b : Ideal (𝓞 F) // b ≠ ⊥}

 def squareMap (p : SfIdeals F × NzIdeals F) : Ideal (𝓞 F) :=
  p.1.val * p.2.val ^ 2

private theorem squareMap_injective : Function.Injective (squareMap (F := F)) := by
  classical
  intro p q heq
  have hc := congrArg UniqueFactorizationMonoid.normalizedFactors heq
  change UniqueFactorizationMonoid.normalizedFactors (p.1.val * p.2.val ^ 2) =
    UniqueFactorizationMonoid.normalizedFactors (q.1.val * q.2.val ^ 2) at hc
  simp only [UniqueFactorizationMonoid.normalizedFactors_mul p.1.property.1
    (pow_ne_zero 2 p.2.property),
    UniqueFactorizationMonoid.normalizedFactors_mul q.1.property.1
    (pow_ne_zero 2 q.2.property), UniqueFactorizationMonoid.normalizedFactors_pow] at hc
  have hp := Multiset.nodup_iff_count_le_one.mp
    ((UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors
      p.1.property.1).mp p.1.property.2)
  have hq := Multiset.nodup_iff_count_le_one.mp
    ((UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors
      q.1.property.1).mp q.1.property.2)
  have hcount (a : Ideal (𝓞 F)) :
      (UniqueFactorizationMonoid.normalizedFactors p.1.val).count a =
        (UniqueFactorizationMonoid.normalizedFactors q.1.val).count a ∧
      (UniqueFactorizationMonoid.normalizedFactors p.2.val).count a =
        (UniqueFactorizationMonoid.normalizedFactors q.2.val).count a := by
    have h := congrArg (Multiset.count a) hc
    simp only [Multiset.count_add, Multiset.count_nsmul] at h
    have := hp a
    have := hq a
    omega
  have ha : p.1.val = q.1.val := associated_iff_eq.mp
    ((UniqueFactorizationMonoid.associated_iff_normalizedFactors_eq_normalizedFactors
      p.1.property.1 q.1.property.1).mpr (Multiset.ext.mpr fun a => (hcount a).1))
  have hb : p.2.val = q.2.val := associated_iff_eq.mp
    ((UniqueFactorizationMonoid.associated_iff_normalizedFactors_eq_normalizedFactors
      p.2.property q.2.property).mpr (Multiset.ext.mpr fun a => (hcount a).2))
  exact Prod.ext (Subtype.ext ha) (Subtype.ext hb)

private theorem squareMap_range {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) :
    I ∈ Set.range (squareMap (F := F)) := by
  obtain ⟨b, a, heq, hsf⟩ := exists_sq_mul_squarefree I
  have ha : a ≠ ⊥ := by
    intro hz
    simp [hz] at heq
    exact hI heq.symm
  have hb : b ≠ ⊥ := by
    intro hz
    simp [hz] at heq
    exact hI heq.symm
  exact ⟨(⟨a, ha, hsf⟩, ⟨b, hb⟩), by simpa [squareMap, mul_comm] using heq⟩

private theorem sup_square (a b m : Ideal (𝓞 F)) :
    (a * b ^ 2) ⊔ m = ⊤ ↔ a ⊔ m = ⊤ ∧ b ⊔ m = ⊤ := by
  simp only [← Ideal.isCoprime_iff_sup_eq, IsCoprime.mul_left_iff,
    IsCoprime.pow_left_iff (by norm_num : 0 < (2 : ℕ))]

private theorem sup_product (b m f : Ideal (𝓞 F)) :
    b ⊔ (m * f) = ⊤ ↔ b ⊔ m = ⊤ ∧ b ⊔ f = ⊤ := by
  simp only [← Ideal.isCoprime_iff_sup_eq, IsCoprime.mul_right_iff]

private theorem reindex (m : Ideal (𝓞 F)) {f : Ideal (𝓞 F)}
    (h : ℝ → ℂ) (X : ℝ) (η : DedekindZetaZeroFree.RayClassCharacter F f)
    (P : Ideal (𝓞 F) → Prop)
    (hP : ∀ a b : Ideal (𝓞 F), a ≠ ⊥ → b ≠ ⊥ → (P (a * b ^ 2) ↔ P a))
    (hsum : Summable (fun I : Ideal (𝓞 F) =>
      if I ≠ ⊥ ∧ I ⊔ m = ⊤ ∧ P I then
        h ((Ideal.absNorm I : ℝ) / X) * η I else 0)) :
    (∑' I : Ideal (𝓞 F), if I ≠ ⊥ ∧ I ⊔ m = ⊤ ∧ P I then
      h ((Ideal.absNorm I : ℝ) / X) * η I else 0) =
    ∑' a : Ideal (𝓞 F), if a ≠ ⊥ ∧ Squarefree a ∧ a ⊔ m = ⊤ ∧ P a then
      η a * weightedSquareSeries m h X η a else 0 := by
  classical
  let T : Ideal (𝓞 F) → ℂ := fun I =>
    if I ≠ ⊥ ∧ I ⊔ m = ⊤ ∧ P I then h ((Ideal.absNorm I : ℝ) / X) * η I else 0
  have ht (a : SfIdeals F) (b : NzIdeals F) :
      T (squareMap (a, b)) =
      if a.val ⊔ m = ⊤ ∧ P a.val then
        η a.val * (if b.val ⊔ (m * f) = ⊤ then
          h ((Ideal.absNorm a.val : ℝ) * (Ideal.absNorm b.val : ℝ) ^ 2 / X) *
            (η b.val) ^ 2 else 0) else 0 := by
    have h0 : a.val * b.val ^ 2 ≠ ⊥ := mul_ne_zero a.property.1
      (pow_ne_zero _ b.property)
    have hb2 : b.val ^ 2 ≠ ⊥ := pow_ne_zero _ b.property
    have hn : (Ideal.absNorm (a.val * b.val ^ 2) : ℝ) =
        (Ideal.absNorm a.val : ℝ) * (Ideal.absNorm b.val : ℝ) ^ 2 := by
      simp
    have he : η (a.val * b.val ^ 2) = η a.val * (η b.val) ^ 2 := by
      simp only [pow_two, η.map_mul']
    simp only [T, squareMap, h0, true_and, sup_square, hP _ _ a.property.1 b.property,
      hn, he, sup_product]
    by_cases ha : a.val ⊔ m = ⊤ ∧ P a.val
    · by_cases hbm : b.val ⊔ m = ⊤
      · by_cases hbf : b.val ⊔ f = ⊤
        · simp [a.property.1, b.property, hb2, ha.1, ha.2, hbm, hbf, mul_assoc, mul_comm, mul_left_comm]
        · have hz : η b.val = 0 := (η.eq_zero_iff' b.val).mpr (Or.inr hbf)
          simp [ha.1, ha.2, hbm, hbf, hz]
      · simp [ha.1, ha.2, hbm]
    · have hx : ¬ ((a.val ⊔ m = ⊤ ∧ b.val ⊔ m = ⊤) ∧ P a.val) := by
        tauto
      simp [ha, hx]
  have heq : (∑' I, T I) = ∑' p : SfIdeals F × NzIdeals F, T (squareMap p) := by
    symm
    apply squareMap_injective.tsum_eq
    intro I hI
    apply squareMap_range
    intro hz
    apply hI
    simp [T, hz]
  rw [heq]
  have hs : Summable (fun p : SfIdeals F × NzIdeals F => T (squareMap p)) :=
    hsum.comp_injective squareMap_injective
  rw [hs.tsum_prod]
  have hi (a : SfIdeals F) :
      (∑' b : NzIdeals F, T (squareMap (a, b))) =
      if a.val ⊔ m = ⊤ ∧ P a.val then
        η a.val * weightedSquareSeries m h X η a.val else 0 := by
    simp_rw [ht]
    by_cases ha : a.val ⊔ m = ⊤ ∧ P a.val
    · simp only [if_pos ha, tsum_mul_left]
      congr 1
      refine (tsum_subtype {b : Ideal (𝓞 F) | b ≠ ⊥}
        (fun b => if b ⊔ (m * f) = ⊤ then
          h ((Ideal.absNorm a.val : ℝ) * (Ideal.absNorm b : ℝ) ^ 2 / X) *
            (η b) ^ 2 else 0)).trans ?_
      unfold weightedSquareSeries
      apply tsum_congr
      intro b
      by_cases hb : b ≠ ⊥ <;>
        simp [Set.indicator, hb, weightedSquareSeries]
    · simp [ha]
  simp_rw [hi]
  refine (tsum_subtype {a : Ideal (𝓞 F) | a ≠ ⊥ ∧ Squarefree a}
    (fun a => if a ⊔ m = ⊤ ∧ P a then
      η a * weightedSquareSeries m h X η a else 0)).trans ?_
  apply tsum_congr
  intro a
  by_cases ha : a ≠ ⊥ ∧ Squarefree a
  · simp [Set.indicator, ha.1, ha.2, and_assoc]
  · have hx : ¬ (a ≠ ⊥ ∧ Squarefree a ∧ a ⊔ m = ⊤ ∧ P a) := by tauto
    simp [Set.indicator, ha, hx]

theorem squarefree_reindex_api :
    (∀ {c m f : Ideal (𝓞 F)} (hc : c ≠ ⊥)
    (hm : m ≠ ⊥) (hf : f ≠ ⊥) {K X : ℝ} (hK : 1 ≤ K) (hX : 0 < X)
    (h : ℝ → ℂ) (hh : HasRapidDecayAtInfinity h)
    (η : DedekindZetaZeroFree.RayClassCharacter F f) (hprim : η.IsPrimitive),
    S4 c m K h X η = ∑' a : Ideal (𝓞 F),
      if a ≠ ⊥ ∧ Squarefree a ∧ a ⊔ m = ⊤ ∧ sc c a ≤ K then
        η a * weightedSquareSeries m h X η a else 0) ∧
    (∀ {m f : Ideal (𝓞 F)}
    (hm : m ≠ ⊥) (hf : f ≠ ⊥) {X : ℝ} (hX : 0 < X)
    (h : ℝ → ℂ) (hh : HasRapidDecayAtInfinity h)
    (η : DedekindZetaZeroFree.RayClassCharacter F f) (hprim : η.IsPrimitive),
    S4all m h X η = ∑' a : Ideal (𝓞 F),
      if a ≠ ⊥ ∧ Squarefree a ∧ a ⊔ m = ⊤ then
        η a * weightedSquareSeries m h X η a else 0) := by
  constructor
  · intro c m f hc hm hf K X hK hX h hh η hprim
    unfold S4 S4Term
    apply reindex m h X η (fun I => sc c I ≤ K)
    · intro a b ha hb
      rw [kernel_algebra.1 c a b ha hb]
    · exact (rapid_convergence_api.2.1 hf K h hh hX η).of_norm
  · intro m f hm hf X hX h hh η hprim
    have hr := reindex m h X η (fun _ => True)
      (fun _ _ _ _ => Iff.rfl)
      (by
        have hs : Summable (S4allTerm m h X η) :=
          (rapid_convergence_api.1 (m := m) hf h hh hX η).of_norm
        change Summable (fun I : Ideal (𝓞 F) =>
          if I ≠ ⊥ ∧ I ⊔ m = ⊤ then h ((Ideal.absNorm I : ℝ) / X) * η I else 0) at hs
        simpa only [and_true] using hs)
    simpa only [and_true, S4all, S4allTerm] using hr

end DedekindZetaZeroFree.LargeSieve.WeightedSeries.Sigma4

end

end

section

noncomputable section
open scoped NumberField Classical
namespace DedekindZetaZeroFree.LargeSieve.WeightedSeries.Sigma4
variable {F : Type} [Field F] [NumberField F]

private theorem sc_squarefree (c a : Ideal (𝓞 F)) (hc : c ≠ ⊥)
    (ha : Squarefree a) : sc c a = (Ideal.absNorm (DedekindZetaZeroFree.LargeSieve.Bilinear.goodPart c a) : ℝ) := by
  have hne : a ≠ ⊥ := by
    intro hz
    rw [hz] at ha
    exact not_squarefree_zero ha
  have hnodup := (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hne).mp ha
  have hprime : ∀ p ∈ (UniqueFactorizationMonoid.normalizedFactors a).toFinset,
      (¬p ∣ c) ↔ p ∉ DedekindZetaZeroFree.LargeSieve.Bilinear.badPrimes c := by
    intro p hp
    have hp' := UniqueFactorizationMonoid.prime_of_normalized_factor p
      (Multiset.mem_toFinset.mp hp)
    rw [DedekindZetaZeroFree.LargeSieve.Bilinear.mem_badPrimes hc]
    simp [hp']
  simp only [sc, primeToSquarefreeKernel, DedekindZetaZeroFree.LargeSieve.Sieve.squarefreeKernel_eq_self ha,
    DedekindZetaZeroFree.LargeSieve.Bilinear.goodPart]
  rw [Finset.filter_congr (fun p hp => hprime p hp)]
  rw [← Multiset.toFinset_filter, Finset.prod_eq_multiset_prod]
  simp only [Multiset.map_id', Multiset.toFinset_val, Multiset.dedup_eq_self.mpr
    (Multiset.Nodup.filter _ hnodup)]

private theorem sup_mul_iff (a b d : Ideal (𝓞 F)) :
    a ⊔ (b * d) = ⊤ ↔ a ⊔ b = ⊤ ∧ a ⊔ d = ⊤ := by
  simp only [← Ideal.isCoprime_iff_sup_eq, IsCoprime.mul_right_iff]

private theorem mul_sup_iff (a b d : Ideal (𝓞 F)) :
    (a * b) ⊔ d = ⊤ ↔ a ⊔ d = ⊤ ∧ b ⊔ d = ⊤ := by
  simp only [← Ideal.isCoprime_iff_sup_eq, IsCoprime.mul_left_iff]

private theorem pair_facts {c m e z : Ideal (𝓞 F)} {K : ℝ} (hc : c ≠ ⊥)
    (he : e ∈ DedekindZetaZeroFree.LargeSieve.Bilinear.squarefreeBadPool c) (hem : e ⊔ m = ⊤)
    (hz : z ∈ DedekindZetaZeroFree.LargeSieve.Sieve.idealAdmissibleFinset F (m * c) K) :
    e * z ≠ ⊥ ∧ Squarefree (e * z) ∧ (e * z) ⊔ m = ⊤ ∧ sc c (e * z) ≤ K ∧
    e = DedekindZetaZeroFree.LargeSieve.Bilinear.badPart c (e * z) ∧ z = DedekindZetaZeroFree.LargeSieve.Bilinear.goodPart c (e * z) := by
  obtain ⟨he0, hesf, hesup⟩ := (DedekindZetaZeroFree.LargeSieve.Bilinear.mem_squarefreeBadPool hc).mp he
  obtain ⟨hzsf, hzc, hzn⟩ := (DedekindZetaZeroFree.LargeSieve.Sieve.mem_idealAdmissibleFinset F (m * c) K z).mp hz
  obtain ⟨hzm, hzc⟩ := (sup_mul_iff z m c).mp hzc
  have hz0 : z ≠ ⊥ := hzsf.ne_zero
  have hez0 : e * z ≠ ⊥ := mul_ne_zero he0 hz0
  have hcop : IsRelPrime e z := by
    apply (UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors he0).mpr
    intro p hpe hpz hp
    exact hp.not_isUnit ((Ideal.isCoprime_iff_sup_eq.mpr hzc).isRelPrime hpz
      (hesup p hp hpe))
  have hezsf : Squarefree (e * z) := squarefree_mul_iff.mpr ⟨hcop, hesf, hzsf⟩
  obtain ⟨heb, hzg⟩ := DedekindZetaZeroFree.LargeSieve.Bilinear.bad_good_unique hc hez0 he0 hz0 rfl hzc hesup
  refine ⟨hez0, hezsf, (mul_sup_iff e z m).mpr ⟨hem, hzm⟩, ?_, heb, hzg⟩
  rw [sc_squarefree c (e * z) hc hezsf, ← hzg]
  exact hzn

private theorem finite_reindex {c m : Ideal (𝓞 F)} {K : ℝ} (hc : c ≠ ⊥)
    (G : Ideal (𝓞 F) → ℂ) :
    (∑' a : Ideal (𝓞 F), if a ≠ ⊥ ∧ Squarefree a ∧ a ⊔ m = ⊤ ∧ sc c a ≤ K
      then G a else 0) =
    ∑ e ∈ DedekindZetaZeroFree.LargeSieve.Bilinear.squarefreeBadPool c, if e ⊔ m = ⊤ then
      ∑ z ∈ DedekindZetaZeroFree.LargeSieve.Sieve.idealAdmissibleFinset F (m * c) K, G (e * z) else 0 := by
  let E := (DedekindZetaZeroFree.LargeSieve.Bilinear.squarefreeBadPool c).filter (fun e => e ⊔ m = ⊤)
  let Z := DedekindZetaZeroFree.LargeSieve.Sieve.idealAdmissibleFinset F (m * c) K
  let P := E ×ˢ Z
  let S := P.image (fun p => p.1 * p.2)
  have hmem : ∀ a, a ∈ S ↔ a ≠ ⊥ ∧ Squarefree a ∧ a ⊔ m = ⊤ ∧ sc c a ≤ K := by
    intro a
    constructor
    · intro ha
      obtain ⟨⟨e,z⟩, hp, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨he,hz⟩ := Finset.mem_product.mp hp
      obtain ⟨he,hem⟩ := Finset.mem_filter.mp he
      obtain ⟨h0,hs,hm,hK,_⟩ := pair_facts hc he hem hz
      exact ⟨h0,hs,hm,hK⟩
    · rintro ⟨ha,hs,ham,hK⟩
      obtain ⟨he0,hz0,hprod,hzc,hsup⟩ := DedekindZetaZeroFree.LargeSieve.Bilinear.bad_good_factorization hc ha
      obtain ⟨hem,hzm⟩ := (mul_sup_iff _ _ m).mp (hprod ▸ ham)
      have he := DedekindZetaZeroFree.LargeSieve.Bilinear.badPart_mem_squarefreeBadPool hc ha hs
      have hz : DedekindZetaZeroFree.LargeSieve.Bilinear.goodPart c a ∈ Z := by
        apply (DedekindZetaZeroFree.LargeSieve.Sieve.mem_idealAdmissibleFinset F (m * c) K _).mpr
        refine ⟨(DedekindZetaZeroFree.LargeSieve.Bilinear.squarefree_bad_good hc ha hs).2,
          (sup_mul_iff _ m c).mpr ⟨hzm,hzc⟩, ?_⟩
        rwa [sc_squarefree c a hc hs] at hK
      exact Finset.mem_image.mpr ⟨(_, _),
        Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨he,hem⟩,hz⟩, hprod.symm⟩
  have hinj : Set.InjOn (fun p : Ideal (𝓞 F) × Ideal (𝓞 F) => p.1 * p.2) ↑P := by
    intro p hp q hq heq
    obtain ⟨hep,hzp⟩ := Finset.mem_product.mp hp
    obtain ⟨heq',hzq⟩ := Finset.mem_product.mp hq
    obtain ⟨hep,hepm⟩ := Finset.mem_filter.mp hep
    obtain ⟨heq',heqm⟩ := Finset.mem_filter.mp heq'
    obtain ⟨_,_,_,_,hpb,hpg⟩ := pair_facts hc hep hepm hzp
    obtain ⟨_,_,_,_,hqb,hqg⟩ := pair_facts hc heq' heqm hzq
    change p.1 * p.2 = q.1 * q.2 at heq
    apply Prod.ext
    · rw [hpb, hqb, heq]
    · rw [hpg, hqg, heq]
  rw [tsum_eq_sum (s := S) (fun a ha => by simp [← hmem a, ha])]
  calc
    _ = ∑ a ∈ S, G a := Finset.sum_congr rfl (fun a ha => if_pos ((hmem a).mp ha))
    _ = ∑ p ∈ P, G (p.1 * p.2) := Finset.sum_image hinj
    _ = ∑ e ∈ E, ∑ z ∈ Z, G (e * z) := Finset.sum_product E Z _
    _ = _ := Finset.sum_filter _ _

theorem fixed_primes_reindex_api :
    (∀ {c m f : Ideal (𝓞 F)}
    (hc : c ≠ ⊥) (hm : m ≠ ⊥) (hf : f ≠ ⊥)
    {K X : ℝ} (hK : 1 ≤ K) (hX : 0 < X)
    (h : ℝ → ℂ) (hh : HasRapidDecayAtInfinity h)
    (η : DedekindZetaZeroFree.RayClassCharacter F f) (hprim : η.IsPrimitive),
    S4 c m K h X η = ∑ e ∈ DedekindZetaZeroFree.LargeSieve.Bilinear.squarefreeBadPool c, if e ⊔ m = ⊤ then
      η e * (∑ z ∈ DedekindZetaZeroFree.LargeSieve.Sieve.idealAdmissibleFinset F (m * c) K,
        η z * weightedSquareSeries m h X η (e * z)) else 0) ∧
    (∀ {c m f : Ideal (𝓞 F)}
    (hc : c ≠ ⊥) (hm : m ≠ ⊥) (hf : f ≠ ⊥)
    {K X : ℝ} (hK : 1 ≤ K) (hX : 0 < X)
    (h : ℝ → ℂ) (hh : HasRapidDecayAtInfinity h)
    (η : DedekindZetaZeroFree.RayClassCharacter F f) (hprim : η.IsPrimitive)
    (hquad : ∀ I : Ideal (𝓞 F), (η I) ^ 3 = η I),
    S4 c m K h X η = ∑ e ∈ DedekindZetaZeroFree.LargeSieve.Bilinear.squarefreeBadPool c, if e ⊔ m = ⊤ then
      η e * (∑ z ∈ DedekindZetaZeroFree.LargeSieve.Sieve.idealAdmissibleFinset F (m * c) K,
        η z * squareWeightSeries m f h X (e * z)) else 0) := by
  have hw : ∀ {c m f : Ideal (𝓞 F)} (hc : c ≠ ⊥) (hm : m ≠ ⊥) (hf : f ≠ ⊥)
      {K X : ℝ} (hK : 1 ≤ K) (hX : 0 < X) (h : ℝ → ℂ)
      (hh : HasRapidDecayAtInfinity h) (η : DedekindZetaZeroFree.RayClassCharacter F f)
      (hprim : η.IsPrimitive),
      S4 c m K h X η = ∑ e ∈ DedekindZetaZeroFree.LargeSieve.Bilinear.squarefreeBadPool c, if e ⊔ m = ⊤ then
        η e * (∑ z ∈ DedekindZetaZeroFree.LargeSieve.Sieve.idealAdmissibleFinset F (m * c) K,
          η z * weightedSquareSeries m h X η (e * z)) else 0 := by
    intro c m f hc hm hf K X hK hX h hh η hprim
    rw [squarefree_reindex_api.1 hc hm hf hK hX h hh η hprim, finite_reindex hc]
    apply Finset.sum_congr rfl
    intro e he
    split_ifs
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z hz
      rw [η.map_mul']
      ring
    · rfl
  refine ⟨hw, ?_⟩
  intro c m f hc hm hf K X hK hX h hh η hprim hquad
  rw [hw hc hm hf hK hX h hh η hprim]
  apply Finset.sum_congr rfl
  intro e he
  split_ifs
  · congr 1
    apply Finset.sum_congr rfl
    intro z hz
    congr 1
    unfold weightedSquareSeries squareWeightSeries
    apply tsum_congr
    intro b
    split_ifs with hb
    · obtain ⟨hb0,hbc⟩ := hb
      have hbf := ((sup_mul_iff b m f).mp hbc).2
      have hbη : η b ≠ 0 := by
        intro hzero
        rcases (η.eq_zero_iff' b).mp hzero with hzero | hbad
        · exact hb0 hzero
        · exact hbad hbf
      have hs : (η b) ^ 2 = 1 := by
        apply mul_left_cancel₀ hbη
        simpa only [← pow_succ', mul_one] using hquad b
      rw [hs, mul_one]
    · rfl
  · rfl

end DedekindZetaZeroFree.LargeSieve.WeightedSeries.Sigma4

end

end

section

noncomputable section
open scoped NumberField Classical
namespace DedekindZetaZeroFree.LargeSieve.WeightedSeries.Sigma4
variable {F : Type} [Field F] [NumberField F]

private theorem weighted_radical_reindex
    {c m f : Ideal (𝓞 F)} (hc : c ≠ ⊥) (hm : m ≠ ⊥) (hf : f ≠ ⊥)
    (hcm : c.radical ∣ m) {K X : ℝ} (hK : 1 ≤ K) (hX : 0 < X)
    (h : ℝ → ℂ) (hh : HasRapidDecayAtInfinity h)
    (η : DedekindZetaZeroFree.RayClassCharacter F f) (hprim : η.IsPrimitive) :
    S4 c m K h X η = ∑ a ∈ DedekindZetaZeroFree.LargeSieve.Sieve.idealAdmissibleFinset F m K,
      η a * weightedSquareSeries m h X η a := by
  rw [squarefree_reindex_api.1 hc hm hf hK hX h hh η hprim]
  have hmask (a : Ideal (𝓞 F)) :
      (a ≠ ⊥ ∧ Squarefree a ∧ a ⊔ m = ⊤ ∧ sc c a ≤ K) ↔
        a ∈ DedekindZetaZeroFree.LargeSieve.Sieve.idealAdmissibleFinset F m K := by
    rw [DedekindZetaZeroFree.LargeSieve.Sieve.mem_idealAdmissibleFinset]
    constructor
    · rintro ⟨ha, hs, ham, hn⟩
      rw [kernel_algebra.2 hc hm hcm hs ham] at hn
      exact ⟨hs, ham, hn⟩
    · rintro ⟨hs, ham, hn⟩
      exact ⟨hs.ne_zero, hs, ham, by rwa [kernel_algebra.2 hc hm hcm hs ham]⟩
  rw [tsum_eq_sum (s := DedekindZetaZeroFree.LargeSieve.Sieve.idealAdmissibleFinset F m K)
    (fun a ha => if_neg (fun hp => ha ((hmask a).mp hp)))]
  apply Finset.sum_congr rfl
  intro a ha
  exact if_pos ((hmask a).mpr ha)

theorem radical_reindex_api :
    (∀ {c m f : Ideal (𝓞 F)}
    (hc : c ≠ ⊥) (hm : m ≠ ⊥) (hf : f ≠ ⊥) (hcm : c.radical ∣ m)
    {K X : ℝ} (hK : 1 ≤ K) (hX : 0 < X)
    (h : ℝ → ℂ) (hh : HasRapidDecayAtInfinity h)
    (η : DedekindZetaZeroFree.RayClassCharacter F f) (hprim : η.IsPrimitive),
    S4 c m K h X η = ∑ a ∈ DedekindZetaZeroFree.LargeSieve.Sieve.idealAdmissibleFinset F m K,
      η a * weightedSquareSeries m h X η a) ∧
    (∀ {c m f : Ideal (𝓞 F)}
    (hc : c ≠ ⊥) (hm : m ≠ ⊥) (hf : f ≠ ⊥) (hcm : c.radical ∣ m)
    {K X : ℝ} (hK : 1 ≤ K) (hX : 0 < X)
    (h : ℝ → ℂ) (hh : HasRapidDecayAtInfinity h)
    (η : DedekindZetaZeroFree.RayClassCharacter F f) (hprim : η.IsPrimitive)
    (hquad : ∀ I : Ideal (𝓞 F), (η I) ^ 3 = η I),
    S4 c m K h X η = ∑ a ∈ DedekindZetaZeroFree.LargeSieve.Sieve.idealAdmissibleFinset F m K,
      η a * squareWeightSeries m f h X a) := by
  refine ⟨weighted_radical_reindex, ?_⟩
  intro c m f hc hm hf hcm K X hK hX h hh η hprim hquad
  rw [weighted_radical_reindex hc hm hf hcm hK hX h hh η hprim]
  apply Finset.sum_congr rfl
  intro a ha
  congr 1
  unfold weightedSquareSeries squareWeightSeries
  apply tsum_congr
  intro b
  by_cases hb : b ≠ ⊥ ∧ b ⊔ (m * f) = ⊤
  · have hbf : b ⊔ f = ⊤ := by
      apply top_unique
      rw [← hb.2]
      exact sup_le_sup_left Ideal.mul_le_right b
    have hne : η b ≠ 0 := by
      intro hz
      rcases (η.eq_zero_iff' b).mp hz with hz | hbad
      · exact hb.1 hz
      · exact hbad hbf
    have hsquare : (η b) ^ 2 = 1 := by
      apply mul_left_cancel₀ hne
      simpa [pow_succ, mul_comm] using hquad b
    simp [hb, hsquare]
  · simp [hb]

end DedekindZetaZeroFree.LargeSieve.WeightedSeries.Sigma4

end

end

section

noncomputable section
open scoped NumberField Classical

namespace DedekindZetaZeroFree.LargeSieve.Bilinear

variable {F : Type} [Field F] [NumberField F]

def primeToSquarefreeKernel (c I : Ideal (𝓞 F)) : Ideal (𝓞 F) :=
  ∏ p ∈ (UniqueFactorizationMonoid.normalizedFactors
    (DedekindZetaZeroFree.LargeSieve.Sieve.squarefreeKernel I)).toFinset.filter (fun p => ¬ p ∣ c), p

def sc (c I : Ideal (𝓞 F)) : ℝ :=
  (Ideal.absNorm (primeToSquarefreeKernel c I) : ℝ)

def HasRapidDecayAtInfinity (h : ℝ → ℂ) : Prop :=
  ∀ A : ℝ, 0 ≤ A → ∃ C R : ℝ, 0 ≤ C ∧ 1 ≤ R ∧
    ∀ t : ℝ, R ≤ t → ‖h t‖ ≤ C * Real.rpow t (-A)

def S4Term (c m : Ideal (𝓞 F)) (K : ℝ) (h : ℝ → ℂ) (X : ℝ)
    {f : Ideal (𝓞 F)} (η : DedekindZetaZeroFree.RayClassCharacter F f)
    (I : Ideal (𝓞 F)) : ℂ :=
  if I ≠ ⊥ ∧ I ⊔ m = ⊤ ∧ sc c I ≤ K then
    h ((Ideal.absNorm I : ℝ) / X) * η I else 0

def S4 (c m : Ideal (𝓞 F)) (K : ℝ) (h : ℝ → ℂ) (X : ℝ)
    {f : Ideal (𝓞 F)} (η : DedekindZetaZeroFree.RayClassCharacter F f) : ℂ :=
  ∑' I, S4Term c m K h X η I

def S4allTerm (m : Ideal (𝓞 F)) (h : ℝ → ℂ) (X : ℝ)
    {f : Ideal (𝓞 F)} (η : DedekindZetaZeroFree.RayClassCharacter F f)
    (I : Ideal (𝓞 F)) : ℂ :=
  if I ≠ ⊥ ∧ I ⊔ m = ⊤ then h ((Ideal.absNorm I : ℝ) / X) * η I else 0

def S4all (m : Ideal (𝓞 F)) (h : ℝ → ℂ) (X : ℝ)
    {f : Ideal (𝓞 F)} (η : DedekindZetaZeroFree.RayClassCharacter F f) : ℂ :=
  ∑' I, S4allTerm m h X η I

def squareWeightSeries (m f : Ideal (𝓞 F)) (h : ℝ → ℂ) (X : ℝ)
    (a : Ideal (𝓞 F)) : ℂ :=
  ∑' b : Ideal (𝓞 F), if b ≠ ⊥ ∧ b ⊔ (m * f) = ⊤ then
    h ((Ideal.absNorm a : ℝ) * (Ideal.absNorm b : ℝ) ^ 2 / X) else 0

theorem finite_support_S4allTerm {m f : Ideal (𝓞 F)}
    (h : ℝ → ℂ) (hh : HasCompactSupport h) {X : ℝ} (hX : 0 < X)
    (η : DedekindZetaZeroFree.RayClassCharacter F f) :
    (Function.support (S4allTerm m h X η)).Finite := by
  exact (DedekindZetaZeroFree.LargeSieve.WeightedSeries.Sigma4.compact_support_api (F := F)).2.1 h hh hX η

theorem rapidDecay_of_compactSupport (h : ℝ → ℂ) (hh : HasCompactSupport h) :
    HasRapidDecayAtInfinity h := by
  exact (DedekindZetaZeroFree.LargeSieve.WeightedSeries.Sigma4.compact_support_api (F := ℚ)).2.2.2 h hh

theorem S4_reindex_quadratic_of_radical_dvd {c m f : Ideal (𝓞 F)}
    (hc : c ≠ ⊥) (hm : m ≠ ⊥) (hf : f ≠ ⊥) (hcm : c.radical ∣ m)
    {K X : ℝ} (hK : 1 ≤ K) (hX : 0 < X)
    (h : ℝ → ℂ) (hh : HasRapidDecayAtInfinity h)
    (η : DedekindZetaZeroFree.RayClassCharacter F f) (hprim : η.IsPrimitive)
    (hquad : ∀ I : Ideal (𝓞 F), (η I) ^ 3 = η I) :
    S4 c m K h X η = ∑ a ∈ DedekindZetaZeroFree.LargeSieve.Sieve.idealAdmissibleFinset F m K,
      η a * squareWeightSeries m f h X a := by
  exact (DedekindZetaZeroFree.LargeSieve.WeightedSeries.Sigma4.radical_reindex_api (F := F)).2 hc hm hf hcm hK hX h hh η hprim hquad

theorem S4_reindex_fixed_primes_quadratic {c m f : Ideal (𝓞 F)}
    (hc : c ≠ ⊥) (hm : m ≠ ⊥) (hf : f ≠ ⊥)
    {K X : ℝ} (hK : 1 ≤ K) (hX : 0 < X)
    (h : ℝ → ℂ) (hh : HasRapidDecayAtInfinity h)
    (η : DedekindZetaZeroFree.RayClassCharacter F f) (hprim : η.IsPrimitive)
    (hquad : ∀ I : Ideal (𝓞 F), (η I) ^ 3 = η I) :
    S4 c m K h X η = ∑ e ∈ squarefreeBadPool c, if e ⊔ m = ⊤ then
      η e * (∑ z ∈ DedekindZetaZeroFree.LargeSieve.Sieve.idealAdmissibleFinset F (m * c) K,
        η z * squareWeightSeries m f h X (e * z)) else 0 := by
  exact (DedekindZetaZeroFree.LargeSieve.WeightedSeries.Sigma4.fixed_primes_reindex_api (F := F)).2 hc hm hf hK hX h hh η hprim hquad

end DedekindZetaZeroFree.LargeSieve.Bilinear

end

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Poisson.PrimitiveQuadraticMoebiusFormula
section










noncomputable section
open scoped NumberField Classical ContDiff BigOperators

namespace DedekindZetaZeroFree.LargeSieve.Bilinear

private theorem sup_radical_eq_top_iff {F : Type} [Field F] [NumberField F]
    (I m : Ideal (𝓞 F)) : I ⊔ m.radical = ⊤ ↔ I ⊔ m = ⊤ := by
  constructor
  · intro h
    apply Ideal.radical_eq_top.mp
    have heq : (I ⊔ m).radical = (I ⊔ m.radical).radical := by
      calc
        (I ⊔ m).radical = (I.radical ⊔ m.radical).radical := Ideal.radical_sup I m
        _ = (I ⊔ m.radical).radical := by
          rw [Ideal.radical_sup I m.radical, Ideal.radical_idem]
    rw [heq, h, Ideal.radical_top]
  · intro h
    apply top_unique
    calc
      (⊤ : Ideal (𝓞 F)) = I ⊔ m := h.symm
      _ ≤ I ⊔ m.radical := sup_le_sup_left Ideal.le_radical _

private theorem finsum_ite_subtype {α : Type*} (p : α → Prop) [DecidablePred p] (g : α → ℂ) :
    (∑ᶠ a : α, if p a then g a else 0) = ∑ᶠ a : Subtype p, g a := by
  classical
  rw [finsum_subtype_eq_finsum_cond (f := g) (p := p)]
  apply finsum_congr
  intro i
  by_cases hp : p i
  · rw [if_pos hp]
    exact (finsum_eq_single (fun _ : p i => g i) hp
      (fun x hx => absurd (Subsingleton.elim x hp) hx)).symm
  · rw [if_neg hp]
    haveI : IsEmpty (p i) := ⟨fun x => hp x⟩
    exact (finsum_of_isEmpty (fun _ : p i => g i)).symm

private theorem multiples_character {F : Type} [Field F] [NumberField F]
    {f : Ideal (𝓞 F)} (η : DedekindZetaZeroFree.RayClassCharacter F f)
    (h : ℝ → ℂ) (X : ℝ) (d : Ideal (𝓞 F)) (hd : d ≠ ⊥) :
    (∑ᶠ I : Ideal (𝓞 F), if I ≠ ⊥ ∧ d ∣ I then
      h ((Ideal.absNorm I : ℝ) / X) * η I else 0) =
      η d * ∑ᶠ I : Ideal (𝓞 F), idealMellinWeight η.toFun h
        (X / (Ideal.absNorm d : ℝ)) I := by
  classical
  let e : {J : Ideal (𝓞 F) // J ≠ ⊥} → {I : Ideal (𝓞 F) // I ≠ ⊥ ∧ d ∣ I} :=
    fun J => ⟨d * J.val, mul_ne_zero hd J.2, ⟨J.val, rfl⟩⟩
  have he : Function.Bijective e := by
    constructor
    · intro J₁ J₂ hJ
      exact Subtype.ext (mul_left_cancel₀ hd (congrArg Subtype.val hJ))
    · intro I
      obtain ⟨J, hJ⟩ := I.2.2
      refine ⟨⟨J, fun hbot => I.2.1 ?_⟩, Subtype.ext hJ.symm⟩
      rw [hJ, hbot, Ideal.mul_bot]
  have hNd : (Ideal.absNorm d : ℝ) ≠ 0 := by
    exact_mod_cast (Ideal.absNorm_eq_zero_iff.not.mpr hd)
  rw [finsum_ite_subtype (fun I : Ideal (𝓞 F) => I ≠ ⊥ ∧ d ∣ I)
    (fun I => h ((Ideal.absNorm I : ℝ) / X) * η I)]
  rw [mul_finsum]
  have hr : (fun I : Ideal (𝓞 F) => η d * idealMellinWeight η.toFun h
      (X / (Ideal.absNorm d : ℝ)) I) =
      (fun I => if I ≠ ⊥ then η d * (η I *
        h ((Ideal.absNorm I : ℝ) / (X / (Ideal.absNorm d : ℝ)))) else 0) := by
    funext I; by_cases hI : I = ⊥ <;> simp [idealMellinWeight, hI]
  rw [hr, finsum_ite_subtype]
  symm
  apply finsum_eq_of_bijective e he
  intro J
  change η d * (η J.val * h ((Ideal.absNorm J.val : ℝ) /
    (X / (Ideal.absNorm d : ℝ)))) =
    h ((Ideal.absNorm (d * J.val) : ℝ) / X) * η (d * J.val)
  rw [η.map_mul', map_mul, Nat.cast_mul]
  have harg : (Ideal.absNorm J.val : ℝ) / (X / (Ideal.absNorm d : ℝ)) =
      (Ideal.absNorm d : ℝ) * (Ideal.absNorm J.val : ℝ) / X := by field_simp
  rw [harg]; ring

theorem S4all_primitive_mobius_poisson
    {F : Type} [Field F] [NumberField F]
    (hF : NumberField.IsTotallyComplex F)
    {m f : Ideal (𝓞 F)} (hm : m ≠ ⊥) (hf : f ≠ ⊥)
    (η : DedekindZetaZeroFree.RayClassCharacter F f)
    (hprim : η.IsPrimitive)
    (hquad : ∀ I : Ideal (𝓞 F), η I ^ 3 = η I)
    (hnonprincipal : ¬ η.IsPrincipal)
    (h : ℝ → ℂ) (hh : ContDiff ℝ ∞ h) (hcompact : HasCompactSupport h)
    {X : ℝ} (hX : 0 < X) :
    let dotH := DedekindZetaZeroFree.LargeSieve.fieldTransform (DedekindZetaZeroFree.LargeSieve.principalDiscriminant F)
      (DedekindZetaZeroFree.LargeSieve.principalComplexPlaces F) h
    Summable (fun I : Ideal (𝓞 F) => ‖S4allTerm m h X η I‖) ∧
    (∀ e ∈ DedekindZetaZeroFree.LargeSieve.idealDivisors m.radical,
      Summable (fun I : Ideal (𝓞 F) =>
        ‖S4allTerm ⊤ dotH
          ((Ideal.absNorm e : ℝ) * (Ideal.absNorm f : ℝ) / X) η I‖)) ∧
    S4all m h X η =
      ∑ e ∈ DedekindZetaZeroFree.LargeSieve.idealDivisors m.radical,
        (UniqueFactorizationMonoid.moebius e : ℂ) * η e *
          ((X : ℂ) /
            ((Ideal.absNorm e : ℂ) * (Real.sqrt (Ideal.absNorm f : ℝ) : ℂ))) *
          S4all ⊤ dotH ((Ideal.absNorm e : ℝ) * (Ideal.absNorm f : ℝ) / X) η := by
  classical
  dsimp only
  let dotH := DedekindZetaZeroFree.LargeSieve.fieldTransform (DedekindZetaZeroFree.LargeSieve.principalDiscriminant F)
    (DedekindZetaZeroFree.LargeSieve.principalComplexPlaces F) h
  obtain ⟨w⟩ := DedekindZetaZeroFree.LargeSieve.exists_entireHeckeWitness hF hf η hprim hnonprincipal
  have hW : w.W = 1 :=
    (DedekindZetaZeroFree.LargeSieve.quadratic_entireHeckeWitness_root_number
       hF hf η hprim hquad hnonprincipal w).2.1
  have hNf : 0 < (Ideal.absNorm f : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hf)
  have hp : ∀ e ∈ DedekindZetaZeroFree.LargeSieve.idealDivisors m.radical,
      Summable (fun I : Ideal (𝓞 F) => ‖S4allTerm ⊤ dotH
        ((Ideal.absNorm e : ℝ) * (Ideal.absNorm f : ℝ) / X) η I‖) ∧
      (∑ᶠ I : Ideal (𝓞 F), DedekindZetaZeroFree.LargeSieve.idealMellinWeight η.toFun h
        (X / (Ideal.absNorm e : ℝ)) I) =
        ((X : ℂ) / ((Ideal.absNorm e : ℂ) *
          (Real.sqrt (Ideal.absNorm f : ℝ) : ℂ))) *
        S4all ⊤ dotH ((Ideal.absNorm e : ℝ) * (Ideal.absNorm f : ℝ) / X) η := by
    intro e he
    have hNe : 0 < (Ideal.absNorm e : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr
        (DedekindZetaZeroFree.LargeSieve.ne_bot_of_mem_idealDivisors he))
    obtain ⟨habs, hsum, hpoisson⟩ := DedekindZetaZeroFree.LargeSieve.nonprincipalPoisson_of_witness
      hF f hf η w h hh hcompact (X / (Ideal.absNorm e : ℝ)) (div_pos hX hNe)
    have hterms : (fun I : Ideal (𝓞 F) =>
        if I = ⊥ then 0 else (starRingEnd ℂ) (η I) *
          DedekindZetaZeroFree.LargeSieve.fieldTransform (((|NumberField.discr F| : ℤ) : ℝ))
            (NumberField.InfinitePlace.nrComplexPlaces F) h
            ((X / (Ideal.absNorm e : ℝ)) * (Ideal.absNorm I : ℝ) /
              (Ideal.absNorm f : ℝ))) =
        (fun I => S4allTerm ⊤ dotH
          ((Ideal.absNorm e : ℝ) * (Ideal.absNorm f : ℝ) / X) η I) := by
      funext I
      by_cases hI : I = ⊥
      · simp [S4allTerm, hI]
      · have harg : (X / (Ideal.absNorm e : ℝ)) * (Ideal.absNorm I : ℝ) /
            (Ideal.absNorm f : ℝ) =
            (Ideal.absNorm I : ℝ) /
              ((Ideal.absNorm e : ℝ) * (Ideal.absNorm f : ℝ) / X) := by
          field_simp
        simp only [hI, if_false, S4allTerm, ne_eq, not_false_eq_true,
          sup_top_eq, and_self, if_true, DedekindZetaZeroFree.LargeSieve.rayClassCharacter_conj_of_cube_eq_self hquad]
        rw [harg]
        exact mul_comm _ _
    rw [hterms] at hsum hpoisson
    refine ⟨habs.congr (fun I => congrArg norm (congrFun hterms I)), ?_⟩
    rw [hW] at hpoisson
    simpa [S4all, Complex.ofReal_div, Complex.ofReal_natCast, one_mul, div_div] using hpoisson
  refine ⟨summable_of_hasFiniteSupport
    ((finite_support_S4allTerm h hcompact hX η).subset (by
      intro I hI
      simpa only [Function.mem_support, norm_ne_zero_iff] using hI)),
    fun e he => (hp e he).1, ?_⟩
  have hrad : m.radical ≠ ⊥ := by
    intro hzero
    exact hm (bot_unique (hzero ▸ Ideal.le_radical))
  have hg : Function.HasFiniteSupport (fun I : Ideal (𝓞 F) => if I = ⊥ then 0 else
      h ((Ideal.absNorm I : ℝ) / X) * η I) := by
    have ht := DedekindZetaZeroFree.LargeSieve.idealMellinWeight_hasFiniteSupport (F := F) η.toFun hcompact hX
    have heq : (fun I : Ideal (𝓞 F) => if I = ⊥ then 0 else
        h ((Ideal.absNorm I : ℝ) / X) * η I) = DedekindZetaZeroFree.LargeSieve.idealMellinWeight η.toFun h X := by
      funext I; simp only [DedekindZetaZeroFree.LargeSieve.idealMellinWeight]; split_ifs <;> ring
    rw [heq]; exact ht
  rw [S4all, tsum_eq_finsum (finite_support_S4allTerm h hcompact hX η)]
  have hsrc : (fun I : Ideal (𝓞 F) => S4allTerm m h X η I) =
      (fun I => if I ≠ ⊥ ∧ I ⊔ m.radical = ⊤ then
        h ((Ideal.absNorm I : ℝ) / X) * η I else 0) := by
    funext I
    simp only [S4allTerm, sup_radical_eq_top_iff]
  rw [hsrc, DedekindZetaZeroFree.LargeSieve.PoissonCoprimeExact.coprimeFinsum_eq_moebiusMultiples
    (fun I => h ((Ideal.absNorm I : ℝ) / X) * η I) hg m.radical hrad]
  apply Finset.sum_congr rfl
  intro e he
  rw [multiples_character η h X e (DedekindZetaZeroFree.LargeSieve.ne_bot_of_mem_idealDivisors he), (hp e he).2]
  ring

end DedekindZetaZeroFree.LargeSieve.Bilinear

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Ideals.SIntegerResidueQuotientInjectivity
section






open scoped NumberField
open NumberField

namespace DedekindZetaZeroFree.ArithGaussCRT

variable {F : Type} [Field F] [NumberField F]

 def valuationBoundIdeal (A : SArithmeticData F)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) (hv : v ∉ A.Sf) (n : ℕ) :
    Ideal A.R where
  carrier := {a | v.valuation F (a : F) ≤ WithZero.exp (-(n : ℤ))}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change v.valuation F ((a : F) + (b : F)) ≤ _
    exact (ValuationClass.map_add_le_max _ _ _).trans (max_le ha hb)
  smul_mem' := by
    intro a b hb
    change v.valuation F ((a : F) * (b : F)) ≤ _
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_right (a.property v hv) zero_le).trans (by simpa using hb)

theorem exteriorQuotientMap_injective (A : SArithmeticData F) (I : A.Exterior) :
    Function.Injective
      (Ideal.quotientMap (A.extendIdeal I) (algebraMap (𝓞 F) A.R)
        (show I.val ≤ (A.extendIdeal I).comap (algebraMap (𝓞 F) A.R) from
          Ideal.le_comap_map)) := by
  classical
  apply Ideal.quotientMap_injective'
  have hI : I.val ≠ (0 : Ideal (𝓞 F)) := I.property.1
  rw [← Ideal.iInf_maxPowDividing_eq hI]
  apply le_iInf
  intro v
  let n := (Associates.mk v.asIdeal).count (Associates.mk I.val).factors
  change (A.extendIdeal I).comap (algebraMap (𝓞 F) A.R) ≤ v.asIdeal ^ n
  by_cases hn : n = 0
  · simp [hn, Ideal.one_eq_top]
  have hvI : I.val ≤ v.asIdeal :=
    Ideal.dvd_iff_le.mp ((Associates.count_ne_zero_iff_dvd hI v.irreducible).mp hn)
  have hv : v ∉ A.Sf := by
    intro hvS
    have hc : A.cS ≤ v.asIdeal := by
      apply Ideal.prod_le_inf.trans
      exact Finset.inf_le hvS
    have ht : (⊤ : Ideal (𝓞 F)) ≤ v.asIdeal := by
      rw [← I.property.2]
      exact sup_le hvI hc
    exact v.isPrime.ne_top (top_unique ht)
  have hIn : I.val ≤ v.asIdeal ^ n := by
    rw [← Ideal.iInf_maxPowDividing_eq hI]
    exact iInf_le (fun w => w.maxPowDividing I.val) v
  have hmap : A.extendIdeal I ≤ valuationBoundIdeal A v hv n := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    change v.valuation F (a : F) ≤ WithZero.exp (-(n : ℤ))
    rw [v.valuation_of_algebraMap]
    exact (v.intValuation_le_pow_iff_mem a n).mpr (hIn ha)
  intro a ha
  apply (v.intValuation_le_pow_iff_mem a n).mp
  rw [← v.valuation_of_algebraMap (K := F)]
  exact hmap ha

end DedekindZetaZeroFree.ArithGaussCRT

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Ideals.SIntegerResidueQuotientSurjectivity
section






open scoped NumberField
open NumberField

namespace DedekindZetaZeroFree.ArithGaussCRT

variable {F : Type} [Field F] [NumberField F]

 def denominatorIdeal (x : F) : Ideal (𝓞 F) where
  carrier := {a | ∃ b : 𝓞 F, x * algebraMap (𝓞 F) F a = algebraMap (𝓞 F) F b}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro a b ⟨c, hc⟩ ⟨d, hd⟩
    exact ⟨c + d, by simp [map_add, mul_add, hc, hd]⟩
  smul_mem' := by
    rintro a b ⟨c, hc⟩
    exact ⟨a * c, by simpa [map_mul, mul_left_comm, mul_assoc] using congrArg (algebraMap (𝓞 F) F a * ·) hc⟩

private theorem denominatorIdeal_sup (A : SArithmeticData F) (I : A.Exterior) (x : A.R) :
    denominatorIdeal (x : F) ⊔ I.val = ⊤ := by
  classical
  by_contra h
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ h
  let v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) :=
    ⟨M, hM.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hM (RingOfIntegers.not_isField F)⟩
  have hi : I.val ≤ v.asIdeal := le_sup_right.trans hle
  have hv : v ∉ A.Sf := by
    intro hv
    have hc : A.cS ≤ v.asIdeal := by
      exact Ideal.prod_le_inf.trans (Finset.inf_le hv)
    have ht : (⊤ : Ideal (𝓞 F)) ≤ M := by
      rw [← I.property.2]
      exact sup_le hi hc
    exact hM.ne_top (top_unique ht)
  obtain ⟨n, d, hd⟩ := v.exists_primeCompl_mul_eq_of_integer (x : F) (x.property v hv)
  have hm : (d : 𝓞 F) ∈ denominatorIdeal (x : F) := ⟨n, hd⟩
  exact d.property ((le_sup_left.trans hle) hm)

theorem exteriorQuotientMap_surjective (A : SArithmeticData F) (I : A.Exterior) :
    Function.Surjective
      (Ideal.quotientMap (A.extendIdeal I) (algebraMap (𝓞 F) A.R)
        (show I.val ≤ (A.extendIdeal I).comap (algebraMap (𝓞 F) A.R) from
          Ideal.le_comap_map)) := by
  intro y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨d, hd, i, hi, hdi⟩ := Submodule.mem_sup.mp
    ((Ideal.eq_top_iff_one _).mp (denominatorIdeal_sup A I x))
  obtain ⟨r, hr⟩ := hd
  refine ⟨Ideal.Quotient.mk I.val r, ?_⟩
  rw [Ideal.quotientMap_mk, Ideal.Quotient.eq]
  have he : algebraMap (𝓞 F) A.R r - x = -(algebraMap (𝓞 F) A.R i * x) := by
    apply Subtype.ext
    change algebraMap (𝓞 F) F r - (x : F) = -(algebraMap (𝓞 F) F i * (x : F))
    have hh := congrArg (algebraMap (𝓞 F) F) hdi
    simp only [map_add, map_one] at hh
    rw [← hr]
    linear_combination (x : F) * hh
  rw [he]
  exact (A.extendIdeal I).neg_mem (Ideal.mul_mem_right x (A.extendIdeal I) (Ideal.mem_map_of_mem _ hi))

end DedekindZetaZeroFree.ArithGaussCRT

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Ideals.SIntegerResidueQuotientEquivalence
section







open scoped NumberField
open NumberField

namespace DedekindZetaZeroFree.ArithGaussCRT

noncomputable section
variable {F : Type} [Field F] [NumberField F]

def exteriorQuotientEquiv (A : SArithmeticData F) (I : A.Exterior) :
    (𝓞 F ⧸ I.val) ≃+* (A.R ⧸ A.extendIdeal I) :=
  RingEquiv.ofBijective
    (Ideal.quotientMap (A.extendIdeal I) (algebraMap (𝓞 F) A.R)
      (show I.val ≤ (A.extendIdeal I).comap (algebraMap (𝓞 F) A.R) from
        Ideal.le_comap_map))
    ⟨exteriorQuotientMap_injective A I, exteriorQuotientMap_surjective A I⟩

@[simp] theorem exteriorQuotientEquiv_mk (A : SArithmeticData F) (I : A.Exterior)
    (x : 𝓞 F) :
    exteriorQuotientEquiv A I (Ideal.Quotient.mk I.val x) =
      Ideal.Quotient.mk (A.extendIdeal I) (algebraMap (𝓞 F) A.R x) := rfl

end

end DedekindZetaZeroFree.ArithGaussCRT

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.ResidueSymbols.SexticReciprocityAndIdealCharacters
section







section

open scoped NumberField Classical
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.ResidueReciprocity

noncomputable section
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F]

theorem exists_exterior_prime_sextic_character (A : SArithmeticData F)
    (I : A.Exterior) (v : HeightOneSpectrum (𝓞 F)) (hI : I.val = v.asIdeal) :
    ∃ c : (A.R ⧸ A.extendIdeal I)ˣ →* Fˣ,
      (∀ x, c x ^ 6 = 1) ∧
      (∀ x : (A.R ⧸ A.extendIdeal I)ˣ,
        ∃ j : ℕ, j < 6 ∧ (c x : F) = A.zeta12 ^ (2 * j) ∧
          Ideal.Quotient.mk (A.extendIdeal I)
            (algebraMap (𝓞 F) A.R (A.primitive_zeta12.toInteger ^ (2 * j))) =
          (x : A.R ⧸ A.extendIdeal I) ^
            ((Nat.card (A.R ⧸ A.extendIdeal I) - 1) / 6)) := by
  have hv : v ∉ A.Sf := by
    intro hv
    have hh := (A.exterior_iff ⟨I.val, I.property.1⟩).mp I.property.2 v hv
    rw [hI, sup_idem] at hh
    exact v.isPrime.ne_top hh
  have hn := A.exterior_norm_mod_twelve v hv
  have hc : (Ideal.absNorm I.val).Coprime 6 := by
    rw [hI]
    rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one]
    have : Ideal.absNorm v.asIdeal % 6 = 1 := by omega
    rw [Nat.gcd_rec, this]
    simp
  have hnt : Ideal.absNorm I.val ≠ 1 := by
    intro h
    exact v.isPrime.ne_top (hI ▸ (Ideal.absNorm_eq_one_iff.mp h))
  letI : I.val.IsMaximal := hI ▸ v.isMaximal
  let Q := 𝓞 F ⧸ I.val
  letI : Field Q := Ideal.Quotient.field I.val
  let E := ArithGaussCRT.exteriorQuotientEquiv A I
  have hcard : Nat.card (A.R ⧸ A.extendIdeal I) = Nat.card Q :=
    (Nat.card_congr E.toEquiv).symm
  have hd : 6 ∣ Nat.card Q - 1 := by
    have hQ : Nat.card Q = Ideal.absNorm I.val := by
      rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    rw [hQ, hI]
    omega
  letI : Fintype Q := Fintype.ofFinite Q
  letI : Fintype Qˣ := Fintype.ofFinite Qˣ
  let z := A.primitive_zeta12.toInteger ^ 2
  have hz : IsPrimitiveRoot z 6 :=
    A.primitive_zeta12.toInteger_isPrimitiveRoot.pow (by decide) (by decide : 12 = 2 * 6)
  have hzq : IsPrimitiveRoot (Ideal.Quotient.mk I.val z) 6 := hz.idealQuotient_mk hnt hc
  let r : rootsOfUnity 6 (𝓞 F) →* rootsOfUnity 6 Q :=
    (Ideal.rootsOfUnityMapQuot I.val 6).codRestrict _ (by
      intro t
      rw [mem_rootsOfUnity]
      rw [← map_pow]
      have ht : t ^ 6 = 1 := by
        apply Subtype.ext
        exact (mem_rootsOfUnity 6 t.val).mp t.property
      rw [ht, map_one])
  have hr : Function.Bijective r := by
    constructor
    · intro a b hab
      apply Ideal.rootsOfUnityMapQuot_injective 6 hnt hc
      exact congrArg Subtype.val hab
    · intro t
      obtain ⟨j, hj, he⟩ := hzq.eq_pow_of_pow_eq_one (show (t.val : Q) ^ 6 = 1 by
        exact congrArg Units.val ((mem_rootsOfUnity 6 t.val).mp t.property))
      refine ⟨hz.toRootsOfUnity ^ j, ?_⟩
      apply Subtype.ext
      apply Units.ext
      change Ideal.Quotient.mk I.val ((hz.toRootsOfUnity.val : 𝓞 F) ^ j) = (t.val : Q)
      simpa only [map_pow, hz.val_toRootsOfUnity_coe] using he
  let e := MulEquiv.ofBijective r hr
  let k := (Nat.card (A.R ⧸ A.extendIdeal I) - 1) / 6
  have hp (x : Qˣ) : (x ^ k) ^ 6 = 1 := by
    rw [← pow_mul]
    have hk : k * 6 = Fintype.card Qˣ := by
      rw [← Nat.card_eq_fintype_card]
      rw [Nat.card_units Q]
      change ((Nat.card (A.R ⧸ A.extendIdeal I) - 1) / 6) * 6 = Nat.card Q - 1
      rw [hcard]
      exact Nat.div_mul_cancel hd
    rw [hk]
    exact pow_card_eq_one
  let p : Qˣ →* rootsOfUnity 6 Q := (powMonoidHom k).codRestrict _ (by
    intro x
    exact (mem_rootsOfUnity 6 _).mpr (hp x))
  let g : rootsOfUnity 6 (𝓞 F) →* Fˣ :=
    (Units.map (algebraMap (𝓞 F) F).toMonoidHom).comp (rootsOfUnity 6 (𝓞 F)).subtype
  let c : (A.R ⧸ A.extendIdeal I)ˣ →* Fˣ :=
    g.comp (e.symm.toMonoidHom.comp (p.comp (Units.map E.symm.toMonoidHom)))
  refine ⟨c, ?_, ?_⟩
  · intro x
    change g (e.symm (p (Units.map E.symm.toMonoidHom x))) ^ 6 = 1
    rw [← map_pow]
    have ht : e.symm (p (Units.map E.symm.toMonoidHom x)) ^ 6 = 1 := by
      apply Subtype.ext
      exact (mem_rootsOfUnity 6 _).mp (e.symm _).property
    rw [ht, map_one]
  · intro x
    let t := e.symm (p (Units.map E.symm.toMonoidHom x))
    obtain ⟨j, hj, he⟩ := hz.eq_pow_of_pow_eq_one (show (t.val : 𝓞 F) ^ 6 = 1 by
      exact congrArg Units.val ((mem_rootsOfUnity 6 t.val).mp t.property))
    refine ⟨j, hj, ?_, ?_⟩
    · change (algebraMap (𝓞 F) F) (t.val : 𝓞 F) = _
      rw [← he]
      rw [map_pow, map_pow]
      change ((A.primitive_zeta12.toInteger : F) ^ 2) ^ j = _
      exact (congrArg (fun a : F => (a ^ 2) ^ j) A.primitive_zeta12.coe_toInteger).trans (pow_mul _ _ _).symm
    · have ht : r t = p (Units.map E.symm.toMonoidHom x) := e.apply_symm_apply _
      have hte := congrArg (fun a : rootsOfUnity 6 Q => (a.val : Q)) ht
      change Ideal.Quotient.mk I.val (t.val : 𝓞 F) = (E.symm (x : A.R ⧸ A.extendIdeal I)) ^ k at hte
      rw [← he] at hte
      have hh := congrArg E hte
      calc
        Ideal.Quotient.mk (A.extendIdeal I)
          (algebraMap (𝓞 F) A.R (A.primitive_zeta12.toInteger ^ (2 * j))) =
            E (Ideal.Quotient.mk I.val (z ^ j)) := by
              rw [show z ^ j = A.primitive_zeta12.toInteger ^ (2 * j) from (pow_mul _ _ _).symm]
              exact (ArithGaussCRT.exteriorQuotientEquiv_mk A I _).symm
        _ = (x : A.R ⧸ A.extendIdeal I) ^ k := by
              simpa only [map_pow, E.apply_symm_apply] using hh

end
end DedekindZetaZeroFree.ResidueReciprocity

end

section

open scoped NumberField Classical
open NumberField IsDedekindDomain UniqueFactorizationMonoid

namespace DedekindZetaZeroFree.ResidueReciprocity

noncomputable section
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F]

set_option backward.isDefEq.respectTransparency false
noncomputable section
variable {R : Type*} [CommRing R]
private lemma unit_iff (I : Ideal R) (x : R) :
    IsUnit (Ideal.Quotient.mk I x) ↔ Ideal.span {x} ⊔ I = ⊤ := by
  rw [isUnit_iff_exists_inv, Ideal.eq_top_iff_one]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hm : x * z - 1 ∈ I := Ideal.Quotient.eq.mp (by simpa using hy)
    have hx : x * z ∈ Ideal.span {x} ⊔ I := Ideal.mem_sup_left (Ideal.mem_span_singleton.mpr ⟨z, rfl⟩)
    have hd : x * z - 1 ∈ Ideal.span {x} ⊔ I := Ideal.mem_sup_right hm
    simpa using (Ideal.span {x} ⊔ I).sub_mem hx hd
  · intro h
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp h
    obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.mp ha
    refine ⟨Ideal.Quotient.mk I z, ?_⟩
    have hh := congrArg (Ideal.Quotient.mk I) hab
    simpa [Ideal.Quotient.eq_zero_iff_mem.mpr hb] using hh
private lemma unit_prod (s : Multiset (Ideal R)) (x : R) :
    IsUnit (Ideal.Quotient.mk s.prod x) ↔ ∀ q ∈ s, IsUnit (Ideal.Quotient.mk q x) := by
  constructor
  · intro hx q hq
    have hle : s.prod ≤ q := by
      obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hq
      simpa using (Ideal.mul_le_left : q * t.prod ≤ q)
    simpa using hx.map (Ideal.Quotient.factor hle)
  · intro h
    rw [unit_iff]
    exact Ideal.sup_multiset_prod_eq_top (fun q hq => (unit_iff q x).mp (h q hq))
end

noncomputable section
variable (A : SArithmeticData F)
local notation "ext" => Ideal.map (algebraMap (𝓞 F) A.R)
 def ph
    (p : (I : A.Exterior) → (v : HeightOneSpectrum (𝓞 F)) →
      I.val = v.asIdeal → ((A.R ⧸ A.extendIdeal I)ˣ →* Fˣ))
    (q : Ideal (𝓞 F)) : (A.R ⧸ ext q)ˣ →* Fˣ :=
  if h : q ≠ ⊥ ∧ q ⊔ A.cS = ⊤ ∧ q.IsPrime then
    p ⟨q, h.1, h.2.1⟩ ⟨q, h.2.2, h.1⟩ rfl
  else 1
private lemma factor_le (I : A.Exterior) (q : Ideal (𝓞 F))
    (hq : q ∈ normalizedFactors I.val) : I.val ≤ q :=
  (Ideal.mem_normalizedFactors_iff I.property.1).mp hq |>.2
 def pull (I : A.Exterior) (q : Ideal (𝓞 F))
    (p : (I : A.Exterior) → (v : HeightOneSpectrum (𝓞 F)) →
      I.val = v.asIdeal → ((A.R ⧸ A.extendIdeal I)ˣ →* Fˣ)) :
    (A.R ⧸ A.extendIdeal I)ˣ →* Fˣ :=
  if h : I.val ≤ q then
    (ph A p q).comp (Units.map (Ideal.Quotient.factor (Ideal.map_mono h)).toMonoidHom)
  else 1
 def chars
    (p : (I : A.Exterior) → (v : HeightOneSpectrum (𝓞 F)) →
      I.val = v.asIdeal → ((A.R ⧸ A.extendIdeal I)ˣ →* Fˣ))
    (I : A.Exterior) : (A.R ⧸ A.extendIdeal I)ˣ →* Fˣ :=
  ((normalizedFactors I.val).map (fun q => pull A I q p)).prod
private lemma ph_pow
    (p : (I : A.Exterior) → (v : HeightOneSpectrum (𝓞 F)) →
      I.val = v.asIdeal → ((A.R ⧸ A.extendIdeal I)ˣ →* Fˣ))
    (hp : ∀ I v hI x, p I v hI x ^ 6 = 1)
    (q : Ideal (𝓞 F)) (x : (A.R ⧸ ext q)ˣ) : ph A p q x ^ 6 = 1 := by
  by_cases h : q ≠ ⊥ ∧ q ⊔ A.cS = ⊤ ∧ q.IsPrime
  · simp only [ph, dif_pos h]
    exact hp _ _ _ _
  · simp [ph, h]
private lemma chars_pow
    (p : (I : A.Exterior) → (v : HeightOneSpectrum (𝓞 F)) →
      I.val = v.asIdeal → ((A.R ⧸ A.extendIdeal I)ˣ →* Fˣ))
    (hp : ∀ I v hI x, p I v hI x ^ 6 = 1)
    (I : A.Exterior) (x : (A.R ⧸ A.extendIdeal I)ˣ) : chars A p I x ^ 6 = 1 := by
  have hv (q : Ideal (𝓞 F)) : (pull A I q p x) ^ 6 = 1 := by
    by_cases h : I.val ≤ q
    · simp only [pull, dif_pos h, MonoidHom.comp_apply]
      exact ph_pow A p hp _ _
    · simp [pull, h]
  change ((Multiset.map (fun q => pull A I q p) (normalizedFactors I.val)).prod x) ^ 6 = 1
  have hhom (s : Multiset ((A.R ⧸ A.extendIdeal I)ˣ →* Fˣ)) :
      s.prod x = (s.map (· x)).prod := by
    induction s using Multiset.induction_on with
    | empty => simp
    | @cons f s ih => simp [ih]
  rw [hhom, ← Multiset.prod_map_pow, Multiset.map_map]
  apply Multiset.prod_eq_one
  intro y hy
  obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hy
  exact hv q
private lemma chars_prime
    (p : (I : A.Exterior) → (v : HeightOneSpectrum (𝓞 F)) →
      I.val = v.asIdeal → ((A.R ⧸ A.extendIdeal I)ˣ →* Fˣ))
    (I : A.Exterior) (v : HeightOneSpectrum (𝓞 F)) (hI : I.val = v.asIdeal) :
    chars A p I = p I v hI := by
  rcases I with ⟨i, hi⟩
  change i = v.asIdeal at hI
  have hp : Irreducible i := by
    rw [hI]
    exact ((Ideal.prime_iff_isPrime v.ne_bot).mpr v.isPrime).irreducible
  simp only [chars, normalizedFactors_irreducible hp, normalize_eq,
    Multiset.map_singleton, Multiset.prod_singleton]
  have hh : i ≠ ⊥ ∧ i ⊔ A.cS = ⊤ ∧ i.IsPrime :=
    ⟨hi.1, hi.2, hI ▸ v.isPrime⟩
  simp only [pull, dif_pos (le_refl i), ph, dif_pos hh]
  have hv : (⟨i, hh.2.2, hh.1⟩ : HeightOneSpectrum (𝓞 F)) = v := by
    apply HeightOneSpectrum.ext
    exact hI
  subst v
  ext x
  have hu : Units.map (Ideal.Quotient.factor (Ideal.map_mono (le_refl i))).toMonoidHom x = x := by
    apply Units.ext
    simp [Ideal.Quotient.factor_eq]
  change ((p ⟨i, hi⟩ _ hI) _ : F) = ((p ⟨i, hi⟩ _ hI) x : F)
  congr 2
private lemma map_prod (s : Multiset (Ideal (𝓞 F))) :
    (s.map (fun q => ext q)).prod = ext s.prod := by
  induction s using Multiset.induction_on with
  | empty => simp [Ideal.map_top]
  | @cons q s ih => simp [ih, Ideal.map_mul]
private lemma unit_factors (I : A.Exterior) (x : A.R) :
    IsUnit (Ideal.Quotient.mk (A.extendIdeal I) x) ↔
      ∀ q ∈ normalizedFactors I.val, IsUnit (Ideal.Quotient.mk (ext q) x) := by
  have he : ((normalizedFactors I.val).map (fun q => ext q)).prod = A.extendIdeal I := by
    rw [map_prod, Ideal.prod_normalizedFactors_eq_self I.property.1]
    rfl
  rw [← he, unit_prod]
  simp only [Multiset.mem_map, forall_exists_index, and_imp]
  constructor
  · intro h q hq
    exact h _ q hq rfl
  · intro h j q hq hj
    subst j
    exact h q hq
private lemma pull_value
    (p : (I : A.Exterior) → (v : HeightOneSpectrum (𝓞 F)) →
      I.val = v.asIdeal → ((A.R ⧸ A.extendIdeal I)ˣ →* Fˣ))
    (I : A.Exterior) (q : Ideal (𝓞 F)) (hq : q ∈ normalizedFactors I.val)
    (x : A.R) (hx : IsUnit (Ideal.Quotient.mk (A.extendIdeal I) x)) :
    (pull A I q p hx.unit : F) =
      MulChar.ofUnitHom (ph A p q) (Ideal.Quotient.mk (ext q) x) := by
  have hle := factor_le A I q hq
  simp only [pull, dif_pos hle, MonoidHom.comp_apply]
  have hu : ((Units.map (Ideal.Quotient.factor (Ideal.map_mono hle)).toMonoidHom hx.unit) :
      A.R ⧸ ext q) = Ideal.Quotient.mk (ext q) x := by
    change (Ideal.Quotient.factor (Ideal.map_mono hle)) (hx.unit : A.R ⧸ A.extendIdeal I) = _
    rw [hx.unit_spec]
    exact Ideal.Quotient.factor_mk _ x
  rw [← hu, MulChar.ofUnitHom_coe]
  rfl
private lemma chars_raw
    (p : (I : A.Exterior) → (v : HeightOneSpectrum (𝓞 F)) →
      I.val = v.asIdeal → ((A.R ⧸ A.extendIdeal I)ˣ →* Fˣ))
    (I : A.Exterior) (x : A.R) :
    MulChar.ofUnitHom (chars A p I) (Ideal.Quotient.mk (A.extendIdeal I) x) =
      ((normalizedFactors I.val).map
        (fun q => MulChar.ofUnitHom (ph A p q) (Ideal.Quotient.mk (ext q) x))).prod := by
  by_cases hx : IsUnit (Ideal.Quotient.mk (A.extendIdeal I) x)
  · rw [← hx.unit_spec, MulChar.ofUnitHom_coe]
    have hhom (s : Multiset ((A.R ⧸ A.extendIdeal I)ˣ →* Fˣ)) :
        (s.prod hx.unit : F) = (s.map (fun f => (f hx.unit : F))).prod := by
      induction s using Multiset.induction_on with
      | empty => simp
      | @cons f s ih => simp [ih]
    change (((normalizedFactors I.val).map (fun q => pull A I q p)).prod hx.unit : F) = _
    rw [hhom, Multiset.map_map]
    congr 1
    exact Multiset.map_congr rfl (fun q hq => pull_value A p I q hq x hx)
  · rw [MulChar.map_nonunit _ hx]
    have hfail : ∃ q ∈ normalizedFactors I.val, ¬ IsUnit (Ideal.Quotient.mk (ext q) x) := by
      simpa only [not_forall, exists_prop] using mt (unit_factors A I x).mpr hx
    obtain ⟨q, hq, hqu⟩ := hfail
    symm
    apply Multiset.prod_eq_zero
    exact Multiset.mem_map.mpr ⟨q, hq, MulChar.map_nonunit _ hqu⟩
private lemma chars_mul
    (p : (I : A.Exterior) → (v : HeightOneSpectrum (𝓞 F)) →
      I.val = v.asIdeal → ((A.R ⧸ A.extendIdeal I)ˣ →* Fˣ))
    (I J K : A.Exterior) (hK : K.val = I.val * J.val) (x : A.R) :
    MulChar.ofUnitHom (chars A p K) (Ideal.Quotient.mk (A.extendIdeal K) x) =
      MulChar.ofUnitHom (chars A p I) (Ideal.Quotient.mk (A.extendIdeal I) x) *
      MulChar.ofUnitHom (chars A p J) (Ideal.Quotient.mk (A.extendIdeal J) x) := by
  rw [chars_raw, chars_raw, chars_raw]
  rw [hK, normalizedFactors_mul I.property.1 J.property.1, Multiset.map_add, Multiset.prod_add]
end

theorem extend_exterior_prime_sextic_characters (A : SArithmeticData F)
    (p : (I : A.Exterior) → (v : HeightOneSpectrum (𝓞 F)) →
      I.val = v.asIdeal → ((A.R ⧸ A.extendIdeal I)ˣ →* Fˣ))
    (hp : ∀ I v hI x, p I v hI x ^ 6 = 1) :
    ∃ C : (I : A.Exterior) → ((A.R ⧸ A.extendIdeal I)ˣ →* Fˣ),
      (∀ I x, C I x ^ 6 = 1) ∧
      (∀ I v hI, C I = p I v hI) ∧
      (∀ (I J K : A.Exterior), K.val = I.val * J.val →
        ∀ x : A.R,
          MulChar.ofUnitHom (C K) (Ideal.Quotient.mk (A.extendIdeal K) x) =
            MulChar.ofUnitHom (C I) (Ideal.Quotient.mk (A.extendIdeal I) x) *
              MulChar.ofUnitHom (C J) (Ideal.Quotient.mk (A.extendIdeal J) x)) := by
  refine ⟨chars A p, chars_pow A p hp, chars_prime A p, ?_⟩
  intro I J K hK x
  exact chars_mul A p I J K hK x

end
end DedekindZetaZeroFree.ResidueReciprocity

end

section

open scoped NumberField Classical
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.SArithmeticData

noncomputable section
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F]

abbrev SexticResidueFamily (A : SArithmeticData F) :=
  (I : A.Exterior) → (A.R ⧸ A.extendIdeal I)ˣ →* Fˣ

def residueValue (A : SArithmeticData F) (C : A.SexticResidueFamily)
    (I : A.Exterior) (x : A.R) : F :=
  MulChar.ofUnitHom (C I) (Ideal.Quotient.mk (A.extendIdeal I) x)

def IsNormalizedSexticResidueFamily (A : SArithmeticData F)
    (C : A.SexticResidueFamily) : Prop :=
  (∀ (I : A.Exterior) (x : (A.R ⧸ A.extendIdeal I)ˣ), C I x ^ 6 = 1) ∧
  (∀ (I : A.Exterior) (v : HeightOneSpectrum (𝓞 F)), I.val = v.asIdeal →
    ∀ x : (A.R ⧸ A.extendIdeal I)ˣ,
      ∃ j : ℕ, j < 6 ∧ (C I x : F) = A.zeta12 ^ (2 * j) ∧
        Ideal.Quotient.mk (A.extendIdeal I)
          (algebraMap (𝓞 F) A.R (A.primitive_zeta12.toInteger ^ (2 * j))) =
        (x : A.R ⧸ A.extendIdeal I) ^
          ((Nat.card (A.R ⧸ A.extendIdeal I) - 1) / 6)) ∧
  (∀ (I J K : A.Exterior), K.val = I.val * J.val →
    ∀ x : A.R, A.residueValue C K x = A.residueValue C I x * A.residueValue C J x)

theorem residueFamily_ext (A : SArithmeticData F) {C D : A.SexticResidueFamily}
    (h : ∀ I x, A.residueValue C I x = A.residueValue D I x) : C = D := by
  funext I
  apply MonoidHom.ext
  intro x
  apply Units.ext
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (x : A.R ⧸ A.extendIdeal I)
  have he := h I r
  unfold residueValue at he
  rw [hr, MulChar.ofUnitHom_coe, MulChar.ofUnitHom_coe] at he
  exact he

theorem residueValue_top (A : SArithmeticData F) (C : A.SexticResidueFamily)
    (I : A.Exterior) (hI : I.val = ⊤) (x : A.R) : A.residueValue C I x = 1 := by
  have ht : A.extendIdeal I = ⊤ := by simpa only [extendIdeal, hI] using
    (Ideal.map_top (algebraMap (𝓞 F) A.R))
  have he : Ideal.Quotient.mk (A.extendIdeal I) x = 1 := by
    rw [← map_one (Ideal.Quotient.mk (A.extendIdeal I)), Ideal.Quotient.eq]
    rw [ht]
    trivial
  simp [residueValue, he]

theorem residueFamily_ext_of_prime_values (A : SArithmeticData F)
    {C D : A.SexticResidueFamily}
    (hC : ∀ (I J K : A.Exterior), K.val = I.val * J.val →
      ∀ x, A.residueValue C K x = A.residueValue C I x * A.residueValue C J x)
    (hD : ∀ (I J K : A.Exterior), K.val = I.val * J.val →
      ∀ x, A.residueValue D K x = A.residueValue D I x * A.residueValue D J x)
    (hp : ∀ (I : A.Exterior) (v : HeightOneSpectrum (𝓞 F)), I.val = v.asIdeal →
      ∀ x, A.residueValue C I x = A.residueValue D I x) : C = D := by
  apply residueFamily_ext
  intro I x
  have hall : ∀ (a : Ideal (𝓞 F)) (J : A.Exterior), J.val = a →
      A.residueValue C J x = A.residueValue D J x := by
    intro a
    induction a using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ =>
      intro J hJ
      exact (J.prop.1 hJ).elim
    | h₂ a ha =>
      intro J hJ
      have ht : J.val = ⊤ := hJ.trans (Ideal.isUnit_iff.mp ha)
      rw [residueValue_top A C J ht, residueValue_top A D J ht]
    | h₃ a p ha hp' ih =>
      intro J hJ
      have haS : a ⊔ A.cS = ⊤ := by
        apply top_unique
        rw [← J.prop.2]
        apply sup_le_sup_right
        rw [hJ]
        exact Ideal.mul_le_right
      have hpS : p ⊔ A.cS = ⊤ := by
        apply top_unique
        rw [← J.prop.2]
        apply sup_le_sup_right
        rw [hJ]
        exact Ideal.mul_le_left
      let Ia : A.Exterior := ⟨a, ha, haS⟩
      let Ip : A.Exterior := ⟨p, hp'.ne_zero, hpS⟩
      rw [hC Ip Ia J hJ x, hD Ip Ia J hJ x, ih Ia rfl,
        hp Ip (HeightOneSpectrum.ofPrime hp') rfl x]
  exact hall I.val I rfl

private theorem primitiveRoot_mod_ideal_of_unit_order {R : Type} [CommRing R] [IsDomain R]
    (I : Ideal R) (hI : I ≠ ⊤) (z : R) (h : IsPrimitiveRoot z 6)
    (hunit : IsUnit (6 : R)) :
    IsPrimitiveRoot ((Ideal.Quotient.mk I) z) 6 := by
  letI : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  apply (IsPrimitiveRoot.iff_def _ _).mpr
  refine ⟨by rw [← map_pow, h.pow_eq_one, map_one], ?_⟩
  intro l hl
  apply h.dvd_of_pow_eq_one l
  by_contra hn
  have hd : z ^ l - 1 ∣ (6 : R) :=
    sub_one_dvd_natCast_of_pow_eq_one
      (by rw [← pow_mul, mul_comm, pow_mul, h.pow_eq_one, one_pow]) hn
  have hu : IsUnit (z ^ l - 1) := isUnit_of_dvd_unit hd hunit
  have hz : (Ideal.Quotient.mk I) (z ^ l - 1) = 0 := by
    simpa only [map_sub, map_pow, map_one, hl, sub_self]
  exact (hu.map (Ideal.Quotient.mk I)).ne_zero hz

theorem residue_six_isUnit (A : SArithmeticData F) : IsUnit (6 : A.R) := by
  let u : Fˣ := Units.mk0 (6 : F) (by norm_num)
  let su : A.U := ⟨u, fun v hv => (v.valuation_eq_one_iff_notMem (K := F)).mpr
    (fun h => hv (A.above_six v h))⟩
  convert (A.unitEquiv su).isUnit using 1
  apply Subtype.ext
  rfl

theorem residue_extendIdeal_ne_top (A : SArithmeticData F) (I : A.Exterior)
    (hI : I.val ≠ ⊤) : A.extendIdeal I ≠ ⊤ := by
  let T : A.Exterior := ⟨⊤, top_ne_bot, by simp⟩
  have hT : A.extendIdeal T = ⊤ := by
    exact Ideal.map_top _
  intro h
  apply hI
  have he : A.exteriorIdealEquiv I = A.exteriorIdealEquiv T := by
    apply Subtype.ext
    rw [A.exteriorIdealEquiv_apply, A.exteriorIdealEquiv_apply, h, hT]
  exact congrArg Subtype.val (A.exteriorIdealEquiv.injective he)

theorem exterior_sextic_primitive (A : SArithmeticData F) (I : A.Exterior)
    (hI : I.val ≠ ⊤) :
    IsPrimitiveRoot (Ideal.Quotient.mk (A.extendIdeal I)
      (algebraMap (𝓞 F) A.R (A.primitive_zeta12.toInteger ^ 2))) 6 := by
  apply primitiveRoot_mod_ideal_of_unit_order _ (residue_extendIdeal_ne_top A I hI)
  · apply IsPrimitiveRoot.map_of_injective
    · exact A.primitive_zeta12.toInteger_isPrimitiveRoot.pow
        (by decide) (by decide : 12 = 2 * 6)
    · intro x y h
      apply RingOfIntegers.ext
      exact congrArg (fun t : A.R => (t : F)) h
  · exact residue_six_isUnit A

theorem normalized_sextic_residue_family_unique (A : SArithmeticData F)
    {C D : A.SexticResidueFamily}
    (hC : A.IsNormalizedSexticResidueFamily C)
    (hD : A.IsNormalizedSexticResidueFamily D) : C = D := by
  apply residueFamily_ext_of_prime_values A hC.2.2 hD.2.2
  intro I v hI x
  let q := Ideal.Quotient.mk (A.extendIdeal I)
  by_cases hx : IsUnit (q x)
  · lift q x to (A.R ⧸ A.extendIdeal I)ˣ using hx with u hu
    obtain ⟨i, hi, hCi, hri⟩ := hC.2.1 I v hI u
    obtain ⟨j, hj, hDj, hrj⟩ := hD.2.1 I v hI u
    have hp := exterior_sextic_primitive A I (by rw [hI]; exact v.isPrime.ne_top)
    have hij : i = j := hp.pow_inj hi hj (by
      simpa only [← map_pow, pow_mul, map_pow] using hri.trans hrj.symm)
    unfold residueValue
    rw [← hu, MulChar.ofUnitHom_coe, MulChar.ofUnitHom_coe]
    exact hCi.trans (by rw [hij]; exact hDj.symm)
  · unfold residueValue
    rw [MulChar.map_nonunit _ hx, MulChar.map_nonunit _ hx]

theorem existsUnique_normalized_sextic_residue_family (A : SArithmeticData F) :
    ∃! C : A.SexticResidueFamily, A.IsNormalizedSexticResidueFamily C := by
  have hprime := ResidueReciprocity.exists_exterior_prime_sextic_character A
  choose p hp6 hpn using hprime
  obtain ⟨C, h6, hp, hm⟩ :=
    ResidueReciprocity.extend_exterior_prime_sextic_characters A p hp6
  have hC : A.IsNormalizedSexticResidueFamily C := by
    refine ⟨h6, ?_, hm⟩
    intro I v hI x
    rw [hp I v hI]
    exact hpn I v hI x
  exact ⟨C, hC, fun D hD => A.normalized_sextic_residue_family_unique hD hC⟩

def sexticResidueFamily (A : SArithmeticData F) : A.SexticResidueFamily :=
  Classical.choose (A.existsUnique_normalized_sextic_residue_family.exists)

theorem sexticResidueFamily_normalized (A : SArithmeticData F) :
    A.IsNormalizedSexticResidueFamily A.sexticResidueFamily :=
  Classical.choose_spec (A.existsUnique_normalized_sextic_residue_family.exists)

def sexticResidue (A : SArithmeticData F) (I : A.Exterior) (x : A.R) : F :=
  A.residueValue A.sexticResidueFamily I x

theorem sexticResidue_neg_one (A : SArithmeticData F) (I : A.Exterior) :
    A.sexticResidue I (-1) = 1 := by
  let z : 𝓞 F := A.primitive_zeta12.toInteger
  have hz : z ^ 6 = -1 := by
    apply RingOfIntegers.ext
    change A.zeta12 ^ 6 = -1
    exact A.zeta12_pow_six
  let q := (Ideal.Quotient.mk (A.extendIdeal I)).comp (algebraMap (𝓞 F) A.R)
  let v := Units.map q.toMonoidHom
    ((A.primitive_zeta12.toInteger_isPrimitiveRoot.isUnit (by decide)).unit)
  have hv : (v : A.R ⧸ A.extendIdeal I) = q z := rfl
  have hpow : (MulChar.ofUnitHom (A.sexticResidueFamily I)) (q z) ^ 6 = 1 := by
    rw [← hv, MulChar.ofUnitHom_coe]
    exact congrArg Units.val (A.sexticResidueFamily_normalized.1 I v)
  have hn : q z ^ 6 = Ideal.Quotient.mk (A.extendIdeal I) (-1) := by
    rw [← map_pow, hz]
    simp only [RingHom.comp_apply, map_neg, map_one]
  unfold sexticResidue residueValue
  rw [← hn, map_pow, hpow]

def SexticReciprocitySpec (A : SArithmeticData F)
    (B : Subgroup A.V) (H : A.V → A.V → Fˣ) : Prop :=
  (∀ (I J : A.Exterior) (a b : A.R) (ua ub : Fˣ),
    A.Generates I a → A.Generates J b →
    (ua : F) = (a : F) → (ub : F) = (b : F) →
    A.IsAllowed B ua → A.IsAllowed B ub → I.val ⊔ J.val = ⊤ →
    A.sexticResidue I b = A.sexticResidue J a) ∧
  (∀ (I : A.Exterior) (a : A.R) (ua : Fˣ) (ε : A.U),
    A.Generates I a → (ua : F) = (a : F) → A.IsAllowed B ua →
    A.sexticResidue I (A.unitEquiv ε : A.R) =
      (H (A.sClass ε.val) (A.sClass ua) : Fˣ)) ∧
  (∀ (I J : A.Exterior) (a b : A.R) (ua ub : Fˣ) (ε : A.U),
    A.Generates I a → A.Generates J b →
    (ua : F) = (a : F) → (ub : F) = (b : F) →
    A.IsAllowed B ua → A.IsAllowed B ub →
    A.sexticResidue I ((A.unitEquiv ε : A.R) * b) =
      A.sexticResidue I (A.unitEquiv ε : A.R) * A.sexticResidue J a) ∧
  (∀ (I J : A.Exterior) (a b : A.R),
    A.Generates I a → A.Generates J b → I.val ⊔ J.val ≠ ⊤ →
      A.sexticResidue I b = 0 ∧ A.sexticResidue J a = 0)

theorem sexticResidue_sixth_unit_translate (A : SArithmeticData F)
    (I : A.Exterior) (x : A.R) (u : A.U) :
    A.sexticResidue I (x * (A.unitEquiv u : A.R) ^ 6) = A.sexticResidue I x := by
  let q := Ideal.Quotient.mk (A.extendIdeal I)
  let v := Units.map q.toMonoidHom (A.unitEquiv u)
  have hv : (v : A.R ⧸ A.extendIdeal I) = q (A.unitEquiv u : A.R) := rfl
  have hpow : (MulChar.ofUnitHom (A.sexticResidueFamily I)) (q (A.unitEquiv u : A.R)) ^ 6 = 1 := by
    rw [← hv, MulChar.ofUnitHom_coe]
    exact congrArg Units.val (A.sexticResidueFamily_normalized.1 I v)
  change (MulChar.ofUnitHom (A.sexticResidueFamily I)) (q (x * (A.unitEquiv u : A.R) ^ 6)) = _
  rw [map_mul, map_pow, map_mul, map_pow, hpow]
  exact _root_.mul_one _

end
end DedekindZetaZeroFree.SArithmeticData

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Ideals.SquarefreeKernel
section






noncomputable section
open scoped NumberField Classical

namespace DedekindZetaZeroFree.LargeSieve.Sieve.UniversalB2

theorem canonical_kernel_extraction
    {F : Type} [Field F] [NumberField F]
    (a : Ideal (𝓞 F)) (ha : a ≠ ⊥) :
    squarefreeKernel a ≠ ⊥ ∧ Squarefree (squarefreeKernel a) ∧
      squarefreeKernel a ∣ a ∧
      ∃ t : Ideal (𝓞 F), t ≠ ⊥ ∧ a = squarefreeKernel a * t ^ 2 := by
  classical
  let v := UniqueFactorizationMonoid.normalizedFactors a
  let S := v.toFinset.filter (fun p => v.count p % 2 = 1)
  let t := ∏ p ∈ v.toFinset, p ^ (v.count p / 2)
  have hp (p : Ideal (𝓞 F)) (h : p ∈ v) : Prime p :=
    UniqueFactorizationMonoid.prime_of_normalized_factor p h
  have hkernel : squarefreeKernel a = ∏ p ∈ S, p := by
    simp only [squarefreeKernel, if_neg ha]
    rfl
  have hk0 : squarefreeKernel a ≠ ⊥ := by
    rw [hkernel]
    exact Finset.prod_ne_zero_iff.mpr fun p h =>
      (hp p (Multiset.mem_toFinset.mp (Finset.mem_filter.mp h).1)).ne_zero
  have ht0 : t ≠ ⊥ := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p h
    exact pow_ne_zero _ (hp p (Multiset.mem_toFinset.mp h)).ne_zero
  have hnf : UniqueFactorizationMonoid.normalizedFactors (squarefreeKernel a) = S.val := by
    rw [hkernel, Finset.prod_eq_multiset_prod, Multiset.map_id']
    rw [UniqueFactorizationMonoid.normalizedFactors_prod_eq]
    · simp only [normalize_eq, Multiset.map_id']
    · intro p h
      exact (hp p (Multiset.mem_toFinset.mp (Finset.mem_filter.mp h).1)).irreducible
  have hsf : Squarefree (squarefreeKernel a) := by
    apply (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hk0).mpr
    rw [hnf]
    exact S.nodup
  have heq : a = squarefreeKernel a * t ^ 2 := by
    conv_lhs => rw [← Ideal.prod_normalizedFactors_eq_self ha, Finset.prod_multiset_count]
    change (∏ p ∈ v.toFinset, p ^ v.count p) = squarefreeKernel a * t ^ 2
    rw [hkernel, Finset.prod_filter]
    change (∏ p ∈ v.toFinset, p ^ v.count p) =
      (∏ p ∈ v.toFinset, if v.count p % 2 = 1 then p else 1) *
        (∏ p ∈ v.toFinset, p ^ (v.count p / 2)) ^ 2
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p _
    rw [← pow_mul]
    have hn : v.count p = v.count p % 2 + v.count p / 2 * 2 := by omega
    nth_rw 1 [hn]
    rw [pow_add]
    congr 1
    by_cases h : v.count p % 2 = 1
    · simp [h]
    · have hzero : v.count p % 2 = 0 := by omega
      simp [h, hzero]
  exact ⟨hk0, hsf, ⟨t ^ 2, heq⟩, t, ht0, heq⟩

end DedekindZetaZeroFree.LargeSieve.Sieve.UniversalB2

end

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Bilinear.MobiusTransformTails
section







section

noncomputable section
open scoped NumberField Classical ContDiff BigOperators

namespace DedekindZetaZeroFree.LargeSieve.Bilinear.TransformTail

variable {F : Type} [Field F] [NumberField F]

def scale (M : ℝ) (e u v : Ideal (𝓞 F)) : ℝ :=
  (Ideal.absNorm e : ℝ) * (Ideal.absNorm u : ℝ) * (Ideal.absNorm v : ℝ) / M

def term (q : Ideal (𝓞 F)) (K : ℝ) (h : ℝ → ℂ) (X : ℝ)
    {f : Ideal (𝓞 F)} (η : DedekindZetaZeroFree.RayClassCharacter F f)
    (a : Ideal (𝓞 F)) : ℂ :=
  if a ≠ ⊥ ∧ K < sc q a then S4allTerm ⊤ h X η a else 0

def mobiusTail (q d : Ideal (𝓞 F)) (W : ℝ → ℝ) (M K : ℝ)
    (u v : Ideal (𝓞 F))
    (η : DedekindZetaZeroFree.RayClassCharacter F (u * v)) : ℂ :=
  let dotW := DedekindZetaZeroFree.LargeSieve.fieldTransform (DedekindZetaZeroFree.LargeSieve.principalDiscriminant F)
    (DedekindZetaZeroFree.LargeSieve.principalComplexPlaces F) (fun x => (W x : ℂ))
  ∑ e ∈ DedekindZetaZeroFree.LargeSieve.idealDivisors (q * d).radical,
    (UniqueFactorizationMonoid.moebius e : ℂ) * η e *
      ((M : ℂ) / ((Ideal.absNorm e : ℂ) *
        (Real.sqrt (Ideal.absNorm (u * v) : ℝ) : ℂ))) *
      ∑' a : Ideal (𝓞 F), term q K dotW (scale M e u v) η a

def blockTail (q d : Ideal (𝓞 F)) (W : ℝ → ℝ) (M K : ℝ)
    (L : Finset (Ideal (𝓞 F))) (lam : Ideal (𝓞 F) → ℂ)
    (θ : Ideal (𝓞 F) → Ideal (𝓞 F) → ℂ)
    (η : ∀ u v : Ideal (𝓞 F), DedekindZetaZeroFree.RayClassCharacter F (u * v)) : ℂ :=
  ∑ u ∈ L, ∑ v ∈ L, θ u v * lam u * star (lam v) *
    mobiusTail q d W M K u v (η u v)

def majorant (q d : Ideal (𝓞 F)) (W : ℝ → ℝ) (M K : ℝ)
    (L : Finset (Ideal (𝓞 F))) (lam : Ideal (𝓞 F) → ℂ)
    (θ : Ideal (𝓞 F) → Ideal (𝓞 F) → ℂ)
    (η : ∀ u v : Ideal (𝓞 F), DedekindZetaZeroFree.RayClassCharacter F (u * v)) : ℝ :=
  let dotW := DedekindZetaZeroFree.LargeSieve.fieldTransform (DedekindZetaZeroFree.LargeSieve.principalDiscriminant F)
    (DedekindZetaZeroFree.LargeSieve.principalComplexPlaces F) (fun x => (W x : ℂ))
  ∑ u ∈ L, ∑ v ∈ L,
    if θ u v ≠ 0 then
      ‖θ u v * lam u * star (lam v)‖ *
        (∑ e ∈ DedekindZetaZeroFree.LargeSieve.idealDivisors (q * d).radical,
          ‖(UniqueFactorizationMonoid.moebius e : ℂ) * (η u v) e *
            ((M : ℂ) / ((Ideal.absNorm e : ℂ) *
              (Real.sqrt (Ideal.absNorm (u * v) : ℝ) : ℂ)))‖ *
          ∑' a : Ideal (𝓞 F), ‖term q K dotW (scale M e u v) (η u v) a‖)
    else 0

theorem chooseOrder {F : Type} [Field F] [NumberField F]
    (hF : NumberField.IsTotallyComplex F)
    (W : ℝ → ℝ) (hW : DedekindZetaZeroFree.LargeSieve.Sieve.SieveWeight W)
    (ε A0 : ℝ) (hε : 0 < ε) (hA0 : 0 < A0) :
    let dotW := DedekindZetaZeroFree.LargeSieve.fieldTransform (DedekindZetaZeroFree.LargeSieve.principalDiscriminant F)
      (DedekindZetaZeroFree.LargeSieve.principalComplexPlaces F) (fun x => (W x : ℂ))
    ∃ (A : ℕ) (δ CW : ℝ), 2 < A ∧ 0 < δ ∧ δ < ε ∧
      δ ≤ (A : ℝ) ∧ A0 + 3 ≤ ε * ((A : ℝ) - 1) ∧ 0 < CW ∧
      (∀ x : ℝ, 0 < x → x ≤ 1 → ‖dotW x‖ ≤ CW * Real.rpow x (-δ)) ∧
      (∀ x : ℝ, 1 ≤ x → ‖dotW x‖ ≤ CW * Real.rpow x (-(A : ℝ))) := by
  dsimp only
  have horder_exists : ∃ A : ℕ, 3 ≤ A ∧ A0 + 3 ≤ ε * ((A : ℝ) - 1) := by
    obtain ⟨A, hA⟩ := exists_nat_gt (max 3 ((A0 + 3) / ε + 2))
    have hA3 : (3 : ℝ) < (A : ℝ) := lt_of_le_of_lt (le_max_left _ _) hA
    have hAlarge : (A0 + 3) / ε + 2 < (A : ℝ) :=
      lt_of_le_of_lt (le_max_right _ _) hA
    refine ⟨A, by exact_mod_cast le_of_lt hA3, ?_⟩
    have hstep : (A0 + 3) / ε + 1 < (A : ℝ) - 1 := by linarith
    have hmul := mul_lt_mul_of_pos_left hstep hε
    have hcalc : ε * ((A0 + 3) / ε + 1) = (A0 + 3) + ε := by
      rw [mul_add, mul_div_cancel₀ _ hε.ne', mul_one]
    rw [hcalc] at hmul
    linarith
  obtain ⟨A, hA3, horder⟩ := horder_exists
  have hA2 : 2 < A := by omega
  set δ : ℝ := min (ε / 2) 1 with hδdef
  have hδpos : 0 < δ := lt_min (by positivity) one_pos
  have hδlt : δ < ε := by
    have h1 : δ ≤ ε / 2 := min_le_left _ _
    linarith
  have hA3real : (3 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA3
  have hδA : δ ≤ (A : ℝ) := by
    have h1 : δ ≤ 1 := min_le_right _ _
    linarith
  have hD : 0 < DedekindZetaZeroFree.LargeSieve.principalDiscriminant F := DedekindZetaZeroFree.LargeSieve.principalDiscriminant_pos F
  have hr : 1 ≤ DedekindZetaZeroFree.LargeSieve.principalComplexPlaces F :=
    DedekindZetaZeroFree.LargeSieve.principalComplexPlaces_pos F hF
  have hh : ContDiff ℝ ∞ (fun x : ℝ => (W x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hW.smooth
  have hhc : HasCompactSupport (fun x : ℝ => (W x : ℂ)) :=
    HasCompactSupport.intro' (K := Set.Icc (1 / 2 : ℝ) (5 / 2))
      isCompact_Icc isClosed_Icc (fun x hx => by simp [hW.zero_outside x hx])
  obtain ⟨C, hCpos, hsmall, hlarge⟩ :=
    DedekindZetaZeroFree.LargeSieve.fieldTransform_euler_two_ended_bound (DedekindZetaZeroFree.LargeSieve.principalDiscriminant F)
      (DedekindZetaZeroFree.LargeSieve.principalComplexPlaces F) (fun x : ℝ => (W x : ℂ))
      hD hr hh hhc 0 A δ hδpos
  refine ⟨A, δ, C, hA2, hδpos, hδlt, hδA, horder, hCpos, ?_, ?_⟩
  · intro x hx0 hx1
    simpa using hsmall x hx0 hx1
  · intro x hx1
    simpa using hlarge x hx1

end DedekindZetaZeroFree.LargeSieve.Bilinear.TransformTail

end

end

section

noncomputable section
open scoped NumberField Classical BigOperators

namespace DedekindZetaZeroFree.LargeSieve.Bilinear.TransformTail

private lemma sc_le_norm {F : Type} [Field F] [NumberField F]
    (q a : Ideal (𝓞 F)) (ha : a ≠ ⊥) : sc q a ≤ (Ideal.absNorm a : ℝ) := by
  have hk := DedekindZetaZeroFree.LargeSieve.Sieve.UniversalB2.canonical_kernel_extraction a ha
  have hd : primeToSquarefreeKernel q a ∣ DedekindZetaZeroFree.LargeSieve.Sieve.squarefreeKernel a := by
    unfold primeToSquarefreeKernel
    apply dvd_trans (Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _))
    exact (Multiset.toFinset_prod_dvd_prod _).trans
      (dvd_of_eq (Ideal.prod_normalizedFactors_eq_self hk.1))
  have hn := Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp (hd.trans hk.2.2.1))
  have hpos : 0 < Ideal.absNorm a := Nat.pos_of_ne_zero (by
    intro h0
    exact ha (Ideal.absNorm_eq_zero_iff.mp h0))
  unfold sc
  exact_mod_cast Nat.le_of_dvd hpos hn

theorem idealTail {F : Type} [Field F] [NumberField F]
    (A : ℕ) (hA : 2 < A) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ (q : Ideal (𝓞 F)), q ≠ ⊥ →
      ∀ (h : ℝ → ℂ) (δ CW : ℝ), 0 < δ → δ ≤ (A : ℝ) → 0 ≤ CW →
        (∀ x : ℝ, 0 < x → x ≤ 1 → ‖h x‖ ≤ CW * Real.rpow x (-δ)) →
        (∀ x : ℝ, 1 ≤ x → ‖h x‖ ≤ CW * Real.rpow x (-(A : ℝ))) →
      ∀ (X K : ℝ), 0 < X → 0 < K →
      ∀ (f : Ideal (𝓞 F)) (η : DedekindZetaZeroFree.RayClassCharacter F f),
        Summable (fun a : Ideal (𝓞 F) => ‖term q K h X η a‖) ∧
        (∑' a : Ideal (𝓞 F), ‖term q K h X η a‖) ≤
          B * CW * Real.rpow X (A : ℝ) * Real.rpow K (1 - (A : ℝ)) := by
  have hp : 1 < (A : ℝ) := by exact_mod_cast (by omega : 1 < A)
  have hs := DedekindZetaZeroFree.LargeSieve.summable_ideal_inverse_power F (A : ℝ) hp
  let w : Ideal (𝓞 F) → ℝ := fun a =>
    if a = ⊥ then 0 else Real.rpow (Ideal.absNorm a : ℝ) (-(A : ℝ))
  have hw : ∀ a, 0 ≤ w a := by
    intro a
    dsimp [w]
    split_ifs <;> positivity
  let S : ℝ := ∑' a, w a
  have hS : 0 ≤ S := tsum_nonneg hw
  obtain ⟨B0, hB0, htail⟩ := DedekindZetaZeroFree.LargeSieve.exists_ideal_inverse_power_tail_bound F (A : ℝ) hp
  refine ⟨B0 + S, add_nonneg hB0 hS, ?_⟩
  intro q hq h δ CW hδ hδA hCW hsmall hlarge X K hX hK f η
  let t : Ideal (𝓞 F) → ℝ := fun a =>
    if a ≠ ⊥ ∧ K < (Ideal.absNorm a : ℝ)
    then Real.rpow (Ideal.absNorm a : ℝ) (-(A : ℝ)) else 0
  have ht0 : ∀ a, 0 ≤ t a := by
    intro a
    dsimp [t]
    split_ifs <;> positivity
  have htw : ∀ a, t a ≤ w a := by
    intro a
    dsimp [t, w]
    by_cases ha : a = ⊥
    · simp [ha]
    · split_ifs <;> first | exact le_rfl | positivity
  have hts : Summable t := Summable.of_nonneg_of_le ht0 htw hs
  have htbound : (∑' a, t a) ≤ (B0 + S) * Real.rpow K (1 - (A : ℝ)) := by
    by_cases hK1 : 1 ≤ K
    · exact (htail K hK1).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right hS) (Real.rpow_nonneg hK.le _))
    · have hpow : 1 ≤ Real.rpow K (1 - (A : ℝ)) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos hK (le_of_not_ge hK1) (by linarith)
      calc
        (∑' a, t a) ≤ S := Summable.tsum_le_tsum htw hts hs
        _ ≤ B0 + S := le_add_of_nonneg_left hB0
        _ ≤ (B0 + S) * Real.rpow K (1 - (A : ℝ)) :=
          le_mul_of_one_le_right (add_nonneg hB0 hS) hpow
  have hglobal : ∀ x : ℝ, 0 < x → ‖h x‖ ≤ CW * Real.rpow x (-(A : ℝ)) := by
    intro x hx
    by_cases hx1 : x ≤ 1
    · exact (hsmall x hx hx1).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le_or_ge (Or.inr ⟨hx, hx1, by linarith⟩)) hCW)
    · exact hlarge x (le_of_not_ge hx1)
  have hpoint : ∀ a : Ideal (𝓞 F), ‖term q K h X η a‖ ≤
      (CW * Real.rpow X (A : ℝ)) * t a := by
    intro a
    by_cases ha : a ≠ ⊥ ∧ K < sc q a
    · have han : 0 < (Ideal.absNorm a : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero (by
          intro h0
          exact ha.1 (Ideal.absNorm_eq_zero_iff.mp h0))
      have hat : a ≠ ⊥ ∧ K < (Ideal.absNorm a : ℝ) :=
        ⟨ha.1, lt_of_lt_of_le ha.2 (sc_le_norm q a ha.1)⟩
      simp only [term, if_pos ha, S4allTerm, sup_top_eq, and_true, if_pos ha.1,
        norm_mul, t, if_pos hat]
      calc
        ‖h ((Ideal.absNorm a : ℝ) / X)‖ * ‖η a‖ ≤
            ‖h ((Ideal.absNorm a : ℝ) / X)‖ :=
          mul_le_of_le_one_right (norm_nonneg _) (DedekindZetaZeroFree.LargeSieve.RayOperations.norm_le_one η a)
        _ ≤ CW * Real.rpow ((Ideal.absNorm a : ℝ) / X) (-(A : ℝ)) :=
          hglobal _ (div_pos han hX)
        _ = (CW * Real.rpow X (A : ℝ)) *
            Real.rpow (Ideal.absNorm a : ℝ) (-(A : ℝ)) := by
          change CW * ((Ideal.absNorm a : ℝ) / X) ^ (-(A : ℝ)) =
            (CW * X ^ (A : ℝ)) * (Ideal.absNorm a : ℝ) ^ (-(A : ℝ))
          rw [Real.div_rpow han.le hX.le (-(A : ℝ)), Real.rpow_neg hX.le (A : ℝ)]
          simp only [div_inv_eq_mul]
          ring
    · simp only [term, if_neg ha, norm_zero]
      exact mul_nonneg (mul_nonneg hCW (Real.rpow_nonneg hX.le _)) (ht0 a)
  have hmaj := hts.mul_left (CW * Real.rpow X (A : ℝ))
  have hsum : Summable (fun a : Ideal (𝓞 F) => ‖term q K h X η a‖) :=
    Summable.of_nonneg_of_le (fun a => norm_nonneg _) hpoint hmaj
  refine ⟨hsum, ?_⟩
  calc
    (∑' a, ‖term q K h X η a‖) ≤
        ∑' a, (CW * Real.rpow X (A : ℝ)) * t a :=
      Summable.tsum_le_tsum hpoint hsum hmaj
    _ = (CW * Real.rpow X (A : ℝ)) * ∑' a, t a := tsum_mul_left
    _ ≤ (CW * Real.rpow X (A : ℝ)) *
        ((B0 + S) * Real.rpow K (1 - (A : ℝ))) :=
      mul_le_mul_of_nonneg_left htbound (mul_nonneg hCW (Real.rpow_nonneg hX.le _))
    _ = (B0 + S) * CW * Real.rpow X (A : ℝ) * Real.rpow K (1 - (A : ℝ)) := by ring

end DedekindZetaZeroFree.LargeSieve.Bilinear.TransformTail

end

end

section

noncomputable section
open scoped NumberField Classical BigOperators

namespace DedekindZetaZeroFree.LargeSieve.Bilinear.TransformTail

theorem absorb (Q ε A0 B CW : ℝ) (hQ : 0 < Q) (hε : 0 < ε)
    (hB : 0 ≤ B) (hCW : 0 ≤ CW) (A : ℕ) (hA : 2 < A)
    (horder : A0 + 3 ≤ ε * ((A : ℝ) - 1))
    (M N K D : ℝ) (hM : 1 ≤ M) (hN : 1 ≤ N) (hD : 1 ≤ D)
    (hK : (N ^ 2 / M) * Real.rpow (M * N) ε ≤ K) :
    B * CW * (M * N) ^ 3 *
      Real.rpow ((4 * Q * N ^ 2 / (M * D)) / K) ((A : ℝ) - 1) ≤
      (B * CW * Real.rpow (4 * Q) ((A : ℝ) - 1)) *
        Real.rpow (M * N) (-A0) := by
  have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hN0 : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hD0 : 0 < D := lt_of_lt_of_le zero_lt_one hD
  have hP : 1 ≤ M * N := one_le_mul_of_one_le_of_one_le hM hN
  have hP0 : 0 < M * N := mul_pos hM0 hN0
  have hR0 : 0 < Real.rpow (M * N) ε := Real.rpow_pos_of_pos hP0 _
  have hT0 : 0 < N ^ 2 / M := div_pos (pow_pos hN0 _) hM0
  have hK0 : 0 < K := lt_of_lt_of_le (mul_pos hT0 hR0) hK
  have hDK : N ^ 2 / M * Real.rpow (M * N) ε ≤ D * K :=
    hK.trans (by nlinarith)
  have hratio : (4 * Q * N ^ 2 / (M * D)) / K ≤
      (4 * Q) / Real.rpow (M * N) ε := by
    have heq : (4 * Q * N ^ 2 / (M * D)) / K =
        (4 * Q * (N ^ 2 / M)) / (D * K) := by
      field_simp
      <;> ring
    rw [heq, div_le_div_iff₀ (mul_pos hD0 hK0) hR0]
    have hh := mul_le_mul_of_nonneg_left hDK (show 0 ≤ 4 * Q by positivity)
    nlinarith [hh]
  have hs : 0 ≤ (A : ℝ) - 1 := by
    have : (2 : ℝ) < A := by exact_mod_cast hA
    linarith
  have hpow := Real.rpow_le_rpow (show 0 ≤ (4 * Q * N ^ 2 / (M * D)) / K by positivity)
    hratio hs
  have heq : (M * N) ^ 3 * Real.rpow ((4 * Q) / Real.rpow (M * N) ε) ((A : ℝ) - 1) =
      Real.rpow (4 * Q) ((A : ℝ) - 1) *
        Real.rpow (M * N) (3 - ε * ((A : ℝ) - 1)) := by
    simp only [Real.rpow_eq_pow]
    rw [Real.div_rpow (show 0 ≤ 4 * Q by positivity) (show 0 ≤ (M * N) ^ ε by positivity) ((A : ℝ) - 1),
      ← Real.rpow_mul (le_of_lt hP0), Real.rpow_sub hP0, Real.rpow_ofNat]
    ring
  calc
    B * CW * (M * N) ^ 3 * Real.rpow ((4 * Q * N ^ 2 / (M * D)) / K) ((A : ℝ) - 1)
        ≤ B * CW * (M * N) ^ 3 * Real.rpow ((4 * Q) / Real.rpow (M * N) ε) ((A : ℝ) - 1) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = (B * CW * Real.rpow (4 * Q) ((A : ℝ) - 1)) *
        Real.rpow (M * N) (3 - ε * ((A : ℝ) - 1)) := by
      rw [mul_assoc (B * CW), heq]
      ring
    _ ≤ (B * CW * Real.rpow (4 * Q) ((A : ℝ) - 1)) * Real.rpow (M * N) (-A0) := by
      simp only [Real.rpow_eq_pow]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.rpow_le_rpow_of_exponent_le hP (by linarith)

end DedekindZetaZeroFree.LargeSieve.Bilinear.TransformTail

end

end

section

noncomputable section
open scoped NumberField Classical BigOperators

namespace DedekindZetaZeroFree.LargeSieve.Bilinear.TransformTail

private lemma power_identity (X K a : ℝ) (hX : 0 < X) (hK : 0 < K) :
    Real.rpow X a * Real.rpow K (1-a) = X * Real.rpow (X/K) (a-1) := by
  simp only [Real.rpow_eq_pow]
  rw [Real.div_rpow hX.le hK.le]
  rw [show a = 1 + (a-1) by ring, Real.rpow_add hX, Real.rpow_one]
  rw [show 1 - (1+(a-1)) = -(a-1) by ring,
    show 1 + (a-1) - 1 = a-1 by ring, Real.rpow_neg hK.le]
  ring
private lemma prefactor_identity (E U V M : ℝ) (hE : 0 < E) (hU : 0 < U)
    (hV : 0 < V) (hM : 0 < M) :
    (M / (E * Real.sqrt (U*V))) * (E*U*V/M) = Real.sqrt (U*V) := by
  have hs : 0 < Real.sqrt (U*V) := Real.sqrt_pos.2 (mul_pos hU hV)
  have hsq := Real.sq_sqrt (mul_pos hU hV).le
  field_simp
  nlinarith
private lemma absnorm_one {F : Type} [Field F] [NumberField F] (I : Ideal (𝓞 F))
    (hI : I ≠ ⊥) : 1 ≤ (Ideal.absNorm I : ℝ) := by
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hI)
private lemma divisor_bound {F : Type} [Field F] [NumberField F]
    (q d : Ideal (𝓞 F)) (hq : q ≠ ⊥) (hd : d ≠ ⊥)
    (e : Ideal (𝓞 F)) (he : e ∈ DedekindZetaZeroFree.LargeSieve.idealDivisors (q*d).radical) :
    (Ideal.absNorm e : ℝ) ≤ (Ideal.absNorm q : ℝ)*(Ideal.absNorm d : ℝ) := by
  have h1 := DedekindZetaZeroFree.LargeSieve.absNorm_le_of_mem_idealDivisors he
  have hqd : q*d ≠ ⊥ := by simpa only [← Ideal.zero_eq_bot] using mul_ne_zero (by simpa using hq) (by simpa using hd)
  have h2 : Ideal.absNorm (q*d).radical ≤ Ideal.absNorm (q*d) :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hqd))
      (Ideal.absNorm_dvd_absNorm_of_le Ideal.le_radical)
  have h := h1.trans h2
  rw [map_mul] at h
  exact_mod_cast h
private lemma coefficient_bound {F : Type} [Field F] [NumberField F]
    (M : ℝ) (hM : 0 < M) (e u v : Ideal (𝓞 F))
    (he : e ≠ ⊥) (hu : u ≠ ⊥) (hv : v ≠ ⊥)
    (η : DedekindZetaZeroFree.RayClassCharacter F (u*v)) :
    ‖(UniqueFactorizationMonoid.moebius e : ℂ) * η e *
      ((M : ℂ) / ((Ideal.absNorm e : ℂ) *
        (Real.sqrt (Ideal.absNorm (u*v) : ℝ) : ℂ)))‖ ≤
    M / ((Ideal.absNorm e : ℝ) * Real.sqrt
      ((Ideal.absNorm u : ℝ)*(Ideal.absNorm v : ℝ))) := by
  have hmo : ‖(UniqueFactorizationMonoid.moebius e : ℂ)‖ ≤ 1 := by
    rw [UniqueFactorizationMonoid.moebius]
    split <;> simp
  have huv : u*v ≠ ⊥ := by
    simpa only [← Ideal.zero_eq_bot] using mul_ne_zero (by simpa using hu) (by simpa using hv)
  have hη := DedekindZetaZeroFree.LargeSieve.RayOperations.norm_le_one η e
  have hb : ‖(UniqueFactorizationMonoid.moebius e : ℂ) * η e‖ ≤ 1 := by
    rw [norm_mul]
    nlinarith [norm_nonneg (η e), norm_nonneg (UniqueFactorizationMonoid.moebius e : ℂ)]
  rw [norm_mul]
  apply (mul_le_mul_of_nonneg_right hb (norm_nonneg _)).trans_eq
  simp [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_real,
    abs_of_nonneg hM.le, abs_of_nonneg (Real.sqrt_nonneg _), map_mul]
private lemma pair_scale_bounds {F : Type} [Field F] [NumberField F]
    (q d e u v : Ideal (𝓞 F)) (hq : q ≠ ⊥) (hd : d ≠ ⊥)
    (M N : ℝ) (hM : 1 ≤ M) (hN : 1 ≤ N)
    (he : e ∈ DedekindZetaZeroFree.LargeSieve.idealDivisors (q*d).radical)
    (hu : u ∈ DedekindZetaZeroFree.LargeSieve.Sieve.paperShell F ⊤ (N / (Ideal.absNorm d : ℝ)))
    (hv : v ∈ DedekindZetaZeroFree.LargeSieve.Sieve.paperShell F ⊤ (N / (Ideal.absNorm d : ℝ))) :
    u ≠ ⊥ ∧ v ≠ ⊥ ∧ 0 < scale M e u v ∧
    scale M e u v ≤ 4 * (Ideal.absNorm q : ℝ) * N^2 / (M * (Ideal.absNorm d : ℝ)) ∧
    Real.sqrt ((Ideal.absNorm u : ℝ)*(Ideal.absNorm v : ℝ)) ≤ 2*N / (Ideal.absNorm d : ℝ) := by
  have hu' := (DedekindZetaZeroFree.LargeSieve.Sieve.mem_paperShell F ⊤ _ u).mp hu
  have hv' := (DedekindZetaZeroFree.LargeSieve.Sieve.mem_paperShell F ⊤ _ v).mp hv
  have hd1 := absnorm_one d hd
  have hd0 : 0 < (Ideal.absNorm d : ℝ) := by linarith
  have hN0 : 0 < N := by linarith
  have hu0 : 0 < (Ideal.absNorm u : ℝ) := (div_pos hN0 hd0).trans hu'.2.2.1
  have hv0 : 0 < (Ideal.absNorm v : ℝ) := (div_pos hN0 hd0).trans hv'.2.2.1
  have hue : u ≠ ⊥ := by intro h; simp [h] at hu0
  have hve : v ≠ ⊥ := by intro h; simp [h] at hv0
  have he0 : 0 < (Ideal.absNorm e : ℝ) := lt_of_lt_of_le zero_lt_one
    (absnorm_one e (DedekindZetaZeroFree.LargeSieve.ne_bot_of_mem_idealDivisors he))
  have hM0 : 0 < M := by linarith
  have heb := divisor_bound q d hq hd e he
  have hprod : (Ideal.absNorm u : ℝ)*(Ideal.absNorm v : ℝ) ≤ (2*N/(Ideal.absNorm d : ℝ))^2 := by
    have h1 : (Ideal.absNorm u : ℝ) ≤ 2*N/(Ideal.absNorm d : ℝ) := by simpa [mul_div_assoc] using hu'.2.2.2
    have h2 : (Ideal.absNorm v : ℝ) ≤ 2*N/(Ideal.absNorm d : ℝ) := by simpa [mul_div_assoc] using hv'.2.2.2
    nlinarith [mul_le_mul h1 h2 hv0.le (by positivity : 0 ≤ 2*N/(Ideal.absNorm d : ℝ))]
  refine ⟨hue, hve, div_pos (mul_pos (mul_pos he0 hu0) hv0) hM0, ?_, ?_⟩
  · unfold scale
    rw [mul_assoc]
    apply (div_le_div_of_nonneg_right (mul_le_mul heb hprod (mul_pos hu0 hv0).le
      (by positivity)) hM0.le).trans_eq
    field_simp
    <;> ring
  · apply (Real.sqrt_le_sqrt hprod).trans_eq
    rw [Real.sqrt_sq (by positivity)]
private lemma one_divisor_bound {F : Type} [Field F] [NumberField F]
    (q d e u v : Ideal (𝓞 F)) (hq : q ≠ ⊥) (hd : d ≠ ⊥)
    (M N K B CW : ℝ) (hM : 1 ≤ M) (hN : 1 ≤ N) (hK : 0 < K)
    (hB : 0 ≤ B) (hCW : 0 ≤ CW) (a : ℝ) (ha : 1 ≤ a)
    (he : e ∈ DedekindZetaZeroFree.LargeSieve.idealDivisors (q*d).radical)
    (hu : u ∈ DedekindZetaZeroFree.LargeSieve.Sieve.paperShell F ⊤ (N / (Ideal.absNorm d : ℝ)))
    (hv : v ∈ DedekindZetaZeroFree.LargeSieve.Sieve.paperShell F ⊤ (N / (Ideal.absNorm d : ℝ)))
    (η : DedekindZetaZeroFree.RayClassCharacter F (u*v)) (T : ℝ)
    (hT : T ≤ B * CW * Real.rpow (scale M e u v) a * Real.rpow K (1-a)) :
    ‖(UniqueFactorizationMonoid.moebius e : ℂ) * η e *
      ((M : ℂ) / ((Ideal.absNorm e : ℂ) *
        (Real.sqrt (Ideal.absNorm (u*v) : ℝ) : ℂ)))‖ * T ≤
      B * CW * (2*N) * Real.rpow
        ((4 * (Ideal.absNorm q : ℝ) * N^2 / (M * (Ideal.absNorm d : ℝ))) / K) (a-1) := by
  obtain ⟨hu0, hv0, hX, hXb, hsb⟩ := pair_scale_bounds q d e u v hq hd M N hM hN he hu hv
  have hM0 : 0 < M := by linarith
  have hU := absnorm_one u hu0
  have hV := absnorm_one v hv0
  have hE := absnorm_one e (DedekindZetaZeroFree.LargeSieve.ne_bot_of_mem_idealDivisors he)
  have hc := coefficient_bound M hM0 e u v (DedekindZetaZeroFree.LargeSieve.ne_bot_of_mem_idealDivisors he) hu0 hv0 η
  have hp : Real.rpow (scale M e u v / K) (a-1) ≤ Real.rpow
      ((4 * (Ideal.absNorm q : ℝ) * N^2 / (M * (Ideal.absNorm d : ℝ))) / K) (a-1) := by
    simp only [Real.rpow_eq_pow]
    exact Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hXb hK.le) (by linarith)
  have hs : Real.sqrt ((Ideal.absNorm u : ℝ)*(Ideal.absNorm v : ℝ)) ≤ 2*N := by
    apply hsb.trans
    exact div_le_self (by positivity) (absnorm_one d hd)
  calc
    _ ≤ ‖(UniqueFactorizationMonoid.moebius e : ℂ) * η e *
      ((M : ℂ) / ((Ideal.absNorm e : ℂ) *
        (Real.sqrt (Ideal.absNorm (u*v) : ℝ) : ℂ)))‖ *
      (B * CW * Real.rpow (scale M e u v) a * Real.rpow K (1-a)) :=
      mul_le_mul_of_nonneg_left hT (norm_nonneg _)
    _ ≤ (M / ((Ideal.absNorm e : ℝ) * Real.sqrt
      ((Ideal.absNorm u : ℝ)*(Ideal.absNorm v : ℝ)))) *
      (B * CW * Real.rpow (scale M e u v) a * Real.rpow K (1-a)) :=
      mul_le_mul_of_nonneg_right hc (mul_nonneg
        (mul_nonneg (mul_nonneg hB hCW) (Real.rpow_nonneg hX.le _))
        (Real.rpow_nonneg hK.le _))
    _ = B * CW * Real.sqrt ((Ideal.absNorm u : ℝ)*(Ideal.absNorm v : ℝ)) *
      Real.rpow (scale M e u v / K) (a-1) := by
      rw [mul_assoc (B*CW), power_identity _ _ _ hX hK]
      have hid := prefactor_identity (Ideal.absNorm e) (Ideal.absNorm u) (Ideal.absNorm v)
        M (by linarith) (by linarith) (by linarith) hM0
      unfold scale
      calc
        _ = B * CW * ((M / ((Ideal.absNorm e : ℝ) * Real.sqrt
              ((Ideal.absNorm u : ℝ)*(Ideal.absNorm v : ℝ)))) *
            ((Ideal.absNorm e : ℝ)*(Ideal.absNorm u : ℝ)*
            (Ideal.absNorm v : ℝ)/M)) *
            Real.rpow (((Ideal.absNorm e : ℝ)*(Ideal.absNorm u : ℝ)*
            (Ideal.absNorm v : ℝ)/M)/K) (a-1) := by ring
        _ = _ := by rw [hid]
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hs (mul_nonneg hB hCW)) hp
      (Real.rpow_nonneg (div_pos hX hK).le _) (by positivity)
private lemma block_bound {F : Type} [Field F] [NumberField F]
    (q d : Ideal (𝓞 F)) (W : ℝ → ℝ) (M K : ℝ)
    (L : Finset (Ideal (𝓞 F))) (lam : Ideal (𝓞 F) → ℂ)
    (θ : Ideal (𝓞 F) → Ideal (𝓞 F) → ℂ)
    (η : ∀ u v : Ideal (𝓞 F), DedekindZetaZeroFree.RayClassCharacter F (u*v))
    (hs : ∀ u ∈ L, ∀ v ∈ L, θ u v ≠ 0 →
      ∀ e ∈ DedekindZetaZeroFree.LargeSieve.idealDivisors (q*d).radical,
      Summable (fun a => ‖term q K
        (DedekindZetaZeroFree.LargeSieve.fieldTransform (DedekindZetaZeroFree.LargeSieve.principalDiscriminant F)
          (DedekindZetaZeroFree.LargeSieve.principalComplexPlaces F) (fun x => (W x : ℂ)))
        (scale M e u v) (η u v) a‖)) :
    ‖blockTail q d W M K L lam θ η‖ ≤ majorant q d W M K L lam θ η := by
  unfold blockTail majorant mobiusTail
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro u hu
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro v hv
  by_cases ht : θ u v = 0
  · simp [ht]
  · rw [if_pos ht, norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro e he
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact norm_tsum_le_tsum_norm (hs u hu v hv ht e he)

theorem aggregate {F : Type} [Field F] [NumberField F]
    (q : Ideal (𝓞 F)) (hq : q ≠ ⊥) (A : ℕ) (hA : 2 < A) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ (W : ℝ → ℝ) (δ CW : ℝ), 0 < δ → δ ≤ (A : ℝ) → 0 ≤ CW →
      let dotW := DedekindZetaZeroFree.LargeSieve.fieldTransform (DedekindZetaZeroFree.LargeSieve.principalDiscriminant F)
        (DedekindZetaZeroFree.LargeSieve.principalComplexPlaces F) (fun x => (W x : ℂ))
      (∀ x : ℝ, 0 < x → x ≤ 1 → ‖dotW x‖ ≤ CW * Real.rpow x (-δ)) →
      (∀ x : ℝ, 1 ≤ x → ‖dotW x‖ ≤ CW * Real.rpow x (-(A : ℝ))) →
      ∀ M N K : ℝ, 1 ≤ M → 1 ≤ N → 0 < K →
      ∀ d : Ideal (𝓞 F), d ≠ ⊥ →
        1 ≤ (Ideal.absNorm d : ℝ) → (Ideal.absNorm d : ℝ) ≤ 2 * N →
      ∀ L : Finset (Ideal (𝓞 F)),
        L ⊆ DedekindZetaZeroFree.LargeSieve.Sieve.paperShell F ⊤ (N / (Ideal.absNorm d : ℝ)) →
      ∀ (lam : Ideal (𝓞 F) → ℂ)
        (θ : Ideal (𝓞 F) → Ideal (𝓞 F) → ℂ),
        (∀ u ∈ L, ∀ v ∈ L, ‖θ u v‖ ≤ 1) →
      ∀ (η : ∀ u v : Ideal (𝓞 F),
        DedekindZetaZeroFree.RayClassCharacter F (u * v)),
        (∀ u ∈ L, ∀ v ∈ L, θ u v ≠ 0 →
          ∀ e ∈ DedekindZetaZeroFree.LargeSieve.idealDivisors (q * d).radical,
            Summable (fun a : Ideal (𝓞 F) =>
              ‖term q K dotW (scale M e u v) (η u v) a‖)) ∧
        majorant q d W M K L lam θ η ≤
          (B * CW * (M * N) ^ 3 *
            Real.rpow ((4 * (Ideal.absNorm q : ℝ) * N ^ 2 /
              (M * (Ideal.absNorm d : ℝ))) / K) ((A : ℝ) - 1)) *
            (∑ u ∈ L, ‖lam u‖ ^ 2) ∧
        ‖blockTail q d W M K L lam θ η‖ ≤ majorant q d W M K L lam θ η := by
  obtain ⟨B0, hB0, htail⟩ := idealTail (F := F) A hA
  obtain ⟨C, hC1, -, hcount⟩ := DedekindZetaZeroFree.LargeSieve.exists_ideal_count_bound_finset F
  have hC : 0 ≤ C := by linarith
  have hq1 := absnorm_one q hq
  refine ⟨8 * B0 * C^2 * (Ideal.absNorm q : ℝ), by positivity, ?_⟩
  intro W δ CW hδ hδA hCW
  dsimp only
  intro hwsmall hwlarge M N K hM hN hK d hd hd1 hdN L hL lam θ hθ η
  let h := DedekindZetaZeroFree.LargeSieve.fieldTransform (DedekindZetaZeroFree.LargeSieve.principalDiscriminant F)
    (DedekindZetaZeroFree.LargeSieve.principalComplexPlaces F) (fun x => (W x : ℂ))
  let R := Real.rpow ((4 * (Ideal.absNorm q : ℝ) * N^2 /
    (M * (Ideal.absNorm d : ℝ))) / K) ((A : ℝ)-1)
  have hM0 : 0 < M := by linarith
  have hN0 : 0 < N := by linarith
  have hd0 : 0 < (Ideal.absNorm d : ℝ) := by linarith
  have hR : 0 ≤ R := Real.rpow_nonneg (by positivity) _
  have ht : ∀ u ∈ L, ∀ v ∈ L, ∀ e ∈ DedekindZetaZeroFree.LargeSieve.idealDivisors (q*d).radical,
      Summable (fun a => ‖term q K h (scale M e u v) (η u v) a‖) ∧
      (∑' a, ‖term q K h (scale M e u v) (η u v) a‖) ≤
        B0 * CW * Real.rpow (scale M e u v) (A : ℝ) * Real.rpow K (1-(A : ℝ)) := by
    intro u hu v hv e he
    have hx := (pair_scale_bounds q d e u v hq hd M N hM hN he (hL hu) (hL hv)).2.2.1
    exact htail q hq h δ CW hδ hδA hCW hwsmall hwlarge _ K hx hK _ (η u v)
  have hs : ∀ u ∈ L, ∀ v ∈ L, θ u v ≠ 0 →
      ∀ e ∈ DedekindZetaZeroFree.LargeSieve.idealDivisors (q*d).radical,
      Summable (fun a => ‖term q K h (scale M e u v) (η u v) a‖) := by
    intro u hu v hv _ e he
    exact (ht u hu v hv e he).1
  refine ⟨hs, ?_, block_bound q d W M K L lam θ η hs⟩
  have ha : 1 ≤ (A : ℝ) := by exact_mod_cast (by omega : 1 ≤ A)
  have hdcard : ((DedekindZetaZeroFree.LargeSieve.idealDivisors (q*d).radical).card : ℝ) ≤
      2 * C * (Ideal.absNorm q : ℝ) * N := by
    have hb := hcount ((Ideal.absNorm q : ℝ)*(Ideal.absNorm d : ℝ))
      (by nlinarith) (DedekindZetaZeroFree.LargeSieve.idealDivisors (q*d).radical)
      (fun e he => divisor_bound q d hq hd e he)
    nlinarith [mul_le_mul_of_nonneg_left hdN (mul_nonneg hC (by positivity : 0 ≤ (Ideal.absNorm q : ℝ)))]
  have hLcard : (L.card : ℝ) ≤ 2 * C * N := by
    apply (hcount (2*N) (by linarith) L ?_).trans_eq (by ring)
    intro u hu
    have hub := ((DedekindZetaZeroFree.LargeSieve.Sieve.mem_paperShell F ⊤ _ u).mp (hL hu)).2.2.2
    apply hub.trans
    have : N / (Ideal.absNorm d : ℝ) ≤ N := div_le_self hN0.le hd1
    linarith
  have hdtotal : ∀ u ∈ L, ∀ v ∈ L,
      (∑ e ∈ DedekindZetaZeroFree.LargeSieve.idealDivisors (q*d).radical,
        ‖(UniqueFactorizationMonoid.moebius e : ℂ) * (η u v) e *
          ((M : ℂ) / ((Ideal.absNorm e : ℂ) *
            (Real.sqrt (Ideal.absNorm (u*v) : ℝ) : ℂ)))‖ *
          ∑' a, ‖term q K h (scale M e u v) (η u v) a‖) ≤
      (2*C*(Ideal.absNorm q : ℝ)*N) * (B0*CW*(2*N)*R) := by
    intro u hu v hv
    calc
      _ ≤ ∑ _e ∈ DedekindZetaZeroFree.LargeSieve.idealDivisors (q*d).radical, B0*CW*(2*N)*R := by
        apply Finset.sum_le_sum
        intro e he
        exact one_divisor_bound q d e u v hq hd M N K B0 CW hM hN hK hB0 hCW
          A ha he (hL hu) (hL hv) (η u v) _ (ht u hu v hv e he).2
      _ = ((DedekindZetaZeroFree.LargeSieve.idealDivisors (q*d).radical).card : ℝ) * (B0*CW*(2*N)*R) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hdcard (by positivity)
  have hmask : ∀ u ∈ L, ∀ v ∈ L,
      ‖θ u v * lam u * star (lam v)‖ ≤ ‖lam u‖ * ‖lam v‖ := by
    intro u hu v hv
    simp only [norm_mul, norm_star]
    nlinarith [hθ u hu v hv, norm_nonneg (θ u v), norm_nonneg (lam u), norm_nonneg (lam v),
      mul_nonneg (norm_nonneg (lam u)) (norm_nonneg (lam v))]
  have hcs : (∑ u ∈ L, ‖lam u‖)^2 ≤ (L.card : ℝ) * ∑ u ∈ L, ‖lam u‖^2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq L (fun _ => (1 : ℝ)) (fun u => ‖lam u‖)
  have henergy : 0 ≤ ∑ u ∈ L, ‖lam u‖^2 := by positivity
  have hcoeff : 0 ≤ (2*C*(Ideal.absNorm q : ℝ)*N) * (B0*CW*(2*N)*R) := by positivity
  calc
    majorant q d W M K L lam θ η ≤
        ∑ u ∈ L, ∑ v ∈ L, (‖lam u‖*‖lam v‖) *
          ((2*C*(Ideal.absNorm q : ℝ)*N) * (B0*CW*(2*N)*R)) := by
      unfold majorant
      apply Finset.sum_le_sum
      intro u hu
      apply Finset.sum_le_sum
      intro v hv
      split_ifs with htθ
      · exact mul_le_mul (hmask u hu v hv) (hdtotal u hu v hv)
          (by positivity) (by positivity)
      · positivity
    _ = ((2*C*(Ideal.absNorm q : ℝ)*N) * (B0*CW*(2*N)*R)) *
        (∑ u ∈ L, ‖lam u‖)^2 := by
      simp only [← Finset.sum_mul, ← Finset.mul_sum]
      ring
    _ ≤ ((2*C*(Ideal.absNorm q : ℝ)*N) * (B0*CW*(2*N)*R)) *
        ((2*C*N) * ∑ u ∈ L, ‖lam u‖^2) := by
      apply mul_le_mul_of_nonneg_left _ hcoeff
      exact hcs.trans (mul_le_mul_of_nonneg_right hLcard henergy)
    _ ≤ _ := by
      have hnm : N^3 ≤ (M*N)^3 := by
        apply pow_le_pow_left₀ hN0.le
        nlinarith
      have hb : 0 ≤ (8*B0*C^2*(Ideal.absNorm q : ℝ))*CW*R *
          (∑ u ∈ L, ‖lam u‖^2) := by positivity
      dsimp only [R]
      convert mul_le_mul_of_nonneg_left hnm hb using 1 <;> ring

end DedekindZetaZeroFree.LargeSieve.Bilinear.TransformTail

end

end

section

noncomputable section
open scoped NumberField Classical ContDiff BigOperators

namespace DedekindZetaZeroFree.LargeSieve.Bilinear

variable {F : Type} [Field F] [NumberField F]

def primitiveDualScale (M : ℝ) (e u v : Ideal (𝓞 F)) : ℝ :=
  (Ideal.absNorm e : ℝ) * (Ideal.absNorm u : ℝ) *
    (Ideal.absNorm v : ℝ) / M

def reflectedKernelTailTerm (q : Ideal (𝓞 F)) (K : ℝ)
    (h : ℝ → ℂ) (X : ℝ) {f : Ideal (𝓞 F)}
    (η : DedekindZetaZeroFree.RayClassCharacter F f) (a : Ideal (𝓞 F)) : ℂ :=
  if a ≠ ⊥ ∧ K < sc q a then S4allTerm ⊤ h X η a else 0

def primitiveMobiusTransformTail (q d : Ideal (𝓞 F)) (W : ℝ → ℝ)
    (M K : ℝ) (u v : Ideal (𝓞 F))
    (η : DedekindZetaZeroFree.RayClassCharacter F (u * v)) : ℂ :=
  let dotW := DedekindZetaZeroFree.LargeSieve.fieldTransform (DedekindZetaZeroFree.LargeSieve.principalDiscriminant F)
    (DedekindZetaZeroFree.LargeSieve.principalComplexPlaces F) (fun x => (W x : ℂ))
  ∑ e ∈ DedekindZetaZeroFree.LargeSieve.idealDivisors (q * d).radical,
    (UniqueFactorizationMonoid.moebius e : ℂ) * η e *
      ((M : ℂ) / ((Ideal.absNorm e : ℂ) *
        (Real.sqrt (Ideal.absNorm (u * v) : ℝ) : ℂ))) *
      ∑' a : Ideal (𝓞 F),
        reflectedKernelTailTerm q K dotW (primitiveDualScale M e u v) η a

end DedekindZetaZeroFree.LargeSieve.Bilinear

end

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Moduli.IntegralIdealModulus
section








noncomputable section
open scoped NumberField Classical
open IsDedekindDomain

namespace DedekindZetaZeroFree.RayClassBridge

 theorem modulus_support_finite
    (F : Type) [Field F] [NumberField F] (𝔪 : Ideal (𝓞 F)) :
    (Function.support (fun v : HeightOneSpectrum (𝓞 F) =>
      Int.toNat (FractionalIdeal.count F v
        (𝔪 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F)))).Finite := by
  have hf := FractionalIdeal.finite_factors
    (𝔪 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F)
  rw [Filter.eventually_cofinite] at hf
  exact hf.subset (by intro v hv hz; exact hv (by simp [hz]))

private theorem toNat_count_coe_ne_zero_iff
    (F : Type) [Field F] [NumberField F]
    (J : Ideal (𝓞 F)) (hJ : J ≠ ⊥) (v : HeightOneSpectrum (𝓞 F)) :
    Int.toNat (FractionalIdeal.count F v
      (J : FractionalIdeal (nonZeroDivisors (𝓞 F)) F)) ≠ 0 ↔ J ≤ v.asIdeal := by
  rw [ne_eq, Int.toNat_eq_zero, not_le,
    FractionalIdeal.count_coe F v hJ, Int.natCast_pos,
    Nat.pos_iff_ne_zero, Associates.count_ne_zero_iff_dvd hJ v.irreducible, Ideal.dvd_iff_le]

def narrowIdealModulus
    (F : Type) [Field F] [NumberField F]
    (𝔪 : Ideal (𝓞 F)) (_h𝔪 : 𝔪 ≠ ⊥) : ClassFieldTheory.RayClassModulus F where
  finitePart := Finsupp.ofSupportFinite
    (fun v => Int.toNat (FractionalIdeal.count F v
      (𝔪 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F)))
    (modulus_support_finite F 𝔪)
  infinitePart := Finset.univ

def integralUnit
    (F : Type) [Field F] [NumberField F]
    (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) : ClassFieldTheory.NumberFieldFractionalIdealGroup F :=
  Units.mk0 (I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F)
    (FractionalIdeal.coeIdeal_ne_zero.mpr hI)

@[simp] theorem integralUnit_val
    (F : Type) [Field F] [NumberField F]
    (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) :
    (integralUnit F I hI : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) = I := rfl

@[simp] theorem narrowIdealModulus_finitePart
    (F : Type) [Field F] [NumberField F]
    (𝔪 : Ideal (𝓞 F)) (h𝔪 : 𝔪 ≠ ⊥) (v : HeightOneSpectrum (𝓞 F)) :
    (narrowIdealModulus F 𝔪 h𝔪).finitePart v =
      Int.toNat (FractionalIdeal.count F v
        (𝔪 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F)) := rfl

@[simp] theorem narrowIdealModulus_infinitePart
    (F : Type) [Field F] [NumberField F]
    (𝔪 : Ideal (𝓞 F)) (h𝔪 : 𝔪 ≠ ⊥) :
    (narrowIdealModulus F 𝔪 h𝔪).infinitePart = Finset.univ := rfl

theorem narrowIdealModulus_support
    (F : Type) [Field F] [NumberField F]
    (𝔪 : Ideal (𝓞 F)) (h𝔪 : 𝔪 ≠ ⊥) :
    (↑(narrowIdealModulus F 𝔪 h𝔪).finitePart.support : Set (HeightOneSpectrum (𝓞 F))) =
      {v | 𝔪 ≤ v.asIdeal} := by
  ext v
  rw [Finset.mem_coe, Finsupp.mem_support_iff, narrowIdealModulus_finitePart,
    Set.mem_setOf_eq]
  exact toNat_count_coe_ne_zero_iff F 𝔪 h𝔪 v

private theorem mem_finitePart_support_iff
    (F : Type) [Field F] [NumberField F]
    (𝔪 : Ideal (𝓞 F)) (h𝔪 : 𝔪 ≠ ⊥) (v : HeightOneSpectrum (𝓞 F)) :
    v ∈ (narrowIdealModulus F 𝔪 h𝔪).finitePart.support ↔ 𝔪 ≤ v.asIdeal := by
  rw [← Finset.mem_coe, narrowIdealModulus_support, Set.mem_setOf_eq]

@[simp] theorem narrowIdealModulus_top_finitePart
    (F : Type) [Field F] [NumberField F] (h : (⊤ : Ideal (𝓞 F)) ≠ ⊥) :
    (narrowIdealModulus F ⊤ h).finitePart = 0 := by
  ext v
  rw [narrowIdealModulus_finitePart, FractionalIdeal.coeIdeal_top, FractionalIdeal.count_one]
  rfl

theorem integralUnit_mem_primeTo_iff
    (F : Type) [Field F] [NumberField F]
    (𝔪 : Ideal (𝓞 F)) (h𝔪 : 𝔪 ≠ ⊥)
    (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) :
    integralUnit F I hI ∈ ClassFieldTheory.rayClassPrimeToIdeals
      (narrowIdealModulus F 𝔪 h𝔪) ↔ I ⊔ 𝔪 = ⊤ := by
  simp only [ClassFieldTheory.rayClassPrimeToIdeals, Subgroup.mem_mk, Set.mem_setOf_eq]
  constructor
  · intro h
    by_contra hne
    obtain ⟨p, hp, hle⟩ := Ideal.exists_le_maximal (I ⊔ 𝔪) hne
    have hne_bot : I ⊔ 𝔪 ≠ ⊥ := fun hb =>
      hI (le_bot_iff.mp (hb ▸ le_sup_left))
    have hpne : p ≠ ⊥ := fun hb => hne_bot (le_bot_iff.mp (hb ▸ hle))
    let v : HeightOneSpectrum (𝓞 F) := ⟨p, hp.isPrime, hpne⟩
    have h𝔪le : 𝔪 ≤ v.asIdeal := le_trans le_sup_right hle
    have hmem : v ∈ (narrowIdealModulus F 𝔪 h𝔪).finitePart.support :=
      (mem_finitePart_support_iff F 𝔪 h𝔪 v).mpr h𝔪le
    have hcount := h v hmem
    rw [integralUnit_val, FractionalIdeal.count_coe F v hI, Int.natCast_eq_zero] at hcount
    have hnd : ¬ (v.asIdeal ∣ I) := fun hd =>
      ((Associates.count_ne_zero_iff_dvd hI v.irreducible).mpr hd) hcount
    rw [Ideal.dvd_iff_le] at hnd
    exact hnd (le_trans le_sup_left hle)
  · intro hcop v hv
    rw [integralUnit_val]
    by_contra hc
    rw [FractionalIdeal.count_coe F v hI, Int.natCast_eq_zero] at hc
    have hdvd : v.asIdeal ∣ I := (Associates.count_ne_zero_iff_dvd hI v.irreducible).mp hc
    rw [Ideal.dvd_iff_le] at hdvd
    have hv' : 𝔪 ≤ v.asIdeal := (mem_finitePart_support_iff F 𝔪 h𝔪 v).mp hv
    exact Ideal.IsMaximal.ne_top inferInstance (top_le_iff.mp (hcop ▸ sup_le hdvd hv'))

def integralPrimeTo
    (F : Type) [Field F] [NumberField F]
    (𝔪 : Ideal (𝓞 F)) (h𝔪 : 𝔪 ≠ ⊥)
    (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) (hcop : I ⊔ 𝔪 = ⊤) :
    ClassFieldTheory.rayClassPrimeToIdeals (narrowIdealModulus F 𝔪 h𝔪) :=
  ⟨integralUnit F I hI, (integralUnit_mem_primeTo_iff F 𝔪 h𝔪 I hI).mpr hcop⟩

def integralRayClass
    (F : Type) [Field F] [NumberField F]
    (𝔪 : Ideal (𝓞 F)) (h𝔪 : 𝔪 ≠ ⊥)
    (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) (hcop : I ⊔ 𝔪 = ⊤) :
    ClassFieldTheory.RayClassGroup (narrowIdealModulus F 𝔪 h𝔪) :=
  QuotientGroup.mk (integralPrimeTo F 𝔪 h𝔪 I hI hcop)

@[simp] theorem integralUnit_top
    (F : Type) [Field F] [NumberField F] (h : (⊤ : Ideal (𝓞 F)) ≠ ⊥) :
    integralUnit F ⊤ h = 1 := by
  ext
  simp [integralUnit]

theorem integralUnit_mul
    (F : Type) [Field F] [NumberField F]
    (I J : Ideal (𝓞 F)) (hI : I ≠ ⊥) (hJ : J ≠ ⊥) (hIJ : I * J ≠ ⊥) :
    integralUnit F (I * J) hIJ = integralUnit F I hI * integralUnit F J hJ := by
  ext
  simp [integralUnit, FractionalIdeal.coeIdeal_mul]

@[simp] theorem integralPrimeTo_top
    (F : Type) [Field F] [NumberField F]
    (𝔪 : Ideal (𝓞 F)) (h𝔪 : 𝔪 ≠ ⊥)
    (h : (⊤ : Ideal (𝓞 F)) ≠ ⊥) (hcop : ⊤ ⊔ 𝔪 = ⊤) :
    integralPrimeTo F 𝔪 h𝔪 ⊤ h hcop = 1 := by
  ext
  simp [integralPrimeTo, integralUnit_top]

@[simp] theorem integralRayClass_top
    (F : Type) [Field F] [NumberField F]
    (𝔪 : Ideal (𝓞 F)) (h𝔪 : 𝔪 ≠ ⊥)
    (h : (⊤ : Ideal (𝓞 F)) ≠ ⊥) (hcop : ⊤ ⊔ 𝔪 = ⊤) :
    integralRayClass F 𝔪 h𝔪 ⊤ h hcop = 1 := by
  simp [integralRayClass, integralPrimeTo_top]

end DedekindZetaZeroFree.RayClassBridge

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Moduli.IntegralCongruence
section






noncomputable section
open scoped NumberField Classical
open IsDedekindDomain

namespace DedekindZetaZeroFree.RayClassBridge

private theorem local_maximal_pow_mem_iff
    (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (n : ℕ)
    (t : v.adicCompletionIntegers F) :
    t ∈ (IsLocalRing.maximalIdeal (v.adicCompletionIntegers F)) ^ n ↔
      Valued.v (t : v.adicCompletion F) ≤ WithZero.exp (-(n : ℤ)) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible
    (v.adicCompletionIntegers F)
  have hval : Valued.v (π : v.adicCompletion F) = WithZero.exp (-1 : ℤ) := by
    have hu := Valuation.isUniformizer_of_maximalIdeal_eq_span
      (Valued.v : Valuation (v.adicCompletion F) _) (hπ.maximalIdeal_eq)
    rw [hu.val, Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_surjective
      (v.valuedAdicCompletion_surjective F)]
    rfl
  have heq := (Valuation.valuationSubring.integers
    (Valued.v : Valuation (v.adicCompletion F) _)).maximalIdeal_pow_eq_setOfPred_le_v_algebraMap_pow hπ n
  change t ∈ ((IsLocalRing.maximalIdeal (v.adicCompletionIntegers F)) ^ n : Set _) ↔ _
  erw [heq]
  change Valued.v (t : v.adicCompletion F) ≤ Valued.v (π : v.adicCompletion F) ^ n ↔ _
  rw [hval, ← WithZero.exp_nsmul]
  simp

theorem integral_mem_rayLocalHigherUnitGroup_iff
    (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) (_hn : 0 < n)
    (α : 𝓞 F) (_hα : α ≠ 0) (x : Fˣ) (hx : (x : F) = (α : F)) :
    ClassFieldTheory.finitePlaceUnitEmbedding v x ∈
      ClassFieldTheory.rayLocalHigherUnitGroup v n ↔
      α - 1 ∈ v.asIdeal ^ n := by
  let t : v.adicCompletionIntegers F :=
    ⟨algebraMap (𝓞 F) (v.adicCompletion F) (α - 1),
      v.coe_mem_adicCompletionIntegers (α - 1)⟩
  have hcong : t ∈ (IsLocalRing.maximalIdeal (v.adicCompletionIntegers F)) ^ n ↔
      α - 1 ∈ v.asIdeal ^ n := by
    rw [local_maximal_pow_mem_iff]
    change Valued.v (algebraMap (𝓞 F) (v.adicCompletion F) (α - 1)) ≤ _ ↔ _
    erw [v.valuedAdicCompletion_eq_valuation (α - 1)]
    rw [v.valuation_of_algebraMap, v.intValuation_le_pow_iff_mem]
  have hxlocal :
      (ClassFieldTheory.finitePlaceUnitEmbedding v x : v.adicCompletion F) =
        algebraMap (𝓞 F) (v.adicCompletion F) α := by
    change algebraMap F (v.adicCompletion F) (x : F) = _
    rw [hx, ← IsScalarTower.algebraMap_apply (𝓞 F) F (v.adicCompletion F)]
  rw [ClassFieldTheory.mem_rayLocalHigherUnitGroup_iff_exists_one_add v n _hn]
  constructor
  · rintro ⟨s, hs, he⟩
    have hst : s = t := by
      apply Subtype.ext
      change (s : v.adicCompletion F) = algebraMap (𝓞 F) (v.adicCompletion F) (α - 1)
      rw [map_sub, map_one]
      rw [hxlocal] at he
      change algebraMap (𝓞 F) (v.adicCompletion F) α = 1 + (s : v.adicCompletion F) at he
      rw [he]
      ring
    exact hcong.mp (hst ▸ hs)
  · intro h
    refine ⟨t, hcong.mpr h, ?_⟩
    rw [hxlocal]
    change algebraMap (𝓞 F) (v.adicCompletion F) α =
      1 + algebraMap (𝓞 F) (v.adicCompletion F) (α - 1)
    simp only [map_sub, map_one]
    ring

theorem integral_finite_ray_congruent_iff
    (F : Type) [Field F] [NumberField F]
    (𝔪 : Ideal (𝓞 F)) (h𝔪 : 𝔪 ≠ ⊥)
    (α : 𝓞 F) (hα : α ≠ 0) (x : Fˣ) (hx : (x : F) = (α : F)) :
    (∀ v, v ∈ (narrowIdealModulus F 𝔪 h𝔪).finitePart.support →
      ClassFieldTheory.finitePlaceUnitEmbedding v x ∈
        ClassFieldTheory.rayLocalHigherUnitGroup v
          ((narrowIdealModulus F 𝔪 h𝔪).finitePart v)) ↔
      α - 1 ∈ 𝔪 := by
  have hexp (v : HeightOneSpectrum (𝓞 F)) :
      (narrowIdealModulus F 𝔪 h𝔪).finitePart v =
        (Associates.mk v.asIdeal).count (Associates.mk 𝔪).factors := by
    simp only [narrowIdealModulus_finitePart,
      FractionalIdeal.count_coe F v h𝔪, Int.toNat_natCast]
  have hideal :
      (⨅ v : HeightOneSpectrum (𝓞 F),
        v.asIdeal ^ (narrowIdealModulus F 𝔪 h𝔪).finitePart v) = 𝔪 := by
    simp only [hexp]
    exact Ideal.iInf_maxPowDividing_eq h𝔪
  change _ ↔ α - 1 ∈ 𝔪
  conv_rhs => rw [← hideal]
  rw [Submodule.mem_iInf]
  constructor
  · intro h v
    by_cases hv : v ∈ (narrowIdealModulus F 𝔪 h𝔪).finitePart.support
    · exact (integral_mem_rayLocalHigherUnitGroup_iff F v _
        (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)) α hα x hx).mp (h v hv)
    · have hz := Finsupp.notMem_support_iff.mp hv
      simp only [hz, pow_zero, Ideal.one_eq_top, Submodule.mem_top]
  · intro h v hv
    exact (integral_mem_rayLocalHigherUnitGroup_iff F v _
      (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)) α hα x hx).mpr (h v)

theorem integral_infinite_ray_positive_iff
    (F : Type) [Field F] [NumberField F]
    (𝔪 : Ideal (𝓞 F)) (h𝔪 : 𝔪 ≠ ⊥)
    (α : 𝓞 F) (x : Fˣ) (hx : (x : F) = (α : F)) :
    (∀ v, v ∈ (narrowIdealModulus F 𝔪 h𝔪).infinitePart →
      0 < v.1.embedding_of_isReal v.2 (x : F)) ↔
      ∀ φ : F →+* ℝ, 0 < φ (α : F) := by
  constructor
  · intro h φ
    let ψ : F →+* ℂ := Complex.ofRealHom.comp φ
    have hψ : NumberField.ComplexEmbedding.IsReal ψ := by
      rw [NumberField.ComplexEmbedding.isReal_iff]
      ext a
      simp [ψ, NumberField.ComplexEmbedding.conjugate]
    let v : {v : NumberField.InfinitePlace F // v.IsReal} :=
      ⟨NumberField.InfinitePlace.mk ψ, ⟨ψ, hψ, rfl⟩⟩
    have he : v.1.embedding_of_isReal v.2 = φ := by
      ext a
      apply Complex.ofReal_injective
      rw [NumberField.InfinitePlace.embedding_of_isReal_apply]
      exact congrArg (fun f : F →+* ℂ => f a)
        (NumberField.InfinitePlace.embedding_mk_eq_of_isReal hψ)
    simpa [narrowIdealModulus_infinitePart, he, hx] using h v (by simp)
  · intro h v hv
    simpa only [hx] using h (v.1.embedding_of_isReal v.2)

theorem isRayCongruent_iff_integral
    (F : Type) [Field F] [NumberField F]
    (𝔪 : Ideal (𝓞 F)) (h𝔪 : 𝔪 ≠ ⊥)
    (α : 𝓞 F) (hα : α ≠ 0) (x : Fˣ) (hx : (x : F) = (α : F)) :
    ClassFieldTheory.IsRayCongruent (narrowIdealModulus F 𝔪 h𝔪) x ↔
      α - 1 ∈ 𝔪 ∧ (∀ φ : F →+* ℝ, 0 < φ (α : F)) := by
  exact and_congr (integral_finite_ray_congruent_iff F 𝔪 h𝔪 α hα x hx)
    (integral_infinite_ray_positive_iff F 𝔪 h𝔪 α x hx)

theorem span_add_modulus_eq_top_of_sub_one_mem
    (F : Type) [Field F] [NumberField F]
    (𝔪 : Ideal (𝓞 F)) (α : 𝓞 F) (hα : α - 1 ∈ 𝔪) :
    Ideal.span {α} ⊔ 𝔪 = ⊤ := by
  apply (Ideal.eq_top_iff_one _).mpr
  have ha : α ∈ Ideal.span {α} ⊔ 𝔪 :=
    Ideal.mem_sup_left (Ideal.subset_span (Set.mem_singleton α))
  have hb : α - 1 ∈ Ideal.span {α} ⊔ 𝔪 := Ideal.mem_sup_right hα
  simpa only [sub_sub_cancel] using (Ideal.span {α} ⊔ 𝔪).sub_mem ha hb

end DedekindZetaZeroFree.RayClassBridge

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.PrimeToFractionalIdeals.IntegralRatios
section






noncomputable section
open scoped NumberField Classical
open IsDedekindDomain

namespace DedekindZetaZeroFree.RayClassBridge.RayFractional

variable (F : Type) [Field F] [NumberField F]
variable (𝔪 : Ideal (𝓞 F)) (h𝔪 : 𝔪 ≠ ⊥)

private lemma count_finset_prod_prime
    (s : Finset (HeightOneSpectrum (𝓞 F))) (n : HeightOneSpectrum (𝓞 F) → ℕ)
    (v : HeightOneSpectrum (𝓞 F)) :
    FractionalIdeal.count F v
      ((∏ w ∈ s, w.asIdeal ^ n w : Ideal (𝓞 F)) :
        FractionalIdeal (nonZeroDivisors (𝓞 F)) F) =
      if v ∈ s then (n v : ℤ) else 0 := by
  classical
  have hcoe :
      ((∏ w ∈ s, w.asIdeal ^ n w : Ideal (𝓞 F)) :
        FractionalIdeal (nonZeroDivisors (𝓞 F)) F) =
        ∏ w ∈ s, (w.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) ^ n w := by
    rw [show ((∏ w ∈ s, w.asIdeal ^ n w : Ideal (𝓞 F)) :
        FractionalIdeal (nonZeroDivisors (𝓞 F)) F) =
        FractionalIdeal.coeIdealHom (nonZeroDivisors (𝓞 F)) F
          (∏ w ∈ s, w.asIdeal ^ n w) from rfl]
    rw [map_prod]
    exact Finset.prod_congr rfl fun w _ => map_pow _ _ _
  rw [hcoe]
  rw [show FractionalIdeal.count F v
        (∏ w ∈ s, (w.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) ^ n w) =
      ∑ w ∈ s,
        FractionalIdeal.count F v ((w.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) ^ n w)
      from FractionalIdeal.count_prod F v s _
        (fun w _ => pow_ne_zero _
          (FractionalIdeal.coeIdeal_ne_zero.mpr w.ne_bot))]
  simp only [FractionalIdeal.count_pow, FractionalIdeal.count_maximal, mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_ite_eq']

private lemma sup_mul_coprime (I J : Ideal (𝓞 F))
    (hI : I ⊔ 𝔪 = ⊤) (hJ : J ⊔ 𝔪 = ⊤) : (I * J) ⊔ 𝔪 = ⊤ := by
  rw [eq_top_iff]
  calc (⊤ : Ideal (𝓞 F)) = (I ⊔ 𝔪) * (J ⊔ 𝔪) := by rw [hI, hJ]; simp
    _ = (I * J ⊔ I * 𝔪) ⊔ (𝔪 * J ⊔ 𝔪 * 𝔪) := by
        rw [Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup]
    _ ≤ I * J ⊔ 𝔪 := by
        refine sup_le (sup_le le_sup_left ?_) (sup_le ?_ ?_)
        · exact le_trans Ideal.mul_le_right le_sup_right
        · exact le_trans Ideal.mul_le_left le_sup_right
        · exact le_trans Ideal.mul_le_left le_sup_right

private lemma sup_pow_coprime (I : Ideal (𝓞 F)) (n : ℕ) (h : I ⊔ 𝔪 = ⊤) :
    (I ^ n) ⊔ 𝔪 = ⊤ := by
  induction n with
  | zero => simp [Ideal.one_eq_top]
  | succ n ih => rw [pow_succ]; exact sup_mul_coprime F 𝔪 _ _ ih h

private lemma sup_finset_prod_coprime (s : Finset (HeightOneSpectrum (𝓞 F)))
    (n : HeightOneSpectrum (𝓞 F) → ℕ)
    (h : ∀ v ∈ s, v.asIdeal ⊔ 𝔪 = ⊤) :
    (∏ v ∈ s, v.asIdeal ^ n v) ⊔ 𝔪 = ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Ideal.one_eq_top]
  | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact sup_mul_coprime F 𝔪 _ _
        (sup_pow_coprime F 𝔪 _ _ (h a (Finset.mem_insert_self a s)))
        (ih fun v hv => h v (Finset.mem_insert_of_mem hv))

private lemma coprime_of_mem_subgroup
    (x : ClassFieldTheory.NumberFieldFractionalIdealGroup F)
    (hx : x ∈ ClassFieldTheory.rayClassPrimeToIdeals (narrowIdealModulus F 𝔪 h𝔪))
    (v : HeightOneSpectrum (𝓞 F))
    (hv : FractionalIdeal.count F v
      (x : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) ≠ 0) :
    v.asIdeal ⊔ 𝔪 = ⊤ := by
  classical
  have h𝔪0 : 𝔪 ≠ 0 := by rw [Ideal.zero_eq_bot]; exact h𝔪
  have hnotmem : v ∉ (narrowIdealModulus F 𝔪 h𝔪).finitePart.support := fun hmem => hv (hx v hmem)
  have hzero : (narrowIdealModulus F 𝔪 h𝔪).finitePart v = 0 :=
    Finsupp.notMem_support_iff.mp hnotmem
  rw [narrowIdealModulus_finitePart] at hzero
  have hcount : FractionalIdeal.count F v (𝔪 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) = 0 :=
    le_antisymm (Int.toNat_eq_zero.mp hzero)
      (FractionalIdeal.count_coe_nonneg F v 𝔪)
  have hndvd : ¬ v.asIdeal ∣ 𝔪 := by
    rw [← Associates.count_ne_zero_iff_dvd h𝔪0 v.irreducible]
    intro h
    have hz : ((Associates.mk v.asIdeal).count (Associates.mk 𝔪).factors : ℤ) = 0 := by
      rw [← FractionalIdeal.count_coe F v h𝔪0]
      exact hcount
    exact h (by exact_mod_cast hz)
  have hnotle : ¬ 𝔪 ≤ v.asIdeal := fun h => hndvd (Ideal.dvd_iff_le.mpr h)
  by_contra hne
  have hmax : v.asIdeal.IsMaximal := v.isPrime.isMaximal v.ne_bot
  have heq : v.asIdeal = v.asIdeal ⊔ 𝔪 := hmax.eq_of_le hne le_sup_left
  exact hnotle (heq.symm ▸ le_sup_right)

theorem exists_integralUnit_ratio
    (x : ClassFieldTheory.NumberFieldFractionalIdealGroup F)
    (hx : x ∈ ClassFieldTheory.rayClassPrimeToIdeals (narrowIdealModulus F 𝔪 h𝔪)) :
    ∃ (A B : Ideal (𝓞 F)) (hA : A ≠ ⊥) (hB : B ≠ ⊥)
      (hcA : A ⊔ 𝔪 = ⊤) (hcB : B ⊔ 𝔪 = ⊤),
      x = integralUnit F A hA * (integralUnit F B hB)⁻¹ := by
  classical
  let e := ClassFieldTheory.NumberFieldFractionalIdealGroup.countVector x
  let P : Finset (HeightOneSpectrum (𝓞 F)) := e.support.filter (fun v => 0 < e v)
  let N : Finset (HeightOneSpectrum (𝓞 F)) := e.support.filter (fun v => e v < 0)
  let A : Ideal (𝓞 F) := ∏ v ∈ P, v.asIdeal ^ (e v).toNat
  let B : Ideal (𝓞 F) := ∏ v ∈ N, v.asIdeal ^ (-(e v)).toNat
  have hmemP : ∀ v, v ∈ P ↔ 0 < e v := by
    intro v
    rw [Finset.mem_filter, Finsupp.mem_support_iff]
    exact ⟨fun h => h.2, fun h => ⟨ne_of_gt h, h⟩⟩
  have hmemN : ∀ v, v ∈ N ↔ e v < 0 := by
    intro v
    rw [Finset.mem_filter, Finsupp.mem_support_iff]
    exact ⟨fun h => h.2, fun h => ⟨ne_of_lt h, h⟩⟩
  have hcountA : ∀ v, FractionalIdeal.count F v
      (A : FractionalIdeal (nonZeroDivisors (𝓞 F)) F)
      = if v ∈ P then ((e v).toNat : ℤ) else 0 := by
    intro v
    exact count_finset_prod_prime F P (fun w => (e w).toNat) v
  have hcountB : ∀ v, FractionalIdeal.count F v
      (B : FractionalIdeal (nonZeroDivisors (𝓞 F)) F)
      = if v ∈ N then ((-(e v)).toNat : ℤ) else 0 := by
    intro v
    exact count_finset_prod_prime F N (fun w => (-(e w)).toNat) v
  have hA : A ≠ ⊥ := by
    by_cases hP : P = ∅
    · have hAeq : A = ⊤ := by
        change (∏ v ∈ P, v.asIdeal ^ (e v).toNat) = ⊤
        rw [hP]
        simp [Ideal.one_eq_top]
      rw [hAeq]
      exact top_ne_bot
    · obtain ⟨v, hvP⟩ := Finset.nonempty_iff_ne_empty.mpr hP
      intro hbot
      have hc := hcountA v
      rw [hbot, FractionalIdeal.coeIdeal_bot, FractionalIdeal.count_zero, if_pos hvP] at hc
      have hpos : 0 < e v := (hmemP v).mp hvP
      have hcast : ((e v).toNat : ℤ) = e v := Int.toNat_of_nonneg (le_of_lt hpos)
      exact (by rw [hcast]; omega : ((e v).toNat : ℤ) ≠ 0) hc.symm
  have hB : B ≠ ⊥ := by
    by_cases hN : N = ∅
    · have hBeq : B = ⊤ := by
        change (∏ v ∈ N, v.asIdeal ^ (-(e v)).toNat) = ⊤
        rw [hN]
        simp [Ideal.one_eq_top]
      rw [hBeq]
      exact top_ne_bot
    · obtain ⟨v, hvN⟩ := Finset.nonempty_iff_ne_empty.mpr hN
      intro hbot
      have hc := hcountB v
      rw [hbot, FractionalIdeal.coeIdeal_bot, FractionalIdeal.count_zero, if_pos hvN] at hc
      have hpos : 0 < -(e v) := neg_pos.mpr ((hmemN v).mp hvN)
      have hcast : ((-(e v)).toNat : ℤ) = -(e v) := Int.toNat_of_nonneg (le_of_lt hpos)
      exact (by rw [hcast]; omega : ((-(e v)).toNat : ℤ) ≠ 0) hc.symm
  have hcA : A ⊔ 𝔪 = ⊤ := by
    refine sup_finset_prod_coprime F 𝔪 P (fun v => (e v).toNat) fun v hvP => ?_
    refine coprime_of_mem_subgroup F 𝔪 h𝔪 x hx v ?_
    rw [← ClassFieldTheory.NumberFieldFractionalIdealGroup.countVector_apply x v]
    exact ne_of_gt ((hmemP v).mp hvP)
  have hcB : B ⊔ 𝔪 = ⊤ := by
    refine sup_finset_prod_coprime F 𝔪 N (fun v => (-(e v)).toNat) fun v hvN => ?_
    refine coprime_of_mem_subgroup F 𝔪 h𝔪 x hx v ?_
    rw [← ClassFieldTheory.NumberFieldFractionalIdealGroup.countVector_apply x v]
    exact ne_of_lt ((hmemN v).mp hvN)
  refine ⟨A, B, hA, hB, hcA, hcB, ?_⟩
  apply ClassFieldTheory.NumberFieldFractionalIdealGroup.ext_count
  intro v
  have hR : FractionalIdeal.count F v
      ((integralUnit F A hA * (integralUnit F B hB)⁻¹ :
        ClassFieldTheory.NumberFieldFractionalIdealGroup F) :
        FractionalIdeal (nonZeroDivisors (𝓞 F)) F)
      = FractionalIdeal.count F v (A : FractionalIdeal (nonZeroDivisors (𝓞 F)) F)
        - FractionalIdeal.count F v (B : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) := by
    rw [Units.val_mul, Units.val_inv_eq_inv_val, integralUnit_val, integralUnit_val,
      FractionalIdeal.count_mul, FractionalIdeal.count_inv]
    · ring
    · exact FractionalIdeal.coeIdeal_ne_zero.mpr hA
    · exact inv_ne_zero (FractionalIdeal.coeIdeal_ne_zero.mpr hB)
  rw [hR, hcountA v, hcountB v,
    ← ClassFieldTheory.NumberFieldFractionalIdealGroup.countVector_apply x v]
  by_cases hpos : 0 < e v
  · rw [if_pos ((hmemP v).mpr hpos), if_neg (fun h => absurd ((hmemN v).mp h) (by omega)),
      Int.toNat_of_nonneg (le_of_lt hpos)]
    ring
  · by_cases hneg : e v < 0
    · rw [if_neg (fun h => absurd ((hmemP v).mp h) hpos), if_pos ((hmemN v).mpr hneg),
        Int.toNat_of_nonneg (neg_nonneg.mpr (le_of_lt hneg))]
      ring
    · have hz : e v = 0 := by omega
      rw [hz, if_neg (fun h => absurd ((hmemP v).mp h) (by omega)),
        if_neg (fun h => absurd ((hmemN v).mp h) (by omega))]
      ring

theorem exists_integralPrimeTo_ratio
    (x : ClassFieldTheory.rayClassPrimeToIdeals (narrowIdealModulus F 𝔪 h𝔪)) :
    ∃ (A B : Ideal (𝓞 F)) (hA : A ≠ ⊥) (hB : B ≠ ⊥)
      (hcA : A ⊔ 𝔪 = ⊤) (hcB : B ⊔ 𝔪 = ⊤),
      x = integralPrimeTo F 𝔪 h𝔪 A hA hcA * (integralPrimeTo F 𝔪 h𝔪 B hB hcB)⁻¹ := by
  obtain ⟨A, B, hA, hB, hcA, hcB, hx⟩ :=
    exists_integralUnit_ratio F 𝔪 h𝔪 (x : ClassFieldTheory.NumberFieldFractionalIdealGroup F) x.2
  refine ⟨A, B, hA, hB, hcA, hcB, ?_⟩
  apply Subtype.ext
  change (x : ClassFieldTheory.NumberFieldFractionalIdealGroup F) =
    integralUnit F A hA * (integralUnit F B hB)⁻¹
  exact hx

theorem monoidHom_ext_of_integralPrimeTo {M : Type*} [Group M]
    (χ ψ : ClassFieldTheory.rayClassPrimeToIdeals (narrowIdealModulus F 𝔪 h𝔪) →* M)
    (h : ∀ (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) (hcop : I ⊔ 𝔪 = ⊤),
      χ (integralPrimeTo F 𝔪 h𝔪 I hI hcop) = ψ (integralPrimeTo F 𝔪 h𝔪 I hI hcop)) :
    χ = ψ := by
  apply MonoidHom.ext
  intro x
  obtain ⟨A, B, hA, hB, hcA, hcB, hx⟩ := exists_integralPrimeTo_ratio F 𝔪 h𝔪 x
  rw [hx, map_mul, map_inv, map_mul, map_inv, h A hA hcA, h B hB hcB]

theorem eq_of_integral_values
    (χ ψ : ClassFieldTheory.rayClassPrimeToIdeals (narrowIdealModulus F 𝔪 h𝔪) →* ℂˣ)
    (h : ∀ (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) (hcop : I ⊔ 𝔪 = ⊤),
      (χ (integralPrimeTo F 𝔪 h𝔪 I hI hcop) : ℂ) =
        (ψ (integralPrimeTo F 𝔪 h𝔪 I hI hcop) : ℂ)) :
    χ = ψ :=
  monoidHom_ext_of_integralPrimeTo F 𝔪 h𝔪 χ ψ fun I hI hcop => Units.ext (h I hI hcop)

end DedekindZetaZeroFree.RayClassBridge.RayFractional

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Characters.FractionalIdealQuotientCharacters
section






noncomputable section
open scoped NumberField Classical

namespace DedekindZetaZeroFree.RayClassBridge

@[simp] theorem rayClassCharacter_bot
    (F : Type) [Field F] [NumberField F]
    (𝔪 : Ideal (𝓞 F)) (η : RayClassCharacter F 𝔪) : η ⊥ = 0 := by
  exact (η.eq_zero_iff' ⊥).mpr (Or.inl rfl)

theorem rayClassCharacter_ne_zero_iff
    (F : Type) [Field F] [NumberField F]
    (𝔪 : Ideal (𝓞 F)) (η : RayClassCharacter F 𝔪) (I : Ideal (𝓞 F)) :
    η I ≠ 0 ↔ I ≠ ⊥ ∧ I ⊔ 𝔪 = ⊤ := by
  rw [Ne, η.eq_zero_iff' I]
  simp only [not_or, not_not]

section Construction

variable (F : Type) [Field F] [NumberField F]
variable (𝔪 : Ideal (𝓞 F))
variable (η : RayClassCharacter F 𝔪)

 def primeVal (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) : ℂ :=
  if v.asIdeal ⊔ 𝔪 = ⊤ then η v.asIdeal else 1

 lemma primeVal_ne_zero (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) :
    primeVal F 𝔪 η v ≠ 0 := by
  unfold primeVal
  split_ifs with h
  · rw [ne_eq, η.eq_zero_iff']
    push_neg
    exact ⟨v.ne_bot, h⟩
  · exact one_ne_zero

 def primeUnit (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) : ℂˣ :=
  Units.mk0 (primeVal F 𝔪 η v) (primeVal_ne_zero F 𝔪 η v)

private lemma primeUnit_val (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) :
    (primeUnit F 𝔪 η v : ℂ) = primeVal F 𝔪 η v := Units.val_mk0 _

private lemma primeVal_eq_eta (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    (h : v.asIdeal ⊔ 𝔪 = ⊤) : primeVal F 𝔪 η v = η v.asIdeal := by
  unfold primeVal
  rw [if_pos h]

 def freeChar :
    Multiplicative (IsDedekindDomain.HeightOneSpectrum (𝓞 F) →₀ ℤ) →* ℂˣ :=
  MonoidHom.mk' (fun e => e.toAdd.prod fun v n => primeUnit F 𝔪 η v ^ n) (by
    intro a b
    rw [toAdd_mul]
    exact Finsupp.prod_add_index' (fun v => zpow_zero _) (fun v m n => zpow_add _ m n))

 def totalChar : ClassFieldTheory.NumberFieldFractionalIdealGroup F →* ℂˣ :=
  (freeChar F 𝔪 η).comp
    (ClassFieldTheory.NumberFieldFractionalIdealGroup.factorizationEquiv (K := F)).symm.toMonoidHom

 def subgroupChar (h𝔪 : 𝔪 ≠ ⊥) :
    ClassFieldTheory.rayClassPrimeToIdeals (narrowIdealModulus F 𝔪 h𝔪) →* ℂˣ :=
  (totalChar F 𝔪 η).comp
    (ClassFieldTheory.rayClassPrimeToIdeals (narrowIdealModulus F 𝔪 h𝔪)).subtype

private lemma symm_factorization_toAdd
    (x : ClassFieldTheory.NumberFieldFractionalIdealGroup F) :
    ((ClassFieldTheory.NumberFieldFractionalIdealGroup.factorizationEquiv (K := F)).symm x).toAdd =
      ClassFieldTheory.NumberFieldFractionalIdealGroup.countVector x := by
  have h1 : ClassFieldTheory.NumberFieldFractionalIdealGroup.factorization
      (Multiplicative.ofAdd
        (ClassFieldTheory.NumberFieldFractionalIdealGroup.countVector x)) = x := by
    apply ClassFieldTheory.NumberFieldFractionalIdealGroup.ext_count
    intro v
    rw [ClassFieldTheory.NumberFieldFractionalIdealGroup.count_factorization]
    exact ClassFieldTheory.NumberFieldFractionalIdealGroup.countVector_apply x v
  have h2 : (ClassFieldTheory.NumberFieldFractionalIdealGroup.factorizationEquiv (K := F)).symm x =
      Multiplicative.ofAdd
        (ClassFieldTheory.NumberFieldFractionalIdealGroup.countVector x) := by
    apply (ClassFieldTheory.NumberFieldFractionalIdealGroup.factorizationEquiv (K := F)).injective
    rw [MulEquiv.apply_symm_apply]
    exact h1.symm
  rw [h2]
  rfl

private lemma freeChar_apply (e : IsDedekindDomain.HeightOneSpectrum (𝓞 F) →₀ ℤ) :
    ((e.prod fun v n => primeUnit F 𝔪 η v ^ n : ℂˣ) : ℂ) =
      ∏ᶠ v, primeVal F 𝔪 η v ^ (e v) := by
  have hcoe : ((e.prod fun v n => primeUnit F 𝔪 η v ^ n : ℂˣ) : ℂ) =
      ∏ v ∈ e.support, primeVal F 𝔪 η v ^ (e v) := by
    rw [Finsupp.prod]
    rw [show ((∏ v ∈ e.support, primeUnit F 𝔪 η v ^ e v : ℂˣ) : ℂ) =
        ∏ v ∈ e.support, ((primeUnit F 𝔪 η v ^ e v : ℂˣ) : ℂ) from
      map_prod (Units.coeHom ℂ) _ _]
    exact Finset.prod_congr rfl fun v _ => by
      rw [Units.val_zpow_eq_zpow_val, primeUnit_val]
  rw [hcoe]
  rw [← finprod_eq_prod_of_mulSupport_subset (fun v => primeVal F 𝔪 η v ^ (e v))
    (s := e.support) ?_]
  · intro v hv
    rw [Function.mem_mulSupport] at hv
    by_contra hmem
    exact hv (by rw [Finsupp.notMem_support_iff.mp hmem, zpow_zero])

private lemma totalChar_apply (x : ClassFieldTheory.NumberFieldFractionalIdealGroup F) :
    (totalChar F 𝔪 η x : ℂ) =
      ∏ᶠ v, primeVal F 𝔪 η v
        ^ (ClassFieldTheory.NumberFieldFractionalIdealGroup.countVector x v) := by
  have h1 : totalChar F 𝔪 η x =
      freeChar F 𝔪 η
        ((ClassFieldTheory.NumberFieldFractionalIdealGroup.factorizationEquiv (K := F)).symm x) :=
    rfl
  rw [h1]
  have h2 : freeChar F 𝔪 η
      ((ClassFieldTheory.NumberFieldFractionalIdealGroup.factorizationEquiv (K := F)).symm x) =
      ((ClassFieldTheory.NumberFieldFractionalIdealGroup.factorizationEquiv (K := F)).symm
        x).toAdd.prod (fun v n => primeUnit F 𝔪 η v ^ n) := rfl
  rw [h2, symm_factorization_toAdd F x]
  exact freeChar_apply F 𝔪 η
    (ClassFieldTheory.NumberFieldFractionalIdealGroup.countVector x)

private lemma eta_top : η (⊤ : Ideal (𝓞 F)) = 1 := η.map_top'

private lemma eta_pow (J : Ideal (𝓞 F)) (n : ℕ) : η (J ^ n) = η J ^ n := by
  induction n with
  | zero => simp [Ideal.one_eq_top, eta_top F 𝔪 η]
  | succ n ih =>
      rw [pow_succ, show η (J ^ n * J) = η (J ^ n) * η J from η.map_mul' _ _, ih,
        pow_succ]

private lemma eta_prod_finset (s : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 F) → Ideal (𝓞 F)) :
    η (∏ v ∈ s, f v) = ∏ v ∈ s, η (f v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Ideal.one_eq_top, eta_top F 𝔪 η]
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha,
        show η (f a * ∏ v ∈ s, f v) = η (f a) * η (∏ v ∈ s, f v) from η.map_mul' _ _, ih]

private lemma eta_map_finprod (f : IsDedekindDomain.HeightOneSpectrum (𝓞 F) → Ideal (𝓞 F))
    (hf : Function.HasFiniteMulSupport f) :
    η (∏ᶠ v, f v) = ∏ᶠ v, η (f v) := by
  classical
  have hfF : (Function.mulSupport f).Finite := hf
  have hsub : Function.mulSupport (fun v => η (f v)) ⊆ hfF.toFinset := by
    intro v hv
    rw [Function.mem_mulSupport] at hv
    refine (Set.Finite.mem_toFinset hfF).mpr ?_
    rw [Function.mem_mulSupport]
    intro hfv
    exact hv (by rw [hfv, Ideal.one_eq_top, eta_top F 𝔪 η])
  rw [finprod_eq_prod f hfF,
    finprod_eq_prod_of_mulSupport_subset (fun v => η (f v)) (s := hfF.toFinset) hsub]
  exact eta_prod_finset F 𝔪 η hfF.toFinset f

private lemma eta_eq_finprod_count (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) :
    η I = ∏ᶠ v, (η v.asIdeal : ℂ)
      ^ (FractionalIdeal.count F v (I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F)) := by
  have hI0 : I ≠ 0 := by rw [Ideal.zero_eq_bot]; exact hI
  conv_lhs => rw [← Ideal.finprod_heightOneSpectrum_factorization hI0]
  rw [eta_map_finprod F 𝔪 η (fun v => v.maxPowDividing I) (Ideal.hasFiniteMulSupport hI0)]
  refine finprod_congr fun v => ?_
  rw [IsDedekindDomain.HeightOneSpectrum.maxPowDividing]
  rw [show η (v.asIdeal ^ (Associates.mk v.asIdeal).count (Associates.mk I).factors) =
    η v.asIdeal ^ (Associates.mk v.asIdeal).count (Associates.mk I).factors from
      eta_pow F 𝔪 η v.asIdeal _]
  rw [← zpow_natCast, ← FractionalIdeal.count_coe F v hI0]

private lemma coprime_of_count_ne_zero (I : Ideal (𝓞 F)) (hI : I ≠ ⊥)
    (hcop : I ⊔ 𝔪 = ⊤) (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    (hv : FractionalIdeal.count F v (I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) ≠ 0) :
    v.asIdeal ⊔ 𝔪 = ⊤ := by
  classical
  have hI0 : I ≠ 0 := by rw [Ideal.zero_eq_bot]; exact hI
  by_contra hne
  have hdv : v.asIdeal ∣ I := by
    rw [← Associates.count_ne_zero_iff_dvd hI0 v.irreducible]
    intro h
    have hz : ((Associates.mk v.asIdeal).count (Associates.mk I).factors : ℤ) = 0 := by simp [h]
    rw [← FractionalIdeal.count_coe F v hI0] at hz
    exact hv hz
  have hle : I ≤ v.asIdeal := (Ideal.dvd_iff_le.mp hdv)
  have hmax : v.asIdeal.IsMaximal := v.isPrime.isMaximal v.ne_bot
  have heq : v.asIdeal = v.asIdeal ⊔ 𝔪 := hmax.eq_of_le hne le_sup_left
  have hmle : 𝔪 ≤ v.asIdeal := heq.symm ▸ le_sup_right
  exact v.isPrime.ne_top (le_antisymm le_top (by
    rw [← hcop]
    exact sup_le hle hmle))

private lemma totalChar_integralUnit (I : Ideal (𝓞 F)) (hI : I ≠ ⊥)
    (hcop : I ⊔ 𝔪 = ⊤) :
    (totalChar F 𝔪 η (integralUnit F I hI) : ℂ) = η I := by
  rw [totalChar_apply F 𝔪 η (integralUnit F I hI)]
  have hcv : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 F),
      ClassFieldTheory.NumberFieldFractionalIdealGroup.countVector (integralUnit F I hI) v =
      FractionalIdeal.count F v (I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) := by
    intro v
    rw [ClassFieldTheory.NumberFieldFractionalIdealGroup.countVector_apply]
    rfl
  have hpoint : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 F),
      primeVal F 𝔪 η v ^
          (ClassFieldTheory.NumberFieldFractionalIdealGroup.countVector (integralUnit F I hI) v) =
      (η v.asIdeal : ℂ)
        ^ (FractionalIdeal.count F v (I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F)) := by
    intro v
    rw [hcv v]
    by_cases h : v.asIdeal ⊔ 𝔪 = ⊤
    · rw [primeVal_eq_eta F 𝔪 η v h]
    · have hz : FractionalIdeal.count F v (I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) = 0 := by
        by_contra hc
        exact h (coprime_of_count_ne_zero F 𝔪 I hI hcop v hc)
      rw [hz, zpow_zero, zpow_zero]
  rw [finprod_congr hpoint]
  exact (eta_eq_finprod_count F 𝔪 η I hI).symm

end Construction

theorem exists_fractionalCharacter
    (F : Type) [Field F] [NumberField F]
    (𝔪 : Ideal (𝓞 F)) (h𝔪 : 𝔪 ≠ ⊥) (η : RayClassCharacter F 𝔪) :
    ∃ χ : ClassFieldTheory.rayClassPrimeToIdeals (narrowIdealModulus F 𝔪 h𝔪) →* ℂˣ,
      ∀ (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) (hcop : I ⊔ 𝔪 = ⊤),
        (χ (integralPrimeTo F 𝔪 h𝔪 I hI hcop) : ℂ) = η I := by
  refine ⟨subgroupChar F 𝔪 η h𝔪, ?_⟩
  intro I hI hcop
  change (totalChar F 𝔪 η (integralUnit F I hI) : ℂ) = η I
  exact totalChar_integralUnit F 𝔪 η I hI hcop

def fractionalCharacter
    (F : Type) [Field F] [NumberField F]
    (𝔪 : Ideal (𝓞 F)) (h𝔪 : 𝔪 ≠ ⊥) (η : RayClassCharacter F 𝔪) :
    ClassFieldTheory.rayClassPrimeToIdeals (narrowIdealModulus F 𝔪 h𝔪) →* ℂˣ :=
  (exists_fractionalCharacter F 𝔪 h𝔪 η).choose

@[simp] theorem fractionalCharacter_integral
    (F : Type) [Field F] [NumberField F]
    (𝔪 : Ideal (𝓞 F)) (h𝔪 : 𝔪 ≠ ⊥) (η : RayClassCharacter F 𝔪)
    (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) (hcop : I ⊔ 𝔪 = ⊤) :
    (fractionalCharacter F 𝔪 h𝔪 η (integralPrimeTo F 𝔪 h𝔪 I hI hcop) : ℂ) = η I :=
  (exists_fractionalCharacter F 𝔪 h𝔪 η).choose_spec I hI hcop

theorem fractionalCharacter_unique
    (F : Type) [Field F] [NumberField F]
    (𝔪 : Ideal (𝓞 F)) (h𝔪 : 𝔪 ≠ ⊥) (η : RayClassCharacter F 𝔪)
    (χ : ClassFieldTheory.rayClassPrimeToIdeals (narrowIdealModulus F 𝔪 h𝔪) →* ℂˣ)
    (hχ : ∀ (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) (hcop : I ⊔ 𝔪 = ⊤),
      (χ (integralPrimeTo F 𝔪 h𝔪 I hI hcop) : ℂ) = η I) :
    χ = fractionalCharacter F 𝔪 h𝔪 η :=
  RayFractional.eq_of_integral_values F 𝔪 h𝔪 χ (fractionalCharacter F 𝔪 h𝔪 η)
    (fun I hI hcop => by rw [hχ I hI hcop, fractionalCharacter_integral F 𝔪 h𝔪 η I hI hcop])

theorem fractionalCharacter_quotient
    (F : Type) [Field F] [NumberField F]
    (𝔪 : Ideal (𝓞 F)) (h𝔪 : 𝔪 ≠ ⊥) (η : RayClassCharacter F 𝔪)
    (A B : Ideal (𝓞 F)) (hA : A ≠ ⊥) (hB : B ≠ ⊥)
    (hcA : A ⊔ 𝔪 = ⊤) (hcB : B ⊔ 𝔪 = ⊤) :
    (fractionalCharacter F 𝔪 h𝔪 η
      (integralPrimeTo F 𝔪 h𝔪 A hA hcA *
        (integralPrimeTo F 𝔪 h𝔪 B hB hcB)⁻¹) : ℂ) = η A / η B := by
  rw [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val,
    fractionalCharacter_integral F 𝔪 h𝔪 η A hA hcA,
    fractionalCharacter_integral F 𝔪 h𝔪 η B hB hcB]
  rfl

end DedekindZetaZeroFree.RayClassBridge

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Representatives.CongruentDenominatorClearing
section






open scoped NumberField Classical
open IsDedekindDomain FractionalIdeal

namespace DedekindZetaZeroFree.RayClassBridge

private theorem ray_valuation_le_one
    (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) (x : Fˣ)
    (hx : ClassFieldTheory.finitePlaceUnitEmbedding v x ∈
      ClassFieldTheory.rayLocalHigherUnitGroup v n) :
    v.valuation F (x : F) ≤ 1 := by
  obtain ⟨y, hy, _⟩ := (ClassFieldTheory.mem_rayLocalHigherUnitGroup_iff v n _).mp hx
  have h := congrArg Units.val hy
  change (y : v.adicCompletion F) = algebraMap F (v.adicCompletion F) (x : F) at h
  have hi := (y : v.adicCompletionIntegers F).property
  rw [HeightOneSpectrum.mem_adicCompletionIntegers] at hi
  rw [h] at hi
  simpa only [HeightOneSpectrum.algebraMap_adicCompletion,
    Function.comp_apply, Algebra.algebraMap_self, RingHom.id_apply, HeightOneSpectrum.adicCompletion.valued_coe] using hi

private theorem denominator_ideal
    (F : Type) [Field F] [NumberField F] (x : Fˣ) :
    ∃ D : Ideal (𝓞 F), D ≠ ⊥ ∧
      (∀ b : 𝓞 F, b ∈ D ↔ ∃ a : 𝓞 F, (a : F) = (x : F) * (b : F)) := by
  obtain ⟨D, hD⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp
    (show (1 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) ⊓
      FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) ((x : F)⁻¹) ≤ 1 from inf_le_left)
  have hmem (b : 𝓞 F) : b ∈ D ↔ ∃ a : 𝓞 F, (a : F) = (x : F) * (b : F) := by
    have hb : (b : F) ∈ (D : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) ↔ b ∈ D := by
      rw [FractionalIdeal.mem_coeIdeal]
      constructor
      · rintro ⟨c, hc, hcb⟩
        exact (NumberField.RingOfIntegers.coe_injective hcb) ▸ hc
      · intro hb; exact ⟨b, hb, rfl⟩
    rw [← hb, hD]
    change ((b : F) ∈ (1 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) ∧
      (b : F) ∈ FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) ((x : F)⁻¹)) ↔ _
    rw [FractionalIdeal.mem_spanSingleton]
    constructor
    · rintro ⟨_, a, ha⟩
      refine ⟨a, ?_⟩
      rw [Algebra.smul_def] at ha
      change (a : F) * (x : F)⁻¹ = (b : F) at ha
      calc
        (a : F) = (x : F) * ((a : F) * (x : F)⁻¹) := by field_simp
        _ = (x : F) * (b : F) := by rw [ha]
    · rintro ⟨a, ha⟩
      refine ⟨(FractionalIdeal.mem_one_iff _).mpr ⟨b, rfl⟩, a, ?_⟩
      rw [Algebra.smul_def]
      change (a : F) * (x : F)⁻¹ = (b : F)
      rw [ha]; field_simp
  refine ⟨D, ?_, hmem⟩
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (𝓞 F) (x : F)
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hbF : (b : F) ≠ 0 := by exact_mod_cast hb0
  have hbD : b ∈ D := (hmem b).mpr ⟨a, by rw [← hab]; field_simp⟩
  intro hz
  simpa [hz, hb0] using hbD

private theorem denominator_coprime
    (F : Type) [Field F] [NumberField F]
    (𝔪 : Ideal (𝓞 F)) (h𝔪 : 𝔪 ≠ ⊥) (x : Fˣ)
    (hx : ClassFieldTheory.IsRayCongruent (narrowIdealModulus F 𝔪 h𝔪) x)
    (D : Ideal (𝓞 F)) (hD : D ≠ ⊥)
    (hmem : ∀ b : 𝓞 F, b ∈ D ↔ ∃ a : 𝓞 F, (a : F) = (x : F) * (b : F)) :
    D ⊔ 𝔪 = ⊤ := by
  by_contra htop
  obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal (D ⊔ 𝔪) htop
  have hDP : D ≤ P := le_trans le_sup_left hle
  have hMP : 𝔪 ≤ P := le_trans le_sup_right hle
  have hP0 : P ≠ ⊥ := by
    intro hz
    apply hD
    exact le_bot_iff.mp (hz ▸ hDP)
  let v : HeightOneSpectrum (𝓞 F) := ⟨P, hP.isPrime, hP0⟩
  have hv : v ∈ (narrowIdealModulus F 𝔪 h𝔪).finitePart.support := by
    change v ∈ (↑(narrowIdealModulus F 𝔪 h𝔪).finitePart.support : Set _)
    rw [narrowIdealModulus_support F 𝔪 h𝔪]
    exact hMP
  have hval := ray_valuation_le_one F v _ x (hx.1 v hv)
  obtain ⟨a, b, hab⟩ := v.exists_primeCompl_mul_eq_of_integer (x : F) hval
  have hbD : (b : 𝓞 F) ∈ D := (hmem b).mpr ⟨a, hab.symm⟩
  exact b.property (hDP hbD)

theorem isRayCongruent_clear_denominators
    (F : Type) [Field F] [NumberField F]
    (hcomplex : NumberField.IsTotallyComplex F)
    (𝔪 : Ideal (𝓞 F)) (h𝔪 : 𝔪 ≠ ⊥)
    (x : Fˣ)
    (hx : ClassFieldTheory.IsRayCongruent (narrowIdealModulus F 𝔪 h𝔪) x) :
    ∃ (α β : 𝓞 F),
      α ≠ 0 ∧ β ≠ 0 ∧ α - 1 ∈ 𝔪 ∧ β - 1 ∈ 𝔪 ∧
        (α : F) = (x : F) * (β : F) := by
  obtain ⟨D, hD, hmem⟩ := denominator_ideal F x
  have hcop := denominator_coprime F 𝔪 h𝔪 x hx D hD hmem
  have hex : ∃ β : 𝓞 F, β ∈ D ∧ β ≠ 0 ∧ β - 1 ∈ 𝔪 := by
    by_cases hm : 𝔪 = ⊤
    · obtain ⟨β, hβD, hβ⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hD
      exact ⟨β, hβD, hβ, hm ▸ Submodule.mem_top⟩
    · obtain ⟨β, hβD, j, hj, hsum⟩ :=
        Ideal.isCoprime_iff_exists.mp (Ideal.isCoprime_iff_sup_eq.mpr hcop)
      have hcong : β - 1 ∈ 𝔪 := by
        have heq : β - 1 = -j := by rw [← hsum]; ring
        rw [heq]
        exact 𝔪.neg_mem hj
      have hβ : β ≠ 0 := by
        intro hz
        have hneg : (-1 : 𝓞 F) ∈ 𝔪 := by simpa [hz] using hcong
        have h1 : (1 : 𝓞 F) ∈ 𝔪 := by simpa using 𝔪.neg_mem hneg
        exact hm (Ideal.eq_top_of_isUnit_mem 𝔪 h1 isUnit_one)
      exact ⟨β, hβD, hβ, hcong⟩
  obtain ⟨β, hβD, hβ, hβm⟩ := hex
  obtain ⟨α, hαeq⟩ := (hmem β).mp hβD
  have hβF : (β : F) ≠ 0 := by exact_mod_cast hβ
  have hα : α ≠ 0 := by
    intro hz
    have hh := hαeq
    simp only [hz, map_zero] at hh
    exact (mul_ne_zero x.ne_zero hβF) hh.symm
  let b : Fˣ := Units.mk0 (β : F) hβF
  have hb : (b : F) = (β : F) := rfl
  have hbcong := (integral_finite_ray_congruent_iff F 𝔪 h𝔪 β hβ b hb).mpr hβm
  have hab : ((x * b : Fˣ) : F) = (α : F) := by
    simpa only [Units.val_mul, hb] using hαeq.symm
  have hαm : α - 1 ∈ 𝔪 := by
    apply (integral_finite_ray_congruent_iff F 𝔪 h𝔪 α hα (x * b) hab).mp
    intro v hv
    rw [map_mul]
    exact (ClassFieldTheory.rayLocalHigherUnitGroup v _).mul_mem (hx.1 v hv) (hbcong v hv)
  exact ⟨α, β, hα, hβ, hαm, hβm, hαeq⟩

end DedekindZetaZeroFree.RayClassBridge

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Characters.CharacterTrivialityOnPrincipalCongruenceIdeals
section







noncomputable section
open scoped NumberField Classical

namespace DedekindZetaZeroFree.RayClassBridge

theorem fractionalCharacter_kills_rayPrincipal
    (F : Type) [Field F] [NumberField F]
    (hF : NumberField.IsTotallyComplex F)
    (𝔪 : Ideal (𝓞 F)) (h𝔪 : 𝔪 ≠ ⊥) (η : RayClassCharacter F 𝔪) :
    ClassFieldTheory.rayPrincipalIdealSubgroupInPrimeTo (narrowIdealModulus F 𝔪 h𝔪) ≤
      (fractionalCharacter F 𝔪 h𝔪 η).ker := by
  letI := hF
  intro I hI
  rw [ClassFieldTheory.GlobalClassFieldComparison.rayPrincipalIdealSubgroup_eq] at hI
  obtain ⟨x, hx, hxi⟩ := (RayClass.mem_principalRayIdealSubgroup_iff
    (ClassFieldTheory.GlobalClassFieldComparison.rayClassModulusToOriginal
      F (narrowIdealModulus F 𝔪 h𝔪)) I).mp hI
  have hxray :=
    (ClassFieldTheory.GlobalClassFieldComparison.principalIdele_mem_primeTo_iff_isRayCongruent
      F (narrowIdealModulus F 𝔪 h𝔪) x).mp hx
  obtain ⟨α, β, hα, hβ, hcα, hcβ, hab⟩ :=
    isRayCongruent_clear_denominators F hF 𝔪 h𝔪 x hxray
  have hA : Ideal.span {α} ≠ ⊥ := fun h => hα (Ideal.span_singleton_eq_bot.mp h)
  have hB : Ideal.span {β} ≠ ⊥ := fun h => hβ (Ideal.span_singleton_eq_bot.mp h)
  have hcA := span_add_modulus_eq_top_of_sub_one_mem F 𝔪 α hcα
  have hcB := span_add_modulus_eq_top_of_sub_one_mem F 𝔪 β hcβ
  have hpos : ∀ (a : 𝓞 F) (φ : F →+* ℝ), 0 < φ (a : F) := by
    intro a φ
    exfalso
    apply NumberField.IsTotallyComplex.complexEmbedding_not_isReal
      (Complex.ofRealHom.comp φ)
    rw [NumberField.ComplexEmbedding.isReal_iff]
    ext z
    simp [NumberField.ComplexEmbedding.conjugate]
  have hvalα : η (Ideal.span {α}) = 1 := η.map_span' α hα hcα (hpos α)
  have hvalβ : η (Ideal.span {β}) = 1 := η.map_span' β hβ hcβ (hpos β)
  have hquot : I = integralPrimeTo F 𝔪 h𝔪 (Ideal.span {α}) hA hcA *
      (integralPrimeTo F 𝔪 h𝔪 (Ideal.span {β}) hB hcB)⁻¹ := by
    apply Subtype.ext
    rw [← hxi]
    change toPrincipalIdeal (𝓞 F) F x =
      integralUnit F (Ideal.span {α}) hA * (integralUnit F (Ideal.span {β}) hB)⁻¹
    apply Units.ext
    rw [coe_toPrincipalIdeal]
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, integralUnit_val,
      FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.spanSingleton_inv,
      FractionalIdeal.spanSingleton_mul_spanSingleton]
    congr 1
    have hβF : (β : F) ≠ 0 := by
      exact_mod_cast hβ
    change (x : F) = (α : F) * (β : F)⁻¹
    rw [hab, mul_assoc, mul_inv_cancel₀ hβF, mul_one]
  rw [MonoidHom.mem_ker]
  apply Units.ext
  change (fractionalCharacter F 𝔪 h𝔪 η I : ℂ) = 1
  rw [hquot, fractionalCharacter_quotient, hvalα, hvalβ, div_self one_ne_zero]

end DedekindZetaZeroFree.RayClassBridge

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Characters.FiniteCharacters
section







noncomputable section
open scoped NumberField Classical

namespace DedekindZetaZeroFree.RayClassBridge

 theorem fractionalCharacter_principal_kernel
    (F : Type) [Field F] [NumberField F] (hcomplex : NumberField.IsTotallyComplex F)
    (𝔪 : Ideal (𝓞 F)) (h𝔪 : 𝔪 ≠ ⊥) (η : RayClassCharacter F 𝔪) :
    ClassFieldTheory.rayPrincipalIdealSubgroupInPrimeTo (narrowIdealModulus F 𝔪 h𝔪) ≤
      (fractionalCharacter F 𝔪 h𝔪 η).ker := by
  exact fractionalCharacter_kills_rayPrincipal F hcomplex 𝔪 h𝔪 η

def rayCharacter
    (F : Type) [Field F] [NumberField F] (hcomplex : NumberField.IsTotallyComplex F)
    (𝔪 : Ideal (𝓞 F)) (h𝔪 : 𝔪 ≠ ⊥) (η : RayClassCharacter F 𝔪) :
    ClassFieldTheory.RayClassGroup (narrowIdealModulus F 𝔪 h𝔪) →* ℂˣ :=
  QuotientGroup.lift
    (ClassFieldTheory.rayPrincipalIdealSubgroupInPrimeTo (narrowIdealModulus F 𝔪 h𝔪))
    (fractionalCharacter F 𝔪 h𝔪 η)
    (fractionalCharacter_principal_kernel F hcomplex 𝔪 h𝔪 η)

theorem rayCharacter_comp_quotient
    (F : Type) [Field F] [NumberField F] (hcomplex : NumberField.IsTotallyComplex F)
    (𝔪 : Ideal (𝓞 F)) (h𝔪 : 𝔪 ≠ ⊥) (η : RayClassCharacter F 𝔪) :
    (rayCharacter F hcomplex 𝔪 h𝔪 η).comp
      (QuotientGroup.mk'
        (ClassFieldTheory.rayPrincipalIdealSubgroupInPrimeTo
          (narrowIdealModulus F 𝔪 h𝔪))) = fractionalCharacter F 𝔪 h𝔪 η := by
  rfl

@[simp] theorem rayCharacter_integral
    (F : Type) [Field F] [NumberField F] (hcomplex : NumberField.IsTotallyComplex F)
    (𝔪 : Ideal (𝓞 F)) (h𝔪 : 𝔪 ≠ ⊥) (η : RayClassCharacter F 𝔪)
    (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) (hcop : I ⊔ 𝔪 = ⊤) :
    (rayCharacter F hcomplex 𝔪 h𝔪 η (integralRayClass F 𝔪 h𝔪 I hI hcop) : ℂ) =
      η I := by
  change (fractionalCharacter F 𝔪 h𝔪 η (integralPrimeTo F 𝔪 h𝔪 I hI hcop) : ℂ) = η I
  exact fractionalCharacter_integral F 𝔪 h𝔪 η I hI hcop

theorem rayClassGroup_card_pos
    (F : Type) [Field F] [NumberField F]
    (𝔪 : Ideal (𝓞 F)) (h𝔪 : 𝔪 ≠ ⊥) :
    0 < Nat.card (ClassFieldTheory.RayClassGroup (narrowIdealModulus F 𝔪 h𝔪)) := by
  letI := ClassFieldTheory.rayClassGroup_finite F (narrowIdealModulus F 𝔪 h𝔪)
  exact Nat.card_pos

theorem rayCharacter_pow_card
    (F : Type) [Field F] [NumberField F] (hcomplex : NumberField.IsTotallyComplex F)
    (𝔪 : Ideal (𝓞 F)) (h𝔪 : 𝔪 ≠ ⊥) (η : RayClassCharacter F 𝔪)
    (c : ClassFieldTheory.RayClassGroup (narrowIdealModulus F 𝔪 h𝔪)) :
    rayCharacter F hcomplex 𝔪 h𝔪 η c ^
      Nat.card (ClassFieldTheory.RayClassGroup (narrowIdealModulus F 𝔪 h𝔪)) = 1 := by
  rw [← map_pow, pow_card_eq_one', map_one]

@[simp] theorem rayCharacter_norm
    (F : Type) [Field F] [NumberField F] (hcomplex : NumberField.IsTotallyComplex F)
    (𝔪 : Ideal (𝓞 F)) (h𝔪 : 𝔪 ≠ ⊥) (η : RayClassCharacter F 𝔪)
    (c : ClassFieldTheory.RayClassGroup (narrowIdealModulus F 𝔪 h𝔪)) :
    ‖(rayCharacter F hcomplex 𝔪 h𝔪 η c : ℂ)‖ = 1 := by
  letI := ClassFieldTheory.rayClassGroup_finite F (narrowIdealModulus F 𝔪 h𝔪)
  exact FiniteOrder.norm_eq_one _ c

theorem rayClassCharacter_norm_of_ne_zero
    (F : Type) [Field F] [NumberField F] (hcomplex : NumberField.IsTotallyComplex F)
    (𝔪 : Ideal (𝓞 F)) (h𝔪 : 𝔪 ≠ ⊥) (η : RayClassCharacter F 𝔪)
    (I : Ideal (𝓞 F)) (hηI : η I ≠ 0) : ‖η I‖ = 1 := by
  obtain ⟨hI, hcop⟩ := (rayClassCharacter_ne_zero_iff F 𝔪 η I).mp hηI
  rw [← rayCharacter_integral F hcomplex 𝔪 h𝔪 η I hI hcop]
  exact rayCharacter_norm F hcomplex 𝔪 h𝔪 η _

theorem rayClassCharacter_norm_of_primeTo
    (F : Type) [Field F] [NumberField F] (hcomplex : NumberField.IsTotallyComplex F)
    (𝔪 : Ideal (𝓞 F)) (h𝔪 : 𝔪 ≠ ⊥) (η : RayClassCharacter F 𝔪)
    (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) (hcop : I ⊔ 𝔪 = ⊤) : ‖η I‖ = 1 := by
  exact rayClassCharacter_norm_of_ne_zero F hcomplex 𝔪 h𝔪 η I
    ((rayClassCharacter_ne_zero_iff F 𝔪 η I).mpr ⟨hI, hcop⟩)

end DedekindZetaZeroFree.RayClassBridge

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Characters.IdelicCharacterLift
section







noncomputable section
open scoped NumberField Classical
open IsDedekindDomain

namespace DedekindZetaZeroFree.RayClassBridge

def ideleClassCharacter
    (F : Type) [Field F] [NumberField F] (hcomplex : NumberField.IsTotallyComplex F)
    (𝔪 : Ideal (𝓞 F)) (h𝔪 : 𝔪 ≠ ⊥) (η : RayClassCharacter F 𝔪) :
    IdeleClassGroup F →* ℂˣ :=
  (rayCharacter F hcomplex 𝔪 h𝔪 η).comp
    ((ClassFieldTheory.GlobalClassFieldComparison.rayClassGroupEquivOriginalIdele
        F (narrowIdealModulus F 𝔪 h𝔪)).symm.toMonoidHom.comp
      (QuotientGroup.mk'
        (ClassFieldTheory.GlobalClassFieldComparison.rayClassModulusToOriginal
          F (narrowIdealModulus F 𝔪 h𝔪)).congruenceSubgroup))

theorem ideleClassCharacter_continuous
    (F : Type) [Field F] [NumberField F] (hcomplex : NumberField.IsTotallyComplex F)
    (𝔪 : Ideal (𝓞 F)) (h𝔪 : 𝔪 ≠ ⊥) (η : RayClassCharacter F 𝔪) :
    Continuous (ideleClassCharacter F hcomplex 𝔪 h𝔪 η) := by
  let M := ClassFieldTheory.GlobalClassFieldComparison.rayClassModulusToOriginal
    F (narrowIdealModulus F 𝔪 h𝔪)
  letI : DiscreteTopology (RayClass.RayClassGroup M) :=
    QuotientGroup.discreteTopology (RayClass.isOpen_congruenceSubgroup M)
  exact (continuous_of_discreteTopology (f := fun c : RayClass.RayClassGroup M =>
    rayCharacter F hcomplex 𝔪 h𝔪 η
      ((ClassFieldTheory.GlobalClassFieldComparison.rayClassGroupEquivOriginalIdele
        F (narrowIdealModulus F 𝔪 h𝔪)).symm c))).comp
    QuotientGroup.continuous_mk

theorem ideleClassCharacter_exponent_pos
    (F : Type) [Field F] [NumberField F]
    (𝔪 : Ideal (𝓞 F)) (h𝔪 : 𝔪 ≠ ⊥) :
    0 < Nat.card (ClassFieldTheory.RayClassGroup (narrowIdealModulus F 𝔪 h𝔪)) := by
  exact rayClassGroup_card_pos F 𝔪 h𝔪

theorem ideleClassCharacter_pow_card
    (F : Type) [Field F] [NumberField F] (hcomplex : NumberField.IsTotallyComplex F)
    (𝔪 : Ideal (𝓞 F)) (h𝔪 : 𝔪 ≠ ⊥) (η : RayClassCharacter F 𝔪)
    (c : IdeleClassGroup F) :
    ideleClassCharacter F hcomplex 𝔪 h𝔪 η c ^
      Nat.card (ClassFieldTheory.RayClassGroup (narrowIdealModulus F 𝔪 h𝔪)) = 1 := by
  exact rayCharacter_pow_card F hcomplex 𝔪 h𝔪 η _

@[simp] theorem ideleClassCharacter_norm
    (F : Type) [Field F] [NumberField F] (hcomplex : NumberField.IsTotallyComplex F)
    (𝔪 : Ideal (𝓞 F)) (h𝔪 : 𝔪 ≠ ⊥) (η : RayClassCharacter F 𝔪)
    (c : IdeleClassGroup F) :
    ‖(ideleClassCharacter F hcomplex 𝔪 h𝔪 η c : ℂ)‖ = 1 := by
  exact rayCharacter_norm F hcomplex 𝔪 h𝔪 η _

theorem ideleClassCharacter_congruenceSubgroup_le_ker
    (F : Type) [Field F] [NumberField F] (hcomplex : NumberField.IsTotallyComplex F)
    (𝔪 : Ideal (𝓞 F)) (h𝔪 : 𝔪 ≠ ⊥) (η : RayClassCharacter F 𝔪) :
    (ClassFieldTheory.GlobalClassFieldComparison.rayClassModulusToOriginal
      F (narrowIdealModulus F 𝔪 h𝔪)).congruenceSubgroup ≤
        (ideleClassCharacter F hcomplex 𝔪 h𝔪 η).ker := by
  intro c hc
  change rayCharacter F hcomplex 𝔪 h𝔪 η
    ((ClassFieldTheory.GlobalClassFieldComparison.rayClassGroupEquivOriginalIdele
      F (narrowIdealModulus F 𝔪 h𝔪)).symm
      (QuotientGroup.mk' _ c)) = 1
  simp only [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff c).mpr hc, map_one]

theorem ideleClassCharacter_finitePrimeIdele
    (F : Type) [Field F] [NumberField F] (hcomplex : NumberField.IsTotallyComplex F)
    (𝔪 : Ideal (𝓞 F)) (h𝔪 : 𝔪 ≠ ⊥) (η : RayClassCharacter F 𝔪)
    (v : HeightOneSpectrum (𝓞 F))
    (hv : v ∉ (narrowIdealModulus F 𝔪 h𝔪).finitePart.support) :
    (ideleClassCharacter F hcomplex 𝔪 h𝔪 η
      (QuotientGroup.mk' (IdeleGroup.principalSubgroup F)
        (IdeleGroup.finitePrimeIdele v)) : ℂ) = η v.asIdeal := by
  change (rayCharacter F hcomplex 𝔪 h𝔪 η
    ((ClassFieldTheory.GlobalClassFieldComparison.rayClassGroupEquivOriginalIdele
      F (narrowIdealModulus F 𝔪 h𝔪)).symm (QuotientGroup.mk' _
        (QuotientGroup.mk' (IdeleGroup.principalSubgroup F)
          (IdeleGroup.finitePrimeIdele v)))) : ℂ) = _
  rw [← ClassFieldTheory.GlobalClassFieldComparison.rayClassGroupEquivOriginalIdele_prime
    F (narrowIdealModulus F 𝔪 h𝔪) v hv, MulEquiv.symm_apply_apply]
  have hnot : ¬ 𝔪 ≤ v.asIdeal := by
    simpa only [← Finset.mem_coe, narrowIdealModulus_support, Set.mem_setOf_eq] using hv
  have hcop : v.asIdeal ⊔ 𝔪 = ⊤ := by
    exact v.isMaximal.out.2 _
      (lt_of_le_of_ne le_sup_left (fun h => hnot (h ▸ le_sup_right)))
  have heq : ClassFieldTheory.rayClassOfFinitePrime (narrowIdealModulus F 𝔪 h𝔪) v hv =
      integralRayClass F 𝔪 h𝔪 v.asIdeal v.ne_bot hcop := rfl
  rw [heq]
  exact rayCharacter_integral F hcomplex 𝔪 h𝔪 η v.asIdeal v.ne_bot hcop

theorem ideleClassCharacter_finitePlaceIdeleClass_higherUnit
    (F : Type) [Field F] [NumberField F] (hcomplex : NumberField.IsTotallyComplex F)
    (𝔪 : Ideal (𝓞 F)) (h𝔪 : 𝔪 ≠ ⊥) (η : RayClassCharacter F 𝔪)
    (v : HeightOneSpectrum (𝓞 F)) (u : (v.adicCompletion F)ˣ)
    (hu : u ∈ ClassFieldTheory.rayLocalHigherUnitGroup v
      ((narrowIdealModulus F 𝔪 h𝔪).finitePart v)) :
    ideleClassCharacter F hcomplex 𝔪 h𝔪 η
      (IdeleGroup.finitePlaceIdeleClass v u) = 1 := by
  apply ideleClassCharacter_congruenceSubgroup_le_ker F hcomplex 𝔪 h𝔪 η
  apply RayClass.localHigherUnitClassSubgroup_le_congruenceSubgroup
    (ClassFieldTheory.GlobalClassFieldComparison.rayClassModulusToOriginal
      F (narrowIdealModulus F 𝔪 h𝔪)) v
  refine ⟨u, ?_, rfl⟩
  change u ∈ RayClass.localHigherUnitGroup v ((narrowIdealModulus F 𝔪 h𝔪).finitePart v)
  rwa [ClassFieldTheory.rayLocalHigherUnitGroup_eq_rayClass] at hu

theorem ideleClassCharacter_finitePlaceIdeleClass_unit_of_not_dvd
    (F : Type) [Field F] [NumberField F] (hcomplex : NumberField.IsTotallyComplex F)
    (𝔪 : Ideal (𝓞 F)) (h𝔪 : 𝔪 ≠ ⊥) (η : RayClassCharacter F 𝔪)
    (v : HeightOneSpectrum (𝓞 F)) (hv : ¬ 𝔪 ≤ v.asIdeal)
    (u : (v.adicCompletion F)ˣ) (hu : u ∈ (v.adicCompletionIntegers F).units) :
    ideleClassCharacter F hcomplex 𝔪 h𝔪 η
      (IdeleGroup.finitePlaceIdeleClass v u) = 1 := by
  apply ideleClassCharacter_finitePlaceIdeleClass_higherUnit F hcomplex 𝔪 h𝔪 η
  have hv' : v ∉ (narrowIdealModulus F 𝔪 h𝔪).finitePart.support := by
    simpa only [← Finset.mem_coe, narrowIdealModulus_support, Set.mem_setOf_eq] using hv
  rw [Finsupp.notMem_support_iff.mp hv',
    ClassFieldTheory.rayLocalHigherUnitGroup_eq_rayClass]
  simpa only [RayClass.localHigherUnitGroup_zero] using hu

theorem ideleClassCharacter_infinitePlaceIdeleClass
    (F : Type) [Field F] [NumberField F] (hcomplex : NumberField.IsTotallyComplex F)
    (𝔪 : Ideal (𝓞 F)) (h𝔪 : 𝔪 ≠ ⊥) (η : RayClassCharacter F 𝔪)
    (w : NumberField.InfinitePlace F) (z : w.Completionˣ) :
    ideleClassCharacter F hcomplex 𝔪 h𝔪 η
      (IdeleGroup.infinitePlaceIdeleClass w z) = 1 := by
  apply ideleClassCharacter_congruenceSubgroup_le_ker F hcomplex 𝔪 h𝔪 η
  let M := ClassFieldTheory.GlobalClassFieldComparison.rayClassModulusToOriginal
    F (narrowIdealModulus F 𝔪 h𝔪)
  change IdeleGroup.infinitePlaceIdeleClass w z ∈ M.congruenceSubgroup
  rw [RayClass.Modulus.congruenceSubgroup]
  refine ⟨IdeleGroup.infinitePlaceIdele w z, Subgroup.mem_sup_left ?_, rfl⟩
  rw [RayClass.Modulus.mem_ideleCongruenceSubgroup_iff]
  constructor
  · rw [RayClass.Modulus.mem_infiniteCongruenceSubgroup_iff_local]
    intro w'
    rw [RayClass.Modulus.localInfiniteCongruenceSubgroup_of_not_isReal M w'
      (NumberField.InfinitePlace.not_isReal_iff_isComplex.mpr (hcomplex.isComplex w'))]
    trivial
  · exact (RayClass.finiteCongruenceSubgroup M.finitePart).one_mem

end DedekindZetaZeroFree.RayClassBridge

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Ideals.GlobalValuationBounds
section








noncomputable section

open scoped Classical nonZeroDivisors
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree

private theorem mem_sIntegerRing_iff_valuation' (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F))) (t : F) :
    t ∈ sIntegerRing F S ↔
      ∀ v : HeightOneSpectrum (RingOfIntegers F), v ∉ S → v.valuation F t ≤ 1 := by
  rw [sIntegerRing, Set.integer_eq]
  simp only [Subring.mem_iInf, ValuationSubring.mem_toSubring,
    Valuation.mem_valuationSubring_iff, Finset.mem_coe]

def sGlobalBoundedIdealSet (F : Type) [Field F] [NumberField F]
    (P : Finset (HeightOneSpectrum (RingOfIntegers F))) (k : P → ℤ) : Set F :=
  {x | x ∈ sIntegerRing F P ∧
    ∀ v : P, v.val.valuation F x ≤ WithZero.exp (-k v)}

theorem mem_sGlobalBoundedIdealSet_iff (F : Type) [Field F] [NumberField F]
    (P : Finset (HeightOneSpectrum (RingOfIntegers F))) (k : P → ℤ) (x : F) :
    x ∈ sGlobalBoundedIdealSet F P k ↔
      ∀ w : HeightOneSpectrum (RingOfIntegers F),
        w.valuation F x ≤ WithZero.exp (-(if h : w ∈ P then k ⟨w, h⟩ else 0)) := by
  rw [sGlobalBoundedIdealSet, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hx, hb⟩ w
    by_cases hw : w ∈ P
    · rw [dif_pos hw]; exact hb ⟨w, hw⟩
    · rw [dif_neg hw]
      have := (mem_sIntegerRing_iff_valuation' F P x).mp hx w hw
      simpa using this
  · intro h
    refine ⟨?_, ?_⟩
    · rw [mem_sIntegerRing_iff_valuation']
      intro w hw
      have hw' := h w
      rw [dif_neg hw] at hw'
      simpa using hw'
    · intro v
      have hv := h v.val
      rwa [dif_pos v.property] at hv

theorem sGlobalBoundedIdealSet_eq_ballFractionalIdeal
    (F : Type) [Field F] [NumberField F]
    (P : Finset (HeightOneSpectrum (RingOfIntegers F))) (k : P → ℤ) :
    sGlobalBoundedIdealSet F P k = (PoissonS.ballFractionalIdeal F P k : Set F) := by
  ext x
  rw [mem_sGlobalBoundedIdealSet_iff, SetLike.mem_coe,
    PoissonS.ScaleShift.fractionalIdeal_mem_iff_valuations F _
      (PoissonS.ballFractionalIdeal_ne_zero F P k) x]
  simp only [PoissonS.ScaleShift.count_ballFractionalIdeal]

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Schwartz.FinitePlaces.UniformBallPartitions
section







noncomputable section

open NumberField IsDedekindDomain Topology Filter
open scoped Classical nonZeroDivisors

namespace DedekindZetaZeroFree.PoissonSUniformBallPartition

def coset (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (k : S → ℤ) (t : F) :
    Set (PoissonFinite.Space F S) :=
  {z | z - PoissonFinite.diagonal F S t ∈ PoissonS.finiteBall F S k}

theorem finiteBall_eq_valuation_product (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (k : S → ℤ) :
    PoissonS.finiteBall F S k =
      {z | ∀ v : S, z v ∈ PoissonSLocalBalls.ball F v.val (k v)} := by
  ext z
  simp only [PoissonS.finiteBall, Set.mem_setOf_eq]
  apply forall_congr'
  intro v
  exact (Set.ext_iff.mp (PoissonSLocalBalls.ball_eq_normBall F v.val (k v)) (z v)).symm

private theorem ideal_fiber (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (k : S → ℤ) :
    (↑(PoissonS.ballFractionalIdeal F S k) : Set F) =
      {i : F | i ∈ sIntegerRing F S ∧
        PoissonFinite.diagonal F S i ∈ PoissonS.finiteBall F S k} := by
  rw [← sGlobalBoundedIdealSet_eq_ballFractionalIdeal]
  ext i
  rw [finiteBall_eq_valuation_product]
  simp only [sGlobalBoundedIdealSet, Set.mem_setOf_eq,
    PoissonSLocalBalls.mem_ball, PoissonFinite.diagonal,
    HeightOneSpectrum.adicCompletion.valued_coe]
  have hv (v : S) : Valued.v (FinitePlace.embedding v.val i) = v.val.valuation F i :=
    HeightOneSpectrum.adicCompletion.valued_coe _ _ _
  simp_rw [hv]

theorem exists_uniform_ball_partition (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (φ : (v : S) → v.val.adicCompletion F → ℂ)
    (hlocal : ∀ v : S, IsLocallyConstant (φ v))
    (hsupport : ∀ v : S, HasCompactSupport (φ v)) :
    ∃ (k : S → ℤ) (n : ℕ) (t : Fin n → sIntegerRing F S) (c : Fin n → ℂ),
      Pairwise (fun j l : Fin n =>
        Disjoint (coset F S k (t j : F)) (coset F S k (t l : F))) ∧
      (∀ z : PoissonFinite.Space F S,
        (∏ v : S, φ v (z v)) =
          ∑ j : Fin n, c j *
            (coset F S k (t j : F)).indicator (fun _ => (1 : ℂ)) z) ∧
      PoissonS.ballFractionalIdeal F S k ≠ 0 ∧
      (↑(PoissonS.ballFractionalIdeal F S k) : Set F) ⊆ sIntegerRing F S ∧
      (↑(PoissonS.ballFractionalIdeal F S k) : Set F) =
        {i : F | i ∈ sIntegerRing F S ∧
          PoissonFinite.diagonal F S i ∈ PoissonS.finiteBall F S k} ∧
      (∀ j : Fin n,
        {m : F | m ∈ sIntegerRing F S ∧
          PoissonFinite.diagonal F S m ∈ coset F S k (t j : F)} =
        (fun i : F => (t j : F) + i) ''
          (↑(PoissonS.ballFractionalIdeal F S k) : Set F)) := by
  let ψ : PoissonFinite.Space F S → ℂ := fun x => ∏ v : S, φ v (x v)
  have hl : IsLocallyConstant ψ := by
    apply (IsLocallyConstant.iff_eventually_eq ψ).2
    intro x
    have h : ∀ v : S, ∀ᶠ y in nhds x, φ v (y v) = φ v (x v) := by
      intro v
      exact ((hlocal v).comp_continuous (continuous_apply v)).eventually_eq x
    filter_upwards [Filter.eventually_all.mpr h] with y hy
    exact Finset.prod_congr rfl (fun v _ => hy v)
  have hc : HasCompactSupport ψ := by
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_pi_infinite (fun v : S => (hsupport v).isCompact))
    intro x hx v
    apply subset_tsupport
    exact (Finset.prod_ne_zero_iff.mp hx) v (Finset.mem_univ v)
  obtain ⟨k, n, b, c, hexp⟩ :=
    PoissonFinite.BallExpansion.exists_uniform_ball_expansion F S ψ hl hc
  let U : AddSubgroup (PoissonFinite.Space F S) :=
    AddSubgroup.pi Set.univ (fun v => PoissonSLocalBalls.ball F v.val (k v))
  let q := QuotientAddGroup.mk' U
  have hq (x y : PoissonFinite.Space F S) : q x = q y ↔
      ∀ v : S, Valued.v (x v - y v) ≤ WithZero.exp (-k v) := by
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply,
      QuotientAddGroup.eq_iff_sub_mem]
    simp [U, AddSubgroup.mem_pi, PoissonSLocalBalls.mem_ball]
  have hψ (x y : PoissonFinite.Space F S) (h : q x = q y) : ψ x = ψ y := by
    rw [hexp x, hexp y]
    apply Finset.sum_congr rfl
    intro j _
    have he : (∀ v : S, Valued.v (x v - b j v) ≤ WithZero.exp (-k v)) ↔
        (∀ v : S, Valued.v (y v - b j v) ≤ WithZero.exp (-k v)) := by
      rw [← hq, ← hq, h]
    simp only [he]
  let T := Finset.univ.image (fun j : Fin n => q (b j))
  have hmem (x : PoissonFinite.Space F S) (hx : ψ x ≠ 0) : q x ∈ T := by
    rw [hexp x] at hx
    obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    have hj' : ∀ v : S, Valued.v (x v - b j v) ≤ WithZero.exp (-k v) := by
      by_contra hn
      rw [if_neg hn, mul_zero] at hj
      exact hj rfl
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, ((hq x (b j)).mpr hj').symm⟩
  have hlift (j : T) : ∃ t : sIntegerRing F S,
      q (PoissonFinite.diagonal F S (t : F)) = j.val := by
    obtain ⟨t, ht⟩ := PoissonSFiniteDensity.local_congruence_approximation F S k j.val.out
    refine ⟨t, ?_⟩
    have he : q (PoissonFinite.diagonal F S (t : F)) = q j.val.out :=
      (hq _ _).mpr ht
    exact he.trans (Quotient.out_eq j.val)
  choose t ht using hlift
  have hcos (x : PoissonFinite.Space F S) (j : T) :
      x ∈ coset F S k (t j : F) ↔ q x = j.val := by
    rw [coset, Set.mem_setOf_eq, finiteBall_eq_valuation_product]
    change (∀ v : S, Valued.v (x v - PoissonFinite.diagonal F S (t j : F) v) ≤
      WithZero.exp (-k v)) ↔ _
    rw [← hq, ht]
  have hsum (x : PoissonFinite.Space F S) :
      ψ x = ∑ j : T, ψ (PoissonFinite.diagonal F S (t j : F)) *
        (coset F S k (t j : F)).indicator (fun _ => (1 : ℂ)) x := by
    simp_rw [Set.indicator_apply, hcos]
    by_cases hx : q x ∈ T
    · let j : T := ⟨q x, hx⟩
      rw [Finset.sum_eq_single j]
      · change ψ x = ψ (PoissonFinite.diagonal F S (t j : F)) *
          (if q x = j.val then (1 : ℂ) else 0)
        rw [if_pos rfl, mul_one]
        exact hψ x _ (ht j).symm
      · intro l _ hlj
        have hne : q x ≠ l.val := by
          intro he
          exact hlj (Subtype.ext he.symm)
        simp [hne]
      · simp
    · have hz : ψ x = 0 := by
        by_contra hn
        exact hx (hmem x hn)
      rw [hz]
      symm
      apply Finset.sum_eq_zero
      intro j _
      have hn : q x ≠ j.val := fun he => hx (he.symm ▸ j.property)
      simp [hn]
  let e := (Fintype.equivFin T).symm
  refine ⟨k, Fintype.card T, fun j => t (e j),
    fun j => ψ (PoissonFinite.diagonal F S (t (e j) : F)), ?_, ?_,
    PoissonS.ballFractionalIdeal_ne_zero F S k, ?_, ideal_fiber F S k, ?_⟩
  · intro j l hjl
    apply Set.disjoint_left.mpr
    intro x hxj hxl
    have he : (e j).val = (e l).val := ((hcos x (e j)).mp hxj).symm.trans
      ((hcos x (e l)).mp hxl)
    exact hjl (e.injective (Subtype.ext he))
  · intro z
    change ψ z = ∑ j, ψ (PoissonFinite.diagonal F S (t (e j) : F)) *
      (coset F S k (t (e j) : F)).indicator (fun _ => (1 : ℂ)) z
    rw [hsum z]
    exact (Equiv.sum_comp e _).symm
  · rw [ideal_fiber F S k]
    exact fun _ hx => hx.1
  · intro j
    ext m
    constructor
    · rintro ⟨hm, hb⟩
      refine ⟨m - (t (e j) : F), ?_, by simp⟩
      rw [ideal_fiber F S k]
      refine ⟨(sIntegerRing F S).sub_mem hm (t (e j)).property, ?_⟩
      have hd : PoissonFinite.diagonal F S (m - (t (e j) : F)) =
          PoissonFinite.diagonal F S m - PoissonFinite.diagonal F S (t (e j) : F) := by
        ext v
        simpa only [PoissonFinite.diagonal, Pi.sub_apply] using
          congrArg (fun x : v.val.adicCompletion F => x.toCompletion)
            (map_sub (FinitePlace.embedding (K := F) v.val) m (t (e j) : F))
      rw [hd]
      exact hb
    · rintro ⟨i, hi, rfl⟩
      rw [ideal_fiber F S k] at hi
      refine ⟨(sIntegerRing F S).add_mem (t (e j)).property hi.1, ?_⟩
      change PoissonFinite.diagonal F S ((t (e j) : F) + i) -
        PoissonFinite.diagonal F S (t (e j) : F) ∈ PoissonS.finiteBall F S k
      have hd : PoissonFinite.diagonal F S ((t (e j) : F) + i) -
          PoissonFinite.diagonal F S (t (e j) : F) = PoissonFinite.diagonal F S i := by
        ext v
        simp [PoissonFinite.diagonal, map_add]
      rw [hd]
      exact hi.2

end DedekindZetaZeroFree.PoissonSUniformBallPartition

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Characters.IntegralCharacters
section







namespace DedekindZetaZeroFree

noncomputable section
open scoped NumberField Classical
open IsDedekindDomain

def M (F : Type) [Field F] [NumberField F]
    (m : Ideal (𝓞 F)) (hm : m ≠ ⊥) : ClassFieldTheory.RayClassModulus F where
  finitePart := (RayClassBridge.narrowIdealModulus F m hm).finitePart
  infinitePart := ∅

@[simp] theorem M_finitePart (F : Type) [Field F] [NumberField F]
    (m : Ideal (𝓞 F)) (hm : m ≠ ⊥) (v : HeightOneSpectrum (𝓞 F)) :
    (M F m hm).finitePart v = idealPrimeExponent v.asIdeal m := by
  change Int.toNat (FractionalIdeal.count F v
    (m : FractionalIdeal (nonZeroDivisors (𝓞 F)) F)) = _
  rw [FractionalIdeal.count_coe F v hm, Int.toNat_natCast]
  exact Ideal.count_associates_factors_eq hm v.isPrime v.ne_bot

@[simp] theorem M_infinitePart (F : Type) [Field F] [NumberField F]
    (m : Ideal (𝓞 F)) (hm : m ≠ ⊥) : (M F m hm).infinitePart = ∅ := rfl

def frozenIntegralPrimeTo (F : Type) [Field F] [NumberField F]
    (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) (hcop : I ⊔ m = ⊤) :
    ClassFieldTheory.rayClassPrimeToIdeals (M F m hm) :=
  ⟨RayClassBridge.integralUnit F I hI,
    (RayClassBridge.integralUnit_mem_primeTo_iff F m hm I hI).mpr hcop⟩

def frozenIntegralRayClass (F : Type) [Field F] [NumberField F]
    (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) (hcop : I ⊔ m = ⊤) :
    ClassFieldTheory.RayClassGroup (M F m hm) :=
  QuotientGroup.mk (frozenIntegralPrimeTo F m hm I hI hcop)

def frozenRayValue (F : Type) [Field F] [NumberField F]
    (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (rho : ClassFieldTheory.RayClassGroup (M F m hm) →* ℂˣ)
    (I : Ideal (𝓞 F)) : ℂ :=
  if h : I ≠ ⊥ ∧ I ⊔ m = ⊤ then
    (rho (frozenIntegralRayClass F m hm I h.1 h.2) : ℂ)
  else 0

theorem frozenRayValue_of_primeTo (F : Type) [Field F] [NumberField F]
    (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (rho : ClassFieldTheory.RayClassGroup (M F m hm) →* ℂˣ)
    (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) (hcop : I ⊔ m = ⊤) :
    frozenRayValue F m hm rho I =
      (rho (frozenIntegralRayClass F m hm I hI hcop) : ℂ) := by
  simp [frozenRayValue, hI, hcop]

theorem frozenRayValue_of_not_primeTo (F : Type) [Field F] [NumberField F]
    (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (rho : ClassFieldTheory.RayClassGroup (M F m hm) →* ℂˣ)
    (I : Ideal (𝓞 F)) (hI : I = ⊥ ∨ I ⊔ m ≠ ⊤) :
    frozenRayValue F m hm rho I = 0 := by
  unfold frozenRayValue
  split_ifs with h
  · rcases hI with hI | hI
    · exact (h.1 hI).elim
    · exact (hI h.2).elim
  · rfl

theorem frozenRayValue_eq_zero_iff (F : Type) [Field F] [NumberField F]
    (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (rho : ClassFieldTheory.RayClassGroup (M F m hm) →* ℂˣ) (I : Ideal (𝓞 F)) :
    frozenRayValue F m hm rho I = 0 ↔ I = ⊥ ∨ I ⊔ m ≠ ⊤ := by
  unfold frozenRayValue
  split_ifs with h
  · simp only [Units.ne_zero, false_iff]
    exact not_or.mpr ⟨h.1, not_not.mpr h.2⟩
  · simp only [true_iff]
    tauto

@[simp] theorem frozenRayValue_top (F : Type) [Field F] [NumberField F]
    (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (rho : ClassFieldTheory.RayClassGroup (M F m hm) →* ℂˣ) :
    frozenRayValue F m hm rho ⊤ = 1 := by
  rw [frozenRayValue_of_primeTo F m hm rho ⊤ top_ne_bot (by simp)]
  have h : frozenIntegralRayClass F m hm ⊤ top_ne_bot (by simp) = 1 := by
    have h' : frozenIntegralPrimeTo F m hm ⊤ top_ne_bot (by simp) = 1 := by
      apply Subtype.ext
      exact RayClassBridge.integralUnit_top F top_ne_bot
    simp [frozenIntegralRayClass, h']
  simp [h]

theorem frozenRayValue_mul (F : Type) [Field F] [NumberField F]
    (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (rho : ClassFieldTheory.RayClassGroup (M F m hm) →* ℂˣ)
    (I J : Ideal (𝓞 F)) :
    frozenRayValue F m hm rho (I * J) =
      frozenRayValue F m hm rho I * frozenRayValue F m hm rho J := by
  have hc : I * J ⊔ m = ⊤ ↔ I ⊔ m = ⊤ ∧ J ⊔ m = ⊤ := by
    simp only [← Ideal.isCoprime_iff_sup_eq, IsCoprime.mul_left_iff]
  by_cases hI : I ≠ ⊥ ∧ I ⊔ m = ⊤
  · by_cases hJ : J ≠ ⊥ ∧ J ⊔ m = ⊤
    · have hIJ : I * J ≠ ⊥ := by simpa [Ideal.mul_eq_bot] using And.intro hI.1 hJ.1
      have hcIJ := hc.mpr ⟨hI.2, hJ.2⟩
      rw [frozenRayValue_of_primeTo F m hm rho (I * J) hIJ hcIJ,
        frozenRayValue_of_primeTo F m hm rho I hI.1 hI.2,
        frozenRayValue_of_primeTo F m hm rho J hJ.1 hJ.2]
      have hp : frozenIntegralPrimeTo F m hm (I * J) hIJ hcIJ =
          frozenIntegralPrimeTo F m hm I hI.1 hI.2 *
            frozenIntegralPrimeTo F m hm J hJ.1 hJ.2 := by
        apply Subtype.ext
        exact RayClassBridge.integralUnit_mul F I J hI.1 hJ.1 hIJ
      simp only [frozenIntegralRayClass, hp, QuotientGroup.mk_mul, map_mul, Units.val_mul]
    · have hzJ : J = ⊥ ∨ J ⊔ m ≠ ⊤ := by tauto
      have hzIJ : I * J = ⊥ ∨ I * J ⊔ m ≠ ⊤ := by
        rcases hzJ with hzJ | hzJ
        · left; simp [hzJ]
        · right; exact fun h => hzJ (hc.mp h).2
      rw [frozenRayValue_of_not_primeTo F m hm rho (I * J) hzIJ,
        frozenRayValue_of_not_primeTo F m hm rho J hzJ, mul_zero]
  · have hzI : I = ⊥ ∨ I ⊔ m ≠ ⊤ := by tauto
    have hzIJ : I * J = ⊥ ∨ I * J ⊔ m ≠ ⊤ := by
      rcases hzI with hzI | hzI
      · left; simp [hzI]
      · right; exact fun h => hzI (hc.mp h).1
    rw [frozenRayValue_of_not_primeTo F m hm rho (I * J) hzIJ,
      frozenRayValue_of_not_primeTo F m hm rho I hzI, zero_mul]

theorem frozenIntegralRayClass_span (F : Type) [Field F] [NumberField F]
    (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (α : 𝓞 F) (hα : α ≠ 0) (hcα : α - 1 ∈ m)
    (hI : Ideal.span {α} ≠ ⊥) (hcop : Ideal.span {α} ⊔ m = ⊤) :
    frozenIntegralRayClass F m hm (Ideal.span {α}) hI hcop = 1 := by
  apply (QuotientGroup.eq_one_iff _).mpr
  change RayClassBridge.integralUnit F (Ideal.span {α}) hI ∈
    ClassFieldTheory.rayPrincipalIdealSubgroup (M F m hm)
  apply Subgroup.subset_closure
  have hαF : (α : F) ≠ 0 := by exact_mod_cast hα
  let x : Fˣ := Units.mk0 (α : F) hαF
  refine ⟨x, ?_, ?_⟩
  · constructor
    · exact (RayClassBridge.integral_finite_ray_congruent_iff
        F m hm α hα x rfl).mpr hcα
    · simp only [M_infinitePart, Finset.notMem_empty, false_implies, implies_true]
  · apply Units.ext
    rw [coe_toPrincipalIdeal, RayClassBridge.integralUnit_val,
      FractionalIdeal.coeIdeal_span_singleton]
    rfl

theorem frozenRayValue_span (F : Type) [Field F] [NumberField F]
    (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (rho : ClassFieldTheory.RayClassGroup (M F m hm) →* ℂˣ)
    (α : 𝓞 F) (hα : α ≠ 0) (hcα : α - 1 ∈ m) :
    frozenRayValue F m hm rho (Ideal.span {α}) = 1 := by
  have hI : Ideal.span {α} ≠ ⊥ := fun h => hα (Ideal.span_singleton_eq_bot.mp h)
  have hcop := RayClassBridge.span_add_modulus_eq_top_of_sub_one_mem F m α hcα
  rw [frozenRayValue_of_primeTo F m hm rho _ hI hcop,
    frozenIntegralRayClass_span F m hm α hα hcα hI hcop, map_one, Units.val_one]

theorem M_le_iff (F : Type) [Field F] [NumberField F]
    (m n : Ideal (𝓞 F)) (hm : m ≠ ⊥) (hn : n ≠ ⊥) :
    M F m hm ≤ M F n hn ↔ n ≤ m := by
  rw [ClassFieldTheory.RayClassModulus.le_iff]
  simp only [M_finitePart, M_infinitePart, Finset.empty_subset, and_true]
  have hexp (v : HeightOneSpectrum (𝓞 F)) (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) :
      idealPrimeExponent v.asIdeal I =
        (Associates.mk v.asIdeal).count (Associates.mk I).factors :=
    (Ideal.count_associates_factors_eq hI v.isPrime v.ne_bot).symm
  simp only [hexp _ m hm, hexp _ n hn]
  constructor
  · intro h
    rw [← Ideal.iInf_maxPowDividing_eq hm, ← Ideal.iInf_maxPowDividing_eq hn]
    exact iInf_mono fun v => Ideal.pow_le_pow_right (h v)
  · intro h v
    apply Associates.count_le_count_of_le (Associates.mk_ne_zero.mpr hn)
      v.associates_irreducible
    exact Associates.mk_dvd_mk.mpr (Ideal.dvd_iff_le.mpr h)

def frozenRay (F : Type) [Field F] [NumberField F]
    (_htc : NumberField.IsTotallyComplex F)
    (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (rho : ClassFieldTheory.RayClassGroup (M F m hm) →* ℂˣ) :
    RayClassCharacter F m where
  toFun := frozenRayValue F m hm rho
  map_mul' := frozenRayValue_mul F m hm rho
  map_top' := frozenRayValue_top F m hm rho
  eq_zero_iff' := frozenRayValue_eq_zero_iff F m hm rho
  map_span' := fun α hα hcα _ => frozenRayValue_span F m hm rho α hα hcα

theorem frozenRay_apply (F : Type) [Field F] [NumberField F]
    (htc : NumberField.IsTotallyComplex F)
    (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (rho : ClassFieldTheory.RayClassGroup (M F m hm) →* ℂˣ)
    (I : Ideal (𝓞 F)) :
    frozenRay F htc m hm rho I =
      if h : I ≠ ⊥ ∧ I ⊔ m = ⊤ then
        (rho (frozenIntegralRayClass F m hm I h.1 h.2) : ℂ)
      else 0 := rfl

end
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Conductors.ModulusIdeal
section







open scoped NumberField Classical
open IsDedekindDomain
open DedekindZetaZeroFree
open GlobalClassFieldTheory.GlobalClassFields
noncomputable section
namespace DedekindZetaZeroFree.PrimitiveRay
variable {F : Type} [Field F] [NumberField F]

def kernelConductor (hc : NumberField.IsTotallyComplex F) (m : Ideal (𝓞 F))
    (hm : m ≠ ⊥) (η : RayClassCharacter F m) : ConductorialSubgroup F :=
  ⟨(RayClassBridge.ideleClassCharacter F hc m hm η).ker,
    ⟨ClassFieldTheory.GlobalClassFieldComparison.rayClassModulusToOriginal F
      (RayClassBridge.narrowIdealModulus F m hm),
      RayClassBridge.ideleClassCharacter_congruenceSubgroup_le_ker F hc m hm η⟩⟩

def modulusIdeal (s : HeightOneSpectrum (𝓞 F) →₀ ℕ) : Ideal (𝓞 F) :=
  ∏ v ∈ s.support, v.asIdeal ^ s v

theorem modulusIdeal_ne_bot (s : HeightOneSpectrum (𝓞 F) →₀ ℕ) : modulusIdeal s ≠ ⊥ := by
  exact Finset.prod_ne_zero_iff.mpr (fun v _ => pow_ne_zero _ v.ne_bot)

theorem modulusIdeal_count (s : HeightOneSpectrum (𝓞 F) →₀ ℕ) (v : HeightOneSpectrum (𝓞 F)) :
    FractionalIdeal.count F v (modulusIdeal s : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) = s v := by
  unfold modulusIdeal
  change FractionalIdeal.count F v ((FractionalIdeal.coeIdealHom (nonZeroDivisors (𝓞 F)) F) (∏ w ∈ s.support, w.asIdeal ^ s w)) = _
  rw [map_prod, FractionalIdeal.count_prod]
  · change (∑ i ∈ s.support, FractionalIdeal.count F v ((i.asIdeal ^ s i : Ideal (𝓞 F)) : FractionalIdeal (nonZeroDivisors (𝓞 F)) F)) = _
    simp only [FractionalIdeal.coeIdeal_pow, FractionalIdeal.count_pow,
      FractionalIdeal.count_maximal]
    by_cases hv : v ∈ s.support
    · rw [Finset.sum_eq_single_of_mem v hv]
      · simp
      · intro w _ hw
        simp [hw]
    · rw [Finsupp.notMem_support_iff.mp hv]
      apply Finset.sum_eq_zero
      intro w hw
      have hne : w ≠ v := fun h => hv (h ▸ hw)
      simp [hne]
  · intro w _
    exact FractionalIdeal.coeIdeal_ne_zero.mpr (pow_ne_zero _ w.ne_bot)

theorem modulusIdeal_M (s : HeightOneSpectrum (𝓞 F) →₀ ℕ) :
    (M F (modulusIdeal s) (modulusIdeal_ne_bot s)).finitePart = s := by
  ext v
  change Int.toNat (FractionalIdeal.count F v (modulusIdeal s : FractionalIdeal (nonZeroDivisors (𝓞 F)) F)) = s v
  rw [modulusIdeal_count, Int.toNat_natCast]

theorem modulusIdeal_le (s : HeightOneSpectrum (𝓞 F) →₀ ℕ) (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (hs : s ≤ (M F m hm).finitePart) : m ≤ modulusIdeal s := by
  apply (M_le_iff F _ _ (modulusIdeal_ne_bot s) hm).mp
  rw [ClassFieldTheory.RayClassModulus.le_iff]
  exact ⟨by rw [modulusIdeal_M]; exact fun v => hs v, by simp⟩

theorem kernel_defining (hc : NumberField.IsTotallyComplex F) (m : Ideal (𝓞 F))
    (hm : m ≠ ⊥) (η : RayClassCharacter F m) :
    (ClassFieldTheory.GlobalClassFieldComparison.rayClassModulusToOriginal F
      (M F (modulusIdeal (kernelConductor hc m hm η).narrowFiniteConductor)
        (modulusIdeal_ne_bot _))).congruenceSubgroup ≤
      (RayClassBridge.ideleClassCharacter F hc m hm η).ker := by
  letI := hc
  let H := kernelConductor hc m hm η
  obtain ⟨n, hn, he⟩ := H.exists_definingModulus_finitePart_eq_narrowFiniteConductor
  letI : IsEmpty (ClassFieldTheory.RayClassRealPlace F) :=
    ⟨fun v => (NumberField.InfinitePlace.not_isReal_iff_isComplex.mpr (hc.isComplex v.val)) v.property⟩
  have hMn : ClassFieldTheory.GlobalClassFieldComparison.rayClassModulusToOriginal F
      (M F (modulusIdeal H.narrowFiniteConductor) (modulusIdeal_ne_bot _)) = n := by
    apply RayClass.Modulus.ext
    · exact (modulusIdeal_M _).trans he.symm
    · exact Subsingleton.elim _ _
  change (ClassFieldTheory.GlobalClassFieldComparison.rayClassModulusToOriginal F
      (M F (modulusIdeal H.narrowFiniteConductor) (modulusIdeal_ne_bot _))).congruenceSubgroup ≤ H.1
  rw [hMn]
  exact hn

theorem kernel_bound (hc : NumberField.IsTotallyComplex F) (m : Ideal (𝓞 F))
    (hm : m ≠ ⊥) (η : RayClassCharacter F m) :
    m ≤ modulusIdeal (kernelConductor hc m hm η).narrowFiniteConductor := by
  apply modulusIdeal_le _ m hm
  exact (kernelConductor hc m hm η).narrowFiniteConductor_le
    (RayClassBridge.ideleClassCharacter_congruenceSubgroup_le_ker F hc m hm η)

theorem localTrivial (hc : NumberField.IsTotallyComplex F) (m : Ideal (𝓞 F))
    (hm : m ≠ ⊥) (η : RayClassCharacter F m) (v : HeightOneSpectrum (𝓞 F))
    (u : (v.adicCompletion F)ˣ)
    (hu : u ∈ ClassFieldTheory.rayLocalHigherUnitGroup v
      ((kernelConductor hc m hm η).narrowFiniteConductor v)) :
    RayClassBridge.ideleClassCharacter F hc m hm η
      (IdeleGroup.finitePlaceIdeleClass v u) = 1 := by
  apply (kernelConductor hc m hm η).narrowFiniteLocalConductorExponent_spec v
  refine ⟨u, ?_, rfl⟩
  rw [← ClassFieldTheory.rayLocalHigherUnitGroup_eq_rayClass,
    ← (kernelConductor hc m hm η).narrowFiniteConductor_apply_eq_narrowFiniteLocalConductorExponent]
  exact hu
end DedekindZetaZeroFree.PrimitiveRay

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Reciprocity.PrincipalLocalUnitRelation
section






namespace DedekindZetaZeroFree

noncomputable section
open scoped NumberField Classical
open IsDedekindDomain

def frozenPrincipalRayClass (F : Type) [Field F] [NumberField F]
    (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (α : 𝓞 F) (hα : α ≠ 0) (hcop : Ideal.span ({α} : Set (𝓞 F)) ⊔ m = ⊤) :
    ClassFieldTheory.RayClassGroup (M F m hm) :=
  frozenIntegralRayClass F m hm (Ideal.span {α})
    (by simpa only [ne_eq, Ideal.span_singleton_eq_bot] using hα) hcop

def frozenFinitePlaceRayClass (F : Type) [Field F] [NumberField F]
    (m : Ideal (𝓞 F)) (hm : m ≠ ⊥) (v : HeightOneSpectrum (𝓞 F)) :
    (v.adicCompletion F)ˣ →* ClassFieldTheory.RayClassGroup (M F m hm) :=
  (ClassFieldTheory.GlobalClassFieldComparison.rayClassGroupEquivOriginalIdele
      F (M F m hm)).symm.toMonoidHom.comp
    ((QuotientGroup.mk'
      (ClassFieldTheory.GlobalClassFieldComparison.rayClassModulusToOriginal
        F (M F m hm)).congruenceSubgroup).comp
      (IdeleGroup.finitePlaceIdeleClass v))

def frozenPrincipalLocalUnit (F : Type) [Field F] [NumberField F]
    (α : 𝓞 F) (hα : α ≠ 0) (v : HeightOneSpectrum (𝓞 F)) :
    (v.adicCompletion F)ˣ :=
  Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom
    (Units.mk0 (α : F) (by exact_mod_cast hα))

private theorem principalRay_count_idele (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (a : IdeleGroup F) :
    FractionalIdeal.count F v (IdeleGroup.fractionalIdeal a :
      FractionalIdeal (nonZeroDivisors (𝓞 F)) F) =
      (FiniteIdeleGroup.localOrder v (a.2 v)).toAdd := by
  exact (FractionalIdealGroup.count_factorization _ v).trans
    (FiniteIdeleGroup.valuationVector_apply _ _)

private theorem principalRay_single_ideal (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (x : (v.adicCompletion F)ˣ)
    (hx : (FiniteIdeleGroup.localOrder v x).toAdd = 0) :
    IdeleGroup.fractionalIdeal (IdeleGroup.finitePlaceIdele v x) = 1 := by
  apply FractionalIdealGroup.ext_count
  intro w
  rw [principalRay_count_idele, Units.val_one, FractionalIdeal.count_one]
  change (FiniteIdeleGroup.localOrder w
    (IdeleGroup.finiteComponent w (IdeleGroup.finitePlaceIdele v x))).toAdd = 0
  by_cases hw : w = v
  · subst w
    rwa [IdeleGroup.finitePlaceIdele_finiteComponent_same]
  · rw [IdeleGroup.finitePlaceIdele_finiteComponent_of_ne v w x hw]
    simp

private theorem principalRay_product_component (F : Type) [Field F] [NumberField F]
    (s : Finset (HeightOneSpectrum (𝓞 F)))
    (f : ∀ v : HeightOneSpectrum (𝓞 F), (v.adicCompletion F)ˣ)
    (w : HeightOneSpectrum (𝓞 F)) :
    IdeleGroup.finiteComponent w (∏ v ∈ s, IdeleGroup.finitePlaceIdele v (f v)) =
      if w ∈ s then f w else 1 := by
  classical
  rw [map_prod]
  by_cases hw : w ∈ s
  · rw [if_pos hw]
    rw [Finset.prod_eq_single_of_mem w hw]
    · exact IdeleGroup.finitePlaceIdele_finiteComponent_same w (f w)
    · intro v _ hv
      exact IdeleGroup.finitePlaceIdele_finiteComponent_of_ne v w (f v) hv.symm
  · rw [if_neg hw]
    apply Finset.prod_eq_one
    intro v hv
    exact IdeleGroup.finitePlaceIdele_finiteComponent_of_ne v w (f v)
      (fun h => hw (h.symm ▸ hv))

theorem rm_kummer_ray_principal_relation (F : Type) [Field F] [NumberField F]
    (htc : NumberField.IsTotallyComplex F)
    (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (α : 𝓞 F) (hα : α ≠ 0) (hcop : Ideal.span ({α} : Set (𝓞 F)) ⊔ m = ⊤) :
    frozenPrincipalRayClass F m hm α hα hcop =
      ∏ v ∈ (M F m hm).finitePart.support,
        (frozenFinitePlaceRayClass F m hm v (frozenPrincipalLocalUnit F α hα v))⁻¹ := by
  let x : Fˣ := Units.mk0 (α : F) (by exact_mod_cast hα)
  let p := IdeleGroup.principalIdele F x
  let s := (M F m hm).finitePart.support
  let b : IdeleGroup F := ∏ v ∈ s,
    IdeleGroup.finitePlaceIdele v (frozenPrincipalLocalUnit F α hα v)
  let a := p * b⁻¹
  let m' := ClassFieldTheory.GlobalClassFieldComparison.rayClassModulusToOriginal
    F (M F m hm)
  have hp : IdeleGroup.fractionalIdeal p =
      RayClassBridge.integralUnit F (Ideal.span {α})
        (by simpa only [ne_eq, Ideal.span_singleton_eq_bot] using hα) := by
    rw [IdeleGroup.fractionalIdeal_principalIdele]
    apply Units.ext
    rw [coe_toPrincipalIdeal, RayClassBridge.integralUnit_val,
      FractionalIdeal.coeIdeal_span_singleton]
    rfl
  have hpv (v : HeightOneSpectrum (𝓞 F)) :
      IdeleGroup.finiteComponent v p = frozenPrincipalLocalUnit F α hα v := by
    apply Units.ext
    rfl
  have hv (v : HeightOneSpectrum (𝓞 F)) (hvs : v ∈ s) :
      (FiniteIdeleGroup.localOrder v (frozenPrincipalLocalUnit F α hα v)).toAdd = 0 := by
    rw [← hpv]
    change (FiniteIdeleGroup.localOrder v (p.2 v)).toAdd = 0
    rw [← principalRay_count_idele, hp]
    exact (frozenIntegralPrimeTo F m hm (Ideal.span {α})
      (by simpa only [ne_eq, Ideal.span_singleton_eq_bot] using hα) hcop).property v hvs
  have hb : IdeleGroup.fractionalIdeal b = 1 := by
    dsimp [b]
    rw [map_prod]
    apply Finset.prod_eq_one
    intro v hvs
    exact principalRay_single_ideal F v _ (hv v hvs)
  have ha : a ∈ RayClass.idelePrimeToModulusSubgroup m' := by
    constructor
    · change a.1 ∈ m'.infiniteCongruenceSubgroup
      rw [RayClass.Modulus.mem_infiniteCongruenceSubgroup_iff]
      intro v hvm
      exact (Finset.notMem_empty v hvm).elim
    · intro v hvs
      change IdeleGroup.finiteComponent v a ∈ RayClass.localHigherUnitGroup v (m'.finitePart v)
      have hc := principalRay_product_component F s
        (frozenPrincipalLocalUnit F α hα) v
      change v ∈ s at hvs
      rw [if_pos hvs] at hc
      change IdeleGroup.finiteComponent v b = _ at hc
      change IdeleGroup.finiteComponent v (p * b⁻¹) ∈ _
      rw [map_mul, map_inv, hpv, hc, mul_inv_cancel]
      exact (RayClass.localHigherUnitGroup v (m'.finitePart v)).one_mem
  have hai : IdeleGroup.fractionalIdeal a = IdeleGroup.fractionalIdeal p := by
    dsimp [a]
    rw [map_mul, map_inv, hb, inv_one, mul_one]
  let Q : IdeleGroup F →* RayClass.RayClassGroup m' :=
    (QuotientGroup.mk' m'.congruenceSubgroup).comp
      (QuotientGroup.mk' (IdeleGroup.principalSubgroup F))
  let E := ClassFieldTheory.GlobalClassFieldComparison.rayClassGroupEquivOriginalIdele
    F (M F m hm)
  letI : CommGroup (RayClass.RayClassGroup m') :=
    { toGroup := inferInstance
      mul_comm := fun a b => E.symm.injective (by
        rw [map_mul, map_mul]
        exact mul_comm (E.symm a) (E.symm b)) }
  have hEa : E (frozenPrincipalRayClass F m hm α hα hcop) = Q a := by
    apply (RayClass.rayClassGroupEquivIdealRayClassGroup m').injective
    have hproj := GlobalClassFieldTheory.GlobalClassFields.rayClassGroupEquivIdealRayClassGroup_mk_primeTo
      m' ⟨a, ha⟩
    change (RayClass.rayClassGroupEquivIdealRayClassGroup m') (Q a) = _ at hproj
    rw [hproj]
    change (RayClass.rayClassGroupEquivIdealRayClassGroup m')
      ((RayClass.rayClassGroupEquivIdealRayClassGroup m').symm
        (ClassFieldTheory.GlobalClassFieldComparison.rayClassGroupEquivOriginal F (M F m hm)
          (frozenPrincipalRayClass F m hm α hα hcop))) = _
    rw [MulEquiv.apply_symm_apply]
    have ht : RayClass.primeToIdealMap m' ⟨a, ha⟩ =
        frozenIntegralPrimeTo F m hm (Ideal.span {α})
          (by simpa only [ne_eq, Ideal.span_singleton_eq_bot] using hα) hcop := by
      apply Subtype.ext
      exact hai.trans hp
    rw [RayClass.idealRayProjection, MonoidHom.comp_apply, ht]
    rfl
  have hQp : Q p = 1 := by
    have hp' : p ∈ IdeleGroup.principalSubgroup F := ⟨x, rfl⟩
    dsimp [Q]
    rw [(QuotientGroup.eq_one_iff p).mpr hp']
    exact map_one (QuotientGroup.mk' m'.congruenceSubgroup)
  apply E.injective
  rw [hEa]
  dsimp [a]
  rw [map_mul, hQp, one_mul, map_inv]
  dsimp [b]
  rw [map_prod, ← Finset.prod_inv_distrib, map_prod]
  apply Finset.prod_congr rfl
  intro v hvs
  rw [map_inv]
  congr 1
  change _ = E (E.symm (Q (IdeleGroup.finitePlaceIdele v
    (frozenPrincipalLocalUnit F α hα v))))
  exact (E.apply_symm_apply _).symm

end
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Characters.CongruenceCharacterDescent
section






open scoped NumberField Classical
open NumberField IsDedekindDomain

noncomputable section
namespace DedekindZetaZeroFree.PrimitiveRay

variable {F : Type} [Field F] [NumberField F]

private theorem cast_ray_mk
    {a b : ClassFieldTheory.RayClassModulus F} (h : a = b)
    (x : ClassFieldTheory.NumberFieldFractionalIdealGroup F)
    (ha : x ∈ ClassFieldTheory.rayClassPrimeToIdeals a)
    (hb : x ∈ ClassFieldTheory.rayClassPrimeToIdeals b) :
    (MulEquiv.cast (M := ClassFieldTheory.RayClassGroup) h)
      (QuotientGroup.mk (⟨x, ha⟩ : ClassFieldTheory.rayClassPrimeToIdeals a)) =
      QuotientGroup.mk (⟨x, hb⟩ : ClassFieldTheory.rayClassPrimeToIdeals b) := by
  cases h
  rfl

theorem rayDescent (hc : NumberField.IsTotallyComplex F)
    (Φ : IdeleClassGroup F →* ℂˣ)
    (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (hdefining :
      (ClassFieldTheory.GlobalClassFieldComparison.rayClassModulusToOriginal
        F (RayClassBridge.narrowIdealModulus F m hm)).congruenceSubgroup ≤ Φ.ker) :
    ∃ (ρ : ClassFieldTheory.RayClassGroup
          (RayClassBridge.narrowIdealModulus F m hm) →* ℂˣ)
      (ρ₀ : ClassFieldTheory.RayClassGroup (M F m hm) →* ℂˣ)
      (χ : RayClassCharacter F m),
      χ = frozenRay F hc m hm ρ₀ ∧
      (∀ I : Ideal (𝓞 F), χ I =
        if h : I ≠ ⊥ ∧ I ⊔ m = ⊤ then
          (ρ (RayClassBridge.integralRayClass F m hm I h.1 h.2) : ℂ)
        else 0) ∧
      (∀ c : IdeleClassGroup F,
        ρ ((ClassFieldTheory.GlobalClassFieldComparison.rayClassGroupEquivOriginalIdele
          F (RayClassBridge.narrowIdealModulus F m hm)).symm
            (QuotientGroup.mk'
              (ClassFieldTheory.GlobalClassFieldComparison.rayClassModulusToOriginal
                F (RayClassBridge.narrowIdealModulus F m hm)).congruenceSubgroup c)) = Φ c) ∧
      (∀ c : IdeleClassGroup F,
        RayClassBridge.ideleClassCharacter F hc m hm χ c = Φ c) := by
  let N := RayClassBridge.narrowIdealModulus F m hm
  let H := (ClassFieldTheory.GlobalClassFieldComparison.rayClassModulusToOriginal F N).congruenceSubgroup
  let e := ClassFieldTheory.GlobalClassFieldComparison.rayClassGroupEquivOriginalIdele F N
  let ρ : ClassFieldTheory.RayClassGroup N →* ℂˣ :=
    (QuotientGroup.lift H Φ hdefining).comp e.toMonoidHom
  letI : IsEmpty (ClassFieldTheory.RayClassRealPlace F) :=
    ⟨fun v => (NumberField.InfinitePlace.not_isReal_iff_isComplex.mpr
      (hc.isComplex v.val)) v.property⟩
  have hMN : M F m hm = N := by
    apply ClassFieldTheory.RayClassModulus.ext
    · rfl
    · exact Subsingleton.elim _ _
  let t : ClassFieldTheory.RayClassGroup (M F m hm) ≃*
      ClassFieldTheory.RayClassGroup N := MulEquiv.cast (M := ClassFieldTheory.RayClassGroup) hMN
  let ρ₀ := ρ.comp t.toMonoidHom
  let χ := frozenRay F hc m hm ρ₀
  have ht (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) (hcop : I ⊔ m = ⊤) :
      t (frozenIntegralRayClass F m hm I hI hcop) =
        RayClassBridge.integralRayClass F m hm I hI hcop := by
    exact cast_ray_mk hMN (RayClassBridge.integralUnit F I hI) _ _
  have heval (I : Ideal (𝓞 F)) : χ I =
      if h : I ≠ ⊥ ∧ I ⊔ m = ⊤ then
        (ρ (RayClassBridge.integralRayClass F m hm I h.1 h.2) : ℂ) else 0 := by
    rw [frozenRay_apply]
    split_ifs with h
    · change (ρ (t (frozenIntegralRayClass F m hm I h.1 h.2)) : ℂ) = _
      rw [ht]
    · rfl
  have hρ (c : IdeleClassGroup F) : ρ (e.symm (QuotientGroup.mk' H c)) = Φ c := by
    change (QuotientGroup.lift H Φ hdefining) (e (e.symm (QuotientGroup.mk' H c))) = _
    rw [e.apply_symm_apply]
    exact QuotientGroup.lift_mk' H hdefining c
  have hfrac : ρ.comp (QuotientGroup.mk'
      (ClassFieldTheory.rayPrincipalIdealSubgroupInPrimeTo N)) =
      RayClassBridge.fractionalCharacter F m hm χ := by
    apply RayClassBridge.fractionalCharacter_unique F m hm χ
    intro I hI hcop
    change (ρ (RayClassBridge.integralRayClass F m hm I hI hcop) : ℂ) = χ I
    rw [heval, dif_pos ⟨hI, hcop⟩]
  have hray : ρ = RayClassBridge.rayCharacter F hc m hm χ := by
    apply MonoidHom.ext
    intro c
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective
      (ClassFieldTheory.rayPrincipalIdealSubgroupInPrimeTo N) c
    have h := DFunLike.congr_fun hfrac a
    have h' := DFunLike.congr_fun (RayClassBridge.rayCharacter_comp_quotient F hc m hm χ) a
    exact h.trans h'.symm
  refine ⟨ρ, ρ₀, χ, rfl, heval, hρ, ?_⟩
  intro c
  change RayClassBridge.rayCharacter F hc m hm χ (e.symm (QuotientGroup.mk' H c)) = Φ c
  rw [← hray]
  exact hρ c

end DedekindZetaZeroFree.PrimitiveRay

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Conductors.ConductorKernel
section






open scoped NumberField Classical
open NumberField IsDedekindDomain
open GlobalClassFieldTheory.GlobalClassFields

noncomputable section
namespace DedekindZetaZeroFree.PrimitiveRay

variable {F : Type} [Field F] [NumberField F]

theorem conductorKernel (hc : NumberField.IsTotallyComplex F)
    (Φ : IdeleClassGroup F →ₜ* ℂˣ)
    (ho : ∃ n : ℕ, 0 < n ∧ ∀ c : IdeleClassGroup F, Φ c ^ n = 1) :
    ∃ (hclosed : IsClosed ((Φ.toMonoidHom.ker : Subgroup (IdeleClassGroup F)) :
        Set (IdeleClassGroup F)))
      (hfinite : Φ.toMonoidHom.ker.FiniteIndex)
      (m : Ideal (𝓞 F)) (hm : m ≠ ⊥),
      m = modulusIdeal (by
        letI := hfinite
        exact (ConductorialSubgroup.ofClosedFiniteIndex Φ.toMonoidHom.ker
          hclosed).narrowFiniteConductor) ∧
      (ClassFieldTheory.GlobalClassFieldComparison.rayClassModulusToOriginal
        F (RayClassBridge.narrowIdealModulus F m hm)).congruenceSubgroup ≤
          Φ.toMonoidHom.ker ∧
      (∀ v : HeightOneSpectrum (𝓞 F),
        IsLeast {k : ℕ | ∀ t : (v.adicCompletion F)ˣ,
          t ∈ ClassFieldTheory.rayLocalHigherUnitGroup v k →
            Φ (IdeleGroup.finitePlaceIdeleClass v t) = 1}
          ((RayClassBridge.narrowIdealModulus F m hm).finitePart v)) := by
  classical
  obtain ⟨n, hn, hpow⟩ := ho
  letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have hclosed : IsClosed ((Φ.toMonoidHom.ker : Subgroup (IdeleClassGroup F)) :
      Set (IdeleClassGroup F)) := by
    exact isClosed_singleton.preimage Φ.continuous
  have hrange : Φ.toMonoidHom.range ≤ rootsOfUnity n ℂ := by
    rintro _ ⟨c, rfl⟩
    exact (mem_rootsOfUnity n (Φ c)).mpr (hpow c)
  letI : Finite Φ.toMonoidHom.range :=
    Finite.of_injective (fun x : Φ.toMonoidHom.range =>
      (⟨x.val, hrange x.property⟩ : rootsOfUnity n ℂ))
      (fun x y h => Subtype.ext (congrArg (fun z : rootsOfUnity n ℂ => (z : ℂˣ)) h))
  have hfinite : Φ.toMonoidHom.ker.FiniteIndex := inferInstance
  letI := hfinite
  let H := ConductorialSubgroup.ofClosedFiniteIndex Φ.toMonoidHom.ker hclosed
  refine ⟨hclosed, hfinite, modulusIdeal H.narrowFiniteConductor,
    modulusIdeal_ne_bot _, rfl, ?_, ?_⟩
  · obtain ⟨a, ha, he⟩ := H.exists_definingModulus_finitePart_eq_narrowFiniteConductor
    letI : IsEmpty (ClassFieldTheory.RayClassRealPlace F) :=
      ⟨fun v => (NumberField.InfinitePlace.not_isReal_iff_isComplex.mpr
        (hc.isComplex v.val)) v.property⟩
    have heq : ClassFieldTheory.GlobalClassFieldComparison.rayClassModulusToOriginal F
        (RayClassBridge.narrowIdealModulus F (modulusIdeal H.narrowFiniteConductor)
          (modulusIdeal_ne_bot _)) = a := by
      apply RayClass.Modulus.ext
      · exact (modulusIdeal_M _).trans he.symm
      · exact Subsingleton.elim _ _
    rw [heq]
    exact ha
  · intro v
    change IsLeast {k : ℕ | ∀ t : (v.adicCompletion F)ˣ,
      t ∈ ClassFieldTheory.rayLocalHigherUnitGroup v k →
        Φ (IdeleGroup.finitePlaceIdeleClass v t) = 1}
      ((M F (modulusIdeal H.narrowFiniteConductor) (modulusIdeal_ne_bot _)).finitePart v)
    rw [modulusIdeal_M,
      H.narrowFiniteConductor_apply_eq_narrowFiniteLocalConductorExponent]
    constructor
    · intro t ht
      apply H.narrowFiniteLocalConductorExponent_spec v
      refine ⟨t, ?_, rfl⟩
      rwa [← ClassFieldTheory.rayLocalHigherUnitGroup_eq_rayClass]
    · intro k hk
      apply H.narrowFiniteLocalConductorExponent_le v
      rintro _ ⟨t, ht, rfl⟩
      change Φ (IdeleGroup.finitePlaceIdeleClass v t) = 1
      apply hk t
      rwa [ClassFieldTheory.rayLocalHigherUnitGroup_eq_rayClass]

end DedekindZetaZeroFree.PrimitiveRay

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Moduli.FinitePrimeProduct
section






namespace DedekindZetaZeroFree.KummerConductorProduct
noncomputable section
open scoped NumberField Classical
open IsDedekindDomain

theorem modulus_eq (F : Type) [Field F] [NumberField F]
    (hc : NumberField.IsTotallyComplex F) (c : ClassFieldTheory.RayClassModulus F) :
    M F (PrimitiveRay.modulusIdeal c.finitePart)
      (PrimitiveRay.modulusIdeal_ne_bot _) = c := by
  letI : IsEmpty (ClassFieldTheory.RayClassRealPlace F) :=
    ⟨fun v => (NumberField.InfinitePlace.not_isReal_iff_isComplex.mpr
      (hc.isComplex v.val)) v.property⟩
  apply ClassFieldTheory.RayClassModulus.ext
  · exact PrimitiveRay.modulusIdeal_M _
  · exact Subsingleton.elim _ _

end
end DedekindZetaZeroFree.KummerConductorProduct

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Kummer.Conductors.LeastConductor
section






namespace DedekindZetaZeroFree.KummerConductorLeast
noncomputable section
open scoped NumberField Classical

theorem publicIsAbelianConductor (F L : Type) [Field F] [NumberField F]
    [Field L] [NumberField L] [Algebra F L] [IsAbelianGalois F L]
    (hc : NumberField.IsTotallyComplex F) :
    ClassFieldTheory.IsAbelianConductor F L
      (ClassFieldTheory.GlobalClassFieldComparison.normConductorRayClassModulus F L) := by
  letI : IsEmpty (ClassFieldTheory.RayClassRealPlace F) :=
    ⟨fun v => (NumberField.InfinitePlace.not_isReal_iff_isComplex.mpr
      (hc.isComplex v.val)) v.property⟩
  have heq : (ClassFieldTheory.RayClassModulus.mk
      (GlobalClassFieldTheory.GlobalClassFields.ideleClassNormConductorialSubgroup
        (K := F) (L := L)).fullConductor.finitePart
      (GlobalClassFieldTheory.GlobalClassFields.ideleClassNormConductorialSubgroup
        (K := F) (L := L)).fullConductor.infinitePart) =
      ClassFieldTheory.GlobalClassFieldComparison.normConductorRayClassModulus F L := by
    apply ClassFieldTheory.RayClassModulus.ext
    · rfl
    · exact Subsingleton.elim _ _
  rw [← heq]
  exact ClassFieldTheory.normFullConductor_isAbelianConductor F L

end
end DedekindZetaZeroFree.KummerConductorLeast

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Ideals.TwoEndedPowerEnvelopeSums
section






namespace DedekindZetaZeroFree.LargeSieve.Sieve

open scoped NumberField Classical

private lemma absNorm_pos_of_ne_bot {F : Type*} [Field F] [NumberField F]
    {I : Ideal (𝓞 F)} (h : I ≠ ⊥) : (0 : ℝ) < (Ideal.absNorm I : ℝ) := by
  have h0 : Ideal.absNorm I ≠ 0 := fun hh => h (Ideal.absNorm_eq_zero_iff.mp hh)
  exact_mod_cast Nat.pos_of_ne_zero h0

private lemma one_le_absNorm_of_ne_bot {F : Type*} [Field F] [NumberField F]
    {I : Ideal (𝓞 F)} (h : I ≠ ⊥) : (1 : ℝ) ≤ (Ideal.absNorm I : ℝ) := by
  have h0 : Ideal.absNorm I ≠ 0 := fun hh => h (Ideal.absNorm_eq_zero_iff.mp hh)
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0

private lemma div_rpow_neg_half {x Y : ℝ} (hx : 0 < x) (hY : 0 < Y) :
    (x / Y) ^ (-(1 / 2 : ℝ)) = Y ^ (1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ)) := by
  rw [Real.div_rpow hx.le hY.le, Real.rpow_neg hY.le, div_inv_eq_mul, mul_comm]

private lemma div_rpow_neg_two {x Y : ℝ} (hx : 0 < x) (hY : 0 < Y) :
    (x / Y) ^ (-(2 : ℝ)) = Y ^ 2 * x ^ (-(2 : ℝ)) := by
  rw [Real.div_rpow hx.le hY.le, Real.rpow_neg hY.le, div_inv_eq_mul, Real.rpow_two, mul_comm]

noncomputable def nearScaled (F : Type*) [Field F] [NumberField F] (Y : ℝ)
    (I : Ideal (𝓞 F)) : ℝ :=
  if I ≠ ⊥ ∧ (Ideal.absNorm I : ℝ) ≤ Y then (Ideal.absNorm I : ℝ) ^ (-(1 / 2 : ℝ)) else 0

noncomputable def farScaled (F : Type*) [Field F] [NumberField F] (Y : ℝ)
    (I : Ideal (𝓞 F)) : ℝ :=
  if I ≠ ⊥ ∧ Y < (Ideal.absNorm I : ℝ) then (Ideal.absNorm I : ℝ) ^ (-(2 : ℝ)) else 0

noncomputable def nearPart (F : Type*) [Field F] [NumberField F] (Y : ℝ)
    (I : Ideal (𝓞 F)) : ℝ :=
  if I ≠ ⊥ ∧ (Ideal.absNorm I : ℝ) ≤ Y then ((Ideal.absNorm I : ℝ) / Y) ^ (-(1 / 2 : ℝ)) else 0

noncomputable def farPart (F : Type*) [Field F] [NumberField F] (Y : ℝ)
    (I : Ideal (𝓞 F)) : ℝ :=
  if I ≠ ⊥ ∧ Y < (Ideal.absNorm I : ℝ) then ((Ideal.absNorm I : ℝ) / Y) ^ (-(2 : ℝ)) else 0

private lemma nearPart_eq_mul (F : Type*) [Field F] [NumberField F] {Y : ℝ} (hY : 0 < Y)
    (I : Ideal (𝓞 F)) : nearPart F Y I = Y ^ (1 / 2 : ℝ) * nearScaled F Y I := by
  unfold nearPart nearScaled
  by_cases hc : I ≠ ⊥ ∧ (Ideal.absNorm I : ℝ) ≤ Y
  · rw [if_pos hc, if_pos hc]
    exact div_rpow_neg_half (absNorm_pos_of_ne_bot hc.1) hY
  · rw [if_neg hc, if_neg hc, mul_zero]

private lemma farPart_eq_mul (F : Type*) [Field F] [NumberField F] {Y : ℝ} (hY : 0 < Y)
    (I : Ideal (𝓞 F)) : farPart F Y I = Y ^ 2 * farScaled F Y I := by
  unfold farPart farScaled
  by_cases hc : I ≠ ⊥ ∧ Y < (Ideal.absNorm I : ℝ)
  · rw [if_pos hc, if_pos hc]
    exact div_rpow_neg_two (absNorm_pos_of_ne_bot hc.1) hY
  · rw [if_neg hc, if_neg hc, mul_zero]

theorem initial_two_ended_ideal_sum (F : Type*) [Field F] [NumberField F] :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ Y : ℝ, 0 < Y →
      ∀ g : Ideal (𝓞 F) → ℂ, g ⊥ = 0 →
        (∀ I : Ideal (𝓞 F), I ≠ ⊥ →
          ‖g I‖ ≤ if (Ideal.absNorm I : ℝ) ≤ Y then
            ((Ideal.absNorm I : ℝ) / Y) ^ (-(1 / 2 : ℝ))
          else ((Ideal.absNorm I : ℝ) / Y) ^ (-(2 : ℝ))) →
        Summable (fun I => ‖g I‖) ∧ Summable g ∧ (∑' I, ‖g I‖) ≤ B * Y := by
  classical
  obtain ⟨Bhalf, hBhalf0, hBhalf⟩ :=
    exists_ideal_inverse_power_initial_bound F (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨Btail, hBtail0, hBtail⟩ :=
    exists_filtered_ideal_inverse_power_tail_bound F 2 (by norm_num)
  have hsum2 : Summable (fun I : Ideal (𝓞 F) =>
      if I = ⊥ then (0 : ℝ) else (Ideal.absNorm I : ℝ) ^ (-(2 : ℝ))) :=
    summable_ideal_inverse_power F 2 (by norm_num)
  set Z2 : ℝ := ∑' I : Ideal (𝓞 F),
      (if I = ⊥ then (0 : ℝ) else (Ideal.absNorm I : ℝ) ^ (-(2 : ℝ))) with hZ2def
  have hZ2nn : 0 ≤ Z2 := by
    rw [hZ2def]
    exact tsum_nonneg fun I => by
      by_cases h : I = ⊥
      · simp [h]
      · simp only [h, if_false]
        exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  refine ⟨Bhalf + Btail + Z2, by linarith, ?_⟩
  intro Y hY g hg0 hg

  have hnearSummable : Summable (nearScaled F Y) := by
    refine summable_of_ne_finset_zero (s := (boundedNormIdeals F Y).filter (fun I => I ≠ ⊥)) ?_
    intro I hI
    by_cases h : I = ⊥
    · rw [nearScaled, if_neg (fun hc => hc.1 h)]
    · by_cases hle : (Ideal.absNorm I : ℝ) ≤ Y
      · exact absurd (by rw [Finset.mem_filter]; exact ⟨mem_boundedNormIdeals.mpr hle, h⟩) hI
      · rw [nearScaled, if_neg (fun hc => hle hc.2)]
  have hfarSummable : Summable (farScaled F Y) := by
    refine Summable.of_nonneg_of_le (g := farScaled F Y)
      (f := fun I : Ideal (𝓞 F) =>
        if I = ⊥ then (0 : ℝ) else (Ideal.absNorm I : ℝ) ^ (-(2 : ℝ)))
      (fun I => ?_) (fun I => ?_) hsum2
    · by_cases h : I = ⊥
      · rw [farScaled, if_neg (fun hc => hc.1 h)]
      · by_cases hlt : Y < (Ideal.absNorm I : ℝ)
        · rw [farScaled, if_pos ⟨h, hlt⟩]
          exact Real.rpow_nonneg (Nat.cast_nonneg _) _
        · rw [farScaled, if_neg (fun hc => hlt hc.2)]
    · by_cases h : I = ⊥
      · rw [farScaled, if_neg (fun hc => hc.1 h), if_pos h]
      · by_cases hlt : Y < (Ideal.absNorm I : ℝ)
        · rw [farScaled, if_pos ⟨h, hlt⟩, if_neg h]
        · rw [farScaled, if_neg (fun hc => hlt hc.2), if_neg h]
          exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hnearSummable' : Summable (nearPart F Y) := by
    have h := hnearSummable.mul_left (Y ^ (1 / 2 : ℝ))
    exact h.congr (fun I => (nearPart_eq_mul F hY I).symm)
  have hfarSummable' : Summable (farPart F Y) := by
    have h := hfarSummable.mul_left (Y ^ 2)
    exact h.congr (fun I => (farPart_eq_mul F hY I).symm)

  have hnearTsum : (∑' I : Ideal (𝓞 F), nearScaled F Y I)
      = ∑ I ∈ (boundedNormIdeals F Y).filter (fun I => I ≠ ⊥),
          (Ideal.absNorm I : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have hzero : ∀ I ∉ (boundedNormIdeals F Y).filter (fun I => I ≠ ⊥),
        nearScaled F Y I = 0 := by
      intro I hI
      by_cases h : I = ⊥
      · rw [nearScaled, if_neg (fun hc => hc.1 h)]
      · by_cases hle : (Ideal.absNorm I : ℝ) ≤ Y
        · exact absurd (by rw [Finset.mem_filter]; exact ⟨mem_boundedNormIdeals.mpr hle, h⟩) hI
        · rw [nearScaled, if_neg (fun hc => hle hc.2)]
    rw [tsum_eq_sum (f := nearScaled F Y)
      (s := (boundedNormIdeals F Y).filter (fun I => I ≠ ⊥)) hzero]
    exact Finset.sum_congr rfl fun I hI => by
      rw [nearScaled, if_pos ⟨(Finset.mem_filter.mp hI).2, mem_boundedNormIdeals.mp (Finset.mem_filter.mp hI).1⟩]

  have hhalf : Y ^ (1 / 2 : ℝ) * Y ^ (1 / 2 : ℝ) = Y := by
    rw [← Real.rpow_add hY, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
  have hYinv : Y ^ 2 * Y ^ (-1 : ℝ) = Y := by
    rw [Real.rpow_neg_one]
    field_simp
  have hbound : (∑' I : Ideal (𝓞 F), (nearPart F Y I + farPart F Y I))
      ≤ (Bhalf + Btail + Z2) * Y := by
    rw [Summable.tsum_add hnearSummable' hfarSummable',
      tsum_congr (fun I => nearPart_eq_mul F hY I), tsum_congr (fun I => farPart_eq_mul F hY I),
      tsum_mul_left, tsum_mul_left]
    by_cases hY1 : 1 ≤ Y
    · have hN : (∑' I : Ideal (𝓞 F), nearScaled F Y I) ≤ Bhalf * Y ^ (1 / 2 : ℝ) := by
        have h := hBhalf Y hY1
        rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
        rw [hnearTsum]
        exact h
      have hF : (∑' I : Ideal (𝓞 F), farScaled F Y I) ≤ Btail * Y ^ (-1 : ℝ) := by
        have h := hBtail Y (fun _ => True) hY1
        rw [show (1 : ℝ) - 2 = -1 by norm_num] at h
        exact (le_of_eq (tsum_congr fun I => by simp [farScaled])).trans h
      have hN' : Y ^ (1 / 2 : ℝ) * (∑' I : Ideal (𝓞 F), nearScaled F Y I) ≤ Bhalf * Y := by
        calc Y ^ (1 / 2 : ℝ) * (∑' I : Ideal (𝓞 F), nearScaled F Y I)
            ≤ Y ^ (1 / 2 : ℝ) * (Bhalf * Y ^ (1 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_left hN (Real.rpow_nonneg hY.le _)
          _ = Bhalf * (Y ^ (1 / 2 : ℝ) * Y ^ (1 / 2 : ℝ)) := by ring
          _ = Bhalf * Y := by rw [hhalf]
      have hF' : Y ^ 2 * (∑' I : Ideal (𝓞 F), farScaled F Y I) ≤ Btail * Y := by
        calc Y ^ 2 * (∑' I : Ideal (𝓞 F), farScaled F Y I)
            ≤ Y ^ 2 * (Btail * Y ^ (-1 : ℝ)) :=
              mul_le_mul_of_nonneg_left hF (by positivity)
          _ = Btail * (Y ^ 2 * Y ^ (-1 : ℝ)) := by ring
          _ = Btail * Y := by rw [hYinv]
      linarith [hN', hF', mul_nonneg hZ2nn hY.le]
    · have hYlt : Y < 1 := lt_of_not_ge hY1
      have hN : (∑' I : Ideal (𝓞 F), nearScaled F Y I) = 0 := by
        have hzero : ∀ I : Ideal (𝓞 F), nearScaled F Y I = 0 := by
          intro I
          by_cases h : I = ⊥
          · rw [nearScaled, if_neg (fun hc => hc.1 h)]
          · have hlt : ¬ ((Ideal.absNorm I : ℝ) ≤ Y) := by
              have := one_le_absNorm_of_ne_bot h
              linarith
            rw [nearScaled, if_neg (fun hc => hlt hc.2)]
        rw [tsum_eq_sum (f := nearScaled F Y) (s := ∅) (fun I _ => hzero I)]
        simp
      have hF : (∑' I : Ideal (𝓞 F), farScaled F Y I) = Z2 := by
        rw [hZ2def]
        refine tsum_congr fun I => ?_
        by_cases h : I = ⊥
        · rw [farScaled, if_neg (fun hc => hc.1 h)]; simp [h]
        · have hlt : Y < (Ideal.absNorm I : ℝ) :=
            lt_of_lt_of_le hYlt (one_le_absNorm_of_ne_bot h)
          rw [farScaled, if_pos ⟨h, hlt⟩, if_neg h]
      have hF' : Y ^ 2 * (∑' I : Ideal (𝓞 F), farScaled F Y I) ≤ Z2 * Y := by
        rw [hF]
        have hY2 : Y ^ 2 ≤ Y := by nlinarith [hY, hYlt]
        calc Y ^ 2 * Z2 ≤ Y * Z2 := mul_le_mul_of_nonneg_right hY2 hZ2nn
          _ = Z2 * Y := by ring
      have hN' : Y ^ (1 / 2 : ℝ) * (∑' I : Ideal (𝓞 F), nearScaled F Y I) = 0 := by
        rw [hN, mul_zero]
      have hrest : 0 ≤ (Bhalf + Btail) * Y := mul_nonneg (by linarith) hY.le
      linarith [hN', hF', hrest]

  have hnearnn : ∀ I : Ideal (𝓞 F), 0 ≤ nearPart F Y I := by
    intro I
    by_cases hc : I ≠ ⊥ ∧ (Ideal.absNorm I : ℝ) ≤ Y
    · rw [nearPart, if_pos hc]
      exact Real.rpow_nonneg (div_nonneg (le_of_lt (absNorm_pos_of_ne_bot hc.1)) hY.le) _
    · rw [nearPart, if_neg hc]
  have hfarnn : ∀ I : Ideal (𝓞 F), 0 ≤ farPart F Y I := by
    intro I
    by_cases hc : I ≠ ⊥ ∧ Y < (Ideal.absNorm I : ℝ)
    · rw [farPart, if_pos hc]
      exact Real.rpow_nonneg (div_nonneg (le_of_lt (absNorm_pos_of_ne_bot hc.1)) hY.le) _
    · rw [farPart, if_neg hc]
  have henv : ∀ I : Ideal (𝓞 F), ‖g I‖ ≤ nearPart F Y I + farPart F Y I := by
    intro I
    by_cases h : I = ⊥
    · rw [h, hg0, norm_zero, nearPart, if_neg (fun hc => hc.1 rfl), farPart,
        if_neg (fun hc => hc.1 rfl)]
      simp
    · by_cases hle : (Ideal.absNorm I : ℝ) ≤ Y
      · have hthis := hg I h
        rw [if_pos hle] at hthis
        have hfar : farPart F Y I = 0 := if_neg (fun hc => not_lt_of_ge hle hc.2)
        rw [nearPart, if_pos ⟨h, hle⟩, hfar, add_zero]
        exact hthis
      · have hthis := hg I h
        rw [if_neg hle] at hthis
        have hnear : nearPart F Y I = 0 := if_neg (fun hc => hle hc.2)
        rw [farPart, if_pos ⟨h, lt_of_not_ge hle⟩, hnear, zero_add]
        exact hthis
  have key : ∀ u : Finset (Ideal (𝓞 F)), ∑ I ∈ u, ‖g I‖ ≤ (Bhalf + Btail + Z2) * Y := by
    intro u
    calc ∑ I ∈ u, ‖g I‖ ≤ ∑ I ∈ u, (nearPart F Y I + farPart F Y I) :=
          Finset.sum_le_sum fun I _ => henv I
      _ ≤ ∑' I : Ideal (𝓞 F), (nearPart F Y I + farPart F Y I) :=
          Summable.sum_le_tsum u (fun I _ => add_nonneg (hnearnn I) (hfarnn I))
            (hnearSummable'.add hfarSummable')
      _ ≤ (Bhalf + Btail + Z2) * Y := hbound
  have hnorm : Summable (fun I : Ideal (𝓞 F) => ‖g I‖) :=
    summable_of_sum_le (fun I => norm_nonneg _) key
  exact ⟨hnorm, Summable.of_norm hnorm, Real.tsum_le_of_sum_le (fun I => norm_nonneg _) key⟩

end DedekindZetaZeroFree.LargeSieve.Sieve

end

-- Begin source: DedekindZetaZeroFree.Theta.Profiles.AnnularTransformIdealMass
section








namespace DedekindZetaZeroFree.LargeSieve.Sieve

open scoped NumberField Classical ContDiff

theorem initial_annular_transform_mass
    (F : Type) [Field F] [NumberField F]
    (hTC : NumberField.IsTotallyComplex F) :
    let D : ℝ := (|NumberField.discr F| : ℤ)
    let r : ℕ := NumberField.InfinitePlace.nrComplexPlaces F
    let h : ℝ → ℂ := fun x => (DedekindZetaZeroFree.LargeSieve.Vendor.annularWeight x : ℂ)
    ∃ B : ℝ, 0 ≤ B ∧ ∀ Y : ℝ, 0 < Y →
      ∀ v : Ideal (𝓞 F) → ℂ, (∀ I, ‖v I‖ ≤ 1) →
        let g : Ideal (𝓞 F) → ℂ := fun I =>
          if I = ⊥ then 0 else
            v I * DedekindZetaZeroFree.LargeSieve.fieldTransform D r h ((Ideal.absNorm I : ℝ) / Y)
        Summable (fun I => ‖g I‖) ∧ Summable g ∧ (∑' I, ‖g I‖) ≤ B * Y := by
  classical
  letI : NumberField.IsTotallyComplex F := hTC

  have hD : (0 : ℝ) < ((|NumberField.discr F| : ℤ) : ℝ) := by
    have hne : NumberField.discr F ≠ 0 := NumberField.discr_ne_zero F
    have hpos : (0 : ℤ) < |NumberField.discr F| := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast Int.natAbs_pos.mpr hne
    exact_mod_cast hpos

  have hr : 1 ≤ NumberField.InfinitePlace.nrComplexPlaces F := by
    have hfr : 0 < Module.finrank ℚ F := Module.finrank_pos
    have h2 := NumberField.IsTotallyComplex.finrank F
    omega

  have hh : ContDiff ℝ ∞ (fun x : ℝ => (DedekindZetaZeroFree.LargeSieve.Vendor.annularWeight x : ℂ)) := by
    simpa [Function.comp_def] using
      (Complex.ofRealCLM.contDiff (n := ∞)).comp DedekindZetaZeroFree.LargeSieve.Vendor.annularWeight_contDiff
  have hhc : HasCompactSupport (fun x : ℝ => (DedekindZetaZeroFree.LargeSieve.Vendor.annularWeight x : ℂ)) := by
    have hsupp : Function.support (fun x : ℝ => (DedekindZetaZeroFree.LargeSieve.Vendor.annularWeight x : ℂ))
        = Function.support DedekindZetaZeroFree.LargeSieve.Vendor.annularWeight := by
      ext x; simp [Function.mem_support]
    have hts : tsupport (fun x : ℝ => (DedekindZetaZeroFree.LargeSieve.Vendor.annularWeight x : ℂ))
        = tsupport DedekindZetaZeroFree.LargeSieve.Vendor.annularWeight := by
      simp only [tsupport, hsupp]
    simpa [HasCompactSupport, hts] using DedekindZetaZeroFree.LargeSieve.Vendor.annularWeight_hasCompactSupport

  obtain ⟨C, hCpos, hCle, hCge⟩ :=
    DedekindZetaZeroFree.LargeSieve.fieldTransform_euler_two_ended_bound
      ((|NumberField.discr F| : ℤ) : ℝ) (NumberField.InfinitePlace.nrComplexPlaces F)
      (fun x : ℝ => (DedekindZetaZeroFree.LargeSieve.Vendor.annularWeight x : ℂ)) hD hr hh hhc 0 2 (1 / 2)
      (by norm_num)
  obtain ⟨Bc, hBcnonneg, hBc⟩ := initial_two_ended_ideal_sum F
  dsimp only
  refine ⟨C * Bc, mul_nonneg hCpos.le hBcnonneg, ?_⟩
  intro Y hY v hv
  set T : ℝ → ℂ := DedekindZetaZeroFree.LargeSieve.fieldTransform ((|NumberField.discr F| : ℤ) : ℝ)
      (NumberField.InfinitePlace.nrComplexPlaces F)
      (fun x : ℝ => (DedekindZetaZeroFree.LargeSieve.Vendor.annularWeight x : ℂ)) with hTdef
  have hCnorm : ‖(C : ℂ)‖ = C := by
    have h : ‖((C : ℂ))‖ ^ 2 = C ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_ofReal]; ring
    have h2 : 0 ≤ ‖((C : ℂ))‖ := norm_nonneg _
    nlinarith [h, hCpos, h2]
  have hCinvnorm : ‖((C : ℂ))⁻¹‖ = C⁻¹ := by rw [norm_inv, hCnorm]
  have hCne : (C : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hCpos)

  have hb1 : ∀ x : ℝ, 0 < x → x ≤ 1 → ‖T x‖ ≤ C * x ^ (-(1 / 2 : ℝ)) := by
    intro x hx hx1
    have h := hCle x hx hx1
    simp only [DedekindZetaZeroFree.LargeSieve.Vendor.EulerIter_zero, ← hTdef] at h
    exact h
  have hb2 : ∀ x : ℝ, 1 ≤ x → ‖T x‖ ≤ C * x ^ (-(2 : ℝ)) := by
    intro x hx
    have h := hCge x hx
    simp only [DedekindZetaZeroFree.LargeSieve.Vendor.EulerIter_zero, ← hTdef] at h
    exact h
  let gfun : Ideal (𝓞 F) → ℂ := fun I =>
    if I = ⊥ then (0 : ℂ) else v I * T ((Ideal.absNorm I : ℝ) / Y)
  change Summable (fun I : Ideal (𝓞 F) => ‖gfun I‖) ∧ Summable gfun ∧
    (∑' I : Ideal (𝓞 F), ‖gfun I‖) ≤ (C * Bc) * Y
  have hgfun_bot : gfun ⊥ = 0 := by simp [gfun]

  have hkey : ∀ I : Ideal (𝓞 F), I ≠ ⊥ →
      ‖(C : ℂ)⁻¹ * gfun I‖ ≤
        (if (Ideal.absNorm I : ℝ) ≤ Y then ((Ideal.absNorm I : ℝ) / Y) ^ (-(1 / 2 : ℝ))
         else ((Ideal.absNorm I : ℝ) / Y) ^ (-(2 : ℝ))) := by
    intro I hI
    have hgI : gfun I = v I * T ((Ideal.absNorm I : ℝ) / Y) := by simp [gfun, hI]
    have hNI : (Ideal.absNorm I : ℝ) ≠ 0 := by
      exact_mod_cast (show Ideal.absNorm I ≠ 0 from fun h0 =>
        hI (Ideal.absNorm_eq_zero_iff.mp h0))
    simp only [hgI, norm_mul, hCinvnorm]
    set x : ℝ := (Ideal.absNorm I : ℝ) / Y with hxdef
    have hxpos : 0 < x := by
      rw [hxdef]
      exact div_pos (lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hNI)) hY
    have hbnd : ‖v I‖ * ‖T x‖ ≤
        C * (if (Ideal.absNorm I : ℝ) ≤ Y then x ^ (-(1 / 2 : ℝ))
             else x ^ (-(2 : ℝ))) := by
      by_cases hcase : (Ideal.absNorm I : ℝ) ≤ Y
      · have hx1 : x ≤ 1 := by rw [hxdef, div_le_one hY]; exact hcase
        rw [if_pos hcase]
        calc ‖v I‖ * ‖T x‖ ≤ 1 * (C * x ^ (-(1 / 2 : ℝ))) :=
              mul_le_mul (hv I) (hb1 x hxpos hx1) (norm_nonneg _) (by norm_num)
          _ = C * x ^ (-(1 / 2 : ℝ)) := by ring
      · have hx1 : 1 ≤ x := by
          rw [hxdef, le_div_iff₀ hY]; linarith [not_le.mp hcase]
        rw [if_neg hcase]
        calc ‖v I‖ * ‖T x‖ ≤ 1 * (C * x ^ (-(2 : ℝ))) :=
              mul_le_mul (hv I) (hb2 x hx1) (norm_nonneg _) (by norm_num)
          _ = C * x ^ (-(2 : ℝ)) := by ring
    calc C⁻¹ * (‖v I‖ * ‖T x‖)
        ≤ C⁻¹ * (C * (if (Ideal.absNorm I : ℝ) ≤ Y then x ^ (-(1 / 2 : ℝ))
                       else x ^ (-(2 : ℝ)))) :=
          mul_le_mul_of_nonneg_left hbnd (inv_nonneg.mpr hCpos.le)
      _ = (if (Ideal.absNorm I : ℝ) ≤ Y then x ^ (-(1 / 2 : ℝ))
           else x ^ (-(2 : ℝ))) := by
          rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hCpos), one_mul]
  obtain ⟨hsum1, hsum2, hle2⟩ :=
    hBc Y hY (fun I : Ideal (𝓞 F) => (C : ℂ)⁻¹ * gfun I) (by simp [hgfun_bot]) hkey
  have hnorm_eq : ∀ I : Ideal (𝓞 F), ‖gfun I‖ = C * ‖(C : ℂ)⁻¹ * gfun I‖ := by
    intro I
    have h1 : gfun I = (C : ℂ) * ((C : ℂ)⁻¹ * gfun I) :=
      (mul_inv_cancel_left₀ hCne (gfun I)).symm
    calc ‖gfun I‖ = ‖(C : ℂ) * ((C : ℂ)⁻¹ * gfun I)‖ := congrArg (fun z : ℂ => ‖z‖) h1
      _ = ‖(C : ℂ)‖ * ‖(C : ℂ)⁻¹ * gfun I‖ := norm_mul _ _
      _ = C * ‖(C : ℂ)⁻¹ * gfun I‖ := by rw [hCnorm]
  refine ⟨?_, ?_, ?_⟩
  · have h := hsum1.mul_left C
    exact h.congr (fun I => (hnorm_eq I).symm)
  · have h := hsum2.mul_left (C : ℂ)
    exact h.congr (fun I => mul_inv_cancel_left₀ hCne (gfun I))
  · calc (∑' I : Ideal (𝓞 F), ‖gfun I‖)
        = ∑' I : Ideal (𝓞 F), C * ‖(C : ℂ)⁻¹ * gfun I‖ :=
          tsum_congr (fun I => hnorm_eq I)
      _ = C * ∑' I : Ideal (𝓞 F), ‖(C : ℂ)⁻¹ * gfun I‖ := tsum_mul_left
      _ ≤ C * (Bc * Y) := mul_le_mul_of_nonneg_left hle2 hCpos.le
      _ = (C * Bc) * Y := by ring

end DedekindZetaZeroFree.LargeSieve.Sieve

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Kummer.CofiniteResiduePowerDetection
section










section

open scoped NumberField
open IsDedekindDomain

namespace DedekindZetaZeroFree.Detector.FrequencyLocalPower

theorem global_power_of_cofinite_local_power
    (F : Type) [Field F] [NumberField F] (n : ℕ+)
    (hn : ((n : ℕ) : F) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) F).Nonempty) (b : Fˣ)
    (hbad : {v : HeightOneSpectrum (𝓞 F) |
      Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom b ∉
        (powMonoidHom (n : ℕ) :
          (v.adicCompletion F)ˣ →* (v.adicCompletion F)ˣ).range}.Finite) :
    b ∈ (powMonoidHom (n : ℕ) : Fˣ →* Fˣ).range := by
  let E := KummerTheory.chosenSimpleKummerExtension F n hn b
  letI : FiniteDimensional F E :=
    KummerTheory.chosenSimpleKummerExtension_finiteDimensional F n hn b
  letI : IsAbelianGalois F E :=
    KummerTheory.chosenSimpleKummerExtension_isAbelianGalois F n hn hmu b
  letI : NumberField E := NumberField.of_module_finite F E
  have hfin : {v : HeightOneSpectrum (𝓞 F) |
      ¬ FinitePlaceSplitsCompletelyInExtension (K := F) (E := E) v}.Finite := by
    apply hbad.subset
    intro v hv
    by_contra hpower
    have hp : Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom b ∈
        (powMonoidHom (n : ℕ) : (v.adicCompletion F)ˣ →* (v.adicCompletion F)ˣ).range :=
      Classical.not_not.mp hpower
    exact hv ((finitePlaceSplitsCompletely_iff_inExtension (K := F) (E := E) v).mp
      (KummerTheory.chosenSimpleKummerExtension_finitePlaceSplitsCompletely_of_mem_nthPowerSubgroup
        n hn hmu b v hp))
  have hdim : Module.finrank F E = 1 :=
    GlobalClassFieldTheory.Cohomology.finrank_eq_one_of_finite_nonSplittingPlaces F E hfin
  have hsurj : Function.Surjective (algebraMap F E) :=
    (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hdim).2
  let β : Eˣ := KummerTheory.chosenSimpleKummerRootUnit F n hn b
  obtain ⟨a, ha⟩ := hsurj (β : E)
  have ha0 : a ≠ 0 := by
    intro h
    exact β.ne_zero (by simpa only [h, map_zero] using ha.symm)
  let aunit : Fˣ := Units.mk0 a ha0
  have hpow : aunit ^ (n : ℕ) = b := by
    apply Units.ext
    apply (FaithfulSMul.algebraMap_injective F E)
    have hr := congrArg (fun z : Eˣ => (z : E))
      (KummerTheory.chosenSimpleKummerRootUnit_pow F n hn b)
    change (algebraMap F E) (a ^ (n : ℕ)) = (algebraMap F E) (b : F)
    rw [map_pow, ha]
    exact hr
  exact ⟨aunit, hpow⟩

end DedekindZetaZeroFree.Detector.FrequencyLocalPower

end

section

open scoped ValuativeRel

namespace DedekindZetaZeroFree.Detector.FrequencyTamePower

open KummerTheory LocalFieldTheory LocalClassFieldTheory.Kummer
open LocalFieldTheory.IsNonarchimedeanLocalField

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

theorem local_power_of_tame_symbol_one (n : ℕ+)
    (hn : ValuativeRel.valuation K ((n : ℕ) : K) = 1)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) (u : 𝒪[K]ˣ)
    (hu : localTamePowerResidueSymbol K n hn hmu u = 1) :
    integerUnitsToFieldUnits K u ∈ (powMonoidHom (n : ℕ) : Kˣ →* Kˣ).range := by
  apply (localHilbertSymbol_left_kernel K n
    (natCast_ne_zero_of_valuation_eq_one K n hn) hmu _).mp
  intro b
  rw [localHilbertSymbol_tame_formula K n hn hmu, hu, one_zpow]

theorem local_power_of_residue_symbol_one (n : ℕ+)
    (hn : ValuativeRel.valuation K ((n : ℕ) : K) = 1)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) (u : 𝒪[K]ˣ)
    (hu : letI : Fintype 𝓀[K] := Fintype.ofFinite _
      AlgebraicNumberTheory.PowerResidueSymbols.finiteFieldPowerResidueSymbol
        𝓀[K] n
        (by rw [← Nat.card_eq_fintype_card]
            exact dvd_residueCard_sub_one_of_primitiveRoots K n hn hmu)
        (integerUnitsToResidueUnits K u) = 1) :
    integerUnitsToFieldUnits K u ∈ (powMonoidHom (n : ℕ) : Kˣ →* Kˣ).range := by
  apply local_power_of_tame_symbol_one K n hn hmu u
  apply (localNthRootsReductionEquiv K n hn hmu).injective
  rw [map_one, localNthRootsReductionEquiv_localTamePowerResidueSymbol]
  exact hu

theorem local_power_of_residue_power_one (n : ℕ+)
    (hn : ValuativeRel.valuation K ((n : ℕ) : K) = 1)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) (u : 𝒪[K]ˣ)
    (hu : (integerUnitsToResidueUnits K u) ^
      ((Nat.card 𝓀[K] - 1) / (n : ℕ)) = 1) :
    integerUnitsToFieldUnits K u ∈ (powMonoidHom (n : ℕ) : Kˣ →* Kˣ).range := by
  apply local_power_of_residue_symbol_one K n hn hmu u
  letI : Fintype 𝓀[K] := Fintype.ofFinite _
  apply Subtype.ext
  change (integerUnitsToResidueUnits K u) ^
    ((Fintype.card 𝓀[K] - 1) / (n : ℕ)) = 1
  simpa only [Nat.card_eq_fintype_card] using hu

end DedekindZetaZeroFree.Detector.FrequencyTamePower

end

section

open scoped NumberField ValuativeRel NNReal
open IsDedekindDomain NumberField
open GlobalClassFieldTheory.Reciprocity
open LocalFieldTheory LocalFieldTheory.IsNonarchimedeanLocalField

namespace DedekindZetaZeroFree.Detector.FrequencyCompletionResidue

noncomputable section

variable (F : Type) [Field F] [NumberField F]

theorem local_power_of_valuation_residue (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) F).Nonempty)
    (v : HeightOneSpectrum (𝓞 F)) (b : Fˣ)
    (hb : v.valuation F (b : F) = 1)
    (hn : v.valuation F ((n : ℕ) : F) = 1)
    (hr : v.valuation F ((b : F) ^ ((Ideal.absNorm v.asIdeal - 1) / (n : ℕ)) - 1) < 1) :
    Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom b ∈
      (powMonoidHom (n : ℕ) : (v.adicCompletion F)ˣ →* (v.adicCompletion F)ˣ).range := by
  let a := NumberField.HeightOneSpectrum.adicAbv F v
  let C := a.Completion
  letI : Valued C ℝ≥0 := finitePlaceArtinCompletionValued a (HeightOneSpectrum.isNonarchimedean_adicAbv F v)
  letI : ValuativeRel C := finitePlaceLocalArtinCompletionValuativeRel v
  letI : IsNonarchimedeanLocalField C := finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField v
  let ν : Valuation C ℝ≥0 := Valued.v
  letI : ν.Compatible := Valuation.Compatible.ofValuation ν
  have hnorm (x : F) : ‖algebraMap F C x‖ = a x := by
    exact AbsoluteValue.completionAbsoluteValue_coe a x
  have hbnorm : ‖algebraMap F C (b : F)‖ = 1 := by
    rw [hnorm, HeightOneSpectrum.adicAbv_def, hb]
    simp
  let y := Units.map (algebraMap F C).toMonoidHom b
  let u : 𝒪[C]ˣ := {
    val := ⟨(y : C), by
      rw [finitePlaceCompletion_mem_integers_iff_norm_le_one a (HeightOneSpectrum.isNonarchimedean_adicAbv F v)]
      exact hbnorm.le⟩
    inv := ⟨((y : C)⁻¹), by
      rw [finitePlaceCompletion_mem_integers_iff_norm_le_one a (HeightOneSpectrum.isNonarchimedean_adicAbv F v), norm_inv]
      change ‖algebraMap F C (b : F)‖⁻¹ ≤ 1
      rw [hbnorm, inv_one]⟩
    val_inv := by apply Subtype.ext; exact mul_inv_cancel₀ y.ne_zero
    inv_val := by apply Subtype.ext; exact inv_mul_cancel₀ y.ne_zero }
  have hnC : ValuativeRel.valuation C ((n : ℕ) : C) = 1 := by
    rw [← (ValuativeRel.valuation C).map_one, ← (ValuativeRel.valuation C).veq_iff_eq]
    rw [ν.veq_iff_eq]
    change ‖((n : ℕ) : C)‖₊ = ‖(1 : C)‖₊
    apply NNReal.eq
    simp only [coe_nnnorm, norm_one]
    rw [← map_natCast (algebraMap F C), hnorm, HeightOneSpectrum.adicAbv_def, hn]
    simp
  have hmuC : (primitiveRoots (n : ℕ) C).Nonempty := by
    obtain ⟨ζ, hζ⟩ := hmu
    exact ⟨algebraMap F C ζ, (mem_primitiveRoots n.pos).mpr
      (((mem_primitiveRoots n.pos).mp hζ).map_of_injective (algebraMap F C).injective)⟩
  have hcard : Nat.card 𝓀[C] = Ideal.absNorm v.asIdeal := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    exact finitePlaceCompletion_residueField_card v
  let k := (Ideal.absNorm v.asIdeal - 1) / (n : ℕ)
  have hu : integerUnitsToResidueUnits C u ^ k = 1 := by
    rw [← map_pow, integerUnitsToResidueUnits_eq_one_iff_mem_principalUnits_one, mem_principalUnits_iff, pow_one]
    apply (Valuation.mem_maximalIdeal_iff C (ValuativeRel.valuation C)).mpr
    rw [← (ValuativeRel.valuation C).vlt_one_iff, ν.vlt_one_iff]
    change ‖(((u ^ k : 𝒪[C]ˣ) : 𝒪[C]) : C) - 1‖₊ < 1
    change ‖algebraMap F C (b : F) ^ k - 1‖₊ < 1
    rw [← map_pow, ← map_one (algebraMap F C), ← map_sub]
    change ‖algebraMap F C ((b : F) ^ k - 1)‖ < 1
    rw [hnorm, HeightOneSpectrum.adicAbv_def]
    exact (WithZeroMulInt.toNNReal_lt_one_iff (HeightOneSpectrum.one_lt_absNorm_nnreal v)).mpr hr
  have hp := FrequencyTamePower.local_power_of_residue_power_one C n hnC hmuC u (by simpa [hcard, k] using hu)
  obtain ⟨r, hrp⟩ := hp
  let e := relativeFinitePlaceCompletionAlgEquiv v
  refine ⟨Units.map e.toRingHom.toMonoidHom r, ?_⟩
  apply Units.ext
  simp only [powMonoidHom_apply, Units.val_pow_eq_pow_val]
  change e (r : C) ^ (n : ℕ) = algebraMap F (v.adicCompletion F) (b : F)
  rw [← map_pow e]
  have h : (r : C) ^ (n : ℕ) = algebraMap F C (b : F) :=
    congrArg (fun z : Cˣ => (z : C)) hrp
  rw [h]
  exact e.commutes (b : F)

end
end DedekindZetaZeroFree.Detector.FrequencyCompletionResidue

end

section

open scoped NumberField
open IsDedekindDomain

namespace DedekindZetaZeroFree.Detector.FrequencyDetection

variable {F : Type} [Field F] [NumberField F]

theorem valuation_unit_cofinite (x : Fˣ) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite,
      v.valuation F (x : F) = 1 := by
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (𝓞 F) (x : F)
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha0 : a ≠ 0 := by
    intro ha
    apply x.ne_zero
    rw [← hab, ha, map_zero, zero_div]
  have hA : Ideal.span {a} ≠ (0 : Ideal (𝓞 F)) := by
    intro h
    exact ha0 (Ideal.span_singleton_eq_bot.mp h)
  have hB : Ideal.span {b} ≠ (0 : Ideal (𝓞 F)) := by
    intro h
    exact hb0 (Ideal.span_singleton_eq_bot.mp h)
  apply Filter.eventually_cofinite.mpr
  apply ((Ideal.finite_factors hA).union (Ideal.finite_factors hB)).subset
  intro v hv
  simp only [Set.mem_setOf_eq, Set.mem_union] at hv ⊢
  by_contra h
  push Not at h
  apply hv
  rw [← hab, map_div₀]
  have hav : v.intValuation a = 1 := by
    apply HeightOneSpectrum.intValuation_eq_one_iff.mpr
    intro ha
    exact h.1 ((Ideal.dvd_span_singleton).mpr ha)
  have hbv : v.intValuation b = 1 := by
    apply HeightOneSpectrum.intValuation_eq_one_iff.mpr
    intro hb
    exact h.2 ((Ideal.dvd_span_singleton).mpr hb)
  rw [v.valuation_of_algebraMap, v.valuation_of_algebraMap, hav, hbv, div_one]

theorem global_power_of_cofinite_residue (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) F).Nonempty) (b : Fˣ)
    (hr : ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite,
      v.valuation F ((b : F) ^ ((Ideal.absNorm v.asIdeal - 1) / (n : ℕ)) - 1) < 1) :
    ∃ x : Fˣ, x ^ (n : ℕ) = b := by
  have hn : ((n : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr n.ne_zero
  let nu : Fˣ := Units.mk0 ((n : ℕ) : F) hn
  have hp : ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite,
      Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom b ∈
        (powMonoidHom (n : ℕ) : (v.adicCompletion F)ˣ →* (v.adicCompletion F)ˣ).range := by
    filter_upwards [hr, valuation_unit_cofinite b, valuation_unit_cofinite nu] with v hrv hbv hnv
    exact FrequencyCompletionResidue.local_power_of_valuation_residue F n hmu v b hbv hnv hrv
  exact FrequencyLocalPower.global_power_of_cofinite_local_power F n hn hmu b
    (Filter.eventually_cofinite.mp hp)

end DedekindZetaZeroFree.Detector.FrequencyDetection

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Conductors.PrimitiveTrivialCharacter
section






namespace DedekindZetaZeroFree.PrincipalMu12Pointwise

open scoped NumberField

theorem principal_primitive_top_character_exists
    (F : Type) [Field F] [NumberField F] :
    ∃ η : RayClassCharacter F ⊤, η.IsPrincipal ∧ η.IsPrimitive := by
  refine ⟨{ toFun := fun I => if I = ⊥ then 0 else 1
            map_mul' := ?_
            map_top' := ?_
            eq_zero_iff' := ?_
            map_span' := ?_ }, ?_, ?_⟩
  · intro I J
    by_cases hI : I = ⊥
    · simp [hI]
    by_cases hJ : J = ⊥
    · simp [hJ]
    simp [hI, hJ, Ideal.mul_eq_bot]
  · simp
  · intro I
    simp
  · intro α hα _ _
    simp [Ideal.span_singleton_eq_bot, hα]
  · intro I hI _
    simp [hI]
  · intro 𝔣 h𝔣
    exact absurd h𝔣 (not_lt_of_ge le_top)

end DedekindZetaZeroFree.PrincipalMu12Pointwise

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Kummer.TwelfthCyclotomicExtension
section







namespace DedekindZetaZeroFree

theorem cyclotomic12_context (K : Type) [Field K] [NumberField K] :
    IsGalois K (CyclotomicField 12 K) ∧
      (∀ σ τ : CyclotomicField 12 K ≃ₐ[K] CyclotomicField 12 K,
        σ * τ = τ * σ) ∧
      NumberField.IsTotallyComplex (CyclotomicField 12 K) ∧
      (∃ ζ : CyclotomicField 12 K, IsPrimitiveRoot ζ 12 ∧
        ∀ x : CyclotomicField 12 K, x ^ 12 = 1 →
          ∃ j : ℕ, j < 12 ∧ x = ζ ^ j) := by
  haveI : IsCyclotomicExtension {12} K (CyclotomicField 12 K) := inferInstance
  haveI : IsMulCommutative (CyclotomicField 12 K ≃ₐ[K] CyclotomicField 12 K) :=
    IsCyclotomicExtension.isMulCommutative {12} K (CyclotomicField 12 K)
  obtain ⟨ζ, hζ⟩ :=
    (inferInstance : IsCyclotomicExtension {12} K (CyclotomicField 12 K)).exists_isPrimitiveRoot
      (Set.mem_singleton 12) (by norm_num)
  refine ⟨IsCyclotomicExtension.isGalois (S := {12}) (K := K) (L := CyclotomicField 12 K),
    ?_, primitive12_totallyComplex (CyclotomicField 12 K) ζ hζ, ⟨ζ, hζ, ?_⟩⟩
  · intro σ τ
    exact mul_comm' σ τ
  · intro x hx
    obtain ⟨j, hj, hjx⟩ := hζ.eq_pow_of_pow_eq_one hx
    exact ⟨j, hj, hjx.symm⟩

end DedekindZetaZeroFree

end
