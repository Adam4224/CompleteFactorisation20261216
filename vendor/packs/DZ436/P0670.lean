-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0672
public import DZ436.P0645

@[expose] public section

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.PoissonRows.Identification
section






namespace DedekindZetaZeroFree.Quantitative.RowHeckeBridge

noncomputable section

open DedekindZetaZeroFree NumberField
open scoped Classical

theorem isOpen_re_gt (r : ℝ) : IsOpen {z : ℂ | r < z.re} :=
  isOpen_lt continuous_const Complex.continuous_re

theorem eqOn_halfPlane_of_eq_right {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f {z : ℂ | 0 < z.re}) (hg : AnalyticOnNhd ℂ g {z : ℂ | 0 < z.re})
    (h : ∀ z : ℂ, 1 < z.re → f z = g z) :
    ∀ z : ℂ, 0 < z.re → f z = g z := by
  have h2 : (2 : ℂ) ∈ {z : ℂ | 0 < z.re} := by
    show (0 : ℝ) < (2 : ℂ).re
    norm_num
  have hev : f =ᶠ[nhds (2 : ℂ)] g := by
    refine Filter.eventually_of_mem ((isOpen_re_gt 1).mem_nhds ?_) (fun z hz => h z hz)
    show (1 : ℝ) < (2 : ℂ).re
    norm_num
  have := hf.eqOn_of_preconnected_of_eventuallyEq hg
    (convex_halfSpace_re_gt (0 : ℝ)).isPreconnected h2 hev
  exact fun z hz => this hz

theorem entire_eq_of_eq_right {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (h : ∀ z : ℂ, 1 < z.re → f z = g z) : f = g := by
  have hev : f =ᶠ[nhds (2 : ℂ)] g := by
    refine Filter.eventually_of_mem ((isOpen_re_gt 1).mem_nhds ?_) (fun z hz => h z hz)
    show (1 : ℝ) < (2 : ℂ).re
    norm_num
  have hf' : AnalyticOnNhd ℂ f Set.univ := fun z _ => hf.analyticAt z
  have hg' : AnalyticOnNhd ℂ g Set.univ := fun z _ => hg.analyticAt z
  have := hf'.eqOn_of_preconnected_of_eventuallyEq hg' isPreconnected_univ
    (Set.mem_univ (2 : ℂ)) hev
  exact funext fun z => this (Set.mem_univ z)

theorem tendsto_boundary_of_eq {g L : ℂ → ℂ} (hg : Continuous g)
    (hL : ∀ s : ℂ, 0 < s.re → g s = L s) (t : ℝ) :
    Filter.Tendsto (fun x : ℝ => L ((x : ℂ) + (t : ℂ) * Complex.I))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (g (((0 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) := by
  have hc : Filter.Tendsto (fun x : ℝ => g ((x : ℂ) + (t : ℂ) * Complex.I))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (g (((0 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) :=
    ((hg.comp (by fun_prop : Continuous fun x : ℝ => (x : ℂ) + (t : ℂ) * Complex.I)).tendsto
      0).mono_left nhdsWithin_le_nhds
  refine hc.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact hL _ (by simpa using hx)

section Primitive

variable {F : Type} [Field F] [NumberField F]

def hecke (A : SArithmeticData F) (ν : Detector.PrimitiveFrequencyCharacter F)
    (hν : ¬ ν.character.IsPrincipal) :
    NonprincipalRayHeckeData F ν.conductor ν.character :=
  nonprincipalRayHeckeData F (primitive12_totallyComplex F A.zeta12 A.primitive_zeta12)
    ν.conductor ν.conductor_ne_zero ν.character ν.primitive hν

theorem hecke_analyticOn (A : SArithmeticData F) (ν : Detector.PrimitiveFrequencyCharacter F)
    (hν : ¬ ν.character.IsPrincipal) :
    AnalyticOnNhd ℂ (hecke A ν hν).L {z : ℂ | 0 < z.re} :=
  (hecke A ν hν).L_holo.analyticOnNhd (isOpen_re_gt 0)

theorem hecke_eq_idealLSeries (A : SArithmeticData F) (ν : Detector.PrimitiveFrequencyCharacter F)
    (hν : ¬ ν.character.IsPrincipal) (s : ℂ) (hs : 1 < s.re) :
    (hecke A ν hν).L s = Detector.idealLSeries F ν.character s := by
  rw [← ((hecke A ν hν).series s hs).tsum_eq]
  unfold Detector.idealLSeries
  refine tsum_congr fun I => ?_
  by_cases h : I = ⊥
  · subst h
    simp [(ν.character.eq_zero_iff' ⊥).mpr (Or.inl rfl)]
  · simp [h]

theorem eq_hecke_of_analyticOn (A : SArithmeticData F) (ν : Detector.PrimitiveFrequencyCharacter F)
    (hν : ¬ ν.character.IsPrincipal) {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g {z : ℂ | 0 < z.re})
    (h : ∀ s : ℂ, 1 < s.re → g s = Detector.idealLSeries F ν.character s) :
    ∀ s : ℂ, 0 < s.re → g s = (hecke A ν hν).L s :=
  eqOn_halfPlane_of_eq_right hg (hecke_analyticOn A ν hν)
    (fun s hs => (h s hs).trans (hecke_eq_idealLSeries A ν hν s hs).symm)

theorem entire_eq_hecke (A : SArithmeticData F) (ν : Detector.PrimitiveFrequencyCharacter F)
    (hν : ¬ ν.character.IsPrincipal) {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (h : ∀ s : ℂ, 1 < s.re → g s = Detector.idealLSeries F ν.character s) :
    ∀ s : ℂ, 0 < s.re → g s = (hecke A ν hν).L s :=
  eq_hecke_of_analyticOn A ν hν (fun z _ => hg.analyticAt z) h

theorem entire_unique (A : SArithmeticData F) (ν : Detector.PrimitiveFrequencyCharacter F)
    {g g' : ℂ → ℂ} (hg : Differentiable ℂ g) (hg' : Differentiable ℂ g')
    (h : ∀ s : ℂ, 1 < s.re → g s = Detector.idealLSeries F ν.character s)
    (h' : ∀ s : ℂ, 1 < s.re → g' s = Detector.idealLSeries F ν.character s) : g = g' :=
  entire_eq_of_eq_right hg hg' fun s hs => (h s hs).trans (h' s hs).symm

theorem hecke_exists_entire (A : SArithmeticData F) (ν : Detector.PrimitiveFrequencyCharacter F)
    (hν : ¬ ν.character.IsPrincipal) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ s : ℂ, 0 < s.re → g s = (hecke A ν hν).L s := by
  have hF := primitive12_totallyComplex F A.zeta12 A.primitive_zeta12
  exact ⟨nonprincipalHeckeEntireContinuation F ν.conductor ν.character (hecke A ν hν),
    nonprincipalHeckeEntireContinuation_differentiable F hF ν.conductor ν.conductor_ne_zero
      ν.character (hecke A ν hν),
    fun s hs => nonprincipalHeckeEntireContinuation_eq F hF ν.conductor ν.conductor_ne_zero
      ν.character (hecke A ν hν) s hs⟩

theorem mask_differentiable (A : SArithmeticData F) (ν : Detector.PrimitiveFrequencyCharacter F)
    (hν : ¬ ν.character.IsPrincipal) (E : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
    (hE : E.Finite) :
    Differentiable ℂ
      (Detector.finiteEulerDeletionMask F E (fun v => ν.character v.asIdeal)) := by
  obtain ⟨h, -, -⟩ := Detector.deleted_primitive_L_continuation F ν E hE {s : ℂ | 0 < s.re}
    (hecke A ν hν).L (hecke_analyticOn A ν hν).meromorphicOn (hecke A ν hν).series
  exact h

theorem mask_ne_zero (ν : Detector.PrimitiveFrequencyCharacter F)
    (E : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) (hE : E.Finite) (s : ℂ)
    (hs : 0 < s.re) :
    Detector.finiteEulerDeletionMask F E (fun v => ν.character v.asIdeal) s ≠ 0 := by
  letI := hE.fintype
  rw [Detector.finiteEulerDeletionMask, finprod_eq_prod_of_fintype]
  apply Finset.prod_ne_zero_iff.mpr
  intro p _
  exact (Detector.finite_euler_local_factor_nonzero F s.re hs p.val
    (ν.character p.val.asIdeal) s
    (RayUnitary.ray_character_norm_le_one F ν.conductor ν.conductor_ne_zero
      ν.character p.val.asIdeal) le_rfl).2.2

theorem deleted_tsum_eq_mask_mul (A : SArithmeticData F)
    (ν : Detector.PrimitiveFrequencyCharacter F) (hν : ¬ ν.character.IsPrincipal)
    (E : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) (hE : E.Finite) (s : ℂ)
    (hs : 1 < s.re) :
    ∑' I : Ideal (𝓞 F), Detector.deletedPrimitiveIdealCoefficient F ν E I *
        (Ideal.absNorm I : ℂ) ^ (-s) =
      Detector.finiteEulerDeletionMask F E (fun v => ν.character v.asIdeal) s *
        (hecke A ν hν).L s := by
  obtain ⟨-, -, hBs⟩ := Detector.deleted_primitive_L_continuation F ν E hE {s : ℂ | 0 < s.re}
    (hecke A ν hν).L (hecke_analyticOn A ν hν).meromorphicOn (hecke A ν hν).series
  rw [(hBs s hs).tsum_eq, mul_comm]

theorem eq_mask_mul_of_analyticOn (A : SArithmeticData F)
    (ν : Detector.PrimitiveFrequencyCharacter F) (hν : ¬ ν.character.IsPrincipal)
    (E : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) (hE : E.Finite) {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g {z : ℂ | 0 < z.re})
    (h : ∀ s : ℂ, 1 < s.re → g s = ∑' I : Ideal (𝓞 F),
      Detector.deletedPrimitiveIdealCoefficient F ν E I * (Ideal.absNorm I : ℂ) ^ (-s)) :
    ∀ s : ℂ, 0 < s.re → g s =
      Detector.finiteEulerDeletionMask F E (fun v => ν.character v.asIdeal) s *
        (hecke A ν hν).L s := by
  have hm : AnalyticOnNhd ℂ
      (fun s => Detector.finiteEulerDeletionMask F E (fun v => ν.character v.asIdeal) s *
        (hecke A ν hν).L s) {z : ℂ | 0 < z.re} := by
    intro z hz
    exact ((mask_differentiable A ν hν E hE).analyticAt z).mul (hecke_analyticOn A ν hν z hz)
  exact eqOn_halfPlane_of_eq_right hg hm
    (fun s hs => (h s hs).trans (deleted_tsum_eq_mask_mul A ν hν E hE s hs))

end Primitive

section Rows

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

theorem omega_eq_minus (u : D.Row) : D.omega u = (D.inducers u).minus := rfl

abbrev deletionSet (u : D.Row) :
    Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F)) :=
  FrequencyCharacterMasks.frequencyMask u.toFrequency

theorem deletionSet_eq (u : D.Row) :
    deletionSet D u = FrequencyCharacterMasks.frequencyMask u.toFrequency := rfl

theorem deletionSet_finite (u : D.Row) : (deletionSet D u).Finite := by
  rw [deletionSet_eq, FrequencyCharacterMasks.frequencyMask_eq_principal_support]
  exact D.recipe.A.Sf.finite_toSet.union
    (Detector.exterior_frequency_support_finite_norm_pos F _ D.recipe.A.Sf.finite_toSet
      u.u u.toFrequency.generates.1).1

theorem frequency_ideal_eq (u : D.Row) :
    u.toFrequency.ideal = DedekindZetaZeroFree.Quantitative.FixedData.Row.ideal u := by
  apply D.recipe.A.exteriorIdealEquiv.injective
  apply Subtype.ext
  rw [D.recipe.A.exteriorIdealEquiv_apply, D.recipe.A.exteriorIdealEquiv_apply]
  exact u.toFrequency.generates.2.symm.trans
    (PrincipalProbeConstruction.Inputs.rowIdeal_generates D.recipe.A u.u u.u_ne_zero).2

theorem deletionSet_subset_rowPrimesWithS (u : D.Row) (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    (hv : v ∈ deletionSet D u) : v.asIdeal ∈ EulerDeletion.rowPrimesWithS D u := by
  have hv' : v ∈ (D.recipe.A.Sf : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) ∪
      {w | u.toFrequency.ideal.val ≤ w.asIdeal} := hv
  rcases hv' with h | h
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v, Finset.mem_coe.mp h, rfl⟩)
  · have h' : (DedekindZetaZeroFree.Quantitative.FixedData.Row.ideal u).val ≤ v.asIdeal := by
      have h2 : u.toFrequency.ideal.val ≤ v.asIdeal := h
      rwa [frequency_ideal_eq D u] at h2
    refine Finset.mem_union_left _ ?_
    unfold EulerDeletion.rowPrimes
    rw [Multiset.mem_toFinset,
      Ideal.mem_normalizedFactors_iff (DedekindZetaZeroFree.Quantitative.FixedData.Row.ideal u).property.1]
    exact ⟨v.isPrime, h'⟩

private theorem rowPrimesWithS_ne_top (u : D.Row) (p : Ideal (𝓞 F))
    (hp : p ∈ EulerDeletion.rowPrimesWithS D u) : p ≠ ⊤ := by
  unfold EulerDeletion.rowPrimesWithS at hp
  rcases Finset.mem_union.mp hp with h | h
  · unfold EulerDeletion.rowPrimes at h
    rw [Multiset.mem_toFinset] at h
    exact Ideal.IsPrime.ne_top (Ideal.isPrime_of_prime
      (UniqueFactorizationMonoid.prime_of_normalized_factor p h))
  · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp h
    exact v.isPrime.ne_top

private theorem one_le_inv_one_sub_rpow (I : Ideal (𝓞 F)) (hI : I ≠ ⊤) (σ : ℝ) (hσ : 0 < σ) :
    1 ≤ (1 - (Ideal.absNorm I : ℝ) ^ (-σ))⁻¹ := by
  have hne : Ideal.absNorm I ≠ 1 := fun h => hI (Ideal.absNorm_eq_one_iff.mp h)
  rcases Nat.eq_zero_or_pos (Ideal.absNorm I) with h0 | hpos
  · rw [h0]
    simp [Real.zero_rpow (neg_ne_zero.mpr hσ.ne')]
  · have h2 : 1 < (Ideal.absNorm I : ℝ) := by
      have h1 : 1 ≤ Ideal.absNorm I := hpos
      exact_mod_cast lt_of_le_of_ne h1 (Ne.symm hne)
    have h3 : (Ideal.absNorm I : ℝ) ^ (-σ) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg h2 (neg_neg_of_pos hσ)
    have h4 : 0 ≤ (Ideal.absNorm I : ℝ) ^ (-σ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    exact (one_le_inv₀ (by linarith)).mpr (by linarith)

private theorem prod_subtype_le_prod (E : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) [Fintype E]
    (hE : E.Finite) (P : Finset (Ideal (𝓞 F))) (hP : ∀ v ∈ E, v.asIdeal ∈ P)
    (g : Ideal (𝓞 F) → ℝ) (hg1 : ∀ I ∈ P, 1 ≤ g I) :
    ∏ v : E, g v.1.asIdeal ≤ ∏ p ∈ P, g p := by
  classical
  have hinj : Set.InjOn (fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) => v.asIdeal)
      (hE.toFinset : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) :=
    fun v _ w _ h => IsDedekindDomain.HeightOneSpectrum.ext h
  have hsub : hE.toFinset.image (fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) => v.asIdeal) ⊆ P := by
    intro p hp
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
    exact hP v (hE.mem_toFinset.mp hv)
  calc ∏ v : E, g v.1.asIdeal = ∏ v ∈ hE.toFinset, g v.asIdeal :=
        (Finset.prod_subtype hE.toFinset (fun x => hE.mem_toFinset) (fun x => g x.asIdeal)).symm
    _ = ∏ p ∈ hE.toFinset.image (fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) => v.asIdeal), g p :=
        (Finset.prod_image hinj).symm
    _ ≤ ∏ p ∈ P, g p :=
        Finset.prod_le_prod_of_subset_of_one_le₀ hsub (fun p hp => by linarith [hg1 p (hsub hp)])
          (fun p hp _ => hg1 p hp)

private theorem local_factor_upper (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) (a s : ℂ) (σ : ℝ) (hσ : 0 < σ)
    (ha : ‖a‖ ≤ 1) (hs : σ ≤ s.re) :
    ‖1 - a * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ ≤ 1 + (Ideal.absNorm v.asIdeal : ℝ) ^ (-σ) := by
  have hv : 1 < (Ideal.absNorm v.asIdeal : ℝ) := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  have hb : ‖a * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ ≤
      (Ideal.absNorm v.asIdeal : ℝ) ^ (-σ) := by
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos (by exact_mod_cast (lt_trans zero_lt_one hv)),
      Complex.neg_re]
    calc
      ‖a‖ * (Ideal.absNorm v.asIdeal : ℝ) ^ (-s.re) ≤
          1 * (Ideal.absNorm v.asIdeal : ℝ) ^ (-s.re) :=
        mul_le_mul_of_nonneg_right ha (Real.rpow_nonneg (by positivity) _)
      _ ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ (-σ) := by
        simpa using Real.rpow_le_rpow_of_exponent_le hv.le (neg_le_neg hs)
  calc ‖1 - a * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖
      ≤ ‖(1 : ℂ)‖ + ‖a * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ := norm_sub_le _ _
    _ ≤ 1 + (Ideal.absNorm v.asIdeal : ℝ) ^ (-σ) := by rw [norm_one]; linarith

theorem mask_norm_le (u : D.Row) (ν : Detector.PrimitiveFrequencyCharacter F)
    (σs : ℝ) (hσs : 0 < σs) (s : ℂ) (hs : σs ≤ s.re) :
    ‖Detector.finiteEulerDeletionMask F (deletionSet D u) (fun v => ν.character v.asIdeal) s‖ ≤
      ∏ p ∈ EulerDeletion.rowPrimesWithS D u, (1 + (Ideal.absNorm p : ℝ) ^ (-σs)) ∧
    ‖(Detector.finiteEulerDeletionMask F (deletionSet D u)
        (fun v => ν.character v.asIdeal) s)⁻¹‖ ≤
      ∏ p ∈ EulerDeletion.rowPrimesWithS D u, (1 - (Ideal.absNorm p : ℝ) ^ (-σs))⁻¹ := by
  have hfin := deletionSet_finite D u
  letI := hfin.fintype
  have hP : ∀ v ∈ deletionSet D u, v.asIdeal ∈ EulerDeletion.rowPrimesWithS D u :=
    fun v hv => deletionSet_subset_rowPrimesWithS D u v hv
  have hbd : ∀ v : deletionSet D u,
      0 < 1 - (Ideal.absNorm v.1.asIdeal : ℝ) ^ (-σs) ∧
        1 - (Ideal.absNorm v.1.asIdeal : ℝ) ^ (-σs) ≤
          ‖Detector.finiteEulerLocalFactor F v.1 (ν.character v.1.asIdeal) s‖ := fun v =>
    ⟨(Detector.finite_euler_local_factor_nonzero F σs hσs v.1 (ν.character v.1.asIdeal) s
      (RayUnitary.ray_character_norm_le_one F ν.conductor ν.conductor_ne_zero ν.character
        v.1.asIdeal) hs).1,
     (Detector.finite_euler_local_factor_nonzero F σs hσs v.1 (ν.character v.1.asIdeal) s
      (RayUnitary.ray_character_norm_le_one F ν.conductor ν.conductor_ne_zero ν.character
        v.1.asIdeal) hs).2.1⟩
  have hinv : ∀ v : deletionSet D u,
      ‖(Detector.finiteEulerLocalFactor F v.1 (ν.character v.1.asIdeal) s)⁻¹‖ ≤
        (1 - (Ideal.absNorm v.1.asIdeal : ℝ) ^ (-σs))⁻¹ := fun v => by
    rw [norm_inv]
    exact inv_anti₀ (hbd v).1 (hbd v).2
  rw [Detector.finiteEulerDeletionMask, finprod_eq_prod_of_fintype]
  constructor
  · rw [norm_prod]
    refine le_trans (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun v _ => local_factor_upper v.1 _ s σs hσs
        (RayUnitary.ray_character_norm_le_one F ν.conductor ν.conductor_ne_zero ν.character
          v.1.asIdeal) hs)) ?_
    exact prod_subtype_le_prod (deletionSet D u) hfin (EulerDeletion.rowPrimesWithS D u) hP
      (fun I => 1 + (Ideal.absNorm I : ℝ) ^ (-σs))
      (fun I _ => le_add_of_nonneg_right (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  · conv_lhs => rw [← Finset.prod_inv_distrib]
    rw [norm_prod]
    refine le_trans (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun v _ => hinv v)) ?_
    exact prod_subtype_le_prod (deletionSet D u) hfin (EulerDeletion.rowPrimesWithS D u) hP
      (fun I => (1 - (Ideal.absNorm I : ℝ) ^ (-σs))⁻¹)
      (fun I hI => one_le_inv_one_sub_rpow I (rowPrimesWithS_ne_top D u I hI) σs hσs)

theorem principal_of_cofinite_one [NumberField.IsTotallyComplex F]
    (ν : Detector.PrimitiveFrequencyCharacter F)
    (h : ∀ᶠ v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) in Filter.cofinite,
      ν.character v.asIdeal = 1) : ν.character.IsPrincipal := by
  let ψ : Detector.PrimitiveFrequencyCharacter F :=
    ⟨⊤, top_ne_bot, GlobalZetaNormalizer.principalCharacter F,
      GlobalZetaNormalizer.principalCharacter_primitive F⟩
  have hν : ν = ψ :=
    PrincipalMellinComparison.NonprincipalContinuation.DetectorDyads.MinusArithmetic.primitive_inducers_eq_of_cofinite_prime_values
      ν ψ (by
        filter_upwards [h] with v hv
        rw [hv]
        exact ((GlobalZetaNormalizer.principalCharacter_principal F) v.asIdeal v.ne_bot
          (by simp)).symm)
  rw [hν]
  exact GlobalZetaNormalizer.principalCharacter_principal F

theorem minus_isPrincipal_iff_plus (hη : D.recipe.target.IsPrincipal) (u : D.Row) :
    (D.inducers u).minus.character.IsPrincipal ↔ (D.inducers u).plus.character.IsPrincipal := by
  classical
  letI : NumberField.IsTotallyComplex F :=
    primitive12_totallyComplex F D.recipe.A.zeta12 D.recipe.A.primitive_zeta12
  have cop : ∀ m : Ideal (𝓞 F), m ≠ ⊥ →
      ∀ᶠ v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) in Filter.cofinite, v.asIdeal ⊔ m = ⊤ := by
    intro m hm
    apply Filter.eventually_cofinite.mpr
    apply (Ideal.finite_factors hm).subset
    intro v hv
    simp only [Set.mem_setOf_eq] at hv ⊢
    apply Ideal.dvd_iff_le.mpr
    have hvmax : v.asIdeal.IsMaximal := v.isMaximal
    exact (hvmax.eq_of_le hv (show v.asIdeal ≤ v.asIdeal ⊔ m from le_sup_left)).symm ▸
      (show m ≤ v.asIdeal ⊔ m from le_sup_right)
  have hc := cop (D.recipe.A.modulus * (D.inducers u).plus.conductor *
        (D.inducers u).minus.conductor)
        (mul_ne_zero (mul_ne_zero D.recipe.A.modulus_ne_zero
          (D.inducers u).plus.conductor_ne_zero) (D.inducers u).minus.conductor_ne_zero)
  have key : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 F),
      v.asIdeal ⊔ (D.recipe.A.modulus * (D.inducers u).plus.conductor *
        (D.inducers u).minus.conductor) = ⊤ →
      ((D.inducers u).minus.character v.asIdeal = 1 ↔
        (D.inducers u).plus.character v.asIdeal = 1) := by
    intro v hv
    have hv' : IsCoprime v.asIdeal (D.recipe.A.modulus * (D.inducers u).plus.conductor *
        (D.inducers u).minus.conductor) := Ideal.isCoprime_iff_sup_eq.mpr hv
    have h1 : v.asIdeal ⊔ D.recipe.A.modulus = ⊤ :=
      Ideal.isCoprime_iff_sup_eq.mp (hv'.of_mul_right_left.of_mul_right_left)
    have htw := (D.inducers u).twist v.asIdeal v.ne_bot hv
    have hη1 : D.recipe.target v.asIdeal = 1 := hη v.asIdeal v.ne_bot h1
    rw [hη1, one_mul] at htw
    rw [htw]
    constructor
    · intro h
      have := congrArg star h
      simpa using this
    · intro h
      rw [h]; simp
  constructor
  · intro hm
    refine principal_of_cofinite_one _ ?_
    filter_upwards [hc] with v hv
    have hv' : IsCoprime v.asIdeal (D.recipe.A.modulus * (D.inducers u).plus.conductor *
        (D.inducers u).minus.conductor) := Ideal.isCoprime_iff_sup_eq.mpr hv
    have h2 : v.asIdeal ⊔ (D.inducers u).minus.conductor = ⊤ :=
      Ideal.isCoprime_iff_sup_eq.mp hv'.of_mul_right_right
    exact (key v hv).mp (hm v.asIdeal v.ne_bot h2)
  · intro hp
    refine principal_of_cofinite_one _ ?_
    filter_upwards [hc] with v hv
    have hv' : IsCoprime v.asIdeal (D.recipe.A.modulus * (D.inducers u).plus.conductor *
        (D.inducers u).minus.conductor) := Ideal.isCoprime_iff_sup_eq.mpr hv
    have h2 : v.asIdeal ⊔ (D.inducers u).plus.conductor = ⊤ :=
      Ideal.isCoprime_iff_sup_eq.mp hv'.of_mul_right_left.of_mul_right_right
    exact (key v hv).mpr (hp v.asIdeal v.ne_bot h2)

theorem conductor_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ u : D.Row, 1 ≤ D.q u →
      (1 + (Ideal.absNorm (D.inducers u).plus.conductor : ℝ) ≤ C * D.q u) ∧
      (1 + (Ideal.absNorm (D.inducers u).minus.conductor : ℝ) ≤ C * D.q u) := by
  classical
  letI : IsPrincipalIdealRing D.recipe.A.R :=
    D.recipe.A.principalIdealRing_of_classGroup_subsingleton D.recipe.classKilled
  letI : NumberField.IsTotallyComplex F :=
    primitive12_totallyComplex F D.recipe.A.zeta12 D.recipe.A.primitive_zeta12
  have hSix : ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F),
      ¬ (Ideal.absNorm v.asIdeal).Coprime 6 →
        v ∈ (D.recipe.A.Sf : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F))) := by
    intro v hv
    by_contra h
    exact hv (ArithmeticContext.actual_outside_norm_coprime_six D.recipe.A v h)
  obtain ⟨Vr, e, he, hSnorm⟩ :=
    PrincipalMellinComparison.NonprincipalContinuation.DetectorDyads.MinusArithmetic.actual_detector_frequency_representatives
      D.recipe
  obtain ⟨η0, hη0S, _, htarget⟩ :=
    PrincipalMellinComparison.NonprincipalContinuation.DetectorDyads.MinusArithmetic.target_primitive_inducer
      D.recipe
  have cop : ∀ m : Ideal (𝓞 F), m ≠ ⊥ →
      ∀ᶠ v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) in Filter.cofinite, v.asIdeal ⊔ m = ⊤ := by
    intro m hm
    apply Filter.eventually_cofinite.mpr
    apply (Ideal.finite_factors hm).subset
    intro v hv
    simp only [Set.mem_setOf_eq] at hv ⊢
    apply Ideal.dvd_iff_le.mpr
    have hvmax : v.asIdeal.IsMaximal := v.isMaximal
    exact (hvmax.eq_of_le hv (show v.asIdeal ≤ v.asIdeal ⊔ m from le_sup_left)).symm ▸
      (show m ≤ v.asIdeal ⊔ m from le_sup_right)

  let f : D.Row → PrincipalMellinComparison.Frequency D.recipe :=
    fun r => ⟨⟨r.u, r.isRep.choose⟩, r.isRep.choose_spec⟩
  have hinj : ∀ r r' : D.Row, e (f r) = e (f r') → r = r' := by
    intro r r' h
    apply FixedData.Row.u_injective
    exact congrArg (fun x : PrincipalMellinComparison.Frequency D.recipe =>
      (x.val.val : D.recipe.A.R)) (e.injective h)
  obtain ⟨K0⟩ := Detector.kummer_frequency_family_exists F D.recipe.A.zeta12
    D.recipe.A.primitive_zeta12 D.recipe.σ _ D.recipe.A.Sf.finite_toSet hSix Vr
  let K : Detector.KummerFrequencyFamily F D.recipe.A.zeta12 D.recipe.σ
      (D.recipe.A.Sf : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) Vr :=
    { numerator := fun w =>
        if h : ∃ r : D.Row, e (f r) = w then (D.inducers h.choose).plus else K0.numerator w
      kummer := by
        intro w
        by_cases h : ∃ r : D.Row, e (f r) = w
        · have hk := (D.inducers h.choose).kummer
          have hw : w.val = Units.mk0 ((h.choose.u : D.recipe.A.R) : F)
              (by exact_mod_cast h.choose.generates.1) := by
            have hw0 : w.val = (e (f h.choose)).val := congrArg Subtype.val h.choose_spec.symm
            rw [hw0, he]
            exact Units.ext rfl
          show Detector.IsKummerFrequencyCharacter F D.recipe.A.zeta12 D.recipe.σ _ w.val
            (if h : ∃ r : D.Row, e (f r) = w then (D.inducers h.choose).plus
              else K0.numerator w)
          rw [dif_pos h, hw]
          exact hk
        · show Detector.IsKummerFrequencyCharacter F D.recipe.A.zeta12 D.recipe.σ _ w.val
            (if h : ∃ r : D.Row, e (f r) = w then (D.inducers h.choose).plus
              else K0.numerator w)
          rw [dif_neg h]
          exact K0.kummer w }
  have hKnum : ∀ r : D.Row, K.numerator (e (f r)) = (D.inducers r).plus := by
    intro r
    have h : ∃ r' : D.Row, e (f r') = e (f r) := ⟨r, rfl⟩
    show (if h : ∃ r' : D.Row, e (f r') = e (f r) then (D.inducers h.choose).plus
      else K0.numerator (e (f r))) = _
    rw [dif_pos h, hinj _ _ h.choose_spec]
  obtain ⟨T⟩ := Detector.twisted_frequency_family_exists F D.recipe.A.zeta12
    D.recipe.A.primitive_zeta12 D.recipe.σ _ D.recipe.A.Sf.finite_toSet hSix Vr K η0
  have hω : ∀ r : D.Row, D.omega r = T.denominator (e (f r)) := by
    intro r
    apply PrincipalMellinComparison.NonprincipalContinuation.DetectorDyads.MinusArithmetic.primitive_inducers_eq_of_cofinite_prime_values
    filter_upwards [cop (D.recipe.A.modulus * (D.inducers r).plus.conductor *
        (D.inducers r).minus.conductor)
        (mul_ne_zero (mul_ne_zero D.recipe.A.modulus_ne_zero
          (D.inducers r).plus.conductor_ne_zero) (D.inducers r).minus.conductor_ne_zero),
      cop (η0.conductor * (K.numerator (e (f r))).conductor * (T.denominator (e (f r))).conductor)
        (mul_ne_zero (mul_ne_zero η0.conductor_ne_zero
          (K.numerator (e (f r))).conductor_ne_zero) (T.denominator (e (f r))).conductor_ne_zero),
      cop (D.recipe.A.modulus * η0.conductor)
        (mul_ne_zero D.recipe.A.modulus_ne_zero η0.conductor_ne_zero)] with v h1 h2 h3
    have twist1 := (D.inducers r).twist v.asIdeal v.ne_bot h1
    have twist2 := T.induces (e (f r)) v.asIdeal v.ne_bot h2
    have ht := htarget v.asIdeal v.ne_bot h3
    rw [twist2, hKnum r, ht]
    exact twist1

  obtain ⟨Cn, hCn, hnum⟩ :=
    Detector.frequency_numerator_conductor_bound F D.recipe.A.zeta12
      D.recipe.A.primitive_zeta12 D.recipe.σ _ D.recipe.A.Sf.finite_toSet hSix
  obtain ⟨Cd, hCd, hcond⟩ :=
    Detector.frequency_denominator_conductor_bound F D.recipe.A.zeta12
      D.recipe.A.primitive_zeta12 D.recipe.σ _ D.recipe.A.Sf.finite_toSet hSix η0 hη0S
  refine ⟨1 + Cn + Cd, by positivity, fun r hq => ?_⟩
  have hsn : (Detector.frequencySNorm F
      (D.recipe.A.Sf : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) Vr (e (f r)) : ℝ) =
      D.q r := hSnorm (f r)
  have h1 := hnum Vr K (e (f r))
  rw [hKnum r] at h1
  have h2 := hcond Vr K T (e (f r))
  rw [← hω r] at h2
  have hq0 : 0 ≤ D.q r := by linarith
  have h3 : (Ideal.absNorm (D.inducers r).plus.conductor : ℝ) ≤ Cn * D.q r := by
    have := h1.1.trans h1.2
    rwa [hsn] at this
  have h4 : (Ideal.absNorm (D.omega r).conductor : ℝ) ≤ Cd * D.q r := by
    rwa [hsn] at h2
  refine ⟨?_, ?_⟩
  · nlinarith [mul_nonneg hCn.le hq0, mul_nonneg hCd.le hq0]
  · show 1 + (Ideal.absNorm (D.omega r).conductor : ℝ) ≤ _
    nlinarith [mul_nonneg hCn.le hq0, mul_nonneg hCd.le hq0]

abbrev heckePlus (u : D.Row) (hnp : ¬ (D.inducers u).plus.character.IsPrincipal) :
    NonprincipalRayHeckeData F (D.inducers u).plus.conductor (D.inducers u).plus.character :=
  hecke D.recipe.A (D.inducers u).plus hnp

abbrev heckeOmega (u : D.Row) (hnp : ¬ (D.omega u).character.IsPrincipal) :
    NonprincipalRayHeckeData F (D.omega u).conductor (D.omega u).character :=
  hecke D.recipe.A (D.omega u) hnp

theorem Lpsi_eq_mask_mul (u : D.Row) (hnp : ¬ (D.inducers u).plus.character.IsPrincipal)
    (s : ℂ) (hs : 1 < s.re) :
    D.Lpsi u s =
      Detector.finiteEulerDeletionMask F (deletionSet D u)
        (fun v => (D.inducers u).plus.character v.asIdeal) s * (heckePlus D u hnp).L s := by
  rw [← deleted_tsum_eq_mask_mul D.recipe.A (D.inducers u).plus hnp (deletionSet D u)
    (deletionSet_finite D u) s hs]
  have hL : D.Lpsi u s = ∑' I : Ideal (𝓞 F),
      MaskedHeckeMeromorphic.coefficient u.toFrequency MaskedHeckeMeromorphic.Row.plus I *
        (Ideal.absNorm I : ℂ) ^ (-s) := by
    exact (D.Lpsi_eq_raw u s hs).trans rfl
  rw [hL]
  refine tsum_congr fun I => ?_
  simp only [MaskedHeckeMeromorphic.coefficient]
  have h := (D.inducers u).plus_mask I
  exact congrArg (· * ((Ideal.absNorm I : ℂ) ^ (-s))) h

theorem Llam_eq_mask_mul (u : D.Row) (hnp : ¬ (D.omega u).character.IsPrincipal)
    (s : ℂ) (hs : 1 < s.re) :
    D.Llam u s =
      Detector.finiteEulerDeletionMask F (deletionSet D u)
        (fun v => (D.omega u).character v.asIdeal) s * (heckeOmega D u hnp).L s := by
  rw [← deleted_tsum_eq_mask_mul D.recipe.A (D.omega u) hnp (deletionSet D u)
    (deletionSet_finite D u) s hs]
  have hL : D.Llam u s = ∑' I : Ideal (𝓞 F),
      MaskedHeckeMeromorphic.coefficient u.toFrequency MaskedHeckeMeromorphic.Row.minus I *
        (Ideal.absNorm I : ℂ) ^ (-s) := by
    exact (D.Llam_eq_raw u s hs).trans rfl
  rw [hL]
  refine tsum_congr fun I => ?_
  simp only [MaskedHeckeMeromorphic.coefficient]
  have h := (D.inducers u).minus_mask I
  exact congrArg (· * ((Ideal.absNorm I : ℂ) ^ (-s))) h

theorem eq_mask_mul_Lpsi (u : D.Row) (hnp : ¬ (D.inducers u).plus.character.IsPrincipal)
    {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g {z : ℂ | 0 < z.re})
    (h : ∀ s : ℂ, 1 < s.re → g s = D.Lpsi u s) :
    ∀ s : ℂ, 0 < s.re → g s =
      Detector.finiteEulerDeletionMask F (deletionSet D u)
        (fun v => (D.inducers u).plus.character v.asIdeal) s * (heckePlus D u hnp).L s := by
  refine eqOn_halfPlane_of_eq_right hg ?_ (fun s hs => (h s hs).trans (Lpsi_eq_mask_mul D u hnp s hs))
  intro z hz
  exact ((mask_differentiable D.recipe.A _ hnp _ (deletionSet_finite D u)).analyticAt z).mul
    (hecke_analyticOn D.recipe.A _ hnp z hz)

theorem entire_eq_mask_mul_Lpsi (u : D.Row)
    (hnp : ¬ (D.inducers u).plus.character.IsPrincipal)
    {g : ℂ → ℂ} (hg : Differentiable ℂ g) (h : ∀ s : ℂ, 1 < s.re → g s = D.Lpsi u s) :
    ∀ s : ℂ, 0 < s.re → g s =
      Detector.finiteEulerDeletionMask F (deletionSet D u)
        (fun v => (D.inducers u).plus.character v.asIdeal) s * (heckePlus D u hnp).L s :=
  eq_mask_mul_Lpsi D u hnp (fun z _ => hg.analyticAt z) h

theorem entire_Lpsi_unique (u : D.Row) {g g' : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hg' : Differentiable ℂ g') (h : ∀ s : ℂ, 1 < s.re → g s = D.Lpsi u s)
    (h' : ∀ s : ℂ, 1 < s.re → g' s = D.Lpsi u s) : g = g' :=
  entire_eq_of_eq_right hg hg' fun s hs => (h s hs).trans (h' s hs).symm

theorem entire_eq_heckeOmega (u : D.Row) (hnp : ¬ (D.omega u).character.IsPrincipal)
    {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (h : ∀ s : ℂ, 1 < s.re → g s = Detector.idealLSeries F (D.omega u).character s) :
    ∀ s : ℂ, 0 < s.re → g s = (heckeOmega D u hnp).L s :=
  entire_eq_hecke D.recipe.A (D.omega u) hnp hg h

theorem entire_omega_unique (u : D.Row) {g g' : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hg' : Differentiable ℂ g')
    (h : ∀ s : ℂ, 1 < s.re → g s = Detector.idealLSeries F (D.omega u).character s)
    (h' : ∀ s : ℂ, 1 < s.re → g' s = Detector.idealLSeries F (D.omega u).character s) :
    g = g' :=
  entire_unique D.recipe.A (D.omega u) hg hg' h h'

end Rows

end

end DedekindZetaZeroFree.Quantitative.RowHeckeBridge

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.PoissonRows.ConvexityData
section






namespace DedekindZetaZeroFree.Quantitative.ConvexBridge

noncomputable section

open DedekindZetaZeroFree NumberField
open scoped Classical

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

theorem conductor_bound' :
    ∃ C : ℝ, 0 < C ∧ ∀ u : D.Row, 1 ≤ D.q u →
      (1 + (Ideal.absNorm (D.inducers u).plus.conductor : ℝ) ≤ C * D.q u) ∧
      (1 + (Ideal.absNorm (D.omega u).conductor : ℝ) ≤ C * D.q u) := by
  obtain ⟨C, hC, h⟩ := RowHeckeBridge.conductor_bound D
  exact ⟨C, hC, fun u hu => ⟨(h u hu).1, (h u hu).2⟩⟩

theorem entire_eq_mask_mul (u : D.Row)
    (hnp : ¬ (D.inducers u).plus.character.IsPrincipal)
    {g : ℂ → ℂ} (hg : Differentiable ℂ g) (h : ∀ s : ℂ, 1 < s.re → g s = D.Lpsi u s) :
    ∀ s : ℂ, 0 < s.re → g s =
      Detector.finiteEulerDeletionMask F (RowHeckeBridge.deletionSet D u)
        (fun v => (D.inducers u).plus.character v.asIdeal) s *
        (RowHeckeBridge.hecke D.recipe.A (D.inducers u).plus hnp).L s :=
  RowHeckeBridge.entire_eq_mask_mul_Lpsi D u hnp hg h

end

end DedekindZetaZeroFree.Quantitative.ConvexBridge

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.PoissonRows.FrequencyIdentification
section






namespace DedekindZetaZeroFree.Quantitative.RawFrequencyPublicBridge

noncomputable section

open DedekindZetaZeroFree DedekindZetaZeroFree.PrincipalMellinComparison
open scoped NumberField Classical

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

abbrev Freq (D : FixedData S η) : Type := PrincipalMellinComparison.Frequency D.recipe

abbrev principal (D : FixedData S η) : Freq D := principalFrequency D.recipe

abbrev Raw (D : FixedData S η) : Type :=
  AllRowEuler.InitialSeparation.RawFrequency D.recipe.A

abbrev delSet {D : FixedData S η} (U : Raw D) : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F)) :=
  PrincipalMellinComparison.NonprincipalContinuation.RawHeckeRows.rawDeletionSet U

theorem context_correction (D : FixedData S η) :
    D.recipe.probe.correction = D.context.correction := rfl

def Row.toFreq {D : FixedData S η} (r : D.Row) : Freq D :=
  ⟨⟨r.u, r.isRep.choose⟩, r.isRep.choose_spec⟩

@[simp] theorem Row.toFreq_val {D : FixedData S η} (r : D.Row) : (Row.toFreq r).val.val = r.u :=
  rfl

theorem q_eq_frequencyNorm {D : FixedData S η} (r : D.Row) :
    D.q r = frequencyNorm D.recipe (Row.toFreq r) := rfl

theorem Row.toFreq_injective {D : FixedData S η} : Function.Injective (Row.toFreq (D := D)) := by
  intro r r' h
  exact FixedData.Row.u_injective (congrArg (fun x : Freq D => x.val.val) h)

theorem exists_raw (D : FixedData S η) :
    ∃ U : Freq D → Raw D, ∀ u : Freq D, (U u).u = u.val.val := by
  obtain ⟨_, U, _, hU⟩ := NonprincipalContinuation.RawHeckeRows.actual_context_and_raw_frequencies
    D.recipe
  exact ⟨U, hU⟩

structure Bridge (D : FixedData S η) (U : Freq D → Raw D)
    (P M : Freq D → Detector.PrimitiveFrequencyCharacter F) (plus minus : Freq D → ℂ → ℂ) :
    Prop where
  raw_u : ∀ u, (U u).u = u.val.val
  finite : ∀ u, (delSet (U u)).Finite
  plus_coeff : ∀ (u : Freq D) (I : D.recipe.A.Exterior),
    AllRowEuler.InitialSeparation.plusExteriorCoefficient D.recipe.σ (U u) I =
      Detector.deletedPrimitiveIdealCoefficient F (P u) (delSet (U u)) I.val
  minus_coeff : ∀ (u : Freq D) (I : D.recipe.A.Exterior),
    AllRowEuler.InitialSeparation.minusExteriorCoefficient D.recipe.σ D.recipe.target (U u) I =
      Detector.deletedPrimitiveIdealCoefficient F (M u) (delSet (U u)) I.val
  plus_nonprincipal : ∀ u, u ≠ principal D → ¬ (P u).character.IsPrincipal
  minus_nonprincipal : ∀ u, u ≠ principal D → ¬ (M u).character.IsPrincipal
  plus_diff : ∀ u, u ≠ principal D → DifferentiableOn ℂ (plus u) {s : ℂ | 0 < s.re}
  minus_diff : ∀ u, u ≠ principal D → DifferentiableOn ℂ (minus u) {s : ℂ | 0 < s.re}
  plus_series : ∀ (u : Freq D) (s : ℂ), 1 < s.re →
    plus u s = AllRowEuler.InitialSeparation.plusL D.recipe.σ (U u) s
  minus_series : ∀ (u : Freq D) (s : ℂ), 1 < s.re →
    minus u s = AllRowEuler.InitialSeparation.minusL D.recipe.σ D.recipe.target (U u) s

theorem exists_bridge (D : FixedData S η) :
    ∃ (U : Freq D → Raw D) (P M : Freq D → Detector.PrimitiveFrequencyCharacter F)
      (plus minus : Freq D → ℂ → ℂ), Bridge D U P M plus minus := by
  classical
  obtain ⟨U, hU⟩ := exists_raw D
  obtain ⟨P, M, hfinite, hP, hM⟩ :=
    NonprincipalContinuation.RawHeckeRows.actual_raw_masked_inducers D.recipe D.context
      (context_correction D) U hU
  have hSD (u : Freq D) :
      (D.recipe.A.Sf : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) ⊆ delSet (U u) :=
    Set.subset_union_left
  have hplus (u : Freq D) :=
    NonprincipalContinuation.RawHeckeRows.deleted_exterior_series_continuation D.recipe.A (P u)
      (delSet (U u)) (hfinite u) (hSD u)
      (AllRowEuler.InitialSeparation.plusExteriorCoefficient D.recipe.σ (U u)) (hP u)
  have hminus (u : Freq D) :=
    NonprincipalContinuation.RawHeckeRows.deleted_exterior_series_continuation D.recipe.A (M u)
      (delSet (U u)) (hfinite u) (hSD u)
      (AllRowEuler.InitialSeparation.minusExteriorCoefficient D.recipe.σ D.recipe.target (U u))
      (hM u)
  choose plus hpDiff hpEq using hplus
  choose minus hmDiff hmEq using hminus
  have hnp (u : Freq D) (hu : u ≠ principal D) :=
    NonprincipalContinuation.RawHeckeRows.actual_raw_inducers_nonprincipal
      D.recipe u (U u) (hU u) hu (P u) (M u) (hP u) (hM u)
  exact ⟨U, P, M, plus, minus,
    ⟨hU, hfinite, hP, hM, fun u hu => (hnp u hu).1, fun u hu => (hnp u hu).2,
      fun u hu => hpDiff u (hnp u hu).1, fun u hu => hmDiff u (hnp u hu).2, hpEq, hmEq⟩⟩

namespace Bridge

variable {D : FixedData S η} {U : Freq D → Raw D}
  {P M : Freq D → Detector.PrimitiveFrequencyCharacter F} {plus minus : Freq D → ℂ → ℂ}

theorem quotient_right_eq (h : Bridge D U P M plus minus) (u : Freq D) (ξ w z : ℂ)
    (hξ : ξ.re = 4) (hw : w.re = 4) (hz : z.re = 2) :
    separatedSeries D.recipe u ξ w z =
      (D.recipe.L (6 * z) * plus u w *
        AllRowEuler.InitialSeparation.correctionProduct D.context (U u) ξ w z) / minus u ξ :=
  NonprincipalContinuation.Corridor.initial_continuation_agreement D.recipe D.context U plus minus
    (context_correction D) h.raw_u h.plus_series h.minus_series u ξ w z hξ hw hz

theorem quotient_corridors (h : Bridge D U P M plus minus) :
    ∃ Ω Ωleft : Set (ℂ × ℂ × ℂ),
      (∀ (u : Freq D) (ξ w z : ℂ), u ≠ principal D →
        ξ.re = 4 → w.re = 4 → z.re = 2 →
        separatedSeries D.recipe u ξ w z =
          NonprincipalContinuation.euler D.recipe D.context U plus minus u ξ w z) ∧
      IsOpen Ω ∧
      (∀ ξ w z : ℂ, ξ ∈ comparisonClosedStrip comparisonSigma₁ 4 →
        w ∈ comparisonClosedStrip (3 / 1000) 4 →
        z ∈ comparisonClosedStrip (2 / 5) 2 → (ξ, w, z) ∈ Ω) ∧
      (∀ u : Freq D, u ≠ principal D →
        DifferentiableOn ℂ
          (fun p : ℂ × ℂ × ℂ =>
            NonprincipalContinuation.euler D.recipe D.context U plus minus u p.1 p.2.1 p.2.2) Ω) ∧
      IsOpen Ωleft ∧
      (∀ ξ w z : ℂ, ξ ∈ comparisonClosedStrip (499 / 500) comparisonSigma₁ →
        w.re = 3 / 1000 → z.re = 2 / 5 → (ξ, w, z) ∈ Ωleft) ∧
      (∀ u : Freq D, u ≠ principal D →
        DifferentiableOn ℂ
          (fun p : ℂ × ℂ × ℂ =>
            NonprincipalContinuation.numerator D.recipe D.context U plus u p.1 p.2.1 p.2.2)
          Ωleft) :=
  NonprincipalContinuation.actual_quotient_corridors D.recipe D.context U plus minus
    (context_correction D) h.raw_u h.plus_diff h.minus_diff h.plus_series h.minus_series

theorem plus_conductor_bound (h : Bridge D U P M plus minus) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : Freq D,
      1 + (Ideal.absNorm (P u).conductor : ℝ) ≤ C * frequencyNorm D.recipe u :=
  NonprincipalContinuation.RightBound.ConductorEstimate.raw_plus_inducer_conductor_bound
    D.recipe U h.raw_u P h.plus_coeff

theorem plus_conductor_bound_row (h : Bridge D U P M plus minus) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : D.Row,
      1 + (Ideal.absNorm (P (Row.toFreq r)).conductor : ℝ) ≤ C * D.q r := by
  obtain ⟨C, hC, hb⟩ := h.plus_conductor_bound
  exact ⟨C, hC, fun r => hb (Row.toFreq r)⟩

theorem plus_eq_hecke_mul_mask (h : Bridge D U P M plus minus) (u : Freq D)
    (hu : u ≠ principal D) (w : ℂ) (hw : 0 < w.re) :
    plus u w = (RowHeckeBridge.hecke D.recipe.A (P u) (h.plus_nonprincipal u hu)).L w *
      Detector.finiteEulerDeletionMask F (delSet (U u))
        (fun v => (P u).character v.asIdeal) w :=
  NonprincipalContinuation.RightBound.ConductorEstimate.deleted_exterior_continuation_eq
    D.recipe.A (P u) (RowHeckeBridge.hecke D.recipe.A (P u) (h.plus_nonprincipal u hu))
    (delSet (U u)) (h.finite u) Set.subset_union_left
    (AllRowEuler.InitialSeparation.plusExteriorCoefficient D.recipe.σ (U u)) (h.plus_coeff u)
    (plus u) (h.plus_diff u hu) (h.plus_series u) w hw

theorem minus_eq_hecke_mul_mask (h : Bridge D U P M plus minus) (u : Freq D)
    (hu : u ≠ principal D) (w : ℂ) (hw : 0 < w.re) :
    minus u w = (RowHeckeBridge.hecke D.recipe.A (M u) (h.minus_nonprincipal u hu)).L w *
      Detector.finiteEulerDeletionMask F (delSet (U u))
        (fun v => (M u).character v.asIdeal) w :=
  NonprincipalContinuation.RightBound.ConductorEstimate.deleted_exterior_continuation_eq
    D.recipe.A (M u) (RowHeckeBridge.hecke D.recipe.A (M u) (h.minus_nonprincipal u hu))
    (delSet (U u)) (h.finite u) Set.subset_union_left
    (AllRowEuler.InitialSeparation.minusExteriorCoefficient D.recipe.σ D.recipe.target (U u))
    (h.minus_coeff u) (minus u) (h.minus_diff u hu) (h.minus_series u) w hw

theorem localCorrection_eq (h : Bridge D U P M plus minus) (u : Freq D)
    (p : LocalFiniteSums.ExteriorPrime D.recipe.A) (ξ w z : ℂ) :
    AllRowEuler.InitialSeparation.localCorrection D.context (U u) p ξ w z =
      if ((U u).j p).val = 0 then CorrectionFactors.goodFactor D.context p (U u).u ξ w z
      else CorrectionFactors.badFactor D.context p ((U u).j p) ((U u).theta D.context p) ξ w z :=
  rfl

end Bridge

end

end DedekindZetaZeroFree.Quantitative.RawFrequencyPublicBridge

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.PoissonRows.Convexity
section








namespace DedekindZetaZeroFree.Quantitative.Convex

noncomputable section

open DedekindZetaZeroFree NumberField

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

private lemma rpow_conductor_le {Q q U Cc K e : ℝ} (hCc : 0 < Cc) (hK1 : 1 ≤ K)
    (hK2 : 2 * Cc ≤ K) (hU : 0 ≤ U) (hq : q < 2 * U) (hQ0 : 0 ≤ Q) (hQ : Q ≤ Cc * q)
    (he0 : 0 ≤ e) (he1 : e ≤ 1) : Q ^ e ≤ K * U ^ e := by
  have hQK : Q ≤ K * U := by
    calc Q ≤ Cc * q := hQ
      _ ≤ Cc * (2 * U) := mul_le_mul_of_nonneg_left hq.le hCc.le
      _ = (2 * Cc) * U := by ring
      _ ≤ K * U := mul_le_mul_of_nonneg_right hK2 hU
  have hKe : K ^ e ≤ K := by
    have h := Real.rpow_le_rpow_of_exponent_le hK1 he1
    rwa [Real.rpow_one] at h
  calc Q ^ e ≤ (K * U) ^ e := Real.rpow_le_rpow hQ0 hQK he0
    _ = K ^ e * U ^ e := Real.mul_rpow (by linarith) hU
    _ ≤ K * U ^ e := mul_le_mul_of_nonneg_right hKe (Real.rpow_nonneg hU e)

private lemma num_combine {m n Q q U Y Ce C1 K σ d ε : ℝ} (hCe : 0 < Ce) (hC1 : 0 < C1)
    (hK : 0 < K) (hU : 1 ≤ U) (hq : q < 2 * U) (hq0 : 0 < q) (hd : d ≤ ε) (hε : 0 < ε)
    (hY : 0 ≤ Y) (hm : m ≤ Ce * q ^ (ε / 2)) (hn0 : 0 ≤ n) (hn : n ≤ C1 * Q * Y)
    (hQ : Q ≤ K * U ^ ((1 + d - σ) / 2)) (hQ0 : 0 ≤ Q) :
    m * n ≤ (Ce * 2 ^ (ε / 2) * C1 * K) * U ^ ((1 - σ) / 2 + ε) * Y := by
  have hU0 : 0 < U := by linarith
  have h1 : q ^ (ε / 2) ≤ 2 ^ (ε / 2) * U ^ (ε / 2) := by
    calc q ^ (ε / 2) ≤ (2 * U) ^ (ε / 2) :=
          Real.rpow_le_rpow hq0.le hq.le (by positivity)
      _ = 2 ^ (ε / 2) * U ^ (ε / 2) := Real.mul_rpow (by norm_num) hU0.le
  have h2 : U ^ ((1 + d - σ) / 2) * U ^ (ε / 2) ≤ U ^ ((1 - σ) / 2 + ε) := by
    rw [← Real.rpow_add hU0]
    exact Real.rpow_le_rpow_of_exponent_le hU (by linarith)
  have hA : Ce * q ^ (ε / 2) ≤ Ce * (2 ^ (ε / 2) * U ^ (ε / 2)) :=
    mul_le_mul_of_nonneg_left h1 hCe.le
  have hB : C1 * Q * Y ≤ C1 * (K * U ^ ((1 + d - σ) / 2)) * Y :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ hC1.le) hY
  have hpow : (0 : ℝ) ≤ 2 ^ (ε / 2) := Real.rpow_nonneg (by norm_num) _
  have hc : 0 ≤ Ce * 2 ^ (ε / 2) * C1 * K :=
    mul_nonneg (mul_nonneg (mul_nonneg hCe.le hpow) hC1.le) hK.le
  calc m * n ≤ (Ce * (2 ^ (ε / 2) * U ^ (ε / 2))) * (C1 * (K * U ^ ((1 + d - σ) / 2)) * Y) :=
        mul_le_mul (hm.trans hA) (hn.trans hB) hn0
          (mul_nonneg hCe.le (mul_nonneg hpow (Real.rpow_nonneg hU0.le _)))
    _ = (Ce * 2 ^ (ε / 2) * C1 * K) * (U ^ ((1 + d - σ) / 2) * U ^ (ε / 2)) * Y := by ring
    _ ≤ (Ce * 2 ^ (ε / 2) * C1 * K) * U ^ ((1 - σ) / 2 + ε) * Y :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hc) hY

private lemma det_combine {n Q U Y C1 K σ d ε : ℝ} (hC1 : 0 < C1) (hK : 0 ≤ K) (hU : 1 ≤ U)
    (hd : d ≤ ε) (hε : 0 < ε) (hY : 0 ≤ Y) (hn : n ≤ C1 * Q * Y)
    (hQ : Q ≤ K * U ^ ((1 + d - σ) / 2)) :
    n ≤ (C1 * K) * U ^ ((1 - σ) / 2 + ε) * Y := by
  have h2 : U ^ ((1 + d - σ) / 2) ≤ U ^ ((1 - σ) / 2 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hU (by linarith)
  have hB : C1 * Q * Y ≤ C1 * (K * U ^ ((1 + d - σ) / 2)) * Y :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ hC1.le) hY
  calc n ≤ C1 * (K * U ^ ((1 + d - σ) / 2)) * Y := hn.trans hB
    _ = (C1 * K) * U ^ ((1 + d - σ) / 2) * Y := by ring
    _ ≤ (C1 * K) * U ^ ((1 - σ) / 2 + ε) * Y :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h2 (mul_nonneg hC1.le hK)) hY

private lemma mono_const {A C P Y x : ℝ} (h : x ≤ A * P * Y) (hAC : A ≤ C) (hP : 0 ≤ P)
    (hY : 0 ≤ Y) : x ≤ C * P * Y :=
  h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAC hP) hY)

theorem convexity :
    ∃ A_F : ℝ, 0 ≤ A_F ∧ ∀ ε : ℝ, 0 < ε → ∀ σs : ℝ, 0 < σs → ∃ C : ℝ, 0 < C ∧
      (∀ u : D.Row, u.toFrequency.u ≠ 1 → ∀ U : ℝ, 2 ≤ U → U ≤ D.q u → D.q u < 2 * U →
        ∀ g : ℂ → ℂ, Differentiable ℂ g → (∀ s : ℂ, 1 < s.re → g s = D.Lpsi u s) →
        ∀ σ t : ℝ, σs ≤ σ → σ ≤ 1 →
          ‖g ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
            C * U ^ ((1 - σ) / 2 + ε) * (2 + |t|) ^ A_F) ∧
      (∀ u : D.Row, u.toFrequency.u ≠ 1 → ∀ U : ℝ, 2 ≤ U → U ≤ D.q u → D.q u < 2 * U →
        ∀ g : ℂ → ℂ, Differentiable ℂ g →
        (∀ s : ℂ, 1 < s.re → g s = Detector.idealLSeries F (D.omega u).character s) →
        ∀ σ t : ℝ, 0 ≤ σ → σ ≤ 1 →
          ‖g ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
            C * U ^ ((1 - σ) / 2 + ε) * (2 + |t|) ^ A_F) := by
  classical
  have hF : NumberField.IsTotallyComplex F :=
    primitive12_totallyComplex F D.recipe.A.zeta12 D.recipe.A.primitive_zeta12
  obtain ⟨A_F, hA0, hconv⟩ := convex_normalized F hF
  refine (ConvexBridge.conductor_bound' D).elim fun Cc hhc => ?_
  obtain ⟨hCc, hcb⟩ := hhc
  refine ⟨A_F, hA0, fun ε hε σs hσs => ?_⟩
  obtain ⟨d, hd0, hd1, hdε⟩ : ∃ d : ℝ, 0 < d ∧ d ≤ 1 / 10 ∧ d ≤ ε :=
    ⟨min (1 / 10) ε, lt_min (by norm_num) hε, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨C1, hC1, hnorm⟩ := hconv d hd0 hd1
  refine (EulerDeletion.euler_product_bound_with_S D σs hσs (ε / 2) (by positivity)).elim
    fun Ce hhe => ?_
  obtain ⟨hCe, heb⟩ := hhe
  obtain ⟨K, hK1, hK2⟩ : ∃ K : ℝ, 1 ≤ K ∧ 2 * Cc ≤ K :=
    ⟨max 1 (2 * Cc), le_max_left _ _, le_max_right _ _⟩
  have hK0 : 0 < K := lt_of_lt_of_le one_pos hK1
  have h2pos : (0 : ℝ) < 2 ^ (ε / 2) := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨Ce * 2 ^ (ε / 2) * C1 * K + C1 * K,
    add_pos (mul_pos (mul_pos (mul_pos hCe h2pos) hC1) hK0) (mul_pos hC1 hK0), ?_, ?_⟩
  · intro u hu U hU2 hUq hUq2 g hg hgs σ t hσ1 hσ2
    obtain ⟨hnpP, -⟩ := RowNonprincipal.inducers_nonprincipal D u hu
    have hq1 : 1 ≤ D.q u := (by norm_num : (1:ℝ) ≤ 2).trans (hU2.trans hUq)
    have hq0 : 0 < D.q u := lt_of_lt_of_le one_pos hq1
    have hσpos : 0 < σ := lt_of_lt_of_le hσs hσ1
    obtain ⟨s, hs⟩ : ∃ s : ℂ, s = (σ : ℂ) + (t : ℂ) * Complex.I := ⟨_, rfl⟩
    rw [← hs]
    have hsre : s.re = σ := by rw [hs]; simp
    have hsim : s.im = t := by rw [hs]; simp
    have hg_eq := ConvexBridge.entire_eq_mask_mul D u hnpP hg hgs s (by rw [hsre]; exact hσpos)
    have hN_eq := nonprincipalHeckeEntireContinuation_eq F hF (D.inducers u).plus.conductor
      (D.inducers u).plus.conductor_ne_zero (D.inducers u).plus.character
      (RowHeckeBridge.hecke D.recipe.A (D.inducers u).plus hnpP) s (by rw [hsre]; exact hσpos)
    have hmask := (RowHeckeBridge.mask_norm_le D u (D.inducers u).plus σs hσs s
      (by rw [hsre]; exact hσ1)).1
    have hprod := (heb u hq1).1
    have hNb := hnorm (D.inducers u).plus.conductor (D.inducers u).plus.conductor_ne_zero
      (D.inducers u).plus.character (D.inducers u).plus.primitive hnpP
      (RowHeckeBridge.hecke D.recipe.A (D.inducers u).plus hnpP) s (by rw [hsre]; linarith only [hd0, hσpos]) (by rw [hsre]; linarith only [hσ2, hd0])
    rw [hsre, hsim] at hNb
    have hQ := rpow_conductor_le (Q := 1 + (Ideal.absNorm (D.inducers u).plus.conductor : ℝ))
      (q := D.q u) (U := U) (K := K) (e := (1 + d - σ) / 2) hCc hK1 hK2 (by linarith only [hU2]) hUq2
      (by positivity) (hcb u hq1).1 (by linarith only [hσ2, hd0]) (by linarith only [hσpos, hd1])
    have hnorm_eq : ‖g s‖ = ‖Detector.finiteEulerDeletionMask F (RowHeckeBridge.deletionSet D u)
        (fun v => (D.inducers u).plus.character v.asIdeal) s‖ *
        ‖nonprincipalHeckeEntireContinuation F (D.inducers u).plus.conductor
          (D.inducers u).plus.character (RowHeckeBridge.hecke D.recipe.A (D.inducers u).plus hnpP) s‖ := by
      exact (congrArg norm hg_eq).trans ((norm_mul _ _).trans
        (congrArg (fun x => _ * ‖x‖) hN_eq.symm))
    rw [hnorm_eq]
    have hY : (0 : ℝ) ≤ (2 + |t|) ^ A_F := by positivity
    have hnum := num_combine (Q := (1 + (Ideal.absNorm (D.inducers u).plus.conductor : ℝ)) ^
        ((1 + d - σ) / 2)) hCe hC1 hK0 (by linarith only [hU2]) hUq2 hq0 hdε hε hY
      (hmask.trans hprod) (norm_nonneg _) hNb hQ (by positivity)
    exact mono_const hnum (le_add_of_nonneg_right (mul_nonneg hC1.le hK0.le))
      (Real.rpow_nonneg (by linarith only [hU2]) _) hY
  · intro u hu U hU2 hUq hUq2 g hg hgs σ t hσ1 hσ2
    obtain ⟨-, hnpO⟩ := RowNonprincipal.inducers_nonprincipal D u hu
    have hq1 : 1 ≤ D.q u := (by norm_num : (1:ℝ) ≤ 2).trans (hU2.trans hUq)
    obtain ⟨s, hs⟩ : ∃ s : ℂ, s = (σ : ℂ) + (t : ℂ) * Complex.I := ⟨_, rfl⟩
    rw [← hs]
    have hsre : s.re = σ := by rw [hs]; simp
    have hsim : s.im = t := by rw [hs]; simp
    have hN_eq : ∀ z : ℂ, 0 < z.re →
        nonprincipalHeckeEntireContinuation F (D.omega u).conductor (D.omega u).character
          (RowHeckeBridge.heckeOmega D u hnpO) z = (RowHeckeBridge.heckeOmega D u hnpO).L z :=
      fun z hz => nonprincipalHeckeEntireContinuation_eq F hF (D.omega u).conductor
        (D.omega u).conductor_ne_zero (D.omega u).character
        (RowHeckeBridge.heckeOmega D u hnpO) z hz
    have hgN : g = nonprincipalHeckeEntireContinuation F (D.omega u).conductor
        (D.omega u).character (RowHeckeBridge.heckeOmega D u hnpO) :=
      RowHeckeBridge.entire_eq_of_eq_right hg
        (nonprincipalHeckeEntireContinuation_differentiable F hF (D.omega u).conductor
          (D.omega u).conductor_ne_zero (D.omega u).character
          (RowHeckeBridge.heckeOmega D u hnpO))
        (fun z hz => (RowHeckeBridge.entire_eq_heckeOmega D u hnpO hg hgs z (by linarith only [hz])).trans
          (hN_eq z (by linarith only [hz])).symm)
    have hNb := hnorm (D.omega u).conductor (D.omega u).conductor_ne_zero
      (D.omega u).character (D.omega u).primitive hnpO
      (RowHeckeBridge.heckeOmega D u hnpO) s (by rw [hsre]; linarith only [hd0, hσ1])
      (by rw [hsre]; linarith only [hσ2, hd0])
    rw [hsre, hsim] at hNb
    have hcb2 : 1 + (Ideal.absNorm (D.omega u).conductor : ℝ) ≤ Cc * D.q u := (hcb u hq1).2
    have hQ := rpow_conductor_le (Q := 1 + (Ideal.absNorm (D.omega u).conductor : ℝ))
      (q := D.q u) (U := U) (K := K) (e := (1 + d - σ) / 2) hCc hK1 hK2 (by linarith only [hU2]) hUq2
      (by positivity) hcb2 (by linarith only [hσ2, hd0]) (by linarith only [hσ1, hd1])
    rw [hgN]
    have hY : (0 : ℝ) ≤ (2 + |t|) ^ A_F := by positivity
    have hdet := det_combine hC1 hK0.le (by linarith only [hU2]) hdε hε hY hNb hQ
    exact mono_const hdet (le_add_of_nonneg_left
      (mul_nonneg (mul_nonneg (mul_nonneg hCe.le h2pos.le) hC1.le) hK0.le))
      (Real.rpow_nonneg (by linarith only [hU2]) _) hY

theorem convexity_numerator_line :
    ∃ A_F : ℝ, 0 ≤ A_F ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ u : D.Row, u.toFrequency.u ≠ 1 → ∀ U : ℝ, 2 ≤ U → U ≤ D.q u → D.q u < 2 * U →
        ∀ g : ℂ → ℂ, Differentiable ℂ g → (∀ s : ℂ, 1 < s.re → g s = D.Lpsi u s) →
        ∀ t : ℝ,
          ‖g (((3 / 25 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
            C * U ^ ((11 / 25 : ℝ) + ε) * (2 + |t|) ^ A_F := by
  obtain ⟨A_F, hA0, hconv⟩ := convexity (D := D)
  refine ⟨A_F, hA0, fun ε hε => ?_⟩
  obtain ⟨C, hC, h1, -⟩ := hconv ε hε (3 / 25 : ℝ) (by norm_num)
  refine ⟨C, hC, fun u hu U hU2 hUq hUq2 g hg hgs t => ?_⟩
  have key := h1 u hu U hU2 hUq hUq2 g hg hgs (3 / 25 : ℝ) t le_rfl (by norm_num)
  have e : U ^ ((11 / 25 : ℝ) + ε) = U ^ ((1 - 3 / 25 : ℝ) / 2 + ε) := by norm_num
  rw [e]
  exact key

theorem convexity_detector_line :
    ∃ A_F : ℝ, 0 ≤ A_F ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ u : D.Row, u.toFrequency.u ≠ 1 → ∀ U : ℝ, 2 ≤ U → U ≤ D.q u → D.q u < 2 * U →
        ∀ g : ℂ → ℂ, Differentiable ℂ g →
        (∀ s : ℂ, 1 < s.re → g s = Detector.idealLSeries F (D.omega u).character s) →
        ∀ t : ℝ,
          ‖g (((1 / 100 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
            C * U ^ ((99 / 200 : ℝ) + ε) * (2 + |t|) ^ A_F := by
  obtain ⟨A_F, hA0, hconv⟩ := convexity (D := D)
  refine ⟨A_F, hA0, fun ε hε => ?_⟩
  obtain ⟨C, hC, -, h2⟩ := hconv ε hε 1 (by norm_num)
  refine ⟨C, hC, fun u hu U hU2 hUq hUq2 g hg hgs t => ?_⟩
  have key := h2 u hu U hU2 hUq hUq2 g hg hgs (1 / 100 : ℝ) t (by norm_num) (by norm_num)
  have e : U ^ ((99 / 200 : ℝ) + ε) = U ^ ((1 - 1 / 100 : ℝ) / 2 + ε) := by norm_num
  rw [e]
  exact key

end

end DedekindZetaZeroFree.Quantitative.Convex

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.PoissonRows.Reciprocals.LogarithmicDiskBounds
section







namespace DedekindZetaZeroFree.Quantitative.ReciprocalLogDiskAux

open DedekindZetaZeroFree NumberField Metric
open scoped Classical

theorem exists_analytic_log_ball {g : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hg : AnalyticOnNhd ℂ g (Metric.ball c R)) (h0 : ∀ s ∈ Metric.ball c R, g s ≠ 0)
    {w : ℂ} (hw : Complex.exp w = g c) (hR : 0 < R) :
    ∃ ℓ : ℂ → ℂ, AnalyticOnNhd ℂ ℓ (Metric.ball c R) ∧
      (∀ s ∈ Metric.ball c R, g s = Complex.exp (ℓ s)) ∧ ℓ c = w := by
  have hq : AnalyticOnNhd ℂ (fun s => deriv g s / g s) (Metric.ball c R) :=
    fun s hs => ((hg.deriv) s hs).div (hg s hs) (h0 s hs)
  obtain ⟨F, hF⟩ := (hq.differentiableOn).isExactOn_ball (c := c) (r := R)
  have hFd : DifferentiableOn ℂ F (Metric.ball c R) := fun s hs => (hF s hs).differentiableAt.differentiableWithinAt
  set ℓ : ℂ → ℂ := fun s => F s - F c + w with hℓ
  have hdiff : DifferentiableOn ℂ ℓ (Metric.ball c R) := by
    intro s hs
    exact ((hFd s hs).sub (differentiableWithinAt_const _)).add (differentiableWithinAt_const _)
  have hcmem : c ∈ Metric.ball c R := mem_ball_self hR
  refine ⟨ℓ, hdiff.analyticOnNhd isOpen_ball, ?_, by simp [hℓ]⟩

  set k : ℂ → ℂ := fun s => g s * Complex.exp (-ℓ s) with hk
  have hdA : ∀ s ∈ Metric.ball c R, DifferentiableAt ℂ ℓ s := fun s hs =>
    (hdiff s hs).differentiableAt (isOpen_ball.mem_nhds hs)
  have hkd : DifferentiableOn ℂ k (Metric.ball c R) := by
    intro s hs
    exact DifferentiableAt.differentiableWithinAt
      (DifferentiableAt.mul ((hg s hs).differentiableAt) ((hdA s hs).neg.cexp))
  have hk0 : (Metric.ball c R).EqOn (deriv k) 0 := by
    intro s hs
    have hgs : HasDerivAt g (deriv g s) s := ((hg s hs).differentiableAt).hasDerivAt
    have hlin : HasDerivAt ℓ (deriv g s / g s) s := by
      have := hF s hs
      simpa [hℓ] using this.sub_const (F c) |>.add_const w
    have hexp : HasDerivAt (fun s => Complex.exp (-ℓ s)) (Complex.exp (-ℓ s) * (-(deriv g s / g s))) s := by
      have := (hlin.neg).cexp
      simpa using this
    have hkd' : HasDerivAt k (deriv g s * Complex.exp (-ℓ s) + g s * (Complex.exp (-ℓ s) * -(deriv g s / g s))) s :=
      hgs.mul hexp
    show deriv k s = 0
    rw [hkd'.deriv]
    have hgne := h0 s hs
    field_simp
    ring
  have hconst : ∀ x ∈ Metric.ball c R, ∀ y ∈ Metric.ball c R, k x = k y := fun x hx y hy =>
    isOpen_ball.is_const_of_deriv_eq_zero (convex_ball c R).isPreconnected hkd hk0 hx hy
  intro s hs
  have hkc : k s = k c := hconst s hs c hcmem
  have hkc' : k c = 1 := by
    simp only [hk, hℓ, sub_self, zero_add, Complex.exp_neg, hw]
    exact mul_inv_cancel₀ (h0 c hcmem)
  have hks : k s = 1 := hkc.trans hkc'
  have hone : Complex.exp (ℓ s) * Complex.exp (-ℓ s) = 1 := by
    rw [← Complex.exp_add]; simp
  simp only [hk] at hks
  calc g s = g s * (Complex.exp (ℓ s) * Complex.exp (-ℓ s)) := by rw [hone, mul_one]
    _ = Complex.exp (ℓ s) * (g s * Complex.exp (-ℓ s)) := by ring
    _ = Complex.exp (ℓ s) := by rw [hks, mul_one]

theorem analytic_log_unique_ball {ℓ₁ ℓ₂ : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (h₁ : AnalyticOnNhd ℂ ℓ₁ (Metric.ball c R)) (h₂ : AnalyticOnNhd ℂ ℓ₂ (Metric.ball c R))
    (he : ∀ s ∈ Metric.ball c R, Complex.exp (ℓ₁ s) = Complex.exp (ℓ₂ s)) (hc : ℓ₁ c = ℓ₂ c) :
    ∀ s ∈ Metric.ball c R, ℓ₁ s = ℓ₂ s := by
  set f : ℂ → ℂ := fun s => ℓ₁ s - ℓ₂ s with hf
  have hfd : DifferentiableOn ℂ f (Metric.ball c R) :=
    (h₁.differentiableOn.sub h₂.differentiableOn)
  have hexp : ∀ s ∈ Metric.ball c R, Complex.exp (f s) = 1 := by
    intro s hs
    simp only [hf]
    rw [Complex.exp_sub, he s hs, div_self (Complex.exp_ne_zero _)]
  have hderiv : (Metric.ball c R).EqOn (deriv f) 0 := by
    intro s hs
    have hfs : DifferentiableAt ℂ f s := hfd.differentiableAt (isOpen_ball.mem_nhds hs)
    have hcomp : HasDerivAt (fun z => Complex.exp (f z)) (Complex.exp (f s) * deriv f s) s :=
      (hfs.hasDerivAt).cexp
    have hEq : (fun z => Complex.exp (f z)) =ᶠ[nhds s] fun _ => (1 : ℂ) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hs) (fun z hz => hexp z hz)
    have h1 : HasDerivAt (fun z => Complex.exp (f z)) 0 s :=
      (hasDerivAt_const s (1 : ℂ)).congr_of_eventuallyEq hEq
    have := hcomp.unique h1
    rw [hexp s hs, one_mul] at this
    simpa using this
  have hconst : ∀ x ∈ Metric.ball c R, ∀ y ∈ Metric.ball c R, f x = f y := fun x hx y hy =>
    isOpen_ball.is_const_of_deriv_eq_zero (convex_ball c R).isPreconnected hfd hderiv hx hy
  intro s hs
  have : f s = f c := hconst s hs c (mem_ball_self hR)
  simp only [hf] at this
  rw [hc] at this
  linear_combination this

private theorem bc_aux {ℓ : ℂ → ℂ} {c : ℂ} {R r : ℝ} (hr : 0 < r) (hrR : r < R)
    (hℓ : AnalyticOnNhd ℂ ℓ (Metric.ball c R)) {A : ℝ} (hA : 0 < A)
    (hRe : ∀ s ∈ Metric.ball c R, (ℓ s - ℓ c).re ≤ A) :
    ∀ s ∈ closedBall c r, ‖ℓ s - ℓ c‖ ≤ 2 * A * r / (R - r) := by
  have hR : 0 < R := hr.trans hrR
  set h : ℂ → ℂ := fun s => ℓ s - ℓ c with hh
  have hpos : ∀ s ∈ Metric.ball c R, 0 < (2 * (A : ℂ) - h s).re := by
    intro s hs
    have := hRe s hs
    simp only [hh] at this ⊢
    simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.ofReal_re,
      Complex.im_ofNat, Complex.ofReal_im] at this ⊢
    linarith
  have hne : ∀ s ∈ Metric.ball c R, 2 * (A : ℂ) - h s ≠ 0 := by
    intro s hs h0
    have := hpos s hs
    rw [h0] at this
    simp at this
  set φ : ℂ → ℂ := fun s => h s / (2 * (A : ℂ) - h s) with hφ
  have hhd : DifferentiableOn ℂ h (Metric.ball c R) :=
    hℓ.differentiableOn.sub (differentiableOn_const _)
  have hφd : DifferentiableOn ℂ φ (Metric.ball c R) :=
    hhd.div (differentiableOn_const _ |>.sub hhd) hne
  have hφ1 : ∀ s ∈ Metric.ball c R, ‖φ s‖ ≤ 1 := by
    intro s hs
    simp only [hφ, norm_div]
    have hn : 0 < ‖2 * (A : ℂ) - h s‖ := norm_pos_iff.mpr (hne s hs)
    rw [div_le_one hn]
    have := hRe s hs
    have h2 : ‖h s‖ ^ 2 ≤ ‖2 * (A : ℂ) - h s‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [hh] at this ⊢
      simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.ofReal_re,
        Complex.im_ofNat, Complex.ofReal_im, Complex.sub_im, Complex.mul_im] at this ⊢
      nlinarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2
  have hφc : φ c = 0 := by simp [hφ, hh]
  have hmaps : Set.MapsTo φ (Metric.ball c R) (closedBall (φ c) 1) := by
    intro s hs
    rw [hφc]
    simpa using hφ1 s hs
  intro s hs
  have hsR : s ∈ Metric.ball c R := by
    refine closedBall_subset_ball hrR hs
  have hS := Complex.dist_le_div_mul_dist_of_mapsTo_ball hφd hmaps hsR
  rw [hφc, dist_zero_right, dist_eq_norm] at hS
  have hsr : ‖s - c‖ ≤ r := by simpa [dist_eq_norm] using hs
  have ht : ‖φ s‖ ≤ r / R := by
    calc ‖φ s‖ ≤ 1 / R * ‖s - c‖ := hS
      _ ≤ 1 / R * r := by gcongr
      _ = r / R := by ring
  have heq : h s * (1 + φ s) = 2 * (A : ℂ) * φ s := by
    have := hne s hsR
    simp only [hφ]
    field_simp
    ring
  have htl : r / R < 1 := (div_lt_one hR).2 hrR
  have h1 : 1 - r / R ≤ ‖1 + φ s‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-φ s)
    simp only [norm_neg, norm_one, sub_neg_eq_add] at this
    linarith
  have h1pos : 0 < 1 - r / R := by linarith
  have hnorm : ‖h s‖ * ‖1 + φ s‖ = 2 * A * ‖φ s‖ := by
    have := congrArg norm heq
    rw [norm_mul, norm_mul, norm_mul] at this
    simpa [abs_of_pos hA] using this
  have hfin : ‖h s‖ * (1 - r / R) ≤ 2 * A * (r / R) := by
    calc ‖h s‖ * (1 - r / R) ≤ ‖h s‖ * ‖1 + φ s‖ := by gcongr
      _ = 2 * A * ‖φ s‖ := hnorm
      _ ≤ 2 * A * (r / R) := by gcongr
  have hRr : 0 < R - r := by linarith
  have : 1 - r / R = (R - r) / R := by field_simp
  rw [this] at hfin
  rw [le_div_iff₀ hRr]
  have hfin' : ‖h s‖ * (R - r) ≤ 2 * A * r := by
    have := hfin
    rw [mul_div_assoc', div_le_iff₀ hR] at this
    have e : 2 * A * (r / R) * R = 2 * A * r := by field_simp
    rw [e] at this
    exact this
  exact hfin'

theorem borel_caratheodory {ℓ : ℂ → ℂ} {c : ℂ} {R r M : ℝ} (hr : 0 < r) (hrR : r < R)
    (hM0 : 0 ≤ M) (hℓ : AnalyticOnNhd ℂ ℓ (Metric.ball c R))
    (hM : ∀ s ∈ Metric.ball c R, (ℓ s).re ≤ M) :
    ∀ s ∈ closedBall c r,
      ‖ℓ s‖ ≤ 2 * r / (R - r) * M + (R + r) / (R - r) * ‖ℓ c‖ := by
  intro s hs
  have hR : 0 < R := hr.trans hrR
  have hRr : 0 < R - r := by linarith
  set A0 : ℝ := M + ‖ℓ c‖ with hA0
  have hA00 : 0 ≤ A0 := by positivity
  have key : ‖ℓ s - ℓ c‖ ≤ 2 * A0 * r / (R - r) := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hA : 0 < A0 + ε * (R - r) / (2 * r) := by positivity
    have := bc_aux hr hrR hℓ hA (fun s hs => by
      have h1 := hM s hs
      have h2 : (ℓ c).re ≥ -‖ℓ c‖ := by
        have := Complex.abs_re_le_norm (ℓ c)
        linarith [neg_abs_le (ℓ c).re]
      have h3 : 0 ≤ ε * (R - r) / (2 * r) := by positivity
      simp only [Complex.sub_re]
      linarith) s hs
    refine this.trans (le_of_eq ?_)
    field_simp
  have hle : ‖ℓ s‖ ≤ ‖ℓ s - ℓ c‖ + ‖ℓ c‖ := by
    have := norm_add_le (ℓ s - ℓ c) (ℓ c)
    simpa using this
  have e : 2 * A0 * r / (R - r) + ‖ℓ c‖ =
      2 * r / (R - r) * M + (R + r) / (R - r) * ‖ℓ c‖ := by
    simp only [hA0]
    field_simp
    ring
  linarith

section EulerLog

open DedekindZetaZeroFree.ExteriorIdealEuler DedekindZetaZeroFree.HeckeLogProof

private def primeEquiv (F : Type) [Field F] [NumberField F] :
    {P : Ideal (𝓞 F) // P.IsPrime ∧ P ≠ ⊥} ≃ PrimeIndex (⊤ : Ideal (𝓞 F)) where
  toFun P := ⟨⟨P.1, P.2.2, by simp⟩, (Ideal.prime_iff_isPrime P.2.2).2 P.2.1⟩
  invFun p := ⟨p.1.1, (Ideal.prime_iff_isPrime p.1.2.1).1 p.2, p.1.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem char_pow {F : Type} [Field F] [NumberField F] (ω : Detector.PrimitiveFrequencyCharacter F)
    (I : Ideal (𝓞 F)) (k : ℕ) : ω.character (I ^ k) = ω.character I ^ k := by
  induction k with
  | zero => simpa using ω.character.map_top'
  | succ k ih => rw [pow_succ, ω.character.map_mul', ih, pow_succ]

private theorem inner_eq {F : Type} [Field F] [NumberField F] (ω : Detector.PrimitiveFrequencyCharacter F)
    (s : ℂ) (hs : 1 < s.re) (P : {P : Ideal (𝓞 F) // P.IsPrime ∧ P ≠ ⊥}) :
    ∑' k : ℕ, ω.character (P.1 ^ (k + 1)) /
            (((k : ℂ) + 1) * (Ideal.absNorm P.1 : ℂ) ^ (((k : ℂ) + 1) * s)) =
      -Complex.log (1 - primeTerm (fun I : ExteriorIdeal (⊤ : Ideal (𝓞 F)) => ω.character I.val) s
        (primeEquiv F P)) := by
  have ha := ray_isCoefficient ω.conductor ω.conductor_ne_zero ω.character
  have hlt := norm_primeTerm_lt_one _ ha s hs (primeEquiv F P)
  have hN : (Ideal.absNorm P.1 : ℂ) ≠ 0 := by
    exact_mod_cast (Ideal.absNorm_eq_zero_iff.not.mpr P.2.2)
  have h := (Complex.hasSum_taylorSeries_neg_log' hlt).tsum_eq
  rw [← h]
  refine tsum_congr fun k => ?_
  have e1 : primeTerm (fun I : ExteriorIdeal (⊤ : Ideal (𝓞 F)) => ω.character I.val) s
        (primeEquiv F P) = ω.character P.1 * (Ideal.absNorm P.1 : ℂ) ^ (-s) := rfl
  rw [e1, char_pow, mul_pow, ← Complex.cpow_nat_mul, Nat.cast_add, Nat.cast_one,
    mul_neg, Complex.cpow_neg]
  have hk : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have hpow : (Ideal.absNorm P.1 : ℂ) ^ (((k : ℂ) + 1) * s) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; simp [hN]
  field_simp

private theorem sum_eq_eulerLog {F : Type} [Field F] [NumberField F]
    (ω : Detector.PrimitiveFrequencyCharacter F) (s : ℂ) (hs : 1 < s.re) :
    ∑' P : {P : Ideal (𝓞 F) // P.IsPrime ∧ P ≠ ⊥},
          ∑' k : ℕ, ω.character (P.1 ^ (k + 1)) /
            (((k : ℂ) + 1) * (Ideal.absNorm P.1 : ℂ) ^ (((k : ℂ) + 1) * s)) =
      eulerLog (fun I : ExteriorIdeal (⊤ : Ideal (𝓞 F)) => ω.character I.val) s := by
  unfold eulerLog
  rw [← (primeEquiv F).tsum_eq]
  exact tsum_congr fun P => inner_eq ω s hs P

theorem euler_log_facts (F : Type) [Field F] [NumberField F] :
    ∃ E : ℝ, 0 < E ∧ ∀ ω : Detector.PrimitiveFrequencyCharacter F,
      AnalyticOnNhd ℂ (fun s : ℂ =>
        ∑' P : {P : Ideal (𝓞 F) // P.IsPrime ∧ P ≠ ⊥},
          ∑' k : ℕ, ω.character (P.1 ^ (k + 1)) /
            (((k : ℂ) + 1) * (Ideal.absNorm P.1 : ℂ) ^ (((k : ℂ) + 1) * s)))
        {s : ℂ | 1 < s.re} ∧
      (∀ s : ℂ, 1 < s.re →
        Complex.exp (∑' P : {P : Ideal (𝓞 F) // P.IsPrime ∧ P ≠ ⊥},
          ∑' k : ℕ, ω.character (P.1 ^ (k + 1)) /
            (((k : ℂ) + 1) * (Ideal.absNorm P.1 : ℂ) ^ (((k : ℂ) + 1) * s))) =
          Detector.idealLSeries F ω.character s) ∧
      (∀ s : ℂ, 1001 / 1000 ≤ s.re →
        ‖∑' P : {P : Ideal (𝓞 F) // P.IsPrime ∧ P ≠ ⊥},
          ∑' k : ℕ, ω.character (P.1 ^ (k + 1)) /
            (((k : ℂ) + 1) * (Ideal.absNorm P.1 : ℂ) ^ (((k : ℂ) + 1) * s))‖ ≤ E) := by
  refine ⟨(3 / 2 : ℝ) * ∑' I : NonzeroIdeal F, (idealNorm I.val) ^ (-(1001 / 1000 : ℝ)) + 1,
    ?_, fun ω => ?_⟩
  · have : 0 ≤ ∑' I : NonzeroIdeal F, (idealNorm I.val) ^ (-(1001 / 1000 : ℝ)) :=
      tsum_nonneg fun I => Real.rpow_nonneg (by unfold idealNorm; positivity) _
    linarith
  have ha := ray_isCoefficient ω.conductor ω.conductor_ne_zero ω.character
  have hopen : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  refine ⟨?_, ?_, ?_⟩
  · refine ((eulerLog_differentiableOn _ ha).analyticOnNhd hopen).congr hopen ?_
    intro s hs
    exact (sum_eq_eulerLog ω s hs).symm
  · intro s hs
    rw [sum_eq_eulerLog ω s hs, exp_eulerLog _ ha s hs]
    unfold Detector.idealLSeries
    set g : Ideal (𝓞 F) → ℂ := fun n => if n ≠ ⊥ then ω.character n * (Ideal.absNorm n : ℂ) ^ (-s)
      else 0 with hg
    have hsupp : Function.support g ⊆ {I : Ideal (𝓞 F) | I ≠ ⊥ ∧ I ⊔ ⊤ = ⊤} := by
      intro I hI
      simp only [Function.mem_support] at hI
      refine ⟨?_, by simp⟩
      intro h
      exact hI (by simp [hg, h])
    rw [← tsum_subtype_eq_of_support_subset (f := g) hsupp]
    refine tsum_congr fun I => ?_
    have := I.2.1
    simp [hg, summand, this]
  · intro s hs
    have hs1 : 1 < s.re := by linarith
    rw [sum_eq_eulerLog ω s hs1]
    have := eulerLog_norm_le _ ha (1001 / 1000) (by norm_num) s hs
    linarith

end EulerLog

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

theorem convexity_upper_bound (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ C K : ℝ, 0 < C ∧ 0 ≤ K ∧
      ∀ u : D.Row, u.u ≠ 1 → ∀ U : ℝ, 2 ≤ U → U ≤ D.q u → D.q u < 2 * U →
        ∀ g : ℂ → ℂ, Differentiable ℂ g →
        (∀ s : ℂ, 1 < s.re → g s = Detector.idealLSeries F (D.omega u).character s) →
        ∀ s : ℂ, 4 / 5 ≤ s.re → s.re ≤ 4 → |s.im| ≤ 5 * U ^ ρ →
          ‖g s‖ ≤ C * U ^ K := by
  classical
  have hF : NumberField.IsTotallyComplex F :=
    primitive12_totallyComplex F D.recipe.A.zeta12 D.recipe.A.primitive_zeta12
  obtain ⟨A_F, hA0, hconv⟩ := convex_normalized F hF
  obtain ⟨C1, hC1, hnorm⟩ := hconv (1 / 100) (by norm_num) (by norm_num)
  obtain ⟨Cc, hCc, hcb⟩ := ConvexBridge.conductor_bound' D
  obtain ⟨E, hE, hlog⟩ := euler_log_facts F
  have hCtot : 0 < C1 * (2 * Cc) * 7 ^ A_F + Real.exp E :=
    add_pos (mul_pos (mul_pos hC1 (mul_pos (by norm_num) hCc)) (by positivity)) (Real.exp_pos E)
  refine ⟨C1 * (2 * Cc) * 7 ^ A_F + Real.exp E, 1 + ρ * A_F, hCtot,
    by have := mul_nonneg hρ.le hA0; linarith, ?_⟩
  intro u hu U hU2 hUq hUq2 g hg hgs s hs1 hs2 hsim
  have hU0 : 0 < U := by linarith
  have hU1 : 1 ≤ U := by linarith
  have hq1 : 1 ≤ D.q u := (by norm_num : (1:ℝ) ≤ 2).trans (hU2.trans hUq)
  have hKU : 1 ≤ U ^ (1 + ρ * A_F) := Real.one_le_rpow hU1 (by have := mul_nonneg hρ.le hA0; linarith)
  have hKnn : 0 ≤ U ^ (1 + ρ * A_F) := Real.rpow_nonneg hU0.le _
  by_cases hσ : s.re ≤ 1 + 1 / 100
  ·
    have hnpO : ¬ (D.omega u).character.IsPrincipal :=
      (RowNonprincipal.inducers_nonprincipal D u hu).2
    have hpos : 0 < s.re := by linarith
    have hg_eq : g s = nonprincipalHeckeEntireContinuation F (D.omega u).conductor
        (D.omega u).character (RowHeckeBridge.heckeOmega D u hnpO) s :=
      (RowHeckeBridge.entire_eq_heckeOmega D u hnpO hg hgs s hpos).trans
        (nonprincipalHeckeEntireContinuation_eq F hF (D.omega u).conductor
          (D.omega u).conductor_ne_zero (D.omega u).character
          (RowHeckeBridge.heckeOmega D u hnpO) s hpos).symm
    have hNb := hnorm (D.omega u).conductor (D.omega u).conductor_ne_zero
      (D.omega u).character (D.omega u).primitive hnpO
      (RowHeckeBridge.heckeOmega D u hnpO) s (by linarith) hσ
    have hcb2 : 1 + (Ideal.absNorm (D.omega u).conductor : ℝ) ≤ Cc * D.q u := (hcb u hq1).2
    have hQ1 : 1 ≤ 1 + (Ideal.absNorm (D.omega u).conductor : ℝ) := by
      have : (0 : ℝ) ≤ (Ideal.absNorm (D.omega u).conductor : ℝ) := by positivity
      linarith
    have he1 : (1 + 1 / 100 - s.re) / 2 ≤ 1 := by linarith
    have hQpow : (1 + (Ideal.absNorm (D.omega u).conductor : ℝ)) ^ ((1 + 1 / 100 - s.re) / 2)
        ≤ 2 * Cc * U := by
      calc (1 + (Ideal.absNorm (D.omega u).conductor : ℝ)) ^ ((1 + 1 / 100 - s.re) / 2)
          ≤ (1 + (Ideal.absNorm (D.omega u).conductor : ℝ)) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hQ1 he1
        _ = 1 + (Ideal.absNorm (D.omega u).conductor : ℝ) := Real.rpow_one _
        _ ≤ Cc * D.q u := hcb2
        _ ≤ Cc * (2 * U) := mul_le_mul_of_nonneg_left hUq2.le hCc.le
        _ = 2 * Cc * U := by ring
    have hYpow : (2 + |s.im|) ^ A_F ≤ 7 ^ A_F * U ^ (ρ * A_F) := by
      have h1 : 2 + |s.im| ≤ 7 * U ^ ρ := by
        have := Real.one_le_rpow hU1 hρ.le
        linarith
      calc (2 + |s.im|) ^ A_F ≤ (7 * U ^ ρ) ^ A_F :=
            Real.rpow_le_rpow (by positivity) h1 hA0
        _ = 7 ^ A_F * U ^ (ρ * A_F) := by
            rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hU0.le _), ← Real.rpow_mul hU0.le]
    have hY : (0 : ℝ) ≤ (2 + |s.im|) ^ A_F := by positivity
    have hfin : ‖g s‖ ≤ (C1 * (2 * Cc) * 7 ^ A_F) * U ^ (1 + ρ * A_F) := by
      rw [hg_eq]
      refine le_trans hNb (le_trans
        (mul_le_mul (mul_le_mul_of_nonneg_left hQpow hC1.le) hYpow hY
          (mul_nonneg hC1.le (mul_nonneg (mul_nonneg (by norm_num) hCc.le) hU0.le))) (le_of_eq ?_))
      rw [Real.rpow_add hU0, Real.rpow_one]
      ring
    have hC0 : 0 ≤ C1 * (2 * Cc) * 7 ^ A_F := by
      have := mul_pos hC1 (mul_pos (by norm_num : (0:ℝ) < 2) hCc)
      positivity
    calc ‖g s‖ ≤ (C1 * (2 * Cc) * 7 ^ A_F) * U ^ (1 + ρ * A_F) := hfin
      _ ≤ (C1 * (2 * Cc) * 7 ^ A_F + Real.exp E) * U ^ (1 + ρ * A_F) :=
          mul_le_mul_of_nonneg_right (by linarith [Real.exp_pos E]) hKnn
  ·
    have hs' : 1 < s.re := by linarith
    have hexp := (hlog (D.omega u)).2.1 s hs'
    have hbd := (hlog (D.omega u)).2.2 s (by linarith)
    have key : ∀ z : ℂ, ‖z‖ ≤ E → ‖Complex.exp z‖ ≤ Real.exp E := fun z hz => by
      rw [Complex.norm_exp]
      exact Real.exp_le_exp.mpr ((Complex.re_le_norm z).trans hz)
    have hleE : Real.exp E ≤ C1 * (2 * Cc) * 7 ^ A_F + Real.exp E := by
      have h7 : (0 : ℝ) < 7 ^ A_F := by positivity
      have := mul_pos (mul_pos hC1 (mul_pos (by norm_num : (0:ℝ) < 2) hCc)) h7
      linarith
    have h2 : ‖g s‖ ≤ Real.exp E := by
      rw [hgs s hs', ← hexp]
      exact key _ hbd
    calc ‖g s‖ ≤ Real.exp E := h2
      _ ≤ Real.exp E * U ^ (1 + ρ * A_F) := le_mul_of_one_le_right (Real.exp_pos E).le hKU
      _ ≤ (C1 * (2 * Cc) * 7 ^ A_F + Real.exp E) * U ^ (1 + ρ * A_F) :=
          mul_le_mul_of_nonneg_right hleE hKnn

open DedekindZetaZeroFree.Quantitative.DetectorDef in

theorem mem_exceptionalSet_of_zero (ρ U : ℝ) (u : D.Row) (hu1 : u.u ≠ 1)
    (hUq : U ≤ D.q u) (hUq2 : D.q u < 2 * U) (s : ℂ) (hs : IsLZero (D.omega u) s)
    (h1 : σ₀ ≤ s.re) (h2 : |s.im| ≤ 4 * U ^ ρ) : u ∈ exceptionalSet D ρ U :=
  ⟨hu1, hUq, hUq2, s, hs, h1, h2⟩

end DedekindZetaZeroFree.Quantitative.ReciprocalLogDiskAux

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.PoissonRows.Reciprocals.EulerBounds
section






namespace DedekindZetaZeroFree.Quantitative.ReciprocalPrimitiveAux

noncomputable section

open DedekindZetaZeroFree NumberField

theorem euler_inverse_bound (F : Type) [Field F] [NumberField F] :
    ∃ C : ℝ, 0 < C ∧ ∀ (ω : Detector.PrimitiveFrequencyCharacter F) (g : ℂ → ℂ),
      Differentiable ℂ g → (∀ s : ℂ, 1 < s.re → g s = Detector.idealLSeries F ω.character s) →
      ∀ s : ℂ, (31 / 10 : ℝ) ≤ s.re → g s ≠ 0 ∧ ‖(g s)⁻¹‖ ≤ C := by
  obtain ⟨E, hE, hf⟩ := ReciprocalLogDiskAux.euler_log_facts F

  have key : ∀ ℓ : ℂ, ‖ℓ‖ ≤ E → ‖(Complex.exp ℓ)⁻¹‖ ≤ Real.exp E := by
    intro ℓ hℓ
    rw [← Complex.exp_neg, Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    rw [Complex.neg_re]
    have h1 : |ℓ.re| ≤ ‖ℓ‖ := Complex.abs_re_le_norm ℓ
    have h2 : -ℓ.re ≤ |ℓ.re| := neg_le_abs _
    linarith
  refine ⟨Real.exp E, Real.exp_pos E, ?_⟩
  intro ω g _hg hgL s hs
  obtain ⟨-, hexp, hbd⟩ := hf ω
  have hs1 : (1 : ℝ) < s.re := by linarith
  have hbd' := hbd s (by linarith)
  rw [hgL s hs1, ← hexp s hs1]
  exact ⟨Complex.exp_ne_zero _, key _ hbd'⟩

end

end DedekindZetaZeroFree.Quantitative.ReciprocalPrimitiveAux

end

-- Begin source: DedekindZetaZeroFree.ZeroDetection.ExceptionalZeros.Poisson.RightHalfPlane
section






namespace DedekindZetaZeroFree.Quantitative.DetectEuler

noncomputable section

open DedekindZetaZeroFree NumberField DedekindZetaZeroFree.Quantitative.DetectorDef
open scoped Classical

variable {F : Type} [Field F] [NumberField F]

theorem idealLSeries_ne_zero_of_one_lt (ω : Detector.PrimitiveFrequencyCharacter F) (s : ℂ)
    (hs : 1 < s.re) : Detector.idealLSeries F ω.character s ≠ 0 := by
  obtain ⟨_, -, hf⟩ := ReciprocalLogDiskAux.euler_log_facts F
  obtain ⟨-, hexp, -⟩ := hf ω
  rw [← hexp s hs]
  exact Complex.exp_ne_zero _

theorem IsLZero.re_le_one {ω : Detector.PrimitiveFrequencyCharacter F} {s : ℂ}
    (h : IsLZero ω s) : s.re ≤ 1 := by
  by_contra hlt
  push_neg at hlt
  obtain ⟨-, g, -, hg, hgs⟩ := h
  exact idealLSeries_ne_zero_of_one_lt ω s hlt (by rw [← hg s hlt]; exact hgs)

end

end DedekindZetaZeroFree.Quantitative.DetectEuler

end

-- Begin source: DedekindZetaZeroFree.ZeroDetection.Smoothing.Poisson.InverseBound
section






namespace DedekindZetaZeroFree.Quantitative.DetectorInverseBound

noncomputable section

open DedekindZetaZeroFree NumberField
open scoped Classical

theorem qExp_mul_one_sub_c : DetectorDef.qExp * (1 - DetectorDef.c) = 891 / 500 := by
  unfold DetectorDef.qExp DetectorDef.c
  norm_num

theorem detector_inverse_bound (F : Type) [Field F] [NumberField F] :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : ℝ), 2 ≤ U → ∀ (t : ℝ)
      (ω : Detector.PrimitiveFrequencyCharacter F),
      ‖DetectorDef.D F U ω.character ((DetectorDef.c : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C * U ^ (DetectorDef.qExp * (1 - DetectorDef.c)) := by
  obtain ⟨C, hC, hbound⟩ := Detector.ideal_norm_summation_bounds F
  refine ⟨C, hC, ?_⟩
  intro U hU t ω
  have hU0 : 0 ≤ U := by linarith
  have hq : (0 : ℝ) < DetectorDef.qExp := by unfold DetectorDef.qExp; norm_num
  have hc0 : (0 : ℝ) < DetectorDef.c := by unfold DetectorDef.c; norm_num
  have hc1 : DetectorDef.c ≤ 1 / 2 := by unfold DetectorDef.c; norm_num
  have hX1 : (1 : ℝ) ≤ U ^ DetectorDef.qExp :=
    Real.one_le_rpow (by linarith) hq.le
  have hX0 : (0 : ℝ) ≤ U ^ DetectorDef.qExp := by linarith
  obtain ⟨_, hsum⟩ := hbound (U ^ DetectorDef.qExp) hX1
  unfold DetectorDef.D
  set X : ℝ := U ^ DetectorDef.qExp with hXdef
  set e : ℝ := 1 / 2 - DetectorDef.c with he
  have he0 : 0 ≤ e := by rw [he]; linarith
  let T := (Detector.ideals_bounded_norm_finite F X).toFinset
  let f : Ideal (𝓞 F) → ℂ := fun d =>
    if d ≠ ⊥ ∧ (Ideal.absNorm d : ℝ) ≤ X then
      (Detector.idealMoebius F d : ℂ) * ω.character d *
        (Ideal.absNorm d : ℂ) ^ (-((DetectorDef.c : ℂ) + (t : ℂ) * Complex.I)) else 0
  let h : Ideal (𝓞 F) → ℝ := fun d =>
    if d ≠ ⊥ ∧ (Ideal.absNorm d : ℝ) ≤ X then
      (Ideal.absNorm d : ℝ) ^ (-(1 / 2 : ℝ)) else 0
  have hf : Function.support f ⊆ (T : Set (Ideal (𝓞 F))) := by
    intro d hd
    have hdn : d ≠ ⊥ ∧ (Ideal.absNorm d : ℝ) ≤ X := by
      by_contra h'
      exact hd (by simp only [f]; exact if_neg h')
    simp only [T, Finset.mem_coe]
    exact (Detector.ideals_bounded_norm_finite F X).mem_toFinset.mpr hdn
  have hh : Function.support h ⊆ (T : Set (Ideal (𝓞 F))) := by
    intro d hd
    have hdn : d ≠ ⊥ ∧ (Ideal.absNorm d : ℝ) ≤ X := by
      by_contra h'
      exact hd (by simp only [h]; exact if_neg h')
    simp only [T, Finset.mem_coe]
    exact (Detector.ideals_bounded_norm_finite F X).mem_toFinset.mpr hdn
  have hterm (d : Ideal (𝓞 F)) : ‖f d‖ ≤ X ^ e * h d := by
    by_cases hd : d ≠ ⊥ ∧ (Ideal.absNorm d : ℝ) ≤ X
    · have hn : 0 < Ideal.absNorm d :=
        Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hd.1)
      have hn1 : 1 ≤ (Ideal.absNorm d : ℝ) := by exact_mod_cast hn
      have hn0 : (0 : ℝ) < (Ideal.absNorm d : ℝ) := by linarith
      have hμ : ‖(Detector.idealMoebius F d : ℂ)‖ ≤ 1 := by
        unfold Detector.idealMoebius UniqueFactorizationMonoid.moebius
        split <;> simp [Int.cast_pow]
      have hωnorm := RayUnitary.ray_character_norm_le_one F _ ω.conductor_ne_zero ω.character d
      have hprod : ‖(Detector.idealMoebius F d : ℂ)‖ * ‖ω.character d‖ ≤ 1 := by
        nlinarith [norm_nonneg (Detector.idealMoebius F d : ℂ), norm_nonneg (ω.character d)]
      have hpow : ‖(Ideal.absNorm d : ℂ) ^ (-((DetectorDef.c : ℂ) + (t : ℂ) * Complex.I))‖
          = (Ideal.absNorm d : ℝ) ^ (-DetectorDef.c) := by
        rw [Complex.norm_natCast_cpow_of_pos hn]
        simp [DetectorDef.c]
      have hsplit : (Ideal.absNorm d : ℝ) ^ (-DetectorDef.c) =
          (Ideal.absNorm d : ℝ) ^ (-(1 / 2 : ℝ)) * (Ideal.absNorm d : ℝ) ^ e := by
        rw [← Real.rpow_add hn0]
        congr 1
        rw [he]; ring
      have hle : (Ideal.absNorm d : ℝ) ^ e ≤ X ^ e :=
        Real.rpow_le_rpow hn0.le hd.2 he0
      have hnn : (0 : ℝ) ≤ (Ideal.absNorm d : ℝ) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_nonneg hn0.le _
      simp only [f, h, if_pos hd]
      rw [norm_mul, norm_mul, hpow, hsplit]
      calc ‖(Detector.idealMoebius F d : ℂ)‖ * ‖ω.character d‖ *
            ((Ideal.absNorm d : ℝ) ^ (-(1 / 2 : ℝ)) * (Ideal.absNorm d : ℝ) ^ e)
          ≤ 1 * ((Ideal.absNorm d : ℝ) ^ (-(1 / 2 : ℝ)) * X ^ e) := by
            apply mul_le_mul hprod _ (by positivity) zero_le_one
            exact mul_le_mul_of_nonneg_left hle hnn
        _ = X ^ e * (Ideal.absNorm d : ℝ) ^ (-(1 / 2 : ℝ)) := by ring
    · have h1 : f d = 0 := if_neg hd
      have h2 : h d = 0 := if_neg hd
      rw [h1, h2]
      simp
  have hXe : X ^ (1 / 2 : ℝ) * X ^ e = X ^ (1 - DetectorDef.c) := by
    rw [← Real.rpow_add (by linarith)]
    congr 1
    rw [he]; ring
  have hfin : ∑ᶠ d, f d = ∑ d ∈ T, f d := finsum_eq_sum_of_support_subset f hf
  have hhfin : ∑ᶠ d, h d = ∑ d ∈ T, h d := finsum_eq_sum_of_support_subset h hh
  have hXpow : (U ^ DetectorDef.qExp) ^ (1 - DetectorDef.c) =
      U ^ (DetectorDef.qExp * (1 - DetectorDef.c)) := by
    rw [Real.rpow_mul hU0]
  calc ‖∑ᶠ d, f d‖ = ‖∑ d ∈ T, f d‖ := by rw [hfin]
    _ ≤ ∑ d ∈ T, ‖f d‖ := norm_sum_le _ _
    _ ≤ ∑ d ∈ T, X ^ e * h d := Finset.sum_le_sum (fun d _ => hterm d)
    _ = X ^ e * ∑ d ∈ T, h d := by rw [Finset.mul_sum]
    _ = X ^ e * ∑ᶠ d, h d := by rw [hhfin]
    _ ≤ X ^ e * (C * X ^ (1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg hX0 _)
    _ = C * X ^ (1 - DetectorDef.c) := by rw [← hXe]; ring
    _ = C * U ^ (DetectorDef.qExp * (1 - DetectorDef.c)) := by rw [hXdef, hXpow]

end

end DedekindZetaZeroFree.Quantitative.DetectorInverseBound

end

-- Begin source: DedekindZetaZeroFree.Analysis.ContourIntegration.GammaZeroShift
section







namespace DedekindZetaZeroFree.Quantitative.GammaZeroContour

noncomputable section

open Set Filter MeasureTheory Complex
open scoped Topology

section Helpers

private lemma regularized_holomorphic (X : ℝ) (f : ℂ → ℂ) (hX : 0 < X)
    (hf : DifferentiableOn ℂ f {v : ℂ | (-1 : ℝ) < v.re}) :
    DifferentiableOn ℂ (fun z => Gamma (z + 1) * dslope f 0 z * (X : ℂ) ^ z)
      {v : ℂ | (-1 : ℝ) < v.re} := by
  have ho : IsOpen {v : ℂ | (-1 : ℝ) < v.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hd := (Complex.differentiableOn_dslope (c := (0 : ℂ))
    (ho.mem_nhds (by norm_num))).mpr hf
  apply DifferentiableOn.mul (DifferentiableOn.mul ?_ hd)
    (differentiable_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hX.ne'))).differentiableOn
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  apply DifferentiableAt.comp z (Complex.differentiableAt_Gamma (z + 1) ?_)
    (differentiableAt_id.add_const 1)
  intro m he
  have hh := congrArg Complex.re he
  simp only [add_re, one_re, neg_re, natCast_re] at hh
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  dsimp at hz
  linarith

private lemma regularized_eq (X : ℝ) (f : ℂ → ℂ) (hf0 : f 0 = 0) (z : ℂ) (hz : z ≠ 0) :
    Gamma (z + 1) * dslope f 0 z * (X : ℂ) ^ z = Gamma z * f z * (X : ℂ) ^ z := by
  rw [Gamma_add_one z hz, dslope_of_ne f hz, slope]
  simp only [sub_zero, hf0, smul_eq_mul, vsub_eq_sub]
  field_simp

private lemma polynomial_tail (B : ℝ) (hB : 0 ≤ B) (m : ℕ) (hm : B + 2 ≤ m)
    (t : ℝ) (ht : 1 ≤ |t|) :
    |t| ^ (-(m : ℝ)) * (2 + |t|) ^ B ≤ (3 ^ B * 4) * (1 + |t|) ^ (-2 : ℝ) := by
  have hp : 0 < |t| := by linarith
  have h1 : (2 + |t|) ^ B ≤ 3 ^ B * |t| ^ B := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) (abs_nonneg t)]
    apply Real.rpow_le_rpow (by positivity) (by linarith) hB
  have h2 : |t| ^ (-(m : ℝ)) * |t| ^ B ≤ |t| ^ (-2 : ℝ) := by
    rw [← Real.rpow_add hp]
    exact Real.rpow_le_rpow_of_exponent_le ht (by linarith)
  have h3 : |t| ^ (-2 : ℝ) ≤ 4 * (1 + |t|) ^ (-2 : ℝ) := by
    rw [Real.rpow_neg (abs_nonneg t), Real.rpow_two,
      Real.rpow_neg (by positivity : 0 ≤ 1 + |t|), Real.rpow_two]
    have hden : 0 < (1 + |t|) ^ 2 := by positivity
    rw [← one_div, ← div_eq_mul_inv]
    apply (div_le_div_iff₀ (by positivity : 0 < |t| ^ 2) hden).2
    nlinarith [sq_nonneg (|t| - 1)]
  calc
    _ ≤ |t| ^ (-(m : ℝ)) * (3 ^ B * |t| ^ B) :=
      mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (abs_nonneg t) _)
    _ = 3 ^ B * (|t| ^ (-(m : ℝ)) * |t| ^ B) := by ring
    _ ≤ 3 ^ B * |t| ^ (-2 : ℝ) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ 3 ^ B * (4 * (1 + |t|) ^ (-2 : ℝ)) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by ring

private lemma rectangle_limits (G : ℂ → ℂ) {a b : ℝ} (hab : a ≤ b)
    (hG : DifferentiableOn ℂ G {z : ℂ | a ≤ z.re ∧ z.re ≤ b})
    {Va Vb : ℂ}
    (ha : Tendsto (fun T : ℝ => ∫ t : ℝ in -T..T, G ((a : ℂ) + t * I)) atTop (𝓝 Va))
    (hb : Tendsto (fun T : ℝ => ∫ t : ℝ in -T..T, G ((b : ℂ) + t * I)) atTop (𝓝 Vb))
    (hbot : Tendsto (fun T : ℝ => ∫ x : ℝ in a..b, G ((x : ℂ) + (-T) * I)) atTop (𝓝 0))
    (htop : Tendsto (fun T : ℝ => ∫ x : ℝ in a..b, G ((x : ℂ) + T * I)) atTop (𝓝 0)) :
    Va = Vb := by
  have hrect (T : ℝ) :
      (∫ x : ℝ in a..b, G ((x : ℂ) + (-T) * I)) -
      (∫ x : ℝ in a..b, G ((x : ℂ) + T * I)) +
      I * (∫ t : ℝ in -T..T, G ((b : ℂ) + t * I)) -
      I * (∫ t : ℝ in -T..T, G ((a : ℂ) + t * I)) = 0 := by
    have h := integral_boundary_rect_eq_zero_of_differentiableOn G
      ((a : ℂ) + (-T) * I) ((b : ℂ) + T * I) (hG.mono ?_)
    · simpa [smul_eq_mul] using h
    · intro z hz
      simpa [uIcc_of_le hab] using hz.1
  have hlim := ((hbot.sub htop).add (hb.const_mul I)).sub (ha.const_mul I)
  have hz : (0 : ℂ) - 0 + I * Vb - I * Va = 0 := tendsto_nhds_unique hlim
    (by simpa only [hrect] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℂ)) atTop (𝓝 0)))
  exact (mul_left_cancel₀ I_ne_zero
    (show I * Vb = I * Va by simpa using sub_eq_zero.mp hz)).symm

private lemma integrable_tail (g : ℝ → ℂ) (C : ℝ) (hg : Continuous g)
    (hbound : ∀ t : ℝ, 1 ≤ |t| → ‖g t‖ ≤ C * (1 + |t|) ^ (-2 : ℝ)) :
    Integrable g := by
  have hi : Integrable (fun t : ℝ => C * (1 + |t|) ^ (-2 : ℝ)) := by
    simpa [Real.norm_eq_abs] using
      (integrable_one_add_norm (E := ℝ) (r := 2) (μ := volume) (by simp)).const_mul C
  have hc : IntegrableOn g (Icc (-1) 1) := hg.integrableOn_Icc
  have ht : IntegrableOn g (Icc (-1) 1)ᶜ := by
    apply hi.integrableOn.mono' hg.aestronglyMeasurable.restrict
    apply ae_restrict_of_forall_mem measurableSet_Icc.compl
    intro t ht
    apply hbound t
    simp only [mem_compl_iff, mem_Icc, not_and_or, not_le] at ht
    rcases ht with ht | ht
    · rw [abs_of_neg (by linarith)]
      linarith
    · exact (le_abs_self t).trans' ht.le
  simpa only [union_compl_self, integrableOn_univ] using hc.union ht

private lemma horizontal_decay_limit (F : ℂ → ℂ) (a b C ε : ℝ) (hab : a ≤ b)
    (hε : |ε| = 1)
    (hbound : ∀ x ∈ Icc a b, ∀ y : ℝ, 1 ≤ |y| →
      ‖F ((x : ℂ) + y * I)‖ ≤ C * (1 + |y|) ^ (-2 : ℝ)) :
    Tendsto (fun T : ℝ => ∫ x : ℝ in a..b, F ((x : ℂ) + (ε * T) * I)) atTop (𝓝 0) := by
  have hr : Tendsto (fun T : ℝ => (1 + T) ^ (-2 : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num)).comp
      (tendsto_atTop_add_const_left atTop 1 tendsto_id)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _
    (by simpa using (hr.const_mul C).mul_const |b - a|)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
  have he : |ε * T| = T := by rw [abs_mul, hε, one_mul, abs_of_nonneg (by linarith)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  have hh := hbound x (by simpa [uIcc_of_le hab] using uIoc_subset_uIcc hx)
    (ε * T) (by simpa [he] using hT)
  rw [he, ofReal_mul, Real.rpow_neg (by linarith : 0 ≤ 1 + T), Real.rpow_two] at hh
  exact hh

end Helpers

theorem gamma_zero_contour_generic (a b X : ℝ) (f : ℂ → ℂ)
    (ha1 : -1 < a) (ha0 : a < 0) (hb : 0 < b) (hX : 0 < X)
    (hf : DifferentiableOn ℂ f {v : ℂ | (-1 : ℝ) < v.re})
    (hf0 : f 0 = 0)
    (hGrowth : ∃ M B : ℝ, 0 < M ∧ 0 ≤ B ∧
      ∀ σ : ℝ, σ ∈ Set.Icc a b → ∀ t : ℝ,
        ‖f ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ M * (2 + |t|) ^ B) :
    MeasureTheory.Integrable (fun t : ℝ =>
      Complex.Gamma ((a : ℂ) + (t : ℂ) * Complex.I) *
        f ((a : ℂ) + (t : ℂ) * Complex.I) *
        (X : ℂ) ^ ((a : ℂ) + (t : ℂ) * Complex.I)) ∧
    MeasureTheory.Integrable (fun t : ℝ =>
      Complex.Gamma ((b : ℂ) + (t : ℂ) * Complex.I) *
        f ((b : ℂ) + (t : ℂ) * Complex.I) *
        (X : ℂ) ^ ((b : ℂ) + (t : ℂ) * Complex.I)) ∧
    (∫ t : ℝ, Complex.Gamma ((b : ℂ) + (t : ℂ) * Complex.I) *
        f ((b : ℂ) + (t : ℂ) * Complex.I) *
        (X : ℂ) ^ ((b : ℂ) + (t : ℂ) * Complex.I)) =
    (∫ t : ℝ, Complex.Gamma ((a : ℂ) + (t : ℂ) * Complex.I) *
        f ((a : ℂ) + (t : ℂ) * Complex.I) *
        (X : ℂ) ^ ((a : ℂ) + (t : ℂ) * Complex.I)) := by
  obtain ⟨M, B, hM, hB, hg⟩ := hGrowth
  have hab : a ≤ b := by linarith
  let H : ℂ → ℂ := fun z => Gamma (z + 1) * dslope f 0 z * (X : ℂ) ^ z
  have hH : DifferentiableOn ℂ H {v : ℂ | (-1 : ℝ) < v.re} :=
    regularized_holomorphic X f hX hf
  have hstrip : {z : ℂ | a ≤ z.re ∧ z.re ≤ b} ⊆ {v : ℂ | (-1 : ℝ) < v.re} := by
    intro z hz
    dsimp at hz ⊢
    linarith [hz.1]
  have hHs := hH.mono hstrip
  have hHeq (z : ℂ) (hz : z ≠ 0) :
      H z = Gamma z * f z * (X : ℂ) ^ z := regularized_eq X f hf0 z hz
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := a) (b := b)).bddAbove_image
    (Real.continuous_const_rpow hX.ne').continuousOn
  have hKbound (σ : ℝ) (hσ : σ ∈ Icc a b) : X ^ σ ≤ K := hK ⟨σ, hσ, rfl⟩
  have hKpos : 0 < K := lt_of_lt_of_le (Real.rpow_pos_of_pos hX a) (hKbound a ⟨le_rfl, hab⟩)
  obtain ⟨m, hm⟩ := exists_nat_gt (B + 2)
  obtain ⟨C, hC, hd⟩ := DedekindZetaZeroFree.detector_sz_gamma_decay a b hab m
  let D : ℝ := C * M * K * (3 ^ B * 4)
  have hbound : ∀ σ ∈ Icc a b, ∀ t : ℝ, 1 ≤ |t| →
      ‖H ((σ : ℂ) + (t : ℂ) * I)‖ ≤ D * (1 + |t|) ^ (-2 : ℝ) := by
    intro σ hσ t ht
    have hz : (σ : ℂ) + (t : ℂ) * I ≠ 0 := by
      intro he
      have he' : t = 0 := by simpa using congrArg Complex.im he
      norm_num [he'] at ht
    rw [hHeq _ hz, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hX]
    simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero,
      zero_mul, sub_self, add_zero]
    calc
      ‖Gamma ((σ : ℂ) + (t : ℂ) * I)‖ * ‖f ((σ : ℂ) + (t : ℂ) * I)‖ * X ^ σ
          ≤ (C * |t| ^ (-(m : ℝ))) * (M * (2 + |t|) ^ B) * K := by
            apply mul_le_mul (mul_le_mul (hd σ hσ t ht) (hg σ hσ t) (norm_nonneg _)
              (mul_nonneg hC.le (Real.rpow_nonneg (abs_nonneg t) _)))
              (hKbound σ hσ) (Real.rpow_nonneg hX.le σ)
              (mul_nonneg (mul_nonneg hC.le (Real.rpow_nonneg (abs_nonneg t) _))
                (mul_nonneg hM.le (Real.rpow_nonneg (by positivity) _)))
      _ = C * M * K * (|t| ^ (-(m : ℝ)) * (2 + |t|) ^ B) := by ring
      _ ≤ C * M * K * ((3 ^ B * 4) * (1 + |t|) ^ (-2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (polynomial_tail B hB m hm.le t ht) (by positivity)
      _ = D * (1 + |t|) ^ (-2 : ℝ) := by dsimp [D]; ring
  have hi : ∀ σ ∈ Icc a b, Integrable (fun t : ℝ => H ((σ : ℂ) + (t : ℂ) * I)) := by
    intro σ hσ
    apply integrable_tail _ D
    · apply hH.continuousOn.comp_continuous (by fun_prop)
      intro t
      apply hstrip
      simpa using hσ
    · exact hbound σ hσ
  have hia := hi a ⟨le_rfl, hab⟩
  have hib := hi b ⟨hab, le_rfl⟩
  have heqa (t : ℝ) : H ((a : ℂ) + (t : ℂ) * I) =
      Gamma ((a : ℂ) + (t : ℂ) * I) * f ((a : ℂ) + (t : ℂ) * I) *
        (X : ℂ) ^ ((a : ℂ) + (t : ℂ) * I) := by
    apply hHeq
    intro he
    have he' : a = 0 := by simpa using congrArg Complex.re he
    linarith
  have heqb (t : ℝ) : H ((b : ℂ) + (t : ℂ) * I) =
      Gamma ((b : ℂ) + (t : ℂ) * I) * f ((b : ℂ) + (t : ℂ) * I) *
        (X : ℂ) ^ ((b : ℂ) + (t : ℂ) * I) := by
    apply hHeq
    intro he
    have he' : b = 0 := by simpa using congrArg Complex.re he
    linarith
  refine ⟨by simpa only [heqa] using hia, by simpa only [heqb] using hib, ?_⟩
  have he := rectangle_limits H hab hHs
    (intervalIntegral_tendsto_integral hia tendsto_neg_atTop_atBot tendsto_id)
    (intervalIntegral_tendsto_integral hib tendsto_neg_atTop_atBot tendsto_id)
    (by simpa using horizontal_decay_limit H a b D (-1) hab (by norm_num) hbound)
    (by simpa using horizontal_decay_limit H a b D 1 hab (by norm_num) hbound)
  simpa only [heqa, heqb] using he.symm

section Actual

open DedekindZetaZeroFree NumberField
open scoped Classical

variable {F : Type} [Field F] [NumberField F]

private lemma detector_entire_bounded (F : Type) [Field F] [NumberField F] (U : ℝ)
    (ω : Detector.PrimitiveFrequencyCharacter F) :
    Differentiable ℂ (DetectorDef.D F U ω.character) ∧
    ∃ N : ℝ, 0 < N ∧ ∀ z : ℂ, 0 ≤ z.re → ‖DetectorDef.D F U ω.character z‖ ≤ N := by
  let X : ℝ := U ^ DetectorDef.qExp
  let T := (Detector.ideals_bounded_norm_finite F X).toFinset
  have he (z : ℂ) : DetectorDef.D F U ω.character z = ∑ d ∈ T,
      (if d ≠ ⊥ ∧ (Ideal.absNorm d : ℝ) ≤ X then
        (Detector.idealMoebius F d : ℂ) * ω.character d *
          (Ideal.absNorm d : ℂ) ^ (-z) else 0) := by
    unfold DetectorDef.D
    apply finsum_eq_sum_of_support_subset
    intro d hd
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    by_contra hn
    exact hd (if_neg hn)
  have hdiff : Differentiable ℂ (DetectorDef.D F U ω.character) := by
    have : DetectorDef.D F U ω.character = fun z => ∑ d ∈ T,
      (if d ≠ ⊥ ∧ (Ideal.absNorm d : ℝ) ≤ X then
        (Detector.idealMoebius F d : ℂ) * ω.character d *
          (Ideal.absNorm d : ℂ) ^ (-z) else 0) := funext he
    rw [this]
    apply Differentiable.fun_sum
    intro d hd
    by_cases hn : d ≠ ⊥ ∧ (Ideal.absNorm d : ℝ) ≤ X
    · simp only [if_pos hn]
      apply Differentiable.const_mul
      apply Differentiable.const_cpow differentiable_id.neg
      left
      exact_mod_cast Ideal.absNorm_eq_zero_iff.not.mpr hn.1
    · simp only [if_neg hn]
      exact differentiable_const _
  refine ⟨hdiff, (T.card : ℝ) + 1, by positivity, fun z hz => ?_⟩
  rw [he z]
  calc ‖∑ d ∈ T, (if d ≠ ⊥ ∧ (Ideal.absNorm d : ℝ) ≤ X then
        (Detector.idealMoebius F d : ℂ) * ω.character d *
          (Ideal.absNorm d : ℂ) ^ (-z) else 0)‖
      ≤ ∑ d ∈ T, ‖(if d ≠ ⊥ ∧ (Ideal.absNorm d : ℝ) ≤ X then
        (Detector.idealMoebius F d : ℂ) * ω.character d *
          (Ideal.absNorm d : ℂ) ^ (-z) else 0)‖ := norm_sum_le _ _
    _ ≤ ∑ d ∈ T, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro d _
        by_cases hn : d ≠ ⊥ ∧ (Ideal.absNorm d : ℝ) ≤ X
        · rw [if_pos hn]
          have hnpos : 0 < Ideal.absNorm d :=
            Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hn.1)
          have hn1 : (1 : ℝ) ≤ (Ideal.absNorm d : ℝ) := by exact_mod_cast hnpos
          have hμ : ‖(Detector.idealMoebius F d : ℂ)‖ ≤ 1 := by
            unfold Detector.idealMoebius UniqueFactorizationMonoid.moebius
            split <;> simp [Int.cast_pow]
          have hω := RayUnitary.ray_character_norm_le_one F _ ω.conductor_ne_zero ω.character d
          have hpow : ‖(Ideal.absNorm d : ℂ) ^ (-z)‖ ≤ 1 := by
            rw [Complex.norm_natCast_cpow_of_pos hnpos]
            simp only [Complex.neg_re]
            exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
          rw [norm_mul, norm_mul]
          have h := mul_le_mul (mul_le_mul hμ hω (norm_nonneg _) zero_le_one) hpow
            (norm_nonneg _) (by norm_num)
          simpa using h
        · rw [if_neg hn]
          simp
    _ = T.card := by simp
    _ ≤ (T.card : ℝ) + 1 := by linarith

theorem gamma_zero_contour {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
    (D : FixedData S η) (u : D.Row)
    (hnp : ¬ (D.omega u).character.IsPrincipal)
    (U : ℝ) (hU : 2 ≤ U) (hUq : U ≤ D.q u) (hUq2 : D.q u < 2 * U)
    (g : ℂ → ℂ) (hg : Differentiable ℂ g)
    (hgs : ∀ z : ℂ, 1 < z.re → g z = Detector.idealLSeries F (D.omega u).character z)
    (β γ : ℝ) (hβ : DetectorDef.σ₀ ≤ β) (hβ1 : β ≤ 1)
    (hz : DetectorDef.IsLZero (D.omega u) ((β : ℂ) + (γ : ℂ) * Complex.I))
    (v₀ : ℝ) (hv₀ : 1 < v₀) (hv₀3 : v₀ ≤ 3) :
    let s : ℂ := (β : ℂ) + (γ : ℂ) * Complex.I
    let f : ℂ → ℂ := fun v =>
      g (s + v) * DetectorDef.D F U (D.omega u).character (s + v)
    let X : ℝ := U ^ DetectorDef.r
    let a : ℝ := DetectorDef.c - β
    MeasureTheory.Integrable (fun t : ℝ =>
      Complex.Gamma ((a : ℂ) + (t : ℂ) * Complex.I) *
        f ((a : ℂ) + (t : ℂ) * Complex.I) *
        (X : ℂ) ^ ((a : ℂ) + (t : ℂ) * Complex.I)) ∧
    MeasureTheory.Integrable (fun t : ℝ =>
      Complex.Gamma ((v₀ : ℂ) + (t : ℂ) * Complex.I) *
        f ((v₀ : ℂ) + (t : ℂ) * Complex.I) *
        (X : ℂ) ^ ((v₀ : ℂ) + (t : ℂ) * Complex.I)) ∧
    (∫ t : ℝ, Complex.Gamma ((v₀ : ℂ) + (t : ℂ) * Complex.I) *
        f ((v₀ : ℂ) + (t : ℂ) * Complex.I) *
        (X : ℂ) ^ ((v₀ : ℂ) + (t : ℂ) * Complex.I)) =
    (∫ t : ℝ, Complex.Gamma ((a : ℂ) + (t : ℂ) * Complex.I) *
        f ((a : ℂ) + (t : ℂ) * Complex.I) *
        (X : ℂ) ^ ((a : ℂ) + (t : ℂ) * Complex.I)) := by
  obtain ⟨C0, hC0, hnorm⟩ : ∃ C0 : ℝ, 0 < C0 ∧
      (Ideal.absNorm (D.omega u).conductor : ℝ) ≤ C0 * U :=
    ⟨(Ideal.absNorm (D.omega u).conductor : ℝ) + 1, by positivity, by
      have := Nat.cast_nonneg (α := ℝ) (Ideal.absNorm (D.omega u).conductor)
      nlinarith⟩
  obtain ⟨A, hA, hbridge⟩ := detector_convexity_bridge F
    (primitive12_totallyComplex F D.recipe.A.zeta12 D.recipe.A.primitive_zeta12)
    C0 hC0
  obtain ⟨K, hK, hKb⟩ := hbridge 1 one_pos
  intro s f X a
  have hsre : s.re = β := by simp [s]
  have hsim : s.im = γ := by simp [s]
  have hc : DetectorDef.c = 1 / 100 := rfl
  have hσ : DetectorDef.σ₀ = 22 / 25 := rfl
  have ha1 : -1 < a := by simp only [a]; rw [hc]; linarith
  have ha0 : a < 0 := by simp only [a]; rw [hc]; rw [hσ] at hβ; linarith
  have hUp : 0 < U := by linarith
  have hXp : 0 < X := Real.rpow_pos_of_pos hUp _
  obtain ⟨hdiff, Nd, hNd, hNdb⟩ := detector_entire_bounded F U (D.omega u)
  have hgL : ∀ w : ℂ, 0 < w.re → g w = (RowHeckeBridge.heckeOmega D u hnp).L w :=
    RowHeckeBridge.entire_eq_heckeOmega D u hnp hg hgs
  have hg0 : g s = 0 := by
    obtain ⟨hre, g', hg'an, hg'ser, hg's⟩ := hz
    have h1 := RowHeckeBridge.eq_hecke_of_analyticOn D.recipe.A (D.omega u) hnp hg'an hg'ser s hre
    rw [hgL s hre, ← h1]
    exact hg's
  have hf0 : f 0 = 0 := by
    show g (s + 0) * DetectorDef.D F U (D.omega u).character (s + 0) = 0
    rw [add_zero, hg0, zero_mul]
  have hfd : Differentiable ℂ f :=
    (hg.comp ((differentiable_const s).add differentiable_id)).mul
      (hdiff.comp ((differentiable_const s).add differentiable_id))
  have hbound (σ : ℝ) (hσ' : σ ∈ Set.Icc a v₀) (t : ℝ) :
      ‖f ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        (K * U ^ ((1 : ℝ) / 2 + 1) * Nd) * (2 + |γ + t|) ^ A := by
    have hre : (s + ((σ : ℂ) + (t : ℂ) * Complex.I)).re = β + σ := by simp [hsre]
    have him : (s + ((σ : ℂ) + (t : ℂ) * Complex.I)).im = γ + t := by simp [hsim]
    have hr1 : (3 / 1000 : ℝ) ≤ β + σ := by
      have := hσ'.1
      simp only [a] at this
      rw [hc] at this
      linarith
    have hr2 : β + σ ≤ 4 := by linarith [hσ'.2]
    have hkl := (hKb U hU (D.omega u).conductor (D.omega u).conductor_ne_zero
      (D.omega u).character (D.omega u).primitive hnorm
      (s + ((σ : ℂ) + (t : ℂ) * Complex.I)) (by rw [hre]; exact hr1)
      (by rw [hre]; exact hr2)).1 hnp (RowHeckeBridge.heckeOmega D u hnp)
    rw [him] at hkl
    have hkl' : ‖g (s + ((σ : ℂ) + (t : ℂ) * Complex.I))‖ ≤
        K * U ^ ((1 : ℝ) / 2 + 1) * (2 + |γ + t|) ^ A := by
      rw [hgL _ (by rw [hre]; linarith)]
      exact hkl
    have hdl := hNdb (s + ((σ : ℂ) + (t : ℂ) * Complex.I)) (by rw [hre]; linarith)
    calc ‖f ((σ : ℂ) + (t : ℂ) * Complex.I)‖
        = ‖g (s + ((σ : ℂ) + (t : ℂ) * Complex.I))‖ *
          ‖DetectorDef.D F U (D.omega u).character (s + ((σ : ℂ) + (t : ℂ) * Complex.I))‖ :=
          norm_mul _ _
      _ ≤ (K * U ^ ((1 : ℝ) / 2 + 1) * (2 + |γ + t|) ^ A) * Nd :=
          mul_le_mul hkl' hdl (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hGrowth : ∃ M B : ℝ, 0 < M ∧ 0 ≤ B ∧
      ∀ σ : ℝ, σ ∈ Set.Icc a v₀ → ∀ t : ℝ,
        ‖f ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ M * (2 + |t|) ^ B := by
    refine ⟨K * U ^ ((1 : ℝ) / 2 + 1) * Nd * (2 + |γ|) ^ A, A, by positivity, hA, ?_⟩
    intro σ hσ' t
    have ht : 2 + |γ + t| ≤ (2 + |γ|) * (2 + |t|) := by
      nlinarith [abs_add_le γ t, abs_nonneg γ, abs_nonneg t,
        mul_nonneg (abs_nonneg γ) (abs_nonneg t)]
    calc
      _ ≤ (K * U ^ ((1 : ℝ) / 2 + 1) * Nd) * (2 + |γ + t|) ^ A := hbound σ hσ' t
      _ ≤ (K * U ^ ((1 : ℝ) / 2 + 1) * Nd) * ((2 + |γ|) * (2 + |t|)) ^ A := by
        gcongr
      _ = _ := by rw [Real.mul_rpow (by positivity) (by positivity)]; ring
  exact gamma_zero_contour_generic a v₀ X f ha1 ha0 (by linarith) hXp hfd.differentiableOn
    hf0 hGrowth

end Actual

end

end DedekindZetaZeroFree.Quantitative.GammaZeroContour

end

-- Begin source: DedekindZetaZeroFree.Analysis.ContourIntegration.GammaShiftNorm
section






namespace DedekindZetaZeroFree.Quantitative.GammaShiftNorm

noncomputable section

open MeasureTheory Complex DedekindZetaZeroFree NumberField

section GammaMoments

private lemma line_continuous (a : ℝ) (ha : a ∈ Set.Icc (-(99 / 100 : ℝ)) (-(87 / 100 : ℝ))) :
    Continuous (fun t : ℝ => Complex.Gamma ((a : ℂ) + (t : ℂ) * Complex.I)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply (Complex.continuousAt_Gamma _ ?_).comp
    ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt)
  intro n hn
  have hr := congrArg Complex.re hn
  simp at hr
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rcases Nat.eq_zero_or_pos n with h | h
  · simp [h] at hr; linarith [ha.2]
  · have : (1 : ℝ) ≤ n := by exact_mod_cast h
    linarith [ha.1]

private lemma uniform_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ a : ℝ, a ∈ Set.Icc (-(99 / 100 : ℝ)) (-(87 / 100 : ℝ)) →
    ∀ t : ℝ, ‖Complex.Gamma ((a : ℂ) + (t : ℂ) * Complex.I)‖ ≤ B := by
  obtain ⟨M, hM, hbound⟩ := gamma_real_interval_bound (a := 1 / 100) (b := 3) (by norm_num)
  refine ⟨2 * M, by positivity, ?_⟩
  intro a ha t
  let z : ℂ := (a : ℂ) + (t : ℂ) * Complex.I
  have hzre : z.re = a := by simp [z]
  have hz : z ≠ 0 := by
    intro he
    have : a = 0 := by simpa [hzre] using congrArg Complex.re he
    linarith [ha.2]
  have hzn : (1 / 2 : ℝ) ≤ ‖z‖ := by
    have := Complex.abs_re_le_norm z
    rw [hzre, abs_of_neg (by linarith [ha.2])] at this
    linarith [ha.2]
  have he := gamma_norm_le_real (s := z + 1) (by simp [hzre]; linarith [ha.1])
  have hb := hbound (a + 1) ⟨by linarith [ha.1], by linarith [ha.2]⟩
  simp only [Complex.add_re, Complex.one_re, hzre] at he
  rw [Complex.Gamma_add_one z hz, norm_mul] at he
  have hh := he.trans hb
  have := norm_nonneg (Complex.Gamma z)
  dsimp only [z] at *
  nlinarith

private lemma envelope (A : ℝ) :
    ∃ m : ℕ, A + 2 < (m : ℝ) ∧ ∃ D : ℝ, 0 < D ∧
    ∀ a : ℝ, a ∈ Set.Icc (-(99 / 100 : ℝ)) (-(87 / 100 : ℝ)) →
    ∀ t : ℝ, ‖Complex.Gamma ((a : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      D * (1 + |t|) ^ (-(m : ℝ)) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (A + 2)
  obtain ⟨B, hB, hBb⟩ := uniform_bound
  obtain ⟨C, hC, hCb⟩ := detector_sz_gamma_decay (-(99 / 100 : ℝ)) (-(87 / 100 : ℝ))
    (by norm_num) m
  have hp : 0 < (2 : ℝ) ^ (m : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hcanc : (2 : ℝ) ^ (m : ℝ) * (2 : ℝ) ^ (-(m : ℝ)) = 1 := by
    rw [← Real.rpow_add (by norm_num)]
    simp
  refine ⟨m, hm, (B + C) * 2 ^ (m : ℝ), by positivity, ?_⟩
  intro a ha t
  have ht : 0 < 1 + |t| := by positivity
  have hn : -(m : ℝ) ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg m)
  have hBC : B ≤ B + C := by linarith
  have hCC : C ≤ B + C := by linarith
  by_cases ht1 : |t| ≤ 1
  · have hr : (2 : ℝ) ^ (-(m : ℝ)) ≤ (1 + |t|) ^ (-(m : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos ht (by linarith) hn
    have hh : 1 ≤ 2 ^ (m : ℝ) * (1 + |t|) ^ (-(m : ℝ)) := by
      calc
        1 = 2 ^ (m : ℝ) * 2 ^ (-(m : ℝ)) := hcanc.symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hr hp.le
    calc
      _ ≤ B := hBb a ha t
      _ ≤ B + C := hBC
      _ ≤ (B + C) * (2 ^ (m : ℝ) * (1 + |t|) ^ (-(m : ℝ))) :=
        le_mul_of_one_le_right (by positivity) hh
      _ = _ := by ring
  · have hu : 0 < |t| := by linarith
    have hr : (2 * |t|) ^ (-(m : ℝ)) ≤ (1 + |t|) ^ (-(m : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos ht (by linarith) hn
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (abs_nonneg t)] at hr
    have hh : |t| ^ (-(m : ℝ)) ≤ 2 ^ (m : ℝ) * (1 + |t|) ^ (-(m : ℝ)) := by
      calc
        _ = (2 ^ (m : ℝ) * 2 ^ (-(m : ℝ))) * |t| ^ (-(m : ℝ)) := by rw [hcanc]; ring
        _ = 2 ^ (m : ℝ) * (2 ^ (-(m : ℝ)) * |t| ^ (-(m : ℝ))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hr hp.le
    calc
      _ ≤ C * |t| ^ (-(m : ℝ)) := hCb a ha t (by linarith)
      _ ≤ C * (2 ^ (m : ℝ) * (1 + |t|) ^ (-(m : ℝ))) := mul_le_mul_of_nonneg_left hh hC.le
      _ ≤ (B + C) * (2 ^ (m : ℝ) * (1 + |t|) ^ (-(m : ℝ))) :=
        mul_le_mul_of_nonneg_right hCC (by positivity)
      _ = _ := by ring

private lemma weighted_bound (A : ℝ) (hA : 0 ≤ A) (m : ℕ) (D a γ : ℝ)
    (hD : 0 < D)
    (he : ∀ t : ℝ, ‖Complex.Gamma ((a : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      D * (1 + |t|) ^ (-(m : ℝ))) :
    ∀ t : ℝ, ‖Complex.Gamma ((a : ℂ) + (t : ℂ) * Complex.I)‖ * (2 + |γ + t|) ^ A ≤
      (D * (2 + |γ|) ^ A) * (1 + |t|) ^ (A - (m : ℝ)) := by
  intro t
  have htri : 2 + |γ + t| ≤ (2 + |γ|) * (1 + |t|) := by
    have := abs_add_le γ t
    have : 0 ≤ |γ| * |t| := mul_nonneg (abs_nonneg γ) (abs_nonneg t)
    nlinarith [abs_nonneg t]
  have hp : (2 + |γ + t|) ^ A ≤ (2 + |γ|) ^ A * (1 + |t|) ^ A := by
    calc
      _ ≤ ((2 + |γ|) * (1 + |t|)) ^ A := Real.rpow_le_rpow (by positivity) htri hA
      _ = _ := Real.mul_rpow (by positivity) (by positivity)
  calc
    _ ≤ (D * (1 + |t|) ^ (-(m : ℝ))) * ((2 + |γ|) ^ A * (1 + |t|) ^ A) :=
      mul_le_mul (he t) hp (by positivity) (by positivity)
    _ = (D * (2 + |γ|) ^ A) * ((1 + |t|) ^ A * (1 + |t|) ^ (-(m : ℝ))) := by ring
    _ = _ := by rw [← Real.rpow_add (by positivity)]; congr 2

theorem gamma_moment_shift (A : ℝ) (hA : 0 ≤ A) :
    ∃ C_A : ℝ, 0 < C_A ∧
      ∀ a : ℝ, a ∈ Set.Icc (-(99 / 100 : ℝ)) (-(87 / 100 : ℝ)) → ∀ γ : ℝ,
        Integrable (fun t : ℝ =>
          ‖Complex.Gamma ((a : ℂ) + (t : ℂ) * Complex.I)‖ * (2 + |γ + t|) ^ A) ∧
        (∫ t : ℝ, ‖Complex.Gamma ((a : ℂ) + (t : ℂ) * Complex.I)‖ * (2 + |γ + t|) ^ A) ≤
          C_A * (2 + |γ|) ^ A := by
  obtain ⟨m, hm, D, hD, he⟩ := envelope A
  let w : ℝ → ℝ := fun t => (1 + |t|) ^ (A - (m : ℝ))
  have hw : Integrable w := by
    have hi := integrable_one_add_norm (E := ℝ) (μ := volume)
      (r := (m : ℝ) - A) (by simp; linarith : (Module.finrank ℝ ℝ : ℝ) < (m : ℝ) - A)
    simpa [w, Real.norm_eq_abs, neg_sub] using hi
  have hI : 0 ≤ ∫ t, w t := integral_nonneg (fun t => by dsimp [w]; positivity)
  refine ⟨D * ((∫ t, w t) + 1), by positivity, ?_⟩
  intro a ha γ
  have hb := weighted_bound A hA m D a γ hD (he a ha)
  have hf : Continuous (fun t : ℝ =>
      ‖Complex.Gamma ((a : ℂ) + (t : ℂ) * Complex.I)‖ * (2 + |γ + t|) ^ A) :=
    (line_continuous a ha).norm.mul
      ((continuous_const.add (continuous_const.add continuous_id).abs).rpow_const
        (fun t => Or.inr hA))
  have hg : Integrable (fun t => (D * (2 + |γ|) ^ A) * w t) := hw.const_mul _
  have hi : Integrable (fun t : ℝ =>
      ‖Complex.Gamma ((a : ℂ) + (t : ℂ) * Complex.I)‖ * (2 + |γ + t|) ^ A) := by
    apply hg.mono' hf.aestronglyMeasurable
    filter_upwards [] with t
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hb t
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ t, (D * (2 + |γ|) ^ A) * w t := integral_mono hi hg hb
    _ = (D * (2 + |γ|) ^ A) * (∫ t, w t) := integral_const_mul _ _
    _ ≤ (D * (2 + |γ|) ^ A) * ((∫ t, w t) + 1) := by
      apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

end GammaMoments

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem gamma_shift_norm (D : FixedData S η) :
    ∃ A_F : ℝ, 0 ≤ A_F ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ u : D.Row, u.u ≠ 1 → ∀ U : ℝ, 2 ≤ U → U ≤ D.q u → D.q u < 2 * U →
        ∀ g : ℂ → ℂ, Differentiable ℂ g →
        (∀ z : ℂ, 1 < z.re → g z = Detector.idealLSeries F (D.omega u).character z) →
        ∀ β γ : ℝ, DetectorDef.σ₀ ≤ β → β ≤ 1 →
          ‖∫ t : ℝ,
              Complex.Gamma (((DetectorDef.c - β : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
              (g (((β : ℂ) + (γ : ℂ) * Complex.I) +
                    (((DetectorDef.c - β : ℝ) : ℂ) + (t : ℂ) * Complex.I)) *
                DetectorDef.D F U (D.omega u).character (((β : ℂ) + (γ : ℂ) * Complex.I) +
                    (((DetectorDef.c - β : ℝ) : ℂ) + (t : ℂ) * Complex.I))) *
              ((U ^ DetectorDef.r : ℝ) : ℂ) ^
                (((DetectorDef.c - β : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
            C * U ^ (DetectorDef.qExp * (1 - DetectorDef.c) + (1 - DetectorDef.c) / 2 +
                DetectorDef.r * (DetectorDef.c - β) + ε) * (2 + |γ|) ^ A_F := by
  obtain ⟨A, hA, hconv⟩ := Convex.convexity_detector_line D
  obtain ⟨Ci, hCi, hinv⟩ := DetectorInverseBound.detector_inverse_bound F
  obtain ⟨CA, hCA, hmom⟩ := gamma_moment_shift A hA
  refine ⟨A, hA, fun ε hε => ?_⟩
  obtain ⟨Cc, hCc, hc⟩ := hconv ε hε
  refine ⟨Ci * Cc * CA, by positivity, ?_⟩
  intro u hu U hU hUq hUq2 g hg hgs β γ hβ hβ1
  have hcv : DetectorDef.c = 1 / 100 := rfl
  have hσ : DetectorDef.σ₀ = 22 / 25 := rfl
  rw [hσ] at hβ
  have hU0 : 0 < U := by linarith
  set a : ℝ := DetectorDef.c - β with ha
  have haI : a ∈ Set.Icc (-(99 / 100 : ℝ)) (-(87 / 100 : ℝ)) := by
    rw [ha, hcv]; constructor <;> linarith
  obtain ⟨hint, hle⟩ := hmom a haI γ
  set E : ℝ := DetectorDef.qExp * (1 - DetectorDef.c)
  have hpt : ∀ t : ℝ, ‖Complex.Gamma ((a : ℂ) + (t : ℂ) * Complex.I) *
      (g (((β : ℂ) + (γ : ℂ) * Complex.I) + ((a : ℂ) + (t : ℂ) * Complex.I)) *
        DetectorDef.D F U (D.omega u).character (((β : ℂ) + (γ : ℂ) * Complex.I) +
          ((a : ℂ) + (t : ℂ) * Complex.I))) *
      ((U ^ DetectorDef.r : ℝ) : ℂ) ^ ((a : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      (Ci * Cc * U ^ (E + (1 - DetectorDef.c) / 2 + DetectorDef.r * a + ε)) *
        (‖Complex.Gamma ((a : ℂ) + (t : ℂ) * Complex.I)‖ * (2 + |γ + t|) ^ A) := by
    intro t
    have hs : ((β : ℂ) + (γ : ℂ) * Complex.I) + ((a : ℂ) + (t : ℂ) * Complex.I) =
        ((1 / 100 : ℝ) : ℂ) + ((γ + t : ℝ) : ℂ) * Complex.I := by
      rw [ha, hcv]; push_cast; ring
    have hs' : ((β : ℂ) + (γ : ℂ) * Complex.I) + ((a : ℂ) + (t : ℂ) * Complex.I) =
        ((DetectorDef.c : ℝ) : ℂ) + ((γ + t : ℝ) : ℂ) * Complex.I := by
      rw [hs, hcv]
    rw [hs']
    have h1 := hc u hu U hU hUq hUq2 g hg hgs (γ + t)
    rw [← hcv] at h1
    have h2 := hinv U hU (γ + t) (D.omega u)
    have hX : ‖((U ^ DetectorDef.r : ℝ) : ℂ) ^ ((a : ℂ) + (t : ℂ) * Complex.I)‖ =
        U ^ (DetectorDef.r * a) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (Real.rpow_pos_of_pos hU0 _)]
      simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, zero_mul, sub_self,
        add_zero]
      rw [← Real.rpow_mul hU0.le]
    have hexp : U ^ (E + (1 - DetectorDef.c) / 2 + DetectorDef.r * a + ε) =
        U ^ E * U ^ ((99 / 200 : ℝ) + ε) * U ^ (DetectorDef.r * a) := by
      rw [← Real.rpow_add hU0, ← Real.rpow_add hU0]
      congr 1
      rw [hcv]; ring
    rw [hexp, norm_mul, norm_mul, norm_mul, hX]
    have hG := norm_nonneg (Complex.Gamma ((a : ℂ) + (t : ℂ) * Complex.I))
    have hP : 0 ≤ (2 + |γ + t|) ^ A := by positivity
    have hX0 : 0 ≤ U ^ (DetectorDef.r * a) := by positivity
    calc _ ≤ ‖Complex.Gamma ((a : ℂ) + (t : ℂ) * Complex.I)‖ *
          ((Cc * U ^ ((99 / 200 : ℝ) + ε) * (2 + |γ + t|) ^ A) * (Ci * U ^ E)) *
          U ^ (DetectorDef.r * a) := by
          gcongr
      _ = _ := by ring
  have hmeas : Integrable (fun t : ℝ =>
      (Ci * Cc * U ^ (E + (1 - DetectorDef.c) / 2 + DetectorDef.r * a + ε)) *
        (‖Complex.Gamma ((a : ℂ) + (t : ℂ) * Complex.I)‖ * (2 + |γ + t|) ^ A)) :=
    hint.const_mul _
  refine (norm_integral_le_of_norm_le hmeas (Filter.Eventually.of_forall hpt)).trans ?_
  rw [integral_const_mul]
  have hK : 0 ≤ Ci * Cc * U ^ (E + (1 - DetectorDef.c) / 2 + DetectorDef.r * a + ε) := by
    positivity
  calc _ ≤ (Ci * Cc * U ^ (E + (1 - DetectorDef.c) / 2 + DetectorDef.r * a + ε)) *
        (CA * (2 + |γ|) ^ A) := mul_le_mul_of_nonneg_left hle hK
    _ = _ := by ring

end
end DedekindZetaZeroFree.Quantitative.GammaShiftNorm

end

-- Begin source: DedekindZetaZeroFree.ZeroDetection.Smoothing.Poisson.Convolution
section






namespace DedekindZetaZeroFree.Quantitative.DetectorConvolution

noncomputable section

open DedekindZetaZeroFree NumberField DedekindZetaZeroFree.Detector
open scoped Classical

def cutoffMoebius (F : Type) [Field F] [NumberField F] (V : ℝ) (n : Ideal (𝓞 F)) : ℝ :=
  ∑ᶠ d : Ideal (𝓞 F),
    if d ≠ ⊥ ∧ d ∣ n ∧ (Ideal.absNorm d : ℝ) ≤ V then (idealMoebius F d : ℝ) else 0

def cutoffInverse (F : Type) [Field F] [NumberField F] {m : Ideal (𝓞 F)}
    (ω : RayClassCharacter F m) (V : ℝ) (s : ℂ) : ℂ :=
  ∑ᶠ d : Ideal (𝓞 F),
    if d ≠ ⊥ ∧ (Ideal.absNorm d : ℝ) ≤ V then
      (idealMoebius F d : ℂ) * ω d * (Ideal.absNorm d : ℂ) ^ (-s) else 0

theorem a_eq_cutoffMoebius (F : Type) [Field F] [NumberField F] (U : ℝ) (n : Ideal (𝓞 F)) :
    DetectorDef.a F U n = cutoffMoebius F (U ^ DetectorDef.qExp) n := rfl

theorem D_eq_cutoffInverse (F : Type) [Field F] [NumberField F] (U : ℝ) {m : Ideal (𝓞 F)}
    (ω : RayClassCharacter F m) (s : ℂ) :
    DetectorDef.D F U ω s = cutoffInverse F ω (U ^ DetectorDef.qExp) s := rfl

theorem cutoffMoebius_support_finite (F : Type) [Field F] [NumberField F] (V : ℝ)
    (n : Ideal (𝓞 F)) (hn : n ≠ ⊥) :
    (Function.support (fun d : Ideal (𝓞 F) =>
      if d ≠ ⊥ ∧ d ∣ n ∧ (Ideal.absNorm d : ℝ) ≤ V then (idealMoebius F d : ℝ) else 0)).Finite :=
  (ideal_divisors_finite F n hn).subset (fun d hd => by
    by_contra h
    exact hd (if_neg (fun hh => h ⟨hh.1, hh.2.1⟩)))

theorem idealLSeries_mul_cutoffInverse (F : Type) [Field F] [NumberField F]
    (m : Ideal (𝓞 F)) (hm : m ≠ ⊥) (ω : RayClassCharacter F m)
    (hω : ω.IsPrimitive) (V : ℝ) (s : ℂ) (hs : 1 < s.re) :
    Summable (fun n : Ideal (𝓞 F) =>
      if n ≠ ⊥ then (cutoffMoebius F V n : ℂ) *
        ω n * (Ideal.absNorm n : ℂ) ^ (-s) else 0) ∧
    HasSum (fun n : Ideal (𝓞 F) =>
      if n ≠ ⊥ then (cutoffMoebius F V n : ℂ) *
        ω n * (Ideal.absNorm n : ℂ) ^ (-s) else 0)
      (idealLSeries F ω s * cutoffInverse F ω V s) := by
  classical
  let K := (ideals_bounded_norm_finite F (V)).toFinset
  have hK (d : Ideal (𝓞 F)) : d ∈ K ↔ d ≠ ⊥ ∧ (Ideal.absNorm d : ℝ) ≤ V :=
    Set.Finite.mem_toFinset _
  let W : Ideal (𝓞 F) → ℂ := fun n => ω n * (Ideal.absNorm n : ℂ) ^ (-s)
  have hzero : W ⊥ = 0 := by
    have hz : ω ⊥ = 0 := (ω.eq_zero_iff' ⊥).mpr (Or.inl rfl)
    simp [W, hz]
  have hmul (a b : Ideal (𝓞 F)) : W (a * b) = W a * W b := by
    dsimp [W]
    rw [ω.map_mul', map_mul Ideal.absNorm, Nat.cast_mul]
    have hp : ((Ideal.absNorm a : ℂ) * (Ideal.absNorm b : ℂ)) ^ (-s) =
        (Ideal.absNorm a : ℂ) ^ (-s) * (Ideal.absNorm b : ℂ) ^ (-s) := by
      exact_mod_cast Complex.mul_cpow_ofReal_nonneg
        (Nat.cast_nonneg (Ideal.absNorm a) : (0 : ℝ) ≤ Ideal.absNorm a)
        (Nat.cast_nonneg (Ideal.absNorm b) : (0 : ℝ) ≤ Ideal.absNorm b) (-s)
    rw [hp]
    ring
  have hW : HasSum W (idealLSeries F ω s) := by
    have heq : (fun n : Ideal (𝓞 F) => if n ≠ ⊥ then W n else 0) = W := by
      funext n
      by_cases hn : n = ⊥ <;> simp [hn, hzero]
    change HasSum W (∑' n, if n ≠ ⊥ then W n else 0)
    rw [heq]
    exact ((idealLSeries_summable F m hm ω hω s hs).congr
      (fun n => congrFun heq n)).hasSum
  let T : Ideal (𝓞 F) → Ideal (𝓞 F) → ℂ := fun d n =>
    if n ≠ ⊥ ∧ d ∣ n then (idealMoebius F d : ℂ) * W n else 0
  have hT (d : Ideal (𝓞 F)) (hd : d ∈ K) :
      HasSum (T d) (idealLSeries F ω s * ((idealMoebius F d : ℂ) * W d)) := by
    have hd0 := ((hK d).mp hd).1
    have hinj : Function.Injective (fun n : Ideal (𝓞 F) => n * d) :=
      mul_left_injective₀ hd0
    apply (hinj.hasSum_iff ?_).mp
    · have heq : T d ∘ (fun n : Ideal (𝓞 F) => n * d) =
          fun n => W n * ((idealMoebius F d : ℂ) * W d) := by
        funext n
        dsimp [T, Function.comp_def]
        by_cases hn : n = ⊥
        · simp [hn, hzero]
        · rw [if_pos ⟨mul_ne_zero hn hd0, dvd_mul_left d n⟩, hmul]
          ring
      rw [heq]
      exact hW.mul_right _
    · intro n hn
      have hnd : ¬d ∣ n := by
        rintro ⟨a, ha⟩
        apply hn
        exact ⟨a, by simpa [mul_comm] using ha.symm⟩
      simp [T, hnd]
  have hsum := hasSum_sum hT
  have hcoef (n : Ideal (𝓞 F)) : (∑ d ∈ K, T d n) =
      if n ≠ ⊥ then (cutoffMoebius F V n : ℂ) * W n else 0 := by
    by_cases hn : n ≠ ⊥
    · rw [if_pos hn]
      have ha : cutoffMoebius F V n = ∑ d ∈ K,
          if d ∣ n then (idealMoebius F d : ℝ) else 0 := by
        unfold cutoffMoebius
        rw [finsum_eq_sum_of_support_subset _ (s := K)]
        · apply Finset.sum_congr rfl
          intro d hd
          simp [((hK d).mp hd).1, ((hK d).mp hd).2]
        · intro d hd
          apply (hK d).mpr
          by_contra h
          exact hd (if_neg (fun hh => h ⟨hh.1, hh.2.2⟩))
      rw [ha, Complex.ofReal_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro d hd
      by_cases hdn : d ∣ n <;> simp [T, hn, hdn]
    · simp [T, hn]
  have hvalue : (∑ d ∈ K, idealLSeries F ω s * ((idealMoebius F d : ℂ) * W d)) =
      idealLSeries F ω s * cutoffInverse F ω V s := by
    have hi : cutoffInverse F ω V s =
        ∑ d ∈ K, (idealMoebius F d : ℂ) * W d := by
      unfold cutoffInverse
      rw [finsum_eq_sum_of_support_subset _ (s := K)]
      · apply Finset.sum_congr rfl
        intro d hd
        rw [if_pos ((hK d).mp hd)]
        dsimp [W]
        ring
      · intro d hd
        apply (hK d).mpr
        by_contra h
        exact hd (if_neg h)
    rw [hi, Finset.mul_sum]
  rw [hvalue] at hsum
  have heq : (fun n => ∑ d ∈ K, T d n) =
      (fun n => if n ≠ ⊥ then (cutoffMoebius F V n : ℂ) * W n else 0) :=
    funext hcoef
  rw [heq] at hsum
  simpa only [W, mul_assoc] using And.intro hsum.summable hsum

theorem idealLSeries_mul_D (F : Type) [Field F] [NumberField F]
    (m : Ideal (𝓞 F)) (hm : m ≠ ⊥) (ω : RayClassCharacter F m)
    (hω : ω.IsPrimitive) (U : ℝ) (s : ℂ) (hs : 1 < s.re) :
    Summable (fun n : Ideal (𝓞 F) =>
      if n ≠ ⊥ then (DetectorDef.a F U n : ℂ) *
        ω n * (Ideal.absNorm n : ℂ) ^ (-s) else 0) ∧
    HasSum (fun n : Ideal (𝓞 F) =>
      if n ≠ ⊥ then (DetectorDef.a F U n : ℂ) *
        ω n * (Ideal.absNorm n : ℂ) ^ (-s) else 0)
      (idealLSeries F ω s * DetectorDef.D F U ω s) :=
  idealLSeries_mul_cutoffInverse F m hm ω hω (U ^ DetectorDef.qExp) s hs

end

end DedekindZetaZeroFree.Quantitative.DetectorConvolution

end

-- Begin source: DedekindZetaZeroFree.ZeroDetection.Smoothing.Poisson.MellinIdentity
section






namespace DedekindZetaZeroFree.Quantitative.DetectorMellin

noncomputable section

open DedekindZetaZeroFree NumberField MeasureTheory
open scoped Classical

variable (F : Type) [Field F] [NumberField F]

def smoothedSummand (U : ℝ) {m : Ideal (𝓞 F)} (ω : RayClassCharacter F m) (β γ : ℝ)
    (n : Ideal (𝓞 F)) : ℂ :=
  if n ≠ ⊥ then
    (DetectorDef.a F U n : ℂ) * ω n *
      (Ideal.absNorm n : ℂ) ^ (-((β : ℂ) + (γ : ℂ) * Complex.I)) *
      (Real.exp (-(Ideal.absNorm n : ℝ) / U ^ DetectorDef.r) : ℂ)
  else 0

def mellinIntegrand (U : ℝ) (ω : Detector.PrimitiveFrequencyCharacter F) (β γ : ℝ)
    (v : ℂ) : ℂ :=
  Detector.idealLSeries F ω.character ((β : ℂ) + (γ : ℂ) * Complex.I + v) *
    DetectorDef.D F U ω.character ((β : ℂ) + (γ : ℂ) * Complex.I + v) *
    Complex.Gamma v * ((U : ℂ) ^ ((DetectorDef.r : ℂ) * v))

namespace Aux

lemma gamma_vertical_continuous (a : ℝ) (ha : 0 < a) :
    Continuous (fun t : ℝ => Complex.Gamma ((a : ℂ) + (t : ℂ) * Complex.I)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply (Complex.continuousAt_Gamma _ ?_).comp
    ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt)
  intro n hn
  have hr := congrArg Complex.re hn
  simp at hr
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

lemma gamma_vertical_integrable (a : ℝ) (ha : 0 < a) :
    Integrable (fun t : ℝ => Complex.Gamma ((a : ℂ) + (t : ℂ) * Complex.I)) := by
  obtain ⟨C, hC, h⟩ := detector_sz_gamma_decay a a le_rfl 2
  refine ComparisonShiftProof.integrable_tail _ (4 * C) (gamma_vertical_continuous a ha) ?_
  intro t ht
  have hb := h a ⟨le_rfl, le_rfl⟩ t ht
  have hp : 0 < |t| := by linarith
  have hp' : (0 : ℝ) < 1 + |t| := by linarith
  have key : Real.rpow |t| (-((2 : ℕ) : ℝ)) ≤ 4 * (1 + |t|) ^ (-2 : ℝ) := by
    have h1 : Real.rpow |t| (-((2 : ℕ) : ℝ)) = (|t| ^ 2)⁻¹ := by
      show |t| ^ (-((2 : ℕ) : ℝ)) = _
      rw [Real.rpow_neg (abs_nonneg t), Real.rpow_natCast]
    have h2 : (1 + |t|) ^ (-2 : ℝ) = ((1 + |t|) ^ 2)⁻¹ := by
      rw [Real.rpow_neg hp'.le, Real.rpow_two]
    have e3 : (|t| ^ 2)⁻¹ = 1 / |t| ^ 2 := (one_div _).symm
    have e4 : ((1 + |t|) ^ 2)⁻¹ = 1 / (1 + |t|) ^ 2 := (one_div _).symm
    rw [h1, h2, e3, e4, mul_one_div, div_le_div_iff₀ (pow_pos hp 2) (pow_pos hp' 2)]
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) (by linarith : (0 : ℝ) ≤ 3 * |t| + 1)]
  calc ‖Complex.Gamma ((a : ℂ) + (t : ℂ) * Complex.I)‖
      ≤ C * Real.rpow |t| (-((2 : ℕ) : ℝ)) := hb
    _ ≤ C * (4 * (1 + |t|) ^ (-2 : ℝ)) := mul_le_mul_of_nonneg_left key hC.le
    _ = 4 * C * (1 + |t|) ^ (-2 : ℝ) := by ring

lemma gamma_power_integrable (a : ℝ) (ha : 0 < a) (x : ℝ) (hx : 0 < x) :
    Integrable (fun t : ℝ => Complex.Gamma ((a : ℂ) + (t : ℂ) * Complex.I) *
      (x : ℂ) ^ (-((a : ℂ) + (t : ℂ) * Complex.I))) := by
  have hp : Continuous (fun t : ℝ => (x : ℂ) ^ (-((a : ℂ) + (t : ℂ) * Complex.I))) :=
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).neg.const_cpow
      (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))
  have hi := (gamma_vertical_integrable a ha).norm.mul_const (x ^ (-a))
  have hbound : ∀ t : ℝ, ‖Complex.Gamma ((a : ℂ) + (t : ℂ) * Complex.I) *
      (x : ℂ) ^ (-((a : ℂ) + (t : ℂ) * Complex.I))‖ ≤
      ‖Complex.Gamma ((a : ℂ) + (t : ℂ) * Complex.I)‖ * x ^ (-a) := by
    intro t
    have hre : (-((a : ℂ) + (t : ℂ) * Complex.I)).re = -a := by simp
    refine le_of_eq ?_
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, hre]
  refine hi.mono' ((gamma_vertical_continuous a ha).mul hp).aestronglyMeasurable ?_
  filter_upwards [] with t
  exact hbound t

lemma exp_inversion (a : ℝ) (ha : 0 < a) (x : ℝ) (hx : 0 < x) :
    (Real.exp (-x) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      ∫ t : ℝ, Complex.Gamma ((a : ℂ) + (t : ℂ) * Complex.I) *
        (x : ℂ) ^ (-((a : ℂ) + (t : ℂ) * Complex.I)) := by
  have hline (t : ℝ) :
      mellin (fun y : ℝ => (Real.exp (-y) : ℂ)) ((a : ℂ) + (t : ℂ) * Complex.I) =
        Complex.Gamma ((a : ℂ) + (t : ℂ) * Complex.I) := by
    have hre : 0 < ((a : ℂ) + (t : ℂ) * Complex.I).re := by simpa using ha
    rw [← Complex.GammaIntegral_eq_mellin, Complex.Gamma_eq_integral hre]
  have hf : MellinConvergent (fun y : ℝ => (Real.exp (-y) : ℂ)) (a : ℂ) := by
    have hre : 0 < (a : ℂ).re := by simpa using ha
    simpa [MellinConvergent, smul_eq_mul, mul_comm] using
      (Complex.GammaIntegral_convergent hre)
  have hF : Complex.VerticalIntegrable
      (mellin (fun y : ℝ => (Real.exp (-y) : ℂ))) a := by
    simpa only [Complex.VerticalIntegrable, hline] using gamma_vertical_integrable a ha
  have hfx : ContinuousAt (fun y : ℝ => (Real.exp (-y) : ℂ)) x := by
    fun_prop
  have hi := (mellinInv_mellin_eq a (fun y : ℝ => (Real.exp (-y) : ℂ)) hx hf hF hfx).symm
  simp only [mellinInv, smul_eq_mul, Complex.real_smul] at hi
  simp_rw [hline] at hi
  simpa only [mul_comm] using hi

lemma power_id (q : ℕ) (X : ℝ) (hq : 0 < q) (hX : 0 < X) (s z : ℂ) :
    (q : ℂ) ^ (-s) * ((((q : ℝ) / X : ℝ)) : ℂ) ^ (-z) =
      (X : ℂ) ^ z * (q : ℂ) ^ (-(s + z)) := by
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hqc : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  rw [Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg hq0 hX.le, Complex.ofReal_natCast,
    Complex.cpow_neg (X : ℂ), div_inv_eq_mul, neg_add, Complex.cpow_add _ _ hqc]
  ring

lemma ideals_countable : Countable (Ideal (𝓞 F)) := by
  apply Set.countable_univ_iff.mp
  have h : (⋃ N : ℕ, {n : Ideal (𝓞 F) | Ideal.absNorm n ≤ N}).Countable :=
    Set.countable_iUnion fun N => (Ideal.finite_setOfPred_absNorm_le N).countable
  have he : (⋃ N : ℕ, {n : Ideal (𝓞 F) | Ideal.absNorm n ≤ N}) = Set.univ := by
    ext n
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, Set.mem_univ, iff_true]
    exact ⟨Ideal.absNorm n, le_rfl⟩
  rwa [he] at h

def coef (U : ℝ) {m : Ideal (𝓞 F)} (ω : RayClassCharacter F m) (w : ℂ)
    (n : Ideal (𝓞 F)) : ℂ :=
  if n ≠ ⊥ then (DetectorDef.a F U n : ℂ) * ω n * (Ideal.absNorm n : ℂ) ^ (-w) else 0

def profile (U : ℝ) {m : Ideal (𝓞 F)} (ω : RayClassCharacter F m) (β γ v₀ : ℝ)
    (n : Ideal (𝓞 F)) (t : ℝ) : ℂ :=
  Complex.Gamma ((v₀ : ℂ) + (t : ℂ) * Complex.I) *
    ((((U ^ DetectorDef.r : ℝ)) : ℂ)) ^ ((v₀ : ℂ) + (t : ℂ) * Complex.I) *
    coef F U ω ((β : ℂ) + (γ : ℂ) * Complex.I + ((v₀ : ℂ) + (t : ℂ) * Complex.I)) n

lemma coef_norm_eq (U : ℝ) {m : Ideal (𝓞 F)} (ω : RayClassCharacter F m) (z w : ℂ)
    (h : z.re = w.re) (n : Ideal (𝓞 F)) :
    ‖coef F U ω z n‖ = ‖coef F U ω w n‖ := by
  by_cases hn : n = ⊥
  · simp [coef, hn]
  · have hn' : n ≠ ⊥ := hn
    have hN : 0 < Ideal.absNorm n :=
      Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hn')
    simp only [coef, if_pos hn', norm_mul, Complex.norm_natCast_cpow_of_pos hN, Complex.neg_re, h]

lemma profile_norm (U : ℝ) (hU : 0 < U) {m : Ideal (𝓞 F)} (ω : RayClassCharacter F m)
    (β γ v₀ : ℝ) (n : Ideal (𝓞 F)) (t : ℝ) :
    ‖profile F U ω β γ v₀ n t‖ =
      ‖Complex.Gamma ((v₀ : ℂ) + (t : ℂ) * Complex.I)‖ * (U ^ DetectorDef.r) ^ v₀ *
        ‖coef F U ω ((β : ℂ) + (γ : ℂ) * Complex.I + (v₀ : ℂ)) n‖ := by
  have hX : 0 < U ^ DetectorDef.r := Real.rpow_pos_of_pos hU _
  have hre : ((β : ℂ) + (γ : ℂ) * Complex.I + ((v₀ : ℂ) + (t : ℂ) * Complex.I)).re =
      ((β : ℂ) + (γ : ℂ) * Complex.I + (v₀ : ℂ)).re := by simp
  have hz : ((v₀ : ℂ) + (t : ℂ) * Complex.I).re = v₀ := by simp
  unfold profile
  rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hX,
    coef_norm_eq F U ω _ _ hre, hz]

lemma profile_eq (U : ℝ) (hU : 0 < U) {m : Ideal (𝓞 F)} (ω : RayClassCharacter F m)
    (β γ v₀ : ℝ) (n : Ideal (𝓞 F)) (hn : n ≠ ⊥) (t : ℝ) :
    profile F U ω β γ v₀ n t =
      ((DetectorDef.a F U n : ℂ) * ω n *
        (Ideal.absNorm n : ℂ) ^ (-((β : ℂ) + (γ : ℂ) * Complex.I))) *
      (Complex.Gamma ((v₀ : ℂ) + (t : ℂ) * Complex.I) *
        ((((Ideal.absNorm n : ℝ) / U ^ DetectorDef.r : ℝ)) : ℂ) ^
          (-((v₀ : ℂ) + (t : ℂ) * Complex.I))) := by
  have hN : 0 < Ideal.absNorm n :=
    Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hn)
  have hX : 0 < U ^ DetectorDef.r := Real.rpow_pos_of_pos hU _
  have he := power_id (Ideal.absNorm n) (U ^ DetectorDef.r) hN hX
    ((β : ℂ) + (γ : ℂ) * Complex.I) ((v₀ : ℂ) + (t : ℂ) * Complex.I)
  unfold profile coef
  rw [if_pos hn]
  linear_combination (-((DetectorDef.a F U n : ℂ) * ω n *
    Complex.Gamma ((v₀ : ℂ) + (t : ℂ) * Complex.I))) * he

lemma profile_integrable (U : ℝ) (hU : 0 < U) {m : Ideal (𝓞 F)} (ω : RayClassCharacter F m)
    (β γ v₀ : ℝ) (hv : 0 < v₀) (n : Ideal (𝓞 F)) :
    Integrable (profile F U ω β γ v₀ n) := by
  by_cases hn : n = ⊥
  · have h0 : profile F U ω β γ v₀ n = fun _ => 0 := by
      funext t
      simp [profile, coef, hn]
    rw [h0]
    exact integrable_zero _ _ _
  · have hn' : n ≠ ⊥ := hn
    have hN : 0 < Ideal.absNorm n :=
      Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hn')
    have hX : 0 < U ^ DetectorDef.r := Real.rpow_pos_of_pos hU _
    have hx : (0 : ℝ) < (Ideal.absNorm n : ℝ) / U ^ DetectorDef.r :=
      div_pos (by exact_mod_cast hN) hX
    have hi := (gamma_power_integrable v₀ hv _ hx).const_mul
      ((DetectorDef.a F U n : ℂ) * ω n *
        (Ideal.absNorm n : ℂ) ^ (-((β : ℂ) + (γ : ℂ) * Complex.I)))
    refine hi.congr ?_
    filter_upwards [] with t
    exact (profile_eq F U hU ω β γ v₀ n hn' t).symm

lemma summand_eq (U : ℝ) (hU : 0 < U) {m : Ideal (𝓞 F)} (ω : RayClassCharacter F m)
    (β γ v₀ : ℝ) (hv : 0 < v₀) (n : Ideal (𝓞 F)) :
    smoothedSummand F U ω β γ n =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ, profile F U ω β γ v₀ n t := by
  by_cases hn : n = ⊥
  · simp [smoothedSummand, profile, coef, hn]
  · have hn' : n ≠ ⊥ := hn
    have hN : 0 < Ideal.absNorm n :=
      Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hn')
    have hX : 0 < U ^ DetectorDef.r := Real.rpow_pos_of_pos hU _
    have hx : (0 : ℝ) < (Ideal.absNorm n : ℝ) / U ^ DetectorDef.r :=
      div_pos (by exact_mod_cast hN) hX
    have hi := exp_inversion v₀ hv _ hx
    rw [← neg_div] at hi
    have hI : ∫ t : ℝ, profile F U ω β γ v₀ n t =
        ((DetectorDef.a F U n : ℂ) * ω n *
          (Ideal.absNorm n : ℂ) ^ (-((β : ℂ) + (γ : ℂ) * Complex.I))) *
        ∫ t : ℝ, Complex.Gamma ((v₀ : ℂ) + (t : ℂ) * Complex.I) *
          ((((Ideal.absNorm n : ℝ) / U ^ DetectorDef.r : ℝ)) : ℂ) ^
            (-((v₀ : ℂ) + (t : ℂ) * Complex.I)) := by
      calc ∫ t : ℝ, profile F U ω β γ v₀ n t
          = ∫ t : ℝ, ((DetectorDef.a F U n : ℂ) * ω n *
              (Ideal.absNorm n : ℂ) ^ (-((β : ℂ) + (γ : ℂ) * Complex.I))) *
            (Complex.Gamma ((v₀ : ℂ) + (t : ℂ) * Complex.I) *
              ((((Ideal.absNorm n : ℝ) / U ^ DetectorDef.r : ℝ)) : ℂ) ^
                (-((v₀ : ℂ) + (t : ℂ) * Complex.I))) := by
            refine integral_congr_ae ?_
            filter_upwards [] with t
            exact profile_eq F U hU ω β γ v₀ n hn' t
        _ = _ := integral_const_mul _ _
    unfold smoothedSummand
    rw [if_pos hn', hI]
    linear_combination ((DetectorDef.a F U n : ℂ) * ω n *
      (Ideal.absNorm n : ℂ) ^ (-((β : ℂ) + (γ : ℂ) * Complex.I))) * hi

end Aux

theorem detector_mellin_identity (U : ℝ) (hU : 2 ≤ U)
    (ω : Detector.PrimitiveFrequencyCharacter F) (hω : ¬ ω.character.IsPrincipal)
    (β : ℝ) (hβ : DetectorDef.σ₀ ≤ β ∧ β ≤ 1) (γ : ℝ) (v₀ : ℝ) (hv₀ : 1 < v₀) :
    Summable (fun n : Ideal (𝓞 F) => ‖smoothedSummand F U ω.character β γ n‖) ∧
    Integrable (fun t : ℝ => mellinIntegrand F U ω β γ ((v₀ : ℂ) + (t : ℂ) * Complex.I)) ∧
    ∑' n : Ideal (𝓞 F), smoothedSummand F U ω.character β γ n =
      comparisonVerticalIntegral v₀ (mellinIntegrand F U ω β γ) := by
  classical
  letI := Aux.ideals_countable F
  have hU0 : 0 < U := by linarith
  have hv0 : 0 < v₀ := by linarith
  have hβpos : 0 < β := lt_of_lt_of_le (by unfold DetectorDef.σ₀; norm_num) hβ.1
  have hre0 : ((β : ℂ) + (γ : ℂ) * Complex.I + (v₀ : ℂ)).re = β + v₀ := by simp
  have hsumv : Summable (Aux.coef F U ω.character
      ((β : ℂ) + (γ : ℂ) * Complex.I + (v₀ : ℂ))) :=
    (DetectorConvolution.idealLSeries_mul_D F ω.conductor ω.conductor_ne_zero ω.character
      ω.primitive U _ (by rw [hre0]; linarith)).1
  have hcn := hsumv.norm
  have hg : Integrable (fun t : ℝ =>
      ‖Complex.Gamma ((v₀ : ℂ) + (t : ℂ) * Complex.I)‖) :=
    (Aux.gamma_vertical_integrable v₀ hv0).norm
  have hp := Aux.profile_integrable F U hU0 ω.character β γ v₀ hv0
  have hn : Summable (fun n : Ideal (𝓞 F) =>
      ∫ t : ℝ, ‖Aux.profile F U ω.character β γ v₀ n t‖) := by
    have he (n : Ideal (𝓞 F)) :
        (∫ t : ℝ, ‖Aux.profile F U ω.character β γ v₀ n t‖) =
        ((∫ t : ℝ, ‖Complex.Gamma ((v₀ : ℂ) + (t : ℂ) * Complex.I)‖) *
          (U ^ DetectorDef.r) ^ v₀) *
          ‖Aux.coef F U ω.character ((β : ℂ) + (γ : ℂ) * Complex.I + (v₀ : ℂ)) n‖ := by
      simp_rw [Aux.profile_norm F U hU0 ω.character β γ v₀ n]
      rw [integral_mul_const, integral_mul_const]
    simp_rw [he]
    exact hcn.mul_left _
  have ha : Summable (fun n : Ideal (𝓞 F) =>
      ‖smoothedSummand F U ω.character β γ n‖) := by
    apply (hn.mul_left ‖((1 / (2 * Real.pi) : ℝ) : ℂ)‖).of_nonneg_of_le
      (fun n => norm_nonneg _)
    intro n
    rw [Aux.summand_eq F U hU0 ω.character β γ v₀ hv0 n, norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (norm_nonneg _)
  have hpoint (t : ℝ) : (∑' n : Ideal (𝓞 F), Aux.profile F U ω.character β γ v₀ n t) =
      mellinIntegrand F U ω β γ ((v₀ : ℂ) + (t : ℂ) * Complex.I) := by
    have hre1 : ((β : ℂ) + (γ : ℂ) * Complex.I + ((v₀ : ℂ) + (t : ℂ) * Complex.I)).re =
        β + v₀ := by simp
    have hsum := (DetectorConvolution.idealLSeries_mul_D F ω.conductor ω.conductor_ne_zero
      ω.character ω.primitive U
      ((β : ℂ) + (γ : ℂ) * Complex.I + ((v₀ : ℂ) + (t : ℂ) * Complex.I))
      (by rw [hre1]; linarith)).2
    have hsum' : HasSum (Aux.coef F U ω.character
        ((β : ℂ) + (γ : ℂ) * Complex.I + ((v₀ : ℂ) + (t : ℂ) * Complex.I)))
        (Detector.idealLSeries F ω.character
          ((β : ℂ) + (γ : ℂ) * Complex.I + ((v₀ : ℂ) + (t : ℂ) * Complex.I)) *
         DetectorDef.D F U ω.character
          ((β : ℂ) + (γ : ℂ) * Complex.I + ((v₀ : ℂ) + (t : ℂ) * Complex.I))) := hsum
    have he := (hsum'.mul_left (Complex.Gamma ((v₀ : ℂ) + (t : ℂ) * Complex.I) *
      (((U ^ DetectorDef.r : ℝ)) : ℂ) ^ ((v₀ : ℂ) + (t : ℂ) * Complex.I))).tsum_eq
    calc (∑' n : Ideal (𝓞 F), Aux.profile F U ω.character β γ v₀ n t)
        = ∑' n : Ideal (𝓞 F), (Complex.Gamma ((v₀ : ℂ) + (t : ℂ) * Complex.I) *
          (((U ^ DetectorDef.r : ℝ)) : ℂ) ^ ((v₀ : ℂ) + (t : ℂ) * Complex.I)) *
          Aux.coef F U ω.character
            ((β : ℂ) + (γ : ℂ) * Complex.I + ((v₀ : ℂ) + (t : ℂ) * Complex.I)) n := rfl
      _ = _ := he
      _ = mellinIntegrand F U ω β γ ((v₀ : ℂ) + (t : ℂ) * Complex.I) := by
        unfold mellinIntegrand
        rw [Complex.cpow_mul_ofReal_nonneg hU0.le]
        ring
  have hint : Integrable (fun t : ℝ =>
      ∑' n : Ideal (𝓞 F), Aux.profile F U ω.character β γ v₀ n t) := by
    apply (hg.mul_const ((U ^ DetectorDef.r) ^ v₀ * ∑' n : Ideal (𝓞 F),
      ‖Aux.coef F U ω.character ((β : ℂ) + (γ : ℂ) * Complex.I + (v₀ : ℂ)) n‖)).mono'
      (AEStronglyMeasurable.tsum fun n => (hp n).aestronglyMeasurable)
    filter_upwards [] with t
    have hnorm : Summable (fun n : Ideal (𝓞 F) =>
        ‖Aux.profile F U ω.character β γ v₀ n t‖) := by
      simp_rw [Aux.profile_norm F U hU0 ω.character β γ v₀]
      exact hcn.mul_left _
    calc _ ≤ ∑' n : Ideal (𝓞 F), ‖Aux.profile F U ω.character β γ v₀ n t‖ :=
          norm_tsum_le_tsum_norm hnorm
      _ = _ := by
        simp_rw [Aux.profile_norm F U hU0 ω.character β γ v₀]
        rw [tsum_mul_left]
        ring
  have hk : (((1 / (2 * Real.pi) : ℝ)) : ℂ) = (2 * (Real.pi : ℂ))⁻¹ := by
    first | (push_cast; ring) | (push_cast) | simp
  refine ⟨ha, ?_, ?_⟩
  · refine hint.congr ?_
    filter_upwards [] with t
    exact hpoint t
  · calc ∑' n : Ideal (𝓞 F), smoothedSummand F U ω.character β γ n
        = ∑' n : Ideal (𝓞 F), ((1 / (2 * Real.pi) : ℝ) : ℂ) *
            ∫ t : ℝ, Aux.profile F U ω.character β γ v₀ n t :=
          tsum_congr (fun n => Aux.summand_eq F U hU0 ω.character β γ v₀ hv0 n)
      _ = ((1 / (2 * Real.pi) : ℝ) : ℂ) *
            ∑' n : Ideal (𝓞 F), ∫ t : ℝ, Aux.profile F U ω.character β γ v₀ n t :=
          tsum_mul_left
      _ = ((1 / (2 * Real.pi) : ℝ) : ℂ) *
            ∫ t : ℝ, ∑' n : Ideal (𝓞 F), Aux.profile F U ω.character β γ v₀ n t := by
          rw [integral_tsum_of_summable_integral_norm hp hn]
      _ = ((1 / (2 * Real.pi) : ℝ) : ℂ) *
            ∫ t : ℝ, mellinIntegrand F U ω β γ ((v₀ : ℂ) + (t : ℂ) * Complex.I) := by
          congr 1
          refine integral_congr_ae ?_
          filter_upwards [] with t
          exact hpoint t
      _ = comparisonVerticalIntegral v₀ (mellinIntegrand F U ω β γ) := by
          unfold comparisonVerticalIntegral
          rw [hk]

end

end DedekindZetaZeroFree.Quantitative.DetectorMellin

end

-- Begin source: DedekindZetaZeroFree.ZeroDetection.Smoothing.Poisson.GammaShift
section







namespace DedekindZetaZeroFree.Quantitative.DetectorShift

noncomputable section

open DedekindZetaZeroFree NumberField
open scoped Classical

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

def smoothedSum (F : Type) [Field F] [NumberField F] (U β γ : ℝ)
    (ω : Detector.PrimitiveFrequencyCharacter F) : ℂ :=
  ∑' n : Ideal (𝓞 F),
    if n ≠ ⊥ then
      (DetectorDef.a F U n : ℂ) * ω.character n *
        (Ideal.absNorm n : ℂ) ^ (-((β : ℂ) + (γ : ℂ) * Complex.I)) *
        (Real.exp (-(Ideal.absNorm n : ℝ) / U ^ DetectorDef.r) : ℂ)
    else 0

theorem detector_shift :
    ∃ A_F : ℝ, 0 ≤ A_F ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ u : D.Row, u.toFrequency.u ≠ 1 → ∀ U : ℝ, 2 ≤ U → U ≤ D.q u → D.q u < 2 * U →
        ∀ β γ : ℝ, DetectorDef.σ₀ ≤ β → β ≤ 1 →
          DetectorDef.IsLZero (D.omega u) ((β : ℂ) + (γ : ℂ) * Complex.I) →
          ‖smoothedSum F U β γ (D.omega u)‖ ≤
            C * U ^ (-(3 / 1250 : ℝ) + ε) * (2 + |γ|) ^ A_F := by
  obtain ⟨A, hA, hshift⟩ := GammaShiftNorm.gamma_shift_norm D
  refine ⟨A, hA, fun ε hε => ?_⟩
  obtain ⟨C, hC, hbound⟩ := hshift ε hε
  refine ⟨C, hC, ?_⟩
  intro u hu U hU hUq hUq2 β γ hβ hβ1 hz0
  have hz1 := hz0
  have hnp : ¬ (D.omega u).character.IsPrincipal :=
    (RowNonprincipal.inducers_nonprincipal D u hu).2
  have hσ : DetectorDef.σ₀ = (22 / 25 : ℝ) := rfl
  have hβ22 : (22 / 25 : ℝ) ≤ β := by
    have h := hβ
    rw [hσ] at h
    exact h
  have hU0 : (0 : ℝ) < U := by linarith
  have hU1 : (1 : ℝ) ≤ U := by linarith

  obtain ⟨G, hGdiff, hGL⟩ := RowHeckeBridge.hecke_exists_entire D.recipe.A (D.omega u) hnp
  have hGs : ∀ z : ℂ, 1 < z.re →
      G z = Detector.idealLSeries F (D.omega u).character z := by
    intro z hz
    rw [hGL z (by linarith), RowHeckeBridge.hecke_eq_idealLSeries D.recipe.A (D.omega u) hnp z hz]
  obtain ⟨hre, g, hgan, hgs, hg0⟩ := hz0
  have hre' : 0 < ((β : ℂ) + (γ : ℂ) * Complex.I).re := by
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im]
    linarith
  have hGz : G ((β : ℂ) + (γ : ℂ) * Complex.I) = 0 := by
    rw [hGL _ hre', ← RowHeckeBridge.eq_hecke_of_analyticOn D.recipe.A (D.omega u) hnp hgan
      hgs _ hre', hg0]

  have hzc := GammaZeroContour.gamma_zero_contour D u hnp U hU hUq hUq2 G hGdiff hGs β γ hβ hβ1
    hz1 2 (by norm_num) (by norm_num)
  have hbnd := hbound u hu U hU hUq hUq2 G hGdiff hGs β γ hβ hβ1

  obtain ⟨_, _, hid⟩ := DetectorMellin.detector_mellin_identity F U hU (D.omega u) hnp β
    ⟨hβ, hβ1⟩ γ 2 (by norm_num)
  have hS : smoothedSum F U β γ (D.omega u) =
      (2 * (Real.pi : ℂ))⁻¹ * ∫ t : ℝ, DetectorMellin.mellinIntegrand F U (D.omega u) β γ
        (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) := hid

  have hcp : ∀ v : ℂ, (U : ℂ) ^ ((DetectorDef.r : ℂ) * v) =
      (((U ^ DetectorDef.r : ℝ)) : ℂ) ^ v := by
    intro v
    rw [Complex.ofReal_cpow hU0.le, ← Complex.cpow_mul]
    all_goals
      rw [← Complex.ofReal_log hU0.le, ← Complex.ofReal_mul, Complex.ofReal_im]
      linarith [Real.pi_pos]
  have hpt : ∀ v : ℂ, 1 < ((β : ℂ) + (γ : ℂ) * Complex.I + v).re →
      DetectorMellin.mellinIntegrand F U (D.omega u) β γ v =
        Complex.Gamma v * (G ((β : ℂ) + (γ : ℂ) * Complex.I + v) *
          DetectorDef.D F U (D.omega u).character ((β : ℂ) + (γ : ℂ) * Complex.I + v)) *
          (((U ^ DetectorDef.r : ℝ)) : ℂ) ^ v := by
    intro v hv
    unfold DetectorMellin.mellinIntegrand
    rw [hGs _ hv, hcp v]
    ring
  have hint_eq : (∫ t : ℝ, DetectorMellin.mellinIntegrand F U (D.omega u) β γ
        (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) =
      ∫ t : ℝ, Complex.Gamma (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
        (G ((β : ℂ) + (γ : ℂ) * Complex.I + (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) *
          DetectorDef.D F U (D.omega u).character
            ((β : ℂ) + (γ : ℂ) * Complex.I + (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) *
        (((U ^ DetectorDef.r : ℝ)) : ℂ) ^ (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
    congr 1
    funext t
    apply hpt
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, Complex.mul_im]
    linarith

  have hE : DetectorDef.qExp * (1 - DetectorDef.c) + (1 - DetectorDef.c) / 2 +
      DetectorDef.r * (DetectorDef.c - β) ≤ -(3 / 1250 : ℝ) := by
    simp only [DetectorDef.qExp, DetectorDef.c, DetectorDef.r]
    linarith
  have hpow : U ^ (DetectorDef.qExp * (1 - DetectorDef.c) + (1 - DetectorDef.c) / 2 +
      DetectorDef.r * (DetectorDef.c - β) + ε) ≤ U ^ (-(3 / 1250 : ℝ) + ε) :=
    Real.rpow_le_rpow_of_exponent_le hU1 (by linarith)
  have hm : ‖∫ t : ℝ, DetectorMellin.mellinIntegrand F U (D.omega u) β γ
        (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      C * U ^ (-(3 / 1250 : ℝ) + ε) * (2 + |γ|) ^ A := by
    rw [hint_eq.trans hzc.2.2]
    exact (hbnd.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow hC.le) (by positivity)))
  have hπ : (1 : ℝ) ≤ ‖(2 * (Real.pi : ℂ))‖ := by
    rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    nlinarith [Real.pi_gt_three]
  have hinv : ‖(2 * (Real.pi : ℂ))⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ hπ
  rw [hS, norm_mul]
  calc ‖(2 * (Real.pi : ℂ))⁻¹‖ * ‖∫ t : ℝ, DetectorMellin.mellinIntegrand F U (D.omega u) β γ
        (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖
      ≤ 1 * ‖∫ t : ℝ, DetectorMellin.mellinIntegrand F U (D.omega u) β γ
        (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ :=
        mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
    _ ≤ _ := by rw [one_mul]; exact hm

end

end DedekindZetaZeroFree.Quantitative.DetectorShift

end

-- Begin source: DedekindZetaZeroFree.ZeroDetection.Smoothing.Poisson.Height
section






namespace DedekindZetaZeroFree.Quantitative.DetectorHeight

noncomputable section

open DedekindZetaZeroFree NumberField DedekindZetaZeroFree.Quantitative.DetectorDef
open scoped Classical
open Filter Topology

variable {F : Type} [Field F] [NumberField F]

def smoothedSum (F : Type) [Field F] [NumberField F] (U : ℝ) {m : Ideal (𝓞 F)}
    (ω : RayClassCharacter F m) (β γ : ℝ) : ℂ :=
  ∑' n : Ideal (𝓞 F),
    ((DetectorDef.a F U n : ℝ) : ℂ) * ω n *
      (Ideal.absNorm n : ℂ) ^ (-((β : ℂ) + (γ : ℂ) * Complex.I)) *
      ((Real.exp (-(Ideal.absNorm n : ℝ) / U ^ DetectorDef.r) : ℝ) : ℂ)

variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

def ConvexityExponent (A_F : ℝ) : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ u : D.Row, u.toFrequency.u ≠ 1 → ∀ U : ℝ, 2 ≤ U → U ≤ D.q u → D.q u < 2 * U →
        ∀ g : ℂ → ℂ, Differentiable ℂ g → (∀ s : ℂ, 1 < s.re → g s = D.Lpsi u s) →
        ∀ t : ℝ,
          ‖g (((3 / 25 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
            C * U ^ ((11 / 25 : ℝ) + ε) * (2 + |t|) ^ A_F) ∧
  (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ u : D.Row, u.toFrequency.u ≠ 1 → ∀ U : ℝ, 2 ≤ U → U ≤ D.q u → D.q u < 2 * U →
        ∀ g : ℂ → ℂ, Differentiable ℂ g →
        (∀ s : ℂ, 1 < s.re → g s = Detector.idealLSeries F (D.omega u).character s) →
        ∀ t : ℝ,
          ‖g (((1 / 100 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
            C * U ^ ((99 / 200 : ℝ) + ε) * (2 + |t|) ^ A_F)

def HeightSpec (A_F ρ : ℝ) : Prop :=
  0 < ρ ∧ ρ < 1 / 10000 ∧ ρ < 1 / (1000 * (A_F + 1)) ∧
  -3 / 1250 + A_F * ρ + 1 / 10000 < 0 ∧
  79 / 125 + ρ + 1 / 16000 + 1 / 10000 < 317 / 500 ∧
  ∀ e : ℝ, 0 < e → ∃ U₀ : ℝ, 2 ≤ U₀ ∧ ∀ U : ℝ, U₀ ≤ U →
    ∀ u ∈ exceptionalSet D ρ U, ∀ s : ℂ, IsLZero (D.omega u) s → σ₀ ≤ s.re → s.re ≤ 1 →
      |s.im| ≤ 4 * U ^ ρ →
      ‖smoothedSum F U (D.omega u).character s.re s.im‖ ≤ e

theorem detector_height_numerics (A_F ρ : ℝ) (hA : 0 ≤ A_F) (hρ : 0 < ρ)
    (h1 : ρ < 1 / 10000) (h2 : ρ < 1 / (1000 * (A_F + 1))) :
    -3 / 1250 + A_F * ρ + 1 / 10000 < 0 ∧
      79 / 125 + ρ + 1 / 16000 + 1 / 10000 < 317 /500 := by
  have h2' : ρ * (1000 * (A_F + 1)) < 1 := (lt_div_iff₀ (by linarith)).mp h2
  have hAρ : A_F * ρ < 1 / 1000 := by nlinarith
  constructor
  · linarith
  · linarith

private theorem smoothedSum_eq_shift (U β γ : ℝ)
    (ω : Detector.PrimitiveFrequencyCharacter F) :
    smoothedSum F U ω.character β γ = DetectorShift.smoothedSum F U β γ ω := by
  unfold smoothedSum DetectorShift.smoothedSum
  refine tsum_congr fun n => ?_
  by_cases hn : n = ⊥
  · subst hn
    have h0 : ω.character ⊥ = 0 := (ω.character.eq_zero_iff' ⊥).mpr (Or.inl rfl)
    simp [h0]
  · simp [hn]

private theorem height_of_bound (A_F A' : ℝ) (hA : 0 ≤ A_F) (hA' : 0 ≤ A')
    (hsh : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ u : D.Row, u.toFrequency.u ≠ 1 → ∀ U : ℝ, 2 ≤ U → U ≤ D.q u → D.q u < 2 * U →
        ∀ β γ : ℝ, σ₀ ≤ β → β ≤ 1 →
          IsLZero (D.omega u) ((β : ℂ) + (γ : ℂ) * Complex.I) →
          ‖DetectorShift.smoothedSum F U β γ (D.omega u)‖ ≤
            C * U ^ (-(3 / 1250 : ℝ) + ε) * (2 + |γ|) ^ A') :
    ∃ ρ : ℝ, HeightSpec D A_F ρ := by
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = 1 / (10000 * (A_F + A' + 2)) := ⟨_, rfl⟩
  have hK : 0 < A_F + A' + 2 := by linarith
  have hρpos : 0 < ρ := by
    rw [hρdef]; exact div_pos one_pos (by linarith)
  have hρ1 : ρ < 1 / 10000 := by
    rw [hρdef, div_lt_div_iff₀ (by linarith) (by norm_num)]; nlinarith
  have hρ2 : ρ < 1 / (1000 * (A_F + 1)) := by
    rw [hρdef, div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have hρ3 : ρ < 1 / (1000 * (A' + 1)) := by
    rw [hρdef, div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have h3 : ρ * (1000 * (A' + 1)) < 1 := (lt_div_iff₀ (by linarith)).mp hρ3
  have hA'ρ : ρ * A' < 1 / 1000 := by nlinarith
  obtain ⟨n1, n2⟩ := detector_height_numerics A_F ρ hA hρpos hρ1 hρ2
  obtain ⟨C, hC, hbound⟩ := hsh (1 / 10000) (by norm_num)
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = 3 / 1250 - 1 / 10000 - ρ * A' := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδdef]; linarith
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = C * (6 : ℝ) ^ A' := ⟨_, rfl⟩
  have htend : Tendsto (fun U : ℝ => M * U ^ (-δ)) atTop (𝓝 0) := by
    have := (tendsto_rpow_neg_atTop hδ).const_mul M
    rw [mul_zero] at this
    exact this
  refine ⟨ρ, ?_⟩
  unfold HeightSpec
  refine ⟨hρpos, hρ1, hρ2, n1, n2, ?_⟩
  intro e he
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds he))
  refine ⟨max 2 N, le_max_left _ _, fun U hU u hu s hs0 hs1 hs2 hsim => ?_⟩
  have hU2 : 2 ≤ U := le_trans (le_max_left _ _) hU
  have hUN : N ≤ U := le_trans (le_max_right _ _) hU
  have hUpos : 0 < U := by linarith
  have hU1 : 1 ≤ U ^ ρ := Real.one_le_rpow (by linarith) hρpos.le
  obtain ⟨huu, hq1, hq2, -⟩ := hu
  have hL : IsLZero (D.omega u) ((s.re : ℂ) + (s.im : ℂ) * Complex.I) := by
    rw [Complex.re_add_im]; exact hs0
  have hb := hbound u huu U hU2 hq1 hq2 s.re s.im hs1 hs2 hL
  rw [smoothedSum_eq_shift]
  have hle : 2 + |s.im| ≤ 6 * U ^ ρ := by linarith
  have hpos : 0 ≤ 2 + |s.im| := by positivity
  have hmono : (2 + |s.im|) ^ A' ≤ (6 * U ^ ρ) ^ A' :=
    Real.rpow_le_rpow hpos hle hA'
  have hC0 : 0 ≤ C * U ^ (-(3 / 1250 : ℝ) + 1 / 10000) :=
    mul_nonneg hC.le (Real.rpow_nonneg hUpos.le _)
  have hEq : C * U ^ (-(3 / 1250 : ℝ) + 1 / 10000) * (6 * U ^ ρ) ^ A' = M * U ^ (-δ) := by
    have hm : (6 * U ^ ρ) ^ A' = (6 : ℝ) ^ A' * U ^ (ρ * A') := by
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hUpos.le _), ← Real.rpow_mul hUpos.le]
    have hp : U ^ (-(3 / 1250 : ℝ) + 1 / 10000) * U ^ (ρ * A') = U ^ (-δ) := by
      rw [← Real.rpow_add hUpos]; congr 1; rw [hδdef]; ring
    rw [hm, hMdef, ← hp]; ring
  calc ‖DetectorShift.smoothedSum F U s.re s.im (D.omega u)‖
      ≤ C * U ^ (-(3 / 1250 : ℝ) + 1 / 10000) * (2 + |s.im|) ^ A' := hb
    _ ≤ C * U ^ (-(3 / 1250 : ℝ) + 1 / 10000) * (6 * U ^ ρ) ^ A' :=
        mul_le_mul_of_nonneg_left hmono hC0
    _ = M * U ^ (-δ) := hEq
    _ ≤ e := (hN U hUN).le

theorem detector_height (A_F : ℝ) (hA : 0 ≤ A_F) (hconv : ConvexityExponent D A_F) :
    ∃ ρ : ℝ, HeightSpec D A_F ρ := by
  have hex := DetectorShift.detector_shift (D := D)
  obtain ⟨A', hA', hsh⟩ := hex
  exact height_of_bound D A_F A' hA hA' hsh

theorem detector_height_exists :
    ∃ A_F ρ : ℝ, 0 ≤ A_F ∧ ConvexityExponent D A_F ∧ HeightSpec D A_F ρ := by
  have hex := DedekindZetaZeroFree.Quantitative.Convex.convexity (D := D)
  obtain ⟨A_F, hA0, hconv⟩ := hex
  have hCE : ConvexityExponent D A_F := by
    unfold ConvexityExponent
    constructor
    · intro ε hε
      obtain ⟨C, hC, h1, -⟩ := hconv ε hε (3 / 25 : ℝ) (by norm_num)
      refine ⟨C, hC, fun u hu U hU2 hUq hUq2 g hg hgs t => ?_⟩
      have key := h1 u hu U hU2 hUq hUq2 g hg hgs (3 / 25 : ℝ) t le_rfl (by norm_num)
      have e : U ^ ((11 / 25 : ℝ) + ε) = U ^ ((1 - 3 / 25 : ℝ) / 2 + ε) := by norm_num
      rw [e]
      exact key
    · intro ε hε
      obtain ⟨C, hC, -, h2⟩ := hconv ε hε (1 / 100 : ℝ) (by norm_num)
      refine ⟨C, hC, fun u hu U hU2 hUq hUq2 g hg hgs t => ?_⟩
      have key := h2 u hu U hU2 hUq hUq2 g hg hgs (1 / 100 : ℝ) t (by norm_num) (by norm_num)
      have e : U ^ ((99 / 200 : ℝ) + ε) = U ^ ((1 - 1 / 100 : ℝ) / 2 + ε) := by norm_num
      rw [e]
      exact key
  obtain ⟨ρ, hρ⟩ := detector_height D A_F hA0 hCE
  exact ⟨A_F, ρ, hA0, hCE, hρ⟩

end

end DedekindZetaZeroFree.Quantitative.DetectorHeight

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.PoissonRows.Reciprocals.LogarithmicDisks
section







namespace DedekindZetaZeroFree.Quantitative.ReciprocalLogDisk

noncomputable section

open DedekindZetaZeroFree NumberField DedekindZetaZeroFree.Quantitative.DetectorDef DedekindZetaZeroFree.Quantitative.DetectorHeight
open DedekindZetaZeroFree.Quantitative.ReciprocalLogDiskAux
open scoped Classical

variable {F : Type} [Field F] [NumberField F]

def R₀ : ℝ := 111995 / 100000

def r₂ : ℝ := 1119925 / 1000000

def r₀ : ℝ := 999 / 1000

def eulerLog (ω : Detector.PrimitiveFrequencyCharacter F) (s : ℂ) : ℂ :=
  ∑' P : {P : Ideal (𝓞 F) // P.IsPrime ∧ P ≠ ⊥},
    ∑' k : ℕ, ω.character (P.1 ^ (k + 1)) /
      (((k : ℂ) + 1) * (Ideal.absNorm P.1 : ℂ) ^ (((k : ℂ) + 1) * s))

theorem disk_subset_zero_free_region (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ U₀ : ℝ, 2 ≤ U₀ ∧ ∀ U : ℝ, U₀ ≤ U → ∀ t : ℝ, |t| ≤ 2 * U ^ ρ →
      Metric.ball ((2 : ℂ) + (t : ℂ) * Complex.I) R₀ ⊆
        {s : ℂ | σ₀ < s.re ∧ |s.im| < 4 * U ^ ρ} := by
  refine ⟨2, le_refl _, fun U hU t ht s hs => ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hs
  have hre : |(s - ((2 : ℂ) + (t : ℂ) * Complex.I)).re| < R₀ :=
    lt_of_le_of_lt (Complex.abs_re_le_norm _) hs
  have him : |(s - ((2 : ℂ) + (t : ℂ) * Complex.I)).im| < R₀ :=
    lt_of_le_of_lt (Complex.abs_im_le_norm _) hs
  have e1 : (s - ((2 : ℂ) + (t : ℂ) * Complex.I)).re = s.re - 2 := by simp
  have e2 : (s - ((2 : ℂ) + (t : ℂ) * Complex.I)).im = s.im - t := by simp
  rw [e1] at hre
  rw [e2] at him
  have hR : R₀ = 111995 / 100000 := rfl
  rw [hR] at hre him
  have hU1 : (1 : ℝ) ≤ U ^ ρ := Real.one_le_rpow (by linarith) hρ.le
  obtain ⟨h1, h2⟩ := abs_lt.mp hre
  obtain ⟨h3, h4⟩ := abs_lt.mp him
  obtain ⟨h5, h6⟩ := abs_le.mp ht
  refine ⟨?_, ?_⟩
  · unfold σ₀
    linarith
  · rw [abs_lt]
    constructor <;> linarith

variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

theorem reciprocal_log_disk (A_F ρ : ℝ) (hA : 0 ≤ A_F) (hconv : ConvexityExponent D A_F)
    (hρ : HeightSpec D A_F ρ) :
    ∃ C : ℝ, 0 < C ∧ ∃ U₀ : ℝ, 2 ≤ U₀ ∧ ∀ U : ℝ, U₀ ≤ U →
      ∀ u : D.Row, u.u ≠ 1 → U ≤ D.q u → D.q u < 2 * U → u ∉ exceptionalSet D ρ U →
      ∀ g : ℂ → ℂ, Differentiable ℂ g →
        (∀ s : ℂ, 1 < s.re → g s = Detector.idealLSeries F (D.omega u).character s) →
      ∀ t : ℝ, |t| ≤ 2 * U ^ ρ →
        Metric.ball ((2 : ℂ) + (t : ℂ) * Complex.I) R₀ ⊆
          {s : ℂ | σ₀ < s.re ∧ |s.im| < 4 * U ^ ρ} ∧
        ∃ ℓ : ℂ → ℂ,
          AnalyticOnNhd ℂ ℓ (Metric.ball ((2 : ℂ) + (t : ℂ) * Complex.I) R₀) ∧
          (∀ s ∈ Metric.ball ((2 : ℂ) + (t : ℂ) * Complex.I) R₀, g s = Complex.exp (ℓ s)) ∧
          ℓ ((2 : ℂ) + (t : ℂ) * Complex.I) =
            eulerLog (D.omega u) ((2 : ℂ) + (t : ℂ) * Complex.I) ∧
          (∀ s ∈ Metric.closedBall ((2 : ℂ) + (t : ℂ) * Complex.I) r₂,
            ‖ℓ s‖ ≤ C * Real.log U) ∧
          (∀ s ∈ Metric.closedBall ((2 : ℂ) + (t : ℂ) * Complex.I) r₀, ‖ℓ s‖ ≤ C) := by
  obtain ⟨E, hE, hEf⟩ := euler_log_facts F
  obtain ⟨C₁, K, hC₁, hK, hconv'⟩ := convexity_upper_bound D ρ hρ.1
  obtain ⟨U₀, hU₀2, hdisk⟩ := disk_subset_zero_free_region ρ hρ.1
  have hR₀ : R₀ = 111995 / 100000 := rfl
  have hr₂ : r₂ = 1119925 / 1000000 := rfl
  have hr₀ : r₀ = 999 / 1000 := rfl
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set lc : ℝ := |Real.log C₁| with hlc
  set a : ℝ := 2 * r₂ / (R₀ - r₂) with ha
  set b : ℝ := (R₀ + r₂) / (R₀ - r₂) with hb
  have ha0 : 0 ≤ a := by rw [ha, hR₀, hr₂]; norm_num
  have hb0 : 0 ≤ b := by rw [hb, hR₀, hr₂]; norm_num
  set c1 : ℝ := 1 / Real.log 2 with hc1
  have hc10 : 0 ≤ c1 := by rw [hc1]; positivity
  refine ⟨a * (lc * c1 + K) + b * E * c1 + E, by positivity, U₀, hU₀2, fun U hU u hu1 hUq hUq2 hu g hg hgL t ht => ?_⟩
  have hU2 : 2 ≤ U := le_trans hU₀2 hU
  have hUpos : 0 < U := by linarith
  have hsub := hdisk U hU t ht
  refine ⟨hsub, ?_⟩
  set c : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I with hcdef
  have hcre : c.re = 2 := by simp [hcdef]
  have hre : ∀ s : ℂ, ‖s - c‖ ≤ 1 → |s.re - 2| ≤ ‖s - c‖ := by
    intro s _
    have h1 : (s - c).re = s.re - 2 := by simp [hcdef]
    rw [← h1]
    exact Complex.abs_re_le_norm _
  have hre' : ∀ s : ℂ, ‖s - c‖ ≤ ‖s - c‖ → |s.re - 2| ≤ ‖s - c‖ := by
    intro s _
    have h1 : (s - c).re = s.re - 2 := by simp [hcdef]
    rw [← h1]
    exact Complex.abs_re_le_norm _
  have hgan : AnalyticOnNhd ℂ g (Metric.ball c R₀) := fun z _ => hg.analyticAt z

  have hnz : ∀ s ∈ Metric.ball c R₀, g s ≠ 0 := by
    intro s hs h0
    have hs' := hsub hs
    have hs0 : 0 < s.re := by
      have := hs'.1
      unfold σ₀ at this
      linarith
    have hlz : IsLZero (D.omega u) s :=
      ⟨hs0, g, fun z _ => hg.analyticAt z, hgL, h0⟩
    exact hu (mem_exceptionalSet_of_zero D ρ U u hu1 hUq hUq2 s hlz hs'.1.le hs'.2.le)
  obtain ⟨hEan, hEexp, hEbd⟩ := hEf (D.omega u)
  have hc1' : 1 < c.re := by rw [hcre]; norm_num
  have hcexp : Complex.exp (eulerLog (D.omega u) c) = g c := by
    rw [hgL c hc1']
    exact hEexp c hc1'
  obtain ⟨ℓ, hℓan, hℓexp, hℓc⟩ :=
    exists_analytic_log_ball hgan hnz hcexp (by rw [hR₀]; norm_num)
  have hEc : ‖eulerLog (D.omega u) c‖ ≤ E := by
    apply hEbd
    rw [hcre]; norm_num
  refine ⟨ℓ, hℓan, hℓexp, hℓc, ?_, ?_⟩
  ·
    have hlogU : Real.log 2 ≤ Real.log U := Real.log_le_log (by norm_num) hU2
    have hM : ∀ s ∈ Metric.ball c R₀, (ℓ s).re ≤ lc + K * Real.log U := by
      intro s hs
      have hs' := hsub hs
      have hsn : ‖s - c‖ < R₀ := by
        rw [← dist_eq_norm]; exact Metric.mem_ball.mp hs
      have h1 := hre' s le_rfl
      have hsre := abs_lt.mp (lt_of_le_of_lt h1 hsn)
      have hUρ : (1 : ℝ) ≤ U ^ ρ := Real.one_le_rpow (by linarith) hρ.1.le
      have hb := hconv' u hu1 U hU2 hUq hUq2 g hg hgL s
        (by rw [hR₀] at hsre; linarith [hsre.1]) (by rw [hR₀] at hsre; linarith [hsre.2])
        (by linarith [hs'.2])
      have hnorm : ‖g s‖ = Real.exp (ℓ s).re := by
        rw [hℓexp s hs, Complex.norm_exp]
      have hpos : 0 < C₁ * U ^ K := by positivity
      have hle : (ℓ s).re ≤ Real.log (C₁ * U ^ K) := by
        rw [Real.le_log_iff_exp_le hpos, ← hnorm]; exact hb
      rw [Real.log_mul hC₁.ne' (by positivity), Real.log_rpow hUpos] at hle
      have : Real.log C₁ ≤ lc := le_abs_self _
      linarith
    have hM0 : 0 ≤ lc + K * Real.log U := by
      have : 0 ≤ Real.log U := le_trans hlog2.le hlogU
      positivity
    have hBC := borel_caratheodory (c := c) (r := r₂) (R := R₀) (by rw [hr₂]; norm_num)
      (by rw [hr₂, hR₀]; norm_num) hM0 hℓan hM
    intro s hs
    refine le_trans (hBC s hs) ?_
    rw [hℓc]
    have hL1 : 1 ≤ c1 * Real.log U := by
      rw [hc1, one_div, inv_mul_eq_div, le_div_iff₀ hlog2]; linarith
    have h1 : a * lc * 1 ≤ a * lc * (c1 * Real.log U) :=
      mul_le_mul_of_nonneg_left hL1 (by positivity)
    have h2 : b * E * 1 ≤ b * E * (c1 * Real.log U) :=
      mul_le_mul_of_nonneg_left hL1 (by positivity)
    have h3 : 0 ≤ E * Real.log U := by
      have : 0 ≤ Real.log U := le_trans hlog2.le hlogU
      positivity
    have h4 : b * ‖eulerLog (D.omega u) c‖ ≤ b * E := mul_le_mul_of_nonneg_left hEc hb0
    nlinarith
  ·
    have hsub1 : Metric.ball c 1 ⊆ Metric.ball c R₀ :=
      Metric.ball_subset_ball (by rw [hR₀]; norm_num)
    have hEan' : AnalyticOnNhd ℂ (eulerLog (D.omega u)) (Metric.ball c 1) := by
      refine AnalyticOnNhd.mono hEan ?_
      intro s hs
      have hsn : ‖s - c‖ < 1 := by rw [← dist_eq_norm]; exact Metric.mem_ball.mp hs
      have h1 := hre' s le_rfl
      have := abs_lt.mp (lt_of_le_of_lt h1 hsn)
      show 1 < s.re
      linarith [this.1]
    have huniq := analytic_log_unique_ball (c := c) (R := 1) (ℓ₁ := ℓ)
      (ℓ₂ := eulerLog (D.omega u)) one_pos (hℓan.mono hsub1) hEan'
      (fun s hs => by
        have hs1 : 1 < s.re := by
          have hsn : ‖s - c‖ < 1 := by rw [← dist_eq_norm]; exact Metric.mem_ball.mp hs
          have h1 := hre' s le_rfl
          have := abs_lt.mp (lt_of_le_of_lt h1 hsn)
          linarith [this.1]
        rw [← hℓexp s (hsub1 hs), hgL s hs1]
        exact (hEexp s hs1).symm) hℓc
    intro s hs
    have hs1 : s ∈ Metric.ball c 1 :=
      Metric.closedBall_subset_ball (by rw [hr₀]; norm_num) hs
    rw [huniq s hs1]
    have hpos : 0 ≤ a * (lc * c1 + K) + b * E * c1 := by positivity
    refine le_trans (hEbd s ?_) (by linarith)
    have hsn : ‖s - c‖ ≤ r₀ := by rw [← dist_eq_norm]; exact Metric.mem_closedBall.mp hs
    have h1 := hre' s le_rfl
    have := abs_le.mp (le_trans h1 hsn)
    rw [hr₀] at this
    linarith [this.1]

end

end DedekindZetaZeroFree.Quantitative.ReciprocalLogDisk

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.PoissonRows.Reciprocals.SubpowerBounds
section








namespace DedekindZetaZeroFree.Quantitative.ReciprocalPrimitive

noncomputable section

open DedekindZetaZeroFree NumberField DedekindZetaZeroFree.Quantitative.DetectorDef DedekindZetaZeroFree.Quantitative.DetectorHeight

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

theorem reciprocal_primitive (A_F ρ : ℝ) (hA : 0 ≤ A_F) (hconv : ConvexityExponent D A_F)
    (hρ : HeightSpec D A_F ρ) (ε : ℝ) (hε : 0 < ε) :
    ∃ Cε : ℝ, 0 < Cε ∧ ∃ Uε : ℝ, 2 ≤ Uε ∧ ∀ U : ℝ, Uε ≤ U →
      ∀ u : D.Row, u.u ≠ 1 → U ≤ D.q u → D.q u < 2 * U → u ∉ exceptionalSet D ρ U →
      ∀ g : ℂ → ℂ, Differentiable ℂ g →
        (∀ s : ℂ, 1 < s.re → g s = Detector.idealLSeries F (D.omega u).character s) →
      ∀ s : ℂ, (8801 / 10000 : ℝ) ≤ s.re → |s.im| ≤ 2 * U ^ ρ →
        g s ≠ 0 ∧ ‖(g s)⁻¹‖ ≤ Cε * U ^ ε := by
  classical
  obtain ⟨C₁, hC₁, U₁, hU₁, hdisk⟩ :=
    ReciprocalLogDisk.reciprocal_log_disk D A_F ρ hA hconv hρ
  obtain ⟨C₂, hC₂, heul⟩ := ReciprocalPrimitiveAux.euler_inverse_bound F
  have hr0pos : (0 : ℝ) < ReciprocalLogDisk.r₀ := by norm_num [ReciprocalLogDisk.r₀]
  have hr02 : ReciprocalLogDisk.r₀ < ReciprocalLogDisk.r₂ := by
    norm_num [ReciprocalLogDisk.r₀, ReciprocalLogDisk.r₂]
  have hr1r2 : (11199 / 10000 : ℝ) < ReciprocalLogDisk.r₂ := by
    norm_num [ReciprocalLogDisk.r₂]
  have hr0r1 : ReciprocalLogDisk.r₀ < (11199 / 10000 : ℝ) := by
    norm_num [ReciprocalLogDisk.r₀]
  have hr2R : ReciprocalLogDisk.r₂ < ReciprocalLogDisk.R₀ := by
    norm_num [ReciprocalLogDisk.r₂, ReciprocalLogDisk.R₀]
  have hsub : 0 < Real.log ReciprocalLogDisk.r₂ - Real.log ReciprocalLogDisk.r₀ := by
    have := Real.log_lt_log hr0pos hr02
    linarith
  have hθ0 : 0 ≤ (Real.log (11199 / 10000 : ℝ) - Real.log ReciprocalLogDisk.r₀) /
      (Real.log ReciprocalLogDisk.r₂ - Real.log ReciprocalLogDisk.r₀) := by
    apply div_nonneg _ hsub.le
    have := Real.log_lt_log hr0pos hr0r1
    linarith
  have hθ1 : (Real.log (11199 / 10000 : ℝ) - Real.log ReciprocalLogDisk.r₀) /
      (Real.log ReciprocalLogDisk.r₂ - Real.log ReciprocalLogDisk.r₀) < 1 := by
    rw [div_lt_one hsub]
    have := Real.log_lt_log (by norm_num : (0 : ℝ) < 11199 / 10000) hr1r2
    linarith
  obtain ⟨K, hK0, hK⟩ := ThreeCircles.absorb C₁ _ ε hC₁ hθ0 hθ1 hε
  refine ⟨max C₂ (Real.exp K), lt_max_of_lt_left hC₂, max U₁ 3,
    le_trans hU₁ (le_max_left _ _), ?_⟩
  intro U hU u hu1 hq1 hq2 hex g hg hgL s hs hs_im
  have hU3 : 3 ≤ U := (le_max_right _ _).trans hU
  have hU1' : U₁ ≤ U := (le_max_left _ _).trans hU
  have hUpos : 0 < U := by linarith
  have hUε : 1 ≤ U ^ ε := Real.one_le_rpow (by linarith) hε.le
  have hCmax : 0 ≤ max C₂ (Real.exp K) := le_trans hC₂.le (le_max_left _ _)
  by_cases hσ : (31 / 10 : ℝ) ≤ s.re
  · obtain ⟨h1, h2⟩ := heul (D.omega u) g hg hgL s hσ
    refine ⟨h1, h2.trans ?_⟩
    calc C₂ ≤ max C₂ (Real.exp K) * 1 := by rw [mul_one]; exact le_max_left _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hUε hCmax
  · push_neg at hσ
    obtain ⟨_, ℓ, hℓan, hexp, _, hbig, hsmall⟩ :=
      hdisk U hU1' u hu1 hq1 hq2 hex g hg hgL s.im hs_im
    have hlog1 : 1 ≤ Real.log U := by
      rw [Real.le_log_iff_exp_le hUpos]
      have := Real.exp_one_lt_d9
      norm_num at this
      linarith
    have hsc' : s - ((2 : ℂ) + (s.im : ℂ) * Complex.I) = ((s.re - 2 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp
    have hsc : s = ((2 : ℂ) + (s.im : ℂ) * Complex.I) + ((s.re - 2 : ℝ) : ℂ) := by
      rw [← hsc']; ring
    have hwle : |s.re - 2| ≤ 11199 / 10000 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hdist : dist s ((2 : ℂ) + (s.im : ℂ) * Complex.I) = |s.re - 2| := by
      rw [dist_eq_norm, hsc', Complex.norm_real, Real.norm_eq_abs]
    have hsball : s ∈ Metric.ball ((2 : ℂ) + (s.im : ℂ) * Complex.I) ReciprocalLogDisk.R₀ := by
      rw [Metric.mem_ball, hdist]
      have : (11199 / 10000 : ℝ) < ReciprocalLogDisk.R₀ := by
        norm_num [ReciprocalLogDisk.R₀]
      linarith
    have hℓs : ‖ℓ s‖ ≤ C₁ * (Real.log U) ^ ((Real.log (11199 / 10000 : ℝ) -
        Real.log ReciprocalLogDisk.r₀) /
      (Real.log ReciprocalLogDisk.r₂ - Real.log ReciprocalLogDisk.r₀)) := by
      by_cases hcase : |s.re - 2| ≤ ReciprocalLogDisk.r₀
      · have h1 := hsmall s (by rw [Metric.mem_closedBall, hdist]; exact hcase)
        refine h1.trans ?_
        have h2 := Real.one_le_rpow hlog1 hθ0
        nlinarith
      · have h := ThreeCircles.three_circles ℓ ((2 : ℂ) + (s.im : ℂ) * Complex.I)
          ReciprocalLogDisk.R₀ ReciprocalLogDisk.r₀ (11199 / 10000 : ℝ) ReciprocalLogDisk.r₂
          hr0pos hr02 hr1r2.le hr2R hℓan.differentiableOn C₁ (Real.log U) hC₁ hlog1
          hsmall hbig (s.re - 2) (not_le.mp hcase) hwle
        rw [← hsc] at h
        exact h
    have hgs : g s = Complex.exp (ℓ s) := hexp s hsball
    refine ⟨by rw [hgs]; exact Complex.exp_ne_zero _, ?_⟩
    rw [hgs, ← Complex.exp_neg, Complex.norm_exp, Complex.neg_re]
    calc Real.exp (-(ℓ s).re)
        ≤ Real.exp (C₁ * (Real.log U) ^ ((Real.log (11199 / 10000 : ℝ) -
        Real.log ReciprocalLogDisk.r₀) /
      (Real.log ReciprocalLogDisk.r₂ - Real.log ReciprocalLogDisk.r₀))) := by
          apply Real.exp_le_exp.mpr
          have h1 := Complex.abs_re_le_norm (ℓ s)
          have h2 := neg_le_abs ((ℓ s).re)
          linarith
      _ ≤ Real.exp (ε * Real.log U + K) := Real.exp_le_exp.mpr (hK _ hlog1)
      _ = Real.exp K * U ^ ε := by
          rw [Real.rpow_def_of_pos hUpos, ← Real.exp_add]
          congr 1
          ring
      _ ≤ max C₂ (Real.exp K) * U ^ ε :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end

end DedekindZetaZeroFree.Quantitative.ReciprocalPrimitive

end

-- Begin source: DedekindZetaZeroFree.ZeroDetection.Conductors.Poisson.AllowedRowSieve
section






set_option synthInstance.maxHeartbeats 160000

namespace DedekindZetaZeroFree.Quantitative.ActualConductorSieve

noncomputable section

open DedekindZetaZeroFree NumberField
open scoped Classical

section Copied

open DedekindZetaZeroFree DedekindZetaZeroFree.Detector IsDedekindDomain
open scoped BigOperators

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in

private theorem primitive_sieve_finset_transfer_of_property
    (F : Type) [Field F] [NumberField F]
    (C Ccond N X ε : ℝ)
    (P : PrimitiveFrequencyCharacter F → Prop)
    (hbound : ∀ (n : ℕ) (ω : Fin n → PrimitiveFrequencyCharacter F),
      Pairwise (fun i j => ¬ samePrimitiveFrequencyCharacter F (ω i) (ω j)) →
      (∀ i, (Ideal.absNorm (ω i).conductor : ℝ) ≤ Ccond * X) →
      (∀ i, P (ω i)) →
      ∀ c : NonzeroIdeal F →₀ ℂ,
        (∀ I ∈ c.support, (Ideal.absNorm I.val : ℝ) ≤ N) →
        (∑ i, ‖∑ I ∈ c.support, c I * (ω i).character I.val‖ ^ 2) ≤
          C * (N + X ^ (2 : ℕ)) * (N * X) ^ ε * ∑ I ∈ c.support, ‖c I‖ ^ 2)
    {α : Type} (J : Finset α) (ω : α → PrimitiveFrequencyCharacter F)
    (hdist : ∀ i ∈ J, ∀ j ∈ J, i ≠ j →
      ¬ samePrimitiveFrequencyCharacter F (ω i) (ω j))
    (hcond : ∀ i ∈ J, (Ideal.absNorm (ω i).conductor : ℝ) ≤ Ccond * X)
    (hP : ∀ i ∈ J, P (ω i))
    (B : Finset (Ideal (𝓞 F)))
    (hB : ∀ I ∈ B, I ≠ ⊥ ∧ (Ideal.absNorm I : ℝ) ≤ N)
    (b : Ideal (𝓞 F) → ℂ) :
    (∑ i ∈ J, ‖∑ I ∈ B, b I * (ω i).character I‖ ^ 2) ≤
      C * (N + X ^ (2 : ℕ)) * (N * X) ^ ε * ∑ I ∈ B, ‖b I‖ ^ 2 := by
  classical
  let D : Finset (NonzeroIdeal F) := B.attach.image (fun I => (⟨I.val, (hB I.val I.property).1⟩ : NonzeroIdeal F))
  have hD (I : NonzeroIdeal F) : I ∈ D ↔ I.val ∈ B := by
    simp only [D, Finset.mem_image, Finset.mem_attach, true_and]
    constructor
    · rintro ⟨I, rfl⟩
      exact I.property
    · intro hI
      exact ⟨⟨I.val, hI⟩, Subtype.ext rfl⟩
  let c : NonzeroIdeal F →₀ ℂ := Finsupp.onFinset D
    (fun I => if I ∈ D then b I.val else 0) (by
      intro I hI
      by_contra hn
      simp [hn] at hI)
  have hc : c.support ⊆ D := Finsupp.support_onFinset_subset
  have hcval (I : NonzeroIdeal F) (hI : I ∈ D) : c I = b I.val := by
    simp [c, hI]
  have sumD {M : Type} [AddCommMonoid M] (f : Ideal (𝓞 F) → M) :
      (∑ I ∈ D, f I.val) = ∑ I ∈ B, f I := by
    dsimp only [D]
    rw [Finset.sum_image]
    · exact Finset.sum_attach B f
    · intro I hI K hK h
      exact Subtype.ext (congrArg (fun I : NonzeroIdeal F => I.val) h)
  have sumChar (χ : PrimitiveFrequencyCharacter F) :
      (∑ I ∈ c.support, c I * χ.character I.val) =
        ∑ I ∈ B, b I * χ.character I := by
    calc
      _ = ∑ I ∈ D, c I * χ.character I.val := by
        apply Finset.sum_subset hc
        intro I hI hn
        rw [Finsupp.notMem_support_iff.mp hn, zero_mul]
      _ = ∑ I ∈ D, b I.val * χ.character I.val :=
        Finset.sum_congr rfl (fun I hI => by rw [hcval I hI])
      _ = _ := sumD (fun I => b I * χ.character I)
  have sumEnergy : (∑ I ∈ c.support, ‖c I‖ ^ 2) = ∑ I ∈ B, ‖b I‖ ^ 2 := by
    calc
      _ = ∑ I ∈ D, ‖c I‖ ^ 2 := by
        apply Finset.sum_subset hc
        intro I hI hn
        simp [Finsupp.notMem_support_iff.mp hn]
      _ = ∑ I ∈ D, ‖b I.val‖ ^ 2 :=
        Finset.sum_congr rfl (fun I hI => by rw [hcval I hI])
      _ = _ := sumD (fun I => ‖b I‖ ^ 2)
  let e := (Fintype.equivFin J).symm
  have h := hbound (Fintype.card J) (fun i => ω (e i).val)
    (fun i j hij => hdist _ (e i).property _ (e j).property
      (fun hh => hij (e.injective (Subtype.ext hh))))
    (fun i => hcond _ (e i).property) (fun i => hP _ (e i).property) c
    (fun I hI => (hB I.val ((hD I).mp (hc hI))).2)
  simp only [sumChar, sumEnergy] at h
  rw [e.sum_comp (fun i : J => ‖∑ I ∈ B, b I * (ω i.val).character I‖ ^ 2)] at h
  rw [Finset.sum_coe_sort J (fun i => ‖∑ I ∈ B, b I * (ω i).character I‖ ^ 2)] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in

private theorem frequency_denominator_full_local_tuples
    (F : Type) [Field F] [NumberField F]
    (ζ12 : F) (hζ12 : IsPrimitiveRoot ζ12 12) (ι : F →+* ℂ)
    (S : Set (HeightOneSpectrum (𝓞 F))) (hS : S.Finite)
    (hSix : ∀ v : HeightOneSpectrum (𝓞 F),
      ¬ (Ideal.absNorm v.asIdeal).Coprime 6 → v ∈ S)
    [IsPrincipalIdealRing (S.integer F)]
    (η : PrimitiveFrequencyCharacter F) (hηS : conductorSupportedOn F S η)
    (A : SArithmeticData F) (hAS : (A.Sf : Set (HeightOneSpectrum (𝓞 F))) = S) :
    ∃ L : Set (FixedSResidue.FullLocalCharacters A), L.Finite ∧
      (∀ σ ∈ L, FixedSResidue.HasFiniteOrder A σ) ∧
      ∀ (U : FrequencyRepresentatives F S)
        (K : KummerFrequencyFamily F ζ12 ι S U)
        (T : TwistedFrequencyFamily F ζ12 ι S U K η) (u : U.carrier),
        ∃ σ ∈ L, HasFixedFullSLocalTuple F A (T.denominator u) σ := by
  classical
  obtain ⟨P, Q, hfin, hlocal⟩ :=
    frequency_rows_finite_ramified_local_types F ζ12 hζ12 ι S hS hSix η hηS
  let index : {v // v ∈ A.Sf} → S := fun v => ⟨v.val, hAS ▸ v.property⟩
  let R := Set.univ.pi (fun v : {v // v ∈ A.Sf} => Q (index v))
  have hR : R.Finite := Set.Finite.pi (fun v => (hfin (index v)).2)
  let tuple : ((v : {v // v ∈ A.Sf}) → (v.val.adicCompletion F)ˣ →ₜ* ℂˣ) →
      FixedSResidue.FullLocalCharacters A :=
    fun δ => (fun _ => 1, fun v => (δ v).toMonoidHom)
  let L := (tuple '' R) ∩ {σ | FixedSResidue.HasFiniteOrder A σ}
  refine ⟨L, (hR.image tuple).inter_of_left _, fun σ hσ => hσ.2, ?_⟩
  intro U K T u
  choose δ hδmem hδlocal using fun v : {v // v ∈ A.Sf} =>
    (hlocal U K T u (index v)).2
  have hδR : δ ∈ R := by
    intro v hv
    exact hδmem v
  have hfiniteOrder : FixedSResidue.HasFiniteOrder A (tuple δ) := by
    let χ := T.denominator u
    let hc := primitive12_totallyComplex F ζ12 hζ12
    let k := Nat.card (ClassFieldTheory.RayClassGroup
      (RayClassBridge.narrowIdealModulus F χ.conductor χ.conductor_ne_zero))
    refine ⟨k, RayClassBridge.ideleClassCharacter_exponent_pos F χ.conductor
      χ.conductor_ne_zero, ?_, ?_⟩
    · intro w x
      simp [tuple]
    · intro v x
      have hcan : Conductor.Raw.IsFrequencyLocalComponent F χ v.val
          (Conductor.canonicalFrequencyLocalCharacter F hc χ v.val) :=
        Conductor.LocalTwistSteps.idelic_restriction_is_raw_local_component
          F hc χ v.val _ (by intro x; rfl)
      have heq := Conductor.LocalTwistSteps.raw_local_component_unique
        F χ v.val (δ v) _ (hδlocal v) hcan
      change δ v x ^ k = 1
      rw [heq]
      exact Conductor.canonicalFrequencyLocalCharacter_pow_card F hc χ v.val x
  refine ⟨tuple δ, ⟨⟨δ, hδR, rfl⟩, hfiniteOrder⟩, ?_, ?_⟩
  · intro w
    rfl
  · intro v
    exact ⟨δ v, rfl, hδlocal v⟩

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in

private theorem unrestricted_balanced_section
    (F : Type) [Field F] [NumberField F]
    (A : SArithmeticData F) [IsPrincipalIdealRing A.R] :
    ∃ K_bal : Set A.G, IsCompact K_bal ∧
      Nonempty (A.BalancedIdealSection ⊤ K_bal) := by
  classical
  obtain ⟨K, hK, hcover⟩ := A.exists_compact_balanced_cover
  let K_bal : Set A.G := Subtype.val '' K
  have hcompact : IsCompact K_bal := hK.image continuous_subtype_val
  have hex : ∀ I : A.Exterior, ∃ (r : A.R) (a : Fˣ),
      A.Generates I r ∧ (a : F) = (r : F) ∧
      A.diagonal a / A.radialSection (A.exteriorNorm I) (A.exteriorNorm_pos I) ∈ K_bal := by
    intro I
    let J := A.extendIdeal I
    let r := Submodule.IsPrincipal.generator J
    have hspan : Ideal.span {r} = J := Submodule.IsPrincipal.span_singleton_generator J
    have hr : r ≠ 0 := by
      intro h
      have hJ : J = ⊥ := by rw [← hspan, h]; simp
      have hJ0 : J ≠ ⊥ := A.extendIdeal_ne_zero I
      exact hJ0 hJ
    let a := Units.mk0 (r : F) (by exact_mod_cast hr)
    have ha : (a : F) = (r : F) := rfl
    have hg : A.Generates I r := ⟨hr, hspan⟩
    let y : A.G1 := ⟨A.diagonal a /
      A.radialSection (A.exteriorNorm I) (A.exteriorNorm_pos I),
        A.normalized_generator_mem_G1 I r hg a ha⟩
    obtain ⟨γ, hγ⟩ := hcover y
    have hΓ : (γ.val : A.G) ∈ A.Gamma := γ.property
    obtain ⟨v, hv, hvγ⟩ := hΓ
    obtain ⟨u, hu, huv⟩ := hv
    let ε : A.U := ⟨u, hu⟩
    let r' : A.R := r * (A.unitEquiv ε ^ 6 : A.Rˣ)
    let a' : Fˣ := a * u ^ 6
    have ha' : (a' : F) = (r' : F) := by
      simp [a', r', ha, SArithmeticData.unitEquiv, ε]
    have hr' : A.Generates I r' := by
      refine ⟨mul_ne_zero hr (Units.ne_zero _), ?_⟩
      rw [Ideal.span_singleton_mul_right_unit (Units.isUnit _) r]
      exact hspan
    refine ⟨r', a', hr', ha', ?_⟩
    refine ⟨γ.val * y, hγ, ?_⟩
    change (γ.val : A.G) * (y : A.G) = _
    rw [← hvγ, ← huv]
    simp only [y, a', map_mul, map_pow, powMonoidHom_apply, div_eq_mul_inv]
    ac_rfl
  choose r a hr ha hb using hex
  refine ⟨K_bal, hcompact, ⟨{
    generator := r
    fieldUnit := a
    generates := hr
    fieldUnit_coe := ha
    allowed := ?_
    balanced := hb}⟩⟩
  intro I
  trivial

end Copied

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

def dyadNonprincipal (U : ℝ) : Set D.Row :=
  {u | u.u ≠ 1 ∧ U ≤ D.q u ∧ D.q u < 2 * U}

theorem actual_conductor_sieve :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (U N : ℝ), 2 ≤ U → 2 ≤ N →
        ∀ (J : Finset D.Row), (∀ u ∈ J, u ∈ dyadNonprincipal D U) →
        ∀ (B : Finset (Ideal (𝓞 F))),
          (∀ I ∈ B, I ≠ ⊥ ∧ (Ideal.absNorm I : ℝ) ≤ N) →
          ∀ b : Ideal (𝓞 F) → ℂ,
            (∑ u ∈ J, ‖∑ I ∈ B, b I * (D.omega u).character I‖ ^ 2) ≤
              C * (N + U ^ 2) * (N * U) ^ ε * ∑ I ∈ B, ‖b I‖ ^ 2 := by
  classical
  intro ε hε
  letI : IsPrincipalIdealRing D.recipe.A.R :=
    D.recipe.A.principalIdealRing_of_classGroup_subsingleton D.recipe.classKilled
  letI : NumberField.IsTotallyComplex F :=
    primitive12_totallyComplex F D.recipe.A.zeta12 D.recipe.A.primitive_zeta12
  have hSix : ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F),
      ¬ (Ideal.absNorm v.asIdeal).Coprime 6 →
        v ∈ (D.recipe.A.Sf : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F))) := by
    intro v hv
    by_contra h
    exact hv (ArithmeticContext.actual_outside_norm_coprime_six D.recipe.A v h)
  obtain ⟨Vr, e, he, hSnorm⟩ :=
    PrincipalMellinComparison.NonprincipalContinuation.DetectorDyads.MinusArithmetic.actual_detector_frequency_representatives
      D.recipe
  obtain ⟨η0, hη0S, _, htarget⟩ :=
    PrincipalMellinComparison.NonprincipalContinuation.DetectorDyads.MinusArithmetic.target_primitive_inducer
      D.recipe
  have cop : ∀ m : Ideal (𝓞 F), m ≠ ⊥ →
      ∀ᶠ v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) in Filter.cofinite, v.asIdeal ⊔ m = ⊤ := by
    intro m hm
    apply Filter.eventually_cofinite.mpr
    apply (Ideal.finite_factors hm).subset
    intro v hv
    simp only [Set.mem_setOf_eq] at hv ⊢
    apply Ideal.dvd_iff_le.mpr
    have hvmax : v.asIdeal.IsMaximal := v.isMaximal
    exact (hvmax.eq_of_le hv (show v.asIdeal ≤ v.asIdeal ⊔ m from le_sup_left)).symm ▸
      (show m ≤ v.asIdeal ⊔ m from le_sup_right)

  let f : D.Row → PrincipalMellinComparison.Frequency D.recipe :=
    fun r => ⟨⟨r.u, r.isRep.choose⟩, r.isRep.choose_spec⟩
  have hinj : ∀ r r' : D.Row, e (f r) = e (f r') → r = r' := by
    intro r r' h
    apply FixedData.Row.u_injective
    exact congrArg (fun x : PrincipalMellinComparison.Frequency D.recipe =>
      (x.val.val : D.recipe.A.R)) (e.injective h)
  obtain ⟨K0⟩ := Detector.kummer_frequency_family_exists F D.recipe.A.zeta12
    D.recipe.A.primitive_zeta12 D.recipe.σ _ D.recipe.A.Sf.finite_toSet hSix Vr
  let K : Detector.KummerFrequencyFamily F D.recipe.A.zeta12 D.recipe.σ
      (D.recipe.A.Sf : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) Vr :=
    { numerator := fun w =>
        if h : ∃ r : D.Row, e (f r) = w then (D.inducers h.choose).plus else K0.numerator w
      kummer := by
        intro w
        by_cases h : ∃ r : D.Row, e (f r) = w
        · have hk := (D.inducers h.choose).kummer
          have hw : w.val = Units.mk0 ((h.choose.u : D.recipe.A.R) : F)
              (by exact_mod_cast h.choose.generates.1) := by
            have hw0 : w.val = (e (f h.choose)).val := congrArg Subtype.val h.choose_spec.symm
            rw [hw0, he]
            exact Units.ext rfl
          show Detector.IsKummerFrequencyCharacter F D.recipe.A.zeta12 D.recipe.σ _ w.val
            (if h : ∃ r : D.Row, e (f r) = w then (D.inducers h.choose).plus
              else K0.numerator w)
          rw [dif_pos h, hw]
          exact hk
        · show Detector.IsKummerFrequencyCharacter F D.recipe.A.zeta12 D.recipe.σ _ w.val
            (if h : ∃ r : D.Row, e (f r) = w then (D.inducers h.choose).plus
              else K0.numerator w)
          rw [dif_neg h]
          exact K0.kummer w }
  have hKnum : ∀ r : D.Row, K.numerator (e (f r)) = (D.inducers r).plus := by
    intro r
    have h : ∃ r' : D.Row, e (f r') = e (f r) := ⟨r, rfl⟩
    show (if h : ∃ r' : D.Row, e (f r') = e (f r) then (D.inducers h.choose).plus
      else K0.numerator (e (f r))) = _
    rw [dif_pos h, hinj _ _ h.choose_spec]
  obtain ⟨T⟩ := Detector.twisted_frequency_family_exists F D.recipe.A.zeta12
    D.recipe.A.primitive_zeta12 D.recipe.σ _ D.recipe.A.Sf.finite_toSet hSix Vr K η0
  have hω : ∀ r : D.Row, D.omega r = T.denominator (e (f r)) := by
    intro r
    apply PrincipalMellinComparison.NonprincipalContinuation.DetectorDyads.MinusArithmetic.primitive_inducers_eq_of_cofinite_prime_values
    filter_upwards [cop (D.recipe.A.modulus * (D.inducers r).plus.conductor *
        (D.inducers r).minus.conductor)
        (mul_ne_zero (mul_ne_zero D.recipe.A.modulus_ne_zero
          (D.inducers r).plus.conductor_ne_zero) (D.inducers r).minus.conductor_ne_zero),
      cop (η0.conductor * (K.numerator (e (f r))).conductor * (T.denominator (e (f r))).conductor)
        (mul_ne_zero (mul_ne_zero η0.conductor_ne_zero
          (K.numerator (e (f r))).conductor_ne_zero) (T.denominator (e (f r))).conductor_ne_zero),
      cop (D.recipe.A.modulus * η0.conductor)
        (mul_ne_zero D.recipe.A.modulus_ne_zero η0.conductor_ne_zero)] with v h1 h2 h3
    have twist1 := (D.inducers r).twist v.asIdeal v.ne_bot h1
    have twist2 := T.induces (e (f r)) v.asIdeal v.ne_bot h2
    have ht := htarget v.asIdeal v.ne_bot h3
    rw [twist2, hKnum r, ht]
    exact twist1

  obtain ⟨K_bal, hK, ⟨s⟩⟩ := unrestricted_balanced_section F D.recipe.A
  obtain ⟨L, hL, hOrder, hType⟩ :=
    frequency_denominator_full_local_tuples F D.recipe.A.zeta12 D.recipe.A.primitive_zeta12
      D.recipe.σ _ D.recipe.A.Sf.finite_toSet hSix η0 hη0S D.recipe.A rfl
  obtain ⟨Cd, hCd, hcond⟩ :=
    Detector.frequency_denominator_conductor_bound F D.recipe.A.zeta12 D.recipe.A.primitive_zeta12
      D.recipe.σ _ D.recipe.A.Sf.finite_toSet hSix η0 hη0S
  have hCcond : 0 < 2 * Cd := by positivity
  have hDyadic : ∀ sigma ∈ L, Detector.HasExteriorDyadicConductorSieve F D.recipe.A sigma (2 * Cd) :=
    fun sigma hsigma =>
      Detector.hasExteriorDyadicConductorSieve_of_balancedSection F D.recipe.A ⊤ K_bal hK s sigma
        (hOrder sigma hsigma) (2 * Cd) hCcond
  obtain ⟨C, hC, hbound⟩ :=
    Detector.detector_logarithmic_sieve_gluing_epsilon F D.recipe.A (2 * Cd) hCcond L hL hDyadic ε hε
  refine ⟨C, hC, ?_⟩
  intro U N hU hN J hJ B hB b
  have hcondJ : ∀ r ∈ J,
      (Ideal.absNorm (D.omega r).conductor : ℝ) ≤ (2 * Cd) * U := by
    intro r hr
    have hq : D.q r < 2 * U := (hJ r hr).2.2
    have hsn : (Detector.frequencySNorm F
        (D.recipe.A.Sf : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) Vr (e (f r)) : ℝ) =
        D.q r := hSnorm (f r)
    rw [hω r]
    calc (Ideal.absNorm (T.denominator (e (f r))).conductor : ℝ)
        ≤ Cd * (Detector.frequencySNorm F
          (D.recipe.A.Sf : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) Vr (e (f r)) : ℝ) :=
          hcond Vr K T (e (f r))
      _ = Cd * D.q r := by rw [hsn]
      _ ≤ Cd * (2 * U) := mul_le_mul_of_nonneg_left hq.le hCd.le
      _ = (2 * Cd) * U := by ring
  apply primitive_sieve_finset_transfer_of_property F C (2 * Cd) N U ε
    (fun ω => ∃ sigma ∈ L, Detector.HasFixedFullSLocalTuple F D.recipe.A ω sigma)
    (fun n ω hω' hcondω htype c hc => hbound N U hN hU n ω hω' htype hcondω c hc)
    J D.omega ?_ hcondJ ?_ B hB b
  · intro u _ v _ huv hsame
    apply huv
    rw [hω u, hω v] at hsame
    exact hinj _ _ (Detector.twisted_frequency_character_injective F D.recipe.A.zeta12
      D.recipe.A.primitive_zeta12 D.recipe.σ _ D.recipe.A.Sf.finite_toSet hSix
      Vr K η0 T _ _ hsame)
  · intro r _
    show ∃ sigma ∈ L, Detector.HasFixedFullSLocalTuple F D.recipe.A (D.omega r) sigma
    rw [hω r]
    exact hType Vr K T (e (f r))

theorem actual_conductor_sieve_finsum
    (hfin : ∀ U : ℝ, (dyadNonprincipal D U).Finite) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (U N : ℝ), 2 ≤ U → 2 ≤ N →
        ∀ b : Ideal (𝓞 F) → ℂ,
          (∀ I, b I ≠ 0 → I ≠ ⊥ ∧ (Ideal.absNorm I : ℝ) ≤ N) →
            (∑ u ∈ (hfin U).toFinset,
              ‖∑ᶠ I : Ideal (𝓞 F), b I * (D.omega u).character I‖ ^ 2) ≤
              C * (N + U ^ 2) * (N * U) ^ ε * ∑ᶠ I : Ideal (𝓞 F), ‖b I‖ ^ 2 := by
  intro ε hε
  obtain ⟨C, hC, hsieve⟩ := actual_conductor_sieve D ε hε
  refine ⟨C, hC, ?_⟩
  intro U N hU hN b hb
  have hF : {I : Ideal (𝓞 F) | Ideal.absNorm I ≤ ⌊N⌋₊}.Finite :=
    Ideal.finite_setOfPred_absNorm_le _
  let B : Finset (Ideal (𝓞 F)) := hF.toFinset.filter (fun I => I ≠ ⊥)
  have hBmem : ∀ I, I ∈ B ↔ I ≠ ⊥ ∧ Ideal.absNorm I ≤ ⌊N⌋₊ := by
    intro I
    simp only [B, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
    exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
  have hB : ∀ I ∈ B, I ≠ ⊥ ∧ (Ideal.absNorm I : ℝ) ≤ N := by
    intro I hI
    obtain ⟨h1, h2⟩ := (hBmem I).1 hI
    refine ⟨h1, ?_⟩
    have : (Ideal.absNorm I : ℝ) ≤ (⌊N⌋₊ : ℝ) := by exact_mod_cast h2
    exact this.trans (Nat.floor_le (by linarith))
  have hsupp : ∀ I, b I ≠ 0 → I ∈ B := by
    intro I hI
    obtain ⟨h1, h2⟩ := hb I hI
    refine (hBmem I).2 ⟨h1, ?_⟩
    exact Nat.le_floor h2
  have hsumb : ∀ (f : Ideal (𝓞 F) → ℂ), (∀ I, f I ≠ 0 → b I ≠ 0) →
      ∑ᶠ I : Ideal (𝓞 F), f I = ∑ I ∈ B, f I := by
    intro f hf
    apply finsum_eq_sum_of_support_subset
    intro I hI
    exact hsupp I (hf I (Function.mem_support.mp hI))
  have hsumb2 : ∑ᶠ I : Ideal (𝓞 F), ‖b I‖ ^ 2 = ∑ I ∈ B, ‖b I‖ ^ 2 := by
    apply finsum_eq_sum_of_support_subset
    intro I hI
    exact hsupp I (by
      intro h0
      apply Function.mem_support.mp hI
      simp [h0])
  have hmem : ∀ u ∈ (hfin U).toFinset, u ∈ dyadNonprincipal D U := by
    intro u hu
    exact (Set.Finite.mem_toFinset _).1 hu
  have key := hsieve U N hU hN (hfin U).toFinset hmem B hB b
  have hterm : ∀ u ∈ (hfin U).toFinset,
      ‖∑ᶠ I : Ideal (𝓞 F), b I * (D.omega u).character I‖ ^ 2 ≤
        ‖∑ I ∈ B, b I * (D.omega u).character I‖ ^ 2 := by
    intro u _
    exact le_of_eq (congrArg (fun x : ℂ => ‖x‖ ^ 2)
      (hsumb (fun I => b I * (D.omega u).character I) (fun I h => left_ne_zero_of_mul h)))
  rw [hsumb2]
  exact (Finset.sum_le_sum hterm).trans key

end

end DedekindZetaZeroFree.Quantitative.ActualConductorSieve

end

-- Begin source: DedekindZetaZeroFree.Moments.Principal.EulerProducts.Poisson.ShellMajorants
section






namespace DedekindZetaZeroFree.Quantitative.EulerShellMargin

noncomputable section

open DedekindZetaZeroFree.Quantitative.EulerDomain

def shellExponent (x y v : ℝ) (e₀ k ℓ m : ℕ) : ℝ :=
  (1 / 2 - x) * e₀ + (2 - 3 * x) * ℓ + (1 / 2 - y) * k - 6 * v * m

private theorem shellExponent_le_of_bounds (x y v : ℝ) (e₀ k ℓ m : ℕ)
    (he₀ : e₀ ≤ 1) (hk : k ≤ 1) (hpos : 0 < e₀ + 3 * ℓ)
    (hx : 1 / 2 + 1 / 20000 ≤ x) (hA : 17 / 8 + 1 / 20000 ≤ 3 * x)
    (hB : 21 / 8 + 1 / 20000 ≤ 3 * x + y) (hC : 1 + 1 / 20000 ≤ x + y)
    (hv : 1 / 8 ≤ 6 * v) :
    shellExponent x y v e₀ k ℓ m ≤ -(1 / 20000 : ℝ) - (ℓ : ℝ) / 8 - (m : ℝ) / 8 := by
  unfold shellExponent
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hm6 : (1 / 8 : ℝ) * m ≤ 6 * v * m := by nlinarith
  rcases Nat.eq_zero_or_pos ℓ with h | h
  · subst h
    have he : e₀ = 1 := by omega
    subst he
    interval_cases k <;> norm_num <;> linarith
  · have hl1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast h
    have hl : (0 : ℝ) ≤ ℓ := by linarith
    interval_cases e₀ <;> interval_cases k <;> push_cast <;>
      nlinarith [mul_nonneg (sub_nonneg.mpr hl1) (by linarith : (0 : ℝ) ≤ 3 * x - 17 / 8 - 1 / 20000)]

private theorem shellExponent_le_margin_aux (δ x y v : ℝ) (hδ : 0 < δ) (e₀ k ℓ m : ℕ)
    (he₀ : e₀ ≤ 1) (hk : k ≤ 1) (hpos : 0 < e₀ + 3 * ℓ)
    (hx : 1 / 2 + δ ≤ x) (hA : 2 + δ ≤ 3 * x) (hB : 5 / 2 + δ ≤ 3 * x + y)
    (hC : 1 + δ ≤ x + y) (hv : δ ≤ v) :
    shellExponent x y v e₀ k ℓ m ≤ -(δ / 2) - (δ / 2) * (ℓ : ℝ) - (δ / 2) * (m : ℝ) := by
  unfold shellExponent
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hm6 : δ * m ≤ 6 * v * m := by nlinarith
  rcases Nat.eq_zero_or_pos ℓ with h | h
  · subst h
    have he : e₀ = 1 := by omega
    subst he
    interval_cases k <;> norm_num <;> nlinarith
  · have hl1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast h
    have hl : (0 : ℝ) ≤ ℓ := by linarith
    interval_cases e₀ <;> interval_cases k <;> push_cast <;>
      nlinarith [mul_nonneg (sub_nonneg.mpr hl1) (by linarith : (0 : ℝ) ≤ 3 * x - 2 - δ)]

theorem shellExponent_le_paddedBoxes (p : Coordinates) (hp : p ∈ paddedBoxes)
    (e₀ k ℓ m : ℕ) (he₀ : e₀ ≤ 1) (hk : k ≤ 1) (hpos : 0 < e₀ + 3 * ℓ) :
    shellExponent p.1.re p.2.1.re p.2.2.re e₀ k ℓ m ≤
      -(1 / 20000 : ℝ) - (ℓ : ℝ) / 8 - (m : ℝ) / 8 := by
  simp only [paddedBoxes, paddedBox₁, paddedBox₂, paddedBox₃, box, Set.mem_union,
    Set.mem_setOf_eq] at hp
  simp only [Scales.goodLine, Scales.rightLine, Scales.contourOffset, pad] at hp
  norm_num at hp
  rcases hp with (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) | ⟨h1, h2, h3⟩
  · exact shellExponent_le_of_bounds _ _ _ e₀ k ℓ m he₀ hk hpos (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith)
  · exact shellExponent_le_of_bounds _ _ _ e₀ k ℓ m he₀ hk hpos (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith)
  · exact shellExponent_le_of_bounds _ _ _ e₀ k ℓ m he₀ hk hpos (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith)

theorem shellExponent_le_paddedBox₁ (p : Coordinates) (hp : p ∈ paddedBox₁)
    (e₀ k ℓ m : ℕ) (he₀ : e₀ ≤ 1) (hk : k ≤ 1) (hpos : 0 < e₀ + 3 * ℓ) :
    shellExponent p.1.re p.2.1.re p.2.2.re e₀ k ℓ m ≤
      -(1 / 20000 : ℝ) - (ℓ : ℝ) / 8 - (m : ℝ) / 8 := by
  simp only [paddedBox₁, box, Set.mem_setOf_eq] at hp
  simp only [Scales.goodLine, Scales.rightLine, Scales.contourOffset, pad] at hp
  norm_num at hp
  obtain ⟨h1, h2, h3⟩ := hp
  exact shellExponent_le_of_bounds _ _ _ e₀ k ℓ m he₀ hk hpos (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)

theorem shellExponent_le_paddedBox₂ (p : Coordinates) (hp : p ∈ paddedBox₂)
    (e₀ k ℓ m : ℕ) (he₀ : e₀ ≤ 1) (hk : k ≤ 1) (hpos : 0 < e₀ + 3 * ℓ) :
    shellExponent p.1.re p.2.1.re p.2.2.re e₀ k ℓ m ≤
      -(1 / 20000 : ℝ) - (ℓ : ℝ) / 8 - (m : ℝ) / 8 := by
  simp only [paddedBox₂, box, Set.mem_setOf_eq] at hp
  simp only [Scales.goodLine, Scales.rightLine, Scales.contourOffset, pad] at hp
  norm_num at hp
  obtain ⟨h1, h2, h3⟩ := hp
  exact shellExponent_le_of_bounds _ _ _ e₀ k ℓ m he₀ hk hpos (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)

theorem shellExponent_le_paddedBox₃ (p : Coordinates) (hp : p ∈ paddedBox₃)
    (e₀ k ℓ m : ℕ) (he₀ : e₀ ≤ 1) (hk : k ≤ 1) (hpos : 0 < e₀ + 3 * ℓ) :
    shellExponent p.1.re p.2.1.re p.2.2.re e₀ k ℓ m ≤
      -(1 / 20000 : ℝ) - (ℓ : ℝ) / 8 - (m : ℝ) / 8 := by
  simp only [paddedBox₃, box, Set.mem_setOf_eq] at hp
  simp only [Scales.goodLine, Scales.rightLine, Scales.contourOffset, pad] at hp
  norm_num at hp
  obtain ⟨h1, h2, h3⟩ := hp
  exact shellExponent_le_of_bounds _ _ _ e₀ k ℓ m he₀ hk hpos (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)

theorem shellExponent_le_margin (δ : ℝ) (hδ : 0 < δ) :
    ∃ δ₀ δ' : ℝ, 0 < δ₀ ∧ 0 < δ' ∧ ∀ p ∈ OmegaStarMargin δ,
      ∀ e₀ k ℓ m : ℕ, e₀ ≤ 1 → k ≤ 1 → 0 < e₀ + 3 * ℓ →
        shellExponent p.1.re p.2.1.re p.2.2.re e₀ k ℓ m ≤
          -δ₀ - δ' * ℓ - δ' * m := by
  refine ⟨δ / 2, δ / 2, by linarith, by linarith, ?_⟩
  intro p hp e₀ k ℓ m he₀ hk hpos
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hp
  exact shellExponent_le_margin_aux δ _ _ _ hδ e₀ k ℓ m he₀ hk hpos (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)

end

end DedekindZetaZeroFree.Quantitative.EulerShellMargin

end

-- Begin source: DedekindZetaZeroFree.Moments.Principal.EulerProducts.Poisson.BadPrimeShellSeries
section






namespace DedekindZetaZeroFree.Quantitative.BadPrimeShellSeries

noncomputable section

open DedekindZetaZeroFree NumberField DedekindZetaZeroFree.Quantitative.EulerDomain
open DedekindZetaZeroFree.LocalFiniteSums
open DedekindZetaZeroFree.CorrectionFactors (V)
open DedekindZetaZeroFree.Quantitative.EulerShellMargin (shellExponent)
open scoped Classical

variable {F : Type} [Field F] [NumberField F]
variable {A : SArithmeticData F} {σ : F →+* ℂ}
variable {η : RayClassCharacter F A.modulus} {hS : A.ContainsTraceBadPlaces}

private lemma Q_pos (p : ExteriorPrime A) : 0 < Q p := A.exteriorNorm_pos (primeIdeal p)

private lemma two_le_Q (p : ExteriorPrime A) : 2 ≤ Q p :=
  idealNorm_prime_ge_two (primeIdeal p).val (by simpa [primeIdeal] using p.val.prime)

private lemma norm_qPower (p : ExteriorPrime A) (s : ℂ) :
    ‖qPower p s‖ = (Q p) ^ s.re := by
  rw [qPower, Complex.norm_exp, Real.rpow_def_of_pos (Q_pos p)]
  congr 1
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  ring

private lemma norm_vartheta (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) : ‖vartheta C p‖ = 1 := by
  rw [vartheta]
  exact Circle.norm_coe _

private lemma norm_gammaTwo (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) : ‖gammaTwo C p‖ ≤ 1 := by
  rw [gammaTwo]
  exact NormalizedProbe.PrincipalData.norm_idealGauss_le_one A σ hS (primeIdeal p)
    (generator C p) (generator_generates C p) 2

theorem seriesTerm_eq_zero_of_two_le (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (j : Fin 6) (θ : {θ : ℂ // ‖θ‖ = 1})
    (e : Fin 2) (l k m : ℕ) (ht : 0 < e.val + 3 * l) (hk : 2 ≤ k) (ξ w z : ℂ) :
    seriesTerm C p j θ e l k m ξ w z = 0 := by
  simp only [seriesTerm, Ctk_eq_zero_of_two_le C p _ _ _ ht hk, mul_zero, zero_mul]

theorem norm_seriesTerm_le_Ctk (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (j : Fin 6) (θ : {θ : ℂ // ‖θ‖ = 1})
    (e : Fin 2) (l k m : ℕ) (x : Coordinates) :
    ‖seriesTerm C p j θ e l k m x.1 x.2.1 x.2.2‖ ≤
      ‖Ctk C p (e.val + 3 * l) k (j.val + 6 * m)‖ *
        (Q p) ^ (-(e.val : ℝ) * (1 / 2 + x.1.re) -
          (l : ℝ) * (1 + 3 * x.1.re) - (k : ℝ) * x.2.1.re -
          6 * (m : ℝ) * x.2.2.re) := by
  unfold seriesTerm
  simp only [norm_mul, norm_pow, norm_vartheta, one_pow, mul_one,
    norm_zpow, θ.property, one_zpow, norm_qPower]
  have he : ‖gammaTwo C p‖ ^ e.val ≤ 1 := pow_le_one₀ (norm_nonneg _) (norm_gammaTwo C p)
  have hexp : (-(e.val : ℂ) * (1 / 2 + x.1) - (l : ℂ) * (1 + 3 * x.1) -
      (k : ℂ) * x.2.1 - 6 * (m : ℂ) * x.2.2).re =
      -(e.val : ℝ) * (1 / 2 + x.1.re) - (l : ℝ) * (1 + 3 * x.1.re) -
      (k : ℝ) * x.2.1.re - 6 * (m : ℝ) * x.2.2.re := by simp
  rw [hexp]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left (norm_nonneg _) he) (Real.rpow_nonneg (Q_pos p).le _)

theorem norm_Ctk_le_shell (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (t k J : ℕ) (ht : 0 < t) (hk : k ≤ 1) :
    ‖Ctk C p t k J‖ ≤ (Q p) ^ ((t : ℝ) + (k : ℝ) / 2) := by
  interval_cases k
  · simpa only [Nat.cast_zero, zero_div, add_zero, Real.rpow_natCast] using
      norm_Ctk_zero_le C p t J ht
  · simpa using norm_Ctk_one_le C p t J ht

theorem norm_seriesTerm_le_rpow_shellExponent (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (j : Fin 6) (θ : {θ : ℂ // ‖θ‖ = 1})
    (e : Fin 2) (l k m : ℕ) (ht : 0 < e.val + 3 * l) (hk : k ≤ 1) (x : Coordinates) :
    ‖seriesTerm C p j θ e l k m x.1 x.2.1 x.2.2‖ ≤
      (Q p) ^ shellExponent x.1.re x.2.1.re x.2.2.re e.val k l m := by
  calc ‖seriesTerm C p j θ e l k m x.1 x.2.1 x.2.2‖
      ≤ ‖Ctk C p (e.val + 3 * l) k (j.val + 6 * m)‖ *
        (Q p) ^ (-(e.val : ℝ) * (1 / 2 + x.1.re) -
          (l : ℝ) * (1 + 3 * x.1.re) - (k : ℝ) * x.2.1.re -
          6 * (m : ℝ) * x.2.2.re) := norm_seriesTerm_le_Ctk C p j θ e l k m x
    _ ≤ (Q p) ^ (((e.val + 3 * l : ℕ) : ℝ) + (k : ℝ) / 2) *
        (Q p) ^ (-(e.val : ℝ) * (1 / 2 + x.1.re) -
          (l : ℝ) * (1 + 3 * x.1.re) - (k : ℝ) * x.2.1.re -
          6 * (m : ℝ) * x.2.2.re) :=
      mul_le_mul_of_nonneg_right (norm_Ctk_le_shell C p _ _ _ ht hk)
        (Real.rpow_nonneg (Q_pos p).le _)
    _ = (Q p) ^ shellExponent x.1.re x.2.1.re x.2.2.re e.val k l m := by
      rw [← Real.rpow_add (Q_pos p)]
      congr 1
      unfold shellExponent
      push_cast
      ring

theorem seriesTerm_leading (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (j : Fin 6) (hj : j.val ≠ 0)
    (θ : {θ : ℂ // ‖θ‖ = 1}) (k m : ℕ) (ξ w z : ℂ) :
    seriesTerm C p j θ 0 0 k m ξ w z = if k = 0 then V p z ^ m else 0 := by
  by_cases hk : k = 0
  · subst k
    simp only [seriesTerm, Fin.val_zero, pow_zero, Nat.mul_zero, Nat.add_zero,
      Int.ofNat_zero, sub_zero, zero_sub, zpow_zero, one_mul, Ctk_zero_zero, zero_mul,
      sub_self, sub_zero, if_true]
    rw [CorrectionFactors.V, qPower, qPower, ← Complex.exp_nat_mul]
    norm_num only [mul_zero, neg_zero, zpow_zero, one_mul, mul_one, Nat.cast_zero,
      zero_mul, sub_zero, zero_sub]
    congr 1
    push_cast
    ring
  · have hJ : j.val + 6 * m ≠ 0 := by omega
    unfold seriesTerm
    rw [show (0 : Fin 2).val + 3 * 0 = 0 by rfl,
      Ctk_zero_pos C p k _ (Nat.pos_of_ne_zero hk), if_neg hJ]
    simp only [mul_zero, zero_mul, if_neg hk]

def weight (ρ : ℝ) (i : Fin 2 × ℕ × ℕ × ℕ) : ℝ :=
  2 * ρ ^ i.2.1 * (1 / 2 : ℝ) ^ i.2.2.1 * ρ ^ i.2.2.2

theorem weight_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (i : Fin 2 × ℕ × ℕ × ℕ) : 0 ≤ weight ρ i := by
  unfold weight
  positivity

theorem weight_summable {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) : Summable (weight ρ) := by
  have hr : Summable (fun n : ℕ => ρ ^ n) := summable_geometric_of_lt_one hρ0 hρ1
  have hh : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hkm := hh.mul_of_nonneg hr (fun n => by positivity) (fun n => by positivity)
  have hlkm := hr.mul_of_nonneg hkm (fun n => by positivity) (fun n => by dsimp; positivity)
  have h := (Summable.of_finite : Summable (fun _ : Fin 2 => (2 : ℝ))).mul_of_nonneg hlkm
    (fun _ => by norm_num) (fun n => by dsimp; positivity)
  change Summable (fun i : Fin 2 × ℕ × ℕ × ℕ =>
    2 * ρ ^ i.2.1 * (1 / 2 : ℝ) ^ i.2.2.1 * ρ ^ i.2.2.2)
  simpa only [mul_assoc] using h

private lemma rpow_le_rho (p : ExteriorPrime A) (b : ℝ) (hb : 0 ≤ b) (n : ℕ) :
    (Q p) ^ (-(b * n)) ≤ ((2 : ℝ) ^ (-b)) ^ n := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  calc (Q p) ^ (-(b * n)) ≤ (2 : ℝ) ^ (-(b * n)) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) (two_le_Q p)
          (by nlinarith [mul_nonneg hb hn])
    _ = ((2 : ℝ) ^ (-b)) ^ n := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1
        ring

private lemma decay_split (p : ExteriorPrime A) (a b : ℝ) (hb : 0 ≤ b) (l m : ℕ) :
    (Q p) ^ (-a - b * (l : ℝ) - b * (m : ℝ)) ≤
      (Q p) ^ (-a) * ((2 : ℝ) ^ (-b)) ^ l * ((2 : ℝ) ^ (-b)) ^ m := by
  have hq := Q_pos p
  have h2 : -a - b * (l : ℝ) - b * (m : ℝ) = -a + -(b * l) + -(b * m) := by ring
  rw [h2, Real.rpow_add hq, Real.rpow_add hq]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (rpow_le_rho p b hb l)
    (Real.rpow_nonneg hq.le _)) (rpow_le_rho p b hb m) (Real.rpow_nonneg hq.le _)
    (by positivity)

theorem norm_V_le (p : ExteriorPrime A) (b : ℝ) (hb : 0 ≤ b) (z : ℂ) (hz : b ≤ 6 * z.re) :
    ‖V p z‖ ≤ (2 : ℝ) ^ (-b) := by
  rw [CorrectionFactors.V, norm_qPower]
  have he : (-6 * z).re = -(6 * z.re) := by simp
  rw [he]
  calc (Q p) ^ (-(6 * z.re)) ≤ (2 : ℝ) ^ (-(6 * z.re)) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) (two_le_Q p) (by linarith)
    _ ≤ (2 : ℝ) ^ (-b) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

private lemma rho_pos (b : ℝ) : 0 < (2 : ℝ) ^ (-b) := Real.rpow_pos_of_pos (by norm_num) _

private lemma rho_lt_one (b : ℝ) (hb : 0 < b) : (2 : ℝ) ^ (-b) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)

theorem norm_seriesTerm_le_weight (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (j : Fin 6) (hj : j.val ≠ 0) (θ : {θ : ℂ // ‖θ‖ = 1})
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) (x : Coordinates) (hv : b ≤ 6 * x.2.2.re)
    (hshell : ∀ e k l m : ℕ, e ≤ 1 → k ≤ 1 → 0 < e + 3 * l →
      shellExponent x.1.re x.2.1.re x.2.2.re e k l m ≤ -a - b * (l : ℝ) - b * (m : ℝ))
    (i : Fin 2 × ℕ × ℕ × ℕ) :
    ‖seriesTerm C p j θ i.1 i.2.1 i.2.2.1 i.2.2.2 x.1 x.2.1 x.2.2‖ ≤
        weight ((2 : ℝ) ^ (-b)) i ∧
      (0 < i.1.val + 3 * i.2.1 →
        ‖seriesTerm C p j θ i.1 i.2.1 i.2.2.1 i.2.2.2 x.1 x.2.1 x.2.2‖ ≤
          (Q p) ^ (-a) * weight ((2 : ℝ) ^ (-b)) i) := by
  obtain ⟨e, l, k, m⟩ := i
  have hρ := rho_pos b
  have hQa : (Q p) ^ (-a) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [two_le_Q p]) (by linarith)
  have hw := weight_nonneg hρ.le (e, l, k, m)
  have hpos : 0 < e.val + 3 * l →
      ‖seriesTerm C p j θ e l k m x.1 x.2.1 x.2.2‖ ≤
        (Q p) ^ (-a) * weight ((2 : ℝ) ^ (-b)) (e, l, k, m) := by
    intro ht
    by_cases hk : k ≤ 1
    · have h1 := norm_seriesTerm_le_rpow_shellExponent C p j θ e l k m ht hk x
      have h2 := Real.rpow_le_rpow_of_exponent_le (x := Q p) (by linarith [two_le_Q p])
        (hshell e.val k l m (Nat.lt_succ_iff.mp e.isLt) hk ht)
      have h3 := h1.trans (h2.trans (decay_split p a b hb.le l m))
      have hl := pow_nonneg hρ.le l
      have hm := pow_nonneg hρ.le m
      have hQ0 : 0 ≤ (Q p) ^ (-a) := Real.rpow_nonneg (Q_pos p).le _
      refine h3.trans ?_
      have : ((Q p) ^ (-a) * ((2 : ℝ) ^ (-b)) ^ l * ((2 : ℝ) ^ (-b)) ^ m) ≤
          (Q p) ^ (-a) * weight ((2 : ℝ) ^ (-b)) (e, l, k, m) := by
        unfold weight
        simp only
        interval_cases k <;> simp only [pow_zero, pow_one] <;>
          nlinarith [mul_nonneg (mul_nonneg hQ0 hl) hm]
      exact this
    · have hk2 : 2 ≤ k := by omega
      rw [seriesTerm_eq_zero_of_two_le C p j θ e l k m ht hk2, norm_zero]
      exact mul_nonneg (Real.rpow_nonneg (Q_pos p).le _) hw
  refine ⟨?_, hpos⟩
  by_cases ht : 0 < e.val + 3 * l
  · exact (hpos ht).trans (mul_le_of_le_one_left hw hQa)
  · have he : e = 0 := Fin.ext (by simp; omega)
    have hl : l = 0 := by omega
    subst he hl
    rw [seriesTerm_leading C p j hj θ]
    split_ifs with hk
    · subst hk
      rw [norm_pow]
      have h := pow_le_pow_left₀ (norm_nonneg _) (norm_V_le p b hb.le _ hv) m
      simp only [weight, pow_zero, mul_one]
      nlinarith [pow_nonneg hρ.le m]
    · simpa using hw

def baseline (p : ExteriorPrime A) (z : ℂ) (i : Fin 2 × ℕ × ℕ × ℕ) : ℂ :=
  if i.1 = 0 ∧ i.2.1 = 0 ∧ i.2.2.1 = 0 then V p z ^ i.2.2.2 else 0

theorem baseline_norm_le (p : ExteriorPrime A) (z : ℂ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hV : ‖V p z‖ ≤ ρ) (i : Fin 2 × ℕ × ℕ × ℕ) : ‖baseline p z i‖ ≤ weight ρ i := by
  unfold baseline
  split_ifs with h
  · rcases h with ⟨he, hl, hk⟩
    rw [norm_pow]
    have h := pow_le_pow_left₀ (norm_nonneg _) hV i.2.2.2
    simp only [weight, he, hl, hk, pow_zero, mul_one]
    nlinarith [pow_nonneg hρ i.2.2.2]
  · simp only [norm_zero]
    exact weight_nonneg hρ i

theorem one_sub_V_mul_tsum_baseline (p : ExteriorPrime A) (z : ℂ) (hV : ‖V p z‖ < 1) :
    (1 - V p z) * (∑' i, baseline p z i) = 1 := by
  have hs : Summable (baseline p z) := by
    refine Summable.of_norm_bounded (weight_summable (norm_nonneg _) hV) ?_
    exact baseline_norm_le p z _ (norm_nonneg _) le_rfl
  rw [hs.tsum_prod]
  have hs0 := hs.prod_factor (0 : Fin 2)
  have hs00 := hs0.prod_factor (0 : ℕ)
  simp only [baseline]
  rw [tsum_eq_single (0 : Fin 2)]
  · simp only [ite_true]
    rw [show (∑' c : ℕ × ℕ × ℕ, if True ∧ c.1 = 0 ∧ c.2.1 = 0 then V p z ^ c.2.2 else 0) =
      ∑' l : ℕ, ∑' c : ℕ × ℕ, baseline p z (0, l, c) by
        simpa only [baseline, Fin.val_zero] using hs0.tsum_prod]
    simp only [baseline, true_and]
    rw [tsum_eq_single (0 : ℕ)]
    · simp only [ite_true]
      rw [show (∑' c : ℕ × ℕ, if True ∧ c.1 = 0 then V p z ^ c.2 else 0) =
        ∑' k : ℕ, ∑' m : ℕ, baseline p z (0, 0, k, m) by
          simpa only [baseline, true_and] using hs00.tsum_prod]
      simp only [baseline, true_and]
      rw [tsum_eq_single (0 : ℕ)]
      · simp only [ite_true]
        exact (summable_geometric_of_norm_lt_one hV).one_sub_mul_tsum_pow
      · intro k hk
        simp [hk]
    · intro l hl
      simp [hl]
  · intro e he
    simp [he]

theorem seriesTerm_majorant_margin (δ : ℝ) (hδ : 0 < δ) :
    ∃ (ρ δ₀ : ℝ), 0 < ρ ∧ ρ < 1 ∧ 0 < δ₀ ∧ Summable (weight ρ) ∧
      ∀ (C : A.GeneralArithmeticContext σ η hS)
        (p : ExteriorPrime A) (j : Fin 6), j.val ≠ 0 → ∀ (θ : {θ : ℂ // ‖θ‖ = 1}),
        ∀ x ∈ OmegaStarMargin δ, ∀ i : Fin 2 × ℕ × ℕ × ℕ,
          ‖V p x.2.2‖ ≤ ρ ∧
          ‖(1 - V p x.2.2) *
            seriesTerm C p j θ i.1 i.2.1 i.2.2.1 i.2.2.2 x.1 x.2.1 x.2.2‖ ≤ 2 * weight ρ i ∧
          (0 < i.1.val + 3 * i.2.1 →
            ‖seriesTerm C p j θ i.1 i.2.1 i.2.2.1 i.2.2.2 x.1 x.2.1 x.2.2‖ ≤
              (Q p) ^ (-δ₀) * weight ρ i) := by
  obtain ⟨δ₀, δ', hδ₀, hδ', hsh⟩ := EulerShellMargin.shellExponent_le_margin δ hδ
  set b : ℝ := min δ' δ with hbdef
  have hb : 0 < b := lt_min hδ' hδ
  have hbδ' : b ≤ δ' := min_le_left _ _
  have hbδ : b ≤ δ := min_le_right _ _
  refine ⟨(2 : ℝ) ^ (-b), δ₀, rho_pos b, rho_lt_one b hb, hδ₀,
    weight_summable (rho_pos b).le (rho_lt_one b hb), ?_⟩
  intro C p j hj θ x hx i
  have hv : b ≤ 6 * x.2.2.re := by
    obtain ⟨_, _, h3, _⟩ := hx
    linarith
  have hshell : ∀ e k l m : ℕ, e ≤ 1 → k ≤ 1 → 0 < e + 3 * l →
      shellExponent x.1.re x.2.1.re x.2.2.re e k l m ≤ -δ₀ - b * (l : ℝ) - b * (m : ℝ) := by
    intro e k l m he hk ht
    have h := hsh x hx e k l m he hk ht
    have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith [mul_nonneg (sub_nonneg.mpr hbδ') hl, mul_nonneg (sub_nonneg.mpr hbδ') hm]
  obtain ⟨h1, h2⟩ := norm_seriesTerm_le_weight C p j hj θ δ₀ b hδ₀.le hb x hv hshell i
  have hVn := norm_V_le p b hb.le _ hv
  refine ⟨hVn, ?_, h2⟩
  have hV2 : ‖1 - V p x.2.2‖ ≤ 2 := by
    calc ‖1 - V p x.2.2‖ ≤ ‖(1 : ℂ)‖ + ‖V p x.2.2‖ := norm_sub_le _ _
      _ ≤ 2 := by
        have := rho_lt_one b hb
        simp only [norm_one]; linarith
  rw [norm_mul]
  exact mul_le_mul hV2 h1 (norm_nonneg _) (by norm_num)

theorem seriesTerm_majorant_paddedBoxes :
    ∀ (C : A.GeneralArithmeticContext σ η hS)
      (p : ExteriorPrime A) (j : Fin 6), j.val ≠ 0 → ∀ (θ : {θ : ℂ // ‖θ‖ = 1}),
      ∀ x ∈ paddedBoxes, ∀ i : Fin 2 × ℕ × ℕ × ℕ,
        ‖V p x.2.2‖ ≤ (2 : ℝ) ^ (-(1 / 8 : ℝ)) ∧
        ‖(1 - V p x.2.2) *
          seriesTerm C p j θ i.1 i.2.1 i.2.2.1 i.2.2.2 x.1 x.2.1 x.2.2‖ ≤
            2 * weight ((2 : ℝ) ^ (-(1 / 8 : ℝ))) i ∧
        (0 < i.1.val + 3 * i.2.1 →
          ‖seriesTerm C p j θ i.1 i.2.1 i.2.2.1 i.2.2.2 x.1 x.2.1 x.2.2‖ ≤
            (Q p) ^ (-(1 / 20000 : ℝ)) * weight ((2 : ℝ) ^ (-(1 / 8 : ℝ))) i) := by
  intro C p j hj θ x hx i
  have hb : (0 : ℝ) < 1 / 8 := by norm_num
  have hv : (1 / 8 : ℝ) ≤ 6 * x.2.2.re := by
    simp only [paddedBoxes, paddedBox₁, paddedBox₂, paddedBox₃, box, Set.mem_union,
      Set.mem_setOf_eq] at hx
    simp only [Scales.goodLine, Scales.rightLine, Scales.contourOffset, pad] at hx
    norm_num at hx
    rcases hx with (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) | ⟨h1, h2, h3⟩ <;> linarith
  have hshell : ∀ e k l m : ℕ, e ≤ 1 → k ≤ 1 → 0 < e + 3 * l →
      shellExponent x.1.re x.2.1.re x.2.2.re e k l m ≤
        -(1 / 20000 : ℝ) - (1 / 8 : ℝ) * (l : ℝ) - (1 / 8 : ℝ) * (m : ℝ) := by
    intro e k l m he hk ht
    have h := EulerShellMargin.shellExponent_le_paddedBoxes x hx e k l m he hk ht
    linarith
  obtain ⟨h1, h2⟩ := norm_seriesTerm_le_weight C p j hj θ (1 / 20000) (1 / 8) (by norm_num) hb x
    hv hshell i
  have hVn := norm_V_le p (1 / 8) hb.le _ hv
  refine ⟨hVn, ?_, h2⟩
  have hV2 : ‖1 - V p x.2.2‖ ≤ 2 := by
    calc ‖1 - V p x.2.2‖ ≤ ‖(1 : ℂ)‖ + ‖V p x.2.2‖ := norm_sub_le _ _
      _ ≤ 2 := by
        have := rho_lt_one (1 / 8) hb
        simp only [norm_one]; linarith
  rw [norm_mul]
  exact mul_le_mul hV2 h1 (norm_nonneg _) (by norm_num)

end

end DedekindZetaZeroFree.Quantitative.BadPrimeShellSeries

end

-- Begin source: DedekindZetaZeroFree.Moments.Principal.EulerProducts.Poisson.DomainGeometry
section






namespace DedekindZetaZeroFree.Quantitative.EulerGeometry

open DedekindZetaZeroFree.Quantitative.EulerDomain

noncomputable section

open DedekindZetaZeroFree

private def initialPt : Coordinates := ((4 : ℂ), (4 : ℂ), (2 : ℂ))

private theorem initialPt_mem : initialPt ∈ OmegaStar := by
  simp only [OmegaStar, Set.mem_setOf_eq, initialPt]
  norm_num

theorem OmegaStar_isOpen : IsOpen OmegaStar := by
  simp only [OmegaStar, Set.setOf_and]
  repeat' apply IsOpen.inter
  all_goals
    first
    | exact isOpen_lt continuous_const (by fun_prop)
    | exact isOpen_lt (by fun_prop) continuous_const

theorem OmegaStar_convex : Convex ℝ OmegaStar := by
  simp only [OmegaStar, Set.setOf_and]
  repeat' apply Convex.inter
  all_goals (apply convex_halfSpace_gt; constructor <;> intros <;> simp <;> ring)

theorem OmegaStar_isConnected : IsConnected OmegaStar :=
  OmegaStar_convex.isConnected ⟨initialPt, initialPt_mem⟩

theorem OmegaStarMargin_convex (δ : ℝ) : Convex ℝ (OmegaStarMargin δ) := by
  simp only [OmegaStarMargin, Set.setOf_and]
  repeat' apply Convex.inter
  all_goals (apply convex_halfSpace_ge; constructor <;> intros <;> simp <;> ring)

private theorem box₁_subset_OmegaStar : box₁ ⊆ OmegaStar := by
  intro p hp
  simp only [box₁, box, Set.mem_setOf_eq, Scales.goodLine] at hp
  obtain ⟨h1, h2, h3⟩ := hp
  simp only [OmegaStar, Set.mem_setOf_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

private theorem box₂_subset_OmegaStar : box₂ ⊆ OmegaStar := by
  intro p hp
  simp only [box₂, box, Set.mem_setOf_eq, Scales.rightLine, Scales.contourOffset] at hp
  obtain ⟨h1, h2, h3⟩ := hp
  simp only [OmegaStar, Set.mem_setOf_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

private theorem box₃_subset_OmegaStar : box₃ ⊆ OmegaStar := by
  intro p hp
  simp only [box₃, box, Set.mem_setOf_eq, Scales.rightLine, Scales.contourOffset] at hp
  obtain ⟨h1, h2, h3⟩ := hp
  simp only [OmegaStar, Set.mem_setOf_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

private theorem boxes_subset_OmegaStar' : boxes ⊆ OmegaStar := by
  intro p hp
  rcases hp with (h | h) | h
  · exact box₁_subset_OmegaStar h
  · exact box₂_subset_OmegaStar h
  · exact box₃_subset_OmegaStar h

theorem box₁_margins : ∀ p ∈ box₁,
    1 + 152 / 100 ≤ 6 * p.2.2.re + p.2.1.re ∧
    1 + 22801 / 10000 ≤ p.1.re + 6 * p.2.2.re ∧
    1 + 1 / 10000 ≤ p.1.re + p.2.1.re ∧
    2 + 14001 / 10000 ≤ p.1.re + p.2.1.re + 6 * p.2.2.re ∧
    5 + 26806 / 10000 ≤ 6 * p.1.re + 6 * p.2.2.re ∧
    1 / 2 + 3801 / 10000 ≤ p.1.re ∧
    5 / 2 + 2603 / 10000 ≤ 3 * p.1.re + p.2.1.re := by
  intro p hp
  simp only [box₁, box, Set.mem_setOf_eq, Scales.goodLine] at hp
  obtain ⟨h1, h2, h3⟩ := hp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem paddedBox₁_xy_margin : ∀ p ∈ paddedBox₁, 1 + 98 / 1000000 ≤ p.1.re + p.2.1.re := by
  intro p hp
  simp only [paddedBox₁, box, Set.mem_setOf_eq, Scales.goodLine, pad] at hp
  obtain ⟨h1, h2, h3⟩ := hp
  linarith

theorem paddedBoxes_subset_OmegaStarMargin_explicit :
    paddedBoxes ⊆ OmegaStarMargin (98 / 1000000) := by
  intro p hp
  rcases hp with (h | h) | h
  · simp only [paddedBox₁, box, Set.mem_setOf_eq, Scales.goodLine, pad] at h
    obtain ⟨h1, h2, h3⟩ := h
    simp only [OmegaStarMargin, Set.mem_setOf_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · simp only [paddedBox₂, box, Set.mem_setOf_eq, Scales.rightLine, Scales.contourOffset, pad] at h
    obtain ⟨h1, h2, h3⟩ := h
    simp only [OmegaStarMargin, Set.mem_setOf_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · simp only [paddedBox₃, box, Set.mem_setOf_eq, Scales.rightLine, Scales.contourOffset, pad] at h
    obtain ⟨h1, h2, h3⟩ := h
    simp only [OmegaStarMargin, Set.mem_setOf_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem paddedBox₁_subset_OmegaStar : paddedBox₁ ⊆ OmegaStar := by
  intro p hp
  exact OmegaStarMargin_subset _ (by norm_num)
    (paddedBoxes_subset_OmegaStarMargin_explicit (Or.inl (Or.inl hp)))

theorem paddedBox₂_subset_OmegaStar : paddedBox₂ ⊆ OmegaStar := by
  intro p hp
  exact OmegaStarMargin_subset _ (by norm_num)
    (paddedBoxes_subset_OmegaStarMargin_explicit (Or.inl (Or.inr hp)))

theorem paddedBox₃_subset_OmegaStar : paddedBox₃ ⊆ OmegaStar := by
  intro p hp
  exact OmegaStarMargin_subset _ (by norm_num)
    (paddedBoxes_subset_OmegaStarMargin_explicit (Or.inr hp))

def initialPoint : Coordinates := ((4 : ℂ), (4 : ℂ), (2 : ℂ))

theorem OmegaStar_right_line (p : Coordinates) (hx : p.1.re = 4) (hy : p.2.1.re = 4)
    (hv : 2 ≤ p.2.2.re) : p ∈ OmegaStar := by
  simp only [OmegaStar, Set.mem_setOf_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem paddedBoxes_joinedIn_initial :
    ∀ p ∈ paddedBoxes, JoinedIn OmegaStar p initialPoint := by
  have hinit : initialPoint ∈ OmegaStar := by
    have := initialPt_mem
    simpa [initialPoint, initialPt] using this
  intro p hp
  have hO : p ∈ OmegaStar := by
    rcases hp with (h | h) | h
    · exact paddedBox₁_subset_OmegaStar h
    · exact paddedBox₂_subset_OmegaStar h
    · exact paddedBox₃_subset_OmegaStar h
  exact (OmegaStar_convex.isPathConnected ⟨initialPoint, hinit⟩).joinedIn p hO initialPoint hinit

theorem boxes_joinedIn_initial :
    ∀ p ∈ boxes, JoinedIn OmegaStar p initialPoint := by
  have hinit : initialPoint ∈ OmegaStar := by
    have := initialPt_mem
    simpa [initialPoint, initialPt] using this
  intro p hp
  exact (OmegaStar_convex.isPathConnected ⟨initialPoint, hinit⟩).joinedIn p
    (boxes_subset_OmegaStar' hp) initialPoint hinit

end

end DedekindZetaZeroFree.Quantitative.EulerGeometry

end

-- Begin source: DedekindZetaZeroFree.Moments.Principal.EulerProducts.Poisson.GoodPrimeBounds
section






namespace DedekindZetaZeroFree.Quantitative.EulerGoodPrime

noncomputable section

open DedekindZetaZeroFree NumberField DedekindZetaZeroFree.Quantitative.EulerDomain

section Helpers

variable {F : Type} [Field F] [NumberField F]
variable {A : SArithmeticData F} {σ : F →+* ℂ}
variable {η : RayClassCharacter F A.modulus} {hS : A.ContainsTraceBadPlaces}

lemma Q_ge_two (p : LocalFiniteSums.ExteriorPrime A) : 2 ≤ LocalFiniteSums.Q p := by
  change 2 ≤ (Ideal.absNorm p.val.asIdeal : ℝ)
  exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm p.val

lemma Q_pos (p : LocalFiniteSums.ExteriorPrime A) : 0 < LocalFiniteSums.Q p :=
  lt_of_lt_of_le (by norm_num) (Q_ge_two p)

lemma norm_qPower_rpow (p : LocalFiniteSums.ExteriorPrime A) (s : ℂ) :
    ‖LocalFiniteSums.qPower p s‖ = LocalFiniteSums.Q p ^ s.re := by
  rw [Real.rpow_def_of_pos (Q_pos p)]
  simp [LocalFiniteSums.qPower, Complex.norm_exp, mul_comm]

lemma norm_V_eq (p : LocalFiniteSums.ExteriorPrime A) (z : ℂ) :
    ‖CorrectionFactors.V p z‖ = LocalFiniteSums.Q p ^ (-(6 * z.re)) := by
  unfold CorrectionFactors.V
  rw [norm_qPower_rpow]
  congr 1
  simp <;> ring

lemma chi_norm_le (p : LocalFiniteSums.ExteriorPrime A) (u : A.R) :
    ‖LocalFiniteSums.chi (σ := σ) p (Ideal.Quotient.mk (A.extendIdeal (LocalFiniteSums.primeIdeal p)) u)‖ ≤ 1 := by
  letI := A.exteriorResidue_finite (LocalFiniteSums.primeIdeal p)
  letI := Fintype.ofFinite (A.R ⧸ A.extendIdeal (LocalFiniteSums.primeIdeal p))ˣ
  by_cases hu : IsUnit (Ideal.Quotient.mk (A.extendIdeal (LocalFiniteSums.primeIdeal p)) u)
  · obtain ⟨v, hv⟩ := hu
    rw [← hv]
    have h := Complex.norm_eq_one_of_mem_rootsOfUnity
      ((LocalFiniteSums.chi (σ := σ) p).apply_mem_rootsOfUnity v)
    simpa only [MulChar.coe_equivToUnitHom] using h.le
  · simp [MulChar.map_nonunit _ hu]

lemma norm_W_le (p : LocalFiniteSums.ExteriorPrime A) (u : A.R) (w : ℂ) :
    ‖CorrectionFactors.W (σ := σ) p u w‖ ≤ LocalFiniteSums.Q p ^ (-w.re) := by
  unfold CorrectionFactors.W
  rw [norm_mul, norm_qPower_rpow]
  simp only [Complex.neg_re]
  exact mul_le_of_le_one_left (Real.rpow_nonneg (Q_pos p).le _) (chi_norm_le p u)

lemma eta_norm_le (p : LocalFiniteSums.ExteriorPrime A) : ‖η p.val.asIdeal‖ ≤ 1 := by
  by_cases h : η p.val.asIdeal = 0
  · simp [h]
  · exact (RayClassBridge.rayClassCharacter_norm_of_ne_zero F
      (primitive12_totallyComplex F A.zeta12 A.primitive_zeta12)
      A.modulus A.modulus_ne_zero η p.val.asIdeal h).le

lemma norm_D_le (p : LocalFiniteSums.ExteriorPrime A) (u : A.R) (ξ : ℂ) :
    ‖CorrectionFactors.D (σ := σ) (η := η) p u ξ‖ ≤ LocalFiniteSums.Q p ^ (-ξ.re) := by
  unfold CorrectionFactors.D
  rw [norm_mul, norm_mul, norm_star, norm_qPower_rpow]
  simp only [Complex.neg_re]
  have h := mul_le_one₀ (eta_norm_le (η := η) p) (norm_nonneg _) (chi_norm_le (σ := σ) p u)
  exact mul_le_of_le_one_left (Real.rpow_nonneg (Q_pos p).le _) h

lemma norm_E_eq (C : A.GeneralArithmeticContext σ η hS) (p : LocalFiniteSums.ExteriorPrime A)
    (ξ z : ℂ) :
    ‖CorrectionFactors.E C p ξ z‖ = LocalFiniteSums.Q p ^ (4 - 6 * ξ.re - 6 * z.re) := by
  have hθ : ‖LocalFiniteSums.vartheta C p‖ = 1 := Circle.norm_coe _
  unfold CorrectionFactors.E
  rw [norm_mul, norm_mul, norm_pow, hθ, one_pow, one_mul, norm_qPower_rpow, norm_V_eq,
    ← Real.rpow_add (Q_pos p)]
  congr 1
  simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
    sub_zero]
  ring

lemma ne_zero_of_norm_lt_one (a : ℂ) (h : ‖a‖ < 1) : 1 - a ≠ 0 := by
  intro heq
  have : a = 1 := (sub_eq_zero.mp heq).symm
  simp [this] at h

lemma rpow_le_two_inv (δ' : ℝ) (hδ : 0 < δ') (Q : ℝ) (hQ : 2 ≤ Q) (a : ℝ) (ha : a ≤ -δ') :
    Q ^ a ≤ ((2 : ℝ) ^ δ')⁻¹ := by
  calc Q ^ a ≤ Q ^ (-δ') := Real.rpow_le_rpow_of_exponent_le (by linarith) ha
    _ = (Q ^ δ')⁻¹ := Real.rpow_neg (by linarith) δ'
    _ ≤ ((2 : ℝ) ^ δ')⁻¹ := inv_anti₀ (by positivity) (Real.rpow_le_rpow (by norm_num) hQ hδ.le)

lemma inv_two_rpow_lt_one (δ' : ℝ) (hδ : 0 < δ') : ((2 : ℝ) ^ δ')⁻¹ < 1 := by
  rw [inv_lt_one₀ (by positivity)]
  exact Real.one_lt_rpow (by norm_num) hδ

lemma good_algebra (v w d e q : ℂ) (hv : 1 - v ≠ 0) (hw : 1 - w ≠ 0) (hd : 1 - d ≠ 0)
    (he : 1 - e ≠ 0) :
    (1 - v) * (1 - w) * (1 / (1 - v) + w / (1 - w) + e / (1 - e) * ((1 - q⁻¹) / (1 - v) + w)
      - d / (1 - e) * (1 + (q - 1) * w * v / (1 - v))) / (1 - d) - 1 =
    (-v * w + d * v + d * w - q * d * w * v + (q - 1) * d * w ^ 2 * v +
      e * ((1 - q⁻¹) + q⁻¹ * w - w ^ 2 + w ^ 2 * v - d)) / ((1 - e) * (1 - d)) := by
  field_simp
  ring

lemma numerator_norm_le (q : ℝ) (hq : 2 ≤ q) (v w d e : ℂ) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (hd : ‖d‖ ≤ 1) :
    ‖-v * w + d * v + d * w - (q : ℂ) * d * w * v +
      ((q : ℂ) - 1) * d * w ^ 2 * v +
      e * ((1 - (q : ℂ)⁻¹) + (q : ℂ)⁻¹ * w - w ^ 2 + w ^ 2 * v - d)‖ ≤
      ‖v‖ * ‖w‖ + ‖d‖ * ‖v‖ + ‖d‖ * ‖w‖ + 3 * (q * (‖d‖ * ‖w‖ * ‖v‖)) + 6 * ‖e‖ := by
  have hq0 : (0 : ℝ) ≤ q := by linarith
  have hqn : ‖(q : ℂ)‖ = q := by simp [Complex.norm_real, abs_of_nonneg hq0]
  have hqi : ‖(q : ℂ)⁻¹‖ ≤ 1 := by
    rw [norm_inv, hqn]; exact inv_le_one_of_one_le₀ (by linarith)
  have hqm : ‖(q : ℂ) - 1‖ ≤ 2 * q := by
    have h := norm_sub_le (q : ℂ) 1
    rw [hqn, norm_one] at h; linarith
  have hw2 : ‖w ^ 2‖ ≤ 1 := by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg w) hw
  have hw2v : ‖w ^ 2 * v‖ ≤ 1 := by
    rw [norm_mul]; exact mul_le_one₀ hw2 (norm_nonneg _) hv
  have hB : ‖(1 - (q : ℂ)⁻¹) + (q : ℂ)⁻¹ * w - w ^ 2 + w ^ 2 * v - d‖ ≤ 6 := by
    have b1 := norm_sub_le (1 - (q : ℂ)⁻¹ + (q : ℂ)⁻¹ * w - w ^ 2 + w ^ 2 * v) d
    have b2 := norm_add_le (1 - (q : ℂ)⁻¹ + (q : ℂ)⁻¹ * w - w ^ 2) (w ^ 2 * v)
    have b3 := norm_sub_le (1 - (q : ℂ)⁻¹ + (q : ℂ)⁻¹ * w) (w ^ 2)
    have b4 := norm_add_le (1 - (q : ℂ)⁻¹) ((q : ℂ)⁻¹ * w)
    have b5 := norm_sub_le (1 : ℂ) ((q : ℂ)⁻¹)
    have b6 : ‖(q : ℂ)⁻¹ * w‖ ≤ 1 := by
      rw [norm_mul]; exact mul_le_one₀ hqi (norm_nonneg _) hw
    rw [norm_one] at b5
    linarith
  have hX : 0 ≤ ‖d‖ * ‖w‖ * ‖v‖ := by positivity
  have hP : ‖((q : ℂ) - 1) * d * w ^ 2 * v‖ ≤ 2 * (q * (‖d‖ * ‖w‖ * ‖v‖)) := by
    have h1 : ‖w ^ 2‖ ≤ ‖w‖ := by
      rw [norm_pow]; nlinarith [norm_nonneg w]
    rw [norm_mul, norm_mul, norm_mul]
    have hq1 : ‖(q : ℂ) - 1‖ ≤ 2 * q := hqm
    calc ‖(q : ℂ) - 1‖ * ‖d‖ * ‖w ^ 2‖ * ‖v‖ ≤ (2 * q) * ‖d‖ * ‖w‖ * ‖v‖ := by
          gcongr
      _ = 2 * (q * (‖d‖ * ‖w‖ * ‖v‖)) := by ring
  have hE : ‖e * ((1 - (q : ℂ)⁻¹) + (q : ℂ)⁻¹ * w - w ^ 2 + w ^ 2 * v - d)‖ ≤ 6 * ‖e‖ := by
    rw [norm_mul]
    calc ‖e‖ * ‖(1 - (q : ℂ)⁻¹) + (q : ℂ)⁻¹ * w - w ^ 2 + w ^ 2 * v - d‖ ≤ ‖e‖ * 6 :=
          mul_le_mul_of_nonneg_left hB (norm_nonneg e)
      _ = 6 * ‖e‖ := by ring
  have hmain := norm_add_le
    (-v * w + d * v + d * w - (q : ℂ) * d * w * v + ((q : ℂ) - 1) * d * w ^ 2 * v)
    (e * ((1 - (q : ℂ)⁻¹) + (q : ℂ)⁻¹ * w - w ^ 2 + w ^ 2 * v - d))
  have a1 := norm_add_le (-v * w + d * v + d * w - (q : ℂ) * d * w * v) (((q : ℂ) - 1) * d * w ^ 2 * v)
  have a2 := norm_sub_le (-v * w + d * v + d * w) ((q : ℂ) * d * w * v)
  have a3 := norm_add_le (-v * w + d * v) (d * w)
  have a4 := norm_add_le (-v * w) (d * v)
  have a5 : ‖-v * w‖ = ‖v‖ * ‖w‖ := by simp [norm_mul]
  have a6 : ‖(q : ℂ) * d * w * v‖ = q * (‖d‖ * ‖w‖ * ‖v‖) := by
    simp only [norm_mul, hqn]; ring
  have a7 : ‖d * v‖ = ‖d‖ * ‖v‖ := norm_mul _ _
  have a8 : ‖d * w‖ = ‖d‖ * ‖w‖ := norm_mul _ _
  linarith

lemma goodFactor_sub_one_eq (C : A.GeneralArithmeticContext σ η hS)
    (pr : LocalFiniteSums.ExteriorPrime A) (uu : A.R) (ξ w z : ℂ)
    (hnv : 1 - CorrectionFactors.V pr z ≠ 0)
    (hnw : 1 - CorrectionFactors.W (σ := σ) pr uu w ≠ 0)
    (hnd : 1 - CorrectionFactors.D (σ := σ) (η := η) pr uu ξ ≠ 0)
    (hne : 1 - CorrectionFactors.E C pr ξ z ≠ 0) :
    CorrectionFactors.goodFactor C pr uu ξ w z - 1 =
      (-CorrectionFactors.V pr z * CorrectionFactors.W (σ := σ) pr uu w +
        CorrectionFactors.D (σ := σ) (η := η) pr uu ξ * CorrectionFactors.V pr z +
        CorrectionFactors.D (σ := σ) (η := η) pr uu ξ * CorrectionFactors.W (σ := σ) pr uu w -
        ((LocalFiniteSums.Q pr : ℝ) : ℂ) * CorrectionFactors.D (σ := σ) (η := η) pr uu ξ *
          CorrectionFactors.W (σ := σ) pr uu w * CorrectionFactors.V pr z +
        (((LocalFiniteSums.Q pr : ℝ) : ℂ) - 1) * CorrectionFactors.D (σ := σ) (η := η) pr uu ξ *
          CorrectionFactors.W (σ := σ) pr uu w ^ 2 * CorrectionFactors.V pr z +
        CorrectionFactors.E C pr ξ z * ((1 - ((LocalFiniteSums.Q pr : ℝ) : ℂ)⁻¹) +
          ((LocalFiniteSums.Q pr : ℝ) : ℂ)⁻¹ * CorrectionFactors.W (σ := σ) pr uu w -
          CorrectionFactors.W (σ := σ) pr uu w ^ 2 +
          CorrectionFactors.W (σ := σ) pr uu w ^ 2 * CorrectionFactors.V pr z -
          CorrectionFactors.D (σ := σ) (η := η) pr uu ξ)) /
        ((1 - CorrectionFactors.E C pr ξ z) * (1 - CorrectionFactors.D (σ := σ) (η := η) pr uu ξ)) := by
  unfold CorrectionFactors.goodFactor CorrectionFactors.goodRational
  exact good_algebra _ _ _ _ _ hnv hnw hnd hne

lemma good_bound (C : A.GeneralArithmeticContext σ η hS) (pr : LocalFiniteSums.ExteriorPrime A)
    (uu : A.R) (ξ w z : ℂ) (ρ : ℝ) (hρ : ρ < 1)
    (hv : LocalFiniteSums.Q pr ^ (-(6 * z.re)) ≤ ρ)
    (hw : LocalFiniteSums.Q pr ^ (-w.re) ≤ ρ)
    (hd : LocalFiniteSums.Q pr ^ (-ξ.re) ≤ ρ)
    (he : LocalFiniteSums.Q pr ^ (4 - 6 * ξ.re - 6 * z.re) ≤ ρ) :
    ‖CorrectionFactors.goodFactor C pr uu ξ w z - 1‖ ≤
      6 / ((1 - ρ) * (1 - ρ)) *
        (LocalFiniteSums.Q pr ^ (-(6 * z.re)) * LocalFiniteSums.Q pr ^ (-w.re) +
          LocalFiniteSums.Q pr ^ (-ξ.re) * LocalFiniteSums.Q pr ^ (-(6 * z.re)) +
          LocalFiniteSums.Q pr ^ (-ξ.re) * LocalFiniteSums.Q pr ^ (-w.re) +
          LocalFiniteSums.Q pr * (LocalFiniteSums.Q pr ^ (-ξ.re) * LocalFiniteSums.Q pr ^ (-w.re) *
            LocalFiniteSums.Q pr ^ (-(6 * z.re))) +
          LocalFiniteSums.Q pr ^ (4 - 6 * ξ.re - 6 * z.re)) := by
  have hQ2 := Q_ge_two pr
  have hQ0 := Q_pos pr
  have hq0 : (0 : ℝ) ≤ LocalFiniteSums.Q pr := hQ0.le
  have hpow : ∀ a : ℝ, 0 ≤ LocalFiniteSums.Q pr ^ a := fun a => Real.rpow_nonneg hq0 a
  have hvn := norm_V_eq pr z
  have hwn := norm_W_le (σ := σ) (A := A) pr uu w
  have hdn := norm_D_le (σ := σ) (η := η) pr uu ξ
  have hen := norm_E_eq C pr ξ z
  have hvn1 : ‖CorrectionFactors.V pr z‖ ≤ ρ := hvn.le.trans hv
  have hwn1 : ‖CorrectionFactors.W (σ := σ) pr uu w‖ ≤ ρ := hwn.trans hw
  have hdn1 : ‖CorrectionFactors.D (σ := σ) (η := η) pr uu ξ‖ ≤ ρ := hdn.trans hd
  have hen1 : ‖CorrectionFactors.E C pr ξ z‖ ≤ ρ := hen.le.trans he
  have hρ0 : 0 < 1 - ρ := by linarith
  have hnv : 1 - CorrectionFactors.V pr z ≠ 0 :=
    ne_zero_of_norm_lt_one _ (lt_of_le_of_lt hvn1 hρ)
  have hnw : 1 - CorrectionFactors.W (σ := σ) pr uu w ≠ 0 :=
    ne_zero_of_norm_lt_one _ (lt_of_le_of_lt hwn1 hρ)
  have hnd : 1 - CorrectionFactors.D (σ := σ) (η := η) pr uu ξ ≠ 0 :=
    ne_zero_of_norm_lt_one _ (lt_of_le_of_lt hdn1 hρ)
  have hne : 1 - CorrectionFactors.E C pr ξ z ≠ 0 :=
    ne_zero_of_norm_lt_one _ (lt_of_le_of_lt hen1 hρ)
  rw [goodFactor_sub_one_eq C pr uu ξ w z hnv hnw hnd hne, norm_div, norm_mul]
  have hN := numerator_norm_le (LocalFiniteSums.Q pr) hQ2 (CorrectionFactors.V pr z)
    (CorrectionFactors.W (σ := σ) pr uu w) (CorrectionFactors.D (σ := σ) (η := η) pr uu ξ)
    (CorrectionFactors.E C pr ξ z) (by linarith) (by linarith) (by linarith)
  have t1 : ‖CorrectionFactors.V pr z‖ * ‖CorrectionFactors.W (σ := σ) pr uu w‖ ≤
      LocalFiniteSums.Q pr ^ (-(6 * z.re)) * LocalFiniteSums.Q pr ^ (-w.re) := by
    rw [hvn]; exact mul_le_mul_of_nonneg_left hwn (hpow _)
  have t2 : ‖CorrectionFactors.D (σ := σ) (η := η) pr uu ξ‖ * ‖CorrectionFactors.V pr z‖ ≤
      LocalFiniteSums.Q pr ^ (-ξ.re) * LocalFiniteSums.Q pr ^ (-(6 * z.re)) := by
    rw [hvn]; exact mul_le_mul_of_nonneg_right hdn (hpow _)
  have t3 : ‖CorrectionFactors.D (σ := σ) (η := η) pr uu ξ‖ *
      ‖CorrectionFactors.W (σ := σ) pr uu w‖ ≤
      LocalFiniteSums.Q pr ^ (-ξ.re) * LocalFiniteSums.Q pr ^ (-w.re) :=
    mul_le_mul hdn hwn (norm_nonneg _) (hpow _)
  have t4 : LocalFiniteSums.Q pr * (‖CorrectionFactors.D (σ := σ) (η := η) pr uu ξ‖ *
      ‖CorrectionFactors.W (σ := σ) pr uu w‖ * ‖CorrectionFactors.V pr z‖) ≤
      LocalFiniteSums.Q pr * (LocalFiniteSums.Q pr ^ (-ξ.re) * LocalFiniteSums.Q pr ^ (-w.re) *
        LocalFiniteSums.Q pr ^ (-(6 * z.re))) := by
    apply mul_le_mul_of_nonneg_left _ hq0
    rw [hvn]
    exact mul_le_mul t3 (le_refl _) (hpow _) (mul_nonneg (hpow _) (hpow _))
  have t5 : ‖CorrectionFactors.E C pr ξ z‖ ≤ LocalFiniteSums.Q pr ^ (4 - 6 * ξ.re - 6 * z.re) :=
    hen.le
  have n1 := mul_nonneg (hpow (-(6 * z.re))) (hpow (-w.re))
  have n2 := mul_nonneg (hpow (-ξ.re)) (hpow (-(6 * z.re)))
  have n3 := mul_nonneg (hpow (-ξ.re)) (hpow (-w.re))
  have n4 := mul_nonneg hq0 (mul_nonneg (mul_nonneg (hpow (-ξ.re)) (hpow (-w.re)))
    (hpow (-(6 * z.re))))
  have n5 := hpow (4 - 6 * ξ.re - 6 * z.re)
  have hNS : ‖-CorrectionFactors.V pr z * CorrectionFactors.W (σ := σ) pr uu w +
        CorrectionFactors.D (σ := σ) (η := η) pr uu ξ * CorrectionFactors.V pr z +
        CorrectionFactors.D (σ := σ) (η := η) pr uu ξ * CorrectionFactors.W (σ := σ) pr uu w -
        ((LocalFiniteSums.Q pr : ℝ) : ℂ) * CorrectionFactors.D (σ := σ) (η := η) pr uu ξ *
          CorrectionFactors.W (σ := σ) pr uu w * CorrectionFactors.V pr z +
        (((LocalFiniteSums.Q pr : ℝ) : ℂ) - 1) * CorrectionFactors.D (σ := σ) (η := η) pr uu ξ *
          CorrectionFactors.W (σ := σ) pr uu w ^ 2 * CorrectionFactors.V pr z +
        CorrectionFactors.E C pr ξ z * ((1 - ((LocalFiniteSums.Q pr : ℝ) : ℂ)⁻¹) +
          ((LocalFiniteSums.Q pr : ℝ) : ℂ)⁻¹ * CorrectionFactors.W (σ := σ) pr uu w -
          CorrectionFactors.W (σ := σ) pr uu w ^ 2 +
          CorrectionFactors.W (σ := σ) pr uu w ^ 2 * CorrectionFactors.V pr z -
          CorrectionFactors.D (σ := σ) (η := η) pr uu ξ)‖ ≤
      6 * (LocalFiniteSums.Q pr ^ (-(6 * z.re)) * LocalFiniteSums.Q pr ^ (-w.re) +
          LocalFiniteSums.Q pr ^ (-ξ.re) * LocalFiniteSums.Q pr ^ (-(6 * z.re)) +
          LocalFiniteSums.Q pr ^ (-ξ.re) * LocalFiniteSums.Q pr ^ (-w.re) +
          LocalFiniteSums.Q pr * (LocalFiniteSums.Q pr ^ (-ξ.re) * LocalFiniteSums.Q pr ^ (-w.re) *
            LocalFiniteSums.Q pr ^ (-(6 * z.re))) +
          LocalFiniteSums.Q pr ^ (4 - 6 * ξ.re - 6 * z.re)) := by
    linarith
  have hA : 1 - ρ ≤ ‖1 - CorrectionFactors.E C pr ξ z‖ := by
    have := norm_sub_norm_le (1 : ℂ) (CorrectionFactors.E C pr ξ z)
    rw [norm_one] at this; linarith
  have hB : 1 - ρ ≤ ‖1 - CorrectionFactors.D (σ := σ) (η := η) pr uu ξ‖ := by
    have := norm_sub_norm_le (1 : ℂ) (CorrectionFactors.D (σ := σ) (η := η) pr uu ξ)
    rw [norm_one] at this; linarith
  have hS0 : 0 ≤ LocalFiniteSums.Q pr ^ (-(6 * z.re)) * LocalFiniteSums.Q pr ^ (-w.re) +
          LocalFiniteSums.Q pr ^ (-ξ.re) * LocalFiniteSums.Q pr ^ (-(6 * z.re)) +
          LocalFiniteSums.Q pr ^ (-ξ.re) * LocalFiniteSums.Q pr ^ (-w.re) +
          LocalFiniteSums.Q pr * (LocalFiniteSums.Q pr ^ (-ξ.re) * LocalFiniteSums.Q pr ^ (-w.re) *
            LocalFiniteSums.Q pr ^ (-(6 * z.re))) +
          LocalFiniteSums.Q pr ^ (4 - 6 * ξ.re - 6 * z.re) := by linarith
  calc _ ≤ (6 * (LocalFiniteSums.Q pr ^ (-(6 * z.re)) * LocalFiniteSums.Q pr ^ (-w.re) +
          LocalFiniteSums.Q pr ^ (-ξ.re) * LocalFiniteSums.Q pr ^ (-(6 * z.re)) +
          LocalFiniteSums.Q pr ^ (-ξ.re) * LocalFiniteSums.Q pr ^ (-w.re) +
          LocalFiniteSums.Q pr * (LocalFiniteSums.Q pr ^ (-ξ.re) * LocalFiniteSums.Q pr ^ (-w.re) *
            LocalFiniteSums.Q pr ^ (-(6 * z.re))) +
          LocalFiniteSums.Q pr ^ (4 - 6 * ξ.re - 6 * z.re))) /
          ((1 - ρ) * (1 - ρ)) := by
        refine div_le_div₀ (by linarith) ?_ (mul_pos hρ0 hρ0) ?_
        · linarith
        · exact mul_le_mul hA hB hρ0.le (norm_nonneg _)
    _ = _ := by ring

end Helpers

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

theorem localFactor_sub_one_le_five_terms (δ' : ℝ) (hδ' : 0 < δ') :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : D.Row) (pr : LocalFiniteSums.ExteriorPrime D.recipe.A),
      (↑(u.toFrequency.j pr) : ℕ) = (0 : ℕ) → ∀ p ∈ OmegaStarMargin δ',
        ‖CorrectionFactors.localFactor D.context u.toFrequency pr p.1 p.2.1 p.2.2 - 1‖ ≤
          C * (LocalFiniteSums.Q pr ^ (-(6 * p.2.2.re)) * LocalFiniteSums.Q pr ^ (-p.2.1.re) +
            LocalFiniteSums.Q pr ^ (-p.1.re) * LocalFiniteSums.Q pr ^ (-(6 * p.2.2.re)) +
            LocalFiniteSums.Q pr ^ (-p.1.re) * LocalFiniteSums.Q pr ^ (-p.2.1.re) +
            LocalFiniteSums.Q pr * (LocalFiniteSums.Q pr ^ (-p.1.re) *
              LocalFiniteSums.Q pr ^ (-p.2.1.re) * LocalFiniteSums.Q pr ^ (-(6 * p.2.2.re))) +
            LocalFiniteSums.Q pr ^ (4 - 6 * p.1.re - 6 * p.2.2.re)) := by
  have hρ : ((2 : ℝ) ^ δ')⁻¹ < 1 := inv_two_rpow_lt_one δ' hδ'
  have hρ0 : 0 < 1 - ((2 : ℝ) ^ δ')⁻¹ := by linarith
  refine ⟨6 / ((1 - ((2 : ℝ) ^ δ')⁻¹) * (1 - ((2 : ℝ) ^ δ')⁻¹)),
    div_pos (by norm_num) (mul_pos hρ0 hρ0), ?_⟩
  intro u pr hj p hp
  simp only [OmegaStarMargin, Set.mem_setOf_eq] at hp
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hp
  have hQ2 := Q_ge_two pr
  unfold CorrectionFactors.localFactor
  rw [if_pos hj]
  exact good_bound D.context pr _ p.1 p.2.1 p.2.2 _ hρ
      (rpow_le_two_inv δ' hδ' _ hQ2 _ (by linarith))
      (rpow_le_two_inv δ' hδ' _ hQ2 _ (by linarith))
      (rpow_le_two_inv δ' hδ' _ hQ2 _ (by linarith))
      (rpow_le_two_inv δ' hδ' _ hQ2 _ (by linarith))

theorem localFactor_sub_one_le (δ' : ℝ) (hδ' : 0 < δ') :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      ∀ (u : D.Row) (pr : LocalFiniteSums.ExteriorPrime D.recipe.A),
        (↑(u.toFrequency.j pr) : ℕ) = (0 : ℕ) → ∀ p ∈ OmegaStarMargin δ',
          ‖CorrectionFactors.localFactor D.context u.toFrequency pr p.1 p.2.1 p.2.2 - 1‖ ≤
            C * LocalFiniteSums.Q pr ^ (-1 - δ) := by
  obtain ⟨C0, hC0, hspec⟩ := localFactor_sub_one_le_five_terms D δ' hδ'
  refine ⟨5 * C0, δ', by linarith, hδ', ?_⟩
  intro u pr hj p hp
  have hQ2 := Q_ge_two pr
  have hQ0 := Q_pos pr
  have hQ1 : (1 : ℝ) ≤ LocalFiniteSums.Q pr := by linarith
  have hm : ∀ a : ℝ, a ≤ -1 - δ' →
      LocalFiniteSums.Q pr ^ a ≤ LocalFiniteSums.Q pr ^ (-1 - δ') :=
    fun a ha => Real.rpow_le_rpow_of_exponent_le hQ1 ha
  simp only [OmegaStarMargin, Set.mem_setOf_eq] at hp
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hp
  have T1 : LocalFiniteSums.Q pr ^ (-(6 * p.2.2.re)) * LocalFiniteSums.Q pr ^ (-p.2.1.re) ≤
      LocalFiniteSums.Q pr ^ (-1 - δ') := by
    rw [← Real.rpow_add hQ0]; exact hm _ (by linarith)
  have T2 : LocalFiniteSums.Q pr ^ (-p.1.re) * LocalFiniteSums.Q pr ^ (-(6 * p.2.2.re)) ≤
      LocalFiniteSums.Q pr ^ (-1 - δ') := by
    rw [← Real.rpow_add hQ0]; exact hm _ (by linarith)
  have T3 : LocalFiniteSums.Q pr ^ (-p.1.re) * LocalFiniteSums.Q pr ^ (-p.2.1.re) ≤
      LocalFiniteSums.Q pr ^ (-1 - δ') := by
    rw [← Real.rpow_add hQ0]; exact hm _ (by linarith)
  have e4 : LocalFiniteSums.Q pr * (LocalFiniteSums.Q pr ^ (-p.1.re) *
      LocalFiniteSums.Q pr ^ (-p.2.1.re) * LocalFiniteSums.Q pr ^ (-(6 * p.2.2.re))) =
      LocalFiniteSums.Q pr ^ (1 + (-p.1.re + -p.2.1.re + -(6 * p.2.2.re))) := by
    rw [Real.rpow_add hQ0, Real.rpow_add hQ0, Real.rpow_add hQ0, Real.rpow_one]
  have T4 : LocalFiniteSums.Q pr * (LocalFiniteSums.Q pr ^ (-p.1.re) *
      LocalFiniteSums.Q pr ^ (-p.2.1.re) * LocalFiniteSums.Q pr ^ (-(6 * p.2.2.re))) ≤
      LocalFiniteSums.Q pr ^ (-1 - δ') := by
    rw [e4]; exact hm _ (by linarith)
  have T5 : LocalFiniteSums.Q pr ^ (4 - 6 * p.1.re - 6 * p.2.2.re) ≤
      LocalFiniteSums.Q pr ^ (-1 - δ') := hm _ (by linarith)
  have hS : LocalFiniteSums.Q pr ^ (-(6 * p.2.2.re)) * LocalFiniteSums.Q pr ^ (-p.2.1.re) +
      LocalFiniteSums.Q pr ^ (-p.1.re) * LocalFiniteSums.Q pr ^ (-(6 * p.2.2.re)) +
      LocalFiniteSums.Q pr ^ (-p.1.re) * LocalFiniteSums.Q pr ^ (-p.2.1.re) +
      LocalFiniteSums.Q pr * (LocalFiniteSums.Q pr ^ (-p.1.re) *
        LocalFiniteSums.Q pr ^ (-p.2.1.re) * LocalFiniteSums.Q pr ^ (-(6 * p.2.2.re))) +
      LocalFiniteSums.Q pr ^ (4 - 6 * p.1.re - 6 * p.2.2.re) ≤
      5 * LocalFiniteSums.Q pr ^ (-1 - δ') := by linarith
  have hmem : p ∈ OmegaStarMargin δ' := by
    simp only [OmegaStarMargin, Set.mem_setOf_eq]
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  calc _ ≤ C0 * (LocalFiniteSums.Q pr ^ (-(6 * p.2.2.re)) * LocalFiniteSums.Q pr ^ (-p.2.1.re) +
            LocalFiniteSums.Q pr ^ (-p.1.re) * LocalFiniteSums.Q pr ^ (-(6 * p.2.2.re)) +
            LocalFiniteSums.Q pr ^ (-p.1.re) * LocalFiniteSums.Q pr ^ (-p.2.1.re) +
            LocalFiniteSums.Q pr * (LocalFiniteSums.Q pr ^ (-p.1.re) *
              LocalFiniteSums.Q pr ^ (-p.2.1.re) * LocalFiniteSums.Q pr ^ (-(6 * p.2.2.re))) +
            LocalFiniteSums.Q pr ^ (4 - 6 * p.1.re - 6 * p.2.2.re)) :=
        hspec u pr hj p hmem
    _ ≤ C0 * (5 * LocalFiniteSums.Q pr ^ (-1 - δ')) := mul_le_mul_of_nonneg_left hS hC0.le
    _ = 5 * C0 * LocalFiniteSums.Q pr ^ (-1 - δ') := by ring

end

end DedekindZetaZeroFree.Quantitative.EulerGoodPrime

end

-- Begin source: DedekindZetaZeroFree.Moments.Probes.Poisson.Kernel
section






namespace DedekindZetaZeroFree.Quantitative.PoissonKernel

noncomputable section

open DedekindZetaZeroFree NumberField MeasureTheory
open scoped Classical

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

def rawRowFactor (u : D.Row) (ξ w z : ℂ) : ℂ :=
  comparisonEulerPoissonSeries F D.recipe.A D.recipe.probe.coefficients (FixedData.Row.u u) ξ w z

def rowFactor (u : D.Row) (ξ w z : ℂ) : ℂ :=
  D.zetaSCont (6 * z) * D.Lpsi u w / D.Llam u ξ * EulerDomain.Hu D u ξ w z

section RowFactorAux

open DedekindZetaZeroFree.MaskedHeckeMeromorphic LocalFiniteSums CorrectionFactors FrequencyCharacterMasks
open IsDedekindDomain Filter
open scoped NumberField Topology

private theorem rf_finite_prime_delete_hasSum
    (F : Type) [Field F] [NumberField F]
    (W : Ideal (𝓞 F) → ℂ) (W0 : W ⊥ = 0)
    (Wmul : ∀ a b, W (a * b) = W a * W b)
    (L : ℂ) (hW : HasSum W L) (V : Finset (HeightOneSpectrum (𝓞 F))) :
    HasSum (fun I => if ∃ v ∈ V, I ≤ v.asIdeal then 0 else W I)
      (L * ∏ v ∈ V, (1 - W v.asIdeal)) := by
  induction V using Finset.induction_on with
  | empty => simpa using hW
  | @insert p V hp ih =>
    let G : Ideal (𝓞 F) → ℂ := fun I => if ∃ v ∈ V, I ≤ v.asIdeal then 0 else W I
    have G0 : G ⊥ = 0 := by simp [G, W0]
    have Gmul (I : Ideal (𝓞 F)) : G (I * p.asIdeal) = G I * W p.asIdeal := by
      have he : (∃ v ∈ V, I * p.asIdeal ≤ v.asIdeal) ↔ ∃ v ∈ V, I ≤ v.asIdeal := by
        constructor
        · rintro ⟨v, hv, h⟩
          have hprime := Ideal.prime_of_isPrime v.ne_bot v.isPrime
          have hd : v.asIdeal ∣ I * p.asIdeal := Ideal.dvd_iff_le.mpr h
          rcases hprime.dvd_or_dvd hd with hd | hd
          · exact ⟨v, hv, Ideal.dvd_iff_le.mp hd⟩
          · have heq : v = p := HeightOneSpectrum.ext ((Ideal.IsMaximal.eq_of_le p.isMaximal (Ideal.IsMaximal.ne_top v.isMaximal) (Ideal.dvd_iff_le.mp hd)).symm)
            exact (hp (heq ▸ hv)).elim
        · rintro ⟨v, hv, h⟩
          exact ⟨v, hv, (Ideal.mul_le_left).trans h⟩
      simp only [G, he]
      split_ifs <;> simp [Wmul]
    let H : Ideal (𝓞 F) → ℂ := fun I => if I ≤ p.asIdeal then G I else 0
    have hH : HasSum H ((L * ∏ v ∈ V, (1 - W v.asIdeal)) * W p.asIdeal) := by
      have hi : Function.Injective (fun I : Ideal (𝓞 F) => I * p.asIdeal) := mul_left_injective₀ p.ne_bot
      apply (hi.hasSum_iff ?_).mp
      · have heq : H ∘ (fun I : Ideal (𝓞 F) => I * p.asIdeal) = fun I => G I * W p.asIdeal := by
          funext I
          simp [H, Function.comp_def, Ideal.mul_le_right, Gmul]
        rw [heq]
        exact ih.mul_right _
      · intro I hI
        have hn : ¬ I ≤ p.asIdeal := by
          intro h
          obtain ⟨a, ha⟩ := Ideal.dvd_iff_le.mpr h
          exact hI ⟨a, by simpa [mul_comm] using ha.symm⟩
        simp [H, hn]
    have hh := ih.sub hH
    have heq : (fun I => (if ∃ v ∈ V, I ≤ v.asIdeal then 0 else W I) - H I) =
        (fun I => if ∃ v ∈ insert p V, I ≤ v.asIdeal then 0 else W I) := by
      funext I
      by_cases hI : I ≤ p.asIdeal <;> by_cases hV : ∃ v ∈ V, I ≤ v.asIdeal <;>
        simp [H, G, hI, hV, Finset.exists_mem_insert]
    rw [heq] at hh
    convert hh using 1
    rw [Finset.prod_insert hp]
    ring

private theorem norm_power (q : ℝ) (hq : 0 < q) (s : ℂ) :
    (q : ℂ) ^ s = comparisonRealPower q s := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hq.ne')]
  rw [← Complex.ofReal_log hq.le]
  unfold comparisonRealPower
  congr 1
  ring

private theorem rf_L_eq_zeta (R : PrincipalMellin.ActualRecipe S η)
    (s : ℂ) (hs : 1 < s.re) : R.L s = InitialSeparatedEuler.zetaS R.A s := by
  let W : Ideal (𝓞 F) → ℂ := fun I => R.target I * (Ideal.absNorm I : ℂ) ^ (-s)
  have hW0 : W ⊥ = 0 := by simp [W, (R.target.eq_zero_iff' ⊥).mpr (Or.inl rfl)]
  have hWmul (a b : Ideal (𝓞 F)) : W (a*b) = W a * W b := by
    dsimp [W]
    rw [R.target.map_mul', map_mul Ideal.absNorm, Nat.cast_mul]
    have hp : ((Ideal.absNorm a : ℂ) * (Ideal.absNorm b : ℂ)) ^ (-s) =
        (Ideal.absNorm a : ℂ) ^ (-s) * (Ideal.absNorm b : ℂ) ^ (-s) := by
      exact_mod_cast Complex.mul_cpow_ofReal_nonneg
        (Nat.cast_nonneg (Ideal.absNorm a) : (0 : ℝ) ≤ Ideal.absNorm a)
        (Nat.cast_nonneg (Ideal.absNorm b) : (0 : ℝ) ≤ Ideal.absNorm b) (-s)
    rw [hp]; ring
  have hdel := rf_finite_prime_delete_hasSum F W hW0 hWmul _
    (R.continuation.series s hs) R.A.Sf
  let g : Ideal (𝓞 F) → ℂ := fun I => if ∃ v ∈ R.A.Sf, I ≤ v.asIdeal then 0 else W I
  have hg : Function.support g ⊆ {I | I ≠ ⊥ ∧ I ⊔ R.A.cS = ⊤} := by
    intro I hI
    have hi : I ≠ ⊥ := by intro h; subst I; simpa [g, W, hW0] using hI
    refine ⟨hi, ?_⟩
    apply (R.A.exterior_iff ⟨I, hi⟩).mpr
    intro v hv
    have hn : ¬ I ≤ v.asIdeal := by
      intro h
      exact hI (by simp [g, show ∃ v ∈ R.A.Sf, I ≤ v.asIdeal from ⟨v,hv,h⟩])
    by_contra ht
    have he := v.isMaximal.eq_of_le ht le_sup_right
    exact hn (by rw [he]; exact le_sup_left)
  have hext := (hasSum_subtype_iff_of_support_subset hg).mpr hdel
  have heq (I : R.A.Exterior) : g I.val = (Ideal.absNorm I.val : ℂ)^(-s) := by
    have hn : ¬ ∃ v ∈ R.A.Sf, I.val ≤ v.asIdeal := by
      rintro ⟨v,hv,h⟩
      have ht := (R.A.exterior_iff ⟨I.val,I.property.1⟩).mp I.property.2 v hv
      have : I.val ⊔ v.asIdeal ≤ v.asIdeal := sup_le h le_rfl
      rw [ht] at this
      exact v.isMaximal.ne_top (top_unique this)
    rw [show g I.val = W I.val by simp [g,hn]]
    dsimp [W]
    rw [R.probe.principal I.val I.property.1 ?_, one_mul]
    by_contra h
    obtain ⟨p,hp,hle⟩ := Ideal.exists_le_maximal (I.val ⊔ R.A.modulus) h
    have hmod : R.A.modulus ≤ p := le_sup_right.trans hle
    have hp0 : p ≠ ⊥ := ne_bot_of_le_ne_bot R.A.modulus_ne_zero hmod
    let v : HeightOneSpectrum (𝓞 F) := ⟨p,hp.isPrime,hp0⟩
    have ht := (R.A.exterior_iff ⟨I.val,I.property.1⟩).mp I.property.2 v
      (R.A.modulus_support v hmod)
    have : I.val ⊔ p ≤ p := sup_le (le_sup_left.trans hle) le_rfl
    rw [ht] at this
    exact hp.ne_top (top_unique this)
  have hres := hext.tsum_eq.symm
  simp only [Function.comp_def] at hres
  change _ = ∑' I : R.A.Exterior, g I.val at hres
  simp_rw [heq] at hres
  convert hres using 1
  · unfold PrincipalMellin.ActualRecipe.L comparisonPrincipalIncompleteL
    congr 1
    apply Finset.prod_congr rfl
    intro v hv
    dsimp [W, idealNorm]
    rw [← norm_power (Ideal.absNorm v.asIdeal : ℝ) (by
      exact_mod_cast (lt_trans Nat.zero_lt_one (NumberField.HeightOneSpectrum.one_lt_absNorm v)))]
    simp only [Complex.ofReal_natCast]
  · rfl

variable {A : SArithmeticData F} {σ : F →+* ℂ}
variable {η' : RayClassCharacter F A.modulus} {hS : A.ContainsTraceBadPlaces}
variable {C : A.GeneralArithmeticContext σ η' hS}

private lemma rf_row_matches (U : Frequency C) (s : ℂ) :
    incompleteL U .principal s = InitialSeparatedEuler.zetaS A s ∧
    incompleteL U .plus s = InitialSeparatedEuler.plusL U s ∧
    incompleteL U .minus s = InitialSeparatedEuler.minusL U s := by
  have hsupport (i : Row) : Function.support (fun I : Ideal (𝓞 F) =>
      coefficient U i I * (Ideal.absNorm I : ℂ) ^ (-s)) ⊆
      {I : Ideal (𝓞 F) | I ≠ ⊥ ∧ I ⊔ A.cS = ⊤} := by
    intro I hI
    by_contra hn
    change ¬ (I ≠ ⊥ ∧ I ⊔ A.cS = ⊤) at hn
    apply hI
    cases i <;> simp [coefficient, principalCoefficient, plusCoefficient, minusCoefficient, hn]
  have he (i : Row) := (tsum_subtype_eq_of_support_subset (hsupport i)).symm
  refine ⟨?_, ?_, ?_⟩
  · change incompleteL U .principal s = _
    rw [show incompleteL U .principal s = _ from he .principal]
    unfold InitialSeparatedEuler.zetaS
    apply tsum_congr
    intro I
    simp [coefficient, principalCoefficient, I.property.1, I.property.2]
  · change incompleteL U .plus s = _
    rw [show incompleteL U .plus s = _ from he .plus]
    unfold InitialSeparatedEuler.plusL InitialSeparatedEuler.dirichletSeries
    apply tsum_congr
    intro I
    simp [coefficient, plusCoefficient, I.property.1, I.property.2, InitialSeparatedEuler.plusL,
      InitialSeparatedEuler.dirichletSeries, ExteriorIdealEuler.summand]
  · change incompleteL U .minus s = _
    rw [show incompleteL U .minus s = _ from he .minus]
    unfold InitialSeparatedEuler.minusL InitialSeparatedEuler.dirichletSeries
    apply tsum_congr
    intro I
    simp [coefficient, plusCoefficient, minusCoefficient, I.property.1, I.property.2,
      minusExteriorCoefficient, ExteriorIdealEuler.summand]

end RowFactorAux

theorem rowFactor_eq_raw (u : D.Row) (ξ w z : ℂ) (hξ : 4 < ξ.re) (hw : 4 < w.re)
    (hz : 2 < z.re) : rowFactor D u ξ w z = rawRowFactor D u ξ w z := by
  have hξ1 : 1 < ξ.re := by linarith
  have hw1 : 1 < w.re := by linarith
  have hz1 : 1 < (6 * z).re := by simp; linarith
  have hD := DedekindZetaZeroFree.PrincipalMellinComparison.principal_arithmetic_compatibility D.recipe D.context rfl
  have hQ := InitialSeparatedEuler.initial_separated_euler_quotient u.toFrequency
    D.recipe.probe.coefficients hD ξ w z hξ hw hz
  have hL := rf_L_eq_zeta D.recipe (6 * z) hz1
  have hP : D.Lpsi u w = InitialSeparatedEuler.plusL u.toFrequency w := by
    rw [FixedData.Lpsi_eq_raw D u w hw1]
    exact (rf_row_matches u.toFrequency w).2.1
  have hM : D.Llam u ξ = InitialSeparatedEuler.minusL u.toFrequency ξ := by
    rw [FixedData.Llam_eq_raw D u ξ hξ1]
    exact (rf_row_matches u.toFrequency ξ).2.2
  unfold rowFactor rawRowFactor
  rw [show FixedData.Row.u u = u.toFrequency.u from rfl, hQ]
  unfold FixedData.zetaSCont EulerDomain.Hu CorrectionFactors.H_u
  rw [hL, hP, hM]
  ring

def kernelWith (Fu : D.Row → ℂ → ℂ → ℂ → ℂ) (u : D.Row) (ξ w z : ℂ) (Z : ℝ) : ℂ :=
  (Z : ℂ) ^ ((Scales.xExponent / 2 : ℝ) + ξ - 1 + (Scales.smoothingExponent : ℂ) * z + (Scales.yExponent : ℂ) * (w - 1)) *
    Complex.exp ((ξ + z - 1) ^ 2) * D.M z * D.W1Hat w * (D.q u : ℂ) ^ (-z) * Fu u ξ w z

def K (u : D.Row) (ξ w z : ℂ) (Z : ℝ) : ℂ := kernelWith D (rowFactor D) u ξ w z Z

def wzIntegral (u : D.Row) (ξ : ℂ) (y v Z : ℝ) : ℂ :=
  comparisonVerticalIntegral y (fun w =>
    comparisonVerticalIntegral v (fun z => K D u ξ w z Z))

def J (C : Set D.Row) (x y v Z : ℝ) : ℂ :=
  ∑ᶠ u ∈ C, comparisonVerticalIntegral x (fun ξ => wzIntegral D u ξ y v Z)

def principalRows : Set D.Row := {u | FixedData.Row.u u = 1}

def Jpr (Z : ℝ) : ℂ := J D (principalRows D) 4 4 2 Z

def dyadRows (U : ℝ) : Set D.Row := {u | U ≤ D.q u ∧ D.q u < 2 * U}

def Jdyad (U Z : ℝ) : ℂ := J D (dyadRows D U) 4 4 2 Z

def Jcentral (C : Set D.Row) (x y v T Z : ℝ) : ℂ :=
  ∑ᶠ u ∈ C, (2 * (Real.pi : ℂ))⁻¹ *
    ∫ t in Set.Icc (-T) T, wzIntegral D u ((x : ℂ) + (t : ℂ) * Complex.I) y v Z

def Jhoriz (C : Set D.Row) (sgn : ℝ) (x₀ x₁ y v T Z : ℝ) : ℂ :=
  ∑ᶠ u ∈ C, (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
    ∫ σ in x₀..x₁, wzIntegral D u ((σ : ℂ) + (sgn * T : ℝ) * Complex.I) y v Z

end

end DedekindZetaZeroFree.Quantitative.PoissonKernel

end

-- Begin source: DedekindZetaZeroFree.Moments.Principal.Contour.Kernel
section






namespace DedekindZetaZeroFree.Quantitative.PrincipalKernelDefinitions

noncomputable section

open DedekindZetaZeroFree NumberField DedekindZetaZeroFree.Quantitative.PoissonKernel
open scoped Classical

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

def rowContLocal (u : D.Row) (ξ w z : ℂ) : ℂ :=
  D.zetaSCont (6 * z) * D.Lpsi u w * EulerDomain.Hu D u ξ w z / D.Llam u ξ

def wResidueLocal (u : D.Row) (ξ z : ℂ) (Z : ℝ) : ℂ :=
  Filter.limUnder (nhdsWithin (1 : ℂ) {1}ᶜ)
    (fun w : ℂ => (w - 1) * kernelWith D (rowContLocal D) u ξ w z Z)

def zResidueLocal (u : D.Row) (ξ : ℂ) (Z : ℝ) : ℂ :=
  Filter.limUnder (nhdsWithin (1 / 6 : ℂ) {1 / 6}ᶜ)
    (fun z : ℂ => (z - 1 / 6) * wResidueLocal D u ξ z Z)

end

end DedekindZetaZeroFree.Quantitative.PrincipalKernelDefinitions

end

-- Begin source: DedekindZetaZeroFree.Moments.Probes.Poisson.AllowedRowCount
section






namespace DedekindZetaZeroFree.Quantitative.ActualRowCount

noncomputable section

open DedekindZetaZeroFree NumberField
open scoped Classical

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

theorem frequency_ext (f g : CorrectionFactors.Frequency D.context) (hu : f.u = g.u)
    (hI : f.ideal = g.ideal) : f = g := by
  obtain ⟨u, I, a, b, c⟩ := f
  obtain ⟨u', I', a', b', c'⟩ := g
  have hu' : u = u' := hu
  have hI' : I = I' := hI
  subst hu'
  subst hI'
  rfl

theorem ideal_eq_of_u_eq {r r' : D.Row} (h : r.u = r'.u) :
    r.toFrequency.ideal = r'.toFrequency.ideal := by
  apply D.recipe.A.exteriorIdealEquiv.injective
  apply Subtype.ext
  rw [D.recipe.A.exteriorIdealEquiv_apply, D.recipe.A.exteriorIdealEquiv_apply,
    ← r.toFrequency.generates.2, ← r'.toFrequency.generates.2]
  exact congrArg (fun x : D.recipe.A.R => Ideal.span {x}) h

theorem row_u_injective : Function.Injective (FixedData.Row.u (D := D)) := by
  intro r r' h
  apply FixedData.Row.ext
  exact frequency_ext D _ _ h (ideal_eq_of_u_eq D h)

theorem q_eq (r : D.Row) : D.q r = D.recipe.A.exteriorNorm r.toFrequency.ideal := by
  unfold FixedData.q
  change (Nat.card (D.recipe.A.R ⧸ Ideal.span {r.toFrequency.u}) : ℝ) = _
  rw [r.toFrequency.generates.2, D.recipe.A.exteriorResidue_card]
  rfl

theorem one_le_q (r : D.Row) : 1 ≤ D.q r := by
  rw [q_eq]
  exact idealNorm_ge_one _ r.toFrequency.ideal.property.1

def principalRow : D.Row :=
  ⟨⟨1, ⟨⊤, top_ne_bot, by simp⟩,
    ⟨one_ne_zero, by
      change Ideal.span {(1 : D.recipe.A.R)} = Ideal.map _ ⊤
      rw [Ideal.map_top, Ideal.span_singleton_one]⟩,
    by
      have h : Units.mk0 (((1 : D.recipe.A.R) : F)) (by simp) = 1 := Units.ext (by simp)
      change D.recipe.A.sClass _ ∈ _
      rw [h, map_one]
      exact one_mem _,
    by
      intro p
      have h : UniqueFactorizationMonoid.normalizedFactors (⊤ : Ideal (𝓞 F)) = 0 := by
        rw [← Ideal.one_eq_top]
        exact UniqueFactorizationMonoid.normalizedFactors_one
      change (UniqueFactorizationMonoid.normalizedFactors (⊤ : Ideal (𝓞 F))).count _ < 6
      rw [h]
      simp⟩,
    ⟨one_ne_zero, D.recipe.probe.frequencies.containsOne⟩⟩

@[simp] theorem principalRow_u : (principalRow D).u = 1 := rfl

theorem exists_principal_row : ∃ r : D.Row, r.u = 1 := ⟨principalRow D, rfl⟩

theorem principal_row_unique {r r' : D.Row} (h : r.u = 1) (h' : r'.u = 1) : r = r' :=
  row_u_injective D (h.trans h'.symm)

theorem eq_principalRow {r : D.Row} (h : r.u = 1) : r = principalRow D :=
  principal_row_unique D h rfl

theorem u_eq_one_iff {r : D.Row} : r.u = 1 ↔ r = principalRow D :=
  ⟨eq_principalRow D, fun h => by rw [h]; exact principalRow_u D⟩

theorem q_principalRow : D.q (principalRow D) = 1 := by
  rw [q_eq]
  change (Ideal.absNorm (⊤ : Ideal (𝓞 F)) : ℝ) = 1
  simp [Ideal.absNorm_top]

theorem q_eq_one_of_principal {r : D.Row} (h : r.u = 1) : D.q r = 1 := by
  rw [eq_principalRow D h]; exact q_principalRow D

theorem exists_dyad (r : D.Row) : ∃ k : ℕ, r ∈ PoissonKernel.dyadRows D ((2 : ℝ) ^ k) := by
  obtain ⟨n, h1, h2⟩ := exists_nat_pow_near (one_le_q D r) (one_lt_two : (1 : ℝ) < 2)
  refine ⟨n, h1, ?_⟩
  rw [pow_succ] at h2
  linarith

theorem univ_eq_iUnion_dyadRows :
    (Set.univ : Set D.Row) = ⋃ k : ℕ, PoissonKernel.dyadRows D ((2 : ℝ) ^ k) := by
  ext r
  simp only [Set.mem_univ, Set.mem_iUnion, true_iff]
  exact exists_dyad D r

def toProbeFrequency (r : D.Row) : PrincipalMellinComparison.Frequency D.recipe :=
  ⟨⟨r.u, r.isRep.choose⟩, r.isRep.choose_spec⟩

theorem toProbeFrequency_injective : Function.Injective (toProbeFrequency D) := by
  intro r r' h
  have := congrArg (fun x : PrincipalMellinComparison.Frequency D.recipe =>
    (x.val.val : D.recipe.A.R)) h
  exact row_u_injective D this

theorem frequencyNorm_toProbeFrequency (r : D.Row) :
    PrincipalMellinComparison.frequencyNorm D.recipe (toProbeFrequency D r) = D.q r := rfl

theorem count_nonprincipal_lt : ∃ K : ℝ, 0 < K ∧ ∀ X : ℝ, 1 ≤ X →
    {r : D.Row | r.u ≠ 1 ∧ D.q r < X}.Finite ∧
    ((Set.ncard {r : D.Row | r.u ≠ 1 ∧ D.q r < X} : ℝ) ≤ K * X) := by
  obtain ⟨K, Dy, hK, hdy, hcov⟩ :=
    PrincipalMellinComparison.NonprincipalContinuation.DetectorDyads.actual_complete_frequency_dyads
      D.recipe
  refine ⟨2 * K, by positivity, fun X hX => ?_⟩
  have hex : ∃ n : ℕ, X ≤ (2 : ℝ) ^ n := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt X (one_lt_two : (1 : ℝ) < 2)
    exact ⟨n, hn.le⟩
  obtain ⟨M, hM, hmin⟩ : ∃ M : ℕ, X ≤ (2 : ℝ) ^ M ∧ ∀ m < M, ¬ X ≤ (2 : ℝ) ^ m :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  have hM2 : (2 : ℝ) ^ M < 2 * X := by
    rcases M with _ | m
    · rw [pow_zero]; linarith
    · have h := hmin m (Nat.lt_succ_self m)
      push_neg at h
      rw [pow_succ]; linarith
  have hgeom : ∀ n : ℕ, ∑ j ∈ Finset.range n, (2 : ℝ) ^ j = 2 ^ n - 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  let T : Finset (PrincipalMellinComparison.Frequency D.recipe) :=
    (Finset.range M).biUnion Dy
  have hTcard : (T.card : ℝ) ≤ K * (2 : ℝ) ^ M := by
    calc (T.card : ℝ) ≤ ∑ j ∈ Finset.range M, ((Dy j).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ j ∈ Finset.range M, K * (2 : ℝ) ^ j := by
          apply Finset.sum_le_sum
          intro j _
          obtain ⟨_, h2⟩ := hdy j
          exact h2
      _ = K * ∑ j ∈ Finset.range M, (2 : ℝ) ^ j := by rw [Finset.mul_sum]
      _ ≤ K * (2 : ℝ) ^ M := by
          apply mul_le_mul_of_nonneg_left _ hK.le
          rw [hgeom]; linarith
  have hmaps : Set.MapsTo (toProbeFrequency D) {r : D.Row | r.u ≠ 1 ∧ D.q r < X}
      (↑T : Set (PrincipalMellinComparison.Frequency D.recipe)) := by
    intro r hr
    obtain ⟨hr1, hr2⟩ := hr
    have hne : toProbeFrequency D r ≠ PrincipalMellinComparison.principalFrequency D.recipe := by
      intro h
      apply hr1
      have := congrArg (fun x : PrincipalMellinComparison.Frequency D.recipe =>
        (x.val.val : D.recipe.A.R)) h
      exact this
    obtain ⟨j, hj⟩ := hcov _ hne
    obtain ⟨h1, _⟩ := hdy j
    obtain ⟨_, h3, _⟩ := h1 _ hj
    have hjM : j < M := by
      by_contra hcon
      push_neg at hcon
      have h4 : (2 : ℝ) ^ M ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) hcon
      have h5 : PrincipalMellinComparison.frequencyNorm D.recipe (toProbeFrequency D r) =
          D.q r := frequencyNorm_toProbeFrequency D r
      linarith
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hjM, hj⟩)
  have hinj : Set.InjOn (toProbeFrequency D) {r : D.Row | r.u ≠ 1 ∧ D.q r < X} :=
    (toProbeFrequency_injective D).injOn
  refine ⟨Set.Finite.of_injOn hmaps hinj T.finite_toSet, ?_⟩
  have hle := Set.ncard_le_ncard_of_injOn (toProbeFrequency D) hmaps hinj T.finite_toSet
  rw [Set.ncard_coe_finset] at hle
  have hle' : (Set.ncard {r : D.Row | r.u ≠ 1 ∧ D.q r < X} : ℝ) ≤ (T.card : ℝ) := by
    exact_mod_cast hle
  have h6 : K * (2 : ℝ) ^ M ≤ K * (2 * X) := mul_le_mul_of_nonneg_left hM2.le hK.le
  linarith

theorem count_lt : ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X →
    {r : D.Row | D.q r < X}.Finite ∧ ((Set.ncard {r : D.Row | D.q r < X} : ℝ) ≤ C * X) := by
  obtain ⟨K, hK, hcount⟩ := count_nonprincipal_lt D
  refine ⟨K + 1, by positivity, fun X hX => ?_⟩
  obtain ⟨hfin, hcard⟩ := hcount X hX
  have hsub : {r : D.Row | D.q r < X} ⊆
      insert (principalRow D) {r : D.Row | r.u ≠ 1 ∧ D.q r < X} := by
    intro r hr
    by_cases h : r.u = 1
    · rw [eq_principalRow D h]; exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨h, hr⟩
  have hfin' := hfin.insert (principalRow D)
  refine ⟨hfin'.subset hsub, ?_⟩
  have h1 := Set.ncard_le_ncard hsub hfin'
  have h2 := Set.ncard_insert_le (principalRow D) {r : D.Row | r.u ≠ 1 ∧ D.q r < X}
  have h3 : (Set.ncard {r : D.Row | D.q r < X} : ℝ) ≤
      (Set.ncard {r : D.Row | r.u ≠ 1 ∧ D.q r < X} : ℝ) + 1 := by
    exact_mod_cast h1.trans h2
  linarith

theorem dyadRows_finite (U : ℝ) : (PoissonKernel.dyadRows D U).Finite := by
  obtain ⟨C, hC, hcount⟩ := count_lt D
  refine ((hcount (max 1 (2 * U)) (le_max_left _ _)).1).subset ?_
  intro r hr
  exact lt_of_lt_of_le hr.2 (le_max_right _ _)

theorem dyadRows_count : ∃ C : ℝ, 0 < C ∧ ∀ U : ℝ, 1 ≤ U →
    (PoissonKernel.dyadRows D U).Finite ∧
      ((Set.ncard (PoissonKernel.dyadRows D U) : ℝ) ≤ C * U) := by
  obtain ⟨C, hC, hcount⟩ := count_lt D
  refine ⟨2 * C, by positivity, fun U hU => ⟨dyadRows_finite D U, ?_⟩⟩
  obtain ⟨hfin, hcard⟩ := hcount (2 * U) (by linarith)
  have hsub : PoissonKernel.dyadRows D U ⊆ {r : D.Row | D.q r < 2 * U} := fun r hr => hr.2
  have h1 : (Set.ncard (PoissonKernel.dyadRows D U) : ℝ) ≤
      (Set.ncard {r : D.Row | D.q r < 2 * U} : ℝ) := by
    exact_mod_cast Set.ncard_le_ncard hsub hfin
  linarith

theorem dyadRows_nonprincipal_count : ∃ C : ℝ, 0 < C ∧ ∀ U : ℝ, 1 ≤ U →
    (PoissonKernel.dyadRows D U \ PoissonKernel.principalRows D).Finite ∧
      ((Set.ncard (PoissonKernel.dyadRows D U \ PoissonKernel.principalRows D) : ℝ) ≤ C * U) := by
  obtain ⟨C, hC, hcount⟩ := dyadRows_count D
  refine ⟨C, hC, fun U hU => ?_⟩
  obtain ⟨hfin, hcard⟩ := hcount U hU
  refine ⟨hfin.subset Set.diff_subset, ?_⟩
  have h1 : (Set.ncard (PoissonKernel.dyadRows D U \ PoissonKernel.principalRows D) : ℝ) ≤
      (Set.ncard (PoissonKernel.dyadRows D U) : ℝ) := by
    exact_mod_cast Set.ncard_le_ncard Set.diff_subset hfin
  linarith

end

end DedekindZetaZeroFree.Quantitative.ActualRowCount

end

-- Begin source: DedekindZetaZeroFree.Moments.Probes.Poisson.FrequencyData
section







namespace DedekindZetaZeroFree.Quantitative.RawFixed

noncomputable section

open DedekindZetaZeroFree NumberField MeasureTheory
open DedekindZetaZeroFree.PrincipalMellinComparison
open DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation
open scoped Classical

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

structure RawPackage (R : PrincipalMellin.ActualRecipe S η) where

  C : R.A.GeneralArithmeticContext R.σ R.target R.traceBad

  U : Frequency R → AllRowEuler.InitialSeparation.RawFrequency R.A

  P : Frequency R → Detector.PrimitiveFrequencyCharacter F

  M : Frequency R → Detector.PrimitiveFrequencyCharacter F

  plus : Frequency R → ℂ → ℂ

  minus : Frequency R → ℂ → ℂ
  correction_eq : R.probe.correction = C.correction
  U_u : ∀ u : Frequency R, (U u).u = u.val.val
  deletion_finite : ∀ u : Frequency R, (RawHeckeRows.rawDeletionSet (U u)).Finite
  plus_mask : ∀ (u : Frequency R) (I : R.A.Exterior),
    AllRowEuler.InitialSeparation.plusExteriorCoefficient R.σ (U u) I =
      Detector.deletedPrimitiveIdealCoefficient F (P u) (RawHeckeRows.rawDeletionSet (U u)) I.val
  minus_mask : ∀ (u : Frequency R) (I : R.A.Exterior),
    AllRowEuler.InitialSeparation.minusExteriorCoefficient R.σ R.target (U u) I =
      Detector.deletedPrimitiveIdealCoefficient F (M u) (RawHeckeRows.rawDeletionSet (U u)) I.val
  plus_diff : ∀ u : Frequency R, ¬ (P u).character.IsPrincipal →
    DifferentiableOn ℂ (plus u) {s : ℂ | 0 < s.re}
  minus_diff : ∀ u : Frequency R, ¬ (M u).character.IsPrincipal →
    DifferentiableOn ℂ (minus u) {s : ℂ | 0 < s.re}
  plus_eq : ∀ (u : Frequency R) (s : ℂ), 1 < s.re →
    plus u s = AllRowEuler.InitialSeparation.plusL R.σ (U u) s
  minus_eq : ∀ (u : Frequency R) (s : ℂ), 1 < s.re →
    minus u s = AllRowEuler.InitialSeparation.minusL R.σ R.target (U u) s

  nonprincipal : ∀ u : Frequency R, u ≠ principalFrequency R →
    ¬ (P u).character.IsPrincipal ∧ ¬ (M u).character.IsPrincipal

theorem RawPackage.exists_at_context (R : PrincipalMellin.ActualRecipe S η)
    (C : R.A.GeneralArithmeticContext R.σ R.target R.traceBad)
    (hC : R.probe.correction = C.correction) :
    ∃ pkg : RawPackage R, pkg.C = C := by
  obtain ⟨_, U, _, hU⟩ := RawHeckeRows.actual_context_and_raw_frequencies R
  obtain ⟨P, M, hfinite, hP, hM⟩ := RawHeckeRows.actual_raw_masked_inducers R C hC U hU
  have hSD (u : Frequency R) :
      (R.A.Sf : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) ⊆
        RawHeckeRows.rawDeletionSet (U u) :=
    Set.subset_union_left
  have hplus (u : Frequency R) :=
    RawHeckeRows.deleted_exterior_series_continuation R.A (P u)
      (RawHeckeRows.rawDeletionSet (U u)) (hfinite u) (hSD u)
      (AllRowEuler.InitialSeparation.plusExteriorCoefficient R.σ (U u)) (hP u)
  have hminus (u : Frequency R) :=
    RawHeckeRows.deleted_exterior_series_continuation R.A (M u)
      (RawHeckeRows.rawDeletionSet (U u)) (hfinite u) (hSD u)
      (AllRowEuler.InitialSeparation.minusExteriorCoefficient R.σ R.target (U u)) (hM u)
  choose plus hpDiff hpEq using hplus
  choose minus hmDiff hmEq using hminus
  exact ⟨{
    C := C, U := U, P := P, M := M, plus := plus, minus := minus
    correction_eq := hC, U_u := hU, deletion_finite := hfinite
    plus_mask := hP, minus_mask := hM, plus_diff := hpDiff, minus_diff := hmDiff
    plus_eq := hpEq, minus_eq := hmEq
    nonprincipal := fun u hu =>
      RawHeckeRows.actual_raw_inducers_nonprincipal R u (U u) (hU u) hu (P u) (M u)
        (hP u) (hM u) }, rfl⟩

theorem RawPackage.exists (R : PrincipalMellin.ActualRecipe S η) : Nonempty (RawPackage R) := by
  obtain ⟨C, _, hC, _⟩ := RawHeckeRows.actual_context_and_raw_frequencies R
  obtain ⟨pkg, _⟩ := RawPackage.exists_at_context R C hC
  exact ⟨pkg⟩

namespace FixedData

variable (D : DedekindZetaZeroFree.Quantitative.FixedData S η)

def pkg : RawPackage D.recipe :=
  (RawPackage.exists_at_context D.recipe D.context rfl).choose

theorem pkg_C : (pkg D).C = D.context :=
  (RawPackage.exists_at_context D.recipe D.context rfl).choose_spec

def freq (u : D.Row) : Frequency D.recipe :=
  ⟨⟨u.toFrequency.u, (DedekindZetaZeroFree.Quantitative.FixedData.Row.u_mem_reps u).choose⟩,
    (DedekindZetaZeroFree.Quantitative.FixedData.Row.u_mem_reps u).choose_spec⟩

theorem q_eq_frequencyNorm (u : D.Row) : D.q u = frequencyNorm D.recipe (freq D u) := rfl

def rawFrequency (u : Frequency D.recipe) : AllRowEuler.InitialSeparation.RawFrequency D.recipe.A :=
  (pkg D).U u

def primPlus (u : Frequency D.recipe) : Detector.PrimitiveFrequencyCharacter F := (pkg D).P u

def primMinus (u : Frequency D.recipe) : Detector.PrimitiveFrequencyCharacter F := (pkg D).M u

theorem rawFrequency_u (u : Frequency D.recipe) : (rawFrequency D u).u = u.val.val :=
  (pkg D).U_u u

theorem rawFrequency_norm (u : Frequency D.recipe) :
    (D.recipe.A.exteriorNorm (rawFrequency D u).ideal : ℝ) = frequencyNorm D.recipe u := by
  unfold frequencyNorm FiniteTransform.exteriorNorm
  rw [← rawFrequency_u D u]
  change (D.recipe.A.exteriorNorm (rawFrequency D u).ideal : ℝ) =
    (Nat.card (D.recipe.A.R ⧸ Ideal.span {(rawFrequency D u).u}) : ℝ)
  rw [(rawFrequency D u).generates.2, D.recipe.A.exteriorResidue_card]
  rfl

def rawFactor (u : Frequency D.recipe) (ξ w z : ℂ) : ℂ :=
  D.recipe.L (6 * z) * (pkg D).plus u w *
    AllRowEuler.InitialSeparation.correctionProduct D.context (rawFrequency D u) ξ w z /
    (pkg D).minus u ξ

def rawKernel (u : Frequency D.recipe) (ξ w z : ℂ) (Z : ℝ) : ℂ :=
  (Z : ℂ) ^ ((Scales.xExponent / 2 : ℝ) + ξ - 1 + (Scales.smoothingExponent : ℂ) * z + (Scales.yExponent : ℂ) * (w - 1)) *
    Complex.exp ((ξ + z - 1) ^ 2) * D.M z * D.W1Hat w *
    (frequencyNorm D.recipe u : ℂ) ^ (-z) * rawFactor D u ξ w z

def Iz (u : Frequency D.recipe) (ξ w : ℂ) (v Z : ℝ) : ℂ :=
  comparisonVerticalIntegral v (fun z => rawKernel D u ξ w z Z)

def Iwz (u : Frequency D.recipe) (ξ : ℂ) (y v Z : ℝ) : ℂ :=
  comparisonVerticalIntegral y (fun w => Iz D u ξ w v Z)

def triple (u : Frequency D.recipe) (x y v Z : ℝ) : ℂ :=
  comparisonVerticalIntegral x (fun ξ => Iwz D u ξ y v Z)

def initialRowIntegral (u : Frequency D.recipe) (Z : ℝ) : ℂ := triple D u 4 4 2 Z

def rawExceptionalSet (ρ U : ℝ) : Set (Frequency D.recipe) :=
  {u | u ≠ principalFrequency D.recipe ∧ U ≤ frequencyNorm D.recipe u ∧
    frequencyNorm D.recipe u < 2 * U ∧
    ∃ s : ℂ, DetectorDef.IsLZero (primMinus D u) s ∧ DetectorDef.σ₀ ≤ s.re ∧
      |s.im| ≤ 4 * U ^ ρ}

theorem principal_unique {u v : Frequency D.recipe} (hu : u.val.val = 1)
    (hv : v.val.val = 1) : u = v :=
  Subtype.ext (Subtype.ext (hu.trans hv.symm))

theorem freq_principal (u : Frequency D.recipe) (hu : u.val.val = 1) :
    u = principalFrequency D.recipe :=
  principal_unique D hu rfl

theorem freq_row_principal (u : D.Row) (hu : DedekindZetaZeroFree.Quantitative.FixedData.Row.u u = 1) :
    freq D u = principalFrequency D.recipe :=
  freq_principal D _ hu

theorem prim_nonprincipal (u : Frequency D.recipe) (hu : u ≠ principalFrequency D.recipe) :
    ¬ (primPlus D u).character.IsPrincipal ∧ ¬ (primMinus D u).character.IsPrincipal :=
  (pkg D).nonprincipal u hu

end FixedData

end

end DedekindZetaZeroFree.Quantitative.RawFixed

end

-- Begin source: DedekindZetaZeroFree.Moments.Probes.Poisson.AllowedRows.LowKernel
section






namespace DedekindZetaZeroFree.Quantitative.LowRowKernelDefinitions

noncomputable section

open DedekindZetaZeroFree

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

def Iz (u : D.Row) (ξ w : ℂ) (v Z : ℝ) : ℂ :=
  comparisonVerticalIntegral v (fun z => PoissonKernel.K D u ξ w z Z)

def Iwz (u : D.Row) (ξ : ℂ) (y v Z : ℝ) : ℂ :=
  comparisonVerticalIntegral y (fun w => Iz D u ξ w v Z)

def triple (u : D.Row) (x y v Z : ℝ) : ℂ :=
  comparisonVerticalIntegral x (fun ξ => Iwz D u ξ y v Z)

def explicitFactor (u : D.Row) (ξ w z : ℂ) : ℂ :=
  D.zetaSCont (6 * z) * D.Lpsi u w * EulerDomain.Hu D u ξ w z / D.Llam u ξ

theorem explicitFactor_eq_rowFactor (u : D.Row) (ξ w z : ℂ) :
    explicitFactor D u ξ w z = PoissonKernel.rowFactor D u ξ w z := by
  unfold explicitFactor PoissonKernel.rowFactor
  ring

theorem explicitFactor_funext : explicitFactor D = PoissonKernel.rowFactor D := by
  funext u ξ w z
  exact explicitFactor_eq_rowFactor D u ξ w z

theorem K_eq_kernelWith (u : D.Row) (ξ w z : ℂ) (Z : ℝ) :
    PoissonKernel.K D u ξ w z Z = PoissonKernel.kernelWith D (explicitFactor D) u ξ w z Z := by
  rw [explicitFactor_funext]
  rfl

theorem Iz_eq_kernelWith (u : D.Row) (ξ w : ℂ) (v Z : ℝ) :
    Iz D u ξ w v Z = comparisonVerticalIntegral v
      (fun z => PoissonKernel.kernelWith D (explicitFactor D) u ξ w z Z) := by
  unfold Iz
  simp only [K_eq_kernelWith]

theorem Iwz_eq_wzIntegral (u : D.Row) (ξ : ℂ) (y v Z : ℝ) :
    Iwz D u ξ y v Z = PoissonKernel.wzIntegral D u ξ y v Z := rfl

theorem triple_eq_J (u : D.Row) (x y v Z : ℝ) :
    triple D u x y v Z = comparisonVerticalIntegral x
      (fun ξ => PoissonKernel.wzIntegral D u ξ y v Z) := rfl

end

end DedekindZetaZeroFree.Quantitative.LowRowKernelDefinitions

end

-- Begin source: DedekindZetaZeroFree.Analysis.GaussianWeightConvolution
section






namespace DedekindZetaZeroFree.Quantitative.WeightConvolution

noncomputable section

open DedekindZetaZeroFree MeasureTheory

def modelIntegrand (A k T : ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.exp (-(T + p.1) ^ 2) * (1 + |p.1|) ^ (-A) * (1 + |p.2|) ^ (-A) *
    (2 + |p.1| + |p.2| + |T|) ^ k

private def gaussPoly (M : ℕ) (u : ℝ) : ℝ := Real.exp (-u ^ 2) * (1 + |u|) ^ M

private lemma gaussPoly_integrable (M : ℕ) : Integrable (gaussPoly M) := by
  refine Integrable.mono'
    ((integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/2)).const_mul
      (Real.exp ((M:ℝ) ^ 2 / 2))) ?_ ?_
  · unfold gaussPoly; fun_prop
  · refine Filter.Eventually.of_forall (fun u => ?_)
    have hnn : 0 ≤ gaussPoly M u := by unfold gaussPoly; positivity
    rw [Real.norm_of_nonneg hnn]
    unfold gaussPoly
    have hpow : (1 + |u|) ^ M ≤ Real.exp (M * |u|) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp |u|]) M
    have hexp : Real.exp (-u ^ 2) * Real.exp (M * |u|) ≤
        Real.exp ((M:ℝ) ^ 2 / 2) * Real.exp (-(1/2) * u ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [sq_abs u, sq_nonneg (|u| - M)]
    calc Real.exp (-u ^ 2) * (1 + |u|) ^ M
        ≤ Real.exp (-u ^ 2) * Real.exp (M * |u|) :=
          mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
      _ ≤ _ := hexp

private lemma pt_bound (A k B M a b c d S : ℝ) (hk : 0 ≤ k) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hc : 1 ≤ c) (hd : 1 ≤ d) (hcda : c ≤ d * a) (hA : k + M + 2 ≤ A) (hM : k + B ≤ M)
    (hB0 : 0 ≤ B)
    (hS0 : 0 ≤ S) (hS : S ≤ 2 * a * b * c) :
    S ^ k * a ^ (-A) * b ^ (-A) ≤ 2 ^ k * d ^ M * c ^ (-B) * b ^ (-(A - k)) := by
  have hapos : 0 < a := by linarith
  have hbpos : 0 < b := by linarith
  have hcpos : 0 < c := by linarith
  have hdpos : 0 < d := by linarith
  have h1 : S ^ k ≤ 2 ^ k * a ^ k * b ^ k * c ^ k := by
    calc S ^ k ≤ (2 * a * b * c) ^ k := Real.rpow_le_rpow hS0 hS hk
      _ = 2 ^ k * a ^ k * b ^ k * c ^ k := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity)]
  have h2 : a ^ (k - A) ≤ a ^ (-M) := Real.rpow_le_rpow_of_exponent_le ha (by linarith)
  have h3 : a ^ (-M) ≤ d ^ M * c ^ (-M) := by
    have hX : 0 < c ^ M := Real.rpow_pos_of_pos hcpos M
    have hY : 0 < a ^ M := Real.rpow_pos_of_pos hapos M
    have hcM : c ^ M ≤ d ^ M * a ^ M := by
      calc c ^ M ≤ (d * a) ^ M := Real.rpow_le_rpow hcpos.le hcda (by linarith)
        _ = d ^ M * a ^ M := Real.mul_rpow hdpos.le hapos.le
    rw [Real.rpow_neg hapos.le, Real.rpow_neg hcpos.le, le_mul_inv_iff₀ hX,
      inv_mul_le_iff₀ hY]
    linarith [mul_comm (d ^ M) (a ^ M)]
  have h4 : c ^ k * c ^ (-M) = c ^ (-B) * c ^ (k - M + B) := by
    rw [← Real.rpow_add hcpos, ← Real.rpow_add hcpos]
    congr 1; ring
  have h5 : c ^ (k - M + B) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc (by linarith)
  have hcpow : 0 < c ^ (-B) := Real.rpow_pos_of_pos hcpos _
  have hA' : 0 ≤ S ^ k := Real.rpow_nonneg hS0 k
  have hEa : a ^ (k - A) = a ^ k * a ^ (-A) := by
    rw [sub_eq_add_neg, Real.rpow_add hapos]
  have hEb : b ^ (k - A) = b ^ k * b ^ (-A) := by
    rw [sub_eq_add_neg, Real.rpow_add hbpos]
  have hEb' : b ^ (-(A - k)) = b ^ (k - A) := by congr 1; ring
  have hcpos' : 0 ≤ c ^ k := Real.rpow_nonneg hcpos.le k
  have hbA : 0 ≤ b ^ (-A) := Real.rpow_nonneg hbpos.le _
  have haA : 0 ≤ a ^ (-A) := Real.rpow_nonneg hapos.le _
  have hbk : 0 ≤ b ^ k := Real.rpow_nonneg hbpos.le _
  have hak : 0 ≤ a ^ k := Real.rpow_nonneg hapos.le _
  calc S ^ k * a ^ (-A) * b ^ (-A)
      ≤ (2 ^ k * a ^ k * b ^ k * c ^ k) * a ^ (-A) * b ^ (-A) := by
        apply mul_le_mul_of_nonneg_right _ hbA
        apply mul_le_mul_of_nonneg_right h1 haA
    _ = 2 ^ k * c ^ k * (a ^ k * a ^ (-A)) * (b ^ k * b ^ (-A)) := by ring
    _ = 2 ^ k * c ^ k * a ^ (k - A) * b ^ (k - A) := by rw [hEa, hEb]
    _ ≤ 2 ^ k * c ^ k * (d ^ M * c ^ (-M)) * b ^ (k - A) := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hbpos.le _)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact h2.trans h3
    _ = 2 ^ k * d ^ M * (c ^ k * c ^ (-M)) * b ^ (k - A) := by ring
    _ = 2 ^ k * d ^ M * (c ^ (-B) * c ^ (k - M + B)) * b ^ (k - A) := by rw [h4]
    _ ≤ 2 ^ k * d ^ M * c ^ (-B) * b ^ (k - A) := by
        have : c ^ (-B) * c ^ (k - M + B) ≤ c ^ (-B) := by nlinarith
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hbpos.le _)
        exact mul_le_mul_of_nonneg_left this (by positivity)
    _ = 2 ^ k * d ^ M * c ^ (-B) * b ^ (-(A - k)) := by rw [hEb']

theorem model_decay (B k : ℝ) (hB : 0 < B) (hk : 0 ≤ k) :
    ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → ∃ C : ℝ, 0 ≤ C ∧
      (∀ T : ℝ, Integrable (modelIntegrand A k T)) ∧
      ∀ T : ℝ, ∫ p : ℝ × ℝ, modelIntegrand A k T p ≤ C * (1 + |T|) ^ (-B) := by
  obtain ⟨M, hM⟩ := exists_nat_ge (k + B)
  refine ⟨k + M + 2, fun A hA => ?_⟩
  have hgint : Integrable (fun t : ℝ => (1 + |t|) ^ (-(A - k))) := by
    have := integrable_one_add_norm (μ := volume) (E := ℝ) (r := A - k)
      (by norm_num; linarith [(Nat.cast_nonneg M : (0:ℝ) ≤ M)])
    simpa [Real.norm_eq_abs] using this
  have hfint := gaussPoly_integrable M
  have hfnn : ∀ u, 0 ≤ gaussPoly M u := fun u => by unfold gaussPoly; positivity
  have hgnn : ∀ t : ℝ, 0 ≤ (1 + |t|) ^ (-(A - k)) := fun t => by positivity
  have hmeas : ∀ T : ℝ, Measurable (modelIntegrand A k T) := fun T => by
    unfold modelIntegrand; fun_prop
  have hnn : ∀ T p, 0 ≤ modelIntegrand A k T p := fun T p => by
    unfold modelIntegrand; positivity
  have hprod : ∀ T : ℝ, Integrable (fun z : ℝ × ℝ =>
      (2 ^ k * (1 + |T|) ^ (-B)) * (gaussPoly M (T + z.1) * (1 + |z.2|) ^ (-(A - k)))) := by
    intro T
    apply Integrable.const_mul
    exact (hfint.comp_add_left T).mul_prod hgint
  have hpt : ∀ T : ℝ, ∀ p : ℝ × ℝ, modelIntegrand A k T p ≤
      (2 ^ k * (1 + |T|) ^ (-B)) * (gaussPoly M (T + p.1) * (1 + |p.2|) ^ (-(A - k))) := by
    intro T p
    have hcda : 1 + |T| ≤ (1 + |T + p.1|) * (1 + |p.1|) := by
      have h := abs_add_le (T + p.1) (-p.1)
      rw [abs_neg, show T + p.1 + -p.1 = T by ring] at h
      nlinarith [mul_nonneg (abs_nonneg (T + p.1)) (abs_nonneg p.1)]
    have hS : 2 + |p.1| + |p.2| + |T| ≤ 2 * (1 + |p.1|) * (1 + |p.2|) * (1 + |T|) := by
      nlinarith [abs_nonneg p.1, abs_nonneg p.2, abs_nonneg T, mul_nonneg (abs_nonneg p.1) (abs_nonneg p.2),
        mul_nonneg (abs_nonneg p.2) (abs_nonneg T), mul_nonneg (abs_nonneg p.1) (abs_nonneg T),
        mul_nonneg (mul_nonneg (abs_nonneg p.1) (abs_nonneg p.2)) (abs_nonneg T)]
    have key := pt_bound A k B M (1 + |p.1|) (1 + |p.2|) (1 + |T|) (1 + |T + p.1|)
      (2 + |p.1| + |p.2| + |T|) hk (by linarith [abs_nonneg p.1]) (by linarith [abs_nonneg p.2])
      (by linarith [abs_nonneg T]) (by linarith [abs_nonneg (T + p.1)]) hcda hA hM hB.le
      (by positivity) hS
    simp only [Real.rpow_natCast] at key
    have he := Real.exp_pos (-(T + p.1) ^ 2)
    unfold modelIntegrand gaussPoly
    calc Real.exp (-(T + p.1) ^ 2) * (1 + |p.1|) ^ (-A) * (1 + |p.2|) ^ (-A) *
          (2 + |p.1| + |p.2| + |T|) ^ k
        = Real.exp (-(T + p.1) ^ 2) * ((2 + |p.1| + |p.2| + |T|) ^ k * (1 + |p.1|) ^ (-A) *
          (1 + |p.2|) ^ (-A)) := by ring
      _ ≤ Real.exp (-(T + p.1) ^ 2) * (2 ^ k * (1 + |T + p.1|) ^ M * (1 + |T|) ^ (-B) *
          (1 + |p.2|) ^ (-(A - k))) := mul_le_mul_of_nonneg_left key he.le
      _ = (2 ^ k * (1 + |T|) ^ (-B)) * (Real.exp (-(T + p.1) ^ 2) * (1 + |T + p.1|) ^ M *
          (1 + |p.2|) ^ (-(A - k))) := by ring
  have hint : ∀ T : ℝ, Integrable (modelIntegrand A k T) := by
    intro T
    refine Integrable.mono' (hprod T) (hmeas T).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall (fun p => ?_)
    rw [Real.norm_of_nonneg (hnn T p)]
    exact hpt T p
  refine ⟨2 ^ k * (∫ u, gaussPoly M u) * (∫ t : ℝ, (1 + |t|) ^ (-(A - k))), ?_, hint, ?_⟩
  · exact mul_nonneg (mul_nonneg (by positivity)
      (integral_nonneg hfnn)) (integral_nonneg hgnn)
  · intro T
    have hI := integral_mono (hint T) (hprod T) (by intro p; exact hpt T p)
    have h2 : ∫ z : ℝ × ℝ, gaussPoly M (T + z.1) * (1 + |z.2|) ^ (-(A - k)) =
        (∫ v, gaussPoly M (T + v)) * ∫ t : ℝ, (1 + |t|) ^ (-(A - k)) :=
      integral_prod_mul (fun v => gaussPoly M (T + v)) (fun t : ℝ => (1 + |t|) ^ (-(A - k)))
    have h3 : ∫ v, gaussPoly M (T + v) = ∫ u, gaussPoly M u :=
      integral_add_left_eq_self (gaussPoly M) T
    rw [integral_const_mul (2 ^ k * (1 + |T|) ^ (-B)), h2, h3] at hI
    refine le_trans hI (le_of_eq ?_)
    ring

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

private lemma rpow_form (n : ℕ) (r C x : ℝ) (h : (1 + |r|) ^ n * x ≤ C) :
    x ≤ C * (1 + |r|) ^ (-(n : ℝ)) := by
  have hpos : (0 : ℝ) < 1 + |r| := by positivity
  rw [Real.rpow_neg hpos.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hpos n),
    mul_comm]
  exact h

def weightModulus (ξ : ℂ) (v y : ℝ) (p : ℝ × ℝ) : ℝ :=
  ‖Complex.exp ((ξ + ((v : ℂ) + (p.1 : ℂ) * Complex.I) - 1) ^ 2) *
    D.M ((v : ℂ) + (p.1 : ℂ) * Complex.I) * D.W1Hat ((y : ℂ) + (p.2 : ℂ) * Complex.I)‖

theorem weight_kernel_decay (a₁ b₁ a₂ b₂ x₀ x₁ : ℝ) (ha₁ : 0 < a₁) (hab₁ : a₁ ≤ b₁)
    (hab₂ : a₂ ≤ b₂) (hx : x₀ ≤ x₁) (B k : ℝ) (hB : 0 < B) (hk : 0 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : ℂ, x₀ ≤ ξ.re → ξ.re ≤ x₁ →
      ∀ v y : ℝ, a₁ ≤ v → v ≤ b₁ → a₂ ≤ y → y ≤ b₂ →
        Integrable (fun p : ℝ × ℝ =>
          weightModulus D ξ v y p * (2 + |p.1| + |p.2| + |ξ.im|) ^ k) ∧
        ∫ p : ℝ × ℝ, weightModulus D ξ v y p * (2 + |p.1| + |p.2| + |ξ.im|) ^ k
          ≤ C * (1 + |ξ.im|) ^ (-B) := by
  obtain ⟨A₀, hA₀⟩ := model_decay B k hB hk
  have hn : A₀ ≤ ((⌈A₀⌉₊ : ℕ) : ℝ) := Nat.le_ceil A₀
  obtain ⟨Cm, hCm0, hint, hbound⟩ := hA₀ ((⌈A₀⌉₊ : ℕ) : ℝ) hn
  obtain ⟨C₁, hC₁⟩ := D.M_vertical_decay a₁ b₁ ha₁ hab₁ ⌈A₀⌉₊
  obtain ⟨C₂, hC₂⟩ := D.W1Hat_vertical_decay a₂ b₂ hab₂ ⌈A₀⌉₊
  refine ⟨Real.exp ((|x₀ + a₁ - 1| + |x₁ + b₁ - 1|) ^ 2) * |C₁| * |C₂| * Cm, by positivity, ?_⟩
  intro ξ hx0 hx1 v y hv1 hv2 hy1 hy2
  have hexpb : ∀ s : ℝ, ‖Complex.exp ((ξ + ((v : ℂ) + (s : ℂ) * Complex.I) - 1) ^ 2)‖ ≤
      Real.exp ((|x₀ + a₁ - 1| + |x₁ + b₁ - 1|) ^ 2) * Real.exp (-(ξ.im + s) ^ 2) := by
    intro s
    rw [Complex.norm_exp]
    have hre : ((ξ + ((v : ℂ) + (s : ℂ) * Complex.I) - 1) ^ 2).re =
        (ξ.re + v - 1) ^ 2 - (ξ.im + s) ^ 2 := by
      simp [pow_two] <;> ring
    rw [hre, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hsq : (ξ.re + v - 1) ^ 2 ≤ (|x₀ + a₁ - 1| + |x₁ + b₁ - 1|) ^ 2 :=
      sq_le_sq' (by linarith [neg_abs_le (x₀ + a₁ - 1), abs_nonneg (x₁ + b₁ - 1)])
        (by linarith [le_abs_self (x₁ + b₁ - 1), abs_nonneg (x₀ + a₁ - 1)])
    linarith
  have hMn : ∀ s : ℝ, ‖D.M ((v : ℂ) + (s : ℂ) * Complex.I)‖ ≤
      |C₁| * (1 + |s|) ^ (-((⌈A₀⌉₊ : ℕ) : ℝ)) := by
    intro s
    have h := hC₁ ((v : ℂ) + (s : ℂ) * Complex.I) (by simpa using hv1) (by simpa using hv2)
    have h' : (1 + |s|) ^ ⌈A₀⌉₊ * ‖D.M ((v : ℂ) + (s : ℂ) * Complex.I)‖ ≤ |C₁| := by
      simpa using h.trans (le_abs_self _)
    exact rpow_form _ _ _ _ h'
  have hWn : ∀ t : ℝ, ‖D.W1Hat ((y : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      |C₂| * (1 + |t|) ^ (-((⌈A₀⌉₊ : ℕ) : ℝ)) := by
    intro t
    have h := hC₂ ((y : ℂ) + (t : ℂ) * Complex.I) (by simpa using hy1) (by simpa using hy2)
    have h' : (1 + |t|) ^ ⌈A₀⌉₊ * ‖D.W1Hat ((y : ℂ) + (t : ℂ) * Complex.I)‖ ≤ |C₂| := by
      simpa using h.trans (le_abs_self _)
    exact rpow_form _ _ _ _ h'
  have hpt : ∀ p : ℝ × ℝ,
      weightModulus D ξ v y p * (2 + |p.1| + |p.2| + |ξ.im|) ^ k ≤
        (Real.exp ((|x₀ + a₁ - 1| + |x₁ + b₁ - 1|) ^ 2) * |C₁| * |C₂|) *
          modelIntegrand ((⌈A₀⌉₊ : ℕ) : ℝ) k ξ.im p := by
    intro p
    unfold weightModulus modelIntegrand
    rw [norm_mul, norm_mul]
    have h1 := hexpb p.1
    have h2 := hMn p.1
    have h3 := hWn p.2
    have hS : 0 ≤ (2 + |p.1| + |p.2| + |ξ.im|) ^ k := by positivity
    calc ‖Complex.exp ((ξ + ((v : ℂ) + (p.1 : ℂ) * Complex.I) - 1) ^ 2)‖ *
          ‖D.M ((v : ℂ) + (p.1 : ℂ) * Complex.I)‖ *
          ‖D.W1Hat ((y : ℂ) + (p.2 : ℂ) * Complex.I)‖ * (2 + |p.1| + |p.2| + |ξ.im|) ^ k
        ≤ (Real.exp ((|x₀ + a₁ - 1| + |x₁ + b₁ - 1|) ^ 2) * Real.exp (-(ξ.im + p.1) ^ 2)) *
          (|C₁| * (1 + |p.1|) ^ (-((⌈A₀⌉₊ : ℕ) : ℝ))) *
          (|C₂| * (1 + |p.2|) ^ (-((⌈A₀⌉₊ : ℕ) : ℝ))) * (2 + |p.1| + |p.2| + |ξ.im|) ^ k := by
          gcongr
      _ = _ := by
          ring
  have hexp0 : Measurable fun p : ℝ × ℝ =>
      Complex.exp ((ξ + ((v : ℂ) + (p.1 : ℂ) * Complex.I) - 1) ^ 2) :=
    (by fun_prop : Continuous fun p : ℝ × ℝ =>
      Complex.exp ((ξ + ((v : ℂ) + (p.1 : ℂ) * Complex.I) - 1) ^ 2)).measurable
  have hMc : Continuous fun p : ℝ × ℝ => D.M ((v : ℂ) + (p.1 : ℂ) * Complex.I) :=
    D.M_differentiableOn.continuousOn.comp_continuous (by fun_prop)
      (fun p => by
        show 0 < ((v : ℂ) + (p.1 : ℂ) * Complex.I).re
        simp
        linarith)
  have hf1 : Measurable fun p : ℝ × ℝ => (y : ℂ) + (p.2 : ℂ) * Complex.I :=
    (by fun_prop : Continuous fun p : ℝ × ℝ => (y : ℂ) + (p.2 : ℂ) * Complex.I).measurable
  have hWm := (PrincipalMellinComparison.principal_real_weight_measurable D.recipe).comp hf1
  have hwm : Measurable (weightModulus D ξ v y) := by
    unfold weightModulus
    exact Measurable.norm ((hexp0.mul hMc.measurable).mul hWm)
  have hmeas : Measurable fun p : ℝ × ℝ =>
      weightModulus D ξ v y p * (2 + |p.1| + |p.2| + |ξ.im|) ^ k :=
    hwm.mul ((by fun_prop : Continuous fun p : ℝ × ℝ => 2 + |p.1| + |p.2| + |ξ.im|).measurable.pow_const k)
  have hnn : ∀ p : ℝ × ℝ, 0 ≤ weightModulus D ξ v y p * (2 + |p.1| + |p.2| + |ξ.im|) ^ k := by
    intro p
    unfold weightModulus
    positivity
  have hKint := (hint ξ.im).const_mul
    (Real.exp ((|x₀ + a₁ - 1| + |x₁ + b₁ - 1|) ^ 2) * |C₁| * |C₂|)
  have hI : Integrable (fun p : ℝ × ℝ =>
      weightModulus D ξ v y p * (2 + |p.1| + |p.2| + |ξ.im|) ^ k) := by
    refine Integrable.mono' hKint hmeas.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall (fun p => ?_)
    rw [Real.norm_of_nonneg (hnn p)]
    exact hpt p
  refine ⟨hI, ?_⟩
  calc ∫ p : ℝ × ℝ, weightModulus D ξ v y p * (2 + |p.1| + |p.2| + |ξ.im|) ^ k
      ≤ ∫ p : ℝ × ℝ, (Real.exp ((|x₀ + a₁ - 1| + |x₁ + b₁ - 1|) ^ 2) * |C₁| * |C₂|) *
          modelIntegrand ((⌈A₀⌉₊ : ℕ) : ℝ) k ξ.im p := integral_mono hI hKint hpt
    _ = (Real.exp ((|x₀ + a₁ - 1| + |x₁ + b₁ - 1|) ^ 2) * |C₁| * |C₂|) *
          ∫ p : ℝ × ℝ, modelIntegrand ((⌈A₀⌉₊ : ℕ) : ℝ) k ξ.im p := integral_const_mul _ _
    _ ≤ (Real.exp ((|x₀ + a₁ - 1| + |x₁ + b₁ - 1|) ^ 2) * |C₁| * |C₂|) *
          (Cm * (1 + |ξ.im|) ^ (-B)) :=
        mul_le_mul_of_nonneg_left (hbound _) (by positivity)
    _ = _ := by ring

theorem kernelWith_weight_eq (Fu : D.Row → ℂ → ℂ → ℂ → ℂ) (u : D.Row) (ξ w z : ℂ) (Z : ℝ) :
    PoissonKernel.kernelWith D Fu u ξ w z Z =
      (Z : ℂ) ^ ((Scales.xExponent / 2 : ℝ) + ξ - 1 + (Scales.smoothingExponent : ℂ) * z + (Scales.yExponent : ℂ) * (w - 1)) *
        (Complex.exp ((ξ + z - 1) ^ 2) * D.M z * D.W1Hat w) * (D.q u : ℂ) ^ (-z) *
          Fu u ξ w z := by
  unfold PoissonKernel.kernelWith; ring

end

end DedekindZetaZeroFree.Quantitative.WeightConvolution

end
