-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0241
public import DZ436.P0243

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Metaplectic.Kubota.LocalCoverChartTopology
section







open scoped NumberField
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.KPLocalChartTopology

noncomputable section
set_option autoImplicit false

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (v : HeightOneSpectrum (𝓞 F))

def MatrixChartDepth (m : ℕ) : Prop :=
  1 ≤ m ∧ ∀ k ∈ KPLocalCube.Gamma F v m,
    (∀ i : Fin 2, ∃ t : (KPLocalCube.LocalField F v)ˣ,
      ((t ^ 3 : (KPLocalCube.LocalField F v)ˣ) :
        KPLocalCube.LocalField F v) = k i i) ∧
    Matrix.GeneralLinearGroup.det k ∈ KPLocalCube.cubes F v

def translatedChart (m : ℕ)
    (γ : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr v))
    (k : KPLocalCube.Gamma F v m) :
    KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr v) :=
  γ * KPLocalCover.sectionMap F ζ hζ (Sum.inr v) k.val

def translatedTopology (m : ℕ) :
    TopologicalSpace (KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr v)) where
  IsOpen U := ∀ γ, IsOpen (translatedChart F ζ hζ v m γ ⁻¹' U)
  isOpen_univ := by intro γ; simp
  isOpen_inter := by
    intro U V hU hV γ
    simpa only [Set.preimage_inter] using (hU γ).inter (hV γ)
  isOpen_sUnion := by
    intro S hS γ
    rw [Set.preimage_sUnion]
    exact isOpen_biUnion (fun U hU => hS U hU γ)

theorem isOpen_iff (m : ℕ)
    (U : Set (KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr v))) :
    @IsOpen _ (translatedTopology F ζ hζ v m) U ↔
      ∀ γ, IsOpen {k : KPLocalCube.Gamma F v m |
        γ * KPLocalCover.sectionMap F ζ hζ (Sum.inr v) k.val ∈ U} := by
  rfl

set_option maxHeartbeats 500000 in

theorem translatedChart_isOpenEmbedding (m : ℕ)
    (hm : MatrixChartDepth F v m)
    (γ : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr v)) :
    letI := translatedTopology F ζ hζ v m
    Topology.IsOpenEmbedding (translatedChart F ζ hζ v m γ) := by
  set_option maxHeartbeats 800000 in
  letI := translatedTopology F ζ hζ v m
  obtain ⟨s, hs, hi, _⟩ := KPDeepRawSplitting.raw_section_splitting F ζ hζ v m
    (fun g hg h hh => KPDeepRawSplitting.sigmaTwo_eq_one_on_Gamma F ζ hζ v m hm.2 g h hg hh)
  have he : CubicCoverTranslatedCharts.topology s = translatedTopology F ζ hζ v m := by
    apply TopologicalSpace.ext
    funext U
    change (∀ g, IsOpen ((fun k => g * s k) ⁻¹' U)) =
      (∀ g, IsOpen ((fun k : KPLocalCube.Gamma F v m =>
        g * KPLocalCover.sectionMap F ζ hζ (Sum.inr v) k.val) ⁻¹' U))
    simp only [hs]
  have h := CubicCoverTranslatedCharts.isOpenEmbedding s hi γ
  rw [he] at h
  have hf : (fun k => γ * s k) = translatedChart F ζ hζ v m γ := by
    funext k
    exact congrArg (fun x => γ * x) (hs k)
  rw [hf] at h
  exact h

theorem translatedChart_homeomorphism (m : ℕ)
    (hm : MatrixChartDepth F v m)
    (γ : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr v)) :
    letI := translatedTopology F ζ hζ v m
    IsOpen (Set.range (translatedChart F ζ hζ v m γ)) ∧
      ∃ e : KPLocalCube.Gamma F v m ≃ₜ
          Set.range (translatedChart F ζ hζ v m γ),
        ∀ k, (e k).val = translatedChart F ζ hζ v m γ k := by
  letI := translatedTopology F ζ hζ v m
  have h := translatedChart_isOpenEmbedding F ζ hζ v m hm γ
  exact ⟨h.isOpen_range, h.isEmbedding.toHomeomorph, fun _ => rfl⟩

theorem finite_topological_group (m : ℕ) (hm : MatrixChartDepth F v m) :
    letI := translatedTopology F ζ hζ v m
    T2Space (KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr v)) ∧
      LocallyCompactSpace (KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr v)) ∧
      IsTopologicalGroup (KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr v)) := by
  letI := translatedTopology F ζ hζ v m
  obtain ⟨s, hs, hi, _⟩ := KPDeepRawSplitting.raw_section_splitting F ζ hζ v m
    (fun g hg h hh => KPDeepRawSplitting.sigmaTwo_eq_one_on_Gamma F ζ hζ v m hm.2 g h hg hh)
  have he : CubicCoverTranslatedCharts.topology s = translatedTopology F ζ hζ v m := by
    apply TopologicalSpace.ext
    funext U
    change (∀ g, IsOpen ((fun k => g * s k) ⁻¹' U)) =
      (∀ g, IsOpen ((fun k : KPLocalCube.Gamma F v m =>
        g * KPLocalCover.sectionMap F ζ hζ (Sum.inr v) k.val) ⁻¹' U))
    simp only [hs]
  have hgrp : IsTopologicalGroup (KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr v)) := by
    change @IsTopologicalGroup _ (translatedTopology F ζ hζ v m) _
    rw [← he]
    apply CubicCoverTranslatedCharts.topologicalGroup s hi
    intro x
    obtain ⟨r, hr, hc⟩ := KPDeepConjugationGerms.raw_extension_conjugation_near_identity
      F ζ hζ v m hm.1 hm.2 x.g
    let J := (KPLocalCube.Gamma F v r).comap (KPLocalCube.Gamma F v m).subtype
    have hJ : IsOpen (J : Set (KPLocalCube.Gamma F v m)) :=
      (KPLocalCube.Gamma_compact_open F v r (hm.1.trans hr)).2.preimage continuous_subtype_val
    let c : J → KPLocalCube.Gamma F v m := fun k =>
      ⟨x.g * k.val.val * x.g⁻¹, (hc _ k.property).1⟩
    have hcc : Continuous c := by
      apply Continuous.subtype_mk
      exact (continuous_const.mul (continuous_subtype_val.comp continuous_subtype_val)).mul continuous_const
    exact CubicCoverTranslatedCharts.conjugation_tendsto s hi x J hJ c hcc
      (fun k => by rw [hs, hs]; exact (hc _ k.property).2 x rfl)
  letI := hgrp
  have hclosed : IsClosed ({1} : Set (KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr v))) := by
    apply isOpen_compl_iff.mp
    intro g
    rw [Set.preimage_compl]
    apply isOpen_compl_iff.mpr
    have hinj := (translatedChart_isOpenEmbedding F ζ hζ v m hm g).injective
    by_cases hex : ∃ k, translatedChart F ζ hζ v m g k = 1
    · obtain ⟨k, hk⟩ := hex
      have hset : translatedChart F ζ hζ v m g ⁻¹' {1} = {k} := by
        ext j
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        exact ⟨fun hj => hinj (hj.trans hk.symm), fun hj => hj ▸ hk⟩
      rw [hset]
      exact isClosed_singleton
    · have hset : translatedChart F ζ hζ v m g ⁻¹' {1} = ∅ := by
        ext k
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        exact fun hk => hex ⟨k, hk⟩
      rw [hset]
      exact isClosed_empty
  have ht : T2Space (KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr v)) :=
    IsTopologicalGroup.t2Space_iff_one_closed.mpr hclosed
  letI := ht
  have ho := translatedChart_isOpenEmbedding F ζ hζ v m hm 1
  have hcpt : IsCompact (Set.range (translatedChart F ζ hζ v m 1)) := by
    letI : CompactSpace (KPLocalCube.Gamma F v m) :=
      isCompact_iff_compactSpace.mp (KPLocalCube.Gamma_compact_open F v m hm.1).1
    exact isCompact_range ho.continuous
  have hn : Set.range (translatedChart F ζ hζ v m 1) ∈ nhds
      (1 : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr v)) := by
    apply ho.isOpen_range.mem_nhds
    refine ⟨1, ?_⟩
    change (1 : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr v)) * 1 = 1
    exact one_mul _
  exact ⟨ht, hcpt.locallyCompactSpace_of_mem_nhds_of_group hn, hgrp⟩

theorem finite_projection (m : ℕ) (hm : MatrixChartDepth F v m) :
    letI := translatedTopology F ζ hζ v m
    IsLocalHomeomorph (KPLocalCover.projection F ζ hζ (Sum.inr v)) ∧
      ∀ g : KPLocalCover.LocalGL2 F (Sum.inr v),
        Nat.card {x : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr v) |
          KPLocalCover.projection F ζ hζ (Sum.inr v) x = g} = 3 := by
  letI := translatedTopology F ζ hζ v m
  refine ⟨?_, ?_⟩
  · intro x
    have hs := translatedChart_isOpenEmbedding F ζ hζ v m hm x
    have hb : Topology.IsOpenEmbedding
        (fun k : KPLocalCube.Gamma F v m => x.g * k.val) :=
      (Homeomorph.mulLeft x.g).isOpenEmbedding.comp
        (KPLocalCube.Gamma_compact_open F v m hm.1).2.isOpenEmbedding_subtypeVal
    have heq : KPLocalCover.projection F ζ hζ (Sum.inr v) ∘
        translatedChart F ζ hζ v m x =
        (fun k : KPLocalCube.Gamma F v m => x.g * k.val) := rfl
    have hlocal := (heq ▸ hb.isLocalHomeomorph.isLocalHomeomorphOn
      (s := Set.univ)).of_comp_right hs.isLocalHomeomorph.isLocalHomeomorphOn
    apply hlocal x
    exact ⟨1, Set.mem_univ _, by
      change x * (1 : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr v)) = x
      exact mul_one x⟩
  · intro g
    let q : {x : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr v) |
        KPLocalCover.projection F ζ hζ (Sum.inr v) x = g} ≃ rootsOfUnity 3 F := {
      toFun x := x.val.epsilon
      invFun ε := ⟨⟨g, ε⟩, rfl⟩
      left_inv := by
        rintro ⟨⟨xg, xe⟩, hx⟩
        change xg = g at hx
        subst xg
        rfl
      right_inv := fun _ => rfl
    }
    exact (Nat.card_congr q).trans (KPHilbert.primitive_three F ζ hζ).card_rootsOfUnity

theorem finite_three_sheet_trivialization (m : ℕ)
    (hm : MatrixChartDepth F v m)
    (g : KPLocalCover.LocalGL2 F (Sum.inr v)) :
    letI := translatedTopology F ζ hζ v m
    letI : TopologicalSpace (rootsOfUnity 3 F) := ⊥
    ∃ e : (rootsOfUnity 3 F × KPLocalCube.Gamma F v m) ≃ₜ
        {x : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr v) |
          x.g ∈ (fun k : KPLocalCube.Gamma F v m => g * k.val) '' Set.univ},
      ∀ ε k, (e (ε, k)).val =
        KPLocalCover.centralInjection F ζ hζ (Sum.inr v) ε *
          KPLocalCover.sectionMap F ζ hζ (Sum.inr v) g *
          KPLocalCover.sectionMap F ζ hζ (Sum.inr v) k.val := by
  letI := translatedTopology F ζ hζ v m
  letI : TopologicalSpace (rootsOfUnity 3 F) := ⊥
  letI : DiscreteTopology (rootsOfUnity 3 F) := ⟨rfl⟩
  let B := {x : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr v) |
    x.g ∈ (fun k : KPLocalCube.Gamma F v m => g * k.val) '' Set.univ}
  let a : rootsOfUnity 3 F → KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr v) :=
    fun ε => KPLocalCover.centralInjection F ζ hζ (Sum.inr v) ε *
      KPLocalCover.sectionMap F ζ hζ (Sum.inr v) g
  let f : (rootsOfUnity 3 F × KPLocalCube.Gamma F v m) → B := fun p =>
    ⟨translatedChart F ζ hζ v m (a p.1) p.2,
      ⟨p.2, Set.mem_univ _, by simp [translatedChart, a]⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨ε, k⟩ ⟨δ, l⟩ heq
      have hkl : k = l := by
        apply Subtype.ext
        apply mul_left_cancel (a := g)
        have h := congrArg (fun z : B => z.val.g) heq
        simpa [f, translatedChart, a] using h
      subst l
      have he : a ε = a δ := mul_right_cancel (congrArg Subtype.val heq)
      have hed : ε = δ := KPLocalCover.centralInjection_injective F ζ hζ (Sum.inr v)
        (mul_right_cancel he)
      exact Prod.ext hed rfl
    · rintro ⟨x, hx⟩
      obtain ⟨k, _, hk⟩ := hx
      let y := (KPLocalCover.sectionMap F ζ hζ (Sum.inr v) g)⁻¹ * x
      have hyg : y.g = k.val := by
        simp only [y, KPLocalCover.mul_g, KPLocalCover.inv_g, KPLocalCover.sectionMap_g]
        rw [← hk]
        simp only [inv_mul_cancel_left]
      refine ⟨(y.epsilon, k), ?_⟩
      apply Subtype.ext
      change a y.epsilon * KPLocalCover.sectionMap F ζ hζ (Sum.inr v) k.val = x
      rw [← hyg]
      dsimp only [a]
      rw [KPDeepConjugationGerms.central_comm F ζ hζ v,
        mul_assoc, ← KPDeepConjugationGerms.cover_eq F ζ hζ v y]
      simp only [y, mul_inv_cancel_left]
  have hfc : Continuous f := by
    apply continuous_prod_of_discrete_left.mpr
    intro ε
    exact (translatedChart_isOpenEmbedding F ζ hζ v m hm (a ε)).continuous.subtype_mk _
  have hfo : IsOpenMap f := by
    intro U hU
    have hset : f '' U = ⋃ ε : rootsOfUnity 3 F,
        (fun k => f (ε, k)) '' ((fun k => (ε, k)) ⁻¹' U) := by
      ext x
      simp only [Set.mem_image, Set.mem_iUnion, Set.mem_preimage]
      constructor
      · rintro ⟨⟨ε, k⟩, hp, hx⟩
        exact ⟨ε, k, hp, hx⟩
      · rintro ⟨ε, k, hp, hx⟩
        exact ⟨(ε, k), hp, hx⟩
    rw [hset]
    apply isOpen_iUnion
    intro ε
    have ho : IsOpenMap (fun k => f (ε, k)) :=
      (translatedChart_isOpenEmbedding F ζ hζ v m hm (a ε)).isOpenMap.subtype_mk _
    exact ho _ (hU.preimage (continuous_const.prodMk continuous_id))
  let e := (Equiv.ofBijective f hf).toHomeomorphOfContinuousOpen hfc hfo
  exact ⟨e, fun _ _ => rfl⟩

theorem finite_discrete_kernel (m : ℕ) (hm : MatrixChartDepth F v m) :
    letI := translatedTopology F ζ hζ v m
    letI : TopologicalSpace (rootsOfUnity 3 F) := ⊥
    DiscreteTopology (KPLocalCover.projection F ζ hζ (Sum.inr v)).ker ∧
      ∃ e : rootsOfUnity 3 F ≃ₜ
          (KPLocalCover.projection F ζ hζ (Sum.inr v)).ker,
        ∀ ε, (e ε).val = KPLocalCover.centralInjection F ζ hζ (Sum.inr v) ε := by
  letI := translatedTopology F ζ hζ v m
  letI : TopologicalSpace (rootsOfUnity 3 F) := ⊥
  letI : DiscreteTopology (rootsOfUnity 3 F) := ⟨rfl⟩
  letI : T2Space (KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr v)) :=
    (finite_topological_group F ζ hζ v m hm).1
  let q : rootsOfUnity 3 F ≃ (KPLocalCover.projection F ζ hζ (Sum.inr v)).ker := {
    toFun ε := ⟨KPLocalCover.centralInjection F ζ hζ (Sum.inr v) ε, rfl⟩
    invFun x := x.val.epsilon
    left_inv := fun _ => rfl
    right_inv := by
      rintro ⟨⟨g, ε⟩, hx⟩
      change g = 1 at hx
      subst g
      rfl
  }
  letI : Finite (KPLocalCover.projection F ζ hζ (Sum.inr v)).ker := Finite.of_equiv _ q
  letI : DiscreteTopology (KPLocalCover.projection F ζ hζ (Sum.inr v)).ker := inferInstance
  exact ⟨inferInstance, q.toHomeomorphOfDiscrete, fun _ => rfl⟩

private theorem Gamma_antitone {a b : ℕ} (hab : a ≤ b) :
    KPLocalCube.Gamma F v b ≤ KPLocalCube.Gamma F v a := by
  rintro _ ⟨g, hg, rfl⟩
  refine ⟨g, ?_, rfl⟩
  apply (KPLocalCube.mem_integerCongruence_iff F v a g).mpr
  intro i j
  exact Ideal.pow_le_pow_right hab
    ((KPLocalCube.mem_integerCongruence_iff F v b g).mp hg i j)

private theorem identity_continuous (m n : ℕ)
    (hm : MatrixChartDepth F v m) (hn : MatrixChartDepth F v n) :
    @Continuous _ _ (translatedTopology F ζ hζ v m) (translatedTopology F ζ hζ v n) id := by
  letI := translatedTopology F ζ hζ v m
  letI : IsTopologicalGroup (KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr v)) :=
    (finite_topological_group F ζ hζ v m hm).2.2
  let r := max m n
  let J := (KPLocalCube.Gamma F v r).comap (KPLocalCube.Gamma F v m).subtype
  have hJ : IsOpen (J : Set (KPLocalCube.Gamma F v m)) :=
    (KPLocalCube.Gamma_compact_open F v r (hm.1.trans (le_max_left _ _))).2.preimage continuous_subtype_val
  have ho := (translatedChart_isOpenEmbedding F ζ hζ v m hm 1).comp hJ.isOpenEmbedding_subtypeVal
  let f : J → KPLocalCube.Gamma F v n := fun k =>
    ⟨k.val.val, Gamma_antitone F v (le_max_right m n) k.property⟩
  have hf : Continuous f := Continuous.subtype_mk
    (continuous_subtype_val.comp continuous_subtype_val) _
  have hc : @Continuous _ _ _ (translatedTopology F ζ hζ v n)
      (translatedChart F ζ hζ v m 1 ∘ (Subtype.val : J → KPLocalCube.Gamma F v m)) := by
    letI := translatedTopology F ζ hζ v n
    have hc := (translatedChart_isOpenEmbedding F ζ hζ v n hn 1).continuous.comp hf
    have heq : translatedChart F ζ hζ v n 1 ∘ f =
        translatedChart F ζ hζ v m 1 ∘ (Subtype.val : J → KPLocalCube.Gamma F v m) := by
      funext k
      rfl
    exact heq ▸ hc
  have hcont : @ContinuousAt _ _ (translatedTopology F ζ hζ v m) (translatedTopology F ζ hζ v n)
      id 1 := by
    have ht := (@Topology.IsOpenEmbedding.continuousAt_iff _ _ _
      _ id _ _ (translatedTopology F ζ hζ v n) ho (x := (1 : J))).mp
        (@Continuous.continuousAt _ _ _ (translatedTopology F ζ hζ v n) _ (1 : J) hc)
    change @ContinuousAt _ _ (translatedTopology F ζ hζ v m) (translatedTopology F ζ hζ v n)
      id (1 * (1 : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr v))) at ht
    simpa only [one_mul] using ht
  exact @continuous_of_continuousAt_one _ (translatedTopology F ζ hζ v m) _
    (finite_topological_group F ζ hζ v m hm).2.2 _ _ _ (translatedTopology F ζ hζ v n)
    (finite_topological_group F ζ hζ v n hn).2.2.toContinuousMul _ _ (MonoidHom.id _) hcont

theorem translatedTopology_independent (m n : ℕ)
    (hm : MatrixChartDepth F v m) (hn : MatrixChartDepth F v n) :
    translatedTopology F ζ hζ v m = translatedTopology F ζ hζ v n := by
  exact le_antisymm (continuous_id_iff_le.mp (identity_continuous F ζ hζ v m n hm hn))
    (continuous_id_iff_le.mp (identity_continuous F ζ hζ v n m hn hm))

theorem deep_chart_topology :
    ∃ m : ℕ, MatrixChartDepth F v m ∧ ∀ r : ℕ, m ≤ r →
      MatrixChartDepth F v r ∧
        translatedTopology F ζ hζ v r = translatedTopology F ζ hζ v m := by
  obtain ⟨m, hm, _hcubes, hdeep⟩ := KPDeepRawSplitting.deep_raw_splitting F ζ hζ v
  have hchart : ∀ r, m ≤ r → MatrixChartDepth F v r :=
    fun r hr => ⟨hm.trans hr, (hdeep r hr).1⟩
  refine ⟨m, hchart m le_rfl, ?_⟩
  intro r hr
  exact ⟨hchart r hr, translatedTopology_independent F ζ hζ v r m
    (hchart r hr) (hchart m le_rfl)⟩

variable (w : InfinitePlace F)

def complexCoordinates : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inl w) ≃
    (KPLocalCover.LocalGL2 F (Sum.inl w) × rootsOfUnity 3 F) where
  toFun x := (x.g, x.epsilon)
  invFun x := ⟨x.1, x.2⟩
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl

def complexTopology :
    TopologicalSpace (KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inl w)) :=
  letI : TopologicalSpace (rootsOfUnity 3 F) := ⊥
  TopologicalSpace.induced (complexCoordinates F ζ hζ w) inferInstance

theorem complex_sigmaTwo_eq_one
    (g h : KPLocalCover.LocalGL2 F (Sum.inl w)) :
    KPLocalCover.sigmaTwo F ζ hζ (Sum.inl w) g h = 1 := by
  simp [KPLocalCover.sigmaTwo, KubotaElementaryLastArgument.tau,
    KPHilbert.B3, KPHilbert.B6, KPHilbert.squareToThree]

theorem complex_product_cover :
    letI := complexTopology F ζ hζ w
    letI : TopologicalSpace (rootsOfUnity 3 F) := ⊥
    ∃ e : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inl w) ≃*
        (KPLocalCover.LocalGL2 F (Sum.inl w) × rootsOfUnity 3 F),
      (∀ x, e x = (x.g, x.epsilon)) ∧
        Continuous e ∧ Continuous e.symm := by
  letI := complexTopology F ζ hζ w
  letI : TopologicalSpace (rootsOfUnity 3 F) := ⊥
  let e : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inl w) ≃*
      (KPLocalCover.LocalGL2 F (Sum.inl w) × rootsOfUnity 3 F) :=
    { complexCoordinates F ζ hζ w with
      map_mul' := by
        intro x y
        change (x.g * y.g,
          x.epsilon * y.epsilon * KPLocalCover.sigmaTwo F ζ hζ (Sum.inl w) x.g y.g) =
          (x.g * y.g, x.epsilon * y.epsilon)
        rw [complex_sigmaTwo_eq_one F ζ hζ w, mul_one] }
  have hi : Topology.IsInducing (complexCoordinates F ζ hζ w) := ⟨rfl⟩
  let h := (complexCoordinates F ζ hζ w).toHomeomorphOfIsInducing hi
  exact ⟨e, (fun _ => rfl), h.continuous, h.symm.continuous⟩

private theorem fst_localHomeomorph {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [DiscreteTopology Y] :
    IsLocalHomeomorph (Prod.fst : X × Y → X) := by
  intro p
  let e : OpenPartialHomeomorph (X × Y) X := {
    toFun := Prod.fst
    invFun := fun x => (x, p.2)
    source := {q | q.2 = p.2}
    target := Set.univ
    map_source' := fun _ _ => Set.mem_univ _
    map_target' := fun _ _ => rfl
    left_inv' := by intro q hq; exact Prod.ext rfl hq.symm
    right_inv' := fun _ _ => rfl
    continuousOn_toFun := continuous_fst.continuousOn
    continuousOn_invFun := (continuous_id.prodMk continuous_const).continuousOn
    open_source := (isOpen_discrete ({p.2} : Set Y)).preimage continuous_snd
    open_target := isOpen_univ
  }
  exact ⟨e, rfl, rfl⟩

theorem complex_topological_cover :
    letI := complexTopology F ζ hζ w
    T2Space (KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inl w)) ∧
      LocallyCompactSpace (KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inl w)) ∧
      IsTopologicalGroup (KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inl w)) ∧
      IsLocalHomeomorph (KPLocalCover.projection F ζ hζ (Sum.inl w)) ∧
      DiscreteTopology (KPLocalCover.projection F ζ hζ (Sum.inl w)).ker ∧
      ∀ g : KPLocalCover.LocalGL2 F (Sum.inl w),
        Nat.card {x : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inl w) |
          KPLocalCover.projection F ζ hζ (Sum.inl w) x = g} = 3 := by
  letI := complexTopology F ζ hζ w
  letI : TopologicalSpace (rootsOfUnity 3 F) := ⊥
  letI : DiscreteTopology (rootsOfUnity 3 F) := ⟨rfl⟩
  obtain ⟨e, he, hc, hci⟩ := complex_product_cover F ζ hζ w
  let E : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inl w) ≃ₜ*
      (KPLocalCover.LocalGL2 F (Sum.inl w) × rootsOfUnity 3 F) :=
    { e with continuous_toFun := hc, continuous_invFun := hci }
  let H := E.toHomeomorph
  letI : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) w.Completion) := by
    change LocallyCompactSpace (Fin 2 → Fin 2 → w.Completion)
    infer_instance
  letI : LocallyCompactSpace (KPLocalCover.LocalGL2 F (Sum.inl w)) :=
    Units.isClosedEmbedding_embedProduct.locallyCompactSpace
  have ht : T2Space (KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inl w)) := H.symm.t2Space
  letI := ht
  have hl : IsLocalHomeomorph (KPLocalCover.projection F ζ hζ (Sum.inl w)) := by
    have hp := fst_localHomeomorph.comp H.isLocalHomeomorph
    have heq : (Prod.fst ∘ H) = KPLocalCover.projection F ζ hζ (Sum.inl w) := by
      funext x
      exact congrArg Prod.fst (he x)
    exact heq ▸ hp
  have hk : DiscreteTopology (KPLocalCover.projection F ζ hζ (Sum.inl w)).ker := by
    haveI : Finite (KPLocalCover.projection F ζ hζ (Sum.inl w)).ker :=
      Finite.of_injective (fun x => x.val.epsilon) (by
        intro x y hxy
        apply Subtype.ext
        cases x with
        | mk x hx =>
          cases y with
          | mk y hy =>
            cases x with
            | mk xg xe =>
              cases y with
              | mk yg ye =>
                change xg = 1 at hx
                change yg = 1 at hy
                change xe = ye at hxy
                simp only [hx, hy, hxy])
    infer_instance
  refine ⟨ht, H.locallyCompactSpace_iff.mpr inferInstance,
    E.isTopologicalGroup, hl, hk, ?_⟩
  intro g
  let q : {x : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inl w) |
      KPLocalCover.projection F ζ hζ (Sum.inl w) x = g} ≃ rootsOfUnity 3 F := {
    toFun x := x.val.epsilon
    invFun ε := ⟨⟨g, ε⟩, rfl⟩
    left_inv := by
      rintro ⟨⟨xg, xe⟩, hx⟩
      change xg = g at hx
      subst xg
      rfl
    right_inv := fun _ => rfl
  }
  exact (Nat.card_congr q).trans (KPHilbert.primitive_three F ζ hζ).card_rootsOfUnity

end
end DedekindZetaZeroFree.KPLocalChartTopology

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Kubota.CentralScalarSplitting
section







open scoped NumberField
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.KPScalarSplitCentral

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (v : KPHilbert.Place F)

abbrev scalarMatrix : (KPHilbert.Completion F v)ˣ →* KPLocalCover.LocalGL2 F v :=
  Matrix.GeneralLinearGroup.scalar (Fin 2)

def scalarLift (z : (KPHilbert.Completion F v)ˣ) :
    KPLocalCover.CubicGL2Raw F ζ hζ v :=
  KPLocalCover.sectionMap F ζ hζ v (scalarMatrix F v z)

private theorem X_scalar (z : (KPHilbert.Completion F v)ˣ) :
    KubotaRankTwo.X (KPHilbert.Completion F v) (scalarMatrix F v z) = z := by
  apply Units.ext
  simp [KubotaRankTwo.X, KubotaRankTwo.x, scalarMatrix, Matrix.scalar]

private theorem X_scalar_mul (z : (KPHilbert.Completion F v)ˣ)
    (g : KPLocalCover.LocalGL2 F v) :
    KubotaRankTwo.X (KPHilbert.Completion F v) (scalarMatrix F v z * g) =
      z * KubotaRankTwo.X (KPHilbert.Completion F v) g := by
  classical
  apply Units.ext
  simp only [KubotaRankTwo.X, Units.val_mk0, Units.val_mul]
  unfold KubotaRankTwo.x
  have he (i j : Fin 2) : (scalarMatrix F v z * g) i j = (z : KPHilbert.Completion F v) * g i j := by
    fin_cases i <;> fin_cases j <;> simp [scalarMatrix, Matrix.mul_apply, Matrix.scalar]
  rw [he 1 0, he 1 1]
  simp only [mul_eq_zero, z.ne_zero, false_or]
  split_ifs <;> rfl

private theorem X_mul_scalar (z : (KPHilbert.Completion F v)ˣ)
    (g : KPLocalCover.LocalGL2 F v) :
    KubotaRankTwo.X (KPHilbert.Completion F v) (g * scalarMatrix F v z) =
      z * KubotaRankTwo.X (KPHilbert.Completion F v) g := by
  rw [← Matrix.GeneralLinearGroup.scalar_commute, X_scalar_mul]

private theorem B3_ninth (a b : (KPHilbert.Completion F v)ˣ) :
    KPHilbert.B3 F ζ hζ v a b ^ 9 = 1 := by
  apply Subtype.ext
  change (KPHilbert.B3 F ζ hζ v a b : Fˣ) ^ 9 = 1
  rw [show (9 : ℕ) = 3 * 3 from rfl, pow_mul,
    (KPHilbert.B3 F ζ hζ v a b).property, one_pow]

theorem sigmaTwo_scalar_scalar (z z' : (KPHilbert.Completion F v)ˣ) :
    KPLocalCover.sigmaTwo F ζ hζ v (scalarMatrix F v z) (scalarMatrix F v z') =
      KPHilbert.B3 F ζ hζ v z z' ^ 9 := by
  let B := KPHilbert.B3 F ζ hζ v
  obtain ⟨hL, hR, hsk, _, _, ha⟩ := KPHilbert.B3_laws F ζ hζ v
  let BL (b : (KPHilbert.Completion F v)ˣ) : (KPHilbert.Completion F v)ˣ →* rootsOfUnity 3 F :=
    { toFun := fun a => B a b
      map_one' := KubotaDefectSymbolAlgebra.one_left _ _ B hL b
      map_mul' := fun a a' => hL a a' b }
  let BR (a : (KPHilbert.Completion F v)ˣ) : (KPHilbert.Completion F v)ˣ →* rootsOfUnity 3 F :=
    { toFun := B a
      map_one' := KubotaDefectSymbolAlgebra.one_right _ _ B hR a
      map_mul' := hR a }
  have hp (a b : (KPHilbert.Completion F v)ˣ) : B (a ^ 2) (b ^ 2) = B a b ^ 4 := by
    change BL (b ^ 2) (a ^ 2) = _
    rw [map_pow]
    change (BR a (b ^ 2)) ^ 2 = _
    rw [map_pow, ← pow_mul]
    norm_num
    rfl
  have hi : B z' z⁻¹ = B z z' := by
    change BR z' z⁻¹ = _
    rw [map_inv]
    exact (hsk z z').symm
  simp only [KPLocalCover.sigmaTwo, KubotaElementaryLastArgument.tau,
    ← map_mul, X_scalar, KubotaRankTwo.det, Matrix.GeneralLinearGroup.det_scalar,
    Fintype.card_fin]
  rw [show z * z' / z = z' from by simp [mul_comm],
    show z * z' / (z' * z ^ 2) = z⁻¹ from by
      apply Units.ext
      simp only [Units.val_div_eq_div_val, Units.val_mul, Units.val_pow_eq_pow_val,
        Units.val_inv_eq_inv_val]
      field_simp]
  change B z' z⁻¹ * B (z ^ 2) (z' ^ 2) ^ 2 = _
  rw [hi, hp, ← pow_mul]
  simpa only [pow_one] using (pow_add (B z z') 1 8).symm

theorem sigmaTwo_scalar_scalar_eq_one (z z' : (KPHilbert.Completion F v)ˣ) :
    KPLocalCover.sigmaTwo F ζ hζ v (scalarMatrix F v z) (scalarMatrix F v z') = 1 := by
  rw [sigmaTwo_scalar_scalar F ζ hζ v z z']
  exact B3_ninth F ζ hζ v z z'

theorem sigmaTwo_scalar_commutator (z : (KPHilbert.Completion F v)ˣ)
    (g : KPLocalCover.LocalGL2 F v) :
    KPLocalCover.sigmaTwo F ζ hζ v (scalarMatrix F v z) g /
        KPLocalCover.sigmaTwo F ζ hζ v g (scalarMatrix F v z) =
      KPHilbert.B3 F ζ hζ v z (Matrix.GeneralLinearGroup.det g) ^ 9 := by
  let K := KPHilbert.Completion F v
  let B := KPHilbert.B3 F ζ hζ v
  obtain ⟨hL, hR, hsk, _, _, ha⟩ := KPHilbert.B3_laws F ζ hζ v
  have hi := KubotaDefectSymbolAlgebra.inv_right K (rootsOfUnity 3 F) B hR
  have hd := KubotaDefectSymbolAlgebra.div_right K (rootsOfUnity 3 F) B hR
  have hpL (a b : Kˣ) : B (a ^ 2) b = B a b ^ 2 := by
    simpa only [pow_two] using hL a a b
  have hpR (a b : Kˣ) : B a (b ^ 2) = B a b ^ 2 := by
    simpa only [pow_two] using hR a b b
  simp only [KPLocalCover.sigmaTwo, KubotaElementaryLastArgument.tau,
    X_scalar_mul, X_mul_scalar, X_scalar, KubotaRankTwo.det,
    Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin]
  rw [show z * KubotaRankTwo.X K g / z = KubotaRankTwo.X K g from by simp [mul_comm],
    show z * KubotaRankTwo.X K g / (KubotaRankTwo.X K g * z ^ 2) = z⁻¹ from by
      apply Units.ext
      simp only [Units.val_div_eq_div_val, Units.val_mul, Units.val_pow_eq_pow_val,
        Units.val_inv_eq_inv_val]
      field_simp,
    show z * KubotaRankTwo.X K g / KubotaRankTwo.X K g = z from by simp,
    show z * KubotaRankTwo.X K g / (z * Matrix.GeneralLinearGroup.det g) =
      KubotaRankTwo.X K g / Matrix.GeneralLinearGroup.det g from by
        apply Units.ext
        simp only [Units.val_div_eq_div_val, Units.val_mul]
        field_simp]
  change B (KubotaRankTwo.X K g) z⁻¹ * B (z ^ 2) (Matrix.GeneralLinearGroup.det g) ^ 2 /
    (B z (KubotaRankTwo.X K g / Matrix.GeneralLinearGroup.det g) *
      B (Matrix.GeneralLinearGroup.det g) (z ^ 2) ^ 2) = _
  rw [hi, hd, hpL, hpR]
  have hs (a b : Kˣ) : B a b = (B b a)⁻¹ := hsk a b
  rw [hs (KubotaRankTwo.X K g) z, hs (Matrix.GeneralLinearGroup.det g) z]
  simp only [inv_inv, ← pow_mul, show 2 * 2 = (4 : ℕ) by norm_num]
  apply Subtype.ext
  apply Units.ext
  simp only [Subgroup.coe_div, Subgroup.coe_mul, Subgroup.coe_pow, Subgroup.coe_inv,
    Units.val_div_eq_div_val, Units.val_mul,
    Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val]
  field_simp
  rfl

theorem sigmaTwo_scalar_commutator_eq_one (z : (KPHilbert.Completion F v)ˣ)
    (g : KPLocalCover.LocalGL2 F v) :
    KPLocalCover.sigmaTwo F ζ hζ v (scalarMatrix F v z) g /
        KPLocalCover.sigmaTwo F ζ hζ v g (scalarMatrix F v z) = 1 := by
  rw [sigmaTwo_scalar_commutator F ζ hζ v z g]
  exact B3_ninth F ζ hζ v z _

theorem scalarLift_one : scalarLift F ζ hζ v 1 = 1 := by
  change KPLocalCover.CubicGL2Raw.mk (scalarMatrix F v 1) 1 = _
  rw [map_one]
  rfl

theorem scalarLift_mul (z z' : (KPHilbert.Completion F v)ˣ) :
    scalarLift F ζ hζ v (z * z') = scalarLift F ζ hζ v z * scalarLift F ζ hζ v z' := by
  change KPLocalCover.CubicGL2Raw.mk (scalarMatrix F v (z * z')) 1 =
    KPLocalCover.CubicGL2Raw.mk (scalarMatrix F v z * scalarMatrix F v z')
      (1 * 1 * KPLocalCover.sigmaTwo F ζ hζ v (scalarMatrix F v z) (scalarMatrix F v z'))
  rw [map_mul, sigmaTwo_scalar_scalar_eq_one F ζ hζ v z z']
  simp

def scalarHom : (KPHilbert.Completion F v)ˣ →* KPLocalCover.CubicGL2Raw F ζ hζ v where
  toFun := scalarLift F ζ hζ v
  map_one' := scalarLift_one F ζ hζ v
  map_mul' := scalarLift_mul F ζ hζ v

theorem projection_scalarHom (z : (KPHilbert.Completion F v)ˣ) :
    KPLocalCover.projection F ζ hζ v (scalarHom F ζ hζ v z) = scalarMatrix F v z := by
  rfl

theorem scalarHom_range_le_center :
    (scalarHom F ζ hζ v).range ≤ Subgroup.center (KPLocalCover.CubicGL2Raw F ζ hζ v) := by
  rintro x ⟨z, rfl⟩
  rw [Subgroup.mem_center_iff]
  intro y
  have hs := div_eq_one.mp (sigmaTwo_scalar_commutator_eq_one F ζ hζ v z y.g)
  change KPLocalCover.CubicGL2Raw.mk (y.g * scalarMatrix F v z)
    (y.epsilon * 1 * KPLocalCover.sigmaTwo F ζ hζ v y.g (scalarMatrix F v z)) =
      KPLocalCover.CubicGL2Raw.mk (scalarMatrix F v z * y.g)
        (1 * y.epsilon * KPLocalCover.sigmaTwo F ζ hζ v (scalarMatrix F v z) y.g)
  rw [Matrix.GeneralLinearGroup.scalar_commute, hs]
  simp

private theorem scalar_continuous (K : Type*) [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] : Continuous (Matrix.GeneralLinearGroup.scalar (Fin 2) (R := K)) := by
  apply Units.continuous_iff.mpr
  constructor
  · apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    by_cases h : i = j
    · simpa [Matrix.scalar, Matrix.diagonal_apply, h] using (Units.continuous_val : Continuous (fun z : Kˣ => (z : K)))
    · simpa [Matrix.scalar, Matrix.diagonal_apply, h] using (continuous_const : Continuous (fun _ : Kˣ => (0 : K)))
  · change Continuous (fun z : Kˣ => ((Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹).val)
    have hinv (z : Kˣ) : (Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ =
        Matrix.GeneralLinearGroup.scalar (Fin 2) z⁻¹ := (Matrix.GeneralLinearGroup.scalar (Fin 2)).map_inv z |>.symm
    simp_rw [hinv]
    change Continuous (fun z : Kˣ => Matrix.scalar (Fin 2) ((z⁻¹ : Kˣ) : K))
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    by_cases h : i = j
    · simpa [Matrix.scalar, Matrix.diagonal_apply, h] using (Units.continuous_coe_inv : Continuous (fun z : Kˣ => (z⁻¹ : Kˣ).val))
    · simpa [Matrix.scalar, Matrix.diagonal_apply, h] using (continuous_const : Continuous (fun _ : Kˣ => (0 : K)))

private theorem scalar_range_closed (K : Type*) [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] [T2Space K] :
    IsClosed (Set.range (Matrix.GeneralLinearGroup.scalar (Fin 2) (R := K))) := by
  have he : Set.range (Matrix.GeneralLinearGroup.scalar (Fin 2) (R := K)) =
      {g | g 0 1 = 0 ∧ g 1 0 = 0 ∧ g 0 0 = g 1 1} := by
    ext g
    constructor
    · rintro ⟨z, rfl⟩
      simp [Matrix.scalar]
    · rintro ⟨h01, h10, hdiag⟩
      have hn : g 0 0 ≠ 0 := by
        intro h
        have hd := Matrix.GeneralLinearGroup.det_ne_zero g
        simp [Matrix.det_fin_two, h, h01, h10] at hd
      refine ⟨Units.mk0 (g 0 0) hn, ?_⟩
      apply Matrix.GeneralLinearGroup.ext
      intro i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.scalar, h01, h10, hdiag]
  rw [he]
  have hc (i j : Fin 2) : Continuous (fun g : Matrix.GeneralLinearGroup (Fin 2) K => g i j) := by
    have hv : Continuous (fun g : Matrix.GeneralLinearGroup (Fin 2) K => (g : Matrix (Fin 2) (Fin 2) K)) := Units.continuous_val
    exact (continuous_apply j).comp ((continuous_apply i).comp hv)
  exact (isClosed_eq (hc 0 1) continuous_const).inter
    ((isClosed_eq (hc 1 0) continuous_const).inter (isClosed_eq (hc 0 0) (hc 1 1)))

theorem finite_continuous_closed (w : HeightOneSpectrum (𝓞 F)) (m : ℕ)
    (hm : KPLocalChartTopology.MatrixChartDepth F w m) :
    letI := KPLocalChartTopology.translatedTopology F ζ hζ w m
    Continuous (scalarHom F ζ hζ (Sum.inr w)) ∧
      IsClosed (Set.range (scalarHom F ζ hζ (Sum.inr w))) := by
  letI := KPLocalChartTopology.translatedTopology F ζ hζ w m
  have ht := KPLocalChartTopology.finite_topological_group F ζ hζ w m hm
  letI := ht.1
  letI := ht.2.2
  have hs : Continuous (scalarMatrix F (Sum.inr w)) :=
    scalar_continuous (KPHilbert.Completion F (Sum.inr w))
  have hopen := (KPLocalCube.Gamma_compact_open F w m hm.1).2
  let U := scalarMatrix F (Sum.inr w) ⁻¹' (KPLocalCube.Gamma F w m : Set (KPLocalCover.LocalGL2 F (Sum.inr w)))
  have hU : IsOpen U := hopen.preimage hs
  have h1 : (1 : (KPHilbert.Completion F (Sum.inr w))ˣ) ∈ U := by
    change scalarMatrix F (Sum.inr w) 1 ∈ KPLocalCube.Gamma F w m
    rw [map_one]
    exact (KPLocalCube.Gamma F w m).one_mem
  have hchart := KPLocalChartTopology.translatedChart_isOpenEmbedding F ζ hζ w m hm 1
  have hres : Continuous (U.domRestrict (scalarHom F ζ hζ (Sum.inr w))) := by
    have hk : Continuous (fun z : U => (⟨scalarMatrix F (Sum.inr w) z.val, z.property⟩ : KPLocalCube.Gamma F w m)) :=
      (hs.comp continuous_subtype_val).subtype_mk _
    convert hchart.continuous.comp hk using 1
    ext z
    simp [KPLocalChartTopology.translatedChart, scalarHom, scalarLift]
  have hcont : Continuous (scalarHom F ζ hζ (Sum.inr w)) := by
    apply continuous_of_continuousAt_one
    apply ContinuousWithinAt.continuousAt _ (hU.mem_nhds h1)
    exact (continuousWithinAt_iff_continuousAt_domRestrict _ h1).mpr (hres.continuousAt)
  refine ⟨hcont, ?_⟩
  have hh := KPLocalChartTopology.translatedChart_homeomorphism F ζ hζ w m hm 1
  obtain ⟨e, he⟩ := hh.2
  let R := (scalarHom F ζ hζ (Sum.inr w)).range
  apply R.isClosed_of_isLocallyClosedAt (x := 1) R.one_mem
  apply isLocallyClosedAt_iff_exists_isClosed_preimage_val.mpr
  refine ⟨Set.range (KPLocalChartTopology.translatedChart F ζ hζ w m 1), hh.1.mem_nhds ?_, ?_⟩
  · refine ⟨1, ?_⟩
    simp [KPLocalChartTopology.translatedChart, KPLocalCover.sectionMap]
    rfl
  · have hp : (fun k : KPLocalCube.Gamma F w m => (e k).val) ⁻¹' (R : Set _) =
        Subtype.val ⁻¹' Set.range (scalarMatrix F (Sum.inr w)) := by
      ext k
      change (e k).val ∈ R ↔ k.val ∈ Set.range (scalarMatrix F (Sum.inr w))
      rw [he]
      simp only [KPLocalChartTopology.translatedChart, one_mul]
      constructor
      · rintro ⟨z, hz⟩
        exact ⟨z, congrArg (KPLocalCover.projection F ζ hζ (Sum.inr w)) hz⟩
      · rintro ⟨z, hz⟩
        refine ⟨z, ?_⟩
        change KPLocalCover.sectionMap F ζ hζ (Sum.inr w) (scalarMatrix F (Sum.inr w) z) = _
        rw [hz]
    have hc := (scalar_range_closed (KPHilbert.Completion F (Sum.inr w))).preimage
      (continuous_subtype_val : Continuous (Subtype.val : KPLocalCube.Gamma F w m → _))
    rw [← hp] at hc
    have himage : e '' ((fun k : KPLocalCube.Gamma F w m => (e k).val) ⁻¹' (R : Set _)) =
        Subtype.val ⁻¹' (R : Set _) := by
      ext x
      constructor
      · rintro ⟨k, hk, rfl⟩
        exact hk
      · intro hx
        refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
        simpa using hx
    rw [← himage]
    exact e.isClosedMap _ hc

theorem complex_continuous_closed (w : InfinitePlace F) :
    letI := KPLocalChartTopology.complexTopology F ζ hζ w
    Continuous (scalarHom F ζ hζ (Sum.inl w)) ∧
      IsClosed (Set.range (scalarHom F ζ hζ (Sum.inl w))) := by
  letI := KPLocalChartTopology.complexTopology F ζ hζ w
  letI : TopologicalSpace (rootsOfUnity 3 F) := ⊥
  letI : DiscreteTopology (rootsOfUnity 3 F) := ⟨rfl⟩
  have hs : Continuous (scalarMatrix F (Sum.inl w)) :=
    scalar_continuous (KPHilbert.Completion F (Sum.inl w))
  have hc : Continuous (KPLocalChartTopology.complexCoordinates F ζ hζ w) :=
    continuous_induced_dom
  constructor
  · apply continuous_induced_rng.mpr
    change Continuous (fun z : (KPHilbert.Completion F (Sum.inl w))ˣ =>
      (scalarMatrix F (Sum.inl w) z, (1 : rootsOfUnity 3 F)))
    exact hs.prodMk continuous_const
  · have hset : Set.range (scalarHom F ζ hζ (Sum.inl w)) =
        (KPLocalChartTopology.complexCoordinates F ζ hζ w) ⁻¹'
          (Set.range (scalarMatrix F (Sum.inl w)) ×ˢ {(1 : rootsOfUnity 3 F)}) := by
      ext x
      constructor
      · rintro ⟨z, rfl⟩
        exact ⟨⟨z, rfl⟩, rfl⟩
      · rintro ⟨⟨z, hg⟩, he⟩
        refine ⟨z, ?_⟩
        cases x with
        | mk g ε =>
          dsimp [KPLocalChartTopology.complexCoordinates] at hg he
          subst g
          subst ε
          rfl
    rw [hset]
    exact ((scalar_range_closed (KPHilbert.Completion F (Sum.inl w))).prod
      (isClosed_discrete {1})).preimage hc

theorem good_compact_unit_scalar (w : HeightOneSpectrum (𝓞 F))
    (hw : ringChar (KPTameCompact.O F w ⧸ KPTameCompact.p F w) ≠ 3)
    (u : (KPTameCompact.O F w)ˣ) :
    scalarHom F ζ hζ (Sum.inr w) (KPTameCompact.unitInclusion F w u) =
      KPLocalCover.CubicGL2Raw.mk
        (KPTameCompact.inclusion F w (Matrix.GeneralLinearGroup.scalar (Fin 2) u))
        (KPTameCompact.kappa F w ζ hζ (Matrix.GeneralLinearGroup.scalar (Fin 2) u)) := by
  have hk := KPTameCompact.kappa_zero F w ζ hζ (Matrix.GeneralLinearGroup.scalar (Fin 2) u) (by simp [KPTameCompact.c, Matrix.scalar])
  rw [hk]
  change KPLocalCover.CubicGL2Raw.mk _ 1 = KPLocalCover.CubicGL2Raw.mk _ 1
  congr 1
  exact (Matrix.GeneralLinearGroup.map_scalar (KPTameCompact.O F w).subtype u).symm

end
end DedekindZetaZeroFree.KPScalarSplitCentral

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Kubota.LocalRootLifts
section







open scoped NumberField
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.KPStandardLocalRootLifts

noncomputable section
set_option autoImplicit false

def lowerN (K : Type*) [Field K] (t : K) : KubotaRankTwo.GL2 K :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 0; t, 1] (by
    simp [Matrix.det_fin_two])

def weylSwap (K : Type*) [Field K] : KubotaRankTwo.GL2 K :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, 0] (by
    simp [Matrix.det_fin_two])

private theorem n_zero_matrix (K : Type*) [Field K] : KubotaRankTwo.n K 0 = 1 := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [KubotaRankTwo.n]

private theorem n_add_matrix (K : Type*) [Field K] (t u : K) :
    KubotaRankTwo.n K t * KubotaRankTwo.n K u = KubotaRankTwo.n K (t + u) := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, add_comm]

private theorem lower_zero_matrix (K : Type*) [Field K] : lowerN K 0 = 1 := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [lowerN]

private theorem lower_add_matrix (K : Type*) [Field K] (t u : K) :
    lowerN K t * lowerN K u = lowerN K (t + u) := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [lowerN, Matrix.mul_apply]

theorem d_mul_matrix (K : Type*) [Field K] (x y : Kˣ) :
    KubotaRankTwo.d K x 1 * KubotaRankTwo.d K y 1 = KubotaRankTwo.d K (x * y) 1 := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

private theorem d_one_matrix (K : Type*) [Field K] : KubotaRankTwo.d K 1 1 = 1 := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp

private theorem swap_sq_matrix (K : Type*) [Field K] : weylSwap K * weylSwap K = 1 := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [weylSwap, Matrix.mul_apply]

private theorem signed_sq_matrix (K : Type*) [Field K] :
    KubotaRankTwo.w K * KubotaRankTwo.w K = KubotaRankTwo.d K (-1) (-1) := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

private theorem lower_det (K : Type*) [Field K] (t : K) : KubotaRankTwo.det K (lowerN K t) = 1 := by
  apply Units.ext
  simp [KubotaRankTwo.det, lowerN, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]

private theorem swap_det (K : Type*) [Field K] : KubotaRankTwo.det K (weylSwap K) = -1 := by
  apply Units.ext
  simp [KubotaRankTwo.det, weylSwap, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]

private theorem swap_X (K : Type*) [Field K] : KubotaRankTwo.X K (weylSwap K) = 1 := by
  apply Units.ext
  simp [KubotaRankTwo.X, KubotaRankTwo.x, weylSwap]

private theorem lower_X (K : Type*) [Field K] (t : K) (ht : t ≠ 0) :
    KubotaRankTwo.X K (lowerN K t) = Units.mk0 t ht := by
  apply Units.ext
  simp [KubotaRankTwo.X, KubotaRankTwo.x, lowerN, ht]

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (v : KPHilbert.Place F)

 theorem B_one_left (a : (KPHilbert.Completion F v)ˣ) :
    KPHilbert.B3 F ζ hζ v 1 a = 1 :=
  KubotaDefectSymbolAlgebra.one_left _ _ _ (KPHilbert.B3_laws F ζ hζ v).1 a

private theorem B_one_right (a : (KPHilbert.Completion F v)ˣ) :
    KPHilbert.B3 F ζ hζ v a 1 = 1 :=
  KubotaDefectSymbolAlgebra.one_right _ _ _ (KPHilbert.B3_laws F ζ hζ v).2.1 a

private theorem section_one : KPLocalCover.sectionMap F ζ hζ v 1 = 1 := rfl

def N (t : KPHilbert.Completion F v) : KPLocalCover.CubicGL2Raw F ζ hζ v :=
  KPLocalCover.sectionMap F ζ hζ v (KubotaRankTwo.n (KPHilbert.Completion F v) t)

def LowerN (t : KPHilbert.Completion F v) : KPLocalCover.CubicGL2Raw F ζ hζ v :=
  KPLocalCover.sectionMap F ζ hζ v (lowerN (KPHilbert.Completion F v) t)

def A (y : (KPHilbert.Completion F v)ˣ) : KPLocalCover.CubicGL2Raw F ζ hζ v :=
  KPLocalCover.sectionMap F ζ hζ v (KubotaRankTwo.d (KPHilbert.Completion F v) y 1)

def W : KPLocalCover.CubicGL2Raw F ζ hζ v :=
  KPLocalCover.sectionMap F ζ hζ v (weylSwap (KPHilbert.Completion F v))

def signedW : KPLocalCover.CubicGL2Raw F ζ hζ v :=
  KPLocalCover.sectionMap F ζ hζ v (KubotaRankTwo.w (KPHilbert.Completion F v))

@[simp] theorem N_zero : N F ζ hζ v 0 = 1 := by
  simp only [N, n_zero_matrix, section_one]

theorem N_add (t u : KPHilbert.Completion F v) :
    N F ζ hζ v (t + u) = N F ζ hζ v t * N F ζ hζ v u := by
  have hs : KPLocalCover.sigmaTwo F ζ hζ v
      (KubotaRankTwo.n _ t) (KubotaRankTwo.n _ u) = 1 := by
    simp [KPLocalCover.sigmaTwo, KubotaElementaryLastArgument.tau,
      n_add_matrix, B_one_left, B_one_right]
  rw [N, N, N, KPLocalCover.sectionMap_mul, hs, map_one, one_mul, n_add_matrix]

@[simp] theorem LowerN_zero : LowerN F ζ hζ v 0 = 1 := by
  simp only [LowerN, lower_zero_matrix, section_one]

theorem LowerN_add (t u : KPHilbert.Completion F v) :
    LowerN F ζ hζ v (t + u) = LowerN F ζ hζ v t * LowerN F ζ hζ v u := by
  by_cases ht : t = 0
  · subst t; simp
  by_cases hu : u = 0
  · subst u; simp
  have hs : KPLocalCover.sigmaTwo F ζ hζ v (lowerN _ t) (lowerN _ u) = 1 := by
    simp only [KPLocalCover.sigmaTwo, KubotaElementaryLastArgument.tau,
      lower_add_matrix, lower_det, B_one_left, one_pow, mul_one, lower_X _ t ht,
      lower_X _ u hu]
    by_cases hz : t + u = 0
    · rw [hz, lower_zero_matrix, KubotaRankTwo.X_one]
      simp only [one_div, mul_one]
      rw [KubotaDefectSymbolAlgebra.inv_inv _ _ _
        (KPHilbert.B3_laws F ζ hζ v).1 (KPHilbert.B3_laws F ζ hζ v).2.1]
      have he : Units.mk0 u hu = -Units.mk0 t ht := by
        apply Units.ext
        simp only [Units.val_mk0, Units.val_neg]
        exact eq_neg_of_add_eq_zero_right hz
      rw [he]
      exact ((KPHilbert.B3_laws F ζ hζ v).2.2.2.2.2 _).2.2
    · rw [lower_X _ (t + u) hz]
      have he : (Units.mk0 (t + u) hz / Units.mk0 t ht) =
          (Units.mk0 t ht / Units.mk0 (t + u) hz)⁻¹ := by simp [div_eq_mul_inv, mul_comm]
      have he' : (Units.mk0 (t + u) hz / Units.mk0 u hu) =
          (Units.mk0 u hu / Units.mk0 (t + u) hz)⁻¹ := by simp [div_eq_mul_inv, mul_comm]
      rw [he, he', KubotaDefectSymbolAlgebra.inv_inv _ _ _
        (KPHilbert.B3_laws F ζ hζ v).1 (KPHilbert.B3_laws F ζ hζ v).2.1]
      apply (KPHilbert.B3_laws F ζ hζ v).2.2.2.1
      simp only [Units.val_div_eq_div_val, Units.val_mk0]
      exact (add_div t u (t + u)).symm.trans (div_self hz)
  rw [LowerN, LowerN, LowerN, KPLocalCover.sectionMap_mul, hs, map_one,
    one_mul, lower_add_matrix]

def N_hom : Multiplicative (KPHilbert.Completion F v) →*
    KPLocalCover.CubicGL2Raw F ζ hζ v where
  toFun t := N F ζ hζ v t.toAdd
  map_one' := N_zero F ζ hζ v
  map_mul' t u := N_add F ζ hζ v t.toAdd u.toAdd

def LowerN_hom : Multiplicative (KPHilbert.Completion F v) →*
    KPLocalCover.CubicGL2Raw F ζ hζ v where
  toFun t := LowerN F ζ hζ v t.toAdd
  map_one' := LowerN_zero F ζ hζ v
  map_mul' t u := LowerN_add F ζ hζ v t.toAdd u.toAdd

theorem W_sq : W F ζ hζ v ^ 2 = 1 := by
  have hs : KPLocalCover.sigmaTwo F ζ hζ v (weylSwap _) (weylSwap _) = 1 := by
    simp only [KPLocalCover.sigmaTwo, KubotaElementaryLastArgument.tau,
      swap_sq_matrix, KubotaRankTwo.X_one, swap_X, swap_det, mul_neg_one,
      div_one, one_mul]
    rw [B_one_left, ((KPHilbert.B3_laws F ζ hζ v).2.2.2.2.2 (-1)).1]
    simp
  rw [pow_two, W, KPLocalCover.sectionMap_mul, hs, map_one, one_mul,
    swap_sq_matrix, section_one]

theorem signedW_sq :
    signedW F ζ hζ v ^ 2 = KPLocalCover.sectionMap F ζ hζ v
      (KubotaRankTwo.d (KPHilbert.Completion F v) (-1) (-1)) := by
  have hs : KPLocalCover.sigmaTwo F ζ hζ v (KubotaRankTwo.w _) (KubotaRankTwo.w _) = 1 := by
    simp only [KPLocalCover.sigmaTwo, KubotaElementaryLastArgument.tau,
      signed_sq_matrix, KubotaRankTwo.X_d, KubotaRankTwo.X_w,
      KubotaRankTwo.det_w, div_one, one_mul, one_pow]
    rw [((KPHilbert.B3_laws F ζ hζ v).2.2.2.2.2 (-1)).1, B_one_left]
    simp
  rw [pow_two, signedW, KPLocalCover.sectionMap_mul, hs, map_one, one_mul,
    signed_sq_matrix]

@[simp] theorem A_one : A F ζ hζ v 1 = 1 := by
  simp only [A, d_one_matrix, section_one]

theorem A_mul (x y : (KPHilbert.Completion F v)ˣ) :
    A F ζ hζ v x * A F ζ hζ v y =
      KPLocalCover.centralInjection F ζ hζ v (KPHilbert.B3 F ζ hζ v x y ^ 2) *
        A F ζ hζ v (x * y) := by
  have hs : KPLocalCover.sigmaTwo F ζ hζ v (KubotaRankTwo.d _ x 1)
      (KubotaRankTwo.d _ y 1) = KPHilbert.B3 F ζ hζ v x y ^ 2 := by
    simp [KPLocalCover.sigmaTwo, KubotaElementaryLastArgument.tau,
      d_mul_matrix, B_one_left, B_one_right]
  rw [A, A, KPLocalCover.sectionMap_mul, hs, d_mul_matrix]
  rfl

private theorem n_continuous (K : Type*) [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] : Continuous (KubotaRankTwo.n K) := by
  apply Units.continuous_iff.mpr
  constructor
  · apply continuous_pi; intro i; apply continuous_pi; intro j
    fin_cases i <;> fin_cases j <;> simp only [Function.comp_def, KubotaRankTwo.coe_n,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.head_fin_const]
    all_goals first | exact continuous_const | exact continuous_id
  · have he : ∀ t : K, (KubotaRankTwo.n K t)⁻¹ = KubotaRankTwo.n K (-t) := by
      intro t
      apply inv_eq_of_mul_eq_one_right
      rw [n_add_matrix, add_neg_cancel, n_zero_matrix]
    simp only [he]
    apply continuous_pi; intro i; apply continuous_pi; intro j
    fin_cases i <;> fin_cases j <;> simp only [KubotaRankTwo.coe_n,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.head_fin_const]
    all_goals first | exact continuous_const | exact continuous_neg

private theorem lower_continuous (K : Type*) [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] : Continuous (lowerN K) := by
  apply Units.continuous_iff.mpr
  constructor
  · apply continuous_pi; intro i; apply continuous_pi; intro j
    fin_cases i <;> fin_cases j <;> change Continuous (fun t : K => _)
    all_goals first | exact continuous_const | exact continuous_id
  · have he : ∀ t : K, (lowerN K t)⁻¹ = lowerN K (-t) := by
      intro t
      apply inv_eq_of_mul_eq_one_right
      rw [lower_add_matrix, add_neg_cancel, lower_zero_matrix]
    simp only [he]
    apply continuous_pi; intro i; apply continuous_pi; intro j
    fin_cases i <;> fin_cases j <;> change Continuous (fun t : K => _)
    all_goals first | exact continuous_const | exact continuous_neg

private theorem d_continuous (K : Type*) [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] : Continuous (fun y : Kˣ => KubotaRankTwo.d K y 1) := by
  apply Units.continuous_iff.mpr
  constructor
  · apply continuous_pi; intro i; apply continuous_pi; intro j
    fin_cases i <;> fin_cases j <;> change Continuous (fun y : Kˣ => _)
    all_goals first | exact continuous_const | exact Units.continuous_val
  · have he : ∀ y : Kˣ, (KubotaRankTwo.d K y 1)⁻¹ = KubotaRankTwo.d K y⁻¹ 1 := by
      intro y
      apply inv_eq_of_mul_eq_one_right
      rw [d_mul_matrix, mul_inv_cancel, d_one_matrix]
    simp only [he]
    apply continuous_pi; intro i; apply continuous_pi; intro j
    fin_cases i <;> fin_cases j <;> change Continuous (fun y : Kˣ => _)
    all_goals first | exact continuous_const | exact Units.continuous_coe_inv

variable (q : HeightOneSpectrum (𝓞 F))

private theorem finite_section_continuousAt {X : Type*} [TopologicalSpace X]
    (m : ℕ) (hm : KPLocalChartTopology.MatrixChartDepth F q m)
    (f : X → KPLocalCover.LocalGL2 F (Sum.inr q)) (hf : Continuous f)
    (x : X) (hx : f x = 1) :
    letI := KPLocalChartTopology.translatedTopology F ζ hζ q m
    ContinuousAt (fun t => KPLocalCover.sectionMap F ζ hζ (Sum.inr q) (f t)) x := by
  letI := KPLocalChartTopology.translatedTopology F ζ hζ q m
  have hs : ContinuousOn (KPLocalCover.sectionMap F ζ hζ (Sum.inr q))
      (KPLocalCube.Gamma F q m) := by
    rw [continuousOn_iff_continuous_restrict]
    have hc := (KPLocalChartTopology.translatedChart_isOpenEmbedding F ζ hζ q m hm 1).continuous
    change Continuous (fun k : KPLocalCube.Gamma F q m => KPLocalCover.sectionMap F ζ hζ (Sum.inr q) k.val)
    change Continuous (fun k : KPLocalCube.Gamma F q m =>
      (1 : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr q)) *
        KPLocalCover.sectionMap F ζ hζ (Sum.inr q) k.val) at hc
    simpa only [one_mul] using hc
  have hopen := (KPLocalCube.Gamma_compact_open F q m hm.1).2
  exact (hs.comp hf.continuousOn (fun _ ht => ht)).continuousAt
    ((hopen.preimage hf).mem_nhds (by simp [hx]))

theorem finite_N_continuous (m : ℕ) (hm : KPLocalChartTopology.MatrixChartDepth F q m) :
    letI := KPLocalChartTopology.translatedTopology F ζ hζ q m
    Continuous (N F ζ hζ (Sum.inr q)) := by
  letI := KPLocalChartTopology.translatedTopology F ζ hζ q m
  letI := (KPLocalChartTopology.finite_topological_group F ζ hζ q m hm).2.2
  have hc := finite_section_continuousAt F ζ hζ q m hm (KubotaRankTwo.n _)
    (n_continuous _) 0 (n_zero_matrix _)
  have hh : Continuous (N_hom F ζ hζ (Sum.inr q)) :=
    continuous_of_continuousAt_one (N_hom F ζ hζ (Sum.inr q)) hc
  exact hh

theorem finite_LowerN_continuous (m : ℕ)
    (hm : KPLocalChartTopology.MatrixChartDepth F q m) :
    letI := KPLocalChartTopology.translatedTopology F ζ hζ q m
    Continuous (LowerN F ζ hζ (Sum.inr q)) := by
  letI := KPLocalChartTopology.translatedTopology F ζ hζ q m
  letI := (KPLocalChartTopology.finite_topological_group F ζ hζ q m hm).2.2
  have hc := finite_section_continuousAt F ζ hζ q m hm (lowerN _)
    (lower_continuous _) 0 (lower_zero_matrix _)
  have hh : Continuous (LowerN_hom F ζ hζ (Sum.inr q)) :=
    continuous_of_continuousAt_one (LowerN_hom F ζ hζ (Sum.inr q)) hc
  exact hh

theorem finite_A_continuous (m : ℕ) (hm : KPLocalChartTopology.MatrixChartDepth F q m) :
    letI := KPLocalChartTopology.translatedTopology F ζ hζ q m
    Continuous (A F ζ hζ (Sum.inr q)) := by
  letI := KPLocalChartTopology.translatedTopology F ζ hζ q m
  letI := (KPLocalChartTopology.finite_topological_group F ζ hζ q m hm).2.2
  letI : TopologicalSpace (rootsOfUnity 3 F) := ⊥
  letI : DiscreteTopology (rootsOfUnity 3 F) := ⟨rfl⟩
  have ha : ContinuousAt (A F ζ hζ (Sum.inr q)) 1 :=
    finite_section_continuousAt F ζ hζ q m hm (fun y => KubotaRankTwo.d _ y 1)
      (d_continuous _) 1 (d_one_matrix _)
  rw [continuous_iff_continuousAt]
  intro x
  let t : (KPHilbert.Completion F (Sum.inr q))ˣ →
      (KPHilbert.Completion F (Sum.inr q))ˣ := fun y => x⁻¹ * y
  have ht : Continuous t := continuous_const.mul continuous_id
  have htx : t x = 1 := inv_mul_cancel x
  have hat : ContinuousAt (fun y => A F ζ hζ (Sum.inr q) (t y)) x := by
    have ha' : ContinuousAt (A F ζ hζ (Sum.inr q)) (t x) := by
      simpa only [htx] using ha
    exact ha'.comp ht.continuousAt
  have hb : Continuous (fun y => KPHilbert.B3 F ζ hζ (Sum.inr q) x (t y) ^ 2) :=
    ((KPHilbert.B3_continuous F ζ hζ (Sum.inr q)).comp
      (continuous_const.prodMk ht)).pow 2
  have hz : Continuous (KPLocalCover.centralInjection F ζ hζ (Sum.inr q)) :=
    continuous_of_discreteTopology
  have hc := (hz.comp hb).continuousAt.inv.mul
    ((continuousAt_const (y := A F ζ hζ (Sum.inr q) x)).mul hat)
  have he : ∀ y, A F ζ hζ (Sum.inr q) y =
      (KPLocalCover.centralInjection F ζ hζ (Sum.inr q)
        (KPHilbert.B3 F ζ hζ (Sum.inr q) x (t y) ^ 2))⁻¹ *
          (A F ζ hζ (Sum.inr q) x * A F ζ hζ (Sum.inr q) (t y)) := by
    intro y
    rw [A_mul, inv_mul_cancel_left]
    congr 1
    exact (mul_inv_cancel_left x y).symm
  exact hc.congr_of_eventuallyEq (Filter.Eventually.of_forall he)

variable (w : InfinitePlace F)

theorem complex_N_continuous :
    letI := KPLocalChartTopology.complexTopology F ζ hζ w
    Continuous (N F ζ hζ (Sum.inl w)) := by
  letI := KPLocalChartTopology.complexTopology F ζ hζ w
  letI : TopologicalSpace (rootsOfUnity 3 F) := ⊥
  apply continuous_induced_rng.mpr
  exact (n_continuous (KPHilbert.Completion F (Sum.inl w))).prodMk continuous_const

theorem complex_A_continuous :
    letI := KPLocalChartTopology.complexTopology F ζ hζ w
    Continuous (A F ζ hζ (Sum.inl w)) := by
  letI := KPLocalChartTopology.complexTopology F ζ hζ w
  letI : TopologicalSpace (rootsOfUnity 3 F) := ⊥
  apply continuous_induced_rng.mpr
  exact (d_continuous (KPHilbert.Completion F (Sum.inl w))).prodMk continuous_const

def integralN (t : KPTameCompact.O F q) : KPTameCompact.K0 F q :=
  Matrix.GeneralLinearGroup.mk'' !![1, t; 0, 1] (by
    simp [Matrix.det_fin_two])

def integralLowerN (t : KPTameCompact.O F q) : KPTameCompact.K0 F q :=
  Matrix.GeneralLinearGroup.mk'' !![1, 0; t, 1] (by
    simp [Matrix.det_fin_two])

def integralA (y : (KPTameCompact.O F q)ˣ) : KPTameCompact.K0 F q :=
  Matrix.GeneralLinearGroup.mk'' !![(y : KPTameCompact.O F q), 0; 0, 1] (by
    simpa [Matrix.det_fin_two] using y.isUnit)

def integralW : KPTameCompact.K0 F q :=
  Matrix.GeneralLinearGroup.mk'' !![0, 1; 1, 0] (by
    simp [Matrix.det_fin_two])

variable (hq : ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) ≠ 3)

include hq

theorem N_eq_compact (t : KPTameCompact.O F q) :
    N F ζ hζ (Sum.inr q) (t : KPTameCompact.K F q) =
      (⟨KPTameCompact.inclusion F q (integralN F q t),
        KPTameCompact.kappa F q ζ hζ (integralN F q t)⟩ :
          KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr q)) := by
  unfold N KPLocalCover.sectionMap
  congr 1
  · apply Matrix.GeneralLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  · symm
    apply KPTameCompact.kappa_zero
    simp [KPTameCompact.c, integralN]

theorem LowerN_eq_compact (t : KPTameCompact.O F q) :
    LowerN F ζ hζ (Sum.inr q) (t : KPTameCompact.K F q) =
      (⟨KPTameCompact.inclusion F q (integralLowerN F q t),
        KPTameCompact.kappa F q ζ hζ (integralLowerN F q t)⟩ :
          KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr q)) := by
  unfold LowerN KPLocalCover.sectionMap
  congr 1
  · apply Matrix.GeneralLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  · symm
    unfold KPTameCompact.kappa
    have hd : KPTameCompact.d F q (integralLowerN F q t) = 1 := rfl
    have hdet : KPTameCompact.Δ F q (integralLowerN F q t) = 1 := by
      simp [KPTameCompact.Δ, KPTameCompact.inclusion, KPLocalCube.integerInclusion,
        Matrix.GeneralLinearGroup.map_det, Matrix.GeneralLinearGroup.val_det_apply,
        integralLowerN, Matrix.det_fin_two]
    simp only [hd, hdet, div_self one_ne_zero]
    split_ifs <;> try rfl
    have he : ∀ h : (1 : KPTameCompact.K F q) ≠ 0, Units.mk0 1 h = 1 := by
      intro h; apply Units.ext; rfl
    rw [he]
    exact B_one_right F ζ hζ (Sum.inr q) _

theorem A_eq_compact (y : (KPTameCompact.O F q)ˣ) :
    A F ζ hζ (Sum.inr q) (KPTameCompact.unitInclusion F q y) =
      (⟨KPTameCompact.inclusion F q (integralA F q y),
        KPTameCompact.kappa F q ζ hζ (integralA F q y)⟩ :
          KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr q)) := by
  unfold A KPLocalCover.sectionMap
  congr 1
  · apply Matrix.GeneralLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  · symm
    apply KPTameCompact.kappa_zero
    simp [KPTameCompact.c, integralA]

theorem W_eq_compact :
    W F ζ hζ (Sum.inr q) =
      (⟨KPTameCompact.inclusion F q (integralW F q),
        KPTameCompact.kappa F q ζ hζ (integralW F q)⟩ :
          KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr q)) := by
  unfold W KPLocalCover.sectionMap
  congr 1
  · apply Matrix.GeneralLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  · symm
    apply KPTameCompact.kappa_norm_one
    change ‖(1 : KPTameCompact.K F q)‖ = 1
    exact norm_one

end
end DedekindZetaZeroFree.KPStandardLocalRootLifts

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Torus.EffectiveDiagonalHilbertMultipliers
section






open scoped NumberField Classical
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.KPEffectiveDiagonalMultiplier

noncomputable section
set_option autoImplicit false

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

def C (v : KPHilbert.Place F) (x y : (KPHilbert.Completion F v)ˣ) : ℂ :=
  (KPLocalCover.genuineCharacter F ζ hζ (KPHilbert.B3 F ζ hζ v x y ^ 2) : ℂ)

theorem C_conjugate (v : KPHilbert.Place F) (x y : (KPHilbert.Completion F v)ˣ) :
    C F ζ hζ v x y =
      star (KPLocalCover.coefficientEmbedding F ζ hζ
        (KPLocalCover.threeToSix F (KPHilbert.B3 F ζ hζ v x y ^ 2)) : ℂ) := by
  rfl

theorem C_eq_B6_square (v : KPHilbert.Place F)
    (x y : (KPHilbert.Completion F v)ˣ) :
    C F ζ hζ v x y =
      (KPLocalCover.coefficientEmbedding F ζ hζ (KPHilbert.B6 F ζ hζ v x y ^ 2) : ℂ) := by
  let r := KPHilbert.B6 F ζ hζ v x y
  have hr : r ^ 6 = 1 := by
    apply Subtype.ext
    exact r.property
  have hi : KPLocalCover.threeToSix F (KPHilbert.B3 F ζ hζ v x y ^ 2) = r ^ 4 := by
    apply Subtype.ext
    change ((r : Fˣ) ^ 2) ^ 2 = (r : Fˣ) ^ 4
    rw [← pow_mul]
  have hp : r ^ 4 = (r ^ 2)⁻¹ := by
    apply (eq_inv_iff_mul_eq_one).2
    rw [← pow_add]
    exact hr
  rw [C_conjugate, hi]
  have hc : (KPLocalCover.coefficientEmbedding F ζ hζ (r ^ 4) : ℂ) ^ 6 = 1 := by
    have h : (r ^ 4) ^ 6 = 1 := by rw [pow_right_comm, hr, one_pow]
    have h' := congrArg (KPLocalCover.coefficientEmbedding F ζ hζ) h
    simpa only [map_pow, map_one, Units.val_pow_eq_pow_val, Units.val_one] using
      congrArg Units.val h'
  change (starRingEnd ℂ) (KPLocalCover.coefficientEmbedding F ζ hζ (r ^ 4) : ℂ) = _
  rw [← Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one hc (by decide)),
    hp, map_inv, Units.val_inv_eq_inv_val, inv_inv]

private theorem B6_zpow_left (v : KPHilbert.Place F)
    (a b : (KPHilbert.Completion F v)ˣ) (e : ℤ) :
    KPHilbert.B6 F ζ hζ v (a ^ e) b = KPHilbert.B6 F ζ hζ v a b ^ e := by
  let h := MonoidHom.mk' (fun a => KPHilbert.B6 F ζ hζ v a b)
    (fun a c => (KPHilbert.B6_laws F ζ hζ v).1 a c b)
  exact h.map_zpow a e

private theorem B6_zpow_right (v : KPHilbert.Place F)
    (a b : (KPHilbert.Completion F v)ˣ) (e : ℤ) :
    KPHilbert.B6 F ζ hζ v a (b ^ e) = KPHilbert.B6 F ζ hζ v a b ^ e := by
  let h := MonoidHom.mk' (fun b => KPHilbert.B6 F ζ hζ v a b)
    (fun b c => (KPHilbert.B6_laws F ζ hζ v).2.1 a b c)
  exact h.map_zpow b e

section Tame

variable (v : HeightOneSpectrum (𝓞 F))
local instance : ValuativeRel (v.adicCompletion F) :=
  ClassFieldTheory.finitePlaceCompletionValuativeRel F v

local instance : IsNonarchimedeanLocalField (v.adicCompletion F) :=
  ClassFieldTheory.finitePlaceCompletionIsNonarchimedeanLocalField F v

theorem C_valuation_units
    (hgood : ValuativeRel.valuation (v.adicCompletion F) (6 : v.adicCompletion F) = 1)
    (π : (v.adicCompletion F)ˣ) (hπ : KPHilbert.ordinaryValuation F v π = 1)
    (u t : KPHilbert.LocalIntegerUnits F v) (e f : ℤ) :
    C F ζ hζ (Sum.inr v)
        (π ^ e * KPHilbert.integerUnitInclusion F v u)
        (π ^ f * KPHilbert.integerUnitInclusion F v t) =
      (KPLocalCover.coefficientEmbedding F ζ hζ
        (KPHilbert.residueSixCharacter F v ζ hζ hgood u) : ℂ) ^ (-2 * f) *
      (KPLocalCover.coefficientEmbedding F ζ hζ
        (KPHilbert.residueSixCharacter F v ζ hζ hgood t) : ℂ) ^ (2 * e) := by
  obtain ⟨hl, hr, hs, _, _, hd⟩ := KPHilbert.B6_laws F ζ hζ (Sum.inr v)
  have hu := (KPHilbert.B6_tame F v ζ hζ hgood π hπ u t).1
  have ht := (KPHilbert.B6_tame F v ζ hζ hgood π hπ t u).1
  have hut := (KPHilbert.B6_tame F v ζ hζ hgood π hπ u t).2
  have hup : KPHilbert.B6 F ζ hζ (Sum.inr v)
      (KPHilbert.integerUnitInclusion F v u) π =
      (KPHilbert.residueSixCharacter F v ζ hζ hgood u)⁻¹ := by
    rw [hs, hu]
  rw [C_eq_B6_square, hl, hr, hr, B6_zpow_left, B6_zpow_left,
    B6_zpow_right, B6_zpow_right, (hd π).1, ht, hup, hut]
  simp only [one_zpow, one_mul, mul_one, map_pow, map_mul, map_zpow, map_inv,
    Units.val_pow_eq_pow_val, Units.val_mul, Units.val_zpow_eq_zpow_val,
    Units.val_inv_eq_inv_val]
  simp only [← zpow_natCast, mul_zpow, inv_zpow, ← zpow_mul, ← zpow_neg]
  rw [mul_comm]
  congr 1 <;> congr 1 <;> ring

end Tame

end
end DedekindZetaZeroFree.KPEffectiveDiagonalMultiplier

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.ResidueSymbols.Cubic.ReciprocityAndGenuineCharacterConventions
section






open scoped NumberField Classical
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.KPSourceConvention
noncomputable section
set_option autoImplicit false

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

def sourceB6 (v : KPHilbert.Place F) (x y : (KPHilbert.Completion F v)ˣ) :
    rootsOfUnity 6 F :=
  (KPHilbert.B6 F ζ hζ v x y)⁻¹

def ordinaryGenuineCharacter : rootsOfUnity 3 F →* ℂˣ :=
  (KPLocalCover.coefficientEmbedding F ζ hζ).comp (KPLocalCover.threeToSix F)

@[simp] theorem ordinaryGenuineCharacter_apply (z : rootsOfUnity 3 F) :
    ordinaryGenuineCharacter F ζ hζ z =
      KPLocalCover.coefficientEmbedding F ζ hζ (KPLocalCover.threeToSix F z) := rfl

def sourceC (v : KPHilbert.Place F) (x y : (KPHilbert.Completion F v)ˣ) : ℂ :=
  (ordinaryGenuineCharacter F ζ hζ (KPHilbert.B3 F ζ hζ v x y ^ 2) : ℂ)

theorem sourceC_eq_sourceB6_square (v : KPHilbert.Place F)
    (x y : (KPHilbert.Completion F v)ˣ) :
    sourceC F ζ hζ v x y =
      (KPLocalCover.coefficientEmbedding F ζ hζ (sourceB6 F ζ hζ v x y ^ 2) : ℂ) := by
  let r := KPHilbert.B6 F ζ hζ v x y
  have hr : r ^ 6 = 1 := by
    apply Subtype.ext
    exact r.property
  have hi : KPLocalCover.threeToSix F (KPHilbert.B3 F ζ hζ v x y ^ 2) = r ^ 4 := by
    apply Subtype.ext
    change ((r : Fˣ) ^ 2) ^ 2 = (r : Fˣ) ^ 4
    rw [← pow_mul]
  have hp : r ^ 4 = (r ^ 2)⁻¹ := by
    apply (eq_inv_iff_mul_eq_one).2
    rw [← pow_add]
    exact hr
  unfold sourceC ordinaryGenuineCharacter
  simp only [MonoidHom.comp_apply, hi, hp, sourceB6, inv_pow]
  rfl

theorem sourceC_eq_actualC_inv (v : KPHilbert.Place F)
    (x y : (KPHilbert.Completion F v)ˣ) :
    sourceC F ζ hζ v x y = (KPEffectiveDiagonalMultiplier.C F ζ hζ v x y)⁻¹ := by
  rw [sourceC_eq_sourceB6_square, KPEffectiveDiagonalMultiplier.C_eq_B6_square]
  simp [sourceB6]

theorem sourceC_eq_actualB6_neg_two (v : KPHilbert.Place F)
    (x y : (KPHilbert.Completion F v)ˣ) :
    sourceC F ζ hζ v x y =
      (KPLocalCover.coefficientEmbedding F ζ hζ (KPHilbert.B6 F ζ hζ v x y) : ℂ) ^
        (-2 : ℤ) := by
  rw [sourceC_eq_sourceB6_square]
  simp [sourceB6, zpow_neg, zpow_ofNat]

section Tame
variable (v : HeightOneSpectrum (𝓞 F))
local instance : ValuativeRel (v.adicCompletion F) :=
  ClassFieldTheory.finitePlaceCompletionValuativeRel F v

local instance : IsNonarchimedeanLocalField (v.adicCompletion F) :=
  ClassFieldTheory.finitePlaceCompletionIsNonarchimedeanLocalField F v

theorem sourceC_valuation_units
    (hgood : ValuativeRel.valuation (v.adicCompletion F) (6 : v.adicCompletion F) = 1)
    (π : (v.adicCompletion F)ˣ) (hπ : KPHilbert.ordinaryValuation F v π = 1)
    (u t : KPHilbert.LocalIntegerUnits F v) (e f : ℤ) :
    sourceC F ζ hζ (Sum.inr v)
        (π ^ e * KPHilbert.integerUnitInclusion F v u)
        (π ^ f * KPHilbert.integerUnitInclusion F v t) =
      (KPLocalCover.coefficientEmbedding F ζ hζ
        (KPHilbert.residueSixCharacter F v ζ hζ hgood u) : ℂ) ^ (2 * f) *
      (KPLocalCover.coefficientEmbedding F ζ hζ
        (KPHilbert.residueSixCharacter F v ζ hζ hgood t) : ℂ) ^ (-2 * e) := by
  rw [sourceC_eq_actualC_inv,
    KPEffectiveDiagonalMultiplier.C_valuation_units F ζ hζ v hgood π hπ]
  simp [mul_inv, ← zpow_neg, mul_comm]

end Tame

theorem prod_sourceC_arithmetic (A : SArithmeticData F) (x y : A.G) :
    (∏ v : {v // v ∈ A.Sf},
      sourceC F A.zeta12 A.primitive_zeta12 (Sum.inr v.val) (x.2 v) (y.2 v)) =
      (KPLocalCover.coefficientEmbedding F A.zeta12 A.primitive_zeta12 (A.H_S x y) : ℂ) ^
        (-2 : ℤ) := by
  simp only [sourceC_eq_actualB6_neg_two, ← Finset.prod_zpow]
  have hp := KPHilbert.B6_S_product F A x y
  have he := congrArg (KPLocalCover.coefficientEmbedding F A.zeta12 A.primitive_zeta12) hp
  rw [map_prod] at he
  have hc := congrArg Units.val he
  simp only [Units.coe_prod] at hc
  rw [Finset.prod_zpow, hc]

end
end DedekindZetaZeroFree.KPSourceConvention

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Kubota.TameCompact.MixedEntryCocycle
section






open scoped NumberField ValuativeRel Classical
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.KPTameCompact
noncomputable section
variable (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
local instance : ValuativeRel (K F v) := ClassFieldTheory.finitePlaceCompletionValuativeRel F v
local instance : (Valued.v : Valuation (K F v) (WithZero (Multiplicative ℤ))).Compatible := Valuation.Compatible.ofValuation _
private lemma vle_norm (x : K F v) :
 ‖x‖ ≤ 1 ↔ (ValuativeRel.valuation (K F v)) x ≤ 1 := by
 rw [Valued.toNormedField.norm_le_one_iff]
 exact (ValuativeRel.isEquiv _ _).le_one_iff_le_one
private lemma vlt_norm (x : K F v) :
 ‖x‖ < 1 ↔ (ValuativeRel.valuation (K F v)) x < 1 := by
 rw [Valued.toNormedField.norm_lt_one_iff]
 exact (ValuativeRel.isEquiv _ _).lt_one_iff_lt_one
private lemma unit_of_norm (x : (K F v)ˣ) (hx : ‖(x : K F v)‖ = 1) :
 ∃ u : (O F v)ˣ, unitInclusion F v u = x := by
 let y : O F v := ⟨(x : K F v), (vle_norm F v _).mp hx.le⟩
 have hy : IsUnit y := by
   apply (Valuation.integer.integers (ValuativeRel.valuation (K F v))).isUnit_iff_valuation_eq_one.mpr
   apply le_antisymm y.property
   by_contra hn
   have hlt := lt_of_not_ge hn
   have : ‖(x : K F v)‖ < 1 := (vlt_norm F v _).mpr hlt
   exact hx.not_lt this
 obtain ⟨u, hu⟩ := hy
 refine ⟨u, ?_⟩
 apply Units.ext
 exact congrArg (fun y : O F v => (y : K F v)) hu
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (hv : ringChar (O F v ⧸ p F v) ≠ 3)
include hv
private lemma symbol_units (x y : (K F v)ˣ) (hx : ‖(x : K F v)‖ = 1) (hy : ‖(y : K F v)‖ = 1) :
 KPHilbert.B3 F ζ hζ (Sum.inr v) x y = 1 := by
 obtain ⟨u, rfl⟩ := unit_of_norm F v x hx
 obtain ⟨u', rfl⟩ := unit_of_norm F v y hy
 exact B3_units F v ζ hζ hv u u'
private lemma symbol_congr_right (x y z : (K F v)ˣ)
 (hy : ‖(y : K F v)‖ = 1) (hz : ‖(z : K F v)‖ = 1)
 (he : ‖(y : K F v) - z‖ < 1) :
 KPHilbert.B3 F ζ hζ (Sum.inr v) x y = KPHilbert.B3 F ζ hζ (Sum.inr v) x z := by
 obtain ⟨u, rfl⟩ := unit_of_norm F v y hy
 obtain ⟨u', rfl⟩ := unit_of_norm F v z hz
 apply B3_congruent_right F v ζ hζ hv
 apply Ideal.Quotient.eq.mpr
 change (u : O F v) - u' ∈ IsLocalRing.maximalIdeal (O F v)
 rw [IsLocalRing.mem_maximalIdeal]
 change ¬IsUnit ((u : O F v) - u')
 apply Valuation.Integer.not_isUnit_iff_valuation_lt_one.mpr
 exact (vlt_norm F v _).mp he
omit hv
private lemma c_mul (g h : K0 F v) : c F v (g*h) = c F v g * a F v h + d F v g * c F v h := by
 simp [c, a, d, Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
private lemma X_c (g : K0 F v) (hc : c F v g ≠ 0) :
 KubotaRankTwo.X (K F v) (inclusion F v g) = Units.mk0 (c F v g) hc := by
 apply Units.ext
 simp [KubotaRankTwo.X, KubotaRankTwo.x, inclusion, KPLocalCube.integerInclusion, Matrix.GeneralLinearGroup.map_apply, hc]
private lemma X_d (g : K0 F v) (hc : c F v g = 0) :
 (KubotaRankTwo.X (K F v) (inclusion F v g) : K F v) = d F v g := by
 simp [KubotaRankTwo.X, KubotaRankTwo.x, inclusion, KPLocalCube.integerInclusion, Matrix.GeneralLinearGroup.map_apply, hc]
private lemma norm_of_unit (x : O F v) (hx : IsUnit x) : ‖(x : K F v)‖ = 1 := by
 have he := (Valuation.integer.integers (ValuativeRel.valuation (K F v))).isUnit_iff_valuation_eq_one.mp hx
 apply le_antisymm ((vle_norm F v _).mpr x.property)
 exact le_of_not_gt (fun hn => (he.not_lt ((vlt_norm F v _).mp hn)))
private lemma norm_D (g : K0 F v) :
 ‖(KubotaRankTwo.det (K F v) (inclusion F v g) : K F v)‖ = 1 :=
 (det_norm_and_entries F v g).1
include hv
private lemma sigma_raw (g h : K0 F v) :
 KPLocalCover.sigmaTwo F ζ hζ (Sum.inr v) (inclusion F v g) (inclusion F v h) =
 KPHilbert.B3 F ζ hζ (Sum.inr v)
 (KubotaRankTwo.X (K F v) (inclusion F v (g*h)) / KubotaRankTwo.X (K F v) (inclusion F v g))
 (KubotaRankTwo.X (K F v) (inclusion F v (g*h)) /
 (KubotaRankTwo.X (K F v) (inclusion F v h) * KubotaRankTwo.det (K F v) (inclusion F v g))) := by
 unfold KPLocalCover.sigmaTwo KubotaElementaryLastArgument.tau
 rw [det_twist_trivial F v ζ hζ hv, mul_one, ← map_mul]
omit hv
private lemma product_small_unit (g h : K0 F v) (hc : ‖c F v g‖ < 1) (he : ‖c F v h‖ = 1) :
 ‖c F v (g*h)‖ = 1 := by
 rw [c_mul F v]
 have hd := norm_of_unit F v (g 1 1) (diagonal_units F v g hc).2.1
 have hca : ‖c F v g * a F v h‖ < 1 := by
   rw [norm_mul]
   exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) ((det_norm_and_entries F v h).2 0 0)) hc
 have hde : ‖d F v g * c F v h‖ = 1 := by rw [norm_mul, hd, he, one_mul]
 rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hde]; exact hca.ne), hde, max_eq_right hca.le]
private lemma product_unit_small (g h : K0 F v) (hc : ‖c F v g‖ = 1) (he : ‖c F v h‖ < 1) :
 ‖c F v (g*h)‖ = 1 := by
 rw [c_mul F v]
 have ha := norm_of_unit F v (h 0 0) (diagonal_units F v h he).1
 have hde : ‖d F v g * c F v h‖ < 1 := by
   rw [norm_mul]
   exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ((det_norm_and_entries F v g).2 1 1)) he
 have hca : ‖c F v g * a F v h‖ = 1 := by rw [norm_mul, hc, ha, one_mul]
 rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hca]; exact hde.ne.symm), hca, max_eq_left hde.le]
private lemma nz_norm (x : K F v) (hx : ‖x‖ = 1) : x ≠ 0 := by
 intro h; simpa [h] using hx
include hv
private lemma symbol_congr_left (x y z : (K F v)ˣ)
 (hy : ‖(y : K F v)‖ = 1) (hz : ‖(z : K F v)‖ = 1)
 (he : ‖(y : K F v) - z‖ < 1) :
 KPHilbert.B3 F ζ hζ (Sum.inr v) y x = KPHilbert.B3 F ζ hζ (Sum.inr v) z x := by
 rw [(KPHilbert.B3_laws F ζ hζ (Sum.inr v)).2.2.1,
     (KPHilbert.B3_laws F ζ hζ (Sum.inr v)).2.2.1 z x,
     symbol_congr_right F v ζ hζ hv x y z hy hz he]
private lemma small_unit (g h : K0 F v)
 (hc : ‖c F v g‖ < 1) (he : ‖c F v h‖ = 1) :
 kappa F v ζ hζ (g*h) = kappa F v ζ hζ g * kappa F v ζ hζ h *
 KPLocalCover.sigmaTwo F ζ hζ (Sum.inr v) (inclusion F v g) (inclusion F v h) := by
 have hz := product_small_unit F v g h hc he
 have hzn := nz_norm F v _ hz
 have hen := nz_norm F v _ he
 have hd := norm_of_unit F v (g 1 1) (diagonal_units F v g hc).2.1
 have hdn := (diagonal_units F v g hc).2.2.2
 rw [kappa_norm_one F v ζ hζ (g*h) hz, kappa_norm_one F v ζ hζ h he, mul_one,
     sigma_raw F v ζ hζ hv, X_c F v (g*h) hzn, X_c F v h hen]
 let Z : (K F v)ˣ := Units.mk0 (c F v (g*h)) hzn
 let E : (K F v)ˣ := Units.mk0 (c F v h) hen
 let D : (K F v)ˣ := KubotaRankTwo.det (K F v) (inclusion F v g)
 have hnD : ‖(D : K F v)‖ = 1 := norm_D F v g
 change 1 = kappa F v ζ hζ g * KPHilbert.B3 F ζ hζ (Sum.inr v)
     (Z / KubotaRankTwo.X (K F v) (inclusion F v g)) (Z / (E*D))
 have hnQ : ‖((Z / (E*D) : (K F v)ˣ) : K F v)‖ = 1 := by
   simp only [Units.val_div_eq_div_val, Units.val_mul]
   rw [norm_div, norm_mul, show ‖(Z : K F v)‖ = 1 from hz, show ‖(E : K F v)‖ = 1 from he, hnD]; norm_num
 by_cases hcn : c F v g = 0
 · rw [kappa_zero F v ζ hζ g hcn, one_mul]
   symm
   apply symbol_units F v ζ hζ hv _ _ _ hnQ
   simp only [Units.val_div_eq_div_val, X_d F v g hcn]
   rw [norm_div, show ‖(Z : K F v)‖ = 1 from hz, hd]; norm_num
 · rw [X_c F v g hcn]
   let C : (K F v)ˣ := Units.mk0 (c F v g) hcn
   let T : (K F v)ˣ := Units.mk0 (d F v g / Δ F v g)
     (div_ne_zero hdn (Matrix.GeneralLinearGroup.det_ne_zero (inclusion F v g)))
   have hnT : ‖(T : K F v)‖ = 1 := by
     change ‖d F v g / Δ F v g‖ = 1
     rw [norm_div, hd, (det_norm_and_entries F v g).1]; norm_num
   have hQT : ‖((Z/(E*D) : (K F v)ˣ) : K F v) - T‖ < 1 := by
     simp only [Units.val_div_eq_div_val, Units.val_mul]
     change ‖c F v (g*h) / (c F v h * Δ F v g) - d F v g / Δ F v g‖ < 1
     have hi : c F v (g*h) / (c F v h * Δ F v g) - d F v g / Δ F v g =
       (c F v g * a F v h) / (c F v h * Δ F v g) := by
       rw [c_mul F v]; field_simp; ring
     rw [hi, norm_div, norm_mul, norm_mul, he, (det_norm_and_entries F v g).1, one_mul, div_one]
     exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) ((det_norm_and_entries F v h).2 0 0)) hc
   have hk : kappa F v ζ hζ g = KPHilbert.B3 F ζ hζ (Sum.inr v) C T := by
     simp [kappa, hcn, hdn, hc, C, T]
   rw [KubotaDefectSymbolAlgebra.div_left _ _ _ (KPHilbert.B3_laws F ζ hζ (Sum.inr v)).1,
       symbol_units F v ζ hζ hv Z (Z/(E*D)) hz hnQ,
       symbol_congr_right F v ζ hζ hv C (Z/(E*D)) T hnQ hnT hQT, hk]
   simp
private lemma unit_small (g h : K0 F v)
 (hc : ‖c F v g‖ = 1) (he : ‖c F v h‖ < 1) :
 kappa F v ζ hζ (g*h) = kappa F v ζ hζ g * kappa F v ζ hζ h *
 KPLocalCover.sigmaTwo F ζ hζ (Sum.inr v) (inclusion F v g) (inclusion F v h) := by
 have hz := product_unit_small F v g h hc he
 have hzn := nz_norm F v _ hz
 have hcn := nz_norm F v _ hc
 have ha := norm_of_unit F v (h 0 0) (diagonal_units F v h he).1
 have hd := norm_of_unit F v (h 1 1) (diagonal_units F v h he).2.1
 have han := (diagonal_units F v h he).2.2.1
 rw [kappa_norm_one F v ζ hζ (g*h) hz, kappa_norm_one F v ζ hζ g hc, one_mul,
     sigma_raw F v ζ hζ hv, X_c F v (g*h) hzn, X_c F v g hcn]
 let Z : (K F v)ˣ := Units.mk0 (c F v (g*h)) hzn
 let C : (K F v)ˣ := Units.mk0 (c F v g) hcn
 let D : (K F v)ˣ := KubotaRankTwo.det (K F v) (inclusion F v g)
 have hnD : ‖(D : K F v)‖ = 1 := norm_D F v g
 have hnQ : ‖((Z/C : (K F v)ˣ) : K F v)‖ = 1 := by
   simp only [Units.val_div_eq_div_val]
   rw [norm_div, show ‖(Z : K F v)‖ = 1 from hz, show ‖(C : K F v)‖ = 1 from hc]; norm_num
 change 1 = kappa F v ζ hζ h * KPHilbert.B3 F ζ hζ (Sum.inr v)
     (Z/C) (Z / (KubotaRankTwo.X (K F v) (inclusion F v h)*D))
 by_cases hen : c F v h = 0
 · rw [kappa_zero F v ζ hζ h hen, one_mul]
   symm
   apply symbol_units F v ζ hζ hv _ _ hnQ
   simp only [Units.val_div_eq_div_val, Units.val_mul, X_d F v h hen]
   rw [norm_div, norm_mul, show ‖(Z : K F v)‖ = 1 from hz, hd, hnD]; norm_num
 · rw [X_c F v h hen]
   let E : (K F v)ˣ := Units.mk0 (c F v h) hen
   let A : (K F v)ˣ := Units.mk0 (a F v h) han
   have hnA : ‖(A : K F v)‖ = 1 := ha
   have hQA : ‖((Z/C : (K F v)ˣ) : K F v) - A‖ < 1 := by
     simp only [Units.val_div_eq_div_val]
     change ‖c F v (g*h) / c F v g - a F v h‖ < 1
     have hi : c F v (g*h) / c F v g - a F v h = (d F v g * c F v h) / c F v g := by
       rw [c_mul F v]; field_simp; ring
     rw [hi, norm_div, norm_mul, hc, div_one]
     exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ((det_norm_and_entries F v g).2 1 1)) he
   have hk : kappa F v ζ hζ h = (KPHilbert.B3 F ζ hζ (Sum.inr v) A E) := by
     rw [kappa_active F v ζ hζ hv h hen he]
     have hi : Units.mk0 (a F v h)⁻¹ (inv_ne_zero han) = A⁻¹ := by
       apply Units.ext; simp [A]
     rw [hi, KubotaDefectSymbolAlgebra.inv_right _ _ _ (KPHilbert.B3_laws F ζ hζ (Sum.inr v)).2.1,
       (KPHilbert.B3_laws F ζ hζ (Sum.inr v)).2.2.1 E A, inv_inv]
   rw [KubotaDefectSymbolAlgebra.div_right _ _ _ (KPHilbert.B3_laws F ζ hζ (Sum.inr v)).2.1,
     symbol_units F v ζ hζ hv (Z/C) Z hnQ hz, one_div,
     (KPHilbert.B3_laws F ζ hζ (Sum.inr v)).2.1,
     symbol_units F v ζ hζ hv (Z/C) D hnQ hnD, mul_one,
     symbol_congr_left F v ζ hζ hv E (Z/C) A hnQ hnA hQA, hk]
   simp
end

noncomputable section
set_option autoImplicit false

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (v : HeightOneSpectrum (𝓞 F))
variable (hv : ringChar (O F v ⧸ p F v) ≠ 3)

include hv

theorem kappa_mul_small_unit (g h : K0 F v) :
    (‖c F v g‖ < 1 ∧ ‖c F v h‖ = 1) →
      kappa F v ζ hζ (g * h) =
        kappa F v ζ hζ g * kappa F v ζ hζ h *
          KPLocalCover.sigmaTwo F ζ hζ (Sum.inr v)
            (inclusion F v g) (inclusion F v h) := by
  rintro ⟨hc, he⟩
  exact small_unit F v ζ hζ hv g h hc he

theorem kappa_mul_unit_small (g h : K0 F v) :
    (‖c F v g‖ = 1 ∧ ‖c F v h‖ < 1) →
      kappa F v ζ hζ (g * h) =
        kappa F v ζ hζ g * kappa F v ζ hζ h *
          KPLocalCover.sigmaTwo F ζ hζ (Sum.inr v)
            (inclusion F v g) (inclusion F v h) := by
  rintro ⟨hc, he⟩
  exact unit_small F v ζ hζ hv g h hc he

end

end DedekindZetaZeroFree.KPTameCompact

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Kubota.TameCompact.SmallNonzeroEntryCocycle
section






open scoped NumberField ValuativeRel Classical
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.KPTameCompact

noncomputable section
set_option autoImplicit false

variable (F : Type) [Field F] [NumberField F]
variable (v : HeightOneSpectrum (𝓞 F))
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (hv : ringChar (O F v ⧸ p F v) ≠ 3)

omit hv

local instance smallNonzeroValuativeRel : ValuativeRel (K F v) := ClassFieldTheory.finitePlaceCompletionValuativeRel F v
local instance smallNonzeroCompatible : (Valued.v : Valuation (K F v) (WithZero (Multiplicative ℤ))).Compatible := Valuation.Compatible.ofValuation _
private lemma small_mem (x : O F v) (hx : ‖(x : K F v)‖ < 1) : x ∈ p F v := by
  change x ∈ IsLocalRing.maximalIdeal (O F v)
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, Valuation.Integer.not_isUnit_iff_valuation_lt_one]
  rw [← Valuation.vlt_one_iff, Valuation.vlt_one_iff (Valued.v : Valuation (K F v) (WithZero (Multiplicative ℤ)))]
  exact Valued.toNormedField.norm_lt_one_iff.mp hx
private lemma product_small (g h : K0 F v) (hc : ‖c F v g‖ < 1) (he : ‖c F v h‖ < 1) : ‖c F v (g*h)‖ < 1 := by
  have hz : c F v (g*h) = c F v g * a F v h + d F v g * c F v h := by
    simp [c, a, d, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hz]
  apply (IsUltrametricDist.norm_add_le_max _ _).trans_lt
  rw [max_lt_iff, norm_mul, norm_mul]
  constructor
  · exact (mul_le_of_le_one_right (norm_nonneg _) ((det_norm_and_entries F v h).2 0 0)).trans_lt hc
  · exact (mul_le_of_le_one_left (norm_nonneg _) ((det_norm_and_entries F v g).2 1 1)).trans_lt he
include hv
private lemma unit_symbol (x y : O F v) (hx : IsUnit x) (hy : IsUnit y)
    (X Y : (K F v)ˣ) (hX : (X : K F v) = x) (hY : (Y : K F v) = y) :
    KPHilbert.B3 F ζ hζ (Sum.inr v) X Y = 1 := by
  obtain ⟨u, hu⟩ := hx
  obtain ⟨w, hw⟩ := hy
  have hXu : X = unitInclusion F v u := Units.ext (by simpa [unitInclusion, KPHilbert.integerUnitInclusion, Units.map, hu] using hX)
  have hYw : Y = unitInclusion F v w := Units.ext (by simpa [unitInclusion, KPHilbert.integerUnitInclusion, Units.map, hw] using hY)
  rw [hXu, hYw]
  exact B3_units F v ζ hζ hv u w
private lemma reduction_symbol (x y : O F v) (hx : IsUnit x) (hy : IsUnit y)
    (X Y T : (K F v)ˣ) (hX : (X : K F v) = x) (hY : (Y : K F v) = y)
    (hred : Ideal.Quotient.mk (p F v) x = Ideal.Quotient.mk (p F v) y) :
    KPHilbert.B3 F ζ hζ (Sum.inr v) T X = KPHilbert.B3 F ζ hζ (Sum.inr v) T Y := by
  obtain ⟨u, hu⟩ := hx
  obtain ⟨w, hw⟩ := hy
  have hXu : X = unitInclusion F v u := Units.ext (by simpa [unitInclusion, KPHilbert.integerUnitInclusion, Units.map, hu] using hX)
  have hYw : Y = unitInclusion F v w := Units.ext (by simpa [unitInclusion, KPHilbert.integerUnitInclusion, Units.map, hw] using hY)
  rw [hXu, hYw]
  exact B3_congruent_right F v ζ hζ hv T u w (by simpa [hu, hw] using hred)
private lemma det_symbol (g : K0 F v) (hc : ‖c F v g‖ < 1) (T A D : (K F v)ˣ)
    (hA : (A : K F v) = a F v g) (hD : (D : K F v) = d F v g) :
    KPHilbert.B3 F ζ hζ (Sum.inr v) T (Matrix.GeneralLinearGroup.det (inclusion F v g)) =
      KPHilbert.B3 F ζ hζ (Sum.inr v) T (A*D) := by
  let B := KPHilbert.B3 F ζ hζ (Sum.inr v)
  have hL := (KPHilbert.B3_laws F ζ hζ (Sum.inr v)).1
  have hR := (KPHilbert.B3_laws F ζ hζ (Sum.inr v)).2.1
  obtain ⟨u, w, hu, hw, hr⟩ := diagonal_reduction F v g hc
  have hu' : unitInclusion F v u = D / Matrix.GeneralLinearGroup.det (inclusion F v g) :=
    Units.ext (by simpa [hD] using hu)
  have hw' : unitInclusion F v w = A⁻¹ := Units.ext (by simpa [hA] using hw)
  have hh := B3_congruent_right F v ζ hζ hv T u w hr
  rw [hu', hw', KubotaDefectSymbolAlgebra.div_right _ _ _ hR,
    KubotaDefectSymbolAlgebra.inv_right _ _ _ hR] at hh
  rw [hR]
  apply eq_of_div_eq_one
  have hh' : B T D / B T (Matrix.GeneralLinearGroup.det (inclusion F v g)) * B T A = 1 := by
    change KPHilbert.B3 F ζ hζ (Sum.inr v) T D / _ * _ = 1
    rw [hh]; exact inv_mul_cancel _
  change B T (Matrix.GeneralLinearGroup.det (inclusion F v g)) / (B T A * B T D) = 1
  apply (inv_eq_one).mp
  convert hh' using 1
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ac_rfl
omit hv in
private lemma product_a_reduction (g h : K0 F v) (he : ‖c F v h‖ < 1) :
    Ideal.Quotient.mk (p F v) ((g*h) 0 0) =
      Ideal.Quotient.mk (p F v) (g 0 0 * h 0 0) := by
  have hm := small_mem F v (h 1 0) he
  have hz : Ideal.Quotient.mk (p F v) (g 0 1 * h 1 0) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr ((p F v).mul_mem_left _ hm)
  simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, map_add, hz, add_zero]

omit hv in
private lemma factor_nonzero {L M : Type*} [Field L] [CommGroup M]
    (B : Lˣ → Lˣ → M)
    (hL : ∀ a b c, B (a*b) c = B a c * B b c)
    (hR : ∀ a b c, B a (b*c) = B a b * B a c)
    (hAlt : ∀ a, B a a = 1)
    (C E Z A D H : Lˣ) (hAD : B A D = 1) (hAH : B A H = 1) (hDH : B D H = 1) :
    B C A⁻¹ * B E H⁻¹ * B (Z/C) (Z/(E*(A*D))) =
      B Z (A*H)⁻¹ * B (Z/(C*H)) (Z/(D*E)) := by
  have sk := KubotaDefectSymbolAlgebra.skew_symmetry L M B hL hR hAlt
  simp only [div_eq_mul_inv, mul_inv_rev, hL, hR,
    KubotaDefectSymbolAlgebra.inv_left L M B hL,
    KubotaDefectSymbolAlgebra.inv_right L M B hR, hAlt,
    sk E C, sk Z C, sk A C, sk D C, sk H C,
    sk Z E, sk A E, sk D E, sk H E,
    sk A Z, sk D Z, sk H Z, sk D A, sk H A, sk H D,
    hAD, hAH, hDH, inv_one, one_mul, mul_one, inv_inv]
  apply Additive.ofMul.injective
  change _ = _
  have omul : ∀ p q : M, Additive.ofMul (p*q) = Additive.ofMul p + Additive.ofMul q := fun _ _ => rfl
  have oinv : ∀ p : M, Additive.ofMul p⁻¹ = -Additive.ofMul p := fun _ => rfl
  simp only [omul, oinv]
  abel
omit hv in
private lemma factor_zero {L M : Type*} [Field L] [CommGroup M]
    (B : Lˣ → Lˣ → M)
    (hL : ∀ a b c, B (a*b) c = B a c * B b c)
    (hR : ∀ a b c, B a (b*c) = B a b * B a c)
    (hAlt : ∀ a, B a a = 1)
    (C E W A D H : Lˣ) (hAD : B A D = 1) (hAH : B A H = 1) (hDH : B D H = 1)
    (hWA : B W A = 1) (hWD : B W D = 1)
    (hCW : B C W = (B W E)⁻¹) :
    B C A⁻¹ * B E H⁻¹ * B (W/C) (W/(E*(A*D))) = B (C*H) (D*E) := by
  have sk := KubotaDefectSymbolAlgebra.skew_symmetry L M B hL hR hAlt
  simp only [div_eq_mul_inv, mul_inv_rev, hL, hR,
    KubotaDefectSymbolAlgebra.inv_left L M B hL,
    KubotaDefectSymbolAlgebra.inv_right L M B hR, hAlt,
    sk E C, sk W C, sk A C, sk D C, sk H C,
    sk A E, sk D E, sk H E, sk D A, sk H A, sk H D,
    hCW, hWA, hWD, hAD, hAH, hDH, inv_one, one_mul, mul_one, inv_inv]
  apply Additive.ofMul.injective
  have omul : ∀ p q : M, Additive.ofMul (p*q) = Additive.ofMul p + Additive.ofMul q := fun _ _ => rfl
  have oinv : ∀ p : M, Additive.ofMul p⁻¹ = -Additive.ofMul p := fun _ => rfl
  simp only [omul, oinv]
  abel

omit hv in
private lemma mk_inv {L : Type*} [Field L] (x : L) (hx : x ≠ 0) :
    Units.mk0 x⁻¹ (inv_ne_zero hx) = (Units.mk0 x hx)⁻¹ := Units.ext rfl
omit hv in
private lemma sum_symbol {L M : Type*} [Field L] [CommGroup M]
    (B : Lˣ → Lˣ → M)
    (hL : ∀ a b c, B (a*b) c = B a c * B b c)
    (hR : ∀ a b c, B a (b*c) = B a b * B a c)
    (hSt : ∀ a b : Lˣ, (a:L)+(b:L)=1 → B a b = 1)
    (U V Z : Lˣ) (hz : (Z:L)=(U:L)+(V:L)) : B (Z/U) (Z/V) = 1 := by
  have hs' : ((U/Z:Lˣ):L) + ((V/Z:Lˣ):L) = 1 := by
    simp only [Units.val_div_eq_div_val]
    rw [← add_div, ← hz, div_self Z.ne_zero]
  have hh := hSt (U/Z) (V/Z) hs'
  simpa only [inv_div] using (KubotaDefectSymbolAlgebra.inv_inv L M B hL hR (U/Z) (V/Z)).trans hh
omit hv in
private lemma sigma_formula (g h : K0 F v) (C E W : (K F v)ˣ)
    (hC : KubotaRankTwo.X (K F v) (inclusion F v g) = C)
    (hE : KubotaRankTwo.X (K F v) (inclusion F v h) = E)
    (hW : KubotaRankTwo.X (K F v) (inclusion F v (g*h)) = W)
    (ht : KPHilbert.B3 F ζ hζ (Sum.inr v)
      (Matrix.GeneralLinearGroup.det (inclusion F v g))
      (Matrix.GeneralLinearGroup.det (inclusion F v h)) ^ 2 = 1) :
    KPLocalCover.sigmaTwo F ζ hζ (Sum.inr v) (inclusion F v g) (inclusion F v h) =
      KPHilbert.B3 F ζ hζ (Sum.inr v) (W/C)
        (W/(E*Matrix.GeneralLinearGroup.det (inclusion F v g))) := by
  unfold KPLocalCover.sigmaTwo
  rw [ht, mul_one]
  unfold KubotaElementaryLastArgument.tau
  rw [← map_mul, hC, hE, hW]
omit hv in
private lemma X_small (g : K0 F v) (hc : c F v g ≠ 0) :
    KubotaRankTwo.X (K F v) (inclusion F v g) = Units.mk0 (c F v g) hc := by
  apply Units.ext
  simp [KubotaRankTwo.X, KubotaRankTwo.x, inclusion, KPLocalCube.integerInclusion,
    Matrix.GeneralLinearGroup.map_apply, hc]
omit hv in
private lemma X_zero (g : K0 F v) (hc : c F v g = 0) (hd : d F v g ≠ 0) :
    KubotaRankTwo.X (K F v) (inclusion F v g) = Units.mk0 (d F v g) hd := by
  apply Units.ext
  simp [KubotaRankTwo.X, KubotaRankTwo.x, inclusion, KPLocalCube.integerInclusion,
    Matrix.GeneralLinearGroup.map_apply, hc]

include hv

theorem kappa_mul_small_nonzero_of_product_entry_ne_zero
    (g h : K0 F v) (hc : c F v g ≠ 0) (he : c F v h ≠ 0)
    (hcg : ‖c F v g‖ < 1) (hch : ‖c F v h‖ < 1)
    (hz : c F v (g * h) ≠ 0) :
    kappa F v ζ hζ (g * h) =
      kappa F v ζ hζ g * kappa F v ζ hζ h *
        KPLocalCover.sigmaTwo F ζ hζ (Sum.inr v)
          (inclusion F v g) (inclusion F v h) := by
  let B := KPHilbert.B3 F ζ hζ (Sum.inr v)
  have hL := (KPHilbert.B3_laws F ζ hζ (Sum.inr v)).1
  have hR := (KPHilbert.B3_laws F ζ hζ (Sum.inr v)).2.1
  have hAlt := fun u => ((KPHilbert.B3_laws F ζ hζ (Sum.inr v)).2.2.2.2.2 u).1
  have dg := diagonal_units F v g hcg
  have dh := diagonal_units F v h hch
  have hzg := product_small F v g h hcg hch
  have dz := diagonal_units F v (g*h) hzg
  let C := Units.mk0 (c F v g) hc
  let E := Units.mk0 (c F v h) he
  let Z := Units.mk0 (c F v (g*h)) hz
  let A := Units.mk0 (a F v g) dg.2.2.1
  let D := Units.mk0 (d F v g) dg.2.2.2
  let H := Units.mk0 (a F v h) dh.2.2.1
  let P := Units.mk0 (a F v (g*h)) dz.2.2.1
  have hAD : B A D = 1 := unit_symbol F v ζ hζ hv _ _ dg.1 dg.2.1 A D rfl rfl
  have hAH : B A H = 1 := unit_symbol F v ζ hζ hv _ _ dg.1 dh.1 A H rfl rfl
  have hDH : B D H = 1 := unit_symbol F v ζ hζ hv _ _ dg.2.1 dh.1 D H rfl rfl
  have hp : B Z P = B Z (A*H) := reduction_symbol F v ζ hζ hv
    ((g*h) 0 0) (g 0 0 * h 0 0) dz.1 (dg.1.mul dh.1) P (A*H) Z rfl rfl
      (product_a_reduction F v g h hch)
  have hk : kappa F v ζ hζ (g*h) = B Z (A*H)⁻¹ := by
    rw [kappa_active F v ζ hζ hv (g*h) hz hzg]
    rw [mk_inv]
    change B Z P⁻¹ = B Z (A*H)⁻¹
    rw [KubotaDefectSymbolAlgebra.inv_right _ _ B hR,
      KubotaDefectSymbolAlgebra.inv_right _ _ B hR, hp]
  have hs := sigma_formula F v ζ hζ g h C E Z
    (X_small F v g hc) (X_small F v h he) (X_small F v (g*h) hz)
      (det_twist_trivial F v ζ hζ hv g h)
  have hs' : KPLocalCover.sigmaTwo F ζ hζ (Sum.inr v) (inclusion F v g) (inclusion F v h) =
      B (Z/C) (Z/(E*(A*D))) := by
    rw [hs]
    simp only [KubotaDefectSymbolAlgebra.div_right _ _ _ hR, hR]
    rw [det_symbol F v ζ hζ hv g hcg (Z/C) A D rfl rfl]
    change _ = KPHilbert.B3 F ζ hζ (Sum.inr v) (Z/C) (Z/(E*(A*D)))
    simp only [KubotaDefectSymbolAlgebra.div_right _ _ _ hR, hR]
  have hsum : B (Z/(C*H)) (Z/(D*E)) = 1 := sum_symbol B hL hR
    (KPHilbert.B3_laws F ζ hζ (Sum.inr v)).2.2.2.1 (C*H) (D*E) Z (by
      simp only [Units.val_mul, Units.val_mk0]
      simp [Z, C, E, D, H, c, a, d, Matrix.mul_apply, Fin.sum_univ_two])
  rw [hk, kappa_active F v ζ hζ hv g hc hcg, kappa_active F v ζ hζ hv h he hch, hs']
  rw [mk_inv, mk_inv]
  change B Z (A*H)⁻¹ = B C A⁻¹ * B E H⁻¹ * B (Z/C) (Z/(E*(A*D)))
  rw [factor_nonzero B hL hR hAlt C E Z A D H hAD hAH hDH, hsum, mul_one]

theorem kappa_mul_small_nonzero_of_product_entry_zero
    (g h : K0 F v) (hc : c F v g ≠ 0) (he : c F v h ≠ 0)
    (hcg : ‖c F v g‖ < 1) (hch : ‖c F v h‖ < 1)
    (hz : c F v (g * h) = 0) :
    kappa F v ζ hζ (g * h) =
      kappa F v ζ hζ g * kappa F v ζ hζ h *
        KPLocalCover.sigmaTwo F ζ hζ (Sum.inr v)
          (inclusion F v g) (inclusion F v h) := by
  let B := KPHilbert.B3 F ζ hζ (Sum.inr v)
  have hL := (KPHilbert.B3_laws F ζ hζ (Sum.inr v)).1
  have hR := (KPHilbert.B3_laws F ζ hζ (Sum.inr v)).2.1
  have sk := (KPHilbert.B3_laws F ζ hζ (Sum.inr v)).2.2.1
  have hAlt := fun u => ((KPHilbert.B3_laws F ζ hζ (Sum.inr v)).2.2.2.2.2 u).1
  have dg := diagonal_units F v g hcg
  have dh := diagonal_units F v h hch
  have hzg := product_small F v g h hcg hch
  have dz := diagonal_units F v (g*h) hzg
  let C := Units.mk0 (c F v g) hc
  let E := Units.mk0 (c F v h) he
  let W := Units.mk0 (d F v (g*h)) dz.2.2.2
  let A := Units.mk0 (a F v g) dg.2.2.1
  let D := Units.mk0 (d F v g) dg.2.2.2
  let H := Units.mk0 (a F v h) dh.2.2.1
  have hAD : B A D = 1 := unit_symbol F v ζ hζ hv _ _ dg.1 dg.2.1 A D rfl rfl
  have hAH : B A H = 1 := unit_symbol F v ζ hζ hv _ _ dg.1 dh.1 A H rfl rfl
  have hDH : B D H = 1 := unit_symbol F v ζ hζ hv _ _ dg.2.1 dh.1 D H rfl rfl
  have hWA : B W A = 1 := unit_symbol F v ζ hζ hv _ _ dz.2.1 dg.1 W A rfl rfl
  have hWD : B W D = 1 := unit_symbol F v ζ hζ hv _ _ dz.2.1 dg.2.1 W D rfl rfl
  have hWH : B W H = 1 := unit_symbol F v ζ hζ hv _ _ dz.2.1 dh.1 W H rfl rfl
  have hsum : c F v g * a F v h + d F v g * c F v h = 0 := by
    simpa [c, a, d, Matrix.mul_apply, Fin.sum_univ_two] using hz
  have hC : C = E * ((-1)*D/H) := by
    apply Units.ext
    simp only [Units.val_mul, Units.val_div_eq_div_val, Units.val_neg, Units.val_one, C, E, D, H, Units.val_mk0]
    rw [← mul_div_assoc]
    apply (eq_div_iff dh.2.2.1).2
    linear_combination hsum
  have hm : B (-1) W = 1 := by
    change KPHilbert.B3 F ζ hζ (Sum.inr v) (-1) W = 1
    rw [sk]
    rw [((KPHilbert.B3_laws F ζ hζ (Sum.inr v)).2.2.2.2.2 W).2.1, inv_one]
  have hCW : B C W = (B W E)⁻¹ := by
    have hdw : B D W = 1 := by
      exact (sk D W).trans (by simpa only [B, hWD, inv_one])
    have hhw : B H W = 1 := by
      exact (sk H W).trans (by simpa only [B, hWH, inv_one])
    rw [hC]
    dsimp only [B] at hm hdw hhw ⊢
    simp only [div_eq_mul_inv, hL, KubotaDefectSymbolAlgebra.inv_left _ _ _ hL,
      hm, hdw, hhw, inv_one, one_mul, mul_one]
    exact sk E W
  have hs := sigma_formula F v ζ hζ g h C E W
    (X_small F v g hc) (X_small F v h he) (X_zero F v (g*h) hz dz.2.2.2)
      (det_twist_trivial F v ζ hζ hv g h)
  have hs' : KPLocalCover.sigmaTwo F ζ hζ (Sum.inr v) (inclusion F v g) (inclusion F v h) =
      B (W/C) (W/(E*(A*D))) := by
    rw [hs]
    simp only [KubotaDefectSymbolAlgebra.div_right _ _ _ hR, hR]
    rw [det_symbol F v ζ hζ hv g hcg (W/C) A D rfl rfl]
    change _ = KPHilbert.B3 F ζ hζ (Sum.inr v) (W/C) (W/(E*(A*D)))
    simp only [KubotaDefectSymbolAlgebra.div_right _ _ _ hR, hR]
  have hvneg : D*E = -(C*H) := by
    apply Units.ext
    simp only [Units.val_mul, Units.val_neg, C, E, D, H, Units.val_mk0]
    linear_combination hsum
  have hst : B (C*H) (D*E) = 1 := by
    rw [hvneg]
    exact ((KPHilbert.B3_laws F ζ hζ (Sum.inr v)).2.2.2.2.2 (C*H)).2.2
  rw [kappa_zero F v ζ hζ (g*h) hz,
    kappa_active F v ζ hζ hv g hc hcg, kappa_active F v ζ hζ hv h he hch, hs', mk_inv, mk_inv]
  change 1 = B C A⁻¹ * B E H⁻¹ * B (W/C) (W/(E*(A*D)))
  rw [factor_zero B hL hR hAlt C E W A D H hAD hAH hDH hWA hWD hCW, hst]

theorem kappa_mul_small_nonzero
    (g h : K0 F v) (hc : c F v g ≠ 0) (he : c F v h ≠ 0)
    (hcg : ‖c F v g‖ < 1) (hch : ‖c F v h‖ < 1) :
    kappa F v ζ hζ (g * h) =
      kappa F v ζ hζ g * kappa F v ζ hζ h *
        KPLocalCover.sigmaTwo F ζ hζ (Sum.inr v)
          (inclusion F v g) (inclusion F v h) := by
  by_cases hz : c F v (g * h) = 0
  · exact kappa_mul_small_nonzero_of_product_entry_zero F v ζ hζ hv g h hc he hcg hch hz
  · exact kappa_mul_small_nonzero_of_product_entry_ne_zero F v ζ hζ hv g h hc he hcg hch hz

end
end DedekindZetaZeroFree.KPTameCompact

end
