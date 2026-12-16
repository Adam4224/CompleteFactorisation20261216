-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0245
public import DZ436.P0248

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Metaplectic.Kubota.AdelicCover.CentralExtension
section







open scoped NumberField Classical BigOperators Topology
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.KPAdelicCoverCertificatesRaw
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4000
variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

attribute [local instance] localTopology

 theorem localCubicGL2_hausdorff_locallyCompactGroup_CentralExtension (v : KPHilbert.Place F) :
    T2Space (KPLocalCover.CubicGL2Raw F ζ hζ v) ∧
      LocallyCompactSpace (KPLocalCover.CubicGL2Raw F ζ hζ v) ∧
      IsTopologicalGroup (KPLocalCover.CubicGL2Raw F ζ hζ v) := by
  cases v with
  | inl w =>
    have h := KPLocalChartTopology.complex_topological_cover F ζ hζ w
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  | inr q =>
    exact KPLocalChartTopology.finite_topological_group F ζ hζ q
      (depth F ζ hζ q) (depth_admissible F ζ hζ q)

instance local_t2 (v : KPHilbert.Place F) :
    T2Space (KPLocalCover.CubicGL2Raw F ζ hζ v) := (localCubicGL2_hausdorff_locallyCompactGroup_CentralExtension F ζ hζ v).1

instance local_group_instance (v : KPHilbert.Place F) :
    IsTopologicalGroup (KPLocalCover.CubicGL2Raw F ζ hζ v) := (localCubicGL2_hausdorff_locallyCompactGroup_CentralExtension F ζ hζ v).2.2

 instance local_lc (v : KPHilbert.Place F) :
    LocallyCompactSpace (KPLocalCover.CubicGL2Raw F ζ hζ v) := (localCubicGL2_hausdorff_locallyCompactGroup_CentralExtension F ζ hζ v).2.1

 instance compact_open_fact :
    Fact (∀ v, IsOpen (compact F ζ hζ v : Set (KPLocalCover.CubicGL2Raw F ζ hζ v))) :=
  ⟨compact_open F ζ hζ⟩

theorem centralTupleMap_central :
    (centralTupleMap F ζ hζ).range ≤ Subgroup.center (RestrictedCover F ζ hζ) := by
  rintro x ⟨ε, rfl⟩
  rw [Subgroup.mem_center_iff]
  intro y
  apply RestrictedProduct.ext
  intro v
  exact (Subgroup.mem_center_iff.mp
    (KPLocalCover.centralInjection_range_le_center F ζ hζ v ⟨ε v, rfl⟩)) (y v)

def M : Subgroup (RestrictedCover F ζ hζ) :=
  (centralProduct F).ker.map (centralTupleMap F ζ hζ)

theorem M_central : M F ζ hζ ≤ Subgroup.center (RestrictedCover F ζ hζ) := by
  rintro x ⟨ε, hε, rfl⟩
  exact centralTupleMap_central F ζ hζ ⟨ε, rfl⟩

instance M_normal : (M F ζ hζ).Normal :=
  Subgroup.normal_of_le_center (M_central F ζ hζ)

theorem M_closed : IsClosed (M F ζ hζ : Set (RestrictedCover F ζ hζ)) := by
  haveI := (restricted_kernel_discrete F ζ hζ).1
  apply isClosed_of_subset_discrete_closed (t := ((restrictedProjection F ζ hζ).ker : Set _))
  · rintro x ⟨ε, hε, rfl⟩
    rw [restrictedProjection_kernel]
    exact ⟨ε, rfl⟩
  · exact isDiscrete_iff_discreteTopology.mpr inferInstance
  · exact (restricted_kernel_discrete F ζ hζ).2

abbrev CubicGL2Adelic := RestrictedCover F ζ hζ ⧸ M F ζ hζ

def amalgamation : RestrictedCover F ζ hζ →* CubicGL2Adelic F ζ hζ :=
  QuotientGroup.mk' (M F ζ hζ)

def localInjection (v : KPHilbert.Place F) :
    KPLocalCover.CubicGL2Raw F ζ hζ v →* CubicGL2Adelic F ζ hζ :=
  (amalgamation F ζ hζ).comp (localToRestricted F ζ hζ v)

def centralSingle (v : KPHilbert.Place F) (ε : rootsOfUnity 3 F) : CentralTuples F :=
  RestrictedProduct.mulSingle (fun _ => (⊥ : Subgroup (rootsOfUnity 3 F))) v ε

theorem centralProduct_single (v : KPHilbert.Place F) (ε : rootsOfUnity 3 F) :
    centralProduct F (centralSingle F v ε) = ε := by
  change (∏ᶠ w, centralSingle F v ε w) = ε
  rw [finprod_eq_single _ v]
  · exact RestrictedProduct.mulSingle_eq_same _ _ _
  · intro w hw
    exact RestrictedProduct.mulSingle_eq_of_ne _ _ hw

theorem centralTupleMap_single (v : KPHilbert.Place F) (ε : rootsOfUnity 3 F) :
    centralTupleMap F ζ hζ (centralSingle F v ε) =
      localToRestricted F ζ hζ v (KPLocalCover.centralInjection F ζ hζ v ε) := by
  apply RestrictedProduct.ext
  intro w
  by_cases hw : w = v
  · subst w
    simp [centralTupleMap, centralSingle, localToRestricted, RestrictedProduct.mulSingleMonoidHom]
  · simp [centralTupleMap, centralSingle, localToRestricted, RestrictedProduct.mulSingleMonoidHom,
      RestrictedProduct.mulSingle_eq_of_ne, hw]

theorem localInjection_injective (v : KPHilbert.Place F) :
    Function.Injective (localInjection F ζ hζ v) := by
  apply (injective_iff_map_eq_one _).mpr
  intro g hg
  obtain ⟨ε, hε, he⟩ := (QuotientGroup.eq_one_iff _).mp hg
  have hsingle : ε = centralSingle F v (ε v) := by
    apply RestrictedProduct.ext
    intro w
    by_cases hw : w = v
    · subst w
      exact (RestrictedProduct.mulSingle_eq_same
        (fun _ : KPHilbert.Place F => (⊥ : Subgroup (rootsOfUnity 3 F))) v (ε v)).symm
    · have hew := congrArg (fun x : RestrictedCover F ζ hζ => x w) he
      have hroot : ε w = 1 := by
        apply (map_eq_one_iff _ (KPLocalCover.centralInjection_injective F ζ hζ w)).mp
        simpa [centralTupleMap, localToRestricted, RestrictedProduct.mulSingleMonoidHom,
          RestrictedProduct.mulSingle_eq_of_ne, hw] using hew
      simpa [centralSingle, RestrictedProduct.mulSingle_eq_of_ne, hw] using hroot
  have hv : ε v = 1 := by
    have hp : centralProduct F ε = 1 := hε
    rwa [hsingle, centralProduct_single] at hp
  have he' := congrArg (fun x : RestrictedCover F ζ hζ => x v) he
  simpa [centralTupleMap, localToRestricted, RestrictedProduct.mulSingleMonoidHom,
    RestrictedProduct.mulSingle_eq_same, hv] using he'.symm

theorem localInjection_continuous (v : KPHilbert.Place F) :
    Continuous (localInjection F ζ hζ v) := by
  let s : Set (KPHilbert.Place F) := {v}ᶜ
  have hs : Filter.cofinite ≤ Filter.principal s :=
    Filter.le_principal_iff.mpr (Set.finite_singleton v).compl_mem_cofinite
  let f : KPLocalCover.CubicGL2Raw F ζ hζ v →
      RestrictedProduct (fun w => KPLocalCover.CubicGL2Raw F ζ hζ w)
        (fun w => (compact F ζ hζ w : Set _)) (Filter.principal s) := fun g =>
    ⟨Pi.mulSingle v g, by
      intro w hw
      have hwv : w ≠ v := hw
      simpa [Pi.mulSingle_eq_of_ne hwv] using (compact F ζ hζ w).one_mem⟩
  have hf : Continuous f := RestrictedProduct.continuous_rng_of_principal.mpr
    (continuous_mulSingle v)
  exact QuotientGroup.continuous_mk.comp
    ((RestrictedProduct.continuous_inclusion hs).comp hf)

def distinguishedPlace : KPHilbert.Place F :=
  Sum.inl (Classical.choice (inferInstance : Nonempty (InfinitePlace F)))

def centralInjection : rootsOfUnity 3 F →* CubicGL2Adelic F ζ hζ :=
  (localInjection F ζ hζ (distinguishedPlace F)).comp
    (KPLocalCover.centralInjection F ζ hζ (distinguishedPlace F))

theorem localInjection_central (v : KPHilbert.Place F) (ε : rootsOfUnity 3 F) :
    localInjection F ζ hζ v (KPLocalCover.centralInjection F ζ hζ v ε) =
      centralInjection F ζ hζ ε := by
  change amalgamation F ζ hζ (localToRestricted F ζ hζ v
    (KPLocalCover.centralInjection F ζ hζ v ε)) =
    amalgamation F ζ hζ (localToRestricted F ζ hζ (distinguishedPlace F)
    (KPLocalCover.centralInjection F ζ hζ (distinguishedPlace F) ε))
  rw [← centralTupleMap_single, ← centralTupleMap_single]
  apply (div_eq_one.mp ?_)
  rw [← map_div, ← map_div]
  apply (QuotientGroup.eq_one_iff _).mpr
  refine ⟨centralSingle F v ε / centralSingle F (distinguishedPlace F) ε, ?_, rfl⟩
  change centralProduct F (_ / _) = 1
  simp only [map_div, centralProduct_single]
  exact div_self' ε

theorem M_le_ker : M F ζ hζ ≤ (restrictedProjection F ζ hζ).ker := by
  rw [restrictedProjection_kernel]
  rintro x ⟨ε, hε, rfl⟩
  exact ⟨ε, rfl⟩

def projection : CubicGL2Adelic F ζ hζ →* AdelicGL2 F :=
  QuotientGroup.lift (M F ζ hζ) (restrictedProjection F ζ hζ) (M_le_ker F ζ hζ)

@[simp] theorem projection_amalgamation (x : RestrictedCover F ζ hζ) :
    projection F ζ hζ (amalgamation F ζ hζ x) = restrictedProjection F ζ hζ x := rfl

theorem centralInjection_injective : Function.Injective (centralInjection F ζ hζ) := by
  exact (localInjection_injective F ζ hζ (distinguishedPlace F)).comp
    (KPLocalCover.centralInjection_injective F ζ hζ (distinguishedPlace F))

theorem projection_surjective : Function.Surjective (projection F ζ hζ) := by
  intro g
  obtain ⟨x, rfl⟩ := restrictedProjection_surjective F ζ hζ g
  exact ⟨amalgamation F ζ hζ x, rfl⟩

theorem range_centralInjection_eq_ker :
    (centralInjection F ζ hζ).range = (projection F ζ hζ).ker := by
  ext x
  induction x using QuotientGroup.induction_on with | _ g =>
    constructor
    · rintro ⟨ε, he⟩
      rw [← he]
      change restrictedProjection F ζ hζ
        (localToRestricted F ζ hζ (distinguishedPlace F)
          (KPLocalCover.centralInjection F ζ hζ (distinguishedPlace F) ε)) = 1
      rw [← centralTupleMap_single]
      apply (restrictedProjection F ζ hζ).mem_ker.mp
      rw [restrictedProjection_kernel]
      exact ⟨centralSingle F (distinguishedPlace F) ε, rfl⟩
    · intro hg
      have hker : g ∈ (restrictedProjection F ζ hζ).ker := hg
      rw [restrictedProjection_kernel] at hker
      obtain ⟨ε, rfl⟩ := hker
      refine ⟨centralProduct F ε, ?_⟩
      change amalgamation F ζ hζ (localToRestricted F ζ hζ (distinguishedPlace F)
        (KPLocalCover.centralInjection F ζ hζ (distinguishedPlace F) (centralProduct F ε))) = _
      rw [← centralTupleMap_single]
      change amalgamation F ζ hζ (centralTupleMap F ζ hζ
        (centralSingle F (distinguishedPlace F) (centralProduct F ε))) =
        amalgamation F ζ hζ (centralTupleMap F ζ hζ ε)
      apply div_eq_one.mp
      rw [← map_div, ← map_div]
      apply (QuotientGroup.eq_one_iff _).mpr
      refine ⟨centralSingle F (distinguishedPlace F) (centralProduct F ε) / ε, ?_, rfl⟩
      change centralProduct F (_ / _) = 1
      simp only [map_div, centralProduct_single]
      exact div_self' _

theorem centralInjection_central :
    (centralInjection F ζ hζ).range ≤ Subgroup.center (CubicGL2Adelic F ζ hζ) := by
  rintro x ⟨ε, rfl⟩
  rw [Subgroup.mem_center_iff]
  intro y
  induction y using QuotientGroup.induction_on with | _ g =>
    change amalgamation F ζ hζ g * amalgamation F ζ hζ _ =
      amalgamation F ζ hζ _ * amalgamation F ζ hζ g
    rw [← centralTupleMap_single]
    exact congrArg (amalgamation F ζ hζ)
      ((Subgroup.mem_center_iff.mp (centralTupleMap_central F ζ hζ
        ⟨centralSingle F (distinguishedPlace F) ε, rfl⟩)) g)

theorem projection_localInjection (v w : KPHilbert.Place F)
    (g : KPLocalCover.CubicGL2Raw F ζ hζ v) :
    matrixEval F w (projection F ζ hζ (localInjection F ζ hζ v g)) =
      (localToRestricted F ζ hζ v g w).g := by
  exact restrictedProjection_eval F ζ hζ (localToRestricted F ζ hζ v g) w

theorem adelic_discrete_kernel :
    DiscreteTopology (projection F ζ hζ).ker ∧
      letI : TopologicalSpace (rootsOfUnity 3 F) := ⊥
      ∃ e : rootsOfUnity 3 F ≃ₜ (projection F ζ hζ).ker,
        ∀ ε, (e ε).val = centralInjection F ζ hζ ε := by
  letI : IsClosed (M F ζ hζ : Set (RestrictedCover F ζ hζ)) := M_closed F ζ hζ
  letI : TopologicalSpace (rootsOfUnity 3 F) := ⊥
  letI : DiscreteTopology (rootsOfUnity 3 F) := ⟨rfl⟩
  let f : rootsOfUnity 3 F → (projection F ζ hζ).ker := fun ε =>
    ⟨centralInjection F ζ hζ ε, by
      rw [← range_centralInjection_eq_ker]
      exact ⟨ε, rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro ε δ h
      exact centralInjection_injective F ζ hζ (congrArg Subtype.val h)
    · intro x
      have hx : x.val ∈ (centralInjection F ζ hζ).range := by
        rw [range_centralInjection_eq_ker]
        exact x.property
      obtain ⟨ε, hε⟩ := hx
      exact ⟨ε, Subtype.ext hε⟩
  let e := Equiv.ofBijective f hf
  letI : Finite (projection F ζ hζ).ker := Finite.of_equiv _ e
  letI : DiscreteTopology (projection F ζ hζ).ker := inferInstance
  exact ⟨inferInstance, e.toHomeomorphOfDiscrete, fun _ => rfl⟩

set_option backward.isDefEq.respectTransparency false in
private theorem local_secondCountable (v : KPHilbert.Place F) :
    SecondCountableTopology (KPLocalCover.CubicGL2Raw F ζ hζ v) := by
  cases v with
  | inl w =>
    letI : SecondCountableTopology w.Completion := by
      rcases w.isReal_or_isComplex with hv | hv
      · exact (InfinitePlace.Completion.isometryEquivRealOfIsReal hv).toHomeomorph.isEmbedding.secondCountableTopology
      · exact (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hv).toHomeomorph.isEmbedding.secondCountableTopology
    letI : SecondCountableTopology (Matrix (Fin 2) (Fin 2) w.Completion) := by
      change SecondCountableTopology (Fin 2 → Fin 2 → w.Completion)
      infer_instance
    letI : SecondCountableTopology (KPHilbert.Completion F (Sum.inl w)) := by
      change SecondCountableTopology w.Completion
      infer_instance
    letI : SecondCountableTopology (KPLocalCover.LocalGL2 F (Sum.inl w)) := by
      haveI : SecondCountableTopology (Matrix (Fin 2) (Fin 2) (KPHilbert.Completion F (Sum.inl w))) := by
        change SecondCountableTopology (Fin 2 → Fin 2 → KPHilbert.Completion F (Sum.inl w))
        infer_instance
      letI : SecondCountableTopology (Matrix (Fin 2) (Fin 2) (KPHilbert.Completion F (Sum.inl w)))ᵐᵒᵖ :=
        MulOpposite.opHomeomorph.symm.secondCountableTopology
      exact Units.isEmbedding_embedProduct.secondCountableTopology
    letI : TopologicalSpace (rootsOfUnity 3 F) := ⊥
    have hi : Topology.IsEmbedding (KPLocalChartTopology.complexCoordinates F ζ hζ w) :=
      ⟨⟨rfl⟩, (KPLocalChartTopology.complexCoordinates F ζ hζ w).injective⟩
    exact hi.secondCountableTopology
  | inr q =>
    letI : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
    letI : TopologicalSpace.SeparableSpace (q.adicCompletion F) :=
      ⟨⟨Set.range (algebraMap F (q.adicCompletion F)), Set.countable_range _,
        HeightOneSpectrum.denseRange_algebraMap F q⟩⟩
    letI : SecondCountableTopology (q.adicCompletion F) := inferInstance
    letI : SecondCountableTopology (KPHilbert.Completion F (Sum.inr q)) := by
      change SecondCountableTopology (q.adicCompletion F)
      infer_instance
    letI : SecondCountableTopology (Matrix (Fin 2) (Fin 2) (KPHilbert.Completion F (Sum.inr q))) := by
      change SecondCountableTopology (Fin 2 → Fin 2 → KPHilbert.Completion F (Sum.inr q))
      infer_instance
    letI : SecondCountableTopology (Matrix (Fin 2) (Fin 2) (KPHilbert.Completion F (Sum.inr q)))ᵐᵒᵖ :=
      MulOpposite.opHomeomorph.symm.secondCountableTopology
    letI : SecondCountableTopology (KPLocalCover.LocalGL2 F (Sum.inr q)) :=
      Units.isEmbedding_embedProduct.secondCountableTopology
    letI : SecondCountableTopology (KPLocalCube.LocalGL2 F q) := by
      letI : SecondCountableTopology (Matrix (Fin 2) (Fin 2) (KPLocalCube.LocalField F q)) := by
        change SecondCountableTopology (Fin 2 → Fin 2 → q.adicCompletion F)
        infer_instance
      letI : SecondCountableTopology (Matrix (Fin 2) (Fin 2) (KPLocalCube.LocalField F q))ᵐᵒᵖ :=
        MulOpposite.opHomeomorph.symm.secondCountableTopology
      exact Units.isEmbedding_embedProduct.secondCountableTopology
    let m := depth F ζ hζ q
    have hm := depth_admissible F ζ hζ q
    let U (g : KPLocalCover.LocalGL2 F (Sum.inr q)) : Set (KPLocalCover.LocalGL2 F (Sum.inr q)) :=
      Set.range ((Homeomorph.mulLeft g) ∘ (Subtype.val : KPLocalCube.Gamma F q m → _))
    have hU (g : KPLocalCover.LocalGL2 F (Sum.inr q)) : U g ∈ 𝓝 g := by
      have ho : Topology.IsOpenEmbedding ((Homeomorph.mulLeft g) ∘
          (Subtype.val : KPLocalCube.Gamma F q m → _)) := (Homeomorph.mulLeft g).isOpenEmbedding.comp
        (KPLocalCube.Gamma_compact_open F q m hm.1).2.isOpenEmbedding_subtypeVal
      have heq : (Homeomorph.mulLeft g : _ → _) ∘ (Subtype.val : KPLocalCube.Gamma F q m → _) =
          (fun k : KPLocalCube.Gamma F q m => g * k.val) := rfl
      have hopen : IsOpen (U g) := by
        simpa only [U, Set.image_univ, heq] using ho.isOpen_range
      apply hopen.mem_nhds
      exact ⟨1, mul_one g⟩
    obtain ⟨s, hs, hcover⟩ := LindelofSpace.elim_nhds_subcover U hU
    letI : Countable s := hs.to_subtype
    let V (g : s) : Set (KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr q)) :=
      {x | x.g ∈ U g.val}
    have hV (g : s) : IsOpen (V g) := by
      have ho := (Homeomorph.mulLeft g.val).isOpenEmbedding.comp
        (KPLocalCube.Gamma_compact_open F q m hm.1).2.isOpenEmbedding_subtypeVal
      exact ho.isOpen_range.preimage
        (KPLocalChartTopology.finite_projection F ζ hζ q m hm).1.continuous
    letI : ∀ g : s, SecondCountableTopology (V g) := fun g => by
      letI : TopologicalSpace (rootsOfUnity 3 F) := ⊥
      letI : SecondCountableTopology (KPLocalCube.Gamma F q m) :=
        Topology.IsEmbedding.subtypeVal.secondCountableTopology
      letI : SecondCountableTopology (rootsOfUnity 3 F) := inferInstance
      obtain ⟨e, _⟩ := KPLocalChartTopology.finite_three_sheet_trivialization F ζ hζ q m hm g.val
      have heq : V g = {x : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr q) |
          x.g ∈ (fun k : KPLocalCube.Gamma F q m => g.val * k.val) '' Set.univ} := by
        ext x
        simp only [V, U, Set.mem_setOf_eq, Set.image_univ]
        rfl
      rw [heq]
      exact e.symm.secondCountableTopology
    apply TopologicalSpace.secondCountableTopology_of_countable_cover hV
    apply Set.eq_univ_of_forall
    intro x
    have hx : x.g ∈ ⋃ g ∈ s, U g := by rw [hcover]; trivial
    obtain ⟨g, hg, hx⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion.mpr ⟨⟨g, hg⟩, hx⟩

set_option backward.isDefEq.respectTransparency false in
private theorem restricted_secondCountable : SecondCountableTopology (RestrictedCover F ζ hζ) := by
  letI : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  letI : Countable (𝓞 F) := Function.Injective.countable RingOfIntegers.coe_injective
  letI : Countable (Ideal (𝓞 F)) := by
    have h : Function.Surjective (fun s : Finset (𝓞 F) => Ideal.span (↑s : Set (𝓞 F))) := by
      intro I
      exact IsNoetherian.noetherian I
    exact h.countable
  letI : Countable (HeightOneSpectrum (𝓞 F)) :=
    Function.Injective.countable (fun _ _ h => HeightOneSpectrum.ext h)
  letI : ∀ v : KPHilbert.Place F, SecondCountableTopology
      (KPLocalCover.CubicGL2Raw F ζ hζ v) := local_secondCountable F ζ hζ
  let X := fun v : KPHilbert.Place F => KPLocalCover.CubicGL2Raw F ζ hζ v
  let C := fun v : KPHilbert.Place F => (compact F ζ hζ v : Set (X v))
  let f (s : Finset (KPHilbert.Place F)) :=
    RestrictedProduct.inclusion X C (Filter.le_principal_iff.mpr s.finite_toSet.compl_mem_cofinite)
  let U (s : Finset (KPHilbert.Place F)) : Set (RestrictedCover F ζ hζ) := Set.range (f s)
  have hf (s : Finset (KPHilbert.Place F)) : Topology.IsOpenEmbedding (f s) :=
    RestrictedProduct.isOpenEmbedding_inclusion_principal (compact_open F ζ hζ) _
  letI (s : Finset (KPHilbert.Place F)) :
      SecondCountableTopology (RestrictedProduct X C (Filter.principal (↑s : Set _)ᶜ)) :=
    RestrictedProduct.isEmbedding_coe_of_principal.secondCountableTopology
  letI : ∀ s : Finset (KPHilbert.Place F), SecondCountableTopology (U s) :=
    fun s => (hf s).toIsEmbedding.toHomeomorph.symm.secondCountableTopology
  apply TopologicalSpace.secondCountableTopology_of_countable_cover (U := U) (fun s => (hf s).isOpen_range)
  apply Set.eq_univ_of_forall
  intro a
  have ha : {v | a v ∉ compact F ζ hζ v}.Finite := a.2
  apply Set.mem_iUnion_of_mem ha.toFinset
  refine Set.mem_range.mpr ⟨⟨a.1, ?_⟩, rfl⟩
  intro v hv
  change a v ∈ compact F ζ hζ v
  simpa using hv

theorem adelic_topological_cover :
    T2Space (CubicGL2Adelic F ζ hζ) ∧ LocallyCompactSpace (CubicGL2Adelic F ζ hζ) ∧
      IsTopologicalGroup (CubicGL2Adelic F ζ hζ) ∧
      IsLocalHomeomorph (projection F ζ hζ) := by
  have hcompact : ∀ᶠ v : KPHilbert.Place F in Filter.cofinite,
      IsCompact (compact F ζ hζ v : Set (KPLocalCover.CubicGL2Raw F ζ hζ v)) := by
    have hfin : (Set.range (Sum.inl : InfinitePlace F → KPHilbert.Place F)).Finite :=
      Set.finite_range _
    filter_upwards [hfin.compl_mem_cofinite] with v hv
    cases v with
    | inl w => exact (hv ⟨w, rfl⟩).elim
    | inr q => exact (finiteCompact_compact_open F ζ hζ q).1
  letI : LocallyCompactSpace (RestrictedCover F ζ hζ) :=
    RestrictedProduct.locallyCompactSpace_of_group
      (fun v => KPLocalCover.CubicGL2Raw F ζ hζ v) (B := compact F ζ hζ) hcompact
  letI : IsClosed (M F ζ hζ : Set (RestrictedCover F ζ hζ)) := M_closed F ζ hζ
  refine ⟨inferInstance, inferInstance, inferInstance, ?_⟩
  have hc : Continuous (projection F ζ hζ) :=
    (QuotientGroup.isQuotientMap_mk (M F ζ hζ)).continuous_iff.mpr
      (restrictedProjection_continuous F ζ hζ)
  have ho_raw : IsOpenMap (restrictedProjection F ζ hζ) := by
    letI : SecondCountableTopology (RestrictedCover F ζ hζ) :=
      restricted_secondCountable F ζ hζ
    letI : SigmaCompactSpace (RestrictedCover F ζ hζ) := inferInstance
    letI : LocallyCompactSpace (Adeles F) := KPAdelicTopology.adeles_locallyCompactSpace F
    letI : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) (Adeles F)) := by
      change LocallyCompactSpace (Fin 2 → Fin 2 → Adeles F)
      infer_instance
    letI : LocallyCompactSpace (AdelicGL2 F) := inferInstance
    exact (restrictedProjection F ζ hζ).isOpenMap_of_sigmaCompact
        (restrictedProjection_surjective F ζ hζ) (restrictedProjection_continuous F ζ hζ)
  have ho : IsOpenMap (projection F ζ hζ) :=
    IsOpenMap.of_comp QuotientGroup.continuous_mk
      (QuotientGroup.mk'_surjective (M F ζ hζ)) ho_raw
  haveI : DiscreteTopology (projection F ζ hζ).ker := (adelic_discrete_kernel F ζ hζ).1
  exact ((ho.isQuotientMap hc (projection_surjective F ζ hζ)).isQuotientCoveringMap_of_isDiscrete_ker_monoidHom
      (SetLike.isDiscrete_iff_discreteTopology.mpr inferInstance)).isLocalHomeomorph

end
end DedekindZetaZeroFree.KPAdelicCoverCertificatesRaw

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Kubota.AdelicCover.PGLCentralExtension
section






open scoped NumberField Classical BigOperators
open NumberField IsDedekindDomain Topology

namespace DedekindZetaZeroFree.KPAdelicCoverCertificatesRaw
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4000
variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

attribute [local instance] localTopology

abbrev Ideles := (Adeles F)ˣ

def scalarCoordinates (z : Ideles F) (v : KPHilbert.Place F) :
    KPLocalCover.CubicGL2Raw F ζ hζ v :=
  KPScalarSplitCentral.scalarHom F ζ hζ v (Units.map (adeleEval F v) z)

theorem scalarTuple_restricted (z : Ideles F) :
    ∀ᶠ v in Filter.cofinite,
      scalarCoordinates F ζ hζ z v ∈ (compact F ζ hζ v : Set _) := by
 have he : ∀ᶠ q in Filter.cofinite,
     scalarCoordinates F ζ hζ z (Sum.inr q) ∈ (finiteCompact F ζ hζ q : Set _) := by
   filter_upwards [z.val.2.2, z.inv.2.2, (bad_finite F).eventually_cofinite_notMem] with q hz hi hb
   letI : ValuativeRel (q.adicCompletion F) := ClassFieldTheory.finitePlaceCompletionValuativeRel F q
   have hm (a : q.adicCompletion F) (ha : a ∈ q.adicCompletionIntegers F) : a ∈ KPTameCompact.O F q := by
     rw [Valuation.mem_integer_iff]
     rw [← map_one (ValuativeRel.valuation (KPLocalCube.LocalField F q)), ← Valuation.Compatible.vle_iff_le]
     change Valued.v a ≤ Valued.v (1 : q.adicCompletion F)
     simpa only [map_one, HeightOneSpectrum.mem_adicCompletionIntegers] using ha
   let u : (KPTameCompact.O F q)ˣ :=
     ⟨⟨z.val.2 q, hm _ hz⟩, ⟨z.inv.2 q, hm _ hi⟩,
       by apply Subtype.ext; exact congrArg (fun a : Adeles F => a.2 q) z.val_inv,
       by apply Subtype.ext; exact congrArg (fun a : Adeles F => a.2 q) z.inv_val⟩
   have hu : KPTameCompact.unitInclusion F q u = Units.map (adeleEval F (Sum.inr q)) z := Units.ext rfl
   have hb' : ¬ Bad F q := hb
   simp only [finiteCompact, dif_neg hb', SetLike.mem_coe]
   refine ⟨Matrix.GeneralLinearGroup.scalar (Fin 2) u, ?_⟩
   change KPGoodCompactSplitting.kStar F ζ hζ q _ _ = _
   rw [show scalarCoordinates F ζ hζ z (Sum.inr q) =
      KPScalarSplitCentral.scalarHom F ζ hζ (Sum.inr q) (KPTameCompact.unitInclusion F q u) from congrArg _ hu.symm]
   exact (KPScalarSplitCentral.good_compact_unit_scalar F ζ hζ q (fun h => hb' (Or.inr h)) u).symm
 rw [Filter.eventually_cofinite, ← Set.finite_preimage_inl_and_inr]
 constructor
 · exact Set.toFinite _
 · exact Filter.eventually_cofinite.mp he

def scalarTupleValue (z : Ideles F) : RestrictedCover F ζ hζ :=
  ⟨scalarCoordinates F ζ hζ z, scalarTuple_restricted F ζ hζ z⟩

theorem scalarTupleValue_one : scalarTupleValue F ζ hζ 1 = 1 := by
  apply RestrictedProduct.ext
  intro v
  change KPScalarSplitCentral.scalarHom F ζ hζ v (Units.map (adeleEval F v).toMonoidHom 1) = 1
  simp

theorem scalarTupleValue_mul (z z' : Ideles F) :
    scalarTupleValue F ζ hζ (z * z') = scalarTupleValue F ζ hζ z * scalarTupleValue F ζ hζ z' := by
  apply RestrictedProduct.ext
  intro v
  change KPScalarSplitCentral.scalarHom F ζ hζ v (Units.map (adeleEval F v) (z * z')) =
    KPScalarSplitCentral.scalarHom F ζ hζ v (Units.map (adeleEval F v) z) *
      KPScalarSplitCentral.scalarHom F ζ hζ v (Units.map (adeleEval F v) z')
  simp

def scalarTuple : Ideles F →* RestrictedCover F ζ hζ where
  toFun := scalarTupleValue F ζ hζ
  map_one' := scalarTupleValue_one F ζ hζ
  map_mul' := scalarTupleValue_mul F ζ hζ

def scalarHom : Ideles F →* CubicGL2Adelic F ζ hζ :=
  (amalgamation F ζ hζ).comp (scalarTuple F ζ hζ)

theorem projection_scalarHom (z : Ideles F) :
    projection F ζ hζ (scalarHom F ζ hζ z) = Matrix.GeneralLinearGroup.scalar (Fin 2) z := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  apply Prod.ext
  · funext w
    change (Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.map (adeleEval F (Sum.inl w)).toMonoidHom z)) i j = _
    by_cases h : i = j <;> simp [Matrix.scalar, Matrix.diagonal, adeleEval, h] <;> rfl
  · apply RestrictedProduct.ext
    intro q
    change (Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.map (adeleEval F (Sum.inr q)).toMonoidHom z)) i j = _
    by_cases h : i = j <;> simp [Matrix.scalar, Matrix.diagonal, adeleEval, h] <;> rfl

private theorem test_scalar_embedding (R : Type*) [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [T2Space R] :
    IsClosedEmbedding (Matrix.GeneralLinearGroup.scalar (Fin 2) (R := R)) := by
  let f : R →+* Matrix (Fin 2) (Fin 2) R := Matrix.scalar (Fin 2)
  have hc : Continuous f := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    by_cases h : i = j <;> simp [f, Matrix.scalar, Matrix.diagonal, h]
    · exact continuous_id
    · exact continuous_const
  have hi : IsEmbedding f :=
    .of_leftInverse (f := fun a : Matrix (Fin 2) (Fin 2) R => a 0 0)
      (g := f) (by intro x; simp [f, Matrix.scalar])
      ((continuous_apply 0).comp (continuous_apply 0)) hc
  have hr : Set.range f = {a | a = f (a 0 0)} := by
    ext a
    constructor
    · rintro ⟨x, rfl⟩; simp [f, Matrix.scalar]
    · intro h; exact ⟨a 0 0, h.symm⟩
  have hf : IsClosedEmbedding f := ⟨hi, hr ▸ isClosed_eq continuous_id (hc.comp ((continuous_apply 0).comp (continuous_apply 0)))⟩
  exact hf.units_map

private theorem eval_cont (v : KPHilbert.Place F) : Continuous (adeleEval F v) := by
  cases v with
  | inl w => exact (continuous_apply w).comp continuous_fst
  | inr q => exact (RestrictedProduct.continuous_eval q).comp continuous_snd

private theorem local_scalar_cont (v : KPHilbert.Place F) :
    Continuous (KPScalarSplitCentral.scalarHom F ζ hζ v) := by
  cases v with
  | inl w => exact (KPScalarSplitCentral.complex_continuous_closed F ζ hζ w).1
  | inr q => exact (KPScalarSplitCentral.finite_continuous_closed F ζ hζ q _ (depth_admissible F ζ hζ q)).1

private theorem coordinate_cont (v : KPHilbert.Place F) :
    Continuous (fun z : Ideles F => scalarCoordinates F ζ hζ z v) :=
  (local_scalar_cont F ζ hζ v).comp ((eval_cont F v).units_map _)

private theorem integral_scalar_mem (z : Ideles F) (q : HeightOneSpectrum (𝓞 F))
    (hz : z.val.2 q ∈ q.adicCompletionIntegers F)
    (hi : z.inv.2 q ∈ q.adicCompletionIntegers F) (hb : ¬ Bad F q) :
    scalarCoordinates F ζ hζ z (Sum.inr q) ∈ compact F ζ hζ (Sum.inr q) := by
  letI : ValuativeRel (q.adicCompletion F) := ClassFieldTheory.finitePlaceCompletionValuativeRel F q
  have hm (a : q.adicCompletion F) (ha : a ∈ q.adicCompletionIntegers F) : a ∈ KPTameCompact.O F q := by
    rw [Valuation.mem_integer_iff]
    rw [← map_one (ValuativeRel.valuation (KPLocalCube.LocalField F q)), ← Valuation.Compatible.vle_iff_le]
    change Valued.v a ≤ Valued.v (1 : q.adicCompletion F)
    simpa only [map_one, HeightOneSpectrum.mem_adicCompletionIntegers] using ha
  let u : (KPTameCompact.O F q)ˣ :=
    ⟨⟨z.val.2 q, hm _ hz⟩, ⟨z.inv.2 q, hm _ hi⟩,
      by apply Subtype.ext; exact congrArg (fun a : Adeles F => a.2 q) z.val_inv,
      by apply Subtype.ext; exact congrArg (fun a : Adeles F => a.2 q) z.inv_val⟩
  have hu : KPTameCompact.unitInclusion F q u = Units.map (adeleEval F (Sum.inr q)) z := Units.ext rfl
  simp only [compact, finiteCompact, dif_neg hb, SetLike.mem_coe]
  refine ⟨Matrix.GeneralLinearGroup.scalar (Fin 2) u, ?_⟩
  change KPGoodCompactSplitting.kStar F ζ hζ q _ _ = _
  rw [show scalarCoordinates F ζ hζ z (Sum.inr q) =
    KPScalarSplitCentral.scalarHom F ζ hζ (Sum.inr q) (KPTameCompact.unitInclusion F q u) from congrArg _ hu.symm]
  exact (KPScalarSplitCentral.good_compact_unit_scalar F ζ hζ q (fun h => hb (Or.inr h)) u).symm

private theorem tuple_cont : Continuous (scalarTuple F ζ hζ) := by
  letI : ∀ v : KPHilbert.Place F, IsTopologicalGroup (KPLocalCover.CubicGL2Raw F ζ hζ v) := by
    intro v
    cases v with
    | inl w => exact (KPLocalChartTopology.complex_topological_cover F ζ hζ w).2.2.1
    | inr q => exact (KPLocalChartTopology.finite_topological_group F ζ hζ q _ (depth_admissible F ζ hζ q)).2.2
  letI : Fact (∀ v, IsOpen (compact F ζ hζ v : Set (KPLocalCover.CubicGL2Raw F ζ hζ v))) := ⟨compact_open F ζ hζ⟩
  apply continuous_of_continuousAt_one (scalarTuple F ζ hζ)
  let U : Set (Ideles F) := {z | (∀ q, ¬Bad F q → z.val.2 q ∈ q.adicCompletionIntegers F) ∧
    (∀ q, ¬Bad F q → z.inv.2 q ∈ q.adicCompletionIntegers F)}
  have hO : ∀ q : HeightOneSpectrum (𝓞 F), IsOpen (q.adicCompletionIntegers F : Set (q.adicCompletion F)) := by
    intro q
    exact Valued.isOpen_valuationSubring _
  have hv : Continuous (fun z : Ideles F => z.val.2) :=
    continuous_snd.comp (Units.continuous_val (M := Adeles F))
  have hi : Continuous (fun z : Ideles F => z.inv.2) :=
    continuous_snd.comp (Units.continuous_coe_inv (M := Adeles F))
  have hU : IsOpen U :=
    ((RestrictedProduct.isOpen_forall_imp_mem hO).preimage hv).inter
      ((RestrictedProduct.isOpen_forall_imp_mem hO).preimage hi)
  have h1 : (1 : Ideles F) ∈ U := by
    constructor <;> intro q hq <;> exact one_mem _
  let S : Set (KPHilbert.Place F) := {v | match v with | .inl _ => True | .inr q => ¬Bad F q}
  have hS : Filter.cofinite ≤ Filter.principal S := by
    rw [Filter.le_principal_iff]
    change ∀ᶠ v in Filter.cofinite, v ∈ S
    rw [Filter.eventually_cofinite, ← Set.finite_preimage_inl_and_inr]
    constructor
    · exact Set.toFinite _
    · simpa [S] using bad_finite F
  let f : U → RestrictedProduct (fun v => KPLocalCover.CubicGL2Raw F ζ hζ v)
      (fun v => (compact F ζ hζ v : Set _)) (Filter.principal S) :=
    fun z => ⟨scalarCoordinates F ζ hζ z, by
      intro v hv
      cases v with
      | inl w => exact Subgroup.mem_top (scalarCoordinates F ζ hζ z (Sum.inl w))
      | inr q => exact integral_scalar_mem F ζ hζ z q (z.property.1 q hv) (z.property.2 q hv) hv⟩
  have hf : Continuous f := RestrictedProduct.continuous_rng_of_principal.mpr
    (continuous_pi (fun v => (coordinate_cont F ζ hζ v).comp continuous_subtype_val))
  have hr : Continuous (U.domRestrict (scalarTuple F ζ hζ)) :=
    (RestrictedProduct.continuous_inclusion hS).comp hf
  exact (continuousOn_iff_continuous_restrict.mpr hr).continuousAt (hU.mem_nhds h1)

theorem scalarHom_continuous_closed : Continuous (scalarHom F ζ hζ) ∧
    IsClosed (Set.range (scalarHom F ζ hζ)) := by
  obtain ⟨ht, hl, hg, hp⟩ := adelic_topological_cover F ζ hζ
  letI := ht
  letI := hl
  letI := hg
  have hc : Continuous (scalarHom F ζ hζ) :=
    QuotientGroup.continuous_mk.comp (tuple_cont F ζ hζ)
  refine ⟨hc, ?_⟩
  letI : T2Space (Adeles F) := by
    change T2Space ((∀ w : InfinitePlace F, w.Completion) ×
      RestrictedProduct (fun q : HeightOneSpectrum (𝓞 F) => q.adicCompletion F)
        (fun q => (q.adicCompletionIntegers F : Set _)) Filter.cofinite)
    infer_instance
  have he : Topology.IsClosedEmbedding
      ((projection F ζ hζ) ∘ (scalarHom F ζ hζ)) := by
    have hh : (projection F ζ hζ) ∘ (scalarHom F ζ hζ) =
        Matrix.GeneralLinearGroup.scalar (Fin 2) := by
      funext z
      exact projection_scalarHom F ζ hζ z
    rw [hh]
    exact test_scalar_embedding (Adeles F)
  exact (isProperMap_of_comp_of_t2 hc hp.continuous he.isProperMap).isClosed_range

theorem scalarHom_central :
    (scalarHom F ζ hζ).range ≤ Subgroup.center (CubicGL2Adelic F ζ hζ) := by
  rintro x ⟨z, rfl⟩
  rw [Subgroup.mem_center_iff]
  intro y
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (M F ζ hζ) y
  change amalgamation F ζ hζ y * amalgamation F ζ hζ (scalarTuple F ζ hζ z) =
    amalgamation F ζ hζ (scalarTuple F ζ hζ z) * amalgamation F ζ hζ y
  rw [← map_mul, ← map_mul]
  congr 1
  apply RestrictedProduct.ext
  intro v
  exact Subgroup.mem_center_iff.mp
    (KPScalarSplitCentral.scalarHom_range_le_center F ζ hζ v
      (MonoidHom.mem_range.mpr ⟨Units.map (adeleEval F v) z, rfl⟩)) (y v)

def splitScalarSubgroup : Subgroup (CubicGL2Adelic F ζ hζ) := (scalarHom F ζ hζ).range

instance splitScalarSubgroup_normal : (splitScalarSubgroup F ζ hζ).Normal :=
  Subgroup.normal_of_le_center (scalarHom_central F ζ hζ)

abbrev CubicPGL2Adelic := CubicGL2Adelic F ζ hζ ⧸ splitScalarSubgroup F ζ hζ

def scalarQuotient : CubicGL2Adelic F ζ hζ →* CubicPGL2Adelic F ζ hζ :=
  QuotientGroup.mk' (splitScalarSubgroup F ζ hζ)

def scalarSubgroup : Subgroup (AdelicGL2 F) :=
  (Matrix.GeneralLinearGroup.scalar (Fin 2) : Ideles F →* AdelicGL2 F).range

theorem scalarSubgroup_central : scalarSubgroup F ≤ Subgroup.center (AdelicGL2 F) := by
  rintro x ⟨z, rfl⟩
  rw [Subgroup.mem_center_iff]
  intro y
  exact (Matrix.GeneralLinearGroup.scalar_commute z y).symm

instance scalarSubgroup_normal : (scalarSubgroup F).Normal :=
  Subgroup.normal_of_le_center (scalarSubgroup_central F)

abbrev AdelicPGL2 := AdelicGL2 F ⧸ scalarSubgroup F

theorem splitScalar_le_ker : splitScalarSubgroup F ζ hζ ≤
    ((QuotientGroup.mk' (scalarSubgroup F)).comp (projection F ζ hζ)).ker := by
  rintro x ⟨z, rfl⟩
  change QuotientGroup.mk' (scalarSubgroup F) (projection F ζ hζ (scalarHom F ζ hζ z)) = 1
  rw [projection_scalarHom]
  exact (QuotientGroup.eq_one_iff _).mpr ⟨z, rfl⟩

def pglProjection : CubicPGL2Adelic F ζ hζ →* AdelicPGL2 F :=
  QuotientGroup.lift (splitScalarSubgroup F ζ hζ)
    ((QuotientGroup.mk' (scalarSubgroup F)).comp (projection F ζ hζ))
    (splitScalar_le_ker F ζ hζ)

def pglCentralInjection : rootsOfUnity 3 F →* CubicPGL2Adelic F ζ hζ :=
  (scalarQuotient F ζ hζ).comp (centralInjection F ζ hζ)

private theorem projection_centralInjection (ε : rootsOfUnity 3 F) :
    projection F ζ hζ (centralInjection F ζ hζ ε) = 1 := by
  exact show centralInjection F ζ hζ ε ∈ (projection F ζ hζ).ker from
    (range_centralInjection_eq_ker F ζ hζ) ▸ (MonoidHom.mem_range.mpr ⟨ε, rfl⟩)

private theorem scalarMatrix_injective :
    Function.Injective (Matrix.GeneralLinearGroup.scalar (Fin 2) : Ideles F →* AdelicGL2 F) := by
  intro z z' h
  apply Units.ext
  have hh := congrArg (fun g : AdelicGL2 F => g 0 0) h
  simpa [Matrix.scalar] using hh

theorem pglCentralInjection_injective : Function.Injective (pglCentralInjection F ζ hζ) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply le_antisymm _ bot_le
  intro ε hε
  have hm : centralInjection F ζ hζ ε ∈ splitScalarSubgroup F ζ hζ :=
    (QuotientGroup.eq_one_iff _).mp hε
  obtain ⟨z, hz⟩ := hm
  have hp := congrArg (projection F ζ hζ) hz
  rw [projection_scalarHom, projection_centralInjection] at hp
  have hz1 : z = 1 := scalarMatrix_injective F (hp.trans (map_one _).symm)
  subst z
  have hc : centralInjection F ζ hζ ε = centralInjection F ζ hζ 1 := by
    simpa using hz.symm
  exact centralInjection_injective F ζ hζ hc

theorem pglProjection_surjective : Function.Surjective (pglProjection F ζ hζ) := by
  unfold pglProjection
  apply QuotientGroup.lift_surjective_of_surjective
  exact (QuotientGroup.mk'_surjective (scalarSubgroup F)).comp (projection_surjective F ζ hζ)

theorem pglCentralInjection_kernel :
    (pglCentralInjection F ζ hζ).range = (pglProjection F ζ hζ).ker := by
  apply le_antisymm
  · rintro x ⟨ε, rfl⟩
    change QuotientGroup.mk' (scalarSubgroup F) (projection F ζ hζ (centralInjection F ζ hζ ε)) = 1
    rw [projection_centralInjection, map_one]
  · intro x hx
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (splitScalarSubgroup F ζ hζ) x
    have hy : projection F ζ hζ y ∈ scalarSubgroup F :=
      (QuotientGroup.eq_one_iff _).mp hx
    obtain ⟨z, hz⟩ := hy
    have hk : y * (scalarHom F ζ hζ z)⁻¹ ∈ (projection F ζ hζ).ker := by
      change projection F ζ hζ (y * (scalarHom F ζ hζ z)⁻¹) = 1
      rw [map_mul, map_inv, projection_scalarHom, hz, mul_inv_cancel]
    rw [← range_centralInjection_eq_ker F ζ hζ] at hk
    obtain ⟨ε, hε⟩ := hk
    refine ⟨ε, ?_⟩
    change scalarQuotient F ζ hζ (centralInjection F ζ hζ ε) = scalarQuotient F ζ hζ y
    rw [hε, map_mul, map_inv]
    have hs : scalarQuotient F ζ hζ (scalarHom F ζ hζ z) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr ⟨z, rfl⟩
    rw [hs, inv_one, mul_one]

theorem pglCentralInjection_central :
    (pglCentralInjection F ζ hζ).range ≤ Subgroup.center (CubicPGL2Adelic F ζ hζ) := by
  rw [pglCentralInjection, MonoidHom.range_comp]
  exact le_trans (Subgroup.map_mono (centralInjection_central F ζ hζ))
    (Subgroup.map_center_le_center (QuotientGroup.mk'_surjective _))

theorem adelic_pgl_topological_cover :
    T2Space (CubicPGL2Adelic F ζ hζ) ∧ LocallyCompactSpace (CubicPGL2Adelic F ζ hζ) ∧
      IsTopologicalGroup (CubicPGL2Adelic F ζ hζ) ∧
      IsLocalHomeomorph (pglProjection F ζ hζ) := by
 obtain ⟨ht, hl, hg, hp⟩ := adelic_topological_cover F ζ hζ
 letI := ht
 letI := hl
 letI := hg
 letI : IsClosed (splitScalarSubgroup F ζ hζ : Set (CubicGL2Adelic F ζ hζ)) := (scalarHom_continuous_closed F ζ hζ).2
 refine ⟨inferInstance, inferInstance, inferInstance, ?_⟩
 have hq := QuotientGroup.isOpenQuotientMap_mk (N := splitScalarSubgroup F ζ hζ)
 have hc : Continuous (pglProjection F ζ hζ) := by
   rw [← hq.continuous_comp_iff]
   exact QuotientGroup.continuous_mk.comp hp.continuous
 have ho : IsOpenMap (pglProjection F ζ hζ) := by
   intro U hU
   have hr : pglProjection F ζ hζ '' U =
       QuotientGroup.mk '' (projection F ζ hζ '' (QuotientGroup.mk ⁻¹' U)) := by
     ext x
     constructor
     · rintro ⟨y, hy, rfl⟩
       obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective y
       exact ⟨projection F ζ hζ z, ⟨z, hy, rfl⟩, rfl⟩
     · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
       exact ⟨QuotientGroup.mk z, hz, rfl⟩
   rw [hr]
   exact QuotientGroup.isOpenMap_coe _ (hp.isOpenMap _ (hU.preimage QuotientGroup.continuous_mk))
 have hk : IsDiscrete ((pglProjection F ζ hζ).ker : Set (CubicPGL2Adelic F ζ hζ)) := by
   rw [← pglCentralInjection_kernel F ζ hζ]
   exact (Set.finite_range (pglCentralInjection F ζ hζ)).isDiscrete
 exact ((ho.isQuotientMap hc (pglProjection_surjective F ζ hζ)).isQuotientCoveringMap_of_isDiscrete_ker_monoidHom hk).isLocalHomeomorph

end
end DedekindZetaZeroFree.KPAdelicCoverCertificatesRaw

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Kubota.AdelicCover.PGLAmalgamationTopology
section






open scoped NumberField Classical BigOperators
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.KPAdelicCoverCertificatesRaw
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4000
variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

attribute [local instance] localTopology

def pglCompact (v : KPHilbert.Place F) : Subgroup (KPPGLLocalCover.CubicPGL2 F ζ hζ v) :=
  (compact F ζ hζ v).map (KPPGLLocalCover.coverQuotient F ζ hζ v)

def pglLocalTopology (v : KPHilbert.Place F) :
    TopologicalSpace (KPPGLLocalCover.CubicPGL2 F ζ hζ v) := inferInstance

attribute [local instance] pglLocalTopology

abbrev RestrictedPGLCover := RestrictedProduct
  (fun v : KPHilbert.Place F => KPPGLLocalCover.CubicPGL2 F ζ hζ v)
  (fun v => (pglCompact F ζ hζ v : Set _)) Filter.cofinite

def restrictedPGLQuotient : RestrictedCover F ζ hζ →* RestrictedPGLCover F ζ hζ :=
  RestrictedProduct.mapAlongMonoidHom _ _ id Filter.tendsto_id
    (fun v => KPPGLLocalCover.coverQuotient F ζ hζ v)
    (Filter.Eventually.of_forall (fun v => by
      intro g hg
      exact ⟨g, hg, rfl⟩))

def pglCentralTupleMap : CentralTuples F →* RestrictedPGLCover F ζ hζ :=
  (restrictedPGLQuotient F ζ hζ).comp (centralTupleMap F ζ hζ)

def pglM : Subgroup (RestrictedPGLCover F ζ hζ) :=
  (centralProduct F).ker.map (pglCentralTupleMap F ζ hζ)

theorem pglM_central : pglM F ζ hζ ≤ Subgroup.center (RestrictedPGLCover F ζ hζ) := by
  rintro x ⟨ε, hε, rfl⟩
  apply Subgroup.mem_center_iff.mpr
  intro y
  apply RestrictedProduct.ext
  intro v
  change y v * KPPGLLocalCover.centralInjection F ζ hζ v (ε v) =
    KPPGLLocalCover.centralInjection F ζ hζ v (ε v) * y v
  exact Subgroup.mem_center_iff.mp
    (KPPGLLocalCover.centralInjection_range_le_center F ζ hζ v ⟨ε v, rfl⟩) (y v)

instance pglM_normal : (pglM F ζ hζ).Normal :=
  Subgroup.normal_of_le_center (pglM_central F ζ hζ)

abbrev AmalgamatedRestrictedPGLCover := RestrictedPGLCover F ζ hζ ⧸ pglM F ζ hζ

namespace ScalarAmalgamationHelpers

 theorem restrictedPGLQuotient_surjective :
    Function.Surjective (restrictedPGLQuotient F ζ hζ) := by
  intro x
  have hlift (v : KPHilbert.Place F) :
      ∃ g : KPLocalCover.CubicGL2Raw F ζ hζ v,
        KPPGLLocalCover.coverQuotient F ζ hζ v g = x v ∧
        (x v ∈ pglCompact F ζ hζ v → g ∈ compact F ζ hζ v) := by
    by_cases hx : x v ∈ pglCompact F ζ hζ v
    · obtain ⟨g, hg, he⟩ := hx
      exact ⟨g, he, fun _ => hg⟩
    · obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective
        (KPPGLLocalCover.splitScalarSubgroup F ζ hζ v) (x v)
      exact ⟨g, hg, fun h => (hx h).elim⟩
  choose g hg hcompact using hlift
  refine ⟨⟨g, x.property.mono fun v hv => hcompact v hv⟩, ?_⟩
  ext v
  exact hg v

 theorem restrictedPGLQuotient_continuous :
    Continuous (restrictedPGLQuotient F ζ hζ) := by
  exact RestrictedProduct.mapAlong_continuous _ _ id Filter.tendsto_id
    (fun v => KPPGLLocalCover.coverQuotient F ζ hζ v)
    (Filter.Eventually.of_forall fun v g hg => show
      KPPGLLocalCover.coverQuotient F ζ hζ v g ∈ pglCompact F ζ hζ v from ⟨g, hg, rfl⟩)
    (fun _ => QuotientGroup.continuous_mk)

private theorem adele_ext {a b : Adeles F}
    (h : ∀ v, adeleEval F v a = adeleEval F v b) : a = b := by
  apply Prod.ext
  · funext w
    exact h (Sum.inl w)
  · apply RestrictedProduct.ext
    intro q
    exact h (Sum.inr q)

 theorem restrictedPGLQuotient_kernel :
    (restrictedPGLQuotient F ζ hζ).ker = (scalarTuple F ζ hζ).range := by
  apply le_antisymm
  · intro x hx
    have hlocal (v : KPHilbert.Place F) :
        ∃ z : (KPHilbert.Completion F v)ˣ,
          KPScalarSplitCentral.scalarHom F ζ hζ v z = x v := by
      change x v ∈ KPPGLLocalCover.splitScalarSubgroup F ζ hζ v
      apply (QuotientGroup.eq_one_iff _).mp
      exact congrArg (fun y : RestrictedPGLCover F ζ hζ => y v) hx
    choose z hz using hlocal
    have hzval (v : KPHilbert.Place F) :
        adeleEval F v (matrixEntry F ζ hζ x 0 0) = (z v).val := by
      cases v <;> change (x _).g.val 0 0 = _
      all_goals rw [← hz]; rfl
    have hzinv (v : KPHilbert.Place F) :
        adeleEval F v (matrixEntry F ζ hζ x⁻¹ 0 0) = (z v).inv := by
      cases v <;> change ((x _)⁻¹).g.val 0 0 = _
      all_goals rw [← hz, ← map_inv]; rfl
    let u : Ideles F :=
      { val := matrixEntry F ζ hζ x 0 0
        inv := matrixEntry F ζ hζ x⁻¹ 0 0
        val_inv := by
          apply adele_ext F
          intro v
          rw [map_mul, hzval, hzinv, map_one]
          exact (z v).val_inv
        inv_val := by
          apply adele_ext F
          intro v
          rw [map_mul, hzval, hzinv, map_one]
          exact (z v).inv_val }
    refine ⟨u, ?_⟩
    apply RestrictedProduct.ext
    intro v
    change KPScalarSplitCentral.scalarHom F ζ hζ v (Units.map (adeleEval F v) u) = x v
    have hu : Units.map (adeleEval F v) u = z v := by
      apply Units.ext
      exact hzval v
    rw [hu, hz]
  · rintro x ⟨z, rfl⟩
    change restrictedPGLQuotient F ζ hζ (scalarTuple F ζ hζ z) = 1
    ext v
    exact (QuotientGroup.eq_one_iff _).mpr ⟨Units.map (adeleEval F v) z, rfl⟩

 def principalHomeomorph {ι : Type*} (R : ι → Type*)
    (A : (i : ι) → Set (R i)) [∀ i, TopologicalSpace (R i)] (S : Set ι) :
    ((i : ι) → {x : R i // i ∈ S → x ∈ A i}) ≃ₜ
      RestrictedProduct R A (Filter.principal S) where
  toFun x := ⟨fun i => (x i).val, Filter.eventually_principal.mpr fun i hi => (x i).property hi⟩
  invFun x i := ⟨x i, fun hi => (Filter.eventually_principal.mp x.property) i hi⟩
  left_inv x := by funext i; rfl
  right_inv x := rfl
  continuous_toFun := RestrictedProduct.continuous_rng_of_principal.mpr
    (continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i))
  continuous_invFun := continuous_pi fun i =>
    (RestrictedProduct.continuous_eval i).subtype_mk _

 instance raw_local_group (v : KPHilbert.Place F) :
    IsTopologicalGroup (KPLocalCover.CubicGL2Raw F ζ hζ v) := by
  cases v with
  | inl w => exact (KPLocalChartTopology.complex_topological_cover F ζ hζ w).2.2.1
  | inr q => exact (KPLocalChartTopology.finite_topological_group F ζ hζ q _
      (depth_admissible F ζ hζ q)).2.2

 def principalQuotient (S : Set (KPHilbert.Place F)) :
    RestrictedProduct (fun v => KPLocalCover.CubicGL2Raw F ζ hζ v)
      (fun v => (compact F ζ hζ v : Set _)) (Filter.principal S) →
    RestrictedProduct (fun v => KPPGLLocalCover.CubicPGL2 F ζ hζ v)
      (fun v => (pglCompact F ζ hζ v : Set _)) (Filter.principal S) :=
  RestrictedProduct.mapAlong _ _ id Filter.tendsto_id
    (fun v => KPPGLLocalCover.coverQuotient F ζ hζ v)
    (Filter.Eventually.of_forall fun v g hg => ⟨g, hg, rfl⟩)

private theorem principalQuotient_quotientMap (S : Set (KPHilbert.Place F)) :
    Topology.IsQuotientMap (principalQuotient F ζ hζ S) := by
  let Q := fun v => KPPGLLocalCover.coverQuotient F ζ hζ v
  let f := fun v => fun x : {g : KPLocalCover.CubicGL2Raw F ζ hζ v //
      v ∈ S → g ∈ compact F ζ hζ v} =>
    (⟨Q v x.val, fun hv => ⟨x.val, x.property hv, rfl⟩⟩ :
      {g : KPPGLLocalCover.CubicPGL2 F ζ hζ v // v ∈ S → g ∈ pglCompact F ζ hζ v})
  have ho (v : KPHilbert.Place F) : IsOpenMap (f v) := by
    have hQ : IsOpenMap (Q v) := QuotientGroup.isOpenMap_coe
    have hsource :
        IsOpen {g : KPLocalCover.CubicGL2Raw F ζ hζ v | v ∈ S → g ∈ compact F ζ hζ v} := by
      by_cases hv : v ∈ S
      · have he : {g : KPLocalCover.CubicGL2Raw F ζ hζ v | v ∈ S → g ∈ compact F ζ hζ v} =
            (compact F ζ hζ v : Set _) := by ext g; simp only [Set.mem_setOf_eq, hv, true_implies, SetLike.mem_coe]
        rw [he]
        exact compact_open F ζ hζ v
      · have he : {g : KPLocalCover.CubicGL2Raw F ζ hζ v | v ∈ S → g ∈ compact F ζ hζ v} =
            Set.univ := by ext g; simp only [Set.mem_setOf_eq, hv, false_implies, Set.mem_univ]
        rw [he]
        exact isOpen_univ
    exact hQ.subtype_map
      (t := {g : KPPGLLocalCover.CubicPGL2 F ζ hζ v | v ∈ S → g ∈ pglCompact F ζ hζ v})
      hsource (fun x hx hv => ⟨x, hx hv, rfl⟩)
  have hc (v : KPHilbert.Place F) : Continuous (f v) :=
    (QuotientGroup.continuous_mk.comp continuous_subtype_val).subtype_mk _
  have hs (v : KPHilbert.Place F) : Function.Surjective (f v) := by
    intro x
    by_cases hv : v ∈ S
    · obtain ⟨g, hg, he⟩ := x.property hv
      exact ⟨⟨g, fun _ => hg⟩, Subtype.ext he⟩
    · obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective
        (KPPGLLocalCover.splitScalarSubgroup F ζ hζ v) x.val
      exact ⟨⟨g, fun h => (hv h).elim⟩, Subtype.ext hg⟩
  have hpi : Topology.IsQuotientMap (Pi.map f) :=
    (IsOpenMap.piMap ho (Filter.Eventually.of_forall hs)).isQuotientMap
      (continuous_pi fun v => (hc v).comp (continuous_apply v)) (by
        intro x
        choose y hy using fun v => hs v (x v)
        exact ⟨y, funext hy⟩)
  let e₁ := principalHomeomorph (fun v => KPLocalCover.CubicGL2Raw F ζ hζ v)
    (fun v => (compact F ζ hζ v : Set _)) S
  let e₂ := principalHomeomorph (fun v => KPPGLLocalCover.CubicPGL2 F ζ hζ v)
    (fun v => (pglCompact F ζ hζ v : Set _)) S
  exact e₂.isQuotientMap.comp (hpi.comp e₁.symm.isQuotientMap)

 theorem restrictedPGLQuotient_continuous_iff {X : Type*} [TopologicalSpace X]
    (f : RestrictedPGLCover F ζ hζ → X) :
    Continuous f ↔ Continuous (f ∘ restrictedPGLQuotient F ζ hζ) := by
  refine ⟨fun h => h.comp (restrictedPGLQuotient_continuous F ζ hζ), fun h => ?_⟩
  rw [RestrictedProduct.continuous_dom]
  intro S hS
  apply (principalQuotient_quotientMap F ζ hζ S).continuous_iff.mpr
  exact (RestrictedProduct.continuous_dom.mp h) S hS

 theorem pglM_eq_map : pglM F ζ hζ =
    (M F ζ hζ).map (restrictedPGLQuotient F ζ hζ) := by
  exact (Subgroup.map_map _ _ _).symm

 def amalgamatedPGLMap : CubicGL2Adelic F ζ hζ →*
    AmalgamatedRestrictedPGLCover F ζ hζ :=
  QuotientGroup.lift (M F ζ hζ)
    ((QuotientGroup.mk' (pglM F ζ hζ)).comp (restrictedPGLQuotient F ζ hζ)) (by
      intro x hx
      apply (QuotientGroup.eq_one_iff _).mpr
      rw [pglM_eq_map]
      exact ⟨x, hx, rfl⟩)

 theorem amalgamatedPGLMap_kernel : (amalgamatedPGLMap F ζ hζ).ker =
    splitScalarSubgroup F ζ hζ := by
  apply le_antisymm
  · intro y hy
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (M F ζ hζ) y
    have hp : restrictedPGLQuotient F ζ hζ x ∈ pglM F ζ hζ :=
      (QuotientGroup.eq_one_iff _).mp hy
    rw [pglM_eq_map] at hp
    obtain ⟨m, hm, he⟩ := hp
    have hs : x * m⁻¹ ∈ (restrictedPGLQuotient F ζ hζ).ker := by
      change restrictedPGLQuotient F ζ hζ (x * m⁻¹) = 1
      rw [map_mul, map_inv, he, mul_inv_cancel]
    rw [restrictedPGLQuotient_kernel] at hs
    obtain ⟨z, hz⟩ := hs
    refine ⟨z, ?_⟩
    change amalgamation F ζ hζ (scalarTuple F ζ hζ z) = amalgamation F ζ hζ x
    rw [hz, map_mul, map_inv]
    have hm1 : amalgamation F ζ hζ m = 1 := (QuotientGroup.eq_one_iff _).mpr hm
    rw [hm1, inv_one, mul_one]
  · rintro y ⟨z, rfl⟩
    change QuotientGroup.mk' (pglM F ζ hζ)
      (restrictedPGLQuotient F ζ hζ (scalarTuple F ζ hζ z)) = 1
    have hs : scalarTuple F ζ hζ z ∈ (restrictedPGLQuotient F ζ hζ).ker := by
      rw [restrictedPGLQuotient_kernel]
      exact ⟨z, rfl⟩
    rw [show restrictedPGLQuotient F ζ hζ (scalarTuple F ζ hζ z) = 1 from hs, map_one]

 def scalarAmalgamationEquiv : CubicPGL2Adelic F ζ hζ ≃*
    AmalgamatedRestrictedPGLCover F ζ hζ :=
  (QuotientGroup.quotientMulEquivOfEq (amalgamatedPGLMap_kernel F ζ hζ).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (amalgamatedPGLMap F ζ hζ) (by
      intro y
      obtain ⟨p, rfl⟩ := QuotientGroup.mk'_surjective (pglM F ζ hζ) y
      obtain ⟨x, rfl⟩ := restrictedPGLQuotient_surjective F ζ hζ p
      exact ⟨amalgamation F ζ hζ x, rfl⟩))

 theorem scalarAmalgamationEquiv_mk (x : RestrictedCover F ζ hζ) :
    scalarAmalgamationEquiv F ζ hζ
      (scalarQuotient F ζ hζ (amalgamation F ζ hζ x)) =
      QuotientGroup.mk' (pglM F ζ hζ) (restrictedPGLQuotient F ζ hζ x) := by
  rfl

 theorem scalarAmalgamationEquiv_continuous :
    Continuous (scalarAmalgamationEquiv F ζ hζ) := by
  apply (QuotientGroup.isQuotientMap_mk (splitScalarSubgroup F ζ hζ)).continuous_iff.mpr
  apply (QuotientGroup.isQuotientMap_mk (M F ζ hζ)).continuous_iff.mpr
  exact QuotientGroup.continuous_mk.comp (restrictedPGLQuotient_continuous F ζ hζ)

 theorem scalarAmalgamationEquiv_symm_continuous :
    Continuous (scalarAmalgamationEquiv F ζ hζ).symm := by
  apply (QuotientGroup.isQuotientMap_mk (pglM F ζ hζ)).continuous_iff.mpr
  apply (restrictedPGLQuotient_continuous_iff F ζ hζ _).mpr
  have he : ((scalarAmalgamationEquiv F ζ hζ).symm ∘ QuotientGroup.mk) ∘
      restrictedPGLQuotient F ζ hζ =
      scalarQuotient F ζ hζ ∘ amalgamation F ζ hζ := by
    funext x
    exact (scalarAmalgamationEquiv F ζ hζ).symm_apply_apply
      (scalarQuotient F ζ hζ (amalgamation F ζ hζ x))
  rw [he]
  exact QuotientGroup.continuous_mk.comp QuotientGroup.continuous_mk

end ScalarAmalgamationHelpers

theorem scalar_quotient_commutes_with_amalgamation :
    ∃ e : CubicPGL2Adelic F ζ hζ ≃* AmalgamatedRestrictedPGLCover F ζ hζ,
      Continuous e ∧ Continuous e.symm ∧
      ∀ x : RestrictedCover F ζ hζ,
        e (scalarQuotient F ζ hζ (amalgamation F ζ hζ x)) =
          QuotientGroup.mk' (pglM F ζ hζ) (restrictedPGLQuotient F ζ hζ x) := by
  exact ⟨ScalarAmalgamationHelpers.scalarAmalgamationEquiv F ζ hζ,
    ScalarAmalgamationHelpers.scalarAmalgamationEquiv_continuous F ζ hζ,
    ScalarAmalgamationHelpers.scalarAmalgamationEquiv_symm_continuous F ζ hζ,
    ScalarAmalgamationHelpers.scalarAmalgamationEquiv_mk F ζ hζ⟩

 def singleIdele (v : KPHilbert.Place F) :
    (KPHilbert.Completion F v)ˣ →* Ideles F :=
  match v with
  | Sum.inl w => NumberField.IdeleGroup.ofCompletion (𝓞 F) F w
  | Sum.inr q => NumberField.IdeleGroup.ofAdicCompletion (𝓞 F) F q
private theorem eval_single_same (v : KPHilbert.Place F) (z : (KPHilbert.Completion F v)ˣ) :
    Units.map (adeleEval F v).toMonoidHom (singleIdele F v z) = z := by
  apply Units.ext
  cases v with
  | inl v =>
    change Pi.mulSingle (M := fun w : InfinitePlace F => w.Completion) v z.val v = z.val
    exact Pi.mulSingle_eq_same v _
  | inr v => change RestrictedProduct.mulSingle (fun q => q.adicCompletionIntegers F) v z.val v = z.val
             exact RestrictedProduct.mulSingle_eq_same _ _ _
private theorem eval_single_ne (v w : KPHilbert.Place F) (z : (KPHilbert.Completion F v)ˣ)
    (hw : w ≠ v) : Units.map (adeleEval F w).toMonoidHom (singleIdele F v z) = 1 := by
  apply Units.ext
  cases v with
  | inl v => cases w with
    | inl w =>
      change Pi.mulSingle (M := fun u : InfinitePlace F => u.Completion) v z.val w = 1
      exact Pi.mulSingle_eq_of_ne (fun h => hw (congrArg Sum.inl h)) _
    | inr w => rfl
  | inr v => cases w with
    | inl w => rfl
    | inr w => change RestrictedProduct.mulSingle (fun q => q.adicCompletionIntegers F) v z.val w = 1
               exact RestrictedProduct.mulSingle_eq_of_ne _ _ (fun h => hw (congrArg Sum.inr h))
private theorem scalarHom_single (v : KPHilbert.Place F) (z : (KPHilbert.Completion F v)ˣ) :
    scalarHom F ζ hζ (singleIdele F v z) =
      localInjection F ζ hζ v (KPScalarSplitCentral.scalarHom F ζ hζ v z) := by
  apply congrArg (amalgamation F ζ hζ)
  apply RestrictedProduct.ext
  intro w
  by_cases hw : w = v
  · subst w
    change KPScalarSplitCentral.scalarHom F ζ hζ v (Units.map (adeleEval F v).toMonoidHom (singleIdele F v z)) = _
    rw [eval_single_same]
    exact (RestrictedProduct.mulSingle_eq_same _ _ _).symm
  · change KPScalarSplitCentral.scalarHom F ζ hζ w (Units.map (adeleEval F w).toMonoidHom (singleIdele F v z)) = _
    rw [eval_single_ne F v w z hw, map_one]
    exact (RestrictedProduct.mulSingle_eq_of_ne _ _ hw).symm

theorem local_pgl_injection (v : KPHilbert.Place F) :
    ∃ j : KPPGLLocalCover.CubicPGL2 F ζ hζ v →* CubicPGL2Adelic F ζ hζ,
      Function.Injective j ∧ Continuous j ∧
      ∀ g : KPLocalCover.CubicGL2Raw F ζ hζ v,
        j (KPPGLLocalCover.coverQuotient F ζ hζ v g) =
          scalarQuotient F ζ hζ (localInjection F ζ hζ v g) := by
  let f := (scalarQuotient F ζ hζ).comp (localInjection F ζ hζ v)
  have hf : KPPGLLocalCover.splitScalarSubgroup F ζ hζ v ≤ f.ker := by
    rintro g ⟨z, rfl⟩
    change scalarQuotient F ζ hζ (localInjection F ζ hζ v (KPScalarSplitCentral.scalarHom F ζ hζ v z)) = 1
    rw [← scalarHom_single]
    exact (QuotientGroup.eq_one_iff _).mpr ⟨_, rfl⟩
  let j := QuotientGroup.lift (KPPGLLocalCover.splitScalarSubgroup F ζ hζ v) f hf
  refine ⟨j, ?_, ?_, fun g => rfl⟩
  · apply (injective_iff_map_eq_one j).mpr
    intro x hx
    induction x using QuotientGroup.induction_on with | _ g =>
      obtain ⟨z, hz⟩ := (QuotientGroup.eq_one_iff _).mp hx
      have hg : KPScalarSplitCentral.scalarMatrix F v (Units.map (adeleEval F v).toMonoidHom z) = g.g := by
        have hp := congrArg (fun a => matrixEval F v (projection F ζ hζ a)) hz
        rw [projection_scalarHom, projection_localInjection] at hp
        simpa [matrixEval, localToRestricted, RestrictedProduct.mulSingleMonoidHom,
          KPScalarSplitCentral.scalarMatrix, Matrix.GeneralLinearGroup.map_scalar] using hp
      have he : KPScalarSplitCentral.scalarHom F ζ hζ v (Units.map (adeleEval F v).toMonoidHom z) *
          KPLocalCover.centralInjection F ζ hζ v g.epsilon = g := by
        cases g with | mk a e =>
          change KPScalarSplitCentral.scalarMatrix F v (Units.map (adeleEval F v).toMonoidHom z) = a at hg
          change KPLocalCover.CubicGL2Raw.mk _ _ = KPLocalCover.CubicGL2Raw.mk _ _
          simpa [KPScalarSplitCentral.scalarHom, KPScalarSplitCentral.scalarLift,
            KPLocalCover.sectionMap] using hg
      have hε : pglCentralInjection F ζ hζ g.epsilon = 1 := by
        have hmap := congrArg f he
        rw [map_mul] at hmap
        have hscalar : f (KPScalarSplitCentral.scalarHom F ζ hζ v (Units.map (adeleEval F v).toMonoidHom z)) = 1 :=
          hf ⟨_, rfl⟩
        rw [hscalar, one_mul] at hmap
        change scalarQuotient F ζ hζ (localInjection F ζ hζ v (KPLocalCover.centralInjection F ζ hζ v g.epsilon)) = f g at hmap
        rw [localInjection_central] at hmap
        exact hmap.trans hx
      have hε1 : g.epsilon = 1 := (map_eq_one_iff _ (pglCentralInjection_injective F ζ hζ)).mp hε
      apply (QuotientGroup.eq_one_iff _).mpr
      refine ⟨Units.map (adeleEval F v).toMonoidHom z, ?_⟩
      simpa [hε1] using he
  · apply (QuotientGroup.isQuotientMap_mk (KPPGLLocalCover.splitScalarSubgroup F ζ hζ v)).continuous_iff.mpr
    exact QuotientGroup.continuous_mk.comp (localInjection_continuous F ζ hζ v)

end
end DedekindZetaZeroFree.KPAdelicCoverCertificatesRaw

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Kubota.AdelicCover.RationalSection
section






open scoped NumberField Classical BigOperators
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.KPAdelicCoverCertificatesRaw
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4000
variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

attribute [local instance] localTopology

def rationalBase : KubotaRankTwo.GL2 F →* AdelicGL2 F :=
  Matrix.GeneralLinearGroup.map (algebraMap F (Adeles F))

def rationalCoordinates (g : KubotaRankTwo.GL2 F) (v : KPHilbert.Place F) :
    KPLocalCover.CubicGL2Raw F ζ hζ v :=
  KPLocalCover.sectionMap F ζ hζ v
    (Matrix.GeneralLinearGroup.map (algebraMap F (KPHilbert.Completion F v)) g)

private theorem integers_eq (q : HeightOneSpectrum (𝓞 F)) :
    KPLocalCube.LocalIntegers F q = (q.adicCompletionIntegers F).toSubring := by
  letI : ValuativeRel (q.adicCompletion F) := ClassFieldTheory.finitePlaceCompletionValuativeRel F q
  letI : (Valued.v : Valuation (q.adicCompletion F) (WithZero (Multiplicative ℤ))).Compatible :=
    Valuation.Compatible.ofValuation _
  ext a
  rw [Valuation.mem_integer_iff]
  rw [← Valuation.vle_one_iff]
  exact Valuation.vle_one_iff (Valued.v : Valuation (q.adicCompletion F) (WithZero (Multiplicative ℤ)))

private theorem rational_integral (a : F) :
    ∀ᶠ q : HeightOneSpectrum (𝓞 F) in Filter.cofinite,
      algebraMap F (q.adicCompletion F) a ∈ KPTameCompact.O F q := by
  have h := (algebraMap F (FiniteAdeleRing (𝓞 F) F) a).property
  filter_upwards [h] with q hq
  change _ ∈ KPLocalCube.LocalIntegers F q
  rw [integers_eq]
  exact hq

set_option backward.isDefEq.respectTransparency false in
 def integralMatrix (q : HeightOneSpectrum (𝓞 F)) (g : KubotaRankTwo.GL2 F)
    (hg : ∀ i j, algebraMap F (q.adicCompletion F) (g i j) ∈ KPTameCompact.O F q)
    (hi : ∀ i j, algebraMap F (q.adicCompletion F) (g⁻¹ i j) ∈ KPTameCompact.O F q) :
    KPTameCompact.K0 F q where
  val := fun i j => ⟨algebraMap F (q.adicCompletion F) (g i j), hg i j⟩
  inv := fun i j => ⟨algebraMap F (q.adicCompletion F) (g⁻¹ i j), hi i j⟩
  val_inv := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    apply Subtype.ext
    have he := congrArg (fun m : Matrix (Fin 2) (Fin 2) F =>
      algebraMap F (q.adicCompletion F) (m i j)) g.val_inv
    fin_cases i <;> fin_cases j <;>
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using he
  inv_val := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    apply Subtype.ext
    have he := congrArg (fun m : Matrix (Fin 2) (Fin 2) F =>
      algebraMap F (q.adicCompletion F) (m i j)) g.inv_val
    fin_cases i <;> fin_cases j <;>
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using he

private theorem integralMatrix_inclusion (q : HeightOneSpectrum (𝓞 F))
    (g : KubotaRankTwo.GL2 F) (hg hi) :
    KPTameCompact.inclusion F q (integralMatrix F q g hg hi) =
      Matrix.GeneralLinearGroup.map (algebraMap F (q.adicCompletion F)) g := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  rfl

private theorem rational_compact_finite (g : KubotaRankTwo.GL2 F) :
    ∀ᶠ q : HeightOneSpectrum (𝓞 F) in Filter.cofinite,
      rationalCoordinates F ζ hζ g (Sum.inr q) ∈ finiteCompact F ζ hζ q := by
  have hg : ∀ᶠ q : HeightOneSpectrum (𝓞 F) in Filter.cofinite,
      ∀ i j : Fin 2, algebraMap F (q.adicCompletion F) (g i j) ∈ KPTameCompact.O F q :=
    Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (fun j => rational_integral F (g i j)))
  have hi : ∀ᶠ q : HeightOneSpectrum (𝓞 F) in Filter.cofinite,
      ∀ i j : Fin 2, algebraMap F (q.adicCompletion F) (g⁻¹ i j) ∈ KPTameCompact.O F q :=
    Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (fun j => rational_integral F (g⁻¹ i j)))
  have hb : ∀ᶠ q : HeightOneSpectrum (𝓞 F) in Filter.cofinite, ¬ Bad F q := by
    simpa only [Filter.eventually_cofinite, not_not] using bad_finite F
  filter_upwards [hg, hi, hb, rational_integral F (g 1 0)⁻¹] with q hg hi hb hc
  unfold finiteCompact
  rw [dif_neg hb]
  let m := integralMatrix F q g hg hi
  have hm := integralMatrix_inclusion F q g hg hi
  have hk : KPTameCompact.kappa F q ζ hζ m = 1 := by
    by_cases hz : g 1 0 = 0
    · apply KPTameCompact.kappa_zero
      change algebraMap F (q.adicCompletion F) (g 1 0) = 0
      rw [hz, map_zero]
    · apply KPTameCompact.kappa_norm_one
      let u : (KPTameCompact.O F q)ˣ :=
        ⟨⟨algebraMap F (q.adicCompletion F) (g 1 0), hg 1 0⟩,
          ⟨algebraMap F (q.adicCompletion F) (g 1 0)⁻¹, hc⟩,
          by apply Subtype.ext; simp [← map_mul, hz],
          by apply Subtype.ext; simp [← map_mul, hz]⟩
      letI : ValuativeRel (q.adicCompletion F) := ClassFieldTheory.finitePlaceCompletionValuativeRel F q
      letI : (Valued.v : Valuation (q.adicCompletion F) (WithZero (Multiplicative ℤ))).Compatible :=
        Valuation.Compatible.ofValuation _
      have hv := (Valuation.integer.integers (ValuativeRel.valuation (q.adicCompletion F))).valuation_unit u
      change ValuativeRel.valuation (q.adicCompletion F) (KPTameCompact.c F q m) = 1 at hv
      have hν : Valued.v (KPTameCompact.c F q m) = 1 := by
        apply le_antisymm
        · rw [← Valuation.vle_one_iff, Valuation.vle_one_iff (ValuativeRel.valuation _)]
          exact hv.le
        · rw [← Valuation.one_vle_iff, Valuation.one_vle_iff (ValuativeRel.valuation _)]
          exact hv.ge
      have he : ‖KPTameCompact.c F q m‖ = ‖(1 : q.adicCompletion F)‖ := by
        apply le_antisymm
        · rw [Valued.toNormedField.norm_le_iff]
          simp only [hν, map_one, le_refl]
        · rw [Valued.toNormedField.norm_le_iff]
          simp only [hν, map_one, le_refl]
      simpa using he
  refine ⟨m, ?_⟩
  change KPLocalCover.CubicGL2Raw.mk _ _ = KPLocalCover.CubicGL2Raw.mk _ _
  rw [hk, hm]

theorem rationalCoordinates_restricted (g : KubotaRankTwo.GL2 F) :
    ∀ᶠ v in Filter.cofinite,
      rationalCoordinates F ζ hζ g v ∈ (compact F ζ hζ v : Set _) := by
  have h := rational_compact_finite F ζ hζ g
  rw [Filter.eventually_cofinite] at h ⊢
  apply (h.image (Sum.inr : HeightOneSpectrum (𝓞 F) → KPHilbert.Place F)).subset
  intro v hv
  cases v with
  | inl w => exact (hv (Subgroup.mem_top _)).elim
  | inr q => exact ⟨q, hv, rfl⟩

def rationalTuple (g : KubotaRankTwo.GL2 F) : RestrictedCover F ζ hζ :=
  ⟨rationalCoordinates F ζ hζ g, rationalCoordinates_restricted F ζ hζ g⟩

def rationalSection (g : KubotaRankTwo.GL2 F) : CubicGL2Adelic F ζ hζ :=
  amalgamation F ζ hζ (rationalTuple F ζ hζ g)

@[simp] theorem rationalTuple_eval (g : KubotaRankTwo.GL2 F) (v : KPHilbert.Place F) :
    rationalTuple F ζ hζ g v = rationalCoordinates F ζ hζ g v := rfl

theorem projection_rationalSection (g : KubotaRankTwo.GL2 F) :
    projection F ζ hζ (rationalSection F ζ hζ g) = rationalBase F g := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  apply Prod.ext
  · funext w
    rfl
  · apply Subtype.ext
    funext q
    rfl

private theorem map_X (g : KubotaRankTwo.GL2 F) (v : KPHilbert.Place F) :
    KubotaRankTwo.X _ (Matrix.GeneralLinearGroup.map (algebraMap F (KPHilbert.Completion F v)) g) =
      KPHilbert.diagonal F v (KubotaRankTwo.X F g) := by
  apply Units.ext
  simp only [KubotaRankTwo.X, Units.val_mk0, KPHilbert.diagonal, Units.coe_map]
  unfold KubotaRankTwo.x
  simp only [Matrix.GeneralLinearGroup.map_apply]
  rw [map_eq_zero_iff _ (RingHom.injective _)]
  split_ifs <;> rfl

 def multiplier (g h : KubotaRankTwo.GL2 F) (v : KPHilbert.Place F) :=
  KPLocalCover.sigmaTwo F ζ hζ v
    (Matrix.GeneralLinearGroup.map (algebraMap F (KPHilbert.Completion F v)) g)
    (Matrix.GeneralLinearGroup.map (algebraMap F (KPHilbert.Completion F v)) h)

private theorem multiplier_formula (g h : KubotaRankTwo.GL2 F) (v : KPHilbert.Place F) :
    multiplier F ζ hζ g h v =
      KPHilbert.B3 F ζ hζ v
        (KPHilbert.diagonal F v (KubotaRankTwo.X F (g * h) / KubotaRankTwo.X F g))
        (KPHilbert.diagonal F v (KubotaRankTwo.X F (g * h) /
          (KubotaRankTwo.X F h * KubotaRankTwo.det F g))) *
      KPHilbert.B3 F ζ hζ v
        (KPHilbert.diagonal F v (KubotaRankTwo.det F g))
        (KPHilbert.diagonal F v (KubotaRankTwo.det F h)) ^ 2 := by
  unfold multiplier KPLocalCover.sigmaTwo KubotaElementaryLastArgument.tau
  simp only [← map_mul, map_X, Matrix.GeneralLinearGroup.map_det]
  simp only [KPHilbert.diagonal, map_div, map_mul]
  rfl

private theorem multiplier_reciprocity (g h : KubotaRankTwo.GL2 F) :
    Function.HasFiniteMulSupport (multiplier F ζ hζ g h) ∧
      (∏ᶠ v, multiplier F ζ hζ g h v) = 1 := by
  obtain ⟨hf, hp⟩ := KPHilbert.B3_productFormula F ζ hζ
    (KubotaRankTwo.X F (g * h) / KubotaRankTwo.X F g)
    (KubotaRankTwo.X F (g * h) / (KubotaRankTwo.X F h * KubotaRankTwo.det F g))
  obtain ⟨hf', hp'⟩ := KPHilbert.B3_productFormula F ζ hζ
    (KubotaRankTwo.det F g) (KubotaRankTwo.det F h)
  simp only [funext (multiplier_formula F ζ hζ g h)]
  constructor
  · exact hf.mul (hf'.pow 2)
  · have hf2 : Function.HasFiniteMulSupport (fun v =>
        KPHilbert.B3 F ζ hζ v (KPHilbert.diagonal F v (KubotaRankTwo.det F g))
          (KPHilbert.diagonal F v (KubotaRankTwo.det F h)) ^ 2) := hf'.pow 2
    rw [finprod_mul_distrib hf hf2, ← finprod_pow hf' 2, hp, hp', one_pow, one_mul]

theorem rationalSection_mul (g h : KubotaRankTwo.GL2 F) :
    rationalSection F ζ hζ (g * h) = rationalSection F ζ hζ g * rationalSection F ζ hζ h := by
  obtain ⟨hf, hp⟩ := multiplier_reciprocity F ζ hζ g h
  let e : CentralTuples F := ⟨multiplier F ζ hζ g h, by
    simpa only [Filter.eventually_cofinite, Subgroup.mem_bot, SetLike.mem_coe, Function.HasFiniteMulSupport, Function.mulSupport] using hf⟩
  have he : centralTupleMap F ζ hζ e ∈ M F ζ hζ := by
    apply Subgroup.mem_map.mpr
    refine ⟨e, ?_, rfl⟩
    exact hp
  have hd : rationalTuple F ζ hζ g * rationalTuple F ζ hζ h =
      centralTupleMap F ζ hζ e * rationalTuple F ζ hζ (g * h) := by
    apply Subtype.ext
    funext v
    change KPLocalCover.sectionMap F ζ hζ v _ * KPLocalCover.sectionMap F ζ hζ v _ =
      KPLocalCover.centralInjection F ζ hζ v (multiplier F ζ hζ g h v) *
        KPLocalCover.sectionMap F ζ hζ v _
    rw [KPLocalCover.sectionMap_mul, ← map_mul]
    rfl
  change amalgamation F ζ hζ _ = amalgamation F ζ hζ _ * amalgamation F ζ hζ _
  rw [← map_mul, hd, map_mul]
  have he1 : amalgamation F ζ hζ (centralTupleMap F ζ hζ e) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr he
  rw [he1, one_mul]

theorem rationalSection_one : rationalSection F ζ hζ 1 = 1 := by
  apply congrArg (amalgamation F ζ hζ)
  apply Subtype.ext
  funext v
  change KPLocalCover.sectionMap F ζ hζ v (Matrix.GeneralLinearGroup.map (algebraMap F (KPHilbert.Completion F v)) 1) = 1
  rw [map_one]
  rfl

theorem rationalSection_scalar (z : Fˣ) :
    rationalSection F ζ hζ (Matrix.GeneralLinearGroup.scalar (Fin 2) z) =
      scalarHom F ζ hζ (Units.map (algebraMap F (Adeles F)) z) := by
  apply congrArg (amalgamation F ζ hζ)
  apply Subtype.ext
  funext v
  unfold rationalTuple rationalCoordinates scalarTuple scalarTupleValue scalarCoordinates
  change KPLocalCover.sectionMap F ζ hζ v _ =
    KPLocalCover.sectionMap F ζ hζ v _
  congr 1
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> cases v <;>
    simp [Matrix.GeneralLinearGroup.map_apply, Matrix.GeneralLinearGroup.scalar,
      Matrix.scalar, adeleEval, Matrix.diagonal] <;> rfl

theorem rationalCoordinates_N (x : F) (v : KPHilbert.Place F) :
    rationalCoordinates F ζ hζ (KubotaRankTwo.n F x) v =
      KPStandardLocalRootLifts.N F ζ hζ v (algebraMap F (KPHilbert.Completion F v) x) := by
  unfold rationalCoordinates KPStandardLocalRootLifts.N
  congr 1
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.map_apply, KubotaRankTwo.n]

theorem rationalCoordinates_A (y : Fˣ) (v : KPHilbert.Place F) :
    rationalCoordinates F ζ hζ (KubotaRankTwo.d F y 1) v =
      KPStandardLocalRootLifts.A F ζ hζ v (Units.map (algebraMap F (KPHilbert.Completion F v)) y) := by
  unfold rationalCoordinates KPStandardLocalRootLifts.A
  congr 1
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.map_apply, KubotaRankTwo.d]

theorem rationalCoordinates_W (v : KPHilbert.Place F) :
    rationalCoordinates F ζ hζ (KPStandardLocalRootLifts.weylSwap F) v =
      KPStandardLocalRootLifts.W F ζ hζ v := by
  unfold rationalCoordinates KPStandardLocalRootLifts.W
  congr 1
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.map_apply, KPStandardLocalRootLifts.weylSwap]

end
end DedekindZetaZeroFree.KPAdelicCoverCertificatesRaw

section

open scoped NumberField Classical BigOperators
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.KPAdelicCoverCertificatesRaw
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4000
variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

attribute [local instance] localTopology

def rationalHom : KubotaRankTwo.GL2 F →* CubicGL2Adelic F ζ hζ where
  toFun := rationalSection F ζ hζ
  map_one' := rationalSection_one F ζ hζ
  map_mul' := rationalSection_mul F ζ hζ

theorem rationalHom_injective : Function.Injective (rationalHom F ζ hζ) := by
  intro g h e
  have he := congrArg (projection F ζ hζ) e
  change projection F ζ hζ (rationalSection F ζ hζ g) =
    projection F ζ hζ (rationalSection F ζ hζ h) at he
  rw [projection_rationalSection, projection_rationalSection] at he
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  apply NumberField.AdeleRing.algebraMap_injective (𝓞 F) F
  exact congrArg (fun m : AdelicGL2 F => m i j) he

end
end DedekindZetaZeroFree.KPAdelicCoverCertificatesRaw

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Kubota.AdelicCover.AdelicRestrictedProductTopology
section







open scoped NumberField Classical BigOperators
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.KPAdelicCoverRestrictedProduct

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

def depth (q : HeightOneSpectrum (𝓞 F)) : ℕ :=
  (KPLocalChartTopology.deep_chart_topology F ζ hζ q).choose

theorem depth_admissible (q : HeightOneSpectrum (𝓞 F)) :
    KPLocalChartTopology.MatrixChartDepth F q (depth F ζ hζ q) :=
  (KPLocalChartTopology.deep_chart_topology F ζ hζ q).choose_spec.1

def localTopology (v : KPHilbert.Place F) :
    TopologicalSpace (KPLocalCover.CubicGL2Raw F ζ hζ v) :=
  match v with
  | Sum.inl w => KPLocalChartTopology.complexTopology F ζ hζ w
  | Sum.inr q => KPLocalChartTopology.translatedTopology F ζ hζ q (depth F ζ hζ q)

attribute [local instance] localTopology

def Bad (q : HeightOneSpectrum (𝓞 F)) : Prop :=
  ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) = 2 ∨
    ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) = 3

theorem bad_finite : {q : HeightOneSpectrum (𝓞 F) | Bad F q}.Finite := by
  exact DedekindZetaZeroFree.KPAdelicCoverCertificatesRaw.bad_finite F

theorem deepLift_mul (q : HeightOneSpectrum (𝓞 F))
    (g h : KPLocalCube.Gamma F q (depth F ζ hζ q)) :
    KPLocalCover.sectionMap F ζ hζ (Sum.inr q) (g * h).val =
      KPLocalCover.sectionMap F ζ hζ (Sum.inr q) g.val *
        KPLocalCover.sectionMap F ζ hζ (Sum.inr q) h.val := by
  exact DedekindZetaZeroFree.KPAdelicCoverCertificatesRaw.deepLift_mul F ζ hζ q g h

def deepLift (q : HeightOneSpectrum (𝓞 F)) :
    KPLocalCube.Gamma F q (depth F ζ hζ q) →*
      KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr q) where
  toFun g := KPLocalCover.sectionMap F ζ hζ (Sum.inr q) g.val
  map_one' := rfl
  map_mul' := deepLift_mul F ζ hζ q

def finiteCompact (q : HeightOneSpectrum (𝓞 F)) :
    Subgroup (KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr q)) :=
  if h : Bad F q then (deepLift F ζ hζ q).range
  else (KPGoodCompactSplitting.kStar F ζ hζ q
    (fun h3 => h (Or.inr h3))).range

def compact (v : KPHilbert.Place F) : Subgroup (KPLocalCover.CubicGL2Raw F ζ hζ v) :=
  match v with
  | Sum.inl _ => ⊤
  | Sum.inr q => finiteCompact F ζ hζ q

abbrev RestrictedCover := RestrictedProduct
  (fun v : KPHilbert.Place F => KPLocalCover.CubicGL2Raw F ζ hζ v)
  (fun v => (compact F ζ hζ v : Set _)) Filter.cofinite

instance restrictedTopology : TopologicalSpace (RestrictedCover F ζ hζ) :=
  inferInstanceAs (TopologicalSpace (RestrictedProduct
    (fun v : KPHilbert.Place F => KPLocalCover.CubicGL2Raw F ζ hζ v)
    (fun v => (compact F ζ hζ v : Set _)) Filter.cofinite))

def localToRestricted (v : KPHilbert.Place F) :
    KPLocalCover.CubicGL2Raw F ζ hζ v →* RestrictedCover F ζ hζ :=
  RestrictedProduct.mulSingleMonoidHom (compact F ζ hζ) v

abbrev CentralTuples := RestrictedProduct
  (fun _ : KPHilbert.Place F => rootsOfUnity 3 F)
  (fun _ => ((⊥ : Subgroup (rootsOfUnity 3 F)) : Set _)) Filter.cofinite

theorem centralTuples_finiteSupport (ε : CentralTuples F) :
    Function.HasFiniteMulSupport (fun v => ε v) := by
  exact DedekindZetaZeroFree.KPAdelicCoverCertificatesRaw.centralTuples_finiteSupport F ε

def centralProduct : CentralTuples F →* rootsOfUnity 3 F where
  toFun ε := ∏ᶠ v, ε v
  map_one' := by simp
  map_mul' ε δ := finprod_mul_distrib
    (centralTuples_finiteSupport F ε) (centralTuples_finiteSupport F δ)

def centralTupleMap : CentralTuples F →* RestrictedCover F ζ hζ :=
  RestrictedProduct.mapAlongMonoidHom _ _ id Filter.tendsto_id
    (fun v => KPLocalCover.centralInjection F ζ hζ v)
    (Filter.Eventually.of_forall (fun v => by
      intro ε hε
      have : ε = 1 := hε
      simpa [this] using (compact F ζ hζ v).one_mem))

theorem centralTupleMap_central :
    (centralTupleMap F ζ hζ).range ≤ Subgroup.center (RestrictedCover F ζ hζ) := by
  exact DedekindZetaZeroFree.KPAdelicCoverCertificatesRaw.centralTupleMap_central F ζ hζ

def M : Subgroup (RestrictedCover F ζ hζ) :=
  (centralProduct F).ker.map (centralTupleMap F ζ hζ)

theorem M_central : M F ζ hζ ≤ Subgroup.center (RestrictedCover F ζ hζ) := by
  exact DedekindZetaZeroFree.KPAdelicCoverCertificatesRaw.M_central F ζ hζ

instance M_normal : (M F ζ hζ).Normal :=
  Subgroup.normal_of_le_center (M_central F ζ hζ)

abbrev CubicGL2Adelic := RestrictedCover F ζ hζ ⧸ M F ζ hζ

def amalgamation : RestrictedCover F ζ hζ →* CubicGL2Adelic F ζ hζ :=
  QuotientGroup.mk' (M F ζ hζ)

def localInjection (v : KPHilbert.Place F) :
    KPLocalCover.CubicGL2Raw F ζ hζ v →* CubicGL2Adelic F ζ hζ :=
  (amalgamation F ζ hζ).comp (localToRestricted F ζ hζ v)

def distinguishedPlace : KPHilbert.Place F :=
  Sum.inl (Classical.choice (inferInstance : Nonempty (InfinitePlace F)))

def centralInjection : rootsOfUnity 3 F →* CubicGL2Adelic F ζ hζ :=
  (localInjection F ζ hζ (distinguishedPlace F)).comp
    (KPLocalCover.centralInjection F ζ hζ (distinguishedPlace F))

theorem localInjection_central (v : KPHilbert.Place F) (ε : rootsOfUnity 3 F) :
    localInjection F ζ hζ v (KPLocalCover.centralInjection F ζ hζ v ε) =
      centralInjection F ζ hζ ε := by
  exact DedekindZetaZeroFree.KPAdelicCoverCertificatesRaw.localInjection_central F ζ hζ v ε

abbrev Adeles := NumberField.AdeleRing (𝓞 F) F
abbrev AdelicGL2 := Matrix.GeneralLinearGroup (Fin 2) (Adeles F)

def adeleEval (v : KPHilbert.Place F) : Adeles F →+* KPHilbert.Completion F v :=
  match v with
  | Sum.inl w => (Pi.evalRingHom _ w).comp (RingHom.fst _ _)
  | Sum.inr q => (RestrictedProduct.evalRingHom (fun q : HeightOneSpectrum (𝓞 F) => q.adicCompletion F) q).comp (RingHom.snd _ _)

def matrixEval (v : KPHilbert.Place F) : AdelicGL2 F →* KPLocalCover.LocalGL2 F v :=
  Matrix.GeneralLinearGroup.map (adeleEval F v)

theorem matrixEntry_integral (x : RestrictedCover F ζ hζ) (i j : Fin 2) :
    ∀ᶠ q in Filter.cofinite,
      (x (Sum.inr q)).g i j ∈ q.adicCompletionIntegers F := by
  exact DedekindZetaZeroFree.KPAdelicCoverCertificatesRaw.matrixEntry_integral F ζ hζ x i j

def matrixEntry (x : RestrictedCover F ζ hζ) (i j : Fin 2) : Adeles F :=
  (fun w => (x (Sum.inl w)).g i j,
    RestrictedProduct.mk (fun q => (x (Sum.inr q)).g i j)
      (matrixEntry_integral F ζ hζ x i j))

def matrixValue (x : RestrictedCover F ζ hζ) : Matrix (Fin 2) (Fin 2) (Adeles F) :=
  fun i j => matrixEntry F ζ hζ x i j

theorem matrixValue_inv (x : RestrictedCover F ζ hζ) :
    matrixValue F ζ hζ x * matrixValue F ζ hζ x⁻¹ = 1 := by
  exact DedekindZetaZeroFree.KPAdelicCoverCertificatesRaw.matrixValue_inv F ζ hζ x

theorem matrixValue_inv_left (x : RestrictedCover F ζ hζ) :
    matrixValue F ζ hζ x⁻¹ * matrixValue F ζ hζ x = 1 := by
  exact DedekindZetaZeroFree.KPAdelicCoverCertificatesRaw.matrixValue_inv_left F ζ hζ x

theorem matrixValue_one : matrixValue F ζ hζ 1 = 1 := by
  exact DedekindZetaZeroFree.KPAdelicCoverCertificatesRaw.matrixValue_one F ζ hζ

theorem matrixValue_mul (x y : RestrictedCover F ζ hζ) :
    matrixValue F ζ hζ (x * y) = matrixValue F ζ hζ x * matrixValue F ζ hζ y := by
  exact DedekindZetaZeroFree.KPAdelicCoverCertificatesRaw.matrixValue_mul F ζ hζ x y

def restrictedProjection : RestrictedCover F ζ hζ →* AdelicGL2 F where
  toFun x := ⟨matrixValue F ζ hζ x, matrixValue F ζ hζ x⁻¹,
    matrixValue_inv F ζ hζ x, matrixValue_inv_left F ζ hζ x⟩
  map_one' := Units.ext (matrixValue_one F ζ hζ)
  map_mul' x y := Units.ext (matrixValue_mul F ζ hζ x y)

theorem restrictedProjection_eval (x : RestrictedCover F ζ hζ) (v : KPHilbert.Place F) :
    matrixEval F v (restrictedProjection F ζ hζ x) =
      KPLocalCover.projection F ζ hζ v (x v) := by
  exact DedekindZetaZeroFree.KPAdelicCoverCertificatesRaw.restrictedProjection_eval F ζ hζ x v

theorem restrictedProjection_surjective : Function.Surjective (restrictedProjection F ζ hζ) := by
  exact DedekindZetaZeroFree.KPAdelicCoverCertificatesRaw.restrictedProjection_surjective F ζ hζ

theorem restrictedProjection_continuous : Continuous (restrictedProjection F ζ hζ) := by
  exact DedekindZetaZeroFree.KPAdelicCoverCertificatesRaw.restrictedProjection_continuous F ζ hζ

theorem M_le_ker : M F ζ hζ ≤ (restrictedProjection F ζ hζ).ker := by
  exact DedekindZetaZeroFree.KPAdelicCoverCertificatesRaw.M_le_ker F ζ hζ

def projection : CubicGL2Adelic F ζ hζ →* AdelicGL2 F :=
  QuotientGroup.lift (M F ζ hζ) (restrictedProjection F ζ hζ) (M_le_ker F ζ hζ)

@[simp] theorem projection_amalgamation (x : RestrictedCover F ζ hζ) :
    projection F ζ hζ (amalgamation F ζ hζ x) = restrictedProjection F ζ hζ x := rfl

theorem range_centralInjection_eq_ker :
    (centralInjection F ζ hζ).range = (projection F ζ hζ).ker := by
  exact DedekindZetaZeroFree.KPAdelicCoverCertificatesRaw.range_centralInjection_eq_ker F ζ hζ

theorem adelic_topological_cover :
    T2Space (CubicGL2Adelic F ζ hζ) ∧ LocallyCompactSpace (CubicGL2Adelic F ζ hζ) ∧
      IsTopologicalGroup (CubicGL2Adelic F ζ hζ) ∧
      IsLocalHomeomorph (projection F ζ hζ) := by
  exact DedekindZetaZeroFree.KPAdelicCoverCertificatesRaw.adelic_topological_cover F ζ hζ

theorem projection_localInjection (v w : KPHilbert.Place F)
    (g : KPLocalCover.CubicGL2Raw F ζ hζ v) :
    matrixEval F w (projection F ζ hζ (localInjection F ζ hζ v g)) =
      (localToRestricted F ζ hζ v g w).g := by
  exact DedekindZetaZeroFree.KPAdelicCoverCertificatesRaw.projection_localInjection F ζ hζ v w g

abbrev Ideles := (Adeles F)ˣ

def scalarCoordinates (z : Ideles F) (v : KPHilbert.Place F) :
    KPLocalCover.CubicGL2Raw F ζ hζ v :=
  KPScalarSplitCentral.scalarHom F ζ hζ v (Units.map (adeleEval F v) z)

theorem scalarTuple_restricted (z : Ideles F) :
    ∀ᶠ v in Filter.cofinite,
      scalarCoordinates F ζ hζ z v ∈ (compact F ζ hζ v : Set _) := by
  exact DedekindZetaZeroFree.KPAdelicCoverCertificatesRaw.scalarTuple_restricted F ζ hζ z

def scalarTupleValue (z : Ideles F) : RestrictedCover F ζ hζ :=
  ⟨scalarCoordinates F ζ hζ z, scalarTuple_restricted F ζ hζ z⟩

theorem scalarTupleValue_one : scalarTupleValue F ζ hζ 1 = 1 := by
  exact DedekindZetaZeroFree.KPAdelicCoverCertificatesRaw.scalarTupleValue_one F ζ hζ

theorem scalarTupleValue_mul (z z' : Ideles F) :
    scalarTupleValue F ζ hζ (z * z') = scalarTupleValue F ζ hζ z * scalarTupleValue F ζ hζ z' := by
  exact DedekindZetaZeroFree.KPAdelicCoverCertificatesRaw.scalarTupleValue_mul F ζ hζ z z'

def scalarTuple : Ideles F →* RestrictedCover F ζ hζ where
  toFun := scalarTupleValue F ζ hζ
  map_one' := scalarTupleValue_one F ζ hζ
  map_mul' := scalarTupleValue_mul F ζ hζ

def scalarHom : Ideles F →* CubicGL2Adelic F ζ hζ :=
  (amalgamation F ζ hζ).comp (scalarTuple F ζ hζ)

theorem projection_scalarHom (z : Ideles F) :
    projection F ζ hζ (scalarHom F ζ hζ z) = Matrix.GeneralLinearGroup.scalar (Fin 2) z := by
  exact DedekindZetaZeroFree.KPAdelicCoverCertificatesRaw.projection_scalarHom F ζ hζ z

theorem scalarHom_central :
    (scalarHom F ζ hζ).range ≤ Subgroup.center (CubicGL2Adelic F ζ hζ) := by
  exact DedekindZetaZeroFree.KPAdelicCoverCertificatesRaw.scalarHom_central F ζ hζ

def splitScalarSubgroup : Subgroup (CubicGL2Adelic F ζ hζ) := (scalarHom F ζ hζ).range

instance splitScalarSubgroup_normal : (splitScalarSubgroup F ζ hζ).Normal :=
  Subgroup.normal_of_le_center (scalarHom_central F ζ hζ)

abbrev CubicPGL2Adelic := CubicGL2Adelic F ζ hζ ⧸ splitScalarSubgroup F ζ hζ

def scalarQuotient : CubicGL2Adelic F ζ hζ →* CubicPGL2Adelic F ζ hζ :=
  QuotientGroup.mk' (splitScalarSubgroup F ζ hζ)

def scalarSubgroup : Subgroup (AdelicGL2 F) :=
  (Matrix.GeneralLinearGroup.scalar (Fin 2) : Ideles F →* AdelicGL2 F).range

theorem scalarSubgroup_central : scalarSubgroup F ≤ Subgroup.center (AdelicGL2 F) := by
  exact DedekindZetaZeroFree.KPAdelicCoverCertificatesRaw.scalarSubgroup_central F

instance scalarSubgroup_normal : (scalarSubgroup F).Normal :=
  Subgroup.normal_of_le_center (scalarSubgroup_central F)

abbrev AdelicPGL2 := AdelicGL2 F ⧸ scalarSubgroup F

theorem splitScalar_le_ker : splitScalarSubgroup F ζ hζ ≤
    ((QuotientGroup.mk' (scalarSubgroup F)).comp (projection F ζ hζ)).ker := by
  exact DedekindZetaZeroFree.KPAdelicCoverCertificatesRaw.splitScalar_le_ker F ζ hζ

def pglProjection : CubicPGL2Adelic F ζ hζ →* AdelicPGL2 F :=
  QuotientGroup.lift (splitScalarSubgroup F ζ hζ)
    ((QuotientGroup.mk' (scalarSubgroup F)).comp (projection F ζ hζ))
    (splitScalar_le_ker F ζ hζ)

def pglCentralInjection : rootsOfUnity 3 F →* CubicPGL2Adelic F ζ hζ :=
  (scalarQuotient F ζ hζ).comp (centralInjection F ζ hζ)

theorem pglCentralInjection_injective : Function.Injective (pglCentralInjection F ζ hζ) := by
  exact DedekindZetaZeroFree.KPAdelicCoverCertificatesRaw.pglCentralInjection_injective F ζ hζ

theorem pglProjection_surjective : Function.Surjective (pglProjection F ζ hζ) := by
  exact DedekindZetaZeroFree.KPAdelicCoverCertificatesRaw.pglProjection_surjective F ζ hζ

theorem pglCentralInjection_kernel :
    (pglCentralInjection F ζ hζ).range = (pglProjection F ζ hζ).ker := by
  exact DedekindZetaZeroFree.KPAdelicCoverCertificatesRaw.pglCentralInjection_kernel F ζ hζ

theorem pglCentralInjection_central :
    (pglCentralInjection F ζ hζ).range ≤ Subgroup.center (CubicPGL2Adelic F ζ hζ) := by
  exact DedekindZetaZeroFree.KPAdelicCoverCertificatesRaw.pglCentralInjection_central F ζ hζ

theorem adelic_pgl_topological_cover :
    T2Space (CubicPGL2Adelic F ζ hζ) ∧ LocallyCompactSpace (CubicPGL2Adelic F ζ hζ) ∧
      IsTopologicalGroup (CubicPGL2Adelic F ζ hζ) ∧
      IsLocalHomeomorph (pglProjection F ζ hζ) := by
  exact DedekindZetaZeroFree.KPAdelicCoverCertificatesRaw.adelic_pgl_topological_cover F ζ hζ

def rationalBase : KubotaRankTwo.GL2 F →* AdelicGL2 F :=
  Matrix.GeneralLinearGroup.map (algebraMap F (Adeles F))

def rationalCoordinates (g : KubotaRankTwo.GL2 F) (v : KPHilbert.Place F) :
    KPLocalCover.CubicGL2Raw F ζ hζ v :=
  KPLocalCover.sectionMap F ζ hζ v
    (Matrix.GeneralLinearGroup.map (algebraMap F (KPHilbert.Completion F v)) g)

theorem rationalCoordinates_restricted (g : KubotaRankTwo.GL2 F) :
    ∀ᶠ v in Filter.cofinite,
      rationalCoordinates F ζ hζ g v ∈ (compact F ζ hζ v : Set _) := by
  exact DedekindZetaZeroFree.KPAdelicCoverCertificatesRaw.rationalCoordinates_restricted F ζ hζ g

def rationalTuple (g : KubotaRankTwo.GL2 F) : RestrictedCover F ζ hζ :=
  ⟨rationalCoordinates F ζ hζ g, rationalCoordinates_restricted F ζ hζ g⟩

def rationalSection (g : KubotaRankTwo.GL2 F) : CubicGL2Adelic F ζ hζ :=
  amalgamation F ζ hζ (rationalTuple F ζ hζ g)

@[simp] theorem rationalTuple_eval (g : KubotaRankTwo.GL2 F) (v : KPHilbert.Place F) :
    rationalTuple F ζ hζ g v = rationalCoordinates F ζ hζ g v := rfl

theorem projection_rationalSection (g : KubotaRankTwo.GL2 F) :
    projection F ζ hζ (rationalSection F ζ hζ g) = rationalBase F g := by
  exact DedekindZetaZeroFree.KPAdelicCoverCertificatesRaw.projection_rationalSection F ζ hζ g

theorem rationalSection_mul (g h : KubotaRankTwo.GL2 F) :
    rationalSection F ζ hζ (g * h) = rationalSection F ζ hζ g * rationalSection F ζ hζ h := by
  exact DedekindZetaZeroFree.KPAdelicCoverCertificatesRaw.rationalSection_mul F ζ hζ g h

theorem rationalSection_one : rationalSection F ζ hζ 1 = 1 := by
  exact DedekindZetaZeroFree.KPAdelicCoverCertificatesRaw.rationalSection_one F ζ hζ

def rationalHom : KubotaRankTwo.GL2 F →* CubicGL2Adelic F ζ hζ where
  toFun := rationalSection F ζ hζ
  map_one' := rationalSection_one F ζ hζ
  map_mul' := rationalSection_mul F ζ hζ

theorem rationalSection_scalar (z : Fˣ) :
    rationalSection F ζ hζ (Matrix.GeneralLinearGroup.scalar (Fin 2) z) =
      scalarHom F ζ hζ (Units.map (algebraMap F (Adeles F)) z) := by
  exact DedekindZetaZeroFree.KPAdelicCoverCertificatesRaw.rationalSection_scalar F ζ hζ z

theorem rationalCoordinates_N (x : F) (v : KPHilbert.Place F) :
    rationalCoordinates F ζ hζ (KubotaRankTwo.n F x) v =
      KPStandardLocalRootLifts.N F ζ hζ v (algebraMap F (KPHilbert.Completion F v) x) := by
  exact DedekindZetaZeroFree.KPAdelicCoverCertificatesRaw.rationalCoordinates_N F ζ hζ x v

theorem rationalCoordinates_A (y : Fˣ) (v : KPHilbert.Place F) :
    rationalCoordinates F ζ hζ (KubotaRankTwo.d F y 1) v =
      KPStandardLocalRootLifts.A F ζ hζ v (Units.map (algebraMap F (KPHilbert.Completion F v)) y) := by
  exact DedekindZetaZeroFree.KPAdelicCoverCertificatesRaw.rationalCoordinates_A F ζ hζ y v

theorem rationalCoordinates_W (v : KPHilbert.Place F) :
    rationalCoordinates F ζ hζ (KPStandardLocalRootLifts.weylSwap F) v =
      KPStandardLocalRootLifts.W F ζ hζ v := by
  exact DedekindZetaZeroFree.KPAdelicCoverCertificatesRaw.rationalCoordinates_W F ζ hζ v

def pglCompact (v : KPHilbert.Place F) : Subgroup (KPPGLLocalCover.CubicPGL2 F ζ hζ v) :=
  (compact F ζ hζ v).map (KPPGLLocalCover.coverQuotient F ζ hζ v)

def pglLocalTopology (v : KPHilbert.Place F) :
    TopologicalSpace (KPPGLLocalCover.CubicPGL2 F ζ hζ v) := inferInstance

attribute [local instance] pglLocalTopology

abbrev RestrictedPGLCover := RestrictedProduct
  (fun v : KPHilbert.Place F => KPPGLLocalCover.CubicPGL2 F ζ hζ v)
  (fun v => (pglCompact F ζ hζ v : Set _)) Filter.cofinite

def restrictedPGLQuotient : RestrictedCover F ζ hζ →* RestrictedPGLCover F ζ hζ :=
  RestrictedProduct.mapAlongMonoidHom _ _ id Filter.tendsto_id
    (fun v => KPPGLLocalCover.coverQuotient F ζ hζ v)
    (Filter.Eventually.of_forall (fun v => by
      intro g hg
      exact ⟨g, hg, rfl⟩))

def pglCentralTupleMap : CentralTuples F →* RestrictedPGLCover F ζ hζ :=
  (restrictedPGLQuotient F ζ hζ).comp (centralTupleMap F ζ hζ)

def pglM : Subgroup (RestrictedPGLCover F ζ hζ) :=
  (centralProduct F).ker.map (pglCentralTupleMap F ζ hζ)

theorem pglM_central : pglM F ζ hζ ≤ Subgroup.center (RestrictedPGLCover F ζ hζ) := by
  exact DedekindZetaZeroFree.KPAdelicCoverCertificatesRaw.pglM_central F ζ hζ

instance pglM_normal : (pglM F ζ hζ).Normal :=
  Subgroup.normal_of_le_center (pglM_central F ζ hζ)

abbrev AmalgamatedRestrictedPGLCover := RestrictedPGLCover F ζ hζ ⧸ pglM F ζ hζ

theorem scalar_quotient_commutes_with_amalgamation :
    ∃ e : CubicPGL2Adelic F ζ hζ ≃* AmalgamatedRestrictedPGLCover F ζ hζ,
      Continuous e ∧ Continuous e.symm ∧
      ∀ x : RestrictedCover F ζ hζ,
        e (scalarQuotient F ζ hζ (amalgamation F ζ hζ x)) =
          QuotientGroup.mk' (pglM F ζ hζ) (restrictedPGLQuotient F ζ hζ x) := by
  exact DedekindZetaZeroFree.KPAdelicCoverCertificatesRaw.scalar_quotient_commutes_with_amalgamation F ζ hζ

theorem local_pgl_injection (v : KPHilbert.Place F) :
    ∃ j : KPPGLLocalCover.CubicPGL2 F ζ hζ v →* CubicPGL2Adelic F ζ hζ,
      Function.Injective j ∧ Continuous j ∧
      ∀ g : KPLocalCover.CubicGL2Raw F ζ hζ v,
        j (KPPGLLocalCover.coverQuotient F ζ hζ v g) =
          scalarQuotient F ζ hζ (localInjection F ζ hζ v g) := by
  exact DedekindZetaZeroFree.KPAdelicCoverCertificatesRaw.local_pgl_injection F ζ hζ v

theorem finiteCompact_compact_open (q : HeightOneSpectrum (𝓞 F)) :
    IsCompact (finiteCompact F ζ hζ q : Set (KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr q))) ∧
      IsOpen (finiteCompact F ζ hζ q : Set (KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr q))) := by
  exact DedekindZetaZeroFree.KPAdelicCoverCertificatesRaw.finiteCompact_compact_open F ζ hζ q

theorem compact_open (v : KPHilbert.Place F) :
    IsOpen (compact F ζ hζ v : Set (KPLocalCover.CubicGL2Raw F ζ hζ v)) := by
  exact DedekindZetaZeroFree.KPAdelicCoverCertificatesRaw.compact_open F ζ hζ v

end
end DedekindZetaZeroFree.KPAdelicCoverRestrictedProduct

section

open scoped NumberField Classical BigOperators
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.KPAdelicCoverRestrictedProduct

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

attribute [local instance] localTopology

theorem centralInjection_injective : Function.Injective (centralInjection F ζ hζ) := by
  exact DedekindZetaZeroFree.KPAdelicCoverCertificatesRaw.centralInjection_injective F ζ hζ

theorem projection_surjective : Function.Surjective (projection F ζ hζ) := by
  exact DedekindZetaZeroFree.KPAdelicCoverCertificatesRaw.projection_surjective F ζ hζ

def extension : GroupExtension (rootsOfUnity 3 F) (CubicGL2Adelic F ζ hζ) (AdelicGL2 F) where
  inl := centralInjection F ζ hζ
  rightHom := projection F ζ hζ
  inl_injective := centralInjection_injective F ζ hζ
  range_inl_eq_ker_rightHom := range_centralInjection_eq_ker F ζ hζ
  rightHom_surjective := projection_surjective F ζ hζ

def pglExtension : GroupExtension (rootsOfUnity 3 F)
    (CubicPGL2Adelic F ζ hζ) (AdelicPGL2 F) where
  inl := pglCentralInjection F ζ hζ
  rightHom := pglProjection F ζ hζ
  inl_injective := pglCentralInjection_injective F ζ hζ
  range_inl_eq_ker_rightHom := pglCentralInjection_kernel F ζ hζ
  rightHom_surjective := pglProjection_surjective F ζ hζ

theorem rationalHom_injective : Function.Injective (rationalHom F ζ hζ) := by
  exact DedekindZetaZeroFree.KPAdelicCoverCertificatesRaw.rationalHom_injective F ζ hζ

attribute [local instance] pglLocalTopology

end
end DedekindZetaZeroFree.KPAdelicCoverRestrictedProduct

end

end
