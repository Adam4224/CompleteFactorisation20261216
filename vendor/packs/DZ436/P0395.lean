-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0388
public import DZ436.P0362
public import DZ436.P0349
public import DZ436.P0394
public import DZ436.P0385

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.AngularHaarDisintegration
section






section

noncomputable section

open scoped Classical NumberField ENNReal NNReal

open MeasureTheory

namespace DedekindZetaZeroFree

namespace KPMsFixedHaarDisintegration

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

abbrev Level := CompactOpenLevel (KPFiniteCuspAtlas.FiniteCover F ζ hζ)

abbrev Spherical (U : Level F ζ hζ) := KPFiniteCuspAtlas.rawXU F ζ hζ U

instance (U : Level F ζ hζ) : MeasurableSpace (Spherical F ζ hζ U) := borel _

instance (U : Level F ζ hζ) : BorelSpace (Spherical F ζ hζ U) := ⟨rfl⟩

end KPMsFixedHaarDisintegration

end DedekindZetaZeroFree

end

end

section

noncomputable section
open scoped Classical NumberField ENNReal NNReal
open MeasureTheory

namespace DedekindZetaZeroFree.KPMsFixedHaar
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

theorem fixed_haar_recipe
    (μ : Measure (KPCubicCoverConstruction.AdelicPGL2Cover F ζ hζ))
    (hμ : μ.IsHaarMeasure) :
    ∃ R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ,
      R.adelicHaar = μ ∧ R.quotientHaar.IsOpenPosMeasure := by

  obtain ⟨e, he, hep, hip, hker, hcen, hlc⟩ :=
    PGLComplex.AdelicSlicesRaw.actualArchFiniteSplitting F ζ hζ
  letI := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).1
  letI := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).2.1
  letI := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).2.2
  letI : LocallyCompactSpace
      (PGLComplex.AdelicSlicesRaw.ArchGroup F ×
        ↥(PGLComplex.AdelicSlicesRaw.finiteSubgroup F ζ hζ)) :=
    e.toHomeomorph.isClosedEmbedding.locallyCompactSpace
  letI : LocallyCompactSpace (KPSmoothLocalQuotientCharts.ArchGroup F) :=
    (isOpenQuotientMap_fst (Y := PGLComplex.AdelicSlicesRaw.finiteSubgroup F ζ hζ)).locallyCompactSpace
  letI : BorelSpace (KPSmoothLocalQuotientCharts.ArchGroup F) := ⟨rfl⟩
  let archHaar : Measure (KPSmoothLocalQuotientCharts.ArchGroup F) := MeasureTheory.Measure.haar
  have arch_isHaar : archHaar.IsHaarMeasure := inferInstance

  letI : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  letI : Countable (Matrix (Fin 2) (Fin 2) F) :=
    inferInstanceAs (Countable (Fin 2 → Fin 2 → F))
  letI : Countable (KubotaRankTwo.GL2 F) := Units.val_injective.countable
  letI : Countable (KPRationalAdelicSplitting.RationalPGL2 F) :=
    (Quotient.mk'_surjective (s := QuotientGroup.leftRel
      (KPRationalAdelicSplitting.rationalScalars F))).countable
  letI : Countable (KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ) :=
    Set.Countable.to_subtype (Set.countable_range
      (KPSmoothLocalQuotientCharts.rationalSplit F ζ hζ))
  have hdisc : DiscreteTopology (KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ) :=
    SetLike.isDiscrete_iff_discreteTopology.mp
      (ActualQuotient.actual_rational_closed_discrete F ζ hζ).2
  letI : SecondCountableTopology (Cover F ζ hζ) :=
    ActualQuotient.actual_cover_secondCountable F ζ hζ

  haveI : ProperlyDiscontinuousSMul (KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ)
      (Cover F ζ hζ) := by
    have hH : IsCompact (MulAction.stabilizer (Cover F ζ hζ)
        (1 : Cover F ζ hζ) : Set (Cover F ζ hζ)) := by
      have h : MulAction.stabilizer (Cover F ζ hζ) (1 : Cover F ζ hζ) = ⊥ := by
        ext g; simp [MulAction.mem_stabilizer_iff]
      rw [h]; exact isCompact_singleton
    exact KPArithmeticAction.properlyDiscontinuous_of_section (1 : Cover F ζ hζ) id
      continuous_id (fun x => by simp) hH (KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ)

  have hfree : ∀ᵐ x ∂μ, ∀ g : KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ,
      g • x = x → g = 1 := by
    refine Filter.Eventually.of_forall fun x g hg => ?_
    have h2 : (g : Cover F ζ hζ) * x = x := hg
    have : (g : Cover F ζ hζ) = 1 := by
      calc (g : Cover F ζ hζ) = (g : Cover F ζ hζ) * x * x⁻¹ := by simp
        _ = x * x⁻¹ := by rw [h2]
        _ = 1 := by simp
    exact Subtype.ext this
  obtain ⟨Ω, hΩmeas, hΩfund⟩ :=
    KPCuspChart.SectionConstruction.measurable_fundamental_domain_of_properly_discontinuous_ae_free
      (H := KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ) (X := Cover F ζ hζ) μ hfree
  let R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ := {
    adelicHaar := μ
    adelic_isHaar := hμ
    archHaar := archHaar
    arch_isHaar := arch_isHaar
    quotientHaar := Measure.map (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ) (μ.restrict Ω)
    domain := Ω
    domain_measurable := hΩmeas
    domain_fundamental := hΩfund
    quotient_normalization := rfl }
  exact ⟨R, rfl, (KPSmoothLocalQuotientCharts.quotient_full_support F ζ hζ R).1⟩

end DedekindZetaZeroFree.KPMsFixedHaar

end
end

section

noncomputable section
open scoped Classical NumberField ENNReal
open MeasureTheory
namespace DedekindZetaZeroFree.KPMsFixedHaar

private theorem affine_probability_haar
    {T : Type*} [AddCommGroup T] [TopologicalSpace T] [IsTopologicalAddGroup T]
    [MeasurableSpace T] [BorelSpace T] [LocallyCompactSpace T]
    (e : T ≃ₜ T) (he : ∀ x y, e (x + y) = e x + e y - e 0)
    (ν : Measure T) [ν.IsAddHaarMeasure] [IsProbabilityMeasure ν] :
    Measure.map e ν = ν := by
  let h : T ≃ₜ T := e.trans (Homeomorph.subRight (e 0))
  let a : T ≃ₜ+ T := {
    toHomeomorph := h
    map_add' := fun x y => by
      change e (x + y) - e 0 = (e x - e 0) + (e y - e 0)
      rw [he]
      abel }
  haveI : (Measure.map a ν).IsAddHaarMeasure := a.isAddHaarMeasure_map ν
  haveI : IsProbabilityMeasure (Measure.map a ν) :=
    Measure.isProbabilityMeasure_map_iff a.continuous.measurable.aemeasurable |>.mpr inferInstance
  have ha : Measure.map a ν = ν := Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure _ _
  have hcomp : (fun x => e 0 + a x) = e := by
    funext x
    change e 0 + (e x - e 0) = e x
    abel
  rw [← hcomp]
  change Measure.map ((fun x => e 0 + x) ∘ a) ν = ν
  rw [← Measure.map_map (show Measurable (fun x : T => e 0 + x) from
    (continuous_const.add continuous_id).measurable)
    (show Measurable (a : T → T) from a.continuous.measurable), ha]
  exact Measure.IsAddLeftInvariant.map_add_left_eq_self _

theorem torusAction_probability_haar
    {F : Type*} [Field F] [NumberField F]
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {S : Subgroup (KPCuspArithmetic.PGL2 F)} (D : KPCuspCharts.ParabolicData F S)
    (G : KPCuspCharts.ChartOutput F hF S D)
    [MeasurableSpace (KPCuspCharts.Torus F D.L)]
    [BorelSpace (KPCuspCharts.Torus F D.L)]
    [LocallyCompactSpace (KPCuspCharts.Torus F D.L)]
    (ν : Measure (KPCuspCharts.Torus F D.L))
    [ν.IsAddHaarMeasure] [IsProbabilityMeasure ν] (u : D.E) :
    Measure.map (G.torusAction u) ν = ν := by
  apply affine_probability_haar
  obtain ⟨g, rfl⟩ := D.surjective u
  obtain ⟨M, hM, hc⟩ := D.upper g g.property
  intro z w
  induction z using QuotientAddGroup.induction_on with | H x =>
    induction w using QuotientAddGroup.induction_on with | H y =>
      rw [← QuotientAddGroup.mk_add]
      change G.torusAction (D.ratio g) (QuotientAddGroup.mk (x + y)) =
        G.torusAction (D.ratio g) (QuotientAddGroup.mk x) +
          G.torusAction (D.ratio g) (QuotientAddGroup.mk y) -
            G.torusAction (D.ratio g) (QuotientAddGroup.mk 0)
      simp only [G.torusAction_formula g M _ hM hc]
      rw [← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_sub]
      congr 1
      funext i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply]
      ring

private theorem measurable_of_countable_open_cover
    {I X Y : Type*} [Countable I] [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y]
    (s : I → Set X) (hs : ∀ i, IsOpen (s i)) (hc : (⋃ i, s i) = Set.univ)
    (f : X → Y) (hf : ∀ i, Measurable (fun x : s i => f x.val)) : Measurable f := by
  intro E hE
  have heq : f ⁻¹' E = ⋃ i, Subtype.val '' ((fun x : s i => f x.val) ⁻¹' E) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image, Subtype.exists,
      exists_and_right, exists_eq_right]
    constructor
    · intro hx
      have : x ∈ ⋃ i, s i := by rw [hc]; trivial
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp this
      exact ⟨i, hi, hx⟩
    · rintro ⟨i, hi, hx⟩
      exact hx
  rw [heq]
  exact MeasurableSet.iUnion fun i =>
    (hs i).isOpenEmbedding_subtypeVal.measurableEmbedding.measurableSet_image.mpr (hf i hE)

private theorem measurable_on_sigma
    {I Y : Type*} {X : I → Type*} [Countable I]
    [∀ i, TopologicalSpace (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, BorelSpace (X i)] [MeasurableSpace (Sigma X)] [BorelSpace (Sigma X)]
    [MeasurableSpace Y] (f : Sigma X → Y)
    (hf : ∀ i, Measurable (fun x : X i => f ⟨i,x⟩)) : Measurable f := by
  intro E hE
  have heq : f ⁻¹' E = ⋃ i, Sigma.mk i '' ((fun x : X i => f ⟨i,x⟩) ⁻¹' E) := by
    ext ⟨i,x⟩
    constructor
    · intro hx
      exact Set.mem_iUnion.mpr ⟨i, ⟨x, hx, rfl⟩⟩
    · intro hx
      obtain ⟨j, y, hy, he⟩ := Set.mem_iUnion.mp hx
      change f ⟨j,y⟩ ∈ E at hy
      change f ⟨i,x⟩ ∈ E
      rw [he] at hy
      exact hy
  rw [heq]
  exact MeasurableSet.iUnion fun i =>
    (Topology.IsOpenEmbedding.sigmaMk (i := i)).measurableEmbedding.measurableSet_image.mpr
      (hf i hE)

local instance torusMeasurable (F : Type*) [Field F] [NumberField F] (L : AddSubgroup F) :
    MeasurableSpace (KPCuspCharts.Torus F L) := Quotient.instMeasurableSpace
local instance torusBorel (F : Type*) [Field F] [NumberField F] (L : AddSubgroup F)
    [IsClosed (KPCuspCharts.translationLattice F L : Set (KPCuspCharts.Horizontal F))] :
    BorelSpace (KPCuspCharts.Torus F L) := QuotientAddGroup.borelSpace
local instance baseMeasurable (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (E : Subgroup Fˣ) (hE : E ≤ KPCuspArithmetic.rationalUnits F) :
    MeasurableSpace (KPCuspCharts.Base F hF E hE) := borel _
local instance baseBorel (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (E : Subgroup Fˣ) (hE : E ≤ KPCuspArithmetic.rationalUnits F) :
    BorelSpace (KPCuspCharts.Base F hF E hE) := ⟨rfl⟩

private theorem probability_torus_haar
    {F : Type*} [Field F] [NumberField F]
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {S : Subgroup (KPCuspArithmetic.PGL2 F)} (D : KPCuspCharts.ParabolicData F S)
    (G : KPCuspCharts.ChartOutput F hF S D) :
    ∃ ν : Measure (KPCuspCharts.Torus F D.L), ν.IsAddHaarMeasure ∧ IsProbabilityMeasure ν := by
  obtain ⟨hd, _⟩ := G.lattice
  haveI : DiscreteTopology (KPCuspCharts.translationLattice F D.L) := hd
  haveI : IsClosed (KPCuspCharts.translationLattice F D.L : Set (KPCuspCharts.Horizontal F)) :=
    AddSubgroup.isClosed_of_discreteTopology
  haveI : CompactSpace (KPCuspCharts.Torus F D.L) := G.compact_torus
  let ν : Measure (KPCuspCharts.Torus F D.L) := Measure.addHaarMeasure ⊤
  refine ⟨ν, inferInstance, ⟨?_⟩⟩
  exact Measure.addHaarMeasure_self (K₀ := ⊤)

theorem probability_fiber_kernel
    {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {U : Level F ζ hζ} (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U) :
    Nonempty (FiberKernel A) := by
  classical
  let D := fun j : CuspIndex A => Parabolic A j
  let G := fun j : CuspIndex A => Geometry A j
  choose ν hν hp using fun j : CuspIndex A => probability_torus_haar (D j) (G j)
  haveI (j : CuspIndex A) : (ν j).IsAddHaarMeasure := hν j
  haveI (j : CuspIndex A) : IsProbabilityMeasure (ν j) := hp j
  haveI (j : CuspIndex A) : DiscreteTopology (KPCuspCharts.translationLattice F (D j).L) :=
    (G j).lattice.choose
  haveI (j : CuspIndex A) : IsClosed
      (KPCuspCharts.translationLattice F (D j).L : Set (KPCuspCharts.Horizontal F)) :=
    AddSubgroup.isClosed_of_discreteTopology
  haveI (j : CuspIndex A) : LocallyCompactSpace (KPCuspCharts.Torus F (D j).L) :=
    QuotientAddGroup.instLocallyCompactSpace _
  let φ := fun (j : CuspIndex A) (b : KPCuspCharts.Shape F)
    (z : KPCuspCharts.Torus F (D j).L) =>
      (⟨j, (G j).atlas.lift (z,b)⟩ : CrossSection A)
  have hφ (j : CuspIndex A) (b : KPCuspCharts.Shape F) : Measurable (φ j b) := by
    apply Continuous.measurable
    exact (continuous_sigmaMk (σ := fun k : CuspIndex A =>
      KPCuspCharts.CrossQuotient F (KPCuspArithmetic.conjugatedStabilizer F
        (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative k.1))
        ((A.cuspAtlas k.1).cusp k.2) ((A.cuspAtlas k.1).representative k.2)))
      (i := j)).comp
      ((G j).atlas.continuous_lift.comp (continuous_id.prodMk continuous_const))
  have hmap (j : CuspIndex A) (b b' : KPCuspCharts.Shape F)
      (hb : (QuotientAddGroup.mk b : KPCuspCharts.Base F hF (D j).E
        (D j).integralUnits) = QuotientAddGroup.mk b') :
      Measure.map (φ j b) (ν j) = Measure.map (φ j b') (ν j) := by
    have hm := QuotientAddGroup.eq_iff_sub_mem.mp hb.symm
    change b' - b ∈ (KPCuspLogShape.logarithm F hF (D j).E (D j).integralUnits).range at hm
    obtain ⟨u, hu⟩ := AddMonoidHom.mem_range.mp hm
    have hb' : b' = b + KPCuspLogShape.logarithm F hF (D j).E
        (D j).integralUnits u := by rw [hu]; abel
    have heq : φ j b = φ j b' ∘ (G j).torusAction u.toMul := by
      funext z
      apply congrArg (Sigma.mk j)
      exact ((G j).atlas.orbit_equivalence z _ b b').mpr ⟨u.toMul, rfl, hb'⟩
    rw [heq, ← Measure.map_map (hφ j b') ((G j).torusAction u.toMul).measurable,
      torusAction_probability_haar (D j) (G j) (ν j) u.toMul]
  let K : Omega A → Measure (CrossSection A) := fun ω => Measure.map (φ ω.1 ω.2.out) (ν ω.1)
  have hformula (j : CuspIndex A) (b : KPCuspCharts.Shape F) :
      K ⟨j, QuotientAddGroup.mk b⟩ = Measure.map (φ j b) (ν j) := by
    apply hmap
    exact Quotient.out_eq _
  have hprob (ω : Omega A) : IsProbabilityMeasure (K ω) :=
    Measure.isProbabilityMeasure_map_iff (hφ ω.1 ω.2.out).aemeasurable |>.mpr inferInstance
  refine ⟨{ unipotent := K
            probability_unipotent := hprob
            fiber_support := ?_
            measurable_kernel := ?_
            fiber_formula := fun j b => ⟨ν j, hν j, hp j, hformula j b⟩ }⟩
  · intro ω
    haveI := hprob ω
    apply le_antisymm prob_le_one
    have hpφ (z : KPCuspCharts.Torus F (D ω.1).L) :
        angularProjection A (φ ω.1 ω.2.out z) = ω := by
      induction z using QuotientAddGroup.induction_on with | H x =>
        change (⟨ω.1, (G ω.1).atlas.projection
          ((G ω.1).atlas.lift (QuotientAddGroup.mk x, ω.2.out))⟩ : Omega A) = ω
        rw [(G ω.1).atlas.lift_formula, (G ω.1).atlas.projection_formula]
        exact congrArg (Sigma.mk ω.1) (Quotient.out_eq _)
    have heq : φ ω.1 ω.2.out ⁻¹' {x | angularProjection A x = ω} = Set.univ :=
      Set.eq_univ_of_forall hpφ
    have hm := Measure.le_map_apply (μ := ν ω.1) (hφ ω.1 ω.2.out).aemeasurable
      {x | angularProjection A x = ω}
    rw [heq, measure_univ] at hm
    exact hm
  · intro E hE
    apply measurable_on_sigma (X := fun j : CuspIndex A =>
      KPCuspCharts.Base F hF (D j).E (D j).integralUnits)
    intro j
    apply measurable_of_countable_open_cover (G j).atlas.baseOpen
      (G j).atlas.open_baseOpen (G j).atlas.cover
    intro i
    let b : (G j).atlas.baseOpen i → KPCuspCharts.Shape F :=
      fun q => ((G j).atlas.baseChart i).symm q |>.val
    have hb : Continuous b :=
      continuous_subtype_val.comp ((G j).atlas.baseChart i).symm.continuous
    have hbq (q : (G j).atlas.baseOpen i) :
        (QuotientAddGroup.mk (b q) : KPCuspCharts.Base F hF (D j).E
          (D j).integralUnits) = q.val := by
      rw [← (G j).atlas.baseChart_formula i (((G j).atlas.baseChart i).symm q)]
      simp
    let ψ : (G j).atlas.baseOpen i × KPCuspCharts.Torus F (D j).L → CrossSection A :=
      fun p => φ j (b p.1) p.2
    have hψ : Measurable ψ := by
      apply Continuous.measurable
      exact (continuous_sigmaMk (σ := fun k : CuspIndex A =>
        KPCuspCharts.CrossQuotient F (KPCuspArithmetic.conjugatedStabilizer F
          (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative k.1))
          ((A.cuspAtlas k.1).cusp k.2) ((A.cuspAtlas k.1).representative k.2)))
        (i := j)).comp ((G j).atlas.continuous_lift.comp
          (continuous_snd.prodMk (hb.comp continuous_fst)))
    have hlocal := measurable_measure_prodMk_left (ν := ν j) (hE.preimage hψ)
    convert hlocal using 1
    funext q
    change K ⟨j,q.val⟩ E = ν j ((fun z => ψ (q,z)) ⁻¹' E)
    rw [← hbq q, hformula, Measure.map_apply (hφ j (b q)) hE]

end DedekindZetaZeroFree.KPMsFixedHaar

end
end

section

noncomputable section
open scoped Classical NumberField ENNReal NNReal
open MeasureTheory

namespace DedekindZetaZeroFree
namespace KPMsFixedHaarDisintegration

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

abbrev Cover := KPCubicCoverConstruction.AdelicPGL2Cover F ζ hζ
abbrev X := KPSmoothLocalQuotientCharts.X F ζ hζ

def archBasepoint (g : KPSmoothActualFlowData.GInfinity F) :
    KPFiniteCuspAtlas.SymmetricSpace F := fun i =>
  KPArch.action (g (KPCusp.complexPlace F i)).out (0, 0)

structure SphericalTransport where
  projection : ∀ U : Level F ζ hζ, X F ζ hζ → Spherical F ζ hζ U
  continuous : ∀ U, Continuous (projection U)
  formula : ∀ U (g : KPSmoothActualFlowData.GInfinity F)
      (c : KPFiniteCuspAtlas.FiniteCover F ζ hζ),
    projection U (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
      (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ g * c)) =
        Quotient.mk _ (archBasepoint F g, c)
  forget : ∀ (V U : Level F ζ hζ),
    V.toOpenSubgroup.toSubgroup ≤ U.toOpenSubgroup.toSubgroup →
      Spherical F ζ hζ V → Spherical F ζ hζ U
  forget_formula : ∀ V U h x c,
    forget V U h (Quotient.mk _ (x,c)) = Quotient.mk _ (x,c)
  forget_continuous : ∀ V U h, Continuous (forget V U h)
  compatible : ∀ V U h x, forget V U h (projection V x) = projection U x

def sphericalMeasure (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : SphericalTransport F ζ hζ) (U : Level F ζ hζ) :
    Measure (Spherical F ζ hζ U) := Measure.map (P.projection U) R.quotientHaar

private def fromRawTransport (P : KPMsFixedHaar.SphericalTransport F ζ hζ) :
    SphericalTransport F ζ hζ where
  projection := P.projection
  continuous := P.continuous
  formula := P.formula
  forget := P.forget
  forget_formula := P.forget_formula
  forget_continuous := P.forget_continuous
  compatible := P.compatible

 def toRawTransport (P : SphericalTransport F ζ hζ) :
    KPMsFixedHaar.SphericalTransport F ζ hζ where
  projection := P.projection
  continuous := P.continuous
  formula := P.formula
  forget := P.forget
  forget_formula := P.forget_formula
  forget_continuous := P.forget_continuous
  compatible := P.compatible

theorem actual_haar_normalization
    (μ : Measure (Cover F ζ hζ)) (hμ : μ.IsHaarMeasure) :
    ∃ R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ,
      R.adelicHaar = μ ∧ R.quotientHaar.IsOpenPosMeasure ∧
      Nonempty (SphericalTransport F ζ hζ) := by
  obtain ⟨R, hR, hpos⟩ := KPMsFixedHaar.fixed_haar_recipe F ζ hζ μ hμ
  obtain ⟨P⟩ := KPMsFixedHaar.spherical_transport_exists F ζ hζ
  exact ⟨R, hR, hpos, ⟨fromRawTransport F ζ hζ P⟩⟩

abbrev Radius := {r : ℝ // 0 < r}

def positiveSlots (w : NumberField.InfinitePlace F) (r : Radius) :
    KPGlobalTorusFunctionData.TorusArch F := fun v =>
  if v = w then (Real.sqrt r.val : ℂ) else 1

def radialSection (w : NumberField.InfinitePlace F) (r : Radius) : Cover F ζ hζ :=
  KPGlobalTorusFunctionData.archDiagonalLift F ζ hζ (positiveSlots F w r)

structure RadialData where
  slot : NumberField.InfinitePlace F
  ell : Radius → KPGlobalTorusFunctionData.Ideles F
  continuous_ell : Continuous ell
  ell_one : ell ⟨1, by norm_num⟩ = 1
  ell_mul : ∀ r s : Radius,
    ell ⟨r.val * s.val, mul_pos r.property s.property⟩ = ell r * ell s
  ell_cube : ∀ r, ∃ u : KPGlobalTorusFunctionData.Ideles F, u ^ 3 = ell r
  ell_slots : ∀ r v,
    KPAdelicCoverRestrictedProduct.adeleEval F (Sum.inl v) (ell r : KPAdeles F) =
      (NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex
        (KPHilbert.infinite_isComplex F ζ hζ v)).symm (positiveSlots F slot r v)
  ell_finite : ∀ r q,
    KPAdelicCoverRestrictedProduct.adeleEval F (Sum.inr q) (ell r : KPAdeles F) = 1
  ell_norm : ∀ r, ((KPGlobalTorusFunctionData.ideleAbs F (ell r) : ℝ≥0) : ℝ) = r.val
  lift_ratio : ∀ r,
    KPGlobalTorusFunctionData.p F ζ hζ
      (KPGlobalTorusFunctionData.torusArchChart F ζ hζ (positiveSlots F slot r)) = ell r
  continuous_section : Continuous (radialSection F ζ hζ slot)
  section_one : radialSection F ζ hζ slot ⟨1, by norm_num⟩ = 1
  section_mul : ∀ r s : Radius,
    radialSection F ζ hζ slot ⟨r.val * s.val, mul_pos r.property s.property⟩ =
      radialSection F ζ hζ slot r * radialSection F ζ hζ slot s

def sectionShape (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (w : NumberField.InfinitePlace F) (r : Radius) : KPCuspCharts.Shape F :=
  ⟨fun i => (if KPCusp.complexPlace F i = w then Real.log r.val / 2 else 0) -
    Real.log r.val / (2 * (KPCuspLogShape.dimension F : ℝ)), by
    convert KPMsFixedHaar.single_slot_mean_zero F hF w (Real.log r.val / 2) using 1 <;>
      simp only [div_div, mul_comm]⟩

def radialMeasure : Measure ℝ :=
  volume.withDensity (fun r => ENNReal.ofReal (r ^ 2)⁻¹)

section Atlas
variable {F ζ hζ}
variable {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
variable {U : Level F ζ hζ} (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)

abbrev CuspIndex := Σ i : Fin A.componentCount, Fin (A.cuspAtlas i).cuspCount

abbrev Parabolic (j : CuspIndex A) := (A.cuspAtlas j.1).parabolic j.2
abbrev Geometry (j : CuspIndex A) := (A.cuspAtlas j.1).geometry j.2

abbrev Omega := Σ j : CuspIndex A,
  KPCuspCharts.Base F hF (Parabolic A j).E (Parabolic A j).integralUnits

abbrev CrossSection := Σ j : CuspIndex A,
  KPCuspCharts.CrossQuotient F
    (KPCuspArithmetic.conjugatedStabilizer F
      (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative j.1))
      ((A.cuspAtlas j.1).cusp j.2) ((A.cuspAtlas j.1).representative j.2))

instance : MeasurableSpace (Omega A) := borel _
instance : BorelSpace (Omega A) := ⟨rfl⟩
instance : MeasurableSpace (CrossSection A) := borel _
instance : BorelSpace (CrossSection A) := ⟨rfl⟩

def angularProjection (x : CrossSection A) : Omega A :=
  ⟨x.1, (Geometry A x.1).atlas.projection x.2⟩

def logHeight (r : ℝ) : ℝ := Real.log r / (2 * (KPCuspLogShape.dimension F : ℝ))

def AdmissibleCutoff (Y : ℝ) : Prop := 0 < Y ∧ A.threshold ≤ logHeight (F := F) Y

def cuspEnds (Y : ℝ) : Set (Spherical F ζ hζ U) :=
  ⋃ j : CuspIndex A,
    KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative j.1) ''
      KPFiniteCuspAtlas.endSet F
        (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative j.1))
        ((A.cuspAtlas j.1).representative j.2) (logHeight (F := F) Y)

def probability (β : Measure (Omega A)) : Measure (Omega A) :=
  (β Set.univ)⁻¹ • β

structure Disintegration (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : SphericalTransport F ζ hζ) where
  radial : RadialData F ζ hζ
  beta : Measure (Omega A)
  finite_beta : IsFiniteMeasure beta
  positive_beta : beta Set.univ ≠ 0
  probability_mass : IsProbabilityMeasure (probability A beta)
  unipotent : Omega A → Measure (CrossSection A)
  probability_unipotent : ∀ ω, IsProbabilityMeasure (unipotent ω)
  fiber_support : ∀ ω,
    unipotent ω {x | angularProjection A x = ω} = 1
  measurable_kernel : ∀ E, MeasurableSet E → Measurable (fun ω => unipotent ω E)

  fiber_formula : ∀ j (b : KPCuspCharts.Shape F),
    ∃ dn : Measure (KPCuspCharts.Torus F (Parabolic A j).L),
      dn.IsAddHaarMeasure ∧ IsProbabilityMeasure dn ∧
      unipotent ⟨j, QuotientAddGroup.mk b⟩ =
        Measure.map (fun z => (⟨j, (Geometry A j).atlas.lift (z,b)⟩ : CrossSection A)) dn

  componentWeight : Fin A.componentCount → ℝ≥0∞
  positive_componentWeight : ∀ i, 0 < componentWeight i
  finite_componentWeight : ∀ i, componentWeight i < ⊤
  component_measure : ∀ i,
    (sphericalMeasure F ζ hζ R P U).restrict
      (Set.range (KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative i))) =
    componentWeight i • Measure.map
      (KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative i))
      (KPFiniteCuspAtlas.quotientVolume F
        (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative i))
        (A.cuspAtlas i).fundamentalDomain)
  induced_beta : ∀ E, MeasurableSet E →
    beta E = ∑ j : CuspIndex A,
      (componentWeight j.1 / ENNReal.ofReal (2 * (KPCuspLogShape.dimension F : ℝ))) *
      (Geometry A j).sectionMeasure
        ((fun x => (⟨j, (Geometry A j).atlas.projection x⟩ : Omega A)) ⁻¹' E)
  section_disintegration : ∀ f : CrossSection A → ℝ≥0∞, Measurable f →
    (∑ j : CuspIndex A,
      (componentWeight j.1 / ENNReal.ofReal (2 * (KPCuspLogShape.dimension F : ℝ))) *
        ∫⁻ x, f ⟨j,x⟩ ∂(Geometry A j).sectionMeasure) =
      ∫⁻ ω, ∫⁻ x, f x ∂unipotent ω ∂beta
  modulus : Spherical F ζ hζ U → ℝ
  measurable_modulus : Measurable modulus
  chart : ∀ Y, AdmissibleCutoff A Y →
    CrossSection A × Set.Ioi Y → Spherical F ζ hζ U
  measurable_chart : ∀ Y hY, Measurable (chart Y hY)
  chart_range : ∀ Y hY, Set.range (chart Y hY) = cuspEnds A Y
  chart_embedding : ∀ Y hY, Topology.IsEmbedding (chart Y hY)
  chart_modulus : ∀ Y hY x r, modulus (chart Y hY (x,r)) = r.val

  chart_formula : ∀ Y hY j (p : KPCuspCharts.Cross F) (r : Set.Ioi Y),
    chart Y hY (⟨j, Quotient.mk _ p⟩,r) =
      KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative j.1)
        (KPCuspSiegel.projection F
          (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative j.1))
          (((A.cuspAtlas j.1).representative j.2) •
            KPCuspCharts.toArch F
              ((p.1, p.2 + sectionShape F hF radial.slot
                ⟨r.val, lt_trans hY.1 r.property⟩), logHeight (F := F) r.val)))

  cusp_integral : ∀ Y (hY : AdmissibleCutoff A Y)
      (φ : Spherical F ζ hζ U → ℝ≥0∞), Measurable φ →
    (∫⁻ x in cuspEnds A Y, φ x ∂sphericalMeasure F ζ hζ R P U) =
      beta Set.univ *
        ∫⁻ r : Set.Ioi Y, ∫⁻ ω, ∫⁻ x,
          φ (chart Y hY (x,r)) ∂unipotent ω ∂probability A beta
          ∂Measure.comap (Subtype.val : Set.Ioi Y → ℝ) radialMeasure

  shell_coefficient : ∀ Y, AdmissibleCutoff A Y →
    beta Set.univ = ENNReal.ofReal (2 * Y) *
      sphericalMeasure F ζ hζ R P U
        (cuspEnds A Y ∩ {x | Y < modulus x ∧ modulus x ≤ 2 * Y})
  open_positive : (sphericalMeasure F ζ hζ R P U).IsOpenPosMeasure

def kappa (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : SphericalTransport F ζ hζ) (D : Disintegration A R P) : ℝ :=
  (D.beta Set.univ).toReal

theorem kappa_positive (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : SphericalTransport F ζ hζ) (D : Disintegration A R P) :
    0 < kappa A R P D := by
  rw [kappa, ENNReal.toReal_pos_iff]
  exact ⟨bot_lt_iff_ne_bot.mpr D.positive_beta, D.finite_beta.measure_univ_lt_top⟩

theorem kappa_shell (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : SphericalTransport F ζ hζ) (D : Disintegration A R P)
    (Y : ℝ) (hY : AdmissibleCutoff A Y) :
    kappa A R P D = 2 * Y *
      (sphericalMeasure F ζ hζ R P U
        (cuspEnds A Y ∩ {x | Y < D.modulus x ∧ D.modulus x ≤ 2 * Y})).toReal := by
  rw [kappa, D.shell_coefficient Y hY, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by linarith [hY.1])]

end Atlas

theorem finite_level_measure_compatibility
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : SphericalTransport F ζ hζ) (V U : Level F ζ hζ)
    (h : V.toOpenSubgroup.toSubgroup ≤ U.toOpenSubgroup.toSubgroup) :
    Measure.map (P.forget V U h) (sphericalMeasure F ζ hζ R P V) =
      sphericalMeasure F ζ hζ R P U := by
  letI : BorelSpace (X F ζ hζ) := ⟨rfl⟩
  rw [sphericalMeasure, sphericalMeasure,
    Measure.map_map (P.forget_continuous V U h).measurable (P.continuous V).measurable,
    show (P.forget V U h) ∘ P.projection V = P.projection U from
      funext (P.compatible V U h)]

structure LevelCompatibility
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : SphericalTransport F ζ hζ) {V U : Level F ζ hζ}
    (h : V.toOpenSubgroup.toSubgroup ≤ U.toOpenSubgroup.toSubgroup)
    (AV : KPFiniteCuspAtlas.Atlas F ζ hζ hF V)
    (AU : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (DV : Disintegration AV R P) (DU : Disintegration AU R P) where
  cuspForget : CuspIndex AV → CuspIndex AU
  radiusScale : CuspIndex AV → Radius
  angularForget : Omega AV → Omega AU
  measurable_angularForget : Measurable angularForget
  angular_label : ∀ ω, (angularForget ω).1 = cuspForget ω.1
  crossForget : CrossSection AV → CrossSection AU
  measurable_crossForget : Measurable crossForget
  cross_label : ∀ x, (crossForget x).1 = cuspForget x.1
  projection_commutes : ∀ x,
    angularProjection AU (crossForget x) = angularForget (angularProjection AV x)
  induced_angular : Measure.map angularForget
      (DV.beta.withDensity (fun ω => ENNReal.ofReal (radiusScale ω.1).val)) = DU.beta
  induced_probability : Measure.map angularForget
      (probability AV (DV.beta.withDensity
        (fun ω => ENNReal.ofReal (radiusScale ω.1).val))) = probability AU DU.beta
  coefficient : kappa AU R P DU =
    ((DV.beta.withDensity (fun ω => ENNReal.ofReal (radiusScale ω.1).val)) Set.univ).toReal
  common_slot : DV.radial.slot = DU.radial.slot
  chart_commutes : ∀ YV YU (hV : AdmissibleCutoff AV YV) (hU : AdmissibleCutoff AU YU)
      (x : CrossSection AV) (r : Set.Ioi YV)
      (hr : YU < (radiusScale x.1).val * r.val),
    P.forget V U h (DV.chart YV hV (x,r)) =
      DU.chart YU hU (crossForget x, ⟨(radiusScale x.1).val * r.val,hr⟩)
  induced_kernel : ∀ f : CrossSection AU → ℝ≥0∞, Measurable f →
    (∫⁻ ω, ENNReal.ofReal (radiusScale ω.1).val *
      ∫⁻ x, f (crossForget x) ∂DV.unipotent ω ∂DV.beta) =
      ∫⁻ ω, ∫⁻ x, f x ∂DU.unipotent ω ∂DU.beta

structure AllLevels (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : SphericalTransport F ζ hζ) where
  totallyComplex : NumberField.InfinitePlace.nrRealPlaces F = 0
  atlas : ∀ U : Level F ζ hζ, KPFiniteCuspAtlas.Atlas F ζ hζ totallyComplex U
  disintegration : ∀ U, Disintegration (atlas U) R P
  compatible : ∀ V U h, Nonempty
    (LevelCompatibility F ζ hζ R P h (atlas V) (atlas U)
      (disintegration V) (disintegration U))

def fromRawRadial (D : KPMsFixedHaar.RadialData F ζ hζ) :
    RadialData F ζ hζ where
  slot := D.slot
  ell := D.ell
  continuous_ell := D.continuous_ell
  ell_one := D.ell_one
  ell_mul := D.ell_mul
  ell_cube := D.ell_cube
  ell_slots := D.ell_slots
  ell_finite := D.ell_finite
  ell_norm := D.ell_norm
  lift_ratio := D.lift_ratio
  continuous_section := D.continuous_section
  section_one := D.section_one
  section_mul := D.section_mul

 def fromRawDisintegration
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0} {U : Level F ζ hζ}
    (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : SphericalTransport F ζ hζ)
    (D : KPMsFixedHaar.GeometricDisintegration A R (toRawTransport F ζ hζ P)) :
    Disintegration A R P where
  radial := fromRawRadial F ζ hζ D.radial
  beta := D.beta
  finite_beta := D.finite_beta
  positive_beta := D.positive_beta
  probability_mass := D.probability_mass
  unipotent := D.unipotent
  probability_unipotent := D.probability_unipotent
  fiber_support := D.fiber_support
  measurable_kernel := D.measurable_kernel
  fiber_formula := D.fiber_formula
  componentWeight := D.componentWeight
  positive_componentWeight := D.positive_componentWeight
  finite_componentWeight := D.finite_componentWeight
  component_measure := D.component_measure
  induced_beta := D.induced_beta
  section_disintegration := D.section_disintegration
  modulus := D.modulus
  measurable_modulus := D.measurable_modulus
  chart := D.chart
  measurable_chart := D.measurable_chart
  chart_range := D.chart_range
  chart_embedding := D.chart_embedding
  chart_modulus := D.chart_modulus
  chart_formula := D.chart_formula
  cusp_integral := (KPMsFixedHaar.fixed_haar_radial_integration A R
    (toRawTransport F ζ hζ P) D).cusp_integral
  shell_coefficient := (KPMsFixedHaar.fixed_haar_radial_integration A R
    (toRawTransport F ζ hζ P) D).shell_coefficient
  open_positive := (KPMsFixedHaar.fixed_haar_radial_integration A R
    (toRawTransport F ζ hζ P) D).open_positive

 def fromRawCompatibility
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : SphericalTransport F ζ hζ) {V U : Level F ζ hζ}
    (h : V.toOpenSubgroup.toSubgroup ≤ U.toOpenSubgroup.toSubgroup)
    (AV : KPFiniteCuspAtlas.Atlas F ζ hζ hF V)
    (AU : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (DV : KPMsFixedHaar.GeometricDisintegration AV R (toRawTransport F ζ hζ P))
    (DU : KPMsFixedHaar.GeometricDisintegration AU R (toRawTransport F ζ hζ P))
    (C : KPMsFixedHaar.LevelCompatibility F ζ hζ R (toRawTransport F ζ hζ P)
      h AV AU DV DU) :
    LevelCompatibility F ζ hζ R P h AV AU
      (fromRawDisintegration F ζ hζ AV R P DV)
      (fromRawDisintegration F ζ hζ AU R P DU) where
  cuspForget := C.cuspForget
  radiusScale := C.radiusScale
  angular_label := C.angular_label
  cross_label := C.cross_label
  angularForget := C.angularForget
  measurable_angularForget := C.measurable_angularForget
  crossForget := C.crossForget
  measurable_crossForget := C.measurable_crossForget
  projection_commutes := C.projection_commutes
  induced_angular := C.induced_angular
  induced_probability := C.induced_probability
  coefficient := C.coefficient
  common_slot := C.common_slot
  chart_commutes := C.chart_commutes
  induced_kernel := C.induced_kernel

theorem disintegration_at_fixed_haar
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : SphericalTransport F ζ hζ) : Nonempty (AllLevels F ζ hζ R P) := by
  let kernels := fun hF U (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U) =>
    (KPMsFixedHaar.probability_fiber_kernel A).some
  obtain ⟨D, _⟩ := KPMsFixedHaar.coherent_cusp_geometry F ζ hζ R
    (toRawTransport F ζ hζ P) kernels
  refine ⟨{
    totallyComplex := D.totallyComplex
    atlas := D.atlas
    disintegration := fun U => fromRawDisintegration F ζ hζ (D.atlas U) R P
      (D.disintegration U)
    compatible := ?_ }⟩
  intro V U h
  obtain ⟨C⟩ := D.compatible V U h
  exact ⟨fromRawCompatibility F ζ hζ R P h (D.atlas V) (D.atlas U)
    (D.disintegration V) (D.disintegration U) C⟩

end KPMsFixedHaarDisintegration

theorem kp_ms_fixed_haar_disintegration
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (μ : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ)) (hμ : μ.IsHaarMeasure) :
    ∃ R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ,
      R.adelicHaar = μ ∧ R.quotientHaar.IsOpenPosMeasure ∧
      ∃ P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ,
        Nonempty (KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P) := by
  obtain ⟨R, hR, hpos, ⟨P⟩⟩ :=
    KPMsFixedHaarDisintegration.actual_haar_normalization F ζ hζ μ hμ
  exact ⟨R, hR, hpos, P,
    KPMsFixedHaarDisintegration.disintegration_at_fixed_haar F ζ hζ R P⟩

end DedekindZetaZeroFree

end
end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.Cusps.CuspFrames
section






noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open scoped Classical NumberField Topology
namespace DedekindZetaZeroFree.KPMsActualCuspSource
open KPAdelicCoverRestrictedProduct
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
abbrev G := KPGlobalTorusFunctionData.G F ζ hζ
abbrev X := KPSmoothLocalQuotientCharts.X F ζ hζ
abbrev Level := KPGlobalTorusFunctionData.FiniteLevel F ζ hζ
abbrev rationalLift (γ : Matrix.ProjGenLinGroup (Fin 2) F) : G F ζ hζ :=
  KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
    (KPAdelicCoverRestrictedProduct.rationalHom F ζ hζ
      (Classical.choose (Matrix.ProjGenLinGroup.mk_surjective γ)))
theorem projection_compare (g : G F ζ hζ) (w : NumberField.InfinitePlace F) :
    PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ g w =
      Matrix.ProjGenLinGroup.map
        (NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex
          (KPHilbert.infinite_isComplex F ζ hζ w)).toRingHom
        (KPCuspGenuineMonodromy.archProjection F ζ hζ g w) := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (splitScalarSubgroup F ζ hζ) g
  change Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map _ (projection F ζ hζ g)) =
    Matrix.ProjGenLinGroup.map _ (Matrix.ProjGenLinGroup.mk (matrixEval F (Sum.inl w) (projection F ζ hζ g)))
  rw [Matrix.ProjGenLinGroup.map_mk, Matrix.GeneralLinearGroup.map_comp]
  rfl

theorem arch_finite_factorization (g : G F ζ hζ) :
    ∃ (a : KPSmoothActualFlowData.GInfinity F) (c : KPFiniteCuspAtlas.FiniteCover F ζ hζ),
      g = KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a * c.val := by

  let a := PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ g
  let c := (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a)⁻¹ * g
  have h : PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ c = 1 := by
    dsimp only [c]
    rw [map_mul, map_inv]
    change (PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ
      (PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ a))⁻¹ * a = 1
    rw [PGLComplex.AdelicSlicesRaw.archProjection_archimedeanInsertion, inv_mul_cancel]
  have hc : c ∈ KPFiniteCuspAtlas.FiniteCover F ζ hζ := by
    change KPCuspGenuineMonodromy.archProjection F ζ hζ c = 1
    funext w
    have hw := congrFun h w
    rw [projection_compare] at hw
    let eqv := NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (KPHilbert.infinite_isComplex F ζ hζ w)
    have hh := congrArg (Matrix.ProjGenLinGroup.map eqv.symm.toRingHom) hw
    dsimp only [eqv] at hh
    simpa only [← MonoidHom.comp_apply, ← Matrix.ProjGenLinGroup.map_comp,
      RingEquiv.symm_toRingHom_comp_toRingHom, Matrix.ProjGenLinGroup.map_id,
      MonoidHom.id_apply, map_one, Pi.one_apply] using hh
  refine ⟨a, ⟨c, hc⟩, ?_⟩
  change g = KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a *
    ((KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a)⁻¹ * g)
  rw [mul_inv_cancel_left]

def archRational (σ : KPCuspArithmetic.PGL2 F) : KPSmoothActualFlowData.GInfinity F :=
  fun v => Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map v.embedding σ.out)

theorem rationalLift_mk (m : Matrix.GeneralLinearGroup (Fin 2) F) :
    rationalLift F ζ hζ (Matrix.ProjGenLinGroup.mk m) =
      scalarQuotient F ζ hζ (rationalHom F ζ hζ m) := by
  let n := Classical.choose (Matrix.ProjGenLinGroup.mk_surjective (Matrix.ProjGenLinGroup.mk m))
  have hn : Matrix.ProjGenLinGroup.mk n = Matrix.ProjGenLinGroup.mk m :=
    Classical.choose_spec (Matrix.ProjGenLinGroup.mk_surjective (Matrix.ProjGenLinGroup.mk m))
  obtain ⟨z, hz⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp hn
  let φ := (scalarQuotient F ζ hζ).comp (rationalHom F ζ hζ)
  have hscalar : φ (Matrix.GeneralLinearGroup.scalar (Fin 2) z) = 1 :=
    KPRationalAdelicSplitting.rationalScalars_le_ker F ζ hζ ⟨z, rfl⟩
  change φ n = φ m
  rw [← hz, map_mul, hscalar, mul_one]

theorem rationalLift_archProjection (σ : KPCuspArithmetic.PGL2 F) :
    PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ (rationalLift F ζ hζ σ) = archRational F σ := by
  have hs : σ = Matrix.ProjGenLinGroup.mk σ.out := (Quotient.out_eq σ).symm
  rw [hs, rationalLift_mk]
  funext w
  change Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map _
    (projection F ζ hζ (rationalSection F ζ hζ σ.out))) = _
  rw [projection_rationalSection]
  have hmap : (NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (KPHilbert.infinite_isComplex F ζ hζ w)).toRingHom.comp
      ((adeleEval F (Sum.inl w)).comp (algebraMap F (Adeles F))) = w.embedding := by
    ext x
    change NumberField.InfinitePlace.Completion.extensionEmbedding w
      (algebraMap F (NumberField.InfiniteAdeleRing F) x w) = _
    rw [NumberField.InfiniteAdeleRing.algebraMap_apply]
    simp
  change Matrix.ProjGenLinGroup.mk
    (Matrix.GeneralLinearGroup.map _ (Matrix.GeneralLinearGroup.map _ σ.out)) = _
  simp only [← MonoidHom.comp_apply, ← Matrix.GeneralLinearGroup.map_comp]
  rw [RingHom.comp_assoc, hmap]
  unfold archRational
  simp only [MonoidHom.comp_apply]
  rw [← Matrix.ProjGenLinGroup.map_mk, ← Matrix.ProjGenLinGroup.map_mk]
  exact congrArg (Matrix.ProjGenLinGroup.map w.embedding)
    (Quotient.out_eq (Matrix.ProjGenLinGroup.mk σ.out)).symm

theorem finiteProjection_local_infinite (v : NumberField.InfinitePlace F)
    (g : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inl v)) :
    KPCuspGenuineMonodromy.finiteProjection F ζ hζ
      (scalarQuotient F ζ hζ (localInjection F ζ hζ (Sum.inl v) g)) = 1 := by
  change Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map (RingHom.snd _ _)
    (restrictedProjection F ζ hζ (localToRestricted F ζ hζ (Sum.inl v) g))) = 1
  have he : Matrix.GeneralLinearGroup.map (RingHom.snd _ _)
      (restrictedProjection F ζ hζ (localToRestricted F ζ hζ (Sum.inl v) g)) = 1 := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    apply Subtype.ext
    funext q
    have h := restrictedProjection_eval F ζ hζ (localToRestricted F ζ hζ (Sum.inl v) g) (Sum.inr q)
    have hn : localToRestricted F ζ hζ (Sum.inl v) g (Sum.inr q) = 1 := by
      exact RestrictedProduct.mulSingle_eq_of_ne' _ _ (by simp)
    rw [hn, map_one] at h
    convert congrArg (fun m => m i j) h using 1
    · rfl
    · by_cases hij : i = j <;> subst_vars <;> simp [*] <;> rfl
  rw [he, map_one]

theorem finiteProjection_insertion (a : KPSmoothActualFlowData.GInfinity F) :
    KPCuspGenuineMonodromy.finiteProjection F ζ hζ
      (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a) = 1 := by
  unfold KPSmoothActualFlowData.archimedeanInsertion
  rw [map_list_prod]
  simp only [List.map_map, Function.comp_def, finiteProjection_local_infinite]
  simp

theorem finiteProjection_rationalLift (σ : KPCuspArithmetic.PGL2 F) :
    KPCuspGenuineMonodromy.finiteProjection F ζ hζ
      (rationalLift F ζ hζ σ) = KPFiniteComponents.diagonal F σ := by
  obtain ⟨m, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective σ
  rw [rationalLift_mk]
  change Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map (RingHom.snd _ _)
    (projection F ζ hζ (rationalHom F ζ hζ m))) = _
  exact congrArg (fun k => Matrix.ProjGenLinGroup.mk
    (Matrix.GeneralLinearGroup.map (RingHom.snd _ _) k))
      (projection_rationalSection F ζ hζ m)

theorem rationalLift_finite_factor (γ : KPCuspArithmetic.PGL2 F) :
    ∃ ε : rootsOfUnity 3 F,
      rationalLift F ζ hζ γ = KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (archRational F γ) *
        ((KPCuspGenuineMonodromy.central F ζ hζ ε *
          KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ γ) : KPFiniteCuspAtlas.FiniteCover F ζ hζ) := by
  obtain ⟨a, s, hs⟩ := arch_finite_factorization F ζ hζ (rationalLift F ζ hζ γ)
  have ha : a = archRational F γ := by
    have h := congrArg (PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ) hs
    have hf : PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ s.val = 1 := by
      funext w
      rw [projection_compare]
      have hh := MonoidHom.mem_ker.mp s.property
      rw [hh]
      exact map_one _
    rw [map_mul, hf, mul_one, rationalLift_archProjection] at h
    change archRational F γ = PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ
      (PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ a) at h
    rw [PGLComplex.AdelicSlicesRaw.archProjection_archimedeanInsertion] at h
    exact h.symm
  subst a
  have hp := congrArg (KPCuspGenuineMonodromy.finiteProjection F ζ hζ) hs
  simp only [finiteProjection_rationalLift, map_mul, finiteProjection_insertion, one_mul] at hp
  have hf : KPCuspGenuineMonodromy.finiteBase F ζ hζ s =
      KPCuspGenuineMonodromy.finiteBase F ζ hζ (KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ γ) := by
    rw [← MonoidHom.comp_apply, (KPCuspGenuineMonodromy.finite_cover_exact F ζ hζ).2.2.2.1]
    exact hp.symm
  have hm : s * (KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ γ)⁻¹ ∈
      (KPCuspGenuineMonodromy.central F ζ hζ).range := by
    rw [(KPCuspGenuineMonodromy.finite_cover_exact F ζ hζ).2.1, MonoidHom.mem_ker,
      map_mul, map_inv, hf, mul_inv_cancel]
  obtain ⟨ε, hε⟩ := hm
  refine ⟨ε, ?_⟩
  have he : s = KPCuspGenuineMonodromy.central F ζ hζ ε *
      KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ γ := by
    rw [hε]
    group
  exact hs.trans (congrArg (fun c : KPFiniteCuspAtlas.FiniteCover F ζ hζ =>
    KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (archRational F γ) * c.val) he)

theorem insertion_commutes (a : KPSmoothActualFlowData.GInfinity F)
    (c : KPFiniteCuspAtlas.FiniteCover F ζ hζ) :
    Commute (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a) c.val := by
  obtain ⟨e, he, _, _, hker, _, _⟩ := PGLComplex.AdelicSlicesRaw.actualArchFiniteSplitting F ζ hζ
  have hc : c.val ∈ PGLComplex.AdelicSlicesRaw.finiteSubgroup F ζ hζ := by
    rw [← hker, MonoidHom.mem_ker]
    funext w
    rw [projection_compare]
    have h := MonoidHom.mem_ker.mp c.property
    rw [h]
    exact map_one _
  exact RepresentationTheory.ArchFiniteSplitting.insertion_commutes_finite F ζ hζ a ⟨c.val, hc⟩

theorem central_comm (ε : rootsOfUnity 3 F) (c : KPFiniteCuspAtlas.FiniteCover F ζ hζ) :
    KPCuspGenuineMonodromy.central F ζ hζ ε * c = c * KPCuspGenuineMonodromy.central F ζ hζ ε := by
  apply Subtype.ext
  exact (Subgroup.mem_center_iff.mp
    (pglCentralInjection_central F ζ hζ ⟨ε, rfl⟩) c).symm

theorem projective_action_mk (g : Matrix.GeneralLinearGroup (Fin 2) ℂ) (q : KPArch.H3) :
    KPArch.action (Matrix.ProjGenLinGroup.mk g).out q = KPArch.action g q := by
  have he : Matrix.ProjGenLinGroup.mk (Matrix.ProjGenLinGroup.mk g).out =
      Matrix.ProjGenLinGroup.mk g := Quotient.out_eq _
  obtain ⟨u, hu⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp he
  calc
    _ = KPArch.action ((Matrix.ProjGenLinGroup.mk g).out *
        Matrix.GeneralLinearGroup.scalar (Fin 2) u) q := by
      rw [(KPArch.action_laws _ _ _).2, KPArch.scalar_action]
    _ = KPArch.action g q := congrArg (fun k => KPArch.action k q) hu

theorem archBasepoint_rational_mul (γ : KPCuspArithmetic.PGL2 F)
    (a : KPSmoothActualFlowData.GInfinity F) :
    KPMsFixedHaarDisintegration.archBasepoint F (archRational F γ * a) =
      KPCuspSiegel.action F γ (KPMsFixedHaarDisintegration.archBasepoint F a) := by
  have he : γ = Matrix.ProjGenLinGroup.mk γ.out := (Quotient.out_eq γ).symm
  conv_rhs => rw [he, KPCuspSiegel.action_mk]
  funext i
  change KPArch.action ((archRational F γ * a) (KPCusp.complexPlace F i)).out (0,0) = _
  have hm : ∀ g h : Matrix.ProjGenLinGroup (Fin 2) ℂ,
      KPArch.action (g * h).out (0,0) = KPArch.action g.out (KPArch.action h.out (0,0)) := by
    intro g h
    have he : g * h = Matrix.ProjGenLinGroup.mk (g.out * h.out) := by
      rw [map_mul]
      exact congrArg₂ (· * ·) (Quotient.out_eq g).symm (Quotient.out_eq h).symm
    rw [he, projective_action_mk, (KPArch.action_laws _ _ _).2]
  change KPArch.action (archRational F γ (KPCusp.complexPlace F i) *
    a (KPCusp.complexPlace F i)).out (0,0) = _
  rw [hm]
  exact congrArg (fun k => k (KPArch.action (a (KPCusp.complexPlace F i)).out (0,0)))
    (funext (fun q => projective_action_mk _ q))

variable {F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}
variable (J : KPMsFixedHaarDisintegration.Level F ζ hζ)
variable {U : Level F ζ hζ}

abbrev Atlas := H.atlas J
abbrev Cusp := KPMsFixedHaarDisintegration.CuspIndex (Atlas (H := H) J)

def cuspEnd (j : Cusp (H := H) J) (Y : ℝ) : Set (X F ζ hζ) :=
  (P.projection J) ⁻¹'
    (KPFiniteCuspAtlas.componentMap F ζ hζ J
      ((Atlas (H := H) J).representative j.1) ''
      KPFiniteCuspAtlas.endSet F
        (KPCuspGenuineMonodromy.Component F ζ hζ J
          ((Atlas (H := H) J).representative j.1))
        (((Atlas (H := H) J).cuspAtlas j.1).representative j.2)
        (KPMsFixedHaarDisintegration.logHeight (F := F) Y))

def AdmissibleFrame (j : Cusp (H := H) J) (Y : ℝ)
    (x : X F ζ hζ) (g : G F ζ hζ) : Prop :=
  KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g = x ∧
    ∃ (a : KPSmoothActualFlowData.GInfinity F) (p : KPCuspCharts.Cross F)
      (t : ℝ) (ε : rootsOfUnity 3 F)
      (u : KPGlobalTorusFunctionData.globalLevel F ζ hζ U),
      KPMsFixedHaarDisintegration.logHeight (F := F) Y < t ∧
      KPMsFixedHaarDisintegration.archBasepoint F a =
        KPCuspSiegel.action F
          (((Atlas (H := H) J).cuspAtlas j.1).representative j.2)
          (KPCuspCharts.toArch F (p,t)) ∧
      g = KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a *
        ((Atlas (H := H) J).representative j.1).val *
        KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε * u.val

theorem spherical_cusp_representative (j : Cusp (H := H) J) (Y : ℝ)
    (x : X F ζ hζ) (hx : x ∈ cuspEnd J j Y) :
    ∃ (p : KPCuspCharts.Cross F) (t : ℝ),
      KPMsFixedHaarDisintegration.logHeight (F := F) Y < t ∧
      P.projection J x = Quotient.mk _
        (KPCuspSiegel.action F
          (((Atlas (H := H) J).cuspAtlas j.1).representative j.2)
          (KPCuspCharts.toArch F (p,t)),
          (Atlas (H := H) J).representative j.1) := by
  obtain ⟨z, hz, he⟩ := hx
  obtain ⟨q, hq, rfl⟩ := hz
  obtain ⟨v, hv, rfl⟩ := hq
  let hd := KPCuspCharts.positive_dimension F H.totallyComplex
  let c := (KPCuspCharts.toArchHomeomorph F hd).symm v
  have hc : KPCuspCharts.toArch F c = v :=
    (KPCuspCharts.toArchHomeomorph F hd).apply_symm_apply v
  refine ⟨c.1, c.2, ?_, ?_⟩
  · change KPMsFixedHaarDisintegration.logHeight (F := F) Y <
      KPCuspLogShape.meanHeight _ v at hv
    rw [← hc, KPCuspCharts.toArch_meanHeight F hd] at hv
    exact hv
  · rw [← he, ← hc]
    rfl

theorem cusp_lift_exists
    (hlevel : KPGlobalTorusFunctionData.globalLevel F ζ hζ U =
      J.toOpenSubgroup.toSubgroup.map (KPFiniteCuspAtlas.FiniteCover F ζ hζ).subtype)
    (j : Cusp (H := H) J) (Y : ℝ)
    (x : X F ζ hζ) (hx : x ∈ cuspEnd J j Y) :
    ∃ g : G F ζ hζ,
      KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g = x ∧
      AdmissibleFrame (U := U) J j Y x g := by
  obtain ⟨p, t, ht, hx'⟩ := spherical_cusp_representative J j Y x hx
  obtain ⟨a, c, hc⟩ := arch_finite_factorization F ζ hζ (Quotient.out x)
  have hqx : KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
      (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a * c.val) = x := by
    rw [← hc]
    exact Quotient.out_eq x
  have he := (P.formula J a c).symm.trans
    ((congrArg (P.projection J) hqx).trans hx')
  obtain ⟨γ, ε, u, ha, hf⟩ := Quotient.exact he
  change (Atlas (H := H) J).representative j.1 =
    KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ γ *
      KPCuspGenuineMonodromy.central F ζ hζ ε * c * u.val at hf
  obtain ⟨η, hγ⟩ := rationalLift_finite_factor F ζ hζ γ
  let a' := archRational F γ * a
  let ε' := η * ε⁻¹
  let u' : KPGlobalTorusFunctionData.globalLevel F ζ hζ U :=
    ⟨((u⁻¹).val : KPFiniteCuspAtlas.FiniteCover F ζ hζ).val, by
      rw [hlevel]
      exact ⟨(u⁻¹).val, (u⁻¹).property, rfl⟩⟩
  let g' := rationalLift F ζ hζ γ * Quotient.out x
  have hgx : KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g' = x := by
    change Quotient.mk (QuotientGroup.rightRel
      (KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ)) _ = _
    rw [← Quotient.out_eq x]
    apply Quotient.sound
    have hrat : rationalLift F ζ hζ γ ∈ KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ := by
      let m := Classical.choose (Matrix.ProjGenLinGroup.mk_surjective γ)
      exact ⟨KPRationalAdelicSplitting.rationalPGLQuotient F m,
        KPRationalAdelicSplitting.rationalPGLHom_mk F ζ hζ m⟩
    exact ⟨⟨rationalLift F ζ hζ γ, hrat⟩, rfl⟩
  refine ⟨g', hgx, hgx, a', p, t, ε', u', ht, ?_, ?_⟩
  · rw [archBasepoint_rational_mul]
    exact ha.symm
  · change rationalLift F ζ hζ γ * Quotient.out x = _
    rw [hc, hγ]
    have hm := (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.1
    change _ = KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (archRational F γ * a) * _ * _ * _
    rw [hm]
    rw [mul_assoc, ← mul_assoc
      ((KPCuspGenuineMonodromy.central F ζ hζ η * KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ γ) :
        KPFiniteCuspAtlas.FiniteCover F ζ hζ).val,
      (insertion_commutes F ζ hζ a _).symm.eq]
    have hfin : KPCuspGenuineMonodromy.central F ζ hζ η *
        KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ γ * c =
        (Atlas (H := H) J).representative j.1 *
          KPCuspGenuineMonodromy.central F ζ hζ ε' * (u⁻¹).val := by
      calc
        _ = KPCuspGenuineMonodromy.central F ζ hζ η *
          KPCuspGenuineMonodromy.central F ζ hζ ε⁻¹ *
          (Atlas (H := H) J).representative j.1 * (u⁻¹).val := by
            rw [hf, map_inv]
            rw [← central_comm F ζ hζ ε (KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ γ)]
            change _ = _ * _ * _ * (u.val)⁻¹
            group
        _ = _ := by
          rw [← map_mul, central_comm]
    have hfin' := congrArg Subtype.val hfin
    dsimp only [a', ε', u'] at *
    simp only [Subgroup.coe_mul] at hfin'
    change _ = _ at hfin'
    simpa only [mul_assoc, Subgroup.coe_mul, KPCuspGenuineMonodromy.central,
      MonoidHom.codRestrict_apply, KPSmoothLocalQuotientCharts.centreMap] using congrArg
      (fun k : G F ζ hζ => KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (archRational F γ) *
        KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a * k) hfin'
end DedekindZetaZeroFree.KPMsActualCuspSource

end

end

-- Begin source: DedekindZetaZeroFree.Geometry.SymmetricSpaces.ArchimedeanSphericalQuotients
section






noncomputable section
open scoped Classical NumberField Matrix ContDiff Matrix.Norms.Operator Pointwise
open NumberField Topology

namespace DedekindZetaZeroFree.KPContSectorArchSphericalFibers

variable (F : Type) [Field F] [NumberField F]

def origin : KPFiniteCuspAtlas.SymmetricSpace F := fun _ => (0, 0)

def complexPlaceHom : KPSmoothActualFlowData.GInfinity F →*
    KPArithmeticAction.ProjectiveGroup (KPCuspLogShape.dimension F) where
  toFun g := fun i => g (KPCusp.complexPlace F i)
  map_one' := rfl
  map_mul' _ _ := rfl

def KInfinity : Subgroup (KPSmoothActualFlowData.GInfinity F) :=
  (MulAction.stabilizer
    (KPArithmeticAction.ProjectiveGroup (KPCuspLogShape.dimension F))
    (origin F)).comap (complexPlaceHom F)

private lemma archBasepoint_eq_smul (g : KPSmoothActualFlowData.GInfinity F) :
    KPMsFixedHaarDisintegration.archBasepoint F g = complexPlaceHom F g • origin F := by
  funext i
  show KPArch.action (g (KPCusp.complexPlace F i)).out (0, 0) =
    (g (KPCusp.complexPlace F i)) • ((0, 0) : KPArch.H3)
  conv_rhs => rw [← Quotient.out_eq (g (KPCusp.complexPlace F i))]
  change KPArch.action (Quotient.out (g (KPCusp.complexPlace F i))) (0, 0) =
    Matrix.ProjGenLinGroup.mk (Quotient.out (g (KPCusp.complexPlace F i))) •
      ((0, 0) : KPArch.H3)
  rw [Matrix.ProjGenLinGroup.mk_smul KPArch.scalar_action]
  rfl

theorem mem_KInfinity_iff (g : KPSmoothActualFlowData.GInfinity F) :
    g ∈ KInfinity F ↔
      KPMsFixedHaarDisintegration.archBasepoint F g = origin F := by
  rw [KInfinity, Subgroup.mem_comap, MulAction.mem_stabilizer_iff,
    archBasepoint_eq_smul F g]

def infinitePlaceEquiv (ζ : F) (hζ : IsPrimitiveRoot ζ 12) :
    InfinitePlace F ≃ Fin (InfinitePlace.nrComplexPlaces F) where
  toFun w := Fintype.equivFin {v : InfinitePlace F // v.IsComplex}
    ⟨w, KPHilbert.infinite_isComplex F ζ hζ w⟩
  invFun := KPCusp.complexPlace F
  left_inv w := congrArg Subtype.val
    ((Fintype.equivFin {v : InfinitePlace F // v.IsComplex}).symm_apply_apply
      ⟨w, KPHilbert.infinite_isComplex F ζ hζ w⟩)
  right_inv i := by
    change Fintype.equivFin {v : InfinitePlace F // v.IsComplex}
      ⟨KPCusp.complexPlace F i, _⟩ = i
    unfold KPCusp.complexPlace
    convert (Fintype.equivFin {v : InfinitePlace F // v.IsComplex}).apply_symm_apply i

private lemma infinitePlaceEquiv_complexPlace (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (i : Fin (InfinitePlace.nrComplexPlaces F)) :
    infinitePlaceEquiv F ζ hζ (KPCusp.complexPlace F i) = i :=
  (infinitePlaceEquiv F ζ hζ).right_inv i

private lemma complexPlace_infinitePlaceEquiv (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (w : InfinitePlace F) :
    KPCusp.complexPlace F (infinitePlaceEquiv F ζ hζ w) = w :=
  (infinitePlaceEquiv F ζ hζ).left_inv w

private lemma product_origin_stabilizer_compact :
    IsCompact (MulAction.stabilizer
      (KPArithmeticAction.ProjectiveGroup (KPCuspLogShape.dimension F))
      (origin F) : Set (KPArithmeticAction.ProjectiveGroup (KPCuspLogShape.dimension F))) := by
  change IsCompact (MulAction.stabilizer
      (KPArithmeticAction.ProjectiveGroup (KPCuspLogShape.dimension F))
      (fun _ : Fin (KPCuspLogShape.dimension F) => ((0, 0) : KPArch.H3)) :
        Set (KPArithmeticAction.ProjectiveGroup (KPCuspLogShape.dimension F)))
  exact KPArithmeticAction.product_origin_stabilizer_compact (KPCuspLogShape.dimension F)

private lemma mem_product_origin_stabilizer_iff
    (h : KPArithmeticAction.ProjectiveGroup (KPCuspLogShape.dimension F)) :
    h ∈ MulAction.stabilizer
        (KPArithmeticAction.ProjectiveGroup (KPCuspLogShape.dimension F)) (origin F) ↔
      ∀ i, h i ∈ MulAction.stabilizer (Matrix.ProjGenLinGroup (Fin 2) ℂ)
        ((0, 0) : KPArch.H3) := by
  rw [MulAction.mem_stabilizer_iff]
  constructor
  · intro hh i
    rw [MulAction.mem_stabilizer_iff]
    have := congrFun hh i
    show h i • ((0, 0) : KPArch.H3) = (0, 0)
    exact this
  · intro hh
    funext i
    show h i • ((0, 0) : KPArch.H3) = (0, 0)
    exact MulAction.mem_stabilizer_iff.mp (hh i)

 lemma mem_KInfinity_iff_stab (g : KPSmoothActualFlowData.GInfinity F) :
    g ∈ KInfinity F ↔ ∀ i, g (KPCusp.complexPlace F i) ∈
      MulAction.stabilizer (Matrix.ProjGenLinGroup (Fin 2) ℂ) ((0, 0) : KPArch.H3) := by
  rw [mem_KInfinity_iff, archBasepoint_eq_smul]
  constructor
  · intro h i
    rw [MulAction.mem_stabilizer_iff]
    exact congrFun h i
  · intro h
    funext i
    exact MulAction.mem_stabilizer_iff.mp (h i)

theorem KInfinity_compact (ζ : F) (hζ : IsPrimitiveRoot ζ 12) :
    IsCompact (KInfinity F : Set (KPSmoothActualFlowData.GInfinity F)) := by
  have hcont : Continuous (fun h : KPArithmeticAction.ProjectiveGroup
      (KPCuspLogShape.dimension F) => fun w : InfinitePlace F =>
        h (infinitePlaceEquiv F ζ hζ w)) :=
    continuous_pi fun w => continuous_apply _
  have himage : (KInfinity F : Set (KPSmoothActualFlowData.GInfinity F)) =
      (fun h : KPArithmeticAction.ProjectiveGroup (KPCuspLogShape.dimension F) =>
        fun w : InfinitePlace F => h (infinitePlaceEquiv F ζ hζ w)) ''
      (MulAction.stabilizer
        (KPArithmeticAction.ProjectiveGroup (KPCuspLogShape.dimension F))
        (origin F) : Set (KPArithmeticAction.ProjectiveGroup
          (KPCuspLogShape.dimension F))) := by
    ext g
    constructor
    · intro hg
      rw [SetLike.mem_coe] at hg
      refine ⟨fun i => g (KPCusp.complexPlace F i), ?_, ?_⟩
      · rw [SetLike.mem_coe, mem_product_origin_stabilizer_iff]
        intro i
        exact (mem_KInfinity_iff_stab F g).mp hg i
      · funext w
        show g (KPCusp.complexPlace F (infinitePlaceEquiv F ζ hζ w)) = g w
        rw [complexPlace_infinitePlaceEquiv F ζ hζ w]
    · rintro ⟨h, hh, rfl⟩
      rw [SetLike.mem_coe, mem_KInfinity_iff_stab]
      intro i
      have hh' := (mem_product_origin_stabilizer_iff F h).mp hh
      change h (infinitePlaceEquiv F ζ hζ (KPCusp.complexPlace F i)) ∈
        MulAction.stabilizer (Matrix.ProjGenLinGroup (Fin 2) ℂ) ((0, 0) : KPArch.H3)
      rw [infinitePlaceEquiv_complexPlace F ζ hζ i]
      exact hh' i
  rw [himage]
  exact (product_origin_stabilizer_compact F).image hcont

theorem archBasepoint_continuous :
    Continuous (KPMsFixedHaarDisintegration.archBasepoint F) := by
  rw [show KPMsFixedHaarDisintegration.archBasepoint F =
      (fun g => complexPlaceHom F g • origin F) from funext (archBasepoint_eq_smul F)]
  change Continuous (fun g : KPSmoothActualFlowData.GInfinity F =>
    fun i => g (KPCusp.complexPlace F i) • ((0,0) : KPArch.H3))
  refine continuous_pi fun i => ?_
  have hpair : Continuous (fun g : KPSmoothActualFlowData.GInfinity F =>
      (g (KPCusp.complexPlace F i), ((0,0) : KPArch.H3))) :=
    (continuous_apply (KPCusp.complexPlace F i)).prodMk continuous_const
  simpa only [Function.comp_def] using
    KPArithmeticAction.hyperbolicContinuousSMul.continuous_smul.comp hpair

theorem archBasepoint_eq_iff (a b : KPSmoothActualFlowData.GInfinity F) :
    KPMsFixedHaarDisintegration.archBasepoint F a =
        KPMsFixedHaarDisintegration.archBasepoint F b ↔
      ∃ k : KInfinity F, b = a * (k : KPSmoothActualFlowData.GInfinity F) := by
  rw [archBasepoint_eq_smul F a, archBasepoint_eq_smul F b]
  constructor
  · intro h
    refine ⟨⟨a⁻¹ * b, ?_⟩, by simp⟩
    rw [mem_KInfinity_iff, archBasepoint_eq_smul]
    show (complexPlaceHom F (a⁻¹ * b)) • origin F = origin F
    rw [map_mul, map_inv, mul_smul, ← h, inv_smul_smul]
  · rintro ⟨k, rfl⟩
    have hk : complexPlaceHom F (k : KPSmoothActualFlowData.GInfinity F) • origin F =
        origin F := by
      rw [← archBasepoint_eq_smul F (k : KPSmoothActualFlowData.GInfinity F)]
      exact (mem_KInfinity_iff F (k : KPSmoothActualFlowData.GInfinity F)).mp k.2
    rw [map_mul, mul_smul, hk]

def sectionGL (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (x : KPFiniteCuspAtlas.SymmetricSpace F) :
    InfinitePlace F → GL (Fin 2) ℂ := fun w =>
  KPArithmeticAction.hyperbolicGLSection (x (infinitePlaceEquiv F ζ hζ w))

def sectionMatrix (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (x : KPFiniteCuspAtlas.SymmetricSpace F) :
    InfinitePlace F → Matrix (Fin 2) (Fin 2) ℂ := fun w =>
  (sectionGL F ζ hζ x w : Matrix (Fin 2) (Fin 2) ℂ)

theorem sectionMatrix_formula (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (x : KPFiniteCuspAtlas.SymmetricSpace F) (w : InfinitePlace F) :
    sectionMatrix F ζ hζ x w =
      !![(Real.exp (x (infinitePlaceEquiv F ζ hζ w)).2 : ℂ),
          (x (infinitePlaceEquiv F ζ hζ w)).1; 0, 1] := by
  simp only [sectionMatrix, sectionGL, KPArithmeticAction.hyperbolicGLSection,
    KPArch.height]
  rfl

def iwasawaSection (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (x : KPFiniteCuspAtlas.SymmetricSpace F) :
    KPSmoothActualFlowData.GInfinity F := fun w =>
  Matrix.ProjGenLinGroup.mk (sectionGL F ζ hζ x w)

theorem archBasepoint_iwasawaSection (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (x : KPFiniteCuspAtlas.SymmetricSpace F) :
    KPMsFixedHaarDisintegration.archBasepoint F (iwasawaSection F ζ hζ x) = x := by
  funext i
  rw [archBasepoint_eq_smul]
  show (complexPlaceHom F (iwasawaSection F ζ hζ x)) i • (origin F i) = x i
  show Matrix.ProjGenLinGroup.mk
      (sectionGL F ζ hζ x (KPCusp.complexPlace F i)) • ((0, 0) : KPArch.H3) = x i
  rw [Matrix.ProjGenLinGroup.mk_smul KPArch.scalar_action]
  show KPArch.action (KPArithmeticAction.hyperbolicGLSection
    (x (infinitePlaceEquiv F ζ hζ (KPCusp.complexPlace F i)))) (0, 0) = x i
  rw [KPArithmeticAction.hyperbolicGLSection_action,
    infinitePlaceEquiv_complexPlace F ζ hζ i]

theorem section_continuous (ζ : F) (hζ : IsPrimitiveRoot ζ 12) :
    Continuous (iwasawaSection F ζ hζ) := by
  apply continuous_pi
  intro w
  refine QuotientGroup.continuous_mk.comp ?_
  exact KPArithmeticAction.hyperbolicGLSection_continuous.comp (continuous_apply _)

end DedekindZetaZeroFree.KPContSectorArchSphericalFibers

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.Cusps.SphericalCoreCompactness
section






noncomputable section
open scoped Classical NumberField Topology

namespace DedekindZetaZeroFree.KPGlobalResidualKernel.RawStageL2.TruncatedEstimate.CompactCore.ArchimedeanGeometry

variable {F : Type} [Field F] [NumberField F]
variable {ζ : F} {hζ : IsPrimitiveRoot ζ 12}

theorem spherical_core_isCompact
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
    (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (Y : ℝ) (hY : KPMsFixedHaarDisintegration.AdmissibleCutoff A Y) :
    IsCompact (KPMsFixedHaarDisintegration.cuspEnds A Y)ᶜ := by

  have hcomp : ∀ i : Fin A.componentCount,
      IsCompact ((Set.univ : Set (KPCuspSiegel.OrbitQuotient F
          (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative i)))) \
        (⋃ a : Fin (A.cuspAtlas i).cuspCount,
          KPFiniteCuspAtlas.endSet F
            (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative i))
            ((A.cuspAtlas i).representative a)
            (KPMsFixedHaarDisintegration.logHeight (F := F) Y))) := by
    intro i
    obtain ⟨hc, ho⟩ :=
      KPCuspMonodromy.projected_finite_level_compact_open F ζ hζ U
    obtain ⟨n, q, σ, _hn, _hσ, _hcover, hcov⟩ :=
      KPFiniteAdelicCuspEnds.finite_adelic_cusp_cover_with_compact_complement F hF
        (U.toOpenSubgroup.toSubgroup.map (KPCuspGenuineMonodromy.finiteBase F ζ hζ))
        hc ho (KPCuspGenuineMonodromy.finiteBase F ζ hζ (A.representative i))
    simpa only [KPFiniteCuspAtlas.endSet] using
      KPFiniteAdelicCuspEnds.compact_complement_of_cusp_representatives F
        (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative i))
        σ (A.cuspAtlas i).cusp (A.cuspAtlas i).representative
        (A.cuspAtlas i).representative_formula (A.cuspAtlas i).exhaustive hcov
        (KPMsFixedHaarDisintegration.logHeight (F := F) Y)

  have hglue := KPFiniteAdelicCuspEnds.compact_core_of_finite_components
    A.components (fun i => KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative i))
    (fun i y => A.components_formula i y)
    (fun i => Fin (A.cuspAtlas i).cuspCount)
    (fun i a => KPFiniteCuspAtlas.endSet F
      (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative i))
      ((A.cuspAtlas i).representative a)
      (KPMsFixedHaarDisintegration.logHeight (F := F) Y))
    hcomp

  have hset : (KPMsFixedHaarDisintegration.cuspEnds A Y)ᶜ =
      (Set.univ : Set (KPMsFixedHaarDisintegration.Spherical F ζ hζ U)) \
        (⋃ i : Fin A.componentCount, ⋃ a : Fin (A.cuspAtlas i).cuspCount,
          KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative i) ''
            KPFiniteCuspAtlas.endSet F
              (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative i))
              ((A.cuspAtlas i).representative a)
              (KPMsFixedHaarDisintegration.logHeight (F := F) Y)) := by
    rw [KPMsFixedHaarDisintegration.cuspEnds, Set.compl_eq_univ_sdiff]
    congr 1
    rw [Set.iUnion_sigma]
  rw [hset]
  exact hglue

end DedekindZetaZeroFree.KPGlobalResidualKernel.RawStageL2.TruncatedEstimate.CompactCore.ArchimedeanGeometry

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.Cusps.HighHoroballOverlap
section






noncomputable section
open scoped NumberField
open MeasureTheory
open DedekindZetaZeroFree
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1000000
namespace DedekindZetaZeroFree.KPMsResidualTailRestoration.SharpConstantTerm
variable (F : Type) [Field F] [NumberField F]
local instance : MulAction (KPCuspArithmetic.PGL2 F) (KPArch.Space (KPCuspLogShape.dimension F)) := KPCuspSiegel.instMulActionPGL2SpaceDimension F

theorem arithmetic_dense_free (Γ : Subgroup (KPCuspArithmetic.PGL2 F)) [Countable Γ]
    (s : Set (KPArch.Space (KPCuspLogShape.dimension F)))
    (hs : IsFundamentalDomain Γ s (KPArch.hyperbolicVolume (KPCuspLogShape.dimension F))) :
    Dense {x : KPArch.Space (KPCuspLogShape.dimension F) | ∀ g : Γ, g • x = x → g = 1} := by
  letI : MeasurableConstSMul Γ (KPArch.Space (KPCuspLogShape.dimension F)) :=
    ⟨fun γ => (KPFiniteAdelicCuspEnds.arch_smul_measurePreserving F γ.val).measurable⟩
  letI : SMulInvariantMeasure Γ (KPArch.Space (KPCuspLogShape.dimension F))
      (KPArch.hyperbolicVolume (KPCuspLogShape.dimension F)) := by
    constructor
    intro γ t ht
    exact (KPFiniteAdelicCuspEnds.arch_smul_measurePreserving F γ.val).measure_preimage ht.nullMeasurableSet
  have hden : Continuous (fun x : KPArch.Space (KPCuspLogShape.dimension F) =>
      ENNReal.ofReal (KPArch.volumeDensity _ x)) := by
    apply ENNReal.continuous_ofReal.comp
    unfold KPArch.volumeDensity KPArch.height
    apply continuous_finsetProd
    intro i hi
    apply Continuous.pow
    apply Continuous.inv₀ _ (fun x => Real.exp_ne_zero _)
    exact Real.continuous_exp.comp (continuous_snd.comp (continuous_apply i))
  have hpos (x : KPArch.Space (KPCuspLogShape.dimension F)) :
      ENNReal.ofReal (KPArch.volumeDensity _ x) ≠ 0 := by
    apply ne_of_gt
    apply ENNReal.ofReal_pos.mpr
    unfold KPArch.volumeDensity KPArch.height
    positivity
  have hac : volume ≪ KPArch.hyperbolicVolume (KPCuspLogShape.dimension F) :=
    withDensity_absolutelyContinuous' hden.measurable.aemeasurable
      (Filter.Eventually.of_forall hpos)
  exact Measure.dense_of_ae (hac.ae_le (KPFiniteAdelicCuspEnds.fd_ae_free _ s hs))

theorem high_overlap_stabilizes_cusp (Γ : Subgroup (KPCuspArithmetic.PGL2 F)) [Countable Γ]
    (q : KPCuspArithmetic.Cusp F) (σ : KPCuspArithmetic.PGL2 F) (T : ℝ)
    (hd : 0 < KPCuspLogShape.dimension F)
    (s : Set (KPArch.Space (KPCuspLogShape.dimension F)))
    (hs : IsFundamentalDomain Γ s (KPArch.hyperbolicVolume (KPCuspLogShape.dimension F)))
    (he : Function.Injective (KPFiniteCuspAtlas.endMap F Γ q σ T))
    (γ : Γ) (z : KPArch.Space (KPCuspLogShape.dimension F))
    (hz : z ∈ KPCuspSiegel.highCusp F σ T)
    (hγz : γ • z ∈ KPCuspSiegel.highCusp F σ T) :
    (γ : KPCuspArithmetic.PGL2 F) • q = q := by
  let V := KPCuspSiegel.highCusp F σ T
  have hopen : IsOpen V := by
    apply (KPCuspCharts.projectiveHomeomorph F σ).isOpenMap _
    apply isOpen_lt continuous_const
    unfold KPCuspLogShape.meanHeight
    fun_prop
  have hpre : IsOpen ((fun x => γ • x) ⁻¹' V) :=
    hopen.preimage (KPCuspCharts.projectiveHomeomorph F γ.val).continuous
  obtain ⟨w, hwfree, hw, hγw⟩ := (arithmetic_dense_free F Γ s hs).exists_mem_open
    (hopen.inter hpre) ⟨z, hz, hγz⟩
  let e := KPCuspCharts.highCoordinatesHomeomorph F hd σ T
  let p := e.symm ⟨w, hw⟩
  let r := e.symm ⟨γ • w, hγw⟩
  have hp : σ • KPCuspCharts.toArch F p.val = w :=
    congrArg Subtype.val (e.apply_symm_apply ⟨w, hw⟩)
  have hr : σ • KPCuspCharts.toArch F r.val = γ • w :=
    congrArg Subtype.val (e.apply_symm_apply ⟨γ • w, hγw⟩)
  have hquot : KPFiniteCuspAtlas.endMap F Γ q σ T (Quotient.mk _ r) =
      KPFiniteCuspAtlas.endMap F Γ q σ T (Quotient.mk _ p) := by
    change KPCuspSiegel.projection F Γ (σ • KPCuspCharts.toArch F r.val) =
      KPCuspSiegel.projection F Γ (σ • KPCuspCharts.toArch F p.val)
    rw [hr, hp]
    exact Quotient.sound ⟨γ, rfl⟩
  have hrel := Quotient.exact (he hquot)
  change ∃ t : KPCuspArithmetic.conjugatedStabilizer F Γ q σ,
    t • KPCuspCharts.toArch F p.val = KPCuspCharts.toArch F r.val at hrel
  obtain ⟨t, ht⟩ := hrel
  let δ := KPCuspGenuineMonodromy.cuspInclusion F Γ q σ t
  have hδw : δ • w = γ • w := by
    calc
      δ • w = δ • (σ • KPCuspCharts.toArch F p.val) := by rw [hp]
      _ = σ • KPCuspCharts.toArch F r.val := ?_
      _ = γ • w := hr

    change (δ : KPCuspArithmetic.PGL2 F) • (σ • KPCuspCharts.toArch F p.val) = σ • KPCuspCharts.toArch F r.val
    rw [KPCuspGenuineMonodromy.cuspInclusion_formula]
    simp only [mul_smul, inv_smul_smul]
    exact congrArg (fun x => σ • x) ht
  have hδγ : δ = γ := by
    have hfix : (δ⁻¹ * γ) • w = w := by
      rw [mul_smul, ← hδw, inv_smul_smul]
    exact inv_mul_eq_one.mp (hwfree _ hfix)
  rw [← hδγ]
  obtain ⟨k, hk, hkt⟩ := Subgroup.mem_map.mp t.property
  have hkt' : σ⁻¹ * k * σ = t.val := by
    simpa only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe,
      MulAut.conj_apply, inv_inv] using hkt
  change (KPCuspGenuineMonodromy.cuspInclusion F Γ q σ t : KPCuspArithmetic.PGL2 F) • q = q
  rw [KPCuspGenuineMonodromy.cuspInclusion_formula, ← hkt']
  simpa only [mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left] using (MulAction.mem_stabilizer_iff.mp hk.2)
end DedekindZetaZeroFree.KPMsResidualTailRestoration.SharpConstantTerm

namespace DedekindZetaZeroFree.KPMsResidualTailRestoration.SharpConstantTerm
variable {F : Type} [Field F] [NumberField F]
variable {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
variable {U : CompactOpenLevel (KPFiniteCuspAtlas.FiniteCover F ζ hζ)}
set_option maxHeartbeats 1000000 in

theorem atlas_high_overlap_stabilizes_cusp (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (j : KPMsFixedHaarDisintegration.CuspIndex A) (Y : ℝ)
    (hY : KPMsFixedHaarDisintegration.AdmissibleCutoff A Y)
    (γ : KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative j.1))
    (z : KPArch.Space (KPCuspLogShape.dimension F))
    (hz : z ∈ KPCuspSiegel.highCusp F ((A.cuspAtlas j.1).representative j.2)
      (KPMsFixedHaarDisintegration.logHeight (F := F) Y))
    (hγz : γ • z ∈ KPCuspSiegel.highCusp F ((A.cuspAtlas j.1).representative j.2)
      (KPMsFixedHaarDisintegration.logHeight (F := F) Y)) :
    (γ : KPCuspArithmetic.PGL2 F) • (A.cuspAtlas j.1).cusp j.2 =
      (A.cuspAtlas j.1).cusp j.2 := by
  letI : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ) (M := F)
  letI : Countable (Matrix (Fin 2) (Fin 2) F) := by
    change Countable (Fin 2 → Fin 2 → F); infer_instance
  letI : Countable (Matrix.GeneralLinearGroup (Fin 2) F) :=
    Function.Injective.countable Units.val_injective
  letI : Countable (KPCuspArithmetic.PGL2 F) :=
    Function.Surjective.countable Matrix.ProjGenLinGroup.mk_surjective
  have hT : (A.cuspAtlas j.1).threshold ≤ KPMsFixedHaarDisintegration.logHeight (F := F) Y := by
    rw [A.common_threshold]
    exact hY.2
  have hmono : KPCuspSiegel.highCusp F ((A.cuspAtlas j.1).representative j.2)
      (KPMsFixedHaarDisintegration.logHeight (F := F) Y) ⊆
      KPCuspSiegel.highCusp F ((A.cuspAtlas j.1).representative j.2) (A.cuspAtlas j.1).threshold := by
    rintro w ⟨v, hv, rfl⟩
    exact ⟨v, lt_of_le_of_lt hT hv, rfl⟩
  exact high_overlap_stabilizes_cusp F _ _ _ _
    ((A.cuspAtlas j.1).geometry j.2).positive_dimension
    (A.cuspAtlas j.1).fundamentalDomain (A.cuspAtlas j.1).isFundamentalDomain
    ((A.cuspAtlas j.1).end_embedding j.2).injective γ z
    (hmono hz) (hmono hγz)
end DedekindZetaZeroFree.KPMsResidualTailRestoration.SharpConstantTerm

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.Cusps.LevelCompatibleAngularMeasures
section






noncomputable section
open scoped Classical NumberField ENNReal NNReal
open MeasureTheory

open _root_.DedekindZetaZeroFree.KPMsFixedHaarDisintegration renaming toRawTransport → toRawTransport
open _root_.DedekindZetaZeroFree.KPMsFixedHaarDisintegration renaming fromRawDisintegration → fromRawDisintegration
open _root_.DedekindZetaZeroFree.KPMsFixedHaarDisintegration renaming fromRawCompatibility → fromRawCompatibility

namespace DedekindZetaZeroFree.KPMsActualNativeHaarFamily

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)

def kernels (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U) : KPMsFixedHaar.FiberKernel A :=
  (KPMsFixedHaar.probability_fiber_kernel A).some

def rawFamily : KPMsFixedHaar.AllLevels F ζ hζ R (toRawTransport F ζ hζ P) :=
  (KPMsFixedHaar.coherent_cusp_geometry F ζ hζ R
    (toRawTransport F ζ hζ P) (kernels F ζ hζ)).choose

def family : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P where
  totallyComplex := (rawFamily F ζ hζ R P).totallyComplex
  atlas := (rawFamily F ζ hζ R P).atlas
  disintegration := fun U => fromRawDisintegration F ζ hζ
    ((rawFamily F ζ hζ R P).atlas U) R P
    ((rawFamily F ζ hζ R P).disintegration U)
  compatible := by
    intro V U h
    obtain ⟨C⟩ := (rawFamily F ζ hζ R P).compatible V U h
    exact ⟨fromRawCompatibility F ζ hζ R P h
      ((rawFamily F ζ hζ R P).atlas V) ((rawFamily F ζ hζ R P).atlas U)
      ((rawFamily F ζ hζ R P).disintegration V)
      ((rawFamily F ζ hζ R P).disintegration U) C⟩

end DedekindZetaZeroFree.KPMsActualNativeHaarFamily

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Cubic.Quotients.CoveredSphericalSpaces
section







noncomputable section
open scoped Classical NumberField
open Topology

namespace DedekindZetaZeroFree.KPContSectorCoveredQuotientVocabulary

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

abbrev FiniteCover := KPFiniteCuspAtlas.FiniteCover F ζ hζ
abbrev SymmetricSpace := KPFiniteCuspAtlas.SymmetricSpace F

def coveredRelation (U : CompactOpenLevel (FiniteCover F ζ hζ)) :
    Setoid (SymmetricSpace F × FiniteCover F ζ hζ) where
  r p p' := ∃ (γ : KPCuspArithmetic.PGL2 F) (u : U.toOpenSubgroup),
    p'.1 = γ • p.1 ∧ p'.2 =
      KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ γ * p.2 * u
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro p
      exact ⟨1, 1, by simp, by simp⟩
    · rintro p p' ⟨γ, u, hx, hc⟩
      refine ⟨γ⁻¹, u⁻¹, ?_, ?_⟩
      · rw [hx]
        simp
      · rw [hc]
        simp [map_inv, mul_assoc]
    · rintro p p' p'' ⟨γ, u, hx, hc⟩ ⟨δ, v, hy, hd⟩
      refine ⟨δ * γ, u * v, ?_, ?_⟩
      · rw [hy, hx, mul_smul]
      · rw [hd, hc]
        simp [map_mul, mul_assoc]

abbrev CoveredSpherical (U : CompactOpenLevel (FiniteCover F ζ hζ)) :=
  Quotient (coveredRelation F ζ hζ U)

instance instTopologicalSpaceCoveredSpherical
    (U : CompactOpenLevel (FiniteCover F ζ hζ)) :
    TopologicalSpace (CoveredSpherical F ζ hζ U) :=
  inferInstanceAs (TopologicalSpace (Quotient (coveredRelation F ζ hζ U)))

instance instMeasurableSpaceCoveredSpherical
    (U : CompactOpenLevel (FiniteCover F ζ hζ)) :
    MeasurableSpace (CoveredSpherical F ζ hζ U) := borel _

private theorem central_comm (ε : rootsOfUnity 3 F) (c : FiniteCover F ζ hζ) :
    KPCuspGenuineMonodromy.central F ζ hζ ε * c =
      c * KPCuspGenuineMonodromy.central F ζ hζ ε := by
  apply Subtype.ext
  exact (Subgroup.mem_center_iff.mp
    (KPAdelicCoverRestrictedProduct.pglCentralInjection_central F ζ hζ
      ⟨ε, rfl⟩) c).symm

 theorem central_translation_respects
    (U : CompactOpenLevel (FiniteCover F ζ hζ)) (ε : rootsOfUnity 3 F)
    (p p' : SymmetricSpace F × FiniteCover F ζ hζ)
    (h : (coveredRelation F ζ hζ U).r p p') :
    Quotient.mk (coveredRelation F ζ hζ U)
      (p.1, KPCuspGenuineMonodromy.central F ζ hζ ε * p.2) =
    Quotient.mk (coveredRelation F ζ hζ U)
      (p'.1, KPCuspGenuineMonodromy.central F ζ hζ ε * p'.2) := by
  obtain ⟨γ, u, hx, hc⟩ := h
  apply Quotient.sound
  refine ⟨γ, u, hx, ?_⟩
  dsimp
  rw [hc, ← mul_assoc, ← mul_assoc,
    central_comm F ζ hζ ε (KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ γ)]
  simp only [mul_assoc]

def z (U : CompactOpenLevel (FiniteCover F ζ hζ)) (ε : rootsOfUnity 3 F) :
    CoveredSpherical F ζ hζ U ≃ₜ CoveredSpherical F ζ hζ U where
  toFun := Quotient.lift (fun p => Quotient.mk (coveredRelation F ζ hζ U)
    (p.1, KPCuspGenuineMonodromy.central F ζ hζ ε * p.2))
      (central_translation_respects F ζ hζ U ε)
  invFun := Quotient.lift (fun p => Quotient.mk (coveredRelation F ζ hζ U)
    (p.1, KPCuspGenuineMonodromy.central F ζ hζ ε⁻¹ * p.2))
      (central_translation_respects F ζ hζ U ε⁻¹)
  left_inv := by
    intro a
    induction a using Quotient.inductionOn with
    | h p =>
      change Quotient.mk _ (p.1, KPCuspGenuineMonodromy.central F ζ hζ ε⁻¹ *
        (KPCuspGenuineMonodromy.central F ζ hζ ε * p.2)) = Quotient.mk _ p
      simp [map_inv]
  right_inv := by
    intro a
    induction a using Quotient.inductionOn with
    | h p =>
      change Quotient.mk _ (p.1, KPCuspGenuineMonodromy.central F ζ hζ ε *
        (KPCuspGenuineMonodromy.central F ζ hζ ε⁻¹ * p.2)) = Quotient.mk _ p
      simp [map_inv]
  continuous_toFun := by
    letI := (KPCubicCoverConstruction.adelic_topological_covers F ζ hζ).2.2.2.1
    apply continuous_quot_lift
    exact continuous_quotient_mk'.comp
      (continuous_fst.prodMk (continuous_const.mul continuous_snd))
  continuous_invFun := by
    letI := (KPCubicCoverConstruction.adelic_topological_covers F ζ hζ).2.2.2.1
    apply continuous_quot_lift
    exact continuous_quotient_mk'.comp
      (continuous_fst.prodMk (continuous_const.mul continuous_snd))

theorem z_mk (U : CompactOpenLevel (FiniteCover F ζ hζ))
    (ε : rootsOfUnity 3 F) (x : SymmetricSpace F) (c : FiniteCover F ζ hζ) :
    z F ζ hζ U ε (Quotient.mk (coveredRelation F ζ hζ U) (x, c)) =
      Quotient.mk (coveredRelation F ζ hζ U)
        (x, KPCuspGenuineMonodromy.central F ζ hζ ε * c) := rfl

def centralAction (U : CompactOpenLevel (FiniteCover F ζ hζ)) :
    rootsOfUnity 3 F →* (CoveredSpherical F ζ hζ U ≃ₜ CoveredSpherical F ζ hζ U) where
  toFun := z F ζ hζ U
  map_one' := by
    ext a
    induction a using Quotient.inductionOn with
    | h p =>
      rcases p with ⟨x, c⟩
      simp [z_mk]
  map_mul' := by
    intro ε δ
    ext a
    induction a using Quotient.inductionOn with
    | h p =>
      rcases p with ⟨x, c⟩
      simp [z_mk, map_mul, mul_assoc]

instance instMulActionCoveredSpherical (U : CompactOpenLevel (FiniteCover F ζ hζ)) :
    MulAction (rootsOfUnity 3 F) (CoveredSpherical F ζ hζ U) where
  smul ε a := z F ζ hζ U ε a
  one_smul := by
    intro a
    exact congrArg (fun e : CoveredSpherical F ζ hζ U ≃ₜ CoveredSpherical F ζ hζ U => e a)
      (centralAction F ζ hζ U).map_one
  mul_smul := by
    intro ε δ a
    exact congrArg (fun e : CoveredSpherical F ζ hζ U ≃ₜ CoveredSpherical F ζ hζ U => e a)
      ((centralAction F ζ hζ U).map_mul ε δ)

def q (U : CompactOpenLevel (FiniteCover F ζ hζ)) :
    CoveredSpherical F ζ hζ U → KPFiniteCuspAtlas.rawXU F ζ hζ U :=
  Quotient.lift (fun p => Quotient.mk (KPFiniteCuspAtlas.sphericalRelation F ζ hζ U) p)
    (by
      rintro p p' ⟨γ, u, hx, hc⟩
      apply Quotient.sound
      exact ⟨γ, 1, u, hx, by simpa using hc⟩)

theorem q_mk (U : CompactOpenLevel (FiniteCover F ζ hζ))
    (x : SymmetricSpace F) (c : FiniteCover F ζ hζ) :
    q F ζ hζ U (Quotient.mk (coveredRelation F ζ hζ U) (x, c)) =
      Quotient.mk (KPFiniteCuspAtlas.sphericalRelation F ζ hζ U) (x, c) := rfl

theorem q_z (U : CompactOpenLevel (FiniteCover F ζ hζ))
    (ε : rootsOfUnity 3 F) (a : CoveredSpherical F ζ hζ U) :
    q F ζ hζ U (z F ζ hζ U ε a) = q F ζ hζ U a := by
  induction a using Quotient.inductionOn with
  | h p =>
    rcases p with ⟨x, c⟩
    rw [z_mk, q_mk, q_mk]
    apply Eq.symm
    apply Quotient.sound
    exact ⟨1, ε, 1, by simp, by simp⟩

abbrev Gamma : Subgroup (ActualCover F ζ hζ) :=
  KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ

def K_U (U : CompactOpenLevel (FiniteCover F ζ hζ)) :
    Subgroup (ActualCover F ζ hζ) :=
  Subgroup.closure
    ((KPSmoothActualFlowData.archimedeanInsertion F ζ hζ) ''
        (KPContSectorArchSphericalFibers.KInfinity F : Set (KPSmoothActualFlowData.GInfinity F)) ∪
      (fun c : FiniteCover F ζ hζ => (c : ActualCover F ζ hζ)) ''
        (U.toOpenSubgroup : Set (FiniteCover F ζ hζ)))

abbrev CoveredActual (U : CompactOpenLevel (FiniteCover F ζ hζ)) :=
  DoubleCoset.Quotient (Gamma F ζ hζ : Set (ActualCover F ζ hζ))
    (K_U F ζ hζ U : Set (ActualCover F ζ hζ))

instance instTopologicalSpaceCoveredActual (U : CompactOpenLevel (FiniteCover F ζ hζ)) :
    TopologicalSpace (CoveredActual F ζ hζ U) :=
  inferInstanceAs (TopologicalSpace (Quotient _))

instance instMeasurableSpaceCoveredActual (U : CompactOpenLevel (FiniteCover F ζ hζ)) :
    MeasurableSpace (CoveredActual F ζ hζ U) := borel _

def coveredActualMap (U : CompactOpenLevel (FiniteCover F ζ hζ)) :
    KPSmoothLocalQuotientCharts.X F ζ hζ → CoveredActual F ζ hζ U :=
  Quotient.lift (DoubleCoset.mk (Gamma F ζ hζ) (K_U F ζ hζ U)) (by
    intro a b hab
    apply Quotient.sound
    obtain ⟨γ, hγ, hγeq⟩ : ∃ γ ∈ Gamma F ζ hζ, b = γ * a := by
      refine ⟨b * a⁻¹, ?_, by simp⟩
      exact QuotientGroup.rightRel_apply.mp hab
    exact DoubleCoset.rel_iff.mpr
      ⟨γ, hγ, 1, (K_U F ζ hζ U).one_mem, by simpa using hγeq⟩)

theorem coveredActualMap_mk (U : CompactOpenLevel (FiniteCover F ζ hζ))
    (g : ActualCover F ζ hζ) :
    coveredActualMap F ζ hζ U (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g) =
      DoubleCoset.mk (Gamma F ζ hζ) (K_U F ζ hζ U) g := rfl

theorem chi_norm (ε : rootsOfUnity 3 F) :
    ‖(KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ)‖ = 1 := by
  exact KPSmoothLocalQuotientCharts.ordinary_genuine_norm F ζ hζ ε

def chi : rootsOfUnity 3 F →* Circle where
  toFun ε := ⟨(KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ), by
    simpa [Submonoid.unitSphere] using chi_norm F ζ hζ ε⟩
  map_one' := by
    apply Subtype.ext
    change (KPCuspGenuineMonodromy.chi F ζ hζ 1 : ℂ) = 1
    simp
  map_mul' := by
    intro ε δ
    apply Subtype.ext
    change (KPCuspGenuineMonodromy.chi F ζ hζ (ε * δ) : ℂ) =
      (KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ) *
        (KPCuspGenuineMonodromy.chi F ζ hζ δ : ℂ)
    simp

theorem chi_coe (ε : rootsOfUnity 3 F) :
    (chi F ζ hζ ε : ℂ) = (KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ) := rfl

end DedekindZetaZeroFree.KPContSectorCoveredQuotientVocabulary

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.Cusps.AngularCoordinates
section







noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open scoped Classical NumberField Topology NNReal
namespace DedekindZetaZeroFree.KPMsActualAngularSource
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
abbrev G := KPGlobalTorusFunctionData.G F ζ hζ
abbrev Level := KPGlobalTorusFunctionData.FiniteLevel F ζ hζ
abbrev Iwasawa := KPGlobalTorusBorelTwistCompatibility.IwasawaData F ζ hζ
abbrev NormOne (D : Iwasawa F ζ hζ) :=
  {g : G F ζ hζ // KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ D g = 1}

def angularRelation (D : Iwasawa F ζ hζ) (U : Level F ζ hζ)
    (g g' : NormOne F ζ hζ D) : Prop :=
  ∃ (y : Fˣ) (x : KPGlobalTorusFunctionData.Adeles F)
    (u : KPGlobalTorusFunctionData.globalLevel F ζ hζ U),
    g'.val = ((KPGlobalTorusFunctionData.s F ζ hζ y).val *
      KPGlobalTorusFunctionData.N F ζ hζ x) * g.val * u.val

def angularSetoid (D : Iwasawa F ζ hζ) (U : Level F ζ hζ) :
    Setoid (NormOne F ζ hζ D) where
  r := Relation.EqvGen (angularRelation F ζ hζ D U)
  iseqv := ⟨Relation.EqvGen.refl, fun h => Relation.EqvGen.symm _ _ h,
    fun h k => Relation.EqvGen.trans _ _ _ h k⟩

abbrev Omega (D : Iwasawa F ζ hζ) (U : Level F ζ hζ) :=
  Quotient (angularSetoid F ζ hζ D U)
instance (D : Iwasawa F ζ hζ) (U : Level F ζ hζ) :
    MeasurableSpace (Omega F ζ hζ D U) := borel _

def fullAngularSetoid (D : Iwasawa F ζ hζ) : Setoid (NormOne F ζ hζ D) where
  r := Relation.EqvGen (fun g g' => ∃ (y : Fˣ) (x : KPGlobalTorusFunctionData.Adeles F),
    g'.val = ((KPGlobalTorusFunctionData.s F ζ hζ y).val *
      KPGlobalTorusFunctionData.N F ζ hζ x) * g.val)
  iseqv := ⟨Relation.EqvGen.refl, fun h => Relation.EqvGen.symm _ _ h,
    fun h k => Relation.EqvGen.trans _ _ _ h k⟩
abbrev FullOmega (D : Iwasawa F ζ hζ) := Quotient (fullAngularSetoid F ζ hζ D)
instance (D : Iwasawa F ζ hζ) : MeasurableSpace (FullOmega F ζ hζ D) := borel _

def fullToLevel (D : Iwasawa F ζ hζ) (U : Level F ζ hζ) :
    FullOmega F ζ hζ D → Omega F ζ hζ D U := by
  refine Quotient.lift (fun g => Quotient.mk (angularSetoid F ζ hζ D U) g) ?_
  intro a b hab
  apply Quotient.sound
  have hrel : ∀ a b, (fullAngularSetoid F ζ hζ D).r a b →
      (angularSetoid F ζ hζ D U).r a b := by
    apply Relation.EqvGen.mono
    rintro g g' ⟨y, x, h⟩
    exact ⟨y, x, 1, by simpa using h⟩
  exact hrel a b hab

theorem fullToLevel_mk (D : Iwasawa F ζ hζ) (U : Level F ζ hζ)
    (g : NormOne F ζ hζ D) :
    fullToLevel F ζ hζ D U (Quotient.mk _ g) = Quotient.mk _ g := rfl

def angularForget (D : Iwasawa F ζ hζ) (V U : Level F ζ hζ)
    (h : V.toOpenSubgroup.toSubgroup ≤ U.toOpenSubgroup.toSubgroup) :
    Omega F ζ hζ D V → Omega F ζ hζ D U := by
  apply Quotient.map id
  apply Relation.EqvGen.mono
  rintro g g' ⟨y, x, u, hu⟩
  have hm : KPGlobalTorusFunctionData.globalLevel F ζ hζ V ≤
      KPGlobalTorusFunctionData.globalLevel F ζ hζ U := Subgroup.map_mono h
  exact ⟨y, x, ⟨u.val, hm u.property⟩, hu⟩

structure SourceRecipe
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P) where
  iwasawa : Iwasawa F ζ hζ
  atlasLevel : Level F ζ hζ → KPMsFixedHaarDisintegration.Level F ζ hζ
  level_matching : ∀ U, KPGlobalTorusFunctionData.globalLevel F ζ hζ U =
    (atlasLevel U).toOpenSubgroup.toSubgroup.map (KPFiniteCuspAtlas.FiniteCover F ζ hζ).subtype
  height_normalized : ∀ U
    (j : KPMsFixedHaarDisintegration.CuspIndex (H.atlas (atlasLevel U)))
    (a : KPSmoothActualFlowData.GInfinity F) (p : KPCuspCharts.Cross F)
    (t : ℝ) (ε : rootsOfUnity 3 F)
    (u : KPGlobalTorusFunctionData.globalLevel F ζ hζ U),
    KPMsFixedHaarDisintegration.archBasepoint F a =
      KPCuspSiegel.action F (((H.atlas (atlasLevel U)).cuspAtlas j.1).representative j.2)
        (KPCuspCharts.toArch F (p,t)) →
    ((KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ iwasawa
      ((KPMsActualCuspSource.rationalLift F ζ hζ
        (((H.atlas (atlasLevel U)).cuspAtlas j.1).representative j.2))⁻¹ *
        (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a *
          ((H.atlas (atlasLevel U)).representative j.1).val *
          KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε * u.val)) : ℝ≥0) : ℝ) =
      Real.exp (2 * (KPCuspLogShape.dimension F : ℝ) * t)

def framedRadius (D : Iwasawa F ζ hζ) (σ g : G F ζ hζ) :
    KPMsFixedHaarDisintegration.Radius :=
  ⟨((KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ D (σ⁻¹ * g) : ℝ≥0) : ℝ),
    NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Units.ne_zero _))⟩

def framedNormalization (D : Iwasawa F ζ hζ)
    (B : KPMsFixedHaarDisintegration.RadialData F ζ hζ) (σ g : G F ζ hζ) : G F ζ hζ :=
  (KPMsFixedHaarDisintegration.radialSection F ζ hζ B.slot
    (framedRadius F ζ hζ D σ g))⁻¹ * (σ⁻¹ * g)

theorem framedNormalization_normOne_continuous (D : Iwasawa F ζ hζ)
    (B : KPMsFixedHaarDisintegration.RadialData F ζ hζ) (σ : G F ζ hζ) :
    (∀ g, KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ D
      (framedNormalization F ζ hζ D B σ g) = 1) ∧
    Continuous (framedNormalization F ζ hζ D B σ) := by
  constructor
  · intro g
    let r := framedRadius F ζ hζ D σ g
    let t := KPGlobalTorusFunctionData.torusArchChart F ζ hζ
      (KPMsFixedHaarDisintegration.positiveSlots F B.slot r)
    have hd : KPGlobalTorusFunctionData.delta F ζ hζ t =
        KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ D (σ⁻¹ * g) := by
      apply Units.ext
      apply NNReal.eq
      change (((KPGlobalTorusFunctionData.ideleAbs F
        (KPGlobalTorusFunctionData.p F ζ hζ t) : ℝ≥0) : ℝ)) = r.val
      rw [B.lift_ratio, B.ell_norm]
    change KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ D
      (t⁻¹.val * (σ⁻¹ * g)) = 1
    have hn : KPGlobalTorusFunctionData.N F ζ hζ 0 = 1 :=
      (KPGlobalTorusFunctionData.Nhom F ζ hζ).map_one
    have he := KPGlobalTorusBorelTwistCompatibility.iwasawaNorm_borel_mul
      F ζ hζ D t⁻¹ 0 (σ⁻¹ * g)
    simpa only [hn, mul_one, map_inv, hd, inv_mul_cancel] using he
  · have hframe : Continuous (fun g : G F ζ hζ => σ⁻¹ * g) :=
      continuous_const.mul continuous_id
    have hr : Continuous (framedRadius F ζ hζ D σ) :=
      ((KPMsResidualTailRestoration.OutgoingTailL2.CoordinateDescent.fullCusp_iwasawaNorm_continuous
        F ζ hζ D).comp hframe).subtype_mk _
    exact ((B.continuous_section.comp hr).inv).mul hframe

section CuspCoordinates
variable {F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}
variable (S : SourceRecipe F ζ hζ R P H) (U : Level F ζ hζ)
abbrev Cusp := KPMsFixedHaarDisintegration.CuspIndex (H.atlas (S.atlasLevel U))
abbrev cuspEnd (j : Cusp S U) (Y : ℝ) :=
  KPMsActualCuspSource.cuspEnd (H := H) (S.atlasLevel U) j Y

def cuspRepresentative (j : Cusp S U) : G F ζ hζ :=
  KPMsActualCuspSource.rationalLift F ζ hζ
    (((H.atlas (S.atlasLevel U)).cuspAtlas j.1).representative j.2)

def cuspLift (j : Cusp S U) (Y : ℝ) (x : KPMsActualCuspSource.X F ζ hζ) : G F ζ hζ :=
  if hx : x ∈ cuspEnd S U j Y then
    Classical.choose (KPMsActualCuspSource.cusp_lift_exists
      (H := H) (S.atlasLevel U) (S.level_matching U) j Y x hx)
  else Quotient.out x

theorem cuspLift_frame (j : Cusp S U) (Y : ℝ)
    (x : KPMsActualCuspSource.X F ζ hζ) (hx : x ∈ cuspEnd S U j Y) :
    KPMsActualCuspSource.AdmissibleFrame (H := H) (U := U)
      (S.atlasLevel U) j Y x (cuspLift S U j Y x) := by
  rw [cuspLift, dif_pos hx]
  exact (Classical.choose_spec (KPMsActualCuspSource.cusp_lift_exists
    (H := H) (S.atlasLevel U) (S.level_matching U) j Y x hx)).2

theorem cuspLift_quotient (j : Cusp S U) (Y : ℝ)
    (x : KPMsActualCuspSource.X F ζ hζ) :
    KPSmoothLocalQuotientCharts.quotientMap F ζ hζ (cuspLift S U j Y x) = x := by
  by_cases hx : x ∈ cuspEnd S U j Y
  · exact (cuspLift_frame S U j Y x hx).1
  · simp only [cuspLift, dif_neg hx]
    exact Quotient.out_eq x

def cuspRadius (j : Cusp S U) (Y : ℝ) (x : KPMsActualCuspSource.X F ζ hζ) :
    KPMsFixedHaarDisintegration.Radius :=
  framedRadius F ζ hζ S.iwasawa (cuspRepresentative S U j) (cuspLift S U j Y x)

theorem cuspRadius_eq_exp (j : Cusp S U) (Y : ℝ)
    (x : KPMsActualCuspSource.X F ζ hζ) (hx : x ∈ cuspEnd S U j Y) :
    ∃ t : ℝ, KPMsFixedHaarDisintegration.logHeight (F := F) Y < t ∧
      (cuspRadius S U j Y x).val = Real.exp (2 * (KPCuspLogShape.dimension F : ℝ) * t) := by
  obtain ⟨a, p, t, ε, u, ht, ha, he⟩ := (cuspLift_frame S U j Y x hx).2
  refine ⟨t, ht, ?_⟩
  change ((KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ S.iwasawa
    ((cuspRepresentative S U j)⁻¹ * cuspLift S U j Y x) : ℝ≥0) : ℝ) = _
  rw [he]
  exact S.height_normalized U j a p t ε u ha

def cuspAngular (j : Cusp S U) (Y : ℝ) (x : KPMsActualCuspSource.X F ζ hζ) :
    NormOne F ζ hζ S.iwasawa :=
  ⟨framedNormalization F ζ hζ S.iwasawa (H.disintegration (S.atlasLevel U)).radial
    (cuspRepresentative S U j) (cuspLift S U j Y x),
    (framedNormalization_normOne_continuous F ζ hζ S.iwasawa
      (H.disintegration (S.atlasLevel U)).radial (cuspRepresentative S U j)).1 _⟩

theorem cuspAngular_formula (j : Cusp S U) (Y : ℝ)
    (x : KPMsActualCuspSource.X F ζ hζ) :
    (cuspAngular S U j Y x).val =
      (KPMsFixedHaarDisintegration.radialSection F ζ hζ
        (H.disintegration (S.atlasLevel U)).radial.slot (cuspRadius S U j Y x))⁻¹ *
          (cuspRepresentative S U j)⁻¹ * cuspLift S U j Y x := by
  exact (mul_assoc _ _ _).symm

theorem cuspLift_from_angular (j : Cusp S U) (Y : ℝ)
    (x : KPMsActualCuspSource.X F ζ hζ) :
    cuspLift S U j Y x = cuspRepresentative S U j *
      KPMsFixedHaarDisintegration.radialSection F ζ hζ
        (H.disintegration (S.atlasLevel U)).radial.slot (cuspRadius S U j Y x) *
          (cuspAngular S U j Y x).val := by
  rw [cuspAngular_formula]
  group

def allCuspEnds (Y : ℝ) : Set (KPMsActualCuspSource.X F ζ hζ) :=
  ⋃ j : Cusp S U, cuspEnd S U j Y

def firstCusp (Y : ℝ) (x : KPMsActualCuspSource.X F ζ hζ) : Cusp S U :=
  if h : ∃ j : Cusp S U, x ∈ cuspEnd S U j Y then Classical.choose h
  else
    let i : Fin (H.atlas (S.atlasLevel U)).componentCount :=
      ⟨0, (H.atlas (S.atlasLevel U)).positive_componentCount⟩
    ⟨i, ⟨0, ((H.atlas (S.atlasLevel U)).cuspAtlas i).positive_cuspCount⟩⟩

theorem firstCusp_mem (Y : ℝ) (x : KPMsActualCuspSource.X F ζ hζ)
    (hx : x ∈ allCuspEnds S U Y) : x ∈ cuspEnd S U (firstCusp S U Y x) Y := by
  have hex : ∃ j : Cusp S U, x ∈ cuspEnd S U j Y := Set.mem_iUnion.mp hx
  simpa only [firstCusp, dif_pos hex] using Classical.choose_spec hex

def fullCoordinates (Y : ℝ) (x : KPMsActualCuspSource.X F ζ hζ) :
    FullOmega F ζ hζ S.iwasawa × ℝ :=
  let j := firstCusp S U Y x
  (Quotient.mk _ (cuspAngular S U j Y x), (cuspRadius S U j Y x).val)

def coordinates (Y : ℝ) (x : KPMsActualCuspSource.X F ζ hζ) :
    Omega F ζ hζ S.iwasawa U × ℝ :=
  let j := firstCusp S U Y x
  (Quotient.mk _ (cuspAngular S U j Y x), (cuspRadius S U j Y x).val)

theorem fullCoordinates_to_level (Y : ℝ) (x : KPMsActualCuspSource.X F ζ hζ) :
    Prod.map (fullToLevel F ζ hζ S.iwasawa U) id (fullCoordinates S U Y x) =
      coordinates S U Y x := rfl
end CuspCoordinates
end DedekindZetaZeroFree.KPMsActualAngularSource

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.ScalarRealization.Continuity
section






noncomputable section
open scoped Classical NumberField Topology

namespace DedekindZetaZeroFree.KPMsResidualTailRestoration.OutgoingTailL2.AngularBound

variable {F : Type} [Field F] [NumberField F]
variable {ζ : F} {hζ : IsPrimitiveRoot ζ 12}

theorem scalarSection_continuous_of_levels
    (P : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (hlevel : ∀ (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
      (f : KPGlobalTorusBorelTwistCompatibility.InducedLevel F ζ hζ P J),
      Continuous (fun g : KPGlobalTorusFunctionData.G F ζ hζ =>
        (f.val.val g).val.val 1))
    (f : KPGlobalTorusBorelTwistCompatibility.Induced F ζ hζ P) :
    Continuous (KPGlobalTorusBorelTwistCompatibility.scalarSection F ζ hζ P f).val := by
  have hval : (KPGlobalTorusBorelTwistCompatibility.scalarSection F ζ hζ P f).val =
      fun g : KPGlobalTorusFunctionData.G F ζ hζ => (f.val.val g).val.val 1 := by
    funext g
    exact KPGlobalTorusBorelTwistCompatibility.scalarSection_formula F ζ hζ P f g
  rw [hval]
  have hmem : f.val ∈ ⨆ J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ,
      KPGlobalTorusBorelTwistCompatibility.InducedLevel F ζ hζ P J := f.property
  exact Submodule.iSup_induction
    (motive := fun x : KPGlobalTorusBorelTwistCompatibility.InducedFunctions F ζ hζ P =>
      Continuous (fun g : KPGlobalTorusFunctionData.G F ζ hζ => (x.val g).val.val 1))
    (fun J => KPGlobalTorusBorelTwistCompatibility.InducedLevel F ζ hζ P J) hmem
    (fun J x hx => hlevel J ⟨x, hx⟩)
    (by simpa using continuous_const)
    (fun x y hx hy => by
      convert hx.add hy using 1)

end DedekindZetaZeroFree.KPMsResidualTailRestoration.OutgoingTailL2.AngularBound

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.ScalarRealization.FiniteLevelContinuity
section






noncomputable section
open scoped Classical NumberField Topology
open NumberField IsDedekindDomain Topology

namespace DedekindZetaZeroFree.KPMsResidualTailRestoration.OutgoingTailL2.AngularBound

variable {F : Type} [Field F] [NumberField F]
variable {ζ : F} {hζ : IsPrimitiveRoot ζ 12}

open KPGlobalTorusBorelTwistCompatibility KPAdelicCoverRestrictedProduct
local instance (v : KPHilbert.Place F) : TopologicalSpace (KPLocalCover.CubicGL2Raw F ζ hζ v) := localTopology F ζ hζ v
local instance rawGroup (v : KPHilbert.Place F) : IsTopologicalGroup (KPLocalCover.CubicGL2Raw F ζ hζ v) := by
  cases v with
  | inl w => exact (KPLocalChartTopology.complex_topological_cover F ζ hζ w).2.2.1
  | inr q => exact (KPLocalChartTopology.finite_topological_group F ζ hζ q _ (depth_admissible F ζ hζ q)).2.2
local instance : Fact (∀ v : KPHilbert.Place F, IsOpen (compact F ζ hζ v : Set (KPLocalCover.CubicGL2Raw F ζ hζ v))) := ⟨compact_open F ζ hζ⟩
local instance : IsTopologicalGroup (RestrictedCover F ζ hζ) := RestrictedProduct.isTopologicalGroup (R := fun v => KPLocalCover.CubicGL2Raw F ζ hζ v) (B := compact F ζ hζ)

 def finiteTruncate (x : RestrictedCover F ζ hζ) : RestrictedCover F ζ hζ :=
  RestrictedProduct.mapAlong _ _ id Filter.tendsto_id
    (fun v y => match v with | Sum.inl _ => 1 | Sum.inr _ => y)
    (Filter.Eventually.of_forall (fun v y hy => by cases v <;> simpa using hy)) x

private theorem finiteTruncate_continuous : Continuous (finiteTruncate (F := F) (ζ := ζ) (hζ := hζ)) := by
  unfold finiteTruncate
  apply RestrictedProduct.mapAlong_continuous
  intro v
  cases v
  · exact continuous_const
  · exact continuous_id

 def rawToG : RestrictedCover F ζ hζ →* KPGlobalTorusFunctionData.G F ζ hζ :=
  (scalarQuotient F ζ hζ).comp (amalgamation F ζ hζ)

private theorem rawToG_continuous : Continuous (rawToG (F := F) (ζ := ζ) (hζ := hζ)) :=
  continuous_quot_mk.comp continuous_quot_mk

private theorem gauss_matrix {K : Type*} [Field K] (g : KubotaRankTwo.GL2 K)
    (ha : g 0 0 ≠ 0) :
    g = Matrix.GeneralLinearGroup.scalar (Fin 2) (g.det / Units.mk0 (g 0 0) ha) *
      (KPStandardLocalRootLifts.lowerN K (g 1 0 / g 0 0) *
        KubotaRankTwo.d K ((Units.mk0 (g 0 0) ha)^2 / g.det) 1 *
        KubotaRankTwo.n K (g 0 1 / g 0 0)) := by
  have hd : (g.det : K) ≠ 0 := Units.ne_zero _
  have he : (g.det : K) = g 0 0 * g 1 1 - g 0 1 * g 1 0 := by
    simp [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
  have hs : (Matrix.GeneralLinearGroup.scalar (Fin 2) (g.det / Units.mk0 (g 0 0) ha) : Matrix (Fin 2) (Fin 2) K) =
      Matrix.scalar (Fin 2) ((g.det : K) / g 0 0) := by simp only [Matrix.GeneralLinearGroup.coe_scalar, Units.val_div_eq_div_val, Units.val_mk0]
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  simp only [Matrix.GeneralLinearGroup.coe_mul, hs]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two,
      KPStandardLocalRootLifts.lowerN, KubotaRankTwo.d, KubotaRankTwo.n]
  all_goals simp only [← Matrix.GeneralLinearGroup.val_det_apply]
  all_goals field_simp
  all_goals rw [he] <;> ring

 def archUnits (c : ∀ w : InfinitePlace F, w.Completionˣ) : Ideles F where
  val := (fun w => (c w : w.Completion), 1)
  inv := (fun w => ((c w)⁻¹ : w.Completion), 1)
  val_inv := by
    apply Prod.ext
    · funext w; exact mul_inv_cancel₀ (Units.ne_zero (c w))
    · exact one_mul _
  inv_val := by
    apply Prod.ext
    · funext w; exact inv_mul_cancel₀ (Units.ne_zero (c w))
    · exact one_mul _

 def gaussCoords (x : RestrictedCover F ζ hζ) : GroupArch F :=
  fun w => ![
    (InfinitePlace.Completion.ringEquivComplexOfIsComplex (KPHilbert.infinite_isComplex F ζ hζ w)) ((x (Sum.inl w)).g 1 0 / (x (Sum.inl w)).g 0 0),
    (InfinitePlace.Completion.ringEquivComplexOfIsComplex (KPHilbert.infinite_isComplex F ζ hζ w)) (((x (Sum.inl w)).g 0 0)^2 / ((x (Sum.inl w)).g.det : w.Completion)),
    (InfinitePlace.Completion.ringEquivComplexOfIsComplex (KPHilbert.infinite_isComplex F ζ hζ w)) ((x (Sum.inl w)).g 0 1 / (x (Sum.inl w)).g 0 0)]

 def gaussScalar (x : RestrictedCover F ζ hζ) : Ideles F :=
  archUnits (fun w => if h : (x (Sum.inl w)).g 0 0 = 0 then 1 else
    (x (Sum.inl w)).g.det / Units.mk0 ((x (Sum.inl w)).g 0 0) h)

private theorem gauss_decomposition (x : RestrictedCover F ζ hζ)
    (ha : ∀ w : InfinitePlace F, (x (Sum.inl w)).g 0 0 ≠ 0)
    (he : ∀ w : InfinitePlace F, (x (Sum.inl w)).epsilon = 1) :
    x = scalarTuple F ζ hζ (gaussScalar x) * groupArchTuple F ζ hζ (gaussCoords x) * finiteTruncate x := by
  apply RestrictedProduct.ext
  intro v
  cases v with
  | inr q =>
    have hu : Units.map (adeleEval F (Sum.inr q)).toMonoidHom (gaussScalar x) = 1 := by
      apply Units.ext
      rfl
    change x (Sum.inr q) = KPScalarSplitCentral.scalarHom F ζ hζ (Sum.inr q)
      (Units.map (adeleEval F (Sum.inr q)).toMonoidHom (gaussScalar x)) * 1 * x (Sum.inr q)
    rw [hu, map_one, one_mul, one_mul]
  | inl w =>
    let e := InfinitePlace.Completion.ringEquivComplexOfIsComplex (KPHilbert.infinite_isComplex F ζ hζ w)
    have hz : e (((x (Sum.inl w)).g 0 0)^2 / ((x (Sum.inl w)).g.det : w.Completion)) ≠ 0 := by
      apply (map_ne_zero e).mpr
      exact div_ne_zero (pow_ne_zero 2 (ha w)) (Units.ne_zero _)
    have hmul (a b : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inl w)) :
        (a * b).epsilon = a.epsilon * b.epsilon := by
      change _ * KPLocalCover.sigmaTwo F ζ hζ (Sum.inl w) a.g b.g = _
      rw [KPLocalChartTopology.complex_sigmaTwo_eq_one, mul_one]
    have hscalar : Units.map (adeleEval F (Sum.inl w)).toMonoidHom (gaussScalar x) =
        (x (Sum.inl w)).g.det / Units.mk0 ((x (Sum.inl w)).g 0 0) (ha w) := by
      apply Units.ext
      change (if h : (x (Sum.inl w)).g 0 0 = 0 then (1 : w.Completionˣ) else
        (x (Sum.inl w)).g.det / Units.mk0 ((x (Sum.inl w)).g 0 0) h).val = _
      simp only [dif_neg (ha w)]
    have hy : (if h : (gaussCoords x) w 1 = 0 then (1 : w.Completionˣ) else
        Units.mk0 (e.symm ((gaussCoords x) w 1)) (by
          intro h0; apply h; simpa using congrArg e h0)) =
        (Units.mk0 ((x (Sum.inl w)).g 0 0) (ha w))^2 / (x (Sum.inl w)).g.det := by
      have hz' : (gaussCoords x) w 1 = e (((x (Sum.inl w)).g 0 0)^2 / ((x (Sum.inl w)).g.det : w.Completion)) := rfl
      simp only [hz', dif_neg hz]
      apply Units.ext
      simp only [Units.val_mk0, e.symm_apply_apply, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val]
    apply (KPLocalChartTopology.complexCoordinates F ζ hζ w).injective
    apply Prod.ext
    · change (x (Sum.inl w)).g = ((scalarTuple F ζ hζ (gaussScalar x) * groupArchTuple F ζ hζ (gaussCoords x) * finiteTruncate x) (Sum.inl w)).g
      change (x (Sum.inl w)).g = (KPScalarSplitCentral.scalarHom F ζ hζ (Sum.inl w)
        (Units.map (adeleEval F (Sum.inl w)).toMonoidHom (gaussScalar x)) *
          (KPStandardLocalRootLifts.LowerN F ζ hζ (Sum.inl w) (e.symm ((gaussCoords x) w 0)) *
           KPStandardLocalRootLifts.A F ζ hζ (Sum.inl w) _ *
           KPStandardLocalRootLifts.N F ζ hζ (Sum.inl w) (e.symm ((gaussCoords x) w 2))) * 1).g
      rw [mul_one, hscalar, hy]
      have h0 : e.symm ((gaussCoords x) w 0) = (x (Sum.inl w)).g 1 0 / (x (Sum.inl w)).g 0 0 := e.symm_apply_apply _
      have h2 : e.symm ((gaussCoords x) w 2) = (x (Sum.inl w)).g 0 1 / (x (Sum.inl w)).g 0 0 := e.symm_apply_apply _
      rw [h0, h2]
      exact gauss_matrix (x (Sum.inl w)).g (ha w)
    · change (x (Sum.inl w)).epsilon = ((scalarTuple F ζ hζ (gaussScalar x) * groupArchTuple F ζ hζ (gaussCoords x) * finiteTruncate x) (Sum.inl w)).epsilon
      change (x (Sum.inl w)).epsilon = (KPScalarSplitCentral.scalarHom F ζ hζ (Sum.inl w) _ *
          (KPStandardLocalRootLifts.LowerN F ζ hζ (Sum.inl w) _ *
           KPStandardLocalRootLifts.A F ζ hζ (Sum.inl w) _ *
           KPStandardLocalRootLifts.N F ζ hζ (Sum.inl w) _) * 1).epsilon
      simp only [mul_one, hmul, he w]
      change 1 = 1 * (1 * 1 * (1 : rootsOfUnity 3 F))
      simp

 def finiteImageConj (a x : RestrictedCover F ζ hζ) : KPGlobalTorusFunctionData.finitePart F ζ hζ :=
  ⟨rawToG (a⁻¹ * finiteTruncate x * a), by
    apply Subgroup.mem_map.mpr
    refine ⟨a⁻¹ * finiteTruncate x * a, ?_, rfl⟩
    simp only [Subgroup.mem_iInf, MonoidHom.mem_ker]
    intro w
    change (a (Sum.inl w))⁻¹ * 1 * a (Sum.inl w) = 1
    simp⟩

private theorem finiteImageConj_continuous (a : RestrictedCover F ζ hζ) :
    Continuous (finiteImageConj a) := by
  exact (rawToG_continuous.comp ((continuous_const.mul finiteTruncate_continuous).mul continuous_const)).subtype_mk _

private theorem archEntry_continuous (w : InfinitePlace F) (i j : Fin 2) :
    Continuous (fun x : RestrictedCover F ζ hζ => (x (Sum.inl w)).g i j) := by
  have hc := (KPLocalChartTopology.complex_topological_cover F ζ hζ w).2.2.2.1.continuous
  exact (continuous_apply j).comp ((continuous_apply i).comp
    ((Units.continuous_val (M := Matrix (Fin 2) (Fin 2) w.Completion)).comp (hc.comp (RestrictedProduct.continuous_eval _))))

private theorem archDet_continuous (w : InfinitePlace F) :
    Continuous (fun x : RestrictedCover F ζ hζ => ((x (Sum.inl w)).g.det : w.Completion)) := by
  have hc := (KPLocalChartTopology.complex_topological_cover F ζ hζ w).2.2.2.1.continuous
  exact Units.continuous_val.comp (Matrix.GeneralLinearGroup.continuous_det.comp (hc.comp (RestrictedProduct.continuous_eval _)))

private theorem gaussCoords_continuousAt : ContinuousAt (gaussCoords (F := F) (ζ := ζ) (hζ := hζ)) 1 := by
  apply continuousAt_pi.mpr
  intro w
  have he : Continuous (InfinitePlace.Completion.ringEquivComplexOfIsComplex (KPHilbert.infinite_isComplex F ζ hζ w)) :=
    (InfinitePlace.Completion.isometryEquivComplexOfIsComplex (KPHilbert.infinite_isComplex F ζ hζ w)).continuous
  apply continuousAt_pi.mpr
  intro i
  fin_cases i
  · exact he.continuousAt.comp ((archEntry_continuous w 1 0).continuousAt.div (archEntry_continuous w 0 0).continuousAt (by simp))
  · exact he.continuousAt.comp (((archEntry_continuous w 0 0).continuousAt.pow 2).div (archDet_continuous w).continuousAt (by simp))
  · exact he.continuousAt.comp ((archEntry_continuous w 0 1).continuousAt.div (archEntry_continuous w 0 0).continuousAt (by simp))

private theorem gaussCoords_one_mem : gaussCoords (1 : RestrictedCover F ζ hζ) ∈ groupArchDomain F := by
  intro w
  simp [gaussCoords]

private theorem good_arch_eventually : ∀ᶠ x : RestrictedCover F ζ hζ in 𝓝 1,
    (∀ w : InfinitePlace F, (x (Sum.inl w)).g 0 0 ≠ 0) ∧
    (∀ w : InfinitePlace F, (x (Sum.inl w)).epsilon = 1) := by
  have ha : ∀ w : InfinitePlace F, ∀ᶠ x : RestrictedCover F ζ hζ in 𝓝 1, (x (Sum.inl w)).g 0 0 ≠ 0 := by
    intro w
    exact (archEntry_continuous w 0 0).continuousAt.eventually_ne (by simp)
  have he : ∀ w : InfinitePlace F, ∀ᶠ x : RestrictedCover F ζ hζ in 𝓝 1, (x (Sum.inl w)).epsilon = 1 := by
    intro w
    letI : TopologicalSpace (rootsOfUnity 3 F) := ⊥
    letI : DiscreteTopology (rootsOfUnity 3 F) := discreteTopology_bot _
    have hi : IsInducing (KPLocalChartTopology.complexCoordinates F ζ hζ w) := ⟨rfl⟩
    have hc : Continuous (fun x : RestrictedCover F ζ hζ => (x (Sum.inl w)).epsilon) :=
      continuous_snd.comp (hi.continuous.comp (RestrictedProduct.continuous_eval _))
    exact hc.continuousAt.eventually ((isOpen_discrete ({1} : Set (rootsOfUnity 3 F))).mem_nhds (by rfl))
  exact (Filter.eventually_all.mpr ha).and (Filter.eventually_all.mpr he)

private theorem rawToG_gauss (x : RestrictedCover F ζ hζ)
    (ha : ∀ w : InfinitePlace F, (x (Sum.inl w)).g 0 0 ≠ 0)
    (he : ∀ w : InfinitePlace F, (x (Sum.inl w)).epsilon = 1) :
    rawToG x = groupArchChart F ζ hζ (gaussCoords x) * rawToG (finiteTruncate x) := by
  have hs : rawToG (scalarTuple F ζ hζ (gaussScalar x)) = 1 := by
    apply (QuotientGroup.eq_one_iff _).mpr
    exact ⟨gaussScalar x, rfl⟩
  calc
    rawToG x = rawToG (scalarTuple F ζ hζ (gaussScalar x) * groupArchTuple F ζ hζ (gaussCoords x) * finiteTruncate x) := congrArg rawToG (gauss_decomposition x ha he)
    _ = _ := by rw [map_mul, map_mul, hs, one_mul]; rfl

set_option maxHeartbeats 800000 in

private theorem scalar_raw_continuousAt_one
    (P : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
    (f : InducedLevel F ζ hζ P J) (a : RestrictedCover F ζ hζ) :
    ContinuousAt (fun x : RestrictedCover F ζ hζ => (f.val.val (rawToG (x * a))).val.val 1) 1 := by
  have hc := (f.property.1 (rawToG a)).continuousOn.continuousAt
    ((groupArchDomain_open F).mem_nhds (gaussCoords_one_mem (ζ := ζ) (hζ := hζ)))
  have hc' : ContinuousAt (fun x : RestrictedCover F ζ hζ =>
      (f.val.val (groupArchChart F ζ hζ (gaussCoords x) * rawToG a)).val.val 1) 1 :=
    hc.comp gaussCoords_continuousAt
  apply hc'.congr_of_eventuallyEq
  have hj : ∀ᶠ x : RestrictedCover F ζ hζ in 𝓝 1, finiteImageConj a x ∈ J.toOpenSubgroup := by
    apply (finiteImageConj_continuous a).continuousAt.eventually
    apply J.toOpenSubgroup.isOpen.mem_nhds
    have hi : finiteImageConj a 1 = 1 := by
      apply Subtype.ext
      change rawToG (a⁻¹ * finiteTruncate 1 * a) = 1
      have htr : finiteTruncate (1 : RestrictedCover F ζ hζ) = 1 := by
        ext v; cases v <;> rfl
      rw [htr, mul_one, inv_mul_cancel, map_one]
    rw [hi]
    exact J.toOpenSubgroup.one_mem
  filter_upwards [good_arch_eventually, hj] with x hx hjx
  have hlev : rawToG (a⁻¹ * finiteTruncate x * a) ∈ KPGlobalTorusFunctionData.globalLevel F ζ hζ J := by
    apply Subgroup.mem_map.mpr
    exact ⟨finiteImageConj a x, hjx, rfl⟩
  have heq : rawToG (x * a) = (groupArchChart F ζ hζ (gaussCoords x) * rawToG a) *
      rawToG (a⁻¹ * finiteTruncate x * a) := by
    rw [map_mul, rawToG_gauss x hx.1 hx.2]
    simp only [map_mul, map_inv]
    group
  rw [heq, f.property.2 _ ⟨_, hlev⟩]

private theorem scalar_raw_continuous
    (P : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
    (f : InducedLevel F ζ hζ P J) :
    Continuous (fun x : RestrictedCover F ζ hζ => (f.val.val (rawToG x)).val.val 1) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  have hc0 := scalar_raw_continuousAt_one P J f a
  have hc1 : ContinuousAt (fun x : RestrictedCover F ζ hζ => x * a⁻¹) a :=
    (continuous_id.mul continuous_const).continuousAt
  have hc := (show ContinuousAt (fun x : RestrictedCover F ζ hζ => (f.val.val (rawToG (x * a))).val.val 1) ((fun x : RestrictedCover F ζ hζ => x * a⁻¹) a) by simpa using hc0).comp (f := fun x : RestrictedCover F ζ hζ => x * a⁻¹) (x := a) hc1
  simpa only [Function.comp_def, inv_mul_cancel_right] using hc

theorem inducedLevel_scalar_continuous
    (P : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
    (f : KPGlobalTorusBorelTwistCompatibility.InducedLevel F ζ hζ P J) :
    Continuous (fun g : KPGlobalTorusFunctionData.G F ζ hζ =>
      (f.val.val g).val.val 1) := by
  have hq : IsQuotientMap (rawToG (F := F) (ζ := ζ) (hζ := hζ)) :=
    (QuotientGroup.isQuotientMap_mk (splitScalarSubgroup F ζ hζ)).comp
      (QuotientGroup.isQuotientMap_mk (M F ζ hζ))
  exact hq.continuous_iff.mpr (scalar_raw_continuous P J f)

end DedekindZetaZeroFree.KPMsResidualTailRestoration.OutgoingTailL2.AngularBound

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.FiniteFactorAveraging
section






noncomputable section

set_option maxHeartbeats 1200000

set_option backward.isDefEq.respectTransparency false

open scoped Classical NumberField Topology

open MeasureTheory

namespace DedekindZetaZeroFree.KPMsRationalCompactCrossPairingProof.ScalarFiniteAverage

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}

abbrev Level (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12) := KPGlobalTorusFunctionData.FiniteLevel F ζ hζ

abbrev CompactGroup (U : Level F ζ hζ) := U.toOpenSubgroup.toSubgroup

instance (U : Level F ζ hζ) : CompactSpace (CompactGroup U) :=
  isCompact_iff_compactSpace.mp U.isCompact

instance (U : Level F ζ hζ) : MeasurableSpace (CompactGroup U) := borel _

instance (U : Level F ζ hζ) : BorelSpace (CompactGroup U) := ⟨rfl⟩

def haar (U : Level F ζ hζ) : Measure (CompactGroup U) :=
  Measure.haarMeasure (⟨⟨Set.univ, isCompact_univ⟩, by simp⟩ : TopologicalSpace.PositiveCompacts _)

instance (U : Level F ζ hζ) : (haar U).IsHaarMeasure := by unfold haar; infer_instance

instance (U : Level F ζ hζ) : IsProbabilityMeasure (haar U) := by
  constructor
  exact Measure.haarMeasure_self

end DedekindZetaZeroFree.KPMsRationalCompactCrossPairingProof.ScalarFiniteAverage

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.CompactPicture.RationalPeriodizationPairingData
section











noncomputable section
open scoped Classical NumberField ENNReal NNReal Topology
open MeasureTheory

namespace DedekindZetaZeroFree.KPMsRationalCompactCrossPairing

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

abbrev G := KPGlobalTorusFunctionData.G F ζ hζ
abbrev E := KPGlobalTorusFunctionData.E F ζ hζ

abbrev Iwasawa := KPGlobalTorusBorelTwistCompatibility.IwasawaData F ζ hζ
abbrev Level := KPGlobalTorusFunctionData.FiniteLevel F ζ hζ

def sourcePolarization (s : ℂ) :=
  KPGlobalTorusBorelTwistCompatibility.twist F ζ hζ
    (KPGlobalTorusBorelTwistCompatibility.rationalModel F ζ hζ) s

def targetExponentPolarization (s : ℂ) :=
  KPGlobalTorusBorelTwistCompatibility.twist F ζ hζ
    (KPGlobalTorusBorelTwistCompatibility.rationalModel F ζ hζ) (-1 / 3 - s)

private theorem projW :
    KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ
      (KPCubicCoverConstruction.adelicW F ζ hζ : G F ζ hζ) =
    QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F)
      (KPAdelicCoverRestrictedProduct.rationalBase F (KPStandardLocalRootLifts.weylSwap F)) := by
  change KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ
    (KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ _) = _
  unfold KPCubicCoverConstruction.adelicW
  rw [KPRationalAdelicSplitting.W_rational]
  exact congrArg (QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F))
    (KPAdelicCoverRestrictedProduct.projection_rationalSection F ζ hζ _)
 theorem wSq :
    (KPCubicCoverConstruction.adelicW F ζ hζ : G F ζ hζ) *
      (KPCubicCoverConstruction.adelicW F ζ hζ : G F ζ hζ) = 1 := by
  change KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ _ *
    KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ _ = _
  rw [← map_mul]
  have hw : KPRationalAdelicSplitting.W F ζ hζ * KPRationalAdelicSplitting.W F ζ hζ = 1 :=
    by simpa [pow_two] using KPRationalAdelicSplitting.W_sq F ζ hζ
  rw [hw, map_one]
theorem adelicW_inv_eq_self_rationalPeriodizationPairingData :
    (KPCubicCoverConstruction.adelicW F ζ hζ : G F ζ hζ)⁻¹ =
      (KPCubicCoverConstruction.adelicW F ζ hζ : G F ζ hζ) :=
  inv_eq_of_mul_eq_one_left (wSq F ζ hζ)
 theorem conjugation_mem (t : E F ζ hζ) :
    (KPCubicCoverConstruction.adelicW F ζ hζ : G F ζ hζ) * t.val *
      (KPCubicCoverConstruction.adelicW F ζ hζ : G F ζ hζ)⁻¹ ∈ E F ζ hζ := by
  obtain ⟨A, ha, h10, h01⟩ := t.property
  let W := KPAdelicCoverRestrictedProduct.rationalBase F (KPStandardLocalRootLifts.weylSwap F)
  refine ⟨W * A * W, ?_, ?_, ?_⟩
  · simp only [map_mul, adelicW_inv_eq_self_rationalPeriodizationPairingData, projW]
    rw [ha]
  · simp [W, KPAdelicCoverRestrictedProduct.rationalBase, KPStandardLocalRootLifts.weylSwap,
      Matrix.mul_apply, Fin.sum_univ_two, h01]
  · simp [W, KPAdelicCoverRestrictedProduct.rationalBase, KPStandardLocalRootLifts.weylSwap,
      Matrix.mul_apply, Fin.sum_univ_two, h10]

def weylTorusConjugation : E F ζ hζ ≃* E F ζ hζ where
  toFun t := ⟨(KPCubicCoverConstruction.adelicW F ζ hζ : G F ζ hζ) * t.val *
      (KPCubicCoverConstruction.adelicW F ζ hζ : G F ζ hζ)⁻¹, conjugation_mem F ζ hζ t⟩
  invFun t := ⟨(KPCubicCoverConstruction.adelicW F ζ hζ : G F ζ hζ) * t.val *
      (KPCubicCoverConstruction.adelicW F ζ hζ : G F ζ hζ)⁻¹, conjugation_mem F ζ hζ t⟩
  left_inv t := by
    apply Subtype.ext
    change (KPCubicCoverConstruction.adelicW F ζ hζ : G F ζ hζ) *
        ((KPCubicCoverConstruction.adelicW F ζ hζ : G F ζ hζ) * t.val *
        (KPCubicCoverConstruction.adelicW F ζ hζ : G F ζ hζ)⁻¹) *
        (KPCubicCoverConstruction.adelicW F ζ hζ : G F ζ hζ)⁻¹ = t.val
    rw [adelicW_inv_eq_self_rationalPeriodizationPairingData]
    simp only [← mul_assoc, wSq, one_mul]
    rw [mul_assoc, wSq, mul_one]
  right_inv t := by
    apply Subtype.ext
    change (KPCubicCoverConstruction.adelicW F ζ hζ : G F ζ hζ) *
        ((KPCubicCoverConstruction.adelicW F ζ hζ : G F ζ hζ) * t.val *
        (KPCubicCoverConstruction.adelicW F ζ hζ : G F ζ hζ)⁻¹) *
        (KPCubicCoverConstruction.adelicW F ζ hζ : G F ζ hζ)⁻¹ = t.val
    rw [adelicW_inv_eq_self_rationalPeriodizationPairingData]
    simp only [← mul_assoc, wSq, one_mul]
    rw [mul_assoc, wSq, mul_one]
  map_mul' t u := by
    apply Subtype.ext
    change (KPCubicCoverConstruction.adelicW F ζ hζ : G F ζ hζ) * (t.val * u.val) *
        (KPCubicCoverConstruction.adelicW F ζ hζ : G F ζ hζ)⁻¹ =
      ((KPCubicCoverConstruction.adelicW F ζ hζ : G F ζ hζ) * t.val *
          (KPCubicCoverConstruction.adelicW F ζ hζ : G F ζ hζ)⁻¹) *
          ((KPCubicCoverConstruction.adelicW F ζ hζ : G F ζ hζ) * u.val *
          (KPCubicCoverConstruction.adelicW F ζ hζ : G F ζ hζ)⁻¹)
    group

theorem weylTorusConjugation_formula (t : E F ζ hζ) :
    (weylTorusConjugation F ζ hζ t).val =
      KPCubicCoverConstruction.adelicW F ζ hζ * t.val *
        (KPCubicCoverConstruction.adelicW F ζ hζ)⁻¹ := by rfl

def weylPolarization (s : ℂ) : KPGlobalTorusFunctionData.Polarization F ζ hζ where
  H := (sourcePolarization F ζ hζ s).H.comap (weylTorusConjugation F ζ hζ).toMonoidHom
  closed := by
    apply (sourcePolarization F ζ hζ s).closed.preimage
    apply Continuous.subtype_mk
    change Continuous (fun t : E F ζ hζ => (weylTorusConjugation F ζ hζ t).val)
    simp_rw [weylTorusConjugation_formula]
    fun_prop
  abelian := by
    intro h k
    apply Subtype.ext
    apply (weylTorusConjugation F ζ hζ).injective
    change weylTorusConjugation F ζ hζ (h.val * k.val) =
      weylTorusConjugation F ζ hζ (k.val * h.val)
    simp only [map_mul]
    exact congrArg Subtype.val ((sourcePolarization F ζ hζ s).abelian
      ⟨weylTorusConjugation F ζ hζ h.val, h.property⟩
      ⟨weylTorusConjugation F ζ hζ k.val, k.property⟩)
  contains_center := by
    intro z hz
    apply (sourcePolarization F ζ hζ s).contains_center
    change weylTorusConjugation F ζ hζ z ∈ Subgroup.center _
    rw [Subgroup.mem_center_iff]
    intro t
    obtain ⟨u, rfl⟩ := (weylTorusConjugation F ζ hζ).surjective t
    exact (map_mul _ _ _).symm.trans ((congrArg (weylTorusConjugation F ζ hζ)
      ((Subgroup.mem_center_iff.mp hz) u)).trans (map_mul _ _ _))
  character := (sourcePolarization F ζ hζ s).character.comp
    ⟨((weylTorusConjugation F ζ hζ).toMonoidHom.comp
      ((sourcePolarization F ζ hζ s).H.comap
        (weylTorusConjugation F ζ hζ).toMonoidHom).subtype).codRestrict
        (sourcePolarization F ζ hζ s).H (fun t => t.property), by
          apply Continuous.subtype_mk
          apply Continuous.subtype_mk
          change Continuous (fun t : (sourcePolarization F ζ hζ s).H.comap
            (weylTorusConjugation F ζ hζ).toMonoidHom =>
              (weylTorusConjugation F ζ hζ t.val).val)
          simp_rw [weylTorusConjugation_formula]
          fun_prop⟩

namespace ActualWeylFibreProof
open _root_.DedekindZetaZeroFree.KPGlobalCenterRationalCharacterExtension.CubeDiagonalProduct renaming diagonalPGL_torusRatio → diagonalPGL_torusRatio
open _root_.DedekindZetaZeroFree.KPGlobalCenterRationalCharacterExtension.CubeDiagonalProduct renaming diagonalPGL_injective → diagonalPGL_injective
open _root_.DedekindZetaZeroFree.KPGlobalCenterRationalCharacterExtension.CubeDiagonalProduct renaming restrictedProjection_eq_diagonal → restrictedProjection_eq_diagonal
open _root_.DedekindZetaZeroFree.KPGlobalTorusBorelTwistCompatibility renaming normPower_mul → normPower_mul
variable {F ζ hζ}
set_option backward.isDefEq.respectTransparency false
theorem diagonalLift_eq_rationalPglA_rationalPeriodizationPairingData (y : KPGlobalTorusFunctionData.Ideles F) :
    KPGlobalCenterRationalCharacter.diagonalLift F ζ hζ y =
      KPRationalAdelicSplitting.pglA F ζ hζ y := by rfl
theorem torusRatio_diagonalLift_rationalPeriodizationPairingData (y : KPGlobalTorusFunctionData.Ideles F) (t : E F ζ hζ)
    (ht : t.val = KPGlobalCenterRationalCharacter.diagonalLift F ζ hζ y) :
    KPGlobalTorusFunctionData.p F ζ hζ t = y := by
  obtain ⟨t', ht', hp'⟩ := KPGlobalCenterRationalCharacterExtension.CubeDiagonalProduct.standard_diagonal_torus_ratio
    F ζ hζ y (KPGlobalCenterRationalCharacter.diagonalTuple F ζ hζ y) (fun _ => rfl)
  have htt : t = t' := Subtype.ext (ht.trans ht'.symm)
  exact htt ▸ hp'
private theorem proj_diagonal (y : KPGlobalTorusFunctionData.Ideles F) :
    KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ
      (KPGlobalCenterRationalCharacter.diagonalLift F ζ hζ y) =
        KPGlobalCubicIdelePairing.diagonalPGL F y := by
  change QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F)
    (KPAdelicCoverRestrictedProduct.restrictedProjection F ζ hζ
      (KPGlobalCenterRationalCharacter.diagonalTuple F ζ hζ y)) = _
  rw [restrictedProjection_eq_diagonal F ζ hζ y
    (KPGlobalCenterRationalCharacter.diagonalTuple F ζ hζ y) (fun _ => rfl)]
  rfl
theorem torusRatio_weylConjugation_inv_rationalPeriodizationPairingData (t : E F ζ hζ) :
    KPGlobalTorusFunctionData.p F ζ hζ (weylTorusConjugation F ζ hζ t) =
      (KPGlobalTorusFunctionData.p F ζ hζ t)⁻¹ := by
  obtain ⟨A, hA, h10, h01⟩ := t.property
  let W := KPAdelicCoverRestrictedProduct.rationalBase F (KPStandardLocalRootLifts.weylSwap F)
  have hW : KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ
      (weylTorusConjugation F ζ hζ t).val =
      QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F) (W * A * W) := by
    rw [weylTorusConjugation_formula]
    change KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ
      ((KPCubicCoverConstruction.adelicW F ζ hζ : G F ζ hζ) * t.val *
        (KPCubicCoverConstruction.adelicW F ζ hζ : G F ζ hζ)⁻¹) = _
    rw [adelicW_inv_eq_self_rationalPeriodizationPairingData]
    simp only [map_mul, projW]
    rw [hA]
  have h10' : (W * A * W) 1 0 = 0 := by
    simp [W, KPAdelicCoverRestrictedProduct.rationalBase, KPStandardLocalRootLifts.weylSwap,
      Matrix.mul_apply, Fin.sum_univ_two, h10, h01]
  have h01' : (W * A * W) 0 1 = 0 := by
    simp [W, KPAdelicCoverRestrictedProduct.rationalBase, KPStandardLocalRootLifts.weylSwap,
      Matrix.mul_apply, Fin.sum_univ_two, h10, h01]
  have h1 := KPGlobalTorusFunctionData.ratio_formula F
    ⟨_, (weylTorusConjugation F ζ hζ t).property⟩ (W * A * W) hW.symm h10' h01'
  have h0 := KPGlobalTorusFunctionData.ratio_formula F ⟨_, t.property⟩ A hA h10 h01
  have he0 : (KPGlobalTorusFunctionData.diagonal_entries_units F (W * A * W) h10' h01').1.unit =
      (KPGlobalTorusFunctionData.diagonal_entries_units F A h10 h01).2.unit := by
    apply Units.ext
    simp only [IsUnit.unit_spec]
    simp [W, KPAdelicCoverRestrictedProduct.rationalBase, KPStandardLocalRootLifts.weylSwap,
      Matrix.mul_apply, Fin.sum_univ_two]
  have he1 : (KPGlobalTorusFunctionData.diagonal_entries_units F (W * A * W) h10' h01').2.unit =
      (KPGlobalTorusFunctionData.diagonal_entries_units F A h10 h01).1.unit := by
    apply Units.ext
    simp only [IsUnit.unit_spec]
    simp [W, KPAdelicCoverRestrictedProduct.rationalBase, KPStandardLocalRootLifts.weylSwap,
      Matrix.mul_apply, Fin.sum_univ_two]
  change (((KPGlobalTorusFunctionData.p F ζ hζ (weylTorusConjugation F ζ hζ t)) : KPGlobalTorusFunctionData.Adeles F)) = (KPGlobalTorusFunctionData.diagonal_entries_units F (W * A * W) h10' h01').1.unit.val * (KPGlobalTorusFunctionData.diagonal_entries_units F (W * A * W) h10' h01').2.unit⁻¹.val at h1
  apply Units.ext
  rw [h1, he0, he1]
  have hu : KPGlobalTorusFunctionData.p F ζ hζ t =
      (KPGlobalTorusFunctionData.diagonal_entries_units F A h10 h01).1.unit *
      (KPGlobalTorusFunctionData.diagonal_entries_units F A h10 h01).2.unit⁻¹ := Units.ext h0
  rw [hu]
  simp [mul_comm]
theorem weylConjugation_diagonalLift_inv_rationalPeriodizationPairingData (y : KPGlobalTorusFunctionData.Ideles F)
    (t : E F ζ hζ) (ht : t.val = KPGlobalCenterRationalCharacter.diagonalLift F ζ hζ y) :
    (weylTorusConjugation F ζ hζ t).val =
      KPGlobalCenterRationalCharacter.diagonalLift F ζ hζ y⁻¹ := by
  rw [weylTorusConjugation_formula]
  change (KPRationalAdelicSplitting.pglW F ζ hζ * t.val) *
    (KPRationalAdelicSplitting.pglW F ζ hζ)⁻¹ = _
  rw [ht, diagonalLift_eq_rationalPglA_rationalPeriodizationPairingData, KPRationalAdelicSplitting.quotient_weyl_diagonal]
  simp only [mul_assoc, mul_inv_cancel, mul_one]
  rfl
private theorem weyl_root (ε : rootsOfUnity 3 F) :
    weylTorusConjugation F ζ hζ (KPGlobalCenterRationalCharacter.centralRoot F ζ hζ ε).val =
      (KPGlobalCenterRationalCharacter.centralRoot F ζ hζ ε).val := by
  apply Subtype.ext
  rw [weylTorusConjugation_formula, KPGlobalCenterRationalCharacter.centralRoot_formula]
  have hc := KPAdelicCoverRestrictedProduct.pglCentralInjection_central F ζ hζ
    (show KPAdelicCoverRestrictedProduct.pglCentralInjection F ζ hζ ε ∈
      (KPAdelicCoverRestrictedProduct.pglCentralInjection F ζ hζ).range from ⟨ε, rfl⟩)
  rw [(Subgroup.mem_center_iff.mp hc _), mul_assoc]
  change _ * ((KPCubicCoverConstruction.adelicW F ζ hζ : G F ζ hζ) *
    (KPCubicCoverConstruction.adelicW F ζ hζ : G F ζ hζ)⁻¹) = _
  rw [mul_inv_cancel, mul_one]
private theorem center_decomp (z : KPGlobalTorusFunctionData.Z F ζ hζ) :
    ∃ (ε : rootsOfUnity 3 F) (y : CubicCharacters.cubes (KPGlobalTorusFunctionData.Ideles F)),
      z = KPGlobalCenterRationalCharacter.centralRoot F ζ hζ ε *
        KPGlobalCenterRationalCharacter.cubeLift F ζ hζ y := by
  have hp : KPGlobalTorusFunctionData.p F ζ hζ z.val ∈
      CubicCharacters.cubes (KPGlobalTorusFunctionData.Ideles F) := by
    rw [← Subgroup.mem_comap,
      ← KPGlobalCenterRationalCharacterExtension.CubeDiagonalProduct.covered_torus_center_eq_cubes]
    exact z.property
  let y : CubicCharacters.cubes (KPGlobalTorusFunctionData.Ideles F) := ⟨_, hp⟩
  let c := KPGlobalCenterRationalCharacter.cubeLift F ζ hζ y
  have he : KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ z.val.val =
      KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ c.val.val := by
    rw [KPGlobalCenterRationalCharacter.cubeLift_formula, proj_diagonal]
    exact (diagonalPGL_torusRatio F
      ⟨KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ z.val.val, z.val.property⟩).symm
  have hk : z.val.val * c.val.val⁻¹ ∈
      (KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, he, mul_inv_cancel]
  rw [← KPAdelicCoverRestrictedProduct.pglCentralInjection_kernel] at hk
  obtain ⟨ε, hε⟩ := hk
  refine ⟨ε, y, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  change z.val.val = _ * c.val.val
  rw [KPGlobalCenterRationalCharacter.centralRoot_formula, hε]
  group
private theorem weyl_rational (a : Fˣ) :
    weylTorusConjugation F ζ hζ (KPGlobalTorusFunctionData.s F ζ hζ a) =
      KPGlobalTorusFunctionData.s F ζ hζ a⁻¹ := by
  apply Subtype.ext
  rw [weylTorusConjugation_formula]
  change KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
    (KPRationalAdelicSplitting.W F ζ hζ) *
    KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
      (KPAdelicCoverRestrictedProduct.rationalHom F ζ hζ (KPGlobalTorusFunctionData.rationalDiagonal F a)) *
    (KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
      (KPRationalAdelicSplitting.W F ζ hζ))⁻¹ = _
  have hs (a : Fˣ) : (KPGlobalTorusFunctionData.s F ζ hζ a).val =
      KPRationalAdelicSplitting.pglA F ζ hζ
        (Units.map (algebraMap F (KPGlobalTorusFunctionData.Adeles F)).toMonoidHom a) := by
    exact (congrArg (KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ)
      (KPRationalAdelicSplitting.A_rational F ζ hζ a)).symm
  change (KPCubicCoverConstruction.adelicW F ζ hζ : G F ζ hζ) *
    (KPGlobalTorusFunctionData.s F ζ hζ a).val *
    (KPCubicCoverConstruction.adelicW F ζ hζ : G F ζ hζ)⁻¹ = _
  rw [hs]
  change KPRationalAdelicSplitting.pglW F ζ hζ * _ *
    (KPRationalAdelicSplitting.pglW F ζ hζ)⁻¹ = _
  rw [KPRationalAdelicSplitting.quotient_weyl_diagonal]
  simp only [mul_assoc, mul_inv_cancel, mul_one]
  rw [hs, map_inv]
theorem weylConjugation_mem_rationalCenter_iff_rationalPeriodizationPairingData (t : E F ζ hζ) :
    weylTorusConjugation F ζ hζ t ∈ KPGlobalCenterRationalCharacter.R F ζ hζ ↔
      t ∈ KPGlobalCenterRationalCharacter.R F ζ hζ := by
  rw [KPGlobalCenterRationalCharacter.R_eq_principal_preimage,
    Subgroup.mem_comap, MonoidHom.comp_apply, torusRatio_weylConjugation_inv_rationalPeriodizationPairingData, map_inv, Subgroup.inv_mem_iff,
    ← MonoidHom.comp_apply, ← Subgroup.mem_comap]
 def weylCenter (z : KPGlobalTorusFunctionData.Z F ζ hζ) :
    KPGlobalTorusFunctionData.Z F ζ hζ :=
  ⟨weylTorusConjugation F ζ hζ z.val, by
    rw [Subgroup.mem_center_iff]
    intro t
    obtain ⟨u, rfl⟩ := (weylTorusConjugation F ζ hζ).surjective t
    exact (map_mul _ _ _).symm.trans ((congrArg (weylTorusConjugation F ζ hζ)
      ((Subgroup.mem_center_iff.mp z.property) u)).trans (map_mul _ _ _))⟩
private theorem weylCenter_mul (z c : KPGlobalTorusFunctionData.Z F ζ hζ) :
    weylCenter (z * c) = weylCenter z * weylCenter c := Subtype.ext (map_mul _ _ _)
private theorem weylCenter_cube (y : CubicCharacters.cubes (KPGlobalTorusFunctionData.Ideles F)) :
    weylCenter (KPGlobalCenterRationalCharacter.cubeLift F ζ hζ y) =
      KPGlobalCenterRationalCharacter.cubeLift F ζ hζ y⁻¹ := by
  apply Subtype.ext
  apply Subtype.ext
  exact (weylConjugation_diagonalLift_inv_rationalPeriodizationPairingData y.val _ (KPGlobalCenterRationalCharacter.cubeLift_formula F ζ hζ y)).trans
    (KPGlobalCenterRationalCharacter.cubeLift_formula F ζ hζ y⁻¹).symm
theorem positiveComplex_sixthPower_eq_normPower_rationalPeriodizationPairingData (t : E F ζ hζ) :
    (KPGlobalCenterRationalCharacter.positiveComplex
      (KPGlobalCenterRationalCharacter.sixthPower (KPGlobalTorusFunctionData.delta F ζ hζ t)) : ℂ) =
      KPGlobalTorusBorelTwistCompatibility.normPower F ζ hζ (1 / 6) t := by
  have hp : 0 < (((KPGlobalTorusFunctionData.delta F ζ hζ t : ℝ≥0) : ℝ)) := by
    exact NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Units.ne_zero _))
  change (((((KPGlobalTorusFunctionData.delta F ζ hζ t : ℝ≥0) : ℝ)) ^ (1 / 6 : ℝ) : ℝ) : ℂ) = _
  rw [Real.rpow_def_of_pos hp, Complex.ofReal_exp]
  unfold KPGlobalTorusBorelTwistCompatibility.normPower
  congr 1
  push_cast
  ring
private theorem normPower_weyl (s : ℂ) (t : E F ζ hζ) :
    KPGlobalTorusBorelTwistCompatibility.normPower F ζ hζ s (weylTorusConjugation F ζ hζ t) =
      KPGlobalTorusBorelTwistCompatibility.normPower F ζ hζ (-s) t := by
  unfold KPGlobalTorusBorelTwistCompatibility.normPower KPGlobalTorusFunctionData.delta
  change Complex.exp (s * (Real.log (((KPGlobalTorusFunctionData.ideleAbs F
    (KPGlobalTorusFunctionData.p F ζ hζ (weylTorusConjugation F ζ hζ t)) : ℝ≥0) : ℝ)) : ℂ)) = _
  rw [torusRatio_weylConjugation_inv_rationalPeriodizationPairingData, map_inv]
  simp only [Units.val_inv_eq_inv_val, NNReal.coe_inv, Real.log_inv, Complex.ofReal_neg]
  simp only [MonoidHom.comp_apply]
  congr 1
  ring
private theorem omega_weyl (z : KPGlobalTorusFunctionData.Z F ζ hζ) :
    (KPGlobalCenterRationalCharacter.omegaA F ζ hζ (weylCenter z) : ℂ) =
      (KPGlobalCenterRationalCharacter.omegaA F ζ hζ z : ℂ) *
        KPGlobalTorusBorelTwistCompatibility.normPower F ζ hζ (-1 / 3) z.val := by
  obtain ⟨ε, y, rfl⟩ := center_decomp z
  rw [weylCenter_mul]
  have hr : weylCenter (KPGlobalCenterRationalCharacter.centralRoot F ζ hζ ε) =
      KPGlobalCenterRationalCharacter.centralRoot F ζ hζ ε := Subtype.ext (weyl_root ε)
  rw [hr, weylCenter_cube, map_mul, map_mul,
    KPGlobalCenterRationalCharacter.omegaA_cube, KPGlobalCenterRationalCharacter.omegaA_cube]
  simp only [Subgroup.coe_mul]
  rw [normPower_mul]
  have hroot : KPGlobalTorusBorelTwistCompatibility.normPower F ζ hζ (-1 / 3)
      (KPGlobalCenterRationalCharacter.centralRoot F ζ hζ ε).val = 1 := by

    have hp : KPGlobalTorusFunctionData.p F ζ hζ
      (KPGlobalCenterRationalCharacter.centralRoot F ζ hζ ε).val = 1 := by
      apply diagonalPGL_injective F
      rw [map_one]
      have he := diagonalPGL_torusRatio F
        ⟨KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ
          (KPGlobalCenterRationalCharacter.centralRoot F ζ hζ ε).val.val,
          (KPGlobalCenterRationalCharacter.centralRoot F ζ hζ ε).val.property⟩
      change KPGlobalCubicIdelePairing.diagonalPGL F (KPGlobalTorusFunctionData.p F ζ hζ
        (KPGlobalCenterRationalCharacter.centralRoot F ζ hζ ε).val) =
        KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ
          (KPGlobalCenterRationalCharacter.centralRoot F ζ hζ ε).val.val at he
      rw [he, KPGlobalCenterRationalCharacter.centralRoot_formula]
      exact MonoidHom.mem_ker.mp (KPAdelicCoverRestrictedProduct.pglCentralInjection_kernel F ζ hζ ▸
        (show KPAdelicCoverRestrictedProduct.pglCentralInjection F ζ hζ ε ∈
          (KPAdelicCoverRestrictedProduct.pglCentralInjection F ζ hζ).range from ⟨ε, rfl⟩))
    simp [KPGlobalTorusBorelTwistCompatibility.normPower, KPGlobalTorusFunctionData.delta, hp]
  have hp (y : CubicCharacters.cubes (KPGlobalTorusFunctionData.Ideles F)) :
      (KPGlobalCenterRationalCharacter.positiveComplex
        (KPGlobalCenterRationalCharacter.sixthPower (KPGlobalTorusFunctionData.ideleAbs F y.val)) : ℂ) =
        KPGlobalTorusBorelTwistCompatibility.normPower F ζ hζ (1 / 6)
          (KPGlobalCenterRationalCharacter.cubeLift F ζ hζ y).val := by
    have he := positiveComplex_sixthPower_eq_normPower_rationalPeriodizationPairingData (KPGlobalCenterRationalCharacter.cubeLift F ζ hζ y).val
    change _ = _ at he
    simpa only [KPGlobalTorusFunctionData.delta, MonoidHom.comp_apply,
      torusRatio_diagonalLift_rationalPeriodizationPairingData y.val _ (KPGlobalCenterRationalCharacter.cubeLift_formula F ζ hζ y)] using he
  simp only [Units.val_mul, hroot, one_mul, hp]
  have hw := normPower_weyl (1 / 6) (KPGlobalCenterRationalCharacter.cubeLift F ζ hζ y).val
  change KPGlobalTorusBorelTwistCompatibility.normPower F ζ hζ (1 / 6)
    (weylCenter (KPGlobalCenterRationalCharacter.cubeLift F ζ hζ y)).val = _ at hw
  rw [weylCenter_cube] at hw
  rw [hw, mul_assoc]
  congr 1
  unfold KPGlobalTorusBorelTwistCompatibility.normPower
  rw [← Complex.exp_add]
  congr 1
  ring
theorem lambdaR_weylConjugation_inverseCubeNorm_rationalPeriodizationPairingData (t : KPGlobalCenterRationalCharacter.R F ζ hζ) :
    (KPGlobalCenterRationalCharacter.lambdaR F ζ hζ
      ⟨weylTorusConjugation F ζ hζ t.val, (weylConjugation_mem_rationalCenter_iff_rationalPeriodizationPairingData t.val).2 t.property⟩ : ℂ) =
      (KPGlobalCenterRationalCharacter.lambdaR F ζ hζ t : ℂ) *
        KPGlobalTorusBorelTwistCompatibility.normPower F ζ hζ (-1 / 3) t.val := by
  obtain ⟨a, z, hz⟩ := (KPGlobalCenterRationalCharacter.R_eq_product F ζ hζ t.val).mp t.property
  have hw : KPGlobalTorusFunctionData.s F ζ hζ a⁻¹ * (weylCenter z).val =
      weylTorusConjugation F ζ hζ t.val := by
    rw [← hz, map_mul, weyl_rational]
    rfl
  rw [KPGlobalCenterRationalCharacter.lambdaR_formula F ζ hζ _ a⁻¹ (weylCenter z) hw,
    KPGlobalCenterRationalCharacter.lambdaR_formula F ζ hζ t a z hz, omega_weyl]
  rw [← hz, normPower_mul]
  have hr : KPGlobalTorusBorelTwistCompatibility.normPower F ζ hζ (-1 / 3)
      (KPGlobalTorusFunctionData.s F ζ hζ a) = 1 := by
    simp [KPGlobalTorusBorelTwistCompatibility.normPower,
      KPGlobalTorusBorelTwistCompatibility.delta_rational]
  rw [hr, one_mul]
end ActualWeylFibreProof

theorem actual_weyl_fibre (s : ℂ) :
    weylPolarization F ζ hζ s = targetExponentPolarization F ζ hζ s := by
  open ActualWeylFibreProof in
    have hh : (weylPolarization F ζ hζ s).H = (targetExponentPolarization F ζ hζ s).H := by
      ext t
      exact weylConjugation_mem_rationalCenter_iff_rationalPeriodizationPairingData t
    have hc : ∀ (t : (weylPolarization F ζ hζ s).H),
        (weylPolarization F ζ hζ s).character t =
        (targetExponentPolarization F ζ hζ s).character ⟨t.val, hh ▸ t.property⟩ := by
      intro t
      have htR : t.val ∈ KPGlobalCenterRationalCharacter.R F ζ hζ := (weylConjugation_mem_rationalCenter_iff_rationalPeriodizationPairingData t.val).1 t.property
      apply Units.ext
      change (KPGlobalCenterRationalCharacter.lambdaR F ζ hζ
        ⟨weylTorusConjugation F ζ hζ t.val, t.property⟩ : ℂ) *
        KPGlobalTorusBorelTwistCompatibility.normPower F ζ hζ s
          (weylTorusConjugation F ζ hζ t.val) =
        (KPGlobalCenterRationalCharacter.lambdaR F ζ hζ
          ⟨t.val, htR⟩ : ℂ) *
          KPGlobalTorusBorelTwistCompatibility.normPower F ζ hζ (-1 / 3 - s) t.val
      rw [lambdaR_weylConjugation_inverseCubeNorm_rationalPeriodizationPairingData ⟨t.val, htR⟩, normPower_weyl, mul_assoc]
      congr 1
      unfold KPGlobalTorusBorelTwistCompatibility.normPower
      rw [← Complex.exp_add]
      congr 1
      ring
    generalize hp : weylPolarization F ζ hζ s = P at hh hc ⊢
    generalize hq : targetExponentPolarization F ζ hζ s = Q at hh hc ⊢
    cases P with
    | mk H closed abelian contains character =>
      cases Q with
      | mk H' closed' abelian' contains' character' =>
        dsimp only at hh
        cases hh
        have he : character = character' := by
          ext t
          exact congrArg Units.val (hc t)
        cases he
        rfl

abbrev targetPolarization (s : ℂ) := weylPolarization F ζ hζ s

abbrev Source (s : ℂ) := KPGlobalTorusFunctionData.BorelFunctions F ζ hζ
  (sourcePolarization F ζ hζ s)

abbrev NormOne (D : Iwasawa F ζ hζ) :=
  {g : G F ζ hζ // KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ D g = 1}

def angularRelation (D : Iwasawa F ζ hζ) (U : Level F ζ hζ)
    (g g' : NormOne F ζ hζ D) : Prop :=
  ∃ (y : Fˣ) (x : KPGlobalTorusFunctionData.Adeles F)
      (u : KPGlobalTorusFunctionData.globalLevel F ζ hζ U),
    g'.val = ((KPGlobalTorusFunctionData.s F ζ hζ y).val *
      KPGlobalTorusFunctionData.N F ζ hζ x) * g.val * u.val

def angularSetoid (D : Iwasawa F ζ hζ) (U : Level F ζ hζ) :
    Setoid (NormOne F ζ hζ D) where
  r := Relation.EqvGen (angularRelation F ζ hζ D U)
  iseqv := ⟨Relation.EqvGen.refl, fun h => Relation.EqvGen.symm _ _ h,
    fun h k => Relation.EqvGen.trans _ _ _ h k⟩

abbrev Omega (D : Iwasawa F ζ hζ) (U : Level F ζ hζ) :=
  Quotient (angularSetoid F ζ hζ D U)

instance (D : Iwasawa F ζ hζ) (U : Level F ζ hζ) :
    MeasurableSpace (Omega F ζ hζ D U) := borel _

def fullAngularSetoid (D : Iwasawa F ζ hζ) : Setoid (NormOne F ζ hζ D) where
  r := Relation.EqvGen (fun g g' => ∃ (y : Fˣ)
    (x : KPGlobalTorusFunctionData.Adeles F),
    g'.val = ((KPGlobalTorusFunctionData.s F ζ hζ y).val *
      KPGlobalTorusFunctionData.N F ζ hζ x) * g.val)
  iseqv := ⟨Relation.EqvGen.refl, fun h => Relation.EqvGen.symm _ _ h,
    fun h k => Relation.EqvGen.trans _ _ _ h k⟩

abbrev FullOmega (D : Iwasawa F ζ hζ) := Quotient (fullAngularSetoid F ζ hζ D)

instance (D : Iwasawa F ζ hζ) : MeasurableSpace (FullOmega F ζ hζ D) := borel _

end DedekindZetaZeroFree.KPMsRationalCompactCrossPairing

end

section

noncomputable section
open scoped Classical NumberField ENNReal NNReal Topology
open MeasureTheory

namespace DedekindZetaZeroFree.KPMsRationalCompactCrossPairing

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

abbrev ModelData := KPGlobalTorusPeriodizationInverse.ModelData F ζ hζ

 theorem wInv :
    (KPCubicCoverConstruction.adelicW F ζ hζ : G F ζ hζ)⁻¹ =
      (KPCubicCoverConstruction.adelicW F ζ hζ : G F ζ hζ) :=
  inv_eq_of_mul_eq_one_left (wSq F ζ hζ)

theorem weylTorusConjugation_transport
    (t : KPGlobalEisensteinData.weylBorel (KPGlobalTorusFunctionData.torus F ζ hζ)
      (KPCubicCoverConstruction.adelicW F ζ hζ)) :
    (weylTorusConjugation F ζ hζ ⟨t.val, by
      have hu := conjugation_mem F ζ hζ
        (KPGlobalEisensteinData.weylToBorel (KPGlobalTorusFunctionData.torus F ζ hζ)
          (KPCubicCoverConstruction.adelicW F ζ hζ) t)
      change (KPCubicCoverConstruction.adelicW F ζ hζ : G F ζ hζ) *
        ((KPCubicCoverConstruction.adelicW F ζ hζ : G F ζ hζ) * t.val *
          (KPCubicCoverConstruction.adelicW F ζ hζ : G F ζ hζ)⁻¹) *
        (KPCubicCoverConstruction.adelicW F ζ hζ : G F ζ hζ)⁻¹ ∈ _ at hu
      rw [wInv] at hu
      simp only [← mul_assoc, wSq, one_mul] at hu
      rw [mul_assoc, wSq, mul_one] at hu
      exact hu⟩) =
      KPGlobalEisensteinData.weylToBorel (KPGlobalTorusFunctionData.torus F ζ hζ)
        (KPCubicCoverConstruction.adelicW F ζ hζ) t := by rfl

namespace ActualWeylFibreProof
open _root_.DedekindZetaZeroFree.KPGlobalCenterRationalCharacterExtension.CubeDiagonalProduct renaming diagonalPGL_torusRatio → diagonalPGL_torusRatio
open _root_.DedekindZetaZeroFree.KPGlobalCenterRationalCharacterExtension.CubeDiagonalProduct renaming diagonalPGL_injective → diagonalPGL_injective
open _root_.DedekindZetaZeroFree.KPGlobalCenterRationalCharacterExtension.CubeDiagonalProduct renaming restrictedProjection_eq_diagonal → restrictedProjection_eq_diagonal
open _root_.DedekindZetaZeroFree.KPGlobalTorusBorelTwistCompatibility renaming normPower_mul → normPower_mul
variable {F ζ hζ}
set_option backward.isDefEq.respectTransparency false
 theorem diagonal_eq_pglA (y : KPGlobalTorusFunctionData.Ideles F) :
    KPGlobalCenterRationalCharacter.diagonalLift F ζ hζ y =
      KPRationalAdelicSplitting.pglA F ζ hζ y := by rfl
 theorem p_diagonal (y : KPGlobalTorusFunctionData.Ideles F) (t : E F ζ hζ)
    (ht : t.val = KPGlobalCenterRationalCharacter.diagonalLift F ζ hζ y) :
    KPGlobalTorusFunctionData.p F ζ hζ t = y := by
  obtain ⟨t', ht', hp'⟩ := KPGlobalCenterRationalCharacterExtension.CubeDiagonalProduct.standard_diagonal_torus_ratio
    F ζ hζ y (KPGlobalCenterRationalCharacter.diagonalTuple F ζ hζ y) (fun _ => rfl)
  have htt : t = t' := Subtype.ext (ht.trans ht'.symm)
  exact htt ▸ hp'

 theorem p_weyl (t : E F ζ hζ) :
    KPGlobalTorusFunctionData.p F ζ hζ (weylTorusConjugation F ζ hζ t) =
      (KPGlobalTorusFunctionData.p F ζ hζ t)⁻¹ := by
  obtain ⟨A, hA, h10, h01⟩ := t.property
  let W := KPAdelicCoverRestrictedProduct.rationalBase F (KPStandardLocalRootLifts.weylSwap F)
  have hW : KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ
      (weylTorusConjugation F ζ hζ t).val =
      QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F) (W * A * W) := by
    rw [weylTorusConjugation_formula]
    change KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ
      ((KPCubicCoverConstruction.adelicW F ζ hζ : G F ζ hζ) * t.val *
        (KPCubicCoverConstruction.adelicW F ζ hζ : G F ζ hζ)⁻¹) = _
    rw [wInv]
    simp only [map_mul, projW]
    rw [hA]
  have h10' : (W * A * W) 1 0 = 0 := by
    simp [W, KPAdelicCoverRestrictedProduct.rationalBase, KPStandardLocalRootLifts.weylSwap,
      Matrix.mul_apply, Fin.sum_univ_two, h10, h01]
  have h01' : (W * A * W) 0 1 = 0 := by
    simp [W, KPAdelicCoverRestrictedProduct.rationalBase, KPStandardLocalRootLifts.weylSwap,
      Matrix.mul_apply, Fin.sum_univ_two, h10, h01]
  have h1 := KPGlobalTorusFunctionData.ratio_formula F
    ⟨_, (weylTorusConjugation F ζ hζ t).property⟩ (W * A * W) hW.symm h10' h01'
  have h0 := KPGlobalTorusFunctionData.ratio_formula F ⟨_, t.property⟩ A hA h10 h01
  have he0 : (KPGlobalTorusFunctionData.diagonal_entries_units F (W * A * W) h10' h01').1.unit =
      (KPGlobalTorusFunctionData.diagonal_entries_units F A h10 h01).2.unit := by
    apply Units.ext
    simp only [IsUnit.unit_spec]
    simp [W, KPAdelicCoverRestrictedProduct.rationalBase, KPStandardLocalRootLifts.weylSwap,
      Matrix.mul_apply, Fin.sum_univ_two]
  have he1 : (KPGlobalTorusFunctionData.diagonal_entries_units F (W * A * W) h10' h01').2.unit =
      (KPGlobalTorusFunctionData.diagonal_entries_units F A h10 h01).1.unit := by
    apply Units.ext
    simp only [IsUnit.unit_spec]
    simp [W, KPAdelicCoverRestrictedProduct.rationalBase, KPStandardLocalRootLifts.weylSwap,
      Matrix.mul_apply, Fin.sum_univ_two]
  change (((KPGlobalTorusFunctionData.p F ζ hζ (weylTorusConjugation F ζ hζ t)) : KPGlobalTorusFunctionData.Adeles F)) = (KPGlobalTorusFunctionData.diagonal_entries_units F (W * A * W) h10' h01').1.unit.val * (KPGlobalTorusFunctionData.diagonal_entries_units F (W * A * W) h10' h01').2.unit⁻¹.val at h1
  apply Units.ext
  rw [h1, he0, he1]
  have hu : KPGlobalTorusFunctionData.p F ζ hζ t =
      (KPGlobalTorusFunctionData.diagonal_entries_units F A h10 h01).1.unit *
      (KPGlobalTorusFunctionData.diagonal_entries_units F A h10 h01).2.unit⁻¹ := Units.ext h0
  rw [hu]
  simp [mul_comm]
 theorem weyl_diagonal (y : KPGlobalTorusFunctionData.Ideles F)
    (t : E F ζ hζ) (ht : t.val = KPGlobalCenterRationalCharacter.diagonalLift F ζ hζ y) :
    (weylTorusConjugation F ζ hζ t).val =
      KPGlobalCenterRationalCharacter.diagonalLift F ζ hζ y⁻¹ := by
  rw [weylTorusConjugation_formula]
  change (KPRationalAdelicSplitting.pglW F ζ hζ * t.val) *
    (KPRationalAdelicSplitting.pglW F ζ hζ)⁻¹ = _
  rw [ht, diagonal_eq_pglA, KPRationalAdelicSplitting.quotient_weyl_diagonal]
  simp only [mul_assoc, mul_inv_cancel, mul_one]
  rfl

 theorem weyl_mem_R (t : E F ζ hζ) :
    weylTorusConjugation F ζ hζ t ∈ KPGlobalCenterRationalCharacter.R F ζ hζ ↔
      t ∈ KPGlobalCenterRationalCharacter.R F ζ hζ := by
  rw [KPGlobalCenterRationalCharacter.R_eq_principal_preimage,
    Subgroup.mem_comap, MonoidHom.comp_apply, p_weyl, map_inv, Subgroup.inv_mem_iff,
    ← MonoidHom.comp_apply, ← Subgroup.mem_comap]

 theorem positive_sixth (t : E F ζ hζ) :
    (KPGlobalCenterRationalCharacter.positiveComplex
      (KPGlobalCenterRationalCharacter.sixthPower (KPGlobalTorusFunctionData.delta F ζ hζ t)) : ℂ) =
      KPGlobalTorusBorelTwistCompatibility.normPower F ζ hζ (1 / 6) t := by
  have hp : 0 < (((KPGlobalTorusFunctionData.delta F ζ hζ t : ℝ≥0) : ℝ)) := by
    exact NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Units.ne_zero _))
  change (((((KPGlobalTorusFunctionData.delta F ζ hζ t : ℝ≥0) : ℝ)) ^ (1 / 6 : ℝ) : ℝ) : ℂ) = _
  rw [Real.rpow_def_of_pos hp, Complex.ofReal_exp]
  unfold KPGlobalTorusBorelTwistCompatibility.normPower
  congr 1
  push_cast
  ring

 theorem lambda_weyl (t : KPGlobalCenterRationalCharacter.R F ζ hζ) :
    (KPGlobalCenterRationalCharacter.lambdaR F ζ hζ
      ⟨weylTorusConjugation F ζ hζ t.val, (weyl_mem_R t.val).2 t.property⟩ : ℂ) =
      (KPGlobalCenterRationalCharacter.lambdaR F ζ hζ t : ℂ) *
        KPGlobalTorusBorelTwistCompatibility.normPower F ζ hζ (-1 / 3) t.val := by
  obtain ⟨a, z, hz⟩ := (KPGlobalCenterRationalCharacter.R_eq_product F ζ hζ t.val).mp t.property
  have hw : KPGlobalTorusFunctionData.s F ζ hζ a⁻¹ * (weylCenter z).val =
      weylTorusConjugation F ζ hζ t.val := by
    rw [← hz, map_mul, weyl_rational]
    rfl
  rw [KPGlobalCenterRationalCharacter.lambdaR_formula F ζ hζ _ a⁻¹ (weylCenter z) hw,
    KPGlobalCenterRationalCharacter.lambdaR_formula F ζ hζ t a z hz, omega_weyl]
  rw [← hz, normPower_mul]
  have hr : KPGlobalTorusBorelTwistCompatibility.normPower F ζ hζ (-1 / 3)
      (KPGlobalTorusFunctionData.s F ζ hζ a) = 1 := by
    simp [KPGlobalTorusBorelTwistCompatibility.normPower,
      KPGlobalTorusBorelTwistCompatibility.delta_rational]
  rw [hr, one_mul]
end ActualWeylFibreProof

abbrev Target (s : ℂ) := KPGlobalTorusFunctionData.BorelFunctions F ζ hζ
  (targetPolarization F ζ hζ s)

def scalarSmooth (P : KPGlobalTorusFunctionData.Polarization F ζ hζ) :
    Submodule ℂ (KPGlobalTorusFunctionData.BorelFunctions F ζ hζ P) :=
  (KPGlobalTorusBorelTwistCompatibility.scalarSection F ζ hζ P).range

def sourceCore (D : Iwasawa F ζ hζ) : Submodule ℂ (Source F ζ hζ 0) :=
  KPGlobalEisensteinData.hcHeckeCore
    ((KPGlobalTorusFunctionData.borelRightTranslation F ζ hζ
      (sourcePolarization F ζ hζ 0)).comp D.K.subtype)
    ((KPGlobalTorusFunctionData.borelRightTranslation F ζ hζ
      (sourcePolarization F ζ hζ 0)).comp
        (KPGlobalTorusFunctionData.finitePart F ζ hζ).subtype)
    (scalarSmooth F ζ hζ (sourcePolarization F ζ hζ 0))

def targetCore (D : Iwasawa F ζ hζ) : Submodule ℂ (Target F ζ hζ 0) :=
  KPGlobalEisensteinData.hcHeckeCore
    ((KPGlobalTorusFunctionData.borelRightTranslation F ζ hζ
      (targetPolarization F ζ hζ 0)).comp D.K.subtype)
    ((KPGlobalTorusFunctionData.borelRightTranslation F ζ hζ
      (targetPolarization F ζ hζ 0)).comp
        (KPGlobalTorusFunctionData.finitePart F ζ hζ).subtype)
    (scalarSmooth F ζ hζ (targetPolarization F ζ hζ 0))

abbrev Vplus (D : Iwasawa F ζ hζ) := sourceCore F ζ hζ D
abbrev Vminus (D : Iwasawa F ζ hζ) := targetCore F ζ hζ D

def fixedPlus (D : Iwasawa F ζ hζ) (U : Level F ζ hζ) :
    Submodule ℂ (Vplus F ζ hζ D) where
  carrier := {f | ∀ g (u : KPGlobalTorusFunctionData.globalLevel F ζ hζ U),
    f.val.val (g * u.val) = f.val.val g}
  zero_mem' := by simp
  add_mem' := by intro f g hf hg x u; simp [hf x u, hg x u]
  smul_mem' := by intro c f hf x u; simp [hf x u]

def fixedMinus (D : Iwasawa F ζ hζ) (U : Level F ζ hζ) :
    Submodule ℂ (Vminus F ζ hζ D) where
  carrier := {v | ∀ g (u : KPGlobalTorusFunctionData.globalLevel F ζ hζ U),
    v.val.val (g * u.val) = v.val.val g}
  zero_mem' := by simp
  add_mem' := by intro f g hf hg x u; simp [hf x u, hg x u]
  smul_mem' := by intro c f hf x u; simp [hf x u]

theorem actual_weyl_normalization (s : ℂ) (t : (weylPolarization F ζ hζ s).H) :
    KPGlobalTorusFunctionData.deltaHalf F ζ hζ t.val *
      ((weylPolarization F ζ hζ s).character t : ℂ) =
    (KPGlobalTorusFunctionData.deltaHalf F ζ hζ t.val /
      KPGlobalTorusFunctionData.deltaHalf F ζ hζ
        (weylTorusConjugation F ζ hζ t.val)) *
    (KPGlobalTorusFunctionData.deltaHalf F ζ hζ
      (weylTorusConjugation F ζ hζ t.val) *
        ((sourcePolarization F ζ hζ s).character
          ⟨weylTorusConjugation F ζ hζ t.val, t.property⟩ : ℂ)) := by
  have hp : (0 : ℝ) < (((KPGlobalTorusFunctionData.delta F ζ hζ
      (weylTorusConjugation F ζ hζ t.val) : ℝ≥0) : ℝ)) := by
    exact_mod_cast (Units.ne_zero (KPGlobalTorusFunctionData.delta F ζ hζ
      (weylTorusConjugation F ζ hζ t.val))) |> pos_iff_ne_zero.mpr
  have hn : KPGlobalTorusFunctionData.deltaHalf F ζ hζ
      (weylTorusConjugation F ζ hζ t.val) ≠ 0 := by
    unfold KPGlobalTorusFunctionData.deltaHalf
    exact_mod_cast (Real.sqrt_pos.2 hp).ne'
  change _ * _ = (_ / _) * (_ * _)
  rw [← mul_assoc, div_mul_cancel₀ _ hn]
  rfl

def fullToLevel (D : Iwasawa F ζ hζ) (U : Level F ζ hζ) :
    FullOmega F ζ hζ D → Omega F ζ hζ D U := by
  refine Quotient.lift (fun g => Quotient.mk (angularSetoid F ζ hζ D U) g) ?_
  intro a b hab
  apply Quotient.sound
  have hrel : ∀ a b, (fullAngularSetoid F ζ hζ D).r a b →
      (angularSetoid F ζ hζ D U).r a b := by
    apply Relation.EqvGen.mono
    rintro g g' ⟨y, x, h⟩
    exact ⟨y, x, 1, by simpa using h⟩
  exact hrel a b hab

theorem fullToLevel_mk_actual (D : Iwasawa F ζ hζ) (U : Level F ζ hζ)
    (g : NormOne F ζ hζ D) :
    fullToLevel F ζ hζ D U (Quotient.mk (fullAngularSetoid F ζ hζ D) g) =
      Quotient.mk (angularSetoid F ζ hζ D U) g := rfl

def angularForget (D : Iwasawa F ζ hζ) (V U : Level F ζ hζ)
    (h : V.toOpenSubgroup.toSubgroup ≤ U.toOpenSubgroup.toSubgroup) :
    Omega F ζ hζ D V → Omega F ζ hζ D U := by
  apply Quotient.map id
  apply Relation.EqvGen.mono
  rintro g g' ⟨y, x, u, hu⟩
  have hm : KPGlobalTorusFunctionData.globalLevel F ζ hζ V ≤
      KPGlobalTorusFunctionData.globalLevel F ζ hζ U := Subgroup.map_mono h
  exact ⟨y, x, ⟨u.val, hm u.property⟩, hu⟩

def sourceStage (D : Iwasawa F ζ hζ) (U : Level F ζ hζ)
    (T : KPGlobalEisensteinData.CompactTypeStage
      ((KPGlobalTorusFunctionData.borelRightTranslation F ζ hζ
        (sourcePolarization F ζ hζ 0)).comp D.K.subtype)) :=
  KPGlobalEisensteinData.finiteLevelTypeStage _
    ((KPGlobalTorusFunctionData.borelRightTranslation F ζ hζ
      (sourcePolarization F ζ hζ 0)).comp
        (KPGlobalTorusFunctionData.finitePart F ζ hζ).subtype)
    (scalarSmooth F ζ hζ (sourcePolarization F ζ hζ 0)) U T

def targetStage (D : Iwasawa F ζ hζ) (U : Level F ζ hζ)
    (T : KPGlobalEisensteinData.CompactTypeStage
      ((KPGlobalTorusFunctionData.borelRightTranslation F ζ hζ
        (targetPolarization F ζ hζ 0)).comp D.K.subtype)) :=
  KPGlobalEisensteinData.finiteLevelTypeStage _
    ((KPGlobalTorusFunctionData.borelRightTranslation F ζ hζ
      (targetPolarization F ζ hζ 0)).comp
        (KPGlobalTorusFunctionData.finitePart F ζ hζ).subtype)
    (scalarSmooth F ζ hζ (targetPolarization F ζ hζ 0)) U T

def scalarLevel (P : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (U : Level F ζ hζ) :
    KPGlobalTorusBorelTwistCompatibility.InducedLevel F ζ hζ P U →ₗ[ℂ]
      KPGlobalTorusFunctionData.BorelFunctions F ζ hζ P :=
  (KPGlobalTorusBorelTwistCompatibility.scalarSection F ζ hζ P).comp
    (KPGlobalTorusBorelTwistCompatibility.inducedStageInclusion F ζ hζ P U)

def scalarLevelTopology (P : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (U : Level F ζ hζ) : TopologicalSpace (KPGlobalTorusFunctionData.BorelFunctions F ζ hζ P) :=
  TopologicalSpace.coinduced (scalarLevel F ζ hζ P U)
    (KPGlobalTorusBorelTwistCompatibility.inducedLevelTopology F ζ hζ P U)

structure RawCompactComparison (C : ModelData F ζ hζ) (D : Iwasawa F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P) where

  atlasLevel : Level F ζ hζ → KPMsFixedHaarDisintegration.Level F ζ hζ
  level_matching : ∀ U,
    KPGlobalTorusFunctionData.globalLevel F ζ hζ U =
      (atlasLevel U).toOpenSubgroup.toSubgroup.map
        (KPFiniteCuspAtlas.FiniteCover F ζ hζ).subtype
  fullBeta : Measure (FullOmega F ζ hζ D)
  fullBeta_finite : IsFiniteMeasure fullBeta
  fullBeta_positive : 0 < fullBeta Set.univ
  fullBeta_open_positive : fullBeta.IsOpenPosMeasure
  fullCompact : CompactSpace (FullOmega F ζ hζ D)
  beta : ∀ U, Measure (Omega F ζ hζ D U)
  beta_from_full : ∀ U, Measure.map (fullToLevel F ζ hζ D U) fullBeta = beta U
  fullSourceAngular : Vplus F ζ hζ D →ₗ[ℂ] (FullOmega F ζ hζ D → ℂ)
  fullTargetAngular : Vminus F ζ hζ D →ₗ[ℂ] (FullOmega F ζ hζ D → ℂ)
  full_source_formula : ∀ f (g : NormOne F ζ hζ D),
    fullSourceAngular f (Quotient.mk _ g) = f.val.val g.val
  full_target_formula : ∀ v (g : NormOne F ζ hζ D),
    fullTargetAngular v (Quotient.mk _ g) = v.val.val g.val
  beta_finite : ∀ U, IsFiniteMeasure (beta U)
  beta_positive : ∀ U, 0 < beta U Set.univ
  beta_open_positive : ∀ U, (beta U).IsOpenPosMeasure
  compact : ∀ U, CompactSpace (Omega F ζ hζ D U)
  shape : ∀ U, Omega F ζ hζ D U →
    KPMsFixedHaarDisintegration.Omega (H.atlas (atlasLevel U))
  shape_measurable : ∀ U, Measurable (shape U)

  shape_measure : ∀ U, Measure.map (shape U) (beta U) =
    (H.disintegration (atlasLevel U)).beta
  beta_compatible : ∀ V U h,
    Measure.map (angularForget F ζ hζ D V U h) (beta V) = beta U

  sourceFlat : ∀ s, Vplus F ζ hζ D →ₗ[ℂ] Source F ζ hζ s
  targetFlat : ∀ s, Vminus F ζ hζ D →ₗ[ℂ] Target F ζ hζ s

  sourceFlat_recipe : ∀ s f g, (sourceFlat s f).val g =
    Complex.exp (s * (Real.log
      (((KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ D g : ℝ≥0) : ℝ)) : ℂ)) *
      f.val.val g

  targetFlat_recipe : ∀ s v g, (targetFlat s v).val g =
    Complex.exp (-s * (Real.log
      (((KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ D g : ℝ≥0) : ℝ)) : ℂ)) *
      v.val.val g
  sourceFlat_zero : ∀ f, sourceFlat 0 f = f.val
  targetFlat_zero : ∀ v, targetFlat 0 v = v.val
  sourceFlat_compact : ∀ s f k, (sourceFlat s f).val (k : D.K) = f.val.val k
  targetFlat_compact : ∀ s v k, (targetFlat s v).val (k : D.K) = v.val.val k
  sourceAngular : ∀ U, fixedPlus F ζ hζ D U →ₗ[ℂ] (Omega F ζ hζ D U → ℂ)
  targetAngular : ∀ U, fixedMinus F ζ hζ D U →ₗ[ℂ] (Omega F ζ hζ D U → ℂ)

  source_formula : ∀ U f (g : NormOne F ζ hζ D),
    sourceAngular U f (Quotient.mk _ g) = f.val.val.val g.val
  target_formula : ∀ U v (g : NormOne F ζ hζ D),
    targetAngular U v (Quotient.mk _ g) = v.val.val.val g.val

section Detection
variable {F ζ hζ}

private theorem compact_radialSection_eq_diagonalLift (B : KPMsFixedHaarDisintegration.RadialData F ζ hζ)
    (r : KPMsFixedHaarDisintegration.Radius) :
    KPMsFixedHaarDisintegration.radialSection F ζ hζ B.slot r =
      KPGlobalCenterRationalCharacter.diagonalLift F ζ hζ (B.ell r) := by
  unfold KPMsFixedHaarDisintegration.radialSection KPGlobalTorusFunctionData.archDiagonalLift
    KPGlobalCenterRationalCharacter.diagonalLift
  congr 2
  apply Subtype.ext
  funext v
  cases v with
  | inl w =>
    simp only [KPGlobalTorusFunctionData.archDiagonalTuple,
      KPGlobalCenterRationalCharacter.diagonalTuple]
    have hz : KPMsFixedHaarDisintegration.positiveSlots F B.slot r w ≠ 0 := by
      unfold KPMsFixedHaarDisintegration.positiveSlots
      split_ifs
      · exact_mod_cast (Real.sqrt_pos.2 r.property).ne'
      · exact one_ne_zero
    simp only [dif_neg hz]
    congr 1
    apply Units.ext
    change _ = KPAdelicCoverRestrictedProduct.adeleEval F (Sum.inl w) (B.ell r : KPAdeles F)
    rw [B.ell_slots]
    rfl
  | inr q =>
    simp only [KPGlobalTorusFunctionData.archDiagonalTuple,
      KPGlobalCenterRationalCharacter.diagonalTuple]
    have he : KPGlobalCubicIdelePairing.ideleEval F (Sum.inr q) (B.ell r) = 1 := by
      apply Units.ext
      exact B.ell_finite r q
    rw [he]
    simp

private theorem compact_radialSection_mem_center (B : KPMsFixedHaarDisintegration.RadialData F ζ hζ)
    (r : KPMsFixedHaarDisintegration.Radius) :
    ∃ t : KPGlobalTorusFunctionData.Z F ζ hζ,
      t.val.val = KPMsFixedHaarDisintegration.radialSection F ζ hζ B.slot r := by
  let y : CubicCharacters.cubes (KPGlobalTorusFunctionData.Ideles F) :=
    ⟨B.ell r, B.ell_cube r⟩
  refine ⟨KPGlobalCenterRationalCharacter.cubeLift F ζ hζ y, ?_⟩
  rw [KPGlobalCenterRationalCharacter.cubeLift_formula, compact_radialSection_eq_diagonalLift]

 theorem compact_radialSection_delta (B : KPMsFixedHaarDisintegration.RadialData F ζ hζ)
    (r : KPMsFixedHaarDisintegration.Radius) :
    (((KPGlobalTorusFunctionData.delta F ζ hζ
      (KPGlobalTorusFunctionData.torusArchChart F ζ hζ
        (KPMsFixedHaarDisintegration.positiveSlots F B.slot r)) : ℝ≥0) : ℝ)) = r.val := by
  change (((KPGlobalTorusFunctionData.ideleAbs F
    (KPGlobalTorusFunctionData.p F ζ hζ
      (KPGlobalTorusFunctionData.torusArchChart F ζ hζ
        (KPMsFixedHaarDisintegration.positiveSlots F B.slot r))) : ℝ≥0) : ℝ)) = r.val
  rw [B.lift_ratio, B.ell_norm]

private theorem compact_radial_lambdaR (B : KPMsFixedHaarDisintegration.RadialData F ζ hζ)
    (r : KPMsFixedHaarDisintegration.Radius)
    (t : KPGlobalCenterRationalCharacter.R F ζ hζ)
    (ht : t.val.val = KPMsFixedHaarDisintegration.radialSection F ζ hζ B.slot r) :
    (KPGlobalCenterRationalCharacter.lambdaR F ζ hζ t : ℂ) =
      KPGlobalExceptionalParameter.realLogPower r.val (1 / 6) := by
  let y : CubicCharacters.cubes (KPGlobalTorusFunctionData.Ideles F) :=
    ⟨B.ell r, B.ell_cube r⟩
  let z := KPGlobalCenterRationalCharacter.cubeLift F ζ hζ y
  have hz : z.val = t.val := by
    apply Subtype.ext
    rw [KPGlobalCenterRationalCharacter.cubeLift_formula, ht, compact_radialSection_eq_diagonalLift]
  rw [KPGlobalCenterRationalCharacter.lambdaR_formula F ζ hζ t 1 z (by simpa using hz),
    KPGlobalCenterRationalCharacter.omegaA_cube]
  change ((Real.rpow (((KPGlobalTorusFunctionData.ideleAbs F (B.ell r) : ℝ≥0) : ℝ)) (1 / 6) : ℝ) : ℂ) = _
  rw [B.ell_norm]
  change ((r.val ^ (1 / 6 : ℝ) : ℝ) : ℂ) = _
  rw [Real.rpow_def_of_pos r.property]
  rw [KPGlobalExceptionalParameter.realLogPower, Complex.ofReal_exp]
  congr 1
  push_cast
  ring

private theorem compact_source_radial_covariance (B : KPMsFixedHaarDisintegration.RadialData F ζ hζ)
    (s : ℂ) (r : KPMsFixedHaarDisintegration.Radius)
    (f : Source F ζ hζ s) (g : G F ζ hζ) :
    f.val (KPMsFixedHaarDisintegration.radialSection F ζ hζ B.slot r * g) =
      KPGlobalExceptionalParameter.realLogPower r.val
        (KPGlobalExceptionalParameter.sourceExponent s) * f.val g := by
  obtain ⟨z, hz⟩ := compact_radialSection_mem_center B r
  let t : (sourcePolarization F ζ hζ s).H :=
    ⟨z.val, Subgroup.mem_sup_right z.property⟩
  have ht : t.val = KPGlobalTorusFunctionData.torusArchChart F ζ hζ
      (KPMsFixedHaarDisintegration.positiveSlots F B.slot r) := Subtype.ext hz
  have hd : (((KPGlobalTorusFunctionData.delta F ζ hζ t.val : ℝ≥0) : ℝ)) = r.val := by
    rw [ht]
    exact compact_radialSection_delta B r
  have hh : KPGlobalTorusFunctionData.deltaHalf F ζ hζ t.val =
      KPGlobalExceptionalParameter.realLogPower r.val (1 / 2) := by
    unfold KPGlobalTorusFunctionData.deltaHalf
    rw [hd, Real.sqrt_eq_rpow, Real.rpow_def_of_pos r.property]
    rw [KPGlobalExceptionalParameter.realLogPower, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  have hc : ((sourcePolarization F ζ hζ s).character t : ℂ) =
      KPGlobalExceptionalParameter.realLogPower r.val (1 / 6) *
        KPGlobalExceptionalParameter.realLogPower r.val s := by
    change (KPGlobalCenterRationalCharacter.lambdaR F ζ hζ t : ℂ) *
      KPGlobalTorusBorelTwistCompatibility.normPower F ζ hζ s t.val = _
    rw [compact_radial_lambdaR B r t hz]
    simp only [KPGlobalTorusBorelTwistCompatibility.normPower, hd,
      KPGlobalExceptionalParameter.realLogPower]
  have he := f.property t 0 g
  have hn : KPGlobalTorusFunctionData.N F ζ hζ 0 = 1 :=
    (KPGlobalTorusFunctionData.Nhom F ζ hζ).map_one
  change f.val ((t.val.val * KPGlobalTorusFunctionData.N F ζ hζ 0) * g) = _ at he
  rw [hn, mul_one, hz, hh, hc, ← mul_assoc,
    KPGlobalExceptionalParameter.source_multiplier r.val r.property s] at he
  exact he

private theorem compact_target_radial_covariance (B : KPMsFixedHaarDisintegration.RadialData F ζ hζ)
    (s : ℂ) (r : KPMsFixedHaarDisintegration.Radius)
    (f : Target F ζ hζ s) (g : G F ζ hζ) :
    f.val (KPMsFixedHaarDisintegration.radialSection F ζ hζ B.slot r * g) =
      KPGlobalExceptionalParameter.realLogPower r.val
        (KPGlobalExceptionalParameter.weylExponent s) * f.val g := by
  have hp : targetPolarization F ζ hζ s = sourcePolarization F ζ hζ (-1 / 3 - s) :=
    actual_weyl_fibre F ζ hζ s
  let f' : Source F ζ hζ (-1 / 3 - s) := ⟨f.val, by
    change f.val ∈ KPGlobalTorusFunctionData.BorelFunctions F ζ hζ
      (sourcePolarization F ζ hζ (-1 / 3 - s))
    rw [← hp]
    exact f.property⟩
  have he := compact_source_radial_covariance B (-1 / 3 - s) r f' g
  have hx : KPGlobalExceptionalParameter.sourceExponent (-1 / 3 - s) =
      KPGlobalExceptionalParameter.weylExponent s := by
    unfold KPGlobalExceptionalParameter.sourceExponent KPGlobalExceptionalParameter.weylExponent
    ring
  simpa only [hx] using he

 theorem compact_scalar_normOne_detect (D : Iwasawa F ζ hζ)
    (B : KPMsFixedHaarDisintegration.RadialData F ζ hζ)
    (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (f : KPGlobalTorusFunctionData.BorelFunctions F ζ hζ Q)
    (hf : ∀ g : NormOne F ζ hζ D, f.val g.val = 0) : f = 0 := by
  apply Subtype.ext
  funext g
  change f.val g = 0
  let r : KPMsFixedHaarDisintegration.Radius :=
    ⟨((KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ D g : ℝ≥0) : ℝ),
      NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Units.ne_zero _))⟩
  let t := KPGlobalTorusFunctionData.torusArchChart F ζ hζ
    (KPMsFixedHaarDisintegration.positiveSlots F B.slot r)
  have hd : KPGlobalTorusFunctionData.delta F ζ hζ t =
      KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ D g := by
    apply Units.ext
    apply NNReal.eq
    exact compact_radialSection_delta B r
  let k : NormOne F ζ hζ D := ⟨t⁻¹.val * g, by
    have hn : KPGlobalTorusFunctionData.N F ζ hζ 0 = 1 :=
      (KPGlobalTorusFunctionData.Nhom F ζ hζ).map_one
    have he := KPGlobalTorusBorelTwistCompatibility.iwasawaNorm_borel_mul F ζ hζ D t⁻¹ 0 g
    simpa only [hn, mul_one, map_inv, hd, inv_mul_cancel] using he⟩
  obtain ⟨z, hz⟩ := compact_radialSection_mem_center B r
  have ht : z.val = t := Subtype.ext hz
  have htm : t ∈ Q.H := by
    rw [← ht]
    exact Q.contains_center z.property
  let h : Q.H := ⟨t, htm⟩
  have hg : t.val * k.val = g := by dsimp [k]; group
  have hn : KPGlobalTorusFunctionData.N F ζ hζ 0 = 1 :=
    (KPGlobalTorusFunctionData.Nhom F ζ hζ).map_one
  have he := f.property h 0 k.val
  change f.val ((t.val * KPGlobalTorusFunctionData.N F ζ hζ 0) * k.val) = _ at he
  simpa only [hn, mul_one, hg, hf k, mul_zero, Pi.zero_apply] using he

end Detection

namespace CompactCoreTransport
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4000
variable {F ζ hζ}

local instance inducedTopology (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ) :
    TopologicalSpace (KPGlobalTorusBorelTwistCompatibility.Induced F ζ hζ Q) :=
  KPGlobalTorusBorelTwistCompatibility.inducedTopology F ζ hζ Q

 theorem scalarSmooth_exists_right_level (U₀ : Level F ζ hζ)
    (P₀ : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (v : KPGlobalTorusFunctionData.BorelFunctions F ζ hζ P₀)
    (hv : v ∈ scalarSmooth F ζ hζ P₀) :
    ∃ U : Level F ζ hζ, ∀ g (u : KPGlobalTorusFunctionData.globalLevel F ζ hζ U),
      v.val (g * u.val) = v.val g := by
  obtain ⟨b, rfl⟩ := LinearMap.mem_range.mp hv
  let fixed := fun b : KPGlobalTorusBorelTwistCompatibility.InducedFunctions F ζ hζ P₀ =>
    ∃ U : Level F ζ hζ, ∀ g (u : KPGlobalTorusFunctionData.globalLevel F ζ hζ U),
      b.val (g * u.val) = b.val g
  have hb : fixed b.val := by
    apply Submodule.iSup_induction _ (motive := fixed) b.property
    · intro U b hb
      exact ⟨U, hb.2⟩
    · exact ⟨U₀, fun _ _ => rfl⟩
    · intro b c hb hc
      obtain ⟨U, hU⟩ := hb
      obtain ⟨V, hV⟩ := hc
      let W : Level F ζ hζ :=
        ⟨U.toOpenSubgroup ⊓ V.toOpenSubgroup,
          U.isCompact.inter_right V.toOpenSubgroup.isClosed⟩
      have hWU : KPGlobalTorusFunctionData.globalLevel F ζ hζ W ≤
          KPGlobalTorusFunctionData.globalLevel F ζ hζ U := Subgroup.map_mono inf_le_left
      have hWV : KPGlobalTorusFunctionData.globalLevel F ζ hζ W ≤
          KPGlobalTorusFunctionData.globalLevel F ζ hζ V := Subgroup.map_mono inf_le_right
      refine ⟨W, ?_⟩
      intro g u
      change b.val _ + c.val _ = b.val g + c.val g
      rw [hU g ⟨u.val, hWU u.property⟩, hV g ⟨u.val, hWV u.property⟩]
  obtain ⟨U, hU⟩ := hb
  exact ⟨U, fun g u => by
    simp only [KPGlobalTorusBorelTwistCompatibility.scalarSection_formula, hU g u]⟩
 abbrev core (D : Iwasawa F ζ hζ)
    (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ) :=
  KPGlobalEisensteinData.hcHeckeCore
    ((KPGlobalTorusFunctionData.borelRightTranslation F ζ hζ Q).comp D.K.subtype)
    ((KPGlobalTorusFunctionData.borelRightTranslation F ζ hζ Q).comp
      (KPGlobalTorusFunctionData.finitePart F ζ hζ).subtype)
    (scalarSmooth F ζ hζ Q)
 theorem memCore (D : Iwasawa F ζ hζ)
    (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (T : KPGlobalEisensteinData.CompactTypeStage
      ((KPGlobalTorusFunctionData.borelRightTranslation F ζ hζ Q).comp D.K.subtype))
    (f : KPGlobalTorusFunctionData.BorelFunctions F ζ hζ Q)
    (U : Level F ζ hζ)
    (hs : f ∈ scalarSmooth F ζ hζ Q) (ht : f ∈ T.space) : f ∈ core D Q := by
  obtain ⟨U, hU⟩ := scalarSmooth_exists_right_level U Q f hs
  apply Submodule.mem_iSup_of_mem U
  apply Submodule.mem_iSup_of_mem T
  refine ⟨⟨hs, ?_⟩, ht⟩
  intro u
  apply Subtype.ext
  funext g
  exact hU g ⟨u.val.val, Subgroup.mem_map.mpr ⟨u.val, u.property, rfl⟩⟩

end CompactCoreTransport

section Pairing
variable {F ζ hζ}
variable {C : ModelData F ζ hζ} {D : Iwasawa F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}
variable (A : RawCompactComparison F ζ hζ C D R P H)

private theorem scalar_pair_integrable {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f g : X → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => star (f x) * g x) μ := by
  apply (L2.integrable_inner (𝕜 := ℂ) (hf.toLp f) (hg.toLp g)).congr
  filter_upwards [MemLp.coeFn_toLp hf, MemLp.coeFn_toLp hg] with x hx hy
  simp [hx, hy, RCLike.inner_apply, mul_comm]

private theorem scalar_pair_eq_inner {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f g : X → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, star (f x) * g x ∂μ) = inner ℂ (hf.toLp f) (hg.toLp g) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp hf, MemLp.coeFn_toLp hg] with x hx hy
  simp [hx, hy, RCLike.inner_apply, mul_comm]

def nu (U : Level F ζ hζ) : Measure (Omega F ζ hζ D U) :=
  (A.beta U Set.univ)⁻¹ • A.beta U

theorem nu_probability (U : Level F ζ hζ) : IsProbabilityMeasure (nu A U) := by
  letI := A.beta_finite U
  letI : NeZero (A.beta U) := ⟨fun h => by simpa [h] using A.beta_positive U⟩
  exact MeasureTheory.isProbabilityMeasureSMul

 theorem compact_core_scalar_continuous
    (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (f : KPGlobalTorusFunctionData.BorelFunctions F ζ hζ Q)
    (hf : f ∈ scalarSmooth F ζ hζ Q) : Continuous f.val := by
  obtain ⟨p, hp⟩ := hf
  rw [← hp]
  exact KPMsResidualTailRestoration.OutgoingTailL2.AngularBound.scalarSection_continuous_of_levels Q
    (KPMsResidualTailRestoration.OutgoingTailL2.AngularBound.inducedLevel_scalar_continuous Q) p

 theorem compact_source_core_smooth :
    sourceCore F ζ hζ D ≤ scalarSmooth F ζ hζ (sourcePolarization F ζ hζ 0) := by
  unfold sourceCore KPGlobalEisensteinData.hcHeckeCore
  apply iSup_le
  intro J
  apply iSup_le
  intro T
  exact le_trans inf_le_left inf_le_left

 theorem compact_target_core_smooth :
    targetCore F ζ hζ D ≤ scalarSmooth F ζ hζ (targetPolarization F ζ hζ 0) := by
  unfold targetCore KPGlobalEisensteinData.hcHeckeCore
  apply iSup_le
  intro J
  apply iSup_le
  intro T
  exact le_trans inf_le_left inf_le_left

private theorem actual_source_angular_continuous (U : Level F ζ hζ)
    (f : fixedPlus F ζ hζ D U) : Continuous (A.sourceAngular U f) := by
  apply isQuotientMap_quotient_mk'.continuous_iff.mpr
  simpa only [Function.comp_def, Quotient.mk', A.source_formula] using
    (compact_core_scalar_continuous _ _ (compact_source_core_smooth f.val.property)).comp
      continuous_subtype_val

private theorem actual_target_angular_continuous (U : Level F ζ hζ)
    (v : fixedMinus F ζ hζ D U) : Continuous (A.targetAngular U v) := by
  apply isQuotientMap_quotient_mk'.continuous_iff.mpr
  simpa only [Function.comp_def, Quotient.mk', A.target_formula] using
    (compact_core_scalar_continuous _ _ (compact_target_core_smooth v.val.property)).comp
      continuous_subtype_val

theorem angular_memLp (U : Level F ζ hζ) :
    (∀ f : fixedPlus F ζ hζ D U, MemLp (A.sourceAngular U f) 2 (nu A U)) ∧
    (∀ v : fixedMinus F ζ hζ D U, MemLp (A.targetAngular U v) 2 (nu A U)) := by
  letI := A.compact U
  letI : BorelSpace (Omega F ζ hζ D U) := ⟨rfl⟩
  letI := nu_probability A U
  exact ⟨fun f => (actual_source_angular_continuous A U f).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _),
    fun v => (actual_target_angular_continuous A U v).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)⟩

def qplus (U : Level F ζ hζ) : fixedPlus F ζ hζ D U →ₗ[ℂ]
    Lp ℂ 2 (nu A U) where
  toFun f := ((angular_memLp A U).1 f).toLp (A.sourceAngular U f)
  map_add' f g := by
    simp only [map_add]
    exact MemLp.toLp_add _ _
  map_smul' z f := by
    simp only [map_smul]
    exact MemLp.toLp_const_smul z _

def qminus (U : Level F ζ hζ) : fixedMinus F ζ hζ D U →ₗ[ℂ]
    Lp ℂ 2 (nu A U) where
  toFun v := ((angular_memLp A U).2 v).toLp (A.targetAngular U v)
  map_add' v w := by
    simp only [map_add]
    exact MemLp.toLp_add _ _
  map_smul' z v := by
    simp only [map_smul]
    exact MemLp.toLp_const_smul z _

theorem qplus_represents (U : Level F ζ hζ) (f : fixedPlus F ζ hζ D U) :
    (qplus A U f : Omega F ζ hζ D U → ℂ) =ᵐ[nu A U] A.sourceAngular U f :=
  MemLp.coeFn_toLp ((angular_memLp A U).1 f)

theorem qminus_represents (U : Level F ζ hζ) (v : fixedMinus F ζ hζ D U) :
    (qminus A U v : Omega F ζ hζ D U → ℂ) =ᵐ[nu A U] A.targetAngular U v :=
  MemLp.coeFn_toLp ((angular_memLp A U).2 v)

def cross (U : Level F ζ hζ) (f : fixedPlus F ζ hζ D U)
    (v : fixedMinus F ζ hζ D U) : ℂ :=
  ∫ ω, star (A.sourceAngular U f ω) * A.targetAngular U v ω ∂nu A U

def Bplus (U : Level F ζ hζ) (f g : fixedPlus F ζ hζ D U) : ℂ :=
  ∫ ω, star (A.sourceAngular U f ω) * A.sourceAngular U g ω ∂nu A U

def Bminus (U : Level F ζ hζ) (v w : fixedMinus F ζ hζ D U) : ℂ :=
  ∫ ω, star (A.targetAngular U v ω) * A.targetAngular U w ω ∂nu A U

theorem pairing_integrable (U : Level F ζ hζ)
    (f g : fixedPlus F ζ hζ D U) (v w : fixedMinus F ζ hζ D U) :
    Integrable (fun ω => star (A.sourceAngular U f ω) * A.targetAngular U v ω) (nu A U) ∧
    Integrable (fun ω => star (A.sourceAngular U f ω) * A.sourceAngular U g ω) (nu A U) ∧
    Integrable (fun ω => star (A.targetAngular U v ω) * A.targetAngular U w ω) (nu A U) := by
  obtain ⟨hp, hm⟩ := angular_memLp A U
  exact ⟨scalar_pair_integrable (hp f) (hm v), scalar_pair_integrable (hp f) (hp g),
    scalar_pair_integrable (hm v) (hm w)⟩

theorem pairings_eq_L2 (U : Level F ζ hζ)
    (f g : fixedPlus F ζ hζ D U) (v w : fixedMinus F ζ hζ D U) :
    cross A U f v = inner ℂ (qplus A U f) (qminus A U v) ∧
    Bplus A U f g = inner ℂ (qplus A U f) (qplus A U g) ∧
    Bminus A U v w = inner ℂ (qminus A U v) (qminus A U w) := by
  have he (a b : Omega F ζ hζ D U → ℂ) (x y : Lp ℂ 2 (nu A U))
      (hx : (x : Omega F ζ hζ D U → ℂ) =ᵐ[nu A U] a)
      (hy : (y : Omega F ζ hζ D U → ℂ) =ᵐ[nu A U] b) :
      (∫ ω, star (a ω) * b ω ∂nu A U) = inner ℂ x y := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hx, hy] with ω hω kω
    simp [hω, kω, RCLike.inner_apply, mul_comm]
  exact ⟨he _ _ _ _ (qplus_represents A U f) (qminus_represents A U v),
    he _ _ _ _ (qplus_represents A U f) (qplus_represents A U g),
    he _ _ _ _ (qminus_represents A U v) (qminus_represents A U w)⟩

theorem cross_sesquilinear (U : Level F ζ hζ)
    (f g : fixedPlus F ζ hζ D U) (v w : fixedMinus F ζ hζ D U) (z : ℂ) :
    cross A U (f + g) v = cross A U f v + cross A U g v ∧
    cross A U (z • f) v = star z * cross A U f v ∧
    cross A U f (v + w) = cross A U f v + cross A U f w ∧
    cross A U f (z • v) = z * cross A U f v := by
  have hc (a) (b) := (pairings_eq_L2 A U a a b b).1
  simp [hc, inner_add_left, inner_smul_left, inner_add_right, inner_smul_right]

theorem restrictions_injective (U : Level F ζ hζ) :
    Function.Injective (qplus A U) ∧ Function.Injective (qminus A U) := by
  letI := A.beta_open_positive U
  letI := A.beta_finite U
  letI : (nu A U).IsOpenPosMeasure := Measure.isOpenPosMeasure_smul (A.beta U)
    (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
  constructor
  · intro f g h
    have he : A.sourceAngular U f = A.sourceAngular U g := by
      apply (Continuous.ae_eq_iff_eq (nu A U)
        (actual_source_angular_continuous A U f)
        (actual_source_angular_continuous A U g)).mp
      have h' : (qplus A U f : Omega F ζ hζ D U → ℂ) =ᵐ[nu A U]
          (qplus A U g : Omega F ζ hζ D U → ℂ) := by rw [h]
      exact (qplus_represents A U f).symm.trans (h'.trans (qplus_represents A U g))
    apply Subtype.ext
    apply Subtype.ext
    have hz := compact_scalar_normOne_detect D
      (H.disintegration (A.atlasLevel U)).radial _ (f.val.val - g.val.val) (by
        intro k
        change f.val.val.val k.val - g.val.val.val k.val = 0
        rw [← A.source_formula U f k, ← A.source_formula U g k, he, sub_self])
    exact sub_eq_zero.mp hz
  · intro v w h
    have he : A.targetAngular U v = A.targetAngular U w := by
      apply (Continuous.ae_eq_iff_eq (nu A U)
        (actual_target_angular_continuous A U v)
        (actual_target_angular_continuous A U w)).mp
      have h' : (qminus A U v : Omega F ζ hζ D U → ℂ) =ᵐ[nu A U]
          (qminus A U w : Omega F ζ hζ D U → ℂ) := by rw [h]
      exact (qminus_represents A U v).symm.trans (h'.trans (qminus_represents A U w))
    apply Subtype.ext
    apply Subtype.ext
    have hz := compact_scalar_normOne_detect D
      (H.disintegration (A.atlasLevel U)).radial _ (v.val.val - w.val.val) (by
        intro k
        change v.val.val.val k.val - w.val.val.val k.val = 0
        rw [← A.target_formula U v k, ← A.target_formula U w k, he, sub_self])
    exact sub_eq_zero.mp hz

section ArbitraryUProof
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
namespace ArbitraryCorePairing
open KPMsRationalCompactCrossPairing

open KPMsRationalCompactCrossPairing.CompactCoreTransport
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}

variable {C : ModelData F ζ hζ} {D : Iwasawa F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}
variable (A : RawCompactComparison F ζ hζ C D R P H)

end ArbitraryCorePairing

end ArbitraryUProof

theorem same_side_positive_definite (U : Level F ζ hζ) :
    (∀ f : fixedPlus F ζ hζ D U,
      (Bplus A U f f).im = 0 ∧ 0 ≤ (Bplus A U f f).re ∧
        (Bplus A U f f = 0 ↔ f = 0)) ∧
    (∀ v : fixedMinus F ζ hζ D U,
      (Bminus A U v v).im = 0 ∧ 0 ≤ (Bminus A U v v).re ∧
        (Bminus A U v v = 0 ↔ v = 0)) := by
  obtain ⟨hp, hm⟩ := restrictions_injective A U
  constructor
  · intro f
    rw [(pairings_eq_L2 A U f f 0 0).2.1]
    refine ⟨inner_self_im (𝕜 := ℂ) _, inner_self_nonneg (𝕜 := ℂ), ?_⟩
    rw [inner_self_eq_zero]
    exact ⟨fun h => hp (h.trans (map_zero _).symm), fun h => by simp [h]⟩
  · intro v
    rw [(pairings_eq_L2 A U 0 0 v v).2.2]
    refine ⟨inner_self_im (𝕜 := ℂ) _, inner_self_nonneg (𝕜 := ℂ), ?_⟩
    rw [inner_self_eq_zero]
    exact ⟨fun h => hm (h.trans (map_zero _).symm), fun h => by simp [h]⟩

local instance plusTopology (U : Level F ζ hζ) :
    TopologicalSpace (fixedPlus F ζ hζ D U) :=
  TopologicalSpace.induced (fun f : fixedPlus F ζ hζ D U => f.val.val)
    (scalarLevelTopology F ζ hζ (sourcePolarization F ζ hζ 0) U)

local instance minusTopology (U : Level F ζ hζ) :
    TopologicalSpace (fixedMinus F ζ hζ D U) :=
  TopologicalSpace.induced (fun v : fixedMinus F ζ hζ D U => v.val.val)
    (scalarLevelTopology F ζ hζ (targetPolarization F ζ hζ 0) U)

theorem radial_angular_decomposition (U : Level F ζ hζ)
    (s : ℂ) (r : KPMsFixedHaarDisintegration.Radius)
    (f : fixedPlus F ζ hζ D U) (v : fixedMinus F ζ hζ D U)
    (g : NormOne F ζ hζ D) :
    (A.sourceFlat s f.val).val
      (KPMsFixedHaarDisintegration.radialSection F ζ hζ
        (H.disintegration (A.atlasLevel U)).radial.slot r * g.val) =
      KPGlobalExceptionalParameter.realLogPower r.val
        (KPGlobalExceptionalParameter.sourceExponent s) *
          A.sourceAngular U f (Quotient.mk _ g) ∧
    (A.targetFlat s v.val).val
      (KPMsFixedHaarDisintegration.radialSection F ζ hζ
        (H.disintegration (A.atlasLevel U)).radial.slot r * g.val) =
      KPGlobalExceptionalParameter.realLogPower r.val
        (KPGlobalExceptionalParameter.weylExponent s) *
          A.targetAngular U v (Quotient.mk _ g) := by
  have hp : (A.sourceFlat s f.val).val g.val = f.val.val.val g.val := by
    rw [A.sourceFlat_recipe]
    simp [g.property]
  have hm : (A.targetFlat s v.val).val g.val = v.val.val.val g.val := by
    rw [A.targetFlat_recipe]
    simp [g.property]
  exact ⟨(compact_source_radial_covariance
      (H.disintegration (A.atlasLevel U)).radial s r (A.sourceFlat s f.val) g.val).trans
        (by rw [hp, A.source_formula]),
    (compact_target_radial_covariance
      (H.disintegration (A.atlasLevel U)).radial s r (A.targetFlat s v.val) g.val).trans
        (by rw [hm, A.target_formula])⟩

set_option maxHeartbeats 1000000 in

theorem source_actual_periodization
    (U : Level F ζ hζ)
    (reps : KPGlobalTorusPeriodizationInverse.PeriodizationRepresentatives F ζ hζ C)
    (hrep : ∀ a, ∃ y : Fˣ,
      reps.lift a = KPGlobalTorusPeriodizationInverse.rationalLift F ζ hζ y)
    (p : KPGlobalTorusBorelTwistCompatibility.Induced F ζ hζ
      (KPGlobalTorusBorelTwistCompatibility.productModel F ζ hζ C))
    (f : fixedPlus F ζ hζ D U)
    (hf : f.val.val.val =
      (KPGlobalTorusBorelTwistCompatibility.scalarSection F ζ hζ
        (KPGlobalTorusBorelTwistCompatibility.rationalModel F ζ hζ)
        (KPGlobalTorusBorelTwistCompatibility.originalBorelP F ζ hζ C p)).val)
    (g : NormOne F ζ hζ D) :
    A.sourceAngular U f (Quotient.mk _ g) =
      ∑' a, (p.val.val g.val).val.val (reps.lift a).val := by
  rw [A.source_formula, hf,
    KPGlobalTorusBorelTwistCompatibility.scalarSection_formula,
    KPGlobalTorusBorelTwistCompatibility.originalBorelP_formula,
    KPGlobalTorusPeriodizationInverse.periodization_rational_formula F ζ hζ C reps hrep]
  simp

def includePlus (V U : Level F ζ hζ)
    (h : V.toOpenSubgroup.toSubgroup ≤ U.toOpenSubgroup.toSubgroup) :
    fixedPlus F ζ hζ D U →ₗ[ℂ] fixedPlus F ζ hζ D V := by
  apply Submodule.inclusion
  intro f hf g u
  have hm : KPGlobalTorusFunctionData.globalLevel F ζ hζ V ≤
      KPGlobalTorusFunctionData.globalLevel F ζ hζ U := Subgroup.map_mono h
  exact hf g ⟨u.val, hm u.property⟩

def includeMinus (V U : Level F ζ hζ)
    (h : V.toOpenSubgroup.toSubgroup ≤ U.toOpenSubgroup.toSubgroup) :
    fixedMinus F ζ hζ D U →ₗ[ℂ] fixedMinus F ζ hζ D V := by
  apply Submodule.inclusion
  intro v hv g u
  have hm : KPGlobalTorusFunctionData.globalLevel F ζ hζ V ≤
      KPGlobalTorusFunctionData.globalLevel F ζ hζ U := Subgroup.map_mono h
  exact hv g ⟨u.val, hm u.property⟩

theorem includePlus_scalar (V U : Level F ζ hζ) (h)
    (f : fixedPlus F ζ hζ D U) :
    (includePlus V U h f).val = f.val := rfl

theorem includeMinus_scalar (V U : Level F ζ hζ) (h)
    (v : fixedMinus F ζ hζ D U) :
    (includeMinus V U h v).val = v.val := rfl

theorem level_restriction_compatibility (V U : Level F ζ hζ) (h)
    (f : fixedPlus F ζ hζ D U) (v : fixedMinus F ζ hζ D U) :
    A.sourceAngular V (includePlus V U h f) =
      A.sourceAngular U f ∘ angularForget F ζ hζ D V U h ∧
    A.targetAngular V (includeMinus V U h v) =
      A.targetAngular U v ∘ angularForget F ζ hζ D V U h ∧
    Measure.map (angularForget F ζ hζ D V U h) (nu A V) = nu A U  := by
  letI : BorelSpace (Omega F ζ hζ D V) := ⟨rfl⟩
  letI : BorelSpace (Omega F ζ hζ D U) := ⟨rfl⟩
  have hc : Continuous (angularForget F ζ hζ D V U h) :=
    continuous_quotient_mk'.quotient_lift _
  have hm := hc.measurable
  have hmass : A.beta V Set.univ = A.beta U Set.univ := by
    rw [← A.beta_compatible V U h, Measure.map_apply hm MeasurableSet.univ]
    simp
  refine ⟨?_, ?_, ?_⟩
  · funext ω
    induction ω using Quotient.inductionOn with
    | h g =>
      exact (A.source_formula V (includePlus V U h f) g).trans
        (A.source_formula U f g).symm
  · funext ω
    induction ω using Quotient.inductionOn with
    | h g =>
      exact (A.target_formula V (includeMinus V U h v) g).trans
        (A.target_formula U v g).symm
  · rw [nu, nu, Measure.map_smul _ hm.aemeasurable, A.beta_compatible V U h, hmass]

theorem stage_restriction_compatibility (U : Level F ζ hζ)
    (f g : fixedPlus F ζ hζ D U) (v w : fixedMinus F ζ hζ D U)
    (hf : f.val = g.val) (hv : v.val = w.val) :
    qplus A U f = qplus A U g ∧ qminus A U v = qminus A U w ∧
      cross A U f v = cross A U g w := by
  have : f = g := Subtype.ext hf
  have : v = w := Subtype.ext hv
  subst g
  subst w
  exact ⟨rfl, rfl, rfl⟩

def fullNu : Measure (FullOmega F ζ hζ D) :=
  (A.fullBeta Set.univ)⁻¹ • A.fullBeta

private theorem actual_fullNu_probability : IsProbabilityMeasure (fullNu A) := by
  letI := A.fullBeta_finite
  letI : NeZero A.fullBeta := ⟨fun h => by simpa [h] using A.fullBeta_positive⟩
  exact MeasureTheory.isProbabilityMeasureSMul

 theorem actual_full_source_continuous (f : Vplus F ζ hζ D) :
    Continuous (A.fullSourceAngular f) := by
  apply isQuotientMap_quotient_mk'.continuous_iff.mpr
  simpa only [Function.comp_def, Quotient.mk', A.full_source_formula] using
    (compact_core_scalar_continuous _ _ (compact_source_core_smooth f.property)).comp
      continuous_subtype_val

private theorem actual_full_target_continuous (v : Vminus F ζ hζ D) :
    Continuous (A.fullTargetAngular v) := by
  apply isQuotientMap_quotient_mk'.continuous_iff.mpr
  simpa only [Function.comp_def, Quotient.mk', A.full_target_formula] using
    (compact_core_scalar_continuous _ _ (compact_target_core_smooth v.property)).comp
      continuous_subtype_val

 theorem actual_full_angular_memLp :
    (∀ f : Vplus F ζ hζ D, MemLp (A.fullSourceAngular f) 2 (fullNu A)) ∧
    (∀ v : Vminus F ζ hζ D, MemLp (A.fullTargetAngular v) 2 (fullNu A)) := by
  letI := A.fullCompact
  letI : BorelSpace (FullOmega F ζ hζ D) := ⟨rfl⟩
  letI := actual_fullNu_probability A
  exact ⟨fun f => (actual_full_source_continuous A f).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _),
    fun v => (actual_full_target_continuous A v).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)⟩

def fullQplus : Vplus F ζ hζ D →ₗ[ℂ] Lp ℂ 2 (fullNu A) where
  toFun f := ((actual_full_angular_memLp A).1 f).toLp (A.fullSourceAngular f)
  map_add' f g := by
    simp only [map_add]
    exact MemLp.toLp_add _ _
  map_smul' z f := by
    simp only [map_smul]
    exact MemLp.toLp_const_smul z _

def fullQminus : Vminus F ζ hζ D →ₗ[ℂ] Lp ℂ 2 (fullNu A) where
  toFun v := ((actual_full_angular_memLp A).2 v).toLp (A.fullTargetAngular v)
  map_add' v w := by
    simp only [map_add]
    exact MemLp.toLp_add _ _
  map_smul' z v := by
    simp only [map_smul]
    exact MemLp.toLp_const_smul z _

def Cfull (f : Vplus F ζ hζ D) (v : Vminus F ζ hζ D) : ℂ :=
  ∫ ω, star (A.fullSourceAngular f ω) * A.fullTargetAngular v ω ∂fullNu A

def fullBplus (f g : Vplus F ζ hζ D) : ℂ :=
  ∫ ω, star (A.fullSourceAngular f ω) * A.fullSourceAngular g ω ∂fullNu A

def fullBminus (v w : Vminus F ζ hζ D) : ℂ :=
  ∫ ω, star (A.fullTargetAngular v ω) * A.fullTargetAngular w ω ∂fullNu A

theorem full_restrictions_representation :
    IsProbabilityMeasure (fullNu A) ∧
    (∀ f : Vplus F ζ hζ D, MemLp (A.fullSourceAngular f) 2 (fullNu A) ∧
      (fullQplus A f : FullOmega F ζ hζ D → ℂ) =ᵐ[fullNu A] A.fullSourceAngular f) ∧
    (∀ v : Vminus F ζ hζ D, MemLp (A.fullTargetAngular v) 2 (fullNu A) ∧
      (fullQminus A v : FullOmega F ζ hζ D → ℂ) =ᵐ[fullNu A] A.fullTargetAngular v) := by
  exact ⟨actual_fullNu_probability A,
    fun f => ⟨(actual_full_angular_memLp A).1 f,
      MemLp.coeFn_toLp ((actual_full_angular_memLp A).1 f)⟩,
    fun v => ⟨(actual_full_angular_memLp A).2 v,
      MemLp.coeFn_toLp ((actual_full_angular_memLp A).2 v)⟩⟩

theorem full_pairing_integrable (f g : Vplus F ζ hζ D) (v w : Vminus F ζ hζ D) :
    Integrable (fun ω => star (A.fullSourceAngular f ω) * A.fullTargetAngular v ω) (fullNu A) ∧
    Integrable (fun ω => star (A.fullSourceAngular f ω) * A.fullSourceAngular g ω) (fullNu A) ∧
    Integrable (fun ω => star (A.fullTargetAngular v ω) * A.fullTargetAngular w ω) (fullNu A) := by
  obtain ⟨_, hp, hm⟩ := full_restrictions_representation A
  exact ⟨scalar_pair_integrable (hp f).1 (hm v).1,
    scalar_pair_integrable (hp f).1 (hp g).1,
    scalar_pair_integrable (hm v).1 (hm w).1⟩

theorem full_pairing_sesquilinear
    (f g : Vplus F ζ hζ D) (v w : Vminus F ζ hζ D) (z : ℂ) :
    Cfull A (f + g) v = Cfull A f v + Cfull A g v ∧
    Cfull A (z • f) v = star z * Cfull A f v ∧
    Cfull A f (v + w) = Cfull A f v + Cfull A f w ∧
    Cfull A f (z • v) = z * Cfull A f v := by
  have hi (a) (b) := (full_pairing_integrable A a a b b).1
  constructor
  · simp only [Cfull, map_add, Pi.add_apply, star_add, add_mul]
    exact integral_add (hi f v) (hi g v)
  constructor
  · simp only [Cfull, map_smul, Pi.smul_apply, smul_eq_mul, star_mul, mul_assoc]
    simp_rw [mul_left_comm (star _) (star z)]
    exact integral_const_mul (star z) _
  constructor
  · simp only [Cfull, map_add, Pi.add_apply, mul_add]
    exact integral_add (hi f v) (hi f w)
  · simp only [Cfull, map_smul, Pi.smul_apply, smul_eq_mul]
    simp_rw [mul_left_comm (star _) z]
    exact integral_const_mul z _

private theorem compact_full_restrictions_injective :
    Function.Injective (fullQplus A) ∧ Function.Injective (fullQminus A) := by
  classical
  by_cases hU : Nonempty (Level F ζ hζ)
  · obtain ⟨U⟩ := hU
    letI := A.fullBeta_open_positive
    letI := A.fullBeta_finite
    letI : (fullNu A).IsOpenPosMeasure := Measure.isOpenPosMeasure_smul A.fullBeta
      (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
    constructor
    · intro f g h
      have he : A.fullSourceAngular f = A.fullSourceAngular g := by
        apply (Continuous.ae_eq_iff_eq (fullNu A)
          (actual_full_source_continuous A f) (actual_full_source_continuous A g)).mp
        obtain ⟨_, hp, _⟩ := full_restrictions_representation A
        have h' : (fullQplus A f : FullOmega F ζ hζ D → ℂ) =ᵐ[fullNu A]
            (fullQplus A g : FullOmega F ζ hζ D → ℂ) := by rw [h]
        exact (hp f).2.symm.trans (h'.trans (hp g).2)
      apply Subtype.ext
      have hz := compact_scalar_normOne_detect D
        (H.disintegration (A.atlasLevel U)).radial _ (f.val - g.val) (by
          intro k
          change f.val.val k.val - g.val.val k.val = 0
          rw [← A.full_source_formula f k, ← A.full_source_formula g k, he, sub_self])
      exact sub_eq_zero.mp hz
    · intro v w h
      have he : A.fullTargetAngular v = A.fullTargetAngular w := by
        apply (Continuous.ae_eq_iff_eq (fullNu A)
          (actual_full_target_continuous A v) (actual_full_target_continuous A w)).mp
        obtain ⟨_, _, hm⟩ := full_restrictions_representation A
        have h' : (fullQminus A v : FullOmega F ζ hζ D → ℂ) =ᵐ[fullNu A]
            (fullQminus A w : FullOmega F ζ hζ D → ℂ) := by rw [h]
        exact (hm v).2.symm.trans (h'.trans (hm w).2)
      apply Subtype.ext
      have hz := compact_scalar_normOne_detect D
        (H.disintegration (A.atlasLevel U)).radial _ (v.val - w.val) (by
          intro k
          change v.val.val k.val - w.val.val k.val = 0
          rw [← A.full_target_formula v k, ← A.full_target_formula w k, he, sub_self])
      exact sub_eq_zero.mp hz
  · letI : IsEmpty (Level F ζ hζ) := not_nonempty_iff.mp hU
    have hp : sourceCore F ζ hζ D = ⊥ := by
      simp [sourceCore, KPGlobalEisensteinData.hcHeckeCore]
    have hm : targetCore F ζ hζ D = ⊥ := by
      simp [targetCore, KPGlobalEisensteinData.hcHeckeCore]
    constructor
    · intro f g _
      apply Subtype.ext
      exact (by simpa [hp] using f.property : f.val = 0).trans
        (by simpa [hp] using g.property : g.val = 0).symm
    · intro v w _
      apply Subtype.ext
      exact (by simpa [hm] using v.property : v.val = 0).trans
        (by simpa [hm] using w.property : w.val = 0).symm

theorem full_same_side_positive :
    (∀ f : Vplus F ζ hζ D, (fullBplus A f f).im = 0 ∧
      0 ≤ (fullBplus A f f).re ∧ (fullBplus A f f = 0 ↔ f = 0)) ∧
    (∀ v : Vminus F ζ hζ D, (fullBminus A v v).im = 0 ∧
      0 ≤ (fullBminus A v v).re ∧ (fullBminus A v v = 0 ↔ v = 0)) := by
  obtain ⟨hp, hm⟩ := compact_full_restrictions_injective A
  obtain ⟨_, hpr, hmr⟩ := full_restrictions_representation A
  have he (a b : FullOmega F ζ hζ D → ℂ) (x y : Lp ℂ 2 (fullNu A))
      (hx : (x : FullOmega F ζ hζ D → ℂ) =ᵐ[fullNu A] a)
      (hy : (y : FullOmega F ζ hζ D → ℂ) =ᵐ[fullNu A] b) :
      (∫ ω, star (a ω) * b ω ∂fullNu A) = inner ℂ x y := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hx, hy] with ω hω kω
    simp [hω, kω, RCLike.inner_apply, mul_comm]
  constructor
  · intro f
    unfold fullBplus
    rw [he _ _ _ _ (hpr f).2 (hpr f).2]
    refine ⟨inner_self_im (𝕜 := ℂ) _, inner_self_nonneg (𝕜 := ℂ), ?_⟩
    rw [inner_self_eq_zero]
    exact ⟨fun h => hp (h.trans (map_zero _).symm), fun h => by simp [h]⟩
  · intro v
    unfold fullBminus
    rw [he _ _ _ _ (hmr v).2 (hmr v).2]
    refine ⟨inner_self_im (𝕜 := ℂ) _, inner_self_nonneg (𝕜 := ℂ), ?_⟩
    rw [inner_self_eq_zero]
    exact ⟨fun h => hm (h.trans (map_zero _).symm), fun h => by simp [h]⟩

theorem full_level_compatibility (U : Level F ζ hζ)
    (f g : fixedPlus F ζ hζ D U) (v w : fixedMinus F ζ hζ D U) :
    A.fullSourceAngular f.val = A.sourceAngular U f ∘ fullToLevel F ζ hζ D U ∧
    A.fullTargetAngular v.val = A.targetAngular U v ∘ fullToLevel F ζ hζ D U ∧
    Measure.map (fullToLevel F ζ hζ D U) (fullNu A) = nu A U ∧
    Cfull A f.val v.val = cross A U f v ∧
    fullBplus A f.val g.val = Bplus A U f g ∧
    fullBminus A v.val w.val = Bminus A U v w  := by
  letI : BorelSpace (FullOmega F ζ hζ D) := ⟨rfl⟩
  letI : BorelSpace (Omega F ζ hζ D U) := ⟨rfl⟩
  have hc : Continuous (fullToLevel F ζ hζ D U) :=
    continuous_quotient_mk'.quotient_lift _
  have hm := hc.measurable
  have hmass : A.fullBeta Set.univ = A.beta U Set.univ := by
    rw [← A.beta_from_full U, Measure.map_apply hm MeasurableSet.univ]
    simp
  have hnu : Measure.map (fullToLevel F ζ hζ D U) (fullNu A) = nu A U := by
    rw [fullNu, nu, Measure.map_smul _ hm.aemeasurable, A.beta_from_full U, hmass]
  have hp (a : fixedPlus F ζ hζ D U) :
      A.fullSourceAngular a.val = A.sourceAngular U a ∘ fullToLevel F ζ hζ D U := by
    funext ω
    induction ω using Quotient.inductionOn with
    | h g => exact (A.full_source_formula a.val g).trans (A.source_formula U a g).symm
  have hn (b : fixedMinus F ζ hζ D U) :
      A.fullTargetAngular b.val = A.targetAngular U b ∘ fullToLevel F ζ hζ D U := by
    funext ω
    induction ω using Quotient.inductionOn with
    | h g => exact (A.full_target_formula b.val g).trans (A.target_formula U b g).symm
  have he (a : Omega F ζ hζ D U → ℂ) (ha : AEStronglyMeasurable a (nu A U)) :
      (∫ ω, a (fullToLevel F ζ hζ D U ω) ∂fullNu A) = ∫ ω, a ω ∂nu A U := by
    rw [← hnu] at ha ⊢
    exact (integral_map hm.aemeasurable ha).symm
  obtain ⟨hi, hj, hk⟩ := pairing_integrable A U f g v w
  refine ⟨hp f, hn v, hnu, ?_, ?_, ?_⟩
  · unfold Cfull cross
    rw [hp f, hn v]
    exact he _ hi.aestronglyMeasurable
  · unfold fullBplus Bplus
    rw [hp f, hp g]
    exact he _ hj.aestronglyMeasurable
  · unfold fullBminus Bminus
    rw [hn v, hn w]
    exact he _ hk.aestronglyMeasurable

theorem level_pairing_compatibility (V U : Level F ζ hζ) (h)
    (f g : fixedPlus F ζ hζ D U) (v w : fixedMinus F ζ hζ D U) :
    cross A V (includePlus V U h f) (includeMinus V U h v) = cross A U f v ∧
    Bplus A V (includePlus V U h f) (includePlus V U h g) = Bplus A U f g ∧
    Bminus A V (includeMinus V U h v) (includeMinus V U h w) = Bminus A U v w  := by
  have hU := full_level_compatibility A U f g v w
  have hV := full_level_compatibility A V (includePlus V U h f)
    (includePlus V U h g) (includeMinus V U h v) (includeMinus V U h w)
  simp only [includePlus_scalar, includeMinus_scalar] at hV
  exact ⟨hV.2.2.2.1.symm.trans hU.2.2.2.1,
    hV.2.2.2.2.1.symm.trans hU.2.2.2.2.1, hV.2.2.2.2.2.symm.trans hU.2.2.2.2.2⟩

theorem full_radial_angular_decomposition
    (U : Level F ζ hζ) (s : ℂ) (r : KPMsFixedHaarDisintegration.Radius)
    (f : Vplus F ζ hζ D) (v : Vminus F ζ hζ D) (g : NormOne F ζ hζ D) :
    (A.sourceFlat s f).val
      (KPMsFixedHaarDisintegration.radialSection F ζ hζ
        (H.disintegration (A.atlasLevel U)).radial.slot r * g.val) =
      KPGlobalExceptionalParameter.realLogPower r.val (2 / 3 + s) *
        A.fullSourceAngular f (Quotient.mk _ g) ∧
    (A.targetFlat s v).val
      (KPMsFixedHaarDisintegration.radialSection F ζ hζ
        (H.disintegration (A.atlasLevel U)).radial.slot r * g.val) =
      KPGlobalExceptionalParameter.realLogPower r.val (1 / 3 - s) *
        A.fullTargetAngular v (Quotient.mk _ g) := by
  obtain ⟨J, hJ⟩ := CompactCoreTransport.scalarSmooth_exists_right_level U _ f.val
    (compact_source_core_smooth f.property)
  obtain ⟨L, hL⟩ := CompactCoreTransport.scalarSmooth_exists_right_level U _ v.val
    (compact_target_core_smooth v.property)
  let fJ : fixedPlus F ζ hζ D J := ⟨f, hJ⟩
  let vL : fixedMinus F ζ hζ D L := ⟨v, hL⟩
  have hpf := (radial_angular_decomposition A J s ⟨1, by norm_num⟩ fJ 0 g).1
  have hmv := (radial_angular_decomposition A L s ⟨1, by norm_num⟩ 0 vL g).2
  have hf : (A.sourceFlat s f).val g.val = f.val.val g.val := by
    simpa only [(H.disintegration (A.atlasLevel J)).radial.section_one,
      one_mul, KPGlobalExceptionalParameter.realLogPower, Real.log_one,
      Complex.ofReal_zero, mul_zero, Complex.exp_zero, A.source_formula] using hpf
  have hv : (A.targetFlat s v).val g.val = v.val.val g.val := by
    simpa only [(H.disintegration (A.atlasLevel L)).radial.section_one,
      one_mul, KPGlobalExceptionalParameter.realLogPower, Real.log_one,
      Complex.ofReal_zero, mul_zero, Complex.exp_zero, A.target_formula] using hmv
  rw [A.full_source_formula, A.full_target_formula]
  constructor
  · rw [compact_source_radial_covariance, hf]
    rfl
  · rw [compact_target_radial_covariance, hv]
    rfl

def weylSmoothTransport (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ) :
    KPGlobalTorusBorelTwistCompatibility.Smooth F ζ hζ Q →ₗ[ℂ]
      (E F ζ hζ → ℂ) where
  toFun f t := f.val.val (weylTorusConjugation F ζ hζ t)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem target_actual_periodization
    (U : Level F ζ hζ)
    (reps : KPGlobalTorusPeriodizationInverse.PeriodizationRepresentatives F ζ hζ C)
    (hrep : ∀ a, ∃ y : Fˣ,
      reps.lift a = KPGlobalTorusPeriodizationInverse.rationalLift F ζ hζ y)
    (p : KPGlobalTorusBorelTwistCompatibility.Smooth F ζ hζ
      (KPGlobalTorusBorelTwistCompatibility.productModel F ζ hζ C))
    (v : fixedMinus F ζ hζ D U) (g : NormOne F ζ hζ D)
    (hv : ∀ t : E F ζ hζ,
      v.val.val.val (t.val * g.val) =
        KPGlobalTorusFunctionData.deltaHalf F ζ hζ t *
          weylSmoothTransport
            (KPGlobalTorusBorelTwistCompatibility.rationalModel F ζ hζ)
            (KPGlobalTorusPeriodizationInverse.periodization F ζ hζ C p) t) :
    A.targetAngular U v (Quotient.mk _ g) =
      ∑' a, p.val.val (reps.lift a).val := by
  rw [A.target_formula]
  have hh := hv 1
  simpa [weylSmoothTransport,
    KPGlobalTorusPeriodizationInverse.periodization_rational_formula F ζ hζ C reps hrep,
    KPGlobalTorusFunctionData.deltaHalf] using hh

end Pairing
end DedekindZetaZeroFree.KPMsRationalCompactCrossPairing

end
end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.UnipotentInvariance
section







noncomputable section
open scoped NumberField Classical NNReal
namespace DedekindZetaZeroFree.KPLiteralChamber
open KPLiteralRaw
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
private theorem sqrt_eq_halfPower (r : ℝ) (hr : 0 < r) :
    (Real.sqrt r : ℂ) = KPGlobalExceptionalParameter.realLogPower r (1 / 2) := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hr, Complex.ofReal_exp]
  unfold KPGlobalExceptionalParameter.realLogPower
  congr 1
  push_cast
  ring
 theorem normalized_multiplier (s : ℂ) (t : KPGlobalTorusFunctionData.E F ζ hζ) :
    KPGlobalExceptionalParameter.realLogPower
      (((KPGlobalTorusFunctionData.delta F ζ hζ t : ℝ≥0) : ℝ)) (1 / 2 + s) =
    KPGlobalTorusFunctionData.deltaHalf F ζ hζ t *
      KPGlobalTorusBorelTwistCompatibility.normPower F ζ hζ s t := by
  have hr : 0 < (((KPGlobalTorusFunctionData.delta F ζ hζ t : ℝ≥0) : ℝ)) := by
    exact_mod_cast (pos_iff_ne_zero.mpr (Units.ne_zero _))
  unfold KPGlobalTorusFunctionData.deltaHalf
  rw [sqrt_eq_halfPower _ hr]
  unfold KPGlobalExceptionalParameter.realLogPower KPGlobalTorusBorelTwistCompatibility.normPower
  rw [add_mul, Complex.exp_add]

def literalSource (K : Subgroup (G F ζ hζ)) (f : Flat F ζ hζ K) (s : ℂ) :
    KPMsRationalCompactCrossPairing.Source F ζ hζ s := by
  refine ⟨f.val s, ?_⟩
  intro r x g
  have h := (f.property.1 s).2 r x g
  rw [normalized_multiplier] at h
  change _ = KPGlobalTorusFunctionData.deltaHalf F ζ hζ r.val *
    ((KPGlobalCenterRationalCharacter.lambdaR F ζ hζ r : ℂ) *
      KPGlobalTorusBorelTwistCompatibility.normPower F ζ hζ s r.val) * f.val s g
  rw [h]
  ring

theorem literal_unipotent_invariance (K : Subgroup (G F ζ hζ)) (f : Flat F ζ hζ K) (s : ℂ)
    (x : KPAdeles F) (g : G F ζ hζ) :
    f.val s (KPGlobalTorusFunctionData.N F ζ hζ x * g) = f.val s g := by
  have h := (f.property.1 s).2 1 x g
  simpa [KPGlobalExceptionalParameter.realLogPower] using h
end DedekindZetaZeroFree.KPLiteralChamber

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.RankOne.TranslatedBigCellCoordinates
section







noncomputable section
open scoped NumberField Classical Matrix.Norms.Elementwise
open NumberField
set_option maxHeartbeats 1200000
namespace DedekindZetaZeroFree.KPLiteralChamber
open KPLiteralRaw
open KPAdelicCoverRestrictedProduct
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

 theorem tuple_prod (a : RestrictedCover F ζ hζ)
    (ha : ∀ q, a (Sum.inr q) = 1) :
    a = ((Finset.univ : Finset (InfinitePlace F)).toList.map
      (fun w => localToRestricted F ζ hζ (Sum.inl w) (a (Sum.inl w)))).prod := by
  apply RestrictedProduct.ext
  intro v
  change a v = (RestrictedProduct.evalMonoidHom _ v) _
  rw [map_list_prod, List.map_map]
  cases v with
  | inl w =>
    simp only [Function.comp_def, localToRestricted, RestrictedProduct.mulSingleMonoidHom_apply]
    simp only [RestrictedProduct.evalMonoidHom_apply, RestrictedProduct.coe_mulSingle_apply]
    have he : (fun x : InfinitePlace F => Pi.mulSingle (Sum.inl x) (a (Sum.inl x)) (Sum.inl w)) =
        fun x => if x = w then a (Sum.inl w) else 1 := by
      funext x
      by_cases h : x=w
      · subst x; simp
      · simp [Pi.mulSingle_apply, Sum.inl_injective.ne h, h]
    rw [he]
    rw [List.prod_map_eq_pow_single w _ (by intro x hx _; simp [hx])]
    rw [List.nodup_iff_count_le_one.mp (Finset.nodup_toList _) w |>.antisymm
      (Nat.succ_le_of_lt (List.count_pos_iff.mpr (by simp)))]
    simp
  | inr q =>
    simp [ha, localToRestricted, Function.comp_def, RestrictedProduct.coe_mulSingle_apply, Pi.mulSingle_apply]
def sectionTuple (r : InfinitePlace F → Matrix.GeneralLinearGroup (Fin 2) ℂ) :
    RestrictedCover F ζ hζ :=
  ⟨fun v => match v with
    | Sum.inl w => KPLocalCover.sectionMap F ζ hζ (Sum.inl w)
        (Matrix.GeneralLinearGroup.map (InfinitePlace.Completion.ringEquivComplexOfIsComplex
          (KPHilbert.infinite_isComplex F ζ hζ w)).symm.toRingHom (r w))
    | Sum.inr _ => 1,
    Filter.Eventually.of_forall (by intro v; cases v <;> simp [compact])⟩
 theorem sectionTuple_insertion
    (r : InfinitePlace F → Matrix.GeneralLinearGroup (Fin 2) ℂ) :
    scalarQuotient F ζ hζ (amalgamation F ζ hζ (sectionTuple F ζ hζ r)) =
      KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (fun w => Matrix.ProjGenLinGroup.mk (r w)) := by
  rw [tuple_prod F ζ hζ (sectionTuple F ζ hζ r) (by intro q; rfl)]
  rw [map_list_prod, map_list_prod, List.map_map, List.map_map]
  exact (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.2.2.2 r |>.symm
 def complexSectionHom (w : InfinitePlace F) :
    Matrix.GeneralLinearGroup (Fin 2) ℂ →* KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inl w) where
  toFun r := KPLocalCover.sectionMap F ζ hζ (Sum.inl w)
    (Matrix.GeneralLinearGroup.map (InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (KPHilbert.infinite_isComplex F ζ hζ w)).symm.toRingHom r)
  map_one' := by simp [KPLocalCover.sectionMap]; rfl
  map_mul' := by
    intro r s
    change KPLocalCover.CubicGL2Raw.mk _ 1 = KPLocalCover.CubicGL2Raw.mk _ _
    congr 1
    · simp
    · simp [KPLocalChartTopology.complex_sigmaTwo_eq_one]
 def diagonalUnit (x : ℂ) : ℂˣ := if h : x=0 then 1 else Units.mk0 x h
def rightMatrix (x : Fin 3 → ℂ) : Matrix.GeneralLinearGroup (Fin 2) ℂ :=
  KubotaRankTwo.n ℂ (x 0) * KubotaRankTwo.d ℂ (diagonalUnit (x 1)) 1 *
    KPStandardLocalRootLifts.lowerN ℂ (x 2)
def leftMatrix (x : Fin 3 → ℂ) : Matrix.GeneralLinearGroup (Fin 2) ℂ :=
  KPStandardLocalRootLifts.lowerN ℂ (x 0) * KubotaRankTwo.d ℂ (diagonalUnit (x 1)) 1 *
    KubotaRankTwo.n ℂ (x 2)
private theorem mapped_diagonalUnit (w : InfinitePlace F) (x : ℂ) :
    Units.map (InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (KPHilbert.infinite_isComplex F ζ hζ w)).symm.toRingHom (diagonalUnit x) =
      (if h : x=0 then (1 : (w.Completion)ˣ) else Units.mk0
        ((InfinitePlace.Completion.ringEquivComplexOfIsComplex
          (KPHilbert.infinite_isComplex F ζ hζ w)).symm x)
        (by
          intro hx
          apply h
          simpa using congrArg (InfinitePlace.Completion.ringEquivComplexOfIsComplex
            (KPHilbert.infinite_isComplex F ζ hζ w)) hx)) := by
  by_cases hx : x=0
  · simp [diagonalUnit, hx]
  · simp only [diagonalUnit, hx, ↓reduceDIte]
    apply Units.ext; rfl
theorem sectionTuple_right (x : KPGlobalResidualConstruction.ArchCoordinates F) :
    scalarQuotient F ζ hζ (amalgamation F ζ hζ
      (sectionTuple F ζ hζ (fun w => rightMatrix (x w)))) =
      KPGlobalResidualConstruction.archChart F ζ hζ x := by
  congr 2
  apply RestrictedProduct.ext
  intro v
  cases v with
  | inr q => rfl
  | inl w =>
    change complexSectionHom F ζ hζ w (rightMatrix (x w)) = _
    simp only [rightMatrix, map_mul]
    congr 1
    · congr 1
      · simp [complexSectionHom, KPStandardLocalRootLifts.N, KPLocalCover.sectionMap]
        apply Matrix.GeneralLinearGroup.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.map]
      · simp [complexSectionHom, KPStandardLocalRootLifts.A, KPLocalCover.sectionMap]
        rw [← mapped_diagonalUnit F ζ hζ w (x w 1)]
        apply Matrix.GeneralLinearGroup.ext
        intro i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.map]
    · simp [complexSectionHom, KPStandardLocalRootLifts.LowerN, KPLocalCover.sectionMap]
      apply Matrix.GeneralLinearGroup.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.map, KPStandardLocalRootLifts.lowerN]
theorem sectionTuple_left (x : KPGlobalTorusBorelTwistCompatibility.GroupArch F) :
    scalarQuotient F ζ hζ (amalgamation F ζ hζ
      (sectionTuple F ζ hζ (fun w => leftMatrix (x w)))) =
      KPGlobalTorusBorelTwistCompatibility.groupArchChart F ζ hζ x := by
  congr 2
  apply RestrictedProduct.ext
  intro v
  cases v with
  | inr q => rfl
  | inl w =>
    change complexSectionHom F ζ hζ w (leftMatrix (x w)) = _
    simp only [leftMatrix, map_mul]
    congr 1
    · congr 1
      · simp [complexSectionHom, KPStandardLocalRootLifts.LowerN, KPLocalCover.sectionMap]
        apply Matrix.GeneralLinearGroup.ext
        intro i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.map, KPStandardLocalRootLifts.lowerN]
      · simp [complexSectionHom, KPStandardLocalRootLifts.A, KPLocalCover.sectionMap]
        rw [← mapped_diagonalUnit F ζ hζ w (x w 1)]
        apply Matrix.GeneralLinearGroup.ext
        intro i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.map]
    · simp [complexSectionHom, KPStandardLocalRootLifts.N, KPLocalCover.sectionMap]
      apply Matrix.GeneralLinearGroup.ext
      intro i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.map]
theorem right_insertion (x : KPGlobalResidualConstruction.ArchCoordinates F) :
    KPGlobalResidualConstruction.archChart F ζ hζ x =
      KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (fun w => Matrix.ProjGenLinGroup.mk (rightMatrix (x w))) := by
  rw [← sectionTuple_right, sectionTuple_insertion]
theorem left_insertion (x : KPGlobalTorusBorelTwistCompatibility.GroupArch F) :
    KPGlobalTorusBorelTwistCompatibility.groupArchChart F ζ hζ x =
      KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (fun w => Matrix.ProjGenLinGroup.mk (leftMatrix (x w))) := by
  rw [← sectionTuple_left, sectionTuple_insertion]
theorem rightMatrix_val (x : Fin 3 → ℂ) (hx : x 1 ≠ 0) :
    (rightMatrix x).val = !![x 1 + x 0*x 2, x 0; x 2, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rightMatrix, diagonalUnit, hx,
    KPStandardLocalRootLifts.lowerN, Matrix.mul_apply, Fin.sum_univ_two]
theorem leftMatrix_val (x : Fin 3 → ℂ) (hx : x 1 ≠ 0) :
    (leftMatrix x).val = !![x 1, x 1*x 2; x 0*x 1, 1+x 0*x 1*x 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [leftMatrix, diagonalUnit, hx,
    KPStandardLocalRootLifts.lowerN, Matrix.mul_apply, Fin.sum_univ_two]
  ring
def rightCoordinates (M : Matrix (Fin 2) (Fin 2) ℂ) : Fin 3 → ℂ :=
  ![M 0 1 / M 1 1, M.det / (M 1 1)^2, M 1 0 / M 1 1]
 theorem rightCoordinates_nonzero (M : Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (hM : M.val 1 1 ≠ 0) : rightCoordinates M.val 1 ≠ 0 := by
  simp only [rightCoordinates, Matrix.cons_val_one, Matrix.cons_val_zero]
  exact div_ne_zero (Matrix.GeneralLinearGroup.det_ne_zero M) (pow_ne_zero _ hM)
theorem rightCoordinates_reconstruct (M : Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (hM : M.val 1 1 ≠ 0) :
    Matrix.ProjGenLinGroup.mk (rightMatrix (rightCoordinates M.val)) = Matrix.ProjGenLinGroup.mk M := by
  have he : rightMatrix (rightCoordinates M.val) =
      M * Matrix.GeneralLinearGroup.scalar (Fin 2) ((Units.mk0 (M.val 1 1) hM)⁻¹) := by
    apply Matrix.GeneralLinearGroup.ext
    rw [rightMatrix_val _ (rightCoordinates_nonzero M hM)]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_scalar,
        Units.val_inv_eq_inv_val, Units.val_mk0]
    all_goals simp [rightCoordinates, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.scalar]
    all_goals field_simp <;> ring
  rw [he, map_mul, Matrix.ProjGenLinGroup.mk_scalar, mul_one]
 def transitionMatrix (a : InfinitePlace F → Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (z₀ z : KPGlobalTorusBorelTwistCompatibility.GroupArch F)
    (w : InfinitePlace F) : Matrix.GeneralLinearGroup (Fin 2) ℂ :=
  (a w)⁻¹ * (leftMatrix (z₀ w))⁻¹ * leftMatrix (z w) * a w
private theorem transitionMatrix_base (a : InfinitePlace F → Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (z₀ : KPGlobalTorusBorelTwistCompatibility.GroupArch F) (w : InfinitePlace F) :
    transitionMatrix F a z₀ z₀ w = 1 := by unfold transitionMatrix; group
private theorem transitionMatrix_smooth
    (a : InfinitePlace F → Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (z₀ : KPGlobalTorusBorelTwistCompatibility.GroupArch F) (w : InfinitePlace F) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z => (transitionMatrix F a z₀ z w).val)
      (KPGlobalTorusBorelTwistCompatibility.groupArchDomain F) := by
  let P := fun z : KPGlobalTorusBorelTwistCompatibility.GroupArch F =>
    (a w)⁻¹.val * (leftMatrix (z₀ w))⁻¹.val *
      (!![z w 1, z w 1*z w 2; z w 0*z w 1, 1+z w 0*z w 1*z w 2]) * (a w).val
  have hp : ContDiff ℝ (⊤ : ℕ∞) P := by
    unfold P
    apply contDiff_pi.mpr; intro i
    apply contDiff_pi.mpr; intro j
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    fun_prop
  exact hp.contDiffOn.congr (by
    intro z hz
    simp only [transitionMatrix, Units.val_mul, leftMatrix_val _ (hz w)]
    rfl)
private theorem geometric_coordinates
    (a : InfinitePlace F → Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (z₀ : KPGlobalTorusBorelTwistCompatibility.GroupArch F)
    (hz₀ : z₀ ∈ KPGlobalTorusBorelTwistCompatibility.groupArchDomain F) :
    ∃ (O : Set (KPGlobalTorusBorelTwistCompatibility.GroupArch F))
      (q : KPGlobalTorusBorelTwistCompatibility.GroupArch F → KPGlobalResidualConstruction.ArchCoordinates F),
      IsOpen O ∧ z₀ ∈ O ∧ ContDiffOn ℝ (⊤ : ℕ∞) q O ∧
      Set.MapsTo q O (KPGlobalResidualConstruction.archDomain F) ∧
      ∀ z ∈ O, ∀ w, Matrix.ProjGenLinGroup.mk (rightMatrix (q z w)) =
        Matrix.ProjGenLinGroup.mk (transitionMatrix F a z₀ z w) := by
  let D := KPGlobalTorusBorelTwistCompatibility.groupArchDomain F
  let m := transitionMatrix F a z₀
  let O := D ∩ {z | ∀ w, (m z w).val 1 1 ≠ 0}
  let q := fun z w => rightCoordinates (m z w).val
  have hD : IsOpen D := KPGlobalTorusBorelTwistCompatibility.groupArchDomain_open F
  have hm (w : InfinitePlace F) : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => (m z w).val) D :=
    transitionMatrix_smooth F a z₀ w
  have he (w : InfinitePlace F) (i j : Fin 2) :
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => (m z w).val i j) D :=
    (contDiffOn_pi.mp (contDiffOn_pi.mp (hm w) i)) j
  have hO : IsOpen O := by
    have ho : IsOpen (⋂ w, D ∩ {z | (m z w).val 1 1 ≠ 0}) := by
      apply isOpen_iInter_of_finite
      intro w
      exact (he w 1 1).continuousOn.isOpen_inter_preimage hD
        (isOpen_ne_fun continuous_id continuous_const)
    convert ho using 1
    ext z
    simp only [O, Set.mem_iInter, Set.mem_inter_iff, Set.mem_setOf_eq]
    constructor
    · intro hz w; exact ⟨hz.1, hz.2 w⟩
    · intro hz; exact ⟨(hz (Classical.choice inferInstance)).1, fun w => (hz w).2⟩
  refine ⟨O, q, hO, ?_, ?_, ?_, ?_⟩
  · refine ⟨hz₀, ?_⟩
    intro w
    simp [m, transitionMatrix_base]
  · apply contDiffOn_pi.mpr; intro w
    apply contDiffOn_pi.mpr; intro i
    have hn : ∀ z ∈ O, (m z w).val 1 1 ≠ 0 := fun z hz => hz.2 w
    have hentry (i j : Fin 2) := (he w i j).mono (show O ⊆ D from fun _ hz => hz.1)
    have hdet : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => (m z w).val.det) O := by
      simp only [Matrix.det_fin_two]
      exact ((hentry 0 0).mul (hentry 1 1)).sub ((hentry 0 1).mul (hentry 1 0))
    fin_cases i <;> simp [q, rightCoordinates]
    · simpa only [div_eq_mul_inv] using! (hentry 0 1).mul ((hentry 1 1).inv hn)
    · simpa only [div_eq_mul_inv] using! hdet.mul
        (((hentry 1 1).pow 2).inv (fun z hz => pow_ne_zero _ (hn z hz)))
    · simpa only [div_eq_mul_inv] using! (hentry 1 0).mul ((hentry 1 1).inv hn)
  · intro z hz w
    exact rightCoordinates_nonzero (m z w) (hz.2 w)
  · intro z hz w
    exact rightCoordinates_reconstruct (m z w) (hz.2 w)

theorem literal_group_chart_local_transition (g : G F ζ hζ)
    (z₀ : KPGlobalTorusBorelTwistCompatibility.GroupArch F)
    (hz₀ : z₀ ∈ KPGlobalTorusBorelTwistCompatibility.groupArchDomain F) :
    ∃ (O : Set (KPGlobalTorusBorelTwistCompatibility.GroupArch F))
      (q : KPGlobalTorusBorelTwistCompatibility.GroupArch F → KPGlobalResidualConstruction.ArchCoordinates F),
      IsOpen O ∧ z₀ ∈ O ∧
      ContDiffOn ℝ (⊤ : ℕ∞) q O ∧
      Set.MapsTo q O (KPGlobalResidualConstruction.archDomain F) ∧
      ∀ z ∈ O, KPGlobalTorusBorelTwistCompatibility.groupArchChart F ζ hζ z * g =
        (KPGlobalTorusBorelTwistCompatibility.groupArchChart F ζ hζ z₀ * g) *
          KPGlobalResidualConstruction.archChart F ζ hζ (q z) := by
  let S := KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
  obtain ⟨e, he, _⟩ := PGLComplex.AdelicSlices.actual_product_splitting F ζ hζ
  let b := (e.symm g).1
  let c := (e.symm g).2
  have hg : g = S b * c.val := by
    change g = PGLComplex.AdelicSlices.archimedeanInsertion F ζ hζ b * c.val
    exact (e.apply_symm_apply g).symm.trans (he b c)
  let a : InfinitePlace F → Matrix.GeneralLinearGroup (Fin 2) ℂ := fun w => (b w).out
  have hb : (fun w => Matrix.ProjGenLinGroup.mk (a w)) = b := by
    funext w
    exact Quotient.out_eq (b w)
  obtain ⟨O, q, hO, hzO, hq, hqD, hmat⟩ := geometric_coordinates F a z₀ hz₀
  refine ⟨O, q, hO, hzO, hq, hqD, ?_⟩
  intro z hz
  have hs := KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ
  let s : KPSmoothActualFlowData.GInfinity F →* KPLiteralRaw.G F ζ hζ :=
    { toFun := S
      map_one' := hs.1
      map_mul' := hs.2.1 }
  let l : KPGlobalTorusBorelTwistCompatibility.GroupArch F → KPSmoothActualFlowData.GInfinity F :=
    fun z w => Matrix.ProjGenLinGroup.mk (leftMatrix (z w))
  have hqS : KPGlobalResidualConstruction.archChart F ζ hζ (q z) =
      s (b⁻¹ * (l z₀)⁻¹ * l z * b) := by
    rw [right_insertion]
    apply congrArg S
    funext w
    rw [hmat z hz w]
    simp only [transitionMatrix, map_mul, map_inv, Pi.mul_apply, Pi.inv_apply, l]
    rw [congrFun hb w]
  have hc : Commute (s (b⁻¹ * (l z₀)⁻¹ * l z * b)) c.val := by
    have h1 (d : KPSmoothActualFlowData.GInfinity F) : e (d, 1) = s d := by
      change e (d, 1) = PGLComplex.AdelicSlices.archimedeanInsertion F ζ hζ d
      simpa only [Subgroup.coe_one, mul_one] using he d 1
    have h2 : e (1, c) = c.val := by
      rw [he]
      change S 1 * c.val = c.val
      change s 1 * c.val = c.val
      rw [map_one, one_mul]
    rw [← h1, ← h2]
    exact (show Commute (b⁻¹ * (l z₀)⁻¹ * l z * b, (1 : PGLComplex.AdelicSlices.finiteSubgroup F ζ hζ))
      (1, c) by unfold Commute SemiconjBy; simp).map e.toMonoidHom
  rw [hg, left_insertion, left_insertion, hqS]
  change s (l z) * (s b * c.val) = (s (l z₀) * (s b * c.val)) * s _
  have hcomm : c.val * s (b⁻¹ * (l z₀)⁻¹ * l z * b) =
      s (b⁻¹ * (l z₀)⁻¹ * l z * b) * c.val := hc.eq.symm
  calc
    _ = (s (l z₀) * s b * s (b⁻¹ * (l z₀)⁻¹ * l z * b)) * c.val := by
      rw [← mul_assoc (s (l z)), ← map_mul, ← map_mul, ← map_mul]
      apply congrArg (fun d => s d * c.val)
      group
    _ = _ := by rw [mul_assoc (s (l z₀) * s b), ← hcomm]; group

end DedekindZetaZeroFree.KPLiteralChamber

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.Height.ArchimedeanFactorization
section






noncomputable section
open scoped NumberField Classical Matrix
open NumberField
namespace DedekindZetaZeroFree.HeightGeometry
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

private theorem tuple_prod (a : KPAdelicCoverRestrictedProduct.RestrictedCover F ζ hζ)
    (ha : ∀ q, a (Sum.inr q) = 1) :
    a = ((Finset.univ : Finset (InfinitePlace F)).toList.map
      (fun w => KPAdelicCoverRestrictedProduct.localToRestricted F ζ hζ (Sum.inl w)
        (a (Sum.inl w)))).prod := by
  apply RestrictedProduct.ext
  intro v
  change a v = (RestrictedProduct.evalMonoidHom _ v) _
  rw [map_list_prod, List.map_map]
  cases v with
  | inl w =>
    simp only [Function.comp_def, KPAdelicCoverRestrictedProduct.localToRestricted,
      RestrictedProduct.mulSingleMonoidHom_apply,
      RestrictedProduct.evalMonoidHom_apply, RestrictedProduct.coe_mulSingle_apply]
    have he : (fun x : InfinitePlace F => Pi.mulSingle (Sum.inl x) (a (Sum.inl x)) (Sum.inl w)) =
        fun x => if x = w then a (Sum.inl w) else 1 := by
      funext x
      by_cases h : x = w
      · subst x; simp
      · simp [Pi.mulSingle_apply, Sum.inl_injective.ne h, h]
    rw [he, List.prod_map_eq_pow_single w _ (by intro x hx _; simp [hx])]
    rw [List.nodup_iff_count_le_one.mp (Finset.nodup_toList _) w |>.antisymm
      (Nat.succ_le_of_lt (List.count_pos_iff.mpr (by simp)))]
    simp
  | inr q =>
    simp [ha, KPAdelicCoverRestrictedProduct.localToRestricted, Function.comp_def,
      RestrictedProduct.coe_mulSingle_apply, Pi.mulSingle_apply]

private theorem sectionTuple_insertion
    (r : InfinitePlace F → Matrix.GeneralLinearGroup (Fin 2) ℂ) :
    KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
        (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ (KPLiteralChamber.sectionTuple F ζ hζ r)) =
      PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ
        (fun w => Matrix.ProjGenLinGroup.mk (r w)) := by
  rw [tuple_prod F ζ hζ (KPLiteralChamber.sectionTuple F ζ hζ r) (by intro q; rfl)]
  rw [map_list_prod, map_list_prod, List.map_map, List.map_map]
  exact (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.2.2.2 r |>.symm

private lemma gl_map_d {K L : Type*} [Field K] [Field L] (φ : K →+* L) (u v : Kˣ) :
    Matrix.GeneralLinearGroup.map φ (KubotaRankTwo.d K u v) =
      KubotaRankTwo.d L (Units.map φ u) (Units.map φ v) := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [KubotaRankTwo.d, Matrix.GeneralLinearGroup.map_apply, Units.coe_map]

private lemma gl_map_n {K L : Type*} [Field K] [Field L] (φ : K →+* L) (t : K) :
    Matrix.GeneralLinearGroup.map φ (KubotaRankTwo.n K t) = KubotaRankTwo.n L (φ t) := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [KubotaRankTwo.n, Matrix.GeneralLinearGroup.map_apply]

private theorem archDiagonalLift_eq_insertion (u : InfinitePlace F → ℂˣ) :
    KPGlobalTorusFunctionData.archDiagonalLift F ζ hζ (fun w => (u w : ℂ)) =
      PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ
        (fun w => Matrix.ProjGenLinGroup.mk (KubotaRankTwo.d ℂ (u w) 1)) := by
  unfold KPGlobalTorusFunctionData.archDiagonalLift
  have ht : KPGlobalTorusFunctionData.archDiagonalTuple F ζ hζ (fun w => (u w : ℂ)) =
      KPLiteralChamber.sectionTuple F ζ hζ (fun w => KubotaRankTwo.d ℂ (u w) 1) := by
    apply RestrictedProduct.ext
    intro v
    cases v with
    | inl w =>
      change KPLocalCover.sectionMap F ζ hζ (Sum.inl w)
          (KubotaRankTwo.d (KPHilbert.Completion F (Sum.inl w))
            (if h : ((u w : ℂˣ) : ℂ) = 0 then 1 else Units.mk0
              ((InfinitePlace.Completion.ringEquivComplexOfIsComplex
                (KPHilbert.infinite_isComplex F ζ hζ w)).symm (u w : ℂ)) _) 1) = _
      simp only [Units.ne_zero, ↓reduceDIte, KPLiteralChamber.sectionTuple, gl_map_d]
      congr 1
      apply Units.ext
      simp [Units.coe_map]
    | inr q => rfl
  rw [ht, sectionTuple_insertion]

 def adeleOfArch (c : InfinitePlace F → ℂ) : KPGlobalTorusFunctionData.Adeles F :=
  ((fun w => (InfinitePlace.Completion.ringEquivComplexOfIsComplex
    (KPHilbert.infinite_isComplex F ζ hζ w)).symm (c w)), 0)

private theorem N_eq_insertion (c : InfinitePlace F → ℂ) :
    KPGlobalTorusFunctionData.N F ζ hζ (adeleOfArch F ζ hζ c) =
      PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ
        (fun w => Matrix.ProjGenLinGroup.mk (KubotaRankTwo.n ℂ (c w))) := by
  unfold KPGlobalTorusFunctionData.N
  have ht : KPGlobalTorusFunctionData.rootTuple F ζ hζ (adeleOfArch F ζ hζ c) =
      KPLiteralChamber.sectionTuple F ζ hζ (fun w => KubotaRankTwo.n ℂ (c w)) := by
    apply RestrictedProduct.ext
    intro v
    cases v with
    | inl w =>
      change KPLocalCover.sectionMap F ζ hζ (Sum.inl w)
        (KubotaRankTwo.n (KPHilbert.Completion F (Sum.inl w))
          ((InfinitePlace.Completion.ringEquivComplexOfIsComplex
            (KPHilbert.infinite_isComplex F ζ hζ w)).symm (c w))) = _
      simp only [KPLiteralChamber.sectionTuple, gl_map_n]
      rfl
    | inr q =>
      change KPStandardLocalRootLifts.N F ζ hζ (Sum.inr q) 0 = 1
      simp
  rw [ht, sectionTuple_insertion]

 def archDen (A : Matrix (Fin 2) (Fin 2) ℂ) : ℝ := ‖A 1 0‖ ^ 2 + ‖A 1 1‖ ^ 2
 def archS (A : Matrix (Fin 2) (Fin 2) ℂ) : ℝ := Real.sqrt (archDen A)
 lemma archDen_pos (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.det ≠ 0) : 0 < archDen A := by
  unfold archDen
  have h : A 1 0 ≠ 0 ∨ A 1 1 ≠ 0 := by
    by_contra hc; push Not at hc
    exact hA (by rw [Matrix.det_fin_two]; simp [hc.1, hc.2])
  rcases h with h | h
  · nlinarith [norm_pos_iff.mpr h, sq_nonneg ‖A 1 1‖, sq_nonneg ‖A 1 0‖]
  · nlinarith [norm_pos_iff.mpr h, sq_nonneg ‖A 1 1‖, sq_nonneg ‖A 1 0‖]
private lemma archS_sq (A : Matrix (Fin 2) (Fin 2) ℂ) : archS A ^ 2 = archDen A :=
  Real.sq_sqrt (by unfold archDen; positivity)
private lemma archS_pos (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.det ≠ 0) : 0 < archS A :=
  Real.sqrt_pos.mpr (archDen_pos A hA)
 def archK (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![star (A 1 1) / ((archS A : ℝ) : ℂ), -star (A 1 0) / ((archS A : ℝ) : ℂ);
     A 1 0 / ((archS A : ℝ) : ℂ), A 1 1 / ((archS A : ℝ) : ℂ)]
 def archY (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.det ≠ 0) : ℂˣ :=
  Units.mk0 (A.det / ((archDen A : ℝ) : ℂ))
    (div_ne_zero hA (by simp only [ne_eq, Complex.ofReal_eq_zero]; exact ne_of_gt (archDen_pos A hA)))
 def archX (A : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  (A 0 0 * star (A 1 0) + A 0 1 * star (A 1 1)) / A.det
private lemma archK_mul_star (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.det ≠ 0) :
    archK A * star (archK A) = 1 := by
  have hspos : 0 < archS A := archS_pos A hA
  have hs : ((archS A : ℝ) : ℂ) ≠ 0 := by
    simp only [ne_eq, Complex.ofReal_eq_zero]; exact ne_of_gt hspos
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [archK, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply,
      star_div₀, star_inv₀, star_star, Complex.conj_ofReal, Complex.mul_conj',
      Complex.conj_mul', ← Complex.ofReal_add, ← Complex.ofReal_pow,
      archS_sq, archDen, Complex.ofReal_inj]
  · rw [abs_of_pos hspos]; field_simp; rw [archS_sq]; unfold archDen; ring
  · ring
  · ring
  · rw [abs_of_pos hspos]; field_simp; rw [archS_sq]; unfold archDen; ring
private lemma archK_det (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.det ≠ 0) :
    (archK A).det = 1 := by
  have hspos : 0 < archS A := archS_pos A hA
  have hs : ((archS A : ℝ) : ℂ) ≠ 0 := by
    simp only [ne_eq, Complex.ofReal_eq_zero]; exact ne_of_gt hspos
  rw [Matrix.det_fin_two]
  simp only [archK, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.empty_val', Matrix.cons_val_fin_one]
  field_simp
  rw [Complex.star_def, Complex.conj_mul', Complex.conj_mul']
  rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_pow]
  rw [sub_neg_eq_add, ← Complex.ofReal_add, Complex.ofReal_inj, archS_sq]
  unfold archDen
  ring
private lemma archK_mem (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.det ≠ 0) :
    archK A ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  exact ⟨Matrix.mem_unitaryGroup_iff.mpr (archK_mul_star A hA), archK_det A hA⟩
private lemma archY_norm (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.det ≠ 0) :
    ‖(archY A hA : ℂ)‖ = ‖A.det‖ / archDen A := by
  rw [archY, Units.val_mk0, norm_div, Complex.norm_of_nonneg (le_of_lt (archDen_pos A hA))]
private lemma archY_archX_left (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.det ≠ 0) :
    (archY A hA : ℂ) * (star (A 1 1) + archX A * A 1 0) = A 0 0 := by
  have hden : ((archDen A : ℝ) : ℂ) ≠ 0 := by
    simp only [ne_eq, Complex.ofReal_eq_zero]; exact ne_of_gt (archDen_pos A hA)
  rw [archY, archX, Units.val_mk0]
  field_simp
  rw [Matrix.det_fin_two, Complex.star_def]
  ring_nf
  rw [mul_assoc, Complex.mul_conj', mul_assoc, Complex.mul_conj']
  rw [← mul_add, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add]
  rw [show ‖A 1 1‖ ^ 2 + ‖A 1 0‖ ^ 2 = archDen A by unfold archDen; ring]
private lemma archY_archX_right (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.det ≠ 0) :
    (archY A hA : ℂ) * (-star (A 1 0) + archX A * A 1 1) = A 0 1 := by
  have hden : ((archDen A : ℝ) : ℂ) ≠ 0 := by
    simp only [ne_eq, Complex.ofReal_eq_zero]; exact ne_of_gt (archDen_pos A hA)
  rw [archY, archX, Units.val_mk0]
  field_simp
  rw [Matrix.det_fin_two, Complex.star_def]
  ring_nf
  rw [mul_comm (A 1 1) (A 0 1), mul_assoc, mul_assoc, Complex.mul_conj', Complex.mul_conj']
  rw [← mul_add, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add]
  rw [show ‖A 1 1‖ ^ 2 + ‖A 1 0‖ ^ 2 = archDen A by unfold archDen; ring]
private lemma arch_matrix_identity (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.det ≠ 0) :
    (KubotaRankTwo.d ℂ (archY A hA) 1 : Matrix (Fin 2) (Fin 2) ℂ) *
      (KubotaRankTwo.n ℂ (archX A) : Matrix (Fin 2) (Fin 2) ℂ) * archK A =
      Matrix.scalar (Fin 2) (((archS A : ℝ) : ℂ)⁻¹) * A := by
  have hspos : 0 < archS A := archS_pos A hA
  have hs : ((archS A : ℝ) : ℂ) ≠ 0 := by
    simp only [ne_eq, Complex.ofReal_eq_zero]; exact ne_of_gt hspos
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [archK, KubotaRankTwo.d, KubotaRankTwo.n, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.empty_val', Matrix.cons_val_fin_one]
  · rw [← archY_archX_left A hA]; field_simp; rw [Complex.star_def]
  · rw [← archY_archX_right A hA]; field_simp; rw [Complex.star_def]
  · field_simp
  · field_simp

theorem archimedean_factorization (a : PGLComplex.AdelicSlicesRaw.ArchGroup F) :
    ∃ (y : InfinitePlace F → ℂˣ) (x : KPGlobalTorusFunctionData.Adeles F)
      (u : InfinitePlace F → KPCplxCharacterHaar.ComplexSU2),
      PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ a =
        (KPGlobalTorusFunctionData.archDiagonalLift F ζ hζ (fun w => (y w : ℂ)) *
          KPGlobalTorusFunctionData.N F ζ hζ x) *
        PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ
          (fun w => Matrix.ProjGenLinGroup.mk (KPCplxCharacterHaar.complexSU2Embedding (u w))) ∧
      ∀ w, ‖(y w : ℂ)‖ = ‖((a w).out : Matrix (Fin 2) (Fin 2) ℂ).det‖ /
        (‖(a w).out 1 0‖ ^ 2 + ‖(a w).out 1 1‖ ^ 2) := by
  let Aw : InfinitePlace F → Matrix (Fin 2) (Fin 2) ℂ := fun w => ((a w).out : Matrix (Fin 2) (Fin 2) ℂ)
  have hAw : ∀ w, (Aw w).det ≠ 0 := fun w => Matrix.GeneralLinearGroup.det_ne_zero (a w).out
  have hhom : ∀ g h : PGLComplex.AdelicSlicesRaw.ArchGroup F,
      PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ (g * h) =
        PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ g *
          PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ h :=
    (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.1
  refine ⟨fun w => archY (Aw w) (hAw w), adeleOfArch F ζ hζ (fun w => archX (Aw w)),
    fun w => ⟨archK (Aw w), archK_mem (Aw w) (hAw w)⟩, ?_, ?_⟩
  · symm
    rw [archDiagonalLift_eq_insertion F ζ hζ, N_eq_insertion F ζ hζ]
    rw [← hhom, ← hhom]
    congr 1
    funext w
    simp only [Pi.mul_apply]
    rw [← map_mul, ← map_mul]
    have hGL : (KubotaRankTwo.d ℂ (archY (Aw w) (hAw w)) 1 *
          KubotaRankTwo.n ℂ (archX (Aw w)) *
          KPCplxCharacterHaar.complexSU2Embedding (⟨archK (Aw w), archK_mem (Aw w) (hAw w)⟩)) =
        Matrix.GeneralLinearGroup.scalar (Fin 2)
          (Units.mk0 (((archS (Aw w) : ℝ) : ℂ)⁻¹) (by
            simp only [ne_eq, inv_eq_zero, Complex.ofReal_eq_zero]
            exact ne_of_gt (archS_pos (Aw w) (hAw w)))) * (a w).out := by
      apply Units.ext
      simp only [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar]
      exact arch_matrix_identity (Aw w) (hAw w)
    rw [hGL, map_mul, Matrix.ProjGenLinGroup.mk_scalar, one_mul]
    exact Quotient.out_eq (a w)
  · intro w
    rw [archY_norm]
    rfl
end DedekindZetaZeroFree.HeightGeometry

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.SpatialRegularity.ExponentialOrbitRegularity
section






noncomputable section
open MeasureTheory
open scoped NumberField Classical Topology Matrix.Norms.Operator
namespace DedekindZetaZeroFree.KPSpatialNativeExponentialOrbit
open KPGlobalResidualConstruction KPLiteralChamber

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

 def expMatrix (a : KPSmoothActualFlowData.LieCoordinates F)
    (v : NumberField.InfinitePlace F) : Matrix.GeneralLinearGroup (Fin 2) ℂ :=
  KPSmoothActualFlowData.matrixExponential (KPSmoothActualFlowData.sl2Matrix (fun j => a (v,j)))

private theorem expMatrix_smooth (v : NumberField.InfinitePlace F) :
    ContDiff ℝ (⊤ : ℕ∞) (fun a => (expMatrix F a v).val) := by
  letI : NormedAddCommGroup (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.linftyOpNormedAddCommGroup
  letI : NormedSpace ℝ (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.linftyOpNormedSpace
  letI : NormedRing (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℝ (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.linftyOpNormedAlgebra
  let L : KPSmoothActualFlowData.LieCoordinates F →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
    { toFun := fun a => KPSmoothActualFlowData.sl2Matrix (fun j => a (v,j))
      map_add' := by intros; ext i j; fin_cases i <;> fin_cases j <;>
        simp [KPSmoothActualFlowData.sl2Matrix]; all_goals ring
      map_smul' := by intros; ext i j; fin_cases i <;> fin_cases j <;>
        simp [KPSmoothActualFlowData.sl2Matrix]; all_goals ring }
  have he : ContDiff ℝ (⊤ : ℕ∞)
      (NormedSpace.exp : Matrix (Fin 2) (Fin 2) ℂ → _) :=
    (show AnalyticOnNhd ℝ (NormedSpace.exp : Matrix (Fin 2) (Fin 2) ℂ → _) Set.univ from
      fun _ _ => NormedSpace.exp_analytic _).contDiff
  exact he.comp L.toContinuousLinearMap.contDiff

 def relativeMatrix (a₀ a : KPSmoothActualFlowData.LieCoordinates F)
    (v : NumberField.InfinitePlace F) : Matrix.GeneralLinearGroup (Fin 2) ℂ :=
  (expMatrix F a₀ v)⁻¹ * expMatrix F a v

theorem exponential_native_local_transition
    (a₀ : KPSmoothActualFlowData.LieCoordinates F) :
    ∃ (O : Set (KPSmoothActualFlowData.LieCoordinates F))
      (q : KPSmoothActualFlowData.LieCoordinates F → ArchCoordinates F),
      IsOpen O ∧ a₀ ∈ O ∧ ContDiffOn ℝ (⊤ : ℕ∞) q O ∧
      Set.MapsTo q O (archDomain F) ∧
      ∀ a ∈ O, KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (KPSmoothActualFlowData.exponential F a) =
        KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
          (KPSmoothActualFlowData.exponential F a₀) * archChart F ζ hζ (q a) := by
  let m := relativeMatrix F a₀
  have hm (v : NumberField.InfinitePlace F) : ContDiff ℝ (⊤ : ℕ∞) (fun a => (m a v).val) := by
    exact contDiff_const.mul (expMatrix_smooth F v)
  have hentry (v : NumberField.InfinitePlace F) (i j : Fin 2) :
      ContDiff ℝ (⊤ : ℕ∞) (fun a => (m a v).val i j) := by
    let ev : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] ℂ :=
      { toFun := fun M => M i j, map_add' := by intros; rfl, map_smul' := by intros; rfl }
    exact ev.toContinuousLinearMap.contDiff.comp (hm v)
  let O : Set (KPSmoothActualFlowData.LieCoordinates F) := {a | ∀ v, (m a v).val 1 1 ≠ 0}
  let q : KPSmoothActualFlowData.LieCoordinates F → ArchCoordinates F := fun a v =>
    rightCoordinates (m a v).val
  have hO : IsOpen O := by
    have he : O = ⋂ v : NumberField.InfinitePlace F, {a | (m a v).val 1 1 ≠ 0} := by
      ext a; simp [O]
    rw [he]
    exact isOpen_iInter_of_finite fun v => isOpen_ne_fun (hentry v 1 1).continuous continuous_const
  have hbase : a₀ ∈ O := by simp [O,m,relativeMatrix]
  refine ⟨O,q,hO,hbase,?_,?_,?_⟩
  · apply contDiffOn_pi.mpr; intro v
    apply contDiffOn_pi.mpr; intro i
    have hc (i j : Fin 2) := (hentry v i j).contDiffOn (s := O)
    have hn : ∀ a ∈ O, (m a v).val 1 1 ≠ 0 := fun a ha => ha v
    have hd : ContDiffOn ℝ (⊤ : ℕ∞) (fun a => (m a v).val.det) O := by
      simp only [Matrix.det_fin_two]
      exact ((hc 0 0).mul (hc 1 1)).sub ((hc 0 1).mul (hc 1 0))
    fin_cases i <;> simp only [q,rightCoordinates,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
    · simpa only [div_eq_mul_inv] using! (hc 0 1).mul ((hc 1 1).inv hn)
    · simpa only [div_eq_mul_inv] using! hd.mul
        (((hc 1 1).pow 2).inv (fun a ha => pow_ne_zero _ (hn a ha)))
    · simpa only [div_eq_mul_inv] using! (hc 1 0).mul ((hc 1 1).inv hn)
  · intro a ha v
    change (m a v).val.det / (m a v).val 1 1 ^ 2 ≠ 0
    exact div_ne_zero (Matrix.GeneralLinearGroup.det_ne_zero _) (pow_ne_zero _ (ha v))
  · intro a ha
    rw [right_insertion, ← (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.1]
    congr 1
    funext v
    change Matrix.ProjGenLinGroup.mk (expMatrix F a v) =
      Matrix.ProjGenLinGroup.mk (expMatrix F a₀ v) *
        Matrix.ProjGenLinGroup.mk (rightMatrix (rightCoordinates (m a v).val))
    rw [rightCoordinates_reconstruct (m a v) (ha v)]
    rw [← map_mul]
    simp [m,relativeMatrix]

theorem native_exponential_contDiff (u : G F ζ hζ → ℂ)
    (hu : ∀ g, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => u (g * archChart F ζ hζ x)) (archDomain F)) (g : G F ζ hζ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun a => u (g *
      KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (KPSmoothActualFlowData.exponential F a))) := by
  apply contDiff_iff_contDiffAt.mpr
  intro a₀
  obtain ⟨O,q,hO,ha₀,hq,hqd,he⟩ := exponential_native_local_transition F ζ hζ a₀
  have hsm := (hu (g * KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
    (KPSmoothActualFlowData.exponential F a₀))).comp hq hqd
  apply (hsm.contDiffAt (hO.mem_nhds ha₀)).congr_of_eventuallyEq
  filter_upwards [hO.mem_nhds ha₀] with a ha
  dsimp only [Function.comp_def]
  rw [he a ha, mul_assoc]

end DedekindZetaZeroFree.KPSpatialNativeExponentialOrbit

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.Residual.SectionContinuity
section






noncomputable section
open scoped Classical NumberField Topology
open NumberField
namespace DedekindZetaZeroFree.FourierContinuation.ResidualPrincipalSlices
open KPCplxCharacterHaar KPAdelicCoverRestrictedProduct KPLiteralChamber
attribute [local instance] KPAdelicCoverRestrictedProduct.localTopology
set_option backward.isDefEq.respectTransparency false
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
theorem sectionTuple_continuous : Continuous (sectionTuple F ζ hζ) := by
  let f : (InfinitePlace F → ComplexGL2) → ∀v, compact F ζ hζ v :=
    fun a v => ⟨sectionTuple F ζ hζ a v, by cases v <;> simp [sectionTuple,compact]⟩
  have hf : Continuous f := by
    apply continuous_pi
    intro v
    apply Continuous.subtype_mk
    cases v with
    | inr q => exact continuous_const
    | inl w =>
      letI : TopologicalSpace (rootsOfUnity 3 F) := ⊥
      apply continuous_induced_rng.mpr
      change Continuous (fun a : InfinitePlace F → ComplexGL2 =>
        (Matrix.GeneralLinearGroup.map
          (InfinitePlace.Completion.ringEquivComplexOfIsComplex
            (KPHilbert.infinite_isComplex F ζ hζ w)).symm.toRingHom (a w), (1 : rootsOfUnity 3 F)))
      apply Continuous.prodMk _ continuous_const
      have hc : Continuous (InfinitePlace.Completion.ringEquivComplexOfIsComplex
          (KPHilbert.infinite_isComplex F ζ hζ w)).symm.toRingHom :=
        (InfinitePlace.Completion.isometryEquivComplexOfIsComplex
          (KPHilbert.infinite_isComplex F ζ hζ w)).symm.continuous
      exact hc.generalLinearGroup_map.comp (continuous_apply w)
  exact (RestrictedProduct.isEmbedding_structureMap.continuous.comp hf)
end DedekindZetaZeroFree.FourierContinuation.ResidualPrincipalSlices

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Approximation.ArchimedeanChartMultiplication
section







noncomputable section
open scoped NumberField Classical Topology ContDiff Matrix
namespace DedekindZetaZeroFree.KPLiteralChamber.JointProfile.ArchChartProduct
open KPGlobalResidualConstruction KPLiteralChamber NumberField
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

 def product (p : ArchCoordinates F × ArchCoordinates F) : ArchCoordinates F := fun q =>
  ![p.1 q 0 + p.1 q 1 * p.2 q 0 / (1 + p.1 q 2 * p.2 q 0),
    p.1 q 1 * p.2 q 1 / (1 + p.1 q 2 * p.2 q 0)^2,
    p.2 q 2 + p.1 q 2 * p.2 q 1 / (1 + p.1 q 2 * p.2 q 0)]
theorem product_coordinate (y x : Fin 3 → ℂ) (hy : y 1 ≠ 0) (hx : x 1 ≠ 0)
    (hden : 1+y 2*x 0 ≠ 0) :
    rightCoordinates (rightMatrix y * rightMatrix x).val =
    ![y 0+y 1*x 0/(1+y 2*x 0), y 1*x 1/(1+y 2*x 0)^2,
      x 2+y 2*x 1/(1+y 2*x 0)] := by
  rw [Units.val_mul, rightMatrix_val y hy, rightMatrix_val x hx]
  ext i
  fin_cases i <;> simp [rightCoordinates, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals field_simp [hden, add_comm (y 2*x 0) 1] <;> ring
private theorem product_domain (y x : ArchCoordinates F) (hy : y ∈ archDomain F)
    (hx : x ∈ archDomain F) (hden : ∀w, 1+y w 2*x w 0 ≠ 0) :
    product F (y,x) ∈ archDomain F := by
  intro w
  exact div_ne_zero (mul_ne_zero (hy w) (hx w)) (pow_ne_zero _ (hden w))
private theorem product_chart (y x : ArchCoordinates F) (hy : y ∈ archDomain F)
    (hx : x ∈ archDomain F) (hden : ∀w, 1+y w 2*x w 0 ≠ 0) :
    archChart F ζ hζ (product F (y,x)) = archChart F ζ hζ y * archChart F ζ hζ x := by
  rw [right_insertion, right_insertion, right_insertion,
    ← (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.1]
  congr 1
  funext w
  change Matrix.ProjGenLinGroup.mk (rightMatrix (product F (y,x) w)) =
    Matrix.ProjGenLinGroup.mk (rightMatrix (y w)) * Matrix.ProjGenLinGroup.mk (rightMatrix (x w))
  rw [← map_mul]
  rw [show product F (y,x) w = rightCoordinates (rightMatrix (y w)*rightMatrix (x w)).val from
    (product_coordinate (y w) (x w) (hy w) (hx w) (hden w)).symm]
  apply rightCoordinates_reconstruct
  simpa [Units.val_mul, rightMatrix_val _ (hy w), rightMatrix_val _ (hx w),
    Matrix.mul_apply, Fin.sum_univ_two, add_comm] using hden w
private theorem domain_open : IsOpen (archDomain F) := by
  have he : archDomain F = ⋂ w : InfinitePlace F, {x : ArchCoordinates F | x w 1 ≠ 0} := by
    ext x; simp [archDomain]
  rw [he]
  apply isOpen_iInter_of_finite
  intro w
  exact isOpen_ne_fun (by fun_prop) continuous_const
private theorem base_domain : archBase F ∈ archDomain F := by
  intro w
  simp [archBase]
private theorem choose_domain : ∃ V : Set (ArchCoordinates F), IsOpen V ∧ archBase F ∈ V ∧
    V ⊆ archDomain F ∧ ∀y∈V, ∀x∈V, ∀w, 1+y w 2*x w 0 ≠ 0 := by
  let O : Set (ArchCoordinates F × ArchCoordinates F) :=
    ⋂ w : InfinitePlace F, {p | 1+p.1 w 2*p.2 w 0 ≠ 0}
  have hO : IsOpen O := by
    apply isOpen_iInter_of_finite
    intro w
    exact isOpen_ne_fun (by fun_prop) continuous_const
  have hb : (archBase F,archBase F) ∈ O := by simp [O,archBase]
  have hn := hO.mem_nhds hb
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hn
  obtain ⟨S₁,h₁,S₂,h₂,hs⟩ := hn
  obtain ⟨W₁,hW₁,ho₁,hb₁⟩ := mem_nhds_iff.mp h₁
  obtain ⟨W₂,hW₂,ho₂,hb₂⟩ := mem_nhds_iff.mp h₂
  refine ⟨W₁∩W₂∩archDomain F, (ho₁.inter ho₂).inter (domain_open F),
    ⟨⟨hb₁,hb₂⟩,base_domain F⟩, Set.inter_subset_right, ?_⟩
  intro y hy x hx w
  have hp : (y,x) ∈ O := hs (show (y,x) ∈ S₁ ×ˢ S₂ from ⟨hW₁ hy.1.1, hW₂ hx.1.2⟩)
  exact Set.mem_iInter.mp hp w
private theorem product_smooth (V : Set (ArchCoordinates F))
    (hden : ∀y∈V, ∀x∈V, ∀w, 1+y w 2*x w 0 ≠ 0) :
    ContDiffOn ℝ (⊤ : ℕ∞) (product F) (V ×ˢ V) := by
  apply contDiffOn_pi.mpr
  intro w
  apply contDiffOn_pi.mpr
  intro i
  have hd : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ArchCoordinates F × ArchCoordinates F =>
      1+p.1 w 2*p.2 w 0) (V ×ˢ V) := by fun_prop
  have hn : ∀p∈V ×ˢ V, 1+p.1 w 2*p.2 w 0 ≠ 0 := fun p hp => hden p.1 hp.1 p.2 hp.2 w
  have hinv := hd.inv hn
  have hc₁ (k : Fin 3) : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ArchCoordinates F × ArchCoordinates F => p.1 w k) (V ×ˢ V) := by fun_prop
  have hc₂ (k : Fin 3) : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ArchCoordinates F × ArchCoordinates F => p.2 w k) (V ×ˢ V) := by fun_prop
  fin_cases i <;> simp [product, div_eq_mul_inv, inv_pow]
  · exact (hc₁ 0).add (((hc₁ 1).mul (hc₂ 0)).mul hinv)
  · exact ((hc₁ 1).mul (hc₂ 1)).mul ((hd.pow 2).inv (fun p hp => pow_ne_zero _ (hn p hp)))
  · exact (hc₂ 2).add (((hc₁ 2).mul (hc₂ 1)).mul hinv)
private theorem finitePart_eq : KPGlobalTorusFunctionData.finitePart F ζ hζ =
    PGLComplex.AdelicSlices.finiteSubgroup F ζ hζ := by
  unfold KPGlobalTorusFunctionData.finitePart PGLComplex.AdelicSlices.finiteSubgroup
  congr 1
  ext r
  simp [PGLComplex.AdelicSlices.finiteTuples]

 def matrixCoordinates (M : InfinitePlace F → Matrix.GeneralLinearGroup (Fin 2) ℂ) :
    ArchCoordinates F := fun w => rightCoordinates (M w).val
private theorem coordinates_continuousAt_one : ContinuousAt (matrixCoordinates F)
    (1 : InfinitePlace F → Matrix.GeneralLinearGroup (Fin 2) ℂ) := by
  apply continuousAt_pi.mpr
  intro w
  apply continuousAt_pi.mpr
  intro i
  have he (j k : Fin 2) : ContinuousAt (fun M : InfinitePlace F → Matrix.GeneralLinearGroup (Fin 2) ℂ =>
      (M w).val j k) 1 := by
    exact (continuous_apply k).continuousAt.comp
      ((continuous_apply j).continuousAt.comp
        ((Units.continuous_val (M := Matrix (Fin 2) (Fin 2) ℂ)).continuousAt.comp (continuous_apply w).continuousAt))
  have hd : ContinuousAt (fun M : InfinitePlace F → Matrix.GeneralLinearGroup (Fin 2) ℂ => (M w).val.det) 1 := by
    simp only [Matrix.det_fin_two]
    exact ((he 0 0).mul (he 1 1)).sub ((he 0 1).mul (he 1 0))
  have hn : ((1 : InfinitePlace F → Matrix.GeneralLinearGroup (Fin 2) ℂ) w).val 1 1 ≠ 0 := by simp
  fin_cases i <;> simp [matrixCoordinates, rightCoordinates]
  · exact (he 0 1).div (he 1 1) hn
  · exact hd.div ((he 1 1).pow 2) (pow_ne_zero _ hn)
  · exact (he 1 0).div (he 1 1) hn
private theorem archImage_nhds (W : Set (ArchCoordinates F)) (hW : IsOpen W) (hb : archBase F ∈ W) :
    (fun x w => Matrix.ProjGenLinGroup.mk (rightMatrix (x w))) '' W ∈
      nhds (1 : InfinitePlace F → Matrix.ProjGenLinGroup (Fin 2) ℂ) := by
  let Q : (InfinitePlace F → Matrix.GeneralLinearGroup (Fin 2) ℂ) →
      (InfinitePlace F → Matrix.ProjGenLinGroup (Fin 2) ℂ) := Pi.map (fun _ => Matrix.ProjGenLinGroup.mk)
  have hQ : IsOpenMap Q := IsOpenMap.piMap
    (fun _ => QuotientGroup.isOpenMap_coe) (Filter.Eventually.of_forall (fun _ => Matrix.ProjGenLinGroup.mk_surjective))
  have hn : ∀ᶠ M in nhds (1 : InfinitePlace F → Matrix.GeneralLinearGroup (Fin 2) ℂ),
      matrixCoordinates F M ∈ W := by
    have hbase : matrixCoordinates F (1 : InfinitePlace F → Matrix.GeneralLinearGroup (Fin 2) ℂ) = archBase F := by
      funext w i; fin_cases i <;> simp [matrixCoordinates, rightCoordinates, archBase]
    exact (coordinates_continuousAt_one F) (hbase ▸ hW.mem_nhds hb)
  have hden : ∀ᶠ M in nhds (1 : InfinitePlace F → Matrix.GeneralLinearGroup (Fin 2) ℂ),
      ∀w, (M w).val 1 1 ≠ 0 := by
    apply Filter.eventually_all.mpr
    intro w
    have he : Continuous (fun M : InfinitePlace F → Matrix.GeneralLinearGroup (Fin 2) ℂ => (M w).val 1 1) := by fun_prop
    exact he.continuousAt (isOpen_ne.mem_nhds (by simp))
  have hpre : Q ⁻¹' ((fun x w => Matrix.ProjGenLinGroup.mk (rightMatrix (x w))) '' W) ∈
      nhds (1 : InfinitePlace F → Matrix.GeneralLinearGroup (Fin 2) ℂ) := by
    filter_upwards [hn,hden] with M hM hD
    refine ⟨matrixCoordinates F M, hM, ?_⟩
    funext w
    exact rightCoordinates_reconstruct (M w) (hD w)
  have hnh := hQ.nhds_le (1 : InfinitePlace F → Matrix.GeneralLinearGroup (Fin 2) ℂ)
  have hone : Q (1 : InfinitePlace F → Matrix.GeneralLinearGroup (Fin 2) ℂ) = 1 := by funext w; simp [Q]
  rw [hone] at hnh
  exact hnh hpre
private theorem thickening_nhds (W : Set (ArchCoordinates F)) (hW : IsOpen W) (hb : archBase F ∈ W)
    (U : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) :
    {g | ∃ y ∈ W, ∃ u ∈ KPGlobalTorusFunctionData.globalLevel F ζ hζ U,
      g = archChart F ζ hζ y * u} ∈ nhds (1 : G F ζ hζ) := by
  obtain ⟨e,he,hep⟩ := PGLComplex.AdelicSlices.actual_product_splitting F ζ hζ
  have hf := finitePart_eq F ζ hζ
  let E : KPGlobalTorusFunctionData.finitePart F ζ hζ ≃ₜ
      PGLComplex.AdelicSlices.finiteSubgroup F ζ hζ := Homeomorph.setCongr (congrArg (fun S : Subgroup (G F ζ hζ) => (S : Set (G F ζ hζ))) hf)
  let L : Set (PGLComplex.AdelicSlices.finiteSubgroup F ζ hζ) := E '' (U.toOpenSubgroup : Set _)
  have hL : L ∈ nhds (1 : PGLComplex.AdelicSlices.finiteSubgroup F ζ hζ) := by
    have hopen : IsOpen L := E.isOpenMap _ U.toOpenSubgroup.isOpen
    have hmem : (1 : PGLComplex.AdelicSlices.finiteSubgroup F ζ hζ) ∈ L := by
      exact ⟨1,U.toOpenSubgroup.one_mem,Subtype.ext rfl⟩
    exact hopen.mem_nhds hmem
  have hA := archImage_nhds F W hW hb
  let A : Set (PGLComplex.AdelicSlices.ArchGroup F) :=
    (fun x w => Matrix.ProjGenLinGroup.mk (rightMatrix (x w))) '' W
  have hprod : A ×ˢ L ∈ nhds (1 : PGLComplex.AdelicSlices.ArchGroup F ×
      PGLComplex.AdelicSlices.finiteSubgroup F ζ hζ) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod hA hL
  have himage : e '' (A ×ˢ L) ∈ nhds (1 : G F ζ hζ) := by
    have hh := e.toHomeomorph.isOpenMap.nhds_le (1 : PGLComplex.AdelicSlices.ArchGroup F ×
      PGLComplex.AdelicSlices.finiteSubgroup F ζ hζ)
    have heone : e (1 : PGLComplex.AdelicSlices.ArchGroup F ×
      PGLComplex.AdelicSlices.finiteSubgroup F ζ hζ) = 1 := e.map_one
    change nhds (e (1 : PGLComplex.AdelicSlices.ArchGroup F ×
      PGLComplex.AdelicSlices.finiteSubgroup F ζ hζ)) ≤ Filter.map e (nhds 1) at hh
    rw [heone] at hh
    have hpre : e ⁻¹' (e '' (A ×ˢ L)) ∈ nhds (1 : PGLComplex.AdelicSlices.ArchGroup F ×
        PGLComplex.AdelicSlices.finiteSubgroup F ζ hζ) :=
      Filter.mem_of_superset hprod (Set.subset_preimage_image e (A ×ˢ L))
    exact hh hpre
  apply Filter.mem_of_superset himage
  rintro g ⟨⟨a,u⟩,⟨⟨y,hy,rfl⟩,⟨v,hv,hu⟩⟩,rfl⟩
  refine ⟨y,hy,v.val,?_,?_⟩
  · exact ⟨v,hv,rfl⟩
  · rw [he, right_insertion]
    have hval : u.val = v.val := congrArg Subtype.val hu.symm
    rw [hval]
    rfl

theorem actual_archChart_product :
    let μ : ArchCoordinates F × ArchCoordinates F → ArchCoordinates F := fun p q =>
      ![p.1 q 0 + p.1 q 1 * p.2 q 0 / (1 + p.1 q 2 * p.2 q 0),
        p.1 q 1 * p.2 q 1 / (1 + p.1 q 2 * p.2 q 0)^2,
        p.2 q 2 + p.1 q 2 * p.2 q 1 / (1 + p.1 q 2 * p.2 q 0)]
    ∃ V : Set (ArchCoordinates F), IsOpen V ∧ archBase F ∈ V ∧ V ⊆ archDomain F ∧
      ContDiffOn ℝ (⊤ : ℕ∞) μ (V ×ˢ V) ∧ Set.MapsTo μ (V ×ˢ V) (archDomain F) ∧
      (∀ y ∈ V, ∀ x ∈ V, archChart F ζ hζ (μ (y,x)) =
        archChart F ζ hζ y * archChart F ζ hζ x) ∧
      (∀ W : Set (ArchCoordinates F), IsOpen W → archBase F ∈ W → W ⊆ V →
        ∀ U : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ,
          {g | ∃ y ∈ W, ∃ u ∈ KPGlobalTorusFunctionData.globalLevel F ζ hζ U,
            g = archChart F ζ hζ y * u} ∈ nhds (1 : G F ζ hζ)) ∧
      (∀ U : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ, ∀ u ∈
        KPGlobalTorusFunctionData.globalLevel F ζ hζ U, ∀ x : ArchCoordinates F,
          Commute (archChart F ζ hζ x) u) := by
  dsimp only
  obtain ⟨V,hVo,hb,hVD,hden⟩ := choose_domain F
  refine ⟨V,hVo,hb,hVD,product_smooth F V hden,?_,?_,?_,?_⟩
  · rintro ⟨y,x⟩ ⟨hy,hx⟩
    exact product_domain F y x (hVD hy) (hVD hx) (hden y hy x hx)
  · intro y hy x hx
    exact product_chart F ζ hζ y x (hVD hy) (hVD hx) (hden y hy x hx)
  · intro W hW hbW hWV U
    exact thickening_nhds F ζ hζ W hW hbW U
  · intro U u hu x
    obtain ⟨v,hv,rfl⟩ := hu
    exact ActualFiniteTranslationEstimates.archChart_commutes_finite F ζ hζ x v

end DedekindZetaZeroFree.KPLiteralChamber.JointProfile.ArchChartProduct

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.RankOne.UpperAndLowerBigCellTransitions
section






noncomputable section
open scoped NumberField Classical Matrix.Norms.Elementwise
open NumberField
namespace DedekindZetaZeroFree.KPLiteralChamber

set_option maxHeartbeats 1200000

 def leftCoordinates (M : Matrix (Fin 2) (Fin 2) ℂ) : Fin 3 → ℂ :=
  ![M 1 0 / M 0 0, (M 0 0)^2 / M.det, M 0 1 / M 0 0]

private theorem leftCoordinates_nonzero (M : Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (hM : M.val 0 0 ≠ 0) : leftCoordinates M.val 1 ≠ 0 := by
  simp only [leftCoordinates, Matrix.cons_val_one, Matrix.cons_val_zero]
  exact div_ne_zero (pow_ne_zero _ hM) (Matrix.GeneralLinearGroup.det_ne_zero M)

private theorem leftCoordinates_reconstruct (M : Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (hM : M.val 0 0 ≠ 0) :
    Matrix.ProjGenLinGroup.mk (leftMatrix (leftCoordinates M.val)) = Matrix.ProjGenLinGroup.mk M := by
  have hdet : M.val 0 0 * M.val 1 1 - M.val 0 1 * M.val 1 0 ≠ 0 := by
    simpa [Matrix.det_fin_two] using Matrix.GeneralLinearGroup.det_ne_zero M
  have hdet' : -(M.val 1 0 * M.val 0 1) + M.val 0 0 * M.val 1 1 ≠ 0 := by
    convert hdet using 1 <;> ring
  have he : leftMatrix (leftCoordinates M.val) =
      M * Matrix.GeneralLinearGroup.scalar (Fin 2)
        (Units.mk0 (M.val 0 0) hM / M.det) := by
    apply Matrix.GeneralLinearGroup.ext
    rw [leftMatrix_val _ (leftCoordinates_nonzero M hM)]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_scalar,
        Units.val_div_eq_div_val, Units.val_mk0]
    all_goals simp [leftCoordinates, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.scalar, Matrix.GeneralLinearGroup.val_det_apply]
    all_goals field_simp [hM, hdet, hdet'] <;> ring
    field_simp [hdet']
    ring
  rw [he, map_mul, Matrix.ProjGenLinGroup.mk_scalar, mul_one]

 def mirroredMatrix {F : Type} [Field F] [NumberField F]
    (a : InfinitePlace F → Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (x₀ x : KPGlobalResidualConstruction.ArchCoordinates F) (w : InfinitePlace F) :
    Matrix.GeneralLinearGroup (Fin 2) ℂ :=
  a w * rightMatrix (x w) * (rightMatrix (x₀ w))⁻¹ * (a w)⁻¹

private theorem mirroredMatrix_base {F : Type} [Field F] [NumberField F]
    (a : InfinitePlace F → Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (x₀ : KPGlobalResidualConstruction.ArchCoordinates F) (w : InfinitePlace F) :
    mirroredMatrix a x₀ x₀ w = 1 := by
  unfold mirroredMatrix
  group

private theorem mirroredMatrix_smooth {F : Type} [Field F] [NumberField F]
    (a : InfinitePlace F → Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (x₀ : KPGlobalResidualConstruction.ArchCoordinates F) (w : InfinitePlace F) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (mirroredMatrix a x₀ x w).val)
      (KPGlobalResidualConstruction.archDomain F) := by
  let P := fun x : KPGlobalResidualConstruction.ArchCoordinates F =>
    (a w).val * (!![x w 1 + x w 0*x w 2, x w 0; x w 2, 1]) *
      ((rightMatrix (x₀ w))⁻¹).val * ((a w)⁻¹).val
  have hp : ContDiff ℝ (⊤ : ℕ∞) P := by
    unfold P
    apply contDiff_pi.mpr; intro i
    apply contDiff_pi.mpr; intro j
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    fun_prop
  exact hp.contDiffOn.congr (by
    intro x hx
    simp only [mirroredMatrix, Units.val_mul, rightMatrix_val _ (hx w)]
    rfl)

private theorem mirrored_coordinates {F : Type} [Field F] [NumberField F]
    (a : InfinitePlace F → Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (x₀ : KPGlobalResidualConstruction.ArchCoordinates F)
    (hx₀ : x₀ ∈ KPGlobalResidualConstruction.archDomain F) :
    ∃ (O : Set (KPGlobalResidualConstruction.ArchCoordinates F))
      (q : KPGlobalResidualConstruction.ArchCoordinates F →
        KPGlobalTorusBorelTwistCompatibility.GroupArch F),
      IsOpen O ∧ x₀ ∈ O ∧ ContDiffOn ℝ (⊤ : ℕ∞) q O ∧
      Set.MapsTo q O (KPGlobalTorusBorelTwistCompatibility.groupArchDomain F) ∧
      ∀ x ∈ O, ∀ w, Matrix.ProjGenLinGroup.mk (leftMatrix (q x w)) =
        Matrix.ProjGenLinGroup.mk (mirroredMatrix a x₀ x w) := by
  let D := KPGlobalResidualConstruction.archDomain F
  let m := mirroredMatrix a x₀
  let O := D ∩ {x | ∀ w, (m x w).val 0 0 ≠ 0}
  let q := fun x w => leftCoordinates (m x w).val
  have hD : IsOpen D := KPGlobalTorusBorelTwistCompatibility.groupArchDomain_open F
  have hm (w : InfinitePlace F) : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (m x w).val) D :=
    mirroredMatrix_smooth a x₀ w
  have he (w : InfinitePlace F) (i j : Fin 2) :
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (m x w).val i j) D :=
    (contDiffOn_pi.mp (contDiffOn_pi.mp (hm w) i)) j
  have hO : IsOpen O := by
    have ho : IsOpen (⋂ w, D ∩ {x | (m x w).val 0 0 ≠ 0}) := by
      apply isOpen_iInter_of_finite
      intro w
      exact (he w 0 0).continuousOn.isOpen_inter_preimage hD
        (isOpen_ne_fun continuous_id continuous_const)
    convert ho using 1
    ext x
    simp only [O, Set.mem_iInter, Set.mem_inter_iff, Set.mem_setOf_eq]
    constructor
    · intro hx w; exact ⟨hx.1, hx.2 w⟩
    · intro hx; exact ⟨(hx (Classical.choice inferInstance)).1, fun w => (hx w).2⟩
  refine ⟨O, q, hO, ?_, ?_, ?_, ?_⟩
  · refine ⟨hx₀, ?_⟩
    intro w
    simp [m, mirroredMatrix_base]
  · apply contDiffOn_pi.mpr; intro w
    apply contDiffOn_pi.mpr; intro i
    have hn : ∀ x ∈ O, (m x w).val 0 0 ≠ 0 := fun x hx => hx.2 w
    have hentry (i j : Fin 2) := (he w i j).mono (show O ⊆ D from fun _ hx => hx.1)
    have hdet : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (m x w).val.det) O := by
      simp only [Matrix.det_fin_two]
      exact ((hentry 0 0).mul (hentry 1 1)).sub ((hentry 0 1).mul (hentry 1 0))
    fin_cases i <;> simp [q, leftCoordinates]
    · simpa only [div_eq_mul_inv] using! (hentry 1 0).mul ((hentry 0 0).inv hn)
    · simpa only [div_eq_mul_inv] using! ((hentry 0 0).pow 2).mul
        (hdet.inv (fun x _ => Matrix.GeneralLinearGroup.det_ne_zero (m x w)))
    · simpa only [div_eq_mul_inv] using! (hentry 0 1).mul ((hentry 0 0).inv hn)
  · intro x hx w
    exact leftCoordinates_nonzero (m x w) (hx.2 w)
  · intro x hx w
    exact leftCoordinates_reconstruct (m x w) (hx.2 w)

theorem literal_right_to_left_chart_local_transition
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (g : KPLiteralRaw.G F ζ hζ)
    (x₀ : KPGlobalResidualConstruction.ArchCoordinates F)
    (hx₀ : x₀ ∈ KPGlobalResidualConstruction.archDomain F) :
    ∃ (O : Set (KPGlobalResidualConstruction.ArchCoordinates F))
      (q : KPGlobalResidualConstruction.ArchCoordinates F →
        KPGlobalTorusBorelTwistCompatibility.GroupArch F),
      IsOpen O ∧ x₀ ∈ O ∧ ContDiffOn ℝ (⊤ : ℕ∞) q O ∧
      Set.MapsTo q O (KPGlobalTorusBorelTwistCompatibility.groupArchDomain F) ∧
      ∀ x ∈ O, g * KPGlobalResidualConstruction.archChart F ζ hζ x =
        KPGlobalTorusBorelTwistCompatibility.groupArchChart F ζ hζ (q x) *
          (g * KPGlobalResidualConstruction.archChart F ζ hζ x₀) := by
  let S := KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
  obtain ⟨e, he, _⟩ := PGLComplex.AdelicSlices.actual_product_splitting F ζ hζ
  let b := (e.symm g).1
  let c := (e.symm g).2
  have hg : g = S b * c.val := by
    change g = PGLComplex.AdelicSlices.archimedeanInsertion F ζ hζ b * c.val
    exact (e.apply_symm_apply g).symm.trans (he b c)
  let a : InfinitePlace F → Matrix.GeneralLinearGroup (Fin 2) ℂ := fun w => (b w).out
  have hb : (fun w => Matrix.ProjGenLinGroup.mk (a w)) = b := by
    funext w
    exact Quotient.out_eq (b w)
  obtain ⟨O, q, hO, hxO, hq, hqD, hmat⟩ := mirrored_coordinates a x₀ hx₀
  refine ⟨O, q, hO, hxO, hq, hqD, ?_⟩
  intro x hx
  have hs := KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ
  let s : KPSmoothActualFlowData.GInfinity F →* KPLiteralRaw.G F ζ hζ :=
    { toFun := S, map_one' := hs.1, map_mul' := hs.2.1 }
  let r : KPGlobalResidualConstruction.ArchCoordinates F → KPSmoothActualFlowData.GInfinity F :=
    fun x w => Matrix.ProjGenLinGroup.mk (rightMatrix (x w))
  have hqS : KPGlobalTorusBorelTwistCompatibility.groupArchChart F ζ hζ (q x) =
      s (b * r x * (r x₀)⁻¹ * b⁻¹) := by
    rw [left_insertion]
    apply congrArg S
    funext w
    rw [hmat x hx w]
    simp only [mirroredMatrix, map_mul, map_inv, Pi.mul_apply, Pi.inv_apply, r]
    rw [congrFun hb w]
  have hc (d : KPSmoothActualFlowData.GInfinity F) : Commute (s d) c.val := by
    have h1 : e (d, 1) = s d := by
      change e (d, 1) = PGLComplex.AdelicSlices.archimedeanInsertion F ζ hζ d
      simpa only [Subgroup.coe_one, mul_one] using he d 1
    have h2 : e (1, c) = c.val := by
      rw [he]
      change s 1 * c.val = c.val
      rw [map_one, one_mul]
    rw [← h1, ← h2]
    exact (show Commute (d, (1 : PGLComplex.AdelicSlices.finiteSubgroup F ζ hζ)) (1, c)
      by unfold Commute SemiconjBy; simp).map e.toMonoidHom
  rw [hg, right_insertion, right_insertion, hqS]
  change (s b * c.val) * s (r x) = s _ * ((s b * c.val) * s (r x₀))
  rw [mul_assoc (s b), (hc (r x)).eq.symm,
    mul_assoc (s b), (hc (r x₀)).eq.symm]
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, ← map_mul]
  apply congrArg (fun d => s d * c.val)
  group

end DedekindZetaZeroFree.KPLiteralChamber

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.SmoothOrbitsAndRightJets
section








section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open scoped NumberField Classical
open NumberField IsDedekindDomain MeasureTheory ValuativeRel

namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualDifferentialData

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

theorem archDomain_isOpen : IsOpen (archDomain F) := by
  change IsOpen {x : ArchCoordinates F | ∀ w, x w 1 ≠ 0}
  have he : {x : ArchCoordinates F | ∀ w, x w 1 ≠ 0} =
      ⋂ w, {x | x w 1 ≠ 0} := by ext x; simp
  rw [he]
  exact isOpen_iInter_of_finite (fun w => isOpen_ne.preimage
    ((continuous_apply 1).comp (continuous_apply w)))

end DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualDifferentialData

end

end

section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Topology
open Set Filter

namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualNativeActionGeometry.CompactParameter
variable {E F X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace X] [CompactSpace X]

def flip (a : C(X, E →L[ℝ] F)) : E →L[ℝ] C(X, F) :=
  LinearMap.mkContinuous
    { toFun := fun v => ⟨fun y => a y v, (ContinuousLinearMap.apply ℝ F v).continuous.comp a.continuous⟩
      map_add' := by intro v w; ext y; exact (a y).map_add v w
      map_smul' := by intro c v; ext y; exact (a y).map_smul c v }
    ‖a‖ (by
      intro v
      apply (ContinuousMap.norm_le (C := ‖a‖ * ‖v‖) _ (mul_nonneg (norm_nonneg a) (norm_nonneg v))).mpr
      intro y
      exact (a y).le_opNorm v |>.trans (mul_le_mul_of_nonneg_right (a.norm_coe_le_norm y) (norm_nonneg v)))

@[simp] theorem flip_apply (a : C(X, E →L[ℝ] F)) (v : E) (y : X) : flip a v y = a y v := rfl

def flipL : C(X, E →L[ℝ] F) →L[ℝ] (E →L[ℝ] C(X, F)) :=
  LinearMap.mkContinuous
    { toFun := fun a : C(X, E →L[ℝ] F) => flip a
      map_add' := by intro a b; ext v y; exact add_apply (a y) (b y) v
      map_smul' := by intro c a; ext v y; rfl }
    1 (by
      intro a
      rw [one_mul]
      change ‖flip a‖ ≤ ‖a‖
      apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a)
      intro v
      apply (ContinuousMap.norm_le (C := ‖a‖ * ‖v‖) _ (mul_nonneg (norm_nonneg a) (norm_nonneg v))).mpr
      intro y
      exact (a y).le_opNorm v |>.trans (mul_le_mul_of_nonneg_right (a.norm_coe_le_norm y) (norm_nonneg v)))

end DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualNativeActionGeometry.CompactParameter

noncomputable section
open scoped NumberField Classical Topology

set_option maxHeartbeats 1200000
open Set Filter

namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualNativeActionGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter

variable {E V K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace K] [CompactSpace K]

 def compactDerivativeLinear (q : C(K, E →L[ℝ] V)) : E →ₗ[ℝ] C(K,V) where
  toFun v := ⟨fun k => q k v, q.continuous.clm_apply continuous_const⟩
  map_add' v w := by ext k; exact (q k).map_add v w
  map_smul' c v := by ext k; exact (q k).map_smul c v

 def compactDerivative (q : C(K, E →L[ℝ] V)) : E →L[ℝ] C(K,V) :=
  (compactDerivativeLinear q).mkContinuous ‖q‖ (by
    intro v
    apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg q) (norm_nonneg v))).2
    intro k
    exact (q k).le_opNorm v |>.trans (mul_le_mul_of_nonneg_right (q.norm_coe_le_norm k) (norm_nonneg _)))

 lemma compactDerivative_apply (q : C(K, E →L[ℝ] V)) (v : E) (k : K) :
    compactDerivative q v k = q k v := rfl

 def compactDerivativeMap : C(K,E →L[ℝ] V) →L[ℝ] E →L[ℝ] C(K,V) := by
  let A : C(K,E →L[ℝ] V) →ₗ[ℝ] E →L[ℝ] C(K,V) :=
    { toFun := fun q => compactDerivative q
      map_add' := by intro q r; ext v k; simp [compactDerivative_apply]
      map_smul' := by intro c q; ext v k; simp [compactDerivative_apply] }
  refine LinearMap.mkContinuous (E := C(K,E →L[ℝ] V)) (F := E →L[ℝ] C(K,V)) A 1 ?_
  intro (q : C(K,E →L[ℝ] V))
  change ‖compactDerivative q‖ ≤ 1 * ‖q‖
  simp only [one_mul]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg q)
  intro v
  apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg q) (norm_nonneg v))).2
  intro k
  exact (q k).le_opNorm v |>.trans (mul_le_mul_of_nonneg_right (q.norm_coe_le_norm k) (norm_nonneg _))

private lemma compactDerivativeMap_apply (q : C(K,E →L[ℝ] V)) :
    compactDerivativeMap q = compactDerivative q := rfl

private theorem compact_family_hasFDerivAt
    (f : E → C(K,V)) (q : E → C(K,E →L[ℝ] V)) (U : Set E)
    (hU : IsOpen U) (hq : ContinuousOn q U)
    (hf : ∀ x ∈ U, ∀ k, HasFDerivAt (fun y => f y k) (q x k) x)
    (x : E) (hx : x ∈ U) : HasFDerivAt f (compactDerivative (q x)) x := by
  apply HasFDerivAt.of_isLittleO
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hcont := (hq x hx).continuousAt (hU.mem_nhds hx)
  have hsubq : ContinuousAt (fun y => q y - q x) x := hcont.sub continuousAt_const
  have hnq : ContinuousAt (fun y => ‖q y - q x‖) x := by
    exact ContinuousAt.norm (E := C(K,E →L[ℝ] V)) hsubq
  have hnε : {y | ‖q y - q x‖ < ε} ∈ nhds x := by
    have hε' : ‖q x - q x‖ < ε := by
      rw [sub_self]
      change ‖(0 : C(K,E →L[ℝ] V))‖ < ε
      rw [@norm_zero C(K,E →L[ℝ] V) inferInstance]
      exact hε
    exact hnq (gt_mem_nhds hε')
  have hn : {y | ‖q y - q x‖ < ε} ∩ U ∈ nhds x :=
    inter_mem hnε (hU.mem_nhds hx)
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp hn
  filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
  apply (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg _))).2
  intro k
  have hb (z : E) (hz : z ∈ Metric.ball x δ) :
      ‖q z k - q x k‖ ≤ ε := by
    exact ((q z - q x).norm_coe_le_norm k).trans (hsub hz).1.le
  have hd (z : E) (hz : z ∈ Metric.ball x δ) :
      HasFDerivWithinAt (fun y => f y k) (q z k) (Metric.ball x δ) z :=
    (hf z (hsub hz).2 k).hasFDerivWithinAt
  simpa only [ContinuousMap.sub_apply, compactDerivative_apply] using
    (convex_ball x δ).norm_image_sub_le_of_norm_hasFDerivWithin_le' hd hb
      (Metric.mem_ball_self hδ) hy

omit [NormedSpace ℝ E] [NormedSpace ℝ V] [CompactSpace K] in

theorem compact_family_continuousOn (f : E → C(K,V)) (U : Set E)
    (hf : ContinuousOn (fun p : E × K => f p.1 p.2) (U ×ˢ Set.univ)) :
    ContinuousOn f U := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply ContinuousMap.continuous_of_continuous_uncurry
  have h := hf.comp (continuous_subtype_val.prodMap continuous_id).continuousOn
    (show Set.MapsTo (fun p : U × K => (p.1.val,p.2)) Set.univ (U ×ˢ Set.univ) from
      fun p _ => ⟨p.1.property, Set.mem_univ _⟩)
  have hh : Continuous (fun p : U × K => f p.1.val p.2) := by
    simpa [Function.comp_def, continuousOn_univ] using h
  exact hh

theorem compact_family_contDiffOn
    (f : E → C(K,V)) (U : Set E) (hU : IsOpen U)
    (hf : ∀ k, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => f x k) U)
    (J : ∀ m : ℕ, E → C(K,ContinuousMultilinearMap ℝ (fun _ : Fin m => E) V))
    (hJ : ∀ m, ContinuousOn (J m) U)
    (hbind : ∀ m x, x ∈ U → ∀ k, J m x k = iteratedFDeriv ℝ m (fun y => f y k) x) :
    ContDiffOn ℝ (⊤ : ℕ∞) f U := by
  have hjets : ∀ n : ℕ, ∀ m : ℕ, ContDiffOn ℝ n (J m) U := by
    intro n
    induction n with
    | zero => intro m; exact contDiffOn_zero.mpr (hJ m)
    | succ n ih =>
      intro m
      let : NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin m => E) V) := inferInstance
      let : NormedSpace ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin m => E) V) := inferInstance
      let : NormedAddCommGroup (E →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin m => E) V) := inferInstance
      let L : ContinuousMultilinearMap ℝ (fun _ : Fin (m+1) => E) V →L[ℝ] E →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin m => E) V := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m+1) => E) V).toContinuousLinearEquiv.toContinuousLinearMap
      let q := fun x => ContinuousLinearMap.compLeftContinuous ℝ K L (J (m+1) x)
      have hq : ContDiffOn ℝ n q U := by
        exact (ContinuousLinearMap.compLeftContinuous ℝ K L).contDiff.comp_contDiffOn (ih (m+1))
      have hd (x : E) (hx : x ∈ U) : HasFDerivAt (J m) (compactDerivative (q x)) x := by
        refine compact_family_hasFDerivAt (J m) q U hU hq.continuousOn ?_ x hx
        intro y hy k
        have hs := (hf k).contDiffAt (hU.mem_nhds hy)
        have ht := (hs.iteratedFDeriv_right (m := (⊤ : ℕ∞)) (i := m) (by simp)).differentiableAt (by simp)
        have he : (fun z => J m z k) =ᶠ[nhds y] iteratedFDeriv ℝ m (fun z => f z k) :=
          Filter.Eventually.mono (hU.mem_nhds hy) (fun z hz => hbind m z hz k)
        have hd := ht.hasFDerivAt.congr_of_eventuallyEq he
        convert hd using 1
        change L (J (m+1) y k) = _
        rw [hbind (m+1) y hy k]
        rfl
      rw [show ((n+1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞)+1 by simp]
      apply (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hU.uniqueDiffOn).2
      refine ⟨by simp, fun x => compactDerivative (q x), ?_, fun x hx => (hd x hx).hasFDerivWithinAt⟩
      simpa only [Function.comp_def, compactDerivativeMap_apply] using
        (compactDerivativeMap (E := E) (K := K) (V := ContinuousMultilinearMap ℝ (fun _ : Fin m => E) V)).contDiff.comp_contDiffOn hq
  let : NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin 0 => E) V) := inferInstance
  let : NormedSpace ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin 0 => E) V) := inferInstance
  let Z := (continuousMultilinearCurryFin0 ℝ E V).toContinuousLinearEquiv.toContinuousLinearMap
  have h0 : ContDiffOn ℝ (⊤ : ℕ∞) (J 0) U := contDiffOn_infty.mpr (fun n => hjets n 0)
  have hZ := (ContinuousLinearMap.compLeftContinuous ℝ K Z).contDiff.comp_contDiffOn h0
  apply hZ.congr
  intro x hx
  ext k
  change f x k = Z (J 0 x k)
  rw [hbind 0 x hx k]
  simp [Z]

theorem compact_family_contDiffOn_of_joint_jets
    (f : E → C(K,V)) (U : Set E) (hU : IsOpen U)
    (hf : ∀ k, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => f x k) U)
    (hjets : ∀ m : ℕ, ContinuousOn
      (fun p : E × K => iteratedFDeriv ℝ m (fun y => f y p.2) p.1)
      (U ×ˢ Set.univ)) : ContDiffOn ℝ (⊤ : ℕ∞) f U := by
  classical
  let J : ∀ m : ℕ, E → C(K,ContinuousMultilinearMap ℝ (fun _ : Fin m => E) V) :=
    fun m x => if hx : x ∈ U then
      ⟨fun k => iteratedFDeriv ℝ m (fun y => f y k) x,
        by
          have h := (hjets m).comp (continuous_const.prodMk continuous_id).continuousOn
            (show Set.MapsTo (fun k : K => (x,k)) Set.univ (U ×ˢ Set.univ) from
              fun k _ => ⟨hx,Set.mem_univ _⟩)
          simpa [continuousOn_univ, Function.comp_def] using h⟩
      else 0
  have hb (m : ℕ) (x : E) (hx : x ∈ U) (k : K) :
      J m x k = iteratedFDeriv ℝ m (fun y => f y k) x := by simp only [J, dite_eq_left hx, ContinuousMap.coe_mk]
  apply compact_family_contDiffOn f U hU hf J
  · intro m
    apply compact_family_continuousOn
    apply (hjets m).congr
    intro p hp
    exact hb m p.1 hp.1 p.2
  · exact hb

end DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualNativeActionGeometry

end
end

end

section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open scoped NumberField Classical
open NumberField IsDedekindDomain MeasureTheory ValuativeRel

namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualDifferentialData

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

theorem archBase_mem_domain : archBase F ∈ archDomain F := by
  intro w; simp [archBase]

end DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualDifferentialData

end
end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.RightChartJetsAndFlowWords
section








noncomputable section
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option backward.isDefEq.respectTransparency false
open scoped Classical NumberField Topology ContDiff Matrix Matrix.Norms.Operator

namespace DedekindZetaZeroFree.KPMsClearedTruncationL2.NativeStageJets

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}

open Filter KPGlobalResidualConstruction
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

 def word : List (KPSmoothActualFlowData.B F) →
    (KPGlobalTorusFunctionData.G F ζ hζ → ℂ) → KPGlobalTorusFunctionData.G F ζ hζ → ℂ
  | [], u => u
  | b :: w, u => fun g => deriv (fun t : ℝ => word w u
      (g * KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (KPSmoothActualFlowData.flow F b t))) 0

 def flowMatrix (b : KPSmoothActualFlowData.B F) (t : ℝ)
    (v : NumberField.InfinitePlace F) : Matrix.GeneralLinearGroup (Fin 2) ℂ :=
  KPSmoothActualFlowData.matrixExponential
    (KPSmoothActualFlowData.sl2Matrix (fun j => if (v,j) = b then t else 0))
 def theta (b : KPSmoothActualFlowData.B F) (t : ℝ) : ArchCoordinates F :=
  fun v => KPLiteralChamber.rightCoordinates (flowMatrix F b t v).val
private theorem flowMatrix_zero (b : KPSmoothActualFlowData.B F) (v : NumberField.InfinitePlace F) :
    flowMatrix F b 0 v = 1 := by
  apply Units.ext
  change (NormedSpace.exp _) = (1 : Matrix (Fin 2) (Fin 2) ℂ)
  rw [show KPSmoothActualFlowData.sl2Matrix (fun j => if (v,j) = b then (0 : ℝ) else 0) = 0 by
    ext i j; fin_cases i <;> fin_cases j <;> simp [KPSmoothActualFlowData.sl2Matrix]]
  exact NormedSpace.exp_zero
 theorem theta_zero (b : KPSmoothActualFlowData.B F) : theta F b 0 = archBase F := by
  funext v i
  rw [theta, flowMatrix_zero]
  fin_cases i <;> simp [KPLiteralChamber.rightCoordinates, archBase]
private theorem flowEntry_smooth (b : KPSmoothActualFlowData.B F)
    (v : NumberField.InfinitePlace F) (i j : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t => (flowMatrix F b t v).val i j) := by
  letI : NormedAddCommGroup (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.linftyOpNormedAddCommGroup
  letI : NormedSpace ℝ (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.linftyOpNormedSpace
  letI : NormedRing (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℝ (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.linftyOpNormedAlgebra
  let L : ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
    { toFun := fun t => KPSmoothActualFlowData.sl2Matrix (fun j => if (v,j) = b then t else 0)
      map_add' := by intro x y; ext i j; fin_cases i <;> fin_cases j <;>
        simp [KPSmoothActualFlowData.sl2Matrix]; all_goals split_ifs <;> simp <;> ring
      map_smul' := by intro x y; ext i j; fin_cases i <;> fin_cases j <;>
        simp [KPSmoothActualFlowData.sl2Matrix]; all_goals split_ifs <;> simp <;> ring }
  let ev : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun M => M i j
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have he : ContDiff ℝ (⊤ : ℕ∞) (NormedSpace.exp : Matrix (Fin 2) (Fin 2) ℂ → _) :=
    (show AnalyticOnNhd ℝ (NormedSpace.exp : Matrix (Fin 2) (Fin 2) ℂ → _) Set.univ from fun _ _ => NormedSpace.exp_analytic _).contDiff
  exact ev.toContinuousLinearMap.contDiff.comp (he.comp L.toContinuousLinearMap.contDiff)
 theorem theta_smooth (b : KPSmoothActualFlowData.B F) :
    ContDiffAt ℝ (⊤ : ℕ∞) (theta F b) 0 := by
  apply contDiffAt_pi.mpr; intro v
  apply contDiffAt_pi.mpr; intro i
  have hc (i j : Fin 2) : ContDiffAt ℝ (⊤ : ℕ∞) (fun t => (flowMatrix F b t v).val i j) 0 :=
    (flowEntry_smooth F b v i j).contDiffAt
  have hn : (flowMatrix F b 0 v).val 1 1 ≠ 0 := by rw [flowMatrix_zero]; simp
  fin_cases i <;> simp only [theta, KPLiteralChamber.rightCoordinates, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two]
  · change ContDiffAt ℝ (⊤ : ℕ∞) (fun t => (flowMatrix F b t v).val 0 1 / (flowMatrix F b t v).val 1 1) 0
    simpa only [div_eq_mul_inv] using! (hc 0 1).mul ((hc 1 1).inv hn)
  · change ContDiffAt ℝ (⊤ : ℕ∞) (fun t => (flowMatrix F b t v).val.det / (flowMatrix F b t v).val 1 1 ^ 2) 0
    simp only [Matrix.det_fin_two]
    simpa only [div_eq_mul_inv] using! (((hc 0 0).mul (hc 1 1)).sub ((hc 0 1).mul (hc 1 0))).mul
      (((hc 1 1).pow 2).inv (pow_ne_zero _ hn))
  · change ContDiffAt ℝ (⊤ : ℕ∞) (fun t => (flowMatrix F b t v).val 1 0 / (flowMatrix F b t v).val 1 1) 0
    simpa only [div_eq_mul_inv] using! (hc 1 0).mul ((hc 1 1).inv hn)
 theorem theta_chart (b : KPSmoothActualFlowData.B F) :
    ∀ᶠ t in nhds (0 : ℝ), KPGlobalResidualConstruction.archChart F ζ hζ (theta F b t) =
      KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (KPSmoothActualFlowData.flow F b t) := by
  have hn : ∀ᶠ t in nhds (0 : ℝ), ∀ v : NumberField.InfinitePlace F,
      (flowMatrix F b t v).val 1 1 ≠ 0 := by
    rw [Filter.eventually_all]
    intro v
    have hc : ContinuousAt (fun t => (flowMatrix F b t v).val 1 1) 0 :=
      (flowEntry_smooth F b v 1 1).continuous.continuousAt
    exact hc.eventually_ne (by rw [flowMatrix_zero]; simp)
  filter_upwards [hn] with t ht
  rw [KPLiteralChamber.right_insertion]
  congr 1
  funext v
  exact KPLiteralChamber.rightCoordinates_reconstruct (flowMatrix F b t v) (ht v)
 def chartProduct (p : ArchCoordinates F × ArchCoordinates F) : ArchCoordinates F := fun q =>
  ![p.1 q 0 + p.1 q 1 * p.2 q 0 / (1 + p.1 q 2 * p.2 q 0),
    p.1 q 1 * p.2 q 1 / (1 + p.1 q 2 * p.2 q 0)^2,
    p.2 q 2 + p.1 q 2 * p.2 q 1 / (1 + p.1 q 2 * p.2 q 0)]
private theorem chartProduct_base_right (x : ArchCoordinates F) :
    chartProduct F (x,archBase F) = x := by
  funext q i
  fin_cases i <;> simp [chartProduct, archBase]
 def transport (b : KPSmoothActualFlowData.B F) (p : ArchCoordinates F × ℝ) : ArchCoordinates F :=
  chartProduct F (p.1, theta F b p.2)
 def field (b : KPSmoothActualFlowData.B F) (x : ArchCoordinates F) : ArchCoordinates F :=
  fderiv ℝ (transport F b) (x,0) (0,1)
private theorem transport_zero (b : KPSmoothActualFlowData.B F) (x : ArchCoordinates F) :
    transport F b (x,0) = x := by
  simp [transport, theta_zero, chartProduct_base_right]
private theorem transport_smooth (b : KPSmoothActualFlowData.B F)
    (V : Set (ArchCoordinates F)) (hVo : IsOpen V) (hb : archBase F ∈ V)
    (hμ : ContDiffOn ℝ (⊤ : ℕ∞) (chartProduct F) (V ×ˢ V)) (x : ArchCoordinates F) (hx : x ∈ V) :
    ContDiffAt ℝ (⊤ : ℕ∞) (transport F b) (x,0) := by
  have hpair : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ArchCoordinates F × ℝ => (p.1,theta F b p.2)) (x,0) :=
    contDiffAt_fst.prodMk ((theta_smooth F b).comp (x,0) contDiffAt_snd)
  exact (hμ.contDiffAt ((hVo.prod hVo).mem_nhds ⟨hx, by simpa [theta_zero] using hb⟩)).comp (x,0) hpair
private theorem field_smooth (b : KPSmoothActualFlowData.B F)
    (V : Set (ArchCoordinates F)) (hVo : IsOpen V) (hb : archBase F ∈ V)
    (hμ : ContDiffOn ℝ (⊤ : ℕ∞) (chartProduct F) (V ×ˢ V)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (field F b) V := by
  intro x hx
  have ht := transport_smooth F b V hVo hb hμ x hx
  have hd := (ht.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).comp x
    (contDiffAt_id.prodMk contDiffAt_const)
  exact (hd.clm_apply contDiffAt_const).contDiffWithinAt
private theorem transport_hasDeriv (b : KPSmoothActualFlowData.B F)
    (V : Set (ArchCoordinates F)) (hVo : IsOpen V) (hb : archBase F ∈ V)
    (hμ : ContDiffOn ℝ (⊤ : ℕ∞) (chartProduct F) (V ×ˢ V)) (x : ArchCoordinates F) (hx : x ∈ V) :
    HasDerivAt (fun t => transport F b (x,t)) (field F b x) 0 := by
  have ht := (transport_smooth F b V hVo hb hμ x hx).differentiableAt (by simp)
  exact ht.hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_const 0 x).prodMk (hasDerivAt_id 0))

 def coordWord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} (fields : ι → E → E) : List ι → (E → ℂ) → E → ℂ
  | [], u => u
  | b :: w, u => fun x => fderiv ℝ (coordWord fields w u) x (fields b x)
private theorem coordWord_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} (fields : ι → E → E) (U : Set E)
    (hU : IsOpen U) (hf : ∀ b, ContDiffOn ℝ (⊤ : ℕ∞) (fields b) U)
    (w : List ι) (u : E → ℂ) (hu : ContDiffOn ℝ (⊤ : ℕ∞) u U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (coordWord fields w u) U := by
  induction w with
  | nil => exact hu
  | cons b w ih => exact (ih.fderiv_of_isOpen hU (by simp)).clm_apply (hf b)

private theorem scalar_word_in_chart
    (u : KPGlobalTorusFunctionData.G F ζ hζ → ℂ)
    (huAll : ∀ g, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => u (g * archChart F ζ hζ x)) (archDomain F))
    (V : Set (ArchCoordinates F)) (hVo : IsOpen V) (hb : archBase F ∈ V)
    (hVD : V ⊆ archDomain F)
    (hμ : ContDiffOn ℝ (⊤ : ℕ∞) (chartProduct F) (V ×ˢ V))
    (hprod : ∀ y ∈ V, ∀ x ∈ V, archChart F ζ hζ (chartProduct F (y,x)) =
      archChart F ζ hζ y * archChart F ζ hζ x)
    (w : List (KPSmoothActualFlowData.B F)) (g : KPGlobalTorusFunctionData.G F ζ hζ) :
    ∀ x ∈ V,
      word F ζ hζ w u (g * archChart F ζ hζ x) =
      coordWord (field F) w (fun y => u (g * archChart F ζ hζ y)) x := by
  have hu : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => u (g * archChart F ζ hζ y)) V :=
    (huAll g).mono hVD
  have hf := fun b => field_smooth F b V hVo hb hμ
  induction w with
  | nil => intro x hx; rfl
  | cons b w ih =>
    intro x hx
    let u₀ := fun y => u (g * archChart F ζ hζ y)
    let q := coordWord (field F) w u₀
    have hq : ContDiffOn ℝ (⊤ : ℕ∞) q V := coordWord_smooth (field F) V hVo hf w u₀ hu
    have hqt := ((hq.contDiffAt (hVo.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    have htr := transport_hasDeriv F b V hVo hb hμ x hx
    have htr0 := transport_zero F b x
    have hder : HasDerivAt (fun t => q (transport F b (x,t)))
        (fderiv ℝ q x (field F b x)) 0 := by
      have hh := (show HasFDerivAt q (fderiv ℝ q x) (transport F b (x,0)) from htr0.symm ▸ hqt).comp_hasDerivAt 0 htr
      simpa only [htr0, Function.comp_def] using! hh
    have he : (fun t : ℝ =>
        word F ζ hζ w u ((g * archChart F ζ hζ x) *
            KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (KPSmoothActualFlowData.flow F b t)))
        =ᶠ[nhds 0] (fun t => q (transport F b (x,t))) := by
      have htV : ∀ᶠ t in nhds (0 : ℝ), theta F b t ∈ V :=
        (theta_smooth F b).continuousAt.eventually (by simpa [theta_zero] using hVo.mem_nhds hb)
      have hpV : ∀ᶠ t in nhds (0 : ℝ), transport F b (x,t) ∈ V :=
        htr.continuousAt.eventually (by simpa only [htr0] using (show ∀ᶠ y in nhds x, y ∈ V from hVo.mem_nhds hx))
      filter_upwards [theta_chart F ζ hζ b, htV, hpV] with t ht htV hpV
      rw [← ht, mul_assoc, ← hprod x hx (theta F b t) htV]
      exact ih (transport F b (x,t)) hpV
    change deriv _ 0 = fderiv ℝ q x (field F b x)
    rw [he.deriv_eq]
    exact hder.deriv

 theorem rightWord_hasDerivAt_of_chart_smooth
    (u : KPGlobalTorusFunctionData.G F ζ hζ → ℂ)
    (hu : ∀ g, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => u (g * archChart F ζ hζ x)) (archDomain F))
    (w : List (KPSmoothActualFlowData.B F)) (b : KPSmoothActualFlowData.B F) (g : KPGlobalTorusFunctionData.G F ζ hζ) :
    HasDerivAt (fun t : ℝ => word F ζ hζ w u
      (g * KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (KPSmoothActualFlowData.flow F b t)))
      (word F ζ hζ (b :: w) u g) 0 := by
  obtain ⟨O, hOo, hb, hOD, hμ, hmaps, hprod, hthick, hcomm⟩ :=
    KPLiteralChamber.JointProfile.ArchChartProduct.actual_archChart_product F ζ hζ
  change ContDiffOn ℝ (⊤ : ℕ∞) (chartProduct F) (O ×ˢ O) at hμ
  change ∀ y ∈ O, ∀ x ∈ O, archChart F ζ hζ (chartProduct F (y,x)) =
    archChart F ζ hζ y * archChart F ζ hζ x at hprod
  let q := coordWord (field F) w (fun y => u (g * archChart F ζ hζ y))
  have hq : ContDiffOn ℝ (⊤ : ℕ∞) q O :=
    coordWord_smooth (field F) O hOo (fun b => field_smooth F b O hOo hb hμ)
      w _ ((hu g).mono hOD)
  have hθ := theta_smooth F b
  have hθO : ∀ᶠ t in nhds (0 : ℝ), theta F b t ∈ O :=
    hθ.continuousAt.eventually (by simpa [theta_zero] using hOo.mem_nhds hb)
  have he : (fun t : ℝ => word F ζ hζ w u
      (g * KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (KPSmoothActualFlowData.flow F b t))) =ᶠ[nhds 0]
      (fun t => q (theta F b t)) := by
    filter_upwards [theta_chart F ζ hζ b, hθO] with t ht htO
    rw [← ht]
    exact scalar_word_in_chart F ζ hζ u hu O hOo hb hOD hμ hprod w g _ htO
  have hd : DifferentiableAt ℝ (fun t => q (theta F b t)) 0 := by
    exact (((hq.contDiffAt (by simpa [theta_zero] using hOo.mem_nhds hb)).comp 0 hθ).differentiableAt (by simp))
  have hd' := hd.congr_of_eventuallyEq he
  exact hd'.hasDerivAt

 theorem word_add (u v : KPGlobalTorusFunctionData.G F ζ hζ → ℂ)
    (hu : ∀ g, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => u (g * archChart F ζ hζ x)) (archDomain F))
    (hv : ∀ g, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => v (g * archChart F ζ hζ x)) (archDomain F))
    (w : List (KPSmoothActualFlowData.B F)) :
    word F ζ hζ w (u + v) = word F ζ hζ w u + word F ζ hζ w v := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    funext g
    change deriv _ 0 = _
    simp only [ih, Pi.add_apply]
    exact ((rightWord_hasDerivAt_of_chart_smooth F ζ hζ u hu w b g).add
      (rightWord_hasDerivAt_of_chart_smooth F ζ hζ v hv w b g)).deriv

 theorem word_smul (c : ℂ) (u : KPGlobalTorusFunctionData.G F ζ hζ → ℂ)
    (hu : ∀ g, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => u (g * archChart F ζ hζ x)) (archDomain F))
    (w : List (KPSmoothActualFlowData.B F)) :
    word F ζ hζ w (c • u) = c • word F ζ hζ w u := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    funext g
    change deriv _ 0 = _
    simp only [ih, Pi.smul_apply]
    exact ((rightWord_hasDerivAt_of_chart_smooth F ζ hζ u hu w b g).const_smul c).deriv

end DedekindZetaZeroFree.KPMsClearedTruncationL2.NativeStageJets

end

section

noncomputable section
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option backward.isDefEq.respectTransparency false
open scoped Classical NumberField Topology ContDiff Matrix Matrix.Norms.Operator

namespace DedekindZetaZeroFree.KPMsClearedTruncationL2.NativeStageJets

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}

open Filter KPGlobalResidualConstruction
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

 theorem rightWord_level
    (u : KPGlobalTorusFunctionData.G F ζ hζ → ℂ)
    (a : KPGlobalTorusFunctionData.G F ζ hζ)
    (ha : ∀ x, Commute (archChart F ζ hζ x) a)
    (hu : ∀ g, u (g*a) = u g) (w : List (KPSmoothActualFlowData.B F))
    (g : KPGlobalTorusFunctionData.G F ζ hζ) :
    word F ζ hζ w u (g*a) = word F ζ hζ w u g := by
  induction w generalizing g with
  | nil => exact hu g
  | cons b w ih =>
    change deriv _ 0 = deriv _ 0
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [theta_chart F ζ hζ b] with t ht
    rw [← ht, mul_assoc, (ha (theta F b t)).eq.symm, ← mul_assoc]
    exact ih _

 theorem rightWord_continuous_of_chart_smooth
    (U : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
    (u : KPGlobalTorusFunctionData.G F ζ hζ → ℂ)
    (hu : ∀ g, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => u (g * archChart F ζ hζ x)) (archDomain F))
    (hlevel : ∀ g, ∀ a : KPGlobalTorusFunctionData.globalLevel F ζ hζ U,
      u (g*a.val) = u g) (w : List (KPSmoothActualFlowData.B F)) :
    Continuous (word F ζ hζ w u) := by
  letI : IsTopologicalGroup (KPGlobalTorusFunctionData.G F ζ hζ) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
  obtain ⟨O, hOo, hb, hOD, hμ, hmaps, hprod, hthick, hcomm⟩ :=
    KPLiteralChamber.JointProfile.ArchChartProduct.actual_archChart_product F ζ hζ
  change ContDiffOn ℝ (⊤ : ℕ∞) (chartProduct F) (O ×ˢ O) at hμ
  change ∀ y ∈ O, ∀ x ∈ O, archChart F ζ hζ (chartProduct F (y,x)) =
    archChart F ζ hζ y * archChart F ζ hζ x at hprod
  apply continuous_iff_continuousAt.mpr
  intro g
  let q := coordWord (field F) w (fun y => u (g * archChart F ζ hζ y))
  have hq : ContDiffOn ℝ (⊤ : ℕ∞) q O :=
    coordWord_smooth (field F) O hOo (fun b => field_smooth F b O hOo hb hμ)
      w _ ((hu g).mono hOD)
  have hbchart : archChart F ζ hζ (archBase F) = 1 := by
    rw [KPLiteralChamber.right_insertion]
    have hh : (fun v : NumberField.InfinitePlace F => Matrix.ProjGenLinGroup.mk
        (KPLiteralChamber.rightMatrix (archBase F v))) = 1 := by
      funext v
      have hm : KPLiteralChamber.rightMatrix (archBase F v) = 1 := by
        apply Units.ext
        rw [KPLiteralChamber.rightMatrix_val _ (by simp [archBase])]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [archBase]
      rw [hm, map_one]
      rfl
    rw [hh]
    exact (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).1
  have hbase : q (archBase F) = word F ζ hζ w u g := by
    have hh := scalar_word_in_chart F ζ hζ u hu O hOo hb hOD hμ hprod w g _ hb
    simpa only [hbchart, mul_one, word, q] using hh.symm
  apply tendsto_def.mpr
  intro N hN
  have hn : q ⁻¹' N ∈ nhds (archBase F) :=
    (hq.continuousOn.continuousAt (hOo.mem_nhds hb)).preimage_mem_nhds (hbase.symm ▸ hN)
  obtain ⟨W, hWN, hWo, hbW⟩ := mem_nhds_iff.mp (Filter.inter_mem hn (hOo.mem_nhds hb))
  have hWO : W ⊆ O := fun x hx => (hWN hx).2
  have hT := hthick W hWo hbW hWO U
  change ∀ᶠ y in nhds (1 : KPGlobalTorusFunctionData.G F ζ hζ),
    ∃ x ∈ W, ∃ a ∈ KPGlobalTorusFunctionData.globalLevel F ζ hζ U,
      y = archChart F ζ hζ x * a at hT
  have hg : ∀ᶠ y in nhds g, ∃ x ∈ W,
      ∃ a ∈ KPGlobalTorusFunctionData.globalLevel F ζ hζ U,
        g⁻¹*y = archChart F ζ hζ x * a :=
    (show ContinuousAt (fun y : KPGlobalTorusFunctionData.G F ζ hζ => g⁻¹*y) g from
      continuousAt_const.mul continuousAt_id).eventually (by simpa using hT)
  filter_upwards [hg] with y hy
  obtain ⟨x, hx, a, ha, he⟩ := hy
  have hy' : y = (g * archChart F ζ hζ x)*a := by
    calc y = g*(g⁻¹*y) := by simp
         _ = _ := by rw [he, mul_assoc]
  change word F ζ hζ w u y ∈ N
  rw [hy', rightWord_level F ζ hζ u a (fun x => hcomm U a ha x)
    (fun g => hlevel g ⟨a,ha⟩) w]
  change word F ζ hζ w u
    (g * archChart F ζ hζ x) ∈ N
  rw [scalar_word_in_chart F ζ hζ u hu O hOo hb hOD hμ hprod w g x (hWO hx)]
  exact (hWN hx).1

variable (D : KPMsRationalCompactCrossPairing.Iwasawa F ζ hζ)
  (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
  (T : KPGlobalEisensteinData.CompactTypeStage
    ((KPGlobalTorusFunctionData.borelRightTranslation F ζ hζ
      (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0)).comp D.K.subtype))

end DedekindZetaZeroFree.KPMsClearedTruncationL2.NativeStageJets

end
end

section

noncomputable section
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option backward.isDefEq.respectTransparency false
open scoped Classical NumberField Topology ContDiff Matrix Matrix.Norms.Operator

namespace DedekindZetaZeroFree.KPMsClearedTruncationL2.NativeStageJets

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}

theorem scalar_smooth_native_right_chart
    (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (v : KPGlobalTorusFunctionData.BorelFunctions F ζ hζ Q)
    (hv : v ∈ KPMsRationalCompactCrossPairing.scalarSmooth F ζ hζ Q) :
    ∀ g, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => v.val (g * KPGlobalResidualConstruction.archChart F ζ hζ x))
      (KPGlobalResidualConstruction.archDomain F) := by
  obtain ⟨b, rfl⟩ := LinearMap.mem_range.mp hv
  have hb : ∀ g, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z => (b.val.val
        (KPGlobalTorusBorelTwistCompatibility.groupArchChart F ζ hζ z * g)).val.val 1)
      (KPGlobalTorusBorelTwistCompatibility.groupArchDomain F) := by
    apply Submodule.iSup_induction _ (motive := fun b => ∀ g, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z => (b.val
        (KPGlobalTorusBorelTwistCompatibility.groupArchChart F ζ hζ z * g)).val.val 1)
      (KPGlobalTorusBorelTwistCompatibility.groupArchDomain F)) b.property
    · intro J b hb
      exact hb.1
    · intro g
      exact contDiffOn_const
    · intro b c hb hc g
      exact (hb g).add (hc g)
  intro g
  apply contDiffOn_of_locally_contDiffOn
  intro x₀ hx₀
  obtain ⟨O, q, hO, hxO, hq, hqO, heq⟩ :=
    KPLiteralChamber.literal_right_to_left_chart_local_transition F ζ hζ g x₀ hx₀
  refine ⟨O, hO, hxO, ?_⟩
  have hc := (hb (g * KPGlobalResidualConstruction.archChart F ζ hζ x₀)).comp hq hqO
  apply (hc.congr (fun x hx => ?_)).mono Set.inter_subset_right
  rw [KPGlobalTorusBorelTwistCompatibility.scalarSection_formula, heq x hx]
  rfl

open Filter KPGlobalResidualConstruction
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

variable (D : KPMsRationalCompactCrossPairing.Iwasawa F ζ hζ)
  (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
  (T : KPGlobalEisensteinData.CompactTypeStage
    ((KPGlobalTorusFunctionData.borelRightTranslation F ζ hζ
      (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0)).comp D.K.subtype))

 theorem stage_chart_smooth (v : KPMsRationalCompactCrossPairing.sourceStage F ζ hζ D U T) :
    ∀ g, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => v.val.val (g * archChart F ζ hζ x)) (archDomain F) :=
  scalar_smooth_native_right_chart _ v.val v.property.1.1

 theorem stage_level (v : KPMsRationalCompactCrossPairing.sourceStage F ζ hζ D U T) :
    ∀ g, ∀ u : KPGlobalTorusFunctionData.globalLevel F ζ hζ U,
      v.val.val (g * u.val) = v.val.val g := by
  intro g u
  obtain ⟨j, hj, heq⟩ := u.property
  have hh := v.property.1.2 ⟨j, hj⟩
  have h := congrArg (fun f => f.val g) hh
  change v.val.val (g * j.val) = v.val.val g at h
  change j.val = u.val at heq
  rwa [heq] at h

def stageWords : List (KPSmoothActualFlowData.B F) →
    KPMsRationalCompactCrossPairing.sourceStage F ζ hζ D U T →ₗ[ℂ]
      C(KPGlobalTorusFunctionData.G F ζ hζ, ℂ) := fun w =>
  { toFun := fun v => ⟨word F ζ hζ w v.val.val,
      rightWord_continuous_of_chart_smooth F ζ hζ U v.val.val
        (stage_chart_smooth F ζ hζ D U T v) (stage_level F ζ hζ D U T v) w⟩
    map_add' := fun v u => ContinuousMap.ext fun g => congrFun
      (word_add F ζ hζ v.val.val u.val.val
        (stage_chart_smooth F ζ hζ D U T v) (stage_chart_smooth F ζ hζ D U T u) w) g
    map_smul' := fun c v => ContinuousMap.ext fun g => congrFun
      (word_smul F ζ hζ c v.val.val (stage_chart_smooth F ζ hζ D U T v) w) g }

end DedekindZetaZeroFree.KPMsClearedTruncationL2.NativeStageJets

end
end

end
