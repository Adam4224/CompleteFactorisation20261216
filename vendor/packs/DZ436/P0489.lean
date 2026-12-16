-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0468
public import DZ436.P0471
public import DZ436.P0427
public import DZ436.P0475
public import DZ436.P0321
public import Mathlib
public import DZ436.P0456
public import DZ436.P0488
public import DZ436.P0365
public import DZ436.P0484

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Metaplectic.Cubic.GenuineSector.TestL2Embeddings
section






noncomputable section
open scoped Classical NumberField ENNReal
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContActualSectorTestEmbeddings

attribute [local instance 2000]
  KPContSectorQuotientRelationsComparison.instMeasurableSpaceRawXU

open KPContActualSectorSmoothTestModules
open KPContSectorCoveredQuotientVocabulary KPContSectorScalarLineAlgebra
open KPContSectorFixedPushforwardSupport KPContSectorSmoothFramesSupport
open KPContActualCotangentMeasurableFamilies KPContActualCotangentChartRestriction
open KPContCotangentOverlapRationalBranches
open KPContActualCotangentCountableShrinking KPContActualCotangentPieceHilbertSum
open KPContCotangentActualOverlap

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}

private theorem scalarCovered_continuous (f : S_U F ζ hζ U R P H) :
    Continuous (scalarCovered f).val := by
  have hspec := Classical.choose_spec
    (scalar_gluing (F := F) (ζ := ζ) (hζ := hζ) (U := U) (R := R) (P := P) (H := H) f)
  have hsmooth : IsSmoothSections F ζ hζ U R P H (scalarSections f) := hspec.1.1
  have hcov : scalarCovered f =
      KPContSectorLineL2Isometry.scalarRepresentative F ζ hζ U R P H (scalarSections f) := rfl
  rw [hcov]
  exact (KPContSectorLineL2Isometry.continuous_iff F ζ hζ U R P H (scalarSections f)).mp
    (fun i => (hsmooth i).continuous)

private theorem scalarCovered_hasCompactSupport (f : S_U F ζ hζ U R P H) :
    HasCompactSupport (scalarCovered f).val := by
  have hspec := Classical.choose_spec
    (scalar_gluing (F := F) (ζ := ζ) (hζ := hζ) (U := U) (R := R) (P := P) (H := H) f)
  have hcomp0 : HasCompactSupport (sectionNorm F ζ hζ U R P H (scalarSections f)) := hspec.1.2.1
  have hcov : scalarCovered f =
      KPContSectorLineL2Isometry.scalarRepresentative F ζ hζ U R P H (scalarSections f) := rfl
  have hS : S F ζ hζ U R P H (scalarCovered f) = scalarSections f := by
    rw [hcov, KPContSectorLineL2Isometry.scalarRepresentative_eq_symm]
    simp
  rw [hasCompactSupport_iff F ζ hζ U R P H (scalarCovered f), hS]
  exact hcomp0

theorem scalar_memLp (f : S_U F ζ hζ U R P H) :
    MemLp (scalarCovered f).val 2 (coveredMeasure F ζ hζ R U) :=
  KPContSectorFixedMeasureLocalFiniteness.compactSupport_memLp
    F ζ hζ R U (scalarCovered f).val (scalarCovered_continuous f)
    (scalarCovered_hasCompactSupport f)

theorem scalar_class_mem_sector (f : S_U F ζ hζ U R P H) :
    (scalar_memLp f).toLp (scalarCovered f).val ∈
      KPContSectorClosedLpSubspace.H F ζ hζ R U := by
  have hmeas : Measurable (scalarCovered f).val := (scalarCovered_continuous f).measurable
  let fB : KPContSectorLineL2Isometry.BorelL2Scalars F ζ hζ U R :=
    ⟨scalarCovered f, hmeas, scalar_memLp f⟩
  have hmem : (KPContSectorLineL2Isometry.scalarEmbedding F ζ hζ U R P H fB).val ∈
      KPContSectorClosedLpSubspace.H F ζ hζ R U :=
    (KPContSectorLineL2Isometry.scalarEmbedding F ζ hζ U R P H fB).property
  rw [KPContSectorLineL2Isometry.scalarEmbedding_coe F ζ hζ U R P H fB] at hmem
  exact hmem

def iota : S_U F ζ hζ U R P H →ₗ[ℂ] KPContSectorClosedLpSubspace.H F ζ hζ R U where
  toFun f := ⟨(scalar_memLp f).toLp (scalarCovered f).val, scalar_class_mem_sector f⟩
  map_add' := by
    intro f g
    apply Subtype.ext
    change (scalar_memLp (f + g)).toLp (scalarCovered (f + g)).val =
      (scalar_memLp f).toLp (scalarCovered f).val +
        (scalar_memLp g).toLp (scalarCovered g).val
    apply Lp.ext
    have hsc : scalarCovered (f + g) = scalarCovered f + scalarCovered g := by
      simp only [scalarCovered, map_add, Submodule.coe_add]
    filter_upwards [MemLp.coeFn_toLp (scalar_memLp (f + g)),
      MemLp.coeFn_toLp (scalar_memLp f), MemLp.coeFn_toLp (scalar_memLp g),
      Lp.coeFn_add ((scalar_memLp f).toLp (scalarCovered f).val)
        ((scalar_memLp g).toLp (scalarCovered g).val)] with x h1 h2 h3 h4
    rw [h1, h4]
    simp only [Pi.add_apply]
    rw [h2, h3, hsc]
    simp only [Submodule.coe_add, Pi.add_apply]
  map_smul' := by
    intro c f
    apply Subtype.ext
    change (scalar_memLp (c • f)).toLp (scalarCovered (c • f)).val =
      c • (scalar_memLp f).toLp (scalarCovered f).val
    apply Lp.ext
    have hsc : scalarCovered (c • f) = c • scalarCovered f := by
      simp only [scalarCovered, map_smul, Submodule.coe_smul]
    filter_upwards [MemLp.coeFn_toLp (scalar_memLp (c • f)),
      MemLp.coeFn_toLp (scalar_memLp f),
      Lp.coeFn_smul c ((scalar_memLp f).toLp (scalarCovered f).val)] with x h1 h2 h3
    rw [h1, h3]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [h2, hsc]
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]

private theorem continuous_iff_isQuotientMap {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] {q : X → Y} (hq : IsQuotientMap q)
    (f : Y → Z) : Continuous f ↔ Continuous (f ∘ q) := by
  refine ⟨fun h => h.comp hq.continuous, fun h => ?_⟩
  exact Continuous.mk fun s hs => by
    rw [← hq.isOpen_preimage]
    exact h.isOpen_preimage s hs

private lemma q_coordinates (a : ActualChart (U := U) (H := H)) (y : a.domain) :
    q a (coordinates a y).val = a.toBase y := by
  have hi : ∀ z : KPCuspGenuineMonodromy.SymmetricSpace F,
      labeledA (placeEquiv F ζ hζ) (labeledAInv (placeEquiv F ζ hζ) z) = z := by
    intro z; funext k; simp [labeledA, labeledAInv]
  simp only [ShrunkChart.toBase, KPContCotangentOverlapRationalBranches.q, coordinates]
  rw [hi]

private theorem continuous_normSquare_of_smooth (v : Family (U := U) (H := H))
    (hv : ∀ a, SmoothOnLift a (coefficient v a)) : Continuous (normSquare v) := by
  let cover := KPContActualSectorCotangentL2.chosenCover F ζ hζ U R P H
  refine continuous_of_cover_nhds (s := fun n => (cover.chart n).baseDomain) ?_ ?_
  · intro x
    have hx : x ∈ ⋃ n, (cover.chart n).baseDomain := by
      rw [cover.covers]; exact Set.mem_univ x
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
    exact ⟨n, (cover.properties n).base_open.mem_nhds hn⟩
  · intro n
    set a := cover.chart n
    have hP := every_shrunkChart_properties F ζ hζ U R P H a
    obtain ⟨g, hg, hgval⟩ := hv a
    have hgc : Continuous (fun y : a.domain => g ((coordinates a y).val)) :=
      (hg.continuousOn.domRestrict).comp (coordinates_continuous a)
    have hloc : Continuous (fun y : a.domain => ‖localCoefficient a v y‖₊ ^ 2) := by
      have heq : (fun y : a.domain => ‖localCoefficient a v y‖₊ ^ 2) =
          fun y : a.domain => ‖g ((coordinates a y).val)‖₊ ^ 2 := by
        funext y
        rw [localCoefficient, hgval]
      rw [heq]
      exact (hgc.nnnorm).pow 2
    have hquot : (fun z : a.baseDomain => normSquare v z.val) ∘ a.quotientMap =
        fun y : a.domain => ‖localCoefficient a v y‖₊ ^ 2 := by
      funext y
      show normSquare v (a.toBase y) = ‖localCoefficient a v y‖₊ ^ 2
      rw [← q_coordinates a y, normSquare_chart]
      rfl
    have hF' : Continuous (fun z : a.baseDomain => normSquare v z.val) :=
      (continuous_iff_isQuotientMap hP.quotient _).mpr (hquot ▸ hloc)
    rw [continuousOn_iff_continuous_domRestrict]
    exact hF'

theorem cotangent_squareFinite (W : T_U F ζ hζ U R P H) : squareFinite W.val := by
  have hcont : Continuous (normSquare W.val) :=
    continuous_normSquare_of_smooth W.val W.property.1
  have hcs : HasCompactSupport (normSquare W.val) := W.property.2
  have hcontR : Continuous (fun x => (normSquare W.val x : ℝ)) :=
    continuous_subtype_val.comp hcont
  letI : IsFiniteMeasureOnCompacts (KPContActualSectorCotangentL2.muU F ζ hζ U R P) :=
    KPContSectorFixedMeasureLocalFiniteness.sphericalMeasure_finiteOnCompacts F ζ hζ R P U
  obtain ⟨C, hC⟩ := hcs.isCompact.exists_bound_of_continuousOn hcontR.continuousOn
  have hC' : ∀ x ∈ tsupport (normSquare W.val), (normSquare W.val x : ℝ) ≤ C := by
    intro x hx
    simpa only [Real.norm_of_nonneg (normSquare W.val x).coe_nonneg] using hC x hx
  rw [squareFinite]
  have hK : MeasurableSet (tsupport (normSquare W.val)) := (isClosed_tsupport _).measurableSet
  have key : (∫⁻ x, ENNReal.ofReal ((normSquare W.val x : ℝ))
        ∂KPContActualSectorCotangentL2.muU F ζ hζ U R P) ≤
      ENNReal.ofReal C * (KPContActualSectorCotangentL2.muU F ζ hζ U R P)
        (tsupport (normSquare W.val)) := by
    calc ∫⁻ x, ENNReal.ofReal ((normSquare W.val x : ℝ))
          ∂KPContActualSectorCotangentL2.muU F ζ hζ U R P
        ≤ ∫⁻ x, (tsupport (normSquare W.val)).indicator
            (fun _ => ENNReal.ofReal C) x
          ∂KPContActualSectorCotangentL2.muU F ζ hζ U R P := by
          apply lintegral_mono
          intro x
          by_cases hx : x ∈ tsupport (normSquare W.val)
          · rw [Set.indicator_of_mem hx]
            exact ENNReal.ofReal_le_ofReal (hC' x hx)
          · rw [Set.indicator_of_notMem hx]
            have hz : normSquare W.val x = 0 := image_eq_zero_of_notMem_tsupport hx
            simp [hz]
      _ = ENNReal.ofReal C * (KPContActualSectorCotangentL2.muU F ζ hζ U R P)
            (tsupport (normSquare W.val)) := lintegral_indicator_const hK _
  exact lt_of_le_of_lt key (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hcs.measure_lt_top)

def cotangentSquareFamily : T_U F ζ hζ U R P H →ₗ[ℂ]
    SquareFiniteFamily (U := U) (H := H) where
  toFun W := ⟨W.val, cotangent_squareFinite W⟩
  map_add' := by
    intro W Z
    apply Subtype.ext
    simp only [Submodule.coe_add]
  map_smul' := by
    intro c W
    apply Subtype.ext
    simp only [Submodule.coe_smul, RingHom.id_apply]

def j : T_U F ζ hζ U R P H →ₗ[ℂ] KPContActualSectorCotangentL2.V F ζ hζ U R P H :=
  (KPContActualSectorCotangentL2.ofFamily F ζ hζ U R P H).comp cotangentSquareFamily

private theorem chi_unit (i : Fin (H.atlas U).componentCount) (ε : rootsOfUnity 3 F) :
    ‖(KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ)‖ = 1 :=
  ((H.atlas U).line i).unitary ε

private theorem chi_unit' (i : Fin (H.atlas U).componentCount) (ε : rootsOfUnity 3 F) :
    ‖(chi F ζ hζ ε : ℂ)‖ = 1 := chi_norm F ζ hζ ε

private theorem inner_mul_mul_of_norm_one (c a b : ℂ) (hc : ‖c‖ = 1) :
    inner ℂ (c * a) (c * b) = inner ℂ a b := by
  rw [← smul_eq_mul, ← smul_eq_mul, inner_smul_left, inner_smul_right, ← mul_assoc]
  have h : (starRingEnd ℂ) c * c = 1 := by
    rw [RCLike.conj_mul, hc]
    simp
  rw [h, one_mul]

private theorem scalarPair_covariant (s t : Sections F ζ hζ U R P H)
    (i : Fin (H.atlas U).componentCount)
    (γ : KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative i))
    (x : SymmetricSpace F) :
    inner ℂ ((s i).val ((γ : KPCuspArithmetic.PGL2 F) • x))
        ((t i).val ((γ : KPCuspArithmetic.PGL2 F) • x)) =
      inner ℂ ((s i).val x) ((t i).val x) := by
  rw [(s i).property.2 γ x, (t i).property.2 γ x]
  exact inner_mul_mul_of_norm_one _ _ _ (chi_unit (H := H) i (((H.atlas U).line i).rho γ))

 theorem scalarPair_invariant (s t : Sections F ζ hζ U R P H)
    (i : Fin (H.atlas U).componentCount) (x y : SymmetricSpace F)
    (hxy : MulAction.orbitRel
      (KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative i))
      (SymmetricSpace F) x y) :
    inner ℂ ((s i).val x) ((t i).val x) = inner ℂ ((s i).val y) ((t i).val y) := by
  obtain ⟨γ, hγ⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hxy)
  rw [← hγ]
  exact scalarPair_covariant s t i γ y

 def pairOnSigma (s t : Sections F ζ hζ U R P H) :
    (Σ i : Fin (H.atlas U).componentCount,
      KPCuspSiegel.OrbitQuotient F
        (KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative i))) → ℂ :=
  fun p => Quotient.lift (fun x => inner ℂ ((s p.1).val x) ((t p.1).val x))
    (scalarPair_invariant s t p.1) p.2

 def scalarPairSections (s t : Sections F ζ hζ U R P H) :
    KPFiniteCuspAtlas.rawXU F ζ hζ U → ℂ :=
  fun b => pairOnSigma s t ((H.atlas U).components.symm b)

private theorem scalarPairSections_components (s t : Sections F ζ hζ U R P H)
    (i : Fin (H.atlas U).componentCount) (z : SymmetricSpace F) :
    scalarPairSections s t ((H.atlas U).components ⟨i, Quotient.mk _ z⟩) =
      inner ℂ ((s i).val z) ((t i).val z) := by
  have h1 : pairOnSigma s t
      ((H.atlas U).components.symm ((H.atlas U).components ⟨i, Quotient.mk _ z⟩)) =
      pairOnSigma s t ⟨i, Quotient.mk _ z⟩ :=
    congrArg (pairOnSigma s t) (Homeomorph.symm_apply_apply _ _)
  refine h1.trans ?_
  exact Quotient.lift_mk
    (s := MulAction.orbitRel
      (KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative i))
      (SymmetricSpace F))
    (f := fun x => inner ℂ ((s i).val x) ((t i).val x))
    (h := scalarPair_invariant s t i) z

private theorem sectionFields_apply (s : Sections F ζ hζ U R P H)
    (a : ActualChart (U := U) (H := H)) (x : omega a) :
    sectionFields s a x = (s a.component).val (labeledA (placeEquiv F ζ hζ) x.val) := by
  have hcoe : (KPContCotangentActualGenuineTwistIsotropy.isotropyChart a).coefficient s x.val =
      (KPCuspGenuineMonodromy.chi F ζ hζ
          ((KPContCotangentActualGenuineTwistIsotropy.isotropyChart a).splitting x.val) : ℂ) *
        (s a.component).val
          ((KPContCotangentActualGenuineTwistIsotropy.isotropyChart a).kind.representative •
            labeledA (KPContCotangentActualGenuineTwistIsotropy.isotropyChart a).places x.val) :=
    rfl
  rw [sectionFields, hcoe]
  simp [KPContCotangentActualGenuineTwistIsotropy.isotropyChart, ChartKind.representative]

private theorem scalarPairSections_chart (s t : Sections F ζ hζ U R P H)
    (a : ActualChart (U := U) (H := H)) (x : omega a) :
    scalarPairSections s t (q a x.val) =
      inner ℂ (sectionFields s a x) (sectionFields t a x) := by
  have hq : q a x.val = (H.atlas U).components
      ⟨a.component, Quotient.mk _ (labeledA (placeEquiv F ζ hζ) x.val)⟩ := by
    simp only [KPContCotangentOverlapRationalBranches.q, KPCuspSiegel.projection,
      (H.atlas U).components_formula]
  rw [hq, scalarPairSections_components, sectionFields_apply, sectionFields_apply]

theorem scalarPair_descends (f g : S_U F ζ hζ U R P H) :
    ∃! p : KPFiniteCuspAtlas.rawXU F ζ hζ U → ℂ,
      Continuous p ∧ ∀ (a : ActualChart (U := U) (H := H)) (x : omega a),
        p (KPContCotangentOverlapRationalBranches.q a x.val) =
          inner ℂ (f.val a x) (g.val a x) := by
  have hfs := Classical.choose_spec (scalar_gluing (F := F) (ζ := ζ) (hζ := hζ)
    (U := U) (R := R) (P := P) (H := H) f)
  have hgs := Classical.choose_spec (scalar_gluing (F := F) (ζ := ζ) (hζ := hζ)
    (U := U) (R := R) (P := P) (H := H) g)
  have hfsmooth : IsSmoothSections F ζ hζ U R P H (scalarSections f) := hfs.1.1
  have hgsmooth : IsSmoothSections F ζ hζ U R P H (scalarSections g) := hgs.1.1
  have hfval : sectionFields (scalarSections f) = f.val := hfs.1.2.2
  have hgval : sectionFields (scalarSections g) = g.val := hgs.1.2.2
  refine ⟨scalarPairSections (scalarSections f) (scalarSections g), ⟨?_, ?_⟩, ?_⟩
  ·
    let cover := KPContActualSectorCotangentL2.chosenCover F ζ hζ U R P H
    refine continuous_of_cover_nhds (s := fun n => (cover.chart n).baseDomain) ?_ ?_
    · intro x
      have hx : x ∈ ⋃ n, (cover.chart n).baseDomain := by
        rw [cover.covers]; exact Set.mem_univ x
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
      exact ⟨n, (cover.properties n).base_open.mem_nhds hn⟩
    · intro n
      set a := cover.chart n
      have hP := every_shrunkChart_properties F ζ hζ U R P H a
      rw [continuousOn_iff_continuous_domRestrict]
      refine (continuous_iff_isQuotientMap hP.quotient
        (fun z : a.baseDomain =>
          scalarPairSections (scalarSections f) (scalarSections g) z.val)).mpr ?_
      change Continuous (fun y : a.domain =>
        scalarPairSections (scalarSections f) (scalarSections g) (a.toBase y))
      have hbase : (fun y : a.domain =>
            scalarPairSections (scalarSections f) (scalarSections g) (a.toBase y)) =
          fun y : a.domain => inner ℂ ((scalarSections f a.component).val y.val)
            ((scalarSections g a.component).val y.val) := by
        funext y
        have h1 : a.toBase y = (H.atlas U).components
            ⟨a.component, Quotient.mk _ y.val⟩ := by
          simp only [ShrunkChart.toBase, KPCuspSiegel.projection,
            (H.atlas U).components_formula]
        rw [h1, scalarPairSections_components]
      rw [hbase]
      exact continuous_inner.comp
        (((hfsmooth a.component).continuous.comp continuous_subtype_val).prodMk
          ((hgsmooth a.component).continuous.comp continuous_subtype_val))
  · intro a x
    rw [scalarPairSections_chart, hfval, hgval]
  · intro p' hp'
    obtain ⟨-, hchart'⟩ := hp'
    funext z
    let cover := KPContActualSectorCotangentL2.chosenCover F ζ hζ U R P H
    have hz : z ∈ ⋃ n, (cover.chart n).baseDomain := by
      rw [cover.covers]; exact Set.mem_univ z
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hz
    set a := cover.chart n
    obtain ⟨y, hy⟩ := hn
    rw [← hy, ← q_coordinates a y, hchart' a (coordinates a y),
      scalarPairSections_chart (scalarSections f) (scalarSections g) a (coordinates a y),
      hfval, hgval]

def scalarPair (f g : S_U F ζ hζ U R P H) : KPFiniteCuspAtlas.rawXU F ζ hζ U → ℂ :=
  Classical.choose (scalarPair_descends f g)

def localScalarCoefficient (a : ActualChart (U := U) (H := H))
    (f : S_U F ζ hζ U R P H) (y : a.domain) : ℂ :=
  f.val a (KPContActualCotangentPieceHilbertSum.coordinates a y)

structure Properties : Prop where
  scalar_base_memLp : ∀ f : S_U F ζ hζ U R P H,
    MemLp (sectionNorm F ζ hζ U R P H (scalarSections f)) 2
      (KPContActualSectorCotangentL2.muU F ζ hζ U R P)
  cotangent_base_memLp : ∀ W : T_U F ζ hζ U R P H,
    MemLp (fun x => Real.sqrt (normSquare W.val x : ℝ)) 2
      (KPContActualSectorCotangentL2.muU F ζ hζ U R P)
  scalar_local_memLp : ∀ (a : ActualChart (U := U) (H := H)) (f : S_U F ζ hζ U R P H),
    MemLp (localScalarCoefficient a f) 2 a.liftedMeasure
  cotangent_local_memLp : ∀ (a : ActualChart (U := U) (H := H)) (W : T_U F ζ hζ U R P H),
    MemLp (localCoefficient a W.val) 2 a.liftedMeasure
  iota_injective : Function.Injective (iota (F := F) (ζ := ζ) (hζ := hζ) (U := U) (H := H))
  j_injective : Function.Injective (j (F := F) (ζ := ζ) (hζ := hζ) (U := U) (H := H))
  scalar_continuous : ∀ f : S_U F ζ hζ U R P H, Continuous (scalarCovered f).val
  scalar_represented : ∀ f : S_U F ζ hζ U R P H,
    (iota f : KPContSectorClosedLpSubspace.CoveredL2 F ζ hζ R U) =
      (scalar_memLp f).toLp (scalarCovered f).val

  scalar_unique_continuous : ∀ f : S_U F ζ hζ U R P H,
    ∃! g : GenuineCoveredScalars F ζ hζ U,
      Continuous g.val ∧ g.val =ᵐ[coveredMeasure F ζ hζ R U]
        (iota f : KPContSectorClosedLpSubspace.CoveredL2 F ζ hζ R U)
  cotangent_continuous : ∀ (W : T_U F ζ hζ U R P H) (a : ActualChart (U := U) (H := H)),
    Continuous (coefficient W.val a)
  cotangent_represented : ∀ W : T_U F ζ hζ U R P H,
    j W = KPContActualSectorCotangentL2.ofFamily F ζ hζ U R P H (cotangentSquareFamily W)

  cotangent_unique_continuous : ∀ W : T_U F ζ hζ U R P H,
    ∃! v : Family (U := U) (H := H),
      (∀ a : ActualChart (U := U) (H := H), Continuous (coefficient v a)) ∧
        AeEquivalent v W.val
  scalar_pair_chart : ∀ (f g : S_U F ζ hζ U R P H)
      (a : ActualChart (U := U) (H := H)) (x : omega a),
    scalarPair f g (KPContCotangentOverlapRationalBranches.q a x.val) =
      inner ℂ (f.val a x) (g.val a x)
  scalar_pair_integrable : ∀ f g : S_U F ζ hζ U R P H,
    Integrable (scalarPair f g) (KPContActualSectorCotangentL2.muU F ζ hζ U R P)
  cotangent_pair_integrable : ∀ W Z : T_U F ζ hζ U R P H,
    Integrable (pair W.val Z.val) (KPContActualSectorCotangentL2.muU F ζ hζ U R P)
  scalar_inner : ∀ f g : S_U F ζ hζ U R P H,
    inner ℂ (iota f) (iota g) =
      ∫ x, scalarPair f g x ∂KPContActualSectorCotangentL2.muU F ζ hζ U R P
  cotangent_inner : ∀ W Z : T_U F ζ hζ U R P H,
    inner ℂ (j W) (j Z) =
      ∫ x, pair W.val Z.val x ∂KPContActualSectorCotangentL2.muU F ζ hζ U R P

  scalar_chart_integral : ∀ (a : ActualChart (U := U) (H := H)) (f g : S_U F ζ hζ U R P H),
    (∫ x in a.baseDomain, scalarPair f g x ∂KPContActualSectorCotangentL2.muU F ζ hζ U R P) =
      ∫ y, inner ℂ (localScalarCoefficient a f y) (localScalarCoefficient a g y) ∂a.liftedMeasure
  cotangent_chart_integral : ∀ (a : ActualChart (U := U) (H := H)) (W Z : T_U F ζ hζ U R P H),
    (∫ x in a.baseDomain, pair W.val Z.val x ∂KPContActualSectorCotangentL2.muU F ζ hζ U R P) =
      ∫ y, inner ℂ (localCoefficient a W.val y) (localCoefficient a Z.val y) ∂a.liftedMeasure

theorem cotangent_local_memLp (a : ActualChart (U := U) (H := H)) (W : T_U F ζ hζ U R P H) :
    MemLp (localCoefficient a W.val) 2 a.liftedMeasure :=
  localCoefficient_memLp (F := F) (ζ := ζ) (hζ := hζ) (U := U) (H := H) a
    ⟨W.val, cotangent_squareFinite W⟩

theorem cotangent_base_memLp (W : T_U F ζ hζ U R P H) :
    MemLp (fun x => Real.sqrt (normSquare W.val x : ℝ)) 2
      (KPContActualSectorCotangentL2.muU F ζ hζ U R P) := by
  have hm : Measurable (fun b => Real.sqrt (normSquare W.val b : ℝ)) :=
    (measurable_normSquare W.val).coe_nnreal_real.sqrt
  have hsq : (fun b => ‖Real.sqrt (normSquare W.val b : ℝ)‖ ^ 2) =
      (fun b => (normSquare W.val b : ℝ)) := by
    funext b
    rw [Real.norm_eq_abs, sq_abs, Real.sq_sqrt (NNReal.coe_nonneg _)]
  rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable, hsq]
  exact KPContActualCotangentIntrinsicHilbertIntegral.integrable_normSquare
    (F := F) (ζ := ζ) (hζ := hζ) (U := U) (R := R) (P := P) (H := H)
    ⟨W.val, cotangent_squareFinite W⟩

theorem cotangent_pair_integrable (W Z : T_U F ζ hζ U R P H) :
    Integrable (pair W.val Z.val) (KPContActualSectorCotangentL2.muU F ζ hζ U R P) :=
  KPContActualCotangentIntrinsicHilbertIntegral.integrable_pair
    (F := F) (ζ := ζ) (hζ := hζ) (U := U) (R := R) (P := P) (H := H)
    ⟨W.val, cotangent_squareFinite W⟩ ⟨Z.val, cotangent_squareFinite Z⟩

theorem cotangent_inner
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H)
    (W Z : T_U F ζ hζ U R P H) :
    inner ℂ (j W) (j Z) =
      ∫ x, pair W.val Z.val x ∂KPContActualSectorCotangentL2.muU F ζ hζ U R P := by
  have h := (kp_cont_actual_sector_cotangent_l2 F ζ hζ R.adelicHaar R.adelic_isHaar U R rfl P H
    realization).inner_integral (j W) (j Z) (cotangentSquareFamily W)
      (cotangentSquareFamily Z) rfl rfl
  have hcoe : ∀ Y : T_U F ζ hζ U R P H, (cotangentSquareFamily Y).val = Y.val :=
    fun _ => rfl
  simpa only [hcoe] using h

theorem scalar_pair_chart (f g : S_U F ζ hζ U R P H)
    (a : ActualChart (U := U) (H := H)) (x : omega a) :
    scalarPair f g (KPContCotangentOverlapRationalBranches.q a x.val) =
      inner ℂ (f.val a x) (g.val a x) :=
  (Classical.choose_spec (scalarPair_descends f g)).1.2 a x

theorem scalar_pair_continuous (f g : S_U F ζ hζ U R P H) :
    Continuous (scalarPair f g) :=
  (Classical.choose_spec (scalarPair_descends f g)).1.1

theorem scalar_represented (f : S_U F ζ hζ U R P H) :
    (iota f : KPContSectorClosedLpSubspace.CoveredL2 F ζ hζ R U) =
      (scalar_memLp f).toLp (scalarCovered f).val := rfl

theorem cotangent_represented (W : T_U F ζ hζ U R P H) :
    j W = KPContActualSectorCotangentL2.ofFamily F ζ hζ U R P H (cotangentSquareFamily W) := rfl

theorem S_scalarCovered (f : S_U F ζ hζ U R P H) :
    S F ζ hζ U R P H (scalarCovered f) = scalarSections f := by
  have h1 : (groupIdentification (F := F) (ζ := ζ) (hζ := hζ) (U := U) (R := R) (P := P)
      (H := H) f).val = (H.atlas U).scalar_realization.symm (scalarSections f) := rfl
  rw [scalarCovered, h1]
  simp only [S, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]

theorem cotangent_continuous (W : T_U F ζ hζ U R P H) (a : ActualChart (U := U) (H := H)) :
    Continuous (coefficient W.val a) := by
  obtain ⟨g, hg, hgval⟩ := W.property.1 a
  have h := hg.continuousOn.domRestrict
  have heq : ((omega a).domRestrict g) = coefficient W.val a := funext fun x => hgval x
  rw [heq] at h
  exact h

theorem iota_injective :
    Function.Injective (iota (F := F) (ζ := ζ) (hζ := hζ) (U := U) (H := H)) := by
  letI : (coveredMeasure F ζ hζ R U).IsOpenPosMeasure :=
    (levelSupport F ζ hζ R P
      (KPSmoothLocalQuotientCharts.quotient_full_support F ζ hζ R).1 U).covered_open_positive
  intro f g hfg
  have h1 : (scalarCovered f).val =ᵐ[coveredMeasure F ζ hζ R U] (scalarCovered g).val :=
    (MemLp.toLp_eq_toLp_iff (scalar_memLp f) (scalar_memLp g)).mp (congrArg Subtype.val hfg)
  have h2 : scalarCovered f = scalarCovered g :=
    Subtype.ext (Measure.eq_of_ae_eq h1 (scalarCovered_continuous f) (scalarCovered_continuous g))
  have h5 : groupIdentification (F := F) (ζ := ζ) (hζ := hζ) (U := U) (R := R) (P := P)
      (H := H) f = groupIdentification (F := F) (ζ := ζ) (hζ := hζ) (U := U) (R := R)
      (P := P) (H := H) g := by
    apply Subtype.ext
    have h6 := congrArg (fun w : GenuineCoveredScalars F ζ hζ U => J F ζ hζ U w) h2
    simpa only [scalarCovered, LinearEquiv.apply_symm_apply] using h6
  exact (groupIdentification (F := F) (ζ := ζ) (hζ := hζ) (U := U) (R := R) (P := P)
    (H := H)).injective h5

theorem scalar_unique_continuous (f : S_U F ζ hζ U R P H) :
    ∃! g : GenuineCoveredScalars F ζ hζ U,
      Continuous g.val ∧ g.val =ᵐ[coveredMeasure F ζ hζ R U]
        (iota f : KPContSectorClosedLpSubspace.CoveredL2 F ζ hζ R U) := by
  letI : (coveredMeasure F ζ hζ R U).IsOpenPosMeasure :=
    (levelSupport F ζ hζ R P
      (KPSmoothLocalQuotientCharts.quotient_full_support F ζ hζ R).1 U).covered_open_positive
  have hae : (scalarCovered f).val =ᵐ[coveredMeasure F ζ hζ R U]
      (iota f : KPContSectorClosedLpSubspace.CoveredL2 F ζ hζ R U) :=
    (MemLp.coeFn_toLp (scalar_memLp f)).symm
  refine ⟨scalarCovered f, ⟨scalarCovered_continuous f, hae⟩, ?_⟩
  intro g hg
  exact Subtype.ext (Measure.eq_of_ae_eq (hg.2.trans hae.symm) hg.1 (scalarCovered_continuous f))

theorem scalar_chart_integral (a : ActualChart (U := U) (H := H)) (f g : S_U F ζ hζ U R P H) :
    (∫ x in a.baseDomain, scalarPair f g x ∂KPContActualSectorCotangentL2.muU F ζ hζ U R P) =
      ∫ y, inner ℂ (localScalarCoefficient a f y) (localScalarCoefficient a g y)
        ∂a.liftedMeasure := by
  have hP := every_shrunkChart_properties F ζ hζ U R P H a
  rw [← hP.exact_pushforward,
    integral_map hP.measurable.aemeasurable (scalar_pair_continuous f g).aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with y
  rw [localScalarCoefficient, localScalarCoefficient, ← q_coordinates a y]
  exact scalar_pair_chart f g a (coordinates a y)

private theorem exists_chart_point (b : KPFiniteCuspAtlas.rawXU F ζ hζ U) :
    ∃ (a : ActualChart (U := U) (H := H)) (x : omega a),
      KPContCotangentOverlapRationalBranches.q a x.val = b := by
  let cover := KPContActualSectorCotangentL2.chosenCover F ζ hζ U R P H
  have hb : b ∈ ⋃ n, (cover.chart n).baseDomain := by rw [cover.covers]; trivial
  obtain ⟨n, y, hy⟩ := Set.mem_iUnion.mp hb
  exact ⟨cover.chart n, coordinates (cover.chart n) y, (q_coordinates _ _).trans hy⟩

theorem tsupport_scalarPair_subset (f g : S_U F ζ hζ U R P H) :
    tsupport (scalarPair f g) ⊆ scalarSupport g.val := by
  refine closure_mono (fun x hx => ?_)
  obtain ⟨a, y, hy⟩ := exists_chart_point x
  refine ⟨a, y, hy, ?_⟩
  have hpx : scalarPair f g (q a y.val) ≠ 0 := by rw [hy]; exact hx
  rw [scalar_pair_chart f g a y] at hpx
  intro hw
  exact hpx (by rw [hw, inner_zero_right])

theorem scalar_pair_integrable (f g : S_U F ζ hζ U R P H) :
    Integrable (scalarPair f g) (KPContActualSectorCotangentL2.muU F ζ hζ U R P) := by
  letI : IsFiniteMeasureOnCompacts (KPContActualSectorCotangentL2.muU F ζ hζ U R P) :=
    (KPContSectorFixedMeasureLocalFiniteness.levelLocalFiniteness F ζ hζ R P H U).spherical_finite
  have hcs : HasCompactSupport (scalarPair f g) :=
    g.property.2.2.of_isClosed_subset (isClosed_tsupport _) (tsupport_scalarPair_subset f g)
  exact (scalar_pair_continuous f g).integrable_of_hasCompactSupport hcs

theorem cotangent_chart_integral (a : ActualChart (U := U) (H := H))
    (W Z : T_U F ζ hζ U R P H) :
    (∫ x in a.baseDomain, pair W.val Z.val x ∂KPContActualSectorCotangentL2.muU F ζ hζ U R P) =
      ∫ y, inner ℂ (localCoefficient a W.val y) (localCoefficient a Z.val y)
        ∂a.liftedMeasure := by
  have hP := every_shrunkChart_properties F ζ hζ U R P H a
  let r : SquareFiniteFamily (U := U) (H := H) := ⟨W.val, cotangent_squareFinite W⟩
  let s : SquareFiniteFamily (U := U) (H := H) := ⟨Z.val, cotangent_squareFinite Z⟩
  have hrm : MemLp (localCoefficient a r.val) 2 a.liftedMeasure :=
    localCoefficient_memLp (F := F) (ζ := ζ) (hζ := hζ) (U := U) (H := H) a r
  have hsm : MemLp (localCoefficient a s.val) 2 a.liftedMeasure :=
    localCoefficient_memLp (F := F) (ζ := ζ) (hζ := hζ) (U := U) (H := H) a s
  have h1 : inner ℂ (familyQ a r) (familyQ a s) =
      ∫ y, inner ℂ
        ((familyQ a r : Lp (KPContCotangentActualGenuineTwistIsotropy.E F) 2 a.liftedMeasure) y)
        ((familyQ a s : Lp (KPContCotangentActualGenuineTwistIsotropy.E F) 2 a.liftedMeasure) y)
        ∂a.liftedMeasure :=
    KPMeasurableLocalL2.Q_inner_eq_integral (localData a) (fullPiece a) (familyQ a r) (familyQ a s)
  have h2 : (∫ y, inner ℂ
        ((familyQ a r : Lp (KPContCotangentActualGenuineTwistIsotropy.E F) 2 a.liftedMeasure) y)
        ((familyQ a s : Lp (KPContCotangentActualGenuineTwistIsotropy.E F) 2 a.liftedMeasure) y)
        ∂a.liftedMeasure) =
      ∫ x in a.baseDomain, pair r.val s.val x
        ∂KPContActualSectorCotangentL2.muU F ζ hζ U R P := by
    have hae : (fun y => inner ℂ
          ((familyQ a r : Lp (KPContCotangentActualGenuineTwistIsotropy.E F) 2 a.liftedMeasure) y)
          ((familyQ a s : Lp (KPContCotangentActualGenuineTwistIsotropy.E F) 2 a.liftedMeasure) y))
        =ᵐ[a.liftedMeasure] (fun y => pair r.val s.val (a.toBase y)) := by
      filter_upwards [MemLp.coeFn_toLp hrm, MemLp.coeFn_toLp hsm] with y hy1 hy2
      change inner ℂ (familyLp a r y) (familyLp a s y) = pair r.val s.val (a.toBase y)
      simp only [familyLp]
      rw [hy1, hy2, ← q_coordinates a y, pair_chart]
      rfl
    rw [integral_congr_ae hae,
      (integral_map (μ := a.liftedMeasure) (φ := a.toBase) hP.measurable.aemeasurable
        (measurable_pair r.val s.val).aestronglyMeasurable).symm,
      hP.exact_pushforward]
  have h3 : inner ℂ (familyQ a r) (familyQ a s) =
      ∫ y, inner ℂ (localCoefficient a r.val y) (localCoefficient a s.val y)
        ∂a.liftedMeasure := by
    rw [h1]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp hrm, MemLp.coeFn_toLp hsm] with y hy1 hy2
    change inner ℂ (familyLp a r y) (familyLp a s y) =
      inner ℂ (localCoefficient a r.val y) (localCoefficient a s.val y)
    simp only [familyLp]
    rw [hy1, hy2]
  have hrv : r.val = W.val := rfl
  have hsv : s.val = Z.val := rfl
  simpa only [hrv, hsv] using h2.symm.trans h3

theorem scalar_base_memLp (f : S_U F ζ hζ U R P H) :
    MemLp (sectionNorm F ζ hζ U R P H (scalarSections f)) 2
      (KPContActualSectorCotangentL2.muU F ζ hζ U R P) := by
  have hmeas : ∀ i, Measurable ((scalarSections f) i).val := fun i =>
    ((Classical.choose_spec (scalar_gluing (F := F) (ζ := ζ) (hζ := hζ) (U := U) (R := R)
      (P := P) (H := H) f)).1.1 i).continuous.measurable
  have hrep : KPContSectorLineL2Isometry.scalarRepresentative F ζ hζ U R P H (scalarSections f) =
      scalarCovered f := by
    rw [KPContSectorLineL2Isometry.scalarRepresentative_eq_symm, ← S_scalarCovered f]
    exact (S F ζ hζ U R P H).symm_apply_apply (scalarCovered f)
  have hfin : KPContSectorLineL2Isometry.normIntegral F ζ hζ U R P H (scalarSections f) < ⊤ :=
    (KPContSectorLineL2Isometry.finite_integral_iff F ζ hζ U R P H (scalarSections f) hmeas).mpr
      (by rw [hrep]; exact scalar_memLp f)
  let s : KPContSectorLineL2Isometry.BorelL2Sections F ζ hζ U R P H :=
    ⟨scalarSections f, hmeas, hfin⟩
  have hme : Measurable (sectionNorm F ζ hζ U R P H s.val) := by
    let f' := KPContSectorLineL2Isometry.scalarRepresentative F ζ hζ U R P H s.val
    have hnorm := (kp_cont_sector_fixed_line_norm_integrals F ζ hζ U R P H f' ((KPContSectorLineL2Isometry.borel_iff F ζ hζ U R P H s.val).mp
        s.property.1)).borel
    have hh : sectionNorm F ζ hζ U R P H s.val =
        fun b => Real.sqrt
          (KPContSectorFixedLineNormIntegrals.lineNorm F ζ hζ U R P H f' b).toReal := by
      funext b
      change _ = Real.sqrt (ENNReal.ofReal
        (sectionNorm F ζ hζ U R P H (KPContSectorScalarLineAlgebra.S F ζ hζ U R P H f')
          b ^ 2)).toReal
      rw [show KPContSectorScalarLineAlgebra.S F ζ hζ U R P H f' = s.val from
        (KPContSectorScalarLineAlgebra.S F ζ hζ U R P H).apply_symm_apply s.val]
      rw [ENNReal.toReal_ofReal (sq_nonneg _), Real.sqrt_sq_eq_abs]
      exact (abs_of_nonneg (by
        obtain ⟨⟨i,q⟩,rfl⟩ := (H.atlas U).components.surjective b
        obtain ⟨x,rfl⟩ := Quotient.exists_rep q
        rw [sectionNorm_component]; exact norm_nonneg _)).symm
    rw [hh]
    exact hnorm.ennreal_toReal.sqrt
  have hn : ∀ b, 0 ≤ sectionNorm F ζ hζ U R P H s.val b := by
    intro b
    obtain ⟨⟨i,q⟩,rfl⟩ := (H.atlas U).components.surjective b
    obtain ⟨x,rfl⟩ := Quotient.exists_rep q
    rw [sectionNorm_component]; exact norm_nonneg _
  rw [memLp_two_iff_integrable_sq_norm hme.aestronglyMeasurable]
  refine ⟨hme.norm.pow_const 2 |>.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  simpa only [Real.norm_eq_abs, sq_abs, Real.enorm_eq_ofReal_abs, abs_pow, sq_abs,
    KPContSectorLineL2Isometry.normIntegral, KPContSectorLineL2Isometry.squaredNorm]
    using s.property.2

private theorem scalar_chart_norm_aux (a : ActualChart (U := U) (H := H))
    (s : Sections F ζ hζ U R P H) (y : a.domain) :
    sectionNorm F ζ hζ U R P H s (a.toBase y) = ‖(a.coefficient s y : ℂ)‖ := by
  change sectionNorm F ζ hζ U R P H s
    (KPFiniteCuspAtlas.componentMap F ζ hζ U ((H.atlas U).representative a.component)
      (Quotient.mk _ y.val)) = ‖(s a.component).val y.val‖
  rw [← (H.atlas U).components_formula]
  exact sectionNorm_component F ζ hζ U R P H s a.component y.val

private theorem scalarCoefficient_memLp (a : ActualChart (U := U) (H := H))
    (s : KPContSectorLineL2Isometry.BorelL2Sections F ζ hζ U R P H) :
    MemLp (fun y : a.domain => (a.coefficient s.val y : ℂ)) 2 a.liftedMeasure := by
  have hmeas : Measurable (fun y : a.domain => (a.coefficient s.val y : ℂ)) :=
    (s.property.1 a.component).comp measurable_subtype_coe
  rw [memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable]
  refine ⟨(hmeas.norm.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  have he (y : a.domain) : ‖(‖(a.coefficient s.val y : ℂ)‖ ^ 2 : ℝ)‖ₑ =
      KPContSectorLineL2Isometry.squaredNorm F ζ hζ U R P H s.val (a.toBase y) := by
    rw [Real.enorm_eq_ofReal (sq_nonneg _), KPContSectorLineL2Isometry.squaredNorm,
      scalar_chart_norm_aux]
  simp only [he]
  have ha := every_shrunkChart_properties F ζ hζ U R P H a
  calc
    (∫⁻ y, KPContSectorLineL2Isometry.squaredNorm F ζ hζ U R P H s.val (a.toBase y)
        ∂a.liftedMeasure) =
        ∫⁻ b, KPContSectorLineL2Isometry.squaredNorm F ζ hζ U R P H s.val b
          ∂Measure.map a.toBase a.liftedMeasure :=
      (lintegral_map'
        (KPContSectorLineL2Isometry.squaredNorm_measurable F ζ hζ U R P H s.val
          s.property.1).aemeasurable ha.measurable.aemeasurable).symm
    _ = ∫⁻ b in a.baseDomain, KPContSectorLineL2Isometry.squaredNorm F ζ hζ U R P H s.val b
        ∂KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U := by
      rw [ha.exact_pushforward]
    _ ≤ KPContSectorLineL2Isometry.normIntegral F ζ hζ U R P H s.val :=
      setLIntegral_le_lintegral _ _
    _ < ⊤ := s.property.2

private theorem scalar_field_coefficient_aux (a : ActualChart (U := U) (H := H))
    (s : Sections F ζ hζ U R P H) (y : a.domain) :
    sectionFields s a (coordinates a y) = (a.coefficient s y : ℂ) := by
  have hi : ∀ v : KPCuspGenuineMonodromy.SymmetricSpace F,
      labeledA (placeEquiv F ζ hζ) (labeledAInv (placeEquiv F ζ hζ) v) = v := by
    intro v; funext k; simp [labeledA, labeledAInv]
  simp only [sectionFields, KPContCotangentActualOverlap.LiftedChart.coefficient,
    KPContCotangentActualGenuineTwistIsotropy.isotropyChart, coordinates]
  simp [hi, ChartKind.representative, ShrunkChart.coefficient, liftCoefficient]

theorem scalar_local_memLp (a : ActualChart (U := U) (H := H)) (f : S_U F ζ hζ U R P H) :
    MemLp (localScalarCoefficient a f) 2 a.liftedMeasure := by
  have hglue := (Classical.choose_spec (scalar_gluing (F := F) (ζ := ζ) (hζ := hζ) (U := U)
    (R := R) (P := P) (H := H) f)).1
  have hfval : sectionFields (scalarSections f) = f.val := hglue.2.2
  have hmeas : ∀ i, Measurable ((scalarSections f) i).val := fun i => (hglue.1 i).continuous.measurable
  have hrep : KPContSectorLineL2Isometry.scalarRepresentative F ζ hζ U R P H (scalarSections f) =
      scalarCovered f := by
    rw [KPContSectorLineL2Isometry.scalarRepresentative_eq_symm, ← S_scalarCovered f]
    exact (S F ζ hζ U R P H).symm_apply_apply (scalarCovered f)
  have hfin : KPContSectorLineL2Isometry.normIntegral F ζ hζ U R P H (scalarSections f) < ⊤ :=
    (KPContSectorLineL2Isometry.finite_integral_iff F ζ hζ U R P H (scalarSections f) hmeas).mpr
      (by rw [hrep]; exact scalar_memLp f)
  let s : KPContSectorLineL2Isometry.BorelL2Sections F ζ hζ U R P H :=
    ⟨scalarSections f, hmeas, hfin⟩
  have hcoe : localScalarCoefficient a f =
      fun y : a.domain => (a.coefficient (scalarSections f) y : ℂ) := by
    funext y
    rw [localScalarCoefficient, ← congrFun (congrFun hfval a) (coordinates a y),
      scalar_field_coefficient_aux]
  rw [hcoe]
  exact scalarCoefficient_memLp a s

private theorem continuous_normSquare_of_continuous (v : Family (U := U) (H := H))
    (hv : ∀ a, Continuous (coefficient v a)) : Continuous (normSquare v) := by
  let cover := KPContActualSectorCotangentL2.chosenCover F ζ hζ U R P H
  refine continuous_of_cover_nhds (s := fun n => (cover.chart n).baseDomain) ?_ ?_
  · intro x
    have hx : x ∈ ⋃ n, (cover.chart n).baseDomain := by
      rw [cover.covers]; exact Set.mem_univ x
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
    exact ⟨n, (cover.properties n).base_open.mem_nhds hn⟩
  · intro n
    set a := cover.chart n
    have hP := every_shrunkChart_properties F ζ hζ U R P H a
    have hloc : Continuous (fun y : a.domain => ‖localCoefficient a v y‖₊ ^ 2) :=
      (((hv a).comp (coordinates_continuous a)).nnnorm).pow 2
    have hquot : (fun z : a.baseDomain => normSquare v z.val) ∘ a.quotientMap =
        fun y : a.domain => ‖localCoefficient a v y‖₊ ^ 2 := by
      funext y
      show normSquare v (a.toBase y) = ‖localCoefficient a v y‖₊ ^ 2
      rw [← q_coordinates a y, normSquare_chart]
      rfl
    have hF' : Continuous (fun z : a.baseDomain => normSquare v z.val) :=
      (continuous_iff_isQuotientMap hP.quotient _).mpr (hquot ▸ hloc)
    rw [continuousOn_iff_continuous_domRestrict]
    exact hF'

private theorem normSquare_self_sub (v : Family (U := U) (H := H)) :
    normSquare (v - v) = 0 := by
  refine ((Classical.choose_spec (normSquare_descends (v - v))).2
    (fun _ => (0 : NNReal))
    ⟨measurable_const, fun a x => ?_⟩).symm
  have h0 : coefficient (v - v) a x = 0 := by simp [coefficient]
  rw [h0]; simp

theorem j_injective :
    Function.Injective (j (F := F) (ζ := ζ) (hζ := hζ) (U := U) (H := H)) := by
  letI : (KPContActualSectorCotangentL2.muU F ζ hζ U R P).IsOpenPosMeasure :=
    (levelSupport F ζ hζ R P
      (KPSmoothLocalQuotientCharts.quotient_full_support F ζ hζ R).1 U).spherical_open_positive
  intro W Z hWZ
  have hae : AeEquivalent W.val Z.val :=
    (KPContActualSectorCotangentL2.ofFamily_eq_iff F ζ hζ U R P H
      (cotangentSquareFamily W) (cotangentSquareFamily Z)).mp hWZ
  have hcoe : ∀ a, coefficient (W.val - Z.val) a = coefficient W.val a - coefficient Z.val a := by
    intro a; funext x
    simp only [coefficient, Submodule.coe_sub, Pi.sub_apply]
  have hsm : ∀ a, SmoothOnLift a (coefficient (W.val - Z.val) a) := by
    intro a
    rw [hcoe a]
    obtain ⟨gW, hgW, hgWv⟩ := W.property.1 a
    obtain ⟨gZ, hgZ, hgZv⟩ := Z.property.1 a
    exact ⟨gW - gZ, hgW.sub hgZ, fun x => by
      simp only [Pi.sub_apply, hgWv x, hgZv x]⟩
  have hcont : Continuous (normSquare (W.val - Z.val)) :=
    continuous_normSquare_of_smooth (W.val - Z.val) hsm
  have hzero : normSquare (W.val - Z.val) = 0 :=
    Measure.eq_of_ae_eq hae hcont continuous_const
  apply Subtype.ext; apply Subtype.ext
  funext a x
  have h := congrFun hzero (KPContCotangentOverlapRationalBranches.q a x.val)
  rw [KPContActualCotangentMeasurableFamilies.normSquare_chart (W.val - Z.val) a x,
    hcoe a] at h
  have h1 : ‖coefficient W.val a x - coefficient Z.val a x‖₊ = 0 :=
    (pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0)).mp h
  exact sub_eq_zero.mp (nnnorm_eq_zero.mp h1)

theorem cotangent_unique_continuous (W : T_U F ζ hζ U R P H) :
    ∃! v : Family (U := U) (H := H),
      (∀ a : ActualChart (U := U) (H := H), Continuous (coefficient v a)) ∧
        AeEquivalent v W.val := by
  letI : (KPContActualSectorCotangentL2.muU F ζ hζ U R P).IsOpenPosMeasure :=
    (levelSupport F ζ hζ R P
      (KPSmoothLocalQuotientCharts.quotient_full_support F ζ hζ R).1 U).spherical_open_positive
  refine ⟨W.val, ⟨fun a => cotangent_continuous W a, ?_⟩, ?_⟩
  · rw [AeEquivalent]
    filter_upwards with x
    rw [normSquare_self_sub W.val]
    rfl
  · intro v hv
    have hcoe : ∀ a, coefficient (v - W.val) a = coefficient v a - coefficient W.val a := by
      intro a; funext x
      simp only [coefficient, Submodule.coe_sub, Pi.sub_apply]
    have hcont : Continuous (normSquare (v - W.val)) :=
      continuous_normSquare_of_continuous (v - W.val) (fun a => by
        rw [hcoe a]
        exact (hv.1 a).sub (cotangent_continuous W a))
    have hzero : normSquare (v - W.val) = 0 :=
      Measure.eq_of_ae_eq hv.2 hcont continuous_const
    apply Subtype.ext
    funext a x
    have h := congrFun hzero (KPContCotangentOverlapRationalBranches.q a x.val)
    rw [KPContActualCotangentMeasurableFamilies.normSquare_chart (v - W.val) a x,
      hcoe a] at h
    have h1 : ‖coefficient v a x - coefficient W.val a x‖₊ = 0 :=
      (pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0)).mp h
    exact sub_eq_zero.mp (nnnorm_eq_zero.mp h1)

private theorem scalarPair_eq_sections (f g : S_U F ζ hζ U R P H) :
    scalarPair f g = scalarPairSections (scalarSections f) (scalarSections g) := by
  have hfs := Classical.choose_spec (scalar_gluing (F := F) (ζ := ζ) (hζ := hζ)
    (U := U) (R := R) (P := P) (H := H) f)
  have hgs := Classical.choose_spec (scalar_gluing (F := F) (ζ := ζ) (hζ := hζ)
    (U := U) (R := R) (P := P) (H := H) g)
  have hfsmooth : IsSmoothSections F ζ hζ U R P H (scalarSections f) := hfs.1.1
  have hgsmooth : IsSmoothSections F ζ hζ U R P H (scalarSections g) := hgs.1.1
  have hfval : sectionFields (scalarSections f) = f.val := hfs.1.2.2
  have hgval : sectionFields (scalarSections g) = g.val := hgs.1.2.2
  have hcont : Continuous (scalarPairSections (scalarSections f) (scalarSections g)) := by
    let cover := KPContActualSectorCotangentL2.chosenCover F ζ hζ U R P H
    refine continuous_of_cover_nhds (s := fun n => (cover.chart n).baseDomain) ?_ ?_
    · intro x
      have hx : x ∈ ⋃ n, (cover.chart n).baseDomain := by
        rw [cover.covers]; exact Set.mem_univ x
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
      exact ⟨n, (cover.properties n).base_open.mem_nhds hn⟩
    · intro n
      set a := cover.chart n
      have hP := every_shrunkChart_properties F ζ hζ U R P H a
      rw [continuousOn_iff_continuous_domRestrict]
      refine (continuous_iff_isQuotientMap hP.quotient
        (fun z : a.baseDomain =>
          scalarPairSections (scalarSections f) (scalarSections g) z.val)).mpr ?_
      change Continuous (fun y : a.domain =>
        scalarPairSections (scalarSections f) (scalarSections g) (a.toBase y))
      have hbase : (fun y : a.domain =>
            scalarPairSections (scalarSections f) (scalarSections g) (a.toBase y)) =
          fun y : a.domain => inner ℂ ((scalarSections f a.component).val y.val)
            ((scalarSections g a.component).val y.val) := by
        funext y
        have h1 : a.toBase y = (H.atlas U).components
            ⟨a.component, Quotient.mk _ y.val⟩ := by
          simp only [ShrunkChart.toBase, KPCuspSiegel.projection,
            (H.atlas U).components_formula]
        rw [h1, scalarPairSections_components]
      rw [hbase]
      exact continuous_inner.comp
        (((hfsmooth a.component).continuous.comp continuous_subtype_val).prodMk
          ((hgsmooth a.component).continuous.comp continuous_subtype_val))
  have hchart : ∀ (a : ActualChart (U := U) (H := H)) (x : omega a),
      scalarPairSections (scalarSections f) (scalarSections g) (q a x.val) =
        inner ℂ (f.val a x) (g.val a x) := by
    intro a x
    rw [scalarPairSections_chart, hfval, hgval]
  exact ((Classical.choose_spec (scalarPair_descends f g)).2
    (scalarPairSections (scalarSections f) (scalarSections g)) ⟨hcont, hchart⟩).symm

private theorem scalarCovered_inner_eq (f g : S_U F ζ hζ U R P H) :
    (fun v : CoveredSpherical F ζ hζ U =>
        inner ℂ ((scalarCovered f).val v) ((scalarCovered g).val v)) =
      fun v => scalarPair f g (q F ζ hζ U v) := by
  have hSf : S F ζ hζ U R P H (scalarCovered f) = scalarSections f := S_scalarCovered f
  have hSg : S F ζ hζ U R P H (scalarCovered g) = scalarSections g := S_scalarCovered g
  have hpair : scalarPair f g = scalarPairSections (scalarSections f) (scalarSections g) :=
    scalarPair_eq_sections f g
  funext v
  obtain ⟨p, hp⟩ :=
    (KPContSectorPhaseComponentCharts.componentHomeomorph F ζ hζ U R P H).surjective v
  obtain ⟨i, w⟩ := p
  obtain ⟨⟨m, y⟩, rfl⟩ := Quotient.exists_rep w
  rw [← hp]
  obtain ⟨ε, hε⟩ := Quotient.exists_rep m
  rw [← hε]
  rw [KPContSectorSmoothFramesSupport.phase_component_restriction F ζ hζ U R P H
        (scalarCovered f) i (Quotient.mk _ ε) y,
    KPContSectorSmoothFramesSupport.phase_component_restriction F ζ hζ U R P H
        (scalarCovered g) i (Quotient.mk _ ε) y,
    hSf, hSg]
  have hm : KPContSectorPhaseComponentCharts.phaseClass F ζ hζ U ε =
      (Quotient.mk _ ε : KPContSectorPhaseComponentCharts.PhaseSheets F ζ hζ U) := rfl
  conv_lhs => rw [← hm]
  have hfp : KPContSectorPhaseComponentCharts.forgetPhase F ζ hζ U R P H i
      (Quotient.mk _ (Quotient.mk _ ε, y)) = Quotient.mk _ y := rfl
  rw [KPContSectorSmoothFramesSupport.phaseCoefficient_class F ζ hζ U R P H (scalarSections f) i ε y,
    KPContSectorSmoothFramesSupport.phaseCoefficient_class F ζ hζ U R P H (scalarSections g) i ε y,
    inner_mul_mul_of_norm_one _ _ _ (chi_unit' (H := H) i ε),
    hpair,
    KPContSectorPhaseComponentCharts.componentHomeomorph_forget F ζ hζ U R P H i
      (Quotient.mk _ (Quotient.mk _ ε, y)),
    hfp,
    scalarPairSections_components (scalarSections f) (scalarSections g) i y]

theorem scalar_inner
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H)
    (f g : S_U F ζ hζ U R P H) :
    inner ℂ (iota f) (iota g) =
      ∫ x, scalarPair f g x ∂KPContActualSectorCotangentL2.muU F ζ hζ U R P := by
  have hsub : inner ℂ (iota f) (iota g) =
      inner ℂ ((iota f : KPContSectorClosedLpSubspace.CoveredL2 F ζ hζ R U))
        ((iota g : KPContSectorClosedLpSubspace.CoveredL2 F ζ hζ R U)) := rfl
  rw [hsub, scalar_represented f, scalar_represented g, L2.inner_def]
  have hpt : (fun v => inner ℂ
        (((scalar_memLp f).toLp (scalarCovered f).val :
          Lp ℂ 2 (coveredMeasure F ζ hζ R U)) v)
        (((scalar_memLp g).toLp (scalarCovered g).val :
          Lp ℂ 2 (coveredMeasure F ζ hζ R U)) v)) =ᵐ[coveredMeasure F ζ hζ R U]
      (fun v => inner ℂ ((scalarCovered f).val v) ((scalarCovered g).val v)) := by
    filter_upwards [MemLp.coeFn_toLp (scalar_memLp f), MemLp.coeFn_toLp (scalar_memLp g)]
      with v hv hw
    rw [hv, hw]
  rw [integral_congr_ae hpt, scalarCovered_inner_eq,
    ← integral_map (KPContSectorQuotientRelationsComparison.q_continuous F ζ hζ U).measurable.aemeasurable
      (scalar_pair_continuous f g).aestronglyMeasurable,
    realization.support.pushforward]

end DedekindZetaZeroFree.KPContActualSectorTestEmbeddings

namespace DedekindZetaZeroFree

theorem kp_cont_actual_sector_test_embeddings
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ)) (hμG : μG.IsHaarMeasure)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ) (hR : R.adelicHaar = μG)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H) :
    KPContActualSectorTestEmbeddings.Properties (F := F) (ζ := ζ) (hζ := hζ) (U := U) (H := H) :=
  { scalar_base_memLp := KPContActualSectorTestEmbeddings.scalar_base_memLp
    cotangent_base_memLp := KPContActualSectorTestEmbeddings.cotangent_base_memLp
    scalar_local_memLp := KPContActualSectorTestEmbeddings.scalar_local_memLp
    cotangent_local_memLp := KPContActualSectorTestEmbeddings.cotangent_local_memLp
    iota_injective := KPContActualSectorTestEmbeddings.iota_injective
    j_injective := KPContActualSectorTestEmbeddings.j_injective
    scalar_continuous := KPContActualSectorTestEmbeddings.scalarCovered_continuous
    scalar_represented := KPContActualSectorTestEmbeddings.scalar_represented
    scalar_unique_continuous := KPContActualSectorTestEmbeddings.scalar_unique_continuous
    cotangent_continuous := KPContActualSectorTestEmbeddings.cotangent_continuous
    cotangent_represented := KPContActualSectorTestEmbeddings.cotangent_represented
    cotangent_unique_continuous := KPContActualSectorTestEmbeddings.cotangent_unique_continuous
    scalar_pair_chart := KPContActualSectorTestEmbeddings.scalar_pair_chart
    scalar_pair_integrable := KPContActualSectorTestEmbeddings.scalar_pair_integrable
    cotangent_pair_integrable := KPContActualSectorTestEmbeddings.cotangent_pair_integrable
    scalar_inner := KPContActualSectorTestEmbeddings.scalar_inner realization
    cotangent_inner := KPContActualSectorTestEmbeddings.cotangent_inner realization
    scalar_chart_integral := KPContActualSectorTestEmbeddings.scalar_chart_integral
    cotangent_chart_integral := KPContActualSectorTestEmbeddings.cotangent_chart_integral }

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.HyperbolicCharts.LogarithmicCoframe
section










noncomputable section
open scoped Classical NumberField ENNReal
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContActualGlobalGreen

open KPContCotangentActualOverlap
open KPContCotangentOverlapRationalBranches

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}

def placeReindex : KPArch.Space (KPCuspLogShape.dimension F) → KPArch.Space (d F) :=
  fun z k => z ((placeEquiv F ζ hζ) k)

theorem placeReindex_apply (z : KPArch.Space (KPCuspLogShape.dimension F)) (k : Fin (d F)) :
    placeReindex (ζ := ζ) (hζ := hζ) z k = z ((placeEquiv F ζ hζ) k) := rfl

theorem placeReindex_eq :
    placeReindex (F := F) (ζ := ζ) (hζ := hζ)
      = (Equiv.piCongrLeft (fun _ : Fin (KPCuspLogShape.dimension F) => ℂ × ℝ)
          (placeEquiv F ζ hζ)).symm := by
  funext z k
  rw [placeReindex_apply]
  simp [Equiv.piCongrLeft_apply_apply]

private lemma phi_measurePreserving :
    MeasurePreserving (fun p : Fin 3 → ℝ =>
      (Complex.measurableEquivPi.symm (fun j : Fin 2 => p (Fin.castSucc j)), p 2))
      (volume : Measure (Fin 3 → ℝ)) (volume : Measure (ℂ × ℝ)) := by
  have hp := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) (Fin.last 2)
  have hs := Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
    (ν := (volume : Measure (Fin 2 → ℝ)))
  have hc := (Complex.volume_preserving_equiv_pi).symm
  have hid : MeasurePreserving (id : ℝ → ℝ) (volume : Measure ℝ) (volume : Measure ℝ) :=
    MeasurePreserving.id _
  have hcp := hc.prod hid
  have hcomp := hcp.comp (hs.comp hp)
  convert hcomp using 1
  · funext p
    simp only [Function.comp_def, MeasurableEquiv.piFinSuccAbove_apply, Prod.map_apply,
      Prod.swap_prod_mk, Prod.fst_swap, Prod.snd_swap, id_eq, Fin.removeNth_apply,
      Fin.succAbove_last, Fin.castSucc_zero, Fin.castSucc_one, Fin.last]
    congr 1 <;> rfl

private lemma curry_measurePreserving (d : ℕ) :
    MeasurePreserving (MeasurableEquiv.curry (Fin d) (Fin 3) ℝ)
      (volume : Measure (Fin d × Fin 3 → ℝ)) (volume : Measure (Fin d → Fin 3 → ℝ)) := by
  have key : (volume : Measure (Fin d × Fin 3 → ℝ)) =
      Measure.map (MeasurableEquiv.curry (Fin d) (Fin 3) ℝ).symm
        (volume : Measure (Fin d → Fin 3 → ℝ)) := by
    rw [show (volume : Measure (Fin d × Fin 3 → ℝ)) =
        Measure.pi (fun _ : Fin d × Fin 3 => (volume : Measure ℝ)) from rfl,
      show (volume : Measure (Fin d → Fin 3 → ℝ)) =
        Measure.pi (fun _ : Fin d => Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ)))
        from rfl]
    refine Measure.pi_eq (fun s hs => ?_)
    rw [Measure.map_apply (MeasurableEquiv.curry _ _ _).symm.measurable
      (MeasurableSet.pi (Set.to_countable _) fun i _ => hs i)]
    have hpre : (MeasurableEquiv.curry (Fin d) (Fin 3) ℝ).symm ⁻¹' (Set.pi Set.univ s) =
        Set.pi Set.univ (fun i : Fin d => Set.pi Set.univ (fun j : Fin 3 => s (i, j))) := by
      ext g
      simp [MeasurableEquiv.coe_curry_symm, Function.uncurry_apply_pair, Set.mem_univ_pi]
    rw [hpre]
    simp only [Measure.pi_pi]
    rw [Fintype.prod_prod_type]
  refine ⟨(MeasurableEquiv.curry _ _ _).measurable, ?_⟩
  rw [key, MeasurableEquiv.map_map_symm]

private lemma A_measurePreserving (d : ℕ) :
    MeasurePreserving (CotangentLogCoframe.A d)
      (volume : Measure (HyperbolicChart.Space d)) (volume : Measure (KPArch.Space d)) := by
  have h1 : MeasurePreserving
      (MeasurableEquiv.toLp 2 ((Fin d × Fin 3) → ℝ)).symm
      (volume : Measure (HyperbolicChart.Space d))
      (volume : Measure (Fin d × Fin 3 → ℝ)) :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d × Fin 3)
  have h2 := curry_measurePreserving d
  have h3 : MeasurePreserving
      (fun (a : Fin d → Fin 3 → ℝ) (i : Fin d) =>
        (Complex.measurableEquivPi.symm (fun j : Fin 2 => a i (Fin.castSucc j)), a i 2))
      (volume : Measure (Fin d → Fin 3 → ℝ)) (volume : Measure (KPArch.Space d)) :=
    volume_preserving_pi (fun _ : Fin d => phi_measurePreserving)
  have hc := h3.comp (h2.comp h1)
  convert hc using 1
  · funext p i
    simp [CotangentLogCoframe.A_apply, Function.comp_def, mul_comm]

private lemma weighted_map {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} {f : A → B} (hf : MeasurePreserving f μ ν)
    (ρ : B → ENNReal) (hρ : Measurable ρ) :
    Measure.map f (μ.withDensity (ρ ∘ f)) = ν.withDensity ρ := by
  ext s hs
  rw [Measure.map_apply hf.measurable hs, withDensity_apply _ (hf.measurable hs),
    withDensity_apply _ hs]
  rw [← hf.map_eq]
  rw [← lintegral_indicator (hf.measurable hs), ← lintegral_indicator hs,
    lintegral_map (hρ.indicator hs) hf.measurable]
  congr 1

private lemma volumeDensity_A (d : ℕ) (p : HyperbolicChart.Space d) :
    KPArch.volumeDensity d (CotangentLogCoframe.A d p) = HyperbolicChart.density d p := by
  have he (u : ℝ) : (Real.exp u)⁻¹ ^ 2 = Real.exp (-2 * u) := by
    rw [← Real.exp_neg, ← Real.exp_nat_mul]; congr 1; ring
  simp only [KPArch.volumeDensity, KPArch.height, HyperbolicChart.density,
    CotangentLogCoframe.A_apply, he]
  rw [← Real.exp_sum]
  congr 1
  rw [Finset.mul_sum]

theorem map_A_volume (d : ℕ) :
    Measure.map (CotangentLogCoframe.A d) (volume : Measure (HyperbolicChart.Space d))
      = (volume : Measure (KPArch.Space d)) :=
  (A_measurePreserving d).map_eq

theorem map_A_hyperbolicVolume (d : ℕ) :
    Measure.map (CotangentLogCoframe.A d) (HyperbolicChart.measure d)
      = KPArch.hyperbolicVolume d := by
  have hmp := A_measurePreserving d
  have hρ : Measurable (fun z : KPArch.Space d => ENNReal.ofReal (KPArch.volumeDensity d z)) := by
    unfold KPArch.volumeDensity KPArch.height; fun_prop
  have hkey := weighted_map hmp
    (fun z : KPArch.Space d => ENNReal.ofReal (KPArch.volumeDensity d z)) hρ
  have hcomp : (fun p : HyperbolicChart.Space d =>
      ENNReal.ofReal (KPArch.volumeDensity d (CotangentLogCoframe.A d p))) =
      (fun p : HyperbolicChart.Space d => ENNReal.ofReal (HyperbolicChart.density d p)) := by
    funext p; rw [volumeDensity_A]
  rw [show ((fun z : KPArch.Space d => ENNReal.ofReal (KPArch.volumeDensity d z)) ∘
      ⇑(CotangentLogCoframe.A d)) =
      (fun p : HyperbolicChart.Space d => ENNReal.ofReal (HyperbolicChart.density d p))
      from hcomp] at hkey
  rw [HyperbolicChart.measure, KPArch.hyperbolicVolume]
  exact hkey

private lemma placeReindex_measurePreserving :
    MeasurePreserving (placeReindex (F := F) (ζ := ζ) (hζ := hζ))
      (volume : Measure (KPArch.Space (KPCuspLogShape.dimension F)))
      (volume : Measure (KPArch.Space (d F))) := by
  have h := volume_measurePreserving_piCongrLeft
    (α := fun _ : Fin (KPCuspLogShape.dimension F) => ℂ × ℝ) (placeEquiv F ζ hζ)
  convert h.symm using 1
  exact (placeReindex_eq (F := F) (ζ := ζ) (hζ := hζ)).symm

private lemma volumeDensity_placeReindex (z : KPArch.Space (KPCuspLogShape.dimension F)) :
    KPArch.volumeDensity (d F) (placeReindex (F := F) (ζ := ζ) (hζ := hζ) z) =
      KPArch.volumeDensity (KPCuspLogShape.dimension F) z := by
  simp only [KPArch.volumeDensity, placeReindex_apply]
  exact Equiv.prod_comp (placeEquiv F ζ hζ)
    (fun k : Fin (KPCuspLogShape.dimension F) => (KPArch.height (z k))⁻¹ ^ 2)

theorem map_placeReindex_hyperbolicVolume :
    Measure.map (placeReindex (F := F) (ζ := ζ) (hζ := hζ))
        (KPArch.hyperbolicVolume (KPCuspLogShape.dimension F))
      = KPArch.hyperbolicVolume (d F) := by
  have hmp := placeReindex_measurePreserving (F := F) (ζ := ζ) (hζ := hζ)
  have hρ : Measurable (fun z : KPArch.Space (d F) =>
      ENNReal.ofReal (KPArch.volumeDensity (d F) z)) := by
    unfold KPArch.volumeDensity KPArch.height; fun_prop
  have hkey := weighted_map hmp
    (fun z : KPArch.Space (d F) => ENNReal.ofReal (KPArch.volumeDensity (d F) z)) hρ
  have hcomp : ((fun z : KPArch.Space (d F) => ENNReal.ofReal (KPArch.volumeDensity (d F) z)) ∘
      placeReindex (F := F) (ζ := ζ) (hζ := hζ)) =
      (fun z : KPArch.Space (KPCuspLogShape.dimension F) =>
        ENNReal.ofReal (KPArch.volumeDensity (KPCuspLogShape.dimension F) z)) := by
    funext z
    simp only [Function.comp_apply]
    rw [volumeDensity_placeReindex]
  rw [hcomp] at hkey
  rw [KPArch.hyperbolicVolume]
  exact hkey

theorem map_labeledAInv_hyperbolicVolume :
    Measure.map (labeledAInv (placeEquiv F ζ hζ))
        (KPArch.hyperbolicVolume (KPCuspLogShape.dimension F))
      = HyperbolicChart.measure (d F) := by
  have hpre : (labeledAInv (placeEquiv F ζ hζ)) =
      (CotangentLogCoframe.A (d F)).symm ∘ (placeReindex (F := F) (ζ := ζ) (hζ := hζ)) := by
    funext z; rfl
  rw [hpre]
  rw [← Measure.map_map (CotangentLogCoframe.A (d F)).symm.continuous.measurable
    (placeReindex_measurePreserving (F := F) (ζ := ζ) (hζ := hζ)).measurable]
  rw [map_placeReindex_hyperbolicVolume]
  rw [← map_A_hyperbolicVolume]
  rw [Measure.map_map (CotangentLogCoframe.A (d F)).symm.continuous.measurable
    (CotangentLogCoframe.A (d F)).continuous.measurable]
  simp

end DedekindZetaZeroFree.KPContActualGlobalGreen

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.GreenIdentities.InteriorZeroExtension
section








noncomputable section
open scoped Classical NumberField ENNReal ContDiff
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContActualGlobalGreen

open KPContActualCotangentCountableShrinking
open KPContActualSectorTestDifferentialDescent
open KPContActualSectorSmoothTestModules
open KPContCotangentOverlapRationalBranches
open KPContCotangentActualOverlap

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}

theorem continuous_labeledA_actual :
    Continuous (labeledA (placeEquiv F ζ hζ) : KPContCotangentActualOverlap.M F → KPCuspGenuineMonodromy.SymmetricSpace F) := by
  apply continuous_pi
  intro k
  have h : (fun x : KPContCotangentActualOverlap.M F => labeledA (placeEquiv F ζ hζ) x k)
      = fun x => ((((x ((placeEquiv F ζ hζ).symm k, 0)) : ℂ) + Complex.I *
          ((x ((placeEquiv F ζ hζ).symm k, 1)) : ℂ), x ((placeEquiv F ζ hζ).symm k, 2)) :
            ℂ × ℝ) := by
    funext x
    simp only [labeledA, CotangentLogCoframe.A_apply]
  rw [h]
  fun_prop

theorem isOpen_omega_actual (a : ShrunkChart F ζ hζ U R P H) : IsOpen (omega a) :=
  a.domain_open.preimage continuous_labeledA_actual

theorem interior_liftExtension_contDiff {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (a : ShrunkChart F ζ hζ U R P H) (f : omega a → W)
    (hf : SmoothOnLift a f) (hs : tsupport (liftExtension a f) ⊆ omega a) :
    ContDiff ℝ ∞ (liftExtension a f) := by
  obtain ⟨g, hg, hge⟩ := hf
  have hfun : liftExtension a f = fun x => if x ∈ omega a then g x else 0 := by
    funext x
    by_cases hx : x ∈ omega a
    · have h1 : f ⟨x, hx⟩ = g x := (hge ⟨x, hx⟩).symm
      simp [liftExtension, hx, h1]
    · simp [liftExtension, hx]
  rw [hfun]
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ omega a
  · have h1 : ContDiffAt ℝ ∞ g x := hg.contDiffAt ((isOpen_omega_actual a).mem_nhds hx)
    apply h1.congr_of_eventuallyEq
    filter_upwards [(isOpen_omega_actual a).mem_nhds hx] with y hy
    simp only [hy, if_true]
  · have hx' : x ∉ tsupport (liftExtension a f) := fun h => hx (hs h)
    have hzero : ∀ y ∈ (tsupport (liftExtension a f))ᶜ, liftExtension a f y = 0 := by
      intro y hy
      by_contra h
      exact hy (subset_tsupport _ h)
    apply (contDiffAt_const (c := (0 : W))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hx'] with y hy
    simp only [Set.mem_compl_iff] at hy
    change (fun x => if x ∈ omega a then g x else 0) y = 0
    rw [← hfun]
    exact hzero y hy

end DedekindZetaZeroFree.KPContActualGlobalGreen

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.GreenIdentities.ChartLocalization
section







noncomputable section
open scoped Classical NumberField ENNReal ContDiff
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContActualGlobalGreen

open KPContActualCotangentCountableShrinking
open KPContActualCotangentMeasurableFamilies
open KPContActualSectorTestDifferentialDescent
open KPContActualCotangentChartRestriction
open KPContActualSectorTestEmbeddings
open KPContActualSectorSmoothTestModules
open KPContCotangentOverlapRationalBranches

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}

 def coordHomeomorph :
    KPContCotangentActualOverlap.M F ≃ₜ KPCuspGenuineMonodromy.SymmetricSpace F where
  toFun := KPContCotangentActualOverlap.labeledA (KPContCotangentActualOverlap.placeEquiv F ζ hζ)
  invFun := KPContCotangentActualOverlap.labeledAInv (KPContCotangentActualOverlap.placeEquiv F ζ hζ)
  left_inv x := by
    simp [KPContCotangentActualOverlap.labeledAInv, KPContCotangentActualOverlap.labeledA]
  right_inv x := by
    funext k
    simp [KPContCotangentActualOverlap.labeledAInv, KPContCotangentActualOverlap.labeledA]
  continuous_toFun := continuous_labeledA_actual
  continuous_invFun := by
    apply (CotangentLogCoframe.A (KPContCotangentActualOverlap.d F)).symm.continuous.comp
    exact continuous_pi fun k => continuous_apply _

theorem chart_base_localization (a : ShrunkChart F ζ hζ U R P H)
    (G : KPFiniteCuspAtlas.rawXU F ζ hζ U → ℂ)
    (hG : tsupport G ⊆ a.baseDomain)
    (hint : Integrable G (KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U)) :
    ∫ x, G x ∂KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U =
      ∫ y, G (a.toBase y) ∂a.liftedMeasure := by
  have hp := every_shrunkChart_properties F ζ hζ U R P H a
  have hzero : ∀ x, x ∉ a.baseDomain → G x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (fun h => hx (hG h))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  rw [show (∫ x in a.baseDomain, G x
        ∂KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U)
      = ∫ x, G x
        ∂(KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U).restrict
          a.baseDomain from rfl]
  rw [← hp.exact_pushforward]
  rw [integral_map hp.measurable.aemeasurable]
  exact (hint.aestronglyMeasurable.restrict).mono_measure (le_of_eq hp.exact_pushforward)

theorem local_chart_green (a : ShrunkChart F ζ hζ U R P H)
    (φ : S_U F ζ hζ U R P H) (W : T_U F ζ hζ U R P H)
    (hφ : HasCompactSupport (liftExtension a (φ.val a)))
    (hφs : tsupport (liftExtension a (φ.val a)) ⊆ omega a)
    (hW : HasCompactSupport (fun p : KPContCotangentActualOverlap.M F =>
      (CotangentLogCoframe.j (KPContCotangentActualOverlap.d F)).symm
        (liftExtension a (coefficient W.val a) p)))
    (hWs : tsupport (fun p : KPContCotangentActualOverlap.M F =>
      (CotangentLogCoframe.j (KPContCotangentActualOverlap.d F)).symm
        (liftExtension a (coefficient W.val a) p)) ⊆ omega a) :
    (∫ y, inner ℂ (localCoefficient a (D_U φ).val y) (localCoefficient a W.val y)
        ∂a.liftedMeasure) =
      ∫ y, inner ℂ (localScalarCoefficient a φ y) (localScalarCoefficient a (δ_U W) y)
        ∂a.liftedMeasure := by
  have hd : 1 ≤ KPContCotangentActualOverlap.d F := by
    obtain ⟨h1, h2⟩ := (KPArch.complex_places_of_primitive_twelfth_root F ζ hζ).2
    change 1 ≤ Module.finrank ℚ F / 2
    omega
  let f : KPContCotangentActualOverlap.M F → ℂ := liftExtension a (φ.val a)
  let w := liftExtension a (coefficient W.val a)
  let W' : KPContCotangentActualOverlap.M F →
      HyperbolicChart.Cotangent (KPContCotangentActualOverlap.d F) :=
    fun p => (CotangentLogCoframe.j (KPContCotangentActualOverlap.d F)).symm (w p)
  let c₀ : ℝ≥0∞ :=
    (H.disintegration U).componentWeight a.component / (Nat.card a.Isotropy : ℝ≥0∞)
  have hprops := every_shrunkChart_properties F ζ hζ U R P H a
  have hfin : (H.disintegration U).componentWeight a.component < ⊤ := hprops.normalization_finite
  have hpos : 0 < (H.disintegration U).componentWeight a.component := hprops.normalization_positive
  have hc₀0 : c₀ ≠ 0 :=
    ENNReal.div_ne_zero.mpr ⟨hpos.ne', ENNReal.natCast_ne_top _⟩
  have hcard : (Nat.card a.Isotropy : ℝ≥0∞) ≠ 0 := by
    haveI : Finite a.Isotropy := hprops.finite_isotropy
    haveI : Nonempty a.Isotropy := ⟨1⟩
    exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hc₀T : c₀ ≠ ⊤ := ENNReal.div_ne_top hfin.ne hcard
  have hc₀pos : 0 < c₀.toReal := ENNReal.toReal_pos hc₀0 hc₀T
  have hchart : HyperbolicChart.chartMeasure (KPContCotangentActualOverlap.d F) c₀.toReal 1
      = c₀ • HyperbolicChart.measure (KPContCotangentActualOverlap.d F) := by
    rw [HyperbolicChart.chartMeasure]
    simp only [Nat.cast_one, div_one]
    rw [ENNReal.ofReal_toReal hc₀T]
  have hz : Measure.map
        (fun y : a.domain => (KPContActualCotangentPieceHilbertSum.coordinates a y).val)
        a.liftedMeasure
      = c₀ • (HyperbolicChart.measure (KPContCotangentActualOverlap.d F)).restrict (omega a) := by
    let c := coordHomeomorph (F := F) (ζ := ζ) (hζ := hζ)
    have hbridge : Measure.map c.symm
        (KPArch.hyperbolicVolume (KPCuspLogShape.dimension F))
        = HyperbolicChart.measure (KPContCotangentActualOverlap.d F) :=
      map_labeledAInv_hyperbolicVolume
    have he : c.symm ⁻¹' omega a = a.domain := by
      ext x
      change c (c.symm x) ∈ a.domain ↔ x ∈ a.domain
      rw [c.apply_symm_apply]
    change Measure.map (c.symm ∘
        (Subtype.val : a.domain → KPCuspGenuineMonodromy.SymmetricSpace F))
        a.liftedMeasure
      = c₀ • (HyperbolicChart.measure (KPContCotangentActualOverlap.d F)).restrict (omega a)
    rw [show a.liftedMeasure = c₀ •
        Measure.comap (Subtype.val : a.domain → KPCuspGenuineMonodromy.SymmetricSpace F)
          ((KPArch.hyperbolicVolume (KPCuspLogShape.dimension F)).restrict a.domain) from rfl]
    change Measure.map (c.symm ∘
        (Subtype.val : a.domain → KPCuspGenuineMonodromy.SymmetricSpace F))
        (c₀ • Measure.comap (Subtype.val : a.domain → KPCuspGenuineMonodromy.SymmetricSpace F)
          ((KPArch.hyperbolicVolume (KPCuspLogShape.dimension F)).restrict a.domain))
      = c₀ • (HyperbolicChart.measure (KPContCotangentActualOverlap.d F)).restrict (omega a)
    rw [Measure.map_smul c₀ ((c.symm.measurable.comp measurable_subtype_coe).aemeasurable)]
    congr 1
    change Measure.map (c.symm ∘
        (Subtype.val : a.domain → KPCuspGenuineMonodromy.SymmetricSpace F))
        (Measure.comap (Subtype.val : a.domain → KPCuspGenuineMonodromy.SymmetricSpace F)
          ((KPArch.hyperbolicVolume (KPCuspLogShape.dimension F)).restrict a.domain))
      = (HyperbolicChart.measure (KPContCotangentActualOverlap.d F)).restrict (omega a)
    rw [← Measure.map_map (f := (Subtype.val : a.domain → KPCuspGenuineMonodromy.SymmetricSpace F))
      (g := c.symm) c.symm.measurable measurable_subtype_coe]
    rw [map_comap_subtype_coe a.domain_open.measurableSet]
    rw [Measure.restrict_restrict a.domain_open.measurableSet, Set.inter_self]
    rw [← hbridge]
    rw [c.symm.measurableEmbedding.restrict_map]
    rw [he]
  have hts : tsupport W' = tsupport w := by
    have hsupp : Function.support W' = Function.support w := by
      ext p
      simp only [Function.mem_support]
      exact not_congr (CotangentLogCoframe.j (KPContCotangentActualOverlap.d F)).symm.map_eq_zero_iff
    show closure (Function.support W') = closure (Function.support w)
    rw [hsupp]
  have hws : tsupport w ⊆ omega a := hts ▸ hWs
  have hwc : ContDiff ℝ ∞ w :=
    interior_liftExtension_contDiff a (coefficient W.val a) (W.property.1 a) hws
  have hW'c : ContDiff ℝ ∞ W' := by
    change ContDiff ℝ ∞ (fun p => fun (i : Fin (KPContCotangentActualOverlap.d F)) (k : Fin 3) =>
      w p (i, k))
    rw [contDiff_pi]
    intro i
    rw [contDiff_pi]
    intro k
    exact ((EuclideanSpace.proj (𝕜 := ℂ) (i, k)).restrictScalars ℝ).contDiff.comp hwc
  have hW't : HyperbolicChart.IsTestField (KPContCotangentActualOverlap.d F) (omega a) W' :=
    ⟨hW'c, hW, hWs⟩
  have hfc : ContDiff ℝ ∞ f :=
    interior_liftExtension_contDiff a (φ.val a) (φ.property.1 a) hφs
  have hft : HyperbolicChart.IsTestFunction (KPContCotangentActualOverlap.d F) (omega a) f :=
    ⟨hfc, hφ, hφs⟩
  have hgreen := kp_cont_hyperbolic_chart_green (KPContCotangentActualOverlap.d F) hd (omega a)
    (isOpen_omega_actual a) f f W' hft hft hW't c₀.toReal hc₀pos 1 le_rfl
  have hL : (∫ y, inner ℂ (localCoefficient a (D_U φ).val y) (localCoefficient a W.val y)
        ∂a.liftedMeasure) =
      ∫ p in omega a, HyperbolicChart.pairing (KPContCotangentActualOverlap.d F)
        (HyperbolicChart.differential (KPContCotangentActualOverlap.d F) f p) (W' p)
        ∂HyperbolicChart.chartMeasure (KPContCotangentActualOverlap.d F) c₀.toReal 1 := by
    have hp : ∀ y : a.domain,
        inner ℂ (localCoefficient a (D_U φ).val y) (localCoefficient a W.val y)
          = HyperbolicChart.pairing (KPContCotangentActualOverlap.d F)
              (HyperbolicChart.differential (KPContCotangentActualOverlap.d F) f
                ((KPContActualCotangentPieceHilbertSum.coordinates a y).val))
              (W' ((KPContActualCotangentPieceHilbertSum.coordinates a y).val)) := by
      intro y
      have h1 : localCoefficient a (D_U φ).val y
          = CotangentLogCoframe.j (KPContCotangentActualOverlap.d F)
              (HyperbolicChart.differential (KPContCotangentActualOverlap.d F) f
                ((KPContActualCotangentPieceHilbertSum.coordinates a y).val)) := rfl
      have hWl : w ((KPContActualCotangentPieceHilbertSum.coordinates a y).val)
          = coefficient W.val a (KPContActualCotangentPieceHilbertSum.coordinates a y) := by
        unfold w liftExtension
        simp only [dif_pos (KPContActualCotangentPieceHilbertSum.coordinates a y).property]
      have h2 : localCoefficient a W.val y
          = CotangentLogCoframe.j (KPContCotangentActualOverlap.d F)
              (W' ((KPContActualCotangentPieceHilbertSum.coordinates a y).val)) := by
        show localCoefficient a W.val y
          = CotangentLogCoframe.j (KPContCotangentActualOverlap.d F)
              ((CotangentLogCoframe.j (KPContCotangentActualOverlap.d F)).symm
                (w ((KPContActualCotangentPieceHilbertSum.coordinates a y).val)))
        rw [hWl]
        simp [localCoefficient, coefficient]
      rw [h1, h2, CotangentLogCoframe.inner_j]
    rw [show (∫ y, inner ℂ (localCoefficient a (D_U φ).val y) (localCoefficient a W.val y) ∂a.liftedMeasure)
        = ∫ y : a.domain, HyperbolicChart.pairing (KPContCotangentActualOverlap.d F)
            (HyperbolicChart.differential (KPContCotangentActualOverlap.d F) f
              ((KPContActualCotangentPieceHilbertSum.coordinates a y).val))
            (W' ((KPContActualCotangentPieceHilbertSum.coordinates a y).val))
          ∂a.liftedMeasure from integral_congr_ae (ae_of_all a.liftedMeasure hp)]
    have hzem : MeasurableEmbedding
        (fun y : a.domain => (KPContActualCotangentPieceHilbertSum.coordinates a y).val) := by
      refine (coordHomeomorph (F := F) (ζ := ζ) (hζ := hζ)).symm.measurableEmbedding.comp ?_
      exact MeasurableEmbedding.subtype_coe a.domain_open.measurableSet
    rw [← hzem.integral_map (fun p => HyperbolicChart.pairing (KPContCotangentActualOverlap.d F)
      (HyperbolicChart.differential (KPContCotangentActualOverlap.d F) f p) (W' p)), hz,
      integral_smul_measure, hchart, Measure.restrict_smul, integral_smul_measure]
  have hR : (∫ y, inner ℂ (localScalarCoefficient a φ y)
        (localScalarCoefficient a (δ_U W) y) ∂a.liftedMeasure) =
      ∫ p in omega a, star (f p) *
        HyperbolicChart.codifferential (KPContCotangentActualOverlap.d F) W' p
        ∂HyperbolicChart.chartMeasure (KPContCotangentActualOverlap.d F) c₀.toReal 1 := by
    have hp : ∀ y : a.domain,
        inner ℂ (localScalarCoefficient a φ y) (localScalarCoefficient a (δ_U W) y)
          = star (f ((KPContActualCotangentPieceHilbertSum.coordinates a y).val)) *
              HyperbolicChart.codifferential (KPContCotangentActualOverlap.d F) W'
                ((KPContActualCotangentPieceHilbertSum.coordinates a y).val) := by
      intro y
      have h1 : localScalarCoefficient a φ y
          = f ((KPContActualCotangentPieceHilbertSum.coordinates a y).val) := by
        unfold f liftExtension
        simp only [dif_pos (KPContActualCotangentPieceHilbertSum.coordinates a y).property]
        rfl
      have h2 : localScalarCoefficient a (δ_U W) y
          = HyperbolicChart.codifferential (KPContCotangentActualOverlap.d F) W'
              ((KPContActualCotangentPieceHilbertSum.coordinates a y).val) := by
        show localScalarCoefficient a (δ_U W) y
          = HyperbolicChart.codifferential (KPContCotangentActualOverlap.d F)
              (fun y => (CotangentLogCoframe.j (KPContCotangentActualOverlap.d F)).symm (w y))
              ((KPContActualCotangentPieceHilbertSum.coordinates a y).val)
        rfl
      rw [h1, h2, RCLike.inner_apply']
      rfl
    rw [show (∫ y, inner ℂ (localScalarCoefficient a φ y)
          (localScalarCoefficient a (δ_U W) y) ∂a.liftedMeasure)
        = ∫ y : a.domain,
            star (f ((KPContActualCotangentPieceHilbertSum.coordinates a y).val)) *
              HyperbolicChart.codifferential (KPContCotangentActualOverlap.d F) W'
                ((KPContActualCotangentPieceHilbertSum.coordinates a y).val)
          ∂a.liftedMeasure from integral_congr_ae (ae_of_all a.liftedMeasure hp)]
    have hzem : MeasurableEmbedding
        (fun y : a.domain => (KPContActualCotangentPieceHilbertSum.coordinates a y).val) := by
      refine (coordHomeomorph (F := F) (ζ := ζ) (hζ := hζ)).symm.measurableEmbedding.comp ?_
      exact MeasurableEmbedding.subtype_coe a.domain_open.measurableSet
    rw [← hzem.integral_map (fun p => star (f p) *
      HyperbolicChart.codifferential (KPContCotangentActualOverlap.d F) W' p), hz,
      integral_smul_measure, hchart, Measure.restrict_smul, integral_smul_measure]
  rw [hL, hR, hgreen.2.2.2.2.1]

end DedekindZetaZeroFree.KPContActualGlobalGreen

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.GreenIdentities.CompactInterior
section







noncomputable section
open scoped Classical NumberField ENNReal ContDiff
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContActualGlobalGreen

open KPContActualCotangentCountableShrinking KPContActualSectorSmoothTestModules
open KPContActualSectorTestDifferentialDescent KPContCotangentOverlapRationalBranches
open KPContCotangentActualOverlap KPContSectorSmoothFramesSupport
open KPContActualCotangentPieceHilbertSum

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}

theorem smoothOnLift_sectionFields
    (a : ShrunkChart F ζ hζ U R P H)
    (s : Sections F ζ hζ U R P H)
    (hs : IsSmoothSections F ζ hζ U R P H s) :
    SmoothOnLift a (sectionFields s a) := by
  have hA : ContDiff ℝ (⊤ : ℕ∞)
      (labeledA (placeEquiv F ζ hζ) : KPContCotangentActualOverlap.M F → KPCuspGenuineMonodromy.SymmetricSpace F) := by
    apply contDiff_pi.mpr
    intro k
    exact (contDiff_apply ℝ (fun _ => (ℂ × ℝ)) ((placeEquiv F ζ hζ).symm k)).comp
      (CotangentLogCoframe.A (d F)).contDiff
  refine ⟨fun x => (s a.component).val (labeledA (placeEquiv F ζ hζ) x),
    ((hs a.component).comp hA).contDiffOn, ?_⟩
  intro x

  simp [sectionFields, LiftedChart.coefficient,
    KPContCotangentActualGenuineTwistIsotropy.isotropyChart, ChartKind.representative]

private lemma cd_eventually (d : ℕ) (f g : HyperbolicChart.Space d → ℂ)
    (x : HyperbolicChart.Space d) (h : f =ᶠ[nhds x] g) (i : Fin d) (k : Fin 3) :
    HyperbolicChart.coordinateDerivative d i k f =ᶠ[nhds x]
      HyperbolicChart.coordinateDerivative d i k g := by
  filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
  exact congrArg (fun A : HyperbolicChart.Space d →L[ℝ] ℂ =>
    A (HyperbolicChart.coordinateVector d i k)) hy

private lemma lap_local (d : ℕ) (f g : HyperbolicChart.Space d → ℂ)
    (x : HyperbolicChart.Space d) (h : f =ᶠ[nhds x] g) :
    HyperbolicChart.laplacian d f x = HyperbolicChart.laplacian d g x := by
  unfold HyperbolicChart.laplacian
  apply Finset.sum_congr rfl
  intro i hi
  have hc := fun k => cd_eventually d f g x h i k
  have hcc := fun k => cd_eventually d _ _ x (hc k) i k
  rw [(hc 2).eq_of_nhds, (hcc 2).eq_of_nhds, (hcc 0).eq_of_nhds, (hcc 1).eq_of_nhds]

private lemma lap_zero (d : ℕ) (f : HyperbolicChart.Space d → ℂ)
    (x : HyperbolicChart.Space d) (hx : x ∉ tsupport f) : HyperbolicChart.laplacian d f x = 0 := by
  rw [lap_local d f (fun _ => 0) x (notMem_tsupport_iff_eventuallyEq.mp hx)]
  have hz : ∀ i k, HyperbolicChart.coordinateDerivative d i k
      (fun _ => (0 : ℂ)) = fun _ => 0 := by
    intro i k; funext p; simp [HyperbolicChart.coordinateDerivative]
  simp only [HyperbolicChart.laplacian, hz]
  simp

private lemma compact_green (d : ℕ) (hd : 1 ≤ d)
    (Ω : Set (HyperbolicChart.Space d)) (hΩ : IsOpen Ω)
    (f g : HyperbolicChart.Space d → ℂ)
    (hf : HyperbolicChart.IsTestFunction d Ω f) (hg : HyperbolicChart.IsTestFunction d Ω g) :
    (∫ p in Ω, f p * star (HyperbolicChart.laplacian d g p) ∂HyperbolicChart.measure d) =
      ∫ p in Ω, HyperbolicChart.laplacian d f p * star (g p) ∂HyperbolicChart.measure d := by
  have hw : HyperbolicChart.IsTestField d Ω (fun _ => 0) := by
    refine ⟨contDiff_const, HasCompactSupport.zero, ?_⟩
    simp
  have hfg := (kp_cont_hyperbolic_chart_green d hd Ω hΩ f g (fun _ => 0)
    hf hg hw 1 (by norm_num) 1 (by norm_num)).2.2.2.2.2
  have hgf := (kp_cont_hyperbolic_chart_green d hd Ω hΩ g f (fun _ => 0)
    hg hf hw 1 (by norm_num) 1 (by norm_num)).2.2.2.2.2
  have hmeasure : HyperbolicChart.chartMeasure d 1 1 = HyperbolicChart.measure d := by
    norm_num [HyperbolicChart.chartMeasure]
  rw [hmeasure] at hfg hgf
  have hs := congrArg star hfg
  have intstar (v : HyperbolicChart.Space d → ℂ) :
      (∫ p in Ω, star (v p) ∂HyperbolicChart.measure d) =
        star (∫ p in Ω, v p ∂HyperbolicChart.measure d) := by
    simpa only [starRingEnd_apply] using (integral_conj (f := v) (μ := (HyperbolicChart.measure d).restrict Ω))
  rw [← intstar, ← intstar] at hs
  calc
    _ = ∫ p in Ω, star (star (f p) * HyperbolicChart.laplacian d g p) ∂HyperbolicChart.measure d := by
      congr 1; funext p; simp [mul_comm]
    _ = ∫ p in Ω, star (HyperbolicChart.pairing d (HyperbolicChart.differential d f p)
      (HyperbolicChart.differential d g p)) ∂HyperbolicChart.measure d := hs
    _ = ∫ p in Ω, HyperbolicChart.pairing d (HyperbolicChart.differential d g p)
      (HyperbolicChart.differential d f p) ∂HyperbolicChart.measure d := by
      congr 1; funext p; simp [HyperbolicChart.pairing, star_sum, mul_comm]
    _ = _ := by rw [← hgf]; congr 1; funext p; ring

private lemma compact_localization {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (Ω : Set E) (hΩ : IsOpen Ω)
    (K : Set E) (hK : IsCompact K) (hKΩ : K ⊆ Ω) (f : E → ℂ)
    (hf : ContDiffOn ℝ ∞ f Ω) :
    ∃ F : E → ℂ, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧ tsupport F ⊆ Ω ∧
      ∀ x ∈ K, F =ᶠ[nhds x] f := by
  classical
  obtain ⟨V, hVo, hKV, hVΩ, hVc⟩ := exists_open_between_and_isCompact_closure hK hΩ hKΩ
  obtain ⟨W, hWo, hKW, hWV, hWc⟩ := exists_open_between_and_isCompact_closure hK hVo hKV
  obtain ⟨χ, hχ, hχrange, hχsupport, hχone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hVo isClosed_closure hWV
  let F : E → ℂ := fun x => if x ∈ Ω then (χ x : ℂ) * f x else 0
  have hsupp : Function.support F ⊆ V := by
    intro x hx
    rw [← hχsupport]
    by_contra hn
    have hz : χ x = 0 := Function.notMem_support.mp hn
    by_cases hxo : x ∈ Ω <;> simp [F, hxo, hz] at hx
  have hts : tsupport F ⊆ closure V := closure_mono hsupp
  refine ⟨F, ?_, HasCompactSupport.of_support_subset_isCompact hVc (hsupp.trans subset_closure), hts.trans hVΩ, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ Ω
    · apply (((Complex.ofRealCLM.contDiff.comp hχ).contDiffAt).mul
        (hf.contDiffAt (hΩ.mem_nhds hx))).congr_of_eventuallyEq
      filter_upwards [hΩ.mem_nhds hx] with y hy
      simp [F, hy]
    · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      have hv : x ∉ closure V := fun h => hx (hVΩ h)
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hv] with y hy
      exact Function.notMem_support.mp (fun h => hy (subset_closure (hsupp h)))
  · intro x hx
    filter_upwards [hWo.mem_nhds (hKW hx), hΩ.mem_nhds (hKΩ hx)] with y hyW hyΩ
    simp [F, hyΩ, (hχone y).mp (subset_closure hyW)]

private lemma local_green (d : ℕ) (hd : 1 ≤ d)
    (Ω : Set (HyperbolicChart.Space d)) (hΩ : IsOpen Ω)
    (f g : HyperbolicChart.Space d → ℂ)
    (hf : ContDiffOn ℝ ∞ f Ω) (hg : HyperbolicChart.IsTestFunction d Ω g) :
    (∫ p in Ω, f p * star (HyperbolicChart.laplacian d g p) ∂HyperbolicChart.measure d) =
      ∫ p in Ω, HyperbolicChart.laplacian d f p * star (g p) ∂HyperbolicChart.measure d := by
  obtain ⟨F, hF, hFc, hFΩ, hFe⟩ := compact_localization Ω hΩ (tsupport g) hg.2.1 hg.2.2 f hf
  have hleft : (fun p => f p * star (HyperbolicChart.laplacian d g p)) =
      (fun p => F p * star (HyperbolicChart.laplacian d g p)) := by
    funext p
    by_cases hp : p ∈ tsupport g
    · rw [(hFe p hp).eq_of_nhds]
    · rw [lap_zero d g p hp, star_zero, mul_zero, mul_zero]
  have hright : (fun p => HyperbolicChart.laplacian d f p * star (g p)) =
      (fun p => HyperbolicChart.laplacian d F p * star (g p)) := by
    funext p
    by_cases hp : p ∈ tsupport g
    · rw [lap_local d F f p (hFe p hp)]
    · rw [image_eq_zero_of_notMem_tsupport hp, star_zero, mul_zero, mul_zero]
  rw [hleft, hright]
  exact compact_green d hd Ω hΩ F g ⟨hF, hFc, hFΩ⟩ hg

 def compactCoordHomeomorph :
    KPContCotangentActualOverlap.M F ≃ₜ KPCuspGenuineMonodromy.SymmetricSpace F where
  toFun := KPContCotangentActualOverlap.labeledA (KPContCotangentActualOverlap.placeEquiv F ζ hζ)
  invFun := KPContCotangentActualOverlap.labeledAInv (KPContCotangentActualOverlap.placeEquiv F ζ hζ)
  left_inv x := by
    simp [KPContCotangentActualOverlap.labeledAInv, KPContCotangentActualOverlap.labeledA]
  right_inv x := by
    funext k
    simp [KPContCotangentActualOverlap.labeledAInv, KPContCotangentActualOverlap.labeledA]
  continuous_toFun := continuous_labeledA_actual
  continuous_invFun := by
    apply (CotangentLogCoframe.A (KPContCotangentActualOverlap.d F)).symm.continuous.comp
    exact continuous_pi fun k => continuous_apply _

private lemma map_compact_coordinates (a : ShrunkChart F ζ hζ U R P H) :
    Measure.map (fun y : a.domain => (coordinates a y).val) a.liftedMeasure =
      ((H.disintegration U).componentWeight a.component / (Nat.card a.Isotropy : ℝ≥0∞)) •
        (HyperbolicChart.measure (d F)).restrict (omega a) := by
  let c₀ : ℝ≥0∞ :=
    (H.disintegration U).componentWeight a.component / (Nat.card a.Isotropy : ℝ≥0∞)
  let c := compactCoordHomeomorph (F := F) (ζ := ζ) (hζ := hζ)
  have hbridge : Measure.map c.symm
      (KPArch.hyperbolicVolume (KPCuspLogShape.dimension F))
      = HyperbolicChart.measure (KPContCotangentActualOverlap.d F) :=
    map_labeledAInv_hyperbolicVolume
  have he : c.symm ⁻¹' omega a = a.domain := by
    ext x
    change c (c.symm x) ∈ a.domain ↔ x ∈ a.domain
    rw [c.apply_symm_apply]
  change Measure.map (c.symm ∘
      (Subtype.val : a.domain → KPCuspGenuineMonodromy.SymmetricSpace F))
      a.liftedMeasure
    = c₀ • (HyperbolicChart.measure (KPContCotangentActualOverlap.d F)).restrict (omega a)
  rw [show a.liftedMeasure = c₀ •
      Measure.comap (Subtype.val : a.domain → KPCuspGenuineMonodromy.SymmetricSpace F)
        ((KPArch.hyperbolicVolume (KPCuspLogShape.dimension F)).restrict a.domain) from rfl]
  rw [Measure.map_smul c₀ ((c.symm.measurable.comp measurable_subtype_coe).aemeasurable)]
  congr 1
  change Measure.map (c.symm ∘
      (Subtype.val : a.domain → KPCuspGenuineMonodromy.SymmetricSpace F))
      (Measure.comap (Subtype.val : a.domain → KPCuspGenuineMonodromy.SymmetricSpace F)
        ((KPArch.hyperbolicVolume (KPCuspLogShape.dimension F)).restrict a.domain))
    = (HyperbolicChart.measure (KPContCotangentActualOverlap.d F)).restrict (omega a)
  rw [← Measure.map_map (f := (Subtype.val : a.domain → KPCuspGenuineMonodromy.SymmetricSpace F))
    (g := c.symm) c.symm.measurable measurable_subtype_coe]
  rw [map_comap_subtype_coe a.domain_open.measurableSet]
  rw [Measure.restrict_restrict a.domain_open.measurableSet, Set.inter_self]
  rw [← hbridge]
  rw [c.symm.measurableEmbedding.restrict_map]
  rw [he]

theorem compact_interior_green_lift
    (a : ShrunkChart F ζ hζ U R P H)
    (s : ScalarFields F ζ hζ U R P H) (hs : SmoothOnLift a (s a))
    (g : localScalarTests a)
    (hgcompact : HasCompactSupport (liftExtension a g.val))
    (hginterior : tsupport (liftExtension a g.val) ⊆ omega a) :
    (∫ y, liftExtension a (s a) (coordinates a y).val *
        star (HyperbolicChart.laplacian (d F) (liftExtension a g.val)
          (coordinates a y).val) ∂a.liftedMeasure) =
      ∫ y, HyperbolicChart.laplacian (d F) (liftExtension a (s a))
          (coordinates a y).val *
        star (liftExtension a g.val (coordinates a y).val) ∂a.liftedMeasure := by
  have hd : 1 ≤ d F := by
    obtain ⟨h1, h2⟩ := (KPArch.complex_places_of_primitive_twelfth_root F ζ hζ).2
    change 1 ≤ Module.finrank ℚ F / 2
    omega
  let f := liftExtension a (s a)
  let v := liftExtension a g.val
  have hf : ContDiffOn ℝ ∞ f (omega a) := by
    obtain ⟨f₀, hf₀, he⟩ := hs
    apply hf₀.congr
    intro x hx
    change liftExtension a (s a) x = f₀ x
    simp only [liftExtension, dite_eq_left hx]
    exact (he ⟨x, hx⟩).symm
  have hv : HyperbolicChart.IsTestFunction (d F) (omega a) v :=
    ⟨interior_liftExtension_contDiff a g.val g.property.1 hginterior, hgcompact, hginterior⟩
  have hgreen := local_green (d F) hd (omega a) (isOpen_omega_actual a) f v hf hv
  have hem : MeasurableEmbedding (fun y : a.domain => (coordinates a y).val) := by
    refine (compactCoordHomeomorph (F := F) (ζ := ζ) (hζ := hζ)).symm.measurableEmbedding.comp ?_
    exact MeasurableEmbedding.subtype_coe a.domain_open.measurableSet
  change (∫ y, f (coordinates a y).val *
      star (HyperbolicChart.laplacian (d F) v (coordinates a y).val) ∂a.liftedMeasure) =
    ∫ y, HyperbolicChart.laplacian (d F) f (coordinates a y).val *
      star (v (coordinates a y).val) ∂a.liftedMeasure
  rw [← hem.integral_map (fun p => f p * star (HyperbolicChart.laplacian (d F) v p)),
    ← hem.integral_map (fun p => HyperbolicChart.laplacian (d F) f p * star (v p)),
    map_compact_coordinates, integral_smul_measure, integral_smul_measure, hgreen]

end DedekindZetaZeroFree.KPContActualGlobalGreen

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.EquivariantSections.WeightedL2.SmoothDensity
section






open MeasureTheory
open scoped ContDiff

namespace DedekindZetaZeroFree
namespace KPChartL2

noncomputable def weightedMeasure (n : ℕ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (w : EuclideanSpace ℝ (Fin n) → ℝ) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  (volume.restrict Ω).withDensity (fun x => ENNReal.ofReal (w x))

def equivariantL2 (n r : ℕ) (Γ : Type*)
    (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (act : Γ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (R : Γ → EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℂ (Fin r) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin r))) :
    Set (Lp (EuclideanSpace ℂ (Fin r)) 2 μ) :=
  {f | ∀ γ : Γ, ∀ᵐ x ∂μ, f (act γ x) = R γ x (f x)}

noncomputable def average (n r : ℕ) (Γ : Type*) [Group Γ] [Fintype Γ]
    (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (act : Γ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (R : Γ → EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℂ (Fin r) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin r)))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℂ (Fin r)) :
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℂ (Fin r) :=
  Ω.indicator (fun x => (Fintype.card Γ : ℂ)⁻¹ •
    ∑ γ : Γ, (R γ x).symm (h (act γ x)))

structure Data (n r : ℕ) (Γ : Type*) [Group Γ] where
  chart : Set (EuclideanSpace ℝ (Fin n))
  open_chart : IsOpen chart
  weight : EuclideanSpace ℝ (Fin n) → ℝ
  smooth_weight : ContDiffOn ℝ ∞ weight chart
  positive_weight : ∀ x ∈ chart, 0 < weight x
  locally_integrable_weight : LocallyIntegrableOn weight chart volume
  act : Γ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)
  act_mem : ∀ γ x, x ∈ chart → act γ x ∈ chart
  act_one : ∀ x ∈ chart, act 1 x = x
  act_mul : ∀ γ δ x, x ∈ chart → act (γ * δ) x = act γ (act δ x)
  smooth_action : ∀ γ, ContDiffOn ℝ ∞ (act γ) chart
  invariant_measure : ∀ γ, MeasurePreserving (act γ)
    (weightedMeasure n chart weight) (weightedMeasure n chart weight)
  cocycle : Γ → EuclideanSpace ℝ (Fin n) →
    (EuclideanSpace ℂ (Fin r) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin r))
  cocycle_one : ∀ x ∈ chart, cocycle 1 x = LinearIsometryEquiv.refl ℂ _
  cocycle_mul : ∀ γ δ x, x ∈ chart → ∀ v,
    cocycle (γ * δ) x v = cocycle γ (act δ x) (cocycle δ x v)
  smooth_cocycle : ∀ γ, ContDiffOn ℝ ∞
    (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℂ (Fin r) =>
      cocycle γ p.1 p.2) (chart ×ˢ Set.univ)

private theorem inverse_action (n r : ℕ) (Γ : Type*) [Group Γ]
    (D : Data n r Γ) (γ : Γ) (x : EuclideanSpace ℝ (Fin n))
    (hx : x ∈ D.chart) : D.act γ⁻¹ (D.act γ x) = x := by
  rw [← D.act_mul γ⁻¹ γ x hx, inv_mul_cancel, D.act_one x hx]

private theorem inverse_cocycle (n r : ℕ) (Γ : Type*) [Group Γ]
    (D : Data n r Γ) (γ : Γ) (x : EuclideanSpace ℝ (Fin n))
    (hx : x ∈ D.chart) (v : EuclideanSpace ℂ (Fin r)) :
    (D.cocycle γ x).symm v = D.cocycle γ⁻¹ (D.act γ x) v := by
  have hc := D.cocycle_mul γ⁻¹ γ x hx ((D.cocycle γ x).symm v)
  simpa [D.cocycle_one x hx] using hc

private theorem shifted_inverse_cocycle (n r : ℕ) (Γ : Type*) [Group Γ]
    (D : Data n r Γ) (γ δ : Γ) (x : EuclideanSpace ℝ (Fin n))
    (hx : x ∈ D.chart) (v : EuclideanSpace ℂ (Fin r)) :
    (D.cocycle γ (D.act δ x)).symm v =
      D.cocycle δ x ((D.cocycle (γ * δ) x).symm v) := by
  apply (D.cocycle γ (D.act δ x)).injective
  rw [LinearIsometryEquiv.apply_symm_apply,
    ← D.cocycle_mul γ δ x hx, LinearIsometryEquiv.apply_symm_apply]

private theorem average_equivariant (n r : ℕ) (Γ : Type*) [Group Γ] [Fintype Γ]
    (D : Data n r Γ) (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℂ (Fin r))
    (δ : Γ) (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ D.chart) :
    average n r Γ D.chart D.act D.cocycle h (D.act δ x) =
      D.cocycle δ x (average n r Γ D.chart D.act D.cocycle h x) := by
  classical
  simp only [average, Set.indicator_of_mem hx,
    Set.indicator_of_mem (D.act_mem δ x hx), LinearIsometryEquiv.map_smul]
  congr 1
  rw [map_sum]
  apply Fintype.sum_equiv (Equiv.mulRight δ)
  intro γ
  rw [shifted_inverse_cocycle n r Γ D γ δ x hx, ← D.act_mul γ δ x hx]
  rfl

 theorem ae_chart (n r : ℕ) (Γ : Type*) [Group Γ] (D : Data n r Γ) :
    ∀ᵐ x ∂weightedMeasure n D.chart D.weight, x ∈ D.chart :=
  (ae_restrict_mem D.open_chart.measurableSet).filter_mono
    (withDensity_absolutelyContinuous _ _).ae_le

 noncomputable def term (n r : ℕ) (Γ : Type*) [Group Γ] (D : Data n r Γ) (γ : Γ)
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℂ (Fin r)) :=
  D.chart.indicator (fun x => (D.cocycle γ x).symm (h (D.act γ x)))

 theorem term_memLp (n r : ℕ) (Γ : Type*) [Group Γ] (D : Data n r Γ)
    (γ : Γ) (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℂ (Fin r))
    (hh : MemLp h 2 (weightedMeasure n D.chart D.weight)) :
    MemLp (term n r Γ D γ h) 2 (weightedMeasure n D.chart D.weight) := by
  classical
  let B := (D.chart ×ˢ Set.univ).indicator
    (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℂ (Fin r) =>
      D.cocycle γ⁻¹ (D.act γ p.1) p.2)
  have hB : Measurable B := by
    dsimp only [B]
    rw [← Set.piecewise_eq_indicator]
    apply ContinuousOn.measurable_piecewise ?_ continuousOn_const
      (D.open_chart.measurableSet.prod MeasurableSet.univ)
    exact ((D.smooth_cocycle γ⁻¹).comp
      (((D.smooth_action γ).comp contDiffOn_fst
        (fun p (hp : p ∈ D.chart ×ˢ (Set.univ : Set (EuclideanSpace ℂ (Fin r)))) => hp.1)).prodMk
        contDiffOn_snd) (fun p (hp : p ∈ D.chart ×ˢ (Set.univ : Set (EuclideanSpace ℂ (Fin r)))) =>
          ⟨D.act_mem γ p.1 hp.1, Set.mem_univ _⟩)).continuousOn
  have hcomp := hh.comp_measurePreserving (D.invariant_measure γ)
  have ht : AEStronglyMeasurable (term n r Γ D γ h)
      (weightedMeasure n D.chart D.weight) := by
    have hm := (hB.comp_aemeasurable
      (aestronglyMeasurable_id.prodMk hcomp.aestronglyMeasurable).aemeasurable).aestronglyMeasurable
    apply hm.congr
    filter_upwards [ae_chart n r Γ D] with x hx
    simp only [term, B, Function.comp_apply, id_eq, Set.indicator_of_mem hx,
      Set.indicator_of_mem (show (x, h (D.act γ x)) ∈ D.chart ×ˢ Set.univ from ⟨hx, Set.mem_univ _⟩)]
    exact (inverse_cocycle n r Γ D γ x hx _).symm
  apply hcomp.of_le ht
  filter_upwards [ae_chart n r Γ D] with x hx
  simp [term, Set.indicator_of_mem hx]

 noncomputable def termLp (n r : ℕ) (Γ : Type*) [Group Γ]
    (D : Data n r Γ) (γ : Γ)
    (f : Lp (EuclideanSpace ℂ (Fin r)) 2 (weightedMeasure n D.chart D.weight)) :=
  (term_memLp n r Γ D γ f (Lp.memLp f)).toLp (term n r Γ D γ f)

 theorem termLp_norm (n r : ℕ) (Γ : Type*) [Group Γ]
    (D : Data n r Γ) (γ : Γ)
    (f : Lp (EuclideanSpace ℂ (Fin r)) 2 (weightedMeasure n D.chart D.weight)) :
    ‖termLp n r Γ D γ f‖ = ‖f‖ := by
  rw [termLp, Lp.norm_toLp, Lp.norm_def]
  congr 1
  calc
    eLpNorm (term n r Γ D γ f) 2 (weightedMeasure n D.chart D.weight) =
        eLpNorm (f ∘ D.act γ) 2 (weightedMeasure n D.chart D.weight) := by
      apply eLpNorm_congr_norm_ae (term_memLp n r Γ D γ f (Lp.memLp f)).aestronglyMeasurable
        ((Lp.memLp f).comp_measurePreserving (D.invariant_measure γ)).aestronglyMeasurable
      filter_upwards [ae_chart n r Γ D] with x hx
      simp [term, Set.indicator_of_mem hx]
    _ = _ := eLpNorm_comp_measurePreserving (Lp.memLp f).aestronglyMeasurable
      (D.invariant_measure γ)

 theorem termLp_coe (n r : ℕ) (Γ : Type*) [Group Γ]
    (D : Data n r Γ) (γ : Γ)
    (f : Lp (EuclideanSpace ℂ (Fin r)) 2 (weightedMeasure n D.chart D.weight)) :
    termLp n r Γ D γ f =ᵐ[weightedMeasure n D.chart D.weight]
      term n r Γ D γ f := MemLp.coeFn_toLp _

 noncomputable def termCLM (n r : ℕ) (Γ : Type*) [Group Γ]
    (D : Data n r Γ) (γ : Γ) :
    Lp (EuclideanSpace ℂ (Fin r)) 2 (weightedMeasure n D.chart D.weight) →L[ℂ]
      Lp (EuclideanSpace ℂ (Fin r)) 2 (weightedMeasure n D.chart D.weight) :=
  LinearMap.mkContinuous
    { toFun := termLp n r Γ D γ
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [termLp_coe n r Γ D γ (f + g),
          Lp.coeFn_add (termLp n r Γ D γ f) (termLp n r Γ D γ g),
          termLp_coe n r Γ D γ f, termLp_coe n r Γ D γ g,
          (D.invariant_measure γ).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_add f g),
          ae_chart n r Γ D] with x ha hb hc hd he hx
        rw [ha, hb, Pi.add_apply, hc, hd]
        simp only [term, Set.indicator_of_mem hx]
        simp only [Function.comp_apply, Pi.add_apply] at he
        rw [he, map_add]
      map_smul' := by
        intro c f
        apply Lp.ext
        filter_upwards [termLp_coe n r Γ D γ (c • f),
          Lp.coeFn_smul c (termLp n r Γ D γ f), termLp_coe n r Γ D γ f,
          (D.invariant_measure γ).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul c f),
          ae_chart n r Γ D] with x ha hb hc hd hx
        simp only [RingHom.id_apply]
        rw [ha, hb, Pi.smul_apply, hc]
        simp only [term, Set.indicator_of_mem hx]
        simp only [Function.comp_apply, Pi.smul_apply] at hd
        rw [hd, LinearIsometryEquiv.map_smul] }
    1 (fun f => by simp [termLp_norm])

 noncomputable def averageCLM (n r : ℕ) (Γ : Type*) [Group Γ] [Fintype Γ]
    (D : Data n r Γ) :
    Lp (EuclideanSpace ℂ (Fin r)) 2 (weightedMeasure n D.chart D.weight) →L[ℂ]
      Lp (EuclideanSpace ℂ (Fin r)) 2 (weightedMeasure n D.chart D.weight) :=
  (Fintype.card Γ : ℂ)⁻¹ • ∑ γ : Γ, termCLM n r Γ D γ

private theorem averageCLM_coe (n r : ℕ) (Γ : Type*) [Group Γ] [Fintype Γ]
    (D : Data n r Γ)
    (f : Lp (EuclideanSpace ℂ (Fin r)) 2 (weightedMeasure n D.chart D.weight)) :
    averageCLM n r Γ D f =ᵐ[weightedMeasure n D.chart D.weight]
      average n r Γ D.chart D.act D.cocycle f := by
  classical
  simp only [averageCLM, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply]
  have ht : ∀ᵐ x ∂weightedMeasure n D.chart D.weight,
      ∀ γ : Γ, termCLM n r Γ D γ f x = term n r Γ D γ f x := by
    rw [Filter.eventually_all]
    exact fun γ => termLp_coe n r Γ D γ f
  filter_upwards [Lp.coeFn_smul (Fintype.card Γ : ℂ)⁻¹
    (∑ γ : Γ, termCLM n r Γ D γ f), Lp.coeFn_finsetSum Finset.univ
    (fun γ => termCLM n r Γ D γ f), ht, ae_chart n r Γ D] with x ha hb hc hx
  simp only [ha, Pi.smul_apply, hb, Finset.sum_apply, hc, term, average,
    Set.indicator_of_mem hx]

private theorem averageCLM_norm (n r : ℕ) (Γ : Type*) [Group Γ] [Fintype Γ]
    (D : Data n r Γ)
    (f : Lp (EuclideanSpace ℂ (Fin r)) 2 (weightedMeasure n D.chart D.weight)) :
    ‖averageCLM n r Γ D f‖ ≤ ‖f‖ := by
  classical
  simp only [averageCLM, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
    norm_smul, norm_inv, Complex.norm_natCast]
  calc
    (↑(Fintype.card Γ) : ℝ)⁻¹ * ‖∑ γ : Γ, termCLM n r Γ D γ f‖ ≤
        (↑(Fintype.card Γ) : ℝ)⁻¹ * ∑ γ : Γ, ‖termCLM n r Γ D γ f‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ = ‖f‖ := by
      change (↑(Fintype.card Γ) : ℝ)⁻¹ * ∑ γ : Γ, ‖termLp n r Γ D γ f‖ = ‖f‖
      simp only [termLp_norm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]

private theorem averageCLM_mem (n r : ℕ) (Γ : Type*) [Group Γ] [Fintype Γ]
    (D : Data n r Γ)
    (f : Lp (EuclideanSpace ℂ (Fin r)) 2 (weightedMeasure n D.chart D.weight)) :
    averageCLM n r Γ D f ∈ equivariantL2 n r Γ
      (weightedMeasure n D.chart D.weight) D.act D.cocycle := by
  intro γ
  filter_upwards [averageCLM_coe n r Γ D f,
    (D.invariant_measure γ).quasiMeasurePreserving.ae_eq_comp (averageCLM_coe n r Γ D f),
    ae_chart n r Γ D] with x ha hb hx
  simp only [Function.comp_apply] at hb
  rw [ha, hb]
  exact average_equivariant n r Γ D f γ x hx

private theorem averageCLM_fixed (n r : ℕ) (Γ : Type*) [Group Γ] [Fintype Γ]
    (D : Data n r Γ)
    (f : Lp (EuclideanSpace ℂ (Fin r)) 2 (weightedMeasure n D.chart D.weight))
    (hf : f ∈ equivariantL2 n r Γ (weightedMeasure n D.chart D.weight) D.act D.cocycle) :
    averageCLM n r Γ D f = f := by
  classical
  have he : ∀ᵐ x ∂weightedMeasure n D.chart D.weight,
      ∀ γ : Γ, f (D.act γ x) = D.cocycle γ x (f x) := by
    rw [Filter.eventually_all]
    exact hf
  apply Lp.ext
  filter_upwards [averageCLM_coe n r Γ D f, he, ae_chart n r Γ D] with x ha hb hx
  rw [ha]
  simp only [average, Set.indicator_of_mem hx, hb,
    LinearIsometryEquiv.symm_apply_apply, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  simp [Fintype.card_ne_zero]

private theorem interior_finite (n r : ℕ) (Γ : Type*) [Group Γ] (D : Data n r Γ)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hKD : K ⊆ D.chart) :
    weightedMeasure n D.chart D.weight K < ⊤ := by
  rw [weightedMeasure, withDensity_apply _ hK.measurableSet,
    Measure.restrict_restrict hK.measurableSet, Set.inter_eq_left.mpr hKD]
  have hi := (D.locally_integrable_weight.mono_set hKD).integrableOn_isCompact hK
  apply lt_of_le_of_lt _ hi.hasFiniteIntegral
  apply lintegral_mono
  intro x
  dsimp only
  rw [Real.enorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (le_abs_self _)

private theorem continuous_interior_approx (n r : ℕ) (Γ : Type*) [Group Γ]
    (D : Data n r Γ)
    (f : Lp (EuclideanSpace ℂ (Fin r)) 2 (weightedMeasure n D.chart D.weight))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℂ (Fin r),
      Continuous h ∧ HasCompactSupport h ∧ tsupport h ⊆ D.chart ∧
      MemLp h 2 (weightedMeasure n D.chart D.weight) ∧
      eLpNorm (fun x => f x - h x) 2 (weightedMeasure n D.chart D.weight) ≤ ENNReal.ofReal ε := by
  let μ := weightedMeasure n D.chart D.weight
  let ν := μ.comap (Subtype.val : D.chart → EuclideanSpace ℝ (Fin n))
  letI : LocallyCompactSpace D.chart := D.open_chart.locallyCompactSpace
  have hme := MeasurableEmbedding.subtype_coe D.open_chart.measurableSet
  letI : IsFiniteMeasureOnCompacts ν := ⟨fun K hK => by
    rw [hme.comap_apply]
    exact interior_finite n r Γ D (hK.image continuous_subtype_val)
      (Subtype.coe_image_subset _ _)⟩
  haveI : ν.Regular := inferInstance
  have hmap : Measure.map (Subtype.val : D.chart → EuclideanSpace ℝ (Fin n)) ν = μ := by
    rw [hme.map_comap, Subtype.range_coe]
    exact Measure.restrict_eq_self_of_ae_mem
      ((ae_restrict_mem D.open_chart.measurableSet).filter_mono
        (withDensity_absolutelyContinuous _ _).ae_le)
  have hfsub : MemLp (fun x : D.chart => f x.1) 2 ν := by
    have hh := (Lp.memLp f : MemLp (f : EuclideanSpace ℝ (Fin n) → _) 2 μ)
    change MemLp (f : EuclideanSpace ℝ (Fin n) → _) 2 μ at hh
    rw [← hmap] at hh
    exact (hme.memLp_map_measure_iff).mp hh
  obtain ⟨c, hccomp, hcerror, hccont, hcmem⟩ :=
    hfsub.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num)
      (show (ENNReal.ofReal ε) ≠ 0 by positivity)
  let h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℂ (Fin r) :=
    Function.extend Subtype.val c 0
  have hext (x : D.chart) : h x.1 = c x := Subtype.val_injective.extend_apply c 0 x
  have hcont : Continuous h := hccomp.continuous_extend_zero D.open_chart hccont
  have hsupp : HasCompactSupport h := hccomp.extend_zero continuous_subtype_val
  have hts : tsupport h ⊆ D.chart :=
    (hccomp.tsupport_extend_zero_subset continuous_subtype_val).trans
      (Subtype.coe_image_subset _ _)
  have hmem : MemLp h 2 μ := by
    rw [← hmap]
    apply hme.memLp_map_measure_iff.mpr
    exact hcmem.ae_eq (Filter.Eventually.of_forall fun x => (hext x).symm)
  refine ⟨h, hcont, hsupp, hts, hmem, ?_⟩
  change eLpNorm (fun x => f x - h x) 2 μ ≤ ENNReal.ofReal ε
  have hm : AEStronglyMeasurable (fun x => f x - h x) μ :=
    ((Lp.memLp f).sub hmem).aestronglyMeasurable
  rw [← hmap] at hm ⊢
  rw [eLpNorm_map_measure hm hme.measurable.aemeasurable]
  convert hcerror using 1
  congr 1
  funext x
  exact congrArg (fun v => f x.1 - v) (hext x)

private theorem smooth_interior_approx (n r : ℕ) (Γ : Type*) [Group Γ]
    (D : Data n r Γ)
    (f : Lp (EuclideanSpace ℂ (Fin r)) 2 (weightedMeasure n D.chart D.weight))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℂ (Fin r))
      (hg : MemLp g 2 (weightedMeasure n D.chart D.weight)),
      ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ D.chart ∧
      ‖f - hg.toLp g‖ < ε := by
  obtain ⟨h, hcont, hcomp, hts, hmem, herr⟩ :=
    continuous_interior_approx n r Γ D f (ε / 2) (by positivity)
  let μ := weightedMeasure n D.chart D.weight
  have hfin : μ (tsupport h) < ⊤ := interior_finite n r Γ D hcomp hts
  obtain ⟨N, hN, hb⟩ := ENNReal.exists_nat_pos_inv_mul_lt
    (ENNReal.rpow_ne_top_of_nonneg (show 0 ≤ (1 : ℝ) / (2 : ENNReal).toReal by positivity) hfin.ne)
    (show ENNReal.ofReal (ε / 2) ≠ 0 by positivity)
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  obtain ⟨g, hgd, hgapprox, hgsupp⟩ := hcont.exists_contDiff_approx ⊤
    (ε := fun _ => (N : ℝ)⁻¹) continuous_const (fun _ => by positivity)
  have hgcomp := hcomp.mono hgsupp
  have hgts : tsupport g ⊆ D.chart := (closure_mono hgsupp).trans hts
  have hgm : MemLp g 2 μ := by
    letI : IsFiniteMeasure (μ.restrict (tsupport h)) := isFiniteMeasure_restrict.mpr hfin.ne
    have hr : MemLp g 2 (μ.restrict (tsupport h)) := by
      have hfincomp : IsFiniteMeasureOnCompacts (μ.restrict (tsupport h)) := inferInstance
      exact hgd.continuous.memLp_of_hasCompactSupport hgcomp
    have heq : (tsupport h).indicator g = g := Set.indicator_eq_self.mpr
      (hgsupp.trans (subset_tsupport h))
    rw [← heq]
    exact memLp_indicator_iff_restrict isClosed_closure.measurableSet.nullMeasurableSet |>.mpr hr
  have herrg : eLpNorm (h - g) 2 μ < ENNReal.ofReal (ε / 2) := by
    apply lt_of_le_of_lt (eLpNorm_sub_le_of_dist_bdd μ (by norm_num)
      isClosed_closure.measurableSet.nullMeasurableSet
      (show 0 ≤ (N : ℝ)⁻¹ by positivity)
      (hmem.sub hgm).aestronglyMeasurable (fun x => by
        simpa only [dist_comm] using (hgapprox x).le)
      (subset_tsupport h) (hgsupp.trans (subset_tsupport h)))
    convert hb using 1
    rw [ENNReal.ofReal_inv_of_pos hNr, ENNReal.ofReal_natCast]
    rfl
  have herrall : eLpNorm (fun x => f x - g x) 2 μ < ENNReal.ofReal ε := by
    have heq : (fun x => f x - g x) = (fun x => f x - h x) + (h - g) := by
      funext x
      simp
    rw [heq]
    calc
      eLpNorm ((fun x => f x - h x) + (h - g)) 2 μ ≤
          eLpNorm (fun x => f x - h x) 2 μ + eLpNorm (h - g) 2 μ :=
        eLpNorm_add_le (by norm_num)
      _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
        ENNReal.add_lt_add_of_le_of_lt ((Lp.memLp f).sub hmem).eLpNorm_ne_top herr herrg
      _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  refine ⟨g, hgm, hgd, hgcomp, hgts, ?_⟩
  rw [← dist_eq_norm, Lp.dist_def]
  change (eLpNorm ((f : EuclideanSpace ℝ (Fin n) → _) -
    (hgm.toLp g : EuclideanSpace ℝ (Fin n) → _)) 2 μ).toReal < ε
  have heq : eLpNorm ((f : EuclideanSpace ℝ (Fin n) → _) -
      (hgm.toLp g : EuclideanSpace ℝ (Fin n) → _)) 2 μ =
      eLpNorm (fun x => f x - g x) 2 μ := by
    apply eLpNorm_congr_ae
    filter_upwards [hgm.coeFn_toLp] with x hx
    simp [hx]
  rw [heq]
  exact (ENNReal.toReal_lt_toReal (by finiteness) (by simp)).mpr herrall |>
    (fun h => by simpa [ENNReal.toReal_ofReal hε.le] using h)

private theorem average_congr_ae (n r : ℕ) (Γ : Type*) [Group Γ] [Fintype Γ]
    (D : Data n r Γ) (a b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℂ (Fin r))
    (hab : a =ᵐ[weightedMeasure n D.chart D.weight] b) :
    average n r Γ D.chart D.act D.cocycle a =ᵐ[weightedMeasure n D.chart D.weight]
      average n r Γ D.chart D.act D.cocycle b := by
  classical
  have ht : ∀ᵐ x ∂weightedMeasure n D.chart D.weight,
      ∀ γ : Γ, a (D.act γ x) = b (D.act γ x) := by
    rw [Filter.eventually_all]
    exact fun γ => (D.invariant_measure γ).quasiMeasurePreserving.ae_eq_comp hab
  filter_upwards [ht] with x hx
  simp only [average]
  by_cases hxc : x ∈ D.chart
  · simp only [Set.indicator_of_mem hxc, hx]
  · simp [Set.indicator_of_notMem hxc]

end KPChartL2

theorem kp_cont_chart_equivariant_l2_projection
    (n r : ℕ) (hn : 1 ≤ n) (hr : 1 ≤ r)
    (Γ : Type*) [Group Γ] [Fintype Γ] (D : KPChartL2.Data n r Γ) :
    IsClosed (KPChartL2.equivariantL2 n r Γ
      (KPChartL2.weightedMeasure n D.chart D.weight) D.act D.cocycle) ∧
    ∃ P : Lp (EuclideanSpace ℂ (Fin r)) 2
        (KPChartL2.weightedMeasure n D.chart D.weight) →L[ℂ]
        Lp (EuclideanSpace ℂ (Fin r)) 2
        (KPChartL2.weightedMeasure n D.chart D.weight),
      (∀ f, ‖P f‖ ≤ ‖f‖) ∧ (∀ f, P (P f) = P f) ∧
      Set.range P = KPChartL2.equivariantL2 n r Γ
        (KPChartL2.weightedMeasure n D.chart D.weight) D.act D.cocycle ∧
      (∀ f, ∀ᵐ x ∂(KPChartL2.weightedMeasure n D.chart D.weight),
        (P f) x = KPChartL2.average n r Γ D.chart D.act D.cocycle f x) := by
  let P := KPChartL2.averageCLM n r Γ D
  have hmem := KPChartL2.averageCLM_mem n r Γ D
  have hfix := KPChartL2.averageCLM_fixed n r Γ D
  have hset : KPChartL2.equivariantL2 n r Γ
      (KPChartL2.weightedMeasure n D.chart D.weight) D.act D.cocycle =
      {f | P f = f} := by
    ext f
    exact ⟨hfix f, fun hf => hf ▸ hmem f⟩
  refine ⟨?_, P, KPChartL2.averageCLM_norm n r Γ D,
    fun f => hfix (P f) (hmem f), ?_, KPChartL2.averageCLM_coe n r Γ D⟩
  · rw [hset]
    exact isClosed_eq P.continuous continuous_id
  · ext f
    constructor
    · rintro ⟨g, rfl⟩
      exact hmem g
    · intro hf
      exact ⟨f, hfix f hf⟩

theorem kp_cont_chart_equivariant_average_smooth
    (n r : ℕ) (hn : 1 ≤ n) (hr : 1 ≤ r)
    (Γ : Type*) [Group Γ] [Fintype Γ] (D : KPChartL2.Data n r Γ)
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℂ (Fin r))
    (hsmooth : ContDiffOn ℝ ∞ h D.chart)
    (hcompact : HasCompactSupport h) (hsupport : tsupport h ⊆ D.chart) :
    let g := KPChartL2.average n r Γ D.chart D.act D.cocycle h
    ContDiffOn ℝ ∞ g D.chart ∧ HasCompactSupport g ∧ tsupport g ⊆ D.chart ∧
      (∀ γ x, x ∈ D.chart → g (D.act γ x) = D.cocycle γ x (g x)) := by
  classical
  dsimp only
  let K : Set (EuclideanSpace ℝ (Fin n)) :=
    ⋃ γ : Γ, D.act γ⁻¹ '' tsupport h
  have hKcompact : IsCompact K := isCompact_iUnion fun γ =>
    hcompact.image_of_continuousOn ((D.smooth_action γ⁻¹).continuousOn.mono hsupport)
  have hKchart : K ⊆ D.chart := by
    intro x hx
    obtain ⟨γ, y, hy, rfl⟩ := Set.mem_iUnion.mp hx
    exact D.act_mem γ⁻¹ y (hsupport hy)
  have hzero : ∀ x ∉ K,
      KPChartL2.average n r Γ D.chart D.act D.cocycle h x = 0 := by
    intro x hx
    by_cases hxc : x ∈ D.chart
    · simp only [KPChartL2.average, Set.indicator_of_mem hxc]
      have hz : ∀ γ : Γ, h (D.act γ x) = 0 := by
        intro γ
        by_contra hnz
        apply hx
        apply Set.mem_iUnion.mpr
        exact ⟨γ, D.act γ x, subset_closure hnz,
          KPChartL2.inverse_action n r Γ D γ x hxc⟩
      simp [hz]
    · simp [KPChartL2.average, Set.indicator_of_notMem hxc]
  have hts : tsupport (KPChartL2.average n r Γ D.chart D.act D.cocycle h) ⊆ K := by
    apply closure_minimal _ hKcompact.isClosed
    intro x hx
    by_contra hxK
    exact hx (hzero x hxK)
  refine ⟨?_, hKcompact.of_isClosed_subset isClosed_closure hts,
    hts.trans hKchart, KPChartL2.average_equivariant n r Γ D h⟩
  have hterm : ∀ γ : Γ, ContDiffOn ℝ ∞
      (fun x => (D.cocycle γ x).symm (h (D.act γ x))) D.chart := by
    intro γ
    have hp := (D.smooth_action γ).prodMk
      (hsmooth.comp (D.smooth_action γ) (D.act_mem γ))
    have hc := (D.smooth_cocycle γ⁻¹).comp hp (fun x hx =>
      ⟨D.act_mem γ x hx, Set.mem_univ _⟩)
    exact hc.congr (fun x hx => KPChartL2.inverse_cocycle n r Γ D γ x hx _)
  have hs := (ContDiffOn.sum (fun γ (_ : γ ∈ Finset.univ) => hterm γ)).const_smul
    (Fintype.card Γ : ℂ)⁻¹
  exact hs.congr (fun x hx => Set.indicator_of_mem hx _)

theorem kp_cont_chart_equivariant_l2_density
    (n r : ℕ) (hn : 1 ≤ n) (hr : 1 ≤ r)
    (Γ : Type*) [Group Γ] [Fintype Γ] (D : KPChartL2.Data n r Γ)
    (f : Lp (EuclideanSpace ℂ (Fin r)) 2
      (KPChartL2.weightedMeasure n D.chart D.weight))
    (hf : f ∈ KPChartL2.equivariantL2 n r Γ
      (KPChartL2.weightedMeasure n D.chart D.weight) D.act D.cocycle)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℂ (Fin r))
      (hg : MemLp g 2 (KPChartL2.weightedMeasure n D.chart D.weight)),
      ContDiffOn ℝ ∞ g D.chart ∧ HasCompactSupport g ∧ tsupport g ⊆ D.chart ∧
      (∀ γ x, x ∈ D.chart → g (D.act γ x) = D.cocycle γ x (g x)) ∧
      ‖f - hg.toLp g‖ < ε := by
  obtain ⟨h, hmem, hsmooth, hcompact, hsupport, herr⟩ :=
    KPChartL2.smooth_interior_approx n r Γ D f ε hε
  let g := KPChartL2.average n r Γ D.chart D.act D.cocycle h
  have havg := kp_cont_chart_equivariant_average_smooth n r hn hr Γ D
    h hsmooth.contDiffOn hcompact hsupport
  have hrep : KPChartL2.averageCLM n r Γ D (hmem.toLp h) =ᵐ[
      KPChartL2.weightedMeasure n D.chart D.weight] g :=
    (KPChartL2.averageCLM_coe n r Γ D (hmem.toLp h)).trans
      (KPChartL2.average_congr_ae n r Γ D _ h hmem.coeFn_toLp)
  have hg : MemLp g 2 (KPChartL2.weightedMeasure n D.chart D.weight) :=
    (Lp.memLp (KPChartL2.averageCLM n r Γ D (hmem.toLp h))).ae_eq hrep
  have heq : hg.toLp g = KPChartL2.averageCLM n r Γ D (hmem.toLp h) := by
    apply Lp.ext
    exact hg.coeFn_toLp.trans hrep.symm
  refine ⟨g, hg, havg.1, havg.2.1, havg.2.2.1, havg.2.2.2, ?_⟩
  rw [heq, ← KPChartL2.averageCLM_fixed n r Γ D f hf,
    ← map_sub]
  exact lt_of_le_of_lt (KPChartL2.averageCLM_norm n r Γ D _) herr

end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Analysis.Sobolev.WeightedCovariant.CoordinateData
section







noncomputable section

namespace DedekindZetaZeroFree.KPCompactInteriorH1

open MeasureTheory TopologicalSpace
open scoped ContDiff InnerProductSpace

abbrev E (n : ℕ) := KPContLocalNorm.Space n

abbrev V (r : ℕ) := EuclideanSpace ℂ (Fin r)

def coordinateDirection {n : ℕ} (j : Fin n) : E n :=
  EuclideanSpace.single j 1

def coordinatePartial {n : ℕ} (j : Fin n) (ψ : E n → ℂ) (x : E n) : ℂ :=
  fderiv ℝ ψ x (coordinateDirection j)

def LocallyL2 {n r : ℕ} (Ω : Opens (E n)) (f : E n → V r) : Prop :=
  AEStronglyMeasurable f (volume.restrict (Ω : Set (E n))) ∧
    ∀ L : Set (E n), IsCompact L → L ⊆ (Ω : Set (E n)) →
      MemLp f 2 (volume.restrict L)

structure WeakFirst {n r : ℕ} (Ω : Opens (E n))
    (f : E n → V r) (g : Fin n → E n → V r) : Prop where
  section_locallyL2 : LocallyL2 Ω f
  derivative_locallyL2 : ∀ j, LocallyL2 Ω (g j)
  weak_identity : ∀ (j : Fin n) (ψ : TestFunction Ω ℂ ⊤) (a : Fin r),
    (∫ x in (Ω : Set (E n)), (f x) a * coordinatePartial j (fun y => ψ y) x) =
      -(∫ x in (Ω : Set (E n)), (g j x) a * ψ x)

structure InverseMetric {n : ℕ} (Ω : Opens (E n)) where
  Q : E n → Matrix (Fin n) (Fin n) ℝ
  smooth : ∀ j k, ContDiffOn ℝ ∞ (fun x => Q x j k) (Ω : Set (E n))
  symmetric : ∀ x ∈ (Ω : Set (E n)), ∀ j k, Q x j k = Q x k j
  positive_definite : ∀ x ∈ (Ω : Set (E n)), (Q x).PosDef

structure Connection {n r : ℕ} (Ω : Opens (E n)) where
  A : Fin n → E n → (V r →L[ℂ] V r)
  smooth : ∀ j, ContDiffOn ℝ ∞ (A j) (Ω : Set (E n))

def Connection.IsUnitary {n r : ℕ} {Ω : Opens (E n)}
    (A : Connection (r := r) Ω) : Prop :=
  ∀ x ∈ (Ω : Set (E n)), ∀ j,
    ContinuousLinearMap.adjoint (A.A j x) = -A.A j x

def covariantFirst {n r : ℕ} {Ω : Opens (E n)}
    (A : Connection (r := r) Ω) (f : E n → V r)
    (g : Fin n → E n → V r) (j : Fin n) (x : E n) : V r :=
  g j x + A.A j x (f x)

def InverseMetric.quadratic {n r : ℕ} {Ω : Opens (E n)}
    (Q : InverseMetric Ω) (x : E n) (d : Fin n → V r) : ℝ :=
  ∑ j, ∑ k, Q.Q x j k * Complex.re ⟪d j, d k⟫_ℂ

def smoothCovariantDerivative {n r : ℕ} {Ω : Opens (E n)}
    (A : Connection (r := r) Ω) (u : E n → V r) (x v : E n) : V r :=
  fderiv ℝ u x v + ∑ j, (v j) • A.A j x (u x)

def FiniteH0 {n r : ℕ} (S : Set (E n)) (f : E n → V r)
    (g : Fin n → E n → V r) : Prop :=
  MemLp f 2 (volume.restrict S) ∧ ∀ j, MemLp (g j) 2 (volume.restrict S)

def l2Norm {n r : ℕ} (μ : Measure (E n)) (f : E n → V r)
    (_hf : MemLp f 2 μ) : ℝ :=
  Real.sqrt (∫ x, ‖f x‖ ^ (2 : ℕ) ∂μ)

def H0 {n r : ℕ} (S : Set (E n)) (f : E n → V r)
    (g : Fin n → E n → V r) (h : FiniteH0 S f g) : ℝ :=
  l2Norm (volume.restrict S) f h.1 +
    Real.sqrt (∑ j, (l2Norm (volume.restrict S) (g j) (h.2 j)) ^ 2)

def FiniteHw {n r : ℕ} {Ω : Opens (E n)} (S : Set (E n))
    (w : E n → ℝ) (Q : InverseMetric Ω) (A : Connection (r := r) Ω)
    (f : E n → V r) (g : Fin n → E n → V r) : Prop :=
  MemLp f 2 (KPChartL2.weightedMeasure n S w) ∧
    Integrable (fun x => w x * Q.quadratic x (fun j => covariantFirst A f g j x))
      (volume.restrict S)

def Hw {n r : ℕ} {Ω : Opens (E n)} (S : Set (E n))
    (w : E n → ℝ) (Q : InverseMetric Ω) (A : Connection (r := r) Ω)
    (f : E n → V r) (g : Fin n → E n → V r)
    (h : FiniteHw S w Q A f g) : ℝ :=
  l2Norm (KPChartL2.weightedMeasure n S w) f h.1 +
    Real.sqrt (∫ x in S,
      w x * Q.quadratic x (fun j => covariantFirst A f g j x))

def chartOpens {n r : ℕ} {Γ : Type*} [Group Γ] (D : KPChartL2.Data n r Γ) :
    Opens (E n) :=
  ⟨D.chart, D.open_chart⟩

def InverseMetric.IsInvariant {n r : ℕ} {Γ : Type*} [Group Γ]
    (D : KPChartL2.Data n r Γ) (Q : InverseMetric (chartOpens D)) : Prop :=
  ∀ (γ : Γ) (x : E n), x ∈ D.chart → ∀ T : E n →L[ℝ] V r,
    Q.quadratic x (fun j => T (fderiv ℝ (D.act γ) x (coordinateDirection j))) =
      Q.quadratic (D.act γ x) (fun j => T (coordinateDirection j))

def Connection.IsCompatible {n r : ℕ} {Γ : Type*} [Group Γ]
    (D : KPChartL2.Data n r Γ) (A : Connection (r := r) (chartOpens D)) : Prop :=
  ∀ (γ : Γ) (u : E n → V r), ContDiffOn ℝ ∞ u D.chart →
    ∀ x ∈ D.chart, ∀ v : E n,
      smoothCovariantDerivative A
        (fun y => (D.cocycle γ y).symm (u (D.act γ y))) x v =
      (D.cocycle γ x).symm
        (smoothCovariantDerivative A u (D.act γ x) (fderiv ℝ (D.act γ) x v))

end DedekindZetaZeroFree.KPCompactInteriorH1

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Cubic.OrbifoldCharts.EquivariantScalarAndCotangentData
section








noncomputable section
open scoped Classical NumberField ENNReal
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContActualSectorChartEquivariantInputs

open KPContCotangentActualOverlap KPContCotangentActualGenuineTwistIsotropy
open KPContActualCotangentCountableShrinking
open KPContActualCotangentChartRestriction
open KPContSectorSmoothFramesSupport KPContSectorLineL2Isometry

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}

def baseReindex : KPContCotangentActualOverlap.M F ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (3 * d F)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (coefficientIndex (F := F))

def scalarReindex : ℂ ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 1) where
  toFun z := WithLp.toLp 2 (fun _ => z)
  invFun z := z 0
  left_inv := by intro z; rfl
  right_inv := by
    intro z
    apply PiLp.ext
    intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  map_add' := by intros; rfl
  map_smul' := by intros; rfl
  norm_map' := by
    intro z
    change ‖WithLp.toLp 2 (Function.const (Fin 1) z)‖ = ‖z‖
    rw [PiLp.norm_toLp_const']
    simp

def toActual (x : EuclideanSpace ℝ (Fin (3 * d F))) :
    KPCuspGenuineMonodromy.SymmetricSpace F :=
  labeledA (placeEquiv F ζ hζ) ((baseReindex (F := F)).symm x)

def fromActual (y : KPCuspGenuineMonodromy.SymmetricSpace F) :
    EuclideanSpace ℝ (Fin (3 * d F)) :=
  baseReindex (labeledAInv (placeEquiv F ζ hζ) y)

private theorem continuous_labeledA_aux
    (p : Fin (d F) ≃ Fin (KPCuspLogShape.dimension F)) : Continuous (labeledA p) := by
  apply continuous_pi
  intro k
  exact (continuous_apply _).comp (CotangentLogCoframe.A (d F)).continuous

 theorem continuous_toActual_aux :
    Continuous (toActual (F := F) (ζ := ζ) (hζ := hζ)) := by
  show Continuous (fun x => labeledA (placeEquiv F ζ hζ)
    ((baseReindex (F := F)).symm x))
  exact (continuous_labeledA_aux (F := F) (placeEquiv F ζ hζ)).comp
    (baseReindex (F := F)).symm.continuous

 theorem fromActual_toActual_aux (x : EuclideanSpace ℝ (Fin (3 * d F))) :
    fromActual (ζ := ζ) (hζ := hζ) (toActual (ζ := ζ) (hζ := hζ) x) = x := by
  unfold fromActual toActual
  have h : ∀ y : KPContCotangentActualOverlap.M F, labeledAInv (placeEquiv F ζ hζ) (labeledA (placeEquiv F ζ hζ) y) = y := by
    intro y; apply PiLp.ext; intro k; simp [labeledAInv, labeledA]
  rw [h, LinearIsometryEquiv.apply_symm_apply]

 theorem toActual_fromActual_aux (y : KPCuspGenuineMonodromy.SymmetricSpace F) :
    toActual (ζ := ζ) (hζ := hζ) (fromActual (ζ := ζ) (hζ := hζ) y) = y := by
  simp only [toActual, fromActual, LinearIsometryEquiv.symm_apply_apply]
  funext k
  simp [labeledA, labeledAInv]

 theorem continuous_fromActual_aux :
    Continuous (fromActual (F := F) (ζ := ζ) (hζ := hζ)) := by
  unfold fromActual labeledAInv
  fun_prop

 def actualMeasurableEquiv : EuclideanSpace ℝ (Fin (3 * d F)) ≃ᵐ
    KPCuspGenuineMonodromy.SymmetricSpace F where
  toFun := toActual (ζ := ζ) (hζ := hζ)
  invFun := fromActual (ζ := ζ) (hζ := hζ)
  left_inv := fromActual_toActual_aux
  right_inv := toActual_fromActual_aux
  measurable_toFun := continuous_toActual_aux.measurable
  measurable_invFun := continuous_fromActual_aux.measurable

private theorem toActual_volume_aux :
    MeasurePreserving (toActual (F := F) (ζ := ζ) (hζ := hζ)) volume volume := by
  have hA : MeasurePreserving (CotangentLogCoframe.A (d F)) volume volume :=
    ⟨(CotangentLogCoframe.A (d F)).continuous.measurable,
      KPContActualGlobalGreen.map_A_volume (d F)⟩
  have hp := volume_measurePreserving_piCongrLeft
    (fun _ : Fin (KPCuspLogShape.dimension F) => ℂ × ℝ) (placeEquiv F ζ hζ)
  have h := hp.comp (hA.comp (baseReindex (F := F)).symm.measurePreserving)
  convert h using 1
  funext x k
  simp [toActual, labeledA, Equiv.piCongrLeft_apply_apply, Function.comp_def]
  rfl

variable (a : ShrunkChart F ζ hζ U R P H)

def chart : Set (EuclideanSpace ℝ (Fin (3 * d F))) :=
  (toActual (ζ := ζ) (hζ := hζ)) ⁻¹' a.domain

def normalization : ℝ :=
  ((H.disintegration U).componentWeight a.component /
    (Nat.card a.Isotropy : ℝ≥0∞)).toReal

def weight (x : EuclideanSpace ℝ (Fin (3 * d F))) : ℝ :=
  normalization a * KPArch.volumeDensity (KPCuspLogShape.dimension F) (toActual (ζ := ζ) (hζ := hζ) x)

def action (γ : Gamma a) (x : EuclideanSpace ℝ (Fin (3 * d F))) :
    EuclideanSpace ℝ (Fin (3 * d F)) :=
  baseReindex ((isotropyArrow a γ).psi ((baseReindex (F := F)).symm x))

 theorem action_one_aux (x : EuclideanSpace ℝ (Fin (3 * d F))) :
    action a 1 x = x := by
  show baseReindex ((isotropyArrow a 1).psi ((baseReindex (F := F)).symm x)) = x
  have h : (isotropyArrow a 1).psi ((baseReindex (F := F)).symm x) =
      (baseReindex (F := F)).symm x :=
    (gammaMulAction a).one_smul _
  rw [h, LinearIsometryEquiv.apply_symm_apply]

 theorem action_mul_aux (γ δ : Gamma a) (x : EuclideanSpace ℝ (Fin (3 * d F))) :
    action a (γ * δ) x = action a γ (action a δ x) := by
  show baseReindex ((isotropyArrow a (γ * δ)).psi ((baseReindex (F := F)).symm x)) =
    baseReindex ((isotropyArrow a γ).psi ((baseReindex (F := F)).symm
      (baseReindex ((isotropyArrow a δ).psi ((baseReindex (F := F)).symm x)))))
  rw [LinearIsometryEquiv.symm_apply_apply]
  congr 1
  exact (gammaMulAction a).mul_smul γ δ _

 theorem toActual_action_aux (γ : Gamma a) (x : EuclideanSpace ℝ (Fin (3 * d F))) :
    toActual (ζ := ζ) (hζ := hζ) (action a γ x) =
      ((γ.val.1).val : KPCuspArithmetic.PGL2 F) • toActual (ζ := ζ) (hζ := hζ) x := by
  have hAA : ∀ w, labeledA (placeEquiv F ζ hζ) (labeledAInv (placeEquiv F ζ hζ) w) = w := by
    intro w; funext k; simp [labeledA, labeledAInv]
  rw [show toActual (ζ := ζ) (hζ := hζ) (action a γ x) =
      labeledA (placeEquiv F ζ hζ) ((isotropyArrow a γ).psi ((baseReindex (F := F)).symm x)) from by
    simp [toActual, action, LinearIsometryEquiv.symm_apply_apply]]
  rw [show (isotropyArrow a γ).psi ((baseReindex (F := F)).symm x) =
      labeledAInv (placeEquiv F ζ hζ) (((γ.val.1).val : KPCuspArithmetic.PGL2 F) •
        labeledA (placeEquiv F ζ hζ) ((baseReindex (F := F)).symm x)) from by
    have hg : (isotropyArrow a γ).gamma = γ.val.1.val := rfl
    simp only [Arrow.psi, coordinateMap, isotropyChart, ChartKind.representative,
      inv_one, one_mul, mul_one, hg]]
  rw [hAA]
  rfl

 theorem chart_mem_isotropyChart (x : EuclideanSpace ℝ (Fin (3 * d F)))
    (hx : x ∈ chart a) : (baseReindex (F := F)).symm x ∈ (isotropyChart a).omega := by
  show labeledA (placeEquiv F ζ hζ) ((baseReindex (F := F)).symm x) ∈ a.larger.neighborhood
  have h : toActual (ζ := ζ) (hζ := hζ) x ∈ a.domain := hx
  exact a.closure_subset (subset_closure h)

 theorem smooth_weight_aux : ContDiffOn ℝ (⊤ : ℕ∞) (weight a) (chart a) := by
  have htoActual : ContDiff ℝ (⊤ : ℕ∞) (toActual (ζ := ζ) (hζ := hζ)) := by
    show ContDiff ℝ (⊤ : ℕ∞)
      (fun x => labeledA (placeEquiv F ζ hζ) ((baseReindex (F := F)).symm x))
    unfold labeledA
    fun_prop
  have hvol : ContDiff ℝ (⊤ : ℕ∞) (KPArch.volumeDensity (KPCuspLogShape.dimension F)) := by
    unfold KPArch.volumeDensity KPArch.height
    apply contDiff_prod
    intro i hi
    have h1 : ContDiff ℝ (⊤ : ℕ∞)
        (fun z : KPArch.Space (KPCuspLogShape.dimension F) => (z i).2) := by
      fun_prop
    exact (((h1.exp).inv (fun p => ne_of_gt (Real.exp_pos _))).pow 2)
  have hcomp : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => KPArch.volumeDensity (KPCuspLogShape.dimension F)
        (toActual (ζ := ζ) (hζ := hζ) x)) (chart a) :=
    (hvol.comp htoActual).contDiffOn
  exact (contDiffOn_const.mul hcomp)

private theorem normalization_pos_aux : 0 < normalization a := by
  have hP := every_shrunkChart_properties F ζ hζ U R P H a
  haveI : Nonempty a.Isotropy := ⟨⟨1, one_mem _⟩⟩
  haveI : Finite a.Isotropy := hP.finite_isotropy
  rw [normalization, ENNReal.toReal_pos_iff]
  refine ⟨ENNReal.div_pos_iff.mpr ⟨hP.normalization_positive.ne', ?_⟩,
    ENNReal.div_lt_top hP.normalization_finite.ne ?_⟩
  · exact ENNReal.natCast_ne_top _
  · simp only [ne_eq, Nat.cast_eq_zero]
    exact (Nat.card_pos (α := a.Isotropy)).ne'

 theorem positive_weight_aux : ∀ x ∈ chart a, 0 < weight a x := by
  intro x hx
  refine mul_pos (normalization_pos_aux (a := a)) ?_
  unfold KPArch.volumeDensity KPArch.height
  exact Finset.prod_pos (fun i _ => pow_pos (inv_pos.mpr (Real.exp_pos _)) 2)

 theorem locally_integrable_weight_aux :
    LocallyIntegrableOn (weight a) (chart a) volume :=
  (smooth_weight_aux (a := a)).continuousOn.locallyIntegrableOn
    (a.domain_open.measurableSet.preimage continuous_toActual_aux.measurable)

 theorem smooth_action_aux (γ : Gamma a) :
    ContDiffOn ℝ (⊤ : ℕ∞) (action a γ) (chart a) := by
  have hψ : ContDiffOn ℝ (⊤ : ℕ∞) (isotropyArrow a γ).psi (isotropyChart a).omega :=
    (smooth_metric (isotropyArrow a γ)).1
  have hsymm : ContDiffOn ℝ (⊤ : ℕ∞) (baseReindex (F := F)).symm (chart a) :=
    (baseReindex (F := F)).symm.contDiff.contDiffOn
  have hmaps : Set.MapsTo (baseReindex (F := F)).symm (chart a) (isotropyChart a).omega :=
    fun x hx => chart_mem_isotropyChart (a := a) x hx
  have hcomp1 : ContDiffOn ℝ (⊤ : ℕ∞)
      ((isotropyArrow a γ).psi ∘ (baseReindex (F := F)).symm) (chart a) :=
    hψ.comp hsymm hmaps
  have hb : ContDiffOn ℝ (⊤ : ℕ∞) (baseReindex (F := F)) Set.univ :=
    (baseReindex (F := F)).contDiff.contDiffOn
  have h := hb.comp hcomp1 (Set.mapsTo_univ _ _)
  exact h

 theorem chi_norm_aux (ε : rootsOfUnity 3 F) :
    ‖(KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ)‖ = 1 := by
  apply IsOfFinOrder.norm_eq_one
  apply isOfFinOrder_iff_pow_eq_one.mpr
  refine ⟨3, by decide, ?_⟩
  have hp : ε ^ 3 = 1 := by
    apply Subtype.ext
    exact (mem_rootsOfUnity 3 _).mp ε.property
  simpa only [map_pow, map_one, Units.val_pow_eq_pow_val, Units.val_one] using
    congrArg (fun x => (KPCuspGenuineMonodromy.chi F ζ hζ x : ℂ)) hp

def scalarPhase (ε : rootsOfUnity 3 F) : ℂ ≃ₗᵢ[ℂ] ℂ where
  toFun z := (KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ) * z
  invFun z := (KPCuspGenuineMonodromy.chi F ζ hζ ε⁻¹ : ℂ) * z
  left_inv := by
    intro z
    show (KPCuspGenuineMonodromy.chi F ζ hζ ε⁻¹ : ℂ) *
        ((KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ) * z) = z
    rw [← mul_assoc]
    have h : (KPCuspGenuineMonodromy.chi F ζ hζ ε⁻¹ : ℂ) *
        (KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ) = 1 := by
      rw [map_inv, Units.inv_mul]
    rw [h, one_mul]
  right_inv := by
    intro z
    show (KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ) *
        ((KPCuspGenuineMonodromy.chi F ζ hζ ε⁻¹ : ℂ) * z) = z
    rw [← mul_assoc]
    have h : (KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ) *
        (KPCuspGenuineMonodromy.chi F ζ hζ ε⁻¹ : ℂ) = 1 := by
      rw [map_inv, Units.mul_inv]
    rw [h, one_mul]
  map_add' := by intros; simp [mul_add]
  map_smul' := by intros; simp [mul_left_comm]
  norm_map' := by
    intro z
    show ‖(KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ) * z‖ = ‖z‖
    rw [norm_mul, chi_norm_aux (ζ := ζ) (hζ := hζ) ε, one_mul]

def scalarCocycle (γ : Gamma a) (_x : EuclideanSpace ℝ (Fin (3 * d F))) :
    EuclideanSpace ℂ (Fin 1) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 1) :=
  scalarReindex.symm.trans ((scalarPhase (ζ := ζ) (hζ := hζ) γ.val.2).trans scalarReindex)

 theorem T_one_aux (y : KPContCotangentActualOverlap.M F) (hy : y ∈ (isotropyChart a).omega) :
    T (isotropyArrow a (1 : Gamma a)) y hy = LinearIsometryEquiv.refl ℂ (E F) := by
  show T (isotropyArrow a 1) y hy = LinearIsometryEquiv.refl ℂ (E F)
  exact (stabilizerRepresentation (A := a) y hy).map_one

 theorem smooth_scalarCocycle_aux (γ : Gamma a) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : EuclideanSpace ℝ (Fin (3 * d F)) × EuclideanSpace ℂ (Fin 1) =>
        scalarCocycle a γ p.1 p.2) (chart a ×ˢ Set.univ) := by
  have h : (fun p : EuclideanSpace ℝ (Fin (3 * d F)) × EuclideanSpace ℂ (Fin 1) =>
        scalarCocycle a γ p.1 p.2)
      = (fun v : EuclideanSpace ℂ (Fin 1) => scalarCocycle a γ 0 v) ∘ Prod.snd := by
    funext p; rfl
  rw [h]
  have hL : ContDiff ℝ (⊤ : ℕ∞)
      (fun v : EuclideanSpace ℂ (Fin 1) => scalarCocycle a γ 0 v) :=
    (LinearIsometryEquiv.contDiff (scalarCocycle a γ 0)).restrict_scalars ℝ
  exact (hL.comp (contDiff_snd (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin (3 * d F)))
    (F := EuclideanSpace ℂ (Fin 1)))).contDiffOn

def cotangentCocycle (γ : Gamma a) (x : EuclideanSpace ℝ (Fin (3 * d F))) :
    EuclideanSpace ℂ (Fin (3 * d F)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (3 * d F)) :=
  if hx : (baseReindex (F := F)).symm x ∈ (isotropyChart a).omega then
    (coefficientReindex (F := F)).symm.trans
      ((T (isotropyArrow a γ) ((baseReindex (F := F)).symm x) hx).trans
        (coefficientReindex (F := F)))
  else LinearIsometryEquiv.refl ℂ _

private theorem weighted_map_aux {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} {f : A → B} (hf : MeasurePreserving f μ ν)
    (ρ : B → ENNReal) (hρ : Measurable ρ) :
    Measure.map f (μ.withDensity (ρ ∘ f)) = ν.withDensity ρ := by
  ext s hs
  rw [Measure.map_apply hf.measurable hs, withDensity_apply _ (hf.measurable hs),
    withDensity_apply _ hs]
  rw [← hf.map_eq]
  rw [← lintegral_indicator (hf.measurable hs), ← lintegral_indicator hs,
    lintegral_map (hρ.indicator hs) hf.measurable]
  congr 1

private theorem actualDensity_measurable_aux : Measurable
    (fun y : KPCuspGenuineMonodromy.SymmetricSpace F =>
      ENNReal.ofReal (KPArch.volumeDensity (KPCuspLogShape.dimension F) y)) := by
  unfold KPArch.volumeDensity KPArch.height
  fun_prop

private theorem measure_transport_aux :
    MeasurePreserving (toActual (ζ := ζ) (hζ := hζ))
      (KPChartL2.weightedMeasure (3 * d F) (chart a) (weight a))
      (ENNReal.ofReal (normalization a) •
        (KPArch.hyperbolicVolume (KPCuspLogShape.dimension F)).restrict a.domain) := by
  have hρ := actualDensity_measurable_aux (F := F)
  have hmp : MeasurePreserving (toActual (ζ := ζ) (hζ := hζ))
      (volume.withDensity (fun x => ENNReal.ofReal
        (KPArch.volumeDensity (KPCuspLogShape.dimension F) (toActual (ζ := ζ) (hζ := hζ) x))))
      (KPArch.hyperbolicVolume (KPCuspLogShape.dimension F)) := by
    refine ⟨continuous_toActual_aux.measurable, ?_⟩
    change Measure.map (toActual (ζ := ζ) (hζ := hζ))
      (volume.withDensity ((fun y : KPCuspGenuineMonodromy.SymmetricSpace F =>
        ENNReal.ofReal (KPArch.volumeDensity (KPCuspLogShape.dimension F) y)) ∘
          toActual (ζ := ζ) (hζ := hζ))) =
      volume.withDensity (fun y : KPCuspGenuineMonodromy.SymmetricSpace F =>
        ENNReal.ofReal (KPArch.volumeDensity (KPCuspLogShape.dimension F) y))
    exact weighted_map_aux (toActual_volume_aux (ζ := ζ) (hζ := hζ)) _ hρ
  have h := (hmp.restrict_preimage a.domain_open.measurableSet).smul_measure
    (ENNReal.ofReal (normalization a))
  convert h using 1
  rw [restrict_withDensity (a.domain_open.measurableSet.preimage continuous_toActual_aux.measurable)]
  unfold KPChartL2.weightedMeasure weight chart
  have he : (fun x : EuclideanSpace ℝ (Fin (3 * d F)) => ENNReal.ofReal
      (normalization a * KPArch.volumeDensity (KPCuspLogShape.dimension F)
        (toActual (ζ := ζ) (hζ := hζ) x))) =
      ENNReal.ofReal (normalization a) • (fun x => ENNReal.ofReal
        (KPArch.volumeDensity (KPCuspLogShape.dimension F) (toActual (ζ := ζ) (hζ := hζ) x))) := by
    funext x
    exact ENNReal.ofReal_mul (normalization_pos_aux (a := a)).le
  rw [he]
  exact withDensity_smul _ (hρ.comp (continuous_toActual_aux (ζ := ζ) (hζ := hζ)).measurable)

 theorem action_invariant_measure_aux (γ : Gamma a) :
    MeasurePreserving (action a γ)
      (KPChartL2.weightedMeasure (3 * d F) (chart a) (weight a))
      (KPChartL2.weightedMeasure (3 * d F) (chart a) (weight a)) := by
  have hpre : (fun y : KPCuspGenuineMonodromy.SymmetricSpace F =>
      (γ.val.1.val : KPCuspArithmetic.PGL2 F) • y) ⁻¹' a.domain = a.domain := by
    ext y
    constructor
    · intro hy
      have hi := a.invariant γ.val.1⁻¹
      have hmem := Set.mem_image_of_mem
        (fun z : KPCuspGenuineMonodromy.SymmetricSpace F =>
          ((γ.val.1⁻¹).val : KPCuspArithmetic.PGL2 F) • z)
        (show (γ.val.1.val : KPCuspArithmetic.PGL2 F) • y ∈ a.domain from hy)
      rw [hi] at hmem
      simpa using hmem
    · intro hy
      have hmem := Set.mem_image_of_mem
        (fun z : KPCuspGenuineMonodromy.SymmetricSpace F =>
          (γ.val.1.val : KPCuspArithmetic.PGL2 F) • z) hy
      rw [a.invariant γ.val.1] at hmem
      exact hmem
  have hg := (KPFiniteAdelicCuspEnds.arch_smul_measurePreserving F γ.val.1.val).restrict_preimage
    a.domain_open.measurableSet
  rw [hpre] at hg
  have hf := measure_transport_aux (a := a)
  have hi := hf.symm (actualMeasurableEquiv (ζ := ζ) (hζ := hζ))
  have h := hi.comp ((hg.smul_measure (ENNReal.ofReal (normalization a))).comp hf)
  convert h using 1
  funext x
  change action a γ x = fromActual (ζ := ζ) (hζ := hζ)
    ((γ.val.1.val : KPCuspArithmetic.PGL2 F) • toActual (ζ := ζ) (hζ := hζ) x)
  rw [← toActual_action_aux (a := a) γ x, fromActual_toActual_aux]

private theorem lifted_measure_transport_aux :
    Measure.map (fun y : a.domain => fromActual (ζ := ζ) (hζ := hζ) y.val) a.liftedMeasure =
      KPChartL2.weightedMeasure (3 * d F) (chart a) (weight a) := by
  have hP := every_shrunkChart_properties F ζ hζ U R P H a
  haveI : Nonempty a.Isotropy := ⟨⟨1, one_mem _⟩⟩
  haveI : Finite a.Isotropy := hP.finite_isotropy
  have hn : ENNReal.ofReal (normalization a) =
      (H.disintegration U).componentWeight a.component / (Nat.card a.Isotropy : ENNReal) := by
    apply ENNReal.ofReal_toReal
    exact (ENNReal.div_lt_top hP.normalization_finite.ne
      (by simp only [ne_eq, Nat.cast_eq_zero]; exact (Nat.card_pos (α := a.Isotropy)).ne')).ne
  have hm : Measure.map (Subtype.val : a.domain → KPCuspGenuineMonodromy.SymmetricSpace F)
      a.liftedMeasure = ENNReal.ofReal (normalization a) •
        (KPArch.hyperbolicVolume (KPCuspLogShape.dimension F)).restrict a.domain := by
    unfold ShrunkChart.liftedMeasure
    rw [Measure.map_smul _ measurable_subtype_coe.aemeasurable,
      (MeasurableEmbedding.subtype_coe a.domain_open.measurableSet).map_comap,
      Subtype.range_coe_subtype]
    change _ • ((KPArch.hyperbolicVolume (KPCuspLogShape.dimension F)).restrict a.domain).restrict
      a.domain = _
    rw [Measure.restrict_restrict a.domain_open.measurableSet, Set.inter_self, hn]
  rw [show (fun y : a.domain => fromActual (ζ := ζ) (hζ := hζ) y.val) =
      fromActual (ζ := ζ) (hζ := hζ) ∘ Subtype.val from rfl,
    ← Measure.map_map continuous_fromActual_aux.measurable measurable_subtype_coe, hm]
  exact ((measure_transport_aux (a := a)).symm
    (actualMeasurableEquiv (ζ := ζ) (hζ := hζ))).map_eq

theorem lifted_measure_transport :
    Measure.map (fun y : a.domain => fromActual (ζ := ζ) (hζ := hζ) y.val) a.liftedMeasure =
      KPChartL2.weightedMeasure (3 * d F) (chart a) (weight a) :=
  lifted_measure_transport_aux (a := a)

def scalarData : KPChartL2.Data (3 * d F) 1 (Gamma a) where
  chart := chart a
  open_chart := a.domain_open.preimage continuous_toActual_aux
  weight := weight a
  smooth_weight := smooth_weight_aux (a := a)
  positive_weight := positive_weight_aux (a := a)
  locally_integrable_weight := locally_integrable_weight_aux (a := a)
  act := action a
  act_mem := by
    intro γ x hx
    show toActual (ζ := ζ) (hζ := hζ) (action a γ x) ∈ a.domain
    rw [toActual_action_aux (a := a) γ x]
    have hinv : (fun y : KPCuspGenuineMonodromy.SymmetricSpace F =>
        ((γ.val.1).val : KPCuspArithmetic.PGL2 F) • y) '' a.domain = a.domain :=
      a.invariant γ.val.1
    rw [← hinv]
    exact Set.mem_image_of_mem _ hx
  act_one := fun x _ => action_one_aux (a := a) x
  act_mul := fun γ δ x _ => action_mul_aux (a := a) γ δ x
  smooth_action := fun γ => smooth_action_aux (a := a) γ
  invariant_measure := action_invariant_measure_aux (a := a)
  cocycle := scalarCocycle a
  smooth_cocycle := fun γ => smooth_scalarCocycle_aux (a := a) γ
  cocycle_one := by
    intro x hx
    ext z
    simp [scalarCocycle, scalarPhase]
  cocycle_mul := by
    intro γ δ x hx v
    show scalarReindex ((KPCuspGenuineMonodromy.chi F ζ hζ ((γ * δ).val.2) : ℂ) *
        (scalarReindex.symm v)) =
      scalarReindex ((KPCuspGenuineMonodromy.chi F ζ hζ (γ.val.2) : ℂ) *
        (scalarReindex.symm
          (scalarReindex ((KPCuspGenuineMonodromy.chi F ζ hζ (δ.val.2) : ℂ) *
            (scalarReindex.symm v)))))
    rw [LinearIsometryEquiv.symm_apply_apply]
    congr 1
    have h2 : (γ * δ).val.2 = γ.val.2 * δ.val.2 := rfl
    rw [h2, map_mul, Units.val_mul]
    ring

def cotangentData : KPChartL2.Data (3 * d F) (3 * d F) (Gamma a) where
  chart := chart a
  open_chart := a.domain_open.preimage continuous_toActual_aux
  weight := weight a
  smooth_weight := smooth_weight_aux (a := a)
  positive_weight := positive_weight_aux (a := a)
  locally_integrable_weight := locally_integrable_weight_aux (a := a)
  act := action a
  act_mem := by
    intro γ x hx
    show toActual (ζ := ζ) (hζ := hζ) (action a γ x) ∈ a.domain
    rw [toActual_action_aux (a := a) γ x]
    have hinv : (fun y : KPCuspGenuineMonodromy.SymmetricSpace F =>
        ((γ.val.1).val : KPCuspArithmetic.PGL2 F) • y) '' a.domain = a.domain :=
      a.invariant γ.val.1
    rw [← hinv]
    exact Set.mem_image_of_mem _ hx
  act_one := fun x _ => action_one_aux (a := a) x
  act_mul := fun γ δ x _ => action_mul_aux (a := a) γ δ x
  smooth_action := fun γ => smooth_action_aux (a := a) γ
  invariant_measure := action_invariant_measure_aux (a := a)
  cocycle := cotangentCocycle a
  cocycle_one := by
    intro x hx
    have hxω := chart_mem_isotropyChart (a := a) x hx
    show cotangentCocycle a 1 x =
      LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ (Fin (3 * d F)))
    unfold cotangentCocycle
    rw [dif_pos hxω, T_one_aux (a := a) ((baseReindex (F := F)).symm x) hxω]
    simp
  cocycle_mul := by
    intro γ δ x hx v
    have hy := chart_mem_isotropyChart (a := a) x hx
    have ht := (isotropyArrow a δ).target hy
    have hax : (baseReindex (F := F)).symm (action a δ x) =
        (isotropyArrow a δ).psi ((baseReindex (F := F)).symm x) := by
      simp [action]
    have hay : (baseReindex (F := F)).symm (action a δ x) ∈ (isotropyChart a).omega := by
      rw [hax]; exact ht
    unfold cotangentCocycle
    simp only [dif_pos hy, dif_pos hay, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.symm_apply_apply]
    change coefficientReindex (twistedOperator (isotropyArrow a (γ * δ))
        ((baseReindex (F := F)).symm x) (coefficientReindex.symm v)) =
      coefficientReindex (twistedOperator (isotropyArrow a γ)
        ((baseReindex (F := F)).symm (action a δ x))
        (twistedOperator (isotropyArrow a δ) ((baseReindex (F := F)).symm x)
          (coefficientReindex.symm v)))
    rw [hax]
    have hs : T (isotropyArrow a (γ * δ)) ((baseReindex (F := F)).symm x) hy =
        T (comp (isotropyArrow a γ) (isotropyArrow a δ))
          ((baseReindex (F := F)).symm x) ⟨hy, ht⟩ := by
      apply LinearIsometryEquiv.ext
      intro w
      change twistedOperator (isotropyArrow a (γ * δ)) _ w =
        twistedOperator (comp (isotropyArrow a γ) (isotropyArrow a δ)) _ w
      simp only [twistedOperator, Arrow.phase, Arrow.psi,
        KPContCotangentActualGenuineTwistIsotropy.Q]
      rfl
    apply congrArg coefficientReindex
    exact congrArg (fun L : E F ≃ₗᵢ[ℂ] E F => L (coefficientReindex.symm v))
      (hs.trans (T_comp (isotropyArrow a γ) (isotropyArrow a δ)
        ((baseReindex (F := F)).symm x) hy ht))
  smooth_cocycle := by
    intro γ
    let S := chart a ×ˢ (Set.univ : Set (EuclideanSpace ℂ (Fin (3 * d F))))
    have hbase : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : EuclideanSpace ℝ (Fin (3 * d F)) × EuclideanSpace ℂ (Fin (3 * d F)) =>
          (baseReindex (F := F)).symm p.1) S :=
      ((baseReindex (F := F)).symm.contDiff.comp contDiff_fst).contDiffOn
    have hmaps : Set.MapsTo (fun p : EuclideanSpace ℝ (Fin (3 * d F)) ×
        EuclideanSpace ℂ (Fin (3 * d F)) => (baseReindex (F := F)).symm p.1)
        S (isotropyArrow a γ).domain := by
      intro p hp
      exact chart_mem_isotropyChart (a := a) p.1 hp.1
    have hop := (smooth_operators (isotropyArrow a γ)).2.comp hbase hmaps
    have hopR : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : EuclideanSpace ℝ (Fin (3 * d F)) × EuclideanSpace ℂ (Fin (3 * d F)) =>
          (twistedOperator (isotropyArrow a γ) ((baseReindex (F := F)).symm p.1)).restrictScalars ℝ) S :=
      (ContinuousLinearMap.restrictScalarsL ℂ (E F) (E F) ℝ ℝ).contDiff.comp_contDiffOn hop
    have hcoef : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : EuclideanSpace ℝ (Fin (3 * d F)) × EuclideanSpace ℂ (Fin (3 * d F)) =>
          (coefficientReindex (F := F)).symm p.2) S :=
      (((coefficientReindex (F := F)).symm.contDiff.restrict_scalars ℝ).comp
        contDiff_snd).contDiffOn
    have h := ((coefficientReindex (F := F)).contDiff.restrict_scalars ℝ).comp_contDiffOn
      (hopR.clm_apply hcoef)
    apply h.congr
    intro p hp
    simp only [cotangentCocycle, dif_pos (chart_mem_isotropyChart (a := a) p.1 hp.1),
      LinearIsometryEquiv.trans_apply]
    rfl

abbrev measure := KPChartL2.weightedMeasure (3 * d F) (chart a) (weight a)

 def domainEmbedding (y : a.domain) : EuclideanSpace ℝ (Fin (3 * d F)) :=
  fromActual (ζ := ζ) (hζ := hζ) y.val

private theorem domainEmbedding_measurable_aux : MeasurableEmbedding (domainEmbedding a) :=
  (actualMeasurableEquiv (ζ := ζ) (hζ := hζ)).symm.measurableEmbedding.comp
    (MeasurableEmbedding.subtype_coe a.domain_open.measurableSet)

private theorem domainEmbedding_action_aux (γ : Gamma a) (y : a.domain) :
    domainEmbedding a (KPContActualCotangentPieceHilbertSum.actualActionEquiv a γ y) =
      action a γ (domainEmbedding a y) := by
  change fromActual (ζ := ζ) (hζ := hζ) (γ.val.1.val • y.val) = _
  apply (actualMeasurableEquiv (ζ := ζ) (hζ := hζ)).injective
  change toActual (ζ := ζ) (hζ := hζ) (fromActual (ζ := ζ) (hζ := hζ) _) =
    toActual (ζ := ζ) (hζ := hζ) (action a γ (domainEmbedding a y))
  rw [toActual_fromActual_aux, toActual_action_aux, domainEmbedding, toActual_fromActual_aux]
  rfl

private theorem domainEmbedding_mem_aux (y : a.domain) : domainEmbedding a y ∈ chart a := by
  change toActual (ζ := ζ) (hζ := hζ) (fromActual (ζ := ζ) (hζ := hζ) y.val) ∈ a.domain
  rw [toActual_fromActual_aux]
  exact y.property

private theorem lift_equivariant_aux {r : ℕ}
    (D : KPChartL2.Data (3 * d F) r (Gamma a))
    (hact : D.act = action a) (hμ : KPChartL2.weightedMeasure (3 * d F) D.chart D.weight = measure a)
    (g : a.domain → EuclideanSpace ℂ (Fin r)) (hg : MemLp g 2 a.liftedMeasure)
    (hcov : ∀ γ : Gamma a, ∀ᵐ y ∂a.liftedMeasure,
      g (KPContActualCotangentPieceHilbertSum.actualActionEquiv a γ y) =
        D.cocycle γ (domainEmbedding a y) (g y)) :
    ∃ f : Lp (EuclideanSpace ℂ (Fin r)) 2 (measure a),
      f ∈ KPChartL2.equivariantL2 (3 * d F) r (Gamma a) (measure a) D.act D.cocycle ∧
      (fun y => f (domainEmbedding a y)) =ᵐ[a.liftedMeasure] g := by
  let G := Function.extend (domainEmbedding a) g 0
  have he := domainEmbedding_measurable_aux (a := a)
  have hmap : Measure.map (domainEmbedding a) a.liftedMeasure = measure a :=
    lifted_measure_transport_aux (a := a)
  have hG : MemLp G 2 (measure a) := by
    rw [← hmap, he.memLp_map_measure_iff]
    simpa only [G, Function.extend_comp he.injective] using hg
  have hpoint (y : a.domain) : G (domainEmbedding a y) = g y :=
    congrFun (Function.extend_comp he.injective g 0) y
  have hpull (p : EuclideanSpace ℝ (Fin (3 * d F)) → Prop)
      (hp : ∀ᵐ x ∂measure a, p x) : ∀ᵐ y ∂a.liftedMeasure, p (domainEmbedding a y) :=
    he.ae_map_iff.mp (Eq.mpr (congrArg (fun μ => ∀ᵐ x ∂μ, p x) hmap) hp)
  have hpush (p : EuclideanSpace ℝ (Fin (3 * d F)) → Prop)
      (hp : ∀ᵐ y ∂a.liftedMeasure, p (domainEmbedding a y)) : ∀ᵐ x ∂measure a, p x :=
    Eq.mp (congrArg (fun μ => ∀ᵐ x ∂μ, p x) hmap) (he.ae_map_iff.mpr hp)
  refine ⟨hG.toLp G, ?_, ?_⟩
  · intro γ
    have hf := hG.coeFn_toLp
    have hpres := D.invariant_measure γ
    rw [hμ] at hpres
    have hfγ := hpres.quasiMeasurePreserving.ae hf
    have hfy := hpull _ hf
    have hfγy := hpull _ hfγ
    apply hpush
    filter_upwards [hfy, hfγy, hcov γ] with y hy hyγ hc
    rw [hyγ, hy, hact, ← domainEmbedding_action_aux]
    simpa only [hpoint] using hc
  · have hfy := hpull _ hG.coeFn_toLp
    filter_upwards [hfy] with y hy
    exact hy.trans (hpoint y)

private theorem cotangentCocycle_domain_aux (γ : Gamma a) (y : a.domain) :
    cotangentCocycle a γ (domainEmbedding a y) =
      (KPContActualCotangentChartRestriction.euclideanData a).tensor γ y := by
  unfold cotangentCocycle
  rw [dif_pos (chart_mem_isotropyChart (a := a) _ (domainEmbedding_mem_aux (a := a) y))]
  apply LinearIsometryEquiv.ext
  intro v
  simp only [LinearIsometryEquiv.trans_apply, KPContActualCotangentChartRestriction.euclideanData,
    KPContActualCotangentPieceHilbertSum.actualTensor]
  change coefficientReindex (twistedOperator (isotropyArrow a γ)
    ((baseReindex (F := F)).symm (domainEmbedding a y)) (coefficientReindex.symm v)) =
    coefficientReindex (twistedOperator (isotropyArrow a γ)
      (KPContActualCotangentPieceHilbertSum.coordinates a y).val (coefficientReindex.symm v))
  simp [domainEmbedding, fromActual, KPContActualCotangentPieceHilbertSum.coordinates]

private theorem localized_memLp_aux {r : ℕ}
    (f : Lp (EuclideanSpace ℂ (Fin r)) 2 a.liftedMeasure)
    (η : a.domain → ℝ) (hη : Measurable η) (hb : ∀ y, 0 ≤ η y ∧ η y ≤ 1) :
    MemLp (fun y => (η y : ℂ) • f y) 2 a.liftedMeasure := by
  apply (Lp.memLp f).mono
  · exact (hη.complex_ofReal.aestronglyMeasurable).smul (Lp.aestronglyMeasurable f)
  · filter_upwards [] with y
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hb y).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb y).2

private theorem multiplier_action_aux {n : ℕ}
    (C : Fin n → ShrunkChart F ζ hζ U R P H) (K O : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U))
    (partition : KPContActualSectorFiniteSupportPartition.FinitePartition F ζ hζ U R P H C K O)
    (i : Fin n) (γ : Gamma (C i)) (y : (C i).domain) :
    partition.multiplier i ((C i).toBase
      (KPContActualCotangentPieceHilbertSum.actualActionEquiv (C i) γ y)) =
      partition.multiplier i ((C i).toBase y) := by
  rw [← partition.lift_restriction, ← partition.lift_restriction]
  exact partition.lift_invariant i γ.val.1 y.val

private theorem scalar_norm_aux (s : Sections F ζ hζ U R P H) (y : a.domain) :
    sectionNorm F ζ hζ U R P H s (a.toBase y) = ‖(a.coefficient s y : ℂ)‖ := by
  change sectionNorm F ζ hζ U R P H s
    (KPFiniteCuspAtlas.componentMap F ζ hζ U ((H.atlas U).representative a.component)
      (KPCuspSiegel.projection F _ y.val)) = _
  rw [← (H.atlas U).components_formula]
  exact sectionNorm_component F ζ hζ U R P H s a.component y.val

private theorem scalar_coefficient_memLp_aux (s : BorelL2Sections F ζ hζ U R P H) :
    MemLp (fun y : a.domain => (a.coefficient s.val y : ℂ)) 2 a.liftedMeasure := by
  have hmeas : Measurable (fun y : a.domain => (a.coefficient s.val y : ℂ)) :=
    (s.property.1 a.component).comp measurable_subtype_coe
  rw [memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable]
  refine ⟨(hmeas.norm.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  have he (y : a.domain) : ‖(‖(a.coefficient s.val y : ℂ)‖ ^ 2 : ℝ)‖ₑ =
      squaredNorm F ζ hζ U R P H s.val (a.toBase y) := by
    rw [Real.enorm_eq_ofReal (sq_nonneg _), squaredNorm, scalar_norm_aux]
  simp only [he]
  have ha := every_shrunkChart_properties F ζ hζ U R P H a
  calc
    (∫⁻ y, squaredNorm F ζ hζ U R P H s.val (a.toBase y) ∂a.liftedMeasure) =
        ∫⁻ b, squaredNorm F ζ hζ U R P H s.val b ∂Measure.map a.toBase a.liftedMeasure :=
      (lintegral_map' (squaredNorm_measurable F ζ hζ U R P H s.val s.property.1).aemeasurable
        ha.measurable.aemeasurable).symm
    _ = ∫⁻ b in a.baseDomain, squaredNorm F ζ hζ U R P H s.val b
        ∂KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U := by rw [ha.exact_pushforward]
    _ ≤ normIntegral F ζ hζ U R P H s.val := setLIntegral_le_lintegral _ _
    _ < ⊤ := s.property.2

private theorem scalar_coeff_congr_aux (s t : BorelL2Sections F ζ hζ U R P H)
    (hst : mk F ζ hζ U R P H s = mk F ζ hζ U R P H t) :
    (fun y : a.domain => (a.coefficient s.val y : ℂ)) =ᵐ[a.liftedMeasure]
      (fun y => (a.coefficient t.val y : ℂ)) := by
  have hn := (mk_eq_mk_iff F ζ hζ U R P H s t).mp hst
  have ha := every_shrunkChart_properties F ζ hζ U R P H a
  have hn' := ae_restrict_of_ae (s := a.baseDomain) hn
  rw [← ha.exact_pushforward] at hn'
  have hmeas := squaredNorm_measurable F ζ hζ U R P H (s.val - t.val) (s - t).property.1
  have hy := (ae_map_iff ha.measurable.aemeasurable
    (measurableSet_eq_fun hmeas measurable_const)).mp hn'
  filter_upwards [hy] with y hy
  change squaredNorm F ζ hζ U R P H (s.val - t.val) (a.toBase y) = 0 at hy
  rw [squaredNorm, scalar_norm_aux] at hy
  change ENNReal.ofReal (‖(a.coefficient s.val y : ℂ) - (a.coefficient t.val y : ℂ)‖ ^ 2) = 0 at hy
  rw [ENNReal.ofReal_eq_zero] at hy
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hy (sq_nonneg _))))

private theorem scalar_coefficient_covariant_aux (s : Sections F ζ hζ U R P H)
    (γ : Gamma a) (y : a.domain) :
    (a.coefficient s (KPContActualCotangentPieceHilbertSum.actualActionEquiv a γ y) : ℂ) =
      (KPCuspGenuineMonodromy.chi F ζ hζ γ.val.2 : ℂ) * (a.coefficient s y : ℂ) := by
  let x := labeledAInv (placeEquiv F ζ hζ) y.val
  have hx : x ∈ (isotropyChart a).omega := by
    have h := chart_mem_isotropyChart (a := a) _ (domainEmbedding_mem_aux (a := a) y)
    simpa only [domainEmbedding, fromActual, LinearIsometryEquiv.symm_apply_apply] using h
  have hc := (unitary_phase (isotropyArrow a γ)).2.2.2 s x hx
  have hcoord := KPContActualCotangentPieceHilbertSum.coordinates_action a γ y
  change labeledAInv (placeEquiv F ζ hζ)
    (KPContActualCotangentPieceHilbertSum.actualActionEquiv a γ y).val =
    (isotropyArrow a γ).psi x at hcoord
  have he : ∀ z : KPCuspGenuineMonodromy.SymmetricSpace F,
      labeledA (placeEquiv F ζ hζ) (labeledAInv (placeEquiv F ζ hζ) z) = z := by
    intro z; funext k; simp [labeledA, labeledAInv]
  have hx' : labeledA (placeEquiv F ζ hζ) x = y.val := he _
  have ht : labeledA (placeEquiv F ζ hζ) ((isotropyArrow a γ).psi x) =
      (KPContActualCotangentPieceHilbertSum.actualActionEquiv a γ y).val := by
    rw [← hcoord, he]
  simp only [LiftedChart.coefficient, Arrow.phase, isotropyChart, ChartKind.representative,
    one_smul, one_mul, inv_one, mul_one, map_one, Units.val_one, hx'] at hc
  change (s a.component).val (labeledA (placeEquiv F ζ hζ) ((isotropyArrow a γ).psi x)) =
    (KPCuspGenuineMonodromy.chi F ζ hζ γ.val.2 : ℂ) * (s a.component).val y.val at hc
  rw [ht] at hc
  exact hc

structure Inputs {n : ℕ} (C : Fin n → ShrunkChart F ζ hζ U R P H)
    (K O : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U))
    (partition : KPContActualSectorFiniteSupportPartition.FinitePartition
      F ζ hζ U R P H C K O) : Prop where
  dimension_positive : 1 ≤ d F
  finite_isotropy : ∀ i, Finite (Gamma (C i))
  positive_normalization : ∀ i, 0 < normalization (C i)
  exact_measure : ∀ i,
    Measure.map (fun y : (C i).domain => fromActual (ζ := ζ) (hζ := hζ) y.val) (C i).liftedMeasure =
      measure (C i)
  actual_action : ∀ i (γ : Gamma (C i)) x,
    toActual (ζ := ζ) (hζ := hζ) (action (C i) γ x) =
      (γ.val.1.val : KPCuspArithmetic.PGL2 F) • toActual (ζ := ζ) (hζ := hζ) x
  genuine_scalar : ∀ i (γ : Gamma (C i)) x z,
    scalarCocycle (C i) γ x (scalarReindex z) =
      scalarReindex ((isotropyArrow (C i) γ).phase
        ((baseReindex (F := F)).symm x) * z)
  actual_tensor : ∀ i (γ : Gamma (C i)) x (hx : x ∈ chart (C i)),
    ∃ hlarge : (baseReindex (F := F)).symm x ∈ (isotropyChart (C i)).omega,
      ∀ v : E F,
        cotangentCocycle (C i) γ x (coefficientReindex v) =
          coefficientReindex
            (T (isotropyArrow (C i) γ) ((baseReindex (F := F)).symm x) hlarge v)
  scalar_localization : ∀ i (u : KPContSectorClosedLpSubspace.H F ζ hζ R U),
    ∃ f : Lp (EuclideanSpace ℂ (Fin 1)) 2 (measure (C i)),
      f ∈ KPChartL2.equivariantL2 (3 * d F) 1 (Gamma (C i))
        (measure (C i)) (scalarData (C i)).act (scalarData (C i)).cocycle ∧
      ∀ s : BorelL2Sections F ζ hζ U R P H,
        mk F ζ hζ U R P H s = sectorLineIsometry F ζ hζ U R P H u →
        (fun y : (C i).domain => f (fromActual (ζ := ζ) (hζ := hζ) y.val)) =ᵐ[(C i).liftedMeasure]
          (fun y => scalarReindex
            ((partition.multiplier i ((C i).toBase y) : ℂ) *
              ((C i).coefficient s.val y : ℂ)))
  cotangent_localization : ∀ i (v : KPContActualSectorCotangentL2.V F ζ hζ U R P H),
    ∃ f : Lp (EuclideanSpace ℂ (Fin (3 * d F))) 2 (measure (C i)),
      f ∈ KPChartL2.equivariantL2 (3 * d F) (3 * d F) (Gamma (C i))
        (measure (C i)) (cotangentData (C i)).act (cotangentData (C i)).cocycle ∧
      ∀ r : KPContActualCotangentMeasurableFamilies.SquareFiniteFamily (U := U) (H := H),
        KPContActualSectorCotangentL2.ofFamily F ζ hζ U R P H r = v →
        (fun y : (C i).domain => f (fromActual (ζ := ζ) (hζ := hζ) y.val)) =ᵐ[(C i).liftedMeasure]
          (fun y => (partition.multiplier i ((C i).toBase y) : ℂ) •
            coefficientReindex (localCoefficient (C i) r.val y))

end DedekindZetaZeroFree.KPContActualSectorChartEquivariantInputs

namespace DedekindZetaZeroFree

theorem kp_cont_actual_sector_chart_equivariant_inputs
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ)) (hμG : μG.IsHaarMeasure)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ) (hR : R.adelicHaar = μG)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H)
    {n : ℕ} (C : Fin n → KPContActualCotangentCountableShrinking.ShrunkChart F ζ hζ U R P H)
    (K O : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U))
    (partition : KPContActualSectorFiniteSupportPartition.FinitePartition
      F ζ hζ U R P H C K O) :
    KPContActualSectorChartEquivariantInputs.Inputs C K O partition := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := KPArch.complex_places_of_primitive_twelfth_root F ζ hζ
    change 1 ≤ Module.finrank ℚ F / 2
    rw [← h.2.1]
    exact h.2.2
  · intro i
    exact KPContCotangentActualGenuineTwistIsotropy.finite_Gamma (C i)
  · intro i
    exact KPContActualSectorChartEquivariantInputs.normalization_pos_aux (a := C i)
  · intro i
    exact KPContActualSectorChartEquivariantInputs.lifted_measure_transport_aux (a := C i)
  · intro i γ x
    exact KPContActualSectorChartEquivariantInputs.toActual_action_aux (a := C i) γ x
  · intro i γ x z
    simp only [KPContActualSectorChartEquivariantInputs.scalarCocycle,
      LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply]
    simp [KPContActualSectorChartEquivariantInputs.scalarPhase,
      KPContCotangentActualOverlap.Arrow.phase,
      KPContCotangentActualGenuineTwistIsotropy.isotropyChart,
      KPContCotangentActualGenuineTwistIsotropy.isotropyArrow]
  · intro i γ x hx
    have hlarge := KPContActualSectorChartEquivariantInputs.chart_mem_isotropyChart
      (a := C i) x hx
    refine ⟨hlarge, ?_⟩
    intro v
    simp only [KPContActualSectorChartEquivariantInputs.cotangentCocycle, dif_pos hlarge,
      LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply]
  · intro i u
    obtain ⟨s, hs, -⟩ := realization.sector_line_norm u
    let a := C i
    let coeff : a.domain → EuclideanSpace ℂ (Fin 1) :=
      fun y => KPContActualSectorChartEquivariantInputs.scalarReindex (a.coefficient s.val y : ℂ)
    have hc : MemLp coeff 2 a.liftedMeasure :=
      (KPContActualSectorChartEquivariantInputs.scalarReindex.toContinuousLinearEquiv.toContinuousLinearMap).comp_memLp'
        (KPContActualSectorChartEquivariantInputs.scalar_coefficient_memLp_aux (a := a) s)
    let g : a.domain → EuclideanSpace ℂ (Fin 1) :=
      fun y => (partition.multiplier i (a.toBase y) : ℂ) • coeff y
    have ha := KPContActualCotangentCountableShrinking.every_shrunkChart_properties F ζ hζ U R P H a
    have hg : MemLp g 2 a.liftedMeasure := by
      apply hc.mono
      · exact ((partition.continuous i).measurable.comp ha.measurable).complex_ofReal.aestronglyMeasurable.smul
          hc.aestronglyMeasurable
      · filter_upwards [] with y
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (partition.nonnegative i _)]
        exact mul_le_of_le_one_left (norm_nonneg _) (partition.at_most_one i _)
    have hcov : ∀ γ : KPContCotangentActualGenuineTwistIsotropy.Gamma a,
        ∀ᵐ y ∂a.liftedMeasure,
          g (KPContActualCotangentPieceHilbertSum.actualActionEquiv a γ y) =
            (KPContActualSectorChartEquivariantInputs.scalarData a).cocycle γ
              (KPContActualSectorChartEquivariantInputs.domainEmbedding a y) (g y) := by
      intro γ
      filter_upwards [] with y
      dsimp [g, coeff]
      rw [KPContActualSectorChartEquivariantInputs.multiplier_action_aux C K O partition i γ y,
        KPContActualSectorChartEquivariantInputs.scalar_coefficient_covariant_aux]
      change _ = KPContActualSectorChartEquivariantInputs.scalarCocycle a γ
        (KPContActualSectorChartEquivariantInputs.domainEmbedding a y) _
      simp only [KPContActualSectorChartEquivariantInputs.scalarCocycle, LinearIsometryEquiv.trans_apply]
      change (partition.multiplier i (a.toBase y) : ℂ) •
        KPContActualSectorChartEquivariantInputs.scalarReindex
          ((KPCuspGenuineMonodromy.chi F ζ hζ γ.val.2 : ℂ) * (a.coefficient s.val y : ℂ)) =
        KPContActualSectorChartEquivariantInputs.scalarReindex
          (KPContActualSectorChartEquivariantInputs.scalarPhase (ζ := ζ) (hζ := hζ) γ.val.2
            (KPContActualSectorChartEquivariantInputs.scalarReindex.symm
              ((partition.multiplier i (a.toBase y) : ℂ) •
                KPContActualSectorChartEquivariantInputs.scalarReindex (a.coefficient s.val y : ℂ))))
      rw [← KPContActualSectorChartEquivariantInputs.scalarReindex.map_smul
        (partition.multiplier i (a.toBase y) : ℂ) (a.coefficient s.val y : ℂ),
        LinearIsometryEquiv.symm_apply_apply]
      rw [← KPContActualSectorChartEquivariantInputs.scalarReindex.map_smul
        (partition.multiplier i (a.toBase y) : ℂ)
        ((KPCuspGenuineMonodromy.chi F ζ hζ γ.val.2 : ℂ) * (a.coefficient s.val y : ℂ))]
      change KPContActualSectorChartEquivariantInputs.scalarReindex
        ((partition.multiplier i (a.toBase y) : ℂ) *
          ((KPCuspGenuineMonodromy.chi F ζ hζ γ.val.2 : ℂ) * (a.coefficient s.val y : ℂ))) =
        KPContActualSectorChartEquivariantInputs.scalarReindex
          ((KPCuspGenuineMonodromy.chi F ζ hζ γ.val.2 : ℂ) *
            ((partition.multiplier i (a.toBase y) : ℂ) * (a.coefficient s.val y : ℂ)))
      congr 1
      ring
    obtain ⟨f, hf, hfg⟩ := KPContActualSectorChartEquivariantInputs.lift_equivariant_aux
      (a := a) (KPContActualSectorChartEquivariantInputs.scalarData a) rfl rfl g hg hcov
    refine ⟨f, hf, ?_⟩
    intro t ht
    have hst : KPContSectorLineL2Isometry.mk F ζ hζ U R P H s =
        KPContSectorLineL2Isometry.mk F ζ hζ U R P H t := hs.symm.trans ht.symm
    have hcoeff := KPContActualSectorChartEquivariantInputs.scalar_coeff_congr_aux (a := a) s t hst
    filter_upwards [hfg, hcoeff] with y hy hz
    change f (KPContActualSectorChartEquivariantInputs.domainEmbedding a y) = _
    rw [hy]
    dsimp [g, coeff]
    rw [hz]
    exact (KPContActualSectorChartEquivariantInputs.scalarReindex.map_smul
      (partition.multiplier i (a.toBase y) : ℂ) (a.coefficient t.val y : ℂ)).symm
  · intro i v
    let a := C i
    let qv := KPContActualSectorCotangentL2.restriction F ζ hζ U R P H a v
    let g : a.domain → EuclideanSpace ℂ (Fin (3 * KPContCotangentActualOverlap.d F)) :=
      fun y => (partition.multiplier i (a.toBase y) : ℂ) • qv.val y
    have ha := KPContActualCotangentCountableShrinking.every_shrunkChart_properties F ζ hζ U R P H a
    have hg : MemLp g 2 a.liftedMeasure :=
      KPContActualSectorChartEquivariantInputs.localized_memLp_aux (a := a) qv.val _
        ((partition.continuous i).measurable.comp ha.measurable)
        (fun y => ⟨partition.nonnegative i _, partition.at_most_one i _⟩)
    have hcov : ∀ γ : KPContCotangentActualGenuineTwistIsotropy.Gamma a,
        ∀ᵐ y ∂a.liftedMeasure,
          g (KPContActualCotangentPieceHilbertSum.actualActionEquiv a γ y) =
            (KPContActualSectorChartEquivariantInputs.cotangentData a).cocycle γ
              (KPContActualSectorChartEquivariantInputs.domainEmbedding a y) (g y) := by
      intro γ
      have hq := qv.property.1 γ
      filter_upwards [hq] with y hy
      change qv.val (KPContActualCotangentPieceHilbertSum.actualActionEquiv a γ y) =
        (KPContActualCotangentChartRestriction.euclideanData a).tensor γ y (qv.val y) at hy
      dsimp [g]
      rw [KPContActualSectorChartEquivariantInputs.multiplier_action_aux C K O partition i γ y,
        hy]
      change _ = KPContActualSectorChartEquivariantInputs.cotangentCocycle a γ
        (KPContActualSectorChartEquivariantInputs.domainEmbedding a y) _
      rw [KPContActualSectorChartEquivariantInputs.cotangentCocycle_domain_aux]
      exact ((KPContActualCotangentChartRestriction.euclideanData a).tensor γ y).map_smul
          (partition.multiplier i (a.toBase y) : ℂ) (qv.val y) |>.symm
    obtain ⟨f, hf, hfg⟩ := KPContActualSectorChartEquivariantInputs.lift_equivariant_aux
      (a := a) (KPContActualSectorChartEquivariantInputs.cotangentData a) rfl rfl g hg hcov
    refine ⟨f, hf, ?_⟩
    intro r hr
    have hp := kp_cont_actual_sector_cotangent_l2 F ζ hζ μG hμG U R hR P H realization
    have hqr := hp.restriction_represented a v r hr
    filter_upwards [hfg, hqr] with y hy hz
    exact hy.trans (congrArg (fun w => (partition.multiplier i (a.toBase y) : ℂ) • w) hz)

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.WeakSections.ZeroExtensionFirstJetBound
section








noncomputable section
set_option maxHeartbeats 2000000
open scoped Classical NumberField
open MeasureTheory Topology

namespace DedekindZetaZeroFree

attribute [local instance 2000]
  KPContSectorQuotientRelationsComparison.instMeasurableSpaceRawXU

open KPContActualSectorSmoothTestModules KPContActualSectorTestEmbeddings
open KPContActualSectorTestDifferentialDescent KPContActualSectorChartEquivariantInputs
open KPContCotangentActualOverlap KPContCotangentOverlapRationalBranches KPContLocalNorm

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}
variable {μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ)} {hμG : μG.IsHaarMeasure}
variable {hR : R.adelicHaar = μG}
variable {realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H}

section FirstJetHelpers
open scoped ContDiff
open KPContActualCotangentChartRestriction
open KPContCotangentActualGenuineTwistIsotropy
section Canonical
open KPContSectorCoveredQuotientVocabulary KPContSectorQuotientRelationsComparison
open KPContSectorFixedPushforwardSupport KPContSectorScalarLineAlgebra
open KPContSectorSmoothFramesSupport KPMsFixedHaarDisintegration
set_option maxHeartbeats 2000000 in
 theorem canonicalRealization :
    KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H := by
  refine
    { actual_projection := rfl
      quotient_projection := (piTilde_isOpenMap F ζ hζ U).isQuotientMap
        (piTilde_continuous F ζ hζ U) (piTilde_surjective F ζ hζ U)
      covered_pushforward := rfl
      support := levelSupport F ζ hζ R P ((KPSmoothLocalQuotientCharts.quotient_full_support F ζ hζ R).1) U
      local_finiteness :=
        KPContSectorFixedMeasureLocalFiniteness.levelLocalFiniteness F ζ hζ R P H U
      central_measure_preserving := fun ε =>
        KPContSectorCentralHaarInvariance.z_measurePreserving F ζ hζ R U ε
      sector_closed := KPContSectorClosedLpSubspace.H_isClosed F ζ hζ R U
      sector_complete := inferInstance
      sector_membership := KPContSectorClosedLpSubspace.mem_H_iff F ζ hζ R U
      line_l2 := kp_cont_sector_line_l2_isometry F ζ hζ U R P H
      sector_line_norm := by
        intro u
        obtain ⟨g, hg, hgLp, hgu, f, hf, hfLp, hfavg, hfLp_toLp, heq, hzero⟩ :=
          KPContSectorExactBorelRepresentatives.exists_exact_borel_representative
            F ζ hζ R U u
        let f' : GenuineCoveredScalars F ζ hζ U := ⟨f, heq⟩
        let Fb : KPContSectorLineL2Isometry.BorelL2Scalars F ζ hζ U R :=
          ⟨f', ⟨hf, by simpa [f'] using hfLp⟩⟩
        have hFb : Fb.property.2.toLp Fb.val.val =
            (u : KPContSectorClosedLpSubspace.CoveredL2 F ζ hζ R U) := by
          simpa [Fb, f'] using hfLp_toLp
        refine ⟨KPContSectorLineL2Isometry.borelS F ζ hζ U R P H Fb, ?_, ?_⟩
        · exact KPContSectorLineL2Isometry.sectorLineIsometry_representative
            F ζ hζ U R P H u Fb hFb
        · rw [show ‖u‖ =
              ‖KPContSectorLineL2Isometry.sectorLineIsometry F ζ hζ U R P H u‖ from
              (LinearIsometryEquiv.norm_map _ u).symm,
            KPContSectorLineL2Isometry.sectorLineIsometry_representative
              F ζ hζ U R P H u Fb hFb]
          exact (kp_cont_sector_line_l2_isometry F ζ hζ U R P H).norm_formula
            (KPContSectorLineL2Isometry.borelS F ζ hζ U R P H Fb)
      norm_integrals := fun f hf =>
        kp_cont_sector_fixed_line_norm_integrals F ζ hζ U R P H f hf
      orbit_stabilizer := fun v =>
        KPContSectorFiniteOrbitIntegral.orbit_card_mul_stabilizer_card F ζ hζ U v
      fiber_repetitions := fun v w h =>
        KPContSectorFiniteOrbitIntegral.fiber_point_repetitions F ζ hζ U v w h
      finite_fiber_average := fun ψ v =>
        KPContSectorFiniteOrbitIntegral.centralAverage_eq_distinctOrbitAverage F ζ hζ U ψ v
      scalar_descent := fun f x c => J_apply F ζ hζ U f x c
      group_lift := fun f a c => group_lift_formula F ζ hζ U f a c
      smooth_realization := fun f => smoothS_apply F ζ hζ U R P H f
      smooth_iff := fun f => smooth_iff F ζ hζ U R P H f
      smooth_actual_charts :=
        (kp_cont_sector_smooth_frames_support F ζ hζ U R P H).2.1
      phase_formula := (kp_cont_sector_smooth_frames_support F ζ hζ U R P H).2.2.1
      chart_exists := fun i x =>
        KPContSectorPhaseComponentCharts.orbifoldChart_exists F ζ hζ U R P H i x
      chart_isotropy_finite := fun i x O =>
        KPContSectorPhaseComponentCharts.chart_stabilizer_finite F ζ hζ U R P H i x O
      frame_unitary := fun x v => liftFrame_unitary F ζ hζ U x v
      frame_equivariant := fun i γ x v => liftFrame_equivariant F ζ hζ U R P H i γ x v
      chart_restriction := fun f i x O m y =>
        orbifold_restriction_commutes F ζ hζ U R P H f i x O m y
      cusp_restriction := fun f i j p t =>
        cusp_restriction_commutes F ζ hζ U R P H f i j p t
      cusp_transition := fun s i j g p t =>
        cuspCoefficient_transition F ζ hζ U R P H s i j g p t
      cusp_atlas_overlap := fun s i j => actual_cusp_atlas_overlap F ζ hζ U R P H s i j
      support_image := fun f => tsupport_sectionNorm F ζ hζ U R P H f
      compact_support := fun f => hasCompactSupport_iff F ζ hζ U R P H f }

end Canonical
private theorem base_direction (j : Fin (3*d F)) :
    (baseReindex (F:=F)).symm (EuclideanSpace.single j 1) =
      HyperbolicChart.coordinateVector (d F) ((coefficientIndex (F:=F)).symm j).1
        ((coefficientIndex (F:=F)).symm j).2 := by
  ext ik
  simp only [baseReindex, LinearIsometryEquiv.piLpCongrLeft_symm,
    LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.symm_symm, HyperbolicChart.coordinateVector,
    WithLp.ofLp_toLp]
  simp [PiLp.single_apply, Pi.single_apply, ← Equiv.apply_eq_iff_eq_symm_apply]
private theorem flat_derivative (g : KPContCotangentActualOverlap.M F → ℂ) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (x : Space (3*d F)) (j : Fin (3*d F)) :
    KPCompactInteriorH1.coordinatePartial j (fun y => g ((baseReindex (F:=F)).symm y)) x =
      HyperbolicChart.coordinateDerivative (d F) ((coefficientIndex (F:=F)).symm j).1
        ((coefficientIndex (F:=F)).symm j).2 g ((baseReindex (F:=F)).symm x) := by
  unfold KPCompactInteriorH1.coordinatePartial
  have hd := ((hg.differentiable (by simp) _).hasFDerivAt.comp x
    ((baseReindex (F:=F)).symm.toContinuousLinearEquiv.hasFDerivAt)).fderiv
  change fderiv ℝ (g ∘ (baseReindex (F:=F)).symm) x _ = _
  change fderiv ℝ (g ∘ (baseReindex (F:=F)).symm) x = _ at hd
  rw [hd, ContinuousLinearMap.comp_apply]
  rw [show KPCompactInteriorH1.coordinateDirection j = EuclideanSpace.single j 1 from rfl]
  change fderiv ℝ g _ ((baseReindex (F:=F)).symm _) = _
  rw [base_direction]
  rfl
private theorem smooth_flat (a : ActualChart (U := U) (H := H)) (f : localScalarTests a)
    (L : Set (Space (3*d F))) (hL : IsCompact L)
    (hLω : L ⊆ (baseReindex (F:=F)).symm ⁻¹' omega a)
    (hs : tsupport (fun x => liftExtension a f.val ((baseReindex (F:=F)).symm x)) ⊆ L) :
    ContDiff ℝ (⊤ : ℕ∞) (liftExtension a f.val) := by
  apply KPContActualGlobalGreen.interior_liftExtension_contDiff a f.val f.property.1
  have ht := tsupport_comp_eq_preimage (liftExtension a f.val) (baseReindex (F:=F)).toHomeomorph.symm
  change tsupport (fun y => liftExtension a f.val ((baseReindex (F:=F)).symm y)) = _ at ht
  intro x hx
  have hx' : baseReindex x ∈ tsupport (fun y => liftExtension a f.val ((baseReindex (F:=F)).symm y)) := by
    rw [ht]
    simpa using hx
  simpa using hLω (hs hx')
private theorem coframe_bound (g : KPContCotangentActualOverlap.M F → ℂ) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (x : Space (3*d F)) (C : ℝ) (hC : 1 ≤ C)
    (hbound : ∀ i : Fin (d F), Real.exp (2 * ((baseReindex (F:=F)).symm x) (i,2)) ≤ C) :
    ‖CotangentLogCoframe.j (d F) (HyperbolicChart.differential (d F) g ((baseReindex (F:=F)).symm x))‖ ^ 2 ≤
      C * ∑ j : Fin (3*d F), ‖KPCompactInteriorH1.coordinatePartial j
        (fun y => g ((baseReindex (F:=F)).symm y)) x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  simp_rw [CotangentLogCoframe.j_apply]
  conv_rhs => rw [← Equiv.sum_comp (coefficientIndex (F:=F)), Fintype.sum_prod_type]
  simp_rw [flat_derivative g hg]
  simp only [Equiv.symm_apply_apply]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Fin.sum_univ_three, Fin.sum_univ_three, HyperbolicChart.differential]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), mul_pow]
  have he : Real.exp (((baseReindex (F:=F)).symm x) (i,2)) ^ 2 =
      Real.exp (2 * ((baseReindex (F:=F)).symm x) (i,2)) := by rw [← Real.exp_nat_mul]; norm_num
  simp only [Matrix.vecHead, Matrix.vecTail, Function.comp_def, Fin.succ_zero_eq_one, Matrix.cons_val_one, Matrix.cons_val_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_pow]
  rw [he]
  have h0 := mul_le_mul_of_nonneg_right (hbound i) (sq_nonneg
    (‖HyperbolicChart.coordinateDerivative (d F) i 0 g ((baseReindex (F:=F)).symm x)‖))
  have h1 := mul_le_mul_of_nonneg_right (hbound i) (sq_nonneg
    (‖HyperbolicChart.coordinateDerivative (d F) i 1 g ((baseReindex (F:=F)).symm x)‖))
  have h2 := mul_le_mul_of_nonneg_right hC (sq_nonneg
    (‖HyperbolicChart.coordinateDerivative (d F) i 2 g ((baseReindex (F:=F)).symm x)‖))
  nlinarith

open KPContActualSectorTestEmbeddings KPContActualCotangentMeasurableFamilies
open KPContActualCotangentChartRestriction KPContActualCotangentPieceHilbertSum
private theorem base_point (x : KPFiniteCuspAtlas.rawXU F ζ hζ U) :
    ∃ (a : ActualChart (U := U) (H := H)) (y : omega a), q a y.val = x := by
  let C := KPContActualSectorCotangentL2.chosenCover F ζ hζ U R P H
  have hx : x ∈ ⋃ n, (C.chart n).baseDomain := by rw [C.covers]; trivial
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
  obtain ⟨y, hy⟩ := hn
  refine ⟨C.chart n, coordinates (C.chart n) y, ?_⟩
  have hi : ∀ z : KPCuspGenuineMonodromy.SymmetricSpace F,
      labeledA (placeEquiv F ζ hζ) (labeledAInv (placeEquiv F ζ hζ) z) = z := by
    intro z; funext k; simp [labeledA, labeledAInv]
  rw [← hy]
  simp only [KPContCotangentOverlapRationalBranches.q, coordinates, KPContActualCotangentCountableShrinking.ShrunkChart.toBase]
  rw [hi]
private theorem pair_support (v w : Family (U := U) (H := H)) :
    tsupport (pair v w) ⊆ cotangentSupport w := by
  refine closure_mono (fun x hx => ?_)
  obtain ⟨a, y, hy⟩ := base_point x
  refine ⟨a, y, hy, ?_⟩
  have hpx : pair v w (q a y.val) ≠ 0 := by rw [hy]; exact hx
  rw [pair_chart] at hpx
  intro hw
  exact hpx (by rw [hw, inner_zero_right])
private theorem norm_integrals (a : ActualChart (U:=U) (H:=H)) (f : localScalarTests a) :
    ‖iota (scalarZeroExtension a f)‖ ^ 2 = ∫ y, ‖f.val (coordinates a y)‖ ^ 2 ∂a.liftedMeasure ∧
    ‖j (D_U (scalarZeroExtension a f))‖ ^ 2 =
      ∫ y, ‖chartDifferential a f.val (coordinates a y)‖ ^ 2 ∂a.liftedMeasure := by
  let re : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H := canonicalRealization
  have ps := kp_cont_actual_sector_smooth_test_modules F ζ hζ R.adelicHaar R.adelic_isHaar U R rfl P H re
  have pd := kp_cont_actual_sector_test_differential_descent F ζ hζ R.adelicHaar R.adelic_isHaar U R rfl P H re
  let u := scalarZeroExtension a f
  have hu : u.val a = f.val := ps.scalar_restriction_extension a f
  have hs : scalarSupport u.val ⊆ a.baseDomain := by
    rw [ps.scalar_extension_support]
    exact f.property.2.2.2
  have hd : cotangentSupport (D_U u).val ⊆ a.baseDomain := (pd.differential_support u).trans hs
  constructor
  · have he := scalar_inner re u u
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := a.baseDomain) (fun x hx =>
      image_eq_zero_of_notMem_tsupport (fun ht => hx (hs (tsupport_scalarPair_subset u u ht)))), scalar_chart_integral a u u] at he
    have hc : inner ℂ (iota u) (iota u) = ((‖iota u‖ ^ 2 : ℝ) : ℂ) := by
      convert (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (iota u)) using 1 <;> norm_cast
    have hi : (∫ y, inner ℂ (localScalarCoefficient a u y) (localScalarCoefficient a u y) ∂a.liftedMeasure) =
        ((∫ y, ‖localScalarCoefficient a u y‖ ^ 2 ∂a.liftedMeasure : ℝ) : ℂ) := by
      convert (integral_ofReal (f := fun y => ‖localScalarCoefficient a u y‖ ^ 2) (μ := a.liftedMeasure)) using 1
      congr 1; funext y
      convert (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) _) using 1 <;> norm_cast
    rw [hc, hi] at he
    have hre : ‖iota u‖ ^ 2 = ∫ y, ‖localScalarCoefficient a u y‖ ^ 2 ∂a.liftedMeasure := by
      exact_mod_cast he
    refine hre.trans ?_
    apply integral_congr_ae
    filter_upwards with y
    change ‖u.val a (coordinates a y)‖ ^ 2 = _
    rw [hu]
  · have he := cotangent_inner re (D_U u) (D_U u)
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := a.baseDomain) (fun x hx =>
      image_eq_zero_of_notMem_tsupport (fun ht => hx (hd (pair_support _ _ ht)))), cotangent_chart_integral a (D_U u) (D_U u)] at he
    have hc : inner ℂ (j (D_U u)) (j (D_U u)) = ((‖j (D_U u)‖ ^ 2 : ℝ) : ℂ) := by
      convert (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (j (D_U u))) using 1 <;> norm_cast
    have hi : (∫ y, inner ℂ (localCoefficient a (D_U u).val y) (localCoefficient a (D_U u).val y) ∂a.liftedMeasure) =
        ((∫ y, ‖localCoefficient a (D_U u).val y‖ ^ 2 ∂a.liftedMeasure : ℝ) : ℂ) := by
      convert (integral_ofReal (f := fun y => ‖localCoefficient a (D_U u).val y‖ ^ 2) (μ := a.liftedMeasure)) using 1
      congr 1; funext y
      convert (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) _) using 1 <;> norm_cast
    rw [hc, hi] at he
    have hre : ‖j (D_U u)‖ ^ 2 = ∫ y, ‖localCoefficient a (D_U u).val y‖ ^ 2 ∂a.liftedMeasure := by
      exact_mod_cast he
    refine hre.trans ?_
    apply integral_congr_ae
    filter_upwards with y
    change ‖coefficient (D_U u).val a (coordinates a y)‖ ^ 2 = _
    rw [pd.differential_chart, hu]

private theorem weighted_finite (a : ActualChart (U:=U) (H:=H))
    (L : Set (Space (3*d F))) (hL : IsCompact L)
    (hLω : L ⊆ (baseReindex (F:=F)).symm ⁻¹' omega a) :
    KPChartL2.weightedMeasure (3*d F) (chart a) (weight a) L < ⊤ := by
  have hsub : L ⊆ chart a := hLω
  rw [KPChartL2.weightedMeasure, withDensity_apply _ hL.measurableSet,
    Measure.restrict_restrict hL.measurableSet, Set.inter_eq_left.mpr hsub]
  have hi := ((scalarData (a := a)).locally_integrable_weight.mono_set hsub).integrableOn_isCompact hL
  apply lt_of_le_of_lt _ hi.hasFiniteIntegral
  apply lintegral_mono
  intro x
  change ENNReal.ofReal (weight a x) ≤ ‖weight a x‖ₑ
  rw [Real.enorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (le_abs_self _)
private theorem compact_integrable (a : ActualChart (U:=U) (H:=H))
    (L : Set (Space (3*d F))) (hL : IsCompact L)
    (hLω : L ⊆ (baseReindex (F:=F)).symm ⁻¹' omega a)
    (g : Space (3*d F) → ℝ) (hg : Continuous g) :
    IntegrableOn g L (KPChartL2.weightedMeasure (3*d F) (chart a) (weight a)) := by
  haveI : IsFiniteMeasure ((KPChartL2.weightedMeasure (3*d F) (chart a) (weight a)).restrict L) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (weighted_finite a L hL hLω)⟩
  obtain ⟨C,hC⟩ := hL.exists_bound_of_continuousOn hg.continuousOn
  apply Integrable.of_bound (hg.aestronglyMeasurable) C
  exact ae_restrict_of_forall_mem hL.measurableSet hC

end FirstJetHelpers

theorem scalarZeroExtension_firstJet_bound
    (a : ActualChart (U := U) (H := H)) (L : Set (Space (3 * d F)))
    (hL : IsCompact L) (hLω : L ⊆ (baseReindex (F := F)).symm ⁻¹' omega a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : localScalarTests a),
      tsupport (fun x : Space (3 * d F) =>
        liftExtension a f.val ((baseReindex (F := F)).symm x)) ⊆ L →
      ‖iota (scalarZeroExtension a f)‖ ^ 2 + ‖j (D_U (scalarZeroExtension a f))‖ ^ 2 ≤
        C * ∫ x in L, (‖liftExtension a f.val ((baseReindex (F := F)).symm x)‖ ^ 2
          + ∑ j : Fin (3 * d F),
              ‖KPCompactInteriorH1.coordinatePartial j
                (fun y : Space (3 * d F) =>
                  liftExtension a f.val ((baseReindex (F := F)).symm y)) x‖ ^ 2)
          ∂KPChartL2.weightedMeasure (3 * d F) (chart a) (weight a) := by
  have hb : ∀ i : Fin (d F), ∃ C : ℝ, ∀ x ∈ L,
      Real.exp (2 * ((baseReindex (F:=F)).symm x) (i,2)) ≤ C := by
    intro i
    obtain ⟨C,hC⟩ := hL.exists_bound_of_continuousOn
      (show Continuous (fun x : Space (3*d F) => Real.exp (2 * ((baseReindex (F:=F)).symm x) (i,2))) by fun_prop).continuousOn
    exact ⟨C, fun x hx => le_trans (le_abs_self _) (hC x hx)⟩
  choose B hB using hb
  let C := 1 + ∑ i, |B i|
  have hC : 1 ≤ C := by
    have hp := Finset.sum_nonneg (s := Finset.univ) (fun i _ => abs_nonneg (B i))
    dsimp [C]; linarith
  have hbound : ∀ x ∈ L, ∀ i : Fin (d F), Real.exp (2 * ((baseReindex (F:=F)).symm x) (i,2)) ≤ C := by
    intro x hx i
    apply (hB i x hx).trans
    calc B i ≤ |B i| := le_abs_self _
      _ ≤ ∑ j, |B j| := Finset.single_le_sum (fun j _ => abs_nonneg (B j)) (Finset.mem_univ i)
      _ ≤ C := by dsimp [C]; linarith
  refine ⟨C, by linarith, ?_⟩
  intro f hs
  let g := liftExtension a f.val
  let gf := fun x => g ((baseReindex (F:=F)).symm x)
  let ν := KPChartL2.weightedMeasure (3*d F) (chart a) (weight a)
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := smooth_flat a f L hL hLω hs
  have hgf : ContDiff ℝ (⊤ : ℕ∞) gf := hg.comp (baseReindex (F:=F)).symm.contDiff
  have hder (i : Fin (3*d F)) : ContDiff ℝ (⊤ : ℕ∞) (KPCompactInteriorH1.coordinatePartial i gf) :=
    (hgf.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
  let J := fun x => ‖gf x‖ ^ 2 + ∑ j, ‖KPCompactInteriorH1.coordinatePartial j gf x‖ ^ 2
  let V := fun x => ‖gf x‖ ^ 2
  let W := fun x => ‖CotangentLogCoframe.j (d F) (HyperbolicChart.differential (d F) g ((baseReindex (F:=F)).symm x))‖ ^ 2
  have hV : Continuous V := hgf.continuous.norm.pow 2
  have hJ : Continuous J := hV.add (continuous_finsetSum _ fun j _ => (hder j).continuous.norm.pow 2)
  have hW : Continuous W := by
    dsimp [W]
    rw [show (fun x => ‖CotangentLogCoframe.j (d F) (HyperbolicChart.differential (d F) g ((baseReindex (F:=F)).symm x))‖ ^ 2) =
      (fun x => ∑ i : Fin (d F), ∑ k : Fin 3, ‖HyperbolicChart.differential (d F) g ((baseReindex (F:=F)).symm x) i k‖ ^ 2) by
        funext x; rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]; simp only [CotangentLogCoframe.j_apply]]
    apply continuous_finsetSum
    intro i _
    simp only [Fin.sum_univ_three]
    have hd (k : Fin 3) : ContDiff ℝ (⊤ : ℕ∞) (HyperbolicChart.coordinateDerivative (d F) i k g) :=
      (hg.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
    simp only [HyperbolicChart.differential, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.vecHead, Matrix.vecTail, Function.comp_def, Fin.succ_zero_eq_one]
    fun_prop
  have iV := compact_integrable a L hL hLω V hV
  have iJ := compact_integrable a L hL hLω J hJ
  have iW := compact_integrable a L hL hLω W hW
  have hv0 : ∀ x, x ∉ L → V x = 0 := by
    intro x hx
    have hz : gf x = 0 := image_eq_zero_of_notMem_tsupport (fun ht => hx (hs ht))
    simp [V, hz]
  have hw0 : ∀ x, x ∉ L → W x = 0 := by
    intro x hx
    have hzero (j : Fin (3*d F)) : KPCompactInteriorH1.coordinatePartial j gf x = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro ht
      exact hx (hs ((tsupport_fderiv_apply_subset ℝ (KPCompactInteriorH1.coordinateDirection j)) ht))
    have hc := coframe_bound g hg x (1 + ∑ i, Real.exp (2 * ((baseReindex (F:=F)).symm x) (i,2)))
      (by
        have hp := Finset.sum_nonneg (s := Finset.univ) (fun i _ => (Real.exp_pos (2 * ((baseReindex (F:=F)).symm x) (i,2))).le)
        linarith) (fun i => by
        have hi := Finset.single_le_sum (s := Finset.univ) (f := fun j : Fin (d F) => Real.exp (2 * ((baseReindex (F:=F)).symm x) (j,2)))
          (fun j _ => (Real.exp_pos _).le) (Finset.mem_univ i)
        linarith)
    change ‖CotangentLogCoframe.j (d F) (HyperbolicChart.differential (d F) g ((baseReindex (F:=F)).symm x))‖ ^ 2 ≤
      _ * ∑ j, ‖KPCompactInteriorH1.coordinatePartial j gf x‖ ^ 2 at hc
    simp only [hzero, norm_zero, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero, mul_zero] at hc
    exact le_antisymm hc (sq_nonneg _)
  have eV := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := ν) hv0
  have eW := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := ν) hw0
  have transport (G : Space (3*d F) → ℝ) (hG : Continuous G) :
      (∫ x, G x ∂ν) = ∫ y : a.domain, G (fromActual (ζ := ζ) (hζ := hζ) y.val) ∂a.liftedMeasure := by
    dsimp [ν]
    rw [← lifted_measure_transport (a := a)]
    apply integral_map _ hG.aestronglyMeasurable
    have hm : Continuous (fun y : a.domain => fromActual (ζ := ζ) (hζ := hζ) y.val) := by
      unfold fromActual labeledAInv
      exact (baseReindex (F:=F)).continuous.comp ((CotangentLogCoframe.A (d F)).symm.continuous.comp
        (continuous_pi fun k => (continuous_apply _).comp continuous_subtype_val))
    exact hm.measurable.aemeasurable
  have hlocal := norm_integrals a f
  have mapV : (∫ y, ‖f.val (KPContActualCotangentPieceHilbertSum.coordinates a y)‖ ^ 2 ∂a.liftedMeasure) = ∫ x in L, V x ∂ν := by
    rw [eV, transport V hV]
    apply integral_congr_ae
    filter_upwards with y
    have hy : labeledAInv (placeEquiv F ζ hζ) y.val ∈ omega a := (KPContActualCotangentPieceHilbertSum.coordinates a y).property
    simp [V, gf, g, fromActual, KPContActualCotangentPieceHilbertSum.coordinates, liftExtension, hy]
  have mapW : (∫ y, ‖chartDifferential a f.val (KPContActualCotangentPieceHilbertSum.coordinates a y)‖ ^ 2 ∂a.liftedMeasure) = ∫ x in L, W x ∂ν := by
    rw [eW, transport W hW]
    apply integral_congr_ae
    filter_upwards with y
    simp only [W, g, chartDifferential, fromActual, LinearIsometryEquiv.symm_apply_apply]
    rfl
  rw [hlocal.1, hlocal.2, mapV, mapW, ← integral_add iV iW]
  rw [← integral_const_mul]
  apply integral_mono_ae (iV.add iW) (iJ.const_mul C)
  filter_upwards [ae_restrict_mem hL.measurableSet] with x hx
  have hc := coframe_bound g hg x C hC (hbound x hx)
  have hv : V x ≤ C * V x := by dsimp [V]; nlinarith [sq_nonneg ‖gf x‖]
  dsimp [J, V, W, gf] at *
  nlinarith

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Cubic.Cotangent.CoordinateNullEquivalence
section







noncomputable section
open scoped Classical NumberField
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContActualSectorCoordinateNullEquivalence

attribute [local instance 2000]
  KPContSectorQuotientRelationsComparison.instMeasurableSpaceRawXU

open KPContActualSectorSmoothTestModules KPContActualSectorTestDifferentialDescent
open KPContActualCotangentMeasurableFamilies KPContCotangentOverlapRationalBranches
open KPContCotangentActualOverlap KPContActualCotangentChartRestriction
open KPContActualSectorChartEquivariantInputs KPContSectorLineL2Isometry
open KPContLocalNorm KPContSectorSmoothFramesSupport
open KPContActualCotangentCountableShrinking KPContCotangentActualGenuineTwistIsotropy
open KPContSectorPhaseComponentCharts

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}

def BallInside (a : ActualChart (U := U) (H := H)) (B : LocalBall (3 * d F)) : Prop :=
  IsCompact (closure B.carrier) ∧
    closure B.carrier ⊆ (baseReindex (F := F)).symm ⁻¹' omega a

def scalar (s : BorelL2Sections F ζ hζ U R P H)
    (a : ActualChart (U := U) (H := H)) (x : Space (3 * d F)) : ℂ :=
  liftExtension a (sectionFields s.val a) ((baseReindex (F := F)).symm x)

def coordinateW (W : Family (U := U) (H := H))
    (a : ActualChart (U := U) (H := H)) (x : Space (3 * d F))
    (j : Fin (3 * d F)) : ℂ :=
  let p := (baseReindex (F := F)).symm x
  let ik := (coefficientIndex (F := F)).symm j
  let v := liftExtension a (coefficient W a) p
  ![(Real.exp (-p (ik.1, 2)) : ℂ) * v (ik.1, 1),
    (Real.exp (-p (ik.1, 2)) : ℂ) * v (ik.1, 2), v (ik.1, 0)] ik.2

private lemma measurable_fromActual :
    Measurable (fromActual (F := F) (ζ := ζ) (hζ := hζ)) := by
  unfold KPContActualSectorChartEquivariantInputs.fromActual
    KPContCotangentActualOverlap.labeledAInv
  fun_prop

private lemma chart_eq_preimage (a : ActualChart (U := U) (H := H)) :
    chart a = (baseReindex (F := F)).symm ⁻¹' omega a := by
  ext x
  simp only [Set.mem_preimage, KPContActualSectorChartEquivariantInputs.chart,
    KPContCotangentOverlapRationalBranches.omega,
    KPContActualSectorChartEquivariantInputs.toActual]

private lemma toBase_eq (a : ActualChart (U := U) (H := H)) (y : a.domain) :
    a.toBase y = (H.atlas U).components ⟨a.component, Quotient.mk _ y.val⟩ := by
  rw [KPContActualCotangentCountableShrinking.ShrunkChart.toBase]
  simp only [KPFiniteCuspAtlas.componentMap, (H.atlas U).components_formula]
  rfl

private lemma sectionNorm_toBase (a : ActualChart (U := U) (H := H))
    (u : Sections F ζ hζ U R P H) (y : a.domain) :
    sectionNorm F ζ hζ U R P H u (a.toBase y) = ‖(u a.component).val y.val‖ := by
  rw [toBase_eq (a := a) y]
  exact sectionNorm_component F ζ hζ U R P H u a.component y.val

private lemma continuous_toActual :
    Continuous (toActual (F := F) (ζ := ζ) (hζ := hζ)) := by
  unfold KPContActualSectorChartEquivariantInputs.toActual
    KPContCotangentActualOverlap.labeledA
  fun_prop

private lemma measurable_toActual :
    Measurable (toActual (F := F) (ζ := ζ) (hζ := hζ)) :=
  continuous_toActual.measurable

private lemma isOpen_chart (a : ActualChart (U := U) (H := H)) : IsOpen (chart a) :=
  a.domain_open.preimage continuous_toActual

private lemma toActual_fromActual (y : KPCuspGenuineMonodromy.SymmetricSpace F) :
    toActual (ζ := ζ) (hζ := hζ) (fromActual (ζ := ζ) (hζ := hζ) y) = y := by
  simp only [KPContActualSectorChartEquivariantInputs.toActual,
    KPContActualSectorChartEquivariantInputs.fromActual, LinearIsometryEquiv.symm_apply_apply]
  funext k
  simp [KPContCotangentActualOverlap.labeledA, KPContCotangentActualOverlap.labeledAInv]

private theorem sectionFields_apply_actual (s : Sections F ζ hζ U R P H)
    (a : ActualChart (U := U) (H := H)) (x : omega a) :
    sectionFields s a x = (s a.component).val (labeledA (placeEquiv F ζ hζ) x.val) := by
  have hcoe : (isotropyChart a).coefficient s x.val =
      (KPCuspGenuineMonodromy.chi F ζ hζ ((isotropyChart a).splitting x.val) : ℂ) *
        (s a.component).val
          ((isotropyChart a).kind.representative •
            labeledA (isotropyChart a).places x.val) := rfl
  rw [sectionFields, hcoe]
  simp [isotropyChart, KPContCotangentActualOverlap.ChartKind.representative]

private lemma scalar_eq_on_chart (s : BorelL2Sections F ζ hζ U R P H)
    (a : ActualChart (U := U) (H := H)) (x : Space (3 * d F)) (hx : x ∈ chart a) :
    scalar s a x = (s.val a.component).val (toActual (ζ := ζ) (hζ := hζ) x) := by
  have hx' : (baseReindex (F := F)).symm x ∈ omega a := by
    rw [chart_eq_preimage] at hx; exact hx
  unfold scalar liftExtension
  rw [dif_pos hx', sectionFields_apply_actual]
  rfl

private lemma sectionNorm_eq_zero_measurableSet (u : Sections F ζ hζ U R P H)
    (hu : ∀ i, Measurable (u i).val) :
    MeasurableSet {b | sectionNorm F ζ hζ U R P H u b = 0} := by
  have hsq : Measurable (squaredNorm F ζ hζ U R P H u) :=
    squaredNorm_measurable F ζ hζ U R P H u hu
  have hset : {b | sectionNorm F ζ hζ U R P H u b = 0} =
      {b | KPContSectorLineL2Isometry.squaredNorm F ζ hζ U R P H u b = 0} := by
    ext b
    simp only [Set.mem_setOf_eq]
    rw [KPContSectorLineL2Isometry.squaredNorm]
    constructor
    · intro h; rw [h]; simp
    · intro h
      simp only [ENNReal.ofReal_eq_zero] at h
      have h2 : sectionNorm F ζ hζ U R P H u b ^ 2 = 0 := le_antisymm h (sq_nonneg _)
      exact sq_eq_zero_iff.mp h2
  rw [hset]
  exact measurableSet_eq_fun hsq measurable_const

theorem scalar_ae_of_mk_eq (s t : BorelL2Sections F ζ hζ U R P H)
    (hst : mk F ζ hζ U R P H s = mk F ζ hζ U R P H t)
    (a : ActualChart (U := U) (H := H)) (B : LocalBall (3 * d F))
    (hB : BallInside a B) :
    (fun x => scalar s a x) =ᵐ[volume.restrict B.carrier] (fun x => scalar t a x) := by
  obtain ⟨-, hBsub⟩ := hB
  have hBchart : B.carrier ⊆ chart a := fun x hx => hBsub (subset_closure hx)

  have hnorm0 : squaredNorm F ζ hζ U R P H (s.val - t.val)
      =ᵐ[KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U] 0 :=
    (mk_eq_mk_iff F ζ hζ U R P H s t).mp hst
  have hsn : sectionNorm F ζ hζ U R P H (s.val - t.val)
      =ᵐ[KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U] 0 := by
    filter_upwards [hnorm0] with b hb
    simp only [KPContSectorLineL2Isometry.squaredNorm, Pi.zero_apply,
      ENNReal.ofReal_eq_zero] at hb
    exact sq_eq_zero_iff.mp (le_antisymm hb (sq_nonneg _))

  have hu : ∀ i, Measurable ((s.val - t.val) i).val := by
    intro i
    have h1 := s.property.1 i
    have h2 := t.property.1 i
    have he : ((s.val - t.val) i).val =
        fun x => (s.val i).val x - (t.val i).val x := by
      funext x; simp
    rw [he]; exact h1.sub h2
  have hP := every_shrunkChart_properties F ζ hζ U R P H a
  have hmeas : MeasurableSet {b | sectionNorm F ζ hζ U R P H (s.val - t.val) b = 0} :=
    sectionNorm_eq_zero_measurableSet (s.val - t.val) hu
  have hbase : ∀ᵐ b ∂((KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U).restrict
      a.baseDomain), sectionNorm F ζ hζ U R P H (s.val - t.val) b = 0 :=
    ae_mono Measure.restrict_le_self hsn
  rw [← hP.exact_pushforward] at hbase
  have hlift : ∀ᵐ y ∂a.liftedMeasure,
      sectionNorm F ζ hζ U R P H (s.val - t.val) (a.toBase y) = 0 :=
    (ae_map_iff hP.measurable.aemeasurable hmeas).mp hbase

  have hcoeff : (fun y : a.domain => (s.val a.component).val y.val)
      =ᵐ[a.liftedMeasure] (fun y : a.domain => (t.val a.component).val y.val) := by
    filter_upwards [hlift] with y hy
    rw [sectionNorm_toBase] at hy
    have hsub : ((s.val - t.val) a.component).val y.val =
        (s.val a.component).val y.val - (t.val a.component).val y.val := by simp
    rw [hsub, norm_eq_zero, sub_eq_zero] at hy
    exact hy

  have hΦ : Measurable (fun y : a.domain => fromActual (ζ := ζ) (hζ := hζ) y.val) :=
    measurable_fromActual.comp measurable_subtype_coe
  have hwm : ∀ᵐ x ∂Measure.map (fun y : a.domain => fromActual (ζ := ζ) (hζ := hζ) y.val)
        a.liftedMeasure,
      (s.val a.component).val (toActual (ζ := ζ) (hζ := hζ) x) =
        (t.val a.component).val (toActual (ζ := ζ) (hζ := hζ) x) := by
    refine (ae_map_iff hΦ.aemeasurable ?_).mpr ?_
    · exact measurableSet_eq_fun ((s.property.1 a.component).comp measurable_toActual)
        ((t.property.1 a.component).comp measurable_toActual)
    · filter_upwards [hcoeff] with y hy
      simpa only [Function.comp_apply, toActual_fromActual] using hy
  rw [lifted_measure_transport (a := a)] at hwm

  have hwe : AEMeasurable (weight a) (volume.restrict (chart a)) :=
    (scalarData a).smooth_weight.continuousOn.aemeasurable (isOpen_chart a).measurableSet
  have hvol_chart : (fun x => (s.val a.component).val (toActual (ζ := ζ) (hζ := hζ) x))
      =ᵐ[volume.restrict (chart a)]
      (fun x => (t.val a.component).val (toActual (ζ := ζ) (hζ := hζ) x)) := by
    refine (withDensity_ae_eq (ENNReal.measurable_ofReal.comp_aemeasurable hwe) ?_).mp ?_
    · filter_upwards [self_mem_ae_restrict (isOpen_chart a).measurableSet] with x hx
      exact (ENNReal.ofReal_pos.mpr ((scalarData a).positive_weight x hx)).ne'
    · rw [KPChartL2.weightedMeasure] at hwm; exact hwm
  have hchart_scalar : (fun x => scalar s a x) =ᵐ[volume.restrict (chart a)]
      (fun x => scalar t a x) := by
    filter_upwards [hvol_chart, self_mem_ae_restrict (isOpen_chart a).measurableSet]
      with x hx hxc
    rw [scalar_eq_on_chart s a x hxc, scalar_eq_on_chart t a x hxc]
    exact hx
  exact ae_mono (Measure.restrict_mono_set volume hBchart) hchart_scalar

end DedekindZetaZeroFree.KPContActualSectorCoordinateNullEquivalence

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.GenuineSectors.ScalarRestrictionOperator
section






noncomputable section
open scoped Classical NumberField
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContActualSectorBallRestriction

attribute [local instance 2000]
  KPContSectorQuotientRelationsComparison.instMeasurableSpaceRawXU

open KPContActualSectorSmoothTestModules KPContSectorLineL2Isometry
open KPContActualSectorChartEquivariantInputs KPContLocalNorm
open KPContCotangentOverlapRationalBranches KPContCotangentActualOverlap
open KPContActualSectorCoordinateNullEquivalence

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}

namespace ActualScalarTransport

variable (a : ActualChart (U := U) (H := H))

def emb (y : a.domain) := fromActual (ζ := ζ) (hζ := hζ) y.val

 def actualEquiv : EuclideanSpace ℝ (Fin (3 * d F)) ≃ᵐ
    KPCuspGenuineMonodromy.SymmetricSpace F where
  toFun := toActual (ζ := ζ) (hζ := hζ)
  invFun := fromActual (ζ := ζ) (hζ := hζ)
  left_inv x := by
    unfold fromActual toActual
    have hh : ∀ y : KPContCotangentActualOverlap.M F, labeledAInv (placeEquiv F ζ hζ) (labeledA (placeEquiv F ζ hζ) y) = y := by
      intro y; apply PiLp.ext; intro k; simp [labeledAInv, labeledA]
    rw [hh, LinearIsometryEquiv.apply_symm_apply]
  right_inv y := by
    simp only [toActual, fromActual, LinearIsometryEquiv.symm_apply_apply]
    funext k
    simp [labeledA, labeledAInv]
  measurable_toFun := by
    change Measurable (toActual (ζ := ζ) (hζ := hζ))
    apply Continuous.measurable
    unfold toActual labeledA
    fun_prop
  measurable_invFun := by
    change Measurable (fromActual (ζ := ζ) (hζ := hζ))
    apply Continuous.measurable
    unfold fromActual labeledAInv
    fun_prop

theorem emb_meas : MeasurableEmbedding (emb a) :=
  (actualEquiv (ζ := ζ) (hζ := hζ)).symm.measurableEmbedding.comp
    (MeasurableEmbedding.subtype_coe a.domain_open.measurableSet)

theorem emb_mem (y : a.domain) :
    labeledAInv (placeEquiv F ζ hζ) y.val ∈ omega a := by
  change labeledA (placeEquiv F ζ hζ) (labeledAInv (placeEquiv F ζ hζ) y.val) ∈ a.domain
  rw [show labeledA (placeEquiv F ζ hζ) (labeledAInv (placeEquiv F ζ hζ) y.val) = y.val from by
    funext k; simp [labeledA, labeledAInv]]
  exact y.property

theorem scalar_pull (s : BorelL2Sections F ζ hζ U R P H) (y : a.domain) :
    scalar s a (emb a y) = (a.coefficient s.val y : ℂ) := by
  simp only [scalar, emb, fromActual, LinearIsometryEquiv.symm_apply_apply,
    KPContActualSectorTestDifferentialDescent.liftExtension, dif_pos (emb_mem a y),
    sectionFields, KPContCotangentActualOverlap.LiftedChart.coefficient,
    KPContActualCotangentCountableShrinking.ShrunkChart.coefficient,
    KPContCotangentActualGenuineTwistIsotropy.isotropyChart,
    ChartKind.representative, one_smul, map_one, Units.val_one, one_mul,
    KPContSectorSmoothFramesSupport.liftCoefficient]
  rw [show labeledA (placeEquiv F ζ hζ) (labeledAInv (placeEquiv F ζ hζ) y.val) = y.val from by
    funext k; simp [labeledA, labeledAInv]]

theorem coefficient_norm
    (s : KPContSectorSmoothFramesSupport.Sections F ζ hζ U R P H) (y : a.domain) :
    KPContSectorSmoothFramesSupport.sectionNorm F ζ hζ U R P H s (a.toBase y)
      = ‖(a.coefficient s y : ℂ)‖ := by
  change KPContSectorSmoothFramesSupport.sectionNorm F ζ hζ U R P H s
    (KPFiniteCuspAtlas.componentMap F ζ hζ U ((H.atlas U).representative a.component)
      (KPCuspSiegel.projection F _ y.val)) = _
  rw [← (H.atlas U).components_formula]
  exact KPContSectorSmoothFramesSupport.sectionNorm_component
    F ζ hζ U R P H s a.component y.val

theorem coefficient_lintegral_le (s : BorelL2Sections F ζ hζ U R P H) :
    ∫⁻ y, squaredNorm F ζ hζ U R P H s.val (a.toBase y) ∂a.liftedMeasure ≤
      normIntegral F ζ hζ U R P H s.val := by
  have ha := KPContActualCotangentCountableShrinking.every_shrunkChart_properties F ζ hζ U R P H a
  calc
    (∫⁻ y, squaredNorm F ζ hζ U R P H s.val (a.toBase y) ∂a.liftedMeasure) =
        ∫⁻ b, squaredNorm F ζ hζ U R P H s.val b ∂Measure.map a.toBase a.liftedMeasure :=
      (lintegral_map' (squaredNorm_measurable F ζ hζ U R P H s.val s.property.1).aemeasurable
        ha.measurable.aemeasurable).symm
    _ = ∫⁻ b in a.baseDomain, squaredNorm F ζ hζ U R P H s.val b
        ∂KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U := by
      rw [ha.exact_pushforward]
    _ ≤ normIntegral F ζ hζ U R P H s.val := setLIntegral_le_lintegral _ _

theorem coefficient_memLp (s : BorelL2Sections F ζ hζ U R P H) :
    MemLp (fun y : a.domain => (a.coefficient s.val y : ℂ)) 2 a.liftedMeasure := by
  have hmeas : Measurable (fun y : a.domain => (a.coefficient s.val y : ℂ)) :=
    (s.property.1 a.component).comp measurable_subtype_coe
  rw [memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable]
  refine ⟨(hmeas.norm.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  have he (y : a.domain) : ‖(‖(a.coefficient s.val y : ℂ)‖ ^ 2 : ℝ)‖ₑ =
      squaredNorm F ζ hζ U R P H s.val (a.toBase y) := by
    rw [Real.enorm_eq_ofReal (sq_nonneg _), squaredNorm, coefficient_norm]
  simp only [he]
  exact lt_of_le_of_lt (coefficient_lintegral_le a s) s.property.2

end ActualScalarTransport

theorem scalar_memLp (a : ActualChart (U := U) (H := H))
    (s : BorelL2Sections F ζ hζ U R P H) :
    MemLp (fun x => scalar s a x) 2 (measure a) := by
  let c : a.domain → ℂ := fun y => (a.coefficient s.val y : ℂ)
  have hc : MemLp c 2 a.liftedMeasure := ActualScalarTransport.coefficient_memLp a s
  have hmap : Measure.map (ActualScalarTransport.emb a) a.liftedMeasure = measure a := by
    rw [show ActualScalarTransport.emb a =
      (fun y : a.domain => fromActual (ζ := ζ) (hζ := hζ) y.val) from rfl]
    exact lifted_measure_transport (a := a)
  have hg : MemLp (Function.extend (ActualScalarTransport.emb a) c 0) 2 (measure a) := by
    have hm := (ActualScalarTransport.emb_meas a).memLp_map_measure_iff.mpr
      (show MemLp (Function.extend (ActualScalarTransport.emb a) c 0 ∘ ActualScalarTransport.emb a) 2
          a.liftedMeasure from by
        rw [Function.extend_comp (ActualScalarTransport.emb_meas a).injective]
        exact hc)
    rwa [hmap] at hm
  refine MemLp.ae_eq ?_ hg
  have hpt : ∀ y : a.domain,
      Function.extend (ActualScalarTransport.emb a) c 0 (ActualScalarTransport.emb a y)
        = scalar s a (ActualScalarTransport.emb a y) := by
    intro y
    have h1 : Function.extend (ActualScalarTransport.emb a) c 0 (ActualScalarTransport.emb a y) = c y :=
      congrFun (Function.extend_comp (ActualScalarTransport.emb_meas a).injective c 0) y
    rw [h1, show c y = (a.coefficient s.val y : ℂ) from rfl]
    exact (ActualScalarTransport.scalar_pull a s y).symm
  have h : ∀ᵐ x ∂Measure.map (ActualScalarTransport.emb a) a.liftedMeasure,
      Function.extend (ActualScalarTransport.emb a) c 0 x = scalar s a x :=
    (MeasurableEmbedding.ae_map_iff (ActualScalarTransport.emb_meas a)
      (μ := a.liftedMeasure)
      (p := fun x => Function.extend (ActualScalarTransport.emb a) c 0 x = scalar s a x)).mpr
      (Filter.Eventually.of_forall hpt)
  rwa [hmap] at h

private theorem scalarToLp_norm_sq {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X → ℂ) (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖^2 = (∫⁻ x, ENNReal.ofReal (‖f x‖^2) ∂μ).toReal := by
  rw [Lp.norm_toLp, ← ENNReal.toReal_pow]
  congr 1
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : NNReal))
    (by norm_num) hf.aestronglyMeasurable
  norm_num at h
  rw [h]
  apply lintegral_congr
  intro x
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, enorm_eq_nnnorm]

private theorem scalarPull (a : ActualChart (U := U) (H := H))
    (s : BorelL2Sections F ζ hζ U R P H) (y : a.domain) :
    scalar s a (fromActual (ζ := ζ) (hζ := hζ) y.val) = (s.val a.component).val y.val := by
  have he : ∀ z : KPCuspGenuineMonodromy.SymmetricSpace F,
      labeledA (placeEquiv F ζ hζ) (labeledAInv (placeEquiv F ζ hζ) z) = z := by
    intro z
    funext k
    simp [labeledA, labeledAInv]
  have hy : labeledAInv (placeEquiv F ζ hζ) y.val ∈ omega a := by
    change labeledA (placeEquiv F ζ hζ) (labeledAInv (placeEquiv F ζ hζ) y.val) ∈ a.domain
    rw [he]
    exact y.property
  simp [scalar, fromActual, KPContActualSectorTestDifferentialDescent.liftExtension,
    sectionFields, KPContCotangentActualGenuineTwistIsotropy.isotropyChart,
    LiftedChart.coefficient, ChartKind.representative, hy, he]

private theorem scalarPull_norm (a : ActualChart (U := U) (H := H))
    (s : BorelL2Sections F ζ hζ U R P H) (y : a.domain) :
    ENNReal.ofReal (‖scalar s a (fromActual (ζ := ζ) (hζ := hζ) y.val)‖^2) =
      squaredNorm F ζ hζ U R P H s.val (a.toBase y) := by
  rw [scalarPull]
  unfold squaredNorm
  congr 2
  have hb : a.toBase y = (H.atlas U).components ⟨a.component, Quotient.mk _ y.val⟩ := by
    rw [KPContActualCotangentCountableShrinking.ShrunkChart.toBase]
    simp only [KPFiniteCuspAtlas.componentMap, (H.atlas U).components_formula]
    rfl
  rw [hb, KPContSectorSmoothFramesSupport.sectionNorm_component]

theorem scalar_norm_bound (a : ActualChart (U := U) (H := H)) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : BorelL2Sections F ζ hζ U R P H,
      ‖(scalar_memLp a s).toLp (fun x => scalar s a x)‖ ≤
        C * ‖mk F ζ hζ U R P H s‖ := by
  refine ⟨1, zero_lt_one, ?_⟩
  intro s
  have hP := KPContActualCotangentCountableShrinking.every_shrunkChart_properties F ζ hζ U R P H a
  have hi : (∫⁻ x, ENNReal.ofReal (‖scalar s a x‖^2) ∂measure a) ≤
      normIntegral F ζ hζ U R P H s.val := by
    have hm : AEMeasurable (fun x => ENNReal.ofReal (‖scalar s a x‖^2)) (measure a) :=
      ((scalar_memLp a s).aestronglyMeasurable.norm.aemeasurable.pow_const 2).ennreal_ofReal
    have he : Measurable (fun y : a.domain => fromActual (ζ := ζ) (hζ := hζ) y.val) := by
      apply Continuous.measurable
      unfold fromActual labeledAInv
      exact (baseReindex (F := F)).continuous.comp
        ((CotangentLogCoframe.A (d F)).symm.continuous.comp
          (continuous_pi fun k => (continuous_apply _).comp continuous_subtype_val))
    rw [show measure a = Measure.map (fun y : a.domain => fromActual (ζ := ζ) (hζ := hζ) y.val)
      a.liftedMeasure from (lifted_measure_transport (a := a)).symm] at hm ⊢
    rw [lintegral_map' hm he.aemeasurable]
    simp only [scalarPull_norm]
    rw [← lintegral_map' (squaredNorm_measurable F ζ hζ U R P H s.val s.property.1).aemeasurable
      hP.measurable.aemeasurable, hP.exact_pushforward]
    exact lintegral_mono' Measure.restrict_le_self le_rfl
  have hs : ‖(scalar_memLp a s).toLp (scalar s a)‖^2 ≤ ‖mk F ζ hζ U R P H s‖^2 := by
    rw [scalarToLp_norm_sq, norm_sq]
    exact ENNReal.toReal_mono s.property.2.ne hi
  simp only [one_mul]
  nlinarith [norm_nonneg ((scalar_memLp a s).toLp (scalar s a)), norm_nonneg (mk F ζ hζ U R P H s)]

theorem scalar_ae_of_mk_eq_measure (a : ActualChart (U := U) (H := H))
    (s t : BorelL2Sections F ζ hζ U R P H)
    (hst : mk F ζ hζ U R P H s = mk F ζ hζ U R P H t) :
    scalar s a =ᵐ[measure a] scalar t a := by
  let r := s - t
  have hm : mk F ζ hζ U R P H r = 0 := by
    change mk F ζ hζ U R P H (s-t) = 0
    have hh := (mk F ζ hζ U R P H).map_sub s t
    exact hh.trans (by rw [hst, sub_self])
  obtain ⟨C, _, hb⟩ := scalar_norm_bound a
  have hn : ‖(scalar_memLp a r).toLp (scalar r a)‖ = 0 := by
    have h := hb r
    rw [hm, norm_zero, mul_zero] at h
    exact le_antisymm h (norm_nonneg _)
  have hz : (scalar_memLp a r).toLp (scalar r a) = 0 := norm_eq_zero.mp hn
  have ha : scalar r a =ᵐ[measure a] 0 := by
    have h := (scalar_memLp a r).coeFn_toLp
    rw [hz] at h
    exact h.symm.trans (Lp.coeFn_zero ℂ 2 (measure a))
  filter_upwards [ha] with x hx
  have he : scalar r a x = scalar s a x - scalar t a x := by
    simp [r, scalar, KPContActualSectorTestDifferentialDescent.liftExtension,
      sectionFields, KPContCotangentActualGenuineTwistIsotropy.isotropyChart,
      LiftedChart.coefficient, map_sub]
    split_ifs <;> simp
  exact sub_eq_zero.mp (he.symm.trans hx)

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in

theorem scalarProducer_exists (a : ActualChart (U := U) (H := H)) :
    ∃ Φ : KPContSectorClosedLpSubspace.H F ζ hζ R U →L[ℂ] Lp ℂ 2 (measure a),
      ∀ (u : KPContSectorClosedLpSubspace.H F ζ hζ R U)
        (s : BorelL2Sections F ζ hζ U R P H),
        sectorLineIsometry F ζ hζ U R P H u = mk F ζ hζ U R P H s →
          Φ u =ᵐ[measure a] scalar s a := by
  let W := BorelL2Sections F ζ hζ U R P H
  letI : HasQuotient W (Submodule ℂ W) :=
    @Submodule.hasQuotient ℂ W inferInstance inferInstance inferInstance
  letI : NormedAddCommGroup (L2Line F ζ hζ U R P H) :=
    instNormedAddCommGroupL2Line F ζ hζ U R P H
  letI : NormedSpace ℂ (L2Line F ζ hζ U R P H) :=
    instNormedSpaceL2Line F ζ hζ U R P H
  letI : TopologicalSpace (L2Line F ζ hζ U R P H) :=
    (instNormedAddCommGroupL2Line F ζ hζ U R P H).toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let N : Submodule ℂ W := nullSections F ζ hζ U R P H
  let L : W →ₗ[ℂ] Lp ℂ 2 (measure a) := {
    toFun := fun s => (scalar_memLp a s).toLp (scalar s a)
    map_add' := by
      intro s t
      apply Lp.ext
      filter_upwards [(scalar_memLp a (s+t)).coeFn_toLp,
        (scalar_memLp a s).coeFn_toLp, (scalar_memLp a t).coeFn_toLp,
        Lp.coeFn_add ((scalar_memLp a s).toLp _) ((scalar_memLp a t).toLp _)] with x h1 h2 h3 h4
      rw [h1, h4]
      simp only [Pi.add_apply, h2, h3]
      simp [scalar, KPContActualSectorTestDifferentialDescent.liftExtension,
        sectionFields, KPContCotangentActualGenuineTwistIsotropy.isotropyChart,
        KPContSectorSmoothFramesSupport.liftCoefficient, LiftedChart.coefficient, map_add]
      split_ifs <;> simp
    map_smul' := by
      intro c s
      apply Lp.ext
      filter_upwards [(scalar_memLp a (c • s)).coeFn_toLp,
        (scalar_memLp a s).coeFn_toLp,
        Lp.coeFn_smul c ((scalar_memLp a s).toLp _)] with x h1 h2 h3
      simp only [RingHom.id_apply]
      rw [h1, h3]
      simp only [Pi.smul_apply, h2]
      simp [scalar, KPContActualSectorTestDifferentialDescent.liftExtension,
        sectionFields, KPContCotangentActualGenuineTwistIsotropy.isotropyChart,
        KPContSectorSmoothFramesSupport.liftCoefficient, LiftedChart.coefficient, map_smul] }
  have hNL : N ≤ LinearMap.ker L := by
    intro s hs
    have hm : mk F ζ hζ U R P H s = mk F ζ hζ U R P H 0 := by
      apply (mk_eq_mk_iff F ζ hζ U R P H s 0).mpr
      change squaredNorm F ζ hζ U R P H s.val =ᵐ[_] 0 at hs
      simpa only [Submodule.coe_zero, sub_zero] using hs
    change L s = 0
    apply Lp.ext
    have hz : scalar (0 : W) a = 0 := by
      funext x
      simp [scalar, KPContActualSectorTestDifferentialDescent.liftExtension,
        sectionFields, KPContCotangentActualGenuineTwistIsotropy.isotropyChart,
        KPContSectorSmoothFramesSupport.liftCoefficient, LiftedChart.coefficient]
    filter_upwards [(scalar_memLp a s).coeFn_toLp,
      scalar_ae_of_mk_eq_measure a s 0 hm, Lp.coeFn_zero ℂ 2 (measure a)] with x h1 h2 h3
    exact h1.trans (h2.trans (by simpa [hz] using h3.symm))
  let QL : L2Line F ζ hζ U R P H →ₗ[ℂ] Lp ℂ 2 (measure a) :=
    @Submodule.liftQ ℂ W inferInstance inferInstance inferInstance N
      ℂ (Lp ℂ 2 (measure a)) inferInstance inferInstance inferInstance (RingHom.id ℂ) L hNL
  obtain ⟨C, hC, hb⟩ := scalar_norm_bound a
  have hbound : ∀ v, ‖QL v‖ ≤ C * ‖v‖ := by
    intro v
    obtain ⟨s, rfl⟩ := @Submodule.mkQ_surjective ℂ W inferInstance inferInstance inferInstance N v
    exact hb s
  let QC := QL.mkContinuous C hbound
  refine ⟨QC.comp (sectorLineIsometry F ζ hζ U R P H).toContinuousLinearEquiv.toContinuousLinearMap, ?_⟩
  intro u s hs
  change QC (sectorLineIsometry F ζ hζ U R P H u) =ᵐ[measure a] scalar s a
  rw [hs]
  exact (scalar_memLp a s).coeFn_toLp

end DedekindZetaZeroFree.KPContActualSectorBallRestriction

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.GenuineSectors.WeightedScalarBallRestriction
section






noncomputable section
open scoped Classical NumberField
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContActualSectorBallRestriction

attribute [local instance 2000]
  KPContSectorQuotientRelationsComparison.instMeasurableSpaceRawXU

open KPContActualSectorSmoothTestModules KPContSectorLineL2Isometry
open KPContActualSectorChartEquivariantInputs KPContLocalNorm
open KPContCotangentOverlapRationalBranches KPContCotangentActualOverlap
open KPContActualSectorCoordinateNullEquivalence

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}

abbrev BallInside (a : ActualChart (U := U) (H := H)) (B : LocalBall (3 * d F)) : Prop :=
  KPContActualSectorCoordinateNullEquivalence.BallInside a B

abbrev BallL2 {n : ℕ} (B : LocalBall n) := KPContLocalNorm.BallL2 B

theorem weight_positive_lower (a : ActualChart (U := U) (H := H)) (B : LocalBall (3 * d F))
    (hB : BallInside a B) : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ closure B.carrier, c ≤ weight a x := by
  have hs : closure B.carrier ⊆ chart a := hB.2
  have hc : ContinuousOn (weight a) (closure B.carrier) :=
    (scalarData a).smooth_weight.continuousOn.mono hs
  have hn : (closure B.carrier).Nonempty :=
    ⟨B.center, subset_closure (Metric.mem_ball_self B.radius_pos)⟩
  obtain ⟨p, hp, hmin⟩ := hB.1.exists_isMinOn hn hc
  exact ⟨weight a p, (scalarData a).positive_weight p (hs hp), fun x hx => hmin hx⟩
theorem ball_measure_le_weighted (a : ActualChart (U := U) (H := H)) (B : LocalBall (3 * d F))
    (hB : BallInside a B) (c : ℝ) (hc : 0 < c)
    (hl : ∀ x ∈ closure B.carrier, c ≤ weight a x) :
    volume.restrict B.carrier ≤ (ENNReal.ofReal c)⁻¹ • measure a := by
  have hs : B.carrier ⊆ chart a := fun x hx => hB.2 (subset_closure hx)
  have hlow : ENNReal.ofReal c • volume.restrict B.carrier ≤ measure a := by
    rw [← withDensity_const]
    calc
      (volume.restrict B.carrier).withDensity (fun _ => ENNReal.ofReal c) ≤
          (volume.restrict B.carrier).withDensity (fun x => ENNReal.ofReal (weight a x)) := by
        apply withDensity_mono
        filter_upwards [ae_restrict_mem (Metric.isOpen_ball.measurableSet)] with x hx
        exact ENNReal.ofReal_le_ofReal (hl x (subset_closure hx))
      _ ≤ measure a := by
        change (volume.restrict B.carrier).withDensity _ ≤
          (volume.restrict (chart a)).withDensity _
        apply Measure.le_iff.mpr
        intro E hE
        rw [withDensity_apply _ hE, withDensity_apply _ hE]
        exact lintegral_mono' (Measure.restrict_mono le_rfl (Measure.restrict_mono hs le_rfl)) le_rfl
  have hi : (ENNReal.ofReal c)⁻¹ • (ENNReal.ofReal c • volume.restrict B.carrier) ≤
      (ENNReal.ofReal c)⁻¹ • measure a := by gcongr
  simpa [smul_smul, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hc).ne'
    ENNReal.ofReal_ne_top] using hi

variable {α : Type*} [MeasurableSpace α] {μ ν : Measure α} {c : ENNReal}
def lpRestrictionOfMeasureLeSMul (hc : c ≠ ⊤) (h : μ ≤ c • ν) :
    Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μ := by
  let L := Lp.LpToLpOfMeasureLeSMul (E := ℂ) (p := 2) hc h
  refine { toFun := L, map_add' := L.map_add, map_smul' := ?_, cont := L.continuous }
  intro z f
  apply Lp.ext
  have habs : μ ≪ ν := Measure.absolutelyContinuous_of_le_smul h
  filter_upwards [Lp.coeFn_LpToLpOfMeasureLeSMul hc h (z • f),
    Lp.coeFn_LpToLpOfMeasureLeSMul hc h f,
    Lp.coeFn_smul z (L f), habs.ae_eq (Lp.coeFn_smul z f)] with x h1 h2 h3 h4
  change L (z • f) x = (z • L f) x
  change L f x = f x at h2
  change (z • L f) x = z • L f x at h3
  change (z • f) x = z • f x at h4
  rw [h1, h3, h2, h4]
theorem lpRestrictionOfMeasureLeSMul_ae (hc : c ≠ ⊤) (h : μ ≤ c • ν) (f : Lp ℂ 2 ν) :
    lpRestrictionOfMeasureLeSMul hc h f =ᵐ[μ] f :=
  Lp.coeFn_LpToLpOfMeasureLeSMul hc h f

theorem ball_measure_domination (a : ActualChart (U := U) (H := H))
    (B : LocalBall (3 * d F)) (hB : BallInside a B) :
    ∃ c : ENNReal, c ≠ ⊤ ∧ volume.restrict B.carrier ≤ c • measure a := by
  obtain ⟨r, hr, hl⟩ := weight_positive_lower a B hB
  exact ⟨(ENNReal.ofReal r)⁻¹, ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hr).ne',
    ball_measure_le_weighted a B hB r hr hl⟩

def weightedBall (a : ActualChart (U := U) (H := H)) (B : LocalBall (3 * d F))
    (hB : BallInside a B) : Lp ℂ 2 (measure a) →L[ℂ] BallL2 B :=
  let h := ball_measure_domination a B hB
  lpRestrictionOfMeasureLeSMul h.choose_spec.1 h.choose_spec.2

theorem weightedBall_ae (a : ActualChart (U := U) (H := H)) (B : LocalBall (3 * d F))
    (hB : BallInside a B) (f : Lp ℂ 2 (measure a)) :
    weightedBall a B hB f =ᵐ[volume.restrict B.carrier] f :=
  lpRestrictionOfMeasureLeSMul_ae _ _ f

theorem ball_absolutelyContinuous_weighted (a : ActualChart (U := U) (H := H))
    (B : LocalBall (3 * d F)) (hB : BallInside a B) :
    volume.restrict B.carrier ≪ measure a := by
  obtain ⟨c, _, hc⟩ := ball_measure_domination a B hB
  exact Measure.absolutelyContinuous_of_le_smul hc

theorem weightedBall_ae_of_ae (a : ActualChart (U := U) (H := H))
    (B : LocalBall (3 * d F)) (hB : BallInside a B)
    (f : Lp ℂ 2 (measure a)) (g : Space (3 * d F) → ℂ)
    (hfg : f =ᵐ[measure a] g) :
    weightedBall a B hB f =ᵐ[volume.restrict B.carrier] g :=
  (weightedBall_ae a B hB f).trans ((ball_absolutelyContinuous_weighted a B hB).ae_eq hfg)

def scalarProducer (a : ActualChart (U := U) (H := H)) :
    KPContSectorClosedLpSubspace.H F ζ hζ R U →L[ℂ] Lp ℂ 2 (measure a) :=
  (scalarProducer_exists a).choose

theorem scalarProducer_spec (a : ActualChart (U := U) (H := H))
    (u : KPContSectorClosedLpSubspace.H F ζ hζ R U)
    (s : BorelL2Sections F ζ hζ U R P H)
    (hs : sectorLineIsometry F ζ hζ U R P H u = mk F ζ hζ U R P H s) :
    scalarProducer a u =ᵐ[measure a] fun x => scalar s a x :=
  (scalarProducer_exists a).choose_spec u s hs

def scalarBall (a : ActualChart (U := U) (H := H)) (B : LocalBall (3 * d F))
    (hB : BallInside a B) : KPContSectorClosedLpSubspace.H F ζ hζ R U →L[ℂ] BallL2 B :=
  (weightedBall a B hB).comp (scalarProducer a)

theorem scalarBall_ae (a : ActualChart (U := U) (H := H)) (B : LocalBall (3 * d F))
    (hB : BallInside a B) (u : KPContSectorClosedLpSubspace.H F ζ hζ R U)
    (s : BorelL2Sections F ζ hζ U R P H)
    (hs : sectorLineIsometry F ζ hζ U R P H u = mk F ζ hζ U R P H s) :
    (fun x => scalarBall a B hB u x) =ᵐ[volume.restrict B.carrier]
      (fun x => scalar s a x) := by
  rw [scalarBall, ContinuousLinearMap.comp_apply]
  exact weightedBall_ae_of_ae a B hB _ _ (scalarProducer_spec a u s hs)

end DedekindZetaZeroFree.KPContActualSectorBallRestriction

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.GenuineSectors.CoordinateBallRestriction
section






noncomputable section
open scoped Classical NumberField
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContActualSectorBallRestriction

attribute [local instance 2000]
  KPContSectorQuotientRelationsComparison.instMeasurableSpaceRawXU

open KPContActualSectorSmoothTestModules KPContActualSectorTestDifferentialDescent
open KPContActualCotangentMeasurableFamilies
open KPContActualSectorChartEquivariantInputs KPContLocalNorm
open KPContCotangentOverlapRationalBranches KPContCotangentActualOverlap
open KPContActualSectorCoordinateNullEquivalence

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}

open KPContActualCotangentPieceHilbertSum KPContActualCotangentChartRestriction
open KPContCotangentActualGenuineTwistIsotropy

namespace CoordinateConstruction
variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  {μ : Measure α} {e : α → β}

omit [NormedSpace ℂ E] in
 theorem extendMem (he : MeasurableEmbedding e) (f : Lp E 2 μ) :
    MemLp (Function.extend e f 0) 2 (Measure.map e μ) := by
  rw [he.memLp_map_measure_iff]
  simpa only [Function.extend_comp he.injective] using Lp.memLp f

 def extendLinear (he : MeasurableEmbedding e) :
    Lp E 2 μ →ₗ[ℂ] Lp E 2 (Measure.map e μ) where
  toFun f := (extendMem he f).toLp (Function.extend e f 0)
  map_add' f g := by
    apply Lp.ext
    apply he.ae_map_iff.mpr
    have hp (f : Lp E 2 μ) : ∀ᵐ x ∂μ,
        (extendMem he f).toLp (Function.extend e f 0) (e x) = f x := by
      have hh := (extendMem he f).coeFn_toLp
      rw [Filter.EventuallyEq, he.ae_map_iff] at hh
      filter_upwards [hh] with x hx
      exact hx.trans (congrFun (Function.extend_comp he.injective f 0) x)
    have ha := Lp.coeFn_add ((extendMem he f).toLp _) ((extendMem he g).toLp _)
    rw [Filter.EventuallyEq, he.ae_map_iff] at ha
    filter_upwards [hp (f+g), hp f, hp g, ha, Lp.coeFn_add f g] with x h1 h2 h3 h4 h5
    simp only [h1, h4, Pi.add_apply, h2, h3, h5]
  map_smul' c f := by
    apply Lp.ext
    apply he.ae_map_iff.mpr
    have hp (f : Lp E 2 μ) : ∀ᵐ x ∂μ,
        (extendMem he f).toLp (Function.extend e f 0) (e x) = f x := by
      have hh := (extendMem he f).coeFn_toLp
      rw [Filter.EventuallyEq, he.ae_map_iff] at hh
      filter_upwards [hh] with x hx
      exact hx.trans (congrFun (Function.extend_comp he.injective f 0) x)
    have hs := Lp.coeFn_smul c ((extendMem he f).toLp _)
    rw [Filter.EventuallyEq, he.ae_map_iff] at hs
    filter_upwards [hp (c • f), hp f, hs, Lp.coeFn_smul c f] with x h1 h2 h3 h4
    simp only [RingHom.id_apply, h1, h3, Pi.smul_apply, h2, h4]

 def extendCLM (he : MeasurableEmbedding e) :
    Lp E 2 μ →L[ℂ] Lp E 2 (Measure.map e μ) :=
  (extendLinear he).mkContinuous 1 (by
    intro f
    change ‖(extendMem he f).toLp _‖ ≤ 1 * ‖f‖
    rw [Lp.norm_toLp, he.eLpNorm_map_measure,
      Function.extend_comp he.injective, ← Lp.norm_def]
    simp)
end CoordinateConstruction

variable (a : ActualChart (U := U) (H := H))

 def emb (y : a.domain) := fromActual (ζ := ζ) (hζ := hζ) y.val
 def actualEquiv : EuclideanSpace ℝ (Fin (3 * d F)) ≃ᵐ
    KPCuspGenuineMonodromy.SymmetricSpace F where
  toFun := toActual (ζ := ζ) (hζ := hζ)
  invFun := fromActual (ζ := ζ) (hζ := hζ)
  left_inv x := by
    unfold fromActual toActual
    have hh : ∀ y : KPContCotangentActualOverlap.M F, labeledAInv (placeEquiv F ζ hζ) (labeledA (placeEquiv F ζ hζ) y) = y := by
      intro y; apply PiLp.ext; intro k; simp [labeledAInv, labeledA]
    rw [hh, LinearIsometryEquiv.apply_symm_apply]
  right_inv y := by
    simp only [toActual, fromActual, LinearIsometryEquiv.symm_apply_apply]
    funext k
    simp [labeledA, labeledAInv]
  measurable_toFun := by
    change Measurable (toActual (ζ := ζ) (hζ := hζ))
    apply Continuous.measurable
    unfold toActual labeledA
    fun_prop
  measurable_invFun := by
    change Measurable (fromActual (ζ := ζ) (hζ := hζ))
    apply Continuous.measurable
    unfold fromActual labeledAInv
    fun_prop
 theorem emb_meas : MeasurableEmbedding (emb a) :=
  (actualEquiv (ζ := ζ) (hζ := hζ)).symm.measurableEmbedding.comp
    (MeasurableEmbedding.subtype_coe a.domain_open.measurableSet)
 def flatLp : Lp (E F) 2 a.liftedMeasure →L[ℂ] Lp (E F) 2 (measure a) := by
  have hm : Measure.map (emb a) a.liftedMeasure = measure a :=
    lifted_measure_transport (a := a)
  exact hm ▸ CoordinateConstruction.extendCLM (emb_meas a)
private theorem flatLp_pull (f : Lp (E F) 2 a.liftedMeasure) :
    (fun y => flatLp a f (emb a y)) =ᵐ[a.liftedMeasure] f := by
  have hm := lifted_measure_transport (a := a)
  have hp : ∀ (ν : Measure (Space (3*d F))) (hm : Measure.map (emb a) a.liftedMeasure = ν),
      (fun y => (hm ▸ CoordinateConstruction.extendCLM (emb_meas a)) f (emb a y)) =ᵐ[a.liftedMeasure] f := by
    intro ν hm
    subst ν
    have h := (CoordinateConstruction.extendMem (emb_meas a) f).coeFn_toLp
    rw [Filter.EventuallyEq, (emb_meas a).ae_map_iff] at h
    filter_upwards [h] with y hy
    exact hy.trans (congrFun (Function.extend_comp (emb_meas a).injective f 0) y)
  exact hp _ hm
 def cotangentFlat : KPContActualSectorCotangentL2.V F ζ hζ U R P H →L[ℂ]
    Lp (E F) 2 (measure a) :=
  (flatLp a).comp ((Q a).subtypeL.comp
    (res (KPContActualSectorCotangentL2.chosenCover F ζ hζ U R P H) a))
private theorem cotangentFlat_pull (v : KPContActualSectorCotangentL2.V F ζ hζ U R P H)
    (r : SquareFiniteFamily (U := U) (H := H))
    (hr : KPContActualSectorCotangentL2.ofFamily F ζ hζ U R P H r = v) :
    (fun y => cotangentFlat a v (emb a y)) =ᵐ[a.liftedMeasure] localCoefficient a r.val := by
  have h := flatLp_pull a ((res (KPContActualSectorCotangentL2.chosenCover F ζ hζ U R P H) a v).val)
  refine h.trans ?_
  apply res_represented
  symm
  change (KPContActualSectorCotangentL2.intrinsicClass F ζ hζ U R P H) v = toAeQuotient r
  rw [← hr]
  exact (KPContActualSectorCotangentL2.intrinsicClass F ζ hζ U R P H).apply_symm_apply _

 def decodeIndex (j : Fin (3*d F)) : Fin (d F) × Fin 3 :=
  let ik := (coefficientIndex (F := F)).symm j
  (ik.1, ![1,2,0] ik.2)
 def decodeFactor (j : Fin (3*d F)) (x : Space (3*d F)) : ℂ :=
  let ik := (coefficientIndex (F := F)).symm j
  if ik.2 = 2 then 1 else (Real.exp (-((baseReindex (F := F)).symm x) (ik.1,2)) : ℂ)
private theorem decode_cont (j : Fin (3*d F)) : Continuous (decodeFactor (F := F) j) := by
  unfold decodeFactor
  dsimp only
  split_ifs <;> fun_prop
private theorem decoder_eq (W : Family (U := U) (H := H)) (x : Space (3*d F)) (j : Fin (3*d F)) :
    coordinateW W a x j = decodeFactor j x *
      (liftExtension a (coefficient W a) ((baseReindex (F := F)).symm x)) (decodeIndex j) := by
  generalize hk : (coefficientIndex (F := F)).symm j = ik
  obtain ⟨i,k⟩ := ik
  fin_cases k <;> simp [coordinateW, decodeFactor, decodeIndex, hk]
 def coordFlat (j : Fin (3*d F)) : KPContActualSectorCotangentL2.V F ζ hζ U R P H →L[ℂ]
    Lp ℂ 2 (measure a) :=
  ((PiLp.proj 2 (fun _ : Fin (d F) × Fin 3 => ℂ) (decodeIndex (F := F) j)).compLpL 2 (measure a)).comp (cotangentFlat a)
private theorem coordFlat_ae (j : Fin (3*d F)) (v : KPContActualSectorCotangentL2.V F ζ hζ U R P H)
    (r : SquareFiniteFamily (U := U) (H := H))
    (hr : KPContActualSectorCotangentL2.ofFamily F ζ hζ U R P H r = v) :
    (fun y => coordFlat a j v (emb a y)) =ᵐ[a.liftedMeasure]
      (fun y => localCoefficient a r.val y (decodeIndex j)) := by
  have hp := (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin (d F) × Fin 3 => ℂ) (decodeIndex (F := F) j)).coeFn_compLpL (cotangentFlat a v)
  have hmap : Measure.map (emb a) a.liftedMeasure = measure a := lifted_measure_transport (a := a)
  have hp' : ∀ᵐ y ∂a.liftedMeasure, coordFlat a j v (emb a y) = cotangentFlat a v (emb a y) (decodeIndex j) := by
    have hh : ∀ᵐ x ∂Measure.map (emb a) a.liftedMeasure,
        coordFlat a j v x = cotangentFlat a v x (decodeIndex j) := by
      simpa only [emb, hmap, coordFlat, ContinuousLinearMap.comp_apply, PiLp.proj_apply,
        Filter.EventuallyEq] using hp
    exact (emb_meas a).ae_map_iff.mp hh
  filter_upwards [hp', cotangentFlat_pull a v r hr] with y h1 h2
  rw [h1,h2]
 theorem factor_bound (B : LocalBall (3*d F)) (hB : BallInside a B) (j : Fin (3*d F)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂volume.restrict B.carrier, ‖decodeFactor (F := F) j x‖ ≤ C := by
  obtain ⟨C,hC⟩ := hB.1.bddAbove_image ((decode_cont j).norm.continuousOn)
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  filter_upwards [ae_restrict_mem (Metric.isOpen_ball.measurableSet)] with x hx
  exact (hC ⟨x, subset_closure hx, rfl⟩).trans (le_max_left _ _)

 theorem factorMem (B : LocalBall (3*d F)) (hB : BallInside a B) (j : Fin (3*d F))
    (f : BallL2 B) : MemLp (fun x => decodeFactor j x * f x) 2 (volume.restrict B.carrier) := by
  obtain ⟨C,hC,hb⟩ := factor_bound a B hB j
  have hm : AEStronglyMeasurable (decodeFactor (F := F) j) (volume.restrict B.carrier) :=
    (decode_cont (F := F) j).measurable.aestronglyMeasurable
  have htop := memLp_top_of_bound (hm : AEStronglyMeasurable _ (volume.restrict B.carrier)) C hb
  exact htop.mul (Lp.memLp f)
 def factorLinear (B : LocalBall (3*d F)) (hB : BallInside a B) (j : Fin (3*d F)) :
    BallL2 B →ₗ[ℂ] BallL2 B where
  toFun f := (factorMem a B hB j f).toLp (fun x => decodeFactor j x * f x)
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(factorMem a B hB j (f+g)).coeFn_toLp,
      (factorMem a B hB j f).coeFn_toLp, (factorMem a B hB j g).coeFn_toLp,
      Lp.coeFn_add f g,
      Lp.coeFn_add ((factorMem a B hB j f).toLp _) ((factorMem a B hB j g).toLp _)] with x h1 h2 h3 h4 h5
    simp only [h1,h5,Pi.add_apply,h2,h3,h4,mul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(factorMem a B hB j (c • f)).coeFn_toLp,
      (factorMem a B hB j f).coeFn_toLp, Lp.coeFn_smul c f,
      Lp.coeFn_smul c ((factorMem a B hB j f).toLp _)] with x h1 h2 h3 h4
    simp only [RingHom.id_apply,h1,h4,Pi.smul_apply,h2,h3,smul_eq_mul,mul_left_comm]
 def factorCLM (B : LocalBall (3*d F)) (hB : BallInside a B) (j : Fin (3*d F)) :
    BallL2 B →L[ℂ] BallL2 B := by
  let C := (factor_bound a B hB j).choose
  have hC := (factor_bound a B hB j).choose_spec.1
  have hb := (factor_bound a B hB j).choose_spec.2
  refine (factorLinear a B hB j).mkContinuous C ?_
  intro f
  change ‖(factorMem a B hB j f).toLp _‖ ≤ C * ‖f‖
  rw [Lp.norm_toLp, Lp.norm_def]
  have hm := (factorMem a B hB j f).aestronglyMeasurable
  have hh : eLpNorm (fun x => decodeFactor j x * f x) 2 (volume.restrict B.carrier) ≤
      ENNReal.ofReal C * eLpNorm f 2 (volume.restrict B.carrier) := by
    calc _ ≤ eLpNorm (fun x => (C : ℂ) * f x) 2 (volume.restrict B.carrier) := by
           apply eLpNorm_mono_ae hm
           filter_upwards [hb] with x hx
           rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hC]
           exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
         _ = _ := by
           change eLpNorm ((C : ℂ) • (fun x => f x)) 2 (volume.restrict B.carrier) = _
           rw [eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real,
             Real.norm_eq_abs, abs_of_nonneg hC]
  have hfin := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := C)) (Lp.memLp f).eLpNorm_ne_top
  have hr := ENNReal.toReal_mono hfin hh
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (show 0 ≤ C from hC)] at hr
  exact hr
private theorem factorCLM_ae (B : LocalBall (3*d F)) (hB : BallInside a B) (j : Fin (3*d F))
    (f : BallL2 B) : factorCLM a B hB j f =ᵐ[volume.restrict B.carrier]
      (fun x => decodeFactor j x * f x) := by
  exact (factorMem a B hB j f).coeFn_toLp

 def completeBall (B : LocalBall (3*d F)) (hB : BallInside a B) (j : Fin (3*d F)) :
    KPContActualSectorCotangentL2.V F ζ hζ U R P H →L[ℂ] BallL2 B :=
  (factorCLM a B hB j).comp ((weightedBall a B hB).comp (coordFlat a j))
private theorem completeBall_ae (B : LocalBall (3*d F)) (hB : BallInside a B) (j : Fin (3*d F))
    (v : KPContActualSectorCotangentL2.V F ζ hζ U R P H)
    (r : SquareFiniteFamily (U := U) (H := H))
    (hr : KPContActualSectorCotangentL2.ofFamily F ζ hζ U R P H r = v) :
    (fun x => completeBall a B hB j v x) =ᵐ[volume.restrict B.carrier]
      (fun x => coordinateW r.val a x j) := by
  have hc := coordFlat_ae a j v r hr
  have hg : ∀ᵐ x ∂measure a, decodeFactor j x * coordFlat a j v x = coordinateW r.val a x j := by
    have hm : Measure.map (emb a) a.liftedMeasure = measure a := lifted_measure_transport (a := a)
    apply Eq.mp (congrArg (fun μ => ∀ᵐ x ∂μ, decodeFactor j x * coordFlat a j v x = coordinateW r.val a x j) hm)
    apply (emb_meas a).ae_map_iff.mpr
    filter_upwards [hc] with y hy
    rw [hy, decoder_eq]
    have he : (baseReindex (F := F)).symm (emb a y) = (coordinates a y).val := by
      simp only [emb,fromActual,coordinates, LinearIsometryEquiv.symm_apply_apply]
    rw [he]
    simp only [liftExtension, dite_eq_left (coordinates a y).property, localCoefficient]
  obtain ⟨c,hc0,hdom⟩ := ball_measure_domination a B hB
  have habs : volume.restrict B.carrier ≪ measure a := Measure.absolutelyContinuous_of_le_smul hdom
  have hball := habs.ae_le hg
  have h1 := factorCLM_ae a B hB j (weightedBall a B hB (coordFlat a j v))
  have h2 := weightedBall_ae a B hB (coordFlat a j v)
  filter_upwards [h1,h2,hball] with x hx1 hx2 hx3
  change factorCLM a B hB j (weightedBall a B hB (coordFlat a j v)) x = _
  rw [hx1,hx2,hx3]

def coordinateBall (a : ActualChart (U := U) (H := H)) (B : LocalBall (3 * d F))
    (hB : BallInside a B) (j : Fin (3 * d F)) :
    KPContActualSectorCotangentL2.V F ζ hζ U R P H →L[ℂ] BallL2 B :=
  completeBall a B hB j

theorem coordinateBall_ae (a : ActualChart (U := U) (H := H)) (B : LocalBall (3 * d F))
    (hB : BallInside a B) (j : Fin (3 * d F))
    (v : KPContActualSectorCotangentL2.V F ζ hζ U R P H)
    (r : SquareFiniteFamily (U := U) (H := H))
    (hr : KPContActualSectorCotangentL2.ofFamily F ζ hζ U R P H r = v) :
    (fun x => coordinateBall a B hB j v x) =ᵐ[volume.restrict B.carrier]
      (fun x => coordinateW r.val a x j) := by
  exact completeBall_ae a B hB j v r hr

end DedekindZetaZeroFree.KPContActualSectorBallRestriction

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Kubota.RootGroups.ConjugatedFiniteLevel
section






noncomputable section
open scoped NumberField Classical Topology
open NumberField MeasureTheory
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.KPContinuation.ChamberOutgoingSource

theorem triple_mem_kernelLattice {F : Type} [Field F] [NumberField F]
    (S : Subgroup (KPCuspArithmetic.PGL2 F)) (D : KPCuspCharts.ParabolicData F S)
    (ρ : S →* rootsOfUnity 3 F) (x : D.L) :
    (3 : ℕ) • (x : F) ∈ KPCuspGenuineMonodromy.kernelLattice S D ρ := by
  refine ⟨D.L.nsmul_mem x.property 3, ?_⟩
  intro hx
  have he : (⟨3 • (x : F), hx⟩ : D.L) = 3 • x := Subtype.ext rfl
  rw [he]
  have hm : Multiplicative.ofAdd (3 • x) = (Multiplicative.ofAdd x) ^ 3 := rfl
  rw [hm, map_pow, map_pow]
  apply Subtype.ext
  exact (ρ (D.inclusion (Multiplicative.ofAdd x))).property

theorem small_conjugated_finite_root_level
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (U : CompactOpenLevel (KPFiniteCuspAtlas.FiniteCover F ζ hζ))
    (c : KPFiniteCuspAtlas.FiniteCover F ζ hζ) :
    ∃ K : AddSubgroup (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F),
      IsCompact (K : Set (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F)) ∧
      IsOpen (K : Set (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F)) ∧
      ∀ x : IsDedekindDomain.FiniteAdeleRing (𝓞 F) F, x ∈ K → c⁻¹ *
        KPMsResidualTailRestoration.SharpConstantTerm.FiberStability.finiteRoot F ζ hζ x * c ∈ U.toOpenSubgroup := by
  let n := KPMsResidualTailRestoration.SharpConstantTerm.FiberStability.finiteRoot F ζ hζ
  have hn : Continuous n :=
    KPMsResidualTailRestoration.SharpConstantTerm.FiberStability.finiteRoot_continuous F ζ hζ
  have hp : Continuous (fun x => c⁻¹ * n x * c) := (continuous_const.mul hn).mul continuous_const
  have hzero : c⁻¹ * n 0 * c = 1 := by
    simp [n, KPMsResidualTailRestoration.SharpConstantTerm.FiberStability.finiteRoot_zero]
  have hmem : (fun x => c⁻¹ * n x * c) ⁻¹' (U.toOpenSubgroup : Set _) ∈ 𝓝 0 := by
    apply hp.continuousAt.preimage_mem_nhds
    rw [hzero]
    exact U.toOpenSubgroup.isOpen.mem_nhds (U.toOpenSubgroup.one_mem)
  obtain ⟨K, hc, ho, hK⟩ := AdelicSeparation.finiteAdeles_compactOpen_basis_zero F _ hmem
  exact ⟨K, hc, ho, fun x hx => hK hx⟩

end DedekindZetaZeroFree.KPContinuation.ChamberOutgoingSource

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Lattices.Cusps.ParabolicTranslations
section






noncomputable section
open scoped NumberField MatrixGroups
namespace DedekindZetaZeroFree.KPContinuation.ChamberOutgoingSource
set_option backward.isDefEq.respectTransparency false

theorem mem_parabolicL_of_rationalUnipotent_mem {F : Type} [Field F] [NumberField F]
    (S : Subgroup (KPCuspArithmetic.PGL2 F)) (D : KPCuspCharts.ParabolicData F S)
    (r : F) (hr : KPChamberBruhatTwoCells.rationalUnipotent F r ∈ S) : r ∈ D.L := by
  let A : Matrix.GeneralLinearGroup (Fin 2) F :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, r; 0, 1] (by simp [Matrix.det_fin_two])
  let g : S := ⟨KPChamberBruhatTwoCells.rationalUnipotent F r, hr⟩
  have hA : Matrix.ProjGenLinGroup.mk A = (g : KPCuspArithmetic.PGL2 F) := rfl
  have hratio := D.ratioFormula g A hA (by simp [A])
  have h1 : D.ratio g = 1 := by
    apply Subtype.ext
    apply Units.ext
    simpa [A] using hratio.symm
  have hker : g ∈ D.ratio.ker := h1
  rw [← D.exact] at hker
  obtain ⟨x, hx⟩ := hker
  let y : D.L := Multiplicative.toAdd x
  have hi : Matrix.ProjGenLinGroup.mk A =
      (D.inclusion (Multiplicative.ofAdd y) : KPCuspArithmetic.PGL2 F) := by
    simpa [y, hx] using hA
  have hparam := (D.unipotentFormula y A hi).2.2
  have hy : r = (y : F) := by simpa [A] using hparam
  rw [hy]
  exact y.property

end DedekindZetaZeroFree.KPContinuation.ChamberOutgoingSource

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Lattices.FiniteAdeles.TripleCompactOpenSubgroup
section






noncomputable section
open scoped Classical NumberField Topology
open NumberField
namespace DedekindZetaZeroFree.KPContinuation.ChamberOutgoingSource
set_option backward.isDefEq.respectTransparency false
variable (F : Type) [Field F] [NumberField F]

theorem triple_finite_level (K : AddSubgroup (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F))
 (hc : IsCompact (K : Set (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F)))
 (ho : IsOpen (K : Set (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F))) :
 let K3 := K.map (nsmulAddMonoidHom 3)
 IsCompact (K3 : Set (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F)) ∧
 IsOpen (K3 : Set (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F)) ∧ K3 ≤ K ∧
 ∀ r:F, algebraMap F (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F) r ∈ K3 →
 ∃ r0:F, algebraMap F (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F) r0 ∈ K ∧ 3 • r0 = r := by
 dsimp only
 let A := IsDedekindDomain.FiniteAdeleRing (𝓞 F) F
 have he : (nsmulAddMonoidHom 3 : A →+ A) = DistribSMul.toAddMonoidHom A (3:A) := by
   ext x
   simp [smul_eq_mul]
 have h3 : IsUnit (3:A) := by
   have h : IsUnit (3:F) := isUnit_iff_ne_zero.mpr (by norm_num)
   convert h.map (algebraMap F A) using 1
   exact (map_ofNat (algebraMap F A) 3).symm
 have hh : IsHomeomorph (fun x : A => (3:A) • x) := h3.isHomeomorph_smul
 refine ⟨?_, ?_, ?_, ?_⟩
 · exact hc.image (continuous_id.nsmul 3)
 · change IsOpen ((nsmulAddMonoidHom 3) '' (K : Set A))
   rw [he]
   exact hh.isOpenMap _ ho
 · rintro x ⟨y,hy,rfl⟩
   exact K.nsmul_mem hy 3
 · intro r hr
   obtain ⟨x,hx,hxr⟩ := hr
   refine ⟨(3:F)⁻¹ * r, ?_, ?_⟩
   · have hinv : algebraMap F A (3:F)⁻¹ * (3:A) = 1 := by
       rw [← map_ofNat (algebraMap F A) 3, ← map_mul]
       norm_num
     rw [map_mul, ← hxr]
     convert hx using 1
     simp only [nsmulAddMonoidHom_apply, nsmul_eq_mul]
     rw [← mul_assoc]
     have hn : (↑(3:ℕ) : A) = 3 := by norm_num
     rw [hn]
     change algebraMap F A (3:F)⁻¹ * (3:A) * x ∈ K ↔ x ∈ K
     rw [hinv, one_mul]
   · simp only [nsmul_eq_mul]
     norm_num only [Nat.cast_ofNat]
     field_simp
end DedekindZetaZeroFree.KPContinuation.ChamberOutgoingSource

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.Cusps.HorizontalTorusHaarPushforward
section







noncomputable section
open scoped NumberField Classical Topology
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.KPContinuation.ChamberOutgoingSource
variable (F : Type) [Field F] [NumberField F]

def mixedToHorizontal : mixedEmbedding.mixedSpace F →+ KPCuspCharts.Horizontal F where
  toFun x := fun i => x.2 ((Fintype.equivFin {w : InfinitePlace F // w.IsComplex}).symm i)
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem mixedToHorizontal_embedding (x : F) :
    mixedToHorizontal F (mixedEmbedding F x) = KPCuspCharts.embedding F x := rfl

theorem mixedToHorizontal_continuous : Continuous (mixedToHorizontal F) := by
  apply continuous_pi
  intro i
  change Continuous (fun x : mixedEmbedding.mixedSpace F => x.2 _)
  exact (continuous_apply _).comp continuous_snd

theorem mixedToHorizontal_surjective : Function.Surjective (mixedToHorizontal F) := by
  intro y
  refine ⟨(fun _ => 0, fun w => y ((Fintype.equivFin {w : InfinitePlace F // w.IsComplex}) w)), ?_⟩
  ext i
  simp [mixedToHorizontal]

variable (K : AddSubgroup (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F))
variable (L : AddSubgroup F)
variable (h : (finiteLevelLattice K).toAddSubgroup ≤
  (KPCuspCharts.translationLattice F L).comap (mixedToHorizontal F))

def mixedHorizontalQuotientMap :
    mixedEmbedding.mixedSpace F ⧸ (finiteLevelLattice K).toAddSubgroup →+
      KPCuspCharts.Torus F L :=
  QuotientAddGroup.map _ _ (mixedToHorizontal F) h

@[simp] theorem mixedHorizontalQuotientMap_mk (x : mixedEmbedding.mixedSpace F) :
    mixedHorizontalQuotientMap F K L h (QuotientAddGroup.mk x) =
      QuotientAddGroup.mk (mixedToHorizontal F x) := rfl

theorem mixedHorizontalQuotientMap_continuous :
    Continuous (mixedHorizontalQuotientMap F K L h) := by
  apply (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr
  exact QuotientAddGroup.continuous_mk.comp (mixedToHorizontal_continuous F)

theorem mixedHorizontalQuotientMap_surjective :
    Function.Surjective (mixedHorizontalQuotientMap F K L h) := by
  apply QuotientAddGroup.map_surjective_of_surjective
  exact QuotientAddGroup.mk_surjective.comp (mixedToHorizontal_surjective F)

theorem mixedHorizontalQuotientMap_probabilityHaar
    [BorelSpace (mixedEmbedding.mixedSpace F ⧸ (finiteLevelLattice K).toAddSubgroup)]
    [BorelSpace (KPCuspCharts.Torus F L)]
    [LocallyCompactSpace (KPCuspCharts.Torus F L)]
    (ν : Measure (mixedEmbedding.mixedSpace F ⧸ (finiteLevelLattice K).toAddSubgroup))
    [ν.IsAddHaarMeasure] [IsProbabilityMeasure ν]
    (μ : Measure (KPCuspCharts.Torus F L)) [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] :
    Measure.map (mixedHorizontalQuotientMap F K L h) ν = μ := by
  have hc := mixedHorizontalQuotientMap_continuous F K L h
  letI : (Measure.map (mixedHorizontalQuotientMap F K L h) ν).IsAddHaarMeasure :=
    Measure.isAddHaarMeasure_map_of_isFiniteMeasure ν _ hc
      (mixedHorizontalQuotientMap_surjective F K L h)
  letI : IsProbabilityMeasure (Measure.map (mixedHorizontalQuotientMap F K L h) ν) :=
    (Measure.isProbabilityMeasure_map_iff hc.measurable.aemeasurable).mpr inferInstance
  exact Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure _ _

end DedekindZetaZeroFree.KPContinuation.ChamberOutgoingSource

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Torus.NormalizedFiniteCosetCovers
section






noncomputable section
open scoped NumberField Classical NNReal Topology
namespace DedekindZetaZeroFree.KPSpatialSmoothing
open KPGlobalTorusFunctionData KPGlobalTorusFiniteStagesCofinality

open _root_.DedekindZetaZeroFree.KPGlobalTorusBorelTwistCompatibility renaming finitePart_normal → finitePart_normal
private theorem normalized_shrink
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (D : KPMsRationalCompactCrossPairing.Iwasawa F ζ hζ) (J : FiniteLevel F ζ hζ) :
    ∃ J0 : FiniteLevel F ζ hζ,
      globalLevel F ζ hζ J0 ≤ globalLevel F ζ hζ J ∧
      ∀ (k : D.K) (j : globalLevel F ζ hζ J0),
        k.val⁻¹ * j.val * k.val ∈ globalLevel F ζ hζ J0 := by
  letI := finitePart_normal F ζ hζ
  letI := (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
  letI : CompactSpace D.K := isCompact_iff_compactSpace.mp D.compact
  let conj (k : D.K) : finitePart F ζ hζ →* finitePart F ζ hζ :=
    { toFun := fun u => ⟨k.val⁻¹ * u.val * k.val,
        Subgroup.Normal.conj_mem u.val u.property k.val⁻¹ |> (by simpa using ·)⟩
      map_one' := by apply Subtype.ext; simp
      map_mul' := by intros; apply Subtype.ext; change _ = _; simp [mul_assoc] }
  let V : Subgroup (finitePart F ζ hζ) :=
    ⨅ k : D.K, J.toOpenSubgroup.toSubgroup.comap (conj k)
  have hV (u : finitePart F ζ hζ) : u ∈ V ↔ ∀ k : D.K, conj k u ∈ J.toOpenSubgroup := by
    simp [V]
  have hn : ∀ᶠ u in nhds (1 : finitePart F ζ hζ), ∀ k : D.K, conj k u ∈ J.toOpenSubgroup := by
    have ht : ∀ᶠ u in nhds (1 : finitePart F ζ hζ), ∀ k ∈ (Set.univ : Set D.K), conj k u ∈ J.toOpenSubgroup := by
      apply isCompact_univ.eventually_forall_of_forall_eventually
      intro k _
      have hc : Continuous (fun p : finitePart F ζ hζ × D.K => conj p.2 p.1) := by
        apply Continuous.subtype_mk
        change Continuous (fun p : finitePart F ζ hζ × D.K => p.2.val⁻¹ * p.1.val * p.2.val)
        fun_prop
      exact hc.continuousAt.eventually (J.toOpenSubgroup.isOpen.mem_nhds (by change conj k 1 ∈ J.toOpenSubgroup; rw [map_one]; exact J.toOpenSubgroup.one_mem))
    simpa using ht
  have hVo : IsOpen (V : Set (finitePart F ζ hζ)) := by
    apply Subgroup.isOpen_of_mem_nhds (g := 1)
    change ∀ᶠ u in nhds (1 : finitePart F ζ hζ), u ∈ V
    simpa only [hV] using hn
  have hVJ : V ≤ J.toOpenSubgroup.toSubgroup := by
    intro u hu
    simpa [conj] using (hV u).mp hu 1
  let J0 : FiniteLevel F ζ hζ := ⟨⟨V, hVo⟩,
    J.isCompact.of_isClosed_subset (V.isClosed_of_isOpen hVo) hVJ⟩
  refine ⟨J0, Subgroup.map_mono hVJ, ?_⟩
  intro k j
  obtain ⟨u, hu, he⟩ := j.property
  change u.val = j.val at he
  rw [← he]
  refine ⟨conj k u, ?_, ?_⟩
  · apply (hV _).mpr
    intro l
    have ht := (hV u).mp hu (k * l)
    convert ht using 1
    apply Subtype.ext
    change l.val⁻¹ * (k.val⁻¹ * u.val * k.val) * l.val =
      (k.val * l.val)⁻¹ * u.val * (k.val * l.val)
    group
  · rfl
private theorem torus_cover
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (J : FiniteLevel F ζ hζ) :
    ∃ (n : ℕ) (r : Fin n → E F ζ hζ),
      ∀ t : E F ζ hζ, ∃ (i : Fin n) (h : (P0 F ζ hζ).H)
        (u : (globalLevel F ζ hζ J).comap (E F ζ hζ).subtype),
        t = h.val * r i * u.val := by
  let π := finiteTorusClassProjection F ζ hζ
  let pD := KPGlobalProductPolarizationCharacter.pD F ζ hζ
  let f : finiteTorusForClassLifts F ζ hζ →* finitePart F ζ hζ :=
    { toFun := fun t => ⟨t.val.val, t.property⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hf : Continuous f :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  let V := J.toOpenSubgroup.toSubgroup.comap f
  have hVo : IsOpen (V : Set (finiteTorusForClassLifts F ζ hζ)) :=
    J.toOpenSubgroup.isOpen.preimage hf
  let K := V.map π
  have hKo : IsOpen (K : Set (KPGlobalCubicIdelePairing.D F)) := by
    exact finiteTorusClassProjection_open_of_surjective F ζ hζ
      (finiteTorusClassProjection_surjective F ζ hζ) _ hVo
  let A := KPGlobalPrincipalCubicLagrangian.A F
  let M := A ⊔ K
  have hMo : IsOpen (M : Set (KPGlobalCubicIdelePairing.D F)) :=
    Subgroup.isOpen_mono le_sup_right hKo
  letI : CompactSpace (KPGlobalCubicIdelePairing.D F ⧸ A) :=
    KPGlobalPrincipalCubicLagrangian.principal_cocompact F ζ hζ
  let q := QuotientGroup.map A M (MonoidHom.id _) le_sup_left
  have hqc : Continuous q := by
    apply (QuotientGroup.isQuotientMap_mk A).continuous_iff.mpr
    exact QuotientGroup.continuous_mk
  have hqs : Function.Surjective q := by
    exact QuotientGroup.map_surjective_of_surjective A M (MonoidHom.id _)
      (QuotientGroup.mk'_surjective M) le_sup_left
  letI : CompactSpace (KPGlobalCubicIdelePairing.D F ⧸ M) := hqs.compactSpace hqc
  letI : DiscreteTopology (KPGlobalCubicIdelePairing.D F ⧸ M) :=
    QuotientGroup.discreteTopology hMo
  letI : Finite (KPGlobalCubicIdelePairing.D F ⧸ M) := finite_of_compact_of_discrete
  letI : Fintype (KPGlobalCubicIdelePairing.D F ⧸ M) := Fintype.ofFinite _
  let e := Fintype.equivFin (KPGlobalCubicIdelePairing.D F ⧸ M)
  let rep (x : KPGlobalCubicIdelePairing.D F ⧸ M) :=
    (QuotientGroup.mk'_surjective M x).choose
  let rr (i : Fin (Fintype.card (KPGlobalCubicIdelePairing.D F ⧸ M))) :=
    (finiteTorusClassProjection_surjective F ζ hζ (rep (e.symm i))).choose
  have hr (i) : π (rr i) = rep (e.symm i) :=
    (finiteTorusClassProjection_surjective F ζ hζ (rep (e.symm i))).choose_spec
  have hH : (P0 F ζ hζ).H = KPGlobalCenterRationalCharacter.R F ζ hζ := by
    have he := congrArg KPGlobalTorusFunctionData.Polarization.H
      (KPMsRationalCompactCrossPairing.actual_weyl_fibre F ζ hζ 0)
    exact he
  refine ⟨_, fun i => (rr i).val, ?_⟩
  intro t
  let i := e (QuotientGroup.mk' M (pD t))
  have hi : QuotientGroup.mk' M (π (rr i)) = QuotientGroup.mk' M (pD t) := by
    rw [hr]
    exact (QuotientGroup.mk'_surjective M (e.symm i)).choose_spec |>.trans (by simp [i])
  have hm : pD t / π (rr i) ∈ M := QuotientGroup.eq_iff_div_mem.mp hi.symm
  obtain ⟨a, ha, d, hd, had⟩ := Subgroup.mem_sup.mp hm
  obtain ⟨u, hu, hud⟩ := hd
  let uu : (globalLevel F ζ hζ J).comap (E F ζ hζ).subtype :=
    ⟨u.val, ⟨f u, hu, rfl⟩⟩
  let h := t * uu.val⁻¹ * (rr i).val⁻¹
  have hh : h ∈ KPGlobalCenterRationalCharacter.R F ζ hζ := by
    rw [KPGlobalCenterRationalCharacter.R_eq_principal_preimage]
    change pD h ∈ A
    have hp : pD h = a := by
      change pD (t * u.val⁻¹ * (rr i).val⁻¹) = a
      simp only [map_mul, map_inv]
      change pD t * (π u)⁻¹ * (π (rr i))⁻¹ = a
      rw [hud]
      have ht : pD t = (a * d) * π (rr i) := by
        rw [had]; simp [div_eq_mul_inv, mul_assoc]
      rw [ht]
      calc
        a * d * π (rr i) * d⁻¹ * (π (rr i))⁻¹ =
            a * (d * π (rr i) * d⁻¹ * (π (rr i))⁻¹) := by group
        _ = a := by rw [mul_comm d (π (rr i))]; simp [mul_assoc]
    rw [hp]
    exact ha
  refine ⟨i, ⟨h, hH.symm ▸ hh⟩, uu, ?_⟩
  change t = (t * uu.val⁻¹ * (rr i).val⁻¹) * (rr i).val * uu.val
  group

theorem actual_normalized_torus_finite_cover
    (F : Type) [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (D : KPMsRationalCompactCrossPairing.Iwasawa F ζ hζ)
    (J : FiniteLevel F ζ hζ) :
    ∃ (J0 : FiniteLevel F ζ hζ) (n : ℕ) (r : Fin n → E F ζ hζ),
      globalLevel F ζ hζ J0 ≤ globalLevel F ζ hζ J ∧
      (∀ (k : D.K) (j : globalLevel F ζ hζ J0),
        k.val⁻¹ * j.val * k.val ∈ globalLevel F ζ hζ J0) ∧
      (∀ t : E F ζ hζ, ∃ (i : Fin n) (h : (P0 F ζ hζ).H)
        (u : (globalLevel F ζ hζ J0).comap (E F ζ hζ).subtype),
        t = h.val * r i * u.val) := by
  obtain ⟨J0, hJ, hnorm⟩ := normalized_shrink F ζ hζ D J
  obtain ⟨n, r, hcover⟩ := torus_cover F ζ hζ J0
  exact ⟨J0, n, r, hJ, hnorm, hcover⟩

end DedekindZetaZeroFree.KPSpatialSmoothing

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Weil.Polarization.UnipotentSubgroupTopology
section






noncomputable section
open scoped NumberField Classical Topology NNReal
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.KPSpatialSmoothing
open KPGlobalTorusFunctionData
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing renaming inBorel → inBorel
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing renaming cToBorel → cToBorel
open _root_.DedekindZetaZeroFree.ActualBorelRetraction renaming projected_root → projected_root
open _root_.DedekindZetaZeroFree.ActualBorelRetraction renaming upper_entries → upper_entries
open _root_.DedekindZetaZeroFree.ActualBorelRetraction renaming upper → upper
open _root_.DedekindZetaZeroFree.ActualBorelRetraction renaming factor_torus → factor_torus
open _root_.DedekindZetaZeroFree.ActualBorelRetraction renaming factor → factor

set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

private theorem root_continuous : Continuous (KPGlobalTorusFunctionData.N F ζ hζ) := by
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
  exact hN

private theorem upper_preimage_zero (A : AdelicMatrixGroup F)
    (h : QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F) A ∈ ordinaryBorel F) :
    A 1 0 = 0 := by
  obtain ⟨B, hB, h10⟩ := h
  obtain ⟨z, hz⟩ := QuotientGroup.eq.mp hB
  have he : A = B * Matrix.GeneralLinearGroup.scalar (Fin 2) z := by
    change Matrix.GeneralLinearGroup.scalar (Fin 2) z = B⁻¹ * A at hz
    rw [hz]; group
  rw [he]
  simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.scalar, h10]

private theorem borel_closed : IsClosed (borel F ζ hζ : Set (G F ζ hζ)) := by
  have ho : IsClosed (ordinaryBorel F : Set (KPAdelicCoverRestrictedProduct.AdelicPGL2 F)) := by
    rw [← (QuotientGroup.isQuotientMap_mk
      (KPAdelicCoverRestrictedProduct.scalarSubgroup F)).isClosed_preimage]
    have he : (QuotientGroup.mk (s := KPAdelicCoverRestrictedProduct.scalarSubgroup F)) ⁻¹'
        (ordinaryBorel F : Set (KPAdelicCoverRestrictedProduct.AdelicPGL2 F)) =
        {A : AdelicMatrixGroup F | A 1 0 = 0} := by
      ext A
      exact ⟨upper_preimage_zero F A, fun h => ⟨A, rfl, h⟩⟩
    rw [he]
    exact isClosed_eq (by fun_prop) continuous_const
  exact ho.preimage
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.2.continuous

 def matrixX (A : AdelicMatrixGroup F) (h : A 1 0 = 0) : Adeles F :=
  ↑((KPGlobalTorusMatrixCertificates.diagonal_units A h).1.unit⁻¹) * A 0 1

private theorem matrixX_spec (A : AdelicMatrixGroup F) (h : A 1 0 = 0) :
    A 0 0 * matrixX F A h = A 0 1 := by
  let u := (KPGlobalTorusMatrixCertificates.diagonal_units A h).1.unit
  have hu : (u : Adeles F) = A 0 0 := (KPGlobalTorusMatrixCertificates.diagonal_units A h).1.unit_spec
  change A 0 0 * (↑u⁻¹ * A 0 1) = _
  rw [← hu, ← mul_assoc, Units.mul_inv, one_mul]

private theorem matrixX_formula (A : AdelicMatrixGroup F) (h : A 1 0 = 0) :
    matrixX F A h = A 1 1 * ((Matrix.GeneralLinearGroup.det A)⁻¹ : (Adeles F)ˣ).val * A 0 1 := by
  let u := (KPGlobalTorusMatrixCertificates.diagonal_units A h).1.unit
  let v := (KPGlobalTorusMatrixCertificates.diagonal_units A h).2.unit
  have hd : Matrix.GeneralLinearGroup.det A = u * v := by
    apply Units.ext
    simp [Matrix.det_fin_two, h, u, v, IsUnit.unit_spec]
  rw [hd]
  change (u⁻¹ : (Adeles F)ˣ).val * A 0 1 = _
  rw [← (KPGlobalTorusMatrixCertificates.diagonal_units A h).2.unit_spec]
  change _ = v.val * ((u * v)⁻¹).val * A 0 1
  simp [mul_inv_rev, ← mul_assoc]

private theorem matrixX_continuous :
    Continuous (fun A : {A : AdelicMatrixGroup F | A 1 0 = 0} => matrixX F A.val A.property) := by
  simp_rw [matrixX_formula]
  have hc (i j : Fin 2) : Continuous (fun A : {A : AdelicMatrixGroup F | A 1 0 = 0} => A.val i j) :=
    (Units.continuous_val.comp continuous_subtype_val).matrix_elem i j
  exact ((hc 1 1).mul (Units.continuous_coe_inv.comp
    (Matrix.GeneralLinearGroup.continuous_det.comp continuous_subtype_val))).mul (hc 0 1)

private theorem matrixX_same (A B : AdelicMatrixGroup F) (hA : A 1 0 = 0) (hB : B 1 0 = 0)
    (he : QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F) A =
      QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F) B) :
    matrixX F A hA = matrixX F B hB := by
  obtain ⟨z, hz⟩ := QuotientGroup.eq.mp he
  have heB : B = A * Matrix.GeneralLinearGroup.scalar (Fin 2) z := by
    change Matrix.GeneralLinearGroup.scalar (Fin 2) z = A⁻¹ * B at hz
    rw [hz]; group
  have hx : B 0 0 * matrixX F A hA = B 0 1 := by
    rw [heB]
    simp [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_scalar,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar]
    calc A 0 0 * ↑z * matrixX F A hA = (A 0 0 * matrixX F A hA) * ↑z := by ring
         _ = A 0 1 * ↑z := by rw [matrixX_spec]
  exact ((KPGlobalTorusMatrixCertificates.diagonal_units B hB).1.mul_left_cancel
    (hx.trans (matrixX_spec F B hB).symm))

 def ordinaryX (b : ordinaryBorel F) : Adeles F :=
  matrixX F (Classical.choose b.property) (Classical.choose_spec b.property).2

private theorem ordinaryX_formula (b : ordinaryBorel F) (A : AdelicMatrixGroup F)
    (he : QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F) A = b.val)
    (h : A 1 0 = 0) : ordinaryX F b = matrixX F A h :=
  matrixX_same F _ A _ h ((Classical.choose_spec b.property).1.trans he.symm)

private theorem ordinaryX_continuous : Continuous (ordinaryX F) := by
  let q : AdelicMatrixGroup F → KPAdelicCoverRestrictedProduct.AdelicPGL2 F :=
    QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F)
  let S : Set (KPAdelicCoverRestrictedProduct.AdelicPGL2 F) := ordinaryBorel F
  have hq : IsOpenQuotientMap q := QuotientGroup.isOpenQuotientMap_mk
    (N := KPAdelicCoverRestrictedProduct.scalarSubgroup F)
  apply (hq.restrictPreimage S).isQuotientMap.continuous_iff.mpr
  let u : (q ⁻¹' S) → {A : AdelicMatrixGroup F | A 1 0 = 0} :=
    fun A => ⟨A.val, upper_preimage_zero F A.val A.property⟩
  have he : (ordinaryX F) ∘ S.restrictPreimage q =
      (fun A : {A : AdelicMatrixGroup F | A 1 0 = 0} => matrixX F A.val A.property) ∘ u := by
    funext A
    exact ordinaryX_formula F _ _ rfl (u A).property
  rw [he]
  exact (matrixX_continuous F).comp (continuous_subtype_val.subtype_mk _)

 def coveredX (b : borel F ζ hζ) : Adeles F :=
  ordinaryX F ⟨KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ b.val, b.property⟩

private theorem coveredX_continuous : Continuous (coveredX F ζ hζ) :=
  (ordinaryX_continuous F).comp
    (((KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.2.continuous.comp
      continuous_subtype_val).subtype_mk _)

private theorem retraction_formula (b : borel F ζ hζ) :
    (ActualBorelRetraction.retraction F ζ hζ b).val = b.val * N F ζ hζ (-coveredX F ζ hζ b) := by
  obtain ⟨A, hA, h10⟩ := b.property
  have hx : coveredX F ζ hζ b = matrixX F A h10 :=
    ordinaryX_formula F _ A hA h10
  let x := coveredX F ζ hζ b
  have hm : b.val * N F ζ hζ (-x) ∈ E F ζ hζ := by
    refine ⟨A * upper F (-x), ?_, ?_, ?_⟩
    · simp only [map_mul, projected_root, hA]
    · simp [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
        upper_entries, h10]
    · have hspec : A 0 0 * x = A 0 1 := by change A 0 0 * coveredX F ζ hζ b = _; rw [hx]; exact matrixX_spec F A h10
      simp [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
        upper_entries, hspec]
  let t : E F ζ hζ := ⟨b.val * N F ζ hζ (-x), hm⟩
  have hb : b.val = t.val * N F ζ hζ x := by
    change b.val = (b.val * N F ζ hζ (-x)) * N F ζ hζ x
    rw [mul_assoc, ← N_add, neg_add_cancel]
    have h0 : N F ζ hζ 0 = 1 := (Nhom F ζ hζ).map_one
    rw [h0, mul_one]
  exact congrArg Subtype.val (factor_torus F ζ hζ b t x hb)

private theorem retraction_continuous : Continuous (ActualBorelRetraction.retraction F ζ hζ) := by
  letI : IsTopologicalGroup (G F ζ hζ) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
  apply Continuous.subtype_mk
  change Continuous (fun b : borel F ζ hζ => (ActualBorelRetraction.retraction F ζ hζ b).val)
  simp_rw [retraction_formula]
  exact continuous_subtype_val.mul ((root_continuous F ζ hζ).comp (coveredX_continuous F ζ hζ).neg)

theorem actual_HN_closed_character_continuous
    (F : Type) [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12) :
    IsClosed (actualC F ζ hζ : Set (G F ζ hζ)) ∧
      Continuous (actualChi F ζ hζ) := by
  have hB := borel_closed F ζ hζ
  have hr := retraction_continuous F ζ hζ
  have hin : IsClosed (inBorel F ζ hζ : Set (borel F ζ hζ)) :=
    (P0 F ζ hζ).closed.preimage hr
  have hC : IsClosed (actualC F ζ hζ : Set (G F ζ hζ)) := by
    unfold actualC
    rw [Subgroup.coe_map]
    exact hB.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.mp hin
  have hh : Continuous (actualHCoordinate F ζ hζ) := by
    apply Continuous.subtype_mk
    exact hr.comp (Continuous.subtype_mk continuous_subtype_val _)
  have hd : Continuous (fun t : E F ζ hζ =>
      (((delta F ζ hζ t : ℝ≥0) : ℝ))) := by
    have he : (fun t : E F ζ hζ => (((delta F ζ hζ t : ℝ≥0) : ℝ))) =
        (fun t => (((KPGlobalCenterRationalCharacter.nu F ζ hζ t : ℝ≥0) : ℝ)) ^ 6) := by
      funext t
      simp only [KPGlobalCenterRationalCharacter.nu, MonoidHom.comp_apply,
        KPGlobalCenterRationalCharacter.sixthPower, Units.coe_map,
        NNReal.rpowMonoidHom_apply, NNReal.coe_rpow]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (NNReal.coe_nonneg _)]
      norm_num
    rw [he]
    exact (NNReal.continuous_coe.comp (Units.continuous_val.comp
      (KPGlobalCenterRationalCharacter.nu_continuous F ζ hζ))).pow 6
  have hhalf : Continuous (deltaHalf F ζ hζ) :=
    Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp hd)
  have hv : Continuous (fun c : actualC F ζ hζ =>
      (actualChi F ζ hζ c : ℂ)) := by
    change Continuous (fun c : actualC F ζ hζ =>
      deltaHalf F ζ hζ (actualHCoordinate F ζ hζ c).val *
        ((P0 F ζ hζ).character (actualHCoordinate F ζ hζ c) : ℂ))
    exact (hhalf.comp (continuous_subtype_val.comp hh)).mul
      (Units.continuous_val.comp ((P0 F ζ hζ).character.continuous.comp hh))
  exact ⟨hC, Units.continuous_iff.mpr
    ⟨hv, hv.inv₀ (fun c => Units.ne_zero (actualChi F ζ hζ c))⟩⟩

end DedekindZetaZeroFree.KPSpatialSmoothing

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Torus.PolarizationFiniteLevelCovers
section







noncomputable section
open scoped NumberField Classical Topology NNReal
open Topology
namespace DedekindZetaZeroFree.KPSpatialSmoothing
open KPGlobalTorusFunctionData
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing renaming inBorel → inBorel

 theorem actual_cover_of_torus_cosets
    (F : Type) [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (D : KPMsRationalCompactCrossPairing.Iwasawa F ζ hζ)
    (J0 : FiniteLevel F ζ hζ) (n : ℕ) (r : Fin n → E F ζ hζ)
    (hnormal : ∀ (k : D.K) (j : globalLevel F ζ hζ J0),
      k.val⁻¹ * j.val * k.val ∈ globalLevel F ζ hζ J0)
    (htorus : ∀ t : E F ζ hζ, ∃ (i : Fin n) (h : (P0 F ζ hζ).H)
      (j : (globalLevel F ζ hζ J0).comap (torus F ζ hζ).subtype),
      t = h.val * r i * j.val) :
    ∀ g : G F ζ hζ, ∃ (i : Fin n) (h : (P0 F ζ hζ).H) (x : Adeles F)
      (k : D.K) (j : globalLevel F ζ hζ J0),
      g = (((h.val.val * N F ζ hζ x) * (r i).val) * k.val) * j.val := by
  intro g
  obtain ⟨t, x, k, hg⟩ := D.decomposition g
  obtain ⟨i, h, j, ht⟩ := htorus t
  let jg : globalLevel F ζ hζ J0 := ⟨j.val.val, j.property⟩
  let j' : globalLevel F ζ hζ J0 :=
    ⟨k.val⁻¹ * jg.val * k.val, hnormal k jg⟩
  let u : E F ζ hζ := r i * j.val
  let y : Adeles F := (p F ζ hζ u : Adeles F) * x
  have hc : u.val * N F ζ hζ x * u.val⁻¹ = N F ζ hζ y :=
    ActualBorelRetraction.torus_conjugates_root F ζ hζ u x
  have hu : u.val * N F ζ hζ x = N F ζ hζ y * u.val := by
    rw [← hc]; group
  refine ⟨i, h, y, k, j', ?_⟩
  rw [hg, ht]
  change ((h.val.val * (r i).val * j.val.val) * N F ζ hζ x) * k.val =
    (((h.val.val * N F ζ hζ y) * (r i).val) * k.val) *
      (k.val⁻¹ * j.val.val * k.val)
  calc
    _ = (h.val.val * (u.val * N F ζ hζ x)) * k.val := by
      change ((h.val.val * (r i).val * j.val.val) * N F ζ hζ x) * k.val =
        (h.val.val * (((r i).val * j.val.val) * N F ζ hζ x)) * k.val
      group
    _ = (h.val.val * (N F ζ hζ y * u.val)) * k.val := by rw [hu]
    _ = _ := by
      change (h.val.val * (N F ζ hζ y * ((r i).val * j.val.val))) * k.val =
        (((h.val.val * N F ζ hζ y) * (r i).val) * k.val) *
          (k.val⁻¹ * j.val.val * k.val)
      group

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

open _root_.DedekindZetaZeroFree.KPGlobalTorusBorelTwistCompatibility renaming finitePart_normal → finitePart_normal

 theorem compact_normalized_finite_core
    (D : KPMsRationalCompactCrossPairing.Iwasawa F ζ hζ)
    (J : FiniteLevel F ζ hζ) :
    ∃ J0 : FiniteLevel F ζ hζ,
      globalLevel F ζ hζ J0 ≤ globalLevel F ζ hζ J ∧
      ∀ (k : D.K) (j : globalLevel F ζ hζ J0),
        k.val⁻¹ * j.val * k.val ∈ globalLevel F ζ hζ J0 := by
  let := finitePart_normal F ζ hζ
  let : CompactSpace D.K := isCompact_iff_compactSpace.mp D.compact
  let L : Subgroup (finitePart F ζ hζ) :=
    ⨅ k : D.K, (J.toOpenSubgroup : Subgroup (finitePart F ζ hζ)).comap
      (MulAut.conjNormal k.val⁻¹).toMonoidHom
  let f : finitePart F ζ hζ × D.K → finitePart F ζ hζ :=
    fun p => MulAut.conjNormal p.2.val⁻¹ p.1
  have hf : Continuous f := by
    apply Continuous.subtype_mk
    change Continuous (fun p : finitePart F ζ hζ × D.K =>
      p.2.val⁻¹ * p.1.val * (p.2.val⁻¹)⁻¹)
    fun_prop
  have ho : IsOpen (L : Set (finitePart F ζ hζ)) := by
    have he : (L : Set (finitePart F ζ hζ))ᶜ =
        Prod.fst '' (f ⁻¹' (J.toOpenSubgroup : Set (finitePart F ζ hζ))ᶜ) := by
      ext j
      change (¬ j ∈ L) ↔ _
      simp only [L, Subgroup.mem_iInf, Subgroup.mem_comap,
        Set.mem_image, Set.mem_preimage, Set.mem_compl_iff, Prod.exists]
      change (¬ ∀ k : D.K, f (j, k) ∈ J.toOpenSubgroup) ↔
        ∃ (a : finitePart F ζ hζ) (k : D.K),
          f (a, k) ∉ J.toOpenSubgroup ∧ a = j
      simp
    rw [← isClosed_compl_iff, he]
    exact isClosedMap_fst_of_compactSpace _ (J.toOpenSubgroup.isOpen.isClosed_compl.preimage hf)
  have hle : L ≤ (J.toOpenSubgroup : Subgroup (finitePart F ζ hζ)) := by
    intro j hj
    have h := (Subgroup.mem_iInf.mp hj) (1 : D.K)
    simpa using h
  let J0 : FiniteLevel F ζ hζ :=
    ⟨⟨L, ho⟩, J.isCompact.of_isClosed_subset (OpenSubgroup.isClosed ⟨L, ho⟩) hle⟩
  refine ⟨J0, Subgroup.map_mono hle, ?_⟩
  intro k j
  obtain ⟨a, ha, he⟩ := j.property
  change a.val = j.val at he
  let b : finitePart F ζ hζ := MulAut.conjNormal k.val⁻¹ a
  refine ⟨b, ?_, ?_⟩
  · apply Subgroup.mem_iInf.mpr
    intro l
    have h := (Subgroup.mem_iInf.mp ha) (k * l)
    change MulAut.conjNormal (k.val * l.val)⁻¹ a ∈ J.toOpenSubgroup at h
    change MulAut.conjNormal l.val⁻¹ b ∈ J.toOpenSubgroup
    convert h using 1
    apply Subtype.ext
    dsimp [b]
    simp only [mul_inv_rev, inv_inv, mul_assoc]
  · change k.val⁻¹ * a.val * (k.val⁻¹)⁻¹ = _
    rw [inv_inv, he]

end DedekindZetaZeroFree.KPSpatialSmoothing

end

section

noncomputable section
open scoped NumberField Classical Topology NNReal
open Topology
namespace DedekindZetaZeroFree.KPSpatialSmoothing
open KPGlobalTorusFunctionData
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing renaming inBorel → inBorel

private theorem compact_parameter_multiplication
    {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace A] [CompactSpace A]
    (C : Subgroup G) (hC : IsClosed (C : Set G))
    (t : A → G) (ht : Continuous t) :
    IsProperMap (fun p : C × A => p.1.val * t p.2) := by
  let e : G × A ≃ₜ G × A :=
    { toFun := fun p => (p.1 * t p.2, p.2)
      invFun := fun p => (p.1 * (t p.2)⁻¹, p.2)
      left_inv := by intro p; simp
      right_inv := by intro p; simp
      continuous_toFun := (continuous_fst.mul (ht.comp continuous_snd)).prodMk continuous_snd
      continuous_invFun := (continuous_fst.mul (ht.comp continuous_snd).inv).prodMk continuous_snd }
  have he : IsProperMap (fun p : C × A => (p.1.val, p.2)) :=
    hC.isProperMap_subtypeVal.prodMap isProperMap_id
  exact isProperMap_fst_of_compactSpace.comp (e.isProperMap.comp he)

private theorem finite_compact_multiplication
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (C K J : Subgroup G) (hC : IsClosed (C : Set G))
    (hK : IsCompact (K : Set G)) (hJ : IsCompact (J : Set G))
    (n : ℕ) (r : Fin n → G) :
    IsProperMap (fun p : Fin n × C × K × J =>
      p.2.1.val * r p.1 * p.2.2.1.val * p.2.2.2.val) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : CompactSpace J := isCompact_iff_compactSpace.mp hJ
  let e : Fin n × C × K × J ≃ₜ C × (Fin n × K × J) :=
    { toFun := fun p => (p.2.1, p.1, p.2.2)
      invFun := fun p => (p.2.1, p.1, p.2.2)
      left_inv := by intro p; rfl
      right_inv := by intro p; rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have ht : Continuous (fun p : Fin n × K × J => r p.1 * p.2.1.val * p.2.2.val) := by
    exact ((continuous_of_discreteTopology.comp continuous_fst).mul
      (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))).mul
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
  have hp := (compact_parameter_multiplication C hC _ ht).comp e.isProperMap
  change IsProperMap (fun p : Fin n × C × K × J =>
    p.2.1.val * (r p.1 * p.2.2.1.val * p.2.2.2.val)) at hp
  simpa only [mul_assoc] using hp

private theorem actual_globalLevel_compact
    (F : Type) [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (J : FiniteLevel F ζ hζ) :
    IsCompact (globalLevel F ζ hζ J : Set (G F ζ hζ)) := by
  unfold globalLevel
  rw [Subgroup.coe_map]
  exact J.isCompact.image continuous_subtype_val

private theorem actual_multiplication_geometry
    (F : Type) [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (D : KPMsRationalCompactCrossPairing.Iwasawa F ζ hζ)
    (J0 : FiniteLevel F ζ hζ) (n : ℕ) (r : Fin n → E F ζ hζ)
    (hC : IsClosed (actualC F ζ hζ : Set (G F ζ hζ)))
    (hcover : ∀ g : G F ζ hζ, ∃ (i : Fin n) (h : (P0 F ζ hζ).H) (x : Adeles F)
      (k : D.K) (j : globalLevel F ζ hζ J0),
      g = (((h.val.val * N F ζ hζ x) * (r i).val) * k.val) * j.val) :
    IsProperMap (fun p : Fin n × actualC F ζ hζ × D.K × globalLevel F ζ hζ J0 =>
      p.2.1.val * (r p.1).val * p.2.2.1.val * p.2.2.2.val) ∧
    IsQuotientMap (fun p : Fin n × actualC F ζ hζ × D.K × globalLevel F ζ hζ J0 =>
      p.2.1.val * (r p.1).val * p.2.2.1.val * p.2.2.2.val) := by
  have hJ := actual_globalLevel_compact F ζ hζ J0
  have hp := finite_compact_multiplication (actualC F ζ hζ) D.K
    (globalLevel F ζ hζ J0) hC D.compact hJ n (fun i => (r i).val)
  refine ⟨hp, hp.isClosedMap.isQuotientMap hp.continuous ?_⟩
  intro g
  obtain ⟨i, h, x, k, j, he⟩ := hcover g
  let c : actualC F ζ hζ :=
    ⟨h.val.val * N F ζ hζ x, (mem_actualC_iff F ζ hζ _).mpr ⟨h, x, rfl⟩⟩
  exact ⟨(i, c, k, j), he.symm⟩

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

open _root_.DedekindZetaZeroFree.KPGlobalTorusBorelTwistCompatibility renaming finitePart_normal → finitePart_normal

theorem actual_covariant_finite_cover
    (F : Type) [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (D : KPMsRationalCompactCrossPairing.Iwasawa F ζ hζ)
    (J : FiniteLevel F ζ hζ) :
    ∃ (J0 : FiniteLevel F ζ hζ) (n : ℕ) (r : Fin n → E F ζ hζ),
      globalLevel F ζ hζ J0 ≤ globalLevel F ζ hζ J ∧
      (∀ (k : D.K) (j : globalLevel F ζ hζ J0),
        k.val⁻¹ * j.val * k.val ∈ globalLevel F ζ hζ J0) ∧
      (∀ g : G F ζ hζ, ∃ (i : Fin n) (h : (P0 F ζ hζ).H) (x : Adeles F)
        (k : D.K) (j : globalLevel F ζ hζ J0),
        g = (((h.val.val * N F ζ hζ x) * (r i).val) * k.val) * j.val) ∧
      IsClosed (actualC F ζ hζ : Set (G F ζ hζ)) ∧
      Continuous (actualChi F ζ hζ) ∧
      IsProperMap (fun p : Fin n × actualC F ζ hζ × D.K × globalLevel F ζ hζ J0 =>
        p.2.1.val * (r p.1).val * p.2.2.1.val * p.2.2.2.val) ∧
      IsQuotientMap (fun p : Fin n × actualC F ζ hζ × D.K × globalLevel F ζ hζ J0 =>
        p.2.1.val * (r p.1).val * p.2.2.1.val * p.2.2.2.val) := by
  obtain ⟨J0, n, r, hle, hnormal, htorus⟩ :=
    actual_normalized_torus_finite_cover F ζ hζ D J
  have hcover := actual_cover_of_torus_cosets F ζ hζ D J0 n r hnormal htorus
  obtain ⟨hC, hchi⟩ := actual_HN_closed_character_continuous F ζ hζ
  obtain ⟨hp, hq⟩ := actual_multiplication_geometry F ζ hζ D J0 n r hC hcover
  exact ⟨J0, n, r, hle, hnormal, hcover, hC, hchi, hp, hq⟩

end DedekindZetaZeroFree.KPSpatialSmoothing

end
end

end
