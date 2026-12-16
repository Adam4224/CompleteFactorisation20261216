-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0446
public import DZ436.P0407
public import DZ436.P0430

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.Cotangent.AlmostEverywherePieceTransport
section






noncomputable section
open scoped Classical NumberField
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContActualCotangentPieceAeTransport

attribute [local instance 2000]
  KPContSectorQuotientRelationsComparison.instMeasurableSpaceRawXU

open KPContActualCotangentCountableShrinking KPContActualCotangentBorelRefinement
open KPContActualCotangentExactMeasurableGluing KPContActualCotangentMeasurableFamilies
open KPContCotangentActualOverlap KPContCotangentOverlapRationalBranches
open KPContCotangentActualGenuineTwistIsotropy

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}

def coordinatePiece (cover : CountableCover F ζ hζ U R P H) (n : ℕ) :
    Set (omega (cover.chart n)) :=
  (fun y => q (cover.chart n) y.val) ⁻¹' basePiece cover n

structure Properties (cover : CountableCover F ζ hζ U R P H) : Prop where
  all_charts : ∀ (f g : PieceSequence cover),
    (∀ n : ℕ, f.val n =ᵐ[(chartMeasure (cover.chart n)).restrict
      (coordinatePiece cover n)] g.val n) →
    ∀ a : ShrunkChart F ζ hζ U R P H,
      coefficient (G cover f) a =ᵐ[chartMeasure a] coefficient (G cover g) a
  intrinsic : ∀ (f g : PieceSequence cover),
    (∀ n : ℕ, f.val n =ᵐ[(chartMeasure (cover.chart n)).restrict
      (coordinatePiece cover n)] g.val n) →
    AeEquivalent (G cover f) (G cover g)
  every_arrow : ∀ (f : PieceSequence cover) (n : ℕ)
    (r : omega (cover.chart n) → E F),
    r =ᵐ[(chartMeasure (cover.chart n)).restrict (coordinatePiece cover n)] f.val n →
    ∀ (a : ShrunkChart F ζ hζ U R P H)
      (ψ : ActualBranch a (cover.chart n)),
      ∀ᵐ x ∂((chartMeasure a).restrict
        {x : omega a | x.val ∈ ψ.arrow.domain ∧ q a x.val ∈ basePiece cover n}),
        ∀ hx : x.val ∈ ψ.arrow.domain,
          coefficient (G cover f) a x =
            (T ψ.arrow x.val hx).symm
              (r ⟨ψ.arrow.psi x.val, ψ.target_shrinking hx⟩)

 def coordHomeomorph : KPContCotangentActualOverlap.M F ≃ₜ KPCuspGenuineMonodromy.SymmetricSpace F where
  toFun := labeledA (placeEquiv F ζ hζ)
  invFun := labeledAInv (placeEquiv F ζ hζ)
  left_inv x := by simp [labeledAInv, labeledA]
  right_inv x := by funext k; simp [labeledAInv, labeledA]
  continuous_toFun := by
    apply continuous_pi
    intro k
    exact (continuous_apply _).comp (CotangentLogCoframe.A (d F)).continuous
  continuous_invFun := by
    apply (CotangentLogCoframe.A (d F)).symm.continuous.comp
    exact continuous_pi fun k => continuous_apply _

 def coordinateMeasure : Measure (KPContCotangentActualOverlap.M F) :=
  Measure.map (coordHomeomorph (F := F) (ζ := ζ) (hζ := hζ)).symm
    (KPArch.hyperbolicVolume (KPCuspLogShape.dimension F))

private theorem lifted_formula (a : ShrunkChart F ζ hζ U R P H) :
    KPContCotangentOverlapNullEquivalence.liftedMeasure a =
      ((H.disintegration U).componentWeight a.component / (Nat.card a.Isotropy : ENNReal)) •
        (coordinateMeasure (F := F) (ζ := ζ) (hζ := hζ)).restrict (omega a) := by
  let c := coordHomeomorph (F := F) (ζ := ζ) (hζ := hζ)
  rw [KPContCotangentOverlapNullEquivalence.liftedMeasure, ShrunkChart.liftedMeasure,
    Measure.map_smul]
  · congr 1
    change Measure.map (c.symm ∘ (Subtype.val : a.domain → _)) _ = _
    rw [← Measure.map_map c.symm.measurable measurable_subtype_coe,
      map_comap_subtype_coe a.domain_open.measurableSet,
      Measure.restrict_restrict a.domain_open.measurableSet]
    simp only [Set.inter_self]
    rw [coordinateMeasure, c.symm.measurableEmbedding.restrict_map]
    have he : c.symm ⁻¹' omega a = a.domain := by
      ext x
      change c (c.symm x) ∈ a.domain ↔ x ∈ a.domain
      rw [c.apply_symm_apply]
    exact congrArg (fun s => Measure.map c.symm
      ((KPArch.hyperbolicVolume (KPCuspLogShape.dimension F)).restrict s)) he.symm
  · exact (c.symm.measurable.comp measurable_subtype_coe).aemeasurable

private theorem lifted_absolutelyContinuous (a : ShrunkChart F ζ hζ U R P H) :
    KPContCotangentOverlapNullEquivalence.liftedMeasure a ≪
        (coordinateMeasure (F := F) (ζ := ζ) (hζ := hζ)).restrict (omega a) ∧
      (coordinateMeasure (F := F) (ζ := ζ) (hζ := hζ)).restrict (omega a) ≪
        KPContCotangentOverlapNullEquivalence.liftedMeasure a := by
  rw [lifted_formula]
  refine ⟨Measure.smul_absolutelyContinuous, Measure.absolutelyContinuous_smul ?_⟩
  exact ENNReal.div_ne_zero.mpr ⟨ne_of_gt ((H.disintegration U).positive_componentWeight a.component),
    ENNReal.natCast_ne_top _⟩

private theorem rational_preserving (g : KPCuspArithmetic.PGL2 F) :
    MeasurePreserving (fun x => labeledAInv (placeEquiv F ζ hζ)
      (g • labeledA (placeEquiv F ζ hζ) x))
      (coordinateMeasure (F := F) (ζ := ζ) (hζ := hζ))
      (coordinateMeasure (F := F) (ζ := ζ) (hζ := hζ)) := by
  let c := coordHomeomorph (F := F) (ζ := ζ) (hζ := hζ)
  have hs : MeasurePreserving c.symm
      (KPArch.hyperbolicVolume (KPCuspLogShape.dimension F)) coordinateMeasure :=
    ⟨c.symm.measurable, rfl⟩
  exact (hs.comp (KPFiniteAdelicCuspEnds.arch_smul_measurePreserving F g)).comp
    (hs.symm c.symm.toMeasurableEquiv)

private theorem cast_fields {i j : Fin (H.atlas U).componentCount}
    (h : j = i) (c : LiftedChart (F := F) (ζ := ζ) (hζ := hζ)
      (U := U) (R := R) (P := P) (H := H) j) :
    (h ▸ c).kind.representative = c.kind.representative ∧ (h ▸ c).places = c.places := by
  cases h
  exact ⟨rfl, rfl⟩

private theorem target_chart_fields (a b : ShrunkChart F ζ hζ U R P H)
    (h : a.component = b.component) :
    (targetChart a b h).kind.representative = 1 ∧
      (targetChart a b h).places = placeEquiv F ζ hζ :=
  cast_fields h.symm (isotropyChart b)

private theorem arrow_psi_formula {a b : ShrunkChart F ζ hζ U R P H}
    (e : ActualBranch a b) :
    e.arrow.psi = fun x => labeledAInv (placeEquiv F ζ hζ)
      ((e.arrow.gamma : KPCuspArithmetic.PGL2 F) • labeledA (placeEquiv F ζ hζ) x) := by
  obtain ⟨hb1, hb2⟩ := target_chart_fields a b e.component_eq
  funext x
  show labeledAInv (targetChart a b e.component_eq).places
      (((targetChart a b e.component_eq).kind.representative⁻¹ *
        (e.arrow.gamma : KPCuspArithmetic.PGL2 F) *
        (isotropyChart a).kind.representative) •
        labeledA (isotropyChart a).places x) = _
  rw [hb1, hb2, show (isotropyChart a).kind.representative = 1 from rfl,
    show (isotropyChart a).places = placeEquiv F ζ hζ from rfl]
  simp

private theorem psi_quasiMeasurePreserving {a b : ShrunkChart F ζ hζ U R P H}
    (e : ActualBranch a b) :
    MeasureTheory.QuasiMeasurePreserving e.arrow.psi
      (coordinateMeasure (F := F) (ζ := ζ) (hζ := hζ))
      (coordinateMeasure (F := F) (ζ := ζ) (hζ := hζ)) := by
  rw [arrow_psi_formula e]
  exact (rational_preserving (F := F) (ζ := ζ) (hζ := hζ)
    (e.arrow.gamma : KPCuspArithmetic.PGL2 F)).quasiMeasurePreserving

private theorem labeledA_labeledAInv (p : Fin (d F) ≃ Fin (KPCuspLogShape.dimension F))
    (z : KPCuspGenuineMonodromy.SymmetricSpace F) : labeledA p (labeledAInv p z) = z := by
  funext k
  simp [labeledAInv, labeledA]

 def Qfun (i : Fin (H.atlas U).componentCount) :
    KPContCotangentActualOverlap.M F → KPFiniteCuspAtlas.rawXU F ζ hζ U :=
  fun x => KPFiniteCuspAtlas.componentMap F ζ hζ U ((H.atlas U).representative i)
    (KPCuspSiegel.projection F (KPContSectorPhaseComponentCharts.Component F ζ hζ U R P H i)
      (labeledA (placeEquiv F ζ hζ) x))

private theorem q_eq_Qfun (a : ShrunkChart F ζ hζ U R P H) :
    KPContCotangentOverlapRationalBranches.q a = Qfun (F := F) (ζ := ζ) (hζ := hζ) (U := U)
      (R := R) (P := P) (H := H) a.component := rfl

private theorem branch_quotient_compatibility {a b : ShrunkChart F ζ hζ U R P H}
    (e : ActualBranch a b) (x : KPContCotangentActualOverlap.M F) (hx : x ∈ e.arrow.domain) :
    KPContCotangentOverlapRationalBranches.q b (e.arrow.psi x)
      = KPContCotangentOverlapRationalBranches.q a x := by
  have hq : KPContCotangentOverlapRationalBranches.q b
      = KPContCotangentOverlapRationalBranches.q a := by
    simpa only [q_eq_Qfun] using congrArg (Qfun (F := F) (ζ := ζ) (hζ := hζ) (U := U)
      (R := R) (P := P) (H := H)) e.component_eq.symm
  rw [hq]
  have hpsi : e.arrow.psi x = labeledAInv (placeEquiv F ζ hζ)
      ((e.arrow.gamma : KPCuspArithmetic.PGL2 F) • labeledA (placeEquiv F ζ hζ) x) := by
    rw [arrow_psi_formula e]
  rw [hpsi, KPContCotangentOverlapRationalBranches.q,
    KPContCotangentOverlapRationalBranches.q,
    labeledA_labeledAInv (placeEquiv F ζ hζ) _]
  congr 1
  exact Quotient.sound (show (e.arrow.gamma : KPCuspArithmetic.PGL2 F) •
      labeledA (placeEquiv F ζ hζ) x ∈
      MulAction.orbit (KPContSectorPhaseComponentCharts.Component F ζ hζ U R P H a.component)
        (labeledA (placeEquiv F ζ hζ) x) from ⟨e.arrow.gamma, rfl⟩)

private theorem null_transfer {a b : ShrunkChart F ζ hζ U R P H}
    (e : ActualBranch a b) (T : Set (KPContCotangentActualOverlap.M F)) (hT : T ⊆ omega b)
    (hT0 : (KPContCotangentOverlapNullEquivalence.liftedMeasure b).restrict (omega b) T = 0) :
    (KPContCotangentOverlapNullEquivalence.liftedMeasure a).restrict (omega a)
      (e.arrow.psi ⁻¹' T ∩ omega a) = 0 := by
  have hb := lifted_absolutelyContinuous b
  have ha := lifted_absolutelyContinuous a
  have hcoord : coordinateMeasure (F := F) (ζ := ζ) (hζ := hζ) T = 0 := by
    have h1 : KPContCotangentOverlapNullEquivalence.liftedMeasure b T = 0 := by
      rw [← Measure.restrict_eq_self _ hT]; exact hT0
    have h2 := hb.2 h1
    rwa [Measure.restrict_eq_self _ hT] at h2
  have hpre : coordinateMeasure (F := F) (ζ := ζ) (hζ := hζ) (e.arrow.psi ⁻¹' T) = 0 :=
    (psi_quasiMeasurePreserving e).preimage_null hcoord
  have h2 : (coordinateMeasure (F := F) (ζ := ζ) (hζ := hζ)).restrict (omega a)
      (e.arrow.psi ⁻¹' T ∩ omega a) = 0 := by
    rw [Measure.restrict_eq_self _ (Set.inter_subset_right
      (s := e.arrow.psi ⁻¹' T) (t := omega a))]
    exact measure_mono_null Set.inter_subset_left hpre
  have h3 : KPContCotangentOverlapNullEquivalence.liftedMeasure a
      (e.arrow.psi ⁻¹' T ∩ omega a) = 0 := ha.1 h2
  rw [Measure.restrict_eq_self _ (Set.inter_subset_right
    (s := e.arrow.psi ⁻¹' T) (t := omega a))]
  exact h3

private theorem continuous_labeledA_placeEquiv :
    Continuous (labeledA (placeEquiv F ζ hζ)) := by
  apply continuous_pi
  intro k
  exact (continuous_apply _).comp (CotangentLogCoframe.A (d F)).continuous

private theorem measurable_omega (a : ShrunkChart F ζ hζ U R P H) :
    MeasurableSet (omega a) :=
  a.domain_open.measurableSet.preimage continuous_labeledA_placeEquiv.measurable

private theorem measurable_q (a : ShrunkChart F ζ hζ U R P H) :
    Measurable (KPContCotangentOverlapRationalBranches.q a) := by
  have hcm : Continuous (KPFiniteCuspAtlas.componentMap F ζ hζ U
      ((H.atlas U).representative a.component)) := by
    have he : KPFiniteCuspAtlas.componentMap F ζ hζ U ((H.atlas U).representative a.component) =
        (H.atlas U).components ∘ Sigma.mk a.component := by
      funext x; exact ((H.atlas U).components_formula a.component x).symm
    rw [he]
    exact ((H.atlas U).components.isOpenEmbedding.comp IsOpenEmbedding.sigmaMk).continuous
  have hproj : Measurable (KPCuspSiegel.projection F
      (KPContSectorPhaseComponentCharts.Component F ζ hζ U R P H a.component)) :=
    measurable_quotient_mk''
  have hcomp : KPContCotangentOverlapRationalBranches.q a =
      KPFiniteCuspAtlas.componentMap F ζ hζ U ((H.atlas U).representative a.component)
      ∘ KPCuspSiegel.projection F (KPContSectorPhaseComponentCharts.Component F ζ hζ U R P H a.component)
      ∘ labeledA (placeEquiv F ζ hζ) := rfl
  rw [hcomp]
  exact hcm.measurable.comp (hproj.comp continuous_labeledA_placeEquiv.measurable)

private theorem T_proof_irrel {i : Fin (H.atlas U).componentCount}
    {a b : LiftedChart (F := F) (ζ := ζ) (hζ := hζ) (U := U) (R := R) (P := P) (H := H) i}
    (ψ : Arrow a b) (x : KPContCotangentActualOverlap.M F) (h h' : x ∈ ψ.domain) : T ψ x h = T ψ x h' := by
  simp only [KPContCotangentActualGenuineTwistIsotropy.T]

private theorem every_arrow_ae
    (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ)) (hμG : μG.IsHaarMeasure)
    (hR : R.adelicHaar = μG)
    (cover : CountableCover F ζ hζ U R P H) (f : PieceSequence cover) (n : ℕ)
    (r : omega (cover.chart n) → E F)
    (hr : r =ᵐ[(chartMeasure (cover.chart n)).restrict (coordinatePiece cover n)] f.val n)
    (a : ShrunkChart F ζ hζ U R P H) (ψ : ActualBranch a (cover.chart n)) :
    ∀ᵐ x ∂((chartMeasure a).restrict
      {x : omega a | x.val ∈ ψ.arrow.domain ∧ q a x.val ∈ basePiece cover n}),
      ∀ hx : x.val ∈ ψ.arrow.domain,
        coefficient (G cover f) a x =
          (T ψ.arrow x.val hx).symm (r ⟨ψ.arrow.psi x.val, ψ.target_shrinking hx⟩) := by
  classical
  have hbase := kp_cont_actual_cotangent_borel_refinement F ζ hζ U R P H cover
  have hglue := kp_cont_actual_cotangent_exact_measurable_gluing F ζ hζ μG hμG U R hR P H cover
  have hNnull : (chartMeasure (cover.chart n)).restrict (coordinatePiece cover n)
      {y : omega (cover.chart n) | r y ≠ f.val n y} = 0 := by
    rw [← MeasureTheory.ae_iff]; exact hr
  set N : Set (omega (cover.chart n)) := {y | r y ≠ f.val n y} with hNdef
  have hN' : (chartMeasure (cover.chart n)).restrict (coordinatePiece cover n)
      (N ∩ coordinatePiece cover n) = 0 :=
    measure_mono_null Set.inter_subset_left hNnull
  set Tset : Set (KPContCotangentActualOverlap.M F) := Subtype.val '' (N ∩ coordinatePiece cover n) with hTdef
  have hTsub : Tset ⊆ omega (cover.chart n) := by
    rintro _ ⟨y, -, rfl⟩; exact y.property
  have hTnull : (KPContCotangentOverlapNullEquivalence.liftedMeasure (cover.chart n)).restrict
      (omega (cover.chart n)) Tset = 0 := by
    have h1 : (chartMeasure (cover.chart n)) (N ∩ coordinatePiece cover n) = 0 := by
      rw [← Measure.restrict_eq_self _ (Set.inter_subset_right
        (s := N) (t := coordinatePiece cover n))]
      exact hN'
    have h2 : (chartMeasure (cover.chart n)) (N ∩ coordinatePiece cover n) =
        (KPContCotangentOverlapNullEquivalence.liftedMeasure (cover.chart n)).restrict
          (omega (cover.chart n)) Tset := by
      rw [chartMeasure,
        (MeasurableEmbedding.subtype_coe (measurable_omega (cover.chart n))).comap_apply]
    rw [← h2]; exact h1
  have hBad : (KPContCotangentOverlapNullEquivalence.liftedMeasure a).restrict (omega a)
      (ψ.arrow.psi ⁻¹' Tset ∩ omega a) = 0 := null_transfer ψ Tset hTsub hTnull
  have hcomap : (chartMeasure a) (Subtype.val ⁻¹' (ψ.arrow.psi ⁻¹' Tset ∩ omega a)) = 0 := by
    rw [chartMeasure, (MeasurableEmbedding.subtype_coe (measurable_omega a)).comap_apply]
    have himg : (Subtype.val : omega a → KPContCotangentActualOverlap.M F) '' (Subtype.val ⁻¹' (ψ.arrow.psi ⁻¹' Tset ∩ omega a))
        = ψ.arrow.psi ⁻¹' Tset ∩ omega a := by
      ext y; constructor
      · rintro ⟨z, hz, rfl⟩; exact hz
      · intro hy; exact ⟨⟨y, hy.2⟩, hy, rfl⟩
    rw [himg]; exact hBad
  have hSmeas : MeasurableSet
      {x : omega a | x.val ∈ ψ.arrow.domain ∧ q a x.val ∈ basePiece cover n} :=
    (ψ.arrow.isOpen_domain.measurableSet.preimage measurable_subtype_coe).inter
      ((hbase.base_measurable n).preimage ((measurable_q a).comp measurable_subtype_coe))
  rw [MeasureTheory.ae_restrict_iff' hSmeas, MeasureTheory.ae_iff]
  refine measure_mono_null ?_ hcomap
  intro x hx
  simp only [Set.mem_setOf_eq, Set.mem_preimage] at hx ⊢
  rw [not_imp] at hx
  obtain ⟨hxS, hxQ⟩ := hx
  obtain ⟨hd, hq⟩ := hxS
  refine ⟨?_, x.property⟩
  refine ⟨⟨ψ.arrow.psi x.val, ψ.target_shrinking hd⟩, ⟨?_, ?_⟩, rfl⟩
  · have hneq : r ⟨ψ.arrow.psi x.val, ψ.target_shrinking hd⟩
        ≠ f.val n ⟨ψ.arrow.psi x.val, ψ.target_shrinking hd⟩ := by
      intro heq
      push Not at hxQ
      obtain ⟨hx, hne⟩ := hxQ
      have hg := hglue.every_arrow f a n ψ x.val hd hq
      have h1 : coefficient (G cover f) a x =
          (T ψ.arrow x.val hd).symm (f.val n ⟨ψ.arrow.psi x.val, ψ.target_shrinking hd⟩) := by
        rw [show coefficient (G cover f) a x =
            coefficient (G cover f) a ⟨x.val, ψ.source_shrinking hd⟩ from
          congrArg (coefficient (G cover f) a) (Subtype.ext rfl)]
        exact hg
      have hTx : T ψ.arrow x.val hx = T ψ.arrow x.val hd := T_proof_irrel ψ.arrow x.val hx hd
      have heq' : r ⟨ψ.arrow.psi x.val, ψ.target_shrinking hd⟩ =
          f.val n ⟨ψ.arrow.psi x.val, ψ.target_shrinking hd⟩ := by
        rw [show (⟨ψ.arrow.psi x.val, ψ.target_shrinking hd⟩ : omega (cover.chart n)) =
            ⟨ψ.arrow.psi x.val, ψ.target_shrinking hx⟩ from Subtype.ext rfl]
        exact heq
      exact hne (by
        rw [h1, ← hTx, show r ⟨ψ.arrow.psi x.val, ψ.target_shrinking hx⟩ =
          r ⟨ψ.arrow.psi x.val, ψ.target_shrinking hd⟩ from
            congrArg r (Subtype.ext rfl), heq'])
    exact hneq
  · have hq' : q (cover.chart n) (ψ.arrow.psi x.val) = q a x.val :=
      branch_quotient_compatibility ψ x.val hd
    change q (cover.chart n) (ψ.arrow.psi x.val) ∈ basePiece cover n
    rw [hq']; exact hq

private theorem all_charts_ae
    (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ)) (hμG : μG.IsHaarMeasure)
    (hR : R.adelicHaar = μG)
    (cover : CountableCover F ζ hζ U R P H) (f g : PieceSequence cover)
    (hfg : ∀ n : ℕ, f.val n =ᵐ[(chartMeasure (cover.chart n)).restrict
      (coordinatePiece cover n)] g.val n)
    (a : ShrunkChart F ζ hζ U R P H) :
    coefficient (G cover f) a =ᵐ[chartMeasure a] coefficient (G cover g) a := by
  classical
  have hglue := kp_cont_actual_cotangent_exact_measurable_gluing F ζ hζ μG hμG U R hR P H cover
  have hbase := kp_cont_actual_cotangent_borel_refinement F ζ hζ U R P H cover
  have hpart := partition_properties cover
  have hAmeas : MeasurableSet
      {x : omega a | coefficient (G cover f) a x ≠ coefficient (G cover g) a x} := by
    have heq : {x : omega a | coefficient (G cover f) a x ≠ coefficient (G cover g) a x} =
        (fun x => (coefficient (G cover f) a x, coefficient (G cover g) a x)) ⁻¹'
          (Set.diagonal (E F))ᶜ := by
      ext x; simp [Set.mem_diagonal]
    rw [heq]
    exact isClosed_diagonal.isOpen_compl.measurableSet.preimage
      (Measurable.prod (f := fun x : omega a =>
          (coefficient (G cover f) a x, coefficient (G cover g) a x))
        (hglue.chart_measurable f a) (hglue.chart_measurable g a))
  have hcell : ∀ p : ℕ × ℕ, (chartMeasure a).restrict
      {x : omega a | x.val ∈ cell cover a p.1 p.2}
      {x : omega a | coefficient (G cover f) a x ≠ coefficient (G cover g) a x} = 0 := by
    rintro ⟨n, k⟩
    cases hb : (enumeration cover a n).branch k with
    | none =>
      have hempty : {x : omega a | x.val ∈ cell cover a n k} = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        intro x hx
        have h := cell_subset_domain cover a n k hx
        rw [hb] at h
        exact h
      rw [hempty, Measure.restrict_empty]
      simp
    | some e =>
      have hSe : MeasurableSet
          {x : omega a | x.val ∈ e.arrow.domain ∧ q a x.val ∈ basePiece cover n} :=
        (e.arrow.isOpen_domain.measurableSet.preimage measurable_subtype_coe).inter
          ((hbase.base_measurable n).preimage ((measurable_q a).comp measurable_subtype_coe))
      have hSsub : {x : omega a | x.val ∈ cell cover a n k} ⊆
          {x : omega a | x.val ∈ e.arrow.domain ∧ q a x.val ∈ basePiece cover n} :=
        fun x hx => ⟨by
          have h := cell_subset_domain cover a n k hx
          rw [hb] at h
          exact h, hx.1⟩
      have h1 := every_arrow_ae μG hμG hR cover f n (g.val n) ((hfg n).symm) a e
      have h1' : ∀ᵐ x ∂(chartMeasure a), x ∈
          {x : omega a | x.val ∈ e.arrow.domain ∧ q a x.val ∈ basePiece cover n} →
          coefficient (G cover f) a x = coefficient (G cover g) a x := by
        refine ((MeasureTheory.ae_restrict_iff' hSe).mp h1).mono ?_
        intro x hx hxSe
        obtain ⟨hxd, hq⟩ := hxSe
        have hg := hglue.every_arrow g a n e x.val hxd hq
        rw [hx ⟨hxd, hq⟩ hxd]
        exact ((congrArg (coefficient (G cover g) a) (Subtype.ext rfl)).symm.trans hg).symm
      rw [← MeasureTheory.ae_iff]
      refine ae_restrict_of_ae_restrict_of_subset hSsub ?_
      exact (MeasureTheory.ae_restrict_iff' hSe).mpr h1'
  change ∀ᵐ x ∂chartMeasure a, coefficient (G cover f) a x = coefficient (G cover g) a x
  rw [MeasureTheory.ae_iff]
  have hcov : (⋃ p : ℕ × ℕ, {x : omega a | x.val ∈ cell cover a p.1 p.2}) = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro x
    have hx : x.val ∈ ⋃ i : ℕ × ℕ, cell cover a i.1 i.2 := by
      rw [hpart.covers a]; exact x.property
    obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨p, hp⟩
  have hle : (chartMeasure a)
      {x : omega a | coefficient (G cover f) a x ≠ coefficient (G cover g) a x} ≤
      ∑' p : ℕ × ℕ, (chartMeasure a).restrict {x : omega a | x.val ∈ cell cover a p.1 p.2}
        {x : omega a | coefficient (G cover f) a x ≠ coefficient (G cover g) a x} := by
    calc (chartMeasure a) {x : omega a | coefficient (G cover f) a x ≠ coefficient (G cover g) a x}
        = (chartMeasure a) ({x : omega a | coefficient (G cover f) a x ≠ coefficient (G cover g) a x} ∩
            ⋃ p : ℕ × ℕ, {x : omega a | x.val ∈ cell cover a p.1 p.2}) := by
          rw [hcov, Set.inter_univ]
      _ ≤ ∑' p : ℕ × ℕ, (chartMeasure a)
            ({x : omega a | coefficient (G cover f) a x ≠ coefficient (G cover g) a x} ∩
              {x : omega a | x.val ∈ cell cover a p.1 p.2}) := by
          rw [Set.inter_iUnion]
          exact measure_iUnion_le _
      _ = ∑' p : ℕ × ℕ, (chartMeasure a).restrict {x : omega a | x.val ∈ cell cover a p.1 p.2}
            {x : omega a | coefficient (G cover f) a x ≠ coefficient (G cover g) a x} := by
          refine tsum_congr fun p => ?_
          rw [Measure.restrict_apply hAmeas]
  have hzero : (∑' p : ℕ × ℕ, (chartMeasure a).restrict
      {x : omega a | x.val ∈ cell cover a p.1 p.2}
      {x : omega a | coefficient (G cover f) a x ≠ coefficient (G cover g) a x}) = 0 := by
    simp [hcell]
  exact le_antisymm (hle.trans_eq hzero) (by simp)

end DedekindZetaZeroFree.KPContActualCotangentPieceAeTransport

namespace DedekindZetaZeroFree

theorem kp_cont_actual_cotangent_piece_ae_transport
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ)) (hμG : μG.IsHaarMeasure)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ) (hR : R.adelicHaar = μG)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (cover : KPContActualCotangentCountableShrinking.CountableCover F ζ hζ U R P H) :
    KPContActualCotangentPieceAeTransport.Properties cover := by
  refine ⟨?_, ?_, ?_⟩
  · intro f g hfg a
    exact KPContActualCotangentPieceAeTransport.all_charts_ae μG hμG hR cover f g hfg a
  · intro f g hfg
    exact (KPContActualCotangentMeasurableFamilies.aeEquivalent_iff_all_charts
      (KPContActualCotangentExactMeasurableGluing.G cover f)
      (KPContActualCotangentExactMeasurableGluing.G cover g)).mpr
      (fun a => KPContActualCotangentPieceAeTransport.all_charts_ae μG hμG hR cover f g hfg a)
  · intro f n r hr a ψ
    exact KPContActualCotangentPieceAeTransport.every_arrow_ae μG hμG hR cover f n r hr a ψ

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.Cotangent.HilbertPieceExtraction
section






noncomputable section
open scoped Classical NumberField ENNReal NNReal BigOperators
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContActualCotangentPieceExtraction

attribute [local instance 2000]
  KPContSectorQuotientRelationsComparison.instMeasurableSpaceRawXU

open KPContActualCotangentCountableShrinking
open KPContActualCotangentMeasurableFamilies
open KPContActualCotangentPieceHilbertSum
open KPContActualCotangentBorelRefinement
open KPContCotangentActualGenuineTwistIsotropy
open KPContCotangentOverlapRationalBranches

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}
variable (cover : CountableCover F ζ hζ U R P H)

def localCoefficient (v : Family (U := U) (H := H)) (n : ℕ)
    (y : (cover.chart n).domain) : E F :=
  coefficient v (cover.chart n) (coordinates (cover.chart n) y)

def e (v : Family (U := U) (H := H)) (n : ℕ) : (cover.chart n).domain → E F :=
  (liftedPiece cover n).indicator (localCoefficient cover v n)

theorem measurable_e (v : Family (U := U) (H := H)) (n : ℕ) :
    Measurable (e cover v n) := by
  have hs : MeasurableSet (liftedPiece cover n) :=
    (kp_cont_actual_cotangent_borel_refinement F ζ hζ U R P H cover).lifted_measurable n
  have hlc : Measurable (localCoefficient cover v n) :=
    (v.property.1 (cover.chart n)).comp (coordinates_continuous (cover.chart n)).measurable
  exact hlc.indicator hs

theorem e_equivariant (v : Family (U := U) (H := H)) (n : ℕ)
    (γ : Gamma (cover.chart n)) (y : (cover.chart n).domain) :
    e cover v n (actualActionEquiv (cover.chart n) γ y) =
      actualTensor (cover.chart n) γ y (e cover v n y) := by
  show e cover v n ((cover.chart n).action γ.val.1 y) =
    actualTensor (cover.chart n) γ y (e cover v n y)
  have hp := kp_cont_actual_cotangent_borel_refinement F ζ hζ U R P H cover
  have hmem : (cover.chart n).action γ.val.1 y ∈ liftedPiece cover n ↔
      y ∈ liftedPiece cover n := by
    have hinv := hp.lifted_invariant n γ.val.1
    constructor
    · intro h
      have h' : (cover.chart n).action γ.val.1 y ∈
          (cover.chart n).action γ.val.1 '' liftedPiece cover n := by rw [hinv]; exact h
      obtain ⟨z, hz, hzy⟩ := h'
      rw [(actualActionEquiv (cover.chart n) γ).injective hzy] at hz
      exact hz
    · intro h
      have h' : (cover.chart n).action γ.val.1 y ∈
          (cover.chart n).action γ.val.1 '' liftedPiece cover n := ⟨y, h, rfl⟩
      rwa [hinv] at h'
  by_cases hy : y ∈ liftedPiece cover n
  · have h2 : (cover.chart n).action γ.val.1 y ∈ liftedPiece cover n := hmem.mpr hy
    rw [show e cover v n ((cover.chart n).action γ.val.1 y) =
        localCoefficient cover v n ((cover.chart n).action γ.val.1 y) from
      Set.indicator_of_mem h2 _,
      show e cover v n y = localCoefficient cover v n y from Set.indicator_of_mem hy _]
    have hsub : coordinates (cover.chart n) ((cover.chart n).action γ.val.1 y) =
        ⟨(isotropyArrow (cover.chart n) γ).psi (coordinates (cover.chart n) y).val,
          isotropy_mem (cover.chart n) γ (coordinates (cover.chart n) y).val
            (coordinates (cover.chart n) y).property⟩ :=
      Subtype.ext (coordinates_action (cover.chart n) γ y)
    have hcov := v.property.2.1 (cover.chart n) γ (coordinates (cover.chart n) y).val
      (coordinates (cover.chart n) y).property
    simp only [localCoefficient, coefficient, actualTensor]
    rw [hsub, hcov]
  · have h2 : (cover.chart n).action γ.val.1 y ∉ liftedPiece cover n :=
      fun h => hy (hmem.mp h)
    rw [show e cover v n ((cover.chart n).action γ.val.1 y) = 0 from
        Set.indicator_of_notMem h2 _,
      show e cover v n y = 0 from Set.indicator_of_notMem hy _,
      map_zero]

theorem e_supported (v : Family (U := U) (H := H)) (n : ℕ)
    (y : (cover.chart n).domain) (hy : y ∉ liftedPiece cover n) :
    e cover v n y = 0 := by
  exact Set.indicator_of_notMem hy _

theorem enorm_eq_ofReal_norm (z : E F) : ‖z‖ₑ = ENNReal.ofReal ‖z‖ := by
  rw [enorm_eq_nnnorm, ← ENNReal.ofReal_coe_nnreal]
  rfl

theorem enorm_rpow_two (z : E F) : ‖z‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖z‖ ^ 2) := by
  rw [enorm_eq_ofReal_norm,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg z) (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_two]

theorem toBase_eq_q (n : ℕ) (y : (cover.chart n).domain) :
    (cover.chart n).toBase y =
      KPContCotangentOverlapRationalBranches.q (cover.chart n)
        (coordinates (cover.chart n) y).val := by
  have hi : ∀ z : KPCuspGenuineMonodromy.SymmetricSpace F,
      KPContCotangentActualOverlap.labeledA (KPContCotangentActualOverlap.placeEquiv F ζ hζ)
        (KPContCotangentActualOverlap.labeledAInv (KPContCotangentActualOverlap.placeEquiv F ζ hζ)
          z) = z := by
    intro z; funext k; simp [KPContCotangentActualOverlap.labeledA,
      KPContCotangentActualOverlap.labeledAInv]
  simp only [ShrunkChart.toBase, KPContCotangentOverlapRationalBranches.q,
    coordinates, hi]

theorem memLp_e (v : Family (U := U) (H := H)) (hv : squareFinite v) (n : ℕ) :
    MemLp (e cover v n) 2 (cover.chart n).liftedMeasure := by
  have hp := kp_cont_actual_cotangent_borel_refinement F ζ hζ U R P H cover
  have hs : MeasurableSet (liftedPiece cover n) := hp.lifted_measurable n
  have hf : Measurable (localCoefficient cover v n) :=
    (v.property.1 (cover.chart n)).comp (coordinates_continuous (cover.chart n)).measurable
  have hpt : ∀ y : (cover.chart n).domain,
      ENNReal.ofReal (normSquare v ((cover.chart n).toBase y) : ℝ) =
        ENNReal.ofReal (‖localCoefficient cover v n y‖ ^ 2) := by
    intro y
    rw [toBase_eq_q cover n y, normSquare_chart]
    simp only [localCoefficient, coefficient]
    norm_num
  have hfin_tsum : (∑' k, ∫⁻ y in liftedPiece cover k,
      ENNReal.ofReal (normSquare v ((cover.chart k).toBase y) : ℝ)
        ∂(cover.chart k).liftedMeasure) < ⊤ := by
    have hbase : Measurable (fun x => ENNReal.ofReal (normSquare v x : ℝ)) :=
      ENNReal.measurable_ofReal.comp (measurable_normSquare v).coe_nnreal_real
    rw [← hp.lintegral_eq_tsum (fun x => ENNReal.ofReal (normSquare v x : ℝ)) hbase]
    exact hv
  have hterm : (∫⁻ y in liftedPiece cover n,
      ENNReal.ofReal (normSquare v ((cover.chart n).toBase y) : ℝ)
        ∂(cover.chart n).liftedMeasure) < ⊤ :=
    lt_of_le_of_lt (ENNReal.le_tsum (f := fun k => ∫⁻ y in liftedPiece cover k,
      ENNReal.ofReal (normSquare v ((cover.chart k).toBase y) : ℝ)
        ∂(cover.chart k).liftedMeasure) n) hfin_tsum
  have hfin : (∫⁻ y in liftedPiece cover n,
      ENNReal.ofReal (‖localCoefficient cover v n y‖ ^ 2)
        ∂(cover.chart n).liftedMeasure) < ⊤ := by
    simpa only [hpt] using hterm
  refine memLp_iff.mpr ?_
  rw [show e cover v n = (liftedPiece cover n).indicator (localCoefficient cover v n) from rfl,
    eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet,
    eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)
      hf.stronglyMeasurable.aestronglyMeasurable]
  simpa only [enorm_rpow_two, ENNReal.toReal_ofNat] using hfin

def pieceLp (v : SquareFiniteFamily (U := U) (H := H)) (n : ℕ) :
    Lp (E F) 2 (cover.chart n).liftedMeasure :=
  (memLp_e cover v.val v.property n).toLp (e cover v.val n)

theorem pieceLp_mem_Q (v : SquareFiniteFamily (U := U) (H := H)) (n : ℕ) :
    pieceLp cover v n ∈ Q cover n := by
  have hcoe : ⇑(pieceLp cover v n) =ᵐ[(localData (cover.chart n)).measure] e cover v.val n :=
    MemLp.coeFn_toLp _
  refine ⟨?_, ?_⟩
  · intro γ
    have h1 : (fun x : (cover.chart n).domain =>
          pieceLp cover v n ((localData (cover.chart n)).action γ x))
        =ᵐ[(localData (cover.chart n)).measure]
        (fun x => e cover v.val n ((localData (cover.chart n)).action γ x)) :=
      (((localData (cover.chart n)).invariant_measure γ).quasiMeasurePreserving).ae_eq_comp hcoe
    have h2 : (fun x => e cover v.val n (actualActionEquiv (cover.chart n) γ x))
        =ᵐ[(localData (cover.chart n)).measure]
        (fun x => actualTensor (cover.chart n) γ x (e cover v.val n x)) :=
      Filter.Eventually.of_forall fun x => e_equivariant cover v.val n γ x
    have h3 : (fun x => actualTensor (cover.chart n) γ x (e cover v.val n x))
        =ᵐ[(localData (cover.chart n)).measure]
        (fun x => actualTensor (cover.chart n) γ x (pieceLp cover v n x)) :=
      hcoe.mono fun x hx => congrArg (actualTensor (cover.chart n) γ x) hx.symm
    exact h1.trans (h2.trans h3)
  · filter_upwards [hcoe] with x hx
    intro hy
    exact hx.trans (e_supported cover v.val n x hy)

def component (v : SquareFiniteFamily (U := U) (H := H)) (n : ℕ) : Q cover n :=
  ⟨pieceLp cover v n, pieceLp_mem_Q cover v n⟩

private theorem local_lintegral_lt_top (v : Family (U := U) (H := H)) (hv : squareFinite v)
    (n : ℕ) :
    (∫⁻ y in liftedPiece cover n,
      ENNReal.ofReal (‖localCoefficient cover v n y‖ ^ 2)
        ∂(cover.chart n).liftedMeasure) < ⊤ := by
  have hp := kp_cont_actual_cotangent_borel_refinement F ζ hζ U R P H cover
  have hpt : ∀ y : (cover.chart n).domain,
      ENNReal.ofReal (normSquare v ((cover.chart n).toBase y) : ℝ) =
        ENNReal.ofReal (‖localCoefficient cover v n y‖ ^ 2) := by
    intro y
    rw [toBase_eq_q cover n y, normSquare_chart]
    simp only [localCoefficient, coefficient]
    norm_num
  have hfin_tsum : (∑' k, ∫⁻ y in liftedPiece cover k,
      ENNReal.ofReal (normSquare v ((cover.chart k).toBase y) : ℝ)
        ∂(cover.chart k).liftedMeasure) < ⊤ := by
    have hbase : Measurable (fun x => ENNReal.ofReal (normSquare v x : ℝ)) :=
      ENNReal.measurable_ofReal.comp (measurable_normSquare v).coe_nnreal_real
    rw [← hp.lintegral_eq_tsum (fun x => ENNReal.ofReal (normSquare v x : ℝ)) hbase]
    exact hv
  have hterm : (∫⁻ y in liftedPiece cover n,
      ENNReal.ofReal (normSquare v ((cover.chart n).toBase y) : ℝ)
        ∂(cover.chart n).liftedMeasure) < ⊤ :=
    lt_of_le_of_lt (ENNReal.le_tsum (f := fun k => ∫⁻ y in liftedPiece cover k,
      ENNReal.ofReal (normSquare v ((cover.chart k).toBase y) : ℝ)
        ∂(cover.chart k).liftedMeasure) n) hfin_tsum
  simpa only [hpt] using hterm

theorem component_normSquare (v : SquareFiniteFamily (U := U) (H := H)) (n : ℕ) :
    (∫⁻ y in liftedPiece cover n,
      ENNReal.ofReal (‖localCoefficient cover v.val n y‖ ^ 2)
        ∂(cover.chart n).liftedMeasure) =
      ENNReal.ofReal (‖component cover v n‖ ^ 2) := by
  have hs : MeasurableSet (liftedPiece cover n) :=
    (kp_cont_actual_cotangent_borel_refinement F ζ hζ U R P H cover).lifted_measurable n
  have hf : Measurable (localCoefficient cover v.val n) :=
    (v.val.property.1 (cover.chart n)).comp (coordinates_continuous (cover.chart n)).measurable
  have hfin := local_lintegral_lt_top cover v.val v.property n
  have hB_eq : (∫⁻ y in liftedPiece cover n,
        ENNReal.ofReal (‖localCoefficient cover v.val n y‖ ^ 2)
          ∂(cover.chart n).liftedMeasure)
      = ∫⁻ y in liftedPiece cover n, ‖localCoefficient cover v.val n y‖ₑ ^ (2 : ℝ)
          ∂(cover.chart n).liftedMeasure :=
    lintegral_congr fun y => (enorm_rpow_two (localCoefficient cover v.val n y)).symm
  have hE : eLpNorm (localCoefficient cover v.val n) 2
        ((cover.chart n).liftedMeasure.restrict (liftedPiece cover n))
      = (∫⁻ y in liftedPiece cover n,
          ENNReal.ofReal (‖localCoefficient cover v.val n y‖ ^ 2)
            ∂(cover.chart n).liftedMeasure) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
        hf.stronglyMeasurable.aestronglyMeasurable,
      ENNReal.toReal_ofNat, ← hB_eq]
  have hEe : eLpNorm (e cover v.val n) 2 (cover.chart n).liftedMeasure
      = eLpNorm (localCoefficient cover v.val n) 2
          ((cover.chart n).liftedMeasure.restrict (liftedPiece cover n)) :=
    eLpNorm_indicator_eq_eLpNorm_restrict (p := 2) (f := localCoefficient cover v.val n) hs.nullMeasurableSet
  have hnorm : ‖component cover v n‖
      = (eLpNorm (e cover v.val n) 2 (cover.chart n).liftedMeasure).toReal := by
    change ‖pieceLp cover v n‖ = _
    exact Lp.norm_toLp _ _
  have hmain : ENNReal.ofReal (‖component cover v n‖ ^ 2)
      = ∫⁻ y in liftedPiece cover n,
          ENNReal.ofReal (‖localCoefficient cover v.val n y‖ ^ 2)
            ∂(cover.chart n).liftedMeasure := by
    rw [hnorm, hEe, hE, ← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin.ne]
  exact hmain.symm

theorem tsum_component_normSquare (v : SquareFiniteFamily (U := U) (H := H)) :
    (∑' n, ENNReal.ofReal (‖component cover v n‖ ^ 2)) =
      ∫⁻ x, ENNReal.ofReal (normSquare v.val x : ℝ)
        ∂(baseMeasure (R := R) (P := P) (U := U)) := by
  have hp := kp_cont_actual_cotangent_borel_refinement F ζ hζ U R P H cover
  have hbase : Measurable (fun x => ENNReal.ofReal (normSquare v.val x : ℝ)) :=
    ENNReal.measurable_ofReal.comp (measurable_normSquare v.val).coe_nnreal_real
  rw [hp.lintegral_eq_tsum (fun x => ENNReal.ofReal (normSquare v.val x : ℝ)) hbase]
  refine tsum_congr fun n => ?_
  rw [← component_normSquare cover v n]
  refine lintegral_congr fun y => ?_
  rw [toBase_eq_q cover n y, normSquare_chart]
  simp only [localCoefficient, coefficient]
  norm_num

theorem tsum_component_normSquare_lt_top (v : SquareFiniteFamily (U := U) (H := H)) :
    (∑' n, ENNReal.ofReal (‖component cover v n‖ ^ 2)) < ⊤ := by
  rw [tsum_component_normSquare cover v]
  exact v.property

theorem memℓp_component (v : SquareFiniteFamily (U := U) (H := H)) :
    Memℓp (component cover v) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  have hlt := tsum_component_normSquare_lt_top cover v
  have hne : (∑' n, ((‖component cover v n‖₊ ^ 2 : ℝ≥0) : ℝ≥0∞)) ≠ ∞ := by
    have heq : (∑' n, ((‖component cover v n‖₊ ^ 2 : ℝ≥0) : ℝ≥0∞))
        = ∑' n, ENNReal.ofReal (‖component cover v n‖ ^ 2) :=
      tsum_congr fun n => by
        rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_pow]
        rfl
    rw [heq]
    exact hlt.ne
  have hsum : Summable fun n => ‖component cover v n‖ ^ 2 :=
    ENNReal.tsum_coe_ne_top_iff_summable_coe.mp hne
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hsum

theorem component_eq_of_aeEquivalent
    (v w : SquareFiniteFamily (U := U) (H := H)) (hvw : AeEquivalent v.val w.val)
    (n : ℕ) : component cover v n = component cover w n := by
  apply Subtype.ext
  apply Lp.ext
  have hp := kp_cont_actual_cotangent_borel_refinement F ζ hζ U R P H cover
  have hs : MeasurableSet (liftedPiece cover n) := hp.lifted_measurable n
  have hmeas : Measurable (fun x => ENNReal.ofReal (normSquare (v.val - w.val) x : ℝ)) :=
    ENNReal.measurable_ofReal.comp (measurable_normSquare (v.val - w.val)).coe_nnreal_real
  have hzero : (∫⁻ x, ENNReal.ofReal (normSquare (v.val - w.val) x : ℝ)
      ∂(baseMeasure (R := R) (P := P) (U := U))) = 0 := by
    rw [lintegral_eq_zero_iff hmeas]
    filter_upwards [hvw] with x hx
    simp [hx]
  have hsum0 : (∑' k, ∫⁻ y in liftedPiece cover k,
      ENNReal.ofReal (normSquare (v.val - w.val) ((cover.chart k).toBase y) : ℝ)
        ∂(cover.chart k).liftedMeasure) = 0 := by
    rw [← hp.lintegral_eq_tsum _ hmeas]
    exact hzero
  have hterm0 : (∫⁻ y in liftedPiece cover n,
      ENNReal.ofReal (normSquare (v.val - w.val) ((cover.chart n).toBase y) : ℝ)
        ∂(cover.chart n).liftedMeasure) = 0 :=
    le_antisymm (hsum0 ▸ ENNReal.le_tsum (f := fun k => ∫⁻ y in liftedPiece cover k,
      ENNReal.ofReal (normSquare (v.val - w.val) ((cover.chart k).toBase y) : ℝ)
        ∂(cover.chart k).liftedMeasure) n) (bot_le)
  have hm2 : Measurable (fun y : (cover.chart n).domain =>
      ENNReal.ofReal (normSquare (v.val - w.val) ((cover.chart n).toBase y) : ℝ)) :=
    hmeas.comp (cover.properties n).measurable
  have hae : ∀ᵐ y ∂(cover.chart n).liftedMeasure, y ∈ liftedPiece cover n →
      ENNReal.ofReal (normSquare (v.val - w.val) ((cover.chart n).toBase y) : ℝ) = 0 := by
    rw [← setLIntegral_eq_zero_iff hs hm2]
    exact hterm0
  have hcoe_v : ⇑(pieceLp cover v n) =ᵐ[(cover.chart n).liftedMeasure] e cover v.val n :=
    MemLp.coeFn_toLp _
  have hcoe_w : ⇑(pieceLp cover w n) =ᵐ[(cover.chart n).liftedMeasure] e cover w.val n :=
    MemLp.coeFn_toLp _
  have hee : e cover v.val n =ᵐ[(cover.chart n).liftedMeasure] e cover w.val n := by
    filter_upwards [hae] with y hy
    by_cases hyy : y ∈ liftedPiece cover n
    · change (liftedPiece cover n).indicator (localCoefficient cover v.val n) y =
        (liftedPiece cover n).indicator (localCoefficient cover w.val n) y
      rw [Set.indicator_of_mem hyy _, Set.indicator_of_mem hyy _]
      have hns : normSquare (v.val - w.val) ((cover.chart n).toBase y) = 0 := by
        have h1 := hy hyy
        rw [ENNReal.ofReal_eq_zero] at h1
        exact NNReal.coe_eq_zero.mp (le_antisymm h1 (by positivity))
      have hsq : ‖coefficient (v.val - w.val) (cover.chart n)
          (coordinates (cover.chart n) y)‖₊ ^ 2 = 0 := by
        rw [← normSquare_chart (v.val - w.val) (cover.chart n)
            (coordinates (cover.chart n) y), ← toBase_eq_q cover n y]
        exact hns
      have hz : coefficient (v.val - w.val) (cover.chart n)
          (coordinates (cover.chart n) y) = 0 :=
        nnnorm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      have hcoeff : coefficient v.val (cover.chart n) (coordinates (cover.chart n) y)
          = coefficient w.val (cover.chart n) (coordinates (cover.chart n) y) := by
        have hsub : coefficient v.val (cover.chart n) (coordinates (cover.chart n) y)
            - coefficient w.val (cover.chart n) (coordinates (cover.chart n) y) = 0 := by
          simpa only [coefficient, Submodule.coe_sub, Pi.sub_apply] using hz
        exact sub_eq_zero.mp hsub
      simpa only [localCoefficient] using hcoeff
    · change (liftedPiece cover n).indicator (localCoefficient cover v.val n) y =
        (liftedPiece cover n).indicator (localCoefficient cover w.val n) y
      rw [Set.indicator_of_notMem hyy _, Set.indicator_of_notMem hyy _]
  exact hcoe_v.trans (hee.trans hcoe_w.symm)

theorem localCoefficient_add (v w : SquareFiniteFamily (U := U) (H := H)) (n : ℕ) :
    localCoefficient cover (v + w).val n
      = localCoefficient cover v.val n + localCoefficient cover w.val n := by
  funext y
  simp only [localCoefficient, coefficient, Submodule.coe_add, Pi.add_apply]

theorem component_add (v w : SquareFiniteFamily (U := U) (H := H)) (n : ℕ) :
    component cover (v + w) n = component cover v n + component cover w n := by
  apply Subtype.ext
  show pieceLp cover (v + w) n = pieceLp cover v n + pieceLp cover w n
  apply Lp.ext
  have hcoe_vw : ⇑(pieceLp cover (v + w) n)
      =ᵐ[(cover.chart n).liftedMeasure] e cover (v + w).val n := MemLp.coeFn_toLp _
  have hcoe_v : ⇑(pieceLp cover v n)
      =ᵐ[(cover.chart n).liftedMeasure] e cover v.val n := MemLp.coeFn_toLp _
  have hcoe_w : ⇑(pieceLp cover w n)
      =ᵐ[(cover.chart n).liftedMeasure] e cover w.val n := MemLp.coeFn_toLp _
  have hfun : e cover (v + w).val n = e cover v.val n + e cover w.val n := by
    funext y
    by_cases hyy : y ∈ liftedPiece cover n
    · change (liftedPiece cover n).indicator (localCoefficient cover (v + w).val n) y =
        (liftedPiece cover n).indicator (localCoefficient cover v.val n) y
          + (liftedPiece cover n).indicator (localCoefficient cover w.val n) y
      rw [Set.indicator_of_mem hyy _, Set.indicator_of_mem hyy _, Set.indicator_of_mem hyy _,
        localCoefficient_add cover v w n, Pi.add_apply]
    · change (liftedPiece cover n).indicator (localCoefficient cover (v + w).val n) y =
        (liftedPiece cover n).indicator (localCoefficient cover v.val n) y
          + (liftedPiece cover n).indicator (localCoefficient cover w.val n) y
      rw [Set.indicator_of_notMem hyy _, Set.indicator_of_notMem hyy _,
        Set.indicator_of_notMem hyy _, zero_add]
  have hptE : e cover (v + w).val n =ᵐ[(cover.chart n).liftedMeasure]
      (e cover v.val n + e cover w.val n) :=
    Filter.Eventually.of_forall fun y => congrFun hfun y
  exact hcoe_vw.trans (hptE.trans
    ((hcoe_v.symm.add hcoe_w.symm).trans (Lp.coeFn_add _ _).symm))

theorem localCoefficient_smul (c : ℂ) (v : SquareFiniteFamily (U := U) (H := H)) (n : ℕ) :
    localCoefficient cover (c • v).val n = c • localCoefficient cover v.val n := by
  funext y
  simp only [localCoefficient, coefficient, Submodule.coe_smul, Pi.smul_apply]

theorem component_smul (c : ℂ) (v : SquareFiniteFamily (U := U) (H := H)) (n : ℕ) :
    component cover (c • v) n = c • component cover v n := by
  apply Subtype.ext
  show pieceLp cover (c • v) n = c • pieceLp cover v n
  apply Lp.ext
  have hcoe_cv : ⇑(pieceLp cover (c • v) n)
      =ᵐ[(cover.chart n).liftedMeasure] e cover (c • v).val n := MemLp.coeFn_toLp _
  have hcoe_v : ⇑(pieceLp cover v n)
      =ᵐ[(cover.chart n).liftedMeasure] e cover v.val n := MemLp.coeFn_toLp _
  have hfun : e cover (c • v).val n = c • e cover v.val n := by
    funext y
    by_cases hyy : y ∈ liftedPiece cover n
    · change (liftedPiece cover n).indicator (localCoefficient cover (c • v).val n) y =
        c • (liftedPiece cover n).indicator (localCoefficient cover v.val n) y
      rw [Set.indicator_of_mem hyy _, Set.indicator_of_mem hyy _,
        localCoefficient_smul cover c v n, Pi.smul_apply]
    · change (liftedPiece cover n).indicator (localCoefficient cover (c • v).val n) y =
        c • (liftedPiece cover n).indicator (localCoefficient cover v.val n) y
      rw [Set.indicator_of_notMem hyy _, Set.indicator_of_notMem hyy _, smul_zero]
  have hptE : e cover (c • v).val n =ᵐ[(cover.chart n).liftedMeasure]
      (c • e cover v.val n) :=
    Filter.Eventually.of_forall fun y => congrFun hfun y
  exact hcoe_cv.trans (hptE.trans
    ((hcoe_v.symm.const_smul c).trans (Lp.coeFn_smul c _).symm))

def extractFamily (v : SquareFiniteFamily (U := U) (H := H)) : PieceHilbert cover :=
  ⟨component cover v, memℓp_component cover v⟩

theorem extractFamily_eq_of_aeEquivalent (v w : SquareFiniteFamily (U := U) (H := H))
    (hvw : AeEquivalent v.val w.val) : extractFamily cover v = extractFamily cover w := by
  apply lp.ext
  funext n
  exact component_eq_of_aeEquivalent cover v w hvw n

theorem Quotient_lift_toAeQuotient
    (h : ∀ a b, Submodule.quotientRel (R := ℂ)
      (M := SquareFiniteFamily (U := U) (H := H))
      (nullSubmodule (U := U) (H := H)) a b →
      extractFamily cover a = extractFamily cover b)
    (v : SquareFiniteFamily (U := U) (H := H)) :
    Quotient.lift (extractFamily cover) h (toAeQuotient v) = extractFamily cover v := by
  show Quotient.lift (extractFamily cover) h (Quotient.mk'' v) = extractFamily cover v
  rw [Quotient.mk''_eq_mk]
  exact Quotient.lift_mk _ _ v

def extractionLinear : SquareFiniteFamily (U := U) (H := H) →ₗ[ℂ] PieceHilbert cover where
  toFun := extractFamily cover
  map_add' := by
    intro x y
    apply lp.ext
    funext n
    exact component_add cover x y n
  map_smul' := by
    intro c x
    apply lp.ext
    funext n
    exact component_smul cover c x n

theorem ext_welldef (a b : SquareFiniteFamily (U := U) (H := H))
    (hab : Submodule.quotientRel (R := ℂ) (M := SquareFiniteFamily (U := U) (H := H))
      (nullSubmodule (U := U) (H := H)) a b) :
    extractFamily cover a = extractFamily cover b := by
  refine extractFamily_eq_of_aeEquivalent cover a b
    ((toAeQuotient_eq_iff (U := U) (H := H) a b).mp ?_)
  exact Quotient.sound hab

set_option maxHeartbeats 1000000 in

def Ext : CotangentAeQuotient (U := U) (H := H) →ₗ[ℂ] PieceHilbert cover where
  toFun := Quotient.lift (extractFamily cover) (ext_welldef cover)
  map_add' := by
    intro a b
    obtain ⟨v, rfl⟩ := toAeQuotient_surjective (U := U) (H := H) a
    obtain ⟨w, rfl⟩ := toAeQuotient_surjective (U := U) (H := H) b
    rw [← toAeQuotient_add (U := U) (H := H)]
    rw [Quotient_lift_toAeQuotient cover (ext_welldef cover) (v + w),
      Quotient_lift_toAeQuotient cover (ext_welldef cover) v,
      Quotient_lift_toAeQuotient cover (ext_welldef cover) w]
    exact map_add (extractionLinear cover) v w
  map_smul' := by
    intro c a
    obtain ⟨v, rfl⟩ := toAeQuotient_surjective (U := U) (H := H) a
    rw [← toAeQuotient_smul (U := U) (H := H)]
    rw [Quotient_lift_toAeQuotient cover (ext_welldef cover) (c • v),
      Quotient_lift_toAeQuotient cover (ext_welldef cover) v]
    exact map_smul (extractionLinear cover) c v

theorem Ext_toAeQuotient (v : SquareFiniteFamily (U := U) (H := H)) :
    Ext cover (toAeQuotient v) = extractFamily cover v :=
  Quotient_lift_toAeQuotient cover (ext_welldef cover) v

theorem Ext_component (v : SquareFiniteFamily (U := U) (H := H)) (n : ℕ) :
    Ext cover (toAeQuotient v) n = component cover v n := by
  rw [Ext_toAeQuotient cover v]
  rfl

end DedekindZetaZeroFree.KPContActualCotangentPieceExtraction

namespace DedekindZetaZeroFree

open KPContActualCotangentCountableShrinking KPContActualCotangentMeasurableFamilies
open KPContActualCotangentPieceHilbertSum KPContActualCotangentPieceExtraction
open KPContActualCotangentBorelRefinement KPContCotangentOverlapRationalBranches
open KPContCotangentActualGenuineTwistIsotropy

theorem kp_cont_actual_cotangent_piece_extraction
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ)) (hμG : μG.IsHaarMeasure)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ) (hR : R.adelicHaar = μG)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (cover : CountableCover F ζ hζ U R P H) :
    (∀ v : Family (U := U) (H := H), squareFinite v → ∀ n : ℕ,
      Measurable (e cover v n) ∧
      (∀ (γ : Gamma (cover.chart n)) (y : (cover.chart n).domain),
        e cover v n (actualActionEquiv (cover.chart n) γ y) =
          actualTensor (cover.chart n) γ y (e cover v n y)) ∧
      (∀ y : (cover.chart n).domain, y ∉ liftedPiece cover n → e cover v n y = 0) ∧
      MemLp (e cover v n) 2 (cover.chart n).liftedMeasure) ∧
    (∀ (v : SquareFiniteFamily (U := U) (H := H)) (n : ℕ),
      (∫⁻ y in liftedPiece cover n,
        ENNReal.ofReal (‖localCoefficient cover v.val n y‖ ^ 2)
          ∂(cover.chart n).liftedMeasure) = ENNReal.ofReal (‖component cover v n‖ ^ 2)) ∧
    (∀ v : SquareFiniteFamily (U := U) (H := H),
      (∑' n, ENNReal.ofReal (‖component cover v n‖ ^ 2)) =
        (∫⁻ x, ENNReal.ofReal (normSquare v.val x : ℝ)
          ∂(baseMeasure (R := R) (P := P) (U := U))) ∧
      (∑' n, ENNReal.ofReal (‖component cover v n‖ ^ 2)) < ⊤ ∧
      Memℓp (component cover v) 2) ∧
    (∀ v w : SquareFiniteFamily (U := U) (H := H), AeEquivalent v.val w.val →
      ∀ n, component cover v n = component cover w n) ∧
    (∀ (v w : SquareFiniteFamily (U := U) (H := H)) (n : ℕ),
      component cover (v + w) n = component cover v n + component cover w n) ∧
    (∀ (c : ℂ) (v : SquareFiniteFamily (U := U) (H := H)) (n : ℕ),
      component cover (c • v) n = c • component cover v n) ∧
    (∀ (v : SquareFiniteFamily (U := U) (H := H)) (n : ℕ),
      Ext cover (toAeQuotient v) n = component cover v n) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv n
    exact ⟨measurable_e cover v n, fun γ y => e_equivariant cover v n γ y,
      fun y hy => e_supported cover v n y hy, memLp_e cover v hv n⟩
  · intro v n
    exact component_normSquare cover v n
  · intro v
    exact ⟨tsum_component_normSquare cover v, tsum_component_normSquare_lt_top cover v,
      memℓp_component cover v⟩
  · intro v w hvw n
    exact component_eq_of_aeEquivalent cover v w hvw n
  · intro v w n
    exact component_add cover v w n
  · intro c v n
    exact component_smul cover c v n
  · intro v n
    exact Ext_component cover v n

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.Cusps.ReducedRootFrames
section






noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Classical NumberField Topology ENNReal NNReal
namespace DedekindZetaZeroFree.KPMsResidualTailRestoration.SharpConstantTerm.FiberStability
open KPMsClearedTruncationL2
variable {F : Type} [Field F] [NumberField F]
variable {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {C : ModelData F ζ hζ} {D : Iwasawa F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}
variable {A : KPMsRationalCompactCrossPairing.RawCompactComparison F ζ hζ C D R P H}
variable {U : Level F ζ hζ}

 theorem level_frame_algebra {G : Type} [Group G] (h a f c e u : G)
    (hfa : Commute f a) (he : ∀ g : G, g * e = e * g) :
    h * f * (a * c * e * u) = h * (a * c * e * ((c⁻¹ * f * c) * u)) := by
  calc
    _ = h * (a * (f * c) * e * u) := by
      calc
        _ = h * (f * a * (c * e * u)) := by group
        _ = h * (a * f * (c * e * u)) := by rw [hfa.eq]
        _ = _ := by group
    _ = h * (a * c * ((c⁻¹ * f * c) * e) * u) := by group
    _ = _ := by rw [he]; group

end DedekindZetaZeroFree.KPMsResidualTailRestoration.SharpConstantTerm.FiberStability

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Characters.IdelicLocalRestriction
section






open scoped NumberField
open IsDedekindDomain

namespace DedekindZetaZeroFree.Detector.Conductor.LocalTwistSteps

open scoped Classical
open UniqueFactorizationMonoid RayClassBridge
open ClassFieldTheory.GlobalClassFieldComparison

private theorem count_nf (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) {I : Ideal (𝓞 F)} (hI : I ≠ 0) :
    FractionalIdeal.count F v (I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) =
      (Multiset.count v.asIdeal (normalizedFactors I) : ℤ) := by
 rw [FractionalIdeal.count_coe F v hI]
 congr 1
 open Associates in
 rw [factors_mk _ hI, count_some (irreducible_mk.mpr v.irreducible),
    ← Multiset.count_map_eq_count' _ _ Subtype.val_injective, map_subtype_coe_factors',
    factors_eq_normalizedFactors, ← Multiset.count_map_eq_count' _ _ (mk_injective (M := Ideal (𝓞 F)))]
private theorem away_ne_zero (F : Type) [Field F] [NumberField F]
 (v : HeightOneSpectrum (𝓞 F)) (I : Ideal (𝓞 F)) : Raw.idealAwayPrimePart F v I ≠ 0 := by
 exact prod_ne_zero_of_subset_normalizedFactors (Multiset.filter_subset _ _)
private theorem away_count (F : Type) [Field F] [NumberField F]
 (v w : HeightOneSpectrum (𝓞 F)) (I : Ideal (𝓞 F)) :
 FractionalIdeal.count F w (Raw.idealAwayPrimePart F v I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) =
   if w = v then 0 else (Multiset.count w.asIdeal (normalizedFactors I) : ℤ) := by
 rw [count_nf F w (away_ne_zero F v I)]
 rw [Raw.idealAwayPrimePart, normalizedFactors_prod_eq_self_of_subset (Multiset.filter_subset _ _)]
 by_cases h : w = v
 · subst w
   simp
 · have h' : w.asIdeal ≠ v.asIdeal := fun he => h (HeightOneSpectrum.ext he)
   simp [h, h']
private theorem away_le_pow (F : Type) [Field F] [NumberField F]
 (v w : HeightOneSpectrum (𝓞 F)) (hw : w ≠ v) (I : Ideal (𝓞 F)) (hI : I ≠ 0) :
 Raw.idealAwayPrimePart F v I ≤ w.asIdeal ^ (narrowIdealModulus F I hI).finitePart w := by
 have hdiv : w.asIdeal ^ (narrowIdealModulus F I hI).finitePart w ∣ Raw.idealAwayPrimePart F v I := by
   apply (dvd_iff_normalizedFactors_le_normalizedFactors (pow_ne_zero _ w.ne_bot) (away_ne_zero F v I)).mpr
   rw [Raw.idealAwayPrimePart, normalizedFactors_prod_eq_self_of_subset (Multiset.filter_subset _ _)]
   rw [normalizedFactors_pow, normalizedFactors_irreducible w.irreducible]
   have he : (narrowIdealModulus F I hI).finitePart w = (normalizedFactors I).count w.asIdeal := by
     rw [narrowIdealModulus_finitePart, count_nf F w hI, Int.toNat_natCast]
   rw [he]
   have h' : w.asIdeal ≠ v.asIdeal := fun he => hw (HeightOneSpectrum.ext he)
   have hrepl (n : ℕ) : n • ({w.asIdeal} : Multiset (Ideal (𝓞 F))) = Multiset.replicate n w.asIdeal := by
     induction n with
     | zero => simp
     | succ n hn => simp [succ_nsmul, hn, Multiset.replicate_succ, ← Multiset.singleton_add, add_comm]
   simpa [h', hrepl] using
     (Multiset.le_count_iff_replicate_le (a := w.asIdeal)
       (s := (normalizedFactors I).filter (fun p => p ≠ v.asIdeal))
       (n := (normalizedFactors I).count w.asIdeal)).mp (by simp [h'])
 exact Ideal.dvd_iff_le.mp hdiv
private theorem away_idele_primeTo (F : Type) [Field F] [NumberField F]
 (hc : NumberField.IsTotallyComplex F) (v : HeightOneSpectrum (𝓞 F))
 (m : Ideal (𝓞 F)) (hm : m ≠ 0) (a : 𝓞 F) (ha : a ≠ 0)
 (hcong : a - 1 ∈ Raw.idealAwayPrimePart F v m) :
 IdeleGroup.principalIdele F (Units.mk0 (a : F) (by exact_mod_cast ha)) /
   IdeleGroup.finitePlaceIdele v (Raw.integralElementLocalUnit F v a ha) ∈
 RayClass.idelePrimeToModulusSubgroup
   (ClassFieldTheory.GlobalClassFieldComparison.rayClassModulusToOriginal F (narrowIdealModulus F m hm)) := by
 letI := hc
 constructor
 · change _ ∈ (ClassFieldTheory.GlobalClassFieldComparison.rayClassModulusToOriginal F (narrowIdealModulus F m hm)).infiniteCongruenceSubgroup
   rw [RayClass.Modulus.mem_infiniteCongruenceSubgroup_iff]
   intro w hw
   exact False.elim ((NumberField.InfinitePlace.not_isReal_iff_isComplex.mpr
     (NumberField.IsTotallyComplex.isComplex w.1)) w.2)
 · intro w hw
   change IdeleGroup.finiteComponent w
     (IdeleGroup.principalIdele F (Units.mk0 (a : F) (by exact_mod_cast ha)) /
       IdeleGroup.finitePlaceIdele v (Raw.integralElementLocalUnit F v a ha)) ∈ _
   rw [map_div]
   change ClassFieldTheory.finitePlaceUnitEmbedding w
     (Units.mk0 (a : F) (by exact_mod_cast ha)) / _ ∈ _
   by_cases h : w = v
   · subst w
     rw [IdeleGroup.finitePlaceIdele_finiteComponent_same]
     have he : ClassFieldTheory.finitePlaceUnitEmbedding v
         (Units.mk0 (a : F) (by exact_mod_cast ha)) = Raw.integralElementLocalUnit F v a ha := by
       apply Units.ext
       rfl
     rw [he]
     simpa only [div_self'] using (RayClass.localHigherUnitGroup v
       ((ClassFieldTheory.GlobalClassFieldComparison.rayClassModulusToOriginal F
          (narrowIdealModulus F m hm)).finitePart v)).one_mem
   · rw [IdeleGroup.finitePlaceIdele_finiteComponent_of_ne v w _ h, div_one]
     apply (integral_mem_rayLocalHigherUnitGroup_iff F w _
       (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hw)) a ha _ rfl).mpr
     exact away_le_pow F v w h m hm hcong
private theorem away_idele_ideal (F : Type) [Field F] [NumberField F]
 (v : HeightOneSpectrum (𝓞 F)) (a : 𝓞 F) (ha : a ≠ 0) :
 IdeleGroup.fractionalIdeal
   (IdeleGroup.principalIdele F (Units.mk0 (a : F) (by exact_mod_cast ha)) /
     IdeleGroup.finitePlaceIdele v (Raw.integralElementLocalUnit F v a ha)) =
 integralUnit F (Raw.idealAwayPrimePart F v (Ideal.span {a}))
   (away_ne_zero F v _) := by
 have he (w : HeightOneSpectrum (𝓞 F)) : ClassFieldTheory.finitePlaceUnitEmbedding w
     (Units.mk0 (a : F) (by exact_mod_cast ha)) = Raw.integralElementLocalUnit F w a ha := by
   apply Units.ext
   rfl
 have hp : IdeleGroup.fractionalIdeal
     (IdeleGroup.principalIdele F (Units.mk0 (a : F) (by exact_mod_cast ha))) =
     integralUnit F (Ideal.span {a}) (by simpa using ha) := by
   rw [IdeleGroup.fractionalIdeal_principalIdele]
   apply Units.ext
   rw [coe_toPrincipalIdeal]
   change FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (a : F) =
     (Ideal.span {a} : FractionalIdeal (nonZeroDivisors (𝓞 F)) F)
   rw [FractionalIdeal.coeIdeal_span_singleton]
 have hc (z : IdeleGroup F) (w : HeightOneSpectrum (𝓞 F)) :
     FractionalIdeal.count F w
       (IdeleGroup.fractionalIdeal z : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) =
       (FiniteIdeleGroup.localOrder w (IdeleGroup.finiteComponent w z)).toAdd := by
   change FractionalIdeal.count F w
     (((FractionalIdealGroup.factorization (K := F)) (FiniteIdeleGroup.valuationVector z.2) :
       FractionalIdealGroup F) : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) = _
   rw [FractionalIdealGroup.count_factorization, FiniteIdeleGroup.valuationVector_apply]
   rfl
 apply FractionalIdealGroup.ext_count
 intro w
 rw [hc]
 change _ = FractionalIdeal.count F w
   (Raw.idealAwayPrimePart F v (Ideal.span {a}) : FractionalIdeal (nonZeroDivisors (𝓞 F)) F)
 rw [away_count]
 rw [map_div]
 by_cases hw : w = v
 · subst w
   rw [IdeleGroup.finitePlaceIdele_finiteComponent_same]
   change (FiniteIdeleGroup.localOrder v (ClassFieldTheory.finitePlaceUnitEmbedding v
     (Units.mk0 (a : F) (by exact_mod_cast ha)) / Raw.integralElementLocalUnit F v a ha)).toAdd = _
   rw [he, div_self', map_one]
   simp
 · rw [IdeleGroup.finitePlaceIdele_finiteComponent_of_ne v w _ hw, div_one]
   rw [if_neg hw, ← count_nf F w (show (Ideal.span {a} : Ideal (𝓞 F)) ≠ 0 by simpa using ha)]
   rw [← hc, hp]
   rfl

private theorem primeTo_idele_evaluation (F : Type) [Field F] [NumberField F] (hc : NumberField.IsTotallyComplex F)
 (m : Ideal (𝓞 F)) (hm : m ≠ ⊥) (η : RayClassCharacter F m)
 (a : IdeleGroup F) (ha : a ∈ RayClass.idelePrimeToModulusSubgroup
  (rayClassModulusToOriginal F (narrowIdealModulus F m hm))) :
 ideleClassCharacter F hc m hm η (QuotientGroup.mk' (IdeleGroup.principalSubgroup F) a) =
 fractionalCharacter F m hm η
   ⟨IdeleGroup.fractionalIdeal a, RayClass.fractionalIdeal_mem_primeToModulusIdeals _ a ha⟩ := by
 let M := narrowIdealModulus F m hm
 let M' := rayClassModulusToOriginal F M
 let A : RayClass.idelePrimeToModulusSubgroup M' := ⟨a,ha⟩
 let I : ClassFieldTheory.rayClassPrimeToIdeals M :=
   ⟨IdeleGroup.fractionalIdeal a, RayClass.fractionalIdeal_mem_primeToModulusIdeals _ a ha⟩
 have he : rayClassGroupEquivOriginalIdele F M
     (QuotientGroup.mk' (ClassFieldTheory.rayPrincipalIdealSubgroupInPrimeTo M) I) =
       QuotientGroup.mk' M'.congruenceSubgroup
         (QuotientGroup.mk' (IdeleGroup.principalSubgroup F) a) := by
   apply (RayClass.rayClassGroupEquivIdealRayClassGroup M').injective
   simp only [rayClassGroupEquivOriginalIdele, MulEquiv.trans_apply,
      MulEquiv.apply_symm_apply]
   have hI : rayClassGroupEquivOriginal F M
       (QuotientGroup.mk' (ClassFieldTheory.rayPrincipalIdealSubgroupInPrimeTo M) I) =
       RayClass.idealRayProjection M' A := by
     rfl
   rw [hI]
   symm
   rw [RayClass.rayClassGroupEquivIdealRayClassGroup, MulEquiv.trans_apply,
     MulEquiv.trans_apply]
   have hproj : RayClass.rayClassGroupEquivIdeleQuotient M'
       (QuotientGroup.mk' M'.congruenceSubgroup
         (QuotientGroup.mk' (IdeleGroup.principalSubgroup F) a)) =
       RayClass.primeToRayClassProjection M' A := by
     rfl
   rw [hproj, ← RayClass.quotientRaySubgroupEquivIdeleRayQuotient_mk,
     MulEquiv.symm_apply_apply, RayClass.quotientRaySubgroupEquivIdealRayClassGroup_mk]
   exact (MulEquiv.apply_symm_apply _ _).symm
 change rayCharacter F hc m hm η
   ((rayClassGroupEquivOriginalIdele F M).symm
     (QuotientGroup.mk' M'.congruenceSubgroup
       (QuotientGroup.mk' (IdeleGroup.principalSubgroup F) a))) = _
 rw [← he, MulEquiv.symm_apply_apply]
 exact DFunLike.congr_fun (rayCharacter_comp_quotient F hc m hm η) I

theorem idelic_restriction_is_raw_local_component
    (F : Type) [Field F] [NumberField F] (hc : NumberField.IsTotallyComplex F)
    (χ : PrimitiveFrequencyCharacter F) (v : HeightOneSpectrum (𝓞 F))
    (δ : (v.adicCompletion F)ˣ →ₜ* ℂˣ)
    (hδ : ∀ u : (v.adicCompletion F)ˣ,
      δ u = RayClassBridge.ideleClassCharacter F hc
        χ.conductor χ.conductor_ne_zero χ.character
        (IdeleGroup.finitePlaceIdeleClass v u)) :
    Raw.IsFrequencyLocalComponent F χ v δ := by
  classical
  intro a ha hcong
  let x : Fˣ := Units.mk0 (a : F) (by exact_mod_cast ha)
  let u := Raw.integralElementLocalUnit F v a ha
  let z := IdeleGroup.principalIdele F x / IdeleGroup.finitePlaceIdele v u
  let I := Raw.idealAwayPrimePart F v (Ideal.span {a})
  have hz := away_idele_primeTo F hc v χ.conductor χ.conductor_ne_zero a ha hcong
  have hid := away_idele_ideal F v a ha
  have hI : I ≠ ⊥ := away_ne_zero F v _
  have hcop : I ⊔ χ.conductor = ⊤ := by
    apply (integralUnit_mem_primeTo_iff F χ.conductor χ.conductor_ne_zero I hI).mp
    have hh := RayClass.fractionalIdeal_mem_primeToModulusIdeals _ z hz
    rw [hid] at hh
    exact hh
  have heval := primeTo_idele_evaluation F hc χ.conductor χ.conductor_ne_zero χ.character z hz
  have heq : (⟨IdeleGroup.fractionalIdeal z,
      RayClass.fractionalIdeal_mem_primeToModulusIdeals _ z hz⟩ :
      ClassFieldTheory.rayClassPrimeToIdeals
        (narrowIdealModulus F χ.conductor χ.conductor_ne_zero)) =
      integralPrimeTo F χ.conductor χ.conductor_ne_zero I hI hcop := by
    apply Subtype.ext
    exact hid
  rw [heq] at heval
  have hprin : QuotientGroup.mk' (IdeleGroup.principalSubgroup F)
      (IdeleGroup.principalIdele F x) = 1 := by
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact ⟨x, rfl⟩
  have hzclass : QuotientGroup.mk' (IdeleGroup.principalSubgroup F) z =
      (IdeleGroup.finitePlaceIdeleClass v u)⁻¹ := by
    change QuotientGroup.mk' (IdeleGroup.principalSubgroup F)
      (IdeleGroup.principalIdele F x / IdeleGroup.finitePlaceIdele v u) = _
    rw [map_div, hprin, one_div]
    rfl
  rw [hzclass, map_inv] at heval
  have hcval := congrArg (fun y : ℂˣ => (y : ℂ)) heval
  rw [fractionalCharacter_integral] at hcval
  change (δ u : ℂ) = (χ.character I)⁻¹
  rw [hδ]
  rw [Units.val_inv_eq_inv_val] at hcval
  exact inv_eq_iff_eq_inv.mp hcval

end DedekindZetaZeroFree.Detector.Conductor.LocalTwistSteps

end
