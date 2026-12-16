-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0256
public import DZ436.P0258
public import DZ436.P0219
public import DZ436.P0254
public import DZ436.P0246

@[expose] public section

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.ClosedCellEvaluation
section






noncomputable section

namespace DedekindZetaZeroFree.KPJacquetClosedCellBump

open scoped NumberField NNReal Classical
open NumberField IsDedekindDomain
open KPLocalSmoothRepresentation

variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
  (w : HeightOneSpectrum (RingOfIntegers F)) (m : ℕ)

variable (hm : KPLocalChartTopology.MatrixChartDepth F w m)

variable {E : Type*} [AddCommGroup E] [Module ℂ E]
  (τB : Representation ℂ (Borel F ζ hζ w) E)

def inducingRepresentation : Representation ℂ (Borel F ζ hζ w) E :=
  letI := finiteCoverTopology F ζ hζ w m
  letI := (KPPGLLocalCover.finite_topological_cover F ζ hζ w m hm).2.2.1
  normalizedSectionRepresentation (Borel F ζ hζ w) τB (dB F ζ hζ w)

def inducedRepresentation :
    Representation ℂ (FiniteCover F ζ hζ w) (Induced F ζ hζ w m τB) :=
  letI := finiteCoverTopology F ζ hζ w m
  letI := (KPPGLLocalCover.finite_topological_cover F ζ hζ w m hm).2.2.1
  smoothIndRepresentation (Borel F ζ hζ w) τB (dB F ζ hζ w)

def ev1 : Induced F ζ hζ w m τB →ₗ[ℂ] E where
  toFun f := f.val.val 1
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

include hm

private theorem projection_continuous :
    letI := finiteCoverTopology F ζ hζ w m
    Continuous (projection F ζ hζ w) := by
  letI := finiteCoverTopology F ζ hζ w m
  have ho : Continuous (ordinaryPGLMap F w) := by
    apply (QuotientGroup.isQuotientMap_mk (KPPGLLocalCover.scalarSubgroup F (Sum.inr w))).continuous_iff.mpr
    change Continuous (Matrix.ProjGenLinGroup.mk (n := Fin 2) (R := KPRankOneInduction.LocalField F w))
    exact (QuotientGroup.isQuotientMap_mk _).continuous
  exact ho.comp (KPPGLLocalCover.finite_topological_cover F ζ hζ w m hm).2.2.2.1.continuous

theorem inducingRepresentation_smooth (hm : KPLocalChartTopology.MatrixChartDepth F w m)
    (hτB : letI := finiteCoverTopology F ζ hζ w m; SmoothRepresentation τB) :
    letI := finiteCoverTopology F ζ hζ w m
    SmoothRepresentation (inducingRepresentation F ζ hζ w τB) := by
  letI := finiteCoverTopology F ζ hζ w m
  letI := (KPPGLLocalCover.finite_topological_cover F ζ hζ w m hm).2.2.1
  have hd := KPRankOneInduction.dB_locallyConstant F w (projection F ζ hζ w)
    (projection_continuous F ζ hζ w m hm)
  let D : OpenSubgroup (Borel F ζ hζ w) := ⟨(dB F ζ hζ w).ker, hd.isOpen_fiber 1⟩
  intro e
  obtain ⟨J, hJ⟩ := hτB e
  refine ⟨J ⊓ D, ?_⟩
  intro b hb
  have hbD : dB F ζ hζ w b = 1 := hb.2
  change (((dB F ζ hζ w b : ℝ≥0) : ℝ) : ℂ) • τB b e = e
  rw [hbD, hJ b hb.1]
  simp

theorem ev1_borel (b : Borel F ζ hζ w) (f : Induced F ζ hζ w m τB) :
    ev1 F ζ hζ w m τB
      (inducedRepresentation F ζ hζ w m hm τB b.val f) =
    inducingRepresentation F ζ hζ w τB b (ev1 F ζ hζ w m τB f) := by
  letI := finiteCoverTopology F ζ hζ w m
  letI := (KPPGLLocalCover.finite_topological_cover F ζ hζ w m hm).2.2.1
  change f.val.val (1 * b.val) = inducingRepresentation F ζ hζ w τB b (f.val.val 1)
  simpa [inducingRepresentation] using f.val.property b 1

theorem ev1_smooth_borel (hτB : letI := finiteCoverTopology F ζ hζ w m; SmoothRepresentation τB) :
    letI := finiteCoverTopology F ζ hζ w m
    SmoothRepresentation
      (G := FiniteCover F ζ hζ w) (V := Induced F ζ hζ w m τB)
      (inducedRepresentation F ζ hζ w m hm τB) ∧
    SmoothRepresentation (inducingRepresentation F ζ hζ w τB) := by
  letI := finiteCoverTopology F ζ hζ w m
  letI := (KPPGLLocalCover.finite_topological_cover F ζ hζ w m hm).2.2.1
  exact ⟨smoothIndRepresentation_smooth _ _ _,
    inducingRepresentation_smooth F ζ hζ w m hm τB hm hτB⟩

private theorem exists_compact_open_in (U : Set (FiniteCover F ζ hζ w))
    (hU : letI := finiteCoverTopology F ζ hζ w m; U ∈ nhds 1) :
    letI := finiteCoverTopology F ζ hζ w m
    ∃ L : compactOpenLevel F ζ hζ w m, (L.toOpenSubgroup : Set _) ⊆ U := by
  letI := KPLocalChartTopology.translatedTopology F ζ hζ w m
  letI := finiteCoverTopology F ζ hζ w m
  letI := (KPLocalChartTopology.finite_topological_group F ζ hζ w m hm).2.2
  letI := (KPPGLLocalCover.finite_topological_cover F ζ hζ w m hm).2.2.1
  obtain ⟨s, hs, hi, hp⟩ := KPDeepRawSplitting.raw_section_splitting F ζ hζ w m
    (fun g hg h hh => KPDeepRawSplitting.sigmaTwo_eq_one_on_Gamma F ζ hζ w m hm.2 g h hg hh)
  have heq : (s : _ → KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr w)) =
      KPLocalChartTopology.translatedChart F ζ hζ w m 1 := by
    funext k
    simpa [KPLocalChartTopology.translatedChart] using hs k
  have ho : Topology.IsOpenEmbedding s := heq ▸
    KPLocalChartTopology.translatedChart_isOpenEmbedding F ζ hζ w m hm 1
  let q := KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr w)
  have hq : Continuous q := (QuotientGroup.isQuotientMap_mk _).continuous
  have hpre : (q ∘ s) ⁻¹' U ∈ nhds (1 : KPLocalCube.Gamma F w m) := by
    have ht := (hq.comp ho.continuous).continuousAt (x := (1 : KPLocalCube.Gamma F w m))
    exact ht.preimage_mem_nhds (by simpa using hU)
  rw [nhds_subtype] at hpre
  obtain ⟨V, hV, hVU⟩ := Filter.mem_comap.mp hpre
  obtain ⟨r, hr, hrV⟩ := (KPLocalCube.Gamma_nhds_basis F w m hm.1).mem_iff.mp hV
  have hsub : KPLocalCube.Gamma F w r ≤ KPLocalCube.Gamma F w m := by
    rintro _ ⟨g, hg, rfl⟩
    refine ⟨g, ?_, rfl⟩
    apply (KPLocalCube.mem_integerCongruence_iff F w m g).mpr
    intro i j
    exact Ideal.pow_le_pow_right hr ((KPLocalCube.mem_integerCongruence_iff F w r g).mp hg i j)
  let i : KPLocalCube.Gamma F w r →* KPLocalCube.Gamma F w m := Subgroup.inclusion hsub
  let t := s.comp i
  have ht : Continuous t := ho.continuous.comp (continuous_subtype_val.subtype_mk _)
  have htrange : Set.range t = s '' {k : KPLocalCube.Gamma F w m | k.val ∈ KPLocalCube.Gamma F w r} := by
    ext x
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨i k, k.property, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨⟨k.val, hk⟩, rfl⟩
  have hto : IsOpen (Set.range t) := by
    rw [htrange]
    exact ho.isOpenMap _ ((KPLocalCube.Gamma_compact_open F w r (hm.1.trans hr)).2.preimage continuous_subtype_val)
  let Lgroup := (q.comp t).range
  have hLrange : (Lgroup : Set (FiniteCover F ζ hζ w)) = q '' Set.range t := by
    ext x
    simp [Lgroup, MonoidHom.mem_range, Set.mem_image, Function.comp_def]
  have hLo : IsOpen (Lgroup : Set (FiniteCover F ζ hζ w)) := by
    rw [hLrange]
    exact QuotientGroup.isOpenMap_coe _ hto
  have hLc : IsCompact (Lgroup : Set (FiniteCover F ζ hζ w)) := by
    letI : CompactSpace (KPLocalCube.Gamma F w r) :=
      isCompact_iff_compactSpace.mp (KPLocalCube.Gamma_compact_open F w r (hm.1.trans hr)).1
    exact isCompact_range (hq.comp ht)
  refine ⟨⟨⟨Lgroup, hLo⟩, hLc⟩, ?_⟩
  rintro x ⟨k, rfl⟩
  exact hVU (hrV k.property)

theorem exists_bump_level (hm : KPLocalChartTopology.MatrixChartDepth F w m)
    (hτB : letI := finiteCoverTopology F ζ hζ w m; SmoothRepresentation τB) (e : E) :
    letI := finiteCoverTopology F ζ hζ w m
    ∃ L : compactOpenLevel F ζ hζ w m,
      ∀ b : Borel F ζ hζ w, b.val ∈ L.toOpenSubgroup →
        inducingRepresentation F ζ hζ w τB b e = e := by
  letI := finiteCoverTopology F ζ hζ w m
  letI := (KPPGLLocalCover.finite_topological_cover F ζ hζ w m hm).2.2.1
  obtain ⟨J, hJ⟩ := inducingRepresentation_smooth F ζ hζ w m hm τB hm hτB e
  have hJn : (J : Set (Borel F ζ hζ w)) ∈ nhds (1 : Borel F ζ hζ w) := J.mem_nhds_one
  rw [nhds_subtype] at hJn
  obtain ⟨U, hU, hUJ⟩ := Filter.mem_comap.mp hJn
  obtain ⟨L, hLU⟩ := exists_compact_open_in F ζ hζ w m hm U hU
  exact ⟨L, fun b hb => hJ b (hUJ (hLU hb))⟩

def InBorelLevel (L : compactOpenLevel F ζ hζ w m)
    (g : FiniteCover F ζ hζ w) : Prop :=
  letI := finiteCoverTopology F ζ hζ w m
  ∃ b : Borel F ζ hζ w, ∃ l : L.toOpenSubgroup, g = b.val * l.val

def bumpFunction (e : E) (L : compactOpenLevel F ζ hζ w m)
    (g : FiniteCover F ζ hζ w) : E :=
  if hg : InBorelLevel F ζ hζ w m L g then
    inducingRepresentation F ζ hζ w τB (Classical.choose hg) e
  else 0

variable (e : E) (L : compactOpenLevel F ζ hζ w m)
  (hL : letI := finiteCoverTopology F ζ hζ w m; ∀ b : Borel F ζ hζ w, b.val ∈ L.toOpenSubgroup →
    inducingRepresentation F ζ hζ w τB b e = e)

include hL

theorem bump_well_defined (b b' : Borel F ζ hζ w)
    (l l' : letI := finiteCoverTopology F ζ hζ w m; L.toOpenSubgroup) (h : b.val * l.val = b'.val * l'.val) :
    inducingRepresentation F ζ hζ w τB b e =
      inducingRepresentation F ζ hζ w τB b' e := by
  letI := finiteCoverTopology F ζ hζ w m
  let c : Borel F ζ hζ w := b'⁻¹ * b
  have hc : c.val ∈ L.toOpenSubgroup := by
    have heq : c.val = l'.val * l.val⁻¹ := by
      change b'.val⁻¹ * b.val = l'.val * l.val⁻¹
      calc
        _ = b'.val⁻¹ * (b.val * l.val) * l.val⁻¹ := by group
        _ = l'.val * l.val⁻¹ := by rw [h]; group
    rw [heq]
    exact L.toOpenSubgroup.mul_mem l'.property (L.toOpenSubgroup.inv_mem l.property)
  have hb : b = b' * c := by dsimp [c]; group
  rw [hb, map_mul, Module.End.mul_apply, hL c hc]

theorem bumpFunction_on (b : Borel F ζ hζ w) (l : letI := finiteCoverTopology F ζ hζ w m; L.toOpenSubgroup) :
    bumpFunction F ζ hζ w m τB e L (b.val * l.val) =
      inducingRepresentation F ζ hζ w τB b e := by
  letI := finiteCoverTopology F ζ hζ w m
  have hg : InBorelLevel F ζ hζ w m L (b.val * l.val) := ⟨b, l, rfl⟩
  rw [bumpFunction, dif_pos hg]
  obtain ⟨l', hl'⟩ := Classical.choose_spec hg
  exact bump_well_defined F ζ hζ w m hm τB e L hL _ b l' l hl'.symm

theorem bumpFunction_off (g : FiniteCover F ζ hζ w)
    (hg : ¬ InBorelLevel F ζ hζ w m L g) :
    bumpFunction F ζ hζ w m τB e L g = 0 := by
  exact dif_neg hg

theorem bumpFunction_right_fixed (g : FiniteCover F ζ hζ w)
    (l : letI := finiteCoverTopology F ζ hζ w m; L.toOpenSubgroup) :
    bumpFunction F ζ hζ w m τB e L (g * l.val) =
      bumpFunction F ζ hζ w m τB e L g := by
  letI := finiteCoverTopology F ζ hζ w m
  by_cases hg : InBorelLevel F ζ hζ w m L g
  · obtain ⟨b, k, rfl⟩ := hg
    have heq : b.val * k.val * l.val = b.val * (k * l).val := mul_assoc _ _ _
    rw [heq, bumpFunction_on F ζ hζ w m hm τB e L hL,
      bumpFunction_on F ζ hζ w m hm τB e L hL]
  · have hgl : ¬ InBorelLevel F ζ hζ w m L (g * l.val) := by
      rintro ⟨b, k, hk⟩
      apply hg
      refine ⟨b, k * l⁻¹, ?_⟩
      calc
        g = (g * l.val) * l.val⁻¹ := by group
        _ = b.val * (k * l⁻¹).val := by rw [hk]; exact mul_assoc _ _ _
    rw [bumpFunction_off F ζ hζ w m hm τB e L hL _ hgl,
      bumpFunction_off F ζ hζ w m hm τB e L hL _ hg]

theorem bumpFunction_covariance (b : Borel F ζ hζ w)
    (g : FiniteCover F ζ hζ w) :
    bumpFunction F ζ hζ w m τB e L (b.val * g) =
      inducingRepresentation F ζ hζ w τB b
        (bumpFunction F ζ hζ w m τB e L g) := by
  letI := finiteCoverTopology F ζ hζ w m
  by_cases hg : InBorelLevel F ζ hζ w m L g
  · obtain ⟨c, l, rfl⟩ := hg
    have heq : b.val * (c.val * l.val) = (b * c).val * l.val := (mul_assoc _ _ _).symm
    rw [heq, bumpFunction_on F ζ hζ w m hm τB e L hL,
      bumpFunction_on F ζ hζ w m hm τB e L hL,
      map_mul, Module.End.mul_apply]
  · have hbg : ¬ InBorelLevel F ζ hζ w m L (b.val * g) := by
      rintro ⟨c, l, hc⟩
      apply hg
      refine ⟨b⁻¹ * c, l, ?_⟩
      calc
        g = b.val⁻¹ * (b.val * g) := by group
        _ = (b⁻¹ * c).val * l.val := by rw [hc]; exact (mul_assoc _ _ _).symm
    rw [bumpFunction_off F ζ hζ w m hm τB e L hL _ hbg,
      bumpFunction_off F ζ hζ w m hm τB e L hL _ hg, map_zero]

def bumpSection (hm : KPLocalChartTopology.MatrixChartDepth F w m) (e : E) (L : compactOpenLevel F ζ hζ w m)
    (hL : letI := finiteCoverTopology F ζ hζ w m
      ∀ b : Borel F ζ hζ w, b.val ∈ L.toOpenSubgroup →
        inducingRepresentation F ζ hζ w τB b e = e) :
    Induced F ζ hζ w m τB :=
  ⟨⟨bumpFunction F ζ hζ w m τB e L, by
    letI := finiteCoverTopology F ζ hζ w m
    letI := (KPPGLLocalCover.finite_topological_cover F ζ hζ w m hm).2.2.1
    exact bumpFunction_covariance F ζ hζ w m hm τB e L hL⟩, by
    letI := finiteCoverTopology F ζ hζ w m
    letI := (KPPGLLocalCover.finite_topological_cover F ζ hζ w m hm).2.2.1
    apply Submodule.subset_span
    refine ⟨L.toOpenSubgroup, ?_⟩
    intro l hl
    apply Subtype.ext
    funext g
    exact bumpFunction_right_fixed F ζ hζ w m hm τB e L hL g ⟨l, hl⟩⟩

theorem ev1_bumpSection :
    ev1 F ζ hζ w m τB (bumpSection F ζ hζ w m τB hm e L hL) = e := by
  letI := finiteCoverTopology F ζ hζ w m
  change bumpFunction F ζ hζ w m τB e L 1 = e
  simpa using bumpFunction_on F ζ hζ w m hm τB e L hL 1 1

omit hL

theorem ev1_surjective (hm : KPLocalChartTopology.MatrixChartDepth F w m)
    (hτB : letI := finiteCoverTopology F ζ hζ w m; SmoothRepresentation τB) :
    Function.Surjective (ev1 F ζ hζ w m τB) := by
  intro e
  obtain ⟨L, hL⟩ := exists_bump_level F ζ hζ w m hm τB hm hτB e
  exact ⟨bumpSection F ζ hζ w m τB hm e L hL,
    ev1_bumpSection F ζ hζ w m hm τB e L hL⟩

omit hL hm in

theorem upperRoot_mem_borel (x : Multiplicative (KPRankOneInduction.LocalField F w)) :
    upperRoot F ζ hζ w x ∈ Borel F ζ hζ w := by
  change projection F ζ hζ w (upperRoot F ζ hζ w x) ∈ KPRankOneInduction.upperBorel F w
  have hn : projection F ζ hζ w (upperRoot F ζ hζ w x) =
      KPRankOneInduction.upperRootElement F w (Multiplicative.toAdd x) := by
    change Matrix.ProjGenLinGroup.mk (KubotaRankTwo.n _ _) =
      Matrix.ProjGenLinGroup.mk (KPRankOneInduction.upperRootMatrix F w _)
    rfl
  rw [hn]
  exact KPRankOneInduction.upperRootElement_mem F w _

def torusInBorel (h : Torus F ζ hζ w) : Borel F ζ hζ w :=
  ⟨h.val, by
    letI := finiteCoverTopology F ζ hζ w m
    letI := (KPPGLLocalCover.finite_topological_cover F ζ hζ w m hm).2.2.1
    exact KPRankOneInduction.coveredTorus_le_Borel F w
      (projection F ζ hζ w) h.property⟩

def rootInBorel (x : Multiplicative (KPRankOneInduction.LocalField F w)) :
    Borel F ζ hζ w :=
  ⟨upperRoot F ζ hζ w x, upperRoot_mem_borel F ζ hζ w x⟩

section TorusInduction

omit hL

variable (q : Borel F ζ hζ w →* Torus F ζ hζ w)
  (τ : Representation ℂ (Torus F ζ hζ w) E)

theorem inflatedRepresentation_smooth
    (hm : KPLocalChartTopology.MatrixChartDepth F w m)
    (hqContinuous : letI := finiteCoverTopology F ζ hζ w m; Continuous q)
    (hτ : letI := finiteCoverTopology F ζ hζ w m; SmoothRepresentation τ) :
    letI := finiteCoverTopology F ζ hζ w m
    SmoothRepresentation (inflatedRepresentation F ζ hζ w q τ) := by
  letI := finiteCoverTopology F ζ hζ w m
  intro e
  obtain ⟨J, hJ⟩ := hτ e
  exact ⟨J.comap q hqContinuous, fun b hb => hJ (q b) hb⟩

theorem ev1_upperRoot
    (hqN : ∀ x, q (rootInBorel F ζ hζ w x) = 1)
    (x : Multiplicative (KPRankOneInduction.LocalField F w))
    (f : PrincipalSeries F ζ hζ w m q τ) :
    ev1 F ζ hζ w m (inflatedRepresentation F ζ hζ w q τ)
      (inducedRepresentation F ζ hζ w m hm
        (inflatedRepresentation F ζ hζ w q τ) (upperRoot F ζ hζ w x) f) =
      ev1 F ζ hζ w m (inflatedRepresentation F ζ hζ w q τ) f := by
  letI := finiteCoverTopology F ζ hζ w m
  letI := (KPPGLLocalCover.finite_topological_cover F ζ hζ w m hm).2.2.1
  have hev := ev1_borel F ζ hζ w m hm (inflatedRepresentation F ζ hζ w q τ)
    (rootInBorel F ζ hζ w x) f
  dsimp only [rootInBorel] at hev
  rw [hev]
  have hn : projection F ζ hζ w (upperRoot F ζ hζ w x) =
      KPRankOneInduction.upperRootElement F w (Multiplicative.toAdd x) := by
    change Matrix.ProjGenLinGroup.mk (KubotaRankTwo.n _ _) =
      Matrix.ProjGenLinGroup.mk (KPRankOneInduction.upperRootMatrix F w _)
    rfl
  have hd := KPRankOneInduction.deltaB_upperRoot F w (projection F ζ hζ w)
    (Multiplicative.toAdd x) (rootInBorel F ζ hζ w x) hn
  change (((dB F ζ hζ w (rootInBorel F ζ hζ w x) : ℝ≥0) : ℝ) : ℂ) •
    τ (q (rootInBorel F ζ hζ w x)) _ = _
  rw [hqN]
  unfold KPLocalSmoothRepresentation.dB KPRankOneInduction.dB
  rw [KPRankOneInduction.halfModulus_eq, hd]
  simp

theorem ev1_torus
    (hqH : ∀ h, q (torusInBorel F ζ hζ w m hm h) = h)
    (h : Torus F ζ hζ w) (f : PrincipalSeries F ζ hζ w m q τ) :
    ev1 F ζ hζ w m (inflatedRepresentation F ζ hζ w q τ)
      (inducedRepresentation F ζ hζ w m hm
        (inflatedRepresentation F ζ hζ w q τ) h.val f) =
      (Real.sqrt ((deltaB F ζ hζ w (torusInBorel F ζ hζ w m hm h) : ℝ≥0) : ℝ) : ℂ) •
        τ h (ev1 F ζ hζ w m (inflatedRepresentation F ζ hζ w q τ) f) := by
  letI := finiteCoverTopology F ζ hζ w m
  letI := (KPPGLLocalCover.finite_topological_cover F ζ hζ w m hm).2.2.1
  have hev := ev1_borel F ζ hζ w m hm (inflatedRepresentation F ζ hζ w q τ)
    (torusInBorel F ζ hζ w m hm h) f
  dsimp only [torusInBorel] at hev
  rw [hev]
  change (((dB F ζ hζ w (torusInBorel F ζ hζ w m hm h) : ℝ≥0) : ℝ) : ℂ) •
      τ (q (torusInBorel F ζ hζ w m hm h)) _ = _
  rw [hqH]
  unfold KPLocalSmoothRepresentation.dB KPRankOneInduction.dB
  rw [KPRankOneInduction.halfModulus_eq]

end TorusInduction

end DedekindZetaZeroFree.KPJacquetClosedCellBump

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Jacquet.InductionReciprocity
section






noncomputable section

namespace DedekindZetaZeroFree.KPLocalInductionJacquetReciprocity

open scoped NumberField NNReal
open NumberField IsDedekindDomain
open KPLocalSmoothRepresentation

variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
  (w : HeightOneSpectrum (RingOfIntegers F)) (m : ℕ)
  (hm : KPLocalChartTopology.MatrixChartDepth F w m)

def torusToBorel : Torus F ζ hζ w →* Borel F ζ hζ w := by
  letI := finiteCoverTopology F ζ hζ w m
  letI := (KPPGLLocalCover.finite_topological_cover F ζ hζ w m hm).2.2.1
  exact Subgroup.inclusion
    (KPRankOneInduction.coveredTorus_le_Borel F w (projection F ζ hζ w))

theorem upperRoot_mem_borel (x : Multiplicative (KPRankOneInduction.LocalField F w)) :
    upperRoot F ζ hζ w x ∈ Borel F ζ hζ w := by
  exact KPJacquetClosedCellBump.upperRoot_mem_borel F ζ hζ w x

private theorem ordinaryPGLMap_injective : Function.Injective (ordinaryPGLMap F w) := by
  letI := KPPGLLocalCover.scalarSubgroup_normal F (Sum.inr w)
  intro a b
  induction a using Quotient.inductionOn with | _ A =>
    induction b using Quotient.inductionOn with | _ B =>
      intro h
      change Matrix.ProjGenLinGroup.mk A = Matrix.ProjGenLinGroup.mk B at h
      obtain ⟨u, hu⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp h
      apply (QuotientGroup.mk'_eq_mk' _).mpr
      exact ⟨KPScalarSplitCentral.scalarMatrix F (Sum.inr w) u, ⟨u, rfl⟩, hu⟩

private theorem projection_kernel_central :
    (projection F ζ hζ w).ker ≤ Subgroup.center (FiniteCover F ζ hζ w) := by
  letI := KPPGLLocalCover.scalarSubgroup_normal F (Sum.inr w)
  intro g hg
  have he : KPPGLLocalCover.projection F ζ hζ (Sum.inr w) g = 1 := by
    apply ordinaryPGLMap_injective F w
    exact hg
  apply KPPGLLocalCover.centralInjection_range_le_center F ζ hζ (Sum.inr w)
  rw [KPPGLLocalCover.range_centralInjection_eq_ker_projection]
  exact he

private theorem projection_kernel_finite : Finite (projection F ζ hζ w).ker := by
  letI := KPPGLLocalCover.scalarSubgroup_normal F (Sum.inr w)
  have hex (g : (projection F ζ hζ w).ker) :
      ∃ z, KPPGLLocalCover.centralInjection F ζ hζ (Sum.inr w) z = g.val := by
    have he : KPPGLLocalCover.projection F ζ hζ (Sum.inr w) g.val = 1 := by
      apply ordinaryPGLMap_injective F w
      exact g.property
    have hr := KPPGLLocalCover.range_centralInjection_eq_ker_projection F ζ hζ (Sum.inr w)
    rw [← MonoidHom.mem_ker, ← hr] at he
    exact he
  let e : (projection F ζ hζ w).ker → rootsOfUnity 3 F := fun g => Classical.choose (hex g)
  have he (g : (projection F ζ hζ w).ker) :
      KPPGLLocalCover.centralInjection F ζ hζ (Sum.inr w) (e g) = g.val :=
    Classical.choose_spec (hex g)
  exact Finite.of_injective e (fun a b h => Subtype.ext (by rw [← he a, ← he b, h]))

private theorem projection_surjective : Function.Surjective (projection F ζ hζ w) := by
  letI := KPPGLLocalCover.scalarSubgroup_normal F (Sum.inr w)
  intro g
  obtain ⟨A, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective g
  obtain ⟨b, hb⟩ := KPPGLLocalCover.projection_surjective F ζ hζ (Sum.inr w)
    (KPPGLLocalCover.baseQuotient F (Sum.inr w) A)
  exact ⟨b, congrArg (ordinaryPGLMap F w) hb⟩

private theorem upperRoot_projection (x : Multiplicative (KPRankOneInduction.LocalField F w)) :
    projection F ζ hζ w (upperRoot F ζ hζ w x) = KPRankOneInduction.ordinaryUpperRootHom F w x := by
  change Matrix.ProjGenLinGroup.mk (KubotaRankTwo.n _ _) =
    Matrix.ProjGenLinGroup.mk (KPRankOneInduction.upperRootMatrix F w _)
  rfl

private theorem upperRoot_injective : Function.Injective (upperRoot F ζ hζ w) := by
  intro x y h
  have he := congrArg (projection F ζ hζ w) h
  rw [upperRoot_projection, upperRoot_projection] at he
  obtain ⟨u, hu⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp he
  have h11 := congrArg (fun A : KPRankOneInduction.GL2 F w => A 1 1) hu
  have h01 := congrArg (fun A : KPRankOneInduction.GL2 F w => A 0 1) hu
  simp [KPRankOneInduction.ordinaryUpperRootHom, KPRankOneInduction.upperRootElement,
    KPRankOneInduction.upperRootMatrix, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar] at h11 h01
  apply Multiplicative.toAdd.injective
  simpa [h11] using h01

 theorem exists_root_retraction :
    ∃ q : Borel F ζ hζ w →* Torus F ζ hζ w,
      (∀ h : Torus F ζ hζ w, q ⟨h.val, by
        obtain ⟨A, hA, h10, h01⟩ := h.property
        exact ⟨A, hA, h10⟩⟩ = h) ∧
      (∀ x, q ⟨upperRoot F ζ hζ w x, upperRoot_mem_borel F ζ hζ w x⟩ = 1) ∧
      (∀ b : Borel F ζ hζ w, b.val * (q b : FiniteCover F ζ hζ w)⁻¹ ∈
        (upperRoot F ζ hζ w).range) := by
  letI : TopologicalSpace (FiniteCover F ζ hζ w) := ⊥
  letI : DiscreteTopology (FiniteCover F ζ hζ w) := ⟨rfl⟩
  letI : IsTopologicalGroup (FiniteCover F ζ hζ w) := inferInstance
  letI := projection_kernel_finite F ζ hζ w
  exact KPRankOneInduction.exists_canonicalBorelRetraction F w (projection F ζ hζ w)
    (projection_kernel_central F ζ hζ w) (projection_surjective F ζ hζ w)
    (upperRoot F ζ hζ w) (upperRoot_projection F ζ hζ w)

theorem borel_factorization (b : Borel F ζ hζ w) :
    ∃! p : Torus F ζ hζ w × Multiplicative (KPRankOneInduction.LocalField F w),
      (b : FiniteCover F ζ hζ w) = (p.1 : FiniteCover F ζ hζ w) * upperRoot F ζ hζ w p.2 := by
  classical
  obtain ⟨q, hqt, hqn, hqd⟩ := exists_root_retraction F ζ hζ w
  let hb (h : Torus F ζ hζ w) : Borel F ζ hζ w := ⟨h.val, by
    obtain ⟨A, hA, h10, h01⟩ := h.property
    exact ⟨A, hA, h10⟩⟩
  have hk : q ((hb (q b))⁻¹ * b) = 1 := by simp [hb, hqt]
  have hd := hqd ((hb (q b))⁻¹ * b)
  rw [hk] at hd
  change (q b).val⁻¹ * b.val * (1 : FiniteCover F ζ hζ w)⁻¹ ∈ _ at hd
  simp only [inv_one, mul_one] at hd
  obtain ⟨x, hx⟩ := hd
  have he : b.val = (q b).val * upperRoot F ζ hζ w x := by rw [hx]; group
  refine ⟨(q b, x), he, ?_⟩
  rintro ⟨h, y⟩ hy
  have hby : b = hb h * ⟨upperRoot F ζ hζ w y, upperRoot_mem_borel F ζ hζ w y⟩ :=
    Subtype.ext hy
  have hh : q b = h := by rw [hby, map_mul, hqn, mul_one]; exact hqt h
  apply Prod.ext
  · exact hh.symm
  · apply upperRoot_injective F ζ hζ w
    apply mul_left_cancel (a := h.val)
    rw [← hy, ← hh]
    exact he

 theorem chosen_retraction_eq (b : Borel F ζ hζ w)
    (q : Borel F ζ hζ w →* Torus F ζ hζ w)
    (hqt : ∀ h : Torus F ζ hζ w, q ⟨h.val, by
      obtain ⟨A, hA, h10, h01⟩ := h.property
      exact ⟨A, hA, h10⟩⟩ = h)
    (hqn : ∀ x, q ⟨upperRoot F ζ hζ w x, upperRoot_mem_borel F ζ hζ w x⟩ = 1) :
    (Classical.choose (ExistsUnique.exists (borel_factorization F ζ hζ w b))).1 = q b := by
  let p := Classical.choose (ExistsUnique.exists (borel_factorization F ζ hζ w b))
  have hp := Classical.choose_spec (ExistsUnique.exists (borel_factorization F ζ hζ w b))
  have he : b = (⟨p.1.val, by
    obtain ⟨A, hA, h10, h01⟩ := p.1.property
    exact ⟨A, hA, h10⟩⟩ : Borel F ζ hζ w) *
    ⟨upperRoot F ζ hζ w p.2, upperRoot_mem_borel F ζ hζ w p.2⟩ := Subtype.ext hp
  change p.1 = q b
  rw [he, map_mul, hqt, hqn, mul_one]

def borelRetraction : Borel F ζ hζ w →* Torus F ζ hζ w where
  toFun b := (Classical.choose (ExistsUnique.exists
    (borel_factorization F ζ hζ w b))).1
  map_one' := by
    obtain ⟨q, hqt, hqn, hqd⟩ := exists_root_retraction F ζ hζ w
    rw [chosen_retraction_eq F ζ hζ w 1 q hqt hqn, map_one]
  map_mul' := by
    intro a b
    obtain ⟨q, hqt, hqn, hqd⟩ := exists_root_retraction F ζ hζ w
    rw [chosen_retraction_eq F ζ hζ w (a * b) q hqt hqn,
      chosen_retraction_eq F ζ hζ w a q hqt hqn,
      chosen_retraction_eq F ζ hζ w b q hqt hqn, map_mul]

set_option maxHeartbeats 1000000 in
@[simp] theorem borelRetraction_torus (h : Torus F ζ hζ w) :
    borelRetraction F ζ hζ w (torusToBorel F ζ hζ w m hm h) = h := by
  have hf := borel_factorization F ζ hζ w (torusToBorel F ζ hζ w m hm h)
  have hc := Classical.choose_spec (ExistsUnique.exists hf)
  have hp : (torusToBorel F ζ hζ w m hm h : FiniteCover F ζ hζ w) =
      (h : FiniteCover F ζ hζ w) * upperRoot F ζ hζ w 1 := by
    change h.val = h.val * upperRoot F ζ hζ w 1
    rw [map_one, mul_one]
  have he : Classical.choose (ExistsUnique.exists hf) = (h, 1) :=
    hf.unique hc hp
  exact congrArg Prod.fst he

set_option maxHeartbeats 1000000 in
@[simp] theorem borelRetraction_upperRoot
    (x : Multiplicative (KPRankOneInduction.LocalField F w)) :
    borelRetraction F ζ hζ w
      ⟨upperRoot F ζ hζ w x, upperRoot_mem_borel F ζ hζ w x⟩ = 1 := by
  let b : Borel F ζ hζ w := ⟨upperRoot F ζ hζ w x, upperRoot_mem_borel F ζ hζ w x⟩
  have hf := borel_factorization F ζ hζ w b
  have hc := Classical.choose_spec (ExistsUnique.exists hf)
  have hp : b.val = ((1 : Torus F ζ hζ w) : FiniteCover F ζ hζ w) * upperRoot F ζ hζ w x := by simp [b]
  have he : Classical.choose (ExistsUnique.exists hf) = (1, x) :=
    hf.unique hc hp
  exact congrArg Prod.fst he

theorem borelRetraction_decomposition (b : Borel F ζ hζ w) :
    ∃ x : Multiplicative (KPRankOneInduction.LocalField F w),
      (b : FiniteCover F ζ hζ w) =
        (borelRetraction F ζ hζ w b : FiniteCover F ζ hζ w) * upperRoot F ζ hζ w x := by
  exact ⟨(Classical.choose (ExistsUnique.exists (borel_factorization F ζ hζ w b))).2,
    Classical.choose_spec (ExistsUnique.exists (borel_factorization F ζ hζ w b))⟩

theorem borelRetraction_kernel (b : Borel F ζ hζ w) :
    borelRetraction F ζ hζ w b = 1 ↔
      ∃ x : Multiplicative (KPRankOneInduction.LocalField F w),
        (b : FiniteCover F ζ hζ w) = upperRoot F ζ hζ w x := by
  constructor
  · intro hb
    obtain ⟨x, hx⟩ := borelRetraction_decomposition F ζ hζ w b
    exact ⟨x, by simpa [hb] using hx⟩
  · rintro ⟨x, hx⟩
    have hb : b = ⟨upperRoot F ζ hζ w x, upperRoot_mem_borel F ζ hζ w x⟩ :=
      Subtype.ext hx
    rw [hb, borelRetraction_upperRoot]

private theorem upper_entry_ratio_eq (A B : KPRankOneInduction.GL2 F w)
    (h : Matrix.ProjGenLinGroup.mk A = Matrix.ProjGenLinGroup.mk B) :
    A 0 1 / A 0 0 = B 0 1 / B 0 0 := by
  obtain ⟨u, rfl⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp h
  simp [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.scalar, Matrix.diagonal_apply,
    mul_div_mul_right _ _ (Units.ne_zero u)]

 def upperCoordinate (b : KPRankOneInduction.upperBorel F w) :
    KPRankOneInduction.LocalField F w :=
  let A := Classical.choose b.property
  A 0 1 / A 0 0

private theorem upperCoordinate_eq (b : KPRankOneInduction.upperBorel F w)
    (A : KPRankOneInduction.GL2 F w) (hA : Matrix.ProjGenLinGroup.mk A = b.val) :
    upperCoordinate F w b = A 0 1 / A 0 0 :=
  upper_entry_ratio_eq F w _ A ((Classical.choose_spec b.property).1.trans hA.symm)

private theorem upperCoordinate_continuous : Continuous (upperCoordinate F w) := by
  have hq : IsOpenQuotientMap
      (Matrix.ProjGenLinGroup.mk : KPRankOneInduction.GL2 F w → KPRankOneInduction.PGL2 F w) :=
    QuotientGroup.isOpenQuotientMap_mk
  apply ((hq.restrictPreimage (KPRankOneInduction.upperBorel F w)).continuous_comp_iff).mp
  have he : (fun A : {A : KPRankOneInduction.GL2 F w |
      Matrix.ProjGenLinGroup.mk A ∈ KPRankOneInduction.upperBorel F w} =>
      upperCoordinate F w ⟨Matrix.ProjGenLinGroup.mk A.val, A.property⟩) =
      (fun A => A.val 0 1 / A.val 0 0) := by
    funext A
    exact upperCoordinate_eq F w _ A.val rfl
  change Continuous (fun A : {A : KPRankOneInduction.GL2 F w |
    Matrix.ProjGenLinGroup.mk A ∈ KPRankOneInduction.upperBorel F w} =>
    upperCoordinate F w ⟨Matrix.ProjGenLinGroup.mk A.val, A.property⟩)
  rw [he]
  apply Continuous.div
  · exact (continuous_apply 1).comp ((continuous_apply 0).comp
      ((Units.continuous_val (M := Matrix (Fin 2) (Fin 2) (KPRankOneInduction.LocalField F w))).comp continuous_subtype_val))
  · exact (continuous_apply 0).comp ((continuous_apply 0).comp
      ((Units.continuous_val (M := Matrix (Fin 2) (Fin 2) (KPRankOneInduction.LocalField F w))).comp continuous_subtype_val))
  · intro A hz
    obtain ⟨B, hB, h10⟩ := A.property
    have hr := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp hB
    obtain ⟨u, hu⟩ := hr
    have hb00 : B 0 0 = 0 := by
      have he := congrArg (fun M : KPRankOneInduction.GL2 F w => M 0 0) hu
      simpa [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.scalar, Matrix.diagonal_apply, hz] using he
    have hd := Units.ne_zero (Matrix.GeneralLinearGroup.det B)
    apply hd
    change (B.val).det = 0
    simp [Matrix.det_fin_two, h10, hb00]

private theorem borelRetraction_formula (b : Borel F ζ hζ w) :
    (borelRetraction F ζ hζ w b).val = b.val * upperRoot F ζ hζ w
      (Multiplicative.ofAdd (-upperCoordinate F w
        (KPRankOneInduction.borelProjection F w (projection F ζ hζ w) b))) := by
  obtain ⟨x, hx⟩ := borelRetraction_decomposition F ζ hζ w b
  obtain ⟨A, hA, h10, h01⟩ := (borelRetraction F ζ hζ w b).property
  have ha00 : A 0 0 ≠ 0 := by
    intro hz
    have hd := Units.ne_zero (Matrix.GeneralLinearGroup.det A)
    apply hd
    change (A.val).det = 0
    simp [Matrix.det_fin_two, h10, hz]
  have hc : upperCoordinate F w
      (KPRankOneInduction.borelProjection F w (projection F ζ hζ w) b) =
      Multiplicative.toAdd x := by
    rw [upperCoordinate_eq F w _ (A * KubotaRankTwo.n _ (Multiplicative.toAdd x)) (by
      change Matrix.ProjGenLinGroup.mk _ = projection F ζ hζ w b.val
      rw [hx]
      rw [(projection F ζ hζ w).map_mul, upperRoot_projection]
      change Matrix.ProjGenLinGroup.mk _ = _ * Matrix.ProjGenLinGroup.mk _
      rw [map_mul, hA]
      rfl)]
    simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, KubotaRankTwo.n,
      Matrix.GeneralLinearGroup.mkOfDetNeZero, h01, ha00]
  rw [hc]
  have he : Multiplicative.ofAdd (-Multiplicative.toAdd x) = x⁻¹ := rfl
  rw [he, map_inv, hx]
  group

private theorem borelRetraction_continuous_admissible
    (hm : KPLocalChartTopology.MatrixChartDepth F w m) :
    letI := finiteCoverTopology F ζ hζ w m
    Continuous (borelRetraction F ζ hζ w) := by
  letI := finiteCoverTopology F ζ hζ w m
  letI := (KPPGLLocalCover.finite_topological_cover F ζ hζ w m hm).2.2.1
  have hmap : Continuous (ordinaryPGLMap F w) := by
    letI := KPPGLLocalCover.scalarSubgroup_normal F (Sum.inr w)
    apply (QuotientGroup.isQuotientMap_mk
      (KPPGLLocalCover.scalarSubgroup F (Sum.inr w))).continuous_iff.mpr
    exact QuotientGroup.continuous_mk
  have hp : Continuous (projection F ζ hζ w) := hmap.comp
    (KPPGLLocalCover.finite_topological_cover F ζ hζ w m hm).2.2.2.1.continuous
  have hbp : Continuous (KPRankOneInduction.borelProjection F w (projection F ζ hζ w)) :=
    (hp.comp continuous_subtype_val).subtype_mk _
  have hc := (upperCoordinate_continuous F w).comp hbp
  have hN := (KPPGLLocalCover.finite_lifts_continuous F ζ hζ w m hm).1
  have hformula : Continuous (fun b : Borel F ζ hζ w => b.val * upperRoot F ζ hζ w
      (Multiplicative.ofAdd (-upperCoordinate F w
        (KPRankOneInduction.borelProjection F w (projection F ζ hζ w) b)))) :=
    continuous_subtype_val.mul (hN.comp hc.neg)
  apply Continuous.subtype_mk _ _
  exact hformula.congr (fun b => (borelRetraction_formula F ζ hζ w b).symm)

theorem borelRetraction_continuous
    (hm : KPLocalChartTopology.MatrixChartDepth F w m) :
    letI := finiteCoverTopology F ζ hζ w m
    Continuous (borelRetraction F ζ hζ w) := by
  exact borelRetraction_continuous_admissible F ζ hζ w m hm

theorem dB_retraction (b : Borel F ζ hζ w) :
    dB F ζ hζ w (torusToBorel F ζ hζ w m hm (borelRetraction F ζ hζ w b)) =
      dB F ζ hζ w b := by
  letI := finiteCoverTopology F ζ hζ w m
  letI := (KPPGLLocalCover.finite_topological_cover F ζ hζ w m hm).2.2.1
  obtain ⟨x, hx⟩ := borelRetraction_decomposition F ζ hζ w b
  let n : Borel F ζ hζ w := ⟨upperRoot F ζ hζ w x, upperRoot_mem_borel F ζ hζ w x⟩
  have hb : b = torusToBorel F ζ hζ w m hm (borelRetraction F ζ hζ w b) * n :=
    Subtype.ext hx
  have hd : deltaB F ζ hζ w n = 1 :=
    KPRankOneInduction.deltaB_upperRoot F w (projection F ζ hζ w) _ n
      (upperRoot_projection F ζ hζ w x)
  have hn : dB F ζ hζ w n = 1 := by
    apply Units.ext
    change NNReal.sqrt (deltaB F ζ hζ w n : ℝ≥0) = 1
    rw [hd]
    simp
  conv_rhs => rw [hb, map_mul, hn, mul_one]

def torusHalfModulus : Torus F ζ hζ w →* (ℝ≥0)ˣ :=
  (dB F ζ hζ w).comp (torusToBorel F ζ hζ w m hm)

variable {V E : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup E] [Module ℂ E]

theorem jacquet_relations_stable
    (ρ : Representation ℂ (FiniteCover F ζ hζ w) V)
    (h : Torus F ζ hζ w) :
    Representation.Coinvariants.ker
      (rootTwistedRepresentation ρ (upperRoot F ζ hζ w) 1) ≤
    (Representation.Coinvariants.ker
      (rootTwistedRepresentation ρ (upperRoot F ζ hζ w) 1)).comap
        (ρ (h : FiniteCover F ζ hζ w)) := by
  classical
  rw [rootTwistedRepresentation_ker]
  apply Submodule.span_le.mpr
  rintro z ⟨⟨x, v⟩, rfl⟩
  change ρ h.val (ρ (upperRoot F ζ hζ w x) v - (1 : ℂ) • v) ∈
    rootRelationSpan ρ (upperRoot F ζ hζ w) 1
  let hb : Borel F ζ hζ w := ⟨h.val, by
    change ∃ A : KPRankOneInduction.GL2 F w,
      Matrix.ProjGenLinGroup.mk A = projection F ζ hζ w h.val ∧ A 1 0 = 0
    obtain ⟨A, hA, h10, h01⟩ := h.property
    exact ⟨A, hA, h10⟩⟩
  let nb : Borel F ζ hζ w := ⟨upperRoot F ζ hζ w x, upperRoot_mem_borel F ζ hζ w x⟩
  have hk : borelRetraction F ζ hζ w (hb * nb * hb⁻¹) = 1 := by
    simp [nb]
  obtain ⟨y, hy⟩ := (borelRetraction_kernel F ζ hζ w (hb * nb * hb⁻¹)).mp hk
  change h.val * upperRoot F ζ hζ w x * h.val⁻¹ = upperRoot F ζ hζ w y at hy
  have heq : h.val * upperRoot F ζ hζ w x = upperRoot F ζ hζ w y * h.val := by
    rw [← hy]; group
  have hv : ρ h.val (ρ (upperRoot F ζ hζ w x) v) =
      ρ (upperRoot F ζ hζ w y) (ρ h.val v) := by
    rw [← Module.End.mul_apply, ← map_mul, heq, map_mul, Module.End.mul_apply]
  simp only [map_sub, one_smul, hv]
  exact Submodule.subset_span ⟨(y, ρ h.val v), by simp⟩

def jacquetAction (ρ : Representation ℂ (FiniteCover F ζ hζ w) V) :
    Representation ℂ (Torus F ζ hζ w) (OrdinaryCoinvariants F ζ hζ w ρ) :=
  Representation.quotient (ρ.comp (Torus F ζ hζ w).subtype)
    (Representation.Coinvariants.ker
      (rootTwistedRepresentation ρ (upperRoot F ζ hζ w) 1))
    (jacquet_relations_stable F ζ hζ w ρ)

def inducedAction (τ : Representation ℂ (Torus F ζ hζ w) E) :
    Representation ℂ (FiniteCover F ζ hζ w)
      (PrincipalSeries F ζ hζ w m (borelRetraction F ζ hζ w) τ) := by
  letI := finiteCoverTopology F ζ hζ w m
  letI := (KPPGLLocalCover.finite_topological_cover F ζ hζ w m hm).2.2.1
  exact smoothIndRepresentation (Borel F ζ hζ w)
    (inflatedRepresentation F ζ hζ w (borelRetraction F ζ hζ w) τ) (dB F ζ hζ w)

end DedekindZetaZeroFree.KPLocalInductionJacquetReciprocity

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Kubota.CubicBorel.TorusRetraction
section







open scoped NumberField
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.ActualFiniteBorel.Geometry
noncomputable section
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (q : HeightOneSpectrum (𝓞 F))
open KPLocalSmoothRepresentation KPLocalInductionJacquetReciprocity

theorem root_ratio_one (x : Multiplicative (q.adicCompletion F)) :
    KPRankOneInduction.borelRatio F q
      ⟨projection F ζ hζ q (upperRoot F ζ hζ q x), upperRoot_mem_borel F ζ hζ q x⟩ = 1 := by
  apply Units.ext
  rw [KPRankOneInduction.borelRatio_eq F q _ (KubotaRankTwo.n _ x.toAdd) rfl]
  · simp [KubotaRankTwo.n, Matrix.GeneralLinearGroup.mkOfDetNeZero]
  · simp [KubotaRankTwo.n, Matrix.GeneralLinearGroup.mkOfDetNeZero]

theorem retract_coordinate (b : Borel F ζ hζ q) :
    ActualFiniteTorus.coordinate F ζ hζ q (borelRetraction F ζ hζ q b) =
      KPRankOneInduction.borelRatio F q
        ⟨projection F ζ hζ q b.val, b.property⟩ := by
  obtain ⟨x, hx⟩ := borelRetraction_decomposition F ζ hζ q b
  let t : Borel F ζ hζ q :=
    ⟨(borelRetraction F ζ hζ q b).val,
      KPRankOneInduction.coveredTorus_le_Borel F q (projection F ζ hζ q)
        (borelRetraction F ζ hζ q b).property⟩
  let n : Borel F ζ hζ q := ⟨upperRoot F ζ hζ q x, upperRoot_mem_borel F ζ hζ q x⟩
  have hb : b = t * n := Subtype.ext hx
  let r := (KPRankOneInduction.borelRatio F q).comp
    (KPRankOneInduction.borelProjection F q (projection F ζ hζ q))
  change r t = r b
  rw [hb, map_mul]
  have hn : r n = 1 := root_ratio_one F ζ hζ q x
  rw [hn, mul_one]

theorem torus_projection (t : ActualFiniteTorus.H F ζ hζ q) :
    projection F ζ hζ q t.val = Matrix.ProjGenLinGroup.mk
      (KubotaRankTwo.d (q.adicCompletion F) (ActualFiniteTorus.coordinate F ζ hζ q t) 1) := by
  rw [(ActualFiniteTorus.actual_torus_normal_form F ζ hζ q).2.2.1 t]
  simp only [ActualFiniteTorus.normalWord, map_mul]
  change Matrix.ProjGenLinGroup.mk 1 * Matrix.ProjGenLinGroup.mk _ = _
  simp
  rfl
end
end DedekindZetaZeroFree.ActualFiniteBorel.Geometry

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.RankOne.CubicBeta.ConductorAnnuliAndShellSeries
section







section

namespace DedekindZetaZeroFree.KPRamifiedBetaShell

open scoped ValuativeRel Topology

def puncturedUnitRegion (K : Type*) [Field K] [ValuativeRel K] : Set K :=
  {x | ValuativeRel.valuation K x = 1 ∧ x ≠ 1}

def unitAnnulus (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (j : ℕ) : Set K :=
  {x | ∃ u : (𝒪[K])ˣ, (u : K) = x ∧
    u ∈ CubicUnitCharacters.unitFiltration K j ∧
    u ∉ CubicUnitCharacters.unitFiltration K (j + 1)}

private lemma unit_coe_injective
    (K : Type*) [Field K] [ValuativeRel K] :
    Function.Injective (fun u : (𝒪[K])ˣ => (u : K)) := by
  intro u v h
  apply Units.ext
  exact Subtype.ext h

private lemma unit_value_one
    (K : Type*) [Field K] [ValuativeRel K] (u : (𝒪[K])ˣ) :
    ValuativeRel.valuation K (u : K) = 1 := by
  exact (Valuation.integer.integers (ValuativeRel.valuation K)).one_of_isUnit u.isUnit

private lemma exists_unit
    (K : Type*) [Field K] [ValuativeRel K] {x : K}
    (hx : ValuativeRel.valuation K x = 1) : ∃ u : (𝒪[K])ˣ, (u : K) = x := by
  let a : 𝒪[K] := ⟨x, by change ValuativeRel.valuation K x ≤ 1; rw [hx]⟩
  have ha : IsUnit a :=
    ((Valuation.integer.integers (ValuativeRel.valuation K)).isUnit_iff_valuation_eq_one).mpr hx
  exact ⟨ha.unit, congrArg (fun z : 𝒪[K] => (z : K)) ha.unit_spec⟩

private lemma filtration_separates
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (u : (𝒪[K])ˣ) (hu : u ≠ 1) :
    ∃ j, u ∉ CubicUnitCharacters.unitFiltration K j := by
  by_contra! h
  have hm : (u : 𝒪[K]) - 1 ∈ ⨅ j : ℕ, 𝓂[K] ^ j := by
    simp only [Submodule.mem_iInf]
    intro j
    exact (CubicUnitCharacters.unitFiltration_mem_iff K j u).mp (h j)
  rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ Ideal.IsPrime.ne_top'] at hm
  apply hu
  apply Units.ext
  simpa only [Ideal.mem_bot, sub_eq_zero, Units.val_one] using hm

theorem unit_annuli_partition
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K] :
    MeasurableSet (puncturedUnitRegion K) ∧
    (∀ j : ℕ, MeasurableSet (unitAnnulus K j)) ∧
    Pairwise (Function.onFun Disjoint (unitAnnulus K)) ∧
    (⋃ j : ℕ, unitAnnulus K j) = puncturedUnitRegion K := by
  classical
  haveI : T2Space K := CubicUnitCharacters.t2Space_of_isValuativeTopology K
  let f : (𝒪[K])ˣ → K := fun u => (u : K)
  have hf : Function.Injective f := unit_coe_injective K
  have hc : Continuous f := by fun_prop
  have hm (j : ℕ) : MeasurableSet (f '' (CubicUnitCharacters.unitFiltration K j : Set (𝒪[K])ˣ)) := by
    exact ((((CubicUnitCharacters.unitFiltration K j).isClosed_of_isOpen
      (CubicUnitCharacters.isOpen_unitFiltration K j)).isCompact).image hc).measurableSet
  have he (j : ℕ) : unitAnnulus K j =
      f '' (CubicUnitCharacters.unitFiltration K j : Set (𝒪[K])ˣ) \
      f '' (CubicUnitCharacters.unitFiltration K (j + 1) : Set (𝒪[K])ˣ) := by
    rw [← Set.image_diff hf]
    ext x
    simp only [unitAnnulus, Set.mem_setOf_eq, Set.mem_image, Set.mem_diff,
      SetLike.mem_coe]
    constructor
    · rintro ⟨u, hux, hu, hnu⟩
      exact ⟨u, ⟨hu, hnu⟩, hux⟩
    · rintro ⟨u, ⟨hu, hnu⟩, hux⟩
      exact ⟨u, hux, hu, hnu⟩
  have hmeas (j : ℕ) : MeasurableSet (unitAnnulus K j) := by
    rw [he]
    exact (hm j).diff (hm (j + 1))
  have hcover : (⋃ j : ℕ, unitAnnulus K j) = puncturedUnitRegion K := by
    ext x
    constructor
    · intro hx
      obtain ⟨j, u, hux, hu, hnu⟩ := Set.mem_iUnion.mp hx
      refine ⟨?_, ?_⟩
      · rw [← hux]
        exact unit_value_one K u
      · intro hx1
        have hu1 : u = 1 := hf (by simpa [f, hux] using hx1)
        exact hnu (hu1 ▸ (CubicUnitCharacters.unitFiltration K (j + 1)).one_mem)
    · rintro ⟨hx, hx1⟩
      obtain ⟨u, hux⟩ := exists_unit K hx
      have hu1 : u ≠ 1 := by
        intro hu
        apply hx1
        simpa [hu] using hux.symm
      have hn := filtration_separates K u hu1
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find hn ≠ 0 from by
        intro hz
        have hnot := Nat.find_spec hn
        rw [hz] at hnot
        exact hnot (by simp [CubicUnitCharacters.unitFiltration]))
      apply Set.mem_iUnion.mpr
      refine ⟨j, u, hux, ?_, ?_⟩
      · exact not_not.mp (Nat.find_min hn (by omega))
      · simpa [hj, Nat.succ_eq_add_one] using Nat.find_spec hn
  refine ⟨?_, hmeas, ?_, hcover⟩
  · rw [← hcover]
    exact MeasurableSet.iUnion hmeas
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    obtain ⟨u, hux, hu, hnu⟩ := hxi
    obtain ⟨v, hvx, hv, hnv⟩ := hxj
    have huv : u = v := hf (hux.trans hvx.symm)
    subst v
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hnu (CubicUnitCharacters.unitFiltration_antitone K (by omega) hv)
    · exact hnv (CubicUnitCharacters.unitFiltration_antitone K (by omega) hu)

end DedekindZetaZeroFree.KPRamifiedBetaShell

end

section

namespace DedekindZetaZeroFree.KPRamifiedBetaShell

open scoped Classical ValuativeRel Topology
open MeasureTheory

noncomputable section
open scoped ENNReal

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

local instance : T2Space K := CubicUnitCharacters.t2Space_of_isValuativeTopology K
local instance : MeasurableSpace (𝒪[K])ˣ := borel _
local instance : BorelSpace (𝒪[K])ˣ := ⟨rfl⟩
private lemma emb : Topology.IsClosedEmbedding (fun u : (𝒪[K])ˣ => (u : K)) := by
 apply Continuous.isClosedEmbedding
 · fun_prop
 · intro u v huv
   apply Units.ext
   exact Subtype.ext huv
private lemma unit_abs (u : (𝒪[K])ˣ) : KPCubicHaar.abs K (u : K) = 1 := by
 have hv : ValuativeRel.valuation K (u : K) = 1 :=
   (Valuation.Integers.isUnit_iff_valuation_eq_one (Valuation.integer.integers (ValuativeRel.valuation K))).mp u.isUnit
 have hu : (u : K) ≠ 0 := by
   intro h; simp [h] at hv
 simp [KPCubicHaar.abs, hu, hv]
private lemma units_invariant (μ : Measure K) [μ.IsAddHaarMeasure] :
 (μ.comap (fun u : (𝒪[K])ˣ => (u : K))).IsMulLeftInvariant := by
 let e := fun u : (𝒪[K])ˣ => (u : K)
 have he := (emb K).measurableEmbedding
 constructor
 intro u
 apply Measure.ext
 intro s hs
 rw [Measure.map_apply (by fun_prop) hs, he.comap_apply, he.comap_apply]
 have hset : e '' ((u * ·) ⁻¹' s) = (fun x : K => (u : K) * x) ⁻¹' (e '' s) := by
   ext x
   constructor
   · rintro ⟨v, hv, rfl⟩
     exact ⟨u*v, hv, rfl⟩
   · rintro ⟨v, hv, heq⟩
     refine ⟨u⁻¹*v, ?_, ?_⟩
     · simpa using hv
     · dsimp [e]
       have hinv : (↑↑u⁻¹ : K) = (u : K)⁻¹ := by
         apply eq_inv_of_mul_eq_one_left
         rw [← Subring.coe_mul]
         change (↑((u⁻¹ * u : (𝒪[K])ˣ) : 𝒪[K]) : K) = 1
         simp
       rw [hinv]
       have hu : (u : K) ≠ 0 := by
         have := unit_abs K u
         intro h; simp [h, KPCubicHaar.abs] at this
       change (v : K) = (u : K) * x at heq
       simpa [heq, ← mul_assoc, hu]
 rw [hset, ← Measure.map_apply (by fun_prop) (he.measurableSet_image.mpr hs)]
 rw [NonarchimedeanHaarScaling.map_mul K μ _ (by
   have := unit_abs K u
   intro h; simp [h, KPCubicHaar.abs] at this), unit_abs K u]
 simp
private lemma units_finite (μ : Measure K) [μ.IsAddHaarMeasure] :
 IsFiniteMeasure (μ.comap (fun u : (𝒪[K])ˣ => (u : K))) := by
 constructor
 rw [(emb K).measurableEmbedding.comap_apply]
 exact ((isCompact_univ : IsCompact (Set.univ : Set (𝒪[K])ˣ)).image (by fun_prop)).measure_lt_top
private lemma ideal_mass (μ : Measure K) [μ.IsAddHaarMeasure] (n : ℕ) :
 μ ((𝒪[K]).subtype '' ((𝓂[K] ^ n : Ideal 𝒪[K]) : Set 𝒪[K])) =
   μ (𝒪[K] : Set K) / (CubicUnitCharacters.residueCard K : ℝ≥0∞) ^ n := by
 letI := IsTopologicalAddGroup.rightUniformSpace K
 letI := isUniformAddGroup_of_addCommGroup (G := K)
 have hR : MeasurableSet (𝒪[K] : Set K) := (Valued.isClosed_integer K).measurableSet
 let ν : Measure 𝒪[K] := μ.comap (𝒪[K]).subtype
 haveI : ν.IsAddLeftInvariant := Measure.IsAddLeftInvariant.comap μ
   (f := (𝒪[K]).subtype.toAddMonoidHom) (MeasurableEmbedding.subtype_coe hR)
 have hi : (𝓂[K] ^ n).toAddSubgroup.index = CubicUnitCharacters.residueCard K ^ n := by
   change (𝓂[K] ^ n : Submodule 𝒪[K] 𝒪[K]).cardQuot = _
   rw [cardQuot_pow_of_prime (IsDiscreteValuationRing.not_a_field _)]
   rfl
 have hq : CubicUnitCharacters.residueCard K ≠ 0 := Nat.card_pos.ne'
 haveI : (𝓂[K] ^ n).toAddSubgroup.FiniteIndex := AddSubgroup.finiteIndex_iff.mpr (by
   rw [hi]; exact pow_ne_zero _ hq)
 have h := AddSubgroup.index_mul_measure (𝓂[K] ^ n).toAddSubgroup
   (IsNoetherianRing.isClosed_ideal _).measurableSet ν
 rw [hi] at h
 have hm : ν ((𝓂[K] ^ n : Ideal 𝒪[K]) : Set 𝒪[K]) = μ ((𝒪[K]).subtype '' ((𝓂[K] ^ n : Ideal 𝒪[K]) : Set 𝒪[K])) :=
   comap_subtype_coe_apply hR μ _
 have hu : ν Set.univ = μ (𝒪[K] : Set K) := by
   calc
     ν Set.univ = μ (Subtype.val '' (Set.univ : Set 𝒪[K])) :=
       comap_subtype_coe_apply hR μ Set.univ
     _ = μ (𝒪[K] : Set K) := by congr 1; ext x; simp
 rw [Nat.cast_pow] at h
 change (CubicUnitCharacters.residueCard K : ℝ≥0∞) ^ n *
   ν ((𝓂[K] ^ n : Ideal 𝒪[K]) : Set 𝒪[K]) = ν Set.univ at h
 rw [hm, hu] at h
 apply (ENNReal.eq_div_iff (pow_ne_zero _ (by exact_mod_cast hq)) (by simp)).mpr
 exact h
private lemma filtration_image_pos (n : ℕ) (hn : 1 ≤ n) :
 (fun u : (𝒪[K])ˣ => (u : K)) '' (CubicUnitCharacters.unitFiltration K n : Set (𝒪[K])ˣ) =
 (fun x : K => 1 + x) '' ((𝒪[K]).subtype '' ((𝓂[K] ^ n : Ideal 𝒪[K]) : Set 𝒪[K])) := by
 ext x
 constructor
 · rintro ⟨u, hu, rfl⟩
   change u ∈ CubicUnitCharacters.unitFiltration K n at hu
   rw [CubicUnitCharacters.unitFiltration_mem_iff] at hu
   refine ⟨((u : 𝒪[K]) - 1 : 𝒪[K]), ⟨(u : 𝒪[K]) - 1, hu, rfl⟩, ?_⟩
   simp
 · rintro ⟨y, ⟨a, ha, rfl⟩, rfl⟩
   have hp : a ∈ 𝓂[K] := by simpa using (Ideal.pow_le_pow_right hn ha)
   have hunit : IsUnit (1 + a) := by
     have h := IsLocalRing.isUnit_one_sub_self_of_mem_nonunits (-a)
       ((IsLocalRing.mem_maximalIdeal _).mp ((𝓂[K]).neg_mem hp))
     simpa using h
   refine ⟨hunit.unit, ?_, ?_⟩
   · change hunit.unit ∈ CubicUnitCharacters.unitFiltration K n
     rw [CubicUnitCharacters.unitFiltration_mem_iff, hunit.unit_spec]
     simpa using ha
   · simp [hunit.unit_spec]
private lemma filtration_mass_pos (μ : Measure K) [μ.IsAddHaarMeasure] (n : ℕ) (hn : 1 ≤ n) :
 ((μ.comap (fun u : (𝒪[K])ˣ => (u : K)))
   (CubicUnitCharacters.unitFiltration K n : Set (𝒪[K])ˣ)).toReal =
 (μ (𝒪[K] : Set K)).toReal * ((CubicUnitCharacters.residueCard K : ℝ)⁻¹) ^ n := by
 rw [(emb K).measurableEmbedding.comap_apply, filtration_image_pos K n hn]
 have hs : (fun x : K => 1 + x) '' ((𝒪[K]).subtype '' ((𝓂[K] ^ n : Ideal 𝒪[K]) : Set 𝒪[K])) =
   (fun x : K => -1 + x) ⁻¹' ((𝒪[K]).subtype '' ((𝓂[K] ^ n : Ideal 𝒪[K]) : Set 𝒪[K])) := by
   ext x; constructor
   · rintro ⟨y, hy, rfl⟩; simpa using hy
   · intro hx; exact ⟨-1 + x, hx, by simp⟩
 rw [hs, measure_preimage_add, ideal_mass K μ, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_natCast,
   div_eq_mul_inv, inv_pow]

private theorem compact_character_integral
    {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (ν : Measure G) [ν.IsMulLeftInvariant] [IsFiniteMeasure ν]
    (U : Subgroup G) (hU : IsCompact (U : Set G))
    (χ : G →ₜ* CubicCharacters.Mu3) :
    IntegrableOn (fun x : G => ((χ x : ℂˣ) : ℂ)) (U : Set G) ν ∧
      (∫ x in (U : Set G), ((χ x : ℂˣ) : ℂ) ∂ν) =
        if U ≤ χ.toMonoidHom.ker then ((ν (U : Set G)).toReal : ℂ) else 0 := by
  classical
  have hf : Continuous (fun x : G => ((χ x : ℂˣ) : ℂ)) :=
    Units.continuous_val.comp (continuous_subtype_val.comp χ.continuous)
  refine ⟨hf.continuousOn.integrableOn_compact hU, ?_⟩
  by_cases ht : U ≤ χ.toMonoidHom.ker
  · rw [if_pos ht]
    calc
      (∫ x in (U : Set G), ((χ x : ℂˣ) : ℂ) ∂ν) = ∫ _ in (U : Set G), (1 : ℂ) ∂ν :=
        setIntegral_congr_fun hU.measurableSet (fun x hx => by
          have h : χ x = 1 := ht hx
          simp [h])
      _ = ((ν (U : Set G)).toReal : ℂ) := by
        simp [setIntegral_const, Measure.real, Complex.real_smul]
  · rw [if_neg ht]
    obtain ⟨u, hu, hne⟩ : ∃ u ∈ U, χ u ≠ 1 := by
      by_contra h
      apply ht
      intro u hu
      change χ u = 1
      exact not_ne_iff.mp (fun hn => h ⟨u, hu, hn⟩)
    have hmem (x : G) : u * x ∈ U ↔ x ∈ U :=
      ⟨fun hx => by simpa using U.mul_mem (U.inv_mem hu) hx,
        fun hx => U.mul_mem hu hx⟩
    have htranslate :
        (fun x : G => (U : Set G).indicator (fun y => ((χ y : ℂˣ) : ℂ)) (u * x)) =
          (fun x : G => ((χ u : ℂˣ) : ℂ) * (U : Set G).indicator (fun y => ((χ y : ℂˣ) : ℂ)) x) := by
      funext x
      by_cases hx : x ∈ U
      · simp [Set.indicator_of_mem hx, Set.indicator_of_mem ((hmem x).mpr hx), map_mul]
      · simp [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt (hmem x).mp hx)]
    have heq : ((χ u : ℂˣ) : ℂ) * (∫ x in (U : Set G), ((χ x : ℂˣ) : ℂ) ∂ν) =
        ∫ x in (U : Set G), ((χ x : ℂˣ) : ℂ) ∂ν := by
      have h := integral_mul_left_eq_self (μ := ν)
        ((U : Set G).indicator (fun y => ((χ y : ℂˣ) : ℂ))) u
      rw [htranslate, integral_const_mul, integral_indicator hU.measurableSet] at h
      exact h
    have hc : ((χ u : ℂˣ) : ℂ) ≠ 1 := by
      intro h
      apply hne
      apply Subtype.ext
      exact Units.ext h
    by_contra hI
    exact hc ((mul_eq_right₀ hI).mp heq)

private lemma filtration_integral_exact (μ : Measure K) [μ.IsAddHaarMeasure]
 (ξ : CubicUnitCharacters.Character K) (f : ℕ) (hfpos : 1 ≤ f)
 (htrivial : CubicUnitCharacters.unitFiltration K f ≤ ξ.toMonoidHom.ker)
 (hexact : ¬ CubicUnitCharacters.unitFiltration K (f - 1) ≤ ξ.toMonoidHom.ker) (j : ℕ) :
 let ν := μ.comap (fun u : (𝒪[K])ˣ => (u : K))
 (∫ u in (CubicUnitCharacters.unitFiltration K j : Set (𝒪[K])ˣ), ((ξ u : ℂˣ) : ℂ) ∂ν) =
 if f ≤ j then ((ν (CubicUnitCharacters.unitFiltration K j : Set (𝒪[K])ˣ)).toReal : ℂ) else 0 := by
 let ν := μ.comap (fun u : (𝒪[K])ˣ => (u : K))
 letI := units_invariant K μ
 letI := units_finite K μ
 have hiff : CubicUnitCharacters.unitFiltration K j ≤ ξ.toMonoidHom.ker ↔ f ≤ j := by
   constructor
   · intro h
     by_contra hj
     have hj' : j ≤ f - 1 := by omega
     exact hexact ((CubicUnitCharacters.unitFiltration_antitone K hj').trans h)
   · intro hj
     exact (CubicUnitCharacters.unitFiltration_antitone K hj).trans htrivial
 have hcompact : IsCompact (CubicUnitCharacters.unitFiltration K j : Set (𝒪[K])ˣ) :=
   ((CubicUnitCharacters.unitFiltration K j).isClosed_of_isOpen
     (CubicUnitCharacters.isOpen_unitFiltration K j)).isCompact
 simpa only [hiff] using (compact_character_integral ν _ hcompact ξ).2
private lemma annulus_transport (μ : Measure K) [μ.IsAddHaarMeasure]
 (ξ : CubicUnitCharacters.Character K) (χ : Kˣ →ₜ* ℂˣ)
 (hχ : ∀ u : (𝒪[K])ˣ, χ (Units.map (𝒪[K]).subtype.toMonoidHom u) = (ξ u : ℂˣ))
 (j : ℕ) :
 (∫ x in unitAnnulus K j, (if hx : x = 0 then 0 else (χ (Units.mk0 x hx) : ℂ)) ∂μ) =
 ∫ u in ((CubicUnitCharacters.unitFiltration K j : Set (𝒪[K])ˣ) \
   (CubicUnitCharacters.unitFiltration K (j + 1) : Set (𝒪[K])ˣ)),
   ((ξ u : ℂˣ) : ℂ) ∂(μ.comap (fun u : (𝒪[K])ˣ => (u : K))) := by
 let e := fun u : (𝒪[K])ˣ => (u : K)
 let S := (CubicUnitCharacters.unitFiltration K j : Set (𝒪[K])ˣ) \
   (CubicUnitCharacters.unitFiltration K (j+1) : Set (𝒪[K])ˣ)
 have he := (emb K).measurableEmbedding
 have hs : e '' S = unitAnnulus K j := by
   ext x; simp only [Set.mem_image, Set.mem_sdiff, SetLike.mem_coe, unitAnnulus, Set.mem_setOf_eq, S, e]
   aesop
 have hm : MeasurableSet S :=
   (CubicUnitCharacters.isOpen_unitFiltration K j).measurableSet.diff
     (CubicUnitCharacters.isOpen_unitFiltration K (j+1)).measurableSet
 have hmap : Measure.map e ((μ.comap e).restrict S) = μ.restrict (unitAnnulus K j) := by
   rw [he.restrict_comap, he.map_comap, Measure.restrict_restrict]
   rw [Set.inter_eq_right.mpr (Set.image_subset_range e S), hs]
   exact he.measurableSet_range
 rw [← hmap, he.integral_map]
 apply integral_congr_ae
 filter_upwards [] with u
 have hu : (u : K) ≠ 0 := by
   have := unit_abs K u
   intro h; simp [h, KPCubicHaar.abs] at this
 simp only [e, dif_neg hu]
 have hm0 : Units.mk0 (u : K) hu = Units.map (𝒪[K]).subtype.toMonoidHom u := by
   apply Units.ext; rfl
 rw [hm0, hχ]

theorem additive_character_annulus_integral
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [μ.IsAddHaarMeasure]
    (ξ : CubicUnitCharacters.Character K)
    (f : ℕ) (hfpos : 1 ≤ f)
    (htrivial : CubicUnitCharacters.unitFiltration K f ≤ ξ.toMonoidHom.ker)
    (hexact : ¬ CubicUnitCharacters.unitFiltration K (f - 1) ≤ ξ.toMonoidHom.ker)
    (χ : Kˣ →ₜ* ℂˣ)
    (hχ : ∀ u : (𝒪[K])ˣ,
      χ (Units.map (𝒪[K]).subtype.toMonoidHom u) = (ξ u : ℂˣ))
    (j : ℕ) :
    (∫ x in unitAnnulus K j,
      (if hx : x = 0 then 0 else (χ (Units.mk0 x hx) : ℂ)) ∂μ) =
      if j + 1 < f then 0 else if j < f then
        -((μ {x : K | x ∈ (ValuativeRel.valuation K).integer}).toReal : ℂ) *
          ((CubicUnitCharacters.residueCard K : ℂ)⁻¹) ^ (j + 1)
      else ((μ {x : K | x ∈ (ValuativeRel.valuation K).integer}).toReal : ℂ) *
        (1 - (CubicUnitCharacters.residueCard K : ℂ)⁻¹) *
          ((CubicUnitCharacters.residueCard K : ℂ)⁻¹) ^ j := by
  let ν := μ.comap (fun u : (𝒪[K])ˣ => (u : K))
  letI := units_invariant K μ
  letI := units_finite K μ
  have hf : Continuous (fun u : (𝒪[K])ˣ => ((ξ u : ℂˣ) : ℂ)) :=
    Units.continuous_val.comp (continuous_subtype_val.comp ξ.continuous)
  have hint : Integrable (fun u : (𝒪[K])ˣ => ((ξ u : ℂˣ) : ℂ)) ν :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [annulus_transport K μ ξ χ hχ j]
  rw [setIntegral_sdiff (CubicUnitCharacters.isOpen_unitFiltration K (j+1)).measurableSet
    hint.integrableOn (CubicUnitCharacters.unitFiltration_antitone K (by omega))]
  rw [filtration_integral_exact K μ ξ f hfpos htrivial hexact j,
    filtration_integral_exact K μ ξ f hfpos htrivial hexact (j+1)]
  have hmass (n : ℕ) (hn : 1 ≤ n) :
    ((ν (CubicUnitCharacters.unitFiltration K n : Set (𝒪[K])ˣ)).toReal : ℂ) =
    ((μ {x : K | x ∈ (ValuativeRel.valuation K).integer}).toReal : ℂ) *
      ((CubicUnitCharacters.residueCard K : ℂ)⁻¹) ^ n := by
    rw [filtration_mass_pos K μ n hn]
    push_cast
    rfl
  split_ifs with h1 h2 h3 h4 <;> try omega
  all_goals try simp only [sub_zero, sub_self, zero_sub]
  all_goals try {rw [hmass (j+1) (by omega)]; ring}
  all_goals try {rw [hmass j (by omega), hmass (j+1) (by omega), pow_succ]; ring}

end

end DedekindZetaZeroFree.KPRamifiedBetaShell

end

section

namespace DedekindZetaZeroFree.KPRamifiedBetaShell

open scoped Classical ValuativeRel Topology
open ValuativeRel WithZero
open MeasureTheory

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
private lemma pi_log {π : 𝒪[K]} (hp : Irreducible π) :
    log (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K (valuation K π)) = -1 := by
  let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
  have h0 : e (valuation K π) ≠ 0 := by
    simpa [e] using (Valuation.integer.integers (valuation K)).valuation_irreducible_pos hp |>.ne'
  have hlt : log (e (valuation K π)) < 0 := by
    have ht : valuation K π < 1 := (Valuation.integer.integers (valuation K)).valuation_irreducible_lt_one hp
    have : e (valuation K π) < 1 := by simpa using e.strictMono ht
    simpa using (log_lt_log h0 one_ne_zero).mpr this
  obtain ⟨y, hy⟩ := valuation_surjective (e.symm (exp (-1)))
  have hylt : valuation K y < 1 := by
    rw [hy, ← map_one e.symm]
    apply e.symm.strictMono
    simpa using (exp_lt_exp (a := (-1 : ℤ)) (b := 0)).mpr (by omega)
  let z : 𝒪[K] := ⟨y, hylt.le⟩
  have hz : z ∈ 𝓂[K] := by
    rw [IsLocalRing.mem_maximalIdeal]
    change ¬ IsUnit z
    rw [(Valuation.integer.integers (valuation K)).isUnit_iff_valuation_eq_one]
    exact hylt.ne
  have hle : valuation K y ≤ valuation K π := by
    have heq := hp.maximalIdeal_eq_setOfPred_le_v_coe
    have hz' : z ∈ (𝓂[K] : Set 𝒪[K]) := hz
    rw [heq] at hz'
    exact hz'
  have hl : -1 ≤ log (e (valuation K π)) := by
    have he : exp (-1) ≤ e (valuation K π) := by
      simpa [hy] using e.strictMono.monotone hle
    simpa using (log_le_log (by simp) h0).mpr he
  change log (e (valuation K π)) = -1
  omega

private lemma annulus_values (j : ℕ) {x : K} (hx : x ∈ unitAnnulus K j) :
    x ≠ 0 ∧ valuation K x = 1 ∧ 1-x ≠ 0 ∧
    log (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K (valuation K (1-x))) = -(j : ℤ) := by
  obtain ⟨u, rfl, hu, hn⟩ := hx
  have hv : valuation K (u : K) = 1 :=
    (Valuation.integer.integers (valuation K)).one_of_isUnit u.isUnit
  have hzero : (u : K) ≠ 0 := by intro h; simpa [h] using hv
  have hd : (1 - (u : K)) ≠ 0 := by
    intro h
    have he : (u : 𝒪[K]) = 1 := by
      apply Subtype.ext
      simpa using (sub_eq_zero.mp h).symm
    exact hn (by rw [CubicUnitCharacters.unitFiltration_mem_iff K, he]; simp)
  refine ⟨hzero, hv, hd, ?_⟩
  obtain ⟨π, hp⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  rw [CubicUnitCharacters.unitFiltration_mem_iff K] at hu hn
  change (u : 𝒪[K]) - 1 ∈ ((𝓂[K] ^ j : Ideal 𝒪[K]) : Set 𝒪[K]) at hu
  change (u : 𝒪[K]) - 1 ∉ ((𝓂[K] ^ (j+1) : Ideal 𝒪[K]) : Set 𝒪[K]) at hn
  rw [hp.maximalIdeal_pow_eq_setOfPred_le_v_coe_pow] at hu hn
  change valuation K ((u : K) - 1) ≤ valuation K (π : K) ^ j at hu
  change ¬ valuation K ((u : K) - 1) ≤ valuation K (π : K) ^ (j+1) at hn
  let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
  have h0 : e (valuation K ((u : K) - 1)) ≠ 0 := by
    have hnz : valuation K ((u : K) - 1) ≠ 0 := by
      exact (valuation K).ne_zero_iff.mpr (sub_ne_zero.mpr (sub_ne_zero.mp hd).symm)
    simpa using e.toMulEquiv.injective.ne hnz
  have hπ0 : e (valuation K (π : K)) ≠ 0 := by
    simpa using (Valuation.integer.integers (valuation K)).valuation_irreducible_pos hp |>.ne'
  have hup := e.strictMono.monotone hu
  have hlo := e.strictMono (lt_of_not_ge hn)
  rw [map_pow] at hup hlo
  have hup' := (log_le_log h0 (pow_ne_zero _ hπ0)).mpr hup
  have hlo' := (log_lt_log (pow_ne_zero _ hπ0) h0).mpr hlo
  have hπ : log (e (valuation K (π : K))) = -1 := pi_log K hp
  simp only [log_pow, hπ, nsmul_eq_mul, mul_neg, mul_one] at hup' hlo'
  have heq : log (e (valuation K ((u : K) - 1))) = -(j : ℤ) := by omega
  change log (e (valuation K (1 - (u : K)))) = -(j : ℤ)
  rw [(valuation K).map_sub_swap]
  exact heq

private lemma weight_power (q : ℝ) (hq : 0 ≤ q) (s : ℂ) (j : ℕ) :
    ((q ^ (-(j : ℤ)) : ℝ) : ℂ) ^ (-s) = ((q : ℂ) ^ s) ^ j := by
  rw [Complex.ofReal_zpow]
  rw [← Complex.cpow_int_mul' (x := (q : ℂ)) (n := -(j : ℤ))]
  · rw [show ((-(j : ℤ) : ℤ) : ℂ) * (-s) = (j : ℂ) * s by push_cast; ring]
    exact Complex.cpow_nat_mul _ _ _
  · simp [Complex.arg_ofReal_of_nonneg hq, Real.pi_pos]
  · simp [Complex.arg_ofReal_of_nonneg hq, Real.pi_pos.le]

theorem weighted_annulus_integral
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [μ.IsAddHaarMeasure] (χ : Kˣ →ₜ* ℂˣ) (s : ℂ) (j : ℕ) :
    let A : K → ℝ := fun x ↦ if x = 0 then 0 else
      (CubicUnitCharacters.residueCard K : ℝ) ^
        WithZero.log (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
          (ValuativeRel.valuation K x))
    let I : K → ℂ := fun x ↦ if hx : x = 0 then 0 else
      (χ (Units.mk0 x hx) : ℂ) * (A (1 - x) : ℂ) ^ (-s)
    let ν := μ.withDensity (fun x ↦ ENNReal.ofReal ((A x)⁻¹))
    (∫ x in unitAnnulus K j, I x ∂ν) =
      (∫ x in unitAnnulus K j,
        (if hx : x = 0 then 0 else (χ (Units.mk0 x hx) : ℂ)) ∂μ) *
          ((CubicUnitCharacters.residueCard K : ℂ) ^ s) ^ j := by
  dsimp only
  let A : K → ℝ := fun x ↦ if x = 0 then 0 else
    (CubicUnitCharacters.residueCard K : ℝ) ^
      WithZero.log (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
        (ValuativeRel.valuation K x))
  have hm : MeasurableSet (unitAnnulus K j) := (unit_annuli_partition K).2.1 j
  have hA (x : K) (hx : x ∈ unitAnnulus K j) : A x = 1 := by
    obtain ⟨hn, hv, hd, hl⟩ := annulus_values K j hx
    simp [A, hn, hv]
  have hν : (μ.withDensity (fun x ↦ ENNReal.ofReal ((A x)⁻¹))).restrict (unitAnnulus K j) =
      μ.restrict (unitAnnulus K j) := by
    rw [restrict_withDensity hm]
    calc
      _ = (μ.restrict (unitAnnulus K j)).withDensity 1 := by
        apply withDensity_congr_ae
        filter_upwards [ae_restrict_mem hm] with x hx
        simp [hA x hx]
      _ = _ := withDensity_one
  change (∫ x in unitAnnulus K j,
    (if hx : x = 0 then 0 else (χ (Units.mk0 x hx) : ℂ) * (A (1-x) : ℂ) ^ (-s))
    ∂(μ.withDensity (fun x ↦ ENNReal.ofReal ((A x)⁻¹)))) = _
  rw [hν]
  calc
    _ = ∫ x in unitAnnulus K j,
      (if hx : x = 0 then 0 else (χ (Units.mk0 x hx) : ℂ)) *
        ((CubicUnitCharacters.residueCard K : ℂ) ^ s) ^ j ∂μ := by
      apply setIntegral_congr_fun hm
      intro x hx
      obtain ⟨hn, hv, hd, hl⟩ := annulus_values K j hx
      simp only [dif_neg hn]
      congr 1
      simp only [A, if_neg hd, hl]
      exact weight_power _ (Nat.cast_nonneg _) s j
    _ = _ := integral_mul_const _ _

end DedekindZetaZeroFree.KPRamifiedBetaShell

end

section

namespace DedekindZetaZeroFree.KPRamifiedBetaShell

open scoped Classical ValuativeRel Topology
open MeasureTheory

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]
local instance : UniformSpace K := IsTopologicalAddGroup.rightUniformSpace K
local instance : IsUniformAddGroup K := isUniformAddGroup_of_addCommGroup
private lemma unit_val (u : (𝒪[K])ˣ) : ValuativeRel.valuation K (u : K) = 1 := by
  exact (Valuation.integer.integers (ValuativeRel.valuation K)).one_of_isUnit u.isUnit
 noncomputable def mulEquiv (u : (𝒪[K])ˣ) : K ≃ₜ+ K :=
  { DistribMulAction.toAddEquiv K (Units.map (𝒪[K]).subtype.toMonoidHom u) with
    continuous_toFun := by change Continuous (fun x : K => (u : K) * x); fun_prop
    continuous_invFun := by change Continuous (fun x : K => ((u⁻¹ : (𝒪[K])ˣ) : K) * x); fun_prop }
private lemma mulEquiv_apply (u : (𝒪[K])ˣ) (x : K) : mulEquiv K u x = (u : K) * x := rfl
private lemma unit_preserving (μ : Measure K) [μ.IsAddHaarMeasure] (u : (𝒪[K])ˣ) :
    MeasurePreserving (mulEquiv K u) μ μ := by
  letI := KPJointRegulator.MellinBetaIntegrability.localField_secondCountable K
  let e := mulEquiv K u
  have hpre : e ⁻¹' {x : K | ValuativeRel.valuation K x ≤ 1} =
      {x : K | ValuativeRel.valuation K x ≤ 1} := by
    ext x
    simp [e, mulEquiv_apply, map_mul, unit_val]
  haveI : (μ.map e).IsAddHaarMeasure := ContinuousAddEquiv.isAddHaarMeasure_map (μ := μ) e
  have hm := Measure.isAddLeftInvariant_eq_smul (μ.map e) μ
  have ho : IsOpen {x : K | ValuativeRel.valuation K x ≤ 1} := Valued.isOpen_integer K
  have hc := IsNonarchimedeanLocalField.isCompact_closedBall K 1
  have hp : μ {x : K | ValuativeRel.valuation K x ≤ 1} ≠ 0 :=
    (ho.measure_pos μ ⟨0, by simp⟩).ne'
  have heq : (Measure.addHaarScalarFactor (μ.map e) μ : ENNReal) = 1 := by
    have hh := congrArg (fun m : Measure K => m {x : K | ValuativeRel.valuation K x ≤ 1}) hm
    rw [Measure.map_apply (f := (e : K → K)) e.toHomeomorph.continuous.measurable ho.measurableSet, hpre,
      Measure.smul_apply] at hh
    change μ {x : K | ValuativeRel.valuation K x ≤ 1} =
      (Measure.addHaarScalarFactor (μ.map e) μ : ENNReal) * μ {x : K | ValuativeRel.valuation K x ≤ 1} at hh
    exact (ENNReal.mul_left_inj hp hc.measure_ne_top).mp (by simpa using hh.symm)
  refine ⟨e.continuous.measurable, ?_⟩
  rw [hm]
  have : Measure.addHaarScalarFactor (μ.map e) μ = 1 := by exact_mod_cast heq
  rw [this, one_smul]
private lemma density_preserving {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (e : X ≃ᵐ X) (he : MeasurePreserving e μ μ)
    (w : X → ENNReal) (hw : ∀ x, w (e x) = w x) :
    MeasurePreserving e (μ.withDensity w) (μ.withDensity w) := by
  refine ⟨e.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs),
    withDensity_apply _ hs, ← lintegral_indicator (e.measurable hs), ← lintegral_indicator hs]
  have hi : (e ⁻¹' s).indicator w = (s.indicator w) ∘ e := by
    ext x
    by_cases hx : e x ∈ s <;> simp [hx, hw x]
  rw [hi]
  exact (e.measurableEmbedding.lintegral_map (μ := μ) (s.indicator w)).symm.trans
    (by rw [he.map_eq])
private lemma singleton_null (μ : Measure K) [μ.IsAddHaarMeasure] : NullSingletonClass μ := by
  have hzero : μ {(0 : K)} = 0 := by
    by_contra h
    have hi : (𝒪[K] : Set K).Infinite := by
      obtain ⟨a, ha, ha1⟩ := Valuation.IsNontrivial.exists_lt_one (v := ValuativeRel.valuation K)
      have hj : Function.Injective (fun n : ℕ => a ^ n) := by
        intro m n h
        have hv := congrArg (ValuativeRel.valuation K) h
        simp only [map_pow] at hv
        exact (pow_right_strictAnti₀ (by simpa only [zero_lt_iff, ne_eq, map_eq_zero] using ha) ha1).injective hv
      exact (Set.infinite_range_of_injective hj).mono (by
        rintro x ⟨n, rfl⟩
        change (ValuativeRel.valuation K) (a ^ n) ≤ 1
        rw [map_pow]
        exact pow_le_one₀ zero_le ha1.le)
    have ht : μ (𝒪[K] : Set K) = ⊤ :=
      hi.meas_eq_top ⟨μ {0}, h, fun x _ => (Measure.addHaar_singleton μ x).ge⟩
    exact (IsNonarchimedeanLocalField.isCompact_closedBall K 1).measure_ne_top ht
  exact ⟨fun x => (Measure.addHaar_singleton μ x).trans hzero⟩
private lemma sphere_measurable : MeasurableSet {x : K | ValuativeRel.valuation K x = 1} := by
  have hh := (Valued.isOpen_sphere K (r := (Valued.v.restrict (1 : K))) (by simp)).measurableSet
  convert hh using 1
  ext x
  simpa only [IsValuativeTopology.v_eq_valuation, Set.mem_setOf_eq, map_one] using
    ((ValuativeRel.valuation K).restrict_inj (x := x) (y := 1)).symm

theorem integral_complement_units_eq_zero
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [μ.IsAddHaarMeasure]
    (ξ : CubicUnitCharacters.Character K) (hξ : ξ ≠ 1)
    (χ : Kˣ →ₜ* ℂˣ)
    (hχ : ∀ u : (𝒪[K])ˣ,
      χ (Units.map (𝒪[K]).subtype.toMonoidHom u) = (ξ u : ℂˣ))
    (s : ℂ) :
    let A : K → ℝ := fun x ↦ if x = 0 then 0 else
      (CubicUnitCharacters.residueCard K : ℝ) ^
        WithZero.log (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
          (ValuativeRel.valuation K x))
    let I : K → ℂ := fun x ↦ if hx : x = 0 then 0 else
      (χ (Units.mk0 x hx) : ℂ) * (A (1 - x) : ℂ) ^ (-s)
    let ν := μ.withDensity (fun x ↦ ENNReal.ofReal ((A x)⁻¹))
    Integrable I ν → (∫ x in (puncturedUnitRegion K)ᶜ, I x ∂ν) = 0 := by
  classical
  let A : K → ℝ := fun x ↦ if x = 0 then 0 else
      (CubicUnitCharacters.residueCard K : ℝ) ^
        WithZero.log (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
          (ValuativeRel.valuation K x))
  let I : K → ℂ := fun x ↦ if hx : x = 0 then 0 else
      (χ (Units.mk0 x hx) : ℂ) * (A (1 - x) : ℂ) ^ (-s)
  let ν := μ.withDensity (fun x ↦ ENNReal.ofReal ((A x)⁻¹))
  change Integrable I ν → (∫ x in (puncturedUnitRegion K)ᶜ, I x ∂ν) = 0
  intro hI
  have hu : ∃ u : (𝒪[K])ˣ, ((ξ u : ℂˣ) : ℂ) ≠ 1 := by
    by_contra h
    push Not at h
    apply hξ
    ext u
    exact h u
  obtain ⟨u, hu⟩ := hu
  let e := mulEquiv K u
  have hA (x : K) : A (e x) = A x := by
    by_cases hx : x = 0
    · simp [A, e, mulEquiv_apply, hx]
    · have he : e x ≠ 0 := by
        intro hh
        apply hx
        exact e.toEquiv.injective (hh.trans (by simp [e, mulEquiv_apply]))
      simp only [A, if_neg hx, if_neg he]
      simp only [e, mulEquiv_apply, map_mul, unit_val, one_mul]
  have heν : MeasurePreserving e.toHomeomorph.toMeasurableEquiv ν ν :=
    density_preserving μ e.toHomeomorph.toMeasurableEquiv (unit_preserving K μ u)
      (fun x => ENNReal.ofReal ((A x)⁻¹)) (fun x => by
        change ENNReal.ofReal ((A (e x))⁻¹) = _
        rw [hA])
  let S : Set K := {x | ValuativeRel.valuation K x ≠ 1}
  have hS : MeasurableSet S := (sphere_measurable K).compl
  have hpre : e.toHomeomorph.toMeasurableEquiv ⁻¹' S = S := by
    ext x
    change (ValuativeRel.valuation K (e x) ≠ 1) ↔ _
    simp only [e, mulEquiv_apply, map_mul, unit_val, one_mul, S, Set.mem_setOf_eq]
  have hshift (x : K) (hxS : x ∈ S) : I (e x) = ((ξ u : ℂˣ) : ℂ) * I x := by
    by_cases hx : x = 0
    · simp [I, e, mulEquiv_apply, hx]
    have he : e x ≠ 0 := by
      intro hh
      apply hx
      exact e.toEquiv.injective (hh.trans (by simp [e, mulEquiv_apply]))
    have hv : ValuativeRel.valuation K (1 - e x) = ValuativeRel.valuation K (1 - x) := by
      have hval : ValuativeRel.valuation K (e x) = ValuativeRel.valuation K x := by
        simp [e, mulEquiv_apply, map_mul, unit_val]
      have hn : ValuativeRel.valuation K x ≠ 1 := hxS
      rcases lt_or_gt_of_ne hn with hlt | hgt
      · rw [(ValuativeRel.valuation K).map_sub_eq_of_lt_left (by simpa [hval] using hlt),
          (ValuativeRel.valuation K).map_sub_eq_of_lt_left (by simpa using hlt)]
      · rw [(ValuativeRel.valuation K).map_sub_eq_of_lt_right (by simpa [hval] using hgt),
          (ValuativeRel.valuation K).map_sub_eq_of_lt_right (by simpa using hgt), hval]
    have hnx : 1 - x ≠ 0 := by
      intro hh
      have : x = 1 := (sub_eq_zero.mp hh).symm
      exact hxS (by simp [this])
    have hne : 1 - e x ≠ 0 := by
      intro hh
      have hv0 : ValuativeRel.valuation K (1 - x) = 0 := by rw [← hv, hh, map_zero]
      exact hnx (by simpa only [map_eq_zero] using hv0)
    have hAA : A (1 - e x) = A (1 - x) := by simp only [A, if_neg hne, if_neg hnx, hv]
    have hunit : Units.mk0 (e x) he =
        Units.map (𝒪[K]).subtype.toMonoidHom u * Units.mk0 x hx := by
      apply Units.ext
      rfl
    simp only [I, dif_neg hx, dif_neg he, hAA, hunit, map_mul, hχ, Units.val_mul]
    ring
  have hi := (heν.restrict_preimage hS).integral_comp
    e.toHomeomorph.toMeasurableEquiv.measurableEmbedding I
  rw [hpre] at hi
  have hi' : ((ξ u : ℂˣ) : ℂ) * (∫ x in S, I x ∂ν) = ∫ x in S, I x ∂ν := by
    rw [← integral_const_mul]
    exact (setIntegral_congr_fun hS (fun x hx => (hshift x hx).symm)).trans hi
  have hzero : (∫ x in S, I x ∂ν) = 0 := by
    have hh : (((ξ u : ℂˣ) : ℂ) - 1) * (∫ x in S, I x ∂ν) = 0 := by
      rw [sub_mul, one_mul, hi', sub_self]
    exact (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hu)
  haveI : NullSingletonClass μ := singleton_null K μ
  have hsets : (puncturedUnitRegion K)ᶜ =ᵐ[ν] S := by
    filter_upwards [show ∀ᵐ x ∂ν, x ≠ (1 : K) from ν.ae_ne _] with x hx
    simp [puncturedUnitRegion, S, hx]
  rw [setIntegral_congr_set hsets, hzero]

end DedekindZetaZeroFree.KPRamifiedBetaShell

end

section

namespace DedekindZetaZeroFree.KPRamifiedBetaConductorSeries

open scoped Classical

open scoped ValuativeRel Topology
open MeasureTheory

theorem beta_geometric_ratio_norm_lt_one (q : ℝ) (hq : 1 < q)
    (s : ℂ) (hs : s.re < 1) : ‖(q : ℂ)⁻¹ * (q : ℂ) ^ s‖ < 1 := by
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0,
    Complex.norm_cpow_eq_rpow_re_of_pos hq0]
  have hpow : q ^ s.re < q := by
    simpa using (Real.rpow_lt_rpow_of_exponent_lt hq hs)
  calc q⁻¹ * q ^ s.re = q ^ s.re / q := by ring
       _ < 1 := (div_lt_one hq0).mpr hpow

theorem conductor_annulus_series_hasSum (a m L : ℂ) (f : ℕ) (hf : 1 ≤ f)
    (h : ‖a * L‖ < 1) :
    HasSum (fun j : ℕ =>
      if j + 1 < f then 0 else if j < f then -m * a ^ (j + 1) * L ^ j
      else m * (1 - a) * (a * L) ^ j)
      (m * (1 - a) * (∑' j : ℕ, (a * L) ^ (j + f)) -
        m * a ^ f * L ^ (f - 1)) := by
  let c : ℕ → ℂ := fun j =>
    if j + 1 < f then 0 else if j < f then -m * a ^ (j + 1) * L ^ j
    else m * (1 - a) * (a * L) ^ j
  change HasSum c _
  have hgeom : Summable (fun j : ℕ => (a * L) ^ j) :=
    summable_geometric_of_norm_lt_one h
  have hshift : Summable (fun j : ℕ => (a * L) ^ (j + f)) := by
    have heq : (fun j : ℕ => (a * L) ^ (j + f)) =
        (fun j : ℕ => (a * L) ^ f * (a * L) ^ j) := by
      funext j
      rw [pow_add, mul_comm]
    rw [heq]
    exact hgeom.mul_left _
  have htail : HasSum (fun j : ℕ => c (j + f))
      (m * (1 - a) * ∑' j : ℕ, (a * L) ^ (j + f)) := by
    have heq : (fun j : ℕ => c (j + f)) =
        (fun j : ℕ => m * (1-a) * (a * L) ^ (j + f)) := by
      funext j
      simp [c, show ¬ j + f < f by omega,
        show ¬ j + f + 1 < f by omega]
    rw [heq]
    rw [← tsum_mul_left]
    exact (hshift.mul_left _).hasSum
  have hsum : ∑ j ∈ Finset.range f, c j =
      -(m * a ^ f * L ^ (f - 1)) := by
    rw [Finset.sum_eq_single (f - 1)]
    · simp [c, show f - 1 + 1 = f by omega,
        show f - 1 < f by omega, neg_mul, mul_assoc]
    · intro j hj hne
      simp only [Finset.mem_range] at hj
      simp [c, show j + 1 < f by omega]
    · intro hnot
      exact (hnot (Finset.mem_range.mpr (by omega))).elim
  have h := (hasSum_nat_add_iff f).mp htail
  rw [hsum] at h
  convert h using 1 <;> abel

theorem integral_eq_conductor_series_of_shell_integrals
    {X : Type*} [MeasurableSpace X] (ν : Measure X) (I : X → ℂ)
    (S : Set X) (hS : MeasurableSet S) (shell : ℕ → Set X)
    (hmeas : ∀ j, MeasurableSet (shell j))
    (hdisj : Pairwise (Function.onFun Disjoint shell))
    (hcover : (⋃ j, shell j) = S)
    (hI : Integrable I ν) (hrest : (∫ x in Sᶜ, I x ∂ν) = 0)
    (a m L : ℂ) (f : ℕ) (hf : 1 ≤ f) (h : ‖a * L‖ < 1)
    (hshell : ∀ j, (∫ x in shell j, I x ∂ν) =
      if j + 1 < f then 0 else if j < f then -m * a ^ (j + 1) * L ^ j
      else m * (1 - a) * (a * L) ^ j) :
    (∫ x, I x ∂ν) =
      m * (1 - a) * (∑' j : ℕ, (a * L) ^ (j + f)) -
        m * a ^ f * L ^ (f - 1) := by
  have hsum := hasSum_integral_iUnion hmeas hdisj hI.integrableOn
  rw [hcover] at hsum
  simp_rw [hshell] at hsum
  have hvalue := hsum.unique (conductor_annulus_series_hasSum a m L f hf h)
  rw [← integral_add_compl hS hI, hrest, add_zero]
  exact hvalue

theorem integral_eq_shell_series
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [μ.IsAddHaarMeasure]
    (ξ : CubicUnitCharacters.Character K) (hξ : ξ ≠ 1)
    (f : ℕ) (hfpos : 1 ≤ f)
    (htrivial : CubicUnitCharacters.unitFiltration K f ≤ ξ.toMonoidHom.ker)
    (hexact : ¬ CubicUnitCharacters.unitFiltration K (f - 1) ≤ ξ.toMonoidHom.ker)
    (χ : Kˣ →ₜ* ℂˣ)
    (hχ : ∀ u : (𝒪[K])ˣ,
      χ (Units.map (𝒪[K]).subtype.toMonoidHom u) = (ξ u : ℂˣ))
    (s : ℂ) (hs1 : s.re < 1) :
    let A : K → ℝ := fun x ↦ if x = 0 then 0 else
      (CubicUnitCharacters.residueCard K : ℝ) ^
        WithZero.log (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
          (ValuativeRel.valuation K x))
    let I : K → ℂ := fun x ↦ if hx : x = 0 then 0 else
      (χ (Units.mk0 x hx) : ℂ) * (A (1 - x) : ℂ) ^ (-s)
    let ν := μ.withDensity (fun x ↦ ENNReal.ofReal ((A x)⁻¹))
    Integrable I ν →
    (∫ x, I x ∂ν) =
      ((μ {x : K | x ∈ (ValuativeRel.valuation K).integer}).toReal : ℂ) *
        (1 - (CubicUnitCharacters.residueCard K : ℂ)⁻¹) *
        (∑' j : ℕ, ((CubicUnitCharacters.residueCard K : ℂ)⁻¹ *
          (CubicUnitCharacters.residueCard K : ℂ) ^ s) ^ (j + f)) -
      ((μ {x : K | x ∈ (ValuativeRel.valuation K).integer}).toReal : ℂ) *
        ((CubicUnitCharacters.residueCard K : ℂ)⁻¹) ^ f *
        ((CubicUnitCharacters.residueCard K : ℂ) ^ s) ^ (f - 1) := by
  dsimp only
  intro hI
  let q : ℝ := CubicUnitCharacters.residueCard K
  let a : ℂ := (q : ℂ)⁻¹
  let L : ℂ := (q : ℂ) ^ s
  let m : ℂ := ((μ {x : K | x ∈ (ValuativeRel.valuation K).integer}).toReal : ℂ)
  let A : K → ℝ := fun x ↦ if x = 0 then 0 else
    (CubicUnitCharacters.residueCard K : ℝ) ^
      WithZero.log (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
        (ValuativeRel.valuation K x))
  let I : K → ℂ := fun x ↦ if hx : x = 0 then 0 else
    (χ (Units.mk0 x hx) : ℂ) * (A (1 - x) : ℂ) ^ (-s)
  let ν := μ.withDensity (fun x ↦ ENNReal.ofReal ((A x)⁻¹))
  have hq : 1 < q := by
    dsimp [q]
    exact_mod_cast (Finite.one_lt_card (α := 𝓀[K]))
  have hpartition := KPRamifiedBetaShell.unit_annuli_partition K
  obtain ⟨hS, hmeas, hdisj, hcover⟩ := hpartition
  have hrest : (∫ x in (KPRamifiedBetaShell.puncturedUnitRegion K)ᶜ,
      I x ∂ν) = 0 :=
    KPRamifiedBetaShell.integral_complement_units_eq_zero K μ ξ hξ χ hχ s hI
  have hshell (j : ℕ) :
      (∫ x in KPRamifiedBetaShell.unitAnnulus K j, I x ∂ν) =
        if j + 1 < f then 0 else if j < f then
          -m * a ^ (j + 1) * L ^ j else
          m * (1 - a) * (a * L) ^ j := by
    rw [show (∫ x in KPRamifiedBetaShell.unitAnnulus K j, I x ∂ν) =
      (∫ x in KPRamifiedBetaShell.unitAnnulus K j,
        (if hx : x = 0 then 0 else (χ (Units.mk0 x hx) : ℂ)) ∂μ) * L ^ j
      from KPRamifiedBetaShell.weighted_annulus_integral K μ χ s j]
    rw [KPRamifiedBetaShell.additive_character_annulus_integral K μ ξ
      f hfpos htrivial hexact χ hχ j]
    split_ifs <;> simp only [q, a, L, m, mul_pow, Complex.ofReal_natCast] <;> ring
  have hratio : ‖a * L‖ < 1 := beta_geometric_ratio_norm_lt_one q hq s hs1
  exact integral_eq_conductor_series_of_shell_integrals ν I
    (KPRamifiedBetaShell.puncturedUnitRegion K) hS
    (KPRamifiedBetaShell.unitAnnulus K) hmeas hdisj hcover
    hI hrest a m L f hfpos hratio hshell

end DedekindZetaZeroFree.KPRamifiedBetaConductorSeries

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.LocalBeta.RamifiedConductorFormula
section






namespace DedekindZetaZeroFree
namespace KPRamifiedBeta

open scoped ValuativeRel Topology
open MeasureTheory Filter

noncomputable def normalizedAbs (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (x : K) : ℝ := by
  classical
  exact if x = 0 then 0 else
    (CubicUnitCharacters.residueCard K : ℝ) ^
      WithZero.log (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
        (ValuativeRel.valuation K x))

noncomputable def multiplicativeMeasure (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [MeasurableSpace K]
    (μ : Measure K) : Measure K :=
  μ.withDensity (fun x ↦ ENNReal.ofReal ((normalizedAbs K x)⁻¹))

noncomputable def unitsInclusion (K : Type*) [Field K] [ValuativeRel K] :
    (𝒪[K])ˣ →* Kˣ :=
  Units.map (𝒪[K]).subtype.toMonoidHom

noncomputable def integrand (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (χ : Kˣ →ₜ* ℂˣ) (s : ℂ) (x : K) : ℂ := by
  classical
  exact if hx : x = 0 then 0 else
    (χ (Units.mk0 x hx) : ℂ) * (normalizedAbs K (1 - x) : ℂ) ^ (-s)

noncomputable def betaIntegral (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [MeasurableSpace K]
    (μ : Measure K) (χ : Kˣ →ₜ* ℂˣ) (s : ℂ) : ℂ :=
  ∫ x, integrand K χ s x ∂multiplicativeMeasure K μ

noncomputable def rationalBeta (q m : ℝ) (f : ℕ) (L : ℂ) : ℂ :=
  (m : ℂ) * ((q : ℂ)⁻¹) ^ f * L ^ (f - 1) * (L - 1) /
    (1 - (q : ℂ)⁻¹ * L)

open Filter
open scoped Topology

theorem rationalBeta_shell_sum (q m : ℝ) (f : ℕ) (hf : 1 ≤ f) (L : ℂ)
    (h : ‖(q : ℂ)⁻¹ * L‖ < 1) :
    (m : ℂ) * (1 - (q : ℂ)⁻¹) * (∑' j : ℕ, ((q : ℂ)⁻¹ * L) ^ (j + f))
        - (m : ℂ) * ((q : ℂ)⁻¹) ^ f * L ^ (f - 1)
      = rationalBeta q m f L := by
  set a : ℂ := (q : ℂ)⁻¹ with ha
  have hgeom : (∑' j : ℕ, (a * L) ^ (j + f)) = (a * L) ^ f / (1 - a * L) := by
    rw [show (fun j : ℕ => (a * L) ^ (j + f)) = (fun j : ℕ => (a * L) ^ f * (a * L) ^ j) by
      funext j; rw [pow_add, mul_comm]]
    rw [tsum_mul_left, tsum_geometric_of_norm_lt_one (by simpa [ha] using h), div_eq_mul_inv]
  rw [hgeom, rationalBeta, ha]
  rw [mul_pow, div_eq_mul_inv]
  have hLf : L ^ f = L ^ (f - 1) * L := by
    conv_lhs =>
      rw [show f = (f - 1) + 1 by omega]
      rw [pow_succ]
  rw [hLf]
  have hne : (1 : ℂ) - (q : ℂ)⁻¹ * L ≠ 0 := by
    intro h0
    have h1 : (q : ℂ)⁻¹ * L = 1 := by
      have := sub_eq_zero.mp h0
      exact this.symm
    have := h
    rw [h1, norm_one] at this
    exact lt_irrefl 1 this
  have hDd : (1 - (q : ℂ)⁻¹ * L)⁻¹ * (1 - (q : ℂ)⁻¹ * L) = 1 := inv_mul_cancel₀ hne
  linear_combination ((m : ℂ) * (q : ℂ)⁻¹ ^ f * L ^ (f - 1)) * hDd

end KPRamifiedBeta

end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Torus.TameValuationCoordinates
section







namespace DedekindZetaZeroFree.KPTameValuationCoordinates

open ValuativeRel

noncomputable section

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]

def unitCubeClasses : Subgroup (KPLocalTorus.CubeClasses Kˣ) :=
  ((KPRamifiedBeta.unitsInclusion K).range ⊔ CubicCharacters.cubes Kˣ).map
    (QuotientGroup.mk' (CubicCharacters.cubes Kˣ))

def uniformizerClass (π : Kˣ) (j : ℤ) : KPLocalTorus.CubeClasses Kˣ :=
  QuotientGroup.mk' (CubicCharacters.cubes Kˣ) (π ^ j)

 def modVal : Kˣ →* Multiplicative (ZMod 3) where
  toFun y := Multiplicative.ofAdd (KPCubicExpansion.valuationExponent K y : ZMod 3)
  map_one' := by simp [KPCubicExpansion.valuationExponent]
  map_mul' y z := by
    change (KPCubicExpansion.valuationExponent K (y*z) : ZMod 3) =
      (KPCubicExpansion.valuationExponent K y : ZMod 3) +
      (KPCubicExpansion.valuationExponent K z : ZMod 3)
    rw [KPCubicExpansion.valuationExponent_mul, Int.cast_add]

lemma unit_of_exponent_zero (y : Kˣ)
    (h : KPCubicExpansion.valuationExponent K y = 0) :
    y ∈ (KPRamifiedBeta.unitsInclusion K).range := by
  have hn : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
      (valuation K (y : K)) ≠ 0 := by
    simpa using (Units.ne_zero y)
  have hv : valuation K (y : K) = 1 := by
    apply (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K).injective
    change IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K (valuation K (y : K)) =
      IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K 1
    rw [map_one, ← WithZero.exp_log hn]
    have hlog : WithZero.log (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
        (valuation K (y : K))) = 0 := neg_eq_zero.mp h
    rw [hlog, WithZero.exp_zero]
  let a : 𝒪[K] := ⟨(y : K), hv.le⟩
  have ha : IsUnit a := (Valuation.Integers.isUnit_iff_valuation_eq_one
    (Valuation.integer.integers (valuation K))).mpr hv
  obtain ⟨u, hu⟩ := ha
  refine ⟨u, ?_⟩
  apply Units.ext
  exact congrArg (fun x : 𝒪[K] => (x : K)) hu

private lemma cubes_le_modVal_ker : CubicCharacters.cubes Kˣ ≤ (modVal K).ker := by
  intro y hy
  change ∃ x : Kˣ, x ^ 3 = y at hy
  obtain ⟨x, rfl⟩ := hy
  change (KPCubicExpansion.valuationExponent K (x^3) : ZMod 3) = 0
  rw [← zpow_natCast x 3, KPCubicExpansion.valuationExponent_zpow, Int.cast_mul]
  change (3 : ZMod 3) * (KPCubicExpansion.valuationExponent K x : ZMod 3) = 0
  rw [show (3 : ZMod 3) = 0 from rfl, zero_mul]

private lemma modVal_ker (π : Kˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
      (valuation K (π : K)) = WithZero.exp (-1 : ℤ)) :
    (modVal K).ker = (KPRamifiedBeta.unitsInclusion K).range ⊔ CubicCharacters.cubes Kˣ := by
  have hp : KPCubicExpansion.valuationExponent K π = 1 := by
    simp only [KPCubicExpansion.valuationExponent, hπ, WithZero.log_exp]
    norm_num
  apply le_antisymm
  · intro y hy
    change (KPCubicExpansion.valuationExponent K y : ZMod 3) = 0 at hy
    obtain ⟨j, hj⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hy
    let u := y * π ^ (-KPCubicExpansion.valuationExponent K y)
    have hu : KPCubicExpansion.valuationExponent K u = 0 := by
      dsimp [u]
      rw [KPCubicExpansion.valuationExponent_mul, KPCubicExpansion.valuationExponent_zpow, hp]
      ring
    have hum := unit_of_exponent_zero K u hu
    have hcm : π ^ KPCubicExpansion.valuationExponent K y ∈ CubicCharacters.cubes Kˣ := by
      change ∃ x : Kˣ, x ^ 3 = π ^ KPCubicExpansion.valuationExponent K y
      refine ⟨π ^ j, ?_⟩
      rw [← zpow_natCast (π^j) 3, ← zpow_mul, hj]
      congr 1
      ring
    have heq : y = u * π ^ KPCubicExpansion.valuationExponent K y := by
      dsimp [u]
      rw [mul_assoc, ← zpow_add]
      simp
    rw [heq]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hum) (Subgroup.mem_sup_right hcm)
  · refine sup_le ?_ (cubes_le_modVal_ker K)
    intro y hy
    obtain ⟨u, rfl⟩ := hy
    change (KPCubicExpansion.valuationExponent K ((KPRamifiedBeta.unitsInclusion K) u) : ZMod 3) = 0
    change (KPCubicExpansion.valuationExponent K (Units.map (𝒪[K]).subtype.toMonoidHom u) : ZMod 3) = 0
    rw [KPCubicExpansion.valuationExponent_unit]
    rfl

theorem valuation_quotient_coordinates [CharZero K]
    (ζ : K) (hζ : IsPrimitiveRoot ζ 12) (htame : (3 : 𝒪[K]) ∉ 𝓂[K])
    (π : Kˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
      (valuation K (π : K)) = WithZero.exp (-1 : ℤ)) :
    ∃ e : (KPLocalTorus.CubeClasses Kˣ ⧸ unitCubeClasses K) ≃*
        Multiplicative (ZMod 3),
      (∀ y : Kˣ,
        e (QuotientGroup.mk' (unitCubeClasses K)
          (QuotientGroup.mk' (CubicCharacters.cubes Kˣ) y)) =
            Multiplicative.ofAdd (KPCubicExpansion.valuationExponent K y : ZMod 3)) ∧
      (∀ j : Fin 3,
        e (QuotientGroup.mk' (unitCubeClasses K)
          (uniformizerClass K π (j.val : ℤ))) =
            Multiplicative.ofAdd (j.val : ZMod 3)) := by
  let φ : KPLocalTorus.CubeClasses Kˣ →* Multiplicative (ZMod 3) :=
    QuotientGroup.lift (CubicCharacters.cubes Kˣ) (modVal K) (cubes_le_modVal_ker K)
  have hker : unitCubeClasses K = φ.ker := by
    rw [QuotientGroup.ker_lift, modVal_ker K π hπ]
    rfl
  have hp : KPCubicExpansion.valuationExponent K π = 1 := by
    simp only [KPCubicExpansion.valuationExponent, hπ, WithZero.log_exp]
    norm_num
  have hsurj : Function.Surjective φ := by
    intro j
    refine ⟨uniformizerClass K π (j.toAdd.val : ℤ), ?_⟩
    change Multiplicative.ofAdd (KPCubicExpansion.valuationExponent K
      (π ^ (j.toAdd.val : ℤ)) : ZMod 3) = j
    rw [KPCubicExpansion.valuationExponent_zpow, hp, mul_one]
    change (((j.toAdd.val : ℤ) : ZMod 3)) = j.toAdd
    simp
  refine ⟨QuotientGroup.liftEquiv (unitCubeClasses K) hsurj hker, ?_, ?_⟩
  · intro y
    rfl
  · intro j
    change Multiplicative.ofAdd (KPCubicExpansion.valuationExponent K
      (π ^ (j.val : ℤ)) : ZMod 3) = Multiplicative.ofAdd (j.val : ZMod 3)
    rw [KPCubicExpansion.valuationExponent_zpow, hp, mul_one]
    rfl

abbrev DiagonalValuations := ℤ × ℤ

def transportExponent (j : Fin 3) : ℤ := if j = 2 then 2 else 1

end

end DedekindZetaZeroFree.KPTameValuationCoordinates

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.AdmissibleSchurLemma
section






namespace DedekindZetaZeroFree

open scoped Topology

private theorem average_action_invariant
    {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (hρ : SmoothRepresentation ρ)
    (U : CompactOpenLevel G) (u : U.toOpenSubgroup) (v : V) :
    compactOpenAverage ρ hρ U (ρ (u : G) v) = compactOpenAverage ρ hρ U v := by
  classical
  let K := Classical.choice (exists_finiteAveragingLevel ρ hρ U v)
  letI := K.finite
  letI := K.isNormal
  letI := Fintype.ofFinite (U.toOpenSubgroup ⧸ K.subgroup)
  let L : FiniteAveragingLevel ρ U (ρ (u : G) v) :=
    { subgroup := K.subgroup
      isOpen := K.isOpen
      isNormal := K.isNormal
      finite := K.finite
      fixes := by
        intro k
        have hk : u⁻¹ * k.val * u ∈ K.subgroup := by
          simpa using K.isNormal.conj_mem k.val k.property u⁻¹
        have hfix := K.fixes ⟨u⁻¹ * k.val * u, hk⟩
        calc
          ρ (k.val.val : G) (ρ (u : G) v) =
              ρ (u : G) (ρ ((u⁻¹ * k.val * u : U.toOpenSubgroup) : G) v) := by
                simp [map_mul, Module.End.mul_apply]
          _ = ρ (u : G) v := by rw [hfix] }
  rw [compactOpenAverage_eq_finite ρ hρ U (ρ (u : G) v) L Quotient.out
    (fun q => QuotientGroup.out_eq' q),
    compactOpenAverage_eq_finite ρ hρ U v K Quotient.out
    (fun q => QuotientGroup.out_eq' q)]
  change (Nat.card (U.toOpenSubgroup ⧸ K.subgroup) : ℂ)⁻¹ •
      (∑ q : U.toOpenSubgroup ⧸ K.subgroup, ρ ((Quotient.out q : U.toOpenSubgroup) : G) (ρ (u : G) v)) =
    (Nat.card (U.toOpenSubgroup ⧸ K.subgroup) : ℂ)⁻¹ •
      (∑ q : U.toOpenSubgroup ⧸ K.subgroup, ρ ((Quotient.out q : U.toOpenSubgroup) : G) v)
  congr 1
  apply Fintype.sum_equiv (Equiv.mulRight (QuotientGroup.mk u))
  intro q
  let a : U.toOpenSubgroup := Quotient.out (q * QuotientGroup.mk u)
  let b : U.toOpenSubgroup := Quotient.out q * u
  have hab : (a : U.toOpenSubgroup ⧸ K.subgroup) = (b : U.toOpenSubgroup ⧸ K.subgroup) := by
    simp [a, b, QuotientGroup.mk_mul, QuotientGroup.out_eq']
  have hk : a⁻¹ * b ∈ K.subgroup := QuotientGroup.eq.mp hab
  have hfix := K.fixes ⟨a⁻¹ * b, hk⟩
  change ρ ((Quotient.out q : U.toOpenSubgroup) : G) (ρ (u : G) v) = ρ (a : G) v
  calc
    ρ ((Quotient.out q : U.toOpenSubgroup) : G) (ρ (u : G) v) = ρ (b : G) v := by
      simp [b, map_mul, Module.End.mul_apply]
    _ = ρ (a : G) (ρ ((a⁻¹ * b : U.toOpenSubgroup) : G) v) := by
      simp [map_mul, Module.End.mul_apply]
    _ = ρ (a : G) v := by rw [hfix]

theorem exists_smooth_dual_separating
    {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [AddCommGroup V] [Module ℂ V]
    (hcompactOpen : ∀ U ∈ nhds (1 : G),
      ∃ J : CompactOpenLevel G, (J.toOpenSubgroup : Set G) ⊆ U)
    (ρ : Representation ℂ G V) (hρ : SmoothRepresentation ρ)
    (hadmissible : Admissible ρ) (v : V) (hv : v ≠ 0) :
    ∃ ℓ : Module.Dual ℂ V, SmoothVector ρ.dual ℓ ∧ ℓ v ≠ 0 := by
  classical
  obtain ⟨U, hU⟩ := (smoothVector_iff_compactOpen_fixed hcompactOpen ρ v).mp (hρ v)
  let W := fixedSubmodule ρ U.toOpenSubgroup.toSubgroup
  have hvW : (⟨v, hU⟩ : W) ≠ 0 := by
    intro he
    exact hv (congrArg Subtype.val he)
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero ℂ hvW
  let Av : V →ₗ[ℂ] W := (compactOpenAverage ρ hρ U).codRestrict W (by
    intro x
    change compactOpenAverage ρ hρ U x ∈ fixedSubmodule ρ U.toOpenSubgroup.toSubgroup
    rw [← compactOpenAverage_range ρ hρ U]
    exact ⟨x, rfl⟩)
  let ℓ : Module.Dual ℂ V := f.comp Av
  refine ⟨ℓ, ?_, ?_⟩
  · refine ⟨U.toOpenSubgroup, ?_⟩
    intro u hu
    ext x
    change ℓ (ρ u⁻¹ x) = ℓ x
    change f (Av (ρ u⁻¹ x)) = f (Av x)
    have hu' : u⁻¹ ∈ U.toOpenSubgroup := U.toOpenSubgroup.inv_mem hu
    have h := average_action_invariant ρ hρ U ⟨u⁻¹, hu'⟩ x
    exact congrArg f (Subtype.ext h)
  · change f (Av v) ≠ 0
    have hAv : compactOpenAverage ρ hρ U v = v := compactOpenAverage_fixed ρ hρ U v hU
    have he : Av v = ⟨v, hU⟩ := Subtype.ext hAv
    rw [he]
    exact hf

theorem admissible_irreducible_endomorphism_scalar
    {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [AddCommGroup V] [Module ℂ V] [Nontrivial V]
    (hcompactOpen : ∀ U ∈ nhds (1 : G),
      ∃ J : CompactOpenLevel G, (J.toOpenSubgroup : Set G) ⊆ U)
    (ρ : Representation ℂ G V) [ρ.IsIrreducible]
    (hρ : SmoothRepresentation ρ) (hadmissible : Admissible ρ)
    (T : Representation.IntertwiningMap ρ ρ) :
    ∃ c : ℂ, T.toLinearMap = c • LinearMap.id := by
  classical
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨U, hU⟩ := (smoothVector_iff_compactOpen_fixed hcompactOpen ρ v).mp (hρ v)
  let W := fixedSubmodule ρ U.toOpenSubgroup.toSubgroup
  letI : Module.Finite ℂ W := hadmissible U
  have hvW : (⟨v, hU⟩ : W) ≠ 0 := by
    intro h
    exact hv (congrArg Subtype.val h)
  letI : Nontrivial W := ⟨⟨⟨v, hU⟩, 0, hvW⟩⟩
  let TW : Module.End ℂ W := fixedSpaceMap ρ ρ T U.toOpenSubgroup.toSubgroup
  obtain ⟨c, hc⟩ := TW.exists_eigenvalue
  obtain ⟨w, hw⟩ := hc.exists_hasEigenvector
  have hwV : (w : V) ≠ 0 := by
    intro h
    exact hw.2 (Subtype.ext h)
  have heq : T (w : V) = c • (w : V) := congrArg Subtype.val hw.apply_eq_smul
  let S : Representation.IntertwiningMap ρ ρ := T - c • Representation.IntertwiningMap.id ρ
  have hS : S (w : V) = 0 := by
    change T (w : V) - c • (w : V) = 0
    exact sub_eq_zero.mpr heq
  have hzero : S = 0 := by
    rcases Representation.IsIrreducible.injective_or_eq_zero S with hi | hz
    · exact False.elim (hwV (hi (hS.trans (map_zero S).symm)))
    · exact hz
  refine ⟨c, ?_⟩
  have hT := sub_eq_zero.mp hzero
  exact congrArg Representation.IntertwiningMap.toLinearMap hT

end DedekindZetaZeroFree

end
