-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0362
public import DZ436.P0321
public import DZ436.P0370
public import DZ436.P0352
public import DZ436.P0273
public import DZ436.P0336
public import DZ436.P0366
public import DZ436.P0365
public import DZ436.P0349

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.CuspRadialIntegrationAndShellVolumes
section







noncomputable section

open scoped Classical NumberField ENNReal

open MeasureTheory

namespace DedekindZetaZeroFree.KPMsFixedHaar

namespace RadialIntegrationSteps

instance quotientOpens {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] {s : Setoid α} : OpensMeasurableSpace (Quotient s) := by
  constructor
  apply MeasurableSpace.generateFrom_le
  intro E hE
  apply measurableSet_quotient.mpr
  exact (hE.preimage continuous_quotient_mk').measurableSet

end RadialIntegrationSteps

end DedekindZetaZeroFree.KPMsFixedHaar

end

section

noncomputable section
open scoped Classical NumberField ENNReal
open MeasureTheory
namespace DedekindZetaZeroFree.KPMsFixedHaar

namespace RadialIntegrationSteps

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {U : Level F ζ hζ} (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : SphericalTransport F ζ hζ) (D : GeometricDisintegration A R P)

theorem beta_probability_lintegral (f : Omega A → ℝ≥0∞) :
    D.beta Set.univ * (∫⁻ ω, f ω ∂probability A D.beta) = ∫⁻ ω, f ω ∂D.beta := by
  letI := D.finite_beta
  rw [probability, lintegral_smul_measure]
  exact ENNReal.mul_inv_cancel_left D.positive_beta (measure_ne_top _ _)

theorem probability_section_lintegral (f : CrossSection A → ℝ≥0∞) (hf : Measurable f) :
    D.beta Set.univ * (∫⁻ ω, ∫⁻ x, f x ∂D.unipotent ω ∂probability A D.beta) =
      ∑ j : CuspIndex A,
        (D.componentWeight j.1 / ENNReal.ofReal (2 * (KPCuspLogShape.dimension F : ℝ))) *
          ∫⁻ x, f ⟨j,x⟩ ∂(Geometry A j).sectionMeasure := by
  rw [beta_probability_lintegral]
  exact (D.section_disintegration f hf).symm

theorem endMap_embedding (j : CuspIndex A) (T : ℝ) (hT : A.threshold ≤ T) :
    Topology.IsEmbedding (KPFiniteCuspAtlas.endMap F
      (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative j.1))
      ((A.cuspAtlas j.1).cusp j.2) ((A.cuspAtlas j.1).representative j.2) T) := by
  let C := A.cuspAtlas j.1
  let G := C.geometry j.2
  let Γ := KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative j.1)
  let eT := KPFiniteCuspAtlas.endMap F Γ (C.cusp j.2) (C.representative j.2) T
  let e₀ := KPFiniteCuspAtlas.endMap F Γ (C.cusp j.2) (C.representative j.2) C.threshold
  let inc : Set.Ioi T → Set.Ioi C.threshold := fun t =>
    ⟨t.val, by
      change C.threshold < t.val
      rw [show C.threshold = A.threshold from A.common_threshold j.1]
      exact lt_of_le_of_lt hT t.property⟩
  have hinc : Topology.IsEmbedding inc := by
    apply Topology.IsEmbedding.of_comp (continuous_subtype_val.subtype_mk _) continuous_subtype_val
    exact Topology.IsEmbedding.subtypeVal
  have heq : eT ∘ G.highPresentation T =
      e₀ ∘ G.highPresentation C.threshold ∘ Prod.map id inc := by
    funext x
    rcases x with ⟨p,t⟩
    induction p using Quotient.inductionOn with
    | h p =>
      simp only [Function.comp_apply, Prod.map_apply, id_eq,
        G.highPresentation_formula]
      rfl
  have hcomp : Topology.IsEmbedding (eT ∘ G.highPresentation T) := by
    rw [heq]
    exact (C.end_embedding j.2).comp
      ((G.highPresentation C.threshold).isEmbedding.comp
        (Topology.IsEmbedding.id.prodMap hinc))
  have hfinal := hcomp.comp (G.highPresentation T).symm.isEmbedding
  have heq' : (eT ∘ G.highPresentation T) ∘ (G.highPresentation T).symm = eT := by
    funext x
    simp only [Function.comp_apply, Homeomorph.apply_symm_apply]
  rw [heq'] at hfinal
  exact hfinal

theorem end_volume_at_cutoff (j : CuspIndex A) (T : ℝ) (hT : A.threshold ≤ T) :
    Measure.map (KPFiniteCuspAtlas.endMap F
      (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative j.1))
      ((A.cuspAtlas j.1).cusp j.2) ((A.cuspAtlas j.1).representative j.2) T)
      (Measure.map ((Geometry A j).highPresentation T)
        ((Geometry A j).sectionMeasure.prod
          (Measure.comap (Subtype.val : Set.Ioi T → ℝ)
            (KPCuspCharts.radialMeasure (KPCuspLogShape.dimension F))))) =
    (KPFiniteCuspAtlas.quotientVolume F
      (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative j.1))
      (A.cuspAtlas j.1).fundamentalDomain).restrict
        (KPFiniteCuspAtlas.endSet F
          (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative j.1))
          ((A.cuspAtlas j.1).representative j.2) T) := by
  exact KPFiniteAdelicCuspEnds.embedded_cusp_end_volume F hF _ _ _
    ((A.cuspAtlas j.1).representative_formula j.2) T (Parabolic A j) (Geometry A j) _
    (fun _ => rfl) (endMap_embedding A j T hT) _
    (A.cuspAtlas j.1).measurable_fundamentalDomain (A.cuspAtlas j.1).isFundamentalDomain

theorem spherical_open_positive : (sphericalMeasure F ζ hζ R P U).IsOpenPosMeasure := by
  letI : BorelSpace (X F ζ hζ) := ⟨rfl⟩
  letI := (KPSmoothLocalQuotientCharts.quotient_full_support F ζ hζ R).1
  apply (P.continuous U).isOpenPosMeasure_map
  intro x
  induction x using Quotient.inductionOn with
  | h x =>
    rcases x with ⟨x,c⟩
    let e : {v : NumberField.InfinitePlace F // v.IsComplex} ≃ Fin (KPCuspLogShape.dimension F) :=
      Fintype.equivFin _
    let g : KPSmoothActualFlowData.GInfinity F := fun v =>
      if hv : v.IsComplex then
        Matrix.ProjGenLinGroup.mk (KPArithmeticAction.hyperbolicGLSection (x (e ⟨v,hv⟩)))
      else 1
    refine ⟨KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
      (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ g * c), ?_⟩
    rw [P.formula]
    congr 1
    apply Prod.ext
    swap
    · rfl
    funext i
    change KPArch.action (g (KPCusp.complexPlace F i)).out (0,0) = x i
    have hc : (KPCusp.complexPlace F i).IsComplex := (e.symm i).property
    simp only [g, dif_pos hc]
    have hi : e ⟨KPCusp.complexPlace F i, hc⟩ = i := by
      exact e.apply_symm_apply i
    rw [hi]
    have he : KPArch.action (Quotient.out (Matrix.ProjGenLinGroup.mk
        (KPArithmeticAction.hyperbolicGLSection (x i)))) (0,0) =
        KPArch.action (KPArithmeticAction.hyperbolicGLSection (x i)) (0,0) := by
      have heq : Matrix.ProjGenLinGroup.mk (Quotient.out (Matrix.ProjGenLinGroup.mk
          (KPArithmeticAction.hyperbolicGLSection (x i)))) =
          Matrix.ProjGenLinGroup.mk (KPArithmeticAction.hyperbolicGLSection (x i)) :=
        Quotient.out_eq _
      obtain ⟨u, hu⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp heq
      calc
        _ = KPArch.action ((Matrix.ProjGenLinGroup.mk
            (KPArithmeticAction.hyperbolicGLSection (x i))).out *
            Matrix.GeneralLinearGroup.scalar (Fin 2) u) (0,0) := by
          rw [(KPArch.action_laws _ _ _).2, KPArch.scalar_action]
        _ = _ := congrArg (fun k => KPArch.action k (0,0)) hu
    rw [he]
    exact KPArithmeticAction.hyperbolicGLSection_action (x i)

theorem end_coordinate_lintegral (j : CuspIndex A) (T : ℝ) (hT : A.threshold ≤ T)
    (φ : KPCuspSiegel.OrbitQuotient F
      (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative j.1)) → ℝ≥0∞)
    (hφ : Measurable φ) :
    (∫⁻ x in KPFiniteCuspAtlas.endSet F
      (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative j.1))
      ((A.cuspAtlas j.1).representative j.2) T, φ x ∂KPFiniteCuspAtlas.quotientVolume F
      (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative j.1))
      (A.cuspAtlas j.1).fundamentalDomain) =
    ∫⁻ p : KPCuspCharts.Coordinates F,
      φ (KPCuspSiegel.projection F
        (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative j.1))
        (((A.cuspAtlas j.1).representative j.2) • KPCuspCharts.toArch F p))
      ∂((((volume.prod (Geometry A j).shapeMeasure).prod
        (KPCuspCharts.radialMeasure (KPCuspLogShape.dimension F))).restrict
        {p : KPCuspCharts.Coordinates F | p.1 ∈ (Geometry A j).fundamentalDomain}).restrict
        {p : KPCuspCharts.Coordinates F | T < p.2}) := by
  rw [← end_volume_at_cutoff A j T hT]
  rw [KPFiniteAdelicCuspEnds.cusp_end_coordinate_volume F hF _ _ _ T
    (Parabolic A j) (Geometry A j) _ (fun _ => rfl)]
  apply lintegral_map hφ
  exact measurable_quotient_mk''.comp
    ((KPCuspCharts.projectiveHomeomorph F ((A.cuspAtlas j.1).representative j.2)).continuous.measurable.comp
      (KPCuspCharts.toArchHomeomorph F (Geometry A j).positive_dimension).continuous.measurable)

theorem end_section_lintegral (j : CuspIndex A) (T : ℝ) (hT : A.threshold ≤ T)
    (φ : KPCuspSiegel.OrbitQuotient F
      (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative j.1)) → ℝ≥0∞)
    (hφ : Measurable φ) :
    (∫⁻ x in KPFiniteCuspAtlas.endSet F
      (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative j.1))
      ((A.cuspAtlas j.1).representative j.2) T, φ x ∂KPFiniteCuspAtlas.quotientVolume F
      (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative j.1))
      (A.cuspAtlas j.1).fundamentalDomain) =
    ∫⁻ t : Set.Ioi T, ∫⁻ p,
      φ (KPFiniteCuspAtlas.endMap F
        (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative j.1))
        ((A.cuspAtlas j.1).cusp j.2) ((A.cuspAtlas j.1).representative j.2) T
        ((Geometry A j).highPresentation T (p,t))) ∂(Geometry A j).sectionMeasure
      ∂Measure.comap (Subtype.val : Set.Ioi T → ℝ)
        (KPCuspCharts.radialMeasure (KPCuspLogShape.dimension F)) := by
  let G := Geometry A j
  let σ := (A.cuspAtlas j.1).representative j.2
  let Γ := KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative j.1)
  let f : KPCuspCharts.Coordinates F → ℝ≥0∞ := fun p =>
    φ (KPCuspSiegel.projection F Γ (σ • KPCuspCharts.toArch F p))
  have hf : Measurable f := hφ.comp (measurable_quotient_mk''.comp
    ((KPCuspCharts.projectiveHomeomorph F σ).continuous.measurable.comp
      (KPCuspCharts.toArchHomeomorph F G.positive_dimension).continuous.measurable))
  let μ := (volume.prod G.shapeMeasure).restrict G.fundamentalDomain
  let ν := KPCuspCharts.radialMeasure (KPCuspLogShape.dimension F)
  letI := G.haar_shapeMeasure
  letI : SFinite μ := inferInstance
  letI : SFinite ν := by unfold ν KPCuspCharts.radialMeasure; infer_instance
  rw [end_coordinate_lintegral A j T hT φ hφ]
  change (∫⁻ p, f p ∂((((volume.prod G.shapeMeasure).prod ν).restrict
    {p | p.1 ∈ G.fundamentalDomain}).restrict {p | T < p.2})) = _
  have heq : (((volume.prod G.shapeMeasure).prod ν).restrict
      {p : KPCuspCharts.Coordinates F | p.1 ∈ G.fundamentalDomain}).restrict
      {p | T < p.2} = μ.prod (ν.restrict (Set.Ioi T)) := by
    rw [Measure.restrict_restrict (measurableSet_lt measurable_const measurable_snd),
      Measure.prod_restrict]
    congr 1
    ext p
    simp [μ, Set.mem_prod, and_comm]
  rw [heq, lintegral_prod_symm' _ hf]
  rw [← lintegral_subtype_comap measurableSet_Ioi]
  apply lintegral_congr
  intro t
  rw [G.sectionMeasure_formula]
  rw [lintegral_map]
  · apply lintegral_congr
    intro p
    rw [(Geometry A j).highPresentation_formula]
    rfl
  · apply measurable_from_quotient.mpr
    convert hf.comp (measurable_id.prodMk (measurable_const (a := t.val))) using 1
    funext p
    simp only [Function.comp_apply]
    rw [(Geometry A j).highPresentation_formula]
    rfl
  · exact measurable_quotient_mk''

theorem shape_shift_fundamental_lintegral (j : CuspIndex A) (b : KPCuspCharts.Shape F)
    (f : KPCuspCharts.Cross F → ℝ≥0∞)
    (hinv : ∀ g p, f ((Geometry A j).crossAction g p) = f p) :
    (∫⁻ p in (Geometry A j).fundamentalDomain, f (p.1,p.2+b)
      ∂volume.prod (Geometry A j).shapeMeasure) =
    ∫⁻ p in (Geometry A j).fundamentalDomain, f p
      ∂volume.prod (Geometry A j).shapeMeasure := by
  let G := Geometry A j
  let S := KPCuspArithmetic.conjugatedStabilizer F
    (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative j.1))
    ((A.cuspAtlas j.1).cusp j.2) ((A.cuspAtlas j.1).representative j.2)
  letI := KPCuspCharts.homeomorphAction G.crossAction
  letI : MeasurableConstSMul S (KPCuspCharts.Cross F) :=
    ⟨fun g => (G.crossAction g).continuous.measurable⟩
  letI : SMulInvariantMeasure S (KPCuspCharts.Cross F) (volume.prod G.shapeMeasure) := by
    constructor
    intro g E hE
    have hh := congrArg (fun μ : Measure (KPCuspCharts.Cross F) => μ E) (G.measure_invariant g)
    rw [Measure.map_apply (G.crossAction g).continuous.measurable hE] at hh
    exact hh
  letI : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  letI : Countable (Matrix (Fin 2) (Fin 2) F) := inferInstanceAs (Countable (Fin 2 → Fin 2 → F))
  letI : Countable (Matrix.GeneralLinearGroup (Fin 2) F) := Units.val_injective.countable
  letI : Countable (KPCuspArithmetic.PGL2 F) :=
    Matrix.ProjGenLinGroup.mk_surjective.countable
  let e := (Homeomorph.refl (KPCuspCharts.Horizontal F)).prodCongr (Homeomorph.addRight b)
  letI := G.haar_shapeMeasure
  have hp : MeasurePreserving e (volume.prod G.shapeMeasure) (volume.prod G.shapeMeasure) :=
    (MeasurePreserving.id volume).prod (measurePreserving_add_right G.shapeMeasure b)
  have hm : MeasurePreserving e.symm (volume.prod G.shapeMeasure) (volume.prod G.shapeMeasure) :=
    (MeasurePreserving.id volume).prod (measurePreserving_add_right G.shapeMeasure (-b))
  have hc : ∀ g : S, Function.Semiconj e (g • ·) (g • ·) := by
    intro g p
    obtain ⟨M,hM,hupper⟩ := (Parabolic A j).upper g g.property
    change e (G.crossAction g p) = G.crossAction g (e p)
    rw [G.crossAction_formula g M hM hupper, G.crossAction_formula g M hM hupper]
    apply Prod.ext
    · rfl
    · change (p.2 + _)+ b = (p.2+b)+ _
      abel
  have hd := G.isFundamentalDomain.image_of_equiv e.toEquiv hm.quasiMeasurePreserving
    (Equiv.refl S) hc
  calc
    _ = ∫⁻ p in e '' G.fundamentalDomain, f p ∂volume.prod G.shapeMeasure :=
      hp.setLIntegral_comp_emb e.measurableEmbedding f G.fundamentalDomain
    _ = _ := hd.setLIntegral_eq G.isFundamentalDomain f hinv

theorem radial_log_substitution (d : ℕ) (hd : 0 < d) (Y : ℝ) (hY : 0 < Y)
    (f : ℝ → ℝ≥0∞) :
    (∫⁻ r in Set.Ioi Y, f r ∂radialMeasure) =
    ENNReal.ofReal (2*(d:ℝ)) * ∫⁻ t in Set.Ioi (Real.log Y/(2*(d:ℝ))),
      f (Real.exp (2*(d:ℝ)*t)) ∂KPCuspCharts.radialMeasure d := by
  let c : ℝ := 2 * d
  have hc : 0 < c := mul_pos (by norm_num) (by exact_mod_cast hd)
  have hi : Set.InjOn (fun t : ℝ => Real.exp (c*t)) (Set.Ioi (Real.log Y/c)) := by
    intro x hx y hy he
    exact mul_left_cancel₀ hc.ne' (Real.exp_injective he)
  have himage : (fun t : ℝ => Real.exp (c*t)) '' Set.Ioi (Real.log Y/c) = Set.Ioi Y := by
    ext r
    constructor
    · rintro ⟨t, ht, rfl⟩
      have hh : Real.log Y < c*t := by simpa only [mul_comm] using (div_lt_iff₀ hc).mp ht
      simpa only [Real.exp_log hY, Set.mem_Ioi] using Real.exp_lt_exp.mpr hh
    · intro hr
      refine ⟨Real.log r/c, ?_, ?_⟩
      · exact (div_lt_div_iff_of_pos_right hc).mpr (Real.log_lt_log hY hr)
      · change Real.exp (c * (Real.log r/c)) = r
        rw [mul_div_cancel₀ _ hc.ne', Real.exp_log (lt_trans hY hr)]
  have hder : ∀ t ∈ Set.Ioi (Real.log Y/c),
      HasDerivWithinAt (fun t : ℝ => Real.exp (c*t)) (c*Real.exp (c*t))
        (Set.Ioi (Real.log Y/c)) t := by
    intro t ht
    simpa only [Function.comp_def, mul_one, one_mul, mul_comm] using ((Real.hasDerivAt_exp (c*t)).comp t
      ((hasDerivAt_id t).const_mul c)).hasDerivWithinAt
  have hj := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hder hi
    (fun r => ENNReal.ofReal (r^2)⁻¹ * f r)
  rw [himage] at hj
  have hfinite : ∀ᵐ x ∂volume.restrict (Set.Ioi Y), ENNReal.ofReal (x^2)⁻¹ < ∞ :=
    Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top
  have hm : Measurable (fun x : ℝ => ENNReal.ofReal (x^2)⁻¹) :=
    (measurable_id.pow_const 2).inv.ennreal_ofReal
  rw [radialMeasure, setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable
    volume hm f (s := Set.Ioi Y) measurableSet_Ioi hfinite]
  change (∫⁻ r in Set.Ioi Y, ENNReal.ofReal (r^2)⁻¹ * f r) = _
  rw [hj]
  have hfinite' : ∀ᵐ x ∂volume.restrict (Set.Ioi (Real.log Y/c)),
      ENNReal.ofReal (Real.exp (-2*(d:ℝ)*x)) < ∞ :=
    Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top
  have hm' : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (-2*(d:ℝ)*x))) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.ennreal_ofReal
  rw [KPCuspCharts.radialMeasure, setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable
    volume hm' _ (s := Set.Ioi (Real.log Y/(2*(d:ℝ)))) measurableSet_Ioi hfinite']
  simp only [Pi.mul_apply, show (-2*(d:ℝ)) = -c by dsimp [c]; ring]
  change _ = ENNReal.ofReal c * ∫⁻ t in Set.Ioi (Real.log Y/c),
    ENNReal.ofReal (Real.exp (-c*t)) * f (Real.exp (c*t))
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro t
  rw [abs_of_pos (mul_pos hc (Real.exp_pos _)), ← mul_assoc,
    ← ENNReal.ofReal_mul (le_of_lt (mul_pos hc (Real.exp_pos _)))]
  have he : c * Real.exp (c*t) * ((Real.exp (c*t))^2)⁻¹ = c * Real.exp (-c*t) := by
    rw [neg_mul, Real.exp_neg]
    field_simp
  rw [he, ENNReal.ofReal_mul hc.le, mul_assoc]

theorem quotient_cross_action (j : CuspIndex A) (g) (p : KPCuspCharts.Cross F) :
    (Quotient.mk _ ((Geometry A j).crossAction g p) : KPCuspCharts.CrossQuotient F
      (KPCuspArithmetic.conjugatedStabilizer F
        (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative j.1))
        ((A.cuspAtlas j.1).cusp j.2) ((A.cuspAtlas j.1).representative j.2))) =
      Quotient.mk _ p := by
  apply Quotient.sound
  change MulAction.orbitRel _ _ (KPCuspCharts.toArch F (_,0)) (KPCuspCharts.toArch F (p,0))
  apply MulAction.orbitRel_apply.mpr
  apply MulAction.mem_orbit_iff.mpr
  refine ⟨g, ?_⟩
  obtain ⟨M,hM,hupper⟩ := (Parabolic A j).upper g g.property
  rw [(Geometry A j).crossAction_formula g M hM hupper]
  exact (Geometry A j).actual_action g M hM hupper (p,0)

theorem shape_shift_section_lintegral (j : CuspIndex A) (b : KPCuspCharts.Shape F)
    (f : KPCuspCharts.CrossQuotient F
      (KPCuspArithmetic.conjugatedStabilizer F
        (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative j.1))
        ((A.cuspAtlas j.1).cusp j.2) ((A.cuspAtlas j.1).representative j.2)) → ℝ≥0∞)
    (hf : Measurable f) :
    (∫⁻ p in (Geometry A j).fundamentalDomain,
      f (Quotient.mk _ (p.1,p.2+b)) ∂volume.prod (Geometry A j).shapeMeasure) =
    ∫⁻ p, f p ∂(Geometry A j).sectionMeasure := by
  rw [(Geometry A j).sectionMeasure_formula, lintegral_map hf measurable_quotient_mk'']
  exact shape_shift_fundamental_lintegral A j b (fun p => f (Quotient.mk _ p))
    (fun g p => by rw [quotient_cross_action A j g p])

 abbrev component (i : Fin A.componentCount) :=
  KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative i)
 abbrev ends (j : CuspIndex A) (T : ℝ) := KPFiniteCuspAtlas.endSet F
  (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative j.1))
  ((A.cuspAtlas j.1).representative j.2) T
 theorem component_continuous (i : Fin A.componentCount) : Continuous (component A i) := by
  have he : component A i = A.components ∘ Sigma.mk i := by
    funext x
    exact (A.components_formula i x).symm
  rw [he]
  exact A.components.continuous.comp continuous_sigmaMk
private theorem component_open (i : Fin A.componentCount) : IsOpenMap (component A i) := by
  have he : component A i = A.components ∘ Sigma.mk i := by
    funext x
    exact (A.components_formula i x).symm
  rw [he]
  exact A.components.isOpenMap.comp isOpenMap_sigmaMk
private theorem component_injective (i : Fin A.componentCount) : Function.Injective (component A i) := by
  intro x y h
  have h' : A.components ⟨i,x⟩ = A.components ⟨i,y⟩ := by
    simpa only [A.components_formula] using h
  exact eq_of_heq (Sigma.mk.inj_iff.mp (A.components.injective h')).2
private theorem ends_subset (j : CuspIndex A) {T₀ T : ℝ} (hT : T₀ ≤ T) :
    ends A j T ⊆ ends A j T₀ := by
  apply Set.image_mono
  apply Set.image_mono
  intro z hz
  exact lt_of_le_of_lt hT hz
 theorem end_preimage (j : CuspIndex A) (T : ℝ) :
    component A j.1 ⁻¹' (component A j.1 '' ends A j T) = ends A j T :=
  Set.preimage_image_eq _ (component_injective A j.1)
 theorem end_measurable (j : CuspIndex A) (T : ℝ) :
    MeasurableSet (component A j.1 '' ends A j T) := by
  exact ((component_open A j.1) _
    (KPFiniteAdelicCuspEnds.component_open_end F _ _ T)).measurableSet
private theorem end_disjoint (T : ℝ) (hT : A.threshold ≤ T) :
    Pairwise (fun j k : CuspIndex A => Disjoint
      (component A j.1 '' ends A j T) (component A k.1 '' ends A k T)) := by
  intro j k hjk
  apply Set.disjoint_left.mpr
  rintro z ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  have he' : A.components ⟨k.1,y⟩ = A.components ⟨j.1,x⟩ := by
    simpa only [A.components_formula] using he
  have hij : k.1 = j.1 := (Sigma.mk.inj_iff.mp (A.components.injective he')).1
  rcases j with ⟨i,a⟩
  rcases k with ⟨l,b⟩
  dsimp at hij
  subst l
  have hxy : y = x := component_injective A i he
  subst y
  have hab : a ≠ b := by intro h; subst b; exact hjk rfl
  have hd := (A.cuspAtlas i).disjoint_ends hab
  apply Set.disjoint_left.mp hd
  · apply ends_subset A ⟨i,a⟩ (T₀ := (A.cuspAtlas i).threshold) (T := T)
      (by rw [A.common_threshold]; exact hT) hx
  · apply ends_subset A ⟨i,b⟩ (T₀ := (A.cuspAtlas i).threshold) (T := T)
      (by rw [A.common_threshold]; exact hT) hy

theorem cusp_component_lintegral (Y : ℝ) (hY : AdmissibleCutoff A Y)
    (φ : Spherical F ζ hζ U → ℝ≥0∞) (hφ : Measurable φ) :
    (∫⁻ x in cuspEnds A Y, φ x ∂sphericalMeasure F ζ hζ R P U) =
    ∑ j : CuspIndex A, D.componentWeight j.1 *
      ∫⁻ x in KPFiniteCuspAtlas.endSet F
        (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative j.1))
        ((A.cuspAtlas j.1).representative j.2) (logHeight (F := F) Y),
        φ (KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative j.1) x)
        ∂KPFiniteCuspAtlas.quotientVolume F
          (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative j.1))
          (A.cuspAtlas j.1).fundamentalDomain := by
  rw [cuspEnds, lintegral_iUnion (end_measurable A · _) (end_disjoint A _ hY.2), tsum_fintype]
  apply Finset.sum_congr rfl
  intro j hj
  let E := component A j.1 '' ends A j (logHeight (F := F) Y)
  have hE : MeasurableSet E := end_measurable A j _
  have hsub : E ⊆ Set.range (component A j.1) := Set.image_subset_range _ _
  have heq : ((sphericalMeasure F ζ hζ R P U).restrict (Set.range (component A j.1))).restrict E =
      (sphericalMeasure F ζ hζ R P U).restrict E := by
    rw [Measure.restrict_restrict hE, Set.inter_eq_left.mpr hsub]
  change (∫⁻ x, φ x ∂(sphericalMeasure F ζ hζ R P U).restrict E) = _
  rw [← heq, D.component_measure]
  rw [Measure.restrict_smul]
  rw [Measure.restrict_map (component_continuous A j.1).measurable hE]
  rw [lintegral_smul_measure, lintegral_map hφ (component_continuous A j.1).measurable]
  rw [end_preimage A j]
  rfl

theorem pinned_section (j : CuspIndex A) (Y : ℝ) (hY : AdmissibleCutoff A Y)
    (r : Set.Ioi Y) (t : Set.Ioi (logHeight (F := F) Y))
    (ht : logHeight (F := F) r.val = t.val)
    (φ : Spherical F ζ hζ U → ℝ≥0∞) (hφ : Measurable φ) :
    (∫⁻ p, φ (D.chart Y hY (⟨j,p⟩,r)) ∂(Geometry A j).sectionMeasure) =
    ∫⁻ p, φ (KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative j.1)
      (KPFiniteCuspAtlas.endMap F
        (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative j.1))
        ((A.cuspAtlas j.1).cusp j.2) ((A.cuspAtlas j.1).representative j.2)
        (logHeight (F := F) Y) ((Geometry A j).highPresentation _ (p,t))))
      ∂(Geometry A j).sectionMeasure := by
  let G := Geometry A j
  let σ := (A.cuspAtlas j.1).representative j.2
  let Γ := KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative j.1)
  let b := sectionShape F hF D.radial.slot ⟨r.val, lt_trans hY.1 r.property⟩
  let f := fun p => φ (KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative j.1)
    (KPFiniteCuspAtlas.endMap F Γ ((A.cuspAtlas j.1).cusp j.2) σ
      (logHeight (F := F) Y) (G.highPresentation _ (p,t))))
  have hf : Measurable f := by
    apply measurable_from_quotient.mpr
    have hm : Measurable (fun p : KPCuspCharts.Cross F => φ
        (KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative j.1)
          (KPCuspSiegel.projection F Γ (σ • KPCuspCharts.toArch F (p,t.val))))) :=
      hφ.comp ((component_continuous A j.1).measurable.comp (measurable_quotient_mk''.comp
        ((KPCuspCharts.projectiveHomeomorph F σ).continuous.measurable.comp
          ((KPCuspCharts.toArchHomeomorph F G.positive_dimension).continuous.measurable.comp
            (measurable_id.prodMk measurable_const)))))
    convert hm using 1
    funext p
    dsimp [Function.comp_def, f]
    rw [G.highPresentation_formula]
    rfl
  have hleft : Measurable (fun p => φ (D.chart Y hY (⟨j,p⟩,r))) :=
    hφ.comp ((D.measurable_chart Y hY).comp
      ((continuous_sigmaMk.measurable).prodMk measurable_const))
  conv_lhs => rw [G.sectionMeasure_formula, lintegral_map hleft measurable_quotient_mk'']
  have heq : (fun p : KPCuspCharts.Cross F => φ (D.chart Y hY (⟨j,Quotient.mk _ p⟩,r))) =
      fun p => f (Quotient.mk _ (p.1,p.2+b)) := by
    funext p
    rw [D.chart_formula]
    dsimp [f]
    rw [G.highPresentation_formula]
    dsimp [KPFiniteCuspAtlas.endMap]
    rw [ht]
    rfl
  rw [heq]
  exact shape_shift_section_lintegral A j b f hf

def expRadius (d : ℕ) (hd : 0 < d) (Y : ℝ) (hY : 0 < Y)
    (t : Set.Ioi (Real.log Y/(2*(d:ℝ)))) : Set.Ioi Y :=
  ⟨Real.exp (2*(d:ℝ)*t.val), by
    have hc : 0 < 2*(d:ℝ) := mul_pos (by norm_num) (by exact_mod_cast hd)
    have hh : Real.log Y < 2*(d:ℝ)*t.val := by
      simpa only [mul_comm] using (div_lt_iff₀ hc).mp t.property
    simpa only [Real.exp_log hY, Set.mem_Ioi] using Real.exp_lt_exp.mpr hh⟩
theorem radial_subtype_substitution (d : ℕ) (hd : 0 < d) (Y : ℝ) (hY : 0 < Y)
    (g : Set.Ioi Y → ℝ≥0∞) :
    (∫⁻ r, g r ∂Measure.comap (Subtype.val : Set.Ioi Y → ℝ) radialMeasure) =
    ENNReal.ofReal (2*(d:ℝ)) * ∫⁻ t, g (expRadius d hd Y hY t)
      ∂Measure.comap (Subtype.val : Set.Ioi (Real.log Y/(2*(d:ℝ))) → ℝ)
        (KPCuspCharts.radialMeasure d) := by
  let f : ℝ → ℝ≥0∞ := Function.extend (Subtype.val : Set.Ioi Y → ℝ) g (fun _ => 0)
  have hfg : ∀ r : Set.Ioi Y, f r.val = g r :=
    Subtype.val_injective.extend_apply g _
  calc
    _ = ∫⁻ r : Set.Ioi Y, f r.val ∂Measure.comap Subtype.val radialMeasure :=
      lintegral_congr (fun r => (hfg r).symm)
    _ = ∫⁻ r in Set.Ioi Y, f r ∂radialMeasure := lintegral_subtype_comap measurableSet_Ioi _
    _ = _ := by
      rw [radial_log_substitution d hd Y hY f, ← lintegral_subtype_comap measurableSet_Ioi]
      congr 1
      apply lintegral_congr
      intro t
      exact hfg (expRadius d hd Y hY t)

theorem pinned_end (j : CuspIndex A) (Y : ℝ) (hY : AdmissibleCutoff A Y)
    (φ : Spherical F ζ hζ U → ℝ≥0∞) (hφ : Measurable φ) :
    (∫⁻ x in KPFiniteCuspAtlas.endSet F
      (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative j.1))
      ((A.cuspAtlas j.1).representative j.2) (logHeight (F := F) Y),
      φ (KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative j.1) x)
      ∂KPFiniteCuspAtlas.quotientVolume F
        (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative j.1))
        (A.cuspAtlas j.1).fundamentalDomain) =
    (ENNReal.ofReal (2*(KPCuspLogShape.dimension F:ℝ)))⁻¹ *
      ∫⁻ r, ∫⁻ p, φ (D.chart Y hY (⟨j,p⟩,r)) ∂(Geometry A j).sectionMeasure
        ∂Measure.comap (Subtype.val : Set.Ioi Y → ℝ) radialMeasure := by
  let d := KPCuspLogShape.dimension F
  have hd := (Geometry A j).positive_dimension
  have hlog : ∀ t : Set.Ioi (logHeight (F := F) Y),
      logHeight (F := F) (expRadius d hd Y hY.1 t).val = t.val := by
    intro t
    dsimp [expRadius, logHeight, d]
    rw [Real.log_exp, mul_div_cancel_left₀]
    exact mul_ne_zero (by norm_num) (by exact_mod_cast hd.ne')
  have hh := end_section_lintegral A j _ hY.2 _ (hφ.comp (component_continuous A j.1).measurable)
  simp only [Function.comp_apply] at hh
  rw [hh]
  rw [radial_subtype_substitution d hd Y hY.1]
  rw [ENNReal.inv_mul_cancel_left (ENNReal.ofReal_ne_zero_iff.mpr
    (mul_pos (by norm_num) (by exact_mod_cast hd))) ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro t
  exact (pinned_section A R P D j Y hY (expRadius d hd Y hY.1 t) t (hlog t) φ hφ).symm

theorem cusp_integration (Y : ℝ) (hY : AdmissibleCutoff A Y)
    (φ : Spherical F ζ hζ U → ℝ≥0∞) (hφ : Measurable φ) :
    (∫⁻ x in cuspEnds A Y, φ x ∂sphericalMeasure F ζ hζ R P U) =
    D.beta Set.univ * ∫⁻ r : Set.Ioi Y, ∫⁻ ω, ∫⁻ x,
      φ (D.chart Y hY (x,r)) ∂D.unipotent ω ∂probability A D.beta
      ∂Measure.comap (Subtype.val : Set.Ioi Y → ℝ) radialMeasure := by
  let g : CuspIndex A → Set.Ioi Y → ℝ≥0∞ := fun j r =>
    ∫⁻ p, φ (D.chart Y hY (⟨j,p⟩,r)) ∂(Geometry A j).sectionMeasure
  have hg : ∀ j, Measurable (g j) := by
    intro j
    letI := (Geometry A j).finite_sectionMeasure
    apply Measurable.lintegral_prod_left
    exact hφ.comp ((D.measurable_chart Y hY).comp
      ((continuous_sigmaMk.measurable.comp measurable_fst).prodMk measurable_snd))
  rw [cusp_component_lintegral A R P D Y hY φ hφ]
  simp_rw [pinned_end A R P D _ Y hY φ hφ, ← mul_assoc, ← div_eq_mul_inv]
  letI := D.finite_beta
  rw [← lintegral_const_mul' _ _ (measure_ne_top D.beta Set.univ)]
  have heq : ∀ r : Set.Ioi Y,
      D.beta Set.univ * (∫⁻ ω, ∫⁻ x, φ (D.chart Y hY (x,r))
        ∂D.unipotent ω ∂probability A D.beta) =
      ∑ j : CuspIndex A, (D.componentWeight j.1 / ENNReal.ofReal (2*(KPCuspLogShape.dimension F:ℝ))) * g j r := by
    intro r
    exact probability_section_lintegral A R P D _
      (hφ.comp ((D.measurable_chart Y hY).comp (measurable_id.prodMk measurable_const)))
  simp_rw [heq]
  rw [lintegral_finsetSum]
  · apply Finset.sum_congr rfl
    intro j hj
    exact (lintegral_const_mul _ (hg j)).symm
  · intro j hj
    exact measurable_const.mul (hg j)

theorem radial_shell (Y : ℝ) (hY : 0 < Y) :
    radialMeasure (Set.Ioc Y (2*Y)) = ENNReal.ofReal (2*Y)⁻¹ := by
  have hab : Y ≤ 2*Y := by linarith
  have hc : ContinuousOn (fun r : ℝ => (r^2)⁻¹) (Set.Icc Y (2*Y)) :=
    (continuous_id.pow 2).continuousOn.inv₀ (fun x hx => pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le hY hx.1)))
  have hi : IntegrableOn (fun r : ℝ => (r^2)⁻¹) (Set.Ioc Y (2*Y)) :=
    hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  rw [radialMeasure, withDensity_apply _ measurableSet_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall (fun r => inv_nonneg.mpr (sq_nonneg r)))]
  rw [← intervalIntegral.integral_of_le hab]
  have heq : (fun r : ℝ => (r^2)⁻¹) = fun r => r ^ (-2 : ℝ) := by
    funext r
    rw [Real.rpow_neg_ofNat]
    simp
  rw [heq, integral_rpow (Or.inr ⟨by norm_num, ?_⟩)]
  · norm_num
    rw [Real.rpow_neg_one, Real.rpow_neg_one]
    congr 1
    field_simp
    ring
  · rw [Set.uIcc_of_le hab]
    intro h
    exact (not_le_of_gt hY) h.1

theorem shell_eval (Y : ℝ) (hY : AdmissibleCutoff A Y)
    (hrad : radialMeasure (Set.Ioc Y (2*Y)) = ENNReal.ofReal (2*Y)⁻¹) :
    D.beta Set.univ = ENNReal.ofReal (2*Y) *
      sphericalMeasure F ζ hζ R P U
        (cuspEnds A Y ∩ {x : Spherical F ζ hζ U | Y < D.modulus x ∧ D.modulus x ≤ 2*Y}) := by
  let E := {x : Spherical F ζ hζ U | Y < D.modulus x ∧ D.modulus x ≤ 2*Y}
  have hE : MeasurableSet E :=
    (measurableSet_lt measurable_const D.measurable_modulus).inter
      (measurableSet_le D.measurable_modulus measurable_const)
  have hi := cusp_integration A R P D Y hY (E.indicator (fun _ => 1))
    (measurable_const.indicator hE)
  have hi' : sphericalMeasure F ζ hζ R P U (cuspEnds A Y ∩ E) =
      D.beta Set.univ * radialMeasure (Set.Ioc Y (2*Y)) := by
    rw [lintegral_indicator hE, lintegral_const, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter, Measure.restrict_apply hE, Set.inter_comm] at hi
    simp only [one_mul] at hi
    have heq : ∀ r : Set.Ioi Y, ∀ x : CrossSection A,
        E.indicator (fun _ => (1 : ℝ≥0∞)) (D.chart Y hY (x,r)) =
        (Set.Iic (2*Y)).indicator (fun _ => (1 : ℝ≥0∞)) r.val := by
      intro r x
      simp only [E, Set.indicator_apply, Set.mem_setOf_eq, D.chart_modulus, Set.mem_Iic]
      have hr : Y < r.val := r.property
      simp only [hr, true_and]
    simp_rw [heq] at hi
    letI := D.probability_mass
    have hkernel : ∀ r : Set.Ioi Y, ∀ ω : Omega A,
        (∫⁻ x, (Set.Iic (2*Y)).indicator (fun _ => (1 : ℝ≥0∞)) r.val ∂D.unipotent ω) =
        (Set.Iic (2*Y)).indicator (fun _ => (1 : ℝ≥0∞)) r.val := by
      intro r ω
      letI := D.probability_unipotent ω
      simp
    simp_rw [hkernel] at hi
    simp only [lintegral_const, measure_univ, mul_one] at hi
    rw [lintegral_subtype_comap measurableSet_Ioi, lintegral_indicator measurableSet_Iic,
      lintegral_const, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter, Measure.restrict_apply measurableSet_Iic] at hi
    have hs : Set.Iic (2*Y) ∩ Set.Ioi Y = Set.Ioc Y (2*Y) := by ext r; simp [and_comm]
    rw [hs, one_mul] at hi
    exact hi
  rw [hi', hrad]
  have hpos : 0 < 2*Y := mul_pos (by norm_num) hY.1
  have hmul := ENNReal.mul_inv_cancel_left (ENNReal.ofReal_ne_zero_iff.mpr hpos)
    ENNReal.ofReal_ne_top (b := D.beta Set.univ)
  calc
    _ = ENNReal.ofReal (2*Y) * ((ENNReal.ofReal (2*Y))⁻¹ * D.beta Set.univ) := hmul.symm
    _ = _ := by rw [ENNReal.ofReal_inv_of_pos hpos, mul_comm (D.beta Set.univ)]

end RadialIntegrationSteps

theorem fixed_haar_radial_integration
    {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {U : Level F ζ hζ} (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : SphericalTransport F ζ hζ) (D : GeometricDisintegration A R P) :
    RadialIntegration A R P D := by
  refine ⟨RadialIntegrationSteps.cusp_integration A R P D, ?_,
    RadialIntegrationSteps.spherical_open_positive R P⟩
  intro Y hY
  exact RadialIntegrationSteps.shell_eval A R P D Y hY
    (RadialIntegrationSteps.radial_shell Y hY.1)

end DedekindZetaZeroFree.KPMsFixedHaar

end
end

end

-- Begin source: DedekindZetaZeroFree.MeasureTheory.Coarea.VariableOffsetRadialProducts
section






noncomputable section
set_option maxHeartbeats 1000000
open scoped Classical ENNReal NNReal
open MeasureTheory
namespace DedekindZetaZeroFree.KPMsOffsetRadialCoarea

theorem offset_radial_lintegral (d : ℕ) (hd : 0 < d) (c : ℝ) (hc : 0 < c)
    (Y : ℝ) (hY : 0 < Y) (f : ℝ → ℝ≥0∞) :
    (∫⁻ t in Set.Ioi (Real.log (Y / c) / (2 * (d : ℝ))),
      f (c * Real.exp (2 * (d : ℝ) * t)) ∂KPCuspCharts.radialMeasure d) =
    ENNReal.ofReal (c / (2 * (d : ℝ))) *
      ∫⁻ r in Set.Ioi Y, f r ∂KPMsFixedHaar.radialMeasure := by
  let q : ℝ := 2 * d
  have hq : 0 < q := mul_pos (by norm_num) (by exact_mod_cast hd)
  let T := Set.Ioi (Real.log (Y / c) / q)
  have hi : Set.InjOn (fun t : ℝ => c * Real.exp (q*t)) T := by
    intro x hx y hy he
    exact mul_left_cancel₀ hq.ne' (Real.exp_injective (mul_left_cancel₀ hc.ne' he))
  have himage : (fun t : ℝ => c * Real.exp (q*t)) '' T = Set.Ioi Y := by
    ext r
    constructor
    · rintro ⟨t, ht, rfl⟩
      have hh : Real.log (Y/c) < q*t := by
        simpa only [mul_comm] using (div_lt_iff₀ hq).mp ht
      have he := Real.exp_lt_exp.mpr hh
      rw [Real.exp_log (div_pos hY hc)] at he
      simpa only [Set.mem_Ioi, mul_comm] using (div_lt_iff₀ hc).mp he
    · intro hr
      refine ⟨Real.log (r/c)/q, ?_, ?_⟩
      · exact (div_lt_div_iff_of_pos_right hq).mpr
          (Real.log_lt_log (div_pos hY hc) ((div_lt_div_iff_of_pos_right hc).mpr hr))
      · change c * Real.exp (q * (Real.log (r/c)/q)) = r
        rw [mul_div_cancel₀ _ hq.ne', Real.exp_log (div_pos (lt_trans hY hr) hc)]
        exact mul_div_cancel₀ r hc.ne'
  have hder : ∀ t ∈ T, HasDerivWithinAt (fun t : ℝ => c * Real.exp (q*t))
      (q * (c * Real.exp (q*t))) T t := by
    intro t ht
    convert (((Real.hasDerivAt_exp (q*t)).comp t
      ((hasDerivAt_id t).const_mul q)).const_mul c).hasDerivWithinAt using 1 <;> first | rfl | ring
  have hj := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hder hi
    (fun r => ENNReal.ofReal (r^2)⁻¹ * f r)
  rw [himage] at hj
  have hm : Measurable (fun x : ℝ => ENNReal.ofReal (x^2)⁻¹) :=
    (measurable_id.pow_const 2).inv.ennreal_ofReal
  have hm' : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (-2*(d:ℝ)*x))) := by
    fun_prop
  have hfinite : ∀ᵐ x ∂volume.restrict (Set.Ioi Y), ENNReal.ofReal (x^2)⁻¹ < ∞ :=
    Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top
  have hfinite' : ∀ᵐ x ∂volume.restrict T,
      ENNReal.ofReal (Real.exp (-2*(d:ℝ)*x)) < ∞ :=
    Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top
  have heq : (∫⁻ r in Set.Ioi Y, f r ∂KPMsFixedHaar.radialMeasure) =
      ENNReal.ofReal (q/c) * ∫⁻ t in T, f (c * Real.exp (q*t))
        ∂KPCuspCharts.radialMeasure d := by
    rw [KPMsFixedHaar.radialMeasure,
      setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable volume hm f
        measurableSet_Ioi hfinite]
    simp only [Pi.mul_apply]
    rw [hj]
    rw [KPCuspCharts.radialMeasure,
      setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable volume hm' _
        measurableSet_Ioi hfinite']
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr
    intro t
    rw [abs_of_pos (mul_pos hq (mul_pos hc (Real.exp_pos _))), ← mul_assoc,
      ← ENNReal.ofReal_mul (le_of_lt (mul_pos hq (mul_pos hc (Real.exp_pos _))))]
    have hs : q * (c * Real.exp (q*t)) * ((c * Real.exp (q*t))^2)⁻¹ =
        (q/c) * Real.exp (-2*(d:ℝ)*t) := by
      rw [show -2*(d:ℝ) = -q by dsimp [q]; ring]
      rw [neg_mul, Real.exp_neg]
      field_simp
    rw [hs, ENNReal.ofReal_mul (div_pos hq hc).le, mul_assoc]
    rfl
  change _ = ENNReal.ofReal (c/q) * _
  rw [heq, ← mul_assoc, ← ENNReal.ofReal_mul (div_pos hc hq).le]
  have hcancel : c/q * (q/c) = 1 := by field_simp
  rw [hcancel, ENNReal.ofReal_one, one_mul]

end DedekindZetaZeroFree.KPMsOffsetRadialCoarea

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.TwistedAveragingAndSmoothLevels
section







section

open scoped NumberField Classical NNReal BigOperators
open NumberField IsDedekindDomain MeasureTheory

namespace DedekindZetaZeroFree.KPGlobalTorusBorelTwistCompatibilityBorelInduction
open KPGlobalTorusBorelNormTwistTransport
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2000
set_option backward.isDefEq.respectTransparency false
open scoped Topology

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

local instance functionsQLevelFunctionsAddGroup (P : Polarization F ζ hζ) :
    AddCommGroup (InducedFunctions F ζ hζ P) :=
  @Submodule.addCommGroup ℂ (G F ζ hζ → Smooth F ζ hζ P)
    inferInstance inferInstance inferInstance (InducedFunctions F ζ hζ P)
local instance functionsQLevelAddGroup (P : Polarization F ζ hζ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) :
    AddCommGroup (InducedLevel F ζ hζ P J) :=
  @Submodule.addCommGroup ℂ (InducedFunctions F ζ hζ P)
    inferInstance inferInstance inferInstance (InducedLevel F ζ hζ P J)

theorem functionsQ_level_continuous_of_isBounded (C : ModelData F ζ hζ) (s : ℂ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
    (hbound : Seminorm.IsBounded
      (fun i : G F ζ hζ × ℕ × KPGlobalTorusFunctionData.JetCompact (groupArchDomain F) =>
        inducedJet F ζ hζ (twist F ζ hζ (rationalModel F ζ hζ) s) J i.1 i.2.1 i.2.2)
      (fun i : G F ζ hζ × ℕ × KPGlobalTorusFunctionData.JetCompact (groupArchDomain F) =>
        inducedJet F ζ hζ (twist F ζ hζ (productModel F ζ hζ C) s) J i.1 i.2.1 i.2.2)
      (levelMap F ζ hζ _ _ (functionsQ F ζ hζ C s)
        (functionsQ_preserves_level F ζ hζ C s) J)) :
    @Continuous
      (InducedLevel F ζ hζ (twist F ζ hζ (rationalModel F ζ hζ) s) J)
      (InducedLevel F ζ hζ (twist F ζ hζ (productModel F ζ hζ C) s) J)
      (inducedLevelTopology F ζ hζ (twist F ζ hζ (rationalModel F ζ hζ) s) J)
      (inducedLevelTopology F ζ hζ (twist F ζ hζ (productModel F ζ hζ C) s) J)
      (levelMap F ζ hζ _ _ (functionsQ F ζ hζ C s)
        (functionsQ_preserves_level F ζ hζ C s) J) := by
  letI := inducedLevelTopology F ζ hζ (twist F ζ hζ (rationalModel F ζ hζ) s) J
  letI := inducedLevelTopology F ζ hζ (twist F ζ hζ (productModel F ζ hζ C) s) J
  have hp : WithSeminorms (fun i : G F ζ hζ × ℕ ×
      KPGlobalTorusFunctionData.JetCompact (groupArchDomain F) =>
      inducedJet F ζ hζ (twist F ζ hζ (rationalModel F ζ hζ) s) J i.1 i.2.1 i.2.2) :=
    ⟨rfl⟩
  have hq : WithSeminorms (fun i : G F ζ hζ × ℕ ×
      KPGlobalTorusFunctionData.JetCompact (groupArchDomain F) =>
      inducedJet F ζ hζ (twist F ζ hζ (productModel F ζ hζ C) s) J i.1 i.2.1 i.2.2) :=
    ⟨rfl⟩
  exact WithSeminorms.continuous_of_isBounded hp hq _ hbound

theorem functionsQ_chart_integral_jets (C : ModelData F ζ hζ) (s : ℂ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
    (r : KPGlobalTorusPeriodizationInverse.AveragingRepresentatives F ζ hζ C)
    (f : InducedLevel F ζ hζ (twist F ζ hζ (rationalModel F ζ hζ) s) J)
    (g : G F ζ hζ) (n : ℕ) (z : GroupArch F) (hz : z ∈ groupArchDomain F) :
    iteratedFDerivWithin ℝ n
      (fun y => ((functionsQ F ζ hζ C s f.val).val
        (groupArchChart F ζ hζ y * g)).val.val 1) (groupArchDomain F) z =
    ∫ x, iteratedFDerivWithin ℝ n
      (fun y => TorusChartTransport.weightedChartIntegrand F ζ hζ C s r f.val g y x)
      (groupArchDomain F) z
      ∂KPGlobalTorusPeriodizationInverse.probabilityHaar F ζ hζ C := by
  obtain ⟨U, hU, hzU, hUD, A, hA, hAj, hEq⟩ :=
    TorusChartTransport.weightedChart_local_extension F ζ hζ C s J f.val f.property r g z hz
  have hj := (integral_contDiffOn_of_locally_dominated_jets
    (KPGlobalTorusPeriodizationInverse.probabilityHaar F ζ hζ C) A Set.univ isOpen_univ
    (fun x => (hA x).contDiffOn) (by
      intro m y _
      simpa only [iteratedFDerivWithin_univ, Function.comp_def, id_eq] using
        ((hAj m).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable_of_compactSpace)
    (by
      intro m y _
      obtain ⟨B, hB⟩ := ((isCompact_closedBall y 1).prod (isCompact_univ : IsCompact
        (Set.univ : Set (KPGlobalTorusPeriodizationInverse.CompactIndex F ζ hζ C)))).exists_bound_of_continuousOn
          (hAj m).continuousOn
      refine ⟨Metric.closedBall y 1, (fun _ => B), Metric.closedBall_mem_nhds _ zero_lt_one,
        Set.subset_univ _, integrable_const B, Filter.Eventually.of_forall ?_⟩
      intro x v hv
      simpa only [iteratedFDerivWithin_univ] using hB (v, x) ⟨hv, Set.mem_univ x⟩)).2 n z (Set.mem_univ z)
  have heq : (fun y => ((functionsQ F ζ hζ C s f.val).val
      (groupArchChart F ζ hζ y * g)).val.val 1) =ᶠ[nhds z]
      (fun y => ∫ x, A y x ∂KPGlobalTorusPeriodizationInverse.probabilityHaar F ζ hζ C) := by
    filter_upwards [hU.mem_nhds hzU] with y hy
    change (twistedQ F ζ hζ C s (f.val.val (groupArchChart F ζ hζ y * g))).val.val 1 = _
    rw [← TorusChartTransport.weightedChart_integral_eq F ζ hζ C s r f.val g y]
    exact integral_congr_ae (Filter.Eventually.of_forall (fun x => (hEq y hy x).symm))
  have hset : groupArchDomain F =ᶠ[nhds z] (Set.univ : Set (GroupArch F)) :=
    Filter.eventually_of_mem ((groupArchDomain_open F).mem_nhds hz)
      (fun y hy => by simp [hy])
  rw [iteratedFDerivWithin_congr_set (𝕜 := ℝ)
    (f := fun y => ((functionsQ F ζ hζ C s f.val).val
      (groupArchChart F ζ hζ y * g)).val.val 1) hset n]
  refine ((heq.filter_mono (nhdsWithin_le_nhds (s := Set.univ))).iteratedFDerivWithin_eq
    (𝕜 := ℝ) heq.eq_of_nhds n).trans (hj.trans ?_)
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  have hex : (fun y => A y x) =ᶠ[nhds z]
      (fun y => TorusChartTransport.weightedChartIntegrand F ζ hζ C s r f.val g y x) :=
    Filter.eventually_of_mem (hU.mem_nhds hzU) (fun y hy => hEq y hy x)
  change iteratedFDerivWithin ℝ n (fun y => A y x) Set.univ z = _
  exact ((hex.filter_mono (nhdsWithin_le_nhds (s := Set.univ))).iteratedFDerivWithin_eq
    (𝕜 := ℝ) hex.eq_of_nhds n).trans
    (iteratedFDerivWithin_congr_set (𝕜 := ℝ)
      (f := fun y => TorusChartTransport.weightedChartIntegrand F ζ hζ C s r f.val g y x)
      hset.symm n)

theorem functionsQ_jet_le_of_integral_jets (C : ModelData F ζ hζ) (s : ℂ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
    (r : KPGlobalTorusPeriodizationInverse.AveragingRepresentatives F ζ hζ C)
    (g : G F ζ hζ) (n : ℕ)
    (K : KPGlobalTorusFunctionData.JetCompact (groupArchDomain F))
    (f : InducedLevel F ζ hζ (twist F ζ hζ (rationalModel F ζ hζ) s) J)
    (B : ℝ) (hB : 0 ≤ B)
    (hjets : ∀ z ∈ K.set,
      iteratedFDerivWithin ℝ n
        (fun y => ((functionsQ F ζ hζ C s f.val).val
          (groupArchChart F ζ hζ y * g)).val.val 1) (groupArchDomain F) z =
      ∫ x, iteratedFDerivWithin ℝ n
        (fun y => TorusChartTransport.weightedChartIntegrand F ζ hζ C s r f.val g y x)
        (groupArchDomain F) z
        ∂KPGlobalTorusPeriodizationInverse.probabilityHaar F ζ hζ C)
    (hbound : ∀ z ∈ K.set, ∀ x,
      ‖iteratedFDerivWithin ℝ n
        (fun y => TorusChartTransport.weightedChartIntegrand F ζ hζ C s r f.val g y x)
        (groupArchDomain F) z‖ ≤ B) :
    inducedJet F ζ hζ (twist F ζ hζ (productModel F ζ hζ C) s) J g n K
      (levelMap F ζ hζ _ _ (functionsQ F ζ hζ C s)
        (functionsQ_preserves_level F ζ hζ C s) J f) ≤ B := by
  change inducedJetBound F ζ hζ _ J g n K _ ≤ B
  unfold inducedJetBound
  by_cases hK : K.set.Nonempty
  · apply csSup_le (hK.image _)
    rintro _ ⟨z, hz, rfl⟩
    change ‖iteratedFDerivWithin ℝ n
      (fun y => ((functionsQ F ζ hζ C s f.val).val
        (groupArchChart F ζ hζ y * g)).val.val 1) (groupArchDomain F) z‖ ≤ B
    rw [hjets z hz]
    simpa using norm_integral_le_of_norm_le_const
      (μ := KPGlobalTorusPeriodizationInverse.probabilityHaar F ζ hζ C)
      (Filter.Eventually.of_forall (hbound z hz))
  · have hE : K.set = ∅ := Set.not_nonempty_iff_eq_empty.mp hK
    simpa only [hE, Set.image_empty, Real.sSup_empty] using hB

theorem functionsQ_level_continuous (C : ModelData F ζ hζ) (s : ℂ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) :
    @Continuous
      (InducedLevel F ζ hζ (twist F ζ hζ (rationalModel F ζ hζ) s) J)
      (InducedLevel F ζ hζ (twist F ζ hζ (productModel F ζ hζ C) s) J)
      (inducedLevelTopology F ζ hζ (twist F ζ hζ (rationalModel F ζ hζ) s) J)
      (inducedLevelTopology F ζ hζ (twist F ζ hζ (productModel F ζ hζ C) s) J)
      (levelMap F ζ hζ _ _ (functionsQ F ζ hζ C s)
        (functionsQ_preserves_level F ζ hζ C s) J) := by
  apply functionsQ_level_continuous_of_isBounded F ζ hζ C s J
  apply Seminorm.IsBounded.of_real
  intro i
  let r := Classical.choice
    (KPGlobalTorusPeriodizationInverse.averaging_representatives_exist F ζ hζ C)
  let h := TorusChartTransport.weightedChart_source_jet_bound F ζ hζ C s J r i.1 i.2.1 i.2.2
  let S := h.choose
  let B := h.choose_spec.choose
  have hB : 0 ≤ B := h.choose_spec.choose_spec.1
  have hb := h.choose_spec.choose_spec.2
  refine ⟨S, B, fun f => ?_⟩
  apply functionsQ_jet_le_of_integral_jets F ζ hζ C s J r i.1 i.2.1 i.2.2 f
  · exact mul_nonneg hB (apply_nonneg _ _)
  · intro z hz
    exact functionsQ_chart_integral_jets F ζ hζ C s J r f i.1 i.2.1 z (i.2.2.inside hz)
  · exact hb f

end
end DedekindZetaZeroFree.KPGlobalTorusBorelTwistCompatibilityBorelInduction

end

section

open scoped NumberField Classical NNReal BigOperators
open NumberField IsDedekindDomain MeasureTheory

namespace DedekindZetaZeroFree.KPGlobalTorusBorelNormTwistTransport
noncomputable section
open KPGlobalTorusBorelTwistCompatibilityBorelInduction
set_option autoImplicit false
set_option maxRecDepth 2000
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

local instance smoothTopology3 (P : Polarization F ζ hζ) :
    TopologicalSpace (Smooth F ζ hζ P) :=
  KPGlobalTorusFunctionData.torusSmoothTopology F ζ hζ P

local instance inducedTop3 (P : Polarization F ζ hζ) : TopologicalSpace (Induced F ζ hζ P) :=
  inducedTopology F ζ hζ P

def borelFunctionsMap (P Q : Polarization F ζ hζ)
    (L : Smooth F ζ hζ P →ₗ[ℂ] Smooth F ζ hζ Q)
    (hL : ∀ (a : E F ζ hζ) (v : Smooth F ζ hζ P),
      L (KPGlobalTorusPeriodizationInverse.rightAction F ζ hζ P a v) =
        KPGlobalTorusPeriodizationInverse.rightAction F ζ hζ Q a (L v)) :
    InducedFunctions F ζ hζ P →ₗ[ℂ] InducedFunctions F ζ hζ Q where
  toFun f := ⟨fun g => L (f.val g), by
    intro t x g
    change L (f.val ((t.val * KPGlobalTorusFunctionData.N F ζ hζ x) * g)) = _
    rw [f.property t x g, map_smul, hL]⟩
  map_add' := by
    intro f k
    apply Subtype.ext
    funext g
    exact L.map_add _ _
  map_smul' := by
    intro c f
    apply Subtype.ext
    funext g
    exact L.map_smul _ _
def borelFunctionsP (C : ModelData F ζ hζ) (s : ℂ) :=
  borelFunctionsMap F ζ hζ _ _ (twistedP F ζ hζ C s).toLinearMap
    (twistedP_intertwines F ζ hζ C s)
def borelFunctionsQ (C : ModelData F ζ hζ) (s : ℂ) :=
  borelFunctionsMap F ζ hζ _ _ (twistedQ F ζ hζ C s).toLinearMap
    (twistedQ_intertwines F ζ hζ C s)

def inducedMapOfLevels (P Q : Polarization F ζ hζ)
    (L : InducedFunctions F ζ hζ P →ₗ[ℂ] InducedFunctions F ζ hζ Q)
    (hL : ∀ J, ∀ f ∈ InducedLevel F ζ hζ P J,
      L f ∈ InducedLevel F ζ hζ Q J) :
    Induced F ζ hζ P →ₗ[ℂ] Induced F ζ hζ Q :=
  L.restrict (by
    have hle : Induced F ζ hζ P ≤ (Induced F ζ hζ Q).comap L := by
      apply iSup_le
      intro J f hf
      exact Submodule.mem_iSup_of_mem J (hL J f hf)
    exact fun f hf => hle hf)

local instance inducedFunctionsAddGroup3 (P : Polarization F ζ hζ) :
    AddCommGroup (InducedFunctions F ζ hζ P) := @Submodule.addCommGroup ℂ (G F ζ hζ → Smooth F ζ hζ P)
      inferInstance inferInstance inferInstance (InducedFunctions F ζ hζ P)
local instance inducedLevelAddGroup3 (P : Polarization F ζ hζ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) :
    AddCommGroup (InducedLevel F ζ hζ P J) := @Submodule.addCommGroup ℂ (InducedFunctions F ζ hζ P)
      inferInstance inferInstance inferInstance (InducedLevel F ζ hζ P J)
local instance inducedAddGroup3 (P : Polarization F ζ hζ) :
    AddCommGroup (Induced F ζ hζ P) := @Submodule.addCommGroup ℂ (InducedFunctions F ζ hζ P)
      inferInstance inferInstance inferInstance (Induced F ζ hζ P)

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

theorem inducedMapOfLevels_continuous (P Q : Polarization F ζ hζ)
    (L : InducedFunctions F ζ hζ P →ₗ[ℂ] InducedFunctions F ζ hζ Q)
    (hL : ∀ J, ∀ f ∈ InducedLevel F ζ hζ P J,
      L f ∈ InducedLevel F ζ hζ Q J)
    (hc : ∀ J, @Continuous _ _
      (inducedLevelTopology F ζ hζ P J) (inducedLevelTopology F ζ hζ Q J)
      (L.restrict (hL J))) :
    Continuous (inducedMapOfLevels F ζ hζ P Q L hL) := by
  have hp : WithSeminorms (fun q : inducedFinalSeminorms F ζ hζ P => q.val) := ⟨rfl⟩
  letI := hp.isTopologicalAddGroup
  have hq : WithSeminorms (fun q : inducedFinalSeminorms F ζ hζ Q => q.val) := ⟨rfl⟩
  let m := inducedMapOfLevels F ζ hζ P Q L hL
  apply WithSeminorms.continuous_of_continuous_comp
    (𝕝 := ℂ) (𝕝₂ := ℂ) (τ₁₂ := RingHom.id ℂ) hq m
  intro q
  let r : Seminorm ℂ (Induced F ζ hζ P) := q.val.comp m
  have hr : ∀ J, @Continuous _ _ (inducedLevelTopology F ζ hζ P J) inferInstance
      (r ∘ inducedStageInclusion F ζ hζ P J) := by
    intro J
    letI := inducedLevelTopology F ζ hζ P J
    letI := inducedLevelTopology F ζ hζ Q J
    have he : r ∘ inducedStageInclusion F ζ hζ P J =
        q.val ∘ inducedStageInclusion F ζ hζ Q J ∘ L.restrict (hL J) := by
      rfl
    rw [he]
    exact (q.property J).comp (hc J)
  exact hp.continuous_seminorm ⟨r, hr⟩

theorem induced_continuous_of_stages (P Q : Polarization F ζ hζ)
    (A : Induced F ζ hζ P →ₗ[ℂ] Induced F ζ hζ Q)
    (hA : ∀ J, @Continuous _ _ (inducedLevelTopology F ζ hζ P J)
      (inducedTopology F ζ hζ Q) (A ∘ inducedStageInclusion F ζ hζ P J)) :
    Continuous A := by
  have hp : WithSeminorms (fun q : inducedFinalSeminorms F ζ hζ P => q.val) := ⟨rfl⟩
  have hq : WithSeminorms (fun q : inducedFinalSeminorms F ζ hζ Q => q.val) := ⟨rfl⟩
  letI := hp.isTopologicalAddGroup
  apply hq.continuous_of_continuous_comp
  intro q
  let p : inducedFinalSeminorms F ζ hζ P := ⟨q.val.comp A, by
    intro J
    letI := inducedLevelTopology F ζ hζ P J
    exact (hq.continuous_seminorm q).comp (hA J)⟩
  exact hp.continuous_seminorm p

theorem borelFunctionsP_fiberwise (C : ModelData F ζ hζ) (s : ℂ)
    (f : InducedFunctions F ζ hζ (twist F ζ hζ (productModel F ζ hζ C) s))
    (g : G F ζ hζ) :
    (borelFunctionsP F ζ hζ C s f).val g = twistedP F ζ hζ C s (f.val g) := rfl

theorem borelFunctionsQ_fiberwise (C : ModelData F ζ hζ) (s : ℂ)
    (f : InducedFunctions F ζ hζ (twist F ζ hζ (rationalModel F ζ hζ) s))
    (g : G F ζ hζ) :
    (borelFunctionsQ F ζ hζ C s f).val g = twistedQ F ζ hζ C s (f.val g) := rfl

theorem borelFunctionsP_borelFunctionsQ (C : ModelData F ζ hζ) (s : ℂ)
    (f : InducedFunctions F ζ hζ (twist F ζ hζ (rationalModel F ζ hζ) s)) :
    borelFunctionsP F ζ hζ C s (borelFunctionsQ F ζ hζ C s f) = f := by
  apply Subtype.ext
  funext g
  exact twistedP_twistedQ F ζ hζ C s (f.val g)

theorem borelFunctionsQ_borelFunctionsP (C : ModelData F ζ hζ) (s : ℂ)
    (f : InducedFunctions F ζ hζ (twist F ζ hζ (productModel F ζ hζ C) s)) :
    borelFunctionsQ F ζ hζ C s (borelFunctionsP F ζ hζ C s f) = f := by
  apply Subtype.ext
  funext g
  exact twistedQ_twistedP F ζ hζ C s (f.val g)

def borelP (C : ModelData F ζ hζ) (s : ℂ) :
    Induced F ζ hζ (twist F ζ hζ (productModel F ζ hζ C) s) →L[ℂ]
      Induced F ζ hζ (twist F ζ hζ (rationalModel F ζ hζ) s) :=
  ⟨unionMap F ζ hζ _ _ (functionsP F ζ hζ C s)
      (functionsP_preserves_level F ζ hζ C s),
    unionMap_continuous F ζ hζ _ _ (functionsP F ζ hζ C s)
      (functionsP_preserves_level F ζ hζ C s)
      (functionsP_level_continuous F ζ hζ C s)⟩

def borelQ (C : ModelData F ζ hζ) (s : ℂ) :
    Induced F ζ hζ (twist F ζ hζ (rationalModel F ζ hζ) s) →L[ℂ]
      Induced F ζ hζ (twist F ζ hζ (productModel F ζ hζ C) s) :=
  ⟨unionMap F ζ hζ _ _ (functionsQ F ζ hζ C s)
      (functionsQ_preserves_level F ζ hζ C s),
    unionMap_continuous F ζ hζ _ _ (functionsQ F ζ hζ C s)
      (functionsQ_preserves_level F ζ hζ C s)
      (functionsQ_level_continuous F ζ hζ C s)⟩

 theorem borelP_fiberwise (C : ModelData F ζ hζ) (s : ℂ)
    (f : Induced F ζ hζ (twist F ζ hζ (productModel F ζ hζ C) s)) (g : G F ζ hζ) :
    (borelP F ζ hζ C s f).val.val g = twistedP F ζ hζ C s (f.val.val g) := by rfl

 theorem borelQ_fiberwise (C : ModelData F ζ hζ) (s : ℂ)
    (f : Induced F ζ hζ (twist F ζ hζ (rationalModel F ζ hζ) s)) (g : G F ζ hζ) :
    (borelQ F ζ hζ C s f).val.val g = twistedQ F ζ hζ C s (f.val.val g) := by rfl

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

 theorem finitePart_normal : (KPGlobalTorusFunctionData.finitePart F ζ hζ).Normal := by
  unfold KPGlobalTorusFunctionData.finitePart
  apply Subgroup.Normal.map (Subgroup.normal_iInf_normal fun w => inferInstance)
  change Function.Surjective (fun x => KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
    (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ x))
  exact (QuotientGroup.mk'_surjective _).comp (QuotientGroup.mk'_surjective _)

 def finiteConj (a : G F ζ hζ) :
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

 def conjLevel (a : G F ζ hζ) (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) :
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
  calc
    _ = twistedP F ζ hζ C s
        ((inducedRightAction F ζ hζ (twist F ζ hζ (productModel F ζ hζ C) s) a f).val.val g) :=
      borelP_fiberwise F ζ hζ C s _ g
    _ = twistedP F ζ hζ C s (f.val.val (g * a)) :=
      congrArg (twistedP F ζ hζ C s)
        (inducedRightAction_formula F ζ hζ _ a g f)
    _ = (borelP F ζ hζ C s f).val.val (g * a) :=
      (borelP_fiberwise F ζ hζ C s f (g * a)).symm
    _ = _ := (inducedRightAction_formula F ζ hζ _ a g _).symm

 theorem borelQ_intertwines (C : ModelData F ζ hζ) (s : ℂ) (a : G F ζ hζ)
    (f : Induced F ζ hζ (twist F ζ hζ (rationalModel F ζ hζ) s)) :
    borelQ F ζ hζ C s
        (inducedRightAction F ζ hζ (twist F ζ hζ (rationalModel F ζ hζ) s) a f) =
      inducedRightAction F ζ hζ (twist F ζ hζ (productModel F ζ hζ C) s) a
        (borelQ F ζ hζ C s f) := by
  apply Subtype.ext
  apply Subtype.ext
  funext g
  calc
    _ = twistedQ F ζ hζ C s
        ((inducedRightAction F ζ hζ (twist F ζ hζ (rationalModel F ζ hζ) s) a f).val.val g) :=
      borelQ_fiberwise F ζ hζ C s _ g
    _ = twistedQ F ζ hζ C s (f.val.val (g * a)) :=
      congrArg (twistedQ F ζ hζ C s)
        (inducedRightAction_formula F ζ hζ _ a g f)
    _ = (borelQ F ζ hζ C s f).val.val (g * a) :=
      (borelQ_fiberwise F ζ hζ C s f (g * a)).symm
    _ = _ := (inducedRightAction_formula F ζ hζ _ a g _).symm

def scalarSection (P : Polarization F ζ hζ) :
    Induced F ζ hζ P →ₗ[ℂ] KPGlobalTorusFunctionData.BorelFunctions F ζ hζ P where
  toFun f := ⟨fun g => (f.val.val g).val.val 1, by
    intro h x g
    have hc := f.val.property h.val x g
    have he := congrArg (fun v : Smooth F ζ hζ P => v.val.val 1) hc
    have ht : (f.val.val g).val.val h.val =
        (P.character h : ℂ) * (f.val.val g).val.val 1 := by
      have hp := (f.val.val g).val.property h 1
      change (f.val.val g).val.val (h.val * 1) =
        (P.character h : ℂ) * (f.val.val g).val.val 1 at hp
      simpa only [mul_one] using hp
    simpa only [KPGlobalTorusPeriodizationInverse.rightAction_formula,
      Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, one_mul,
      ht, mul_assoc] using he⟩
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

 theorem scalarSection_formula (P : Polarization F ζ hζ)
    (f : Induced F ζ hζ P) (g : G F ζ hζ) :
    (scalarSection F ζ hζ P f).val g = (f.val.val g).val.val 1 := by rfl

 theorem scalar_transitivity (P : Polarization F ζ hζ)
    (f : Induced F ζ hζ P) (g : G F ζ hζ) (t : E F ζ hζ) :
    (f.val.val g).val.val t = (KPGlobalTorusFunctionData.deltaHalf F ζ hζ t)⁻¹ *
      (scalarSection F ζ hζ P f).val (t.val * g) := by
  have hc := f.val.property t 0 g
  have he := congrArg (fun v : Smooth F ζ hζ P => v.val.val 1) hc
  have hd : KPGlobalTorusFunctionData.deltaHalf F ζ hζ t ≠ 0 := by
    unfold KPGlobalTorusFunctionData.deltaHalf
    exact_mod_cast (ne_of_gt (Real.sqrt_pos.2
      (NNReal.coe_pos.2 (pos_iff_ne_zero.2 (Units.ne_zero (KPGlobalTorusFunctionData.delta F ζ hζ t))))))
  rw [scalarSection_formula]
  have hn : KPGlobalTorusFunctionData.N F ζ hζ (0 : KPGlobalTorusFunctionData.Adeles F) = 1 := by
    exact (KPGlobalTorusFunctionData.Nhom F ζ hζ).map_one
  simp only [hn, mul_one, KPGlobalTorusPeriodizationInverse.rightAction_formula,
    Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, one_mul] at he
  calc
    _ = (KPGlobalTorusFunctionData.deltaHalf F ζ hζ t)⁻¹ *
        (KPGlobalTorusFunctionData.deltaHalf F ζ hζ t * (f.val.val g).val.val t) := by
      rw [← mul_assoc, inv_mul_cancel₀ hd, one_mul]
    _ = _ := congrArg (fun z : ℂ => (KPGlobalTorusFunctionData.deltaHalf F ζ hζ t)⁻¹ * z) he.symm

end
end DedekindZetaZeroFree.KPGlobalTorusBorelNormTwistTransport

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.CuspEnergy.RadialTests
section







noncomputable section
open MeasureTheory
open scoped Classical ENNReal

namespace DedekindZetaZeroFree.KPMeanZeroWeightedEnergy

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {S : Subgroup (KPCuspArithmetic.PGL2 F)} {D : KPCuspCharts.ParabolicData F S}
    {ρ : S →* rootsOfUnity 3 F} {V : Submodule ℂ ℂ}

structure Representative (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (S : Subgroup (KPCuspArithmetic.PGL2 F)) (ρ : S →* rootsOfUnity 3 F)
    (V : Submodule ℂ ℂ) (T : ℝ) where
  val : KPArch.Space (KPCuspLogShape.dimension F) → ℂ
  smooth : ContDiffOn ℝ (⊤ : ℕ∞) val
    {x | T < KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F) x}
  fiber : ∀ x, T < KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F) x → val x ∈ V
  equivariant : ∀ (s : S) x,
    T < KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F) x →
    val (KPCuspSiegel.action F (s : KPCuspArithmetic.PGL2 F) x) =
      (KPCuspGenuineMonodromy.chi F ζ hζ (ρ s) : ℂ) * val x

def arch (d : ℕ) (p : HyperbolicChart.Space d) : KPArch.Space d :=
  fun i => (⟨p (i, 0), p (i, 1)⟩, p (i, 2))

def real (d : ℕ) (p : KPArch.Space d) : HyperbolicChart.Space d :=
  WithLp.toLp 2 (fun j => ![(p j.1).1.re, (p j.1).1.im, (p j.1).2] j.2)

namespace Representative
variable {T : ℝ} (v : Representative ζ hζ S ρ V T)

def scalar (p : KPCuspCharts.Coordinates F) : ℂ := v.val (KPCuspCharts.toArch F p)

def gradientSq (p : KPCuspCharts.Coordinates F) : ℝ :=
  let w := HyperbolicChart.differential (KPCuspLogShape.dimension F)
    (v.val ∘ arch (KPCuspLogShape.dimension F))
    (real (KPCuspLogShape.dimension F) (KPCuspCharts.toArch F p))
  ∑ i, ∑ k, ‖w i k‖ ^ 2

def laplacian (p : KPCuspCharts.Coordinates F) : ℂ :=
  HyperbolicChart.laplacian (KPCuspLogShape.dimension F)
    (v.val ∘ arch (KPCuspLogShape.dimension F))
    (real (KPCuspLogShape.dimension F) (KPCuspCharts.toArch F p))

def horizontalSlice (G : KPCuspCharts.ChartOutput F hF S D)
    (b : KPCuspCharts.Shape F) (t : Set.Ioi T) :
    KPCuspGenuineMonodromy.horizontalSections (ζ := ζ) (hζ := hζ) S D ρ V :=
  ⟨fun y => v.scalar ((y,b),t.val), by
    constructor
    · intro y
      apply v.fiber
      rw [KPCuspCharts.toArch_meanHeight F G.positive_dimension]
      exact t.property
    · intro x y
      have hh : T < KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F)
          (KPCuspCharts.toArch F ((y,b),t.val)) := by
        rw [KPCuspCharts.toArch_meanHeight F G.positive_dimension]
        exact t.property
      simpa only [scalar, G.unipotent_action] using
        v.equivariant (D.inclusion (Multiplicative.ofAdd x))
          (KPCuspCharts.toArch F ((y,b),t.val)) hh⟩

def torusSlice (G : KPCuspCharts.ChartOutput F hF S D)
    (H : KPCuspGenuineMonodromy.CuspOutput (ζ := ζ) (hζ := hζ) S D ρ V)
    (b : KPCuspCharts.Shape F) (t : Set.Ioi T) :
    KPCuspGenuineMonodromy.KernelTorus S D ρ → ℂ :=
  (H.realization.symm (v.horizontalSlice G b t)).val
end Representative

def chartMeasure (G : KPCuspCharts.ChartOutput F hF S D) :
    Measure (KPCuspCharts.Coordinates F) :=
  ((volume.prod G.shapeMeasure).prod
    (KPCuspCharts.radialMeasure (KPCuspLogShape.dimension F))).restrict
      {p | p.1 ∈ G.fundamentalDomain}

def CompactRadialTest (T : ℝ) (η : ℝ → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧ tsupport η ⊆ Set.Ioi T

structure StructuralInputs (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (S : Subgroup (KPCuspArithmetic.PGL2 F)) (D : KPCuspCharts.ParabolicData F S)
    (ρ : S →* rootsOfUnity 3 F) (V : Submodule ℂ ℂ)
    (G : KPCuspCharts.ChartOutput F hF S D)
    (H : KPCuspGenuineMonodromy.CuspOutput (ζ := ζ) (hζ := hζ) S D ρ V) where
  fiberMeasure : Measure (KPCuspGenuineMonodromy.KernelTorus S D ρ)
  fiberHaar : fiberMeasure.IsAddHaarMeasure
  fiberProbability : IsProbabilityMeasure fiberMeasure
  slice_integrable : ∀ {T : ℝ} (v : Representative ζ hζ S ρ V T) b t,
    Integrable (v.torusSlice G H b t) fiberMeasure
  compact_integrable : ∀ {T : ℝ} (v : Representative ζ hζ S ρ V T)
    (η : ℝ → ℝ), CompactRadialTest T η →
    Integrable (fun p => η p.2 ^ 2 * v.gradientSq p) (chartMeasure G) ∧
      Integrable (fun p => deriv η p.2 ^ 2 * ‖v.scalar p‖ ^ 2) (chartMeasure G) ∧
      Integrable (fun p => Real.exp (2 * p.2) * η p.2 ^ 2 * ‖v.scalar p‖ ^ 2)
        (chartMeasure G) ∧
      Integrable (fun p => η p.2 ^ 2 * (star (v.scalar p) * v.laplacian p).re)
        (chartMeasure G)
  cutoffEnergy : ∀ {T : ℝ} (v : Representative ζ hζ S ρ V T)
    (η : ℝ → ℝ), CompactRadialTest T η →
    ∃ q : ℝ, 0 ≤ q ∧
      q = (∫ p, η p.2 ^ 2 * (star (v.scalar p) * v.laplacian p).re ∂chartMeasure G) +
        (KPCuspLogShape.dimension F : ℝ)⁻¹ *
          (∫ p, deriv η p.2 ^ 2 * ‖v.scalar p‖ ^ 2 ∂chartMeasure G) ∧
      (∫ p, η p.2 ^ 2 * v.gradientSq p ∂chartMeasure G) ≤
        2 * q + 2 * (KPCuspLogShape.dimension F : ℝ)⁻¹ *
          (∫ p, deriv η p.2 ^ 2 * ‖v.scalar p‖ ^ 2 ∂chartMeasure G)
  potential : ℝ
  positive_potential : 0 < potential
  meanZero_coercivity : ∀ {T : ℝ} (v : Representative ζ hζ S ρ V T),
    (∀ b t, (∫ y, v.torusSlice G H b t y ∂fiberMeasure) = 0) →
    ∀ (η : ℝ → ℝ), CompactRadialTest T η →
      potential * (∫ p, Real.exp (2 * p.2) * η p.2 ^ 2 * ‖v.scalar p‖ ^ 2
        ∂chartMeasure G) ≤
      (∫ p, η p.2 ^ 2 * v.gradientSq p ∂chartMeasure G)

end DedekindZetaZeroFree.KPMeanZeroWeightedEnergy

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.CuspDivergence.CutoffScalarFlux
section






noncomputable section
open MeasureTheory
open scoped Classical Topology

namespace DedekindZetaZeroFree.KPCompactGreen.ScalarFluxDisintegration
open KPMeanZeroWeightedEnergy HyperbolicChart

def radialMean
    {F : Type} [Field F] [NumberField F]
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {S : Subgroup (KPCuspArithmetic.PGL2 F)} {D : KPCuspCharts.ParabolicData F S}
    (G : KPCuspCharts.ChartOutput F hF S D)
    (W : Space (KPCuspLogShape.dimension F) → Cotangent (KPCuspLogShape.dimension F))
    (t : ℝ) : ℝ :=
  ∫ c : KPCuspCharts.Cross F,
    (∑ i : Fin (KPCuspLogShape.dimension F),
      (W (real (KPCuspLogShape.dimension F) (KPCuspCharts.toArch F (c, t))) i 0).re) /
        (KPCuspLogShape.dimension F : ℝ)
    ∂((volume.prod G.shapeMeasure).restrict G.fundamentalDomain)

def scalarDifferential (d : ℕ) (u : KPArch.Space d → ℝ) : Space d → Cotangent d :=
  differential d (fun q => (u (arch d q) : ℂ))

def cutoffScalarFlux (d : ℕ) (u : KPArch.Space d → ℝ) (a : ℝ → ℝ) :
    Space d → Cotangent d :=
  fun x i k => (a (KPCuspLogShape.meanHeight d (arch d x)) : ℂ) *
    scalarDifferential d u x i k

end DedekindZetaZeroFree.KPCompactGreen.ScalarFluxDisintegration

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.CuspEnergy.GreenPairing
section






noncomputable section

namespace DedekindZetaZeroFree.KPCompactGreenRadialIntegrability
open KPMeanZeroWeightedEnergy

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
    {S : Subgroup (KPCuspArithmetic.PGL2 F)}
    {ρ : S →* rootsOfUnity 3 F} {V : Submodule ℂ ℂ} {T : ℝ}

def rawCutoffUpstairs (v : Representative ζ hζ S ρ V T) (η : ℝ → ℝ)
    (x : HyperbolicChart.Space (KPCuspLogShape.dimension F)) : ℂ :=
  (η (KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F)
    (arch (KPCuspLogShape.dimension F) x)) : ℂ) *
      v.val (arch (KPCuspLogShape.dimension F) x)

def rawCutoffGradientSq (v : Representative ζ hζ S ρ V T) (η : ℝ → ℝ)
    (p : KPCuspCharts.Coordinates F) : ℝ :=
  let w := HyperbolicChart.differential (KPCuspLogShape.dimension F)
    (rawCutoffUpstairs v η)
    (real (KPCuspLogShape.dimension F) (KPCuspCharts.toArch F p))
  ∑ i, ∑ k, ‖w i k‖ ^ 2

def rawWeightedGreenDensity (v : Representative ζ hζ S ρ V T) (η : ℝ → ℝ)
    (p : KPCuspCharts.Coordinates F) : ℝ :=
  let x := real (KPCuspLogShape.dimension F) (KPCuspCharts.toArch F p)
  (HyperbolicChart.pairing (KPCuspLogShape.dimension F)
    (HyperbolicChart.differential (KPCuspLogShape.dimension F)
      (rawCutoffUpstairs v (fun t => η t ^ 2)) x)
    (HyperbolicChart.differential (KPCuspLogShape.dimension F)
      (v.val ∘ arch (KPCuspLogShape.dimension F)) x)).re

end DedekindZetaZeroFree.KPCompactGreenRadialIntegrability

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.CuspEnergy.LaplacianPairingInvariance
section







noncomputable section

namespace DedekindZetaZeroFree.KPCompactGreenRadialIntegrability
open KPMeanZeroWeightedEnergy

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {S : Subgroup (KPCuspArithmetic.PGL2 F)} {D : KPCuspCharts.ParabolicData F S}
    {ρ : S →* rootsOfUnity 3 F} {V : Submodule ℂ ℂ} {T : ℝ}

private theorem arch_real (d : ℕ) (z : KPArch.Space d) : arch d (real d z) = z := by
  ext i <;> simp [arch, real]

private theorem smooth_arch (d : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (arch d) := by
  apply contDiff_pi.mpr
  intro i
  apply ContDiff.prodMk
  · exact Complex.equivRealProdCLM.symm.contDiff.comp
      ((EuclideanSpace.proj (𝕜 := ℝ) (i, (0 : Fin 3))).contDiff.prodMk
       (EuclideanSpace.proj (𝕜 := ℝ) (i, (1 : Fin 3))).contDiff)
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (i, (2 : Fin 3))).contDiff

private theorem smooth_real (d : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (real d) := by
  apply (contDiff_piLp 2).mpr
  intro j
  rcases j with ⟨i, k⟩
  fin_cases k
  · simpa [real, Function.comp_def] using
      Complex.reCLM.contDiff.comp (contDiff_fst.comp (contDiff_apply ℝ (fun _ => KPArch.H3) i))
  · simpa [real, Function.comp_def] using
      Complex.imCLM.contDiff.comp (contDiff_fst.comp (contDiff_apply ℝ (fun _ => KPArch.H3) i))
  · simpa [real, Function.comp_def] using
      contDiff_snd.comp (contDiff_apply ℝ (fun _ => KPArch.H3) i)

private theorem smooth_mean (d : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (KPCuspLogShape.meanHeight d) := by
  unfold KPCuspLogShape.meanHeight
  apply ContDiff.div_const
  apply ContDiff.sum
  intro i hi
  exact contDiff_snd.comp (contDiff_apply ℝ (fun _ => KPArch.H3) i)

private theorem derivative_smoothAt (d : ℕ) (g : HyperbolicChart.Space d → ℂ)
    (x : HyperbolicChart.Space d)
    (hg : ContDiffAt ℝ (⊤ : ℕ∞) g x) (i : Fin d) (k : Fin 3) :
    ContDiffAt ℝ (⊤ : ℕ∞) (HyperbolicChart.coordinateDerivative d i k g) x :=
  (hg.fderiv_right (by simp)).clm_apply contDiffAt_const

private theorem laplacian_smoothAt (d : ℕ) (g : HyperbolicChart.Space d → ℂ)
    (x : HyperbolicChart.Space d) (hg : ContDiffAt ℝ (⊤ : ℕ∞) g x) :
    ContDiffAt ℝ (⊤ : ℕ∞) (HyperbolicChart.laplacian d g) x := by
  unfold HyperbolicChart.laplacian
  apply ContDiffAt.sum
  intro i hi
  have h (k : Fin 3) := derivative_smoothAt d g x hg i k
  have hh (k : Fin 3) := derivative_smoothAt d _ x (h k) i k
  have he : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : HyperbolicChart.Space d =>
      (Real.exp (2 * q (i, 2)) : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x
      ((contDiffAt_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (i, (2 : Fin 3))).contDiff.contDiffAt).exp)
  exact ((hh 2).neg.add (contDiffAt_const.mul (h 2))).sub
    (he.mul ((hh 0).add (hh 1)))

private theorem representative_smoothAt (v : Representative ζ hζ S ρ V T)
    (x : HyperbolicChart.Space (KPCuspLogShape.dimension F))
    (hx : T < KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F)
      (arch (KPCuspLogShape.dimension F) x)) :
    ContDiffAt ℝ (⊤ : ℕ∞) (v.val ∘ arch (KPCuspLogShape.dimension F)) x := by
  have hopen : IsOpen {z : KPArch.Space (KPCuspLogShape.dimension F) |
      T < KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F) z} :=
    isOpen_lt continuous_const (smooth_mean _).continuous
  exact (v.smooth.contDiffAt (hopen.mem_nhds hx)).comp x (smooth_arch _).contDiffAt

private theorem chart_smooth : ContDiff ℝ (⊤ : ℕ∞)
    (fun p : KPCuspCharts.Coordinates F =>
      real (KPCuspLogShape.dimension F) (KPCuspCharts.toArch F p)) :=
  (smooth_real _).comp ((KPCuspCharts.toArch_contDiff F).of_le (by simp))

private theorem character_norm (ε : rootsOfUnity 3 F) :
    ‖(KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ)‖ = 1 := by
  apply IsOfFinOrder.norm_eq_one
  apply isOfFinOrder_iff_pow_eq_one.mpr
  refine ⟨3, by decide, ?_⟩
  have hp : ε ^ 3 = 1 := by
    apply Subtype.ext
    exact (mem_rootsOfUnity 3 _).mp ε.property
  simpa only [map_pow, map_one, Units.val_pow_eq_pow_val, Units.val_one] using
    congrArg (fun x => (KPCuspGenuineMonodromy.chi F ζ hζ x : ℂ)) hp

open HyperbolicChart
 def second (d : ℕ) (h : Space d → ℂ) (x v w : Space d) : ℂ :=
  fderiv ℝ (fderiv ℝ h) x v w
private theorem cd_second (d : ℕ) (h : Space d → ℂ) (x : Space d)
    (hh : ContDiffAt ℝ (⊤ : ℕ∞) h x) (i : Fin d) (k : Fin 3) :
    coordinateDerivative d i k (coordinateDerivative d i k h) x =
      second d h x (coordinateVector d i k) (coordinateVector d i k) := by
  unfold coordinateDerivative second
  simpa using congrArg (fun L : Space d →L[ℝ] ℂ => L (coordinateVector d i k))
    (((hh.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiableAt (by simp)).hasFDerivAt.clm_apply
      (hasFDerivAt_const (coordinateVector d i k) x)).fderiv
private theorem affine_first (d : ℕ) (L : Space d →L[ℝ] Space d) (b : Space d)
    (h : Space d → ℂ) (x : Space d) (v : Space d)
    (hh : DifferentiableAt ℝ h (L x + b)) :
    fderiv ℝ (fun y => h (L y + b)) x v = fderiv ℝ h (L x + b) (L v) := by
  simpa [Function.comp_def] using congrArg (fun A : Space d →L[ℝ] ℂ => A v)
    (hh.hasFDerivAt.comp x (L.hasFDerivAt.add_const b)).fderiv
private theorem affine_second (d : ℕ) (L : Space d →L[ℝ] Space d) (b : Space d)
    (h : Space d → ℂ) (x : Space d) (i : Fin d) (k : Fin 3)
    (hh : ContDiffAt ℝ (⊤ : ℕ∞) h (L x + b)) :
    coordinateDerivative d i k (coordinateDerivative d i k (fun y => h (L y + b))) x =
      second d h (L x + b) (L (coordinateVector d i k)) (L (coordinateVector d i k)) := by
  have hs : ∀ᶠ y in nhds x, DifferentiableAt ℝ h (L y + b) := by
    have ht := ((hh.of_le (show (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) by simp)).eventually (by simp)).mono
      (fun y hy => hy.differentiableAt (by simp))
    exact (L.continuous.add continuous_const).continuousAt.eventually ht
  have he : coordinateDerivative d i k (fun y => h (L y + b)) =ᶠ[nhds x]
      (fun y => fderiv ℝ h (L y + b) (L (coordinateVector d i k))) :=
    hs.mono fun y hy => affine_first d L b h y _ hy
  change fderiv ℝ (coordinateDerivative d i k (fun y => h (L y + b))) x _ = _
  rw [he.fderiv_eq]
  have hd := ((hh.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hcomp := (hd.comp x (L.hasFDerivAt.add_const b)).clm_apply
    (hasFDerivAt_const (c := L (coordinateVector d i k)) x)
  simpa [second] using congrArg (fun A : Space d →L[ℝ] ℂ => A (coordinateVector d i k))
    hcomp.fderiv
 def lin (d : ℕ) (u : Fin d → ℂ) : Space d →L[ℝ] Space d :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d × Fin 3 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun j =>
      ![(u j.1).re • EuclideanSpace.proj (j.1, (0 : Fin 3)) -
          (u j.1).im • EuclideanSpace.proj (j.1, (1 : Fin 3)),
        (u j.1).im • EuclideanSpace.proj (j.1, (0 : Fin 3)) +
          (u j.1).re • EuclideanSpace.proj (j.1, (1 : Fin 3)),
        EuclideanSpace.proj (j.1, (2 : Fin 3))] j.2))
private theorem lin_apply (d : ℕ) (u : Fin d → ℂ) (x : Space d) (i : Fin d) (k : Fin 3) :
    lin d u x (i,k) =
      ![(u i).re * x (i,0) - (u i).im * x (i,1),
        (u i).im * x (i,0) + (u i).re * x (i,1), x (i,2)] k := by
  fin_cases k <;> rfl
private theorem lin_zero (d : ℕ) (u : Fin d → ℂ) (i : Fin d) :
    lin d u (coordinateVector d i 0) =
      (u i).re • coordinateVector d i 0 + (u i).im • coordinateVector d i 1 := by
  ext ⟨j,k⟩
  fin_cases k <;> simp [lin_apply, coordinateVector]
  all_goals split_ifs <;> simp_all
private theorem lin_one (d : ℕ) (u : Fin d → ℂ) (i : Fin d) :
    lin d u (coordinateVector d i 1) =
      -(u i).im • coordinateVector d i 0 + (u i).re • coordinateVector d i 1 := by
  ext ⟨j,k⟩
  fin_cases k <;> simp [lin_apply, coordinateVector]
  all_goals split_ifs <;> simp_all
private theorem lin_two (d : ℕ) (u : Fin d → ℂ) (i : Fin d) :
    lin d u (coordinateVector d i 2) = coordinateVector d i 2 := by
  ext ⟨j,k⟩
  fin_cases k <;> simp [lin_apply, coordinateVector]
private theorem second_horizontal (d : ℕ) (u : Fin d → ℂ) (h : Space d → ℂ)
    (x : Space d) (i : Fin d) :
    second d h x (lin d u (coordinateVector d i 0)) (lin d u (coordinateVector d i 0)) +
      second d h x (lin d u (coordinateVector d i 1)) (lin d u (coordinateVector d i 1)) =
      (‖u i‖ ^ 2 : ℝ) •
        (second d h x (coordinateVector d i 0) (coordinateVector d i 0) +
         second d h x (coordinateVector d i 1) (coordinateVector d i 1)) := by
  rw [lin_zero, lin_one]
  simp only [second, map_add, map_smul, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_add, smul_smul, Complex.real_smul]
  rw [Complex.sq_norm, Complex.normSq_apply]
  push_cast
  ring
private theorem affine_laplacian (d : ℕ) (u : Fin d → ℂ) (b : Space d)
    (hb : ∀ i, b (i,2) = Real.log ‖u i‖) (hu : ∀ i, u i ≠ 0)
    (h : Space d → ℂ) (x : Space d)
    (hh : ContDiffAt ℝ (⊤ : ℕ∞) h (lin d u x + b)) :
    laplacian d (fun y => h (lin d u y + b)) x = laplacian d h (lin d u x + b) := by
  unfold laplacian
  apply Finset.sum_congr rfl
  intro i hi
  rw [affine_second d _ _ _ _ _ _ hh, affine_second d _ _ _ _ _ _ hh,
    affine_second d _ _ _ _ _ _ hh]
  have hfirst := affine_first d (lin d u) b h x (coordinateVector d i 2)
    (hh.differentiableAt (by simp))
  change _ = _ at hfirst
  rw [show coordinateDerivative d i 2 (fun y => h (lin d u y + b)) x =
    coordinateDerivative d i 2 h (lin d u x + b) by
      simpa only [coordinateDerivative, lin_two] using hfirst]
  rw [lin_two, second_horizontal, ← cd_second d h _ hh i 2,
    ← cd_second d h _ hh i 0, ← cd_second d h _ hh i 1]
  have ht : (lin d u x + b) (i,2) = x (i,2) + Real.log ‖u i‖ := by
    simp [PiLp.add_apply, lin_apply, hb]
  have he : Real.exp (2 * (x (i,2) + Real.log ‖u i‖)) =
      Real.exp (2 * x (i,2)) * ‖u i‖ ^ 2 := by
    rw [mul_add, Real.exp_add]
    congr 1
    simpa using Real.exp_nat_mul (Real.log ‖u i‖) 2 |>.trans
      (congrArg (fun t : ℝ => t ^ 2) (Real.exp_log (norm_pos_iff.mpr (hu i))))
  rw [ht, he]
  simp only [Complex.real_smul]
  push_cast
  ring
private theorem laplacian_congr (d : ℕ) (h f : Space d → ℂ) (x : Space d)
    (he : h =ᶠ[nhds x] f) : laplacian d h x = laplacian d f x := by
  have hd (i : Fin d) (k : Fin 3) : coordinateDerivative d i k h =ᶠ[nhds x]
      coordinateDerivative d i k f := (he.fderiv (𝕜 := ℝ)).mono fun y hy => congrArg (fun A : Space d →L[ℝ] ℂ => A (coordinateVector d i k)) hy
  have hdd (i : Fin d) (k : Fin 3) := congrArg (fun A => A (coordinateVector d i k))
    ((hd i k).fderiv_eq (𝕜 := ℝ))
  have hd0 (i : Fin d) (k : Fin 3) := (hd i k).eq_of_nhds
  unfold laplacian
  apply Finset.sum_congr rfl
  intro i hi
  simp only [coordinateDerivative] at hd0 hdd ⊢
  rw [hdd, hdd, hdd, hd0]
private theorem laplacian_mul (d : ℕ) (h : Space d → ℂ) (x : Space d) (c : ℂ)
    (hh : ContDiffAt ℝ (⊤ : ℕ∞) h x) :
    laplacian d (fun y => c * h y) x = c * laplacian d h x := by
  have ht : ∀ᶠ y in nhds x, DifferentiableAt ℝ h y :=
    ((hh.of_le (show (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) by simp)).eventually (by simp)).mono
      (fun y hy => hy.differentiableAt (by simp))
  have he (i : Fin d) (k : Fin 3) : coordinateDerivative d i k (fun y => c * h y) =ᶠ[nhds x]
      (fun y => c * coordinateDerivative d i k h y) := by
    filter_upwards [ht] with y hy
    simpa [coordinateDerivative] using congrArg (fun A : Space d →L[ℝ] ℂ => A (coordinateVector d i k))
      (hy.hasFDerivAt.const_mul c).fderiv
  have hd (i : Fin d) (k : Fin 3) :
      coordinateDerivative d i k (coordinateDerivative d i k (fun y => c * h y)) x =
      c * coordinateDerivative d i k (coordinateDerivative d i k h) x := by
    change fderiv ℝ (coordinateDerivative d i k (fun y => c * h y)) x _ = _
    rw [(he i k).fderiv_eq]
    have hs : ContDiffAt ℝ (⊤ : ℕ∞) (coordinateDerivative d i k h) x :=
      (hh.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiffAt_const
    simpa [coordinateDerivative] using congrArg (fun A : Space d →L[ℝ] ℂ => A (coordinateVector d i k))
      ((hs.differentiableAt (by simp)).hasFDerivAt.const_mul c).fderiv
  unfold laplacian
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hd, hd, hd, (he i 2).eq_of_nhds]
  ring
private theorem upper_fst (A : Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (ha : A 1 0 = 0) (u : ℂ) (hr : A 0 0 = u * A 1 1) (z : KPArch.H3) :
    (KPArch.action A z).1 = u * z.1 + A 0 1 / A 1 1 := by
  have hd : A 1 1 ≠ 0 := by
    intro hz
    exact A.det_ne_zero (by simp [Matrix.det_fin_two, ha, hz])
  have hn : (‖A 1 1‖ ^ 2 : ℂ) = A 1 1 * star (A 1 1) := by
    simp [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  change _ / _ = _
  simp only [KPArch.actionDenominator, ha, zero_mul, zero_add, norm_zero, zero_pow,
    add_zero, hr, star_zero, mul_zero, zero_mul]
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, add_zero, Complex.ofReal_pow]
  rw [hn]
  have hs : star (A 1 1) ≠ 0 := star_ne_zero.mpr hd
  field_simp
  <;> ring
 def shift (d : ℕ) (u b : Fin d → ℂ) : Space d :=
  WithLp.toLp 2 (fun j => ![(b j.1).re, (b j.1).im, Real.log ‖u j.1‖] j.2)
private theorem upper_real (d : ℕ) (g : Fin d → Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (u : Fin d → ℂ) (hu : ∀ i, u i ≠ 0)
    (hz : ∀ i, g i 1 0 = 0) (hr : ∀ i, g i 0 0 = u i * g i 1 1)
    (x : Space d) : real d (KPArch.productAction d g (arch d x)) =
      lin d u x + shift d u (fun i => g i 0 1 / g i 1 1) := by
  ext ⟨i,k⟩
  fin_cases k
  · simp [real, KPArch.productAction, upper_fst _ (hz i) _ (hr i),
      lin_apply, shift, arch, Complex.mul_re]
  · simp [real, KPArch.productAction, upper_fst _ (hz i) _ (hr i),
      lin_apply, shift, arch, Complex.mul_im, add_comm]
  · simp [real, KPArch.productAction, KPCuspLogShape.upper_action_snd _ (hz i) _ (hu i) (hr i),
      lin_apply, shift, arch]
private theorem upper_equivariant_laplacian (d : ℕ)
    (g : Fin d → Matrix.GeneralLinearGroup (Fin 2) ℂ) (u : Fin d → ℂ)
    (hu : ∀ i, u i ≠ 0) (hz : ∀ i, g i 1 0 = 0) (hr : ∀ i, g i 0 0 = u i * g i 1 1)
    (h : Space d → ℂ) (x : Space d) (c : ℂ)
    (hc : (fun y => h (real d (KPArch.productAction d g (arch d y)))) =ᶠ[nhds x]
      (fun y => c * h y))
    (hx : ContDiffAt ℝ (⊤ : ℕ∞) h x)
    (hy : ContDiffAt ℝ (⊤ : ℕ∞) h (real d (KPArch.productAction d g (arch d x)))) :
    laplacian d h (real d (KPArch.productAction d g (arch d x))) = c * laplacian d h x := by
  simp only [upper_real d g u hu hz hr] at hc hy ⊢
  rw [← affine_laplacian d u _ (fun i => rfl) hu h x hy,
    laplacian_congr d _ _ x hc, laplacian_mul d h x c hx]

theorem laplacian_action_invariant (d : ℕ)
    (g : Fin d → Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (h : HyperbolicChart.Space d → ℂ) (x : HyperbolicChart.Space d) (c : ℂ)
    (hc : (fun y => h (real d (KPArch.productAction d g (arch d y)))) =ᶠ[nhds x]
      (fun y => c * h y))
    (hx : ContDiffAt ℝ (⊤ : ℕ∞) h x)
    (hy : ContDiffAt ℝ (⊤ : ℕ∞) h (real d (KPArch.productAction d g (arch d x)))) :
    HyperbolicChart.laplacian d h (real d (KPArch.productAction d g (arch d x))) =
      c * HyperbolicChart.laplacian d h x := by
  have hA : (CotangentLogCoframe.A d : Space d → KPArch.Space d) = arch d := by
    funext y
    ext i
    · apply Complex.ext <;> simp [CotangentLogCoframe.A_apply, arch]
    · rfl
  have hR : ((CotangentLogCoframe.A d).symm : KPArch.Space d → Space d) = real d := rfl
  have hp := KPShift68LaplacianInvariant.productAction_pullback_at d g h x
    (by simpa only [hA, hR] using hy)
  simp only [hA, hR] at hp
  rw [← hp, laplacian_congr d _ _ x hc, laplacian_mul d h x c hx]

theorem scalar_laplacian_continuousOn_and_invariant
    (G : KPCuspCharts.ChartOutput F hF S D)
    (v : Representative ζ hζ S ρ V T) :
    ContinuousOn (fun p => (star (v.scalar p) * v.laplacian p).re) {p | T < p.2} ∧
      ∀ p q : {p : KPCuspCharts.Coordinates F // T < p.2},
        KPCuspCharts.highRelation F S T p q →
          (star (v.scalar p.val) * v.laplacian p.val).re =
            (star (v.scalar q.val) * v.laplacian q.val).re := by
  constructor
  · apply continuousOn_of_forall_continuousAt
    intro p hp
    have hp' : T < KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F)
        (arch (KPCuspLogShape.dimension F)
          (real (KPCuspLogShape.dimension F) (KPCuspCharts.toArch F p))) := by
      rw [arch_real, KPCuspCharts.toArch_meanHeight F G.positive_dimension]
      exact hp
    have hv := representative_smoothAt v _ hp'
    have hlap : ContinuousAt
        (fun q : KPCuspCharts.Coordinates F =>
          HyperbolicChart.laplacian (KPCuspLogShape.dimension F)
            (v.val ∘ arch (KPCuspLogShape.dimension F))
            (real (KPCuspLogShape.dimension F) (KPCuspCharts.toArch F q))) p :=
      (laplacian_smoothAt _ _ _ hv).continuousAt.comp
        (f := fun q : KPCuspCharts.Coordinates F =>
          real (KPCuspLogShape.dimension F) (KPCuspCharts.toArch F q))
        chart_smooth.continuous.continuousAt
    have hsc : ContinuousAt v.scalar p := by
      have hopen : IsOpen {z : KPArch.Space (KPCuspLogShape.dimension F) |
          T < KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F) z} :=
        isOpen_lt continuous_const (smooth_mean _).continuous
      have h1 : ContinuousAt v.val (KPCuspCharts.toArch F p) :=
        v.smooth.continuousOn.continuousAt (hopen.mem_nhds (by
          show T < KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F)
            (KPCuspCharts.toArch F p)
          rw [KPCuspCharts.toArch_meanHeight F G.positive_dimension]
          exact hp))
      exact h1.comp (KPCuspCharts.toArch_contDiff F).continuous.continuousAt
    exact Complex.continuous_re.continuousAt.comp (hsc.star.mul hlap)
  · intro p q hrel
    change MulAction.orbitRel S (KPArch.Space (KPCuspLogShape.dimension F))
      (KPCuspCharts.toArch F p.val) (KPCuspCharts.toArch F q.val) at hrel
    obtain ⟨s, hs⟩ := hrel
    change KPCuspSiegel.action F (s : KPCuspArithmetic.PGL2 F)
      (KPCuspCharts.toArch F q.val) = KPCuspCharts.toArch F p.val at hs
    obtain ⟨A, hA, hAz⟩ := D.upper s.val s.property
    set g : Fin (KPCuspLogShape.dimension F) → Matrix.GeneralLinearGroup (Fin 2) ℂ :=
      fun i => Matrix.GeneralLinearGroup.map (KPCusp.complexPlace F i).embedding A with hg
    have hs' : KPArch.productAction (KPCuspLogShape.dimension F) g
        (KPCuspCharts.toArch F q.val) = KPCuspCharts.toArch F p.val := by
      have h1 := hs
      rw [← hA, KPCuspSiegel.action_mk] at h1
      simp only [KPCuspSiegel.glAction, hg] at h1
      exact h1
    have hcont_p : ContDiffAt ℝ (⊤ : ℕ∞)
        (v.val ∘ arch (KPCuspLogShape.dimension F))
        (real (KPCuspLogShape.dimension F) (KPCuspCharts.toArch F p.val)) :=
      representative_smoothAt v _ (by
        rw [arch_real, KPCuspCharts.toArch_meanHeight F G.positive_dimension]
        exact p.property)
    have hcont_q : ContDiffAt ℝ (⊤ : ℕ∞)
        (v.val ∘ arch (KPCuspLogShape.dimension F))
        (real (KPCuspLogShape.dimension F) (KPCuspCharts.toArch F q.val)) :=
      representative_smoothAt v _ (by
        rw [arch_real, KPCuspCharts.toArch_meanHeight F G.positive_dimension]
        exact q.property)
    have hc : (fun y : HyperbolicChart.Space (KPCuspLogShape.dimension F) =>
        (v.val ∘ arch (KPCuspLogShape.dimension F))
          (real (KPCuspLogShape.dimension F)
            (KPArch.productAction (KPCuspLogShape.dimension F) g
              (arch (KPCuspLogShape.dimension F) y)))) =ᶠ[nhds
          (real (KPCuspLogShape.dimension F) (KPCuspCharts.toArch F q.val))]
        (fun y => (KPCuspGenuineMonodromy.chi F ζ hζ (ρ s) : ℂ) *
          (v.val ∘ arch (KPCuspLogShape.dimension F)) y) := by
      have harch : ContinuousAt (arch (KPCuspLogShape.dimension F))
          (real (KPCuspLogShape.dimension F) (KPCuspCharts.toArch F q.val)) :=
        (smooth_arch _).continuous.continuousAt
      have hopen : {z : KPArch.Space (KPCuspLogShape.dimension F) |
          T < KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F) z} ∈
          nhds (KPCuspCharts.toArch F q.val) :=
        (isOpen_lt continuous_const (smooth_mean _).continuous).mem_nhds (by
          show T < KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F)
            (KPCuspCharts.toArch F q.val)
          rw [KPCuspCharts.toArch_meanHeight F G.positive_dimension]
          exact q.property)
      filter_upwards [harch.eventually hopen] with y hy
      have hys : KPArch.productAction (KPCuspLogShape.dimension F) g
          (arch (KPCuspLogShape.dimension F) y) =
          KPCuspSiegel.action F (s : KPCuspArithmetic.PGL2 F)
            (arch (KPCuspLogShape.dimension F) y) := by
        rw [← hA, KPCuspSiegel.action_mk]
        rfl
      simp only [Function.comp_apply, arch_real]
      rw [hys]
      exact v.equivariant s (arch (KPCuspLogShape.dimension F) y) hy
    let u : Fin (KPCuspLogShape.dimension F) → ℂ :=
      fun i => (KPCusp.complexPlace F i).embedding ((D.ratio s : Fˣ) : F)
    have hu : ∀ i, u i ≠ 0 := fun i =>
      (map_ne_zero (KPCusp.complexPlace F i).embedding).mpr (Units.ne_zero _)
    have hz : ∀ i, g i 1 0 = 0 := by
      intro i
      change (KPCusp.complexPlace F i).embedding (A 1 0) = 0
      simp [hAz]
    have hr : ∀ i, g i 0 0 = u i * g i 1 1 := by
      intro i
      change (KPCusp.complexPlace F i).embedding (A 0 0) = _
      rw [D.ratioFormula s A hA hAz, map_mul]
      rfl
    have hkey := upper_equivariant_laplacian (KPCuspLogShape.dimension F) g u hu hz hr
      (v.val ∘ arch (KPCuspLogShape.dimension F))
      (real (KPCuspLogShape.dimension F) (KPCuspCharts.toArch F q.val))
      (KPCuspGenuineMonodromy.chi F ζ hζ (ρ s) : ℂ) hc hcont_q
      (by rw [arch_real, hs']; exact hcont_p)
    have hlap : v.laplacian p.val =
        (KPCuspGenuineMonodromy.chi F ζ hζ (ρ s) : ℂ) * v.laplacian q.val := by
      have h := hkey
      rw [arch_real, hs'] at h
      simpa only [Representative.laplacian] using h
    have hsc : v.scalar p.val =
        (KPCuspGenuineMonodromy.chi F ζ hζ (ρ s) : ℂ) * v.scalar q.val := by
      have hq : T < KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F)
          (KPCuspCharts.toArch F q.val) := by
        rw [KPCuspCharts.toArch_meanHeight F G.positive_dimension]
        exact q.property
      have he := v.equivariant s (KPCuspCharts.toArch F q.val) hq
      rw [hs] at he
      simpa only [Representative.scalar] using he
    have hcc : star (KPCuspGenuineMonodromy.chi F ζ hζ (ρ s) : ℂ) *
        (KPCuspGenuineMonodromy.chi F ζ hζ (ρ s) : ℂ) = 1 := by
      rw [Complex.star_def, Complex.conj_mul', character_norm (ζ := ζ) (hζ := hζ) (ρ s)]
      norm_num
    calc (star (v.scalar p.val) * v.laplacian p.val).re
        = (star ((KPCuspGenuineMonodromy.chi F ζ hζ (ρ s) : ℂ) * v.scalar q.val) *
            ((KPCuspGenuineMonodromy.chi F ζ hζ (ρ s) : ℂ) * v.laplacian q.val)).re := by
          rw [hsc, hlap]
      _ = (star (v.scalar q.val) * v.laplacian q.val).re := by
          congr 1
          calc star ((KPCuspGenuineMonodromy.chi F ζ hζ (ρ s) : ℂ) * v.scalar q.val) *
                ((KPCuspGenuineMonodromy.chi F ζ hζ (ρ s) : ℂ) * v.laplacian q.val)
              = (star (KPCuspGenuineMonodromy.chi F ζ hζ (ρ s) : ℂ) *
                  (KPCuspGenuineMonodromy.chi F ζ hζ (ρ s) : ℂ)) *
                  (star (v.scalar q.val) * v.laplacian q.val) := by
                rw [star_mul]
                ring
            _ = star (v.scalar q.val) * v.laplacian q.val := by rw [hcc, one_mul]

end DedekindZetaZeroFree.KPCompactGreenRadialIntegrability

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.CuspDisintegration.AngularKernelsAndLevelCompatibility
section










noncomputable section
open scoped Classical NumberField
namespace DedekindZetaZeroFree.KPMsFixedHaar

theorem spherical_measure_forget
    {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : SphericalTransport F ζ hζ) (V U : Level F ζ hζ)
    (h : V.toOpenSubgroup.toSubgroup ≤ U.toOpenSubgroup.toSubgroup) :
    MeasureTheory.Measure.map (P.forget V U h) (sphericalMeasure F ζ hζ R P V) =
      sphericalMeasure F ζ hζ R P U := by
  unfold sphericalMeasure
  rw [MeasureTheory.Measure.map_map
    (P.forget_continuous V U h).measurable (P.continuous V).measurable]
  have he : P.forget V U h ∘ P.projection V = P.projection U := by
    funext x
    exact P.compatible V U h x
  rw [he]

section AngularMarginal
open MeasureTheory
open scoped ENNReal
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {hF : NumberField.InfinitePlace.nrRealPlaces F = 0} {U : Level F ζ hζ}
variable (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)

 theorem angular_measurable : Measurable (angularProjection A) := by
  apply Continuous.measurable
  apply continuous_sigma
  intro j
  exact continuous_sigmaMk.comp (Geometry A j).atlas.continuous_projection

private theorem kernel_angular_map (K : FiberKernel A) (ω : Omega A) :
    Measure.map (angularProjection A) (K.unipotent ω) = Measure.dirac ω := by
  rcases ω with ⟨j, b⟩
  induction b using QuotientAddGroup.induction_on with
  | H b =>
    obtain ⟨dn, hdn, hprob, hformula⟩ := K.fiber_formula j b
    letI := hprob
    haveI : DiscreteTopology (KPCuspCharts.translationLattice F (Parabolic A j).L) :=
      (Geometry A j).lattice.choose
    haveI : IsClosed (KPCuspCharts.translationLattice F (Parabolic A j).L :
        Set (KPCuspCharts.Horizontal F)) := AddSubgroup.isClosed_of_discreteTopology
    let lift := fun z : KPCuspCharts.Torus F (Parabolic A j).L =>
      (⟨j, (Geometry A j).atlas.lift (z,b)⟩ : CrossSection A)
    have hlift : Measurable lift := by
      apply Continuous.measurable
      exact continuous_sigmaMk.comp ((Geometry A j).atlas.continuous_lift.comp
        (continuous_id.prodMk continuous_const))
    have hconstant : angularProjection A ∘ lift = fun _ =>
        (⟨j, QuotientAddGroup.mk b⟩ : Omega A) := by
      funext z
      induction z using QuotientAddGroup.induction_on with
      | H x =>
        dsimp [lift, angularProjection]
        rw [(Geometry A j).atlas.lift_formula, (Geometry A j).atlas.projection_formula]
    rw [hformula, Measure.map_map (angular_measurable A) hlift, hconstant,
      Measure.map_const, measure_univ, one_smul]

 theorem kernel_angular_lintegral (K : FiberKernel A) (ω : Omega A)
    (f : Omega A → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f (angularProjection A x) ∂K.unipotent ω) = f ω := by
  rw [← lintegral_map hf (angular_measurable A), kernel_angular_map A K ω,
    lintegral_dirac' _ hf]

 theorem cross_section_inclusion_measurable (j : CuspIndex A) :
    Measurable (fun x => (⟨j,x⟩ : CrossSection A)) := by
  apply measurable_from_quotient.mpr
  have hmk : Continuous (fun p : KPCuspCharts.Cross F =>
      (⟨j, Quotient.mk _ p⟩ : CrossSection A)) :=
    continuous_sigmaMk.comp continuous_quotient_mk'
  exact hmk.measurable

 def weighted_section_measure (w : Fin A.componentCount → ℝ≥0∞) :
    Measure (CrossSection A) :=
  ∑ j : CuspIndex A,
    (w j.1 / ENNReal.ofReal (2 * (KPCuspLogShape.dimension F : ℝ))) •
      Measure.map (fun x => (⟨j, x⟩ : CrossSection A)) (Geometry A j).sectionMeasure

 theorem angular_marginal_of_disintegration (K : FiberKernel A)
    (w : Fin A.componentCount → ℝ≥0∞) (β : Measure (Omega A))
    (h : ∀ f : CrossSection A → ℝ≥0∞, Measurable f →
      (∑ j : CuspIndex A,
        (w j.1 / ENNReal.ofReal (2 * (KPCuspLogShape.dimension F : ℝ))) *
          ∫⁻ x, f ⟨j,x⟩ ∂(Geometry A j).sectionMeasure) =
        ∫⁻ ω, ∫⁻ x, f x ∂K.unipotent ω ∂β) :
    Measure.map (angularProjection A) (weighted_section_measure A w) = β := by
  apply Measure.ext
  intro E hE
  let f : Omega A → ℝ≥0∞ := E.indicator (fun _ => 1)
  have hf : Measurable f := measurable_const.indicator hE
  have hid := h (fun x => f (angularProjection A x)) (hf.comp (angular_measurable A))
  simp_rw [kernel_angular_lintegral A K _ f hf] at hid
  have he : (∫⁻ x, f (angularProjection A x) ∂weighted_section_measure A w) =
      ∑ j : CuspIndex A,
        (w j.1 / ENNReal.ofReal (2 * (KPCuspLogShape.dimension F : ℝ))) *
          ∫⁻ x, f (angularProjection A ⟨j,x⟩) ∂(Geometry A j).sectionMeasure := by
    simp only [weighted_section_measure, lintegral_finsetSum_measure, lintegral_smul_measure]
    apply Finset.sum_congr rfl
    intro j _
    have hm := cross_section_inclusion_measurable A j
    have hmf : Measurable (fun x => f (angularProjection A x)) :=
      hf.comp (angular_measurable A)
    rw [lintegral_map hmf hm]
    rfl
  calc
    _ = ∫⁻ x, f x ∂Measure.map (angularProjection A) (weighted_section_measure A w) :=
      (lintegral_indicator_one hE).symm
    _ = ∫⁻ x, f (angularProjection A x) ∂weighted_section_measure A w :=
      lintegral_map hf (angular_measurable A)
    _ = ∫⁻ ω, f ω ∂β := he.trans hid
    _ = β E := lintegral_indicator_one hE

 def weighted_angular_measure (w : Fin A.componentCount → ℝ≥0∞) :
    Measure (Omega A) :=
  Measure.map (angularProjection A) (weighted_section_measure A w)

private theorem weighted_section_mass (w : Fin A.componentCount → ℝ≥0∞) :
    weighted_section_measure A w Set.univ =
      ∑ j : CuspIndex A,
        (w j.1 / ENNReal.ofReal (2 * (KPCuspLogShape.dimension F : ℝ))) *
          (Geometry A j).sectionMeasure Set.univ := by
  simp only [weighted_section_measure, Measure.finsetSum_apply, Measure.smul_apply,
    smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [Measure.map_apply (cross_section_inclusion_measurable A j) MeasurableSet.univ,
    Set.preimage_univ]

private theorem weighted_angular_apply (w : Fin A.componentCount → ℝ≥0∞)
    (E : Set (Omega A)) (hE : MeasurableSet E) :
    weighted_angular_measure A w E =
      ∑ j : CuspIndex A,
        (w j.1 / ENNReal.ofReal (2 * (KPCuspLogShape.dimension F : ℝ))) *
          (Geometry A j).sectionMeasure
            ((fun x => (⟨j, (Geometry A j).atlas.projection x⟩ : Omega A)) ⁻¹' E) := by
  rw [weighted_angular_measure, Measure.map_apply (angular_measurable A) hE]
  simp only [weighted_section_measure, Measure.finsetSum_apply, Measure.smul_apply,
    smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [Measure.map_apply (cross_section_inclusion_measurable A j)
    ((angular_measurable A) hE)]
  rfl

 theorem weighted_section_finite (w : Fin A.componentCount → ℝ≥0∞)
    (hw : ∀ i, w i < ⊤) : IsFiniteMeasure (weighted_section_measure A w) := by
  constructor
  rw [weighted_section_mass A w]
  apply ENNReal.sum_lt_top.mpr
  intro j _
  apply ENNReal.mul_lt_top
  · apply ENNReal.div_lt_top (ne_of_lt (hw j.1))
    apply ne_of_gt
    apply ENNReal.ofReal_pos.mpr
    exact mul_pos (by norm_num) (Nat.cast_pos.mpr (KPCuspLogShape.dimension_pos F hF))
  · exact (Geometry A j).finite_sectionMeasure.measure_univ_lt_top

private theorem weighted_section_positive (w : Fin A.componentCount → ℝ≥0∞)
    (hw : ∀ i, 0 < w i) : weighted_section_measure A w Set.univ ≠ 0 := by
  apply ne_of_gt
  rw [weighted_section_mass A w]
  apply Finset.sum_pos_iff.mpr
  let i : Fin A.componentCount := ⟨0, A.positive_componentCount⟩
  let a : Fin (A.cuspAtlas i).cuspCount := ⟨0, (A.cuspAtlas i).positive_cuspCount⟩
  refine ⟨⟨i,a⟩, Finset.mem_univ _, ?_⟩
  apply ENNReal.mul_pos
  · exact ENNReal.div_ne_zero.mpr ⟨ne_of_gt (hw i), ENNReal.ofReal_ne_top⟩
  · exact (Geometry A ⟨i,a⟩).positive_sectionMeasure

private theorem weighted_angular_finite (w : Fin A.componentCount → ℝ≥0∞)
    (hw : ∀ i, w i < ⊤) : IsFiniteMeasure (weighted_angular_measure A w) := by
  letI := weighted_section_finite A w hw
  unfold weighted_angular_measure
  infer_instance

private theorem weighted_angular_positive (w : Fin A.componentCount → ℝ≥0∞)
    (hw : ∀ i, 0 < w i) : weighted_angular_measure A w Set.univ ≠ 0 := by
  rw [weighted_angular_measure, Measure.map_apply (angular_measurable A) MeasurableSet.univ,
    Set.preimage_univ]
  exact weighted_section_positive A w hw

private theorem weighted_angular_probability (w : Fin A.componentCount → ℝ≥0∞)
    (hpos : ∀ i, 0 < w i) (hfin : ∀ i, w i < ⊤) :
    IsProbabilityMeasure (probability A (weighted_angular_measure A w)) := by
  constructor
  simp only [probability, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (weighted_angular_positive A w hpos)
    (weighted_angular_finite A w hfin).measure_univ_lt_top.ne

end AngularMarginal

 theorem probability_map
    {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0} {V U : Level F ζ hζ}
    (AV : KPFiniteCuspAtlas.Atlas F ζ hζ hF V)
    (AU : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (βV : MeasureTheory.Measure (Omega AV)) (βU : MeasureTheory.Measure (Omega AU))
    (f : Omega AV → Omega AU) (hf : Measurable f)
    (hβ : MeasureTheory.Measure.map f βV = βU) :
    MeasureTheory.Measure.map f (probability AV βV) = probability AU βU := by
  have hmass : βV Set.univ = βU Set.univ := by
    rw [← hβ, MeasureTheory.Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ]
  simp only [probability]
  rw [MeasureTheory.Measure.map_smul _ hf.aemeasurable, hmass, hβ]

section FiniteIsotropyMeasureComparison
open MeasureTheory Set
open scoped ENNReal Pointwise

private theorem lintegral_constant_orbit_multiplicity
    {H X : Type*} [Group H] [Countable H] [MeasurableSpace X]
    [MulAction H X] [MeasurableConstSMul H X]
    (ν : Measure X) [SMulInvariantMeasure H X ν]
    {s t : Set X} (hs : IsFundamentalDomain H s ν)
    (ht : MeasurableSet t) (c : ℝ≥0∞)
    (hcount : ∀ᵐ x ∂ν.restrict s,
      (∑' g : H, (g • t).indicator (fun _ => (1 : ℝ≥0∞)) x) = c)
    (f : X → ℝ≥0∞) (hinv : ∀ (g : H) (x : X), f (g • x) = f x) :
    (∫⁻ x in t, f x ∂ν) = c * ∫⁻ x in s, f x ∂ν := by
  have hm : (Measure.sum fun g : H => ν.restrict (g • t ∩ s)) =
      c • ν.restrict s :=
    KPMeanZeroWeightedEnergy.GapCoercivity.CrossSection.OrbitMultiplicity.sum_restrict_of_constant_multiplicity
      ν s (fun g : H => g • t) (fun g => ht.const_smul g) c hcount
  calc
    (∫⁻ x in t, f x ∂ν) = ∑' g : H, ∫⁻ x in g • t ∩ s, f x ∂ν := by
      rw [hs.setLIntegral_eq_tsum']
      simp only [hinv]
    _ = ∫⁻ x, f x ∂(Measure.sum fun g : H => ν.restrict (g • t ∩ s)) := by
      rw [lintegral_sum_measure]
    _ = c * ∫⁻ x in s, f x ∂ν := by rw [hm, lintegral_smul_measure, smul_eq_mul]

private theorem rectangle_section_measure
    {F : Type} [Field F] [NumberField F]
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {S : Subgroup (KPCuspArithmetic.PGL2 F)} {D : KPCuspCharts.ParabolicData F S}
    (G : KPCuspCharts.ChartOutput F hF S D)
    (A : Set (KPCuspCharts.Horizontal F)) (B : Set (KPCuspCharts.Shape F))
    (hAm : MeasurableSet A) (hBm : MeasurableSet B)
    (hA : ∀ y : KPCuspCharts.Horizontal F, ∃! l : D.L,
      y + KPCuspCharts.embedding F l.val ∈ A)
    (hB : ∀ b : KPCuspCharts.Shape F, ∃! v : KPCuspLogShape.logLattice F hF D.E D.integralUnits,
      b + v.val ∈ B) :
    Measure.map (Quotient.mk (KPCuspCharts.crossRelation F S))
      ((volume.prod G.shapeMeasure).restrict (A ×ˢ B)) =
      (Nat.card (KPCuspCharts.kernelUnits F hF D.E D.integralUnits) : ℝ≥0∞) •
        G.sectionMeasure := by
  letI : Countable F := (Module.finBasis ℚ F).repr.injective.countable
  letI : Countable (Matrix (Fin 2) (Fin 2) F) := inferInstanceAs (Countable (Fin 2 → Fin 2 → F))
  letI : Countable (Matrix.GeneralLinearGroup (Fin 2) F) := Units.val_injective.countable
  letI : Countable (KPCuspArithmetic.PGL2 F) := Matrix.ProjGenLinGroup.mk_surjective.countable
  letI := KPCuspCharts.homeomorphAction G.crossAction
  letI : MeasurableConstSMul S (KPCuspCharts.Cross F) :=
    ⟨fun s => (G.crossAction s).continuous.measurable⟩
  letI := G.haar_shapeMeasure
  letI := G.finite_isotropy
  letI : SMulInvariantMeasure S (KPCuspCharts.Cross F) (volume.prod G.shapeMeasure) :=
    ⟨fun s E hE => by
      have hm := congrArg (fun ν : Measure (KPCuspCharts.Cross F) => ν E) (G.measure_invariant s)
      rw [Measure.map_apply (G.crossAction s).continuous.measurable hE] at hm
      exact hm⟩
  have hmk : ∀ (s : S) (x : KPCuspCharts.Cross F),
      Quotient.mk (KPCuspCharts.crossRelation F S) (G.crossAction s x) =
        Quotient.mk (KPCuspCharts.crossRelation F S) x := by
    intro s x
    apply Quotient.sound
    change MulAction.orbitRel S _
      (KPCuspCharts.toArch F (G.crossAction s x, 0)) (KPCuspCharts.toArch F (x, 0))
    apply MulAction.orbitRel_apply.mpr
    apply MulAction.mem_orbit_iff.mpr
    refine ⟨s, ?_⟩
    obtain ⟨M, hM, hc⟩ := D.upper s.val s.property
    change KPCuspSiegel.action F s.val (KPCuspCharts.toArch F (x, 0)) = _
    rw [G.actual_action s M hM hc, G.crossAction_formula s M hM hc]
    rfl
  have hc : (ENat.card (KPCuspCharts.kernelUnits F hF D.E D.integralUnits) : ℝ≥0∞) =
      (Nat.card (KPCuspCharts.kernelUnits F hF D.E D.integralUnits) : ℝ≥0∞) := by
    simp [ENat.card_eq_coe_natCard]
  apply Measure.ext
  intro E hE
  let f : KPCuspCharts.CrossQuotient F S → ℝ≥0∞ := E.indicator (fun _ => 1)
  have hf : Measurable f := measurable_const.indicator hE
  have heq := lintegral_constant_orbit_multiplicity (volume.prod G.shapeMeasure)
    G.isFundamentalDomain (hAm.prod hBm)
    (Nat.card (KPCuspCharts.kernelUnits F hF D.E D.integralUnits) : ℝ≥0∞)
    (Filter.Eventually.of_forall fun x =>
      (KPMeanZeroWeightedEnergy.GapCoercivity.CrossSection.rectangle_orbit_multiplicity
        G A hA B hB x).trans hc)
    (fun x => f (Quotient.mk (KPCuspCharts.crossRelation F S) x))
    (fun s x => congrArg f (hmk s x))
  rw [G.sectionMeasure_formula, Measure.smul_apply, smul_eq_mul]
  rw [← lintegral_map hf measurable_quotient_mk'',
    ← lintegral_map hf measurable_quotient_mk''] at heq
  simpa only [f, lintegral_indicator_const hE, one_mul] using heq

private theorem horizontal_domain_map
    {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [MeasurableSpace X] [BorelSpace X] [PolishSpace X]
    {L : AddSubgroup X} [Countable L] [T2Space (X ⧸ L)]
    [SecondCountableTopology (X ⧸ L)]
    (ν : Measure X) [ν.IsAddHaarMeasure] [ν.IsAddRightInvariant] [SigmaFinite ν]
    (μ : Measure (X ⧸ L)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    {A : Set X} (hA : IsAddFundamentalDomain L.op A ν) (hAfin : ν A ≠ ⊤) :
    Measure.map QuotientAddGroup.mk (ν.restrict A) = ν A • μ := by
  let μ' : Measure (X ⧸ L) := ν A • μ
  letI : Measure.IsAddLeftInvariant μ' := inferInstanceAs (Measure.IsAddLeftInvariant (ν A • μ))
  letI : IsFiniteMeasure μ' := ⟨by simp [μ', hAfin.lt_top]⟩
  letI : HasAddFundamentalDomain L.op X ν := hA.hasAddFundamentalDomain ν
  letI : AddQuotientMeasureEqMeasurePreimage ν μ' :=
    leftInvariantIsAddQuotientMeasureEqMeasurePreimage ν (by
      rw [hA.covolume_eq_volume ν]
      simp [μ'])
  exact (measurePreserving_quotientAddGroup_mk_of_AddQuotientMeasureEqMeasurePreimage ν hA μ').map_eq

private theorem rectangle_torus_measure
    {F : Type} [Field F] [NumberField F]
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {S : Subgroup (KPCuspArithmetic.PGL2 F)} {D : KPCuspCharts.ParabolicData F S}
    (G : KPCuspCharts.ChartOutput F hF S D)
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (q : KPCuspCharts.CrossQuotient F S → Y) (hq : Continuous q)
    (dn : Measure (KPCuspCharts.Torus F D.L)) (hdn : dn.IsAddHaarMeasure)
    (hprob : IsProbabilityMeasure dn)
    (A : Set (KPCuspCharts.Horizontal F)) (B : Set (KPCuspCharts.Shape F))
    (hAm : MeasurableSet A) (hAb : Bornology.IsBounded A)
    (hA : ∀ y : KPCuspCharts.Horizontal F, ∃! l : D.L,
      y + KPCuspCharts.embedding F l.val ∈ A) :
    Measure.map (q ∘ Quotient.mk (KPCuspCharts.crossRelation F S))
      ((volume.prod G.shapeMeasure).restrict (A ×ˢ B)) =
    (volume A) • Measure.map (q ∘ G.atlas.lift) (dn.prod (G.shapeMeasure.restrict B)) := by
  letI := hdn
  letI := hprob
  obtain ⟨hd, _⟩ := G.lattice
  letI := hd
  letI : DiscreteTopology (KPCuspCharts.translationLattice F D.L) := hd
  letI : IsClosed (KPCuspCharts.translationLattice F D.L : Set (KPCuspCharts.Horizontal F)) :=
    AddSubgroup.isClosed_of_discreteTopology
  letI : Countable (KPCuspCharts.translationLattice F D.L) :=
    countable_of_Lindelof_of_discrete
  letI := G.haar_shapeMeasure
  have hinj : Function.Injective (KPCuspCharts.embedding F) := by
    intro a c hac
    have h0 := congrFun hac ⟨0, G.positive_dimension⟩
    exact (KPCusp.complexPlace F ⟨0, G.positive_dimension⟩).embedding.injective h0
  have htiling : ∀ y : KPCuspCharts.Horizontal F,
      ∃! l : (KPCuspCharts.translationLattice F D.L).op, l +ᵥ y ∈ A := by
    intro y
    obtain ⟨a, ha, hau⟩ := hA y
    let l : KPCuspCharts.translationLattice F D.L :=
      ⟨KPCuspCharts.embedding F a.val, ⟨a.val, a.property, rfl⟩⟩
    refine ⟨⟨AddOpposite.op l.val, l.property⟩, ha, ?_⟩
    intro k hk
    obtain ⟨c, hc, hec⟩ := k.property
    have hkc : y + KPCuspCharts.embedding F c ∈ A := by
      change y + k.val.unop ∈ A at hk
      rwa [← hec] at hk
    have he := hau ⟨c, hc⟩ hkc
    apply Subtype.ext
    apply AddOpposite.unop_injective
    exact hec.symm.trans (congrArg (fun x : D.L => KPCuspCharts.embedding F x.val) he)
  have hfd : IsAddFundamentalDomain (KPCuspCharts.translationLattice F D.L).op A volume :=
    IsAddFundamentalDomain.mk' hAm.nullMeasurableSet htiling
  have hm := horizontal_domain_map volume dn hfd hAb.measure_lt_top.ne
  have hcomp : (q ∘ G.atlas.lift) ∘ Prod.map QuotientAddGroup.mk id =
      q ∘ Quotient.mk (KPCuspCharts.crossRelation F S) := by
    funext p
    exact congrArg q (G.atlas.lift_formula p.1 p.2)
  rw [← Measure.prod_restrict]
  calc
    _ = Measure.map (q ∘ G.atlas.lift) ((Measure.map QuotientAddGroup.mk (volume.restrict A)).prod
        (G.shapeMeasure.restrict B)) := by
      have hp : (Measure.map (QuotientAddGroup.mk : KPCuspCharts.Horizontal F → KPCuspCharts.Torus F D.L) (volume.restrict A)).prod
          (G.shapeMeasure.restrict B) = Measure.map (Prod.map QuotientAddGroup.mk id)
          ((volume.restrict A).prod (G.shapeMeasure.restrict B)) := by
        simpa only [Measure.map_id] using Measure.map_prod_map (volume.restrict A)
          (G.shapeMeasure.restrict B) QuotientAddGroup.continuous_mk.measurable measurable_id
      rw [hp, Measure.map_map (hq.comp G.atlas.continuous_lift).measurable
        (QuotientAddGroup.continuous_mk.measurable.prodMap measurable_id), hcomp]
    _ = _ := by
      rw [hm, Measure.prod_smul_left]
      exact Measure.map_smul (volume A) (hq.comp G.atlas.continuous_lift).measurable.aemeasurable

private theorem section_torus_representation
    {F : Type} [Field F] [NumberField F]
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {S : Subgroup (KPCuspArithmetic.PGL2 F)} {D : KPCuspCharts.ParabolicData F S}
    (G : KPCuspCharts.ChartOutput F hF S D)
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (q : KPCuspCharts.CrossQuotient F S → Y) (hq : Continuous q) (hqm : Measurable q)
    (dn : Measure (KPCuspCharts.Torus F D.L)) (hdn : dn.IsAddHaarMeasure)
    (hprob : IsProbabilityMeasure dn) :
    ∃ B : Set (KPCuspCharts.Shape F), ∃ c : ℝ≥0∞,
      MeasurableSet B ∧ Bornology.IsBounded B ∧ c < ⊤ ∧
      Measure.map q G.sectionMeasure =
        c • Measure.map (q ∘ G.atlas.lift) (dn.prod (G.shapeMeasure.restrict B)) := by
  obtain ⟨A, B, hAm, hAb, hBm, hBb, hA, hB⟩ :=
    KPMeanZeroWeightedEnergy.GapCoercivity.CrossSection.actual_exact_comparison_rectangle G
  let m : ℝ≥0∞ := Nat.card (KPCuspCharts.kernelUnits F hF D.E D.integralUnits)
  letI := G.finite_isotropy
  have hm0 : m ≠ 0 := by
    dsimp [m]
    exact_mod_cast (Nat.card_pos (α := KPCuspCharts.kernelUnits F hF D.E D.integralUnits)).ne'
  have hmfin : m ≠ ⊤ := ENNReal.natCast_ne_top _
  have he := congrArg (Measure.map q) (rectangle_section_measure G A B hAm hBm hA hB)
  rw [Measure.map_map hqm measurable_quotient_mk'',
    Measure.map_smul _ hqm.aemeasurable] at he
  rw [rectangle_torus_measure G q hq dn hdn hprob A B hAm hAb hA] at he
  change (volume A) • Measure.map (q ∘ G.atlas.lift) (dn.prod (G.shapeMeasure.restrict B)) =
    m • Measure.map q G.sectionMeasure at he
  refine ⟨B, m⁻¹ * volume A, hBm, hBb, ?_, ?_⟩
  · exact ENNReal.mul_lt_top (ENNReal.inv_ne_top.mpr hm0).lt_top hAb.measure_lt_top
  · have he' := congrArg (fun μ : Measure Y => m⁻¹ • μ) he
    simpa only [smul_smul, ENNReal.inv_mul_cancel hm0 hmfin, one_smul] using he'.symm

section LocalSection
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {hF : NumberField.InfinitePlace.nrRealPlaces F = 0} {U : Level F ζ hζ}
variable (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)

private theorem kernel_lintegral_measurable (K : FiberKernel A)
    (f : CrossSection A → ℝ≥0∞) (hf : Measurable f) :
    Measurable (fun ω => ∫⁻ x, f x ∂K.unipotent ω) := by
  exact (Measure.measurable_lintegral hf).comp
    (Measure.measurable_of_measurable_coe K.unipotent K.measurable_kernel)

private theorem local_section_disintegration (K : FiberKernel A) (j : CuspIndex A)
    (f : CrossSection A → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f ⟨j,x⟩ ∂(Geometry A j).sectionMeasure) =
      ∫⁻ ω, ∫⁻ x, f x ∂K.unipotent ω
        ∂Measure.map (fun x => (⟨j, (Geometry A j).atlas.projection x⟩ : Omega A))
          (Geometry A j).sectionMeasure := by
  obtain ⟨dn, hdn, hprob, _⟩ := K.fiber_formula j 0
  letI := hdn
  letI := hprob
  letI := (Geometry A j).haar_shapeMeasure
  letI : DiscreteTopology (KPCuspCharts.translationLattice F (Parabolic A j).L) :=
    (Geometry A j).lattice.choose
  letI : IsClosed (KPCuspCharts.translationLattice F (Parabolic A j).L :
      Set (KPCuspCharts.Horizontal F)) := AddSubgroup.isClosed_of_discreteTopology
  obtain ⟨B, c, hBm, hBb, hc, hrep⟩ := section_torus_representation (Geometry A j)
    (fun x => (⟨j,x⟩ : CrossSection A)) continuous_sigmaMk
    (cross_section_inclusion_measurable A j) dn hdn hprob
  let lift := fun p : KPCuspCharts.Torus F (Parabolic A j).L × KPCuspCharts.Shape F =>
    (⟨j, (Geometry A j).atlas.lift p⟩ : CrossSection A)
  change Measure.map (fun x => (⟨j,x⟩ : CrossSection A)) (Geometry A j).sectionMeasure =
    c • Measure.map lift (dn.prod ((Geometry A j).shapeMeasure.restrict B)) at hrep
  have hliftc : Continuous lift :=
    (continuous_sigmaMk (σ := fun j : CuspIndex A => KPCuspCharts.CrossQuotient F
        (KPCuspArithmetic.conjugatedStabilizer F
          (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative j.1))
          ((A.cuspAtlas j.1).cusp j.2) ((A.cuspAtlas j.1).representative j.2))) (i := j)).comp
      (Geometry A j).atlas.continuous_lift
  have hlift : Measurable lift := hliftc.measurable
  have hbase : angularProjection A ∘ lift =
      fun p => (⟨j, QuotientAddGroup.mk p.2⟩ : Omega A) := by
    funext p
    obtain ⟨z,b⟩ := p
    induction z using QuotientAddGroup.induction_on with
    | H z =>
      dsimp [lift, angularProjection]
      rw [(Geometry A j).atlas.lift_formula, (Geometry A j).atlas.projection_formula]
  have hformula (b : KPCuspCharts.Shape F) :
      K.unipotent ⟨j, QuotientAddGroup.mk b⟩ =
        Measure.map (fun z => lift (z,b)) dn := by
    obtain ⟨ν, hν, hpν, heν⟩ := K.fiber_formula j b
    letI := hν
    letI := hpν
    letI := (Geometry A j).compact_torus
    letI : DiscreteTopology (KPCuspCharts.translationLattice F (Parabolic A j).L) :=
      (Geometry A j).lattice.choose
    letI : IsClosed (KPCuspCharts.translationLattice F (Parabolic A j).L :
        Set (KPCuspCharts.Horizontal F)) := AddSubgroup.isClosed_of_discreteTopology
    have he : ν = dn := Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure ν dn
    simpa only [he] using heν
  have hinc := cross_section_inclusion_measurable A j
  have hang := angular_measurable A
  have hmarg : Measure.map
      (fun x => (⟨j, (Geometry A j).atlas.projection x⟩ : Omega A))
      (Geometry A j).sectionMeasure =
      c • Measure.map (angularProjection A ∘ lift)
        (dn.prod ((Geometry A j).shapeMeasure.restrict B)) := by
    have he := congrArg (Measure.map (angularProjection A)) hrep
    rw [Measure.map_map hang hinc, Measure.map_smul _ hang.aemeasurable,
      Measure.map_map hang hlift] at he
    exact he
  rw [← lintegral_map hf hinc, hrep, lintegral_smul_measure,
    lintegral_map hf hlift, lintegral_prod_symm' (fun p => f (lift p)) (hf.comp hlift),
    hmarg, lintegral_smul_measure,
    lintegral_map (kernel_lintegral_measurable A K f hf) (hang.comp hlift)]
  simp only [smul_eq_mul]
  congr 1
  rw [lintegral_prod_symm' (fun p => ∫⁻ x, f x ∂K.unipotent ((angularProjection A ∘ lift) p))
    ((kernel_lintegral_measurable A K f hf).comp (hang.comp hlift))]
  change (∫⁻ b in B, ∫⁻ z, f (lift (z,b)) ∂dn ∂(Geometry A j).shapeMeasure) =
    ∫⁻ b in B, ∫⁻ z, ∫⁻ x, f x ∂K.unipotent ((angularProjection A ∘ lift) (z,b))
      ∂dn ∂(Geometry A j).shapeMeasure
  rw [hbase]
  apply lintegral_congr
  intro b
  dsimp only
  have hlb : Measurable (fun z => lift (z,b)) := hlift.comp (measurable_id.prodMk measurable_const)
  rw [hformula, lintegral_map hf hlb]
  simp only [lintegral_const, measure_univ, mul_one]

private theorem weighted_section_disintegration (K : FiberKernel A)
    (w : Fin A.componentCount → ℝ≥0∞)
    (f : CrossSection A → ℝ≥0∞) (hf : Measurable f) :
    (∑ j : CuspIndex A,
      (w j.1 / ENNReal.ofReal (2 * (KPCuspLogShape.dimension F : ℝ))) *
        ∫⁻ x, f ⟨j,x⟩ ∂(Geometry A j).sectionMeasure) =
      ∫⁻ ω, ∫⁻ x, f x ∂K.unipotent ω ∂weighted_angular_measure A w := by
  rw [weighted_angular_measure, weighted_section_measure,
    Measure.map_finset_sum' (angular_measurable A).aemeasurable]
  simp only [lintegral_finsetSum_measure]
  apply Finset.sum_congr rfl
  intro j _
  rw [Measure.map_smul _ (angular_measurable A).aemeasurable,
    Measure.map_map (angular_measurable A) (cross_section_inclusion_measurable A j),
    lintegral_smul_measure]
  exact congrArg (fun t => (w j.1 / ENNReal.ofReal
    (2 * (KPCuspLogShape.dimension F : ℝ))) * t)
    (local_section_disintegration A K j f hf)

end LocalSection

end FiniteIsotropyMeasureComparison

namespace PinnedRadialCharts

 theorem actual_coordinate_relation
    {F : Type} [Field F] [NumberField F]
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {S : Subgroup (KPCuspArithmetic.PGL2 F)} {D : KPCuspCharts.ParabolicData F S}
    (G : KPCuspCharts.ChartOutput F hF S D) (p q : KPCuspCharts.Coordinates F) :
    KPCuspCharts.totalRelation F S p q ↔
      ∃ g : S, (G.crossAction g q.1, q.2) = p := by
  change (∃ g : S, g • KPCuspCharts.toArch F q = KPCuspCharts.toArch F p) ↔ _
  have ha (g : S) (q : KPCuspCharts.Coordinates F) :
      g • KPCuspCharts.toArch F q = KPCuspCharts.toArch F (G.crossAction g q.1, q.2) := by
    obtain ⟨M, hM, hc⟩ := D.upper g.val g.property
    change KPCuspSiegel.action F g.val _ = _
    rw [G.actual_action g M hM hc, G.crossAction_formula g M hM hc]
    rfl
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨g, (KPCuspCharts.toArchHomeomorph F G.positive_dimension).injective
      ((ha g q).symm.trans hg)⟩
  · rintro ⟨g, hg⟩
    exact ⟨g, (ha g q).trans (congrArg (KPCuspCharts.toArch F) hg)⟩

 def coordinate_shear
    {F : Type} [Field F] [NumberField F]
    (a : ℝ → KPCuspCharts.Shape F) (ha : Continuous a) :
    KPCuspCharts.Coordinates F ≃ₜ KPCuspCharts.Coordinates F where
  toFun p := ((p.1.1, p.1.2 + a p.2), p.2)
  invFun p := ((p.1.1, p.1.2 - a p.2), p.2)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := (continuous_fst.fst.prodMk
    (continuous_fst.snd.add (ha.comp continuous_snd))).prodMk continuous_snd
  continuous_invFun := (continuous_fst.fst.prodMk
    (continuous_fst.snd.sub (ha.comp continuous_snd))).prodMk continuous_snd

 theorem coordinate_shear_relation
    {F : Type} [Field F] [NumberField F]
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {S : Subgroup (KPCuspArithmetic.PGL2 F)} {D : KPCuspCharts.ParabolicData F S}
    (G : KPCuspCharts.ChartOutput F hF S D)
    (a : ℝ → KPCuspCharts.Shape F) (ha : Continuous a)
    (p q : KPCuspCharts.Coordinates F) :
    KPCuspCharts.totalRelation F S (coordinate_shear a ha p) (coordinate_shear a ha q) ↔
      KPCuspCharts.totalRelation F S p q := by
  rw [actual_coordinate_relation G, actual_coordinate_relation G]
  have hc (g : S) (p : KPCuspCharts.Cross F) (b : KPCuspCharts.Shape F) :
      G.crossAction g (p.1, p.2 + b) = ((G.crossAction g p).1, (G.crossAction g p).2 + b) := by
    obtain ⟨M, hM, hM0⟩ := D.upper g.val g.property
    rw [G.crossAction_formula g M hM hM0, G.crossAction_formula g M hM hM0]
    dsimp [KPCuspCharts.crossAffine, KPCuspCharts.affine]
    congr 1
    abel
  change (∃ g : S, (G.crossAction g (q.1.1, q.1.2 + a q.2), q.2) =
    coordinate_shear a ha p) ↔ _
  have he (g : S) : (G.crossAction g (q.1.1, q.1.2 + a q.2), q.2) =
      coordinate_shear a ha (G.crossAction g q.1, q.2) := by
    rw [hc]
    rfl
  simp only [he, (coordinate_shear a ha).injective.eq_iff]

 def actual_shape_translation
    {F : Type} [Field F] [NumberField F]
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {S : Subgroup (KPCuspArithmetic.PGL2 F)} {D : KPCuspCharts.ParabolicData F S}
    (G : KPCuspCharts.ChartOutput F hF S D) (b : KPCuspCharts.Shape F) :
    KPCuspCharts.CrossQuotient F S ≃ₜ KPCuspCharts.CrossQuotient F S :=
  Homeomorph.Quotient.congr
    (Homeomorph.prodCongr (Homeomorph.refl _) (Homeomorph.addRight b))
    (fun p q => by
      change KPCuspCharts.totalRelation F S (p,0) (q,0) ↔
        KPCuspCharts.totalRelation F S ((p.1,p.2+b),0) ((q.1,q.2+b),0)
      exact (coordinate_shear_relation G (fun _ => b) continuous_const (p,0) (q,0)).symm)

 theorem actual_shape_translation_formula
    {F : Type} [Field F] [NumberField F]
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {S : Subgroup (KPCuspArithmetic.PGL2 F)} {D : KPCuspCharts.ParabolicData F S}
    (G : KPCuspCharts.ChartOutput F hF S D) (b : KPCuspCharts.Shape F)
    (p : KPCuspCharts.Cross F) :
    actual_shape_translation G b (Quotient.mk _ p) =
      Quotient.mk _ (p.1,p.2+b) := rfl

 def sheared_high_presentation
    {F : Type} [Field F] [NumberField F]
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {S : Subgroup (KPCuspArithmetic.PGL2 F)} {D : KPCuspCharts.ParabolicData F S}
    (G : KPCuspCharts.ChartOutput F hF S D)
    (a : ℝ → KPCuspCharts.Shape F) (ha : Continuous a) (T : ℝ) :
    KPCuspCharts.CrossQuotient F S × Set.Ioi T ≃ₜ KPCuspCharts.HighQuotient F S T :=
  (G.highPresentation T).trans (Homeomorph.Quotient.congr
    ((coordinate_shear a ha).subtype (fun _ => Iff.rfl))
    (fun p q => (coordinate_shear_relation G a ha p.val q.val).symm))

private theorem sheared_high_presentation_formula
    {F : Type} [Field F] [NumberField F]
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {S : Subgroup (KPCuspArithmetic.PGL2 F)} {D : KPCuspCharts.ParabolicData F S}
    (G : KPCuspCharts.ChartOutput F hF S D)
    (a : ℝ → KPCuspCharts.Shape F) (ha : Continuous a) (T : ℝ)
    (p : KPCuspCharts.Cross F) (t : Set.Ioi T) :
    sheared_high_presentation G a ha T (Quotient.mk _ p, t) =
      Quotient.mk _ (⟨((p.1, p.2 + a t.val), t.val), t.property⟩ :
        {p : KPCuspCharts.Coordinates F // T < p.2}) := by
  dsimp [sheared_high_presentation]
  rw [G.highPresentation_formula]
  rfl

 theorem sectionShape_continuous
    (F : Type) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (w : NumberField.InfinitePlace F) : Continuous (sectionShape F hF w) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  have hl : Continuous (fun r : Radius => Real.log r.val) :=
    continuous_subtype_val.log (fun r => ne_of_gt r.property)
  by_cases hi : KPCusp.complexPlace F i = w
  · convert (hl.div_const 2).sub (hl.div_const
      (2 * (KPCuspLogShape.dimension F : ℝ))) using 1
    funext r
    simp [hi]
  · convert (continuous_const (y := (0 : ℝ))).sub (hl.div_const
      (2 * (KPCuspLogShape.dimension F : ℝ))) using 1
    funext r
    simp [hi]

 def radius_log_homeomorph
    (F : Type) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0) : Radius ≃ₜ ℝ where
  toFun r := logHeight (F := F) r.val
  invFun t := ⟨Real.exp (2 * (KPCuspLogShape.dimension F : ℝ) * t), Real.exp_pos _⟩
  left_inv r := by
    apply Subtype.ext
    dsimp [logHeight]
    rw [mul_div_cancel₀ _ (ne_of_gt (mul_pos (by norm_num)
      (Nat.cast_pos.mpr (KPCuspLogShape.dimension_pos F hF)))), Real.exp_log r.property]
  right_inv t := by
    dsimp [logHeight]
    rw [Real.log_exp, mul_div_cancel_left₀ t (ne_of_gt (mul_pos (by norm_num)
      (Nat.cast_pos.mpr (KPCuspLogShape.dimension_pos F hF))))]
  continuous_toFun := (continuous_subtype_val.log (fun r => ne_of_gt r.property)).div_const _
  continuous_invFun := (Real.continuous_exp.comp
    (continuous_const.mul continuous_id)).subtype_mk _

 def high_radius_log_homeomorph
    (F : Type) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (Y : ℝ) (hY : 0 < Y) : Set.Ioi Y ≃ₜ Set.Ioi (logHeight (F := F) Y) where
  toFun r := ⟨logHeight (F := F) r.val, by
    change Real.log Y / (2 * (KPCuspLogShape.dimension F : ℝ)) <
      Real.log r.val / (2 * (KPCuspLogShape.dimension F : ℝ))
    apply (div_lt_div_iff_of_pos_right (mul_pos (by norm_num)
      (Nat.cast_pos.mpr (KPCuspLogShape.dimension_pos F hF)))).mpr
    exact Real.log_lt_log hY r.property⟩
  invFun t := ⟨Real.exp (2 * (KPCuspLogShape.dimension F : ℝ) * t.val), by
    change Y < Real.exp (2 * (KPCuspLogShape.dimension F : ℝ) * t.val)
    calc Y = Real.exp (Real.log Y) := (Real.exp_log hY).symm
         _ < _ := Real.exp_lt_exp.mpr (by
           have ht : Real.log Y < t.val * (2 * (KPCuspLogShape.dimension F : ℝ)) :=
             (div_lt_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2)
               (Nat.cast_pos.mpr (KPCuspLogShape.dimension_pos F hF)))).mp t.property
           simpa only [mul_comm] using ht)⟩
  left_inv r := by
    apply Subtype.ext
    have he := congrArg (fun r : Radius => r.val) ((radius_log_homeomorph F hF).left_inv
      ⟨r.val, lt_trans hY r.property⟩)
    exact he
  right_inv t := by
    apply Subtype.ext
    exact (radius_log_homeomorph F hF).right_inv t.val
  continuous_toFun := (((continuous_subtype_val.log (fun r =>
    ne_of_gt (lt_trans hY r.property))).div_const _)).subtype_mk _
  continuous_invFun := (Real.continuous_exp.comp
    (continuous_const.mul continuous_subtype_val)).subtype_mk _

 def pinned_radial_presentation
    {F : Type} [Field F] [NumberField F]
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {S : Subgroup (KPCuspArithmetic.PGL2 F)} {D : KPCuspCharts.ParabolicData F S}
    (G : KPCuspCharts.ChartOutput F hF S D)
    (w : NumberField.InfinitePlace F) (Y : ℝ) (hY : 0 < Y) :
    KPCuspCharts.CrossQuotient F S × Set.Ioi Y ≃ₜ
      KPCuspCharts.HighQuotient F S (logHeight (F := F) Y) :=
  (Homeomorph.prodCongr (Homeomorph.refl _) (high_radius_log_homeomorph F hF Y hY)).trans
    (sheared_high_presentation G
      (sectionShape F hF w ∘ (radius_log_homeomorph F hF).symm)
      ((sectionShape_continuous F hF w).comp (radius_log_homeomorph F hF).symm.continuous)
      (logHeight (F := F) Y))

private theorem pinned_radial_presentation_formula
    {F : Type} [Field F] [NumberField F]
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {S : Subgroup (KPCuspArithmetic.PGL2 F)} {D : KPCuspCharts.ParabolicData F S}
    (G : KPCuspCharts.ChartOutput F hF S D)
    (w : NumberField.InfinitePlace F) (Y : ℝ) (hY : 0 < Y)
    (p : KPCuspCharts.Cross F) (r : Set.Ioi Y) :
    pinned_radial_presentation G w Y hY (Quotient.mk _ p, r) =
      Quotient.mk _ (⟨((p.1, p.2 + sectionShape F hF w
        ⟨r.val, lt_trans hY r.property⟩), logHeight (F := F) r.val),
          (high_radius_log_homeomorph F hF Y hY r).property⟩ :
        {p : KPCuspCharts.Coordinates F // logHeight (F := F) Y < p.2}) := by
  change sheared_high_presentation G _ _ _
    (Quotient.mk _ p, high_radius_log_homeomorph F hF Y hY r) = _
  rw [sheared_high_presentation_formula]
  congr 1
  apply Subtype.ext
  have he := (radius_log_homeomorph F hF).symm_apply_apply
    (⟨r.val, lt_trans hY r.property⟩ : Radius)
  change (radius_log_homeomorph F hF).symm (logHeight (F := F) r.val) = _ at he
  simp only [Function.comp_apply]
  rw [show (high_radius_log_homeomorph F hF Y hY r).val =
    logHeight (F := F) r.val from rfl, he]

section PinnedLocalEnd
open Topology
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {hF : NumberField.InfinitePlace.nrRealPlaces F = 0} {U : Level F ζ hζ}
variable (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)

 def high_inclusion (j : CuspIndex A) (T : ℝ) (hT : A.threshold ≤ T) :=
  ((Geometry A j).highPresentation A.threshold) ∘
    Prod.map id (Set.inclusion (show Set.Ioi T ⊆ Set.Ioi A.threshold from
      fun _ hx => lt_of_le_of_lt hT hx)) ∘ ((Geometry A j).highPresentation T).symm
private theorem high_inclusion_open (j : CuspIndex A) (T : ℝ) (hT : A.threshold ≤ T) :
    IsOpenEmbedding (high_inclusion A j T hT) := by
  apply (Geometry A j).highPresentation A.threshold |>.isOpenEmbedding.comp
  apply IsOpenEmbedding.comp _ ((Geometry A j).highPresentation T).symm.isOpenEmbedding
  exact IsOpenEmbedding.id.prodMap (.inclusion _ (isOpen_Ioi.preimage continuous_subtype_val))
private theorem high_end_factor (j : CuspIndex A) (T : ℝ) (hT : A.threshold ≤ T) :
    KPFiniteCuspAtlas.endMap F
      (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative j.1))
      ((A.cuspAtlas j.1).cusp j.2) ((A.cuspAtlas j.1).representative j.2) T =
    KPFiniteCuspAtlas.endMap F
      (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative j.1))
      ((A.cuspAtlas j.1).cusp j.2) ((A.cuspAtlas j.1).representative j.2) A.threshold ∘
        high_inclusion A j T hT := by
  funext z
  obtain ⟨⟨q,t⟩,rfl⟩ := ((Geometry A j).highPresentation T).surjective z
  dsimp only [Function.comp_apply, high_inclusion]
  rw [Homeomorph.symm_apply_apply]
  induction q using Quotient.inductionOn with
  | h p =>
    dsimp only [Prod.map, id_eq]
    rw [(Geometry A j).highPresentation_formula, (Geometry A j).highPresentation_formula]
    rfl
private theorem high_end_open (j : CuspIndex A) (T : ℝ) (hT : A.threshold ≤ T) :
    IsOpenEmbedding (KPFiniteCuspAtlas.endMap F
      (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative j.1))
      ((A.cuspAtlas j.1).cusp j.2) ((A.cuspAtlas j.1).representative j.2) T) := by
  rw [high_end_factor A j T hT]
  apply IsOpenEmbedding.comp _ (high_inclusion_open A j T hT)
  refine ⟨?_, ?_⟩
  · have he := (A.cuspAtlas j.1).end_embedding j.2
    rw [A.common_threshold j.1] at he
    exact he
  · rw [KPFiniteCuspAtlas.endMap_range F (Geometry A j).positive_dimension]
    simpa only [A.common_threshold j.1] using (A.cuspAtlas j.1).open_ends j.2

private theorem sigma_open_embedding {ι : Type*} {σ : ι → Type*} {X : Type*}
    [∀ i, TopologicalSpace (σ i)] [TopologicalSpace X]
    (f : (Σ i, σ i) → X)
    (hf : ∀ i, IsOpenEmbedding (fun x => f ⟨i,x⟩))
    (hd : Pairwise (fun i j => Disjoint (Set.range (fun x => f ⟨i,x⟩))
      (Set.range (fun x => f ⟨j,x⟩)))) : IsOpenEmbedding f := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
  · exact continuous_sigma (fun i => (hf i).continuous)
  · rintro ⟨i,x⟩ ⟨j,y⟩ he
    by_cases hij : i = j
    · subst j
      exact congrArg (Sigma.mk i) ((hf i).injective he)
    · exact False.elim (Set.disjoint_left.mp (hd hij) (Set.mem_range_self x)
        (show f ⟨i,x⟩ ∈ Set.range (fun y => f ⟨j,y⟩) from ⟨y,he.symm⟩))
  · exact isOpenMap_sigma.mpr (fun i => (hf i).isOpenMap)
private theorem actual_component_open (i : Fin A.componentCount) :
    IsOpenEmbedding (KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative i)) := by
  have he : KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative i) =
      A.components ∘ Sigma.mk i := by
    funext x
    exact (A.components_formula i x).symm
  rw [he]
  exact A.components.isOpenEmbedding.comp IsOpenEmbedding.sigmaMk
private theorem endSet_mono (j : CuspIndex A) {T S : ℝ} (h : S ≤ T) :
    KPFiniteCuspAtlas.endSet F
      (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative j.1))
      ((A.cuspAtlas j.1).representative j.2) T ⊆
    KPFiniteCuspAtlas.endSet F
      (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative j.1))
      ((A.cuspAtlas j.1).representative j.2) S := by
  apply Set.image_mono
  apply Set.image_mono
  exact fun _ hx => lt_of_le_of_lt h hx
private theorem component_ends_disjoint (T : ℝ) (hT : A.threshold ≤ T) :
    Pairwise fun j k : CuspIndex A => Disjoint
      (KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative j.1) ''
        KPFiniteCuspAtlas.endSet F
          (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative j.1))
          ((A.cuspAtlas j.1).representative j.2) T)
      (KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative k.1) ''
        KPFiniteCuspAtlas.endSet F
          (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative k.1))
          ((A.cuspAtlas k.1).representative k.2) T) := by
  rintro ⟨i,a⟩ ⟨l,b⟩ hne
  apply Set.disjoint_left.mpr
  rintro x ⟨y,hy,rfl⟩ ⟨z,hz,he⟩
  have hec : A.components ⟨l,z⟩ = A.components ⟨i,y⟩ := by
    simpa only [A.components_formula] using he
  have hs := A.components.injective hec
  have hil : l = i := congrArg Sigma.fst hs
  subst l
  have hab : a ≠ b := fun h => hne (congrArg (Sigma.mk i) h)
  have hyz : z = y := by simpa only [Sigma.mk.inj_iff, heq_eq_eq, true_and] using hs
  subst z
  have hd := (A.cuspAtlas i).disjoint_ends hab
  apply Set.disjoint_left.mp hd
  · exact endSet_mono A ⟨i,a⟩ (by rw [A.common_threshold i]; exact hT) hy
  · exact endSet_mono A ⟨i,b⟩ (by rw [A.common_threshold i]; exact hT) hz

private theorem actual_endMap_continuous (j : CuspIndex A) (T : ℝ) :
    Continuous (KPFiniteCuspAtlas.endMap F
      (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative j.1))
      ((A.cuspAtlas j.1).cusp j.2) ((A.cuspAtlas j.1).representative j.2) T) := by
  apply Continuous.quotient_lift
  exact continuous_quotient_mk'.comp
    (((KPCuspCharts.projectiveHomeomorph F
      ((A.cuspAtlas j.1).representative j.2)).continuous.comp
        (KPCuspCharts.toArch_contDiff F).continuous).comp continuous_subtype_val)

 def pinned_local_end (j : CuspIndex A) (w : NumberField.InfinitePlace F)
    (Y : ℝ) (hY : 0 < Y) :
    KPCuspCharts.CrossQuotient F
      (KPCuspArithmetic.conjugatedStabilizer F
        (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative j.1))
        ((A.cuspAtlas j.1).cusp j.2) ((A.cuspAtlas j.1).representative j.2)) × Set.Ioi Y →
        Spherical F ζ hζ U :=
  KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative j.1) ∘
    KPFiniteCuspAtlas.endMap F
      (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative j.1))
      ((A.cuspAtlas j.1).cusp j.2) ((A.cuspAtlas j.1).representative j.2)
      (logHeight (F := F) Y) ∘ pinned_radial_presentation (Geometry A j) w Y hY

private theorem pinned_local_end_continuous (j : CuspIndex A)
    (w : NumberField.InfinitePlace F) (Y : ℝ) (hY : 0 < Y) :
    Continuous (pinned_local_end A j w Y hY) := by
  have hc : Continuous (KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative j.1)) := by
    have he : KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative j.1) =
        fun x => A.components ⟨j.1,x⟩ := by
      funext x
      exact (A.components_formula j.1 x).symm
    rw [he]
    exact A.components.continuous.comp continuous_sigmaMk
  exact hc.comp ((actual_endMap_continuous A j _).comp
    (pinned_radial_presentation (Geometry A j) w Y hY).continuous)

private theorem pinned_local_end_range (j : CuspIndex A)
    (w : NumberField.InfinitePlace F) (Y : ℝ) (hY : 0 < Y) :
    Set.range (pinned_local_end A j w Y hY) =
      KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative j.1) ''
        KPFiniteCuspAtlas.endSet F
          (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative j.1))
          ((A.cuspAtlas j.1).representative j.2) (logHeight (F := F) Y) := by
  change Set.range (_ ∘ _ ∘ _) = _
  rw [Set.range_comp, Set.range_comp,
    (pinned_radial_presentation (Geometry A j) w Y hY).surjective.range_eq,
    Set.image_univ, KPFiniteCuspAtlas.endMap_range F (Geometry A j).positive_dimension]

private theorem pinned_local_end_formula (j : CuspIndex A)
    (w : NumberField.InfinitePlace F) (Y : ℝ) (hY : 0 < Y)
    (p : KPCuspCharts.Cross F) (r : Set.Ioi Y) :
    pinned_local_end A j w Y hY (Quotient.mk _ p,r) =
      KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative j.1)
        (KPCuspSiegel.projection F
          (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative j.1))
          (((A.cuspAtlas j.1).representative j.2) • KPCuspCharts.toArch F
            ((p.1, p.2 + sectionShape F hF w ⟨r.val, lt_trans hY r.property⟩),
              logHeight (F := F) r.val))) := by
  dsimp only [pinned_local_end, Function.comp_apply]
  rw [pinned_radial_presentation_formula]
  rfl
private theorem pinned_local_end_open (j : CuspIndex A)
    (w : NumberField.InfinitePlace F) (Y : ℝ) (hY : AdmissibleCutoff A Y) :
    IsOpenEmbedding (pinned_local_end A j w Y hY.1) :=
  (actual_component_open A j.1).comp
    ((high_end_open A j _ hY.2).comp
      (pinned_radial_presentation (Geometry A j) w Y hY.1).isOpenEmbedding)

 def pinned_cusp_chart (w : NumberField.InfinitePlace F)
    (Y : ℝ) (hY : 0 < Y) : CrossSection A × Set.Ioi Y → Spherical F ζ hζ U :=
  (fun x => pinned_local_end A x.1 w Y hY x.2) ∘ Homeomorph.sigmaProdDistrib

private theorem pinned_cusp_chart_continuous (w : NumberField.InfinitePlace F)
    (Y : ℝ) (hY : 0 < Y) : Continuous (pinned_cusp_chart A w Y hY) := by
  apply Continuous.comp _ Homeomorph.sigmaProdDistrib.continuous
  apply continuous_sigma
  intro j
  exact pinned_local_end_continuous A j w Y hY

private theorem pinned_cusp_chart_range (w : NumberField.InfinitePlace F)
    (Y : ℝ) (hY : 0 < Y) :
    Set.range (pinned_cusp_chart A w Y hY) = cuspEnds A Y := by
  ext x
  change (∃ p : CrossSection A × Set.Ioi Y, pinned_cusp_chart A w Y hY p = x) ↔ _
  simp only [cuspEnds, Set.mem_iUnion]
  constructor
  · rintro ⟨⟨⟨j,p⟩,r⟩, he⟩
    refine ⟨j, ?_⟩
    rw [← pinned_local_end_range A j w Y hY]
    exact ⟨(p,r), he⟩
  · rintro ⟨j, hx⟩
    rw [← pinned_local_end_range A j w Y hY] at hx
    obtain ⟨⟨p,r⟩,he⟩ := hx
    exact ⟨(⟨j,p⟩,r), he⟩

private theorem pinned_cusp_chart_open (w : NumberField.InfinitePlace F)
    (Y : ℝ) (hY : AdmissibleCutoff A Y) :
    IsOpenEmbedding (pinned_cusp_chart A w Y hY.1) := by
  apply IsOpenEmbedding.comp _ Homeomorph.sigmaProdDistrib.isOpenEmbedding
  apply sigma_open_embedding
  · intro j
    exact pinned_local_end_open A j w Y hY
  · simpa only [pinned_local_end_range] using
      component_ends_disjoint A (logHeight (F := F) Y) hY.2

private theorem pinned_cusp_chart_embedding (w : NumberField.InfinitePlace F)
    (Y : ℝ) (hY : AdmissibleCutoff A Y) :
    IsEmbedding (pinned_cusp_chart A w Y hY.1) :=
  (pinned_cusp_chart_open A w Y hY).isEmbedding

 theorem pinned_cusp_chart_formula (w : NumberField.InfinitePlace F)
    (Y : ℝ) (hY : 0 < Y) (j : CuspIndex A)
    (p : KPCuspCharts.Cross F) (r : Set.Ioi Y) :
    pinned_cusp_chart A w Y hY (⟨j, Quotient.mk _ p⟩,r) =
      KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative j.1)
        (KPCuspSiegel.projection F
          (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative j.1))
          (((A.cuspAtlas j.1).representative j.2) • KPCuspCharts.toArch F
            ((p.1, p.2 + sectionShape F hF w ⟨r.val, lt_trans hY r.property⟩),
              logHeight (F := F) r.val))) :=
  pinned_local_end_formula A j w Y hY p r

 def base_cutoff : ℝ :=
  Real.exp (2 * (KPCuspLogShape.dimension F : ℝ) * A.threshold)

 theorem base_cutoff_admissible : AdmissibleCutoff A (base_cutoff A) := by
  refine ⟨Real.exp_pos _, ?_⟩
  unfold logHeight base_cutoff
  rw [Real.log_exp, mul_div_cancel_left₀ _ (ne_of_gt (mul_pos (by norm_num)
    (Nat.cast_pos.mpr (KPCuspLogShape.dimension_pos F hF))))]

private theorem base_cutoff_le (Y : ℝ) (hY : AdmissibleCutoff A Y) :
    base_cutoff A ≤ Y := by
  unfold base_cutoff
  rw [← Real.exp_log hY.1]
  apply Real.exp_le_exp.mpr
  have hd : 0 < 2 * (KPCuspLogShape.dimension F : ℝ) :=
    mul_pos (by norm_num) (Nat.cast_pos.mpr (KPCuspLogShape.dimension_pos F hF))
  have ht := (le_div_iff₀ hd).mp hY.2
  simpa only [mul_comm] using ht

private theorem pinned_cusp_chart_cutoff (w : NumberField.InfinitePlace F)
    (Y Z : ℝ) (hY : 0 < Y) (hZ : 0 < Z) (x : CrossSection A)
    (r : Set.Ioi Y) (hr : Z < r.val) :
    pinned_cusp_chart A w Y hY (x,r) =
      pinned_cusp_chart A w Z hZ (x,⟨r.val,hr⟩) := by
  rcases x with ⟨j,x⟩
  induction x using Quotient.inductionOn with
  | h p =>
    rw [pinned_cusp_chart_formula, pinned_cusp_chart_formula]

 def pinned_modulus (w : NumberField.InfinitePlace F) :
    Spherical F ζ hζ U → ℝ :=
  Function.extend (pinned_cusp_chart A w (base_cutoff A) (base_cutoff_admissible A).1)
    (fun p => p.2.val) (fun _ => 0)

private theorem pinned_modulus_measurable (w : NumberField.InfinitePlace F) :
    Measurable (pinned_modulus A w) := by
  apply (pinned_cusp_chart_open A w _ (base_cutoff_admissible A)).measurableEmbedding.measurable_extend
  · exact measurable_subtype_coe.comp measurable_snd
  · exact measurable_const

private theorem pinned_modulus_base (w : NumberField.InfinitePlace F)
    (x : CrossSection A) (r : Set.Ioi (base_cutoff A)) :
    pinned_modulus A w
      (pinned_cusp_chart A w (base_cutoff A) (base_cutoff_admissible A).1 (x,r)) = r.val := by
  exact (pinned_cusp_chart_embedding A w _ (base_cutoff_admissible A)).injective.extend_apply
    (fun p => p.2.val) (fun _ => 0) (x,r)

private theorem pinned_cusp_chart_modulus (w : NumberField.InfinitePlace F)
    (Y : ℝ) (hY : AdmissibleCutoff A Y) (x : CrossSection A) (r : Set.Ioi Y) :
    pinned_modulus A w (pinned_cusp_chart A w Y hY.1 (x,r)) = r.val := by
  have hr : base_cutoff A < r.val := lt_of_le_of_lt (base_cutoff_le A Y hY) r.property
  rw [pinned_cusp_chart_cutoff A w Y (base_cutoff A) hY.1
    (base_cutoff_admissible A).1 x r hr]
  exact pinned_modulus_base A w x ⟨r.val,hr⟩

end PinnedLocalEnd

end PinnedRadialCharts

namespace ComponentNormalization
open MeasureTheory Set
open scoped ENNReal Pointwise

private theorem smul_weight_unique
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (A : Set X)
    (hz : μ A ≠ 0) (ht : μ A ≠ ⊤) {a b : ℝ≥0∞}
    (h : a • μ = b • μ) : a = b := by
  have he := congrArg (fun ν : Measure X => ν A) h
  simp only [Measure.smul_apply, smul_eq_mul] at he
  exact (ENNReal.mul_right_inj hz ht).mp (by simpa only [mul_comm] using he)

end ComponentNormalization

namespace ComponentFiber
open _root_.DedekindZetaZeroFree.KPActualComponentHaarSources renaming basepoint_continuous → basepoint_continuous
open MeasureTheory Set
open scoped ENNReal Pointwise
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

private theorem finite_orbit_spherical (U : Level F ζ hζ)
    (g c : KPFiniteCuspAtlas.FiniteCover F ζ hζ)
    (hc : c ∈ KPCuspGenuineMonodromy.finiteOrbit F ζ hζ U g)
    (x : KPFiniteCuspAtlas.SymmetricSpace F) :
    (Quotient.mk (KPFiniteCuspAtlas.sphericalRelation F ζ hζ U) (x,c) : Spherical F ζ hζ U) =
      KPFiniteCuspAtlas.componentMap F ζ hζ U g (KPCuspSiegel.projection F _ x) := by
  obtain ⟨ε,u,rfl⟩ := hc
  change Quotient.mk _ (x,_) = Quotient.mk _ (x,g)
  apply Eq.symm
  apply Quotient.sound
  refine ⟨1, ε, u, ?_, ?_⟩
  · simp
  · simp

 theorem spherical_fiber_formula (P : SphericalTransport F ζ hζ) (U : Level F ζ hζ)
    (g c : KPFiniteCuspAtlas.FiniteCover F ζ hζ)
    (hc : c ∈ KPCuspGenuineMonodromy.finiteOrbit F ζ hζ U g)
    (a : KPSmoothActualFlowData.GInfinity F) :
    P.projection U (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
      (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a * c.val)) =
      KPFiniteCuspAtlas.componentMap F ζ hζ U g
        (KPCuspSiegel.projection F _ (archBasepoint F a)) := by
  rw [P.formula]
  exact finite_orbit_spherical F ζ hζ U g c hc _

private theorem spherical_restrict_pushforward
    {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : SphericalTransport F ζ hζ) (U : Level F ζ hζ)
    (C : Set (Spherical F ζ hζ U)) (hC : MeasurableSet C) :
    (sphericalMeasure F ζ hζ R P U).restrict C =
      Measure.map (P.projection U) (R.quotientHaar.restrict (P.projection U ⁻¹' C)) := by
  exact Measure.restrict_map (P.continuous U).measurable hC

private theorem component_range_clopen
    {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0} {U : Level F ζ hζ}
    (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U) (i : Fin A.componentCount) :
    IsClopen (Set.range (KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative i))) := by
  have he : KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative i) =
      A.components ∘ Sigma.mk i := by
    funext x
    exact (A.components_formula i x).symm
  rw [he, Set.range_comp]
  constructor
  · exact A.components.isClosedMap _ isClosed_range_sigmaMk
  · exact A.components.isOpenMap _ isOpen_range_sigmaMk

private theorem actual_component_weight
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {U : Level F ζ hζ} (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : SphericalTransport F ζ hζ) (i : Fin A.componentCount) :
    ∃ w : ℝ≥0∞, 0 < w ∧ w < ⊤ ∧
      (sphericalMeasure F ζ hζ R P U).restrict
        (Set.range (KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative i))) =
      w • Measure.map (KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative i))
        (KPFiniteCuspAtlas.quotientVolume F
          (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative i))
          (A.cuspAtlas i).fundamentalDomain) := by
  letI := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).2.2
  letI := ActualQuotient.actual_cover_secondCountable F ζ hζ
  letI : BorelSpace (KPSmoothActualFlowData.GInfinity F) := ⟨rfl⟩
  letI : SecondCountableTopology (KPFiniteCuspAtlas.FiniteCover F ζ hζ) := by
    change SecondCountableTopology ↥((KPCuspGenuineMonodromy.archProjection F ζ hζ).ker : Set (KPCuspGenuineMonodromy.Cover F ζ hζ))
    infer_instance
  obtain ⟨ep,hep,_,_,_,_,hLCP⟩ := PGLComplex.AdelicSlicesRaw.actualArchFiniteSplitting F ζ hζ
  letI : SecondCountableTopology (PGLComplex.AdelicSlicesRaw.ArchGroup F × PGLComplex.AdelicSlicesRaw.finiteSubgroup F ζ hζ) := by
    letI : SecondCountableTopology (PGLComplex.AdelicSlicesRaw.ActualCover F ζ hζ) := ActualQuotient.actual_cover_secondCountable F ζ hζ
    exact ep.toHomeomorph.secondCountableTopology
  letI : SecondCountableTopology (KPSmoothActualFlowData.GInfinity F) :=
    (isEmbedding_prodMkLeft (1 : PGLComplex.AdelicSlicesRaw.finiteSubgroup F ζ hζ)).secondCountableTopology
  letI : BorelSpace (KPSmoothActualFlowData.GInfinity F × KPFiniteCuspAtlas.FiniteCover F ζ hζ) := inferInstance
  obtain ⟨ν,hν,hprod,D,hDm,hD,hB,hBp,hBf,hq⟩ :=
    KPActualComponentHaarSources.actual_component_product_disintegration F ζ hζ hF U A R P i
  obtain ⟨c,hc,harch,hvol⟩ :=
    KPActualComponentHaarSources.arch_group_domain_quotient_volume F ζ hζ hF U A R i D hDm hD
  letI := hν
  letI := R.arch_isHaar
  letI : LocallyCompactSpace (KPSmoothActualFlowData.GInfinity F) := by
    obtain ⟨e,he,_,_,_,_,hLC⟩ := PGLComplex.AdelicSlicesRaw.actualArchFiniteSplitting F ζ hζ
    letI : LocallyCompactSpace (PGLComplex.AdelicSlicesRaw.ActualCover F ζ hζ) := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).2.1
    letI : LocallyCompactSpace (PGLComplex.AdelicSlicesRaw.ArchGroup F × PGLComplex.AdelicSlicesRaw.finiteSubgroup F ζ hζ) := e.toHomeomorph.isClosedEmbedding.locallyCompactSpace
    exact (isOpenQuotientMap_fst (Y := PGLComplex.AdelicSlicesRaw.finiteSubgroup F ζ hζ)).locallyCompactSpace
  let BB := KPActualComponentHaarSources.B F ζ hζ hF U A i
  letI : IsFiniteMeasure (ν.restrict BB) := ⟨by simpa [BB] using hBf⟩
  letI : SFinite R.archHaar := inferInstance
  refine ⟨ν (KPActualComponentHaarSources.B F ζ hζ hF U A i) * c,
    ENNReal.mul_pos hBp.ne' (ENNReal.coe_pos.mpr hc).ne', ENNReal.mul_lt_top hBf ENNReal.coe_lt_top, ?_⟩
  rw [spherical_restrict_pushforward R P U _ (component_range_clopen A i).isOpen.measurableSet,
    ]
  unfold KPActualComponentHaarSources.C at hq
  rw [hq]
  have hcm : Measurable (KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative i)) := by
    have he : KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative i) =
        A.components ∘ Sigma.mk i := by funext x; exact (A.components_formula i x).symm
    apply measurable_from_quotient.mpr
    have hh : Measurable (fun x : KPFiniteCuspAtlas.SymmetricSpace F => A.components ⟨i, KPCuspSiegel.projection F (KPActualComponentHaarSources.Gi F ζ hζ hF U A i) x⟩) :=
      (A.components.continuous.comp ((continuous_sigmaMk (i := i)).comp
        (continuous_quotient_mk' : Continuous (KPCuspSiegel.projection F (KPActualComponentHaarSources.Gi F ζ hζ hF U A i))))).measurable
    convert hh using 1
    funext x
    exact (A.components_formula i (KPCuspSiegel.projection F _ x)).symm
  have hb : Measurable (KPCuspSiegel.projection F
      (KPActualComponentHaarSources.Gi F ζ hζ hF U A i) ∘ archBasepoint F) := by
    exact measurable_quotient_mk''.comp (basepoint_continuous F ζ hζ).measurable
  let f := KPSmoothLocalQuotientCharts.quotientMap F ζ hζ ∘ KPActualComponentHaarSources.m F ζ hζ
  let gg := KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative i) ∘
    KPCuspSiegel.projection F (KPActualComponentHaarSources.Gi F ζ hζ hF U A i) ∘ archBasepoint F
  have hfm : Measurable f := by
    apply Continuous.measurable
    exact continuous_quotient_mk'.comp
      (((KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.2.1.comp
        continuous_fst).mul (continuous_subtype_val.comp continuous_snd))
  rw [Measure.map_map (P.continuous U).measurable hfm]
  have he : (P.projection U ∘ f) =ᵐ[(R.archHaar.restrict D).prod (ν.restrict BB)] gg ∘ Prod.fst := by
    have hmem : ∀ᵐ p ∂(R.archHaar.restrict D).prod (ν.restrict BB), p.2 ∈ BB :=
      (Measure.ae_prod_iff_ae_ae (measurable_snd hB)).mpr
        (Filter.Eventually.of_forall fun _ => ae_restrict_mem hB)
    filter_upwards [hmem] with p hp
    exact spherical_fiber_formula F ζ hζ P U (A.representative i) p.2 hp p.1
  rw [Measure.map_congr he, ← Measure.map_map (hcm.comp hb) measurable_fst,
    Measure.map_fst_prod, Measure.restrict_apply_univ,
    Measure.map_smul _ (hcm.comp hb).aemeasurable]
  have hvol' : Measure.map (KPCuspSiegel.projection F (KPActualComponentHaarSources.Gi F ζ hζ hF U A i) ∘ archBasepoint F) (R.archHaar.restrict D) = (c : ℝ≥0∞) • KPFiniteCuspAtlas.quotientVolume F (KPActualComponentHaarSources.Gi F ζ hζ hF U A i) (A.cuspAtlas i).fundamentalDomain := hvol
  simp only [← Measure.map_map hcm hb, hvol', Measure.map_smul _ hcm.aemeasurable, smul_smul]
  rfl

private theorem actual_component_weights
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {U : Level F ζ hζ} (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : SphericalTransport F ζ hζ) :
    ∃ w : Fin A.componentCount → ℝ≥0∞, (∀ i, 0 < w i) ∧ (∀ i, w i < ⊤) ∧
      ∀ i, (sphericalMeasure F ζ hζ R P U).restrict
        (Set.range (KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative i))) =
      w i • Measure.map (KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative i))
        (KPFiniteCuspAtlas.quotientVolume F
          (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative i))
          (A.cuspAtlas i).fundamentalDomain) := by
  choose w hp hf he using fun i => actual_component_weight F ζ hζ A R P i
  exact ⟨w,hp,hf,he⟩

end ComponentFiber

namespace FixedLevelGeometry
open MeasureTheory

 theorem actual_fixed_level_geometry
    {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {U : Level F ζ hζ} (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : SphericalTransport F ζ hζ) (B : RadialData F ζ hζ) (K : FiberKernel A) :
    ∃ D : GeometricDisintegration A R P, D.radial = B ∧ D.toFiberKernel = K := by
  obtain ⟨w,hpos,hfin,hcomp⟩ := ComponentFiber.actual_component_weights F ζ hζ A R P
  refine ⟨{
    toFiberKernel := K
    radial := B
    beta := weighted_angular_measure A w
    finite_beta := weighted_angular_finite A w hfin
    positive_beta := weighted_angular_positive A w hpos
    probability_mass := weighted_angular_probability A w hpos hfin
    componentWeight := w
    positive_componentWeight := hpos
    finite_componentWeight := hfin
    component_measure := hcomp
    induced_beta := weighted_angular_apply A w
    section_disintegration := weighted_section_disintegration A K w
    modulus := PinnedRadialCharts.pinned_modulus A B.slot
    measurable_modulus := PinnedRadialCharts.pinned_modulus_measurable A B.slot
    chart := fun Y hY => PinnedRadialCharts.pinned_cusp_chart A B.slot Y hY.1
    measurable_chart := fun Y hY =>
      (PinnedRadialCharts.pinned_cusp_chart_continuous A B.slot Y hY.1).measurable
    chart_range := fun Y hY => PinnedRadialCharts.pinned_cusp_chart_range A B.slot Y hY.1
    chart_embedding := fun Y hY => PinnedRadialCharts.pinned_cusp_chart_embedding A B.slot Y hY
    chart_modulus := fun Y hY => PinnedRadialCharts.pinned_cusp_chart_modulus A B.slot Y hY
    chart_formula := fun Y hY => PinnedRadialCharts.pinned_cusp_chart_formula A B.slot Y hY.1
    }, rfl, rfl⟩

end FixedLevelGeometry

namespace AllLevelGeometry
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}

private theorem actual_component_matching
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0} {U : Level F ζ hζ}
    (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (c : KPFiniteCuspAtlas.FiniteCover F ζ hζ) :
    ∃ (i : Fin A.componentCount) (δ : KPCuspArithmetic.PGL2 F)
      (ε : rootsOfUnity 3 F) (u : U.toOpenSubgroup),
      A.representative i = KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ δ *
        KPCuspGenuineMonodromy.central F ζ hζ ε * c * u := by
  let x : KPFiniteCuspAtlas.SymmetricSpace F := fun _ => (0,0)
  obtain ⟨⟨i,z⟩, hz⟩ := A.components.surjective (Quotient.mk _ (x,c))
  rw [A.components_formula] at hz
  induction z using Quotient.inductionOn with
  | h z =>
    obtain ⟨δ, ε, u, hx, hc⟩ := Quotient.exact hz.symm
    exact ⟨i, δ, ε, u, hc⟩

private theorem conjugate_subgroup_refinement
    {G : Type*} [Group G] {H K : Subgroup G} (h : H ≤ K)
    (a g u : G) (hu : u ∈ K) :
    (H.map (MulAut.conj g).toMonoidHom).map (MulAut.conj a).toMonoidHom ≤
      K.map (MulAut.conj (a * g * u)).toMonoidHom := by
  rintro x ⟨y, ⟨v,hv,rfl⟩, rfl⟩
  refine ⟨u⁻¹ * v * u, K.mul_mem (K.mul_mem (K.inv_mem hu) (h hv)) hu, ?_⟩
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  group

private theorem actual_component_conjugate
    {V U : Level F ζ hζ}
    (h : V.toOpenSubgroup.toSubgroup ≤ U.toOpenSubgroup.toSubgroup)
    {c g : KPFiniteCuspAtlas.FiniteCover F ζ hζ}
    (δ : KPCuspArithmetic.PGL2 F) (ε : rootsOfUnity 3 F) (u : U.toOpenSubgroup)
    (hg : g = KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ δ *
      KPCuspGenuineMonodromy.central F ζ hζ ε * c * u) :
    (KPCuspGenuineMonodromy.Component F ζ hζ V c).map (MulAut.conj δ).toMonoidHom ≤
      KPCuspGenuineMonodromy.Component F ζ hζ U g := by
  let φ := KPCuspGenuineMonodromy.finiteBase F ζ hζ
  let d := KPFiniteComponents.diagonal F
  have hd : ∀ x, φ (KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ x) = d x := by
    intro x
    exact congrArg (fun f => f x) (KPCuspGenuineMonodromy.finite_cover_exact F ζ hζ).2.2.2.1
  have hz : φ (KPCuspGenuineMonodromy.central F ζ hζ ε) = 1 := by
    apply MonoidHom.mem_ker.mp
    rw [← (KPCuspGenuineMonodromy.finite_cover_exact F ζ hζ).2.1]
    exact ⟨ε,rfl⟩
  have hp : φ g = d δ * φ c * φ u := by
    rw [hg, map_mul, map_mul, map_mul, hd, hz, mul_one]
  rintro x ⟨y,hy,rfl⟩
  change d ((MulAut.conj δ) y) ∈
    (U.toOpenSubgroup.toSubgroup.map φ).map (MulAut.conj (φ g)).toMonoidHom
  rw [hp]
  have hh := conjugate_subgroup_refinement (Subgroup.map_mono (f := φ) h)
    (d δ) (φ c) (φ u) (show φ u ∈ U.toOpenSubgroup.toSubgroup.map φ from ⟨u,u.property,rfl⟩)
  apply hh
  refine ⟨d y,hy,?_⟩
  simp [d, MulAut.conj_apply]

private theorem conjugated_cusp_refinement
    {Γ Δ : Subgroup (KPCuspArithmetic.PGL2 F)}
    {q r : KPCuspArithmetic.Cusp F} (σ τ δ : KPCuspArithmetic.PGL2 F)
    (h : Γ.map (MulAut.conj δ).toMonoidHom ≤ Δ) (hq : δ • q = r) :
    (KPCuspArithmetic.conjugatedStabilizer F Γ q σ).map
      (MulAut.conj (τ⁻¹ * δ * σ)).toMonoidHom ≤
        KPCuspArithmetic.conjugatedStabilizer F Δ r τ := by
  rintro x ⟨y, ⟨z, hz, rfl⟩, rfl⟩
  refine ⟨δ * z * δ⁻¹, ⟨h ⟨z,hz.1,rfl⟩,?_⟩,?_⟩
  · change (δ * z * δ⁻¹) • r = r
    rw [← hq]
    simp only [mul_smul, inv_smul_smul]
    exact congrArg (fun p => δ • p) hz.2
  · simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    group

 def coordinate_transition (hd : 0 < KPCuspLogShape.dimension F)
    (t : KPCuspArithmetic.PGL2 F) : KPCuspCharts.Coordinates F ≃ₜ KPCuspCharts.Coordinates F :=
  ((KPCuspCharts.toArchHomeomorph F hd).trans (KPCuspCharts.projectiveHomeomorph F t)).trans
    (KPCuspCharts.toArchHomeomorph F hd).symm

 theorem coordinate_transition_formula (hd : 0 < KPCuspLogShape.dimension F)
    (t : KPCuspArithmetic.PGL2 F) (p : KPCuspCharts.Coordinates F) :
    KPCuspCharts.toArch F (coordinate_transition hd t p) = t • KPCuspCharts.toArch F p := by
  exact (KPCuspCharts.toArchHomeomorph F hd).apply_symm_apply _

 theorem actual_full_chart_commutes
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0} {V U : Level F ζ hζ}
    (P : SphericalTransport F ζ hζ)
    (h : V.toOpenSubgroup.toSubgroup ≤ U.toOpenSubgroup.toSubgroup)
    (AV : KPFiniteCuspAtlas.Atlas F ζ hζ hF V)
    (AU : KPFiniteCuspAtlas.Atlas F ζ hζ hF U) (j : CuspIndex AV) (k : CuspIndex AU)
    (δ : KPCuspArithmetic.PGL2 F)
    (η : KPCuspGenuineMonodromy.Component F ζ hζ U (AU.representative k.1))
    (ε : rootsOfUnity 3 F) (u : U.toOpenSubgroup)
    (hc : AU.representative k.1 = KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ δ *
      KPCuspGenuineMonodromy.central F ζ hζ ε * AV.representative j.1 * u)
    (p : KPCuspCharts.Coordinates F) :
    P.forget V U h (Quotient.mk _
      (((AV.cuspAtlas j.1).representative j.2) • KPCuspCharts.toArch F p,
        AV.representative j.1)) =
    Quotient.mk _
      (((AU.cuspAtlas k.1).representative k.2) • KPCuspCharts.toArch F
        (coordinate_transition (KPCuspCharts.positive_dimension F hF)
          (((AU.cuspAtlas k.1).representative k.2)⁻¹ * (η.val⁻¹ * δ) *
            (AV.cuspAtlas j.1).representative j.2) p), AU.representative k.1) := by
  rw [P.forget_formula, coordinate_transition_formula]
  simp only [mul_smul, smul_inv_smul]
  calc
    Quotient.mk _ (((AV.cuspAtlas j.1).representative j.2) • KPCuspCharts.toArch F p,
        AV.representative j.1) =
      Quotient.mk _ (δ • (((AV.cuspAtlas j.1).representative j.2) • KPCuspCharts.toArch F p),
        AU.representative k.1) := by
      apply Quotient.sound
      exact ⟨δ,ε,u,rfl,hc⟩
    _ = _ := by
      change KPFiniteCuspAtlas.componentMap F ζ hζ U (AU.representative k.1)
        (KPCuspSiegel.projection F _ (δ • (((AV.cuspAtlas j.1).representative j.2) • KPCuspCharts.toArch F p))) =
        KPFiniteCuspAtlas.componentMap F ζ hζ U (AU.representative k.1)
        (KPCuspSiegel.projection F _ (η.val⁻¹ • (δ • (((AV.cuspAtlas j.1).representative j.2) • KPCuspCharts.toArch F p))))
      congr 1
      apply Quotient.sound
      apply MulAction.orbitRel_apply.mpr
      exact MulAction.mem_orbit_iff.mpr ⟨η,smul_inv_smul η.val _⟩

end AllLevelGeometry

namespace NormOneTransition
open MeasureTheory
open _root_.DedekindZetaZeroFree.KPCuspCharts renaming upper_action → upper_action
open _root_.DedekindZetaZeroFree.KPCuspChart.SectionConstruction renaming horizontalLinear → horizontalLinear
open _root_.DedekindZetaZeroFree.KPCuspChart.SectionConstruction renaming horizontal_det → horizontal_det
variable {F : Type} [Field F] [NumberField F]

 def shift (u : Fˣ)
    (hu : ∑ i : Fin (KPCuspLogShape.dimension F),
      Real.log ((KPCusp.complexPlace F i) (u : F)) = 0) : KPCuspCharts.Shape F :=
  ⟨fun i => Real.log ((KPCusp.complexPlace F i) (u : F)), hu⟩

 def crossCoordinate (u : Fˣ) (v : F)
    (hu : ∑ i : Fin (KPCuspLogShape.dimension F),
      Real.log ((KPCusp.complexPlace F i) (u : F)) = 0)
    (p : KPCuspCharts.Cross F) : KPCuspCharts.Cross F :=
  (fun i => (KPCusp.complexPlace F i).embedding (u : F) * p.1 i +
    (KPCusp.complexPlace F i).embedding v, p.2 + shift u hu)

 theorem crossCoordinate_continuous (u : Fˣ) (v : F)
    (hu : ∑ i : Fin (KPCuspLogShape.dimension F),
      Real.log ((KPCusp.complexPlace F i) (u : F)) = 0) :
    Continuous (crossCoordinate u v hu) := by
  exact (continuous_pi fun i => (continuous_const.mul
    ((continuous_apply i).comp continuous_fst)).add continuous_const).prodMk
      (continuous_snd.add continuous_const)

 def crossCoordinateHomeomorph (u : Fˣ) (v : F)
    (hu : ∑ i : Fin (KPCuspLogShape.dimension F),
      Real.log ((KPCusp.complexPlace F i) (u : F)) = 0) :
    KPCuspCharts.Cross F ≃ₜ KPCuspCharts.Cross F where
  toFun := crossCoordinate u v hu
  invFun := fun p =>
    (fun i => (p.1 i - (KPCusp.complexPlace F i).embedding v) /
      (KPCusp.complexPlace F i).embedding (u : F), p.2 - shift u hu)
  left_inv := by
    intro p
    apply Prod.ext
    · funext i
      dsimp [crossCoordinate]
      rw [add_sub_cancel_right, mul_div_cancel_left₀ _
        ((map_ne_zero _).mpr (Units.ne_zero u))]
    · exact add_sub_cancel_right p.2 (shift u hu)
  right_inv := by
    intro p
    apply Prod.ext
    · funext i
      dsimp [crossCoordinate]
      rw [mul_div_cancel₀ _ ((map_ne_zero _).mpr (Units.ne_zero u)), sub_add_cancel]
    · exact sub_add_cancel p.2 (shift u hu)
  continuous_toFun := crossCoordinate_continuous u v hu
  continuous_invFun :=
    (continuous_pi fun i =>
      (((continuous_apply i).comp continuous_fst).sub continuous_const).div_const _).prodMk
        (continuous_snd.sub continuous_const)

private theorem prod_cancel_right {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) (ρ : Measure Y) [SigmaFinite ρ] (hρ : ρ ≠ 0)
    (h : μ.prod ρ = ν.prod ρ) : μ = ν := by
  obtain ⟨n,hn⟩ := (Measure.exists_measure_inter_spanningSets_pos (μ := ρ) Set.univ).mpr
    (Measure.measure_univ_pos.mpr hρ)
  simp only [Set.univ_inter] at hn
  apply Measure.ext
  intro E hE
  have he := congrArg (fun m : Measure (X × Y) => m (E ×ˢ spanningSets ρ n)) h
  simp only [Measure.prod_prod] at he
  exact (ENNReal.mul_left_inj hn.ne' (measure_spanningSets_lt_top ρ n).ne).mp he

private theorem prod_cancel_left {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ρ : Measure X) (μ ν : Measure Y) [SigmaFinite ρ] [SFinite μ] [SFinite ν]
    (hρ : ρ ≠ 0) (h : ρ.prod μ = ρ.prod ν) : μ = ν := by
  obtain ⟨n,hn⟩ := (Measure.exists_measure_inter_spanningSets_pos (μ := ρ) Set.univ).mpr
    (Measure.measure_univ_pos.mpr hρ)
  simp only [Set.univ_inter] at hn
  apply Measure.ext
  intro E hE
  have he := congrArg (fun m : Measure (X × Y) => m (spanningSets ρ n ×ˢ E)) h
  simp only [Measure.prod_prod] at he
  exact (ENNReal.mul_right_inj hn.ne' (measure_spanningSets_lt_top ρ n).ne).mp he

 theorem shapeMeasure_eq
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {S T : Subgroup (KPCuspArithmetic.PGL2 F)}
    {DS : KPCuspCharts.ParabolicData F S} {DT : KPCuspCharts.ParabolicData F T}
    (GS : KPCuspCharts.ChartOutput F hF S DS) (GT : KPCuspCharts.ChartOutput F hF T DT) :
    GS.shapeMeasure = GT.shapeMeasure := by
  letI := GS.haar_shapeMeasure
  letI := GT.haar_shapeMeasure
  let ρ := KPCuspCharts.radialMeasure (KPCuspLogShape.dimension F)
  letI : SigmaFinite ρ := by dsimp [ρ, KPCuspCharts.radialMeasure]; infer_instance
  have hr : ρ ≠ 0 := by
    have hf : Measurable (fun t : ℝ => ENNReal.ofReal
        (Real.exp (-2 * (KPCuspLogShape.dimension F : ℝ) * t))) := by fun_prop
    have ha : (volume : Measure ℝ) ≪ ρ := withDensity_absolutelyContinuous' hf.aemeasurable
      (Filter.Eventually.of_forall fun t => (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')
    intro he
    rw [he] at ha
    have hv := Measure.absolutelyContinuous_zero_iff.mp ha
    exact isOpen_univ.measure_ne_zero (μ := (volume : Measure ℝ)) Set.univ_nonempty
      (by rw [hv]; simp)
  have hh : ((volume : Measure (KPCuspCharts.Horizontal F)).prod GS.shapeMeasure).prod ρ =
      ((volume : Measure (KPCuspCharts.Horizontal F)).prod GT.shapeMeasure).prod ρ := by
    apply (KPCuspCharts.toArchHomeomorph F GS.positive_dimension).measurableEmbedding.map_injective
    exact GS.archVolume_formula.trans GT.archVolume_formula.symm
  have hv : (volume : Measure (KPCuspCharts.Horizontal F)) ≠ 0 := by
    intro he
    exact isOpen_univ.measure_ne_zero (μ := (volume : Measure (KPCuspCharts.Horizontal F)))
      Set.univ_nonempty (by rw [he]; simp)
  exact prod_cancel_left volume _ _ hv (prod_cancel_right _ _ ρ hr hh)

 theorem crossAction_toArch
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {S : Subgroup (KPCuspArithmetic.PGL2 F)} {D : KPCuspCharts.ParabolicData F S}
    (G : KPCuspCharts.ChartOutput F hF S D) (g : S) (p : KPCuspCharts.Cross F) :
    g.val • KPCuspCharts.toArch F (p,0) = KPCuspCharts.toArch F (G.crossAction g p,0) := by
  obtain ⟨M,hM,hc⟩ := D.upper g.val g.property
  change KPCuspSiegel.action F g.val _ = _
  rw [G.actual_action g M hM hc, G.crossAction_formula g M hM hc]
  rfl

 theorem sectionMeasure_alt_domain
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {S : Subgroup (KPCuspArithmetic.PGL2 F)} {D : KPCuspCharts.ParabolicData F S}
    (G : KPCuspCharts.ChartOutput F hF S D) (Ω : Set (KPCuspCharts.Cross F))
    (hΩ : letI := KPCuspCharts.homeomorphAction G.crossAction
      IsFundamentalDomain S Ω (volume.prod G.shapeMeasure)) :
    Measure.map (Quotient.mk (KPCuspCharts.crossRelation F S))
      ((volume.prod G.shapeMeasure).restrict Ω) = G.sectionMeasure := by
  letI : Countable F := (Module.finBasis ℚ F).repr.injective.countable
  letI : Countable (Matrix (Fin 2) (Fin 2) F) := inferInstanceAs (Countable (Fin 2 → Fin 2 → F))
  letI : Countable (Matrix.GeneralLinearGroup (Fin 2) F) := Units.val_injective.countable
  letI : Countable (KPCuspArithmetic.PGL2 F) := Matrix.ProjGenLinGroup.mk_surjective.countable
  letI := KPCuspCharts.homeomorphAction G.crossAction
  letI : MeasurableConstSMul S (KPCuspCharts.Cross F) :=
    ⟨fun g => (G.crossAction g).continuous.measurable⟩
  letI : SMulInvariantMeasure S (KPCuspCharts.Cross F) (volume.prod G.shapeMeasure) :=
    ⟨fun g E hE => by
      change (volume.prod G.shapeMeasure) ((G.crossAction g) ⁻¹' E) = _
      rw [← Measure.map_apply (G.crossAction g).continuous.measurable hE, G.measure_invariant]⟩
  have hq (g : S) (p : KPCuspCharts.Cross F) :
      Quotient.mk (KPCuspCharts.crossRelation F S) (G.crossAction g p) =
        Quotient.mk (KPCuspCharts.crossRelation F S) p := by
    apply Quotient.sound
    apply MulAction.orbitRel_apply.mpr
    exact MulAction.mem_orbit_iff.mpr ⟨g, crossAction_toArch G g p⟩
  rw [G.sectionMeasure_formula]
  apply Measure.ext
  intro E hE
  have hm : Measurable (Quotient.mk (KPCuspCharts.crossRelation F S)) := measurable_quotient_mk''
  rw [Measure.map_apply measurable_quotient_mk'' hE,
    Measure.map_apply measurable_quotient_mk'' hE,
    Measure.restrict_apply (hm hE),
    Measure.restrict_apply (hm hE)]
  apply hΩ.measure_set_eq G.isFundamentalDomain (hm hE)
  intro g
  ext p
  change (Quotient.mk (KPCuspCharts.crossRelation F S) (G.crossAction g p) ∈ E) ↔ _
  rw [hq]
  rfl

open Set
open scoped ENNReal Pointwise
namespace IndexPort
 def cosetProd (G : Type*) [Group G] (H : Subgroup G) : (G ⧸ H) × H ≃ G :=
  Equiv.ofBijective (fun p => p.1.out * p.2.val) (by
    constructor
    · intro ⟨q,h⟩ ⟨r,k⟩ he
      have hq : q = r := by
        have : (q.out * h.val : G ⧸ H) = (r.out * k.val : G ⧸ H) := congrArg QuotientGroup.mk he
        simpa only [QuotientGroup.mk_mul_of_mem _ h.property,
          QuotientGroup.mk_mul_of_mem _ k.property, Quotient.out_eq'] using this
      subst r
      have hh : h = k := Subtype.ext (mul_left_cancel he)
      subst k
      rfl
    · intro g
      refine ⟨((g : G ⧸ H), ⟨((g : G ⧸ H).out)⁻¹ * g, ?_⟩), ?_⟩
      · exact QuotientGroup.eq.mp (Quotient.out_eq' (g : G ⧸ H))
      · simp)

 theorem integral_index
    {G α : Type*} [Group G] [MulAction G α] [MeasurableSpace α]
    [Countable G] [MeasurableConstSMul G α] (μ : Measure α) [SMulInvariantMeasure G α μ]
    (H : Subgroup G) [H.FiniteIndex] {s t : Set α}
    (hs : IsFundamentalDomain H s μ) (ht : IsFundamentalDomain G t μ)
    (f : α → ℝ≥0∞) (hf : ∀ (g : G) x, f (g • x) = f x) :
    (∫⁻ x in s, f x ∂μ) = H.index * ∫⁻ x in t, f x ∂μ := by
  let : Fintype (G ⧸ H) := Fintype.ofFinite _
  rw [ht.setLIntegral_eq_tsum' f s]
  simp only [hf]
  rw [← (cosetProd G H).tsum_eq, ENNReal.tsum_prod']
  have he (q : G ⧸ H) :
      (∑' h : H, ∫⁻ x in (cosetProd G H (q,h)) • s ∩ t, f x ∂μ) =
        ∫⁻ x in t, f x ∂μ := by
    change (∑' h : H, ∫⁻ x in (q.out * h.val) • s ∩ t, f x ∂μ) = _
    have hi (h : H) :
        (∫⁻ x in (q.out * h.val) • s ∩ t, f x ∂μ) =
          ∫⁻ x in (q.out⁻¹ • t) ∩ h • s, f x ∂μ := by
      have hset : (q.out * h.val) • s ∩ t = q.out • ((q.out⁻¹ • t) ∩ h • s) := by
        change _ = q.out • ((q.out⁻¹ • t) ∩ h.val • s)
        simp only [smul_set_inter, smul_smul, mul_inv_cancel, one_smul, inter_comm]
      rw [hset]
      have he := (measurePreserving_smul q.out μ).setLIntegral_comp_emb
        (measurableEmbedding_const_smul _) f ((q.out⁻¹ • t) ∩ h • s)
      simpa only [hf, Set.image_smul] using he.symm
    simp_rw [hi]
    rw [← hs.setLIntegral_eq_tsum f (q.out⁻¹ • t)]
    have he := (measurePreserving_smul q.out⁻¹ μ).setLIntegral_comp_emb
      (measurableEmbedding_const_smul _) f t
    simpa only [hf, Set.image_smul] using he.symm
  simp_rw [he]
  simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Subgroup.index, Nat.card_eq_fintype_card]
end IndexPort

end NormOneTransition

namespace FiniteIndexContinuation

open MeasureTheory
private theorem level_finite_relindex
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (V U : CompactOpenLevel G) :
    V.toOpenSubgroup.toSubgroup.IsFiniteRelIndex U.toOpenSubgroup.toSubgroup := by
  let : CompactSpace U.toOpenSubgroup.toSubgroup :=
    isCompact_iff_compactSpace.mp U.isCompact
  let : Finite (U.toOpenSubgroup.toSubgroup ⧸
      V.toOpenSubgroup.toSubgroup.subgroupOf U.toOpenSubgroup.toSubgroup) :=
    Subgroup.quotient_finite_of_isOpen _
      (show IsOpen (Subtype.val ⁻¹' (V.toOpenSubgroup : Set G)) from
        V.toOpenSubgroup.isOpen.preimage continuous_subtype_val)
  exact Subgroup.isFiniteRelIndex_iff_finiteIndex.mpr
    Subgroup.finiteIndex_of_finite_quotient

private theorem conj_right_member {G : Type*} [Group G] (K : Subgroup G)
    (a u : G) (hu : u ∈ K) :
    K.map (MulAut.conj (a * u)).toMonoidHom = K.map (MulAut.conj a).toMonoidHom := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    refine ⟨u * y * u⁻¹, K.mul_mem (K.mul_mem hu hy) (K.inv_mem hu), ?_⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    group
  · rintro ⟨y,hy,rfl⟩
    refine ⟨u⁻¹ * y * u, K.mul_mem (K.mul_mem (K.inv_mem hu) hy) hu, ?_⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    group

private theorem conj_comap {G J : Type*} [Group G] [Group J]
    (f : G →* J) (H : Subgroup J) (a : G) :
    (H.comap f).map (MulAut.conj a).toMonoidHom =
      (H.map (MulAut.conj (f a)).toMonoidHom).comap f := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨f y, hy, by simp [MulAut.conj_apply]⟩
  · rintro ⟨y,hy,he⟩
    refine ⟨a⁻¹ * x * a, ?_, ?_⟩
    · change f (a⁻¹ * x * a) ∈ H
      have hfy : f (a⁻¹ * x * a) = y := by
        simp only [map_mul, map_inv]
        change f a * y * (f a)⁻¹ = f x at he
        rw [← he]
        group
      rwa [hfy]
    · simp [MulAut.conj_apply, mul_assoc]
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}

private theorem component_finite_relindex (V U : Level F ζ hζ)
    (c : KPFiniteCuspAtlas.FiniteCover F ζ hζ) :
    (KPCuspGenuineMonodromy.Component F ζ hζ V c).IsFiniteRelIndex
      (KPCuspGenuineMonodromy.Component F ζ hζ U c) := by
  let := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).2.2
  have hi := level_finite_relindex V U
  exact ((hi.map (KPCuspGenuineMonodromy.finiteBase F ζ hζ)).map
    (MulAut.conj (KPCuspGenuineMonodromy.finiteBase F ζ hζ c)).toMonoidHom).comap
      (KPFiniteComponents.diagonal F)

private theorem component_conjugate_eq (U : Level F ζ hζ)
    {c g : KPFiniteCuspAtlas.FiniteCover F ζ hζ}
    (δ : KPCuspArithmetic.PGL2 F) (ε : rootsOfUnity 3 F) (u : U.toOpenSubgroup)
    (hg : g = KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ δ *
      KPCuspGenuineMonodromy.central F ζ hζ ε * c * u) :
    (KPCuspGenuineMonodromy.Component F ζ hζ U c).map (MulAut.conj δ).toMonoidHom =
      KPCuspGenuineMonodromy.Component F ζ hζ U g := by
  let φ := KPCuspGenuineMonodromy.finiteBase F ζ hζ
  let d := KPFiniteComponents.diagonal F
  have hd : φ (KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ δ) = d δ :=
    congrArg (fun f => f δ) (KPCuspGenuineMonodromy.finite_cover_exact F ζ hζ).2.2.2.1
  have hz : φ (KPCuspGenuineMonodromy.central F ζ hζ ε) = 1 := by
    apply MonoidHom.mem_ker.mp
    rw [← (KPCuspGenuineMonodromy.finite_cover_exact F ζ hζ).2.1]
    exact ⟨ε,rfl⟩
  have hp : φ g = d δ * φ c * φ u := by
    rw [hg, map_mul, map_mul, map_mul, hd, hz, mul_one]
  change (((U.toOpenSubgroup.toSubgroup.map φ).map
    (MulAut.conj (φ c)).toMonoidHom).comap d).map (MulAut.conj δ).toMonoidHom =
      ((U.toOpenSubgroup.toSubgroup.map φ).map (MulAut.conj (φ g)).toMonoidHom).comap d
  rw [conj_comap, hp,
    conj_right_member _ _ _ (show φ u ∈ U.toOpenSubgroup.toSubgroup.map φ from ⟨u,u.property,rfl⟩),
    Subgroup.map_map]
  congr 2
  ext x
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  group

private theorem inf_finite_relindex {G : Type*} [Group G]
    {H K : Subgroup G} (L : Subgroup G) (h : H.IsFiniteRelIndex K) :
    (H ⊓ L).IsFiniteRelIndex (K ⊓ L) := by
  have hi := (h.comap L.subtype).map L.subtype
  simpa only [Subgroup.comap_subtype, Subgroup.subgroupOf_map_subtype] using hi

omit [NumberField F] in
private theorem conjugated_cusp_finite_relindex
    {Γ Δ : Subgroup (KPCuspArithmetic.PGL2 F)}
    {q r : KPCuspArithmetic.Cusp F} (σ τ δ : KPCuspArithmetic.PGL2 F)
    (h : (Γ.map (MulAut.conj δ).toMonoidHom).IsFiniteRelIndex Δ)
    (hq : δ • q = r) :
    ((KPCuspArithmetic.conjugatedStabilizer F Γ q σ).map
      (MulAut.conj (τ⁻¹ * δ * σ)).toMonoidHom).IsFiniteRelIndex
        (KPCuspArithmetic.conjugatedStabilizer F Δ r τ) := by
  have hi := (inf_finite_relindex (MulAction.stabilizer (KPCuspArithmetic.PGL2 F) r) h).map
    (MulAut.conj τ⁻¹).toMonoidHom
  have he : (KPCuspArithmetic.conjugatedStabilizer F Γ q σ).map
      (MulAut.conj (τ⁻¹ * δ * σ)).toMonoidHom =
      ((Γ.map (MulAut.conj δ).toMonoidHom) ⊓
        MulAction.stabilizer (KPCuspArithmetic.PGL2 F) r).map
          (MulAut.conj τ⁻¹).toMonoidHom := by
    rw [← hq, MulAction.stabilizer_smul_eq_stabilizer_map_conj,
      ← Subgroup.map_inf _ _ _ (MulAut.conj δ).injective]
    unfold KPCuspArithmetic.conjugatedStabilizer
    simp only [Subgroup.map_map]
    congr 1
    ext x
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    group
  rw [he]
  exact hi

private theorem component_conjugate_finite_relindex (V U : Level F ζ hζ)
    {c g : KPFiniteCuspAtlas.FiniteCover F ζ hζ}
    (δ : KPCuspArithmetic.PGL2 F) (ε : rootsOfUnity 3 F) (u : U.toOpenSubgroup)
    (hg : g = KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ δ *
      KPCuspGenuineMonodromy.central F ζ hζ ε * c * u) :
    ((KPCuspGenuineMonodromy.Component F ζ hζ V c).map
      (MulAut.conj δ).toMonoidHom).IsFiniteRelIndex
        (KPCuspGenuineMonodromy.Component F ζ hζ U g) := by
  rw [← component_conjugate_eq U δ ε u hg]
  exact (component_finite_relindex V U c).map (MulAut.conj δ).toMonoidHom

private theorem conj_member_eq {G : Type*} [Group G] (K : Subgroup G)
    (a : G) (ha : a ∈ K) : K.map (MulAut.conj a).toMonoidHom = K := by
  have hi := conj_right_member K 1 a ha
  have he : (MulAut.conj (1 : G)).toMonoidHom = MonoidHom.id G := by ext x; simp
  rw [one_mul, he, Subgroup.map_id] at hi
  exact hi

private theorem component_cusp_match_finite_relindex
    (V U : Level F ζ hζ) {c g : KPFiniteCuspAtlas.FiniteCover F ζ hζ}
    (δ : KPCuspArithmetic.PGL2 F) (ε : rootsOfUnity 3 F) (u : U.toOpenSubgroup)
    (η : KPCuspGenuineMonodromy.Component F ζ hζ U g)
    (hg : g = KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ δ *
      KPCuspGenuineMonodromy.central F ζ hζ ε * c * u) :
    ((KPCuspGenuineMonodromy.Component F ζ hζ V c).map
      (MulAut.conj (η.val⁻¹ * δ)).toMonoidHom).IsFiniteRelIndex
        (KPCuspGenuineMonodromy.Component F ζ hζ U g) := by
  have hi := (component_conjugate_finite_relindex V U δ ε u hg).map
    (MulAut.conj η.val⁻¹).toMonoidHom
  rw [conj_member_eq _ _ ((KPCuspGenuineMonodromy.Component F ζ hζ U g).inv_mem η.property)] at hi
  convert hi using 1
  rw [Subgroup.map_map]
  congr 1
  ext x
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  group

private theorem actual_cusp_match_index
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0} {V U : Level F ζ hζ}
    (AV : KPFiniteCuspAtlas.Atlas F ζ hζ hF V)
    (AU : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (j : CuspIndex AV) (k : CuspIndex AU)
    (δ : KPCuspArithmetic.PGL2 F)
    (η : KPCuspGenuineMonodromy.Component F ζ hζ U (AU.representative k.1))
    (ε : rootsOfUnity 3 F) (u : U.toOpenSubgroup)
    (hc : AU.representative k.1 = KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ δ *
      KPCuspGenuineMonodromy.central F ζ hζ ε * AV.representative j.1 * u)
    (hq : η.val • (AU.cuspAtlas k.1).cusp k.2 = δ • (AV.cuspAtlas j.1).cusp j.2) :
    (((KPCuspArithmetic.conjugatedStabilizer F
      (KPCuspGenuineMonodromy.Component F ζ hζ V (AV.representative j.1))
      ((AV.cuspAtlas j.1).cusp j.2) ((AV.cuspAtlas j.1).representative j.2)).map
        (MulAut.conj (((AU.cuspAtlas k.1).representative k.2)⁻¹ * (η.val⁻¹ * δ) *
          (AV.cuspAtlas j.1).representative j.2)).toMonoidHom).subgroupOf
      (KPCuspArithmetic.conjugatedStabilizer F
        (KPCuspGenuineMonodromy.Component F ζ hζ U (AU.representative k.1))
        ((AU.cuspAtlas k.1).cusp k.2) ((AU.cuspAtlas k.1).representative k.2))).FiniteIndex := by
  apply Subgroup.isFiniteRelIndex_iff_finiteIndex.mp
  apply conjugated_cusp_finite_relindex
  · exact component_cusp_match_finite_relindex V U δ ε u η hc
  · rw [mul_smul, ← hq, inv_smul_smul]

end FiniteIndexContinuation

namespace CuspIndexAccounting

open MulAction
private theorem sum_stabilizer_indices
    (G X : Type*) [Group G] [MulAction G X] [Finite X] :
    let : Fintype (Quotient (orbitRel G X)) := Fintype.ofFinite _
    (∑ ω : Quotient (orbitRel G X), (stabilizer G ω.out).index) = Nat.card X := by
  let : Fintype (Quotient (orbitRel G X)) := Fintype.ofFinite _
  have hfinite (ω : Quotient (orbitRel G X)) : Finite (G ⧸ stabilizer G ω.out) :=
    Finite.of_equiv (orbit G ω.out) (orbitEquivQuotientStabilizer G ω.out)
  have he := Nat.card_congr (selfEquivSigmaOrbitsQuotientStabilizer G X)
  rw [Nat.card_sigma] at he
  exact he.symm

private theorem coset_stabilizer (G : Type*) [Group G] (H K : Subgroup G) (a : G) :
    stabilizer K (a : G ⧸ H) = (H.map (MulAut.conj a).toMonoidHom).subgroupOf K := by
  ext k
  change ((k.val * a : G ⧸ H) = (a : G ⧸ H)) ↔ k.val ∈ H.map (MulAut.conj a).toMonoidHom
  rw [QuotientGroup.eq]
  constructor
  · intro hk
    refine ⟨a⁻¹ * k.val * a, ?_, ?_⟩
    · change a⁻¹ * k.val * a ∈ H
      convert H.inv_mem hk using 1; group
    · simp [MulAut.conj_apply, mul_assoc]
  · rintro ⟨x,hx,hk⟩
    change a * x * a⁻¹ = k.val at hk
    rw [← hk]
    convert H.inv_mem hx using 1; group

private theorem sum_coset_stabilizer_indices (G : Type*) [Group G]
    (H K : Subgroup G) [H.FiniteIndex] :
    let : Fintype (Quotient (orbitRel K (G ⧸ H))) := Fintype.ofFinite _
    (∑ ω : Quotient (orbitRel K (G ⧸ H)),
      ((H.map (MulAut.conj ω.out.out).toMonoidHom).subgroupOf K).index) = H.index := by
  let : Fintype (Quotient (orbitRel K (G ⧸ H))) := Fintype.ofFinite _
  have hi := sum_stabilizer_indices K (G ⧸ H)
  have he (ω : Quotient (orbitRel K (G ⧸ H))) :
      stabilizer K ω.out = (H.map (MulAut.conj ω.out.out).toMonoidHom).subgroupOf K := by
    have hh := coset_stabilizer G H K ω.out.out
    simpa only [Quotient.out_eq'] using hh
  simpa only [he, Subgroup.index] using hi

 def cuspOrbitPoint {G X : Type*} [Group G] [MulAction G X]
    (q : X) (a : G) : orbit G q := ⟨a⁻¹ • q, mem_orbit q a⁻¹⟩

 theorem coset_cusp_orbit_iff {G X : Type*} [Group G] [MulAction G X]
    (H : Subgroup G) (q : X) (a b : G) :
    orbitRel (stabilizer G q) (G ⧸ H) (a : G ⧸ H) (b : G ⧸ H) ↔
      orbitRel H (orbit G q) (cuspOrbitPoint q a) (cuspOrbitPoint q b) := by
  rw [orbitRel_apply, mem_orbit_iff, orbitRel_apply, mem_subgroup_orbit_iff, mem_orbit_iff]
  constructor
  · rintro ⟨k,hk⟩
    change (k.val * b : G ⧸ H) = (a : G ⧸ H) at hk
    have hh := H.inv_mem (QuotientGroup.eq.mp hk)
    refine ⟨⟨a⁻¹ * k.val * b, ?_⟩, ?_⟩
    · convert hh using 1; group
    · change (a⁻¹ * k.val * b) • (b⁻¹ • q) = a⁻¹ • q
      rw [mul_smul, mul_smul, smul_inv_smul, k.property]
  · rintro ⟨h,hh⟩
    change h.val • (b⁻¹ • q) = a⁻¹ • q at hh
    have hk : (a * h.val * b⁻¹) • q = q := by
      rw [mul_smul, mul_smul, hh, smul_inv_smul]
    refine ⟨⟨a * h.val * b⁻¹, hk⟩, ?_⟩
    change ((a * h.val * b⁻¹) * b : G ⧸ H) = (a : G ⧸ H)
    have he : (a * h.val * b⁻¹) * b = a * h.val := by group
    rw [he, QuotientGroup.mk_mul_of_mem _ h.property]

 def cosetToCuspOrbit {G X : Type*} [Group G] [MulAction G X]
    (H : Subgroup G) (q : X) :
    (G ⧸ H) → Quotient (orbitRel H (orbit G q)) :=
  Quotient.lift (fun a => Quotient.mk'' (cuspOrbitPoint q a)) (by
    intro a b hab
    apply Quotient.sound
    apply (coset_cusp_orbit_iff H q a b).mp
    apply orbitRel_apply.mpr
    apply mem_orbit_iff.mpr
    exact ⟨1, by simpa using (Quotient.sound hab : (a : G ⧸ H) = (b : G ⧸ H)).symm⟩)

 def cosetOrbitsToCuspOrbits {G X : Type*} [Group G] [MulAction G X]
    (H : Subgroup G) (q : X) :
    Quotient (orbitRel (stabilizer G q) (G ⧸ H)) →
      Quotient (orbitRel H (orbit G q)) :=
  Quotient.lift (cosetToCuspOrbit H q) (by
    intro a b hab
    induction a using QuotientGroup.induction_on with | H a =>
      induction b using QuotientGroup.induction_on with | H b =>
        apply Quotient.sound
        exact (coset_cusp_orbit_iff H q a b).mp hab)

 noncomputable def cosetOrbitsEquivCuspOrbits {G X : Type*} [Group G] [MulAction G X]
    (H : Subgroup G) (q : X) :
    Quotient (orbitRel (stabilizer G q) (G ⧸ H)) ≃
      Quotient (orbitRel H (orbit G q)) :=
  Equiv.ofBijective (cosetOrbitsToCuspOrbits H q) (by
    constructor
    · intro a b hab
      induction a using Quotient.inductionOn with | h a =>
        induction b using Quotient.inductionOn with | h b =>
          induction a using QuotientGroup.induction_on with | H a =>
            induction b using QuotientGroup.induction_on with | H b =>
              apply Quotient.sound
              exact (coset_cusp_orbit_iff H q a b).mpr (Quotient.exact hab)
    · intro x
      induction x using Quotient.inductionOn with | h x =>
        obtain ⟨a,ha⟩ := mem_orbit_iff.mp x.property
        refine ⟨Quotient.mk'' ((a⁻¹ : G) : G ⧸ H), ?_⟩
        change Quotient.mk'' (cuspOrbitPoint q a⁻¹) = Quotient.mk'' x
        congr 1
        apply Subtype.ext
        simpa [cuspOrbitPoint] using ha)

private theorem cusp_index_transport {G X : Type*} [Group G] [MulAction G X]
    {Γ Δ : Subgroup G} (h : Γ ≤ Δ) (q : X) (a : Δ) (τ : G) :
    (((Γ.subgroupOf Δ).map (MulAut.conj a).toMonoidHom).subgroupOf
      (stabilizer Δ q)).index =
    ((Γ ⊓ stabilizer G (a.val⁻¹ • q)).map
      (MulAut.conj (τ⁻¹ * a.val)).toMonoidHom).relIndex
      ((Δ ⊓ stabilizer G q).map (MulAut.conj τ⁻¹).toMonoidHom) := by
  have hs : (stabilizer Δ q).map Δ.subtype = Δ ⊓ stabilizer G q := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.property,hy⟩
    · rintro ⟨hx,hsx⟩
      exact ⟨⟨x,hx⟩,hsx,rfl⟩
  have hg : ((Γ.subgroupOf Δ).map (MulAut.conj a).toMonoidHom).map Δ.subtype =
      Γ.map (MulAut.conj a.val).toMonoidHom := by
    rw [Subgroup.map_map]
    have he : Δ.subtype.comp (MulAut.conj a).toMonoidHom =
        (MulAut.conj a.val).toMonoidHom.comp Δ.subtype := by ext x; rfl
    rw [he, ← Subgroup.map_map, Subgroup.map_subgroupOf_eq_of_le h]
  change ((Γ.subgroupOf Δ).map (MulAut.conj a).toMonoidHom).relIndex (stabilizer Δ q) = _
  rw [← Subgroup.relIndex_map_map_of_injective _ _ Δ.subtype_injective, hg, hs]
  have ht : (Γ ⊓ stabilizer G (a.val⁻¹ • q)).map
      (MulAut.conj (τ⁻¹ * a.val)).toMonoidHom =
      ((Γ.map (MulAut.conj a.val).toMonoidHom) ⊓ stabilizer G q).map
        (MulAut.conj τ⁻¹).toMonoidHom := by
    have he : stabilizer G (a.val⁻¹ • q) =
        (stabilizer G q).map (MulAut.conj a.val⁻¹).toMonoidHom :=
      stabilizer_smul_eq_stabilizer_map_conj _ _
    have hi : (MulAut.conj a.val).toMonoidHom.comp
        (MulAut.conj a.val⁻¹).toMonoidHom = MonoidHom.id G := by
      ext x
      simp [MulAut.conj_apply, mul_assoc]
    have hh : (stabilizer G (a.val⁻¹ • q)).map
        (MulAut.conj a.val).toMonoidHom = stabilizer G q := by
      rw [he, Subgroup.map_map, hi, Subgroup.map_id]
    rw [← hh, ← Subgroup.map_inf _ _ _ (MulAut.conj a.val).injective,
      Subgroup.map_map]
    congr 1
    ext x
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    group
  rw [ht, Subgroup.relIndex_map_map_of_injective _ _ (MulAut.conj τ⁻¹).injective]
  rw [Subgroup.relIndex, Subgroup.relIndex]
  congr 1
  ext x
  simp only [Subgroup.mem_subgroupOf, Subgroup.mem_inf]
  exact (and_iff_left x.property.2).symm

open DedekindZetaZeroFree

 def actual_component_cusp_orbit_equiv
    {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
    (V U : Level F ζ hζ) (c : KPFiniteCuspAtlas.FiniteCover F ζ hζ)
    (q : KPCuspArithmetic.Cusp F) :
    let Γ := KPCuspGenuineMonodromy.Component F ζ hζ V c
    let Δ := KPCuspGenuineMonodromy.Component F ζ hζ U c
    Quotient (orbitRel (stabilizer Δ q) (Δ ⧸ Γ.subgroupOf Δ)) ≃
      Quotient (orbitRel (Γ.subgroupOf Δ) (orbit Δ q)) :=
  cosetOrbitsEquivCuspOrbits _ q

end CuspIndexAccounting

namespace ActualIndexPort
open MeasureTheory
open scoped ENNReal

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}

 def arithmetic_forget
    {Γ Δ : Subgroup (KPCuspArithmetic.PGL2 F)} (h : Γ ≤ Δ) :
    KPCuspSiegel.OrbitQuotient F Γ → KPCuspSiegel.OrbitQuotient F Δ :=
  Quotient.lift (KPCuspSiegel.projection F Δ) (by
    intro x y hxy
    apply Quotient.sound
    obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hxy)
    exact MulAction.orbitRel_apply.mpr
      (MulAction.mem_orbit_iff.mpr ⟨⟨g.val,h g.property⟩,hg⟩))

private theorem arithmetic_forget_measurable
    {Γ Δ : Subgroup (KPCuspArithmetic.PGL2 F)} (h : Γ ≤ Δ) :
    Measurable (arithmetic_forget h) := by
  apply measurable_from_quotient.mpr
  exact measurable_quotient_mk''

private theorem subgroupOf_fundamental
    {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
    {Γ Δ : Subgroup G} (h : Γ ≤ Δ) {μ : Measure X} {E : Set X}
    (hE : IsFundamentalDomain Γ E μ) :
    IsFundamentalDomain (Γ.subgroupOf Δ) E μ := by
  have he := hE.preimage_of_equiv (MeasureTheory.MeasurePreserving.id μ).quasiMeasurePreserving
    (Subgroup.subgroupOfEquivOfLe h).symm.bijective (by intro g x; rfl)
  exact he

private theorem arithmetic_volume_index
    {Γ Δ : Subgroup (KPCuspArithmetic.PGL2 F)} (h : Γ ≤ Δ)
    [(Γ.subgroupOf Δ).FiniteIndex]
    {E D : Set (KPFiniteCuspAtlas.SymmetricSpace F)}
    (hE : IsFundamentalDomain Γ E (KPArch.hyperbolicVolume (KPCuspLogShape.dimension F)))
    (hD : IsFundamentalDomain Δ D (KPArch.hyperbolicVolume (KPCuspLogShape.dimension F))) :
    Measure.map (arithmetic_forget h) (KPFiniteCuspAtlas.quotientVolume F Γ E) =
      (Γ.relIndex Δ : ℝ≥0∞) • KPFiniteCuspAtlas.quotientVolume F Δ D := by
  letI : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  letI : Countable (Matrix (Fin 2) (Fin 2) F) := inferInstanceAs (Countable (Fin 2 → Fin 2 → F))
  letI : Countable (Matrix.GeneralLinearGroup (Fin 2) F) := Units.val_injective.countable
  letI : Countable (KPCuspArithmetic.PGL2 F) := Matrix.ProjGenLinGroup.mk_surjective.countable
  let μ := KPArch.hyperbolicVolume (KPCuspLogShape.dimension F)
  letI : MeasurableConstSMul Δ (KPFiniteCuspAtlas.SymmetricSpace F) :=
    ⟨fun g => (KPFiniteAdelicCuspEnds.arch_smul_measurePreserving F g.val).measurable⟩
  letI : SMulInvariantMeasure Δ (KPFiniteCuspAtlas.SymmetricSpace F) μ :=
    ⟨fun g _ hs => (KPFiniteAdelicCuspEnds.arch_smul_measurePreserving F g.val).measure_preimage
      hs.nullMeasurableSet⟩
  unfold KPFiniteCuspAtlas.quotientVolume
  rw [Measure.map_map (arithmetic_forget_measurable h)
    (show Measurable (KPCuspSiegel.projection F Γ) from measurable_quotient_mk'')]
  have hcomp : arithmetic_forget h ∘ KPCuspSiegel.projection F Γ =
      KPCuspSiegel.projection F Δ := rfl
  rw [hcomp]
  ext T hT
  have hm : Measurable (KPCuspSiegel.projection F Δ) := measurable_quotient_mk''
  rw [Measure.smul_apply, Measure.map_apply hm hT, Measure.map_apply hm hT,
    Measure.restrict_apply (hm hT), Measure.restrict_apply (hm hT)]
  have hi := NormOneTransition.IndexPort.integral_index μ (Γ.subgroupOf Δ)
    (subgroupOf_fundamental h hE) hD
    (((KPCuspSiegel.projection F Δ) ⁻¹' T).indicator (fun _ => (1 : ℝ≥0∞)))
    (by
      intro g x
      have hq : KPCuspSiegel.projection F Δ (g • x) = KPCuspSiegel.projection F Δ x := by
        apply Quotient.sound
        exact MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨g,rfl⟩)
      simp only [Set.indicator, Set.mem_preimage, hq])
  simpa only [lintegral_indicator (hm hT), setLIntegral_one,
    Measure.restrict_apply (hm hT), Set.inter_comm, Subgroup.relIndex, smul_eq_mul] using hi

end ActualIndexPort

namespace ShiftedIndexPort
open MeasureTheory
open scoped ENNReal
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}

 def arithmetic_transition
    {Γ Δ : Subgroup (KPCuspArithmetic.PGL2 F)} (δ : KPCuspArithmetic.PGL2 F)
    (h : Γ.map (MulAut.conj δ).toMonoidHom ≤ Δ) :
    KPCuspSiegel.OrbitQuotient F Γ → KPCuspSiegel.OrbitQuotient F Δ :=
  Quotient.lift (fun x => KPCuspSiegel.projection F Δ (δ • x)) (by
    intro x y hxy
    obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hxy)
    apply Quotient.sound
    apply MulAction.orbitRel_apply.mpr
    refine MulAction.mem_orbit_iff.mpr ⟨⟨δ * g.val * δ⁻¹, h ⟨g.val,g.property,rfl⟩⟩,?_⟩
    change (δ * g.val * δ⁻¹) • (δ • y) = δ • x
    simp only [mul_smul, inv_smul_smul]
    exact congrArg (fun z => δ • z) hg)

private theorem arithmetic_transition_measurable
    {Γ Δ : Subgroup (KPCuspArithmetic.PGL2 F)} (δ : KPCuspArithmetic.PGL2 F)
    (h : Γ.map (MulAut.conj δ).toMonoidHom ≤ Δ) :
    Measurable (arithmetic_transition δ h) := by
  apply measurable_from_quotient.mpr
  exact measurable_quotient_mk''.comp
    (KPFiniteAdelicCuspEnds.arch_smul_measurePreserving F δ).measurable

private theorem conjugated_fundamental
    {Γ : Subgroup (KPCuspArithmetic.PGL2 F)} (δ : KPCuspArithmetic.PGL2 F)
    {E : Set (KPFiniteCuspAtlas.SymmetricSpace F)}
    (hE : IsFundamentalDomain Γ E (KPArch.hyperbolicVolume (KPCuspLogShape.dimension F))) :
    IsFundamentalDomain (Γ.map (MulAut.conj δ).toMonoidHom)
      ((fun x => δ • x) '' E) (KPArch.hyperbolicVolume (KPCuspLogShape.dimension F)) := by
  let e := (MulAut.conj δ).subgroupMap Γ
  refine hE.image_of_equiv (MulAction.toPerm δ)
    (KPFiniteAdelicCuspEnds.arch_smul_measurePreserving F δ⁻¹).quasiMeasurePreserving
    e.symm.toEquiv ?_
  intro g x
  change δ • ((e.symm g).val • x) = g.val • (δ • x)
  have he : δ * (e.symm g).val * δ⁻¹ = g.val :=
    congrArg Subtype.val (e.apply_symm_apply g)
  rw [← he]
  simp only [mul_smul, inv_smul_smul]

private theorem rational_action_restrict
    (δ : KPCuspArithmetic.PGL2 F) (E : Set (KPFiniteCuspAtlas.SymmetricSpace F)) :
    Measure.map (fun x => δ • x)
      ((KPArch.hyperbolicVolume (KPCuspLogShape.dimension F)).restrict E) =
      (KPArch.hyperbolicVolume (KPCuspLogShape.dimension F)).restrict
        ((fun x => δ • x) '' E) := by
  letI : MeasurableConstSMul (KPCuspArithmetic.PGL2 F) (KPFiniteCuspAtlas.SymmetricSpace F) :=
    ⟨fun g => (KPFiniteAdelicCuspEnds.arch_smul_measurePreserving F g).measurable⟩
  exact ((KPFiniteAdelicCuspEnds.arch_smul_measurePreserving F δ).restrict_image_emb
    (measurableEmbedding_const_smul δ) E).map_eq

private theorem conjugated_quotient_volume
    (Γ : Subgroup (KPCuspArithmetic.PGL2 F)) (δ : KPCuspArithmetic.PGL2 F)
    (E : Set (KPFiniteCuspAtlas.SymmetricSpace F)) :
    Measure.map (arithmetic_transition δ (le_refl (Γ.map (MulAut.conj δ).toMonoidHom)))
      (KPFiniteCuspAtlas.quotientVolume F Γ E) =
      KPFiniteCuspAtlas.quotientVolume F (Γ.map (MulAut.conj δ).toMonoidHom)
        ((fun x => δ • x) '' E) := by
  unfold KPFiniteCuspAtlas.quotientVolume
  rw [Measure.map_map (arithmetic_transition_measurable _ _)
    (show Measurable (KPCuspSiegel.projection F Γ) from measurable_quotient_mk''),
    ← rational_action_restrict δ E,
    Measure.map_map
      (show Measurable (KPCuspSiegel.projection F (Γ.map (MulAut.conj δ).toMonoidHom))
        from measurable_quotient_mk'')
      (KPFiniteAdelicCuspEnds.arch_smul_measurePreserving F δ).measurable]
  rfl

private theorem arithmetic_transition_volume_index
    {Γ Δ : Subgroup (KPCuspArithmetic.PGL2 F)} (δ : KPCuspArithmetic.PGL2 F)
    (h : Γ.map (MulAut.conj δ).toMonoidHom ≤ Δ)
    [((Γ.map (MulAut.conj δ).toMonoidHom).subgroupOf Δ).FiniteIndex]
    {E D : Set (KPFiniteCuspAtlas.SymmetricSpace F)}
    (hE : IsFundamentalDomain Γ E (KPArch.hyperbolicVolume (KPCuspLogShape.dimension F)))
    (hD : IsFundamentalDomain Δ D (KPArch.hyperbolicVolume (KPCuspLogShape.dimension F))) :
    Measure.map (arithmetic_transition δ h) (KPFiniteCuspAtlas.quotientVolume F Γ E) =
      ((Γ.map (MulAut.conj δ).toMonoidHom).relIndex Δ : ℝ≥0∞) •
        KPFiniteCuspAtlas.quotientVolume F Δ D := by
  have he : arithmetic_transition δ h = ActualIndexPort.arithmetic_forget h ∘
      arithmetic_transition δ (le_refl (Γ.map (MulAut.conj δ).toMonoidHom)) := by
    funext x
    induction x using Quotient.inductionOn with
    | h x => rfl
  rw [he, ← Measure.map_map (ActualIndexPort.arithmetic_forget_measurable h)
    (arithmetic_transition_measurable δ _), conjugated_quotient_volume]
  exact ActualIndexPort.arithmetic_volume_index h (conjugated_fundamental δ hE) hD

private theorem actual_shifted_component_volume_index
    (V U : Level F ζ hζ)
    (h : V.toOpenSubgroup.toSubgroup ≤ U.toOpenSubgroup.toSubgroup)
    {c g : KPFiniteCuspAtlas.FiniteCover F ζ hζ}
    (δ : KPCuspArithmetic.PGL2 F) (ε : rootsOfUnity 3 F) (u : U.toOpenSubgroup)
    (hg : g = KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ δ *
      KPCuspGenuineMonodromy.central F ζ hζ ε * c * u)
    {E D : Set (KPFiniteCuspAtlas.SymmetricSpace F)}
    (hE : IsFundamentalDomain (KPCuspGenuineMonodromy.Component F ζ hζ V c) E
      (KPArch.hyperbolicVolume (KPCuspLogShape.dimension F)))
    (hD : IsFundamentalDomain (KPCuspGenuineMonodromy.Component F ζ hζ U g) D
      (KPArch.hyperbolicVolume (KPCuspLogShape.dimension F))) :
    Measure.map (arithmetic_transition δ (AllLevelGeometry.actual_component_conjugate h δ ε u hg))
      (KPFiniteCuspAtlas.quotientVolume F (KPCuspGenuineMonodromy.Component F ζ hζ V c) E) =
      (((KPCuspGenuineMonodromy.Component F ζ hζ V c).map (MulAut.conj δ).toMonoidHom).relIndex
        (KPCuspGenuineMonodromy.Component F ζ hζ U g) : ℝ≥0∞) •
      KPFiniteCuspAtlas.quotientVolume F (KPCuspGenuineMonodromy.Component F ζ hζ U g) D := by
  letI := Subgroup.isFiniteRelIndex_iff_finiteIndex.mp
    (FiniteIndexContinuation.component_conjugate_finite_relindex V U δ ε u hg)
  exact arithmetic_transition_volume_index δ
    (AllLevelGeometry.actual_component_conjugate h δ ε u hg) hE hD

private theorem actual_shifted_component_commutes
    (P : SphericalTransport F ζ hζ) (V U : Level F ζ hζ)
    (h : V.toOpenSubgroup.toSubgroup ≤ U.toOpenSubgroup.toSubgroup)
    {c g : KPFiniteCuspAtlas.FiniteCover F ζ hζ}
    (δ : KPCuspArithmetic.PGL2 F) (ε : rootsOfUnity 3 F) (u : U.toOpenSubgroup)
    (hg : g = KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ δ *
      KPCuspGenuineMonodromy.central F ζ hζ ε * c * u)
    (x : KPCuspSiegel.OrbitQuotient F (KPCuspGenuineMonodromy.Component F ζ hζ V c)) :
    P.forget V U h (KPFiniteCuspAtlas.componentMap F ζ hζ V c x) =
      KPFiniteCuspAtlas.componentMap F ζ hζ U g
        (arithmetic_transition δ (AllLevelGeometry.actual_component_conjugate h δ ε u hg) x) := by
  induction x using Quotient.inductionOn with
  | h x =>
    change P.forget V U h (Quotient.mk _ (x,c)) = Quotient.mk _ (δ • x,g)
    rw [P.forget_formula]
    exact Quotient.sound ⟨δ,ε,u,rfl,hg⟩

private theorem component_map_measurable
    (U : Level F ζ hζ) (c : KPFiniteCuspAtlas.FiniteCover F ζ hζ) :
    Measurable (KPFiniteCuspAtlas.componentMap F ζ hζ U c) := by
  apply measurable_from_quotient.mpr
  exact (continuous_quotient_mk'.comp (continuous_id.prodMk continuous_const)).measurable

private theorem actual_weighted_component_pushforward
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0} {V U : Level F ζ hζ}
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : SphericalTransport F ζ hζ)
    (h : V.toOpenSubgroup.toSubgroup ≤ U.toOpenSubgroup.toSubgroup)
    (AV : KPFiniteCuspAtlas.Atlas F ζ hζ hF V)
    (AU : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (DV : GeometricDisintegration AV R P)
    (i : Fin AV.componentCount) (k : Fin AU.componentCount)
    (δ : KPCuspArithmetic.PGL2 F) (ε : rootsOfUnity 3 F) (u : U.toOpenSubgroup)
    (hc : AU.representative k = KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ δ *
      KPCuspGenuineMonodromy.central F ζ hζ ε * AV.representative i * u) :
    Measure.map (P.forget V U h)
      ((sphericalMeasure F ζ hζ R P V).restrict
        (Set.range (KPFiniteCuspAtlas.componentMap F ζ hζ V (AV.representative i)))) =
      (DV.componentWeight i *
        (((KPCuspGenuineMonodromy.Component F ζ hζ V (AV.representative i)).map
          (MulAut.conj δ).toMonoidHom).relIndex
            (KPCuspGenuineMonodromy.Component F ζ hζ U (AU.representative k)) : ℝ≥0∞)) •
      Measure.map (KPFiniteCuspAtlas.componentMap F ζ hζ U (AU.representative k))
        (KPFiniteCuspAtlas.quotientVolume F
          (KPCuspGenuineMonodromy.Component F ζ hζ U (AU.representative k))
          (AU.cuspAtlas k).fundamentalDomain) := by
  have hfine := component_map_measurable V (AV.representative i)
  have hcoarse := component_map_measurable U (AU.representative k)
  have hforget := (P.forget_continuous V U h).measurable
  rw [DV.component_measure i, Measure.map_smul _ hforget.aemeasurable,
    Measure.map_map hforget hfine]
  have he : P.forget V U h ∘ KPFiniteCuspAtlas.componentMap F ζ hζ V (AV.representative i) =
      KPFiniteCuspAtlas.componentMap F ζ hζ U (AU.representative k) ∘
        arithmetic_transition δ (AllLevelGeometry.actual_component_conjugate h δ ε u hc) := by
    funext x
    exact actual_shifted_component_commutes P V U h δ ε u hc x
  rw [he, ← Measure.map_map hcoarse (arithmetic_transition_measurable δ _),
    actual_shifted_component_volume_index V U h δ ε u hc
      (AV.cuspAtlas i).isFundamentalDomain (AU.cuspAtlas k).isFundamentalDomain,
    Measure.map_smul _ hcoarse.aemeasurable, smul_smul]

 def component_label
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0} {U : Level F ζ hζ}
    (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U) (x : Spherical F ζ hζ U) :
    Fin A.componentCount := (A.components.symm x).1

private theorem component_label_formula
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0} {U : Level F ζ hζ}
    (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U) (i : Fin A.componentCount)
    (x : KPCuspSiegel.OrbitQuotient F (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative i))) :
    component_label A (KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative i) x) = i := by
  rw [← A.components_formula i x]
  simp [component_label]

private theorem component_range_disjoint
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0} {U : Level F ζ hζ}
    (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U) :
    Pairwise (fun i j : Fin A.componentCount => Disjoint
      (Set.range (KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative i)))
      (Set.range (KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative j)))) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro x ⟨y,rfl⟩ ⟨z,hz⟩
  have he := congrArg (component_label A) hz
  rw [component_label_formula, component_label_formula] at he
  exact hij he.symm

private theorem matched_component_preimage
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0} {V U : Level F ζ hζ}
    (P : SphericalTransport F ζ hζ)
    (h : V.toOpenSubgroup.toSubgroup ≤ U.toOpenSubgroup.toSubgroup)
    (AV : KPFiniteCuspAtlas.Atlas F ζ hζ hF V)
    (AU : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (m : Fin AV.componentCount → Fin AU.componentCount)
    (δ : Fin AV.componentCount → KPCuspArithmetic.PGL2 F)
    (ε : Fin AV.componentCount → rootsOfUnity 3 F)
    (u : Fin AV.componentCount → U.toOpenSubgroup)
    (hc : ∀ i, AU.representative (m i) = KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ (δ i) *
      KPCuspGenuineMonodromy.central F ζ hζ (ε i) * AV.representative i * u i)
    (k : Fin AU.componentCount) :
    P.forget V U h ⁻¹' Set.range
      (KPFiniteCuspAtlas.componentMap F ζ hζ U (AU.representative k)) =
      ⋃ i : {i : Fin AV.componentCount // m i = k},
        Set.range (KPFiniteCuspAtlas.componentMap F ζ hζ V (AV.representative i.val)) := by
  ext x
  obtain ⟨⟨i,z⟩,rfl⟩ := AV.components.surjective x
  rw [AV.components_formula]
  constructor
  · rintro ⟨y,hy⟩
    have he := congrArg (component_label AU) hy
    rw [actual_shifted_component_commutes P V U h (δ i) (ε i) (u i) (hc i) z,
      component_label_formula, component_label_formula] at he
    exact Set.mem_iUnion.mpr ⟨⟨i,he.symm⟩, ⟨z,rfl⟩⟩
  · intro hx
    obtain ⟨⟨j,hj⟩,w,hw⟩ := Set.mem_iUnion.mp hx
    have he := congrArg (component_label AV) hw
    rw [component_label_formula, component_label_formula] at he
    change j = i at he
    subst j
    change P.forget V U h (KPFiniteCuspAtlas.componentMap F ζ hζ V (AV.representative i) z) ∈
      Set.range (KPFiniteCuspAtlas.componentMap F ζ hζ U (AU.representative k))
    rw [actual_shifted_component_commutes P V U h (δ i) (ε i) (u i) (hc i) z]
    rw [← hj]
    exact Set.mem_range_self _

private theorem matched_component_restriction_sum
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0} {V U : Level F ζ hζ}
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : SphericalTransport F ζ hζ)
    (h : V.toOpenSubgroup.toSubgroup ≤ U.toOpenSubgroup.toSubgroup)
    (AV : KPFiniteCuspAtlas.Atlas F ζ hζ hF V)
    (AU : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (m : Fin AV.componentCount → Fin AU.componentCount)
    (δ : Fin AV.componentCount → KPCuspArithmetic.PGL2 F)
    (ε : Fin AV.componentCount → rootsOfUnity 3 F)
    (u : Fin AV.componentCount → U.toOpenSubgroup)
    (hc : ∀ i, AU.representative (m i) = KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ (δ i) *
      KPCuspGenuineMonodromy.central F ζ hζ (ε i) * AV.representative i * u i)
    (k : Fin AU.componentCount) :
    (∑ i : {i : Fin AV.componentCount // m i = k},
      Measure.map (P.forget V U h) ((sphericalMeasure F ζ hζ R P V).restrict
        (Set.range (KPFiniteCuspAtlas.componentMap F ζ hζ V (AV.representative i.val))))) =
    (sphericalMeasure F ζ hζ R P U).restrict
      (Set.range (KPFiniteCuspAtlas.componentMap F ζ hζ U (AU.representative k))) := by
  have hf := (P.forget_continuous V U h).measurable
  rw [← spherical_measure_forget R P V U h,
    Measure.restrict_map hf (ComponentFiber.component_range_clopen AU k).isOpen.measurableSet,
    matched_component_preimage P h AV AU m δ ε u hc k]
  have hd : Pairwise (fun i j : {i : Fin AV.componentCount // m i = k} => Disjoint
      (Set.range (KPFiniteCuspAtlas.componentMap F ζ hζ V (AV.representative i.val)))
      (Set.range (KPFiniteCuspAtlas.componentMap F ζ hζ V (AV.representative j.val)))) := by
    intro i j hij
    exact component_range_disjoint AV (by intro he; exact hij (Subtype.ext he))
  rw [Measure.restrict_iUnion hd
    (fun i => (ComponentFiber.component_range_clopen AV i.val).isOpen.measurableSet),
    Measure.sum_fintype, Measure.map_finset_sum' hf.aemeasurable]

private theorem actual_component_measure_balance
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0} {V U : Level F ζ hζ}
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : SphericalTransport F ζ hζ)
    (h : V.toOpenSubgroup.toSubgroup ≤ U.toOpenSubgroup.toSubgroup)
    (AV : KPFiniteCuspAtlas.Atlas F ζ hζ hF V)
    (AU : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (DV : GeometricDisintegration AV R P) (DU : GeometricDisintegration AU R P) :
    ∃ (m : Fin AV.componentCount → Fin AU.componentCount)
      (δ : Fin AV.componentCount → KPCuspArithmetic.PGL2 F)
      (ε : Fin AV.componentCount → rootsOfUnity 3 F)
      (u : Fin AV.componentCount → U.toOpenSubgroup),
      (∀ i, AU.representative (m i) = KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ (δ i) *
        KPCuspGenuineMonodromy.central F ζ hζ (ε i) * AV.representative i * u i) ∧
      ∀ k : Fin AU.componentCount,
        (∑ i : {i : Fin AV.componentCount // m i = k}, DV.componentWeight i.val *
          (((KPCuspGenuineMonodromy.Component F ζ hζ V (AV.representative i.val)).map
            (MulAut.conj (δ i.val)).toMonoidHom).relIndex
            (KPCuspGenuineMonodromy.Component F ζ hζ U (AU.representative k)) : ℝ≥0∞)) •
          Measure.map (KPFiniteCuspAtlas.componentMap F ζ hζ U (AU.representative k))
            (KPFiniteCuspAtlas.quotientVolume F
              (KPCuspGenuineMonodromy.Component F ζ hζ U (AU.representative k))
              (AU.cuspAtlas k).fundamentalDomain) =
        DU.componentWeight k •
          Measure.map (KPFiniteCuspAtlas.componentMap F ζ hζ U (AU.representative k))
            (KPFiniteCuspAtlas.quotientVolume F
              (KPCuspGenuineMonodromy.Component F ζ hζ U (AU.representative k))
              (AU.cuspAtlas k).fundamentalDomain) := by
  choose m δ ε u hc using fun i => AllLevelGeometry.actual_component_matching AU (AV.representative i)
  refine ⟨m,δ,ε,u,hc,?_⟩
  intro k
  rw [Finset.sum_smul]
  have hs := matched_component_restriction_sum R P h AV AU m δ ε u hc k
  rw [DU.component_measure k] at hs
  rw [← hs]
  apply Finset.sum_congr rfl
  intro i _
  rcases i with ⟨i,hi⟩
  change m i = k at hi
  subst k
  exact (actual_weighted_component_pushforward R P h AV AU DV i (m i)
    (δ i) (ε i) (u i) (hc i)).symm

private theorem radial_tail_mass (d : ℕ) (hd : 0 < d) (T : ℝ) :
    0 < (KPCuspCharts.radialMeasure d) (Set.Ioi T) ∧
      (KPCuspCharts.radialMeasure d) (Set.Ioi T) < ⊤ := by
  have hm : Measurable (fun t : ℝ => ENNReal.ofReal (Real.exp (-2 * (d : ℝ) * t))) :=
    (Real.continuous_exp.comp ((continuous_const.mul continuous_const).mul continuous_id)).measurable.ennreal_ofReal
  rw [KPCuspCharts.radialMeasure, withDensity_apply _ measurableSet_Ioi]
  constructor
  · rw [setLIntegral_pos_iff hm]
    have hs : Function.support (fun t : ℝ => ENNReal.ofReal (Real.exp (-2 * (d : ℝ) * t))) = Set.univ := by
      ext t
      simp only [Function.mem_support, Set.mem_univ, iff_true]
      exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    rw [hs, Set.univ_inter]
    exact isOpen_Ioi.measure_pos volume (Set.nonempty_Ioi)
  · exact (integrableOn_exp_mul_Ioi (show (-2 * (d : ℝ)) < 0 by
      have : (0 : ℝ) < d := Nat.cast_pos.mpr hd
      linarith) T).lintegral_lt_top

private theorem component_positive_finite_test
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0} {U : Level F ζ hζ}
    (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U) (i : Fin A.componentCount) :
    ∃ E : Set (Spherical F ζ hζ U),
      0 < (Measure.map (KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative i))
        (KPFiniteCuspAtlas.quotientVolume F (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative i))
          (A.cuspAtlas i).fundamentalDomain)) E ∧
      (Measure.map (KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative i))
        (KPFiniteCuspAtlas.quotientVolume F (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative i))
          (A.cuspAtlas i).fundamentalDomain)) E < ⊤ := by
  let a : Fin (A.cuspAtlas i).cuspCount := ⟨0,(A.cuspAtlas i).positive_cuspCount⟩
  let j : CuspIndex A := ⟨i,a⟩
  let G := Geometry A j
  let Γ := KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative i)
  let ν := KPFiniteCuspAtlas.quotientVolume F Γ (A.cuspAtlas i).fundamentalDomain
  let S := KPFiniteCuspAtlas.endSet F Γ ((A.cuspAtlas i).representative a) A.threshold
  let ρ := Measure.comap (Subtype.val : Set.Ioi A.threshold → ℝ)
    (KPCuspCharts.radialMeasure (KPCuspLogShape.dimension F))
  have hr : ρ Set.univ = (KPCuspCharts.radialMeasure (KPCuspLogShape.dimension F)) (Set.Ioi A.threshold) := by
    rw [show ρ = Measure.comap (Subtype.val : Set.Ioi A.threshold → ℝ)
      (KPCuspCharts.radialMeasure (KPCuspLogShape.dimension F)) from rfl,
      (MeasurableEmbedding.subtype_coe measurableSet_Ioi).comap_apply, Set.image_univ,
      Subtype.range_coe]
  obtain ⟨hrp,hrf⟩ := radial_tail_mass (KPCuspLogShape.dimension F) G.positive_dimension A.threshold
  have hmass : ν S = G.sectionMeasure Set.univ * ρ Set.univ := by
    have he := RadialIntegrationSteps.end_section_lintegral A j A.threshold le_rfl
      (fun _ => (1 : ℝ≥0∞)) measurable_const
    simpa only [setLIntegral_one, lintegral_one, lintegral_const,
      Measure.restrict_apply_univ, mul_comm] using he
  have hs : MeasurableSet S := by
    apply IsOpen.measurableSet
    change IsOpen (KPFiniteCuspAtlas.endSet F Γ ((A.cuspAtlas i).representative a) A.threshold)
    rw [← A.common_threshold i]
    exact (A.cuspAtlas i).open_ends a
  let c := KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative i)
  have hec : c = A.components ∘ Sigma.mk i := by
    funext x
    exact (A.components_formula i x).symm
  have hci : Function.Injective c := by
    rw [hec]
    exact A.components.injective.comp (by intro x y he; simpa using he)
  have hE : MeasurableSet (c '' S) := by
    have hS : IsOpen S := by
      change IsOpen (KPFiniteCuspAtlas.endSet F Γ ((A.cuspAtlas i).representative a) A.threshold)
      rw [← A.common_threshold i]
      exact (A.cuspAtlas i).open_ends a
    rw [hec, Set.image_comp]
    exact (A.components.isOpenMap _ (isOpenMap_sigmaMk _ hS)).measurableSet
  refine ⟨c '' S, ?_⟩
  have hv : (Measure.map c ν) (c '' S) = ν S := by
    rw [Measure.map_apply (component_map_measurable U _) hE, Set.preimage_image_eq _ hci]
  change 0 < (Measure.map c ν) (c '' S) ∧ (Measure.map c ν) (c '' S) < ⊤
  rw [hv, hmass, hr]
  exact ⟨ENNReal.mul_pos G.positive_sectionMeasure hrp.ne',
    ENNReal.mul_lt_top G.finite_sectionMeasure.measure_univ_lt_top hrf⟩

private theorem actual_component_weight_balance
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0} {V U : Level F ζ hζ}
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : SphericalTransport F ζ hζ)
    (h : V.toOpenSubgroup.toSubgroup ≤ U.toOpenSubgroup.toSubgroup)
    (AV : KPFiniteCuspAtlas.Atlas F ζ hζ hF V)
    (AU : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (DV : GeometricDisintegration AV R P) (DU : GeometricDisintegration AU R P) :
    ∃ (m : Fin AV.componentCount → Fin AU.componentCount)
      (δ : Fin AV.componentCount → KPCuspArithmetic.PGL2 F)
      (ε : Fin AV.componentCount → rootsOfUnity 3 F)
      (u : Fin AV.componentCount → U.toOpenSubgroup),
      (∀ i, AU.representative (m i) = KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ (δ i) *
        KPCuspGenuineMonodromy.central F ζ hζ (ε i) * AV.representative i * u i) ∧
      ∀ k : Fin AU.componentCount,
        (∑ i : {i : Fin AV.componentCount // m i = k}, DV.componentWeight i.val *
          (((KPCuspGenuineMonodromy.Component F ζ hζ V (AV.representative i.val)).map
            (MulAut.conj (δ i.val)).toMonoidHom).relIndex
            (KPCuspGenuineMonodromy.Component F ζ hζ U (AU.representative k)) : ℝ≥0∞)) =
        DU.componentWeight k := by
  obtain ⟨m,δ,ε,u,hc,hbalance⟩ := actual_component_measure_balance R P h AV AU DV DU
  refine ⟨m,δ,ε,u,hc,?_⟩
  intro k
  obtain ⟨E,hp,hf⟩ := component_positive_finite_test AU k
  exact ComponentNormalization.smul_weight_unique _ E hp.ne' hf.ne (hbalance k)

end ShiftedIndexPort

namespace ActualCuspLabelPort
open MulAction
open scoped ENNReal

 def labelToOrbit {G X : Type*} [Group G] [MulAction G X]
    {Γ Δ : Subgroup G} {n : ℕ} (c : Fin n → X) (q : X) :
    {a : Fin n // c a ∈ orbit Δ q} →
      Quotient (orbitRel (Γ.subgroupOf Δ) (orbit Δ q)) :=
  fun a => Quotient.mk'' ⟨c a.val,a.property⟩

 theorem labelToOrbit_bijective {G X : Type*} [Group G] [MulAction G X]
    {Γ Δ : Subgroup G} (h : Γ ≤ Δ) {n : ℕ} (c : Fin n → X)
    (hex : ∀ x : X, ∃ (a : Fin n) (g : Γ), g • c a = x)
    (hin : ∀ a b : Fin n, a ≠ b → ∀ g : Γ, g • c a ≠ c b) (q : X) :
    Function.Bijective (labelToOrbit (Γ := Γ) (Δ := Δ) c q) := by
  constructor
  · intro a b hab
    have hr := Quotient.exact hab
    obtain ⟨g,hg⟩ := mem_orbit_iff.mp (orbitRel_apply.mp hr)
    have he : (⟨g.val.val,g.property⟩ : Γ) • c b.val = c a.val :=
      congrArg Subtype.val hg
    apply Subtype.ext
    by_contra hn
    exact hin b.val a.val (Ne.symm hn) ⟨g.val.val,g.property⟩ he
  · intro x
    induction x using Quotient.inductionOn with
    | h x =>
      obtain ⟨a,g,hg⟩ := hex x.val
      have ha : c a ∈ orbit Δ q := by
        have he : c a = (⟨g.val,h g.property⟩ : Δ)⁻¹ • x.val := by
          rw [← hg]
          exact (inv_smul_smul (⟨g.val,h g.property⟩ : Δ) (c a)).symm
        rw [he]
        obtain ⟨v,hv⟩ := mem_orbit_iff.mp x.property
        exact mem_orbit_iff.mpr ⟨(⟨g.val,h g.property⟩ : Δ)⁻¹ * v,
          by rw [mul_smul,hv]⟩
      refine ⟨⟨a,ha⟩, ?_⟩
      apply Quotient.sound
      apply orbitRel_apply.mpr
      apply mem_orbit_iff.mpr
      refine ⟨⟨⟨g.val,h g.property⟩⁻¹,Γ.inv_mem g.property⟩, ?_⟩
      apply Subtype.ext
      change g.val⁻¹ • x.val = c a
      rw [← hg]
      exact inv_smul_smul g.val (c a)

 def labelsEquivCosetOrbits {G X : Type*} [Group G] [MulAction G X]
    {Γ Δ : Subgroup G} (h : Γ ≤ Δ) {n : ℕ} (c : Fin n → X)
    (hex : ∀ x : X, ∃ (a : Fin n) (g : Γ), g • c a = x)
    (hin : ∀ a b : Fin n, a ≠ b → ∀ g : Γ, g • c a ≠ c b) (q : X) :
    {a : Fin n // c a ∈ orbit Δ q} ≃
      Quotient (orbitRel (stabilizer Δ q) (Δ ⧸ Γ.subgroupOf Δ)) :=
  (Equiv.ofBijective _ (labelToOrbit_bijective h c hex hin q)).trans
    (CuspIndexAccounting.cosetOrbitsEquivCuspOrbits (Γ.subgroupOf Δ) q).symm

private theorem degree_smul {G X : Type*} [Group G] [MulAction G X]
    {Γ Δ : Subgroup G} (h : Γ ≤ Δ) (g : Γ) (x : X) :
    (Γ ⊓ stabilizer G (g.val • x)).relIndex (Δ ⊓ stabilizer G (g.val • x)) =
      (Γ ⊓ stabilizer G x).relIndex (Δ ⊓ stabilizer G x) := by
  have hΓ : Γ.map (MulAut.conj g.val).toMonoidHom = Γ :=
    FiniteIndexContinuation.conj_member_eq Γ g.val g.property
  have hΔ : Δ.map (MulAut.conj g.val).toMonoidHom = Δ :=
    FiniteIndexContinuation.conj_member_eq Δ g.val (h g.property)
  have hΓs : Γ ⊓ stabilizer G (g.val • x) =
      (Γ ⊓ stabilizer G x).map (MulAut.conj g.val).toMonoidHom := by
    rw [Subgroup.map_inf _ _ _ (MulAut.conj g.val).injective, hΓ,
      stabilizer_smul_eq_stabilizer_map_conj]
  have hΔs : Δ ⊓ stabilizer G (g.val • x) =
      (Δ ⊓ stabilizer G x).map (MulAut.conj g.val).toMonoidHom := by
    rw [Subgroup.map_inf _ _ _ (MulAut.conj g.val).injective, hΔ,
      stabilizer_smul_eq_stabilizer_map_conj]
  rw [hΓs,hΔs,
    Subgroup.relIndex_map_map_of_injective _ _ (MulAut.conj g.val).injective]

private theorem coset_degree {G X : Type*} [Group G] [MulAction G X]
    {Γ Δ : Subgroup G} (h : Γ ≤ Δ) (q : X) (a : Δ) :
    (((Γ.subgroupOf Δ).map (MulAut.conj a).toMonoidHom).subgroupOf
      (stabilizer Δ q)).index =
    (Γ ⊓ stabilizer G (a.val⁻¹ • q)).relIndex
      (Δ ⊓ stabilizer G (a.val⁻¹ • q)) := by
  have hi := CuspIndexAccounting.cusp_index_transport h q a (1 : G)
  have hd : (Δ ⊓ stabilizer G (a.val⁻¹ • q)).map
      (MulAut.conj a.val).toMonoidHom = Δ ⊓ stabilizer G q := by
    rw [Subgroup.map_inf _ _ _ (MulAut.conj a.val).injective,
      FiniteIndexContinuation.conj_member_eq Δ a.val a.property]
    congr 1
    rw [stabilizer_smul_eq_stabilizer_map_conj, Subgroup.map_map]
    have he : (MulAut.conj a.val).toMonoidHom.comp
        (MulAut.conj a.val⁻¹).toMonoidHom = MonoidHom.id G := by
      ext x; simp [MulAut.conj_apply, mul_assoc]
    rw [he, Subgroup.map_id]
  have hid : (MulAut.conj (1 : G)).toMonoidHom = MonoidHom.id G := by
    ext x; simp
  simp only [inv_one, one_mul, hid, Subgroup.map_id] at hi
  rw [← hd, Subgroup.relIndex_map_map_of_injective _ _
    (MulAut.conj a.val).injective] at hi
  exact hi

private theorem coset_orbit_formula {G X : Type*} [Group G] [MulAction G X]
    {Γ Δ : Subgroup G} (q : X)
    (ω : Quotient (orbitRel (stabilizer Δ q) (Δ ⧸ Γ.subgroupOf Δ))) :
    CuspIndexAccounting.cosetOrbitsEquivCuspOrbits (Γ.subgroupOf Δ) q ω =
      Quotient.mk'' (CuspIndexAccounting.cuspOrbitPoint q ω.out.out) := by
  conv_lhs => rw [← Quotient.out_eq ω]
  change CuspIndexAccounting.cosetToCuspOrbit (Γ.subgroupOf Δ) q ω.out = _
  conv_lhs => rw [← Quotient.out_eq ω.out]
  rfl

private theorem labels_degree {G X : Type*} [Group G] [MulAction G X]
    {Γ Δ : Subgroup G} (h : Γ ≤ Δ) {n : ℕ} (c : Fin n → X)
    (hex : ∀ x : X, ∃ (a : Fin n) (g : Γ), g • c a = x)
    (hin : ∀ a b : Fin n, a ≠ b → ∀ g : Γ, g • c a ≠ c b) (q : X)
    (a : {a : Fin n // c a ∈ orbit Δ q}) :
    let ω := labelsEquivCosetOrbits h c hex hin q a
    (Γ ⊓ stabilizer G (c a.val)).relIndex (Δ ⊓ stabilizer G (c a.val)) =
      (((Γ.subgroupOf Δ).map (MulAut.conj ω.out.out).toMonoidHom).subgroupOf
        (stabilizer Δ q)).index := by
  let ω := labelsEquivCosetOrbits h c hex hin q a
  have he : CuspIndexAccounting.cosetOrbitsEquivCuspOrbits (Γ.subgroupOf Δ) q ω =
      labelToOrbit (Γ := Γ) (Δ := Δ) c q a := by
    exact (CuspIndexAccounting.cosetOrbitsEquivCuspOrbits (Γ.subgroupOf Δ) q).apply_symm_apply _
  rw [coset_orbit_formula] at he
  obtain ⟨g,hg⟩ := mem_orbit_iff.mp (orbitRel_apply.mp (Quotient.exact he))
  have hp : g.val.val • c a.val = ω.out.out.val⁻¹ • q := congrArg Subtype.val hg
  change _ = (((Γ.subgroupOf Δ).map (MulAut.conj ω.out.out).toMonoidHom).subgroupOf
    (stabilizer Δ q)).index
  rw [coset_degree h q ω.out.out, ← hp]
  exact (degree_smul h ⟨g.val.val,g.property⟩ (c a.val)).symm

private theorem sum_labels_degree {G X : Type*} [Group G] [MulAction G X]
    {Γ Δ : Subgroup G} (h : Γ ≤ Δ) [(Γ.subgroupOf Δ).FiniteIndex]
    {n : ℕ} (c : Fin n → X)
    (hex : ∀ x : X, ∃ (a : Fin n) (g : Γ), g • c a = x)
    (hin : ∀ a b : Fin n, a ≠ b → ∀ g : Γ, g • c a ≠ c b) (q : X) :
    (∑ a : {a : Fin n // c a ∈ orbit Δ q},
      (Γ ⊓ stabilizer G (c a.val)).relIndex (Δ ⊓ stabilizer G (c a.val))) =
        Γ.relIndex Δ := by
  letI : Fintype (Quotient (orbitRel (stabilizer Δ q) (Δ ⧸ Γ.subgroupOf Δ))) :=
    Fintype.ofFinite _
  calc
    _ = ∑ ω : Quotient (orbitRel (stabilizer Δ q) (Δ ⧸ Γ.subgroupOf Δ)),
        (((Γ.subgroupOf Δ).map (MulAut.conj ω.out.out).toMonoidHom).subgroupOf
          (stabilizer Δ q)).index :=
      Fintype.sum_equiv (labelsEquivCosetOrbits h c hex hin q) _ _
        (labels_degree h c hex hin q)
    _ = Γ.relIndex Δ := CuspIndexAccounting.sum_coset_stabilizer_indices
      Δ (Γ.subgroupOf Δ) (stabilizer Δ q)

private theorem shifted_exhaustive {G X : Type*} [Group G] [MulAction G X]
    (Γ : Subgroup G) {n : ℕ} (c : Fin n → X)
    (hex : ∀ x : X, ∃ (a : Fin n) (g : Γ), g • c a = x) (δ : G) :
    ∀ x : X, ∃ (a : Fin n) (g : Γ.map (MulAut.conj δ).toMonoidHom),
      g • (δ • c a) = x := by
  intro x
  obtain ⟨a,g,hg⟩ := hex (δ⁻¹ • x)
  refine ⟨a,⟨δ * g.val * δ⁻¹,⟨g.val,g.property,rfl⟩⟩,?_⟩
  change (δ * g.val * δ⁻¹) • (δ • c a) = x
  rw [mul_smul,mul_smul,inv_smul_smul]
  change δ • (g • c a) = x
  rw [hg,smul_inv_smul]

private theorem shifted_inequivalent {G X : Type*} [Group G] [MulAction G X]
    (Γ : Subgroup G) {n : ℕ} (c : Fin n → X)
    (hin : ∀ a b : Fin n, a ≠ b → ∀ g : Γ, g • c a ≠ c b) (δ : G) :
    ∀ a b : Fin n, a ≠ b → ∀ g : Γ.map (MulAut.conj δ).toMonoidHom,
      g • (δ • c a) ≠ δ • c b := by
  intro a b hab g he
  obtain ⟨v,hv,hg⟩ := g.property
  have hx : (δ * v * δ⁻¹) • (δ • c a) = δ • c b := by
    change g.val • (δ • c a) = δ • c b at he
    change δ * v * δ⁻¹ = g.val at hg
    rwa [hg]
  rw [mul_smul,mul_smul,inv_smul_smul] at hx
  exact hin a b hab ⟨v,hv⟩ (MulAction.injective δ hx)

private theorem actual_shifted_cusp_index_sum
    {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0} {V U : Level F ζ hζ}
    (h : V.toOpenSubgroup.toSubgroup ≤ U.toOpenSubgroup.toSubgroup)
    (AV : KPFiniteCuspAtlas.Atlas F ζ hζ hF V)
    (AU : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (i : Fin AV.componentCount) (k : Fin AU.componentCount)
    (δ : KPCuspArithmetic.PGL2 F) (ε : rootsOfUnity 3 F) (u : U.toOpenSubgroup)
    (hc : AU.representative k = KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ δ *
      KPCuspGenuineMonodromy.central F ζ hζ ε * AV.representative i * u)
    (q : KPCuspArithmetic.Cusp F) :
    let Γ := (KPCuspGenuineMonodromy.Component F ζ hζ V (AV.representative i)).map
      (MulAut.conj δ).toMonoidHom
    let Δ := KPCuspGenuineMonodromy.Component F ζ hζ U (AU.representative k)
    (∑ a : {a : Fin (AV.cuspAtlas i).cuspCount // δ • (AV.cuspAtlas i).cusp a ∈ orbit Δ q},
      (Γ ⊓ stabilizer (KPCuspArithmetic.PGL2 F) (δ • (AV.cuspAtlas i).cusp a.val)).relIndex
        (Δ ⊓ stabilizer (KPCuspArithmetic.PGL2 F) (δ • (AV.cuspAtlas i).cusp a.val))) =
          Γ.relIndex Δ := by
  let Γ₀ := KPCuspGenuineMonodromy.Component F ζ hζ V (AV.representative i)
  let Γ := Γ₀.map (MulAut.conj δ).toMonoidHom
  let Δ := KPCuspGenuineMonodromy.Component F ζ hζ U (AU.representative k)
  letI : (Γ.subgroupOf Δ).FiniteIndex := Subgroup.isFiniteRelIndex_iff_finiteIndex.mp
    (FiniteIndexContinuation.component_conjugate_finite_relindex V U δ ε u hc)
  exact sum_labels_degree (AllLevelGeometry.actual_component_conjugate h δ ε u hc)
    (fun a => δ • (AV.cuspAtlas i).cusp a)
    (shifted_exhaustive Γ₀ (AV.cuspAtlas i).cusp (AV.cuspAtlas i).exhaustive δ)
    (shifted_inequivalent Γ₀ (AV.cuspAtlas i).cusp (AV.cuspAtlas i).inequivalent δ) q

 theorem actual_transition_degree
    {F : Type} [Field F] (Γ₀ Δ : Subgroup (KPCuspArithmetic.PGL2 F))
    (f q : KPCuspArithmetic.Cusp F) (δ σ τ : KPCuspArithmetic.PGL2 F)
    (η : Δ) (hq : η.val • q = δ • f) :
    ((KPCuspArithmetic.conjugatedStabilizer F Γ₀ f σ).map
      (MulAut.conj (τ⁻¹ * (η.val⁻¹ * δ) * σ)).toMonoidHom).relIndex
        (KPCuspArithmetic.conjugatedStabilizer F Δ q τ) =
    ((Γ₀.map (MulAut.conj δ).toMonoidHom) ⊓ stabilizer (KPCuspArithmetic.PGL2 F) (δ • f)).relIndex
      (Δ ⊓ stabilizer (KPCuspArithmetic.PGL2 F) (δ • f)) := by
  let Γ := Γ₀.map (MulAut.conj δ).toMonoidHom
  have hs : ((KPCuspArithmetic.conjugatedStabilizer F Γ₀ f σ).map
      (MulAut.conj (τ⁻¹ * (η.val⁻¹ * δ) * σ)).toMonoidHom) =
      ((Γ ⊓ stabilizer (KPCuspArithmetic.PGL2 F) (δ • f)).map
        (MulAut.conj η.val⁻¹).toMonoidHom).map (MulAut.conj τ⁻¹).toMonoidHom := by
    unfold KPCuspArithmetic.conjugatedStabilizer
    have he : Γ ⊓ stabilizer (KPCuspArithmetic.PGL2 F) (δ • f) =
        (Γ₀ ⊓ stabilizer (KPCuspArithmetic.PGL2 F) f).map (MulAut.conj δ).toMonoidHom := by
      rw [Subgroup.map_inf _ _ _ (MulAut.conj δ).injective,
        stabilizer_smul_eq_stabilizer_map_conj]
    rw [he,Subgroup.map_map,Subgroup.map_map,Subgroup.map_map]
    congr 1
    ext x
    simp only [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MulAut.conj_apply]
    group
  have ht : KPCuspArithmetic.conjugatedStabilizer F Δ q τ =
      ((Δ ⊓ stabilizer (KPCuspArithmetic.PGL2 F) (δ • f)).map
        (MulAut.conj η.val⁻¹).toMonoidHom).map (MulAut.conj τ⁻¹).toMonoidHom := by
    unfold KPCuspArithmetic.conjugatedStabilizer
    congr 1
    rw [Subgroup.map_inf _ _ _ (MulAut.conj η.val⁻¹).injective,
      FiniteIndexContinuation.conj_member_eq Δ η.val⁻¹ (Δ.inv_mem η.property)]
    rw [← stabilizer_smul_eq_stabilizer_map_conj,← hq,inv_smul_smul]
  rw [hs,ht,Subgroup.relIndex_map_map_of_injective _ _ (MulAut.conj τ⁻¹).injective,
    Subgroup.relIndex_map_map_of_injective _ _ (MulAut.conj η.val⁻¹).injective]

 def cuspCorrection {G X : Type*} [Group G] [MulAction G X]
    (Δ : Subgroup G) (q x : X) (hx : x ∈ orbit Δ q) : Δ :=
  (mem_orbit_iff.mp hx).choose

 theorem cuspCorrection_formula {G X : Type*} [Group G] [MulAction G X]
    (Δ : Subgroup G) (q x : X) (hx : x ∈ orbit Δ q) :
    (cuspCorrection Δ q x hx).val • q = x :=
  (mem_orbit_iff.mp hx).choose_spec

private theorem actual_pinned_cusp_index_sum
    {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0} {V U : Level F ζ hζ}
    (h : V.toOpenSubgroup.toSubgroup ≤ U.toOpenSubgroup.toSubgroup)
    (AV : KPFiniteCuspAtlas.Atlas F ζ hζ hF V)
    (AU : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (i : Fin AV.componentCount) (k : Fin AU.componentCount)
    (δ : KPCuspArithmetic.PGL2 F) (ε : rootsOfUnity 3 F) (u : U.toOpenSubgroup)
    (hc : AU.representative k = KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ δ *
      KPCuspGenuineMonodromy.central F ζ hζ ε * AV.representative i * u)
    (a : Fin (AU.cuspAtlas k).cuspCount) :
    let Γ₀ := KPCuspGenuineMonodromy.Component F ζ hζ V (AV.representative i)
    let Δ := KPCuspGenuineMonodromy.Component F ζ hζ U (AU.representative k)
    let q := (AU.cuspAtlas k).cusp a
    let τ := (AU.cuspAtlas k).representative a
    (∑ b : {b : Fin (AV.cuspAtlas i).cuspCount // δ • (AV.cuspAtlas i).cusp b ∈ orbit Δ q},
      ((KPCuspArithmetic.conjugatedStabilizer F Γ₀
        ((AV.cuspAtlas i).cusp b.val) ((AV.cuspAtlas i).representative b.val)).map
          (MulAut.conj (τ⁻¹ * ((cuspCorrection Δ q
            (δ • (AV.cuspAtlas i).cusp b.val) b.property).val⁻¹ * δ) *
              (AV.cuspAtlas i).representative b.val)).toMonoidHom).relIndex
        (KPCuspArithmetic.conjugatedStabilizer F Δ q τ)) =
      (Γ₀.map (MulAut.conj δ).toMonoidHom).relIndex Δ := by
  let Γ₀ := KPCuspGenuineMonodromy.Component F ζ hζ V (AV.representative i)
  let Δ := KPCuspGenuineMonodromy.Component F ζ hζ U (AU.representative k)
  let q := (AU.cuspAtlas k).cusp a
  let τ := (AU.cuspAtlas k).representative a
  calc
    _ = ∑ b : {b : Fin (AV.cuspAtlas i).cuspCount // δ • (AV.cuspAtlas i).cusp b ∈ orbit Δ q},
        ((Γ₀.map (MulAut.conj δ).toMonoidHom) ⊓ stabilizer (KPCuspArithmetic.PGL2 F)
          (δ • (AV.cuspAtlas i).cusp b.val)).relIndex
            (Δ ⊓ stabilizer (KPCuspArithmetic.PGL2 F) (δ • (AV.cuspAtlas i).cusp b.val)) := by
      apply Finset.sum_congr rfl
      intro b _
      exact actual_transition_degree Γ₀ Δ ((AV.cuspAtlas i).cusp b.val) q δ
        ((AV.cuspAtlas i).representative b.val) τ
        (cuspCorrection Δ q (δ • (AV.cuspAtlas i).cusp b.val) b.property)
        (cuspCorrection_formula Δ q (δ • (AV.cuspAtlas i).cusp b.val) b.property)
    _ = _ := actual_shifted_cusp_index_sum h AV AU i k δ ε u hc q

 theorem actual_weighted_pinned_cusp_degree_balance
    {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0} {V U : Level F ζ hζ}
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : SphericalTransport F ζ hζ)
    (h : V.toOpenSubgroup.toSubgroup ≤ U.toOpenSubgroup.toSubgroup)
    (AV : KPFiniteCuspAtlas.Atlas F ζ hζ hF V)
    (AU : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (DV : GeometricDisintegration AV R P) (DU : GeometricDisintegration AU R P) :
    ∃ (m : Fin AV.componentCount → Fin AU.componentCount)
      (δ : Fin AV.componentCount → KPCuspArithmetic.PGL2 F)
      (ε : Fin AV.componentCount → rootsOfUnity 3 F)
      (u : Fin AV.componentCount → U.toOpenSubgroup),
      (∀ i, AU.representative (m i) = KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ (δ i) *
        KPCuspGenuineMonodromy.central F ζ hζ (ε i) * AV.representative i * u i) ∧
      ∀ (k : Fin AU.componentCount) (a : Fin (AU.cuspAtlas k).cuspCount),
        let Δ := KPCuspGenuineMonodromy.Component F ζ hζ U (AU.representative k)
        let q := (AU.cuspAtlas k).cusp a
        let τ := (AU.cuspAtlas k).representative a
        (∑ i : {i : Fin AV.componentCount // m i = k},
          ∑ b : {b : Fin (AV.cuspAtlas i.val).cuspCount //
                δ i.val • (AV.cuspAtlas i.val).cusp b ∈ orbit Δ q},
            DV.componentWeight i.val *
            (((KPCuspArithmetic.conjugatedStabilizer F
              (KPCuspGenuineMonodromy.Component F ζ hζ V (AV.representative i.val))
              ((AV.cuspAtlas i.val).cusp b.val) ((AV.cuspAtlas i.val).representative b.val)).map
                (MulAut.conj (τ⁻¹ * ((cuspCorrection Δ q
                  (δ i.val • (AV.cuspAtlas i.val).cusp b.val) b.property).val⁻¹ * δ i.val) *
                    (AV.cuspAtlas i.val).representative b.val)).toMonoidHom).relIndex
              (KPCuspArithmetic.conjugatedStabilizer F Δ q τ) : ℝ≥0∞)) =
          DU.componentWeight k := by
  obtain ⟨m,δ,ε,u,hc,hbalance⟩ := ShiftedIndexPort.actual_component_weight_balance R P h AV AU DV DU
  refine ⟨m,δ,ε,u,hc,?_⟩
  intro k a
  calc
    _ = ∑ i : {i : Fin AV.componentCount // m i = k}, DV.componentWeight i.val *
        (((KPCuspGenuineMonodromy.Component F ζ hζ V (AV.representative i.val)).map
          (MulAut.conj (δ i.val)).toMonoidHom).relIndex
            (KPCuspGenuineMonodromy.Component F ζ hζ U (AU.representative k)) : ℝ≥0∞) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.mul_sum, ← Nat.cast_sum]
      congr 2
      exact actual_pinned_cusp_index_sum h AV AU i.val k (δ i.val) (ε i.val) (u i.val)
        (by simpa only [i.property] using hc i.val) a
    _ = _ := hbalance k

 def coarseLabel {G X : Type*} [Group G] [MulAction G X]
    (Δ : Subgroup G) {n : ℕ} (c : Fin n → X)
    (hex : ∀ x : X, ∃ (a : Fin n) (g : Δ), g • c a = x) (x : X) : Fin n :=
  (hex x).choose

 theorem coarseLabel_mem {G X : Type*} [Group G] [MulAction G X]
    (Δ : Subgroup G) {n : ℕ} (c : Fin n → X)
    (hex : ∀ x : X, ∃ (a : Fin n) (g : Δ), g • c a = x) (x : X) :
    x ∈ orbit Δ (c (coarseLabel Δ c hex x)) :=
  mem_orbit_iff.mpr (hex x).choose_spec

private theorem coarseLabel_eq_iff {G X : Type*} [Group G] [MulAction G X]
    (Δ : Subgroup G) {n : ℕ} (c : Fin n → X)
    (hex : ∀ x : X, ∃ (a : Fin n) (g : Δ), g • c a = x)
    (hin : ∀ a b : Fin n, a ≠ b → ∀ g : Δ, g • c a ≠ c b)
    (x : X) (a : Fin n) :
    coarseLabel Δ c hex x = a ↔ x ∈ orbit Δ (c a) := by
  constructor
  · intro he
    simpa only [he] using coarseLabel_mem Δ c hex x
  · intro hx
    obtain ⟨g,hg⟩ := mem_orbit_iff.mp (coarseLabel_mem Δ c hex x)
    obtain ⟨v,hv⟩ := mem_orbit_iff.mp hx
    by_contra hn
    have he : (v⁻¹ * g) • c (coarseLabel Δ c hex x) = c a := by
      rw [mul_smul,hg,← hv,inv_smul_smul]
    exact hin _ a hn (v⁻¹ * g) he

 def actualCuspLabel
    {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0} {V U : Level F ζ hζ}
    (AV : KPFiniteCuspAtlas.Atlas F ζ hζ hF V)
    (AU : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (m : Fin AV.componentCount → Fin AU.componentCount)
    (δ : Fin AV.componentCount → KPCuspArithmetic.PGL2 F) (j : CuspIndex AV) :
    CuspIndex AU :=
  ⟨m j.1,coarseLabel _ (AU.cuspAtlas (m j.1)).cusp (AU.cuspAtlas (m j.1)).exhaustive
    (δ j.1 • (AV.cuspAtlas j.1).cusp j.2)⟩

 theorem actualCuspLabel_preimage
    {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0} {V U : Level F ζ hζ}
    (AV : KPFiniteCuspAtlas.Atlas F ζ hζ hF V)
    (AU : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (m : Fin AV.componentCount → Fin AU.componentCount)
    (δ : Fin AV.componentCount → KPCuspArithmetic.PGL2 F)
    (i : Fin AV.componentCount) (a : Fin (AU.cuspAtlas (m i)).cuspCount)
    (b : Fin (AV.cuspAtlas i).cuspCount) :
    actualCuspLabel AV AU m δ ⟨i,b⟩ = ⟨m i,a⟩ ↔
      δ i • (AV.cuspAtlas i).cusp b ∈
        orbit (KPCuspGenuineMonodromy.Component F ζ hζ U (AU.representative (m i)))
          ((AU.cuspAtlas (m i)).cusp a) := by
  change Sigma.mk (m i) (coarseLabel _ (AU.cuspAtlas (m i)).cusp
    (AU.cuspAtlas (m i)).exhaustive (δ i • (AV.cuspAtlas i).cusp b)) =
      (⟨m i,a⟩ : CuspIndex AU) ↔ _
  rw [Sigma.mk.inj_iff]
  simp only [true_and,heq_eq_eq]
  exact coarseLabel_eq_iff _ _ (AU.cuspAtlas (m i)).exhaustive
    (AU.cuspAtlas (m i)).inequivalent _ a

 theorem actual_label_transition
    {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0} {V U : Level F ζ hζ}
    (h : V.toOpenSubgroup.toSubgroup ≤ U.toOpenSubgroup.toSubgroup)
    (AV : KPFiniteCuspAtlas.Atlas F ζ hζ hF V)
    (AU : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (m : Fin AV.componentCount → Fin AU.componentCount)
    (δ : Fin AV.componentCount → KPCuspArithmetic.PGL2 F)
    (ε : Fin AV.componentCount → rootsOfUnity 3 F)
    (u : Fin AV.componentCount → U.toOpenSubgroup)
    (hc : ∀ i, AU.representative (m i) = KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ (δ i) *
      KPCuspGenuineMonodromy.central F ζ hζ (ε i) * AV.representative i * u i)
    (j : CuspIndex AV) :
    let k := actualCuspLabel AV AU m δ j
    let Δ := KPCuspGenuineMonodromy.Component F ζ hζ U (AU.representative k.1)
    let q := (AU.cuspAtlas k.1).cusp k.2
    let η := cuspCorrection Δ q (δ j.1 • (AV.cuspAtlas j.1).cusp j.2)
      (coarseLabel_mem _ _ (AU.cuspAtlas (m j.1)).exhaustive _)
    let t := ((AU.cuspAtlas k.1).representative k.2)⁻¹ * (η.val⁻¹ * δ j.1) *
      (AV.cuspAtlas j.1).representative j.2
    let S := KPCuspArithmetic.conjugatedStabilizer F
      (KPCuspGenuineMonodromy.Component F ζ hζ V (AV.representative j.1))
      ((AV.cuspAtlas j.1).cusp j.2) ((AV.cuspAtlas j.1).representative j.2)
    let T := KPCuspArithmetic.conjugatedStabilizer F Δ q ((AU.cuspAtlas k.1).representative k.2)
    t • KPCuspArithmetic.infinity F = KPCuspArithmetic.infinity F ∧
      S.map (MulAut.conj t).toMonoidHom ≤ T ∧
      ((S.map (MulAut.conj t).toMonoidHom).subgroupOf T).FiniteIndex := by
  dsimp only
  let k := actualCuspLabel AV AU m δ j
  let Δ := KPCuspGenuineMonodromy.Component F ζ hζ U (AU.representative k.1)
  let q := (AU.cuspAtlas k.1).cusp k.2
  let η := cuspCorrection Δ q (δ j.1 • (AV.cuspAtlas j.1).cusp j.2)
    (coarseLabel_mem _ _ (AU.cuspAtlas (m j.1)).exhaustive _)
  have hq : η.val • q = δ j.1 • (AV.cuspAtlas j.1).cusp j.2 :=
    cuspCorrection_formula _ _ _ _
  have hq' : (η.val⁻¹ * δ j.1) • (AV.cuspAtlas j.1).cusp j.2 = q := by
    rw [mul_smul,← hq,inv_smul_smul]
  have hconj : (KPCuspGenuineMonodromy.Component F ζ hζ V (AV.representative j.1)).map
      (MulAut.conj (η.val⁻¹ * δ j.1)).toMonoidHom ≤ Δ := by
    rintro x ⟨v,hv,rfl⟩
    have hm := AllLevelGeometry.actual_component_conjugate h (δ j.1) (ε j.1) (u j.1)
      (hc j.1) ⟨v,hv,rfl⟩
    have hn := Δ.mul_mem (Δ.mul_mem (Δ.inv_mem η.property) hm) η.property
    convert hn using 1 <;> simp only [MulEquiv.coe_toMonoidHom,MulAut.conj_apply] <;> group
  refine ⟨?_,?_,?_⟩
  · rw [mul_smul,mul_smul,(AV.cuspAtlas j.1).representative_formula,hq']
    change ((AU.cuspAtlas k.1).representative k.2)⁻¹ • (AU.cuspAtlas k.1).cusp k.2 = _
    rw [← (AU.cuspAtlas k.1).representative_formula,inv_smul_smul]
  · exact AllLevelGeometry.conjugated_cusp_refinement _ _ _ hconj hq'
  · exact FiniteIndexContinuation.actual_cusp_match_index AV AU j k
      (δ j.1) η (ε j.1) (u j.1) (hc j.1) hq

end ActualCuspLabelPort

namespace AllLevelMeasureTransport
open MeasureTheory
open scoped ENNReal

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
  {hF : NumberField.InfinitePlace.nrRealPlaces F = 0} {U V : Level F ζ hζ}
  {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ} {P : SphericalTransport F ζ hζ}

 theorem section_lintegral
    (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U) (D : GeometricDisintegration A R P)
    (f : CrossSection A → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f x ∂weighted_section_measure A D.componentWeight) =
      ∫⁻ ω, ∫⁻ x, f x ∂D.unipotent ω ∂D.beta := by
  rw [← D.section_disintegration f hf]
  simp only [weighted_section_measure, lintegral_finsetSum_measure, lintegral_smul_measure,
    smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [lintegral_map hf (cross_section_inclusion_measurable A j)]

 theorem beta_eq_marginal
    (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U) (D : GeometricDisintegration A R P) :
    weighted_angular_measure A D.componentWeight = D.beta := by
  exact angular_marginal_of_disintegration A D.toFiberKernel D.componentWeight D.beta
    D.section_disintegration

end AllLevelMeasureTransport

end DedekindZetaZeroFree.KPMsFixedHaar

end

end
