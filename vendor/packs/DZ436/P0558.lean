-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0489
public import DZ436.P0534
public import DZ436.P0571
public import DZ436.P0541
public import DZ436.P0549
public import DZ436.P0505
public import DZ436.P0523
public import DZ436.P0526
public import DZ436.P0395
public import DZ436.P0535
public import DZ436.P0507
public import DZ436.P0551

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.CompactJets.LaplacianSmoothnessAndSupport
section







noncomputable section
open scoped Classical NumberField
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContActualCompactSectionL2Jets

open KPContSectorSmoothFramesSupport KPContSectorCoveredQuotientVocabulary
open KPContSectorFixedPushforwardSupport KPContSectorLineL2Isometry
open KPContActualSectorSmoothTestModules KPContActualSectorTestDifferentialDescent
open KPContCotangentActualOverlap KPContCotangentOverlapRationalBranches
open KPContCotangentActualGenuineTwistIsotropy
open KPContActualGlobalGreen

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}

private theorem contDiff_exp_height (i : Fin (d F)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : KPContCotangentActualOverlap.M F => (Real.exp (2 * p (i, 2)) : ℂ)) := by
  have hproj : ContDiff ℝ (⊤ : ℕ∞) (fun p : KPContCotangentActualOverlap.M F => p (i, 2)) := by
    convert (EuclideanSpace.proj (i, 2) : KPContCotangentActualOverlap.M F →L[ℝ] ℝ).contDiff (n := (⊤ : ℕ∞)) using 1
    ext p
    simp [PiLp.proj_apply]
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : KPContCotangentActualOverlap.M F => 2 * p (i, 2)) :=
    (contDiff_const (c := (2 : ℝ))).mul hproj
  have h : ContDiff ℝ (⊤ : ℕ∞) (fun p : KPContCotangentActualOverlap.M F => ((2 * p (i, 2) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp h2
  simpa only [Complex.ofReal_exp] using h.cexp

private theorem cd_congr (f g : KPContCotangentActualOverlap.M F → ℂ) (x : KPContCotangentActualOverlap.M F) (he : f =ᶠ[𝓝 x] g)
    (i : Fin (d F)) (k : Fin 3) :
    HyperbolicChart.coordinateDerivative (d F) i k f x =
      HyperbolicChart.coordinateDerivative (d F) i k g x := by
  simp only [HyperbolicChart.coordinateDerivative]
  rw [he.fderiv_eq]

private theorem cd_eventuallyEq (f g : KPContCotangentActualOverlap.M F → ℂ) (x : KPContCotangentActualOverlap.M F) (he : f =ᶠ[𝓝 x] g)
    (i : Fin (d F)) (k : Fin 3) :
    (fun y => HyperbolicChart.coordinateDerivative (d F) i k f y) =ᶠ[𝓝 x]
      (fun y => HyperbolicChart.coordinateDerivative (d F) i k g y) := by
  filter_upwards [he.eventuallyEq_nhds] with y hy using cd_congr f g y hy i k

private theorem laplacian_congr (f g : KPContCotangentActualOverlap.M F → ℂ) (x : KPContCotangentActualOverlap.M F) (he : f =ᶠ[𝓝 x] g) :
    HyperbolicChart.laplacian (d F) f x = HyperbolicChart.laplacian (d F) g x := by
  unfold HyperbolicChart.laplacian
  apply Finset.sum_congr rfl
  intro i _
  have h22 := cd_eventuallyEq f g x he i 2
  have h00 := cd_eventuallyEq f g x he i 0
  have h11 := cd_eventuallyEq f g x he i 1
  rw [cd_congr _ _ x h22 i 2, cd_congr f g x he i 2,
    cd_congr _ _ x h00 i 0, cd_congr _ _ x h11 i 1]

private theorem coordinateDerivative_zero (i : Fin (d F)) (k : Fin 3) :
    HyperbolicChart.coordinateDerivative (d F) i k (0 : KPContCotangentActualOverlap.M F → ℂ) = 0 := by
  funext p
  simp [HyperbolicChart.coordinateDerivative]

private theorem laplacian_zero :
    (fun x : KPContCotangentActualOverlap.M F => HyperbolicChart.laplacian (d F) (0 : KPContCotangentActualOverlap.M F → ℂ) x) = 0 := by
  funext x
  simp [HyperbolicChart.laplacian, coordinateDerivative_zero]

private theorem contDiffAt_coordinateDerivative (f : KPContCotangentActualOverlap.M F → ℂ) (x : KPContCotangentActualOverlap.M F)
    (hf : ContDiffAt ℝ (⊤ : ℕ∞) f x) (i : Fin (d F)) (k : Fin 3) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun p => HyperbolicChart.coordinateDerivative (d F) i k f p) x := by
  have h := (hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp))
  simpa only [HyperbolicChart.coordinateDerivative] using h.clm_apply contDiffAt_const

private theorem contDiffAt_laplacian (g : KPContCotangentActualOverlap.M F → ℂ) (x : KPContCotangentActualOverlap.M F)
    (hg : ContDiffAt ℝ (⊤ : ℕ∞) g x) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun y => HyperbolicChart.laplacian (d F) g y) x := by
  have key : ∀ i : Fin (d F), ContDiffAt ℝ (⊤ : ℕ∞) (fun p : KPContCotangentActualOverlap.M F =>
      -HyperbolicChart.coordinateDerivative (d F) i 2
          (HyperbolicChart.coordinateDerivative (d F) i 2 g) p +
        2 * HyperbolicChart.coordinateDerivative (d F) i 2 g p -
      (Real.exp (2 * p (i, 2)) : ℂ) *
        (HyperbolicChart.coordinateDerivative (d F) i 0
            (HyperbolicChart.coordinateDerivative (d F) i 0 g) p +
          HyperbolicChart.coordinateDerivative (d F) i 1
            (HyperbolicChart.coordinateDerivative (d F) i 1 g) p)) x := by
    intro i
    have h22 := contDiffAt_coordinateDerivative g x hg i 2
    have h00 := contDiffAt_coordinateDerivative g x hg i 0
    have h11 := contDiffAt_coordinateDerivative g x hg i 1
    have h2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : KPContCotangentActualOverlap.M F =>
        HyperbolicChart.coordinateDerivative (d F) i 2
          (HyperbolicChart.coordinateDerivative (d F) i 2 g) p) x :=
      contDiffAt_coordinateDerivative _ x h22 i 2
    have h0 : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : KPContCotangentActualOverlap.M F =>
        HyperbolicChart.coordinateDerivative (d F) i 0
          (HyperbolicChart.coordinateDerivative (d F) i 0 g) p) x :=
      contDiffAt_coordinateDerivative _ x h00 i 0
    have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : KPContCotangentActualOverlap.M F =>
        HyperbolicChart.coordinateDerivative (d F) i 1
          (HyperbolicChart.coordinateDerivative (d F) i 1 g) p) x :=
      contDiffAt_coordinateDerivative _ x h11 i 1
    have he : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : KPContCotangentActualOverlap.M F => (Real.exp (2 * p (i, 2)) : ℂ)) x :=
      (contDiff_exp_height i).contDiffAt
    have h22' : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : KPContCotangentActualOverlap.M F =>
        2 * HyperbolicChart.coordinateDerivative (d F) i 2 g p) x :=
      contDiffAt_const.mul h22
    exact (h2.neg.add h22').sub (he.mul (h0.add h1))
  simpa only [HyperbolicChart.laplacian] using ContDiffAt.sum (fun i _ => key i)

private theorem contDiffOn_laplacian (a : ActualChart (U := U) (H := H)) (g : KPContCotangentActualOverlap.M F → ℂ)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g (omega a)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun y => HyperbolicChart.laplacian (d F) g y) (omega a) := by
  intro x hx
  have hxa : ContDiffAt ℝ (⊤ : ℕ∞) g x :=
    hg.contDiffAt ((isOpen_omega_actual a).mem_nhds hx)
  exact (contDiffAt_laplacian g x hxa).contDiffWithinAt

private theorem smoothOnLift_laplacian (a : ActualChart (U := U) (H := H))
    (f : omega a → ℂ) (hf : SmoothOnLift a f) :
    SmoothOnLift a (fun x => HyperbolicChart.laplacian (d F) (liftExtension a f) x.val) := by
  obtain ⟨g, hg, hge⟩ := hf
  refine ⟨fun x => HyperbolicChart.laplacian (d F) g x, contDiffOn_laplacian a g hg, ?_⟩
  intro x
  exact (laplacian_congr (liftExtension a f) g x.val (by
    filter_upwards [(isOpen_omega_actual a).mem_nhds x.property] with y hy
    rw [liftExtension, dif_pos hy]
    exact (hge ⟨y, hy⟩).symm)).symm

end DedekindZetaZeroFree.KPContActualCompactSectionL2Jets

namespace DedekindZetaZeroFree.KPContActualCompactSectionL2Jets

open KPContSectorSmoothFramesSupport KPContSectorCoveredQuotientVocabulary
open KPContSectorFixedPushforwardSupport KPContSectorLineL2Isometry
open KPContActualSectorSmoothTestModules KPContActualSectorTestDifferentialDescent
open KPContCotangentActualOverlap KPContCotangentOverlapRationalBranches
open KPContCotangentActualGenuineTwistIsotropy

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}

private theorem coefficient_isotropyChart (a : ActualChart (U := U) (H := H))
    (s : Sections F ζ hζ U R P H) (x : KPContCotangentActualOverlap.M F) :
    (isotropyChart a).coefficient s x = (s a.component).val (labeledA (placeEquiv F ζ hζ) x) := by
  simp [isotropyChart, KPContCotangentActualOverlap.LiftedChart.coefficient,
    ChartKind.representative, chi_coe]

private theorem sectionFields_apply (a : ActualChart (U := U) (H := H))
    (s : Sections F ζ hζ U R P H) (x : omega a) :
    sectionFields s a x = (s a.component).val (labeledA (placeEquiv F ζ hζ) x.val) := by
  simp [sectionFields, coefficient_isotropyChart]

private theorem labeledA_labeledAInv (z : SymmetricSpace F) :
    labeledA (placeEquiv F ζ hζ) (labeledAInv (placeEquiv F ζ hζ) z) = z := by
  funext k
  simp only [labeledA, labeledAInv]
  rw [ContinuousLinearEquiv.apply_symm_apply]
  simp

private theorem contDiff_labeledAInv :
    ContDiff ℝ (⊤ : ℕ∞) (labeledAInv (placeEquiv F ζ hζ) : SymmetricSpace F → KPContCotangentActualOverlap.M F) := by
  have h : (labeledAInv (placeEquiv F ζ hζ) : SymmetricSpace F → KPContCotangentActualOverlap.M F) =
      fun z => (CotangentLogCoframe.A (d F)).symm (fun k => z ((placeEquiv F ζ hζ) k)) := rfl
  rw [h]
  refine (CotangentLogCoframe.A (d F)).symm.contDiff.comp ?_
  apply contDiff_pi.mpr
  intro k
  exact contDiff_apply ℝ (fun _ => KPArch.H3) ((placeEquiv F ζ hζ) k)

end DedekindZetaZeroFree.KPContActualCompactSectionL2Jets

namespace DedekindZetaZeroFree.KPContActualCompactSectionL2Jets

open KPContSectorSmoothFramesSupport KPContSectorCoveredQuotientVocabulary
open KPContSectorFixedPushforwardSupport KPContSectorLineL2Isometry
open KPContActualSectorSmoothTestModules KPContActualSectorTestDifferentialDescent
open KPContCotangentActualOverlap KPContCotangentOverlapRationalBranches
open KPContCotangentActualGenuineTwistIsotropy
open KPContActualGlobalGreen

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}

private theorem shrink_at (i : Fin (H.atlas U).componentCount) (p : SymmetricSpace F) :
    ∃ C : ActualChart (U := U) (H := H), C.component = i ∧ C.center = p ∧ p ∈ C.domain := by
  let O := Classical.choice (KPContSectorPhaseComponentCharts.orbifoldChart_exists F ζ hζ U R P H i p)
  letI : Finite (MulAction.stabilizer
      (KPContSectorPhaseComponentCharts.Component F ζ hζ U R P H i) p) :=
    KPContSectorPhaseComponentCharts.chart_stabilizer_finite F ζ hζ U R P H i p O
  letI := Fintype.ofFinite (MulAction.stabilizer
    (KPContSectorPhaseComponentCharts.Component F ζ hζ U R P H i) p)
  obtain ⟨W, hWo, hpW, hWsub, hWc⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x := p)) O.isOpen (Set.singleton_subset_iff.mpr O.center_mem)
  let V := ⋂ g : MulAction.stabilizer
      (KPContSectorPhaseComponentCharts.Component F ζ hζ U R P H i) p,
    (fun x : SymmetricSpace F => (g.val : KPCuspArithmetic.PGL2 F) • x) ⁻¹' W
  have hopen : IsOpen V := isOpen_iInter_of_finite fun g =>
    hWo.preimage (KPCuspSiegel.continuous_action F g.val.val)
  have hsub : V ⊆ W := by
    intro x hx
    simpa using Set.mem_iInter.mp hx (1 : MulAction.stabilizer
      (KPContSectorPhaseComponentCharts.Component F ζ hζ U R P H i) p)
  have hp : p ∈ V := by
    apply Set.mem_iInter.mpr; intro g
    change g.val • p ∈ W
    rw [MulAction.mem_stabilizer_iff.mp g.property]
    exact hpW (Set.mem_singleton p)
  refine ⟨⟨i, p, O, V, hopen, hWc.of_isClosed_subset isClosed_closure (closure_mono hsub),
    (closure_mono hsub).trans hWsub, ?_⟩, rfl, rfl, hp⟩
  intro g
  ext x; constructor
  · rintro ⟨y, hy, rfl⟩
    apply Set.mem_iInter.mpr; intro h
    simpa only [Set.mem_preimage, Subgroup.coe_mul, ← mul_smul] using Set.mem_iInter.mp hy (h * g)
  · intro hx
    refine ⟨(g.val : KPCuspArithmetic.PGL2 F)⁻¹ • x, ?_, smul_inv_smul _ _⟩
    apply Set.mem_iInter.mpr; intro h
    simpa only [Set.mem_preimage, Subgroup.coe_mul, Subgroup.coe_inv, ← mul_smul]
      using Set.mem_iInter.mp hx (h * g⁻¹)

private theorem continuous_labeledA :
    Continuous (labeledA (placeEquiv F ζ hζ) : KPContCotangentActualOverlap.M F → SymmetricSpace F) := by
  apply continuous_pi
  intro k
  exact ((continuous_apply ((placeEquiv F ζ hζ).symm k)).comp
    (CotangentLogCoframe.A (d F)).continuous)

end DedekindZetaZeroFree.KPContActualCompactSectionL2Jets

namespace DedekindZetaZeroFree.KPContActualCompactSectionL2Jets

open KPContSectorSmoothFramesSupport KPContSectorCoveredQuotientVocabulary
open KPContSectorFixedPushforwardSupport KPContSectorLineL2Isometry
open KPContActualSectorSmoothTestModules KPContActualSectorTestDifferentialDescent
open KPContCotangentActualOverlap KPContCotangentOverlapRationalBranches
open KPContCotangentActualGenuineTwistIsotropy
open KPContActualGlobalGreen

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}

private theorem contDiffAt_section (s : Sections F ζ hζ U R P H)
    (hchart : ∀ a : ActualChart (U := U) (H := H), SmoothOnLift a (sectionFields s a))
    (i : Fin (H.atlas U).componentCount) (p : SymmetricSpace F) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun x => (s i).val x) p := by
  obtain ⟨C, hcomp, hcenter, hpdom⟩ := shrink_at (F := F) (ζ := ζ) (hζ := hζ) i p
  obtain ⟨g, hg, hge⟩ := hchart C
  have hmem : ∀ z ∈ C.domain, labeledAInv (placeEquiv F ζ hζ) z ∈ omega C := by
    intro z hz
    show labeledA (placeEquiv F ζ hζ) (labeledAInv (placeEquiv F ζ hζ) z) ∈ C.domain
    rw [labeledA_labeledAInv]
    exact hz
  have hginv : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : SymmetricSpace F => g (labeledAInv (placeEquiv F ζ hζ) z)) C.domain :=
    hg.comp contDiff_labeledAInv.contDiffOn hmem
  have heq : ∀ z ∈ C.domain,
      (s i).val z = g (labeledAInv (placeEquiv F ζ hζ) z) := by
    intro z hz
    have hy := hmem z hz
    have h1 : (s i).val z = (isotropyChart C).coefficient s (labeledAInv (placeEquiv F ζ hζ) z) := by
      rw [coefficient_isotropyChart, hcomp, labeledA_labeledAInv]
    have h2 : (isotropyChart C).coefficient s (labeledAInv (placeEquiv F ζ hζ) z) =
        sectionFields s C ⟨labeledAInv (placeEquiv F ζ hζ) z, hy⟩ := rfl
    rw [h1, h2, ← hge ⟨_, hy⟩]
  have hcont : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun z : SymmetricSpace F => g (labeledAInv (placeEquiv F ζ hζ) z)) p :=
    hginv.contDiffAt (C.domain_open.mem_nhds hpdom)
  refine hcont.congr_of_eventuallyEq ?_
  filter_upwards [C.domain_open.mem_nhds hpdom] with z hz
  exact heq z hz

private theorem isSmoothSections_of_chartSmooth (s : Sections F ζ hζ U R P H)
    (hchart : ∀ a : ActualChart (U := U) (H := H), SmoothOnLift a (sectionFields s a)) :
    IsSmoothSections F ζ hζ U R P H s := by
  intro i
  rw [contDiff_iff_contDiffAt]
  intro p
  exact contDiffAt_section s hchart i p

end DedekindZetaZeroFree.KPContActualCompactSectionL2Jets

namespace DedekindZetaZeroFree.KPContActualCompactSectionL2Jets

open KPContSectorSmoothFramesSupport KPContSectorCoveredQuotientVocabulary
open KPContSectorFixedPushforwardSupport KPContSectorLineL2Isometry
open KPContActualSectorSmoothTestModules KPContActualSectorTestDifferentialDescent
open KPContCotangentActualOverlap KPContCotangentOverlapRationalBranches
open KPContCotangentActualGenuineTwistIsotropy
open KPContActualGlobalGreen

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}

private theorem sectionValue_eq_zero_of_base_mem (w v : ℂ → Sections F ζ hζ U R P H) (s : ℂ)
    (Vv : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U)) (hVvo : IsOpen Vv)
    (hVv0 : ∀ y ∈ Vv, sectionNorm F ζ hζ U R P H (w s) y = 0)
    (hlap : ∀ a : ActualChart (U := U) (H := H), ∀ x : omega a,
      (isotropyChart a).coefficient (v s) x.val =
        HyperbolicChart.laplacian (d F) (liftExtension a (sectionFields (w s) a)) x.val)
    (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F)
    (hx : (H.atlas U).components ⟨i, Quotient.mk _ x⟩ ∈ Vv) :
    (v s i).val x = 0 := by
  obtain ⟨C, hcomp, hcenter, hpdom⟩ := shrink_at (F := F) (ζ := ζ) (hζ := hζ) i x
  set x0 := labeledAInv (placeEquiv F ζ hζ) x with hx0
  have hx0mem : x0 ∈ omega C := by
    show labeledA (placeEquiv F ζ hζ) (labeledAInv (placeEquiv F ζ hζ) x) ∈ C.domain
    rwa [labeledA_labeledAInv]
  have hbase_cont : Continuous (fun y : KPContCotangentActualOverlap.M F =>
      (H.atlas U).components ⟨i, Quotient.mk _ (labeledA (placeEquiv F ζ hζ) y)⟩) :=
    (H.atlas U).components.continuous.comp
      (continuous_sigmaMk.comp (continuous_quotient_mk'.comp continuous_labeledA))
  have hval0 : (H.atlas U).components ⟨i, Quotient.mk _ (labeledA (placeEquiv F ζ hζ) x0)⟩ ∈ Vv := by
    rw [hx0, labeledA_labeledAInv]
    exact hx
  have hcontU : ∀ᶠ y in 𝓝 x0,
      (H.atlas U).components ⟨i, Quotient.mk _ (labeledA (placeEquiv F ζ hζ) y)⟩ ∈ Vv :=
    hbase_cont.continuousAt (hVvo.mem_nhds hval0)
  have hev : liftExtension C (sectionFields (w s) C) =ᶠ[𝓝 x0] 0 := by
    filter_upwards [(isOpen_omega_actual C).mem_nhds hx0mem, hcontU] with y hy hyU
    rw [liftExtension, dif_pos hy]
    have h1 : sectionFields (w s) C ⟨y, hy⟩ =
        ((w s) i).val (labeledA (placeEquiv F ζ hζ) y) := by
      rw [sectionFields_apply, hcomp]
    rw [h1]
    have h0 := hVv0 _ hyU
    rw [sectionNorm_component] at h0
    exact norm_eq_zero.mp h0
  have hz : HyperbolicChart.laplacian (d F) (liftExtension C (sectionFields (w s) C)) x0 = 0 := by
    rw [laplacian_congr _ (0 : KPContCotangentActualOverlap.M F → ℂ) x0 hev]
    exact congrFun laplacian_zero x0
  have h := hlap C ⟨x0, hx0mem⟩
  rw [coefficient_isotropyChart, hcomp, labeledA_labeledAInv] at h
  rw [h, hz]

private theorem tsupport_sectionNorm_subset (K : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U))
    (w v : ℂ → Sections F ζ hζ U R P H) (s : ℂ)
    (hw : tsupport (sectionNorm F ζ hζ U R P H (w s)) ⊆ K)
    (hlap : ∀ a : ActualChart (U := U) (H := H), ∀ x : omega a,
      (isotropyChart a).coefficient (v s) x.val =
        HyperbolicChart.laplacian (d F) (liftExtension a (sectionFields (w s) a)) x.val) :
    tsupport (sectionNorm F ζ hζ U R P H (v s)) ⊆ K := by
  have hmain : tsupport (sectionNorm F ζ hζ U R P H (v s)) ⊆
      tsupport (sectionNorm F ζ hζ U R P H (w s)) := by
    intro b hb
    by_contra hnot
    have hVv : ∃ Vv ∈ 𝓝 b, ∀ y ∈ Vv, sectionNorm F ζ hζ U R P H (w s) y = 0 := by
      refine ⟨(tsupport (sectionNorm F ζ hζ U R P H (w s)))ᶜ,
        (isClosed_tsupport _).isOpen_compl.mem_nhds hnot, ?_⟩
      intro y hy
      by_contra h
      exact hy (subset_tsupport _ h)
    obtain ⟨Vv, hVvo, hbVv, hVv0⟩ : ∃ Vv, IsOpen Vv ∧ b ∈ Vv ∧
        ∀ y ∈ Vv, sectionNorm F ζ hζ U R P H (w s) y = 0 := by
      obtain ⟨V, hV, hV0⟩ := hVv
      obtain ⟨Vv, hVvsub, hVvo, hbVv⟩ := mem_nhds_iff.mp hV
      exact ⟨Vv, hVvo, hbVv, fun y hy => hV0 y (hVvsub hy)⟩
    have hzero : ∀ y ∈ Vv, sectionNorm F ζ hζ U R P H (v s) y = 0 := by
      intro y hy
      set q := (H.atlas U).components.symm y with hq
      obtain ⟨x, hx⟩ : ∃ x : SymmetricSpace F, Quotient.mk _ x = q.2 :=
        ⟨Quotient.out q.2, Quotient.out_eq q.2⟩
      have hy_eq : y = (H.atlas U).components ⟨q.1, Quotient.mk _ x⟩ := by
        conv_lhs => rw [← Homeomorph.apply_symm_apply (H.atlas U).components y]
        rw [← hq, hx]
      rw [hy_eq, sectionNorm_component, norm_eq_zero]
      exact sectionValue_eq_zero_of_base_mem w v s Vv hVvo hVv0 hlap q.1 x (by rw [← hy_eq]; exact hy)
    have hsub : Vv ⊆ (Function.support (sectionNorm F ζ hζ U R P H (v s)))ᶜ := by
      intro y hy
      simp only [Set.mem_compl_iff, Function.mem_support, not_not]
      exact hzero y hy
    obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.mp hb Vv hVvo hbVv
    exact hsub hy1 hy2
  exact hmain.trans hw

end DedekindZetaZeroFree.KPContActualCompactSectionL2Jets

namespace DedekindZetaZeroFree.KPContActualCompactSectionL2Jets

open KPContSectorSmoothFramesSupport KPContSectorCoveredQuotientVocabulary
open KPContSectorFixedPushforwardSupport KPContSectorLineL2Isometry
open KPContActualSectorSmoothTestModules KPContActualSectorTestDifferentialDescent
open KPContCotangentActualOverlap KPContCotangentOverlapRationalBranches
open KPContCotangentActualGenuineTwistIsotropy
open KPContActualGlobalGreen

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}

theorem local_laplacian_smooth_support_source
    (O : Set ℂ) (K : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U))
    (w v : ℂ → Sections F ζ hζ U R P H)
    (_hsm : ∀ s ∈ O, IsSmoothSections F ζ hζ U R P H (w s))
    (_hsup : ∀ s ∈ O, tsupport (sectionNorm F ζ hζ U R P H (w s)) ⊆ K)
    (_hlap : IsLocalLaplacianFamily w v O) :
    ∀ s ∈ O, IsSmoothSections F ζ hζ U R P H (v s) ∧
      tsupport (sectionNorm F ζ hζ U R P H (v s)) ⊆ K := by
  intro s hs
  have hchart_w : ∀ a : ActualChart (U := U) (H := H), SmoothOnLift a (sectionFields (w s) a) :=
    fun a => smoothOnLift_sectionFields a (w s) (_hsm s hs)
  have hchart_v : ∀ a : ActualChart (U := U) (H := H), SmoothOnLift a (sectionFields (v s) a) := by
    intro a
    have h := smoothOnLift_laplacian a (sectionFields (w s) a) (hchart_w a)
    have hfun : (fun x => HyperbolicChart.laplacian (d F)
        (liftExtension a (sectionFields (w s) a)) x.val) = sectionFields (v s) a := by
      funext x
      exact (_hlap s hs a x).symm
    rwa [hfun] at h
  refine ⟨isSmoothSections_of_chartSmooth (v s) hchart_v, ?_⟩
  exact tsupport_sectionNorm_subset K w v s (_hsup s hs) (fun a x => _hlap s hs a x)

end DedekindZetaZeroFree.KPContActualCompactSectionL2Jets

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.SmoothSections.CompactL2ParameterJets
section







noncomputable section
open scoped Classical NumberField
open MeasureTheory Topology

namespace DedekindZetaZeroFree

open KPContSectorSmoothFramesSupport KPContSectorFixedPushforwardSupport
open KPContActualSectorSmoothTestModules KPContActualCompactSectionL2Jets

theorem kp_cont_actual_compact_section_l2_jets
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (_realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H)
    (O : Set ℂ) (hO : IsOpen O)
    (K : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U)) (hK : IsCompact K)
    (w : ℂ → Sections F ζ hζ U R P H)
    (smooth : ∀ s ∈ O, IsSmoothSections F ζ hζ U R P H (w s))
    (support : ∀ s ∈ O, tsupport (sectionNorm F ζ hζ U R P H (w s)) ⊆ K)
    (m : ℕ) (charts : Fin m → ActualChart (U := U) (H := H))
    (cover : K ⊆ ⋃ i, (charts i).baseDomain)
    (holomorphic : ∀ i, ChartHolomorphicOn (charts i) w O) :
    Conclusions w O K ∧
      ∀ v : ℂ → Sections F ζ hζ U R P H,
        IsLocalLaplacianFamily w v O →
        (∀ i, ChartHolomorphicOn (charts i) v O) → Conclusions v O K := by
  obtain ⟨wk, hwk0, hsupp, hderiv, hframe⟩ :=
    parameter_jets_sections_source O hO K hK w smooth support m charts cover holomorphic
  obtain ⟨W, hrep, hdiff, hiter, hbound, hlift⟩ :=
    parameter_jets_sector_classes_source O hO K hK w wk hwk0 hsupp hderiv m charts cover holomorphic
  refine ⟨⟨wk, W, hwk0, hsupp, hderiv, ?_, hdiff, hiter, hbound, hframe, hlift⟩, ?_⟩
  · intro k s hs
    exact ⟨(hrep k s hs).1, fun V hV => (hrep k s hs).2 V hV⟩
  · intro v hv hhol
    have hvss := local_laplacian_smooth_support_source O K w v smooth support hv
    obtain ⟨wk', hwk0', hsupp', hderiv', hframe'⟩ :=
      parameter_jets_sections_source O hO K hK v (fun s hs => (hvss s hs).1)
        (fun s hs => (hvss s hs).2) m charts cover hhol
    obtain ⟨W', hrep', hdiff', hiter', hbound', hlift'⟩ :=
      parameter_jets_sector_classes_source O hO K hK v wk' hwk0' hsupp' hderiv' m charts cover hhol
    exact ⟨wk', W', hwk0', hsupp', hderiv',
      fun k s hs => ⟨(hrep' k s hs).1, fun V hV => (hrep' k s hs).2 V hV⟩,
      hdiff', hiter', hbound', hframe', hlift'⟩

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.SmoothHolomorphy.TaylorData
section







noncomputable section
open scoped Classical NumberField
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContActualCutoffPlusClearedGerm

open KPContLocalNorm KPContSectorCoveredQuotientVocabulary

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)

local notation "level" => KPContActualAllCuspSource.level F ζ hζ C R P H U
local notation "Smooth" => KPContActualAllCuspSource.SmoothSections F ζ hζ C R P H U
local notation "Covered" => KPContActualAllCuspSource.Covered F ζ hζ C R P H U
local notation "Charts" => KPContActualSmoothLineGluing.ChartBall F ζ hζ level R P H
local notation "GroupCharts" => KPContActualSphericalRightFieldIdentification.GroupChart
  F ζ hζ level R P H
local notation "scalar" => KPContActualCutoffSmoothDescent.scalar F ζ hζ C R P H U
local notation "coefficient" => KPContActualSmoothLineGluing.coefficient F ζ hζ level R P H

def chartPullback (A : Charts) : (Covered → ℂ) →ₗ[ℂ]
    (Space (KPCuspLogShape.dimension F * 3) → ℂ) where
  toFun f p := if hp : p ∈ KPContActualChartRestrictionDensity.chartDomain
      F ζ hζ level R P H A.component A.center A.chart then
    f (KPContSectorPhaseComponentCharts.coveredChart F ζ hζ level R P H
      A.component A.center A.chart
      (Quotient.mk _ (A.phase, ⟨KPContActualChartRestrictionDensity.coordinates F p, hp⟩))).val
    else 0
  map_add' := by
    intro f g
    funext p
    split <;> rename_i h <;> simp [h]
  map_smul' := by
    intro c f
    funext p
    split <;> rename_i h <;> simp [h]

def groupScalar (Z : Smooth) : ActualCover F ζ hζ → ℂ :=
  scalar Z ∘ KPContSectorQuotientRelationsComparison.piTilde F ζ hζ level ∘
    KPSmoothLocalQuotientCharts.quotientMap F ζ hζ

def actualRightCombination
    (terms : List (ℂ × List (Fin (KPContActualSphericalRightFieldIdentification.groupDimension F))))
    (u : ActualCover F ζ hζ → ℂ) (g : ActualCover F ζ hζ) : ℂ :=
  (terms.map (fun t => t.1 *
    KPContActualSphericalRightFieldIdentification.actualRightWord F ζ hζ t.2 u g)).sum

structure SmoothTaylorData (O : Set ℂ) (Z : ℂ → Smooth) : Prop where
  holomorphic : ∀ A : Charts,
    KPCutoffSource.ChartSmoothHolomorphicOn A.ball
      (fun s => coefficient (Z s).val A) O
  right_holomorphic : ∀ D : GroupCharts,
    KPClearedResolvent.RightSmoothHolomorphicOn D.T D.fields
      (fun s x => groupScalar F ζ hζ C R P H U (Z s) (D.groupLift x)) O
  disks : ∀ (c : ℂ) (ρ : ℝ), 0 < ρ → Metric.closedBall c ρ ⊆ O →
    ∃ b : ℕ → Smooth,
      (∀ A : Charts, SmoothPowerSeriesOn A.ball c ρ
        (fun j => coefficient (b j).val A)
        (fun s => coefficient (Z s).val A)) ∧
      (∀ (D : GroupCharts)
        (K : Set (Space (KPContActualSphericalRightFieldIdentification.groupDimension F))),
        IsCompact K → K ⊆ D.T.carrier →
        ∀ terms : List (ℂ × List (Fin (KPContActualSphericalRightFieldIdentification.groupDimension F))),
        ∀ r' : ℝ, 0 ≤ r' → r' < ρ → ∀ ε : ℝ, 0 < ε →
          ∃ n : ℕ, ∀ M ≥ n, ∀ s ∈ Metric.closedBall c r', ∀ x ∈ K,
            ‖(∑ j ∈ Finset.range M, (s - c) ^ j *
                actualRightCombination F ζ hζ terms
                  (groupScalar F ζ hζ C R P H U (b j)) (D.groupLift x)) -
              actualRightCombination F ζ hζ terms
                (groupScalar F ζ hζ C R P H U (Z s)) (D.groupLift x)‖ < ε)

end DedekindZetaZeroFree.KPContActualCutoffPlusClearedGerm

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.CuspCutoffs.GlobalTaylorCoefficients
section






noncomputable section
open scoped Classical NumberField
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContActualCutoffPlusClearedGerm

section CauchyHelpers
set_option maxHeartbeats 600000
open KPContLocalNorm KPContLocalHolomorphyUpgrade.CauchyAssembly

private theorem chartJetContinuous {n : ℕ} (A : LocalBall n)
    (Ω : Set ℂ) (h : ℂ → Space n → ℂ)
    (hh : KPCutoffSource.ChartSmoothHolomorphicOn A h Ω) : Raw.JetContinuousOn A h Ω := by
  intro z₀ hz₀ K hK hKA m ε hε
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨j, hj, hspec⟩ := hh.2 K hK hKA m
  obtain ⟨δ, hδ, hd⟩ := hilbert_difference_small Ω j hj.continuousOn hz₀ hε
  refine ⟨δ, hδ, ?_⟩
  intro z hz hdist α x
  have hb := hd z hz hdist
  have hp := (ContinuousMap.norm_coe_le_norm ((j z - j z₀) α) x).trans
    (norm_le_pi_norm (j z - j z₀) α)
  change ‖j z α x - j z₀ α x‖ ≤ _ at hp
  rw [hspec z hz α x, hspec z₀ hz₀ α x] at hp
  rw [coordinateDerivative, finite_coordinate_derivative_sub A (hh.1 z hz) (hh.1 z₀ hz₀)
    α.directions (hKA x.property), ← coordinateDerivative, ← coordinateDerivative]
  exact hp.trans_lt hb

private theorem scalarJetHolomorphic {n : ℕ} (A : LocalBall n) (Ω : Set ℂ)
    (f : ℂ → Space n → ℂ) (hf : KPCutoffSource.ChartSmoothHolomorphicOn A f Ω)
    (m : ℕ) (α : MultiIndex n m) (x : Space n) (hx : x ∈ A.carrier) :
    DifferentiableOn ℂ (fun s => coordinateDerivative α (f s) x) Ω := by
  let K : Set (Space n) := {x}
  have hKA : K ⊆ A.carrier := Set.singleton_subset_iff.mpr hx
  letI : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_singleton : IsCompact K)
  obtain ⟨j, hj, hv⟩ := hf.2 K isCompact_singleton hKA m
  let L : CompactJets K m →L[ℂ] ℂ :=
    (ContinuousMap.evalCLM ℂ (⟨x, rfl⟩ : K)).comp (ContinuousLinearMap.proj α)
  exact (L.differentiable.comp_differentiableOn hj).congr (fun s hs => (hv s hs α ⟨x, rfl⟩).symm)

 def scalarCauchy (f : ℂ → ℂ) (c : ℂ) (ρ : ℝ) (j : ℕ) : ℂ :=
  (cauchyPowerSeries f c ρ j) (fun _ => 1)

private theorem scalarCauchySeries {n : ℕ} (A : LocalBall n) (Ω : Set ℂ)
    (f : ℂ → Space n → ℂ) (hf : KPCutoffSource.ChartSmoothHolomorphicOn A f Ω)
    (c : ℂ) (ρ : ℝ) (hρ : 0 < ρ) (hclosed : Metric.closedBall c ρ ⊆ Ω) :
    SmoothPowerSeriesOn A c ρ (fun j x => scalarCauchy (fun s => f s x) c ρ j) f := by
  let b := fun j x => scalarCauchy (fun s => f s x) c ρ j
  have hj := chartJetContinuous A Ω f hf
  have hb := fun j => ContourLift.coefficient_smooth_and_derivatives A Ω f hf.1 hj c ρ hρ hclosed j
  refine ⟨fun j => (hb j).1, fun s hs => hf.1 s (hclosed (Metric.ball_subset_closedBall hs)), ?_⟩
  intro K hK hKA m r hr hrρ ε hε
  have hhol : ∀ m (α : MultiIndex n m) x, x ∈ A.carrier →
      DifferentiableOn ℂ (fun s => coordinateDerivative α (f s) x) (Metric.ball c ρ) := by
    intro m α x hx
    exact (scalarJetHolomorphic A Ω f hf m α x hx).mono (Metric.ball_subset_closedBall.trans hclosed)
  obtain ⟨N, hN⟩ := ContourLift.scalar_jet_cauchy_uniform A Ω f hf.1 hj c ρ hρ hclosed hhol
    K hK hKA m r hr hrρ ε hε
  refine ⟨N, ?_⟩
  intro M hM z hz α x
  have hzΩ := hclosed ((Metric.closedBall_subset_closedBall hrρ.le) hz)
  rw [coordinate_derivative_taylor_remainder A b (fun j => (hb j).1) (f z) (hf.1 z hzΩ)
    (z - c) M α (hKA x.property)]
  have hd : ∀ j, coordinateDerivative α (b j) x = scalarCauchy
      (fun s => coordinateDerivative α (f s) x) c ρ j := fun j => (hb j).2 m α (hKA x.property)
  simp only [hd]
  exact hN M hM z hz α x

 theorem scalarCauchy_const_mul (a : ℂ) (f : ℂ → ℂ) (c : ℂ) (ρ : ℝ) (j : ℕ) :
    scalarCauchy (fun z => a * f z) c ρ j = a * scalarCauchy f c ρ j := by
  simp only [scalarCauchy, cauchyPowerSeries_apply, one_div, smul_eq_mul]
  have he : (fun z => (z - c)⁻¹ ^ j * ((z - c)⁻¹ * (a * f z))) =
      fun z => a * ((z - c)⁻¹ ^ j * ((z - c)⁻¹ * f z)) := by funext z; ring
  rw [he, circleIntegral.integral_const_mul]
  ring

open KPContSectorCoveredQuotientVocabulary KPContSectorPhaseComponentCharts
open KPContSectorScalarLineAlgebra KPContSectorSmoothFramesSupport KPContSectorLineL2Isometry
open KPContActualChartRestrictionDensity KPContActualSmoothLineGluing
open NumberField IsDedekindDomain
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
  (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
  (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
  (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
  (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)

private theorem coefficient_identity (w : Sections F ζ hζ U R P H)
    (A : ChartBall F ζ hζ U R P H) (hphase : A.phase = phaseClass F ζ hζ U 1)
    (p : Space (KPCuspLogShape.dimension F * 3)) :
    coefficient F ζ hζ U R P H w A p = (w A.component).val (coordinates F p) := by
  unfold coefficient
  rw [hphase, frameCoefficient_class, scalarRepresentative_eq_symm, LinearEquiv.apply_symm_apply]
  simp

 def cauchySections (w : ℂ → smoothSections F ζ hζ U R P H)
    (c : ℂ) (ρ : ℝ) (j : ℕ) : Sections F ζ hζ U R P H := by
  intro i
  refine ⟨fun x => scalarCauchy (fun s => ((w s).val i).val x) c ρ j, ?_, ?_⟩
  · intro x ε hε
    have he : (fun s => (KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ) * ((w s).val i).val x) =
        (fun s => ((w s).val i).val x) :=
      funext fun s => ((w s).val i).property.1 x ε hε
    exact (scalarCauchy_const_mul _ _ c ρ j).symm.trans (congrArg (fun f => scalarCauchy f c ρ j) he)
  · intro γ x
    have he : (fun s => ((w s).val i).val ((γ : KPCuspArithmetic.PGL2 F) • x)) =
        fun s => (KPCuspGenuineMonodromy.chi F ζ hζ (((H.atlas U).line i).rho γ) : ℂ) *
          ((w s).val i).val x := funext fun s => ((w s).val i).property.2 γ x
    exact (congrArg (fun f => scalarCauchy f c ρ j) he).trans (scalarCauchy_const_mul _ _ c ρ j)

private theorem cauchySections_coordinate (w : ℂ → smoothSections F ζ hζ U R P H)
    (c : ℂ) (ρ : ℝ) (j : ℕ) (A : ChartBall F ζ hζ U R P H)
    (hphase : A.phase = phaseClass F ζ hζ U 1) (p : Space (KPCuspLogShape.dimension F * 3)) :
    (cauchySections F ζ hζ U R P H w c ρ j A.component).val (coordinates F p) =
      scalarCauchy (fun s => coefficient F ζ hζ U R P H (w s).val A p) c ρ j := by
  apply congrArg (fun f => scalarCauchy f c ρ j)
  funext s
  exact (coefficient_identity F ζ hζ U R P H (w s).val A hphase p).symm

 theorem cauchySections_smooth (w : ℂ → smoothSections F ζ hζ U R P H)
    (Ω : Set ℂ)
    (hlocal : ∀ A : ChartBall F ζ hζ U R P H, KPCutoffSource.ChartSmoothHolomorphicOn A.ball
      (fun s => coefficient F ζ hζ U R P H (w s).val A) Ω)
    (c : ℂ) (ρ : ℝ) (hρ : 0 < ρ) (hclosed : Metric.closedBall c ρ ⊆ Ω) (j : ℕ) :
    IsSmoothSections F ζ hζ U R P H (cauchySections F ζ hζ U R P H w c ρ j) := by
  intro i
  have hsp : ContDiff ℝ (⊤ : ℕ∞) (fun p =>
      (cauchySections F ζ hζ U R P H w c ρ j i).val (coordinates F p)) := by
    rw [contDiff_iff_contDiffAt]
    intro p
    let A := canonicalChartBall F ζ hζ U R P H i (coordinates F p) (phaseClass F ζ hζ U 1)
    have hp : p ∈ A.ball.carrier := by
      simpa only [Homeomorph.symm_apply_apply] using canonicalChartBall_mem F ζ hζ U R P H i
        (coordinates F p) (phaseClass F ζ hζ U 1)
    have hf := hlocal A
    have hb := (ContourLift.coefficient_smooth_and_derivatives A.ball Ω _ hf.1
      (chartJetContinuous A.ball Ω _ hf) c ρ hρ hclosed j).1
    have he : (fun q => (cauchySections F ζ hζ U R P H w c ρ j i).val (coordinates F q)) =
        (fun q => scalarCauchy (fun s => coefficient F ζ hζ U R P H (w s).val A q) c ρ j) := by
      funext q
      exact cauchySections_coordinate F ζ hζ U R P H w c ρ j A rfl q
    exact ((hb p hp).contDiffAt (Metric.isOpen_ball.mem_nhds hp)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall (congrFun he))
  have hc := hsp.comp (CoreChartLocalizers.CutoffConstruction.ChartDensityConstruction.coordinates_symm_contDiff
    (KPCuspLogShape.dimension F))
  have he : ((fun p => (cauchySections F ζ hζ U R P H w c ρ j i).val (coordinates F p)) ∘
      (coordinates F).symm) = (cauchySections F ζ hζ U R P H w c ρ j i).val := by
    funext x
    exact congrArg (cauchySections F ζ hζ U R P H w c ρ j i).val ((coordinates F).apply_symm_apply x)
  change ContDiff ℝ (⊤ : ℕ∞) ((fun p => (cauchySections F ζ hζ U R P H w c ρ j i).val
    (coordinates F p)) ∘ (coordinates F).symm) at hc
  rwa [he] at hc

 def cauchySmoothSections (w : ℂ → smoothSections F ζ hζ U R P H) (Ω : Set ℂ)
    (hlocal : ∀ A : ChartBall F ζ hζ U R P H, KPCutoffSource.ChartSmoothHolomorphicOn A.ball
      (fun s => coefficient F ζ hζ U R P H (w s).val A) Ω)
    (c : ℂ) (ρ : ℝ) (hρ : 0 < ρ) (hclosed : Metric.closedBall c ρ ⊆ Ω) (j : ℕ) :
    smoothSections F ζ hζ U R P H :=
  ⟨cauchySections F ζ hζ U R P H w c ρ j,
    cauchySections_smooth F ζ hζ U R P H w Ω hlocal c ρ hρ hclosed j⟩

private theorem cauchySections_coefficient (w : ℂ → smoothSections F ζ hζ U R P H)
    (c : ℂ) (ρ : ℝ) (j : ℕ) (A : ChartBall F ζ hζ U R P H)
    (p : Space (KPCuspLogShape.dimension F * 3)) :
    coefficient F ζ hζ U R P H (cauchySections F ζ hζ U R P H w c ρ j) A p =
      scalarCauchy (fun s => coefficient F ζ hζ U R P H (w s).val A p) c ρ j := by
  obtain ⟨ε, hε⟩ := QuotientGroup.mk'_surjective (centralLevel F ζ hζ U) A.phase
  change phaseClass F ζ hζ U ε = A.phase at hε
  have hcoef (v : Sections F ζ hζ U R P H) : coefficient F ζ hζ U R P H v A p =
      (KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ) * (v A.component).val (coordinates F p) := by
    unfold coefficient
    rw [← hε, frameCoefficient_class, scalarRepresentative_eq_symm, LinearEquiv.apply_symm_apply, chi_coe]
  rw [hcoef]
  change _ * scalarCauchy (fun s => ((w s).val A.component).val (coordinates F p)) c ρ j = _
  rw [← scalarCauchy_const_mul]
  apply congrArg (fun f => scalarCauchy f c ρ j)
  funext s
  exact (hcoef (w s).val).symm

private theorem genuineCommonDisk (w : ℂ → smoothSections F ζ hζ U R P H) (Ω : Set ℂ)
    (hlocal : ∀ A : ChartBall F ζ hζ U R P H, KPCutoffSource.ChartSmoothHolomorphicOn A.ball
      (fun s => coefficient F ζ hζ U R P H (w s).val A) Ω)
    (c : ℂ) (ρ : ℝ) (hρ : 0 < ρ) (hclosed : Metric.closedBall c ρ ⊆ Ω) :
    ∃ b : ℕ → smoothSections F ζ hζ U R P H, ∀ A : ChartBall F ζ hζ U R P H,
      SmoothPowerSeriesOn A.ball c ρ (fun j => coefficient F ζ hζ U R P H (b j).val A)
        (fun s => coefficient F ζ hζ U R P H (w s).val A) := by
  refine ⟨cauchySmoothSections F ζ hζ U R P H w Ω hlocal c ρ hρ hclosed, ?_⟩
  intro A
  have he : (fun j => coefficient F ζ hζ U R P H
      (cauchySmoothSections F ζ hζ U R P H w Ω hlocal c ρ hρ hclosed j).val A) =
      fun j p => scalarCauchy (fun s => coefficient F ζ hζ U R P H (w s).val A p) c ρ j := by
    funext j p
    exact cauchySections_coefficient F ζ hζ U R P H w c ρ j A p
  rw [he]
  exact scalarCauchySeries A.ball Ω _ (hlocal A) c ρ hρ hclosed

end CauchyHelpers

theorem actual_cutoff_common_disk_coefficients
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
    (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
    {T : ℝ}
    (Ω : Set ℂ) (f : ℂ → S)
    (χ : KPContActualAllCuspSource.Cusps F ζ hζ C R P H U → KPCutoffSource.SmoothCuspCutoff T)
    (buffer : KPContActualCollarBuffer.CollarBuffer F ζ hζ
      (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H T)
    (source : KPContActualAllCuspSource.Source F ζ hζ C R P H U ι buffer Ω f χ)
    (hΩ : IsOpen Ω) (c : ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (hclosed : Metric.closedBall c ρ ⊆ Ω) :
    ∃ b : ℕ → KPContActualAllCuspSource.SmoothSections F ζ hζ C R P H U,
      ∀ A : KPContActualSmoothLineGluing.ChartBall F ζ hζ
        (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H,
      KPContLocalNorm.SmoothPowerSeriesOn A.ball c ρ
        (fun j => KPContActualSmoothLineGluing.coefficient F ζ hζ
          (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H (b j).val A)
        (fun s => KPContActualSmoothLineGluing.coefficient F ζ hζ
          (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H
          (source.descent.cutoff s).val A) := by
  let V := KPContActualAllCuspSource.level F ζ hζ C R P H U
  have hlocal : ∀ A : KPContActualSmoothLineGluing.ChartBall F ζ hζ V R P H,
      KPCutoffSource.ChartSmoothHolomorphicOn A.ball
        (fun s => KPContActualSmoothLineGluing.coefficient F ζ hζ V R P H
          (source.descent.cutoff s).val A) Ω := by
    intro A
    have hh := (source.local_holomorphy A.component A.center A.chart A.phase A.ball A.contained).1
    have hcoef (w : KPContActualAllCuspSource.SmoothSections F ζ hζ C R P H U) :
        KPContActualAllCuspSource.chartCoefficient F ζ hζ C R P H U w A.component A.phase =
          KPContActualSmoothLineGluing.coefficient F ζ hζ V R P H w.val A := by
      unfold KPContActualAllCuspSource.chartCoefficient KPContActualSmoothLineGluing.coefficient
      have he : ((KPContSectorSmoothFramesSupport.smoothS F ζ hζ V R P H).symm w).val =
          KPContSectorLineL2Isometry.scalarRepresentative F ζ hζ V R P H w.val := by
        rw [KPContSectorLineL2Isometry.scalarRepresentative_eq_symm]
        rfl
      rw [he]
    simpa only [hcoef] using hh
  exact genuineCommonDisk F ζ hζ V R P H source.descent.cutoff Ω hlocal c ρ hρ hclosed

end DedekindZetaZeroFree.KPContActualCutoffPlusClearedGerm

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.HolomorphicFamilies.SmoothTaylorData
section







noncomputable section
open scoped Classical NumberField
open MeasureTheory Topology

namespace DedekindZetaZeroFree

namespace ClearedSmoothPromotionProof

open KPContActualSphericalRightFieldIdentification KPContSectorSmoothFramesSupport
open KPContSectorQuotientRelationsComparison KPContSectorLineL2Isometry
open KPContActualCommonDiskRightHolomorphy KPContSectorScalarLineAlgebra
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}

private lemma lifted_smooth (D : GroupChart F ζ hζ U R P H)
    (w : smoothSections F ζ hζ U R P H) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => lift F ζ hζ U R P H w.val (D.groupLift x)) D.T.carrier := by
  have he : S F ζ hζ U R P H (scalarRepresentative F ζ hζ U R P H w.val) = w.val :=
    (S F ζ hζ U R P H).apply_symm_apply w.val
  have hs := D.frame_smooth.mul
    ((w.property D.component).comp (baseCoordinates F).contDiff |>.contDiffOn |>.comp D.π_smooth
      (fun _ _ => Set.mem_univ _))
  apply hs.congr
  intro x hx
  simpa only [lift, he, KPContRightJets.scalarLift, Function.comp_apply] using D.global_scalar_pullback
    (scalarRepresentative F ζ hζ U R P H w.val) x hx

private lemma combination_smooth {m b : ℕ} (T : KPContLocalNorm.LocalBall m)
    (fields : Fin b → KPContLocalNorm.Space m → KPContLocalNorm.Space m)
    (hf : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fields i) T.carrier)
    (terms : List (ℂ × List (Fin b))) (f : KPContLocalNorm.Space m → ℂ)
    (hs : ContDiffOn ℝ (⊤ : ℕ∞) f T.carrier) :
    ContDiffOn ℝ (⊤ : ℕ∞) (KPContRightJets.rightCombination fields terms f) T.carrier := by
  have hw (w : List (Fin b)) : ContDiffOn ℝ (⊤ : ℕ∞) (KPContRightJets.rightWord fields w f) T.carrier := by
    induction w with
    | nil => exact hs
    | cons i w ih => exact (ih.fderiv_of_isOpen Metric.isOpen_ball (by simp)).clm_apply (hf i)
  induction terms with
  | nil => exact contDiffOn_const
  | cons t ts ih => exact (contDiffOn_const.mul (hw t.2)).add ih

private lemma combination_identification (D : GroupChart F ζ hζ U R P H)
    (terms : Combination F) (w : smoothSections F ζ hζ U R P H)
    (x : KPContLocalNorm.Space (groupDimension F)) (hx : x ∈ D.T.carrier) :
    rightCombination F ζ hζ terms (lift F ζ hζ U R P H w.val) (D.groupLift x) =
    KPContRightJets.rightCombination D.fields terms
      (fun y => lift F ζ hζ U R P H w.val (D.groupLift y)) x := by
  unfold rightCombination KPContRightJets.rightCombination
  congr 1
  apply List.map_congr_left
  intro t ht
  rw [D.identification.right_iteration _ (lifted_smooth D w) t.2 x hx]

private lemma right_holomorphic
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H)
    (O : Set ℂ) (hO : IsOpen O)
    (u : ℂ → KPContSectorClosedLpSubspace.H F ζ hζ R U)
    (W : ℂ → smoothSections F ζ hζ U R P H)
    (h : KPContActualSmoothLineGluing.HolomorphicData F ζ hζ U R P H O u W)
    (D : GroupChart F ζ hζ U R P H) :
    KPClearedResolvent.RightSmoothHolomorphicOn D.T D.fields
      (fun s x => lift F ζ hζ U R P H (W s).val (D.groupLift x)) O := by
  classical
  have hs := fun s => lifted_smooth D (W s)
  refine ⟨fun s _ => hs s, ?_⟩
  intro K hK hKT terms
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let j : ℂ → C(K, ℂ) := fun s =>
    ⟨fun x => KPContRightJets.rightCombination D.fields terms
      (fun y => lift F ζ hζ U R P H (W s).val (D.groupLift y)) x,
      ((combination_smooth D.T D.fields D.fields_smooth_actual terms _ (hs s)).continuousOn.mono hKT).restrict⟩
  refine ⟨j, ?_, fun _ _ _ => rfl⟩
  intro s₀ hs₀
  obtain ⟨ρ, hρ, hρO⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hO.mem_nhds hs₀)
  obtain ⟨b, _, _, hb, _⟩ := h.disks s₀ ρ hρ hρO
  let C := D.groupLift '' K
  have hC : IsCompact C := hK.image_of_continuousOn (D.groupLift_continuous.mono hKT)
  have hp := kp_cont_actual_common_disk_right_holomorphy F ζ hζ U R P H
    realization O hO W b s₀ ρ hρ (Set.Subset.trans Metric.ball_subset_closedBall hρO) hb C hC terms
  letI : CompactSpace C := isCompact_iff_compactSpace.mp hC
  obtain ⟨f, a, hf, _, hfd, _, _⟩ := hp.2.2
  let e : C(K, C) := ⟨fun x => ⟨D.groupLift x, ⟨x, x.property, rfl⟩⟩,
    ((D.groupLift_continuous.mono hKT).restrict).subtype_mk _⟩

  let L := ContinuousMap.compCLM ℂ ℂ e
  have heq : Set.EqOn j (fun s => L (f s)) (Metric.ball s₀ ρ) := by
    intro s hsball
    apply ContinuousMap.ext
    intro x
    change KPContRightJets.rightCombination D.fields terms
      (fun y => lift F ζ hζ U R P H (W s).val (D.groupLift y)) x = f s (e x)
    rw [hf s hsball (e x)]
    exact (combination_identification D terms (W s) x (hKT x.property)).symm
  have hd : DifferentiableOn ℂ (fun s => L (f s)) (Metric.ball s₀ ρ) :=
    L.differentiable.comp_differentiableOn hfd
  exact (hd.congr heq).differentiableAt
    (Metric.isOpen_ball.mem_nhds (by simpa using hρ)) |>.differentiableWithinAt

end ClearedSmoothPromotionProof

theorem kp_cont_actual_cleared_smooth_promotion
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ
      (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H)
    (O : Set ℂ) (hO : IsOpen O)
    (u : ℂ → KPContSectorClosedLpSubspace.H F ζ hζ R
      (KPContActualAllCuspSource.level F ζ hζ C R P H U))
    (W : ℂ → KPContActualAllCuspSource.SmoothSections F ζ hζ C R P H U)
    (h : KPContActualSmoothLineGluing.HolomorphicData F ζ hζ
      (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H O u W) :
    KPContActualCutoffPlusClearedGerm.SmoothTaylorData F ζ hζ C R P H U O W := by
  refine ⟨h.holomorphic, ?_, ?_⟩
  · intro D
    exact ClearedSmoothPromotionProof.right_holomorphic realization O hO u W h D
  · intro c ρ hρ hdisk

    obtain ⟨b, _, _, hb, _⟩ := h.disks c ρ hρ hdisk
    refine ⟨b, hb, ?_⟩
    intro D K hK hKT terms r' hr' hr'ρ ε hε
    have hC := hK.image_of_continuousOn (D.groupLift_continuous.mono hKT)
    have hp := kp_cont_actual_common_disk_right_holomorphy F ζ hζ
      (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H
      realization O hO W b c ρ hρ
      (Set.Subset.trans Metric.ball_subset_closedBall hdisk) hb
      (D.groupLift '' K) hC terms
    obtain ⟨N, hN⟩ := hp.2.1 r' hr' hr'ρ ε hε
    exact ⟨N, fun M hM s hs x hx => hN M hM s hs (D.groupLift x) ⟨x, hx, rfl⟩⟩

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.Resolvent.CutoffAndClearedGerms
section







noncomputable section
open scoped Classical NumberField
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContActualCutoffPlusClearedGerm

open KPContLocalNorm KPContSectorCoveredQuotientVocabulary

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)

local notation "level" => KPContActualAllCuspSource.level F ζ hζ C R P H U
local notation "Hactual" => KPContActualAllCuspSource.Sector F ζ hζ C R P H U
local notation "Smooth" => KPContActualAllCuspSource.SmoothSections F ζ hζ C R P H U
local notation "Covered" => KPContActualAllCuspSource.Covered F ζ hζ C R P H U
local notation "Charts" => KPContActualSmoothLineGluing.ChartBall F ζ hζ level R P H
local notation "GroupCharts" => KPContActualSphericalRightFieldIdentification.GroupChart
  F ζ hζ level R P H
local notation "scalar" => KPContActualCutoffSmoothDescent.scalar F ζ hζ C R P H U
local notation "coefficient" => KPContActualSmoothLineGluing.coefficient F ζ hζ level R P H
local notation "Represents" => KPContActualSmoothLineGluing.Represents F ζ hζ level R P H

variable (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ)) (hμG : μG.IsHaarMeasure)
variable (hR : R.adelicHaar = μG)
variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
variable (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
variable {T : ℝ}
variable (Ω : Set ℂ) (f : ℂ → S)
variable (χ : KPContActualAllCuspSource.Cusps F ζ hζ C R P H U → KPCutoffSource.SmoothCuspCutoff T)

def E (domain poles : Set ℂ) (cutoff V : ℂ → Smooth) (s : ℂ) : Smooth :=
  if s ∈ domain \ poles then cutoff s + V s else 0

def numerator (cutoff : ℂ → Smooth) (s₀ : ℂ) (W : ℂ → Smooth) (s : ℂ) : Smooth :=
  (s - s₀) • cutoff s + W s

structure ClearedNumerator
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ level R P H)
    (buffer : KPContActualCollarBuffer.CollarBuffer F ζ hζ level R P H T)
    (source : KPContActualAllCuspSource.Source F ζ hζ C R P H U ι buffer Ω f χ)
    (V : ℂ → Smooth) (s₀ : ℂ) (r : ℝ)
    (w : ℂ → Hactual) where
  W : ℂ → Smooth
  represents : ∀ s ∈ Metric.ball s₀ r, Represents (W s).val (w s)
  unique : ∀ s ∈ Metric.ball s₀ r, ∀ Z : Smooth,
    Represents Z.val (w s) → Z = W s

  correction_holomorphy : KPContActualSmoothLineGluing.HolomorphicData
    F ζ hζ level R P H (Metric.ball s₀ r) w W
  numerator_data : SmoothTaylorData F ζ hζ C R P H U
    (Metric.ball s₀ r) ((numerator F ζ hζ C R P H U source.descent.cutoff) s₀ W)
  punctured_sections : ∀ s ∈ Metric.ball s₀ r, s ≠ s₀ →
    (numerator F ζ hζ C R P H U source.descent.cutoff) s₀ W s = (s - s₀) • (E F ζ hζ C R P H U Ω (KPContActualHilbertSimpleGerms.Sigma F ζ hζ C R P H U μG hμG hR realization Ω) source.descent.cutoff) V s
  punctured_covered : ∀ s ∈ Metric.ball s₀ r, s ≠ s₀ →
    scalar ((numerator F ζ hζ C R P H U source.descent.cutoff) s₀ W s) = (s - s₀) • scalar ((E F ζ hζ C R P H U Ω (KPContActualHilbertSimpleGerms.Sigma F ζ hζ C R P H U μG hμG hR realization Ω) source.descent.cutoff) V s)
  punctured_charts : ∀ s ∈ Metric.ball s₀ r, s ≠ s₀ → ∀ A : Charts,
    Set.EqOn (coefficient ((numerator F ζ hζ C R P H U source.descent.cutoff) s₀ W s).val A)
      ((s - s₀) • coefficient ((E F ζ hζ C R P H U Ω (KPContActualHilbertSimpleGerms.Sigma F ζ hζ C R P H U μG hμG hR realization Ω) source.descent.cutoff) V s).val A) A.ball.carrier
  punctured_group : ∀ s ∈ Metric.ball s₀ r, s ≠ s₀ →
    groupScalar F ζ hζ C R P H U ((numerator F ζ hζ C R P H U source.descent.cutoff) s₀ W s) =
      (s - s₀) • groupScalar F ζ hζ C R P H U ((E F ζ hζ C R P H U Ω (KPContActualHilbertSimpleGerms.Sigma F ζ hζ C R P H U μG hμG hR realization Ω) source.descent.cutoff) V s)
  correction_class : ∀ s ∈ Metric.ball s₀ r,
    Represents ((numerator F ζ hζ C R P H U source.descent.cutoff) s₀ W s - (s - s₀) • source.descent.cutoff s).val (w s)

  zero_extension : s₀ = 0 →
    (∀ s ∈ Metric.ball 0 r, s ≠ 0 → (numerator F ζ hζ C R P H U source.descent.cutoff) s₀ W s = s • (E F ζ hζ C R P H U Ω (KPContActualHilbertSimpleGerms.Sigma F ζ hζ C R P H U μG hμG hR realization Ω) source.descent.cutoff) V s) ∧
    (∀ s ∈ Metric.ball 0 r,
      (numerator F ζ hζ C R P H U source.descent.cutoff) s₀ W s - s • source.descent.cutoff s = W s ∧
      Represents ((numerator F ζ hζ C R P H U source.descent.cutoff) s₀ W s - s • source.descent.cutoff s).val (w s))

structure Properties
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ level R P H)
    (buffer : KPContActualCollarBuffer.CollarBuffer F ζ hζ level R P H T)
    (source : KPContActualAllCuspSource.Source F ζ hζ C R P H U ι buffer Ω f χ)
    (V : ℂ → Smooth) : Prop where
  correction_represents : ∀ s ∈ Ω \ (KPContActualHilbertSimpleGerms.Sigma F ζ hζ C R P H U μG hμG hR realization Ω), Represents (V s).val ((KPContActualHilbertSimpleGerms.v F ζ hζ C R P H U μG hμG hR realization ι buffer Ω f χ source) s)
  correction_unique : ∀ s ∈ Ω \ (KPContActualHilbertSimpleGerms.Sigma F ζ hζ C R P H U μG hμG hR realization Ω), ∀ Z : Smooth,
    Represents Z.val ((KPContActualHilbertSimpleGerms.v F ζ hζ C R P H U μG hμG hR realization ι buffer Ω f χ source) s) → Z = V s
  correction_holomorphy : KPContActualSmoothLineGluing.HolomorphicData
    F ζ hζ level R P H (Ω \ (KPContActualHilbertSimpleGerms.Sigma F ζ hζ C R P H U μG hμG hR realization Ω)) (KPContActualHilbertSimpleGerms.v F ζ hζ C R P H U μG hμG hR realization ι buffer Ω f χ source) V
  off_pole_class : ∀ s ∈ Ω \ (KPContActualHilbertSimpleGerms.Sigma F ζ hζ C R P H U μG hμG hR realization Ω),
    Represents ((E F ζ hζ C R P H U Ω (KPContActualHilbertSimpleGerms.Sigma F ζ hζ C R P H U μG hμG hR realization Ω) source.descent.cutoff) V s - source.descent.cutoff s).val ((KPContActualHilbertSimpleGerms.v F ζ hζ C R P H U μG hμG hR realization ι buffer Ω f χ source) s)
  off_pole_unique : ∀ s ∈ Ω \ (KPContActualHilbertSimpleGerms.Sigma F ζ hζ C R P H U μG hμG hR realization Ω), ∀ Z : Smooth,
    Represents (Z - source.descent.cutoff s).val ((KPContActualHilbertSimpleGerms.v F ζ hζ C R P H U μG hμG hR realization ι buffer Ω f χ source) s) → Z = (E F ζ hζ C R P H U Ω (KPContActualHilbertSimpleGerms.Sigma F ζ hζ C R P H U μG hμG hR realization Ω) source.descent.cutoff) V s
  totalization : ∀ s, s ∉ Ω \ (KPContActualHilbertSimpleGerms.Sigma F ζ hζ C R P H U μG hμG hR realization Ω) → (E F ζ hζ C R P H U Ω (KPContActualHilbertSimpleGerms.Sigma F ζ hζ C R P H U μG hμG hR realization Ω) source.descent.cutoff) V s = 0
  every_germ : ∀ s₀ ∈ Ω, ∀ r : ℝ, 0 < r → Metric.ball s₀ r ⊆ Ω →
    Metric.ball s₀ r ∩ (KPContActualHilbertSimpleGerms.Sigma F ζ hζ C R P H U μG hμG hR realization Ω) ⊆ {s₀} →
    ∀ w : ℂ → Hactual, DifferentiableOn ℂ w (Metric.ball s₀ r) →
    (∀ s ∈ Metric.ball s₀ r, s ≠ s₀ → w s = (s - s₀) • (KPContActualHilbertSimpleGerms.v F ζ hζ C R P H U μG hμG hR realization ι buffer Ω f χ source) s) →
    Nonempty (ClearedNumerator F ζ hζ C R P H U μG hμG hR ι Ω f χ
      realization buffer source V s₀ r w)
  cleared_germs : ∀ s₀ ∈ Ω,
    KPSphericalL2Formula.ClearedSmoothGerm
      (fun _ : Charts => KPCuspLogShape.dimension F * 3) (fun A => A.ball)
      (chartPullback F ζ hζ C R P H U)
      (KPContSectorScalarLineAlgebra.GenuineCoveredScalars F ζ hζ level)
      (fun s => scalar ((E F ζ hζ C R P H U Ω (KPContActualHilbertSimpleGerms.Sigma F ζ hζ C R P H U μG hμG hR realization Ω) source.descent.cutoff) V s)) Ω s₀
  cleared_at_zero : 0 ∈ Ω →
    KPSphericalL2Formula.ClearedSmoothGerm
      (fun _ : Charts => KPCuspLogShape.dimension F * 3) (fun A => A.ball)
      (chartPullback F ζ hζ C R P H U)
      (KPContSectorScalarLineAlgebra.GenuineCoveredScalars F ζ hζ level)
      (fun s => scalar ((E F ζ hζ C R P H U Ω (KPContActualHilbertSimpleGerms.Sigma F ζ hζ C R P H U μG hμG hR realization Ω) source.descent.cutoff) V s)) Ω 0

theorem same_class_unique
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ level R P H)
    (u : Hactual) (Z Z' : Smooth) (hZ : Represents Z.val u) (hZ' : Represents Z'.val u) :
    Z = Z' := by
  obtain ⟨hf, hfeq⟩ := hZ
  obtain ⟨hf', hf'eq⟩ := hZ'
  haveI : (KPContSectorFixedPushforwardSupport.coveredMeasure F ζ hζ R level).IsOpenPosMeasure :=
    realization.support.covered_open_positive
  have hae : (KPContSectorLineL2Isometry.scalarRepresentative F ζ hζ level R P H Z.val).val
      =ᵐ[KPContSectorFixedPushforwardSupport.coveredMeasure F ζ hζ R level]
      (KPContSectorLineL2Isometry.scalarRepresentative F ζ hζ level R P H Z'.val).val :=
    (MeasureTheory.MemLp.toLp_eq_toLp_iff hf hf').mp (hfeq.trans hf'eq.symm)
  have hcont : Continuous
      (KPContSectorLineL2Isometry.scalarRepresentative F ζ hζ level R P H Z.val).val :=
    (KPContSectorLineL2Isometry.continuous_iff F ζ hζ level R P H Z.val).mp
      (fun i => (Z.2 i).continuous)
  have hcont' : Continuous
      (KPContSectorLineL2Isometry.scalarRepresentative F ζ hζ level R P H Z'.val).val :=
    (KPContSectorLineL2Isometry.continuous_iff F ζ hζ level R P H Z'.val).mp
      (fun i => (Z'.2 i).continuous)
  have hfun := MeasureTheory.Measure.eq_of_ae_eq hae hcont hcont'
  have hscalar : KPContSectorLineL2Isometry.scalarRepresentative F ζ hζ level R P H Z.val =
      KPContSectorLineL2Isometry.scalarRepresentative F ζ hζ level R P H Z'.val :=
    Subtype.ext hfun
  have hsymm : (KPContSectorScalarLineAlgebra.S F ζ hζ level R P H).symm Z.val =
      (KPContSectorScalarLineAlgebra.S F ζ hζ level R P H).symm Z'.val := by
    rw [← KPContSectorLineL2Isometry.scalarRepresentative_eq_symm F ζ hζ level R P H Z.val,
      ← KPContSectorLineL2Isometry.scalarRepresentative_eq_symm F ζ hζ level R P H Z'.val]
    exact hscalar
  refine Subtype.ext ?_
  have := congrArg (KPContSectorScalarLineAlgebra.S F ζ hζ level R P H) hsymm
  simpa using this

 theorem represents_smul (u : Hactual) (Z : Smooth) (hZ : Represents Z.val u) (a : ℂ) :
    Represents (a • Z).val (a • u) := by
  obtain ⟨hf, he⟩ := hZ
  have hs : (KPContSectorLineL2Isometry.scalarRepresentative F ζ hζ level R P H (a • Z).val).val =
      a • (KPContSectorLineL2Isometry.scalarRepresentative F ζ hζ level R P H Z.val).val := by
    rw [KPContSectorLineL2Isometry.scalarRepresentative_eq_symm,
      KPContSectorLineL2Isometry.scalarRepresentative_eq_symm]
    change ((KPContSectorScalarLineAlgebra.S F ζ hζ level R P H).symm (a • Z.val)).val = _
    rw [map_smul]
    rfl
  refine ⟨hs ▸ hf.const_smul a, ?_⟩
  calc
    _ = (hf.const_smul a).toLp (a • (KPContSectorLineL2Isometry.scalarRepresentative F ζ hζ level R P H Z.val).val) :=
      MemLp.toLp_congr _ _ (Filter.Eventually.of_forall (congrFun hs))
    _ = a • hf.toLp _ := MemLp.toLp_const_smul a hf
    _ = _ := by rw [he]; rfl

theorem scalar_smul (a : ℂ) (Z : Smooth) :
    KPContActualCutoffSmoothDescent.scalar F ζ hζ C R P H U (a • Z) =
      a • KPContActualCutoffSmoothDescent.scalar F ζ hζ C R P H U Z := by
  unfold KPContActualCutoffSmoothDescent.scalar
  rw [map_smul]
  rfl

theorem groupScalar_smul (a : ℂ) (Z : Smooth) :
    groupScalar F ζ hζ C R P H U (a • Z) =
      a • groupScalar F ζ hζ C R P H U Z := by
  unfold groupScalar
  rw [scalar_smul]
  rfl

theorem coefficient_smul (a : ℂ) (Z : Smooth)
    (A : KPContActualSmoothLineGluing.ChartBall F ζ hζ level R P H) :
    KPContActualSmoothLineGluing.coefficient F ζ hζ level R P H (a • Z).val A =
      a • KPContActualSmoothLineGluing.coefficient F ζ hζ level R P H Z.val A := by
  unfold KPContActualSmoothLineGluing.coefficient
  rw [KPContSectorLineL2Isometry.scalarRepresentative_eq_symm,
    KPContSectorLineL2Isometry.scalarRepresentative_eq_symm]
  change KPContActualChartRestrictionDensity.frameCoefficient F ζ hζ level R P H
      ((KPContSectorScalarLineAlgebra.S F ζ hζ level R P H).symm (a • Z.val)) A.component A.phase = _
  rw [map_smul]
  funext p
  simp only [KPContActualChartRestrictionDensity.frameCoefficient, map_smul,
    LinearEquiv.apply_symm_apply]
  obtain ⟨ε, he⟩ := Quotient.exists_rep A.phase
  rw [← he]
  simp [KPContSectorSmoothFramesSupport.phaseCoefficient,
    KPContSectorSmoothFramesSupport.liftCoefficient,
    KPContSectorSmoothFramesSupport.liftFrame,
    KPContSectorSmoothFramesSupport.phaseTransport,
    KPContActualChartRestrictionDensity.frameCoefficient,
    KPContSectorLineL2Isometry.scalarRepresentative_eq_symm, smul_eq_mul]
  ring

 theorem numerator_sub_cutoff (cutoff W : ℂ → Smooth) (s₀ s : ℂ) :
    numerator F ζ hζ C R P H U cutoff s₀ W s - (s - s₀) • cutoff s = W s := by
  unfold numerator
  abel

 theorem numerator_at_center (cutoff W : ℂ → Smooth) (s₀ : ℂ) :
    numerator F ζ hζ C R P H U cutoff s₀ W s₀ = W s₀ := by
  simp [numerator]

 theorem off_pole_difference (domain poles : Set ℂ) (cutoff V : ℂ → Smooth)
    (s : ℂ) (hs : s ∈ domain \ poles) :
    E F ζ hζ C R P H U domain poles cutoff V s - cutoff s = V s := by
  simp only [E, if_pos hs]
  abel

 theorem off_pole_section_unique (domain poles : Set ℂ) (cutoff V : ℂ → Smooth)
    (s : ℂ) (hs : s ∈ domain \ poles) (u : Hactual)
    (hv : ∀ Z : Smooth, Represents Z.val u → Z = V s)
    (Z : Smooth) (hZ : Represents (Z - cutoff s).val u) :
    Z = E F ζ hζ C R P H U domain poles cutoff V s := by
  have he := hv (Z - cutoff s) hZ
  simp only [E, if_pos hs]
  rw [← he]
  abel

 theorem numerator_punctured_of_classes
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ level R P H)
    (domain poles : Set ℂ) (cutoff V W : ℂ → Smooth) (v w : ℂ → Hactual)
    (s₀ : ℂ) (r : ℝ)
    (hball : Metric.ball s₀ r ⊆ domain)
    (hisol : Metric.ball s₀ r ∩ poles ⊆ {s₀})
    (hV : ∀ s ∈ domain \ poles, Represents (V s).val (v s))
    (hW : ∀ s ∈ Metric.ball s₀ r, Represents (W s).val (w s))
    (hclears : ∀ s ∈ Metric.ball s₀ r, s ≠ s₀ → w s = (s - s₀) • v s)
    (s : ℂ) (hs : s ∈ Metric.ball s₀ r) (hne : s ≠ s₀) :
    numerator F ζ hζ C R P H U cutoff s₀ W s =
      (s - s₀) • E F ζ hζ C R P H U domain poles cutoff V s := by
  have hsp : s ∈ domain \ poles := ⟨hball hs, fun hp => hne (hisol ⟨hs, hp⟩)⟩
  have hrep := represents_smul F ζ hζ C R P H U (v s) (V s) (hV s hsp) (s - s₀)
  have hw : W s = (s - s₀) • V s :=
    same_class_unique F ζ hζ C R P H U realization (w s) (W s)
      ((s - s₀) • V s) (hW s hs) (by rw [hclears s hs hne]; exact hrep)
  simp only [numerator, E, if_pos hsp, smul_add]
  rw [hw]

 theorem chartPullback_eqOn_coefficient (Z : Smooth) (A : Charts) :
    Set.EqOn (chartPullback F ζ hζ C R P H U A (scalar Z))
      (coefficient Z.val A) A.ball.carrier := by
  intro p hp
  have hdom : p ∈ KPContActualChartRestrictionDensity.chartDomain F ζ hζ level R P H
      A.component A.center A.chart := A.contained (Metric.ball_subset_closedBall hp)
  simp only [chartPullback, LinearMap.coe_mk, AddHom.coe_mk, dif_pos hdom]
  have he : KPContSectorLineL2Isometry.scalarRepresentative F ζ hζ level R P H Z.val =
      ((KPContSectorSmoothFramesSupport.smoothS F ζ hζ level R P H).symm Z).val := by
    rw [KPContSectorLineL2Isometry.scalarRepresentative_eq_symm]
    rfl
  unfold KPContActualSmoothLineGluing.coefficient
  rw [KPContActualChartRestrictionDensity.covered_coefficient _ _ _ _ _ _ _ _ _ _ _ _ _ hdom, he]
  rfl

private theorem chart_holomorphic_congr {n : ℕ} (B : LocalBall n)
    {O : Set ℂ} {f g : ℂ → Space n → ℂ}
    (he : ∀ s ∈ O, Set.EqOn (f s) (g s) B.carrier)
    (hf : KPCutoffSource.ChartSmoothHolomorphicOn B f O) :
    KPCutoffSource.ChartSmoothHolomorphicOn B g O := by
  have hd (l : List (Fin n)) {a b : Space n → ℂ} (hab : Set.EqOn a b B.carrier) :
      Set.EqOn (coordinateDerivativeList l a) (coordinateDerivativeList l b) B.carrier := by
    induction l with
    | nil => exact hab
    | cons i l ih =>
      intro x hx
      change fderiv ℝ (coordinateDerivativeList l a) x (EuclideanSpace.single i 1) =
        fderiv ℝ (coordinateDerivativeList l b) x (EuclideanSpace.single i 1)
      have heq := Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hx) ih
      rw [heq.fderiv_eq]
  refine ⟨fun s hs => (hf.1 s hs).congr (he s hs).symm, ?_⟩
  intro K hK hKB m
  obtain ⟨j,hj,hje⟩ := hf.2 K hK hKB m
  refine ⟨j,hj,?_⟩
  intro s hs α x
  rw [hje s hs α x]
  exact hd α.directions (he s hs) (hKB x.property)

 theorem taylorData_cleared_germ {O : Set ℂ} (Z E : ℂ → Smooth) (s₀ : ℂ) (r : ℝ)
    (hr : 0 < r) (hball : Metric.ball s₀ r ⊆ O)
    (hZ : SmoothTaylorData F ζ hζ C R P H U (Metric.ball s₀ r) Z)
    (he : ∀ s ∈ Metric.ball s₀ r, s ≠ s₀ → Z s = (s - s₀) • E s) :
    KPSphericalL2Formula.ClearedSmoothGerm
      (fun _ : Charts => KPCuspLogShape.dimension F * 3) (fun A => A.ball)
      (chartPullback F ζ hζ C R P H U)
      (KPContSectorScalarLineAlgebra.GenuineCoveredScalars F ζ hζ level)
      (fun s => scalar (E s)) O s₀ := by
  refine ⟨r,hr,hball,fun s => scalar (Z s),?_,?_,?_⟩
  · intro s hs
    exact ((KPContSectorSmoothFramesSupport.smoothS F ζ hζ level R P H).symm (Z s)).val.property
  · intro A
    exact chart_holomorphic_congr A.ball
      (fun s hs => (chartPullback_eqOn_coefficient F ζ hζ C R P H U (Z s) A).symm)
      (hZ.holomorphic A)
  · intro s hs hne
    change scalar (Z s) = (s - s₀) • scalar (E s)
    rw [he s hs hne, scalar_smul]

def clearedNumerator_of_promoted
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ level R P H)
    (buffer : KPContActualCollarBuffer.CollarBuffer F ζ hζ level R P H T)
    (source : KPContActualAllCuspSource.Source F ζ hζ C R P H U ι buffer Ω f χ)
    (V : ℂ → Smooth)
    (hV : ∀ s ∈ Ω \ KPContActualHilbertSimpleGerms.Sigma F ζ hζ C R P H U μG hμG hR realization Ω,
      Represents (V s).val (KPContActualHilbertSimpleGerms.v F ζ hζ C R P H U μG hμG hR realization ι buffer Ω f χ source s))
    (s₀ : ℂ) (r : ℝ) (hball : Metric.ball s₀ r ⊆ Ω)
    (hisol : Metric.ball s₀ r ∩ KPContActualHilbertSimpleGerms.Sigma F ζ hζ C R P H U μG hμG hR realization Ω ⊆ {s₀})
    (w : ℂ → Hactual) (W : ℂ → Smooth)
    (hW : ∀ s ∈ Metric.ball s₀ r, Represents (W s).val (w s))
    (hhol : KPContActualSmoothLineGluing.HolomorphicData F ζ hζ level R P H (Metric.ball s₀ r) w W)
    (hdata : SmoothTaylorData F ζ hζ C R P H U (Metric.ball s₀ r)
      (numerator F ζ hζ C R P H U source.descent.cutoff s₀ W))
    (hclears : ∀ s ∈ Metric.ball s₀ r, s ≠ s₀ → w s = (s - s₀) •
      KPContActualHilbertSimpleGerms.v F ζ hζ C R P H U μG hμG hR realization ι buffer Ω f χ source s) :
    ClearedNumerator F ζ hζ C R P H U μG hμG hR ι Ω f χ realization buffer source V s₀ r w := by
  have he : ∀ s ∈ Metric.ball s₀ r, s ≠ s₀ →
      numerator F ζ hζ C R P H U source.descent.cutoff s₀ W s =
      (s - s₀) • E F ζ hζ C R P H U Ω
        (KPContActualHilbertSimpleGerms.Sigma F ζ hζ C R P H U μG hμG hR realization Ω)
        source.descent.cutoff V s :=
    numerator_punctured_of_classes F ζ hζ C R P H U realization Ω _ _ V W _ w
      s₀ r hball hisol hV hW hclears
  refine ⟨W, hW, ?_, hhol, hdata, he, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs Z hZ
    exact same_class_unique F ζ hζ C R P H U realization (w s) Z (W s) hZ (hW s hs)
  · intro s hs hne
    rw [he s hs hne, scalar_smul]
  · intro s hs hne A
    rw [he s hs hne, coefficient_smul]
    exact fun _ _ => rfl
  · intro s hs hne
    rw [he s hs hne, groupScalar_smul]
  · intro s hs
    rw [numerator_sub_cutoff]
    exact hW s hs
  · intro hzero
    subst s₀
    constructor
    · intro s hs hne
      simpa using he s hs hne
    · intro s hs
      rw [show numerator F ζ hζ C R P H U source.descent.cutoff 0 W s - s • source.descent.cutoff s = W s by
        simpa using numerator_sub_cutoff F ζ hζ C R P H U source.descent.cutoff W 0 s]
      exact ⟨rfl, hW s hs⟩

theorem glue_promotions
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ level R P H)
    (O : Set ℂ) (hO : IsOpen O) (u : ℂ → Hactual)
    (hp : ∀ A : Charts, Nonempty (KPContActualLocalSolutionFamily.Promotion
      F ζ hζ level R P H A.component A.center A.chart A.phase A.ball A.contained O u)) :
    ∃ W : ℂ → Smooth,
      (∀ s ∈ O, Represents (W s).val (u s)) ∧
      (∀ s ∈ O, ∀ Z : Smooth, Represents Z.val (u s) → Z = W s) ∧
      KPContActualSmoothLineGluing.HolomorphicData F ζ hζ level R P H O u W := by
  let p := fun A : Charts => Classical.choice (hp A)
  let locals : KPContActualSmoothLineGluing.LocalRepresentatives F ζ hζ level R P H O u :=
    ⟨fun A => (p A).representative,
      fun A s hs => (p A).smooth s hs,
      fun A s hs => (p A).represents s hs⟩
  have hg := kp_cont_actual_smooth_line_gluing F ζ hζ level R P H realization
  obtain ⟨glued⟩ := hg.gluing O hO u locals
  refine ⟨glued.representative, glued.represents, ?_, ?_⟩
  · intro s hs Z hZ
    exact same_class_unique F ζ hζ C R P H U realization (u s) Z
      (glued.representative s) hZ (glued.represents s hs)
  · apply hg.promotion O hO u locals glued
    intro A
    exact ⟨p A, fun s hs _ _ => rfl⟩

 def sectionLocal (Z : Smooth) (A : Charts) :
    KPContActualSphericalRightFieldIdentification.LocalSection
      F ζ hζ level R P H A.component A.center A.chart := by
  refine ⟨ KPContSectorSmoothFramesSupport.liftCoefficient F ζ hζ level R P H Z.val A.component, ?_, ?_⟩
  ·
    exact (Z.property A.component).contDiffOn
  ·
    intro σ x hx
    exact (KPContSectorSmoothFramesSupport.liftCoefficient_transition F ζ hζ level R P H Z.val
      A.component σ.val x).1

 theorem sectionLocal_coefficient (Z : Smooth) (A : Charts) :
    KPContActualLocalSolutionFamily.localFrameCoefficient F ζ hζ level R P H
      (sectionLocal F ζ hζ C R P H U Z A) A.phase = KPContActualSmoothLineGluing.coefficient F ζ hζ level R P H Z.val A := by
  unfold KPContActualLocalSolutionFamily.localFrameCoefficient
    KPContActualSmoothLineGluing.coefficient KPContActualChartRestrictionDensity.frameCoefficient
  rw [KPContSectorLineL2Isometry.scalarRepresentative_eq_symm]
  simp only [LinearEquiv.apply_symm_apply]
  rfl

theorem actual_off_pole_isOpen
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ level R P H)
    (buffer : KPContActualCollarBuffer.CollarBuffer F ζ hζ level R P H T)
    (source : KPContActualAllCuspSource.Source F ζ hζ C R P H U ι buffer Ω f χ)
    (h : KPContActualHilbertSimpleGerms.Properties F ζ hζ C R P H U μG hμG hR
      realization ι buffer Ω f χ source) :
    IsOpen (Ω \ KPContActualHilbertSimpleGerms.Sigma F ζ hζ C R P H U μG hμG hR realization Ω) := by
  apply Metric.isOpen_iff.mpr
  intro s hs
  obtain ⟨r,hr,hball,hisol,_⟩ := h.simple_germs s hs.1
  refine ⟨r,hr,?_⟩
  intro z hz
  refine ⟨hball hz,?_⟩
  intro hzp
  have he : z = s := hisol ⟨hz,hzp⟩
  exact hs.2 (he ▸ hzp)

 theorem cleared_germs_of_every_germ
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ level R P H)
    (buffer : KPContActualCollarBuffer.CollarBuffer F ζ hζ level R P H T)
    (source : KPContActualAllCuspSource.Source F ζ hζ C R P H U ι buffer Ω f χ)
    (V : ℂ → Smooth)
    (h : KPContActualHilbertSimpleGerms.Properties F ζ hζ C R P H U μG hμG hR
      realization ι buffer Ω f χ source)
    (hN : ∀ s₀ ∈ Ω, ∀ r : ℝ, 0 < r → Metric.ball s₀ r ⊆ Ω →
      Metric.ball s₀ r ∩ KPContActualHilbertSimpleGerms.Sigma F ζ hζ C R P H U μG hμG hR realization Ω ⊆ {s₀} →
      ∀ w : ℂ → Hactual, DifferentiableOn ℂ w (Metric.ball s₀ r) →
      (∀ s ∈ Metric.ball s₀ r, s ≠ s₀ → w s = (s - s₀) •
        KPContActualHilbertSimpleGerms.v F ζ hζ C R P H U μG hμG hR realization ι buffer Ω f χ source s) →
      Nonempty (ClearedNumerator F ζ hζ C R P H U μG hμG hR ι Ω f χ
        realization buffer source V s₀ r w)) :
    ∀ s₀ ∈ Ω, KPSphericalL2Formula.ClearedSmoothGerm
      (fun _ : Charts => KPCuspLogShape.dimension F * 3) (fun A => A.ball)
      (chartPullback F ζ hζ C R P H U)
      (KPContSectorScalarLineAlgebra.GenuineCoveredScalars F ζ hζ level)
      (fun s => scalar (E F ζ hζ C R P H U Ω
        (KPContActualHilbertSimpleGerms.Sigma F ζ hζ C R P H U μG hμG hR realization Ω)
        source.descent.cutoff V s)) Ω s₀ := by
  intro s₀ hs₀
  obtain ⟨r,hr,hball,hisol,w,hw,hclear,_⟩ := h.simple_germs s₀ hs₀
  obtain ⟨N⟩ := hN s₀ hs₀ r hr hball hisol w hw hclear
  exact taylorData_cleared_germ F ζ hζ C R P H U _ _ s₀ r hr hball
    N.numerator_data N.punctured_sections

local notation "a" => KPContinuation.spectralCoordinate ((Module.finrank ℚ F / 2 : ℕ) : ℤ)

 theorem v_holomorphic_off_poles
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ level R P H)
    (buffer : KPContActualCollarBuffer.CollarBuffer F ζ hζ level R P H T)
    (source : KPContActualAllCuspSource.Source F ζ hζ C R P H U ι buffer Ω f χ)
    (hΩ : Ω ⊆ KPContinuation.spectralDomain) (hopen : IsOpen Ω) :
    DifferentiableOn ℂ
      (KPContActualHilbertSimpleGerms.v F ζ hζ C R P H U μG hμG hR realization ι buffer Ω f χ source)
      (Ω \ KPContActualHilbertSimpleGerms.Sigma F ζ hζ C R P H U μG hμG hR realization Ω) := by
  have hspec := kp_cont_actual_sector_resolvent_specialization F ζ hζ μG hμG level R hR P H realization
  haveI : NumberField.IsTotallyComplex F := NumberField.nrRealPlaces_eq_zero_iff.mp H.totallyComplex
  have hfin : Module.finrank ℚ F = 2 * NumberField.InfinitePlace.nrComplexPlaces F :=
    NumberField.IsTotallyComplex.finrank F
  have hnat : (Module.finrank ℚ F / 2 : ℕ) = NumberField.InfinitePlace.nrComplexPlaces F := by
    rw [hfin]; omega
  have hdeq : ((Module.finrank ℚ F / 2 : ℕ) : ℝ) = (Module.finrank ℚ F : ℝ) / 2 := by
    rw [hnat, hfin]; push_cast; ring
  have hdZ : (0 : ℤ) < ((Module.finrank ℚ F / 2 : ℕ) : ℤ) := by
    have hpos : 0 < Module.finrank ℚ F := Module.finrank_pos
    exact_mod_cast (show 0 < Module.finrank ℚ F / 2 by omega)
  have ha : AnalyticOnNhd ℂ a Set.univ := by
    unfold KPContinuation.spectralCoordinate
    fun_prop
  intro s hs
  have hz : a s ∈ KPBelowThresholdResolvent.domain ((Module.finrank ℚ F : ℝ) / 2) \
      KPBelowThresholdResolvent.poleSet
        (KPContActualSectorFriedrichsSynthesis.Δ_U F ζ hζ level R P H μG hμG hR realization)
        ((Module.finrank ℚ F : ℝ) / 2) := by
    refine ⟨?_, ?_⟩
    · have hh := KPContinuation.spectralCoordinate_avoids_thresholdRay _ hdZ
        (Set.mem_image_of_mem _ (hΩ hs.1))
      intro hp
      obtain ⟨μ, hμ, heq⟩ := hp
      apply hh
      change (a s).im = 0 ∧ (((Module.finrank ℚ F / 2 : ℕ) : ℤ) : ℝ) ≤ (a s).re
      rw [← heq]
      simp only [Int.cast_natCast, Complex.ofReal_im, Complex.ofReal_re, hdeq]
      exact ⟨trivial, hμ⟩
    · intro hp
      apply hs.2
      exact ⟨hs.1, by simpa only [hdeq] using hp⟩
  have hA := (hspec.norm_holomorphic_off_poles (a s) hz).comp (ha s (Set.mem_univ s))
  have hh := source.hilbert_holomorphic.analyticAt (hopen.mem_nhds hs.1)
  have hv := ((ContinuousLinearMap.analyticAt_bilinear
      (ContinuousLinearMap.id ℂ (Hactual →L[ℂ] Hactual))
      (KPContActualSectorResolventSpecialization.R_U F ζ hζ level R P H μG hμG hR realization (a s), source.h s)).comp₂ hA hh).neg
  have he : (fun z => -(KPContActualSectorResolventSpecialization.R_U F ζ hζ level R P H μG hμG hR realization (a z) (source.h z))) =
      KPContActualHilbertSimpleGerms.v F ζ hζ C R P H U μG hμG hR realization ι buffer Ω f χ source := by
    funext z
    rw [hspec.resolvent_exact]
    rfl
  rw [← he]
  exact hv.differentiableAt.differentiableWithinAt

private theorem chart_smul {n : ℕ} (B : LocalBall n) {O : Set ℂ}
    (q : ℂ → ℂ) (hq : DifferentiableOn ℂ q O) (g : ℂ → Space n → ℂ)
    (hg : KPCutoffSource.ChartSmoothHolomorphicOn B g O) :
    KPCutoffSource.ChartSmoothHolomorphicOn B (fun s => q s • g s) O := by
  refine ⟨fun s hs => (hg.1 s hs).const_smul (q s), ?_⟩
  intro K hK hKB m
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨j,hj,hje⟩ := hg.2 K hK hKB m
  refine ⟨fun s => q s • j s, hq.smul hj, ?_⟩
  intro s hs α x
  change q s * j s α x = _
  rw [hje s hs α x]
  exact (congrFun (KPContLocalHolomorphyUpgrade.CauchyAssembly.finite_coordinate_derivative_const_mul
    α.directions (q s) (g s)) x).symm

private theorem sobolev_smul {n : ℕ} (B : LocalBall n) {O : Set ℂ}
    (q : ℂ → ℂ) (hq : DifferentiableOn ℂ q O) (g : ℂ → Space n → ℂ)
    (hg : KPCutoffSource.ChartSobolevHolomorphicOn B g O) :
    KPCutoffSource.ChartSobolevHolomorphicOn B (fun s => q s • g s) O := by
  intro k
  obtain ⟨v,hv,hve⟩ := hg k
  refine ⟨fun s => q s • v s, hq.smul hv, ?_⟩
  intro s hs α
  have hd : coordinateDerivative α (q s • g s) = q s • coordinateDerivative α (g s) :=
    KPContLocalHolomorphyUpgrade.CauchyAssembly.finite_coordinate_derivative_const_mul α.directions (q s) (g s)
  refine ⟨hd ▸ (hve s hs α).1.const_smul (q s), ?_⟩
  rw [hd]
  filter_upwards [Lp.coeFn_smul (q s) (v s α), (hve s hs α).2] with x hx he
  exact hx.trans (congrArg (fun z : ℂ => q s • z) he)

 theorem source_class_restriction
    (buffer : KPContActualCollarBuffer.CollarBuffer F ζ hζ level R P H T)
    (source : KPContActualAllCuspSource.Source F ζ hζ C R P H U ι buffer Ω f χ)
    (A : Charts) (s : ℂ) (hs : s ∈ Ω) :
    (fun p => KPContActualChartRestrictionDensity.restriction F ζ hζ level R P H
      A.component A.center A.chart A.phase A.ball A.contained (source.h s) p) =ᵐ[volume.restrict A.ball.carrier]
      coefficient (source.descent.commutator s).val A := by
  obtain ⟨g,hg,he,hsec⟩ := source.line_representative s hs
  have hc : KPContSectorLineL2Isometry.scalarRepresentative F ζ hζ level R P H
      (source.descent.commutator s).val = g.val := by
    rw [← hsec, KPContSectorLineL2Isometry.scalarRepresentative_eq_symm]
    simp
  unfold KPContActualSmoothLineGluing.coefficient
  rw [hc]
  exact KPContActualChartRestrictionDensity.restriction_representative F ζ hζ level R P H
    A.component A.center A.chart A.phase A.ball A.contained (source.h s) g he

 theorem source_holomorphic_coefficient
    (buffer : KPContActualCollarBuffer.CollarBuffer F ζ hζ level R P H T)
    (source : KPContActualAllCuspSource.Source F ζ hζ C R P H U ι buffer Ω f χ)
    (A : Charts) :
    KPCutoffSource.ChartSmoothHolomorphicOn A.ball
      (fun s => coefficient (source.descent.commutator s).val A) Ω ∧
    KPCutoffSource.ChartSobolevHolomorphicOn A.ball
      (fun s => coefficient (source.descent.commutator s).val A) Ω := by
  have hh := (source.local_holomorphy A.component A.center A.chart A.phase A.ball A.contained).2
  have hcoef (w : Smooth) : KPContActualAllCuspSource.chartCoefficient F ζ hζ C R P H U w A.component A.phase = coefficient w.val A := by
    unfold KPContActualAllCuspSource.chartCoefficient KPContActualSmoothLineGluing.coefficient
    rw [KPContSectorLineL2Isometry.scalarRepresentative_eq_symm]
    rfl
  simpa only [hcoef] using hh

 theorem source_solution_promotions
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ level R P H)
    (buffer : KPContActualCollarBuffer.CollarBuffer F ζ hζ level R P H T)
    (source : KPContActualAllCuspSource.Source F ζ hζ C R P H U ι buffer Ω f χ)
    (O : Set ℂ) (hO : IsOpen O) (hOΩ : O ⊆ Ω)
    (u : ℂ → Hactual) (hu : DifferentiableOn ℂ u O)
    (q : ℂ → ℂ) (hq : DifferentiableOn ℂ q O)
    (hdom : ∀ s ∈ O, u s ∈ (KPContActualSectorFriedrichsSynthesis.Δ_U F ζ hζ level R P H μG hμG hR realization).domain)
    (heq : ∀ s (hs : s ∈ O),
      (KPContActualSectorFriedrichsSynthesis.Δ_U F ζ hζ level R P H μG hμG hR realization) ⟨u s,hdom s hs⟩ - a s • u s = q s • source.h s) :
    ∀ A : Charts, Nonempty (KPContActualLocalSolutionFamily.Promotion
      F ζ hζ level R P H A.component A.center A.chart A.phase A.ball A.contained O u) := by
  intro A
  have ha : DifferentiableOn ℂ a O := by
    unfold KPContinuation.spectralCoordinate
    fun_prop
  let forcing := fun s => sectionLocal F ζ hζ C R P H U (q s • source.descent.commutator s) A
  have hf : (fun s => KPContActualLocalSolutionFamily.localFrameCoefficient F ζ hζ level R P H (forcing s) A.phase) =
      fun s => q s • coefficient (source.descent.commutator s).val A := by
    funext s
    rw [sectionLocal_coefficient, coefficient_smul]
  refine kp_cont_actual_local_solution_family F ζ hζ level R P H μG hμG hR realization
    A.component A.center A.chart A.phase A.ball A.contained O hO a ha u hu forcing
    ?_ ?_ hdom ?_
  · rw [hf]
    exact chart_smul A.ball q hq _ ⟨fun s hs => ((source_holomorphic_coefficient F ζ hζ C R P H U ι Ω f χ buffer source A).1.1 s (hOΩ hs)),
      fun K hK hKB m => by
        obtain ⟨j,hj,hje⟩ := (source_holomorphic_coefficient F ζ hζ C R P H U ι Ω f χ buffer source A).1.2 K hK hKB m
        exact ⟨j,hj.mono hOΩ,fun s hs => hje s (hOΩ hs)⟩⟩
  · intro B hBA
    let AB : Charts := ⟨A.component, A.center, A.chart, A.phase, B,
      hBA.trans (Metric.ball_subset_closedBall.trans A.contained)⟩
    have hh := (source_holomorphic_coefficient F ζ hζ C R P H U ι Ω f χ buffer source AB).2
    rw [hf]
    apply sobolev_smul B q hq
    intro k
    obtain ⟨v,hv,hve⟩ := hh k
    exact ⟨v,hv.mono hOΩ,fun s hs => hve s (hOΩ hs)⟩
  · intro s hs
    rw [congrFun hf s, heq s hs, map_smul]
    symm
    filter_upwards [Lp.coeFn_smul (q s) (KPContActualChartRestrictionDensity.restriction F ζ hζ level R P H
      A.component A.center A.chart A.phase A.ball A.contained (source.h s)),
      source_class_restriction F ζ hζ C R P H U ι Ω f χ buffer source A s (hOΩ hs)] with p hp he
    exact hp.trans (congrArg (fun z : ℂ => q s • z) he)

namespace ChartSeriesBridge
open KPContActualSphericalRightFieldIdentification KPContSectorSmoothFramesSupport
open KPContSectorQuotientRelationsComparison KPContSectorLineL2Isometry
open KPContActualCommonDiskRightHolomorphy KPContSectorScalarLineAlgebra
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}

 lemma tensor_lifted_smooth (D : GroupChart F ζ hζ U R P H)
    (w : smoothSections F ζ hζ U R P H) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => lift F ζ hζ U R P H w.val (D.groupLift x)) D.T.carrier := by
  have he : S F ζ hζ U R P H (scalarRepresentative F ζ hζ U R P H w.val) = w.val :=
    (S F ζ hζ U R P H).apply_symm_apply w.val
  have hs := D.frame_smooth.mul
    ((w.property D.component).comp (baseCoordinates F).contDiff |>.contDiffOn |>.comp D.π_smooth
      (fun _ _ => Set.mem_univ _))
  apply hs.congr
  intro x hx
  simpa only [lift, he, KPContRightJets.scalarLift, Function.comp_apply] using D.global_scalar_pullback
    (scalarRepresentative F ζ hζ U R P H w.val) x hx

private lemma tensor_combination_smooth {m b : ℕ} (T : KPContLocalNorm.LocalBall m)
    (fields : Fin b → KPContLocalNorm.Space m → KPContLocalNorm.Space m)
    (hf : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fields i) T.carrier)
    (terms : List (ℂ × List (Fin b))) (f : KPContLocalNorm.Space m → ℂ)
    (hs : ContDiffOn ℝ (⊤ : ℕ∞) f T.carrier) :
    ContDiffOn ℝ (⊤ : ℕ∞) (KPContRightJets.rightCombination fields terms f) T.carrier := by
  have hw (w : List (Fin b)) : ContDiffOn ℝ (⊤ : ℕ∞) (KPContRightJets.rightWord fields w f) T.carrier := by
    induction w with
    | nil => exact hs
    | cons i w ih => exact (ih.fderiv_of_isOpen Metric.isOpen_ball (by simp)).clm_apply (hf i)
  induction terms with
  | nil => exact contDiffOn_const
  | cons t ts ih => exact (contDiffOn_const.mul (hw t.2)).add ih

private lemma tensor_combination_identification (D : GroupChart F ζ hζ U R P H)
    (terms : Combination F) (w : smoothSections F ζ hζ U R P H)
    (x : KPContLocalNorm.Space (groupDimension F)) (hx : x ∈ D.T.carrier) :
    rightCombination F ζ hζ terms (lift F ζ hζ U R P H w.val) (D.groupLift x) =
    KPContRightJets.rightCombination D.fields terms
      (fun y => lift F ζ hζ U R P H w.val (D.groupLift y)) x := by
  unfold rightCombination KPContRightJets.rightCombination
  congr 1
  apply List.map_congr_left
  intro t ht
  rw [D.identification.right_iteration _ (tensor_lifted_smooth D w) t.2 x hx]

private lemma tensor_right_holomorphic
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H)
    (O : Set ℂ) (hO : IsOpen O)
    (u : ℂ → KPContSectorClosedLpSubspace.H F ζ hζ R U)
    (W : ℂ → smoothSections F ζ hζ U R P H)
    (hdisks : ∀ c ρ, 0 < ρ → Metric.closedBall c ρ ⊆ O →
      ∃ b : ℕ → smoothSections F ζ hζ U R P H,
        CoherentSeries F ζ hζ U R P H W b c ρ)
    (D : GroupChart F ζ hζ U R P H) :
    KPClearedResolvent.RightSmoothHolomorphicOn D.T D.fields
      (fun s x => lift F ζ hζ U R P H (W s).val (D.groupLift x)) O := by
  classical
  have hs := fun s => tensor_lifted_smooth D (W s)
  refine ⟨fun s _ => hs s, ?_⟩
  intro K hK hKT terms
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let j : ℂ → C(K, ℂ) := fun s =>
    ⟨fun x => KPContRightJets.rightCombination D.fields terms
      (fun y => lift F ζ hζ U R P H (W s).val (D.groupLift y)) x,
      ((tensor_combination_smooth D.T D.fields D.fields_smooth_actual terms _ (hs s)).continuousOn.mono hKT).restrict⟩
  refine ⟨j, ?_, fun _ _ _ => rfl⟩
  intro s₀ hs₀
  obtain ⟨ρ, hρ, hρO⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hO.mem_nhds hs₀)
  obtain ⟨b, hb⟩ := hdisks s₀ ρ hρ hρO
  let C := D.groupLift '' K
  have hC : IsCompact C := hK.image_of_continuousOn (D.groupLift_continuous.mono hKT)
  have hp := kp_cont_actual_common_disk_right_holomorphy F ζ hζ U R P H
    realization O hO W b s₀ ρ hρ (Set.Subset.trans Metric.ball_subset_closedBall hρO) hb C hC terms
  letI : CompactSpace C := isCompact_iff_compactSpace.mp hC
  obtain ⟨f, co, hf, _, hfd, _, _⟩ := hp.2.2
  let e : C(K, C) := ⟨fun x => ⟨D.groupLift x, ⟨x, x.property, rfl⟩⟩,
    ((D.groupLift_continuous.mono hKT).restrict).subtype_mk _⟩

  let L := ContinuousMap.compCLM ℂ ℂ e
  have heq : Set.EqOn j (fun s => L (f s)) (Metric.ball s₀ ρ) := by
    intro s hsball
    apply ContinuousMap.ext
    intro x
    change KPContRightJets.rightCombination D.fields terms
      (fun y => lift F ζ hζ U R P H (W s).val (D.groupLift y)) x = f s (e x)
    rw [hf s hsball (e x)]
    exact (tensor_combination_identification D terms (W s) x (hKT x.property)).symm
  have hd : DifferentiableOn ℂ (fun s => L (f s)) (Metric.ball s₀ ρ) :=
    L.differentiable.comp_differentiableOn hfd
  exact (hd.congr heq).differentiableAt
    (Metric.isOpen_ball.mem_nhds (by simpa using hρ)) |>.differentiableWithinAt

end ChartSeriesBridge

 theorem smoothTaylorData_of_chart_series
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ level R P H)
    (O : Set ℂ) (hO : IsOpen O) (W : ℂ → Smooth)
    (hhol : ∀ A : Charts, KPCutoffSource.ChartSmoothHolomorphicOn A.ball
      (fun s => coefficient (W s).val A) O)
    (hdisk : ∀ c ρ, 0 < ρ → Metric.closedBall c ρ ⊆ O →
      ∃ b : ℕ → Smooth, ∀ A : Charts, SmoothPowerSeriesOn A.ball c ρ
        (fun j => coefficient (b j).val A) (fun s => coefficient (W s).val A)) :
    SmoothTaylorData F ζ hζ C R P H U O W := by
  refine ⟨hhol, ?_, ?_⟩
  · intro D
    have hs := ChartSeriesBridge.tensor_right_holomorphic realization O hO (fun _ => 0) W hdisk D
    exact hs
  · intro c ρ hρ hclosed
    obtain ⟨b,hb⟩ := hdisk c ρ hρ hclosed
    refine ⟨b,hb,?_⟩
    intro D K hK hKT terms r' hr' hr'ρ ε hε
    have hC := hK.image_of_continuousOn (D.groupLift_continuous.mono hKT)
    have hp := kp_cont_actual_common_disk_right_holomorphy F ζ hζ level R P H
      realization O hO W b c ρ hρ (Metric.ball_subset_closedBall.trans hclosed) hb
      (D.groupLift '' K) hC terms
    obtain ⟨N,hN⟩ := hp.2.1 r' hr' hr'ρ ε hε
    exact ⟨N,fun M hM s hs x hx => hN M hM s hs (D.groupLift x) ⟨x,hx,rfl⟩⟩

 theorem coefficient_add (Z Z' : Smooth) (A : Charts) :
    coefficient (Z + Z').val A = coefficient Z.val A + coefficient Z'.val A := by
  unfold KPContActualSmoothLineGluing.coefficient
  rw [KPContSectorLineL2Isometry.scalarRepresentative_eq_symm,
    KPContSectorLineL2Isometry.scalarRepresentative_eq_symm,
    KPContSectorLineL2Isometry.scalarRepresentative_eq_symm]
  change KPContActualChartRestrictionDensity.frameCoefficient F ζ hζ level R P H
    ((KPContSectorScalarLineAlgebra.S F ζ hζ level R P H).symm (Z.val + Z'.val)) A.component A.phase = _
  rw [map_add]
  funext p
  obtain ⟨ε,he⟩ := Quotient.exists_rep A.phase
  rw [← he]
  simp [KPContActualChartRestrictionDensity.frameCoefficient,
    KPContSectorSmoothFramesSupport.phaseCoefficient, KPContSectorSmoothFramesSupport.liftCoefficient,
    KPContSectorSmoothFramesSupport.phaseTransport, KPContSectorSmoothFramesSupport.liftFrame, mul_add]

 theorem coefficient_sum {I : Type*} (t : Finset I) (Z : I → Smooth) (A : Charts) :
    coefficient (∑ i ∈ t, Z i).val A = ∑ i ∈ t, coefficient (Z i).val A := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have he := coefficient_smul F ζ hζ C R P H U 0 (0 : Smooth) A
    simpa using he
  | @insert i t hi ih => rw [Finset.sum_insert hi, coefficient_add, ih, Finset.sum_insert hi]

private theorem derivative_add {n : ℕ} (B : LocalBall n)
    {f g : Space n → ℂ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f B.carrier)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g B.carrier) (l : List (Fin n)) :
    Set.EqOn (coordinateDerivativeList l (f + g))
      (coordinateDerivativeList l f + coordinateDerivativeList l g) B.carrier := by
  induction l with
  | nil => exact fun _ _ => rfl
  | cons i l ih =>
    intro x hx
    have he : coordinateDerivativeList l (f + g) =ᶠ[𝓝 x]
        coordinateDerivativeList l f + coordinateDerivativeList l g :=
      Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hx) ih
    change fderiv ℝ (coordinateDerivativeList l (f + g)) x (EuclideanSpace.single i 1) = _
    rw [he.fderiv_eq, fderiv_add]
    · rfl
    · exact ((KPContLocalHolomorphyUpgrade.CauchyAssembly.finite_coordinate_derivative_smooth B hf l).contDiffAt
        (Metric.isOpen_ball.mem_nhds hx)).differentiableAt (by simp)
    · exact ((KPContLocalHolomorphyUpgrade.CauchyAssembly.finite_coordinate_derivative_smooth B hg l).contDiffAt
        (Metric.isOpen_ball.mem_nhds hx)).differentiableAt (by simp)

private theorem chart_add {n : ℕ} (B : LocalBall n) {O : Set ℂ} {f g : ℂ → Space n → ℂ}
    (hf : KPCutoffSource.ChartSmoothHolomorphicOn B f O)
    (hg : KPCutoffSource.ChartSmoothHolomorphicOn B g O) :
    KPCutoffSource.ChartSmoothHolomorphicOn B (fun s => f s + g s) O := by
  refine ⟨fun s hs => (hf.1 s hs).add (hg.1 s hs), ?_⟩
  intro K hK hKB m
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨j,hj,hje⟩ := hf.2 K hK hKB m
  obtain ⟨k,hk,hke⟩ := hg.2 K hK hKB m
  refine ⟨fun s => j s + k s, hj.add hk, ?_⟩
  intro s hs α x
  change j s α x + k s α x = _
  rw [hje s hs α x, hke s hs α x]
  exact (derivative_add B (hf.1 s hs) (hg.1 s hs) α.directions (hKB x.property)).symm

private theorem series_add {n : ℕ} (B : LocalBall n) (c : ℂ) (ρ : ℝ)
    {b d : ℕ → Space n → ℂ} {f g : ℂ → Space n → ℂ}
    (hb : SmoothPowerSeriesOn B c ρ b f) (hd : SmoothPowerSeriesOn B c ρ d g) :
    SmoothPowerSeriesOn B c ρ (fun j => b j + d j) (fun s => f s + g s) := by
  refine ⟨fun j => (hb.1 j).add (hd.1 j), fun s hs => (hb.2.1 s hs).add (hd.2.1 s hs), ?_⟩
  intro K hK hKB m r hr hrρ ε hε
  obtain ⟨N,hN⟩ := hb.2.2 K hK hKB m r hr hrρ (ε/2) (by positivity)
  obtain ⟨M,hM⟩ := hd.2.2 K hK hKB m r hr hrρ (ε/2) (by positivity)
  refine ⟨max N M,?_⟩
  intro L hL s hs α x
  have hsb : s ∈ Metric.ball c ρ := Metric.closedBall_subset_ball hrρ hs
  have he : (fun y => (∑ j ∈ Finset.range L, (s-c)^j * (b j + d j) y) - (f s + g s) y) =
      (fun y => (∑ j ∈ Finset.range L, (s-c)^j * b j y) - f s y) +
      (fun y => (∑ j ∈ Finset.range L, (s-c)^j * d j y) - g s y) := by
    funext y
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  rw [he]
  have hc1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => (∑ j ∈ Finset.range L, (s-c)^j * b j y) - f s y) B.carrier :=
    (ContDiffOn.sum fun j _ => contDiffOn_const.mul (hb.1 j)).sub (hb.2.1 s hsb)
  have hc2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => (∑ j ∈ Finset.range L, (s-c)^j * d j y) - g s y) B.carrier :=
    (ContDiffOn.sum fun j _ => contDiffOn_const.mul (hd.1 j)).sub (hd.2.1 s hsb)
  simp only [coordinateDerivative]
  rw [derivative_add B hc1 hc2 α.directions (hKB x.property)]
  exact (norm_add_le _ _).trans_lt (by
    have h1 := hN L (le_trans (le_max_left _ _) hL) s hs α x
    have h2 := hM L (le_trans (le_max_right _ _) hL) s hs α x
    simp only [coordinateDerivative] at h1 h2
    linarith)

set_option maxHeartbeats 1000000 in
 theorem numerator_smoothTaylorData
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ level R P H)
    (buffer : KPContActualCollarBuffer.CollarBuffer F ζ hζ level R P H T)
    (source : KPContActualAllCuspSource.Source F ζ hζ C R P H U ι buffer Ω f χ)
    (hΩ : IsOpen Ω) (O : Set ℂ) (hO : IsOpen O) (hOΩ : O ⊆ Ω)
    (s₀ : ℂ) (W : ℂ → Smooth) (hW : SmoothTaylorData F ζ hζ C R P H U O W) :
    SmoothTaylorData F ζ hζ C R P H U O
      (numerator F ζ hζ C R P H U source.descent.cutoff s₀ W) := by
  have hC : ∀ A : Charts, KPCutoffSource.ChartSmoothHolomorphicOn A.ball
      (fun s => coefficient (source.descent.cutoff s).val A) Ω := by
    intro A
    have hh := (source.local_holomorphy A.component A.center A.chart A.phase A.ball A.contained).1
    have hcoef (w : Smooth) : KPContActualAllCuspSource.chartCoefficient F ζ hζ C R P H U w A.component A.phase = coefficient w.val A := by
      unfold KPContActualAllCuspSource.chartCoefficient KPContActualSmoothLineGluing.coefficient
      rw [KPContSectorLineL2Isometry.scalarRepresentative_eq_symm]
      rfl
    simpa only [hcoef] using hh
  have hformula : ∀ s A, coefficient (numerator F ζ hζ C R P H U source.descent.cutoff s₀ W s).val A =
      (s-s₀) • coefficient (source.descent.cutoff s).val A + coefficient (W s).val A := by
    intro s A
    rw [numerator, coefficient_add, coefficient_smul]
  apply smoothTaylorData_of_chart_series F ζ hζ C R P H U realization O hO
  · intro A
    simp only [hformula]
    apply chart_add A.ball _ (hW.holomorphic A)
    apply chart_smul A.ball (fun s => s-s₀) (by fun_prop)
    exact ⟨fun s hs => (hC A).1 s (hOΩ hs), fun K hK hKB m => by
      obtain ⟨j,hj,hje⟩ := (hC A).2 K hK hKB m
      exact ⟨j,hj.mono hOΩ,fun s hs => hje s (hOΩ hs)⟩⟩
  · intro c ρ hρ hclosed
    obtain ⟨b,hb⟩ := actual_cutoff_common_disk_coefficients F ζ hζ C R P H U ι Ω f χ buffer source
      hΩ c ρ hρ (hclosed.trans hOΩ)
    obtain ⟨d,hd,_⟩ := hW.disks c ρ hρ hclosed
    let Rρ : NNReal := ⟨ρ, hρ.le⟩
    let q := fun s : ℂ => s-s₀
    have hq : DifferentiableOn ℂ q (Metric.closedBall c (Rρ : ℝ)) := by dsimp [q]; fun_prop
    let p := cauchyPowerSeries q c (Rρ : ℝ)
    have hp : HasFPowerSeriesOnBall q p c Rρ := hq.hasFPowerSeriesOnBall hρ
    let e : ℕ → Smooth := fun j =>
      (∑ z ∈ Finset.HasAntidiagonal.antidiagonal j, p.coeff z.1 • b z.2) + d j
    refine ⟨e,?_⟩
    intro A
    have hbq := KPContLocalHolomorphyUpgrade.CauchyAssembly.smooth_series_scalar_product A.ball c ρ Rρ
      le_rfl q p hp _ _ (hb A)
    have hsum := series_add A.ball c ρ hbq (hd A)
    have he : ∀ j, coefficient (e j).val A =
      (fun y => ∑ z ∈ Finset.HasAntidiagonal.antidiagonal j, p.coeff z.1 * coefficient (b z.2).val A y) + coefficient (d j).val A := by
      intro j
      simp only [e, coefficient_add, coefficient_sum, coefficient_smul]
      funext y
      simp
    simpa only [he, hformula, q, Pi.smul_def, smul_eq_mul] using hsum

end DedekindZetaZeroFree.KPContActualCutoffPlusClearedGerm

namespace DedekindZetaZeroFree

set_option maxHeartbeats 1500000 in

theorem kp_cont_actual_cutoff_plus_cleared_germ
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
    (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ)) (hμG : μG.IsHaarMeasure)
    (hR : R.adelicHaar = μG)
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ
      (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H)
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
    (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
    (_hι : Function.Injective ι)
    (_hStage : KPContActualSphericalFlatStage.StageConclusions F ζ hζ C R P H U ι)
    (Ω : Set ℂ) (_hΩopen : IsOpen Ω) (_hΩ : Ω ⊆ KPContinuation.spectralDomain)
    (f : ℂ → S) (_hf : DifferentiableOn ℂ f Ω)
    {T : ℝ}
    (buffer : KPContActualCollarBuffer.CollarBuffer F ζ hζ
      (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H T)
    (χ : KPContActualAllCuspSource.Cusps F ζ hζ C R P H U → KPCutoffSource.SmoothCuspCutoff T)
    (source : KPContActualAllCuspSource.Source F ζ hζ C R P H U ι buffer Ω f χ) :
    ∃ V : ℂ → KPContActualAllCuspSource.SmoothSections F ζ hζ C R P H U,
      KPContActualCutoffPlusClearedGerm.Properties
        F ζ hζ C R P H U μG hμG hR ι Ω f χ realization buffer source V := by
  classical
  open KPContActualCutoffPlusClearedGerm in
    let level := KPContActualAllCuspSource.level F ζ hζ C R P H U
    let v := KPContActualHilbertSimpleGerms.v F ζ hζ C R P H U μG hμG hR realization ι buffer Ω f χ source
    let poles := KPContActualHilbertSimpleGerms.Sigma F ζ hζ C R P H U μG hμG hR realization Ω
    let O := Ω \ poles
    let Δ := KPContActualSectorFriedrichsSynthesis.Δ_U F ζ hζ level R P H μG hμG hR realization
    let a := KPContinuation.spectralCoordinate ((Module.finrank ℚ F / 2 : ℕ) : ℤ)
    have hg := kp_cont_actual_hilbert_simple_germs F ζ hζ C R P H U μG hμG hR realization
      ι _hι _hStage Ω _hΩopen _hΩ f _hf buffer χ source
    have hO : IsOpen O := actual_off_pole_isOpen F ζ hζ C R P H U μG hμG hR ι Ω f χ realization buffer source hg
    have hv := v_holomorphic_off_poles F ζ hζ C R P H U μG hμG hR ι Ω f χ realization buffer source _hΩ _hΩopen
    let hdom : ∀ s ∈ O, v s ∈ Δ.domain := fun s hs => (hg.domain_equation s hs).choose
    have heq : ∀ s (hs : s ∈ O), Δ ⟨v s,hdom s hs⟩ - a s • v s = (-1 : ℂ) • source.h s := by
      intro s hs
      rw [_root_.neg_one_smul ℂ (source.h s)]
      simpa only [hdom, Δ, a, v, level, Int.natCast_div] using (hg.domain_equation s hs).choose_spec
    have hprom := source_solution_promotions F ζ hζ C R P H U μG hμG hR ι Ω f χ
      realization buffer source O hO (fun _ hs => hs.1) v hv (fun _ => -1)
      (differentiableOn_const (-1 : ℂ)) hdom heq
    obtain ⟨V,hrep,hunique,hhol⟩ := glue_promotions F ζ hζ C R P H U realization O hO v hprom
    have hN : ∀ s₀ ∈ Ω, ∀ r : ℝ, 0 < r → Metric.ball s₀ r ⊆ Ω →
        Metric.ball s₀ r ∩ poles ⊆ {s₀} →
        ∀ w : ℂ → KPContActualAllCuspSource.Sector F ζ hζ C R P H U,
          DifferentiableOn ℂ w (Metric.ball s₀ r) →
          (∀ s ∈ Metric.ball s₀ r, s ≠ s₀ → w s = (s-s₀) • v s) →
          Nonempty (ClearedNumerator F ζ hζ C R P H U μG hμG hR ι Ω f χ realization buffer source V s₀ r w) := by
      intro s₀ hs₀ r hr hball hisol w hw hclear
      obtain ⟨hgraph,_⟩ := kp_cont_actual_cleared_negative_graph F ζ hζ C R P H U μG hμG hR
        realization ι _hι _hStage Ω _hΩopen _hΩ f _hf buffer χ source s₀ hs₀ r hr hball hisol w hw hclear
      let wdom : ∀ s ∈ Metric.ball s₀ r, w s ∈ Δ.domain := fun s hs => (hgraph.1 s hs).choose
      have weq : ∀ s (hs : s ∈ Metric.ball s₀ r), Δ ⟨w s,wdom s hs⟩ - a s • w s =
          (-(s-s₀)) • source.h s := by
        intro s hs
        rw [(hgraph.1 s hs).choose_spec]
        change a s • w s - (s - s₀) • source.h s - a s • w s = _
        rw [_root_.neg_smul (s - s₀) (source.h s)]
        abel
      have wp := source_solution_promotions F ζ hζ C R P H U μG hμG hR ι Ω f χ
        realization buffer source (Metric.ball s₀ r) Metric.isOpen_ball hball w hw
        (fun s => -(s-s₀)) (by fun_prop) wdom weq
      obtain ⟨W,hW,hWuniq,hWhol⟩ := glue_promotions F ζ hζ C R P H U realization (Metric.ball s₀ r) Metric.isOpen_ball w wp
      have hWd := kp_cont_actual_cleared_smooth_promotion F ζ hζ C R P H U realization
        (Metric.ball s₀ r) Metric.isOpen_ball w W hWhol
      have hNd := numerator_smoothTaylorData F ζ hζ C R P H U ι Ω f χ realization buffer source
        _hΩopen (Metric.ball s₀ r) Metric.isOpen_ball hball s₀ W hWd
      exact ⟨clearedNumerator_of_promoted F ζ hζ C R P H U μG hμG hR ι Ω f χ
        realization buffer source V hrep s₀ r hball hisol w W hW hWhol hNd hclear⟩
    have hcleared := cleared_germs_of_every_germ F ζ hζ C R P H U μG hμG hR ι Ω f χ
      realization buffer source V hg hN
    refine ⟨V, hrep, hunique, hhol, ?_, ?_, ?_, hN, hcleared, hcleared 0⟩
    · intro s hs
      rw [off_pole_difference F ζ hζ C R P H U Ω poles source.descent.cutoff V s hs]
      exact hrep s hs
    · intro s hs Z hZ
      exact off_pole_section_unique F ζ hζ C R P H U Ω poles source.descent.cutoff V s hs (v s)
        (hunique s hs) Z hZ
    · intro s hs
      exact if_neg hs

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.MovingCharts.PhaseMatchedCoefficients
section






noncomputable section
open scoped Classical NumberField Topology ContDiff

namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualMovingLocal

open KPContLocalNorm

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)

theorem section_lift_chart
    (Q : KPContActualSphericalRightFieldIdentification.GroupChart F ζ hζ U R P H) :
    ∃ V : Set (Space (KPContActualSphericalRightFieldIdentification.groupDimension F)),
      IsOpen V ∧ (0 : Space (KPContActualSphericalRightFieldIdentification.groupDimension F)) ∈ V ∧
      V ⊆ Q.T.carrier ∧
    ∃ A : KPContActualSmoothLineGluing.ChartBall F ζ hζ U R P H,
    ∃ ρ : Space (KPContActualSphericalRightFieldIdentification.groupDimension F) →
      Space (KPCuspLogShape.dimension F * 3),
      (∀ y, ρ y = (KPContActualChartRestrictionDensity.coordinates F).symm
        (KPContActualSphericalRightFieldIdentification.baseCoordinates F (Q.π y))) ∧
      A.component = Q.component ∧
      A.phase = KPContSectorPhaseComponentCharts.phaseClass F ζ hζ U Q.phase ∧
      ContDiffOn ℝ (⊤ : ℕ∞) ρ V ∧ Set.MapsTo ρ V A.ball.carrier ∧
      (∀ y ∈ V,
        KPContActualCommonDiskRightHolomorphy.baseProjection F ζ hζ U (Q.groupLift y) =
          KPContActualChartRestrictionDensity.basePoint F ζ hζ U R P H A.component (ρ y)) ∧
      ∀ u : KPContSectorSmoothFramesSupport.Sections F ζ hζ U R P H,
      ∀ y ∈ V,
        KPContActualCommonDiskRightHolomorphy.lift F ζ hζ U R P H u (Q.groupLift y) =
          KPContActualSmoothLineGluing.coefficient F ζ hζ U R P H u A (ρ y) := by
  let ρ : Space (KPContActualSphericalRightFieldIdentification.groupDimension F) →
      Space (KPCuspLogShape.dimension F * 3) := fun y =>
    (KPContActualChartRestrictionDensity.coordinates F).symm
      (KPContActualSphericalRightFieldIdentification.baseCoordinates F (Q.π y))
  have hρ : ContDiffOn ℝ (⊤ : ℕ∞) ρ Q.T.carrier := by
    exact (CoreChartLocalizers.CutoffConstruction.ChartDensityConstruction.coordinates_symm_contDiff
      (KPCuspLogShape.dimension F)).comp_contDiffOn
        ((KPContActualSphericalRightFieldIdentification.baseCoordinates F).contDiff.comp_contDiffOn
          Q.π_smooth)
  obtain ⟨A, hcomp, _, hphase, hcenter⟩ :=
    KPContActualSmoothLineGluing.exists_canonicalChartBall F ζ hζ U R P H Q.component
      (KPContActualSphericalRightFieldIdentification.baseCoordinates F (Q.π 0))
      (KPContSectorPhaseComponentCharts.phaseClass F ζ hζ U Q.phase)
  let V := Q.T.carrier ∩ ρ ⁻¹' A.ball.carrier
  have hVT : V ⊆ Q.T.carrier := Set.inter_subset_left
  refine ⟨V, hρ.continuousOn.isOpen_inter_preimage Metric.isOpen_ball Metric.isOpen_ball,
    ⟨Q.zero_mem, hcenter⟩, hVT, A, ρ, fun _ => rfl, hcomp, hphase,
    hρ.mono hVT, fun _ hy => hy.2, ?_, ?_⟩
  · intro y hy
    unfold KPContActualCommonDiskRightHolomorphy.baseProjection
    rw [Q.actual_base_chart y (hVT hy)]
    simp only [KPContSectorPhaseComponentCharts.coveredChart_mk]
    unfold KPContActualChartRestrictionDensity.basePoint
    dsimp only [ρ]
    rw [hcomp, Homeomorph.apply_symm_apply,
      ← KPContSectorCoveredQuotientVocabulary.z_mk,
      KPContSectorCoveredQuotientVocabulary.q_z,
      KPContSectorCoveredQuotientVocabulary.q_mk, (H.atlas U).components_formula]
    rfl
  · intro u y hy
    have hh := Q.global_scalar_pullback
      (KPContSectorLineL2Isometry.scalarRepresentative F ζ hζ U R P H u) y (hVT hy)
    change KPContActualCommonDiskRightHolomorphy.lift F ζ hζ U R P H u (Q.groupLift y) = _ at hh
    rw [hh]
    unfold KPContActualSmoothLineGluing.coefficient
    rw [hcomp, hphase, KPContActualChartRestrictionDensity.frameCoefficient_class]
    simp only [ρ, Homeomorph.apply_symm_apply, KPContRightJets.scalarLift,
      KPContActualSphericalRightFieldIdentification.GroupChart.frame]

end DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualMovingLocal

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.RightTranslations.MovingCompactJetBounds
section







noncomputable section
open scoped Classical NumberField Pointwise
namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualMovingCompactGeometry

section CompactGlue

open KPContLocalNorm
open scoped Topology ContDiff BigOperators

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)

private theorem base_continuous (i : Fin (H.atlas U).componentCount) :
    Continuous (KPContActualChartRestrictionDensity.basePoint F ζ hζ U R P H i) := by
  exact (H.atlas U).components.continuous.comp
    (continuous_sigmaMk.comp (continuous_quot_mk.comp
      (KPContActualChartRestrictionDensity.coordinates F).continuous))

 def restrict_group_chart
    (Q : KPContActualSphericalRightFieldIdentification.GroupChart F ζ hζ U R P H)
    (T : LocalBall (KPContActualSphericalRightFieldIdentification.groupDimension F))
    (hT0 : (0 : Space (KPContActualSphericalRightFieldIdentification.groupDimension F)) ∈ T.carrier)
    (hTQ : T.carrier ⊆ Q.T.carrier) :
    KPContActualSphericalRightFieldIdentification.GroupChart F ζ hζ U R P H :=
  { Q with
    T := T
    zero_mem := hT0
    closure_source := (Set.image_mono (closure_mono hTQ)).trans Q.closure_source
    image_inside := fun x hx => Q.image_inside x (closure_mono hTQ hx) }

theorem group_chart_restrict_neighborhood
    (Q : KPContActualSphericalRightFieldIdentification.GroupChart F ζ hζ U R P H)
    (V : Set (Space (KPContActualSphericalRightFieldIdentification.groupDimension F)))
    (hV : IsOpen V) (h0 : (0 : Space (KPContActualSphericalRightFieldIdentification.groupDimension F)) ∈ V)
    (hVQ : V ⊆ Q.T.carrier) :
    ∃ Q' : KPContActualSphericalRightFieldIdentification.GroupChart F ζ hζ U R P H,
      Q'.T.carrier ⊆ V ∧ Q'.groupLift = Q.groupLift ∧ Q'.fields = Q.fields ∧
      Q'.π = Q.π ∧ Q'.frame = Q.frame ∧ Q'.exponential.chart = Q.exponential.chart ∧
      Q'.finiteRepresentative = Q.finiteRepresentative := by
  obtain ⟨r,hr,hrV⟩ := Metric.isOpen_iff.mp hV 0 h0
  let T : LocalBall (KPContActualSphericalRightFieldIdentification.groupDimension F) :=
    ⟨Q.T.dimension_pos, 0, r, hr⟩
  have hTV : T.carrier ⊆ V := hrV
  let Q' := restrict_group_chart F ζ hζ U R P H Q T (Metric.mem_ball_self hr) (hTV.trans hVQ)
  exact ⟨Q', hTV, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem section_lift_finite_level
    (u : KPContSectorSmoothFramesSupport.Sections F ζ hζ U R P H)
    (g : G F ζ hζ) (v : U.toOpenSubgroup) :
    KPContActualCommonDiskRightHolomorphy.lift F ζ hζ U R P H u
      (g * ((v : KPFiniteCuspAtlas.FiniteCover F ζ hζ) : G F ζ hζ)) =
    KPContActualCommonDiskRightHolomorphy.lift F ζ hζ U R P H u g := by
  unfold KPContActualCommonDiskRightHolomorphy.lift
  congr 1
  unfold KPContSectorQuotientRelationsComparison.piTilde
  simp only [Function.comp_apply, KPContSectorCoveredQuotientVocabulary.coveredActualMap_mk]
  apply congrArg (fun z => (KPContSectorLineL2Isometry.scalarRepresentative F ζ hζ U R P H u).val
    (KPContSectorQuotientRelationsComparison.e F ζ hζ U z))
  symm
  apply DoubleCoset.eq.mpr
  refine ⟨1, Subgroup.one_mem _, ((v : KPFiniteCuspAtlas.FiniteCover F ζ hζ) : G F ζ hζ), ?_, ?_⟩
  · apply Subgroup.subset_closure
    exact Or.inr ⟨v, v.property, rfl⟩
  · simp

theorem right_word_finite_level
    (f : G F ζ hζ → ℂ)
    (hf : ∀ g (v : U.toOpenSubgroup), f (g * ((v : KPFiniteCuspAtlas.FiniteCover F ζ hζ) : G F ζ hζ)) = f g)
    (w : List (Fin (KPContActualSphericalRightFieldIdentification.groupDimension F))) :
    ∀ g (v : U.toOpenSubgroup),
    KPContActualSphericalRightFieldIdentification.actualRightWord F ζ hζ w f
      (g * ((v : KPFiniteCuspAtlas.FiniteCover F ζ hζ) : G F ζ hζ)) =
    KPContActualSphericalRightFieldIdentification.actualRightWord F ζ hζ w f g := by
  induction w with
  | nil => exact hf
  | cons b w ih =>
    intro g v
    unfold KPContActualSphericalRightFieldIdentification.actualRightWord
      KPContActualSphericalRightFieldIdentification.actualRight
    congr 1
    funext t
    have hc := KPMsResidualTailRestoration.SharpConstantTerm.FiberStability.insertion_commutes_cover
      F ζ hζ (KPSmoothLocalQuotientCharts.matrixExp F
        (t • Pi.single (KPContActualSphericalRightFieldIdentification.lieEnumeration F b) 1))
      (v : KPFiniteCuspAtlas.FiniteCover F ζ hζ)
    rw [mul_assoc, ← hc.eq, ← mul_assoc, ih]

private theorem word_congr_open {d b : ℕ} (V : Set (Space d)) (hV : IsOpen V)
    (fields : Fin b → Space d → Space d) (w : List (Fin b)) (f h : Space d → ℂ)
    (heq : Set.EqOn f h V) : Set.EqOn (KPContRightJets.rightWord fields w f)
      (KPContRightJets.rightWord fields w h) V := by
  induction w with
  | nil => exact heq
  | cons b w ih =>
    intro x hx
    exact congrArg (fun L : Space d →L[ℝ] ℂ => L (fields b x))
      (Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hV.mem_nhds hx) fun y hy => ih hy))

theorem local_moving_word_normal_form (g : G F ζ hζ) (x : ArchCoordinates F)
    (hx : x ∈ archDomain F) :
    ∃ Q : KPContActualSphericalRightFieldIdentification.GroupChart F ζ hζ U R P H,
    ∃ W : Set (G F ζ hζ × ArchCoordinates F), IsOpen W ∧ (g,x) ∈ W ∧
      W ⊆ Set.univ ×ˢ archDomain F ∧
    ∃ A : KPContActualSmoothLineGluing.ChartBall F ζ hζ U R P H,
    ∃ ρ : Space (KPContActualSphericalRightFieldIdentification.groupDimension F) →
      Space (KPCuspLogShape.dimension F * 3),
    ∃ τ : G F ζ hζ × ArchCoordinates F → Space (KPContActualSphericalRightFieldIdentification.groupDimension F),
      ContDiffOn ℝ (⊤ : ℕ∞) ρ Q.T.carrier ∧ Set.MapsTo ρ Q.T.carrier A.ball.carrier ∧
      ContinuousOn τ W ∧ Set.MapsTo τ W Q.T.carrier ∧
      (∀ a, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => τ (a,y)) {y | (a,y) ∈ W}) ∧
      (∀ n, ContinuousOn (fun p : G F ζ hζ × ArchCoordinates F =>
        iteratedFDeriv ℝ n (fun y => τ (p.1,y)) p.2) W) ∧
      (∀ p ∈ W, KPContActualCommonDiskRightHolomorphy.baseProjection F ζ hζ U (p.1 * archChart F ζ hζ p.2) =
        KPContActualChartRestrictionDensity.basePoint F ζ hζ U R P H A.component (ρ (τ p))) ∧
      ∀ (u : KPContSectorSmoothFramesSupport.Sections F ζ hζ U R P H),
        ContDiffOn ℝ (⊤ : ℕ∞)
          (KPContActualSmoothLineGluing.coefficient F ζ hζ U R P H u A) A.ball.carrier →
        ∀ w, ∀ p ∈ W,
          KPContActualSphericalRightFieldIdentification.actualRightWord F ζ hζ w
            (KPContActualCommonDiskRightHolomorphy.lift F ζ hζ U R P H u)
            (p.1 * archChart F ζ hζ p.2) =
          KPContRightJets.rightWord Q.fields w
            (fun y => KPContActualSmoothLineGluing.coefficient F ζ hζ U R P H u A (ρ y)) (τ p) := by
  letI : IsTopologicalGroup (G F ζ hζ) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
  obtain ⟨e,he,Q,W,hWo,hpx,hWd,τ,hτeq,hτ0,hτc,hτQ,hτsm,hτj,hprod⟩ :=
    ActualMovingLocal.moving_inverse_local F ζ hζ U R P H g x hx
  obtain ⟨V,hVo,h0,hVQ,A,ρ,hρeq,hAcomp,hAphase,hρsm,hρA,hbase,hlift⟩ :=
    ActualMovingLocal.section_lift_chart F ζ hζ U R P H Q
  obtain ⟨Q',hQ'V,hQL,hQf,hQπ,hQframe,hQexp,hQfinite⟩ :=
    group_chart_restrict_neighborhood F ζ hζ U R P H Q V hVo h0 hVQ
  obtain ⟨W',hW'o,hpW',hW'W,hW'Q⟩ : ∃ W', IsOpen W' ∧ (g,x) ∈ W' ∧
      W' ⊆ W ∧ Set.MapsTo τ W' Q'.T.carrier := by
    have hpre : (g,x) ∈ W ∩ τ ⁻¹' Q'.T.carrier := ⟨hpx, by change τ (g,x) ∈ Q'.T.carrier; rw [hτ0]; exact Q'.zero_mem⟩
    refine ⟨W ∩ τ ⁻¹' Q'.T.carrier, ?_, hpre, Set.inter_subset_left, fun p hp => hp.2⟩
    exact hτc.isOpen_inter_preimage hWo Metric.isOpen_ball
  have hρ' := hρsm.mono hQ'V
  have hρ'A : Set.MapsTo ρ Q'.T.carrier A.ball.carrier := fun y hy => hρA (hQ'V hy)
  have htj : ∀ n, ContinuousOn (fun p : G F ζ hζ × ArchCoordinates F =>
        iteratedFDeriv ℝ n (fun y => τ (p.1,y)) p.2) W' := fun n => (hτj n).mono hW'W
  refine ⟨Q',W',hW'o,hpW',hW'W.trans hWd,A,ρ,τ,hρ',hρ'A,hτc.mono hW'W,hW'Q,
    (fun a => (hτsm a).mono (fun y hy => hW'W hy)),htj,?_,?_⟩
  · intro p hp
    obtain ⟨v,hv⟩ := hprod p (hW'W hp)
    have hlevel : KPContActualCommonDiskRightHolomorphy.baseProjection F ζ hζ U
        (Q.groupLift (τ p) * ((v : KPFiniteCuspAtlas.FiniteCover F ζ hζ) : G F ζ hζ)) =
        KPContActualCommonDiskRightHolomorphy.baseProjection F ζ hζ U (Q.groupLift (τ p)) := by
      unfold KPContActualCommonDiskRightHolomorphy.baseProjection
      unfold KPContSectorQuotientRelationsComparison.piTilde
      simp only [Function.comp_apply, KPContSectorCoveredQuotientVocabulary.coveredActualMap_mk]
      apply congrArg (fun z => KPContSectorCoveredQuotientVocabulary.q F ζ hζ U
        (KPContSectorQuotientRelationsComparison.e F ζ hζ U z))
      symm
      apply DoubleCoset.eq.mpr
      refine ⟨1,Subgroup.one_mem _,((v : KPFiniteCuspAtlas.FiniteCover F ζ hζ) : G F ζ hζ),?_,?_⟩
      · exact Subgroup.subset_closure (Or.inr ⟨v,v.property,rfl⟩)
      · simp
    rw [hv,hlevel]
    exact hbase _ (hQ'V (hW'Q hp))
  · intro u hu w p hp
    have hscalar : Set.EqOn (fun y => KPContActualCommonDiskRightHolomorphy.lift F ζ hζ U R P H u (Q'.groupLift y))
        (fun y => KPContActualSmoothLineGluing.coefficient F ζ hζ U R P H u A (ρ y)) Q'.T.carrier := by
      intro y hy
      rw [hQL]
      exact hlift u y (hQ'V hy)
    have hsm : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun y => KPContActualCommonDiskRightHolomorphy.lift F ζ hζ U R P H u (Q'.groupLift y)) Q'.T.carrier :=
      (hu.comp hρ' hρ'A).congr hscalar
    obtain ⟨v,hv⟩ := hprod p (hW'W hp)
    rw [hv,right_word_finite_level F ζ hζ U
      (KPContActualCommonDiskRightHolomorphy.lift F ζ hζ U R P H u)
      (section_lift_finite_level F ζ hζ U R P H u) w]
    rw [← hQL, (Q'.identification).right_iteration _ hsm w _ (hW'Q hp)]
    exact word_congr_open Q'.T.carrier Metric.isOpen_ball Q'.fields w _ _ hscalar (hW'Q hp)

end CompactGlue

section WordExpansion
open KPContLocalNorm KPContRightJets
open scoped Topology ContDiff BigOperators

private lemma coord_smooth {n : ℕ} {U : Set (Space n)} (hU : IsOpen U)
    (u : Space n → ℂ) (hu : ContDiffOn ℝ (⊤ : ℕ∞) u U) (l : List (Fin n)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (coordinateDerivativeList l u) U := by
  induction l with
  | nil => exact hu
  | cons i l ih =>
    exact (ih.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

private lemma vector_decomp {n : ℕ} (v : Space n) :
    v = ∑ i : Fin n, (v i) • EuclideanSpace.single i 1 := by
  apply PiLp.ext
  intro j
  simp [EuclideanSpace.single, Pi.single_apply, Finset.sum_ite_eq']

private lemma pull_deriv {n m : ℕ} {U : Set (Space m)} {V : Set (Space n)}
    (hU : IsOpen U) (hV : IsOpen V) (π : Space m → Space n)
    (hπ : ContDiffOn ℝ (⊤ : ℕ∞) π U) (himage : π '' U ⊆ V)
    (u : Space n → ℂ) (hu : ContDiffOn ℝ (⊤ : ℕ∞) u V)
    (l : List (Fin n)) (g : Space m) (hg : g ∈ U) (v : Space m) :
    fderiv ℝ (fun x => coordinateDerivativeList l u (π x)) g v =
      ∑ i : Fin n, ((fderiv ℝ π g v) i : ℂ) * coordinateDerivativeList (i :: l) u (π g) := by
  have hgV := himage ⟨g, hg, rfl⟩
  have hdπ := (hπ.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hg)
  have hdu := ((coord_smooth hV u hu l).differentiableOn (by simp)).differentiableAt (hV.mem_nhds hgV)
  change fderiv ℝ (coordinateDerivativeList l u ∘ π) g v = _
  rw [fderiv_comp g hdu hdπ]
  change fderiv ℝ (coordinateDerivativeList l u) (π g) (fderiv ℝ π g v) = _
  conv_lhs => arg 2; rw [vector_decomp (fderiv ℝ π g v)]
  rw [map_sum]
  simp [coordinateDerivativeList]

theorem smooth_word_coefficient_expansion {n m b : ℕ} {U : Set (Space m)} {V : Set (Space n)}
    (hU : IsOpen U) (hV : IsOpen V) (π : Space m → Space n) (frame : Space m → ℂ)
    (fields : Fin b → Space m → Space m)
    (hπ : ContDiffOn ℝ (⊤ : ℕ∞) π U)
    (hframe : ContDiffOn ℝ (⊤ : ℕ∞) frame U)
    (hfields : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fields i) U)
    (himage : π '' U ⊆ V) (w : List (Fin b)) :
    ∃ ts : List ((Space m → ℂ) × List (Fin n)),
      (∀ t ∈ ts, ContDiffOn ℝ (⊤ : ℕ∞) t.1 U ∧ t.2.length ≤ w.length) ∧
      ∀ u : Space n → ℂ, ContDiffOn ℝ (⊤ : ℕ∞) u V →
        ∀ g ∈ U, rightWord fields w (scalarLift π frame u) g =
          (ts.map (fun t => t.1 g * coordinateDerivativeList t.2 u (π g))).sum := by
  induction w with
  | nil =>
    refine ⟨[(frame, [])], ?_, ?_⟩
    · intro t ht; simp only [List.mem_singleton] at ht; subst t; exact ⟨hframe, by simp⟩
    · intro u hu g hg; simp [rightWord, scalarLift, coordinateDerivativeList]
  | cons i w ih =>
    obtain ⟨ts, hts, heq⟩ := ih
    let expand : ((Space m → ℂ) × List (Fin n)) → List ((Space m → ℂ) × List (Fin n)) :=
      fun t => (fun g => fderiv ℝ t.1 g (fields i g), t.2) ::
        (List.finRange n).map (fun j =>
          (fun g => t.1 g * ((fderiv ℝ π g (fields i g)) j : ℂ), j :: t.2))
    refine ⟨ts.flatMap expand, ?_, ?_⟩
    · intro t ht
      obtain ⟨s, hs, ht⟩ := List.mem_flatMap.mp ht
      obtain ⟨hsm, hsl⟩ := hts s hs
      simp only [expand, List.mem_cons, List.mem_map] at ht
      rcases ht with rfl | ⟨j, hj, rfl⟩
      · exact ⟨(hsm.fderiv_of_isOpen hU (by simp)).clm_apply (hfields i), by simpa using hsl.trans (Nat.le_succ _)⟩
      · refine ⟨hsm.mul ?_, by simpa using Nat.succ_le_succ hsl⟩
        have hdπ : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ π) U := hπ.fderiv_of_isOpen hU (by simp)
        exact Complex.ofRealCLM.contDiff.comp_contDiffOn
          (((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp_contDiffOn (hdπ.clm_apply (hfields i))))
    · intro u hu g hg
      have hevent : rightWord fields w (scalarLift π frame u) =ᶠ[nhds g]
          (fun x => (ts.map (fun t => t.1 x * coordinateDerivativeList t.2 u (π x))).sum) :=
        Filter.Eventually.mono (hU.mem_nhds hg) fun x hx => heq u hu x hx
      simp only [rightWord]
      rw [hevent.fderiv_eq]
      have term_deriv (s : (Space m → ℂ) × List (Fin n)) (hs : s ∈ ts) :
          fderiv ℝ (fun x => s.1 x * coordinateDerivativeList s.2 u (π x)) g (fields i g) =
          ((expand s).map (fun t => t.1 g * coordinateDerivativeList t.2 u (π g))).sum := by
        have hd1 := ((hts s hs).1.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hg)
        have hdc := ((coord_smooth hV u hu s.2).comp hπ (fun x hx => himage ⟨x,hx,rfl⟩)).differentiableOn (by simp)
        dsimp only [Function.comp_def] at hdc
        rw [fderiv_fun_mul hd1 (hdc.differentiableAt (hU.mem_nhds hg))]
        simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
        rw [pull_deriv hU hV π hπ himage u hu s.2 g hg (fields i g)]
        simp only [expand, List.map_cons, List.sum_cons, List.map_map, Function.comp_def]
        rw [← List.ofFn_eq_map, List.sum_ofFn]
        simp only [Finset.mul_sum]
        ring_nf
      have sum_deriv : ∀ ss : List ((Space m → ℂ) × List (Fin n)),
          (∀ s ∈ ss, s ∈ ts) →
          fderiv ℝ (fun x => (ss.map (fun t => t.1 x * coordinateDerivativeList t.2 u (π x))).sum) g (fields i g) =
          ((ss.flatMap expand).map (fun t => t.1 g * coordinateDerivativeList t.2 u (π g))).sum := by
        intro ss hss
        induction ss with
        | nil => simp
        | cons s ss ih =>
          have hs := hss s (by simp)
          have hterm (t) (ht : t ∈ ss) := (hts t (hss t (by simp [ht]))).1.mul
            ((coord_smooth hV u hu t.2).comp hπ (fun x hx => himage ⟨x,hx,rfl⟩))
          have list_smooth : ∀ ll : List ((Space m → ℂ) × List (Fin n)),
              (∀ t ∈ ll, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => t.1 x * coordinateDerivativeList t.2 u (π x)) U) →
              ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (ll.map (fun t => t.1 x * coordinateDerivativeList t.2 u (π x))).sum) U := by
            intro ll hall
            induction ll with
            | nil => exact contDiffOn_const
            | cons t ll ih =>
              exact (hall t (by simp)).add (ih (fun z hz => hall z (by simp [hz])))
          have htail := list_smooth ss hterm
          have hhead := (hts s hs).1.mul ((coord_smooth hV u hu s.2).comp hπ (fun x hx => himage ⟨x,hx,rfl⟩))
          dsimp only [Function.comp_def] at hhead
          simp only [List.map_cons, List.sum_cons]
          rw [fderiv_fun_add (hhead.differentiableOn (by simp) |>.differentiableAt (hU.mem_nhds hg))
            (htail.differentiableOn (by simp) |>.differentiableAt (hU.mem_nhds hg))]
          simp only [ContinuousLinearMap.add_apply, List.flatMap_cons, List.map_append, List.sum_append]
          rw [term_deriv s hs, ih (fun t ht => hss t (by simp [ht]))]
      exact sum_deriv ts (fun _ h => h)

private theorem vector_decomp' {d : ℕ} (v : Space d) :
    v = ∑ i : Fin d, v i • EuclideanSpace.single i 1 := by
  apply PiLp.ext
  intro j
  simp [EuclideanSpace.single, Pi.single_apply, Finset.sum_ite_eq']

theorem euclidean_multilinear_coordinate_expansion {d n : ℕ} (L : Space d [×n]→L[ℝ] ℂ) :
    L = ∑ a : Fin n → Fin d,
      (ContinuousMultilinearMap.mkPiRing ℝ (Fin n) 1 |>.compContinuousLinearMap
        (fun i => EuclideanSpace.proj (a i))).smulRight
          (L (fun i => EuclideanSpace.single (a i) 1)) := by
  ext v
  simp only [ContinuousMultilinearMap.sum_apply, ContinuousMultilinearMap.smulRight_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiRing_apply, one_smul]
  simp only [smul_eq_mul, mul_one]
  change L v = ∑ a : Fin n → Fin d, (∏ i, v i (a i)) • L (fun i => EuclideanSpace.single (a i) 1)
  conv_lhs => arg 2; rw [show v = fun i => ∑ j : Fin d, v i j • EuclideanSpace.single j 1 by
    funext i; exact vector_decomp' (v i)]
  rw [L.map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [L.map_smul_univ]

private lemma coord_smooth' {d : ℕ} {U : Set (Space d)} (hU : IsOpen U)
    (u : Space d → ℂ) (hu : ContDiffOn ℝ (⊤ : ℕ∞) u U) (l : List (Fin d)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (coordinateDerivativeList l u) U := by
  induction l with
  | nil => exact hu
  | cons i l ih => exact (ih.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

private theorem iterated_coordinate (n : ℕ) {d : ℕ} (u : Space d → ℂ)
    (U : Set (Space d)) (hU : IsOpen U) (hu : ContDiffOn ℝ (⊤ : ℕ∞) u U)
    (x : Space d) (hx : x ∈ U) (a : Fin n → Fin d) :
    iteratedFDeriv ℝ n u x (fun i => EuclideanSpace.single (a i) 1) =
      coordinateDerivativeList (List.ofFn a) u x := by
  induction n generalizing x with
  | zero => simp [coordinateDerivativeList, iteratedFDeriv_zero_apply]
  | succ n ih =>
    rw [((hu x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt_iteratedFDeriv
      (m := n) (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n)) |>.iteratedFDeriv_succ_apply_left']
    have heq : (fun y => iteratedFDeriv ℝ n u y
        (fun i => EuclideanSpace.single (a i.succ) 1)) =ᶠ[nhds x]
        coordinateDerivativeList (List.ofFn (fun i => a i.succ)) u :=
      Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy => ih y hy _
    change fderiv ℝ (fun y => iteratedFDeriv ℝ n u y
      (fun i => EuclideanSpace.single (a i.succ) 1)) x (EuclideanSpace.single (a 0) 1) = _
    rw [heq.fderiv_eq]
    simp only [List.ofFn_succ, coordinateDerivativeList]

private lemma coord_perm' {d : ℕ} {U : Set (Space d)} (hU : IsOpen U)
    (u : Space d → ℂ) (hu : ContDiffOn ℝ (⊤ : ℕ∞) u U)
    {l r : List (Fin d)} (hp : l.Perm r) :
    Set.EqOn (coordinateDerivativeList l u) (coordinateDerivativeList r u) U := by
  induction hp with
  | nil => intro x hx; rfl
  | cons i hp ih =>
    intro x hx
    have heq : coordinateDerivativeList _ u =ᶠ[nhds x] coordinateDerivativeList _ u :=
      Filter.Eventually.mono (hU.mem_nhds hx) fun y hy => ih hy
    exact congrArg (fun f : Space d →L[ℝ] ℂ => f (EuclideanSpace.single i 1)) heq.fderiv_eq
  | swap i j l =>
    intro x hx
    let f := coordinateDerivativeList l u
    have hf := coord_smooth' hU u hu l
    have hfd : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by simp)
    have hd := hfd.differentiableOn (by simp)
    have hfx := (hf.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hx)
    have hdx := hd.differentiableAt (hU.mem_nhds hx)
    have hsym := second_derivative_symmetric_of_eventually_of_real
      (Filter.Eventually.mono (hU.mem_nhds hx) fun y hy =>
        ((hf.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hy)).hasFDerivAt)
      hdx.hasFDerivAt (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    simp only [coordinateDerivativeList]
    rw [fderiv_clm_apply hdx (differentiableAt_const _),
      fderiv_clm_apply hdx (differentiableAt_const _)]
    simpa using hsym.symm
  | trans h1 h2 ih1 ih2 => exact fun x hx => (ih1 hx).trans (ih2 hx)

private lemma list_index' {d k : ℕ} (l : List (Fin d)) (hl : l.length ≤ k) :
    ∃ α : MultiIndex d k, α.directions.Perm l := by
  classical
  have hsum : ∑ i : Fin d, l.count i = l.length := by
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.count_cons, beq_iff_eq]
      simp [Finset.sum_add_distrib, ih (by simpa using Nat.le_of_succ_le hl)]
  let α : MultiIndex d k := ⟨fun i => ⟨l.count i, Nat.lt_succ_of_le (List.count_le_length.trans hl)⟩,
    by simpa using hsum.trans_le hl⟩
  refine ⟨α, List.perm_iff_count.mpr ?_⟩
  intro i
  simp only [MultiIndex.directions, List.count_flatMap, Function.comp_def, List.count_replicate]
  change ((List.finRange d).map (fun j => if (j == i) = true then l.count j else 0)).sum = l.count i
  rw [← List.ofFn_eq_map, List.sum_ofFn]
  simp

private lemma coord_append {d : ℕ} (l r : List (Fin d)) (u : Space d → ℂ) :
    coordinateDerivativeList l (coordinateDerivativeList r u) = coordinateDerivativeList (l++r) u := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.cons_append, coordinateDerivativeList, ih]

theorem coordinate_list_controlled {d m : ℕ} (B : LocalBall d) (K : Set (Space d))
    (hK : IsCompact K) (hKB : K ⊆ B.carrier) (u : Space d → ℂ)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) u B.carrier) (l : List (Fin d)) (hl : l.length ≤ m)
    (x : Space d) (hx : x ∈ K) :
    ‖coordinateDerivativeList l u x‖ ≤ compactJetSeminorm m B K hK hKB u hu := by
  obtain ⟨α,hα⟩ := list_index' l hl
  rw [← coord_perm' Metric.isOpen_ball u hu hα (hKB hx)]
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  exact (ContinuousMap.norm_coe_le_norm (compactJet B K hKB u hu α) ⟨x,hx⟩).trans
    (norm_le_pi_norm (compactJet (m := m) B K hKB u hu) α)

theorem iterated_coordinate_controlled {d m : ℕ} (B : LocalBall d) (K : Set (Space d))
    (hK : IsCompact K) (hKB : K ⊆ B.carrier) (u : Space d → ℂ)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) u B.carrier) (l : List (Fin d))
    (n : ℕ) (hn : n + l.length ≤ m) (x : Space d) (hx : x ∈ K) :
    ‖iteratedFDeriv ℝ n (coordinateDerivativeList l u) x‖ ≤
      (∑ a : Fin n → Fin d,
        ‖(ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (1 : ℝ) |>.compContinuousLinearMap
          (fun i => EuclideanSpace.proj (a i)))‖) * compactJetSeminorm m B K hK hKB u hu := by
  rw [euclidean_multilinear_coordinate_expansion (iteratedFDeriv ℝ n (coordinateDerivativeList l u) x)]
  apply (norm_sum_le _ _).trans
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro a _
  rw [ContinuousMultilinearMap.norm_smulRight,
    iterated_coordinate n _ _ Metric.isOpen_ball (coord_smooth' Metric.isOpen_ball u hu l) x (hKB hx) a,
    coord_append]
  exact mul_le_mul_of_nonneg_left (coordinate_list_controlled B K hK hKB u hu _
    (by simpa only [List.length_append,List.length_ofFn] using hn) x hx) (norm_nonneg _)

end WordExpansion

section JetComposition
open KPContLocalNorm
open scoped Topology ContDiff BigOperators
variable {E F V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem spatial_jet_comp_formula {A : Type*} [TopologicalSpace A]
    (W : Set (A × E)) (hW : IsOpen W) (U : Set F) (hU : IsOpen U)
    (τ : A × E → F) (hτ : Set.MapsTo τ W U)
    (hsm : ∀ a, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => τ (a,y)) {y | (a,y) ∈ W})
    (f : F → V) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (n : ℕ)
    (p : A × E) (hp : p ∈ W) :
    iteratedFDeriv ℝ n (fun y => f (τ (p.1,y))) p.2 =
      FormalMultilinearSeries.taylorComp (fun k => iteratedFDeriv ℝ k f (τ p))
        (fun k => iteratedFDeriv ℝ k (fun y => τ (p.1,y)) p.2) n := by
  let S : Set E := {y | (p.1,y) ∈ W}
  have hS : IsOpen S := hW.preimage (continuous_const.prodMk continuous_id)
  have ht : Set.MapsTo (fun y => τ (p.1,y)) S U := fun y hy => hτ hy
  have hh := (hf.ftaylorSeriesWithin hU.uniqueDiffOn).comp
    ((hsm p.1).ftaylorSeriesWithin hS.uniqueDiffOn) ht
  have heq := hh.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := n) (by simp)
    hS.uniqueDiffOn hp
  rw [iteratedFDerivWithin_of_isOpen n hS hp] at heq
  apply heq.symm.trans
  congr 1
  · funext k
    exact iteratedFDerivWithin_of_isOpen k hU (hτ hp)
  · funext k
    exact iteratedFDerivWithin_of_isOpen k hS hp

theorem continuousOn_taylorComp {A : Type*} [TopologicalSpace A]
    (W : Set A) (q : A → FormalMultilinearSeries ℝ F V)
    (p : A → FormalMultilinearSeries ℝ E F)
    (hq : ∀ n, ContinuousOn (fun a => q a n) W)
    (hp : ∀ n, ContinuousOn (fun a => p a n) W) (n : ℕ) :
    ContinuousOn (fun a => (q a).taylorComp (p a) n) W := by
  unfold FormalMultilinearSeries.taylorComp
  apply continuousOn_finsetSum
  intro c _
  let L := c.compAlongOrderedFinpartitionL ℝ E F V
  have hL : ContinuousOn (fun a => L (q a c.length)) W :=
    L.continuous.comp_continuousOn (hq _)
  have hP : ContinuousOn (fun a => fun i : Fin c.length => p a (c.partSize i)) W :=
    continuousOn_pi.mpr fun i => hp _
  exact continuous_eval.comp_continuousOn (hL.prodMk hP)

theorem joint_spatial_jets_comp {A : Type*} [TopologicalSpace A]
    (W : Set (A × E)) (hW : IsOpen W) (U : Set F) (hU : IsOpen U)
    (τ : A × E → F) (hτ : Set.MapsTo τ W U) (hτc : ContinuousOn τ W)
    (hsm : ∀ a, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => τ (a,y)) {y | (a,y) ∈ W})
    (hj : ∀ n, ContinuousOn (fun p : A × E =>
      iteratedFDeriv ℝ n (fun y => τ (p.1,y)) p.2) W)
    (f : F → V) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (n : ℕ) :
    ContinuousOn (fun p : A × E => iteratedFDeriv ℝ n (fun y => f (τ (p.1,y))) p.2) W := by
  have hfc (k : ℕ) : ContinuousOn (fun p : A × E => iteratedFDeriv ℝ k f (τ p)) W := by
    have hh := hf.continuousOn_iteratedFDerivWithin (m := k) (by simp) hU.uniqueDiffOn
    have hh' : ContinuousOn (iteratedFDeriv ℝ k f) U := hh.congr (iteratedFDerivWithin_of_isOpen k hU).symm
    exact hh'.comp hτc hτ
  have hc := continuousOn_taylorComp W
    (fun p k => iteratedFDeriv ℝ k f (τ p))
    (fun p k => iteratedFDeriv ℝ k (fun y => τ (p.1,y)) p.2) hfc hj n
  apply hc.congr
  intro p hp
  exact spatial_jet_comp_formula W hW U hU τ hτ hsm f hf n p hp

end JetComposition

section WeightedBounds
open KPContLocalNorm
open scoped Topology ContDiff BigOperators
variable {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace A]

private lemma coord_sm {d : ℕ} (B : LocalBall d) (u : Space d → ℂ)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) u B.carrier) (l : List (Fin d)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (coordinateDerivativeList l u) B.carrier := by
  induction l with
  | nil => exact hu
  | cons i l ih => exact (ih.fderiv_of_isOpen Metric.isOpen_ball (by simp)).clm_apply contDiffOn_const

private lemma semi_nonneg {d m : ℕ} (B : LocalBall d) (K : Set (Space d))
    (hK : IsCompact K) (hKB : K ⊆ B.carrier) (u : Space d → ℂ)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) u B.carrier) :
    0 ≤ compactJetSeminorm m B K hK hKB u hu := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  exact norm_nonneg _

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
theorem compact_weighted_coordinate_jet_bound {d : ℕ}
    (W : Set (A × E)) (hW : IsOpen W) (K : Set (A × E)) (hK : IsCompact K) (hKW : K ⊆ W)
    (B : LocalBall d) (ψ : A × E → Space d) (hψ : ContinuousOn ψ W)
    (hψB : Set.MapsTo ψ W B.carrier)
    (hψsm : ∀ a, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ψ (a,y)) {y | (a,y) ∈ W})
    (hψj : ∀ i, ContinuousOn (fun p : A × E => iteratedFDeriv ℝ i (fun y => ψ (p.1,y)) p.2) W)
    (c : A × E → ℂ)
    (hcsm : ∀ a, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => c (a,y)) {y | (a,y) ∈ W})
    (hcj : ∀ i, ContinuousOn (fun p : A × E => iteratedFDeriv ℝ i (fun y => c (p.1,y)) p.2) W)
    (l : List (Fin d)) (n m : ℕ) (hnm : n + l.length ≤ m) :
    ∃ M : ℝ, 0 < M ∧ ∀ (u : Space d → ℂ) (hu : ContDiffOn ℝ (⊤ : ℕ∞) u B.carrier), ∀ p ∈ K,
      ‖iteratedFDeriv ℝ n (fun y => c (p.1,y) * coordinateDerivativeList l u (ψ (p.1,y))) p.2‖ ≤
        M * compactJetSeminorm m B (ψ '' K)
          (hK.image_of_continuousOn (hψ.mono hKW)) (fun z hz => by
            obtain ⟨p,hp,rfl⟩ := hz; exact hψB (hKW hp)) u hu := by
  let T (i : ℕ) : ℝ := ∑ a : Fin i → Fin d,
    ‖(ContinuousMultilinearMap.mkPiRing ℝ (Fin i) (1 : ℝ) |>.compContinuousLinearMap
      (fun j => EuclideanSpace.proj (a j)))‖
  let Tsum : ℝ := ∑ i ∈ Finset.range (n+1), T i
  have hT (i : ℕ) : 0 ≤ T i := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hTsum : 0 ≤ Tsum := Finset.sum_nonneg fun _ _ => hT _
  have hjc : ContinuousOn (fun p : A × E =>
      ∑ i ∈ Finset.range (n+1), (‖iteratedFDeriv ℝ i (fun y => c (p.1,y)) p.2‖ +
        ‖iteratedFDeriv ℝ i (fun y => ψ (p.1,y)) p.2‖)) K :=
    continuousOn_finsetSum _ fun i _ => ((hcj i).mono hKW).norm.add (((hψj i).mono hKW).norm)
  obtain ⟨b,hb⟩ := hK.exists_bound_of_continuousOn hjc
  let D : ℝ := max 0 b + 1
  have hD : 1 ≤ D := by dsimp [D]; exact le_add_of_nonneg_left (le_max_left _ _)
  have hDj (p : A × E) (hp : p ∈ K) (i : ℕ) (hi : i ≤ n) :
      ‖iteratedFDeriv ℝ i (fun y => c (p.1,y)) p.2‖ ≤ D ∧
      ‖iteratedFDeriv ℝ i (fun y => ψ (p.1,y)) p.2‖ ≤ D := by
    have hsumle := hb p hp
    have hs : ‖iteratedFDeriv ℝ i (fun y => c (p.1,y)) p.2‖ +
        ‖iteratedFDeriv ℝ i (fun y => ψ (p.1,y)) p.2‖ ≤ D := by
      apply (Finset.single_le_sum (fun j _ => add_nonneg (norm_nonneg _) (norm_nonneg _))
        (Finset.mem_range.mpr (show i < n+1 by omega))).trans
      exact (le_abs_self _).trans ((hb p hp).trans
        ((le_max_right 0 b).trans (le_add_of_nonneg_right zero_le_one)))
    exact ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans hs,
      (le_add_of_nonneg_left (norm_nonneg _)).trans hs⟩
  let M₀ := ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * D * ((n-i).factorial * Tsum * D^(n-i))
  have hM₀ : 0 ≤ M₀ := Finset.sum_nonneg fun i _ => by positivity
  refine ⟨M₀+1, add_pos_of_nonneg_of_pos hM₀ zero_lt_one, ?_⟩
  intro u hu p hp
  let J := compactJetSeminorm m B (ψ '' K)
    (hK.image_of_continuousOn (hψ.mono hKW)) (fun z hz => by
      obtain ⟨p,hp,rfl⟩ := hz; exact hψB (hKW hp)) u hu
  have hJ : 0 ≤ J := semi_nonneg _ _ _ _ _ _
  let S : Set E := {y | (p.1,y) ∈ W}
  have hS : IsOpen S := hW.preimage (continuous_const.prodMk continuous_id)
  have hpS : p.2 ∈ S := hKW hp
  have hmaps : Set.MapsTo (fun y => ψ (p.1,y)) S B.carrier := fun y hy => hψB hy
  have hsψ := hψsm p.1
  have hsu := coord_sm B u hu l
  have hcomp (q : ℕ) (hq : q ≤ n) :
      ‖iteratedFDeriv ℝ q (fun y => coordinateDerivativeList l u (ψ (p.1,y))) p.2‖ ≤
        q.factorial * (Tsum * J) * D^q := by
    have hout (i : ℕ) (hi : i ≤ q) :
        ‖iteratedFDerivWithin ℝ i (coordinateDerivativeList l u) B.carrier (ψ p)‖ ≤ Tsum * J := by
      rw [iteratedFDerivWithin_of_isOpen i (show IsOpen B.carrier from Metric.isOpen_ball) (hψB (hKW hp))]
      apply (iterated_coordinate_controlled B (ψ '' K) _ _ u hu l i (show i+l.length ≤ m by omega) (ψ p) ⟨p,hp,rfl⟩).trans
      change T i * J ≤ Tsum * J
      exact mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun j _ => hT j) (Finset.mem_range.mpr (by omega))) hJ
    have hin (i : ℕ) (hi1 : 1 ≤ i) (hiq : i ≤ q) :
        ‖iteratedFDerivWithin ℝ i (fun y => ψ (p.1,y)) S p.2‖ ≤ D^i := by
      rw [iteratedFDerivWithin_of_isOpen i hS hpS]
      exact (hDj p hp i (hiq.trans hq)).2.trans (le_self_pow₀ hD (by omega))
    have hh := norm_iteratedFDerivWithin_comp_le hsu hsψ (by simp : (q : ℕ∞ω) ≤ (⊤ : ℕ∞))
      (show IsOpen B.carrier from Metric.isOpen_ball).uniqueDiffOn hS.uniqueDiffOn hmaps hpS hout hin
    rw [iteratedFDerivWithin_of_isOpen q hS hpS] at hh
    exact hh
  have hmul := norm_iteratedFDerivWithin_mul_le (hcsm p.1) (hsu.comp hsψ hmaps)
    hS.uniqueDiffOn hpS (by simp : (n : ℕ∞ω) ≤ (⊤ : ℕ∞))
  rw [iteratedFDerivWithin_of_isOpen n hS hpS] at hmul
  have hrewrite (i : ℕ) :
      iteratedFDerivWithin ℝ i (fun y => c (p.1,y)) S p.2 = iteratedFDeriv ℝ i (fun y => c (p.1,y)) p.2 :=
    iteratedFDerivWithin_of_isOpen i hS hpS
  have hrewrite' (i : ℕ) :
      iteratedFDerivWithin ℝ i (fun y => coordinateDerivativeList l u (ψ (p.1,y))) S p.2 =
      iteratedFDeriv ℝ i (fun y => coordinateDerivativeList l u (ψ (p.1,y))) p.2 :=
    iteratedFDerivWithin_of_isOpen i hS hpS
  have hmul' : ‖iteratedFDeriv ℝ n
      (fun y => c (p.1,y) * coordinateDerivativeList l u (ψ (p.1,y))) p.2‖ ≤
      ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i (fun y => c (p.1,y)) p.2‖ *
        ‖iteratedFDeriv ℝ (n-i) (fun y => coordinateDerivativeList l u (ψ (p.1,y))) p.2‖ := by
    apply hmul.trans
    apply Finset.sum_le_sum
    intro i hi
    rw [hrewrite]
    rw [iteratedFDerivWithin_of_isOpen (n-i) hS hpS]
    exact le_rfl
  apply hmul'.trans
  calc
    _ ≤ ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * D * ((n-i).factorial * (Tsum * J) * D^(n-i)) := by
      apply Finset.sum_le_sum
      intro i hi
      have hin : i ≤ n := by simp only [Finset.mem_range] at hi; omega
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hDj p hp i hin).1 (by positivity))
        (hcomp (n-i) (Nat.sub_le _ _)) (norm_nonneg _) (by positivity)
    _ = M₀ * J := by
      dsimp [M₀]
      simp only [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ ≤ (M₀+1) * J := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hJ

private lemma smooth_list_sum {d : ℕ} (B : LocalBall d) (u : Space d → ℂ)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) u B.carrier) (W : Set (A × E))
    (ψ : A × E → Space d) (hψB : Set.MapsTo ψ W B.carrier)
    (hψsm : ∀ a, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ψ (a,y)) {y | (a,y) ∈ W})
    (ts : List ((A × E → ℂ) × List (Fin d)))
    (hts : ∀ t ∈ ts, ∀ a, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => t.1 (a,y)) {y | (a,y) ∈ W}) :
    ∀ a, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y => (ts.map (fun t => t.1 (a,y) * coordinateDerivativeList t.2 u (ψ (a,y)))).sum)
      {y | (a,y) ∈ W} := by
  have hc (l : List (Fin d)) : ContDiffOn ℝ (⊤ : ℕ∞) (coordinateDerivativeList l u) B.carrier := by
    induction l with
    | nil => exact hu
    | cons i l ih => exact (ih.fderiv_of_isOpen Metric.isOpen_ball (by simp)).clm_apply contDiffOn_const
  induction ts with
  | nil => intro a; exact contDiffOn_const
  | cons t ts ih =>
    intro a
    exact ((hts t (by simp) a).mul ((hc t.2).comp (hψsm a) (fun y hy => hψB hy))).add
      (ih (fun t ht => hts t (by simp [ht])) a)

set_option maxHeartbeats 600000 in
theorem compact_list_coordinate_jet_bound {d : ℕ}
    (W : Set (A × E)) (hW : IsOpen W) (K : Set (A × E)) (hK : IsCompact K) (hKW : K ⊆ W)
    (B : LocalBall d) (ψ : A × E → Space d) (hψ : ContinuousOn ψ W)
    (hψB : Set.MapsTo ψ W B.carrier)
    (hψsm : ∀ a, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ψ (a,y)) {y | (a,y) ∈ W})
    (hψj : ∀ i, ContinuousOn (fun p : A × E => iteratedFDeriv ℝ i (fun y => ψ (p.1,y)) p.2) W)
    (ts : List ((A × E → ℂ) × List (Fin d)))
    (hts : ∀ t ∈ ts, (∀ a, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => t.1 (a,y)) {y | (a,y) ∈ W}) ∧
      (∀ i, ContinuousOn (fun p : A × E => iteratedFDeriv ℝ i (fun y => t.1 (p.1,y)) p.2) W))
    (n m : ℕ) (hnm : ∀ t ∈ ts, n + t.2.length ≤ m) :
    ∃ M : ℝ, 0 < M ∧ ∀ (u : Space d → ℂ) (hu : ContDiffOn ℝ (⊤ : ℕ∞) u B.carrier), ∀ p ∈ K,
      ‖iteratedFDeriv ℝ n (fun y => (ts.map
        (fun t => t.1 (p.1,y) * coordinateDerivativeList t.2 u (ψ (p.1,y)))).sum) p.2‖ ≤
        M * compactJetSeminorm m B (ψ '' K)
          (hK.image_of_continuousOn (hψ.mono hKW)) (fun z hz => by
            obtain ⟨p,hp,rfl⟩ := hz; exact hψB (hKW hp)) u hu := by
  induction ts with
  | nil =>
    refine ⟨1,zero_lt_one,?_⟩
    intro u hu p hp
    simp only [List.map_nil,List.sum_nil,iteratedFDeriv_fun_zero]
    have hJ : 0 ≤ compactJetSeminorm m B (ψ '' K)
        (hK.image_of_continuousOn (hψ.mono hKW)) (fun z hz => by
          obtain ⟨p,hp,rfl⟩ := hz; exact hψB (hKW hp)) u hu := by
      letI : CompactSpace (ψ '' K) := isCompact_iff_compactSpace.mp (hK.image_of_continuousOn (hψ.mono hKW))
      exact norm_nonneg _
    simpa using hJ
  | cons t ts ih =>
    obtain ⟨M,hM,hMb⟩ := compact_weighted_coordinate_jet_bound W hW K hK hKW B ψ hψ hψB
      hψsm hψj t.1 (hts t (by simp)).1 (hts t (by simp)).2 t.2 n m (hnm t (by simp))
    obtain ⟨N,hN,hNb⟩ := ih (fun t ht => hts t (by simp [ht])) (fun t ht => hnm t (by simp [ht]))
    refine ⟨M+N,add_pos hM hN,?_⟩
    intro u hu p hp
    have hS : IsOpen {y | (p.1,y) ∈ W} := hW.preimage (continuous_const.prodMk continuous_id)
    have htail := smooth_list_sum B u hu W ψ hψB hψsm ts (fun t ht => (hts t (by simp [ht])).1) p.1
    have hc (l : List (Fin d)) : ContDiffOn ℝ (⊤ : ℕ∞) (coordinateDerivativeList l u) B.carrier := by
      induction l with
      | nil => exact hu
      | cons i l ih => exact (ih.fderiv_of_isOpen Metric.isOpen_ball (by simp)).clm_apply contDiffOn_const
    have hhead := ((hts t (by simp)).1 p.1).mul ((hc t.2).comp (hψsm p.1) (fun y hy => hψB hy))
    simp only [List.map_cons,List.sum_cons]
    have hadd := iteratedFDeriv_add_apply (i := n) (hhead p.2 (hKW hp) |>.contDiffAt (hS.mem_nhds (hKW hp)) |>.of_le (by simp))
      (htail p.2 (hKW hp) |>.contDiffAt (hS.mem_nhds (hKW hp)) |>.of_le (by simp))
    change iteratedFDeriv ℝ n (fun y => t.1 (p.1,y) * coordinateDerivativeList t.2 u (ψ (p.1,y)) +
      (ts.map (fun t => t.1 (p.1,y) * coordinateDerivativeList t.2 u (ψ (p.1,y)))).sum) p.2 = _ at hadd
    rw [hadd]
    exact (norm_add_le _ _).trans ((add_le_add (hMb u hu p hp) (hNb u hu p hp)).trans_eq (add_mul _ _ _).symm)

end WeightedBounds

section FinalAssembly
open KPContLocalNorm KPContRightJets
open scoped Topology ContDiff BigOperators

private theorem combo_expansion {d m b : ℕ} {U : Set (Space m)} {V : Set (Space d)}
    (hU : IsOpen U) (hV : IsOpen V) (π : Space m → Space d)
    (fields : Fin b → Space m → Space m)
    (hπ : ContDiffOn ℝ (⊤ : ℕ∞) π U)
    (hf : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fields i) U)
    (himage : Set.MapsTo π U V) (D : List (ℂ × List (Fin b))) :
    ∃ ts : List ((Space m → ℂ) × List (Fin d)),
      (∀ t ∈ ts, ContDiffOn ℝ (⊤ : ℕ∞) t.1 U ∧ t.2.length ≤ combinationOrder D) ∧
      ∀ u : Space d → ℂ, ContDiffOn ℝ (⊤ : ℕ∞) u V → ∀ x ∈ U,
        rightCombination fields D (fun y => u (π y)) x =
          (ts.map (fun t => t.1 x * coordinateDerivativeList t.2 u (π x))).sum := by
  induction D with
  | nil => exact ⟨[], by simp, fun u hu x hx => rfl⟩
  | cons t D ih =>
    obtain ⟨ts,hts,heq⟩ := smooth_word_coefficient_expansion hU hV π (fun _ => 1)
      fields hπ contDiffOn_const hf (by rintro _ ⟨x,hx,rfl⟩; exact himage hx) t.2
    obtain ⟨rs,hrs,hreq⟩ := ih
    let ss := ts.map (fun s => ((fun x => t.1 * s.1 x),s.2)) ++ rs
    refine ⟨ss,?_,?_⟩
    · intro s hs
      rcases List.mem_append.mp hs with hs | hs
      · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hs
        exact ⟨contDiffOn_const.mul (hts q hq).1, (hts q hq).2.trans (by simp [combinationOrder])⟩
      · exact ⟨(hrs s hs).1, (hrs s hs).2.trans (by simp [combinationOrder])⟩
    · intro u hu x hx
      have hw := heq u hu x hx
      have hsl : scalarLift π (fun _ => (1 : ℂ)) u = (fun y => u (π y)) := by
        funext y; exact one_mul _
      rw [hsl] at hw
      change t.1 * rightWord fields t.2 (fun y => u (π y)) x +
        rightCombination fields D (fun y => u (π y)) x = _
      rw [hw,hreq u hu x hx]
      simp only [ss,List.map_append,List.sum_append,List.map_map,Function.comp_def]
      rw [← List.sum_map_mul_left]
      congr 2
      apply List.map_congr_left
      intro q hq
      exact (mul_assoc t.1 (q.1 x) (coordinateDerivativeList q.2 u (π x))).symm

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)

set_option maxHeartbeats 600000 in
private theorem local_compact_bound
    (D : KPContActualCommonDiskRightHolomorphy.Combination F) (n : ℕ)
    (g : G F ζ hζ) (x : ArchCoordinates F) (hx : x ∈ archDomain F) :
    ∃ W : Set (G F ζ hζ × ArchCoordinates F), IsOpen W ∧ (g,x) ∈ W ∧
    ∃ A : KPContActualSmoothLineGluing.ChartBall F ζ hζ U R P H,
    ∃ ψ : G F ζ hζ × ArchCoordinates F → Space (KPCuspLogShape.dimension F * 3),
      ∃ hψ : ContinuousOn ψ W, ∃ hψA : Set.MapsTo ψ W A.ball.carrier,
      (∀ p ∈ W, KPContActualCommonDiskRightHolomorphy.baseProjection F ζ hζ U (p.1 * archChart F ζ hζ p.2) =
        KPContActualChartRestrictionDensity.basePoint F ζ hζ U R P H A.component (ψ p)) ∧
      ∀ K : Set (G F ζ hζ × ArchCoordinates F), ∀ hK : IsCompact K, ∀ hKW : K ⊆ W,
      ∃ M : ℝ, 0 < M ∧
        ∀ u : KPContSectorSmoothFramesSupport.Sections F ζ hζ U R P H,
        ∀ hu : ContDiffOn ℝ (⊤ : ℕ∞)
          (KPContActualSmoothLineGluing.coefficient F ζ hζ U R P H u A) A.ball.carrier,
        ∀ p ∈ K,
          ‖iteratedFDeriv ℝ n
            (fun y => KPContActualCommonDiskRightHolomorphy.rightCombination F ζ hζ D
              (KPContActualCommonDiskRightHolomorphy.lift F ζ hζ U R P H u)
              (p.1 * archChart F ζ hζ y)) p.2‖ ≤
            M * compactJetSeminorm (n + combinationOrder D) A.ball (ψ '' K)
              (hK.image_of_continuousOn (hψ.mono hKW))
              (by rintro _ ⟨p,hp,rfl⟩; exact hψA (hKW hp))
              (KPContActualSmoothLineGluing.coefficient F ζ hζ U R P H u A) hu := by
  obtain ⟨Q,W,hWo,hgx,hWd,A,ρ,τ,hρ,hρA,hτ,hτQ,hτsm,hτj,hbase,hwords⟩ :=
    local_moving_word_normal_form F ζ hζ U R P H g x hx
  let ψ : G F ζ hζ × ArchCoordinates F → Space (KPCuspLogShape.dimension F * 3) := ρ ∘ τ
  have hψ : ContinuousOn ψ W := hρ.continuousOn.comp hτ hτQ
  have hψA : Set.MapsTo ψ W A.ball.carrier := hρA.comp hτQ
  have hψsm (a : G F ζ hζ) : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ψ (a,y)) {y | (a,y) ∈ W} :=
    hρ.comp (hτsm a) (fun y hy => hτQ hy)
  have hψj (i : ℕ) : ContinuousOn (fun p : G F ζ hζ × ArchCoordinates F =>
      iteratedFDeriv ℝ i (fun y => ψ (p.1,y)) p.2) W :=
    joint_spatial_jets_comp W hWo Q.T.carrier Metric.isOpen_ball τ hτQ hτ hτsm hτj ρ hρ i
  obtain ⟨ts,hts,heq⟩ := combo_expansion Metric.isOpen_ball Metric.isOpen_ball ρ Q.fields
    hρ Q.identification.fields_smooth hρA D
  let ss : List (((G F ζ hζ × ArchCoordinates F) → ℂ) × List (Fin (KPCuspLogShape.dimension F * 3))) :=
    ts.map (fun t => (t.1 ∘ τ,t.2))
  have hss : ∀ s ∈ ss,
      (∀ a, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => s.1 (a,y)) {y | (a,y) ∈ W}) ∧
      (∀ i, ContinuousOn (fun p : G F ζ hζ × ArchCoordinates F => iteratedFDeriv ℝ i (fun y => s.1 (p.1,y)) p.2) W) := by
    intro s hs
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hs
    refine ⟨fun a => (hts t ht).1.comp (hτsm a) (fun y hy => hτQ hy), ?_⟩
    intro i
    exact joint_spatial_jets_comp W hWo Q.T.carrier Metric.isOpen_ball τ hτQ hτ hτsm hτj t.1 (hts t ht).1 i
  have hlen : ∀ s ∈ ss, n + s.2.length ≤ n + combinationOrder D := by
    intro s hs
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hs
    exact Nat.add_le_add_left (hts t ht).2 n
  have hidentity (u : KPContSectorSmoothFramesSupport.Sections F ζ hζ U R P H)
      (hu : ContDiffOn ℝ (⊤ : ℕ∞) (KPContActualSmoothLineGluing.coefficient F ζ hζ U R P H u A) A.ball.carrier)
      (p : G F ζ hζ × ArchCoordinates F) (hp : p ∈ W) :
      KPContActualCommonDiskRightHolomorphy.rightCombination F ζ hζ D
        (KPContActualCommonDiskRightHolomorphy.lift F ζ hζ U R P H u)
        (p.1 * archChart F ζ hζ p.2) =
      (ss.map (fun t => t.1 p * coordinateDerivativeList t.2
        (KPContActualSmoothLineGluing.coefficient F ζ hζ U R P H u A) (ψ p))).sum := by
    have hw := hwords u hu
    have hD : KPContActualCommonDiskRightHolomorphy.rightCombination F ζ hζ D
        (KPContActualCommonDiskRightHolomorphy.lift F ζ hζ U R P H u)
        (p.1 * archChart F ζ hζ p.2) =
        rightCombination Q.fields D (fun y => KPContActualSmoothLineGluing.coefficient F ζ hζ U R P H u A (ρ y)) (τ p) := by
      unfold KPContActualCommonDiskRightHolomorphy.rightCombination rightCombination
      congr 1
      apply List.map_congr_left
      intro t ht
      rw [hw t.2 p hp]
    rw [hD,heq _ hu _ (hτQ hp)]
    simp only [ss,List.map_map,Function.comp_def,ψ]
  refine ⟨W,hWo,hgx,A,ψ,hψ,hψA,hbase,?_⟩
  intro K hK hKW
  obtain ⟨M,hM,hMb⟩ := compact_list_coordinate_jet_bound W hWo K hK hKW A.ball ψ hψ hψA
    hψsm hψj ss hss n (n+combinationOrder D) hlen
  refine ⟨M,hM,?_⟩
  intro u hu p hp
  have hS : IsOpen {y | (p.1,y) ∈ W} := hWo.preimage (continuous_const.prodMk continuous_id)
  have hevent : (fun y => KPContActualCommonDiskRightHolomorphy.rightCombination F ζ hζ D
      (KPContActualCommonDiskRightHolomorphy.lift F ζ hζ U R P H u)
      (p.1 * archChart F ζ hζ y)) =ᶠ[nhds p.2]
      (fun y => (ss.map (fun t => t.1 (p.1,y) * coordinateDerivativeList t.2
        (KPContActualSmoothLineGluing.coefficient F ζ hζ U R P H u A) (ψ (p.1,y)))).sum) :=
    Filter.eventually_of_mem (hS.mem_nhds (hKW hp)) fun y hy => hidentity u hu (p.1,y) hy
  rw [(hevent.iteratedFDeriv (𝕜 := ℝ) n).eq_of_nhds]
  exact hMb _ hu p hp

end FinalAssembly

set_option maxHeartbeats 1200000 in
theorem actual_moving_compact_joint_jet_bound
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (C : Set (G F ζ hζ)) (hC : IsCompact C)
    (X : Set (ArchCoordinates F)) (hX : IsCompact X) (hXd : X ⊆ archDomain F)
    (D : KPContActualCommonDiskRightHolomorphy.Combination F) (n : ℕ) :
    ∃ (cover : KPContActualCommonDiskRightHolomorphy.CompactBaseCover
        F ζ hζ U R P H (C * (archChart F ζ hζ '' X))) (M : ℝ),
      0 < M ∧
      ∀ (u : KPContSectorSmoothFramesSupport.Sections F ζ hζ U R P H)
        (hu : ∀ j, ContDiffOn ℝ (⊤ : ℕ∞)
          (KPContActualSmoothLineGluing.coefficient F ζ hζ U R P H u (cover.chart j))
          (cover.chart j).ball.carrier),
        ∀ g ∈ C, ∀ x ∈ X,
          ‖iteratedFDeriv ℝ n
            (fun y => KPContActualCommonDiskRightHolomorphy.rightCombination F ζ hζ D
              (KPContActualCommonDiskRightHolomorphy.lift F ζ hζ U R P H u)
              (g * archChart F ζ hζ y)) x‖ ≤
            M * ∑ j, KPContLocalNorm.compactJetSeminorm
              (n + KPContRightJets.combinationOrder D) (cover.chart j).ball
              (cover.compact j) (cover.isCompact j) (cover.contained j)
              (KPContActualSmoothLineGluing.coefficient F ζ hζ U R P H u (cover.chart j))
              (hu j) := by
  letI : IsTopologicalGroup (G F ζ hζ) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
  let S : Set (G F ζ hζ × ArchCoordinates F) := C ×ˢ X
  have hS : IsCompact S := hC.prod hX
  choose W hWo hpW A ψ hψ hψA hbase hbound using
    (fun p : S => local_compact_bound F ζ hζ U R P H D n p.val.1 p.val.2 (hXd p.property.2))
  have hcover : S ⊆ ⋃ p : S, W p := by
    intro p hp
    exact Set.mem_iUnion.mpr ⟨⟨p,hp⟩,hpW ⟨p,hp⟩⟩
  obtain ⟨t,ht⟩ := hS.elim_finite_subcover W hWo hcover
  obtain ⟨K,hK,hKW,hSK⟩ := hS.finite_compact_cover t W (fun p _ => hWo p) ht
  let e : Fin t.card ≃ t := t.equivFin.symm
  let charts : Fin t.card → KPContActualSmoothLineGluing.ChartBall F ζ hζ U R P H := fun j => A (e j).val
  let compacts : Fin t.card → Set (KPContLocalNorm.Space (KPCuspLogShape.dimension F * 3)) :=
    fun j => ψ (e j).val '' K (e j).val
  have hcp (j : Fin t.card) : IsCompact (compacts j) :=
    (hK _).image_of_continuousOn ((hψ _).mono (hKW _))
  have hcb (j : Fin t.card) : compacts j ⊆ (charts j).ball.carrier := by
    rintro _ ⟨p,hp,rfl⟩
    exact hψA _ (hKW _ hp)
  let base := ⋃ j : Fin t.card,
    KPContActualChartRestrictionDensity.basePoint F ζ hζ U R P H (charts j).component '' compacts j
  have hbc : IsCompact base := isCompact_iUnion (fun j =>
    (hcp j).image (base_continuous F ζ hζ U R P H (charts j).component))
  have hpcover (p : G F ζ hζ × ArchCoordinates F) (hp : p ∈ S) :
      ∃ j : Fin t.card, p ∈ K (e j).val := by
    rw [hSK] at hp
    obtain ⟨q,hqt,hpq⟩ := Set.mem_iUnion₂.mp hp
    obtain ⟨j,hj⟩ := e.surjective ⟨q,hqt⟩
    exact ⟨j,by simpa only [hj] using hpq⟩
  have hproject : KPContActualCommonDiskRightHolomorphy.baseProjection F ζ hζ U ''
      (C * (archChart F ζ hζ '' X)) ⊆ base := by
    rintro z ⟨g,hg,rfl⟩
    obtain ⟨a,ha,b,hb,rfl⟩ := hg
    obtain ⟨x,hx,rfl⟩ := hb
    obtain ⟨j,hj⟩ := hpcover (a,x) ⟨ha,hx⟩
    rw [hbase _ (a,x) (hKW _ hj)]
    exact Set.mem_iUnion.mpr ⟨j,⟨ψ (e j).val (a,x),⟨(a,x),hj,rfl⟩,rfl⟩⟩
  let cover : KPContActualCommonDiskRightHolomorphy.CompactBaseCover
      F ζ hζ U R P H (C * (archChart F ζ hζ '' X)) :=
    ⟨t.card,charts,compacts,hcp,hcb,base,hbc,rfl,hproject⟩
  choose b hb hbnd using (fun j : Fin t.card => hbound (e j).val (K (e j).val) (hK _) (hKW _))
  let M := (∑ j, b j) + 1
  refine ⟨cover,M,by
    dsimp [M]
    exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg (fun i _ => (hb i).le)) zero_lt_one,?_⟩
  intro u hu g hg x hx
  obtain ⟨j,hj⟩ := hpcover (g,x) ⟨hg,hx⟩
  let Q : Fin t.card → ℝ := fun i => KPContLocalNorm.compactJetSeminorm
    (n+KPContRightJets.combinationOrder D) (charts i).ball (compacts i) (hcp i) (hcb i)
    (KPContActualSmoothLineGluing.coefficient F ζ hζ U R P H u (charts i)) (hu i)
  have hQ (i : Fin t.card) : 0 ≤ Q i := by
    letI : CompactSpace (compacts i) := isCompact_iff_compactSpace.mp (hcp i)
    exact norm_nonneg _
  have hQj : Q j ≤ ∑ i, Q i := Finset.single_le_sum (fun i _ => hQ i) (Finset.mem_univ j)
  have hbj : b j ≤ M := (Finset.single_le_sum (fun i _ => (hb i).le) (Finset.mem_univ j)).trans
    (le_add_of_nonneg_right zero_le_one)
  exact (hbnd j u (hu j) (g,x) hj).trans
    (mul_le_mul hbj hQj (hQ j) (by
      dsimp [M]
      exact add_nonneg (Finset.sum_nonneg (fun i _ => (hb i).le)) zero_le_one))

end DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualMovingCompactGeometry

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.SmoothSections.CoherentSpatialSeries
section






noncomputable section
open scoped Classical NumberField Topology ContDiff BigOperators
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualCoherentSpatialSeries

open KPContLocalNorm KPContSectorSmoothFramesSupport
open KPContActualCommonDiskRightHolomorphy

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)

 theorem coefficient_phase (u : Sections F ζ hζ U R P H)
    (A : KPContActualSmoothLineGluing.ChartBall F ζ hζ U R P H)
    (ε : rootsOfUnity 3 F)
    (hε : A.phase = KPContSectorPhaseComponentCharts.phaseClass F ζ hζ U ε) :
    KPContActualSmoothLineGluing.coefficient F ζ hζ U R P H u A =
      fun x => (KPContSectorCoveredQuotientVocabulary.chi F ζ hζ ε : ℂ) *
        (u A.component).val (KPContActualChartRestrictionDensity.coordinates F x) := by
  funext x
  unfold KPContActualSmoothLineGluing.coefficient
  rw [hε, KPContActualChartRestrictionDensity.frameCoefficient_class,
    KPContSectorLineL2Isometry.scalarRepresentative_eq_symm,
    LinearEquiv.apply_symm_apply]

def coefficientMap (A : KPContActualSmoothLineGluing.ChartBall F ζ hζ U R P H) :
    Sections F ζ hζ U R P H →ₗ[ℂ] (Space (KPCuspLogShape.dimension F * 3) → ℂ) where
  toFun u := KPContActualSmoothLineGluing.coefficient F ζ hζ U R P H u A
  map_add' u v := by
    obtain ⟨ε, hε⟩ := QuotientGroup.mk'_surjective
      (KPContSectorPhaseComponentCharts.centralLevel F ζ hζ U) A.phase
    rw [coefficient_phase F ζ hζ U R P H (u + v) A ε hε.symm,
      coefficient_phase F ζ hζ U R P H u A ε hε.symm,
      coefficient_phase F ζ hζ U R P H v A ε hε.symm]
    funext x
    exact mul_add _ _ _
  map_smul' c u := by
    obtain ⟨ε, hε⟩ := QuotientGroup.mk'_surjective
      (KPContSectorPhaseComponentCharts.centralLevel F ζ hζ U) A.phase
    rw [coefficient_phase F ζ hζ U R P H (c • u) A ε hε.symm,
      coefficient_phase F ζ hζ U R P H u A ε hε.symm]
    funext x
    change _ * (c * _) = c * (_ * _)
    ring

private theorem compactJet_le {d m : ℕ} (B : LocalBall d)
    (K : Set (Space d)) (hK : IsCompact K) (hKB : K ⊆ B.carrier)
    (u : Space d → ℂ) (hu : ContDiffOn ℝ (⊤ : ℕ∞) u B.carrier)
    {δ : ℝ} (hδ : 0 ≤ δ) (hb : ∀ α : MultiIndex d m, ∀ x : K,
      ‖coordinateDerivative α u x‖ ≤ δ) :
    compactJetSeminorm m B K hK hKB u hu ≤ δ := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  apply (pi_norm_le_iff_of_nonneg hδ).mpr
  intro α
  exact (ContinuousMap.norm_le _ hδ).mpr (hb α)

theorem coherentSeries_moving_jets
    (W : ℂ → smoothSections F ζ hζ U R P H)
    (b : ℕ → smoothSections F ζ hζ U R P H) (c : ℂ) (ρ : ℝ)
    (hseries : CoherentSeries F ζ hζ U R P H W b c ρ)
    (C : Set (G F ζ hζ)) (hC : IsCompact C)
    (X : Set (ArchCoordinates F)) (hX : IsCompact X) (hXd : X ⊆ archDomain F)
    (D : Combination F) (n : ℕ) :
    ∀ r : ℝ, 0 ≤ r → r < ρ → ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ L ≥ N, ∀ s ∈ Metric.closedBall c r, ∀ g ∈ C, ∀ x ∈ X,
        ‖iteratedFDeriv ℝ n
          (fun y => rightCombination F ζ hζ D
            (lift F ζ hζ U R P H
              ((∑ j ∈ Finset.range L, (s - c) ^ j • b j) - W s).val)
            (g * archChart F ζ hζ y)) x‖ < ε := by
  intro r hr hrρ ε hε
  obtain ⟨cover, M, hM, hbnd⟩ :=
    ActualMovingCompactGeometry.actual_moving_compact_joint_jet_bound
      F ζ hζ U R P H C hC X hX hXd D n
  let δ := ε / (M * (cover.count + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hlocal (j : Fin cover.count) := hseries (cover.chart j)
  choose N hN using fun j : Fin cover.count =>
    (hlocal j).2.2 (cover.compact j) (cover.isCompact j) (cover.contained j)
      (n + KPContRightJets.combinationOrder D) r hr hrρ δ hδ
  refine ⟨Finset.univ.sup N, ?_⟩
  intro L hL s hs g hg x hx
  let u : smoothSections F ζ hζ U R P H :=
    (∑ j ∈ Finset.range L, (s - c) ^ j • b j) - W s
  have hcoeff (j : Fin cover.count) :
      KPContActualSmoothLineGluing.coefficient F ζ hζ U R P H u.val (cover.chart j) =
        fun y => (∑ q ∈ Finset.range L, (s - c) ^ q *
          KPContActualSmoothLineGluing.coefficient F ζ hζ U R P H (b q).val (cover.chart j) y) -
          KPContActualSmoothLineGluing.coefficient F ζ hζ U R P H (W s).val (cover.chart j) y := by
    change coefficientMap F ζ hζ U R P H (cover.chart j) u.val = _
    simp only [u, Submodule.coe_sub, Submodule.coe_sum, Submodule.coe_smul,
      map_sub, map_sum, map_smul]
    funext y
    simp [coefficientMap, Finset.sum_apply]
  have hu (j : Fin cover.count) : ContDiffOn ℝ (⊤ : ℕ∞)
      (KPContActualSmoothLineGluing.coefficient F ζ hζ U R P H u.val (cover.chart j))
      (cover.chart j).ball.carrier := by
    rw [hcoeff j]
    exact (ContDiffOn.sum (fun q _ => contDiffOn_const.mul ((hlocal j).1 q))).sub
      ((hlocal j).2.1 s (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hs).trans_lt hrρ)))
  have hp (j : Fin cover.count) : compactJetSeminorm
      (n + KPContRightJets.combinationOrder D) (cover.chart j).ball
      (cover.compact j) (cover.isCompact j) (cover.contained j)
      (KPContActualSmoothLineGluing.coefficient F ζ hζ U R P H u.val (cover.chart j))
      (hu j) ≤ δ := by
    apply compactJet_le _ _ _ _ _ _ hδ.le
    intro α y
    rw [hcoeff j]
    exact le_of_lt (hN j L ((Finset.le_sup (Finset.mem_univ j)).trans hL) s hs α y)
  have hbound := hbnd u.val hu g hg x hx
  apply lt_of_le_of_lt hbound
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => hp j)) hM.le)
  have hden : 0 < M * (cover.count + 1) := by positivity
  have heq : M * (cover.count + 1) * δ = ε := by
    dsimp [δ]
    field_simp
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  nlinarith

end DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualCoherentSpatialSeries

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.ClearedGerms.UniformCuspidalCenterDisk
section










noncomputable section
open scoped Classical NumberField Topology
open MeasureTheory Filter

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open _root_.DedekindZetaZeroFree.KPContActualChamberCasimirJets.CuspAnalytic renaming scalar_cusp_frame → scalar_cusp_frame

namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.CommonSphericalDisk.PolarDetection

section Actual
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
local notation "Smooth" => KPContActualAllCuspSource.SmoothSections F ζ hζ C R P H U
local notation "Hilbert" => KPContActualAllCuspSource.Sector F ζ hζ C R P H U

variable (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ
  (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H)
variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
variable (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
variable {T : ℝ}
variable (buffer : KPContActualCollarBuffer.CollarBuffer F ζ hζ
  (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H T)
variable (f : ℂ → S)
variable (χ : KPContActualAllCuspSource.Cusps F ζ hζ C R P H U → KPCutoffSource.SmoothCuspCutoff T)
variable (source : KPContActualAllCuspSource.Source F ζ hζ C R P H U ι buffer
  KPContinuation.spectralDomain f χ)

end Actual

open _root_.DedekindZetaZeroFree.KPContActualSphericalFlatStage renaming stageConclusions → stageConclusions
open Filter
open _root_.DedekindZetaZeroFree.KPContActualSphericalFlatStage renaming stageConclusions → stageConclusions

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

open MeasureTheory Filter
open _root_.DedekindZetaZeroFree.KPContActualSphericalFlatStage renaming stageConclusions → stageConclusions

variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)

section ActualSourceChamberPin
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
variable (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ
  (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H)
variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
variable (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U) (hι : Function.Injective ι)
variable (f : ℂ → S) (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
variable {T : ℝ} (buffer : KPContActualCollarBuffer.CollarBuffer F ζ hζ
  (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H T)
variable (χ : KPContActualAllCuspSource.Cusps F ζ hζ C R P H U → KPCutoffSource.SmoothCuspCutoff T)
variable (source : KPContActualAllCuspSource.Source F ζ hζ C R P H U ι buffer KPContinuation.spectralDomain f χ)
variable (V : ℂ → KPContActualAllCuspSource.SmoothSections F ζ hζ C R P H U)
variable (hV : KPContActualCutoffPlusClearedGerm.Properties F ζ hζ C R P H U R.adelicHaar R.adelic_isHaar rfl
  ι KPContinuation.spectralDomain f χ realization buffer source V)

end ActualSourceChamberPin

section ActualKernelPeriodTransport

open NumberField
open KPContFlatCuspIncomingEvaluation
open KPMsResidualTailRestoration.SharpConstantTerm.FiberStability
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
variable (Z : KPContActualAllCuspSource.SmoothSections F ζ hζ C R P H U)
local notation "lZ" => KPContActualCommonDiskRightHolomorphy.lift F ζ hζ (atlasLevel F ζ hζ C R P H U) R P H Z.val
variable (a : Cusps F ζ hζ C R P H U) (t : ℝ) (b : KPCuspCharts.Shape F)
 theorem section_localGroup_frame (x : KPCuspCharts.Horizontal F) :
    lZ (localGroup F ζ hζ C R P H U a t x b 1) =
      KPContActualCutoffSmoothDescent.frameValue F ζ hζ C R P H U Z a ((x,b),t) := by
  let e := (KPContSectorLineL2Isometry.scalarRepresentative F ζ hζ (atlasLevel F ζ hζ C R P H U) R P H Z.val)
  unfold KPContActualCommonDiskRightHolomorphy.lift
  rw [localGroup, KPContSectorScalarLineAlgebra.group_lift_formula,
    KPContSectorArchSphericalFibers.archBasepoint_iwasawaSection]
  rw [scalar_cusp_frame F ζ hζ C R P H U a e _ 1]
  simp only [map_one, Units.val_one, one_mul]
  dsimp only [e]
  rw [KPContSectorLineL2Isometry.scalarRepresentative_eq_symm, LinearEquiv.apply_symm_apply]
  rfl
 theorem section_arch_root_orbit (x : InfiniteAdeleRing F) :
    lZ (KPGlobalTorusFunctionData.N F ζ hζ (x,0) * localGroup F ζ hζ C R P H U a t 0 b 1) =
    lZ (localGroup F ζ hζ C R P H U a t
      (KPContinuation.ChamberOutgoingSource.mixedToHorizontal F (InfiniteAdeleRing.ringEquiv_mixedSpace F x)) b 1) := by
  rw [root_arch_insertion, localGroup, localGroup, ← mul_assoc,
    ← (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.1]
  unfold KPContActualCommonDiskRightHolomorphy.lift
  rw [KPContSectorScalarLineAlgebra.group_lift_formula, KPContSectorScalarLineAlgebra.group_lift_formula]
  rw [archBasepoint_mul, KPContSectorArchSphericalFibers.archBasepoint_iwasawaSection,
    KPContSectorArchSphericalFibers.archBasepoint_iwasawaSection]
  apply congrArg _
  apply Prod.ext
  · funext i
    change KPArch.action (Matrix.ProjGenLinGroup.mk (KubotaRankTwo.n ℂ _)).out _ = _
    rw [projective_action_mk, upper_root_action]
    apply Prod.ext
    · change 0 + complexParameter F ζ hζ x (KPCusp.complexPlace F i) = _
      rw [zero_add]
      rfl
    · rfl
  · rfl
 theorem section_finite_root_orbit
    (z : IsDedekindDomain.FiniteAdeleRing (𝓞 F) F)
    (hz : (finiteRepresentative F ζ hζ C R P H U a 1)⁻¹ * finiteRoot F ζ hζ z *
      finiteRepresentative F ζ hζ C R P H U a 1 ∈ (atlasLevel F ζ hζ C R P H U).toOpenSubgroup)
    (x : KPGlobalTorusFunctionData.Adeles F) :
    lZ (KPGlobalTorusFunctionData.N F ζ hζ (x + finiteParameter F z) * localGroup F ζ hζ C R P H U a t 0 b 1) =
    lZ (KPGlobalTorusFunctionData.N F ζ hζ x * localGroup F ζ hζ C R P H U a t 0 b 1) := by
  let c := finiteRepresentative F ζ hζ C R P H U a 1
  let u := c⁻¹ * finiteRoot F ζ hζ z * c
  have hg : KPGlobalTorusFunctionData.N F ζ hζ (finiteParameter F z) * localGroup F ζ hζ C R P H U a t 0 b 1 =
      localGroup F ζ hζ C R P H U a t 0 b 1 * u.val := by
    unfold localGroup
    change (finiteRoot F ζ hζ z).val * (_ * _) = _
    rw [← mul_assoc, (insertion_commutes_cover F ζ hζ _ (finiteRoot F ζ hζ z)).symm.eq, mul_assoc]
    have he : (finiteRoot F ζ hζ z).val * c.val = c.val * u.val := by
      change ((finiteRoot F ζ hζ z) * c).val = (c * u).val
      congr 1
      dsimp only [u]
      group
    change _ * ((finiteRoot F ζ hζ z).val * c.val) = _
    rw [he, mul_assoc]
  rw [KPGlobalTorusFunctionData.N_add, mul_assoc, hg, ← mul_assoc]
  exact ActualMovingCompactGeometry.section_lift_finite_level F ζ hζ _ R P H Z.val _ ⟨u,hz⟩

end ActualKernelPeriodTransport

end DedekindZetaZeroFree.KPGlobalResidualConstruction.CommonSphericalDisk.PolarDetection

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.SmoothSections.AutomorphicLift
section








noncomputable section
open scoped Classical NumberField Topology ContDiff BigOperators
open Filter
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualSectionLift
open KPContSectorSmoothFramesSupport KPContActualCommonDiskRightHolomorphy
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)

def scalarLift : Sections F ζ hζ U R P H →ₗ[ℂ] (G F ζ hζ → ℂ) where
  toFun u := lift F ζ hζ U R P H u
  map_add' u v := by
    funext g
    simp [lift, KPContSectorLineL2Isometry.scalarRepresentative, map_add]
  map_smul' c u := by
    funext g
    simp [lift, KPContSectorLineL2Isometry.scalarRepresentative, map_smul]

theorem lift_continuous (u : smoothSections F ζ hζ U R P H) :
    Continuous (lift F ζ hζ U R P H u.val) := by
  have hc := (KPContSectorLineL2Isometry.continuous_iff F ζ hζ U R P H u.val).mp
    (fun i => (u.property i).continuous)
  exact hc.comp ((KPContSectorQuotientRelationsComparison.piTilde_continuous F ζ hζ U).comp
    continuous_quotient_mk')

theorem lift_genuine (u : Sections F ζ hζ U R P H) (ε : rootsOfUnity 3 F)
    (g : G F ζ hζ) :
    lift F ζ hζ U R P H u (KPAdelicCoverRestrictedProduct.pglCentralInjection F ζ hζ ε * g) =
      (KPGlobalTorusFunctionData.iota F ζ hζ ε : ℂ) * lift F ζ hζ U R P H u g := by
  obtain ⟨e, he⟩ := KPMsResidualTailRestoration.OutgoingTailL2.CoordinateDescent.fullCusp_product_splitting F ζ hζ
  obtain ⟨⟨a,c⟩, rfl⟩ := e.surjective g
  rw [he]
  have hcomm := KPAdelicCoverRestrictedProduct.pglCentralInjection_central F ζ hζ
    (show KPAdelicCoverRestrictedProduct.pglCentralInjection F ζ hζ ε ∈
      (KPAdelicCoverRestrictedProduct.pglCentralInjection F ζ hζ).range from ⟨ε,rfl⟩)
  have hprod : KPAdelicCoverRestrictedProduct.pglCentralInjection F ζ hζ ε *
      (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a * c.val) =
      KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a *
        (KPCuspGenuineMonodromy.central F ζ hζ ε * c).val := by
    change _ = _ * (KPAdelicCoverRestrictedProduct.pglCentralInjection F ζ hζ ε * c.val)
    rw [← mul_assoc, (Subgroup.mem_center_iff.mp hcomm _).symm, mul_assoc]
  rw [hprod]
  unfold lift
  rw [KPContSectorQuotientRelationsComparison.piTilde_quotientMap,
    KPContSectorQuotientRelationsComparison.piTilde_quotientMap,
    ← KPContSectorCoveredQuotientVocabulary.z_mk]
  exact (KPContSectorLineL2Isometry.scalarRepresentative F ζ hζ U R P H u).property ε _

theorem coefficient_smooth (u : smoothSections F ζ hζ U R P H)
    (A : KPContActualSmoothLineGluing.ChartBall F ζ hζ U R P H) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (KPContActualSmoothLineGluing.coefficient F ζ hζ U R P H u.val A) A.ball.carrier := by
  obtain ⟨ε, hε⟩ := QuotientGroup.mk'_surjective
    (KPContSectorPhaseComponentCharts.centralLevel F ζ hζ U) A.phase
  have heq : KPContActualSmoothLineGluing.coefficient F ζ hζ U R P H u.val A =
      fun x => (KPContSectorCoveredQuotientVocabulary.chi F ζ hζ ε : ℂ) *
        (u.val A.component).val (KPContActualChartRestrictionDensity.coordinates F x) := by
    funext x
    unfold KPContActualSmoothLineGluing.coefficient
    have hphase : A.phase = KPContSectorPhaseComponentCharts.phaseClass F ζ hζ U ε := hε.symm
    rw [hphase, KPContActualChartRestrictionDensity.frameCoefficient_class,
      KPContSectorLineL2Isometry.scalarRepresentative_eq_symm, LinearEquiv.apply_symm_apply]
  rw [heq]
  exact (contDiff_const.mul ((u.property A.component).comp
    (CoreChartLocalizers.CutoffConstruction.ChartDensityConstruction.coordinates_contDiff
      (KPCuspLogShape.dimension F)))).contDiffOn

theorem lift_arch_smooth (u : smoothSections F ζ hζ U R P H) (g : G F ζ hζ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => lift F ζ hζ U R P H u.val
      (g * archChart F ζ hζ x)) (archDomain F) := by
  apply (ActualDifferentialData.archDomain_isOpen F).contDiffOn_iff.mpr
  intro x hx
  obtain ⟨Q, W, hWo, hpx, hWd, A, ρ, τ, hρsm, hρA, hτc, hτQ, hτsm, hτj, hbase, heq⟩ :=
    ActualMovingCompactGeometry.local_moving_word_normal_form F ζ hζ U R P H g x hx
  let V : Set (ArchCoordinates F) := {y | (g,y) ∈ W}
  have hVo : IsOpen V := hWo.preimage (continuous_const.prodMk continuous_id)
  have hxV : x ∈ V := hpx
  have hsm := ((coefficient_smooth F ζ hζ U R P H u A).comp hρsm hρA).comp
    (hτsm g) (fun y hy => hτQ hy)
  have hf : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y => lift F ζ hζ U R P H u.val (g * archChart F ζ hζ y)) V := by
    apply hsm.congr
    intro y hy
    simpa only [KPContActualSphericalRightFieldIdentification.actualRightWord,
      KPContRightJets.rightWord, Function.comp_apply] using (heq u.val (coefficient_smooth F ζ hζ U R P H u A) [] (g,y) hy)
  exact hf.contDiffAt (hVo.mem_nhds hxV)

 theorem finitePart_eq : KPGlobalTorusFunctionData.finitePart F ζ hζ =
    KPFiniteCuspAtlas.FiniteCover F ζ hζ := by
  rw [KPGlobalTorusFiniteStagesCofinality.finitePart_eq_closure,
    ActualFiniteFactor.finiteSubgroup_eq_tupleFactor]
  exact KPMsResidualTailRestoration.OutgoingTailL2.CoordinateDescent.fullCusp_finiteSubgroup_eq F ζ hζ

 def finiteEquiv : KPGlobalTorusFunctionData.finitePart F ζ hζ ≃ₜ*
    KPFiniteCuspAtlas.FiniteCover F ζ hζ where
  toMulEquiv := MulEquiv.subgroupCongr (finitePart_eq F ζ hζ)
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

def nativeLevel : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ where
  toOpenSubgroup := U.toOpenSubgroup.comap (finiteEquiv F ζ hζ).toMonoidHom
    (finiteEquiv F ζ hζ).continuous
  isCompact := by
    have heq : ((U.toOpenSubgroup.comap (finiteEquiv F ζ hζ).toMonoidHom
        (finiteEquiv F ζ hζ).continuous) : Set _) =
        (finiteEquiv F ζ hζ).symm '' (U.toOpenSubgroup : Set _) := by
      ext x
      constructor
      · intro hx
        exact ⟨finiteEquiv F ζ hζ x, hx, (finiteEquiv F ζ hζ).symm_apply_apply x⟩
      · rintro ⟨y,hy,rfl⟩
        change finiteEquiv F ζ hζ ((finiteEquiv F ζ hζ).symm y) ∈ U.toOpenSubgroup
        rw [ContinuousMulEquiv.apply_symm_apply]
        exact hy
    rw [heq]
    exact U.isCompact.image (finiteEquiv F ζ hζ).symm.continuous

theorem lift_native_level (u : Sections F ζ hζ U R P H) (g : G F ζ hζ)
    (v : G F ζ hζ) (hv : v ∈ KPGlobalTorusFunctionData.globalLevel F ζ hζ
      (nativeLevel F ζ hζ U)) :
    lift F ζ hζ U R P H u (g * v) = lift F ζ hζ U R P H u g := by
  obtain ⟨v,hv,rfl⟩ := hv
  exact ActualMovingCompactGeometry.section_lift_finite_level F ζ hζ U R P H u g
    ⟨finiteEquiv F ζ hζ v,hv⟩

end DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualSectionLift

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.ConstantTerms.CuspPeriods.UpperZeroInvariance
section







noncomputable section
open scoped Classical NumberField Topology
open MeasureTheory NumberField
namespace DedekindZetaZeroFree.FourierContinuation.ResidualCuspBoundary
open KPGlobalResidualConstruction KPContActualCommonDiskRightHolomorphy
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
local notation "G" => KPLiteralRaw.G F ζ hζ
local notation "A" => KPGlobalTorusFunctionData.Adeles F
local notation "Y" => KPAdditiveQuotient F

theorem lift_upper_rational
    (Z : KPContSectorSmoothFramesSupport.Sections F ζ hζ U R P H)
    (x : A) (t : F) (g : G) :
    lift F ζ hζ U R P H Z (KPGlobalTorusFunctionData.N F ζ hζ
      (x + algebraMap F A t) * g) =
      lift F ζ hζ U R P H Z (KPGlobalTorusFunctionData.N F ζ hζ x * g) := by
  rw [add_comm, KPGlobalTorusFunctionData.N_add, mul_assoc]
  have hr : KPGlobalTorusFunctionData.N F ζ hζ (algebraMap F A t) ∈
      KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ := by
    change KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
      (KPRationalAdelicSplitting.N F ζ hζ (algebraMap F A t)) ∈ _
    rw [KPRationalAdelicSplitting.N_rational]
    exact ⟨KPRationalAdelicSplitting.rationalPGLQuotient F (KubotaRankTwo.n F t), rfl⟩
  have hq : KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
      (KPGlobalTorusFunctionData.N F ζ hζ (algebraMap F A t) *
        (KPGlobalTorusFunctionData.N F ζ hζ x * g)) =
      KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
        (KPGlobalTorusFunctionData.N F ζ hζ x * g) :=
    Quotient.sound ⟨⟨_, hr⟩, rfl⟩
  simp only [lift, hq]

theorem lift_integrand_mk
    (Z : KPContSectorSmoothFramesSupport.Sections F ζ hζ U R P H)
    (x : A) (g : G) :
    lift F ζ hζ U R P H Z
      (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out (QuotientAddGroup.mk x : Y)) * g) =
    lift F ζ hζ U R P H Z (KPGlobalTorusFunctionData.N F ζ hζ x * g) := by
  obtain ⟨r, hr⟩ := QuotientAddGroup.mk_out_eq_add (AdeleRing.principalSubgroup (𝓞 F) F) x
  obtain ⟨t, ht⟩ := r.property
  rw [hr, ← ht]
  exact lift_upper_rational F ζ hζ U R P H Z x t g

theorem lift_integrand_continuous
    (Z : KPContSectorSmoothFramesSupport.smoothSections F ζ hζ U R P H) (g : G) :
    Continuous (fun q : Y => lift F ζ hζ U R P H Z.val
      (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out q) * g)) := by
  letI : IsTopologicalGroup G := (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
  apply (QuotientAddGroup.isQuotientMap_mk (AdeleRing.principalSubgroup (𝓞 F) F)).continuous_iff.mpr
  simpa only [Function.comp_def, lift_integrand_mk, Pi.mul_apply] using
    (ActualSectionLift.lift_continuous F ζ hζ U R P H Z).comp
      ((KPWildIndependentGenericity.NonzeroPeriod.actual_upper_root_continuous F ζ hζ).mul continuous_const)

open KPGlobalResidualConstruction.CommonSphericalDisk.PolarDetection
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.CommonSphericalDisk.PolarDetection renaming section_localGroup_frame → section_localGroup_frame
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.CommonSphericalDisk.PolarDetection renaming section_arch_root_orbit → section_arch_root_orbit
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.CommonSphericalDisk.PolarDetection renaming section_finite_root_orbit → section_finite_root_orbit
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
section ActualKernelPeriodTransport

open NumberField
open KPContFlatCuspIncomingEvaluation
open KPMsResidualTailRestoration.SharpConstantTerm.FiberStability
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
variable (Z : KPContActualAllCuspSource.SmoothSections F ζ hζ C R P H U)
local notation "lZ" => KPContActualCommonDiskRightHolomorphy.lift F ζ hζ (atlasLevel F ζ hζ C R P H U) R P H Z.val
variable (a : Cusps F ζ hζ C R P H U) (t : ℝ) (b : KPCuspCharts.Shape F)
theorem section_kernel_period_eq_literal :
    (∫ q, IncomingFiberOrthogonality.frameFiber F ζ hζ C R P H U a Z b t q
      ∂KPContActualChamberOutgoingAdapter.fiberMeasure F ζ hζ C R P H U a) =
    upperConstantTerm F ζ hζ (KPWildKernelUpperBound.quotientHaar F)
      lZ
      (localGroup F ζ hζ C R P H U a t 0 b 1) := by
  let liftZ := lZ
  obtain ⟨K,hc,ho,hroot,hkernel⟩ := KPContinuation.ChamberOutgoingSource.actual_cusp_finite_kernel_level F ζ hζ C R P H U a
  let g := localGroup F ζ hζ C R P H U a t 0 b 1
  let GG : KPCompactFourier.AdditiveQuotient F → ℂ := fun q => lZ (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out q) * g)
  have hG : Continuous GG := lift_integrand_continuous F ζ hζ (atlasLevel F ζ hζ C R P H U) R P H Z g
  have hinv : ∀q h, h ∈ finiteLevelImage K → GG (q+h)=GG q := by
    intro q h hh
    obtain ⟨z,hz,rfl⟩ := hh
    induction q using Quotient.inductionOn with | h x =>
      change GG (QuotientAddGroup.mk x + QuotientAddGroup.mk (finiteParameter F z)) = GG (QuotientAddGroup.mk x)
      rw [← QuotientAddGroup.mk_add]
      change liftZ (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out (QuotientAddGroup.mk (x + finiteParameter F z))) * g) = liftZ (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out (QuotientAddGroup.mk x)) * g)
      dsimp only [liftZ]
      rw [lift_integrand_mk F ζ hζ (atlasLevel F ζ hζ C R P H U) R P H Z.val,
        lift_integrand_mk F ζ hζ (atlasLevel F ζ hζ C R P H U) R P H Z.val]
      exact section_finite_root_orbit F ζ hζ C R P H U Z a t b z (hroot z hz) x
  letI := KPAdditiveHaar.finiteMeasure_isAddHaarMeasure F
  obtain ⟨D,hD,hfd⟩ := additiveProductHaar_exists_fundamentalDomain F (KPAdditiveHaar.finiteMeasure F)
  have hnorm : KPAdditiveHaar.finiteMeasure F (integralFiniteAdeles F : Set _) =
    ENNReal.ofReal (1 / Real.sqrt |(NumberField.discr F : ℝ)|) :=
    (KPAdditiveHaar.finiteMeasure_integral_mass F).trans (KPAdditiveHaar.finiteMass_eq_discriminant F).1
  obtain ⟨GK,hGK,hformula,hint⟩ := finiteLevel_quotient_integral_torus_probability F
    (KPAdditiveHaar.finiteMeasure F) hnorm D hD hfd K hc ho GG hG hinv
  obtain ⟨ν,hν,hprob⟩ := finiteLevel_torus_exists_haar_probability K hc ho
  letI := hν
  letI := hprob
  have hQ : additiveQuotientMeasureFromDomain F (KPAdditiveHaar.finiteMeasure F) D =
      KPWildKernelUpperBound.quotientHaar F := by
    obtain ⟨hhaar,hp,-⟩ := additiveQuotientMeasureFromDomain_haar_probability F (KPAdditiveHaar.finiteMeasure F) hnorm D hD hfd
    letI := hhaar
    letI := hp
    exact Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure _ _
  have hGI : (∫q, GG q ∂KPWildKernelUpperBound.quotientHaar F) = ∫x,GK x ∂ν := by
    rw [← hQ]
    exact hint ν hν hprob
  let L := KPCuspGenuineMonodromy.kernelLattice (stabilizer F ζ hζ C R P H U a)
    (parabolic F ζ hζ C R P H U a) (rho F ζ hζ C R P H U a)
  have hle := KPContinuation.ChamberOutgoingSource.finiteLevelLattice_le_horizontal_of_rational_kernel F K L hkernel
  let p := KPContinuation.ChamberOutgoingSource.mixedHorizontalQuotientMap F K L hle
  let φ := IncomingFiberOrthogonality.frameFiber F ζ hζ C R P H U a Z b t
  have hφ : Continuous φ := by
    apply continuous_coinduced_dom.mpr
    change Continuous (fun x : KPCuspCharts.Horizontal F => φ (QuotientAddGroup.mk x))
    dsimp only [φ]
    simp_rw [IncomingFiberOrthogonality.frameFiber_mk]
    exact (KPContSectorSmoothFramesSupport.cuspCoefficient_smooth F ζ hζ
      (atlasLevel F ζ hζ C R P H U) R P H Z.val Z.property a.1 a.2).continuous.comp
      ((continuous_id.prodMk continuous_const).prodMk continuous_const)
  have heq : GK = φ ∘ p := by
    funext q
    induction q using Quotient.inductionOn with | h x =>
      rw [hformula]
      dsimp only [Function.comp_def,p]
      rw [KPContinuation.ChamberOutgoingSource.mixedHorizontalQuotientMap_mk]
      dsimp only [GG,φ,g]
      change liftZ (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out (QuotientAddGroup.mk
        (((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm x,0) : KPGlobalTorusFunctionData.Adeles F))) * localGroup F ζ hζ C R P H U a t 0 b 1) = _
      dsimp only [liftZ]
      rw [lift_integrand_mk F ζ hζ (atlasLevel F ζ hζ C R P H U) R P H Z.val]
      change lZ (KPGlobalTorusFunctionData.N F ζ hζ ((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm x,0) * localGroup F ζ hζ C R P H U a t 0 b 1) = _
      rw [section_arch_root_orbit F ζ hζ C R P H U Z a t b,
        section_localGroup_frame F ζ hζ C R P H U Z a t b,
        IncomingFiberOrthogonality.frameFiber_mk]
      rw [RingEquiv.apply_symm_apply]
  change (∫ z, φ z ∂_) = ∫q, GG q ∂_
  rw [hGI,heq]
  have hm := KPContinuation.ChamberOutgoingSource.actual_kernelTorus_probabilityHaar_transport F ζ hζ C R P H U a K hc ho hle ν
  letI := finiteLevelLattice_discrete K hc ho
  letI : DiscreteTopology (finiteLevelLattice K).toAddSubgroup := inferInstanceAs (DiscreteTopology (finiteLevelLattice K))
  letI : IsClosed ((finiteLevelLattice K).toAddSubgroup : Set (mixedEmbedding.mixedSpace F)) := AddSubgroup.isClosed_of_discreteTopology
  letI : BorelSpace (mixedEmbedding.mixedSpace F ⧸ (finiteLevelLattice K).toAddSubgroup) := AddCosetSpace.borelSpace
  letI := KPContActualChamberOutgoingAdapter.kernelTorus_borelSpace F ζ hζ C R P H U a
  rw [← hm]
  exact integral_map (KPContinuation.ChamberOutgoingSource.mixedHorizontalQuotientMap_continuous F K L hle).measurable.aemeasurable hφ.measurable.aestronglyMeasurable

theorem allCuspMeanZero_of_original_upper_zero
    (hz : ∀ g, (∫ q : KPAdditiveQuotient F,
      lZ (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out q) * g)
      ∂KPWildKernelUpperBound.quotientHaar F) = 0) :
    IncomingFiberOrthogonality.AllCuspMeanZero F ζ hζ C R P H U Z := by
  intro a b t
  rw [section_kernel_period_eq_literal F ζ hζ C R P H U Z a t b]
  exact hz _

end ActualKernelPeriodTransport

def UpperZero (f : G → ℂ) : Prop :=
  ∀ g, (∫ q : KPAdditiveQuotient F,
    f (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out q) * g)
    ∂KPWildKernelUpperBound.quotientHaar F) = 0

end DedekindZetaZeroFree.FourierContinuation.ResidualCuspBoundary

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.CompactAveraging.Cuspidality
section







noncomputable section
open scoped Classical NumberField Topology
open MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.ResidualAverageCusp
open KPMsGreenFlux
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 500000
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
local instance (K : Subgroup (Cover F ζ hζ)) : MeasurableSpace K := borel K
local instance (K : Subgroup (Cover F ζ hζ)) : BorelSpace K := ⟨rfl⟩
theorem constantTerm_average_zero (K : Subgroup (Cover F ζ hζ))
    (hK : IsCompact (K : Set (Cover F ζ hζ))) (ν : Measure K) [IsFiniteMeasure ν]
    (dn : Measure (KPCompactFourier.AdditiveQuotient F)) [IsFiniteMeasure dn]
    (j : Cusps A) (f : Cover F ζ hζ → ℂ) (hf : Continuous f)
    (hr : ∀ γ : KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ, ∀ g, f (γ.val*g)=f g)
    (hz : constantTerm A dn j f = 0) :
    constantTerm A dn j (ResidualRawAverage.average F ζ hζ K ν f) = 0 := by
  letI : IsTopologicalGroup (Cover F ζ hζ) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  funext g
  let L : KPCompactFourier.AdditiveQuotient F × K → ℂ := fun p =>
    f (cuspRepresentative A j * KPGlobalTorusFunctionData.N F ζ hζ
      (KPCompactFourier.representative F p.1) * (cuspRepresentative A j)⁻¹ * (g*p.2.val))
  have hmap : Continuous (fun p : KPCompactFourier.AdditiveQuotient F × K =>
      (p.1, g * (p.2 : Cover F ζ hζ))) := by
    exact continuous_fst.prodMk (continuous_const.mul (continuous_subtype_val.comp continuous_snd))
  have hc0 := FiniteSlabActualMean.integrand_joint_continuous (F := F) (ζ := ζ) (hζ := hζ) (hF := hF) (U := U) A j f hf hr
  have hc1 := hc0.comp hmap
  have hc : Continuous L := hc1
  have hi : Integrable L (dn.prod ν) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ q, ∫ k : K, f ((cuspRepresentative A j * KPGlobalTorusFunctionData.N F ζ hζ
      (KPCompactFourier.representative F q) * (cuspRepresentative A j)⁻¹ * g)*k.val) ∂ν ∂dn) = 0
  simp only [mul_assoc]
  have he := integral_integral_swap (f := fun q k => L (q,k)) hi
  change (∫ q, ∫ k, L (q,k) ∂ν ∂dn) = (∫ k, ∫ q, L (q,k) ∂dn ∂ν) at he
  rw [show (∫ q, ∫ k : K, f (cuspRepresentative A j * (KPGlobalTorusFunctionData.N F ζ hζ
      (KPCompactFourier.representative F q) * ((cuspRepresentative A j)⁻¹ * (g*k.val)))) ∂ν ∂dn) =
      ∫ q, ∫ k, L (q,k) ∂ν ∂dn by simp only [L,mul_assoc], he]
  have hz' (k : K) : (∫ q, L (q,k) ∂dn) = 0 := congrFun hz (g*k.val)
  simp only [hz', integral_zero]
open _root_.DedekindZetaZeroFree.KPMsGreenFlux.FiniteSlabActualMean renaming cuspRepresentative_mem_rational → cuspRepresentative_mem_rational

theorem upper_zero_iff_constantTerm (j : Cusps A) (f : Cover F ζ hζ → ℂ)
    (hr : ∀ γ : KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ, ∀ g, f (γ.val*g)=f g) :
    ResidualCuspBoundary.UpperZero F ζ hζ f ↔
      constantTerm A (KPWildKernelUpperBound.quotientHaar F) j f = 0 := by
  have he (g : Cover F ζ hζ) :
      constantTerm A (KPWildKernelUpperBound.quotientHaar F) j f g =
      ∫ q : KPAdditiveQuotient F, f (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out q) *
        ((cuspRepresentative A j)⁻¹ * g)) ∂(KPWildKernelUpperBound.quotientHaar F) := by
    apply integral_congr_ae
    filter_upwards with q
    simpa only [mul_assoc, KPCompactFourier.representative] using hr ⟨cuspRepresentative A j, cuspRepresentative_mem_rational A j⟩
      (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out q) * ((cuspRepresentative A j)⁻¹*g))
  constructor
  · intro hz
    funext g
    exact (he g).trans (hz _)
  · intro hz g
    have ht := he (cuspRepresentative A j * g)
    rw [hz] at ht
    simpa only [Pi.zero_apply, inv_mul_cancel_left] using ht.symm

theorem upperZero_average (j : Cusps A) (K : Subgroup (Cover F ζ hζ))
    (hK : IsCompact (K : Set (Cover F ζ hζ))) (ν : Measure K) [IsFiniteMeasure ν]
    (f : Cover F ζ hζ → ℂ) (hf : Continuous f)
    (hr : ∀ γ : KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ, ∀ g, f (γ.val*g)=f g)
    (hz : ResidualCuspBoundary.UpperZero F ζ hζ f) :
    ResidualCuspBoundary.UpperZero F ζ hζ (ResidualRawAverage.average F ζ hζ K ν f) := by
  have har (γ : KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ) (g) :
      ResidualRawAverage.average F ζ hζ K ν f (γ.val*g) =
        ResidualRawAverage.average F ζ hζ K ν f g := by
    apply integral_congr_ae
    filter_upwards with k
    simpa only [mul_assoc] using hr γ (g*k.val)
  apply (upper_zero_iff_constantTerm A j _ har).mpr
  exact constantTerm_average_zero A K hK ν _ j f hf hr
    ((upper_zero_iff_constantTerm A j f hr).mp hz)
end DedekindZetaZeroFree.FourierContinuation.ResidualAverageCusp

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.GenuineSector.CutoffGraphConvergence
section







noncomputable section
open scoped Classical NumberField ENNReal
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContActualSectorCutoffGraphLimit

attribute [local instance 2000]
  KPContSectorQuotientRelationsComparison.instMeasurableSpaceRawXU

open KPContSectorSmoothFramesSupport KPContSectorLineL2Isometry
open KPContActualSectorSmoothTestModules KPContActualSectorTestEmbeddings
open KPContActualSectorTestDifferentialDescent
open KPContActualCotangentMeasurableFamilies KPContCotangentOverlapRationalBranches
open KPContCotangentActualOverlap

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}

abbrev SmoothSection := ↥(KPContSectorSmoothFramesSupport.smoothSections F ζ hζ U R P H)

abbrev Cutoffs := KPCuspCutoffGraph.Cutoffs F ζ hζ H.totallyComplex U (H.atlas U)

def realCutoff (r : Cutoffs (U := U) (H := H)) (n : ℕ) : RealSmoothCutoff F ζ hζ U R P H where
  val := r.rho n
  smooth := by
    intro a

    refine ⟨fun y : KPContCotangentActualOverlap.M F => r.rho n (KPCuspCutoffGraph.basePoint F ζ hζ H.totallyComplex U
        (H.atlas U) a.component (labeledA (placeEquiv F ζ hζ) y)), ?_, ?_⟩
    · have hA : ContDiff ℝ (⊤ : ℕ∞) (labeledA (placeEquiv F ζ hζ) :
          KPContCotangentActualOverlap.M F → KPCuspGenuineMonodromy.SymmetricSpace F) := by
        apply contDiff_pi.mpr
        intro k
        exact ((ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin (d F) => KPArch.H3)
          (placeEquiv F ζ hζ |>.symm k)).contDiff.comp
          (CotangentLogCoframe.A (d F)).contDiff)
      exact ((r.smooth n a.component).comp hA).contDiffOn
    · intro x
      congr 1

def localLaplacian (w : SmoothSection (U := U) (H := H)) : Sections F ζ hζ U R P H :=
  KPCuspCutoffGraph.localLaplacianSection F ζ hζ H.totallyComplex U (H.atlas U)
    ⟨w.val, w.property⟩

private theorem contDiff_coordinateDerivative {n : ℕ} (h : HyperbolicChart.Space n → ℂ)
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (i : Fin n) (k : Fin 3) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p => HyperbolicChart.coordinateDerivative n i k h p) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun q : HyperbolicChart.Space n × HyperbolicChart.Space n =>
      (fderiv ℝ h q.1 : HyperbolicChart.Space n →L[ℝ] ℂ) q.2) :=
    hh.contDiff_fderiv_apply (m := (⊤ : ℕ∞)) (by simp)
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : HyperbolicChart.Space n =>
      (p, HyperbolicChart.coordinateVector n i k)) := contDiff_id.prodMk contDiff_const
  have h3 := h1.comp h2
  change ContDiff ℝ (⊤ : ℕ∞) (fun p : HyperbolicChart.Space n =>
    (fderiv ℝ h p) (HyperbolicChart.coordinateVector n i k)) at h3
  simpa only [HyperbolicChart.coordinateDerivative] using h3

private theorem contDiff_laplacian {n : ℕ} (h : HyperbolicChart.Space n → ℂ)
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) :
    ContDiff ℝ (⊤ : ℕ∞) (HyperbolicChart.laplacian n h) := by
  unfold HyperbolicChart.laplacian
  apply ContDiff.sum
  intro i _
  have h2 := contDiff_coordinateDerivative h hh i 2
  have h0 := contDiff_coordinateDerivative h hh i 0
  have h1 := contDiff_coordinateDerivative h hh i 1
  have h22 := contDiff_coordinateDerivative _ h2 i 2
  have h00 := contDiff_coordinateDerivative _ h0 i 0
  have h11 := contDiff_coordinateDerivative _ h1 i 1
  have hr : ContDiff ℝ (⊤ : ℕ∞) (fun p : HyperbolicChart.Space n => 2 * p (i, 2)) := by
    fun_prop
  have hexp : ContDiff ℝ (⊤ : ℕ∞) (fun p : HyperbolicChart.Space n =>
      (Real.exp (2 * p (i, 2)) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hr.exp
  exact ((h22.neg.add (contDiff_const.mul h2)).sub (hexp.mul (h00.add h11)))

private lemma fromArch_eq_symm :
    KPCuspCutoffGraph.fromArch F =
      ⇑(CotangentLogCoframe.A (KPCuspLogShape.dimension F)).symm := by
  funext z
  rfl

 theorem measurable_localLaplacianComplex (s : Sections F ζ hζ U R P H)
    (hs : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (s i).val) (i : Fin (H.atlas U).componentCount) :
    Measurable (KPCuspCutoffGraph.localLaplacianComplex F ζ hζ H.totallyComplex U
      (H.atlas U) s i) := by
  have hsm : ContDiff ℝ (⊤ : ℕ∞) ((s i).val ∘ KPCuspCutoffGraph.toArch F) :=
    (hs i).comp (KPCuspCutoffGraphApproximation.cutoff_toArch_contDiff F)
  have hcont_from : Continuous (KPCuspCutoffGraph.fromArch F) := by
    rw [fromArch_eq_symm]
    exact (CotangentLogCoframe.A (KPCuspLogShape.dimension F)).symm.continuous
  have hcont : Continuous (fun x : KPCuspCutoffGraph.Arch F =>
      HyperbolicChart.laplacian (KPCuspLogShape.dimension F)
        ((s i).val ∘ KPCuspCutoffGraph.toArch F) (KPCuspCutoffGraph.fromArch F x)) :=
    (contDiff_laplacian _ hsm).continuous.comp hcont_from
  exact hcont.measurable

private theorem continuous_labeledA_self :
    Continuous (labeledA (placeEquiv F ζ hζ) : KPContCotangentActualOverlap.M F → KPCuspGenuineMonodromy.SymmetricSpace F) := by
  apply continuous_pi
  intro k
  exact (continuous_apply (placeEquiv F ζ hζ |>.symm k)).comp
    (CotangentLogCoframe.A (d F)).continuous

private theorem isOpen_omega (a : ActualChart (U := U) (H := H)) : IsOpen (omega a) :=
  a.domain_open.preimage continuous_labeledA_self

private theorem smooth_liftExtension {a : ActualChart (U := U) (H := H)} {f : omega a → ℂ}
    (hf : SmoothOnLift a f) : ContDiffOn ℝ (⊤ : ℕ∞) (liftExtension a f) (omega a) := by
  obtain ⟨g, hg, he⟩ := hf
  refine hg.congr (f₁ := liftExtension a f) ?_
  intro x hx
  simpa [liftExtension, hx] using (he ⟨x, hx⟩).symm

private theorem smooth_differential {a : ActualChart (U := U) (H := H)} {f : omega a → ℂ}
    (hf : SmoothOnLift a f) : SmoothOnLift a (fun x => CotangentLogCoframe.j (d F)
      (HyperbolicChart.differential (d F) (liftExtension a f) x.val)) := by
  refine ⟨fun x => CotangentLogCoframe.j (d F)
    (HyperbolicChart.differential (d F) (liftExtension a f) x), ?_, fun _ => rfl⟩
  rw [contDiffOn_piLp]
  rintro ⟨i, k⟩
  have hd := (smooth_liftExtension hf).fderiv_of_isOpen (isOpen_omega a) (m := (⊤ : ℕ∞)) (by simp)
  have hcd (k : Fin 3) : ContDiffOn ℝ (⊤ : ℕ∞)
      (HyperbolicChart.coordinateDerivative (d F) i k (liftExtension a f)) (omega a) :=
    hd.clm_apply contDiffOn_const
  have hexp : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x : KPContCotangentActualOverlap.M F => (Real.exp (x (i, 2)) : ℂ)) (omega a) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((EuclideanSpace.proj (𝕜 := ℝ) (i, (2 : Fin 3))).contDiff.exp.contDiffOn)
  fin_cases k
  · simpa [CotangentLogCoframe.j, HyperbolicChart.differential] using hcd 2
  · simpa [CotangentLogCoframe.j, HyperbolicChart.differential] using hexp.mul (hcd 0)
  · simpa [CotangentLogCoframe.j, HyperbolicChart.differential] using hexp.mul (hcd 1)

private theorem measurable_smooth {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [MeasurableSpace W] [BorelSpace W]
    {a : ActualChart (U := U) (H := H)} {f : omega a → W} (hf : SmoothOnLift a f) :
    Measurable f := by
  obtain ⟨g, hg, he⟩ := hf
  have h : f = (omega a).domRestrict g := funext (fun x => (he x).symm)
  rw [h]
  exact hg.continuousOn.restrict.measurable

private theorem differential_frame (f : KPContCotangentActualOverlap.M F → ℂ) (x : KPContCotangentActualOverlap.M F) (k : Fin (d F) × Fin 3) :
    (CotangentLogCoframe.j (d F) (HyperbolicChart.differential (d F) f x)) k =
      fderiv ℝ f x (CotangentLogCoframe.H (d F) x
        (EuclideanSpace.basisFun _ ℝ k)) := by
  rcases k with ⟨i, k⟩
  fin_cases k
  · have hh : CotangentLogCoframe.H (d F) x (EuclideanSpace.basisFun _ ℝ (i, (0 : Fin 3))) =
        HyperbolicChart.coordinateVector (d F) i 2 := by
      ext ⟨j, k⟩
      fin_cases k <;> simp [CotangentLogCoframe.H, CotangentLogCoframe.C,
        HyperbolicChart.coordinateVector, EuclideanSpace.basisFun_apply, eq_comm]
    change (CotangentLogCoframe.j (d F) (HyperbolicChart.differential (d F) f x)) (i, (0 : Fin 3)) =
      fderiv ℝ f x (CotangentLogCoframe.H (d F) x
        (EuclideanSpace.basisFun _ ℝ (i, (0 : Fin 3))))
    rw [hh]
    simp [CotangentLogCoframe.j, HyperbolicChart.differential,
      HyperbolicChart.coordinateDerivative]
  · have hh : CotangentLogCoframe.H (d F) x (EuclideanSpace.basisFun _ ℝ (i, (1 : Fin 3))) =
        Real.exp (x (i, 2)) • HyperbolicChart.coordinateVector (d F) i 0 := by
      ext ⟨j, k⟩
      fin_cases k <;> simp [CotangentLogCoframe.H, CotangentLogCoframe.C,
        HyperbolicChart.coordinateVector, EuclideanSpace.basisFun_apply, eq_comm]
      split_ifs with h <;> simp_all
    change (CotangentLogCoframe.j (d F) (HyperbolicChart.differential (d F) f x)) (i, (1 : Fin 3)) =
      fderiv ℝ f x (CotangentLogCoframe.H (d F) x
        (EuclideanSpace.basisFun _ ℝ (i, (1 : Fin 3))))
    rw [hh]
    simp [CotangentLogCoframe.j, HyperbolicChart.differential,
      HyperbolicChart.coordinateDerivative, RCLike.real_smul_eq_coe_mul]
  · have hh : CotangentLogCoframe.H (d F) x (EuclideanSpace.basisFun _ ℝ (i, (2 : Fin 3))) =
        Real.exp (x (i, 2)) • HyperbolicChart.coordinateVector (d F) i 1 := by
      ext ⟨j, k⟩
      fin_cases k <;> simp [CotangentLogCoframe.H, CotangentLogCoframe.C,
        HyperbolicChart.coordinateVector, EuclideanSpace.basisFun_apply, eq_comm]
      split_ifs with h <;> simp_all
    change (CotangentLogCoframe.j (d F) (HyperbolicChart.differential (d F) f x)) (i, (2 : Fin 3)) =
      fderiv ℝ f x (CotangentLogCoframe.H (d F) x
        (EuclideanSpace.basisFun _ ℝ (i, (2 : Fin 3))))
    rw [hh]
    simp [CotangentLogCoframe.j, HyperbolicChart.differential,
      HyperbolicChart.coordinateDerivative, RCLike.real_smul_eq_coe_mul]

private theorem differential_frame_sum (f : KPContCotangentActualOverlap.M F → ℂ) (x : KPContCotangentActualOverlap.M F) (v : KPContCotangentActualGenuineTwistIsotropy.V F) :
    fderiv ℝ f x (CotangentLogCoframe.H (d F) x v) =
      ∑ k, (v k : ℂ) *
        (CotangentLogCoframe.j (d F) (HyperbolicChart.differential (d F) f x)) k := by
  conv_lhs => rw [← OrthonormalBasis.sum_repr (EuclideanSpace.basisFun _ ℝ) v]
  simp only [EuclideanSpace.basisFun_repr, map_sum, map_smul, differential_frame,
    RCLike.real_smul_eq_coe_mul]
  rfl

private theorem differential_arrow_const {i : Fin (H.atlas U).componentCount}
    {a b : LiftedChart (F := F) (ζ := ζ) (hζ := hζ) (U := U) (H := H) i}
    (e : Arrow a b) (c : ℂ) (f g : KPContCotangentActualOverlap.M F → ℂ) (x : KPContCotangentActualOverlap.M F) (hx : x ∈ e.domain)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g (e.psi x))
    (he : (fun y => g (e.psi y)) =ᶠ[𝓝 x] c • f) :
    CotangentLogCoframe.j (d F) (HyperbolicChart.differential (d F) g (e.psi x)) =
      c • KPContCotangentRealOrthogonalComplexification.operatorComplexification _ (KPContCotangentActualGenuineTwistIsotropy.Q e x)
        (CotangentLogCoframe.j (d F) (HyperbolicChart.differential (d F) f x)) := by
  have hψ : DifferentiableAt ℝ e.psi x :=
    ((smooth_metric e).1.differentiableOn (by simp) x hx).differentiableAt
      (e.isOpen_domain.mem_nhds hx)
  have hd : (fderiv ℝ g (e.psi x)).comp (fderiv ℝ e.psi x) = c • fderiv ℝ f x := by
    rw [← fderiv_comp x hg hψ]
    change fderiv ℝ (fun y => g (e.psi y)) x = _
    rw [he.fderiv_eq, fderiv_const_smul hf]
  ext k
  rw [differential_frame]
  let v := (KPContCotangentActualGenuineTwistIsotropy.q e x hx).symm
    (EuclideanSpace.basisFun _ ℝ k)
  have hh : fderiv ℝ e.psi x (CotangentLogCoframe.H (d F) x v) =
      CotangentLogCoframe.H (d F) (e.psi x) (EuclideanSpace.basisFun _ ℝ k) := by
    apply (CotangentLogCoframe.C (d F) (e.psi x)).injective
    change KPContCotangentActualGenuineTwistIsotropy.Q e x v = _
    change KPContCotangentActualGenuineTwistIsotropy.q e x hx v = _
    simp [v, CotangentLogCoframe.H]
  rw [← hh]
  have hdv := congrArg (fun A : KPContCotangentActualOverlap.M F →L[ℝ] ℂ => A (CotangentLogCoframe.H (d F) x v)) hd
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    differential_frame_sum] at hdv
  rw [hdv]
  change _ = c *
    (KPContCotangentRealOrthogonalComplexification.operatorComplexification _ (KPContCotangentActualGenuineTwistIsotropy.Q e x)
      (CotangentLogCoframe.j (d F) (HyperbolicChart.differential (d F) f x))) k
  rw [KPContCotangentRealOrthogonalComplexification.operatorComplexification_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  have hv : v l = KPContCotangentActualGenuineTwistIsotropy.Q e x (EuclideanSpace.basisFun _ ℝ l) k := by
    have hi := (KPContCotangentActualGenuineTwistIsotropy.q e x hx).inner_map_map
      v (EuclideanSpace.basisFun _ ℝ l)
    have hvq : KPContCotangentActualGenuineTwistIsotropy.q e x hx v =
        EuclideanSpace.basisFun _ ℝ k := by simp [v]
    rw [hvq] at hi
    change inner ℝ (EuclideanSpace.basisFun _ ℝ k)
      (KPContCotangentActualGenuineTwistIsotropy.Q e x (EuclideanSpace.basisFun _ ℝ l)) =
      inner ℝ v (EuclideanSpace.basisFun _ ℝ l) at hi
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      EuclideanSpace.basisFun_apply, Pi.single_apply] using hi.symm
  rw [hv]

private theorem differential_arrow {i : Fin (H.atlas U).componentCount}
    {a b : LiftedChart (F := F) (ζ := ζ) (hζ := hζ) (U := U) (H := H) i}
    (e : Arrow a b) (f g : KPContCotangentActualOverlap.M F → ℂ) (x : KPContCotangentActualOverlap.M F) (hx : x ∈ e.domain)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g (e.psi x))
    (he : (fun y => g (e.psi y)) =ᶠ[𝓝 x] fun y => e.phase y * f y) :
    CotangentLogCoframe.j (d F) (HyperbolicChart.differential (d F) g (e.psi x)) =
      KPContCotangentActualGenuineTwistIsotropy.T e x hx (CotangentLogCoframe.j (d F) (HyperbolicChart.differential (d F) f x)) := by
  have hp : e.phase =ᶠ[𝓝 x] fun _ => e.phase x := by
    have hopen := e.isOpen_domain.isOpenMap_subtype_val _
      ((unitary_phase e).1.isOpen_fiber (e.phase x))
    have hmem : x ∈ (Subtype.val : e.domain → KPContCotangentActualOverlap.M F) '' {y | e.phase y.val = e.phase x} :=
      ⟨⟨x, hx⟩, rfl, rfl⟩
    filter_upwards [hopen.mem_nhds hmem] with y hy
    rcases hy with ⟨z, hz, rfl⟩
    exact hz
  change _ = e.phase x •
    KPContCotangentRealOrthogonalComplexification.operatorComplexification _ (KPContCotangentActualGenuineTwistIsotropy.Q e x) _
  apply differential_arrow_const e (e.phase x) f g x hx hf hg
  filter_upwards [he, hp] with y hy hpy
  simpa [hpy] using hy

private theorem differentiable_liftExtension {a : ActualChart (U := U) (H := H)}
    {f : omega a → ℂ} (hf : SmoothOnLift a f) (x : omega a) :
    DifferentiableAt ℝ (liftExtension a f) x.val :=
  ((smooth_liftExtension hf).differentiableOn (by simp) x.val x.property).differentiableAt
    ((isOpen_omega a).mem_nhds x.property)

 theorem differential_measurable_local (f : ScalarFields F ζ hζ U R P H)
    (hf : ∀ a, SmoothOnLift a (f a)) (hc : ScalarCompatible f) :
    IsMeasurableCotangentFamily (fun a x => CotangentLogCoframe.j (d F)
      (HyperbolicChart.differential (d F) (liftExtension a (f a)) x.val)) := by
  refine ⟨fun a => measurable_smooth (smooth_differential (hf a)), ?_, ?_⟩
  · intro a γ x hx
    apply differential_arrow (KPContCotangentActualGenuineTwistIsotropy.isotropyArrow a γ) (liftExtension a (f a)) (liftExtension a (f a)) x
      (omega_subset_larger a hx) (differentiable_liftExtension (hf a) ⟨x, hx⟩)
      (differentiable_liftExtension (hf a) ⟨_, isotropy_mem a γ x hx⟩)
    filter_upwards [(isOpen_omega a).mem_nhds hx] with y hy
    simpa [liftExtension, hy, isotropy_mem a γ y hy] using hc.1 a γ y hy
  · intro a b e x hx
    apply differential_arrow e.arrow (liftExtension a (f a)) (liftExtension b (f b)) x hx
      (differentiable_liftExtension (hf a) ⟨x, e.source_shrinking hx⟩)
      (differentiable_liftExtension (hf b) ⟨_, e.target_shrinking hx⟩)
    filter_upwards [e.arrow.isOpen_domain.mem_nhds hx] with y hy
    simpa [liftExtension, e.source_shrinking hy, e.target_shrinking hy] using hc.2 a b e y hy

 theorem smoothOnLift_mul {a : ActualChart (U := U) (H := H)} {f g : omega a → ℂ}
    (hf : SmoothOnLift a f) (hg : SmoothOnLift a g) : SmoothOnLift a (fun x => f x * g x) := by
  obtain ⟨f', hf', he⟩ := hf
  obtain ⟨g', hg', he'⟩ := hg
  exact ⟨fun x => f' x * g' x, hf'.mul hg', fun x => by dsimp; rw [he x, he' x]⟩

 theorem smoothOnLift_ofReal {a : ActualChart (U := U) (H := H)} {f : omega a → ℝ}
    (hf : SmoothOnLift a f) : SmoothOnLift a (fun x => (f x : ℂ)) := by
  obtain ⟨g, hg, he⟩ := hf
  exact ⟨fun x => (g x : ℂ), Complex.ofRealCLM.contDiff.comp_contDiffOn hg,
    fun x => by dsimp; rw [he x]⟩

private theorem contDiff_labeledA :
    ContDiff ℝ (⊤ : ℕ∞) (labeledA (placeEquiv F ζ hζ) :
      KPContCotangentActualOverlap.M F → KPCuspGenuineMonodromy.SymmetricSpace F) := by
  apply contDiff_pi.mpr
  intro k
  exact ((ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin (d F) => KPArch.H3)
    (placeEquiv F ζ hζ |>.symm k)).contDiff.comp
    (CotangentLogCoframe.A (d F)).contDiff)

 theorem smoothOnLift_sectionFields_local (a : ActualChart (U := U) (H := H))
    (s : Sections F ζ hζ U R P H) (hs : IsSmoothSections F ζ hζ U R P H s) :
    SmoothOnLift a (sectionFields s a) := by
  refine ⟨fun y : KPContCotangentActualOverlap.M F => (s a.component).val (labeledA (placeEquiv F ζ hζ) y), ?_, ?_⟩
  · exact ((hs a.component).comp contDiff_labeledA).contDiffOn
  · intro x
    have hcoe : (KPContCotangentActualGenuineTwistIsotropy.isotropyChart a).coefficient s x.val =
        (KPCuspGenuineMonodromy.chi F ζ hζ ((KPContCotangentActualGenuineTwistIsotropy.isotropyChart a).splitting x.val) : ℂ) *
          (s a.component).val ((KPContCotangentActualGenuineTwistIsotropy.isotropyChart a).kind.representative •
            labeledA (KPContCotangentActualGenuineTwistIsotropy.isotropyChart a).places x.val) := rfl
    rw [sectionFields, hcoe]
    simp [KPContCotangentActualGenuineTwistIsotropy.isotropyChart, ChartKind.representative]

 theorem q_isotropyArrow (a : ActualChart (U := U) (H := H)) (γ : KPContCotangentActualGenuineTwistIsotropy.Gamma a) (x : KPContCotangentActualOverlap.M F)
    (hx : x ∈ omega a) :
    q a ((KPContCotangentActualGenuineTwistIsotropy.isotropyArrow a γ).psi x) = q a x := by
  apply congrArg (KPFiniteCuspAtlas.componentMap F ζ hζ U
    ((H.atlas U).representative a.component))
  have hA (y : KPCuspGenuineMonodromy.SymmetricSpace F) :
      labeledA (placeEquiv F ζ hζ) (labeledAInv (placeEquiv F ζ hζ) y) = y := by
    funext k
    simp [labeledA, labeledAInv]
  change KPCuspSiegel.projection F _
    (labeledA (placeEquiv F ζ hζ)
      (coordinateMap (KPContCotangentActualGenuineTwistIsotropy.isotropyChart a) (KPContCotangentActualGenuineTwistIsotropy.isotropyChart a) γ.val.1.val x)) = _
  simp only [coordinateMap, KPContCotangentActualGenuineTwistIsotropy.isotropyChart, ChartKind.representative, inv_one,
    one_mul, mul_one, hA]
  apply Quotient.sound
  exact ⟨γ.val.1.val, rfl⟩

 theorem q_actualBranch {a b : ActualChart (U := U) (H := H)} (e : ActualBranch a b)
    (x : KPContCotangentActualOverlap.M F) : q b (e.arrow.psi x) = q a x := by
  rcases e with ⟨h, e, hs, ht, hl⟩
  rcases a with ⟨i, ca, oa, da, dao, dac, das, dai⟩
  rcases b with ⟨j, cb, ob, db, dbo, dbc, dbs, dbi⟩
  dsimp at h
  subst j
  apply congrArg (KPFiniteCuspAtlas.componentMap F ζ hζ U ((H.atlas U).representative i))
  have hA (y : KPCuspGenuineMonodromy.SymmetricSpace F) :
      labeledA (placeEquiv F ζ hζ) (labeledAInv (placeEquiv F ζ hζ) y) = y := by
    funext k
    simp [labeledA, labeledAInv]
  change KPCuspSiegel.projection F _
    (labeledA (placeEquiv F ζ hζ) (coordinateMap _ _ e.gamma x)) = _
  simp only [coordinateMap, targetChart, KPContCotangentActualGenuineTwistIsotropy.isotropyChart, ChartKind.representative,
    inv_one, one_mul, mul_one, hA]
  apply Quotient.sound
  exact ⟨e.gamma, rfl⟩

private lemma targetChart_coefficient {a b : ActualChart (U := U) (H := H)}
    (h : a.component = b.component) (s : Sections F ζ hζ U R P H) (x : KPContCotangentActualOverlap.M F) :
    (targetChart a b h).coefficient s x = (KPContCotangentActualGenuineTwistIsotropy.isotropyChart b).coefficient s x := by
  rcases a with ⟨i, ca, oa, da, dao, dac, das, dai⟩
  rcases b with ⟨j, cb, ob, db, dbo, dbc, dbs, dbi⟩
  dsimp at h
  subst j
  rfl

 theorem scalarCompatible_sectionFields (s : Sections F ζ hζ U R P H) :
    ScalarCompatible (sectionFields s) := by
  refine ⟨?_, ?_⟩
  · intro a γ x hx
    have hx' : x ∈ (KPContCotangentActualGenuineTwistIsotropy.isotropyChart a).omega := omega_subset_larger a hx
    have h := (KPContCotangentActualOverlap.unitary_phase (KPContCotangentActualGenuineTwistIsotropy.isotropyArrow a γ)).2.2.2 s x hx'
    simpa only [sectionFields] using h
  · intro a b e x hx
    have h := (KPContCotangentActualOverlap.unitary_phase e.arrow).2.2.2 s x hx
    rw [targetChart_coefficient e.component_eq s (e.arrow.psi x)] at h
    simpa only [sectionFields] using h

def gradient (w : SmoothSection (U := U) (H := H)) : Family (U := U) (H := H) :=
  ⟨fun a => chartDifferential a (sectionFields w.val a),
    differential_measurable_local (sectionFields w.val)
      (fun a => smoothOnLift_sectionFields_local a w.val w.property)
      (scalarCompatible_sectionFields w.val)⟩

def ThreeL2 (w : SmoothSection (U := U) (H := H)) : Prop :=
  normIntegral F ζ hζ U R P H w.val < ⊤ ∧
  squareFinite (gradient w) ∧
  normIntegral F ζ hζ U R P H (localLaplacian w) < ⊤

abbrev GraphSection := {w : SmoothSection (U := U) (H := H) // ThreeL2 w}

def sectionClass (w : GraphSection (U := U) (H := H)) : KPContSectorClosedLpSubspace.H F ζ hζ R U :=
  toSector F ζ hζ U R P H
    ⟨w.val.val, ⟨fun i => (w.val.property i).continuous.measurable, w.property.1⟩⟩

def laplacianClass (w : GraphSection (U := U) (H := H)) : KPContSectorClosedLpSubspace.H F ζ hζ R U :=
  toSector F ζ hζ U R P H
    ⟨localLaplacian w.val,
      ⟨fun i => measurable_localLaplacianComplex (s := w.val.val)
        (hs := w.val.property) i, w.property.2.2⟩⟩

def cutoffTest (r : Cutoffs (U := U) (H := H)) (n : ℕ) (w : SmoothSection (U := U) (H := H)) :
    S_U F ζ hζ U R P H :=
  ⟨fun a x => cutoffLift (realCutoff r n) a x * sectionFields w.val a x, by
    refine ⟨?_, ?_, ?_⟩
    · intro a
      exact smoothOnLift_mul (smoothOnLift_ofReal ((realCutoff r n).smooth a))
        (smoothOnLift_sectionFields_local a w.val w.property)
    · refine ⟨?_, ?_⟩
      · intro a γ x hx
        have hsec := (scalarCompatible_sectionFields w.val).1 a γ x hx
        have hcut : cutoffLift (realCutoff r n) a ⟨(KPContCotangentActualGenuineTwistIsotropy.isotropyArrow a γ).psi x,
            isotropy_mem a γ x hx⟩ = cutoffLift (realCutoff r n) a ⟨x, hx⟩ := by
          change (((realCutoff r n).val) (q a ((KPContCotangentActualGenuineTwistIsotropy.isotropyArrow a γ).psi x)) : ℂ) =
            (((realCutoff r n).val) (q a x) : ℂ)
          rw [q_isotropyArrow a γ x hx]
        show cutoffLift (realCutoff r n) a ⟨(KPContCotangentActualGenuineTwistIsotropy.isotropyArrow a γ).psi x,
            isotropy_mem a γ x hx⟩ * sectionFields w.val a ⟨(KPContCotangentActualGenuineTwistIsotropy.isotropyArrow a γ).psi x,
            isotropy_mem a γ x hx⟩ = (KPContCotangentActualGenuineTwistIsotropy.isotropyArrow a γ).phase x *
              (cutoffLift (realCutoff r n) a ⟨x, hx⟩ * sectionFields w.val a ⟨x, hx⟩)
        rw [hcut, hsec]; ring
      · intro a b e x hx
        have hsec := (scalarCompatible_sectionFields w.val).2 a b e x hx
        have hcut : cutoffLift (realCutoff r n) b ⟨e.arrow.psi x, e.target_shrinking hx⟩ =
            cutoffLift (realCutoff r n) a ⟨x, e.source_shrinking hx⟩ := by
          change (((realCutoff r n).val) (q b (e.arrow.psi x)) : ℂ) =
            (((realCutoff r n).val) (q a x) : ℂ)
          rw [q_actualBranch e x]
        show cutoffLift (realCutoff r n) b ⟨e.arrow.psi x, e.target_shrinking hx⟩ *
            sectionFields w.val b ⟨e.arrow.psi x, e.target_shrinking hx⟩ =
            e.arrow.phase x * (cutoffLift (realCutoff r n) a ⟨x, e.source_shrinking hx⟩ *
              sectionFields w.val a ⟨x, e.source_shrinking hx⟩)
        rw [hcut, hsec]; ring
    · have hsub : scalarSupport (fun a x =>
          cutoffLift (realCutoff r n) a x * sectionFields w.val a x) ⊆
          tsupport (r.rho n) := by
        apply closure_minimal _ (isClosed_tsupport _)
        rintro x ⟨a, y, hq, hne⟩
        rw [← hq]
        have h1 : cutoffLift (realCutoff r n) a y ≠ 0 := (mul_ne_zero_iff.mp hne).1
        have hc : r.rho n (q a y.val) ≠ 0 := by
          intro h0
          exact h1 (by simp only [cutoffLift, realCutoff, h0, Complex.ofReal_zero])
        exact subset_tsupport _ (Function.mem_support.mpr hc)
      exact (r.compact_support n).of_isClosed_subset isClosed_closure hsub⟩

theorem cutoff_mem_domain
    (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ)) (hμG : μG.IsHaarMeasure)
    (hR : R.adelicHaar = μG)
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H)
    (r : Cutoffs (U := U) (H := H)) (n : ℕ) (w : SmoothSection (U := U) (H := H)) :
    iota (cutoffTest r n w) ∈
      (KPContActualSectorFriedrichsSynthesis.Δ_U F ζ hζ U R P H μG hμG hR realization).domain := by
  exact (kp_cont_actual_sector_test_friedrichs F ζ hζ μG hμG U R hR P H
    realization).friedrichs.test_mem_laplacian (cutoffTest r n w)

def graphPair
    (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ)) (hμG : μG.IsHaarMeasure)
    (hR : R.adelicHaar = μG)
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H)
    (r : Cutoffs (U := U) (H := H)) (n : ℕ) (w : SmoothSection (U := U) (H := H)) :
    KPContSectorClosedLpSubspace.H F ζ hζ R U × KPContSectorClosedLpSubspace.H F ζ hζ R U :=
  (iota (cutoffTest r n w),
    KPContActualSectorFriedrichsSynthesis.Δ_U F ζ hζ U R P H μG hμG hR realization
      ⟨iota (cutoffTest r n w), cutoff_mem_domain μG hμG hR realization r n w⟩)

def UniformTails {I : Type*} (f : I → KPFiniteCuspAtlas.rawXU F ζ hζ U → ℝ≥0∞) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ i : I,
    (∫⁻ x, f i x ∂(KPContActualSectorCotangentL2.muU F ζ hζ U R P).restrict
      (KPCuspCutoffGraph.highEnds F ζ hζ H.totallyComplex U (H.atlas U) n)) < ENNReal.ofReal ε

def ThreeUniformTails {I : Type*} (w : I → GraphSection (U := U) (H := H)) : Prop :=
  UniformTails (U := U) (H := H) (fun i => squaredNorm F ζ hζ U R P H (w i).val.val) ∧
  UniformTails (U := U) (H := H) (fun i x => (normSquare (gradient (w i).val) x : ℝ≥0∞)) ∧
  UniformTails (U := U) (H := H) (fun i => squaredNorm F ζ hζ U R P H (localLaplacian (w i).val))

 def labeled (d n : ℕ) (p : Fin d ≃ Fin n) :
    HyperbolicChart.Space d ≃L[ℝ] KPArch.Space n :=
  (CotangentLogCoframe.A d).trans
    (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin n => KPArch.H3) p)
private lemma labeled_apply (d n : ℕ) (p : Fin d ≃ Fin n)
    (x : HyperbolicChart.Space d) (k : Fin n) :
    labeled d n p x k = CotangentLogCoframe.A d x (p.symm k) := by
  simp [labeled, ContinuousLinearEquiv.piCongrLeft, LinearEquiv.piCongrLeft,
    Equiv.piCongrLeft, Equiv.piCongrLeft', Equiv.piCongrLeft'_apply]
private lemma labeled_vector (d n : ℕ) (p : Fin d ≃ Fin n) (i : Fin d) (k : Fin 3) :
    labeled d n p (HyperbolicChart.coordinateVector d i k) =
      KPContFlatCuspCasimirSpecialization.coordinateDirection n (p i) k := by
  funext j
  simp only [labeled_apply, CotangentLogCoframe.A_apply,
    HyperbolicChart.coordinateVector, WithLp.toLp,
    KPContFlatCuspCasimirSpecialization.coordinateDirection]
  by_cases h : p.symm j = i
  · have hj : j = p i := by simpa using congrArg p h
    subst j
    fin_cases k <;> simp [Pi.single_eq_same]
  · have hj : j ≠ p i := by intro he; exact h (by simp [he])
    simp [h, hj]
private lemma labeled_first (d n : ℕ) (p : Fin d ≃ Fin n)
    (f : KPArch.Space n → ℂ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (i : Fin d) (k : Fin 3)
    (x : HyperbolicChart.Space d) :
    HyperbolicChart.coordinateDerivative d i k (f ∘ labeled d n p) x =
      fderiv ℝ f (labeled d n p x)
        (KPContFlatCuspCasimirSpecialization.coordinateDirection n (p i) k) := by
  have hh := ((hf.differentiable (by simp) _).hasFDerivAt.comp x
    (labeled d n p).hasFDerivAt).fderiv
  change fderiv ℝ (f ∘ labeled d n p) x _ = _
  rw [hh, ContinuousLinearMap.comp_apply]
  exact congrArg _ (labeled_vector d n p i k)

private lemma differential_relabel (d n : ℕ) (p : Fin d ≃ Fin n)
    (f : KPArch.Space n → ℂ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (x : HyperbolicChart.Space d) (i : Fin d) (k : Fin 3) :
    HyperbolicChart.differential d (f ∘ labeled d n p) x i k =
      HyperbolicChart.differential n (f ∘ CotangentLogCoframe.A n)
        ((CotangentLogCoframe.A n).symm (labeled d n p x)) (p i) k := by
  have hrefl : labeled n n (Equiv.refl _) = CotangentLogCoframe.A n := by
    apply ContinuousLinearEquiv.ext
    funext y j
    exact labeled_apply n n (Equiv.refl _) y j
  have hheight : ((CotangentLogCoframe.A n).symm (labeled d n p x)) (p i, 2) = x (i, 2) := by
    have h := congrArg (fun z : KPArch.Space n => (z (p i)).2)
      ((CotangentLogCoframe.A n).apply_symm_apply (labeled d n p x))
    simpa [CotangentLogCoframe.A_apply, labeled_apply] using h
  unfold HyperbolicChart.differential
  fin_cases k <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  all_goals rw [labeled_first d n p f hf]
  all_goals rw [← hrefl, labeled_first n n (Equiv.refl _) f hf]
  all_goals simp only [hrefl, ContinuousLinearEquiv.apply_symm_apply, Equiv.refl_apply, hheight]
  all_goals simp
  all_goals rw [labeled_first d n p f hf, ← hrefl, labeled_first n n (Equiv.refl _) f hf]
  all_goals simp [hrefl]

private lemma differential_norm_relabel (d n : ℕ) (p : Fin d ≃ Fin n)
    (f : KPArch.Space n → ℂ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (x : HyperbolicChart.Space d) :
    ‖CotangentLogCoframe.j d (HyperbolicChart.differential d (f ∘ labeled d n p) x)‖ =
      Real.sqrt (∑ i : Fin n, ∑ k : Fin 3,
        ‖HyperbolicChart.differential n (f ∘ CotangentLogCoframe.A n)
          ((CotangentLogCoframe.A n).symm (labeled d n p x)) i k‖ ^ 2) := by
  rw [PiLp.norm_eq_of_L2]
  congr 1
  rw [Fintype.sum_prod_type]
  simp only [CotangentLogCoframe.j_apply, differential_relabel d n p f hf]
  exact Equiv.sum_comp p (fun i : Fin n => ∑ k : Fin 3,
    ‖HyperbolicChart.differential n (f ∘ CotangentLogCoframe.A n)
      ((CotangentLogCoframe.A n).symm (labeled d n p x)) i k‖ ^ 2)
private theorem cutoff_lift_germ (r : Cutoffs (U := U) (H := H)) (n : ℕ)
    (a : ActualChart (U := U) (H := H)) (x : omega a) :
    liftExtension a (cutoffLift (realCutoff r n) a) =ᶠ[nhds x.val]
      (fun y => (r.rho n (KPCuspCutoffGraph.basePoint F ζ hζ H.totallyComplex U
        (H.atlas U) a.component (labeled (d F) (KPCuspLogShape.dimension F) (placeEquiv F ζ hζ) y)) : ℂ)) := by
  have hopen : IsOpen (omega a) := a.domain_open.preimage (by unfold labeledA; fun_prop)
  filter_upwards [hopen.mem_nhds x.property] with y hy
  simp only [liftExtension, dite_true, hy, cutoffLift, realCutoff]
  congr 1

private theorem differential_congr {d : ℕ} {f g : HyperbolicChart.Space d → ℂ}
    {x : HyperbolicChart.Space d} (h : f =ᶠ[nhds x] g) :
    HyperbolicChart.differential d f x = HyperbolicChart.differential d g x := by
  have hf := h.fderiv_eq (𝕜 := ℝ)
  funext i k
  simp only [HyperbolicChart.differential, HyperbolicChart.coordinateDerivative, hf]

private theorem actual_cutoff_bounds (r : Cutoffs (U := U) (H := H)) :
    ∀ (n : ℕ) (a : ActualChart (U := U) (H := H)) (x : omega a),
      ‖cutoffDifferential (realCutoff r n) a x‖ +
        ‖HyperbolicChart.laplacian (d F) (liftExtension a (cutoffLift (realCutoff r n) a)) x.val‖ ≤ r.bound := by
  intro n a x
  let f : KPArch.Space (KPCuspLogShape.dimension F) → ℂ := fun z =>
    (r.rho n (KPCuspCutoffGraph.basePoint F ζ hζ H.totallyComplex U (H.atlas U) a.component z) : ℂ)
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := Complex.ofRealCLM.contDiff.comp (r.smooth n a.component)
  let z := labeled (d F) (KPCuspLogShape.dimension F) (placeEquiv F ζ hζ) x.val
  have hgrad : ‖cutoffDifferential (realCutoff r n) a x‖ =
      KPCuspCutoffGraph.scalarGradientNorm F ζ hζ H.totallyComplex U (H.atlas U) (r.rho n) a.component z := by
    unfold cutoffDifferential chartDifferential
    rw [differential_congr (cutoff_lift_germ r n a x)]
    have hA : (CotangentLogCoframe.A (KPCuspLogShape.dimension F) : HyperbolicChart.Space (KPCuspLogShape.dimension F) → KPArch.Space (KPCuspLogShape.dimension F)) = KPCuspCutoffGraph.toArch F := by
      funext y j
      apply Prod.ext
      · apply Complex.ext <;> simp [CotangentLogCoframe.A_apply, KPCuspCutoffGraph.toArch]
      · rfl
    have hAi : (CotangentLogCoframe.A (KPCuspLogShape.dimension F)).symm z = KPCuspCutoffGraph.fromArch F z := by rfl
    have hv := differential_norm_relabel _ _ (placeEquiv F ζ hζ) f hf x.val
    change _ = Real.sqrt (∑ i, ∑ k, ‖HyperbolicChart.differential _
      (f ∘ CotangentLogCoframe.A _) ((CotangentLogCoframe.A _).symm z) i k‖ ^ 2) at hv
    rw [hAi] at hv
    rw [hA] at hv
    exact hv
  have hlap : HyperbolicChart.laplacian (d F) (liftExtension a (cutoffLift (realCutoff r n) a)) x.val =
      KPCuspCutoffGraph.scalarLaplacian F ζ hζ H.totallyComplex U (H.atlas U) (r.rho n) a.component z := by
    rw [KPCuspCutoffGraphApproximation.laplacian_congr_nhds (d F) (cutoff_lift_germ r n a x)]
    have hb := KPContArchLaplacianCoordinateBridge.bridge_equiv (d F) (KPCuspLogShape.dimension F)
      (placeEquiv F ζ hζ) f hf x.val
    have hc := KPContArchLaplacianCoordinateBridge.bridge F f hf z
    change KPContActualSphericalFlatStage.localLaplacian _ f z = _ at hb
    have hfun : (fun y => f (fun k => CotangentLogCoframe.A (d F) y ((placeEquiv F ζ hζ).symm k))) =
        f ∘ labeled (d F) (KPCuspLogShape.dimension F) (placeEquiv F ζ hζ) := by
      funext y
      congr 1
    rw [hfun] at hb
    change HyperbolicChart.laplacian _ (f ∘ labeled _ _ _) x.val = _
    rw [← hb, hc]
    rfl
  rw [hgrad, hlap]
  exact r.derivative_bound n a.component z

variable (F ζ hζ) (U R P H)
variable (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ)) (hμG : μG.IsHaarMeasure)
variable (hR : R.adelicHaar = μG)
variable (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H)

local notation "Δ" => KPContActualSectorFriedrichsSynthesis.Δ_U F ζ hζ U R P H μG hμG hR realization

private theorem local_laplacian_chart_local (w : SmoothSection (U := U) (H := H))
    (a : ActualChart (U := U) (H := H)) (x : omega a) :
    sectionFields (localLaplacian w) a x =
      HyperbolicChart.laplacian (d F) (liftExtension a (sectionFields w.val a)) x.val := by
  have he : liftExtension a (sectionFields w.val a) =ᶠ[nhds x.val]
      fun y => (w.val a.component).val (labeledA (placeEquiv F ζ hζ) y) := by
    have ho : IsOpen (omega a) := a.domain_open.preimage
      contDiff_labeledA.continuous
    filter_upwards [ho.mem_nhds x.property] with y hy
    simp only [liftExtension, dif_pos hy]
    simp [sectionFields, KPContCotangentActualOverlap.LiftedChart.coefficient,
      KPContCotangentActualGenuineTwistIsotropy.isotropyChart, ChartKind.representative]
  rw [KPCuspCutoffGraphApproximation.laplacian_congr_nhds (d F) he]
  have hb := KPContArchLaplacianCoordinateBridge.bridge_equiv (d F)
    (KPCuspLogShape.dimension F) (placeEquiv F ζ hζ)
    (w.val a.component).val (w.property a.component) x.val
  simp only [sectionFields, localLaplacian, KPCuspCutoffGraph.localLaplacianSection,
    KPContCotangentActualOverlap.LiftedChart.coefficient, KPContCotangentActualGenuineTwistIsotropy.isotropyChart,
    ChartKind.representative, map_one, Units.val_one, one_mul, one_smul]
  rw [show KPCuspCutoffGraph.localLaplacianComplex F ζ hζ H.totallyComplex U (H.atlas U)
        w.val a.component (labeledA (placeEquiv F ζ hζ) x.val) =
      KPContActualSphericalFlatStage.localLaplacian (KPCuspLogShape.dimension F)
        (w.val a.component).val (labeledA (placeEquiv F ζ hζ) x.val) from
    (KPContArchLaplacianCoordinateBridge.bridge F (w.val a.component).val
      (w.property a.component) (labeledA (placeEquiv F ζ hζ) x.val)).symm]
  exact hb

private theorem test_action_local
    (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ)) (hμG : μG.IsHaarMeasure)
    (hR : R.adelicHaar = μG)
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H)
    (r : Cutoffs (U := U) (H := H)) (n : ℕ) (w : SmoothSection (U := U) (H := H)) :
    (graphPair μG hμG hR realization r n w).2 = iota (δ_U (D_U (cutoffTest r n w))) :=
  (kp_cont_actual_sector_test_friedrichs F ζ hζ μG hμG U R hR P H
    realization).friedrichs.test_laplacian (cutoffTest r n w)

private theorem norm_j_differential (d : ℕ) (f : HyperbolicChart.Space d → ℂ)
    (x : HyperbolicChart.Space d) :
    ‖CotangentLogCoframe.j d (HyperbolicChart.differential d f x)‖ =
      Real.sqrt (∑ i : Fin d, ∑ k : Fin 3, ‖HyperbolicChart.differential d f x i k‖ ^ 2) := by
  rw [PiLp.norm_eq_of_L2, Fintype.sum_prod_type]
  rfl

include μG hμG hR realization in

theorem cutoff_commutator_bound (r : Cutoffs (U := U) (H := H))
    (w : SmoothSection (U := U) (H := H)) (n : ℕ)
    (a : ActualChart (U := U) (H := H)) (x : omega a) :
    ‖(δ_U (D_U (cutoffTest r n w))).val a x -
        cutoffLift (realCutoff r n) a x * sectionFields (localLaplacian w) a x‖ ≤
      r.bound * (‖sectionFields w.val a x‖ +
        2 * ‖coefficient (gradient w) a x‖) := by
  let f : KPContCotangentActualOverlap.M F → ℂ := fun y =>
    (r.rho n (KPCuspCutoffGraph.basePoint F ζ hζ H.totallyComplex U (H.atlas U)
      a.component (labeledA (placeEquiv F ζ hζ) y)) : ℂ)
  let g : KPContCotangentActualOverlap.M F → ℂ := fun y => (w.val a.component).val (labeledA (placeEquiv F ζ hζ) y)
  have hf : ContDiff ℝ (⊤ : ℕ∞) f :=
    Complex.ofRealCLM.contDiff.comp ((r.smooth n a.component).comp contDiff_labeledA)
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := (w.property a.component).comp contDiff_labeledA
  have hfgerm : liftExtension a (cutoffLift (realCutoff r n) a) =ᶠ[nhds x.val] f :=
    cutoff_lift_germ r n a x
  have hggerm : liftExtension a (sectionFields w.val a) =ᶠ[nhds x.val] g := by
    filter_upwards [(isOpen_omega a).mem_nhds x.property] with y hy
    simp [liftExtension, hy, sectionFields, g, KPContCotangentActualOverlap.LiftedChart.coefficient,
      KPContCotangentActualGenuineTwistIsotropy.isotropyChart, ChartKind.representative]
  have hprod : liftExtension a ((cutoffTest r n w).val a) =ᶠ[nhds x.val] fun y => f y * g y := by
    filter_upwards [hfgerm, hggerm, (isOpen_omega a).mem_nhds x.property] with y hfy hgy hy
    simp only [liftExtension, dite_eq_left hy, cutoffTest] at hfy hgy ⊢
    rw [← hfy, ← hgy]
  have hpointf : f x.val = cutoffLift (realCutoff r n) a x := by
    simpa only [liftExtension, dite_eq_left x.property] using hfgerm.eq_of_nhds.symm
  have hpointg : g x.val = sectionFields w.val a x := by
    simpa only [liftExtension, dite_eq_left x.property] using hggerm.eq_of_nhds.symm
  have hnormf : Real.sqrt (∑ i, ∑ k, ‖HyperbolicChart.differential (d F) f x.val i k‖ ^ 2) =
      ‖cutoffDifferential (realCutoff r n) a x‖ := by
    rw [← norm_j_differential]
    unfold cutoffDifferential chartDifferential
    rw [differential_congr hfgerm]
  have hnormg : Real.sqrt (∑ i, ∑ k, ‖HyperbolicChart.differential (d F) g x.val i k‖ ^ 2) =
      ‖coefficient (gradient w) a x‖ := by
    rw [← norm_j_differential]
    change _ = ‖CotangentLogCoframe.j (d F) (HyperbolicChart.differential (d F)
      (liftExtension a (sectionFields w.val a)) x.val)‖
    rw [differential_congr hggerm]
  have hbound := actual_cutoff_bounds r n a x
  have hlf := KPCuspCutoffGraphApproximation.laplacian_congr_nhds (d F) hfgerm
  have hlg := KPCuspCutoffGraphApproximation.laplacian_congr_nhds (d F) hggerm
  rw [(kp_cont_actual_sector_test_differential_descent F ζ hζ μG hμG U R hR P H realization).laplacian_chart,
    local_laplacian_chart_local F ζ hζ U R P H, KPCuspCutoffGraphApproximation.laplacian_congr_nhds (d F) hprod,
    hlg, ← hpointf]
  have he := KPCuspCutoffGraphApproximation.cutoff_hyperbolic_laplacian_error_bound (d F) f g hf hg x.val
  rw [hpointg, hnormf, hnormg, ← hlf] at he
  refine he.trans ?_
  have hd : ‖cutoffDifferential (realCutoff r n) a x‖ ≤ r.bound := by
    linarith [norm_nonneg (HyperbolicChart.laplacian (d F)
      (liftExtension a (cutoffLift (realCutoff r n) a)) x.val)]
  have hl : ‖HyperbolicChart.laplacian (d F)
      (liftExtension a (cutoffLift (realCutoff r n) a)) x.val‖ ≤ r.bound := by
    linarith [norm_nonneg (cutoffDifferential (realCutoff r n) a x)]
  nlinarith [norm_nonneg (sectionFields w.val a x), norm_nonneg (coefficient (gradient w) a x)]

 def rawCutoffs (r : Cutoffs (U := U) (H := H)) :
    KPCuspCutoffGraphApproximation.Cutoffs F ζ hζ H.totallyComplex U (H.atlas U) where
  rho := r.rho
  smooth := r.smooth
  compact_support := r.compact_support
  nonnegative := r.nonnegative
  le_one := r.le_one
  height_bound := r.height_bound
  above_atlas_threshold := r.above_atlas_threshold
  on_core := r.on_core
  on_sublevel := r.on_sublevel
  above_next := r.above_next
  bound := r.bound
  bound_nonnegative := r.bound_nonnegative
  derivative_bound := r.derivative_bound

include μG hμG hR realization in

theorem cutoff_next_laplacian_eq_off_tail (r : Cutoffs (U := U) (H := H))
    (w : SmoothSection (U := U) (H := H)) (n : ℕ) (hn : r.height_bound ≤ n)
    (a : ActualChart (U := U) (H := H)) (x : omega a)
    (hx : q a x.val ∉ KPCuspCutoffGraph.highEnds F ζ hζ H.totallyComplex U (H.atlas U) n) :
    (δ_U (D_U (cutoffTest r (n+1) w))).val a x = sectionFields (localLaplacian w) a x := by
  have he := KPCuspCutoffGraphApproximation.cutoff_next_eventually_one F ζ hζ H.totallyComplex U (H.atlas U)
    (rawCutoffs F ζ hζ U R P H r) n hn a.component (labeledA (placeEquiv F ζ hζ) x.val) hx
  have hA : Continuous (labeledA (placeEquiv F ζ hζ) : KPContCotangentActualOverlap.M F → KPCuspGenuineMonodromy.SymmetricSpace F) :=
    contDiff_labeledA.continuous
  have hprod : liftExtension a ((cutoffTest r (n+1) w).val a) =ᶠ[nhds x.val]
      liftExtension a (sectionFields w.val a) := by
    filter_upwards [hA.continuousAt.eventually he, (isOpen_omega a).mem_nhds x.property] with y hy hyo
    simp only [liftExtension, dite_eq_left hyo, cutoffTest]
    have hcut : cutoffLift (realCutoff r (n+1)) a ⟨y,hyo⟩ = 1 := by
      change (r.rho (n+1) (KPCuspCutoffGraph.basePoint F ζ hζ H.totallyComplex U (H.atlas U)
        a.component (labeledA (placeEquiv F ζ hζ) y)) : ℂ) = 1
      have hyr : r.rho (n+1) (KPCuspCutoffGraph.basePoint F ζ hζ H.totallyComplex U (H.atlas U)
          a.component (labeledA (placeEquiv F ζ hζ) y)) = 1 := hy
      rw [hyr, Complex.ofReal_one]
    rw [hcut, one_mul]
  rw [(kp_cont_actual_sector_test_differential_descent F ζ hζ μG hμG U R hR P H realization).laplacian_chart,
    local_laplacian_chart_local F ζ hζ U R P H, KPCuspCutoffGraphApproximation.laplacian_congr_nhds (d F) hprod]

include μG hμG hR realization in

theorem cutoff_laplacian_eventually_eq (r : Cutoffs (U := U) (H := H))
    (w : SmoothSection (U := U) (H := H)) (a : ActualChart (U := U) (H := H)) (x : omega a) :
    ∀ᶠ n : ℕ in Filter.atTop, (δ_U (D_U (cutoffTest r n w))).val a x =
      sectionFields (localLaplacian w) a x := by
  have hev := KPCuspCutoffGraphApproximation.ExhaustionGeometry.eventually_not_highEnds F ζ hζ H.totallyComplex U
    (H.atlas U) (q a x.val)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  filter_upwards [Filter.eventually_ge_atTop (max N r.height_bound + 1)] with n hn
  have hnn : n = (n-1)+1 := by omega
  rw [hnn]
  exact cutoff_next_laplacian_eq_off_tail F ζ hζ U R P H μG hμG hR realization r w (n-1)
    (by omega) a x (hN (n-1) (by omega))

private theorem sectionNorm_chart (s : Sections F ζ hζ U R P H)
    (a : ActualChart (U := U) (H := H)) (x : omega a) :
    sectionNorm F ζ hζ U R P H s (q a x.val) = ‖sectionFields s a x‖ := by
  have he : q a x.val = (H.atlas U).components
      ⟨a.component, Quotient.mk _ (labeledA (placeEquiv F ζ hζ) x.val)⟩ :=
    ((H.atlas U).components_formula _ _).symm
  rw [he, sectionNorm_component]
  simp [sectionFields, KPContCotangentActualOverlap.LiftedChart.coefficient,
    KPContCotangentActualGenuineTwistIsotropy.isotropyChart, ChartKind.representative]

private theorem chart_at_base (b : KPFiniteCuspAtlas.rawXU F ζ hζ U) :
    ∃ (a : ActualChart (U := U) (H := H)) (x : omega a), q a x.val = b := by
  obtain ⟨cover⟩ := (kp_cont_actual_cotangent_countable_shrinking F ζ hζ U R P H).2
  have hb : b ∈ ⋃ n, (cover.chart n).baseDomain := by rw [cover.covers]; trivial
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hb
  obtain ⟨y, hy⟩ := hn
  refine ⟨cover.chart n, KPContActualCotangentPieceHilbertSum.coordinates (cover.chart n) y, ?_⟩
  have hc : labeledA (placeEquiv F ζ hζ)
      (KPContActualCotangentPieceHilbertSum.coordinates (cover.chart n) y).val = y.val := by
    funext k
    simp [KPContActualCotangentPieceHilbertSum.coordinates, labeledA, labeledAInv]
  change KPFiniteCuspAtlas.componentMap F ζ hζ U ((H.atlas U).representative (cover.chart n).component)
    (KPCuspSiegel.projection F _ (labeledA (placeEquiv F ζ hζ)
      (KPContActualCotangentPieceHilbertSum.coordinates (cover.chart n) y).val)) = b
  rw [hc]
  exact hy

private theorem fields_scalarSections (f : S_U F ζ hζ U R P H) :
    sectionFields (scalarSections f) = f.val := (Classical.choose_spec (scalar_gluing f)).1.2.2

 def testBorel (f : S_U F ζ hζ U R P H) : BorelL2Sections F ζ hζ U R P H :=
  ⟨scalarSections f, ⟨fun i => ((Classical.choose_spec (scalar_gluing f)).1.1 i).continuous.measurable,
    (finite_integral_iff F ζ hζ U R P H _ (fun i =>
      ((Classical.choose_spec (scalar_gluing f)).1.1 i).continuous.measurable)).mpr (scalar_memLp f)⟩⟩

private theorem toSector_test (f : S_U F ζ hζ U R P H) :
    toSector F ζ hζ U R P H (testBorel F ζ hζ U R P H f) = iota f := by
  apply Subtype.ext
  rfl

private theorem toSector_norm_sq (s : BorelL2Sections F ζ hζ U R P H) :
    ‖toSector F ζ hζ U R P H s‖ ^ 2 = (normIntegral F ζ hζ U R P H s.val).toReal :=
  norm_sq F ζ hζ U R P H s

include μG hμG hR realization in
private theorem error_norm_at_base (r : Cutoffs (U := U) (H := H))
    (w : SmoothSection (U := U) (H := H)) (n : ℕ) (b : KPFiniteCuspAtlas.rawXU F ζ hζ U) :
    sectionNorm F ζ hζ U R P H (scalarSections (δ_U (D_U (cutoffTest r n w))) - localLaplacian w) b ≤
      (2 * r.bound + 1) * (sectionNorm F ζ hζ U R P H w.val b +
        Real.sqrt (normSquare (gradient w) b : ℝ) +
        sectionNorm F ζ hζ U R P H (localLaplacian w) b) := by
  obtain ⟨a, x, rfl⟩ := chart_at_base F ζ hζ U R P H b
  rw [sectionNorm_chart F ζ hζ U R P H, sectionNorm_chart F ζ hζ U R P H,
    sectionNorm_chart F ζ hζ U R P H, normSquare_chart]
  have hsq : Real.sqrt ((‖coefficient (gradient w) a x‖₊ ^ 2 : NNReal) : ℝ) =
      ‖coefficient (gradient w) a x‖ := by
    simp only [NNReal.coe_pow, coe_nnnorm]
    exact Real.sqrt_sq (norm_nonneg _)
  rw [hsq]
  change ‖sectionFields (scalarSections (δ_U (D_U (cutoffTest r n w))) - localLaplacian w) a x‖ ≤ _
  have he : sectionFields (scalarSections (δ_U (D_U (cutoffTest r n w))) - localLaplacian w) a x =
      (δ_U (D_U (cutoffTest r n w))).val a x - sectionFields (localLaplacian w) a x := by
    have hh := congrArg (fun z : ScalarFields F ζ hζ U R P H => z a x)
      (fields_scalarSections F ζ hζ U R P H (δ_U (D_U (cutoffTest r n w))))
    have hs : sectionFields (scalarSections (δ_U (D_U (cutoffTest r n w))) - localLaplacian w) a x =
        sectionFields (scalarSections (δ_U (D_U (cutoffTest r n w)))) a x -
          sectionFields (localLaplacian w) a x := by
      simp [sectionFields, KPContCotangentActualOverlap.LiftedChart.coefficient,
        KPContCotangentActualGenuineTwistIsotropy.isotropyChart, ChartKind.representative]
    rw [hs, hh]
  rw [he]
  have h := cutoff_commutator_bound F ζ hζ U R P H μG hμG hR realization r w n a x
  have hρ : ‖cutoffLift (realCutoff r n) a x - 1‖ ≤ 1 := by
    change ‖(r.rho n (q a x.val) : ℂ) - 1‖ ≤ 1
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [r.nonnegative n (q a x.val)], by linarith [r.le_one n (q a x.val)]⟩
  calc
    _ = ‖((δ_U (D_U (cutoffTest r n w))).val a x -
          cutoffLift (realCutoff r n) a x * sectionFields (localLaplacian w) a x) +
        (cutoffLift (realCutoff r n) a x - 1) * sectionFields (localLaplacian w) a x‖ := by congr 1; ring
    _ ≤ r.bound * (‖sectionFields w.val a x‖ + 2 * ‖coefficient (gradient w) a x‖) +
        ‖sectionFields (localLaplacian w) a x‖ := by
      exact (norm_add_le _ _).trans (add_le_add h (by rw [norm_mul]; nlinarith [norm_nonneg (sectionFields (localLaplacian w) a x)]))
    _ ≤ _ := by nlinarith [r.bound_nonnegative, norm_nonneg (sectionFields w.val a x),
      norm_nonneg (coefficient (gradient w) a x), norm_nonneg (sectionFields (localLaplacian w) a x)]

 def lapError (r : Cutoffs (U := U) (H := H)) (w : GraphSection (U := U) (H := H)) (n : ℕ) :
    BorelL2Sections F ζ hζ U R P H := testBorel F ζ hζ U R P H (δ_U (D_U (cutoffTest r n w.val))) -
      ⟨localLaplacian w.val, ⟨fun i => measurable_localLaplacianComplex w.val.val w.val.property i, w.property.2.2⟩⟩

private theorem fields_sub (s t : Sections F ζ hζ U R P H) (a : ActualChart (U := U) (H := H)) (x : omega a) :
    sectionFields (s-t) a x = sectionFields s a x - sectionFields t a x := by
  simp [sectionFields, KPContCotangentActualOverlap.LiftedChart.coefficient,
    KPContCotangentActualGenuineTwistIsotropy.isotropyChart, ChartKind.representative]

include μG hμG hR realization in
private theorem lapError_zero_off (r : Cutoffs (U := U) (H := H)) (w : GraphSection (U := U) (H := H))
    (n : ℕ) (hn : r.height_bound ≤ n) (b : KPFiniteCuspAtlas.rawXU F ζ hζ U)
    (hb : b ∉ KPCuspCutoffGraph.highEnds F ζ hζ H.totallyComplex U (H.atlas U) n) :
    squaredNorm F ζ hζ U R P H (lapError F ζ hζ U R P H r w (n+1)).val b = 0 := by
  obtain ⟨a,x,rfl⟩ := chart_at_base F ζ hζ U R P H b
  unfold squaredNorm
  rw [sectionNorm_chart F ζ hζ U R P H]
  change ENNReal.ofReal (‖sectionFields (scalarSections (δ_U (D_U (cutoffTest r (n+1) w.val))) -
    localLaplacian w.val) a x‖ ^ 2) = 0
  rw [fields_sub F ζ hζ U R P H]
  have hf := congrArg (fun z : ScalarFields F ζ hζ U R P H => z a x)
    (fields_scalarSections F ζ hζ U R P H (δ_U (D_U (cutoffTest r (n+1) w.val))))
  rw [hf, cutoff_next_laplacian_eq_off_tail F ζ hζ U R P H μG hμG hR realization r w.val n hn a x hb]
  simp

 def threeSquares (w : GraphSection (U := U) (H := H)) (b : KPFiniteCuspAtlas.rawXU F ζ hζ U) : ℝ≥0∞ :=
  squaredNorm F ζ hζ U R P H w.val.val b + (normSquare (gradient w.val) b : ℝ≥0∞) +
    squaredNorm F ζ hζ U R P H (localLaplacian w.val) b

private theorem threeSquares_finite (w : GraphSection (U := U) (H := H)) :
    (∫⁻ b, threeSquares F ζ hζ U R P H w b ∂(baseMeasure (U := U) (R := R) (P := P))) < ⊤ := by
  unfold threeSquares
  have hm := squaredNorm_measurable F ζ hζ U R P H w.val.val (fun i => (w.val.property i).continuous.measurable)
  have hgme : Measurable (fun b => (normSquare (gradient w.val) b : ℝ≥0∞)) :=
    (measurable_normSquare (gradient w.val)).coe_nnreal_ennreal
  rw [lintegral_add_left (show Measurable (fun b => squaredNorm F ζ hζ U R P H w.val.val b +
    (normSquare (gradient w.val) b : ℝ≥0∞)) from hm.add hgme), lintegral_add_left hm]
  have hg : (∫⁻ b, (normSquare (gradient w.val) b : ℝ≥0∞) ∂baseMeasure (U := U) (R := R) (P := P)) < ⊤ := by
    simpa only [squareFinite, ENNReal.ofReal_coe_nnreal] using w.property.2.1
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨w.property.1, hg⟩, w.property.2.2⟩

include μG hμG hR realization in
private theorem lapError_bound (r : Cutoffs (U := U) (H := H)) (w : GraphSection (U := U) (H := H))
    (n : ℕ) (b : KPFiniteCuspAtlas.rawXU F ζ hζ U) :
    squaredNorm F ζ hζ U R P H (lapError F ζ hζ U R P H r w n).val b ≤
      ENNReal.ofReal (3*(2*r.bound+1)^2) * threeSquares F ζ hζ U R P H w b := by
  let A := sectionNorm F ζ hζ U R P H w.val.val b
  let B := Real.sqrt (normSquare (gradient w.val) b : ℝ)
  let D := sectionNorm F ζ hζ U R P H (localLaplacian w.val) b
  let Z := sectionNorm F ζ hζ U R P H (lapError F ζ hζ U R P H r w n).val b
  have hz : 0 ≤ Z := by
    change 0 ≤ sectionNorm F ζ hζ U R P H (lapError F ζ hζ U R P H r w n).val b
    obtain ⟨a,x,rfl⟩ := chart_at_base F ζ hζ U R P H b
    rw [sectionNorm_chart F ζ hζ U R P H]
    exact norm_nonneg _
  have he : Z ≤ (2*r.bound+1)*(A+B+D) := error_norm_at_base F ζ hζ U R P H μG hμG hR realization r w.val n b
  have hs : Z^2 ≤ (3*(2*r.bound+1)^2)*(A^2+B^2+D^2) := by
    have hh : (A+B+D)^2 ≤ 3*(A^2+B^2+D^2) := by nlinarith [sq_nonneg (A-B), sq_nonneg (A-D), sq_nonneg (B-D)]
    nlinarith [r.bound_nonnegative, sq_nonneg (2*r.bound+1), sq_nonneg (Z+(2*r.bound+1)*(A+B+D))]
  have hB : B^2 = (normSquare (gradient w.val) b : ℝ) := Real.sq_sqrt (NNReal.coe_nonneg _)
  have hen := ENNReal.ofReal_le_ofReal hs
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) (sq_nonneg _),
    ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), hB, ENNReal.ofReal_coe_nnreal] at hen
  exact hen

 def scalarError (r : Cutoffs (U := U) (H := H)) (w : GraphSection (U := U) (H := H)) (n : ℕ) :
    BorelL2Sections F ζ hζ U R P H := testBorel F ζ hζ U R P H (cutoffTest r n w.val) -
      ⟨w.val.val, ⟨fun i => (w.val.property i).continuous.measurable, w.property.1⟩⟩

private theorem scalarError_formula (r : Cutoffs (U := U) (H := H)) (w : GraphSection (U := U) (H := H))
    (n : ℕ) (a : ActualChart (U := U) (H := H)) (x : omega a) :
    sectionFields (scalarError F ζ hζ U R P H r w n).val a x =
      ((r.rho n (q a x.val) : ℂ)-1)*sectionFields w.val.val a x := by
  change sectionFields (scalarSections (cutoffTest r n w.val) - w.val.val) a x = _
  rw [fields_sub F ζ hζ U R P H]
  have hf := congrArg (fun z : ScalarFields F ζ hζ U R P H => z a x)
    (fields_scalarSections F ζ hζ U R P H (cutoffTest r n w.val))
  rw [hf]
  change (r.rho n (q a x.val) : ℂ)*_ - _ = _
  ring

private theorem scalarError_bound (r : Cutoffs (U := U) (H := H)) (w : GraphSection (U := U) (H := H))
    (n : ℕ) (b : KPFiniteCuspAtlas.rawXU F ζ hζ U) :
    squaredNorm F ζ hζ U R P H (scalarError F ζ hζ U R P H r w n).val b ≤
      squaredNorm F ζ hζ U R P H w.val.val b := by
  obtain ⟨a,x,rfl⟩ := chart_at_base F ζ hζ U R P H b
  unfold squaredNorm
  rw [sectionNorm_chart F ζ hζ U R P H, sectionNorm_chart F ζ hζ U R P H,
    scalarError_formula F ζ hζ U R P H, norm_mul]
  have hr : ‖(r.rho n (q a x.val) : ℂ)-1‖ ≤ 1 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [r.nonnegative n (q a x.val)], by linarith [r.le_one n (q a x.val)]⟩
  apply ENNReal.ofReal_le_ofReal
  exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (by simpa using mul_le_mul_of_nonneg_right hr (norm_nonneg (sectionFields w.val.val a x))) 2

private theorem scalarError_zero_off (r : Cutoffs (U := U) (H := H)) (w : GraphSection (U := U) (H := H))
    (n : ℕ) (hn : r.height_bound ≤ n) (b : KPFiniteCuspAtlas.rawXU F ζ hζ U)
    (hb : b ∉ KPCuspCutoffGraph.highEnds F ζ hζ H.totallyComplex U (H.atlas U) n) :
    squaredNorm F ζ hζ U R P H (scalarError F ζ hζ U R P H r w n).val b = 0 := by
  obtain ⟨a,x,rfl⟩ := chart_at_base F ζ hζ U R P H b
  unfold squaredNorm
  rw [sectionNorm_chart F ζ hζ U R P H, scalarError_formula F ζ hζ U R P H,
    r.on_sublevel n hn _ hb]
  simp

private theorem norm_tendsto_of_integral (e : ℕ → BorelL2Sections F ζ hζ U R P H)
    (he : Filter.Tendsto (fun n => normIntegral F ζ hζ U R P H (e n).val) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n => ‖toSector F ζ hζ U R P H (e n)‖) Filter.atTop (nhds 0) := by
  have ht := (ENNReal.tendsto_toReal (a := 0) (by simp)).comp he
  have hs := (Real.continuous_sqrt.tendsto (0:ℝ)).comp ht
  simpa only [Function.comp_def, ENNReal.toReal_zero, Real.sqrt_zero,
    ← toSector_norm_sq F ζ hζ U R P H, Real.sqrt_sq (norm_nonneg _)] using hs

include μG hμG hR realization in
private theorem error_integral_tendsto (r : Cutoffs (U := U) (H := H)) (w : GraphSection (U := U) (H := H)) :
    Filter.Tendsto (fun n => normIntegral F ζ hζ U R P H (scalarError F ζ hζ U R P H r w n).val)
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun n => normIntegral F ζ hζ U R P H (lapError F ζ hζ U R P H r w n).val)
      Filter.atTop (nhds 0) := by
  have hscalar : ∀ b, ∀ᶠ n : ℕ in Filter.atTop,
      squaredNorm F ζ hζ U R P H (scalarError F ζ hζ U R P H r w n).val b = 0 := by
    intro b
    filter_upwards [Filter.eventually_ge_atTop r.height_bound,
      KPCuspCutoffGraphApproximation.ExhaustionGeometry.eventually_not_highEnds F ζ hζ H.totallyComplex U (H.atlas U) b] with n hn hb
    exact scalarError_zero_off F ζ hζ U R P H r w n hn b hb
  have hlap : ∀ b, ∀ᶠ n : ℕ in Filter.atTop,
      squaredNorm F ζ hζ U R P H (lapError F ζ hζ U R P H r w n).val b = 0 := by
    intro b
    obtain ⟨a,x,rfl⟩ := chart_at_base F ζ hζ U R P H b
    filter_upwards [cutoff_laplacian_eventually_eq F ζ hζ U R P H μG hμG hR realization r w.val a x] with n hn
    unfold squaredNorm
    rw [sectionNorm_chart F ζ hζ U R P H]
    change ENNReal.ofReal (‖sectionFields (scalarSections (δ_U (D_U (cutoffTest r n w.val))) - localLaplacian w.val) a x‖^2) = 0
    rw [fields_sub F ζ hζ U R P H]
    have hf := congrArg (fun z : ScalarFields F ζ hζ U R P H => z a x)
      (fields_scalarSections F ζ hζ U R P H (δ_U (D_U (cutoffTest r n w.val))))
    rw [hf, hn]
    simp
  constructor
  · have ht := tendsto_lintegral_of_dominated_convergence
      (μ := baseMeasure (U := U) (R := R) (P := P))
      (squaredNorm F ζ hζ U R P H w.val.val)
      (fun n => squaredNorm_measurable F ζ hζ U R P H _ (scalarError F ζ hζ U R P H r w n).property.1)
      (fun n => Filter.Eventually.of_forall (scalarError_bound F ζ hζ U R P H r w n))
      (ne_of_lt w.property.1)
      (Filter.Eventually.of_forall (fun b => tendsto_const_nhds.congr' ((hscalar b).mono (fun n hn => hn.symm))))
    simpa only [normIntegral, lintegral_zero] using ht
  · have hfin : (∫⁻ b, ENNReal.ofReal (3*(2*r.bound+1)^2)*threeSquares F ζ hζ U R P H w b
        ∂baseMeasure (U := U) (R := R) (P := P)) ≠ ⊤ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ne_of_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (threeSquares_finite F ζ hζ U R P H w))
    have ht := tendsto_lintegral_of_dominated_convergence
      (μ := baseMeasure (U := U) (R := R) (P := P))
      (fun b => ENNReal.ofReal (3*(2*r.bound+1)^2)*threeSquares F ζ hζ U R P H w b)
      (fun n => squaredNorm_measurable F ζ hζ U R P H _ (lapError F ζ hζ U R P H r w n).property.1)
      (fun n => Filter.Eventually.of_forall (lapError_bound F ζ hζ U R P H μG hμG hR realization r w n)) hfin
      (Filter.Eventually.of_forall (fun b => tendsto_const_nhds.congr' ((hlap b).mono (fun n hn => hn.symm))))
    simpa only [normIntegral, lintegral_zero] using ht

include μG hμG hR realization in
private theorem graph_error_classes (r : Cutoffs (U := U) (H := H)) (w : GraphSection (U := U) (H := H)) (n : ℕ) :
    (graphPair μG hμG hR realization r n w.val).1 - sectionClass w =
      toSector F ζ hζ U R P H (scalarError F ζ hζ U R P H r w n) ∧
    (graphPair μG hμG hR realization r n w.val).2 - laplacianClass w =
      toSector F ζ hζ U R P H (lapError F ζ hζ U R P H r w n) := by
  constructor
  · change iota (cutoffTest r n w.val) - toSector F ζ hζ U R P H _ =
      toSector F ζ hζ U R P H (_ - _)
    rw [map_sub (toSector F ζ hζ U R P H), toSector_test]
  · rw [test_action_local F ζ hζ U R P H μG hμG hR realization]
    change iota (δ_U (D_U (cutoffTest r n w.val))) - toSector F ζ hζ U R P H _ =
      toSector F ζ hζ U R P H (_ - _)
    rw [map_sub (toSector F ζ hζ U R P H), toSector_test]

include μG hμG hR realization in
private theorem graph_limit_local (r : Cutoffs (U := U) (H := H)) (w : GraphSection (U := U) (H := H)) :
    Filter.Tendsto (fun n => graphPair μG hμG hR realization r n w.val)
      Filter.atTop (nhds (sectionClass w, laplacianClass w)) := by
  obtain ⟨hs,hl⟩ := error_integral_tendsto F ζ hζ U R P H μG hμG hR realization r w
  apply Filter.Tendsto.prodMk_nhds
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have he := fun n => (graph_error_classes F ζ hζ U R P H μG hμG hR realization r w n).1
    change Filter.Tendsto (fun n => ‖(graphPair μG hμG hR realization r n w.val).1 - sectionClass w‖) _ _
    simp_rw [he]
    exact norm_tendsto_of_integral F ζ hζ U R P H _ hs
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have he := fun n => (graph_error_classes F ζ hζ U R P H μG hμG hR realization r w n).2
    change Filter.Tendsto (fun n => ‖(graphPair μG hμG hR realization r n w.val).2 - laplacianClass w‖) _ _
    simp_rw [he]
    exact norm_tendsto_of_integral F ζ hζ U R P H _ hl

include μG hμG hR realization in
private theorem scalarError_next_zero_off (r : Cutoffs (U := U) (H := H)) (w : GraphSection (U := U) (H := H))
    (n : ℕ) (hn : r.height_bound ≤ n) (b : KPFiniteCuspAtlas.rawXU F ζ hζ U)
    (hb : b ∉ KPCuspCutoffGraph.highEnds F ζ hζ H.totallyComplex U (H.atlas U) n) :
    squaredNorm F ζ hζ U R P H (scalarError F ζ hζ U R P H r w (n+1)).val b = 0 := by
  obtain ⟨a,x,rfl⟩ := chart_at_base F ζ hζ U R P H b
  have he := KPCuspCutoffGraphApproximation.cutoff_next_eventually_one F ζ hζ H.totallyComplex U (H.atlas U)
    (rawCutoffs F ζ hζ U R P H r) n hn a.component (labeledA (placeEquiv F ζ hζ) x.val) hb
  have hr : r.rho (n+1) (q a x.val) = 1 := he.self_of_nhds
  unfold squaredNorm
  rw [sectionNorm_chart F ζ hζ U R P H, scalarError_formula F ζ hζ U R P H, hr]
  simp

include μG hμG hR realization in
private theorem error_tail_bound (r : Cutoffs (U := U) (H := H)) (w : GraphSection (U := U) (H := H))
    (n : ℕ) (hn : r.height_bound ≤ n) :
    normIntegral F ζ hζ U R P H (scalarError F ζ hζ U R P H r w (n+1)).val ≤
      ENNReal.ofReal (3*(2*r.bound+1)^2) *
        ∫⁻ b, threeSquares F ζ hζ U R P H w b
          ∂(baseMeasure (U := U) (R := R) (P := P)).restrict
            (KPCuspCutoffGraph.highEnds F ζ hζ H.totallyComplex U (H.atlas U) n) ∧
    normIntegral F ζ hζ U R P H (lapError F ζ hζ U R P H r w (n+1)).val ≤
      ENNReal.ofReal (3*(2*r.bound+1)^2) *
        ∫⁻ b, threeSquares F ζ hζ U R P H w b
          ∂(baseMeasure (U := U) (R := R) (P := P)).restrict
            (KPCuspCutoffGraph.highEnds F ζ hζ H.totallyComplex U (H.atlas U) n) := by
  let Q := ENNReal.ofReal (3*(2*r.bound+1)^2)
  let s := KPCuspCutoffGraph.highEnds F ζ hζ H.totallyComplex U (H.atlas U) n
  have hQ : 1 ≤ Q := by
    dsimp [Q]
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    nlinarith [r.bound_nonnegative]
  have hb (e : BorelL2Sections F ζ hζ U R P H)
      (hz : ∀ b ∉ s, squaredNorm F ζ hζ U R P H e.val b = 0)
      (he : ∀ b, squaredNorm F ζ hζ U R P H e.val b ≤ Q*threeSquares F ζ hζ U R P H w b) :
      normIntegral F ζ hζ U R P H e.val ≤ Q*∫⁻ b in s, threeSquares F ζ hζ U R P H w b
        ∂baseMeasure (U := U) (R := R) (P := P) := by
    calc
      _ ≤ ∫⁻ b, s.indicator (fun b => Q*threeSquares F ζ hζ U R P H w b) b
          ∂baseMeasure (U := U) (R := R) (P := P) := lintegral_mono (fun b => by
            by_cases h : b ∈ s
            · rw [Set.indicator_of_mem h]; exact he b
            · rw [Set.indicator_of_notMem h, hz b h])
      _ ≤ ∫⁻ b in s, Q*threeSquares F ζ hζ U R P H w b
          ∂baseMeasure (U := U) (R := R) (P := P) := lintegral_indicator_le _ _
      _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  constructor
  · apply hb _ (scalarError_next_zero_off F ζ hζ U R P H μG hμG hR realization r w n hn)
    intro b
    apply (scalarError_bound F ζ hζ U R P H r w (n+1) b).trans
    apply (show squaredNorm F ζ hζ U R P H w.val.val b ≤ threeSquares F ζ hζ U R P H w b from
      (le_add_right le_rfl).trans (le_add_right le_rfl)).trans
    exact le_mul_of_one_le_left' hQ
  · exact hb _ (lapError_zero_off F ζ hζ U R P H μG hμG hR realization r w n hn)
      (lapError_bound F ζ hζ U R P H μG hμG hR realization r w (n+1))

private theorem norm_lt_of_integral_le (e : BorelL2Sections F ζ hζ U R P H) (ε : ℝ) (hε : 0 < ε)
    (he : normIntegral F ζ hζ U R P H e.val ≤ ENNReal.ofReal (ε^2/2)) :
    ‖toSector F ζ hζ U R P H e‖ < ε := by
  have ht := (ENNReal.toReal_le_toReal (ne_of_lt e.property.2) ENNReal.ofReal_ne_top).mpr he
  rw [ENNReal.toReal_ofReal (by positivity), ← toSector_norm_sq F ζ hζ U R P H] at ht
  nlinarith [norm_nonneg (toSector F ζ hζ U R P H e)]

include μG hμG hR realization in
private theorem uniform_graph_limit_local (r : Cutoffs (U := U) (H := H))
    {I : Type*} (w : I → GraphSection (U := U) (H := H)) (hw : ThreeUniformTails w)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ i : I,
      dist (graphPair μG hμG hR realization r n (w i).val)
        (sectionClass (w i), laplacianClass (w i)) < ε := by
  let Q : ℝ := 3*(2*r.bound+1)^2
  have hQ : 0 < Q := by dsimp [Q]; nlinarith [r.bound_nonnegative]
  let η : ℝ := ε^2/(6*Q)
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨Ns,hs⟩ := hw.1 η hη
  obtain ⟨Ng,hg⟩ := hw.2.1 η hη
  obtain ⟨Nl,hl⟩ := hw.2.2 η hη
  refine ⟨max (max Ns Ng) (max Nl r.height_bound)+1, ?_⟩
  intro n hn i
  have hn0 : n = (n-1)+1 := by omega
  have htail : ENNReal.ofReal Q * (∫⁻ b, threeSquares F ζ hζ U R P H (w i) b
      ∂(baseMeasure (U := U) (R := R) (P := P)).restrict
        (KPCuspCutoffGraph.highEnds F ζ hζ H.totallyComplex U (H.atlas U) (n-1 : ℕ))) ≤
      ENNReal.ofReal (ε^2/2) := by
    have hm := squaredNorm_measurable F ζ hζ U R P H (w i).val.val
      (fun j => ((w i).val.property j).continuous.measurable)
    have hgm : Measurable (fun b => (normSquare (gradient (w i).val) b : ℝ≥0∞)) :=
      (measurable_normSquare (gradient (w i).val)).coe_nnreal_ennreal
    unfold threeSquares
    rw [lintegral_add_left (show Measurable (fun b => squaredNorm F ζ hζ U R P H (w i).val.val b +
      (normSquare (gradient (w i).val) b : ℝ≥0∞)) from hm.add hgm), lintegral_add_left hm]
    have hs' := (hs (n-1) (by omega) i).le
    have hg' := (hg (n-1) (by omega) i).le
    have hl' := (hl (n-1) (by omega) i).le
    have hsum := add_le_add (add_le_add hs' hg') hl'
    have hprod := mul_le_mul_right hsum (ENNReal.ofReal Q)
    have hη0 : 0 ≤ η := le_of_lt hη
    have hid : Q*(η+η+η) = ε^2/2 := by dsimp [η]; field_simp; ring
    rw [← ENNReal.ofReal_add hη0 hη0,
      ← ENNReal.ofReal_add (by positivity) hη0, ← ENNReal.ofReal_mul (le_of_lt hQ), hid] at hprod
    exact hprod
  obtain ⟨hes,hel⟩ := error_tail_bound F ζ hζ U R P H μG hμG hR realization r (w i) (n-1) (by omega)
  rw [← hn0] at hes hel
  have hsc := norm_lt_of_integral_le F ζ hζ U R P H _ ε hε (hes.trans htail)
  have hlc := norm_lt_of_integral_le F ζ hζ U R P H _ ε hε (hel.trans htail)
  have hc := graph_error_classes F ζ hζ U R P H μG hμG hR realization r (w i) n
  rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm, hc.1, hc.2]
  exact max_lt hsc hlc

structure Properties (r : Cutoffs (U := U) (H := H)) : Prop where

  local_laplacian_chart : ∀ (w : SmoothSection (U := U) (H := H))
      (a : ActualChart (U := U) (H := H)) (x : omega a),
    sectionFields (localLaplacian w) a x =
      HyperbolicChart.laplacian (d F) (liftExtension a (sectionFields w.val a)) x.val

  actual_derivative_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ)
      (a : ActualChart (U := U) (H := H)) (x : omega a),
    ‖cutoffDifferential (realCutoff r n) a x‖ +
      ‖HyperbolicChart.laplacian (d F) (liftExtension a (cutoffLift (realCutoff r n) a)) x.val‖ ≤ C

  test_action : ∀ (n : ℕ) (w : SmoothSection (U := U) (H := H)),
    (graphPair μG hμG hR realization r n w).2 = iota (δ_U (D_U (cutoffTest r n w)))
  graph_limit : ∀ w : GraphSection (U := U) (H := H),
    Filter.Tendsto (fun n => graphPair μG hμG hR realization r n w.val)
      Filter.atTop (nhds (sectionClass w, laplacianClass w))

  closed_graph_consequence : ∀ w : GraphSection (U := U) (H := H),
    ∃ hw : sectionClass w ∈ (Δ).domain, (Δ) ⟨sectionClass w, hw⟩ = laplacianClass w

  uniform_graph_limit : ∀ {I : Type*} (w : I → GraphSection (U := U) (H := H)),
    ThreeUniformTails w → ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ i : I,
        dist (graphPair μG hμG hR realization r n (w i).val)
          (sectionClass (w i), laplacianClass (w i)) < ε

end DedekindZetaZeroFree.KPContActualSectorCutoffGraphLimit

namespace DedekindZetaZeroFree

theorem kp_cont_actual_sector_cutoff_graph_limit
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ)) (hμG : μG.IsHaarMeasure)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ) (hR : R.adelicHaar = μG)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H) :
    ∃ r : KPContActualSectorCutoffGraphLimit.Cutoffs (U := U) (H := H),
      KPContActualSectorCutoffGraphLimit.Properties F ζ hζ U R P H μG hμG hR realization r := by
  obtain ⟨r⟩ := KPCuspCutoffGraph.cutoffs_exist F ζ hζ H.totallyComplex U (H.atlas U)
  refine ⟨r, ?_⟩
  exact
    { local_laplacian_chart := fun w a x =>
        KPContActualSectorCutoffGraphLimit.local_laplacian_chart_local
          F ζ hζ U R P H w a x
      actual_derivative_bound := ⟨r.bound, r.bound_nonnegative,
        KPContActualSectorCutoffGraphLimit.actual_cutoff_bounds r⟩
      test_action := fun n w =>
        KPContActualSectorCutoffGraphLimit.test_action_local
          F ζ hζ U R P H μG hμG hR realization r n w
      graph_limit := fun w => KPContActualSectorCutoffGraphLimit.graph_limit_local
        F ζ hζ U R P H μG hμG hR realization r w
      closed_graph_consequence := fun w =>
        KPCuspCutoffGraphApproximation.closed_graph_limit
          (KPContActualSectorFriedrichsSynthesis.Δ_U F ζ hζ U R P H μG hμG hR realization)
          (kp_cont_actual_sector_test_friedrichs F ζ hζ μG hμG U R hR P H realization).friedrichs.laplacian_closed
          (fun n => KPContActualSectorCutoffGraphLimit.graphPair μG hμG hR realization r n w.val)
          (fun n => ⟨KPContActualSectorCutoffGraphLimit.cutoff_mem_domain μG hμG hR realization r n w.val, rfl⟩)
          _ _ (KPContActualSectorCutoffGraphLimit.graph_limit_local F ζ hζ U R P H μG hμG hR realization r w)
      uniform_graph_limit := fun w hw ε hε =>
        KPContActualSectorCutoffGraphLimit.uniform_graph_limit_local
          F ζ hζ U R P H μG hμG hR realization r w hw ε hε }

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.Chamber.DomainJetEquations
section







noncomputable section
open scoped Classical NumberField BigOperators
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContActualChamberDomainEquations

open KPContActualChamberThreeL2Tails

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
variable (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ)) (hμG : μG.IsHaarMeasure)
variable (hR : R.adelicHaar = μG)
variable (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ
  (level F ζ hζ C R P H U) R P H)
variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
variable (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
variable (hι : Function.Injective ι) (f : ℂ → S)
variable (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
variable {T : ℝ} (buffer : KPContActualCollarBuffer.CollarBuffer F ζ hζ
  (level F ζ hζ C R P H U) R P H T)
variable (χ : KPContActualAllCuspSource.Cusps F ζ hζ C R P H U → KPCutoffSource.SmoothCuspCutoff T)
variable (source : KPContActualAllCuspSource.Source F ζ hζ C R P H U ι buffer
  KPContinuation.spectralDomain f χ)

local notation "Δ" => KPContActualSectorFriedrichsSynthesis.Δ_U F ζ hζ
  (level F ζ hζ C R P H U) R P H μG hμG hR realization
local notation "u" => UJet F ζ hζ C R P H U ι f buffer χ source hι hf
local notation "h" => HJet F ζ hζ C R P H U ι f buffer χ source hι hf
local notation "dloc" => DeltaJet F ζ hζ C R P H U ι f buffer χ source hι hf
local notation "w" => smoothG F ζ hζ C R P H U ι f buffer χ source hι hf

structure Properties
    (r : KPContActualSectorCutoffGraphLimit.Cutoffs
      (U := level F ζ hζ C R P H U) (H := H)) : Prop where
  mem_domain : ∀ (k : ℕ) (s : ℂ), s ∈ V → u k s ∈ (Δ).domain

  local_action : ∀ (k : ℕ) (s : ℂ) (hs : s ∈ V),
    (Δ) ⟨u k s, mem_domain k s hs⟩ = dloc k s
  equation : ∀ (k : ℕ) (s : ℂ) (hs : s ∈ V),
    (Δ) ⟨u k s, mem_domain k s hs⟩ -
      KPContActualChamberCasimirJets.lambda F s • u k s =
    -h k s + ∑ j ∈ Finset.Icc 1 (min k 2),
      ((Nat.choose k j : ℂ) * KPContActualChamberCasimirJets.lambdaJet F j s) • u (k-j) s

  uniform_bounds : ∀ (L : Set ℂ), IsCompact L → ∀ (hL : L ⊆ V) (k : ℕ),
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (s : ℂ) (hs : s ∈ L),
      ‖u k s‖ ≤ B ∧ ‖u k s‖ + ‖(Δ) ⟨u k s, mem_domain k s (hL hs)⟩‖ ≤ B

  uniform_graph_limit : ∀ (L : Set ℂ), IsCompact L → ∀ (hL : L ⊆ V) (k : ℕ),
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (s : ℂ) (hs : s ∈ L),
      dist (KPContActualSectorCutoffGraphLimit.graphPair μG hμG hR realization r n (w k s))
        (u k s, (Δ) ⟨u k s, mem_domain k s (hL hs)⟩) < ε

  zero_equation : ∀ (s : ℂ) (hs : s ∈ V),
    (Δ) ⟨u 0 s, mem_domain 0 s hs⟩ -
      KPContActualChamberCasimirJets.lambda F s • u 0 s = -h 0 s

  zero_representatives : ∀ s ∈ V,
    ((u 0 s).val : Covered F ζ hζ C R P H U → ℂ) =ᵐ[measure F ζ hζ C R P H U]
      (fun x => KPContActualChamberNormalSeries.E F ζ hζ U ι f s
        (KPContActualChamberNormalSeries.coveredRepresentative F ζ hζ C R P H U x) -
        KPContActualCutoffSmoothDescent.scalar F ζ hζ C R P H U (source.descent.cutoff s) x) ∧
    ((h 0 s).val : Covered F ζ hζ C R P H U → ℂ) =ᵐ[measure F ζ hζ C R P H U]
      KPContActualCutoffSmoothDescent.scalar F ζ hζ C R P H U (source.descent.commutator s)

   abbrev GS := KPContActualSectorCutoffGraphLimit.GraphSection
    (U := level F ζ hζ C R P H U) (H := H)

   def gs (k : ℕ) (s : ℂ) (hs : s ∈ V) : GS F ζ hζ C R P H U :=
    ⟨smoothG F ζ hζ C R P H U ι f buffer χ source hι hf k s, by
       exact (integrability F ζ hζ C R P H U ι f buffer χ source hι hf k s).1.2,
     by exact (integrability F ζ hζ C R P H U ι f buffer χ source hι hf k s).2.2.2,
     by exact (integrability F ζ hζ C R P H U ι f buffer χ source hι hf k s).2.2.1.2⟩

  private lemma sectionClass_gs (k : ℕ) (s : ℂ) (hs : s ∈ V) :
      KPContActualSectorCutoffGraphLimit.sectionClass
        (U := level F ζ hζ C R P H U) (H := H)
        (gs F ζ hζ C R P H U ι hι f hf buffer χ source k s hs) = u k s := rfl

  private lemma laplacianClass_gs (k : ℕ) (s : ℂ) (hs : s ∈ V) :
      KPContActualSectorCutoffGraphLimit.laplacianClass
        (U := level F ζ hζ C R P H U) (H := H)
        (gs F ζ hζ C R P H U ι hι f hf buffer χ source k s hs) = dloc k s := rfl

  private lemma toSector_ofReal_norm_sq
      (x : KPContSectorLineL2Isometry.BorelL2Sections F ζ hζ
        (level F ζ hζ C R P H U) R P H) :
      ENNReal.ofReal (‖KPContSectorLineL2Isometry.toSector F ζ hζ
        (level F ζ hζ C R P H U) R P H x‖ ^ 2) =
        KPContSectorLineL2Isometry.normIntegral F ζ hζ
          (level F ζ hζ C R P H U) R P H x.val := by
    have h2 : (KPContSectorLineL2Isometry.sectorLineIsometry F ζ hζ
        (level F ζ hζ C R P H U) R P H)
        (KPContSectorLineL2Isometry.toSector F ζ hζ
          (level F ζ hζ C R P H U) R P H x) =
        KPContSectorLineL2Isometry.mk F ζ hζ (level F ζ hζ C R P H U) R P H x := by
      have hline : KPContSectorLineL2Isometry.lineToSector F ζ hζ
          (level F ζ hζ C R P H U) R P H
          (KPContSectorLineL2Isometry.mk F ζ hζ (level F ζ hζ C R P H U) R P H x) =
          KPContSectorLineL2Isometry.toSector F ζ hζ
            (level F ζ hζ C R P H U) R P H x := rfl
      rw [← hline]
      exact LinearEquiv.symm_apply_apply _ _
    have hnorm : ‖KPContSectorLineL2Isometry.toSector F ζ hζ
        (level F ζ hζ C R P H U) R P H x‖ =
        ‖KPContSectorLineL2Isometry.mk F ζ hζ (level F ζ hζ C R P H U) R P H x‖ := by
      rw [← h2]
      exact (LinearIsometryEquiv.norm_map _ _).symm
    rw [hnorm]
    exact KPContSectorLineL2Isometry.ofReal_norm_sq F ζ hζ (level F ζ hζ C R P H U) R P H x

  private lemma UJet_ofReal_norm_sq (k : ℕ) (s : ℂ) :
      ENNReal.ofReal (‖u k s‖ ^ 2) =
        squareIntegral F ζ hζ C R P H U ι f buffer χ source hι hf 0 k s := by
    rw [show u k s = KPContSectorLineL2Isometry.toSector F ζ hζ
        (level F ζ hζ C R P H U) R P H
        (borelG F ζ hζ C R P H U ι f buffer χ source hι hf k s) from rfl]
    rw [toSector_ofReal_norm_sq]
    simp [squareIntegral, squaredDensity, baseMeasure, KPContSectorLineL2Isometry.normIntegral,
      borelG]

  private lemma DeltaJet_ofReal_norm_sq (k : ℕ) (s : ℂ) :
      ENNReal.ofReal (‖dloc k s‖ ^ 2) =
        squareIntegral F ζ hζ C R P H U ι f buffer χ source hι hf 2 k s := by
    rw [show dloc k s = KPContSectorLineL2Isometry.toSector F ζ hζ
        (level F ζ hζ C R P H U) R P H
        (borelDelta F ζ hζ C R P H U ι f buffer χ source hι hf k s) from rfl]
    rw [toSector_ofReal_norm_sq]
    simp [squareIntegral, squaredDensity, baseMeasure, KPContSectorLineL2Isometry.normIntegral,
      borelDelta]

  private lemma key
      (r : KPContActualSectorCutoffGraphLimit.Cutoffs
        (U := level F ζ hζ C R P H U) (H := H))
      (hr : KPContActualSectorCutoffGraphLimit.Properties F ζ hζ
        (level F ζ hζ C R P H U) R P H μG hμG hR realization r)
      (k : ℕ) (s : ℂ) (hs : s ∈ V) :
      ∃ hw : u k s ∈ (Δ).domain, (Δ) ⟨u k s, hw⟩ = dloc k s := by
    obtain ⟨hw, hact⟩ := hr.closed_graph_consequence
      (gs F ζ hζ C R P H U ι hι f hf buffer χ source k s hs)
    refine ⟨sectionClass_gs F ζ hζ C R P H U ι hι f hf buffer χ source k s hs ▸ hw, ?_⟩
    calc (Δ) ⟨u k s, _⟩
        = (Δ) ⟨KPContActualSectorCutoffGraphLimit.sectionClass
              (gs F ζ hζ C R P H U ι hι f hf buffer χ source k s hs), hw⟩ := by
          congr 1
      _ = KPContActualSectorCutoffGraphLimit.laplacianClass
            (gs F ζ hζ C R P H U ι hι f hf buffer χ source k s hs) := hact
      _ = dloc k s :=
          laplacianClass_gs F ζ hζ C R P H U ι hι f hf buffer χ source k s hs

  private lemma three_uniform_tails
      (htail : KPContActualChamberThreeL2Tails.Properties F ζ hζ C R P H U
        ι f buffer χ source hι hf)
      (L : Set ℂ) (hL : IsCompact L) (hLsub : L ⊆ V) (k : ℕ) :
      KPContActualSectorCutoffGraphLimit.ThreeUniformTails
        (U := level F ζ hζ C R P H U) (H := H)
        (fun i : ULift ↥L =>
          gs F ζ hζ C R P H U ι hι f hf buffer χ source k i.1.1 (hLsub i.1.2)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro ε hε
      obtain ⟨A, hA'⟩ := htail.uniform_tails L hL hLsub k (ε / 2) (by positivity)
      obtain ⟨_hA, hAll⟩ := hA'
      refine ⟨Nat.ceil A, ?_⟩
      intro n hn i
      have hAn : A ≤ (n : ℝ) := le_trans (Nat.le_ceil A) (by exact_mod_cast hn)
      have hsq := hAll (n : ℝ) hAn (0 : Fin 3) i.1.1 i.1.2
      refine lt_of_le_of_lt ?_
        ((ENNReal.ofReal_lt_ofReal_iff (p := ε / 2) (q := ε) (by positivity : (0 : ℝ) < ε)).mpr (by linarith))
      exact hsq
    · intro ε hε
      obtain ⟨A, hA'⟩ := htail.uniform_tails L hL hLsub k (ε / 2) (by positivity)
      obtain ⟨_hA, hAll⟩ := hA'
      refine ⟨Nat.ceil A, ?_⟩
      intro n hn i
      have hAn : A ≤ (n : ℝ) := le_trans (Nat.le_ceil A) (by exact_mod_cast hn)
      have hsq := hAll (n : ℝ) hAn (1 : Fin 3) i.1.1 i.1.2
      refine lt_of_le_of_lt ?_
        ((ENNReal.ofReal_lt_ofReal_iff (p := ε / 2) (q := ε) (by positivity : (0 : ℝ) < ε)).mpr (by linarith))
      exact hsq
    · intro ε hε
      obtain ⟨A, hA'⟩ := htail.uniform_tails L hL hLsub k (ε / 2) (by positivity)
      obtain ⟨_hA, hAll⟩ := hA'
      refine ⟨Nat.ceil A, ?_⟩
      intro n hn i
      have hAn : A ≤ (n : ℝ) := le_trans (Nat.le_ceil A) (by exact_mod_cast hn)
      have hsq := hAll (n : ℝ) hAn (2 : Fin 3) i.1.1 i.1.2
      refine lt_of_le_of_lt ?_
        ((ENNReal.ofReal_lt_ofReal_iff (p := ε / 2) (q := ε) (by positivity : (0 : ℝ) < ε)).mpr (by linarith))
      exact hsq

  private lemma main_assembly
      (htail : KPContActualChamberThreeL2Tails.Properties F ζ hζ C R P H U
        ι f buffer χ source hι hf) :
      ∃ r : KPContActualSectorCutoffGraphLimit.Cutoffs
          (U := level F ζ hζ C R P H U) (H := H),
        KPContActualSectorCutoffGraphLimit.Properties F ζ hζ
          (level F ζ hζ C R P H U) R P H μG hμG hR realization r ∧
        Properties F ζ hζ C R P H U μG hμG hR realization ι hι f hf buffer χ source r := by
    obtain ⟨r, hr⟩ := kp_cont_actual_sector_cutoff_graph_limit F ζ hζ μG hμG
      (level F ζ hζ C R P H U) R hR P H realization
    refine ⟨r, hr, ?_⟩
    have hkey := key F ζ hζ C R P H U μG hμG hR realization ι hι f hf buffer χ source r hr
    have hmemfun : ∀ (k : ℕ) (s : ℂ), s ∈ V → u k s ∈ (Δ).domain :=
      fun k s hs => (hkey k s hs).choose
    have hactfun : ∀ (k : ℕ) (s : ℂ) (hs : s ∈ V),
        (Δ) ⟨u k s, hmemfun k s hs⟩ = dloc k s :=
      fun k s hs => (hkey k s hs).choose_spec
    have heqfun : ∀ (k : ℕ) (s : ℂ) (hs : s ∈ V),
        (Δ) ⟨u k s, hmemfun k s hs⟩ -
          KPContActualChamberCasimirJets.lambda F s • u k s =
        -h k s + ∑ j ∈ Finset.Icc 1 (min k 2),
          ((Nat.choose k j : ℂ) * KPContActualChamberCasimirJets.lambdaJet F j s) • u (k-j) s := by
      intro k s hs
      rw [hactfun k s hs, htail.differential_rhs_class k s hs]
      abel
    have hboundfun : ∀ (L : Set ℂ), IsCompact L → ∀ (hL : L ⊆ V) (k : ℕ),
        ∃ B : ℝ, 0 ≤ B ∧ ∀ (s : ℂ) (hs : s ∈ L),
          ‖u k s‖ ≤ B ∧ ‖u k s‖ + ‖(Δ) ⟨u k s, hmemfun k s (hL hs)⟩‖ ≤ B := by
      intro L hL hLsub k
      obtain ⟨B, hB0, hB⟩ := htail.uniform_bounds L hL hLsub k
      refine ⟨2 * Real.sqrt B + 1, by positivity, ?_⟩
      intro s hs
      have h0 := hB 0 s hs
      have h2 := hB 2 s hs
      rw [← UJet_ofReal_norm_sq F ζ hζ C R P H U ι hι f hf buffer χ source k s] at h0
      rw [← DeltaJet_ofReal_norm_sq F ζ hζ C R P H U ι hι f hf buffer χ source k s] at h2
      have hs0 : ‖u k s‖ ^ 2 ≤ B := (ENNReal.ofReal_le_ofReal_iff hB0).mp h0
      have hs2 : ‖dloc k s‖ ^ 2 ≤ B := (ENNReal.ofReal_le_ofReal_iff hB0).mp h2
      have hn0 : ‖u k s‖ ≤ Real.sqrt B := Real.le_sqrt_of_sq_le hs0
      have hn2 : ‖dloc k s‖ ≤ Real.sqrt B := Real.le_sqrt_of_sq_le hs2
      rw [hactfun k s (hLsub hs)]
      exact ⟨by linarith [Real.sqrt_nonneg B], by linarith [Real.sqrt_nonneg B]⟩
    have hgraphfun : ∀ (L : Set ℂ), IsCompact L → ∀ (hL : L ⊆ V) (k : ℕ),
        ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (s : ℂ) (hs : s ∈ L),
          dist (KPContActualSectorCutoffGraphLimit.graphPair μG hμG hR realization r n (w k s))
            (u k s, (Δ) ⟨u k s, hmemfun k s (hL hs)⟩) < ε := by
      intro L hL hLsub k ε hε
      have hfam := three_uniform_tails F ζ hζ C R P H U ι hι f hf buffer χ source htail L hL hLsub k
      obtain ⟨N, hN⟩ := hr.uniform_graph_limit (I := ULift ↥L)
        (fun i : ULift ↥L =>
          gs F ζ hζ C R P H U ι hι f hf buffer χ source k i.1.1 (hLsub i.1.2)) hfam ε hε
      refine ⟨N, ?_⟩
      intro n hn s hs
      have hconv := hN n hn (ULift.up ⟨s, hs⟩)
      dsimp only at hconv
      have hpair : (KPContActualSectorCutoffGraphLimit.sectionClass
          (gs F ζ hζ C R P H U ι hι f hf buffer χ source k s (hLsub hs)),
          KPContActualSectorCutoffGraphLimit.laplacianClass
          (gs F ζ hζ C R P H U ι hι f hf buffer χ source k s (hLsub hs))) =
          (u k s, (Δ) ⟨u k s, hmemfun k s (hLsub hs)⟩) := by
        rw [sectionClass_gs F ζ hζ C R P H U ι hι f hf buffer χ source k s (hLsub hs),
            laplacianClass_gs F ζ hζ C R P H U ι hι f hf buffer χ source k s (hLsub hs)]
        exact (congrArg (fun t => (u k s, t)) (hactfun k s (hLsub hs))).symm
      rw [hpair] at hconv
      simpa [gs] using hconv
    have hzerofun : ∀ (s : ℂ) (hs : s ∈ V),
        (Δ) ⟨u 0 s, hmemfun 0 s hs⟩ -
          KPContActualChamberCasimirJets.lambda F s • u 0 s = -h 0 s := by
      intro s hs
      simpa using heqfun 0 s hs
    have hzerorepfun : ∀ s ∈ V,
        ((u 0 s).val : Covered F ζ hζ C R P H U → ℂ) =ᵐ[measure F ζ hζ C R P H U]
          (fun x => KPContActualChamberNormalSeries.E F ζ hζ U ι f s
            (KPContActualChamberNormalSeries.coveredRepresentative F ζ hζ C R P H U x) -
            KPContActualCutoffSmoothDescent.scalar F ζ hζ C R P H U
              (source.descent.cutoff s) x) ∧
        ((h 0 s).val : Covered F ζ hζ C R P H U → ℂ) =ᵐ[measure F ζ hζ C R P H U]
          KPContActualCutoffSmoothDescent.scalar F ζ hζ C R P H U
            (source.descent.commutator s) := by
      intro s hs
      have hh := htail.actual_ae 0 s hs
      refine ⟨?_, ?_⟩
      · have hg : KPContActualChamberThreeL2Tails.g F ζ hζ C R P H U ι f buffer χ source 0 s =
            (fun x => KPContActualChamberNormalSeries.E F ζ hζ U ι f s
              (KPContActualChamberNormalSeries.coveredRepresentative F ζ hζ C R P H U x) -
              KPContActualCutoffSmoothDescent.scalar F ζ hζ C R P H U
                (source.descent.cutoff s) x) := by
          funext x
          simp [KPContActualChamberThreeL2Tails.g, iteratedDerivWithin_zero]
        rw [← hg]
        exact hh.1
      · have hh' : KPContActualChamberThreeL2Tails.h F ζ hζ C R P H U ι f buffer χ source 0 s =
            KPContActualCutoffSmoothDescent.scalar F ζ hζ C R P H U
              (source.descent.commutator s) := by
          funext x
          simp [KPContActualChamberThreeL2Tails.h, iteratedDerivWithin_zero]
        rw [← hh']
        exact hh.2.1
    exact ⟨hmemfun, hactfun, heqfun, hboundfun, hgraphfun, hzerofun, hzerorepfun⟩

end DedekindZetaZeroFree.KPContActualChamberDomainEquations

namespace DedekindZetaZeroFree

theorem kp_cont_actual_chamber_domain_equations
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
    (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ)) (hμG : μG.IsHaarMeasure)
    (hR : R.adelicHaar = μG)
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ
      (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H)
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
    (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
    (hι : Function.Injective ι) (f : ℂ → S)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    {T : ℝ} (buffer : KPContActualCollarBuffer.CollarBuffer F ζ hζ
      (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H T)
    (χ : KPContActualAllCuspSource.Cusps F ζ hζ C R P H U → KPCutoffSource.SmoothCuspCutoff T)
    (source : KPContActualAllCuspSource.Source F ζ hζ C R P H U ι buffer
      KPContinuation.spectralDomain f χ) :
    ∃ r : KPContActualSectorCutoffGraphLimit.Cutoffs
        (U := KPContActualAllCuspSource.level F ζ hζ C R P H U) (H := H),
      KPContActualSectorCutoffGraphLimit.Properties F ζ hζ
        (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H μG hμG hR realization r ∧
      KPContActualChamberDomainEquations.Properties F ζ hζ C R P H U μG hμG hR realization
        ι hι f hf buffer χ source r := by
  have htail := kp_cont_actual_chamber_three_l2_tails F ζ hζ C R P H U realization
    ι hι f hf buffer χ source
  exact KPContActualChamberDomainEquations.main_assembly F ζ hζ C R P H U μG hμG hR
    realization ι hι f hf buffer χ source htail

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.Residual.GradientSquareIntegrability
section






noncomputable section
open scoped Classical NumberField Topology
open MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.ResidualGradientMeasure
open KPContActualCotangentMeasurableFamilies KPContSectorCoveredQuotientVocabulary
open KPContSectorFixedPushforwardSupport KPContSectorQuotientRelationsComparison
set_option backward.isDefEq.respectTransparency true
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)

theorem squareIntegral_original (v : Family (U := U) (H := H)) :
    (∫⁻ x, ENNReal.ofReal (normSquare v x : ℝ) ∂(baseMeasure (R := R) (P := P) (U := U))) =
    (∫⁻ x, ENNReal.ofReal (normSquare v (q F ζ hζ U (piTilde F ζ hζ U x)) : ℝ) ∂(R.quotientHaar)) := by
  have hm := (measurable_normSquare v).coe_nnreal_real.ennreal_ofReal
  change (∫⁻ x, ENNReal.ofReal (normSquare v x : ℝ) ∂KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U) = _
  rw [← map_q_coveredMeasure F ζ hζ R P U]
  rw [lintegral_map hm (q_continuous F ζ hζ U).measurable]
  rw [coveredMeasure]
  exact lintegral_map (hm.comp (q_continuous F ζ hζ U).measurable)
    (piTilde_continuous F ζ hζ U).measurable

theorem squareFinite_of_original_integrable (v : Family (U := U) (H := H))
    (hv : Integrable (fun x => (normSquare v (q F ζ hζ U (piTilde F ζ hζ U x)) : ℝ)) R.quotientHaar) :
    squareFinite (R := R) (P := P) v := by
  unfold squareFinite
  rw [squareIntegral_original F ζ hζ U R P H]
  exact (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x => NNReal.coe_nonneg _)).mp hv.hasFiniteIntegral
end DedekindZetaZeroFree.FourierContinuation.ResidualGradientMeasure

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.Casimir.L2GraphDomain
section







noncomputable section
open scoped Classical NumberField Topology
open MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.ResidualAverageDomain
open KPContSectorSmoothFramesSupport KPContSectorLineL2Isometry KPContActualSectorCutoffGraphLimit
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1000000
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)

theorem graph_eigen_of_threeL2
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H)
    (Z : smoothSections F ζ hζ U R P H) (a : ℂ)
    (h3 : ThreeL2 Z) (he : localLaplacian Z = a • Z.val) :
    ∃ z : KPContSectorClosedLpSubspace.H F ζ hζ R U,
      KPContActualSmoothLineGluing.Represents F ζ hζ U R P H Z.val z ∧
      (z,a • z) ∈ (KPContActualSectorFriedrichsSynthesis.Δ_U F ζ hζ U R P H
        R.adelicHaar R.adelic_isHaar rfl realization).graph := by
  let W : GraphSection (U := U) (H := H) := ⟨Z,h3⟩
  obtain ⟨r,hr⟩ := kp_cont_actual_sector_cutoff_graph_limit.{0} F ζ hζ
    R.adelicHaar R.adelic_isHaar U R rfl P H realization
  obtain ⟨hd,hdv⟩ := hr.closed_graph_consequence W
  have hl : laplacianClass W = a • sectionClass W := by
    unfold laplacianClass sectionClass
    rw [← map_smul]
    congr 1
    apply Subtype.ext
    exact he
  refine ⟨sectionClass W, ?_, ?_⟩
  · let B : BorelL2Sections F ζ hζ U R P H :=
      ⟨Z.val, ⟨fun i => (Z.property i).continuous.measurable, h3.1⟩⟩
    refine ⟨representative_memLp F ζ hζ U R P H B, ?_⟩
    rfl
  · have hg := (KPContActualSectorFriedrichsSynthesis.Δ_U F ζ hζ U R P H
        R.adelicHaar R.adelic_isHaar rfl realization).mem_graph ⟨sectionClass W, hd⟩
    simpa only [hdv, hl] using hg
end DedekindZetaZeroFree.FourierContinuation.ResidualAverageDomain

end

end
