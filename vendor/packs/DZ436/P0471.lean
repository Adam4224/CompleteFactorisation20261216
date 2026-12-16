-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0468
public import DZ436.P0352
public import DZ436.P0386
public import DZ436.P0321
public import DZ436.P0336
public import DZ436.P0427

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Geometry.ArithmeticQuotients.DifferentialOperators.ScalarDifferentialDescent
section






noncomputable section
open scoped Classical NumberField
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContActualSectorTestDifferentialDescentCalculus

open KPContActualSectorSmoothTestModules KPContActualCotangentCountableShrinking
open KPContCotangentActualOverlap KPContCotangentActualGenuineTwistIsotropy
open KPContCotangentOverlapRationalBranches KPContActualCotangentMeasurableFamilies

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}

private theorem continuous_labeledA_self :
    Continuous (labeledA (placeEquiv F ζ hζ) : KPContCotangentActualOverlap.M F → KPCuspGenuineMonodromy.SymmetricSpace F) := by
  apply continuous_pi
  intro k
  exact (continuous_apply (placeEquiv F ζ hζ |>.symm k)).comp
    (CotangentLogCoframe.A (d F)).continuous

private theorem isOpen_omega (a : ActualChart (U := U) (H := H)) : IsOpen (omega a) :=
  a.domain_open.preimage continuous_labeledA_self

private theorem continuous_q (a : ActualChart (U := U) (H := H)) : Continuous (q a) := by
  have hp : Continuous (KPCuspSiegel.projection F
      (KPContSectorPhaseComponentCharts.Component F ζ hζ U R P H a.component)) :=
    continuous_quotient_mk'
  have hc : Continuous (KPFiniteCuspAtlas.componentMap F ζ hζ U
      ((H.atlas U).representative a.component)) := by
    have hh := (H.atlas U).components.continuous.comp (continuous_sigmaMk (i := a.component))
    simpa only [Function.comp_def, (H.atlas U).components_formula] using hh
  exact hc.comp (hp.comp continuous_labeledA_self)

 def scalarDifferentialZeroExtension (a : ActualChart (U := U) (H := H)) (f : omega a → ℂ) : KPContCotangentActualOverlap.M F → ℂ :=
  fun x => if hx : x ∈ omega a then f ⟨x, hx⟩ else 0

private theorem smooth_zext {a : ActualChart (U := U) (H := H)} {f : omega a → ℂ}
    (hf : SmoothOnLift a f) : ContDiffOn ℝ (⊤ : ℕ∞) (scalarDifferentialZeroExtension a f) (omega a) := by
  obtain ⟨g, hg, he⟩ := hf
  refine hg.congr (f₁ := scalarDifferentialZeroExtension a f) ?_
  intro x hx
  simpa [scalarDifferentialZeroExtension, hx] using (he ⟨x, hx⟩).symm

private theorem smooth_differential {a : ActualChart (U := U) (H := H)} {f : omega a → ℂ}
    (hf : SmoothOnLift a f) : SmoothOnLift a (fun x => CotangentLogCoframe.j (d F)
      (HyperbolicChart.differential (d F) (scalarDifferentialZeroExtension a f) x.val)) := by
  refine ⟨fun x => CotangentLogCoframe.j (d F)
    (HyperbolicChart.differential (d F) (scalarDifferentialZeroExtension a f) x), ?_, fun _ => rfl⟩
  rw [contDiffOn_piLp]
  rintro ⟨i, k⟩
  have hd := (smooth_zext hf).fderiv_of_isOpen (isOpen_omega a) (m := (⊤ : ℕ∞)) (by simp)
  have hcd (k : Fin 3) : ContDiffOn ℝ (⊤ : ℕ∞)
      (HyperbolicChart.coordinateDerivative (d F) i k (scalarDifferentialZeroExtension a f)) (omega a) :=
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

private theorem smooth_mul {a : ActualChart (U := U) (H := H)} {f g : omega a → ℂ}
    (hf : SmoothOnLift a f) (hg : SmoothOnLift a g) :
    SmoothOnLift a (fun x => f x * g x) := by
  obtain ⟨f', hf', he⟩ := hf
  obtain ⟨g', hg', he'⟩ := hg
  exact ⟨fun x => f' x * g' x, hf'.mul hg', fun x => by dsimp; rw [he x, he' x]⟩

private theorem smooth_ofReal {a : ActualChart (U := U) (H := H)} {f : omega a → ℝ}
    (hf : SmoothOnLift a f) : SmoothOnLift a (fun x => (f x : ℂ)) := by
  obtain ⟨g, hg, he⟩ := hf
  exact ⟨fun x => (g x : ℂ), Complex.ofRealCLM.contDiff.comp_contDiffOn hg,
    fun x => by dsimp; rw [he x]⟩

private theorem differential_zero_germ {d : ℕ} {f : HyperbolicChart.Space d → ℂ}
    {x : HyperbolicChart.Space d} (h : f =ᶠ[𝓝 x] 0) :
    HyperbolicChart.differential d f x = 0 := by
  funext i k
  fin_cases k <;> simp [HyperbolicChart.differential, HyperbolicChart.coordinateDerivative,
    h.fderiv_eq]

private theorem differential_support (f : ScalarFields F ζ hζ U R P H)
    (hv : IsMeasurableCotangentFamily (fun a x => CotangentLogCoframe.j (d F)
      (HyperbolicChart.differential (d F) (scalarDifferentialZeroExtension a (f a)) x.val))) :
    cotangentSupport ⟨_, hv⟩ ⊆ scalarSupport f := by
  apply closure_minimal _ isClosed_closure
  rintro x ⟨a, y, hq, hne⟩
  rw [← hq]
  let A : Set (KPContCotangentActualOverlap.M F) := {z | ∃ hz : z ∈ omega a, f a ⟨z, hz⟩ ≠ 0}
  have hy : y.val ∈ closure A := by
    by_contra hn
    have he : scalarDifferentialZeroExtension a (f a) =ᶠ[𝓝 y.val] 0 := by
      filter_upwards [(isClosed_closure.isOpen_compl.inter (isOpen_omega a)).mem_nhds
        ⟨hn, y.property⟩] with z hz
      have hzA : z ∉ A := fun h => hz.1 (subset_closure h)
      have hfz : f a ⟨z, hz.2⟩ = 0 := by
        by_contra hfz
        exact hzA ⟨hz.2, hfz⟩
      simp [scalarDifferentialZeroExtension, hz.2, hfz]
    apply hne
    change CotangentLogCoframe.j (d F)
      (HyperbolicChart.differential (d F) (scalarDifferentialZeroExtension a (f a)) y.val) = 0
    rw [differential_zero_germ he, map_zero]
  have himg := image_closure_subset_closure_image (s := A) (continuous_q a)
  apply closure_mono (t := {x | ∃ (b : ActualChart (U := U) (H := H)) (z : omega b),
    q b z.val = x ∧ f b z ≠ 0}) _ (himg (Set.mem_image_of_mem (q a) hy))
  rintro x ⟨z, ⟨hz, hne⟩, rfl⟩
  exact ⟨a, ⟨z, hz⟩, rfl, hne⟩

private theorem q_isotropy (a : ActualChart (U := U) (H := H)) (γ : Gamma a) (x : KPContCotangentActualOverlap.M F) :
    q a ((isotropyArrow a γ).psi x) = q a x := by
  apply congrArg (KPFiniteCuspAtlas.componentMap F ζ hζ U
    ((H.atlas U).representative a.component))
  have hA (y : KPCuspGenuineMonodromy.SymmetricSpace F) :
      labeledA (placeEquiv F ζ hζ) (labeledAInv (placeEquiv F ζ hζ) y) = y := by
    funext k
    simp [labeledA, labeledAInv]
  change KPCuspSiegel.projection F _
    (labeledA (placeEquiv F ζ hζ)
      (coordinateMap (isotropyChart a) (isotropyChart a) γ.val.1.val x)) = _
  simp only [coordinateMap, isotropyChart, ChartKind.representative, inv_one,
    one_mul, mul_one, hA]
  apply Quotient.sound
  exact ⟨γ.val.1.val, rfl⟩

private theorem q_branch {a b : ActualChart (U := U) (H := H)} (e : ActualBranch a b)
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
  simp only [coordinateMap, targetChart, isotropyChart, ChartKind.representative,
    inv_one, one_mul, mul_one, hA]
  apply Quotient.sound
  exact ⟨e.gamma, rfl⟩

private theorem scalar_cutoff (η : KPFiniteCuspAtlas.rawXU F ζ hζ U → ℝ)
    (hη : ∀ a : ActualChart (U := U) (H := H), SmoothOnLift a (fun x => η (q a x.val)))
    (f : S_U F ζ hζ U R P H) :
    (fun a x => (η (q a x.val) : ℂ) * f.val a x) ∈ scalarTests := by
  refine ⟨fun a => smooth_mul (smooth_ofReal (hη a)) (f.property.1 a), ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro a γ x hx
      dsimp
      rw [q_isotropy, f.property.2.1.1 a γ x hx]
      ring
    · intro a b e x hx
      dsimp
      rw [q_branch, f.property.2.1.2 a b e x hx]
      ring
  · apply f.property.2.2.of_isClosed_subset isClosed_closure
    apply closure_mono
    rintro x ⟨a, y, hq, hn⟩
    exact ⟨a, y, hq, (mul_ne_zero_iff.mp hn).2⟩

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

private theorem differential_frame_sum (f : KPContCotangentActualOverlap.M F → ℂ) (x : KPContCotangentActualOverlap.M F) (v : V F) :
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
      c • KPContCotangentRealOrthogonalComplexification.operatorComplexification _ (Q e x)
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
    change Q e x v = _
    change KPContCotangentActualGenuineTwistIsotropy.q e x hx v = _
    simp [v, CotangentLogCoframe.H]
  rw [← hh]
  have hdv := congrArg (fun A : KPContCotangentActualOverlap.M F →L[ℝ] ℂ => A (CotangentLogCoframe.H (d F) x v)) hd
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    differential_frame_sum] at hdv
  rw [hdv]
  change _ = c *
    (KPContCotangentRealOrthogonalComplexification.operatorComplexification _ (Q e x)
      (CotangentLogCoframe.j (d F) (HyperbolicChart.differential (d F) f x))) k
  rw [KPContCotangentRealOrthogonalComplexification.operatorComplexification_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  have hv : v l = Q e x (EuclideanSpace.basisFun _ ℝ l) k := by
    have hi := (KPContCotangentActualGenuineTwistIsotropy.q e x hx).inner_map_map
      v (EuclideanSpace.basisFun _ ℝ l)
    have hvq : KPContCotangentActualGenuineTwistIsotropy.q e x hx v =
        EuclideanSpace.basisFun _ ℝ k := by simp [v]
    rw [hvq] at hi
    change inner ℝ (EuclideanSpace.basisFun _ ℝ k)
      (Q e x (EuclideanSpace.basisFun _ ℝ l)) =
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
      T e x hx (CotangentLogCoframe.j (d F) (HyperbolicChart.differential (d F) f x)) := by
  have hp : e.phase =ᶠ[𝓝 x] fun _ => e.phase x := by
    have hopen := e.isOpen_domain.isOpenMap_subtype_val _
      ((unitary_phase e).1.isOpen_fiber (e.phase x))
    have hmem : x ∈ (Subtype.val : e.domain → KPContCotangentActualOverlap.M F) '' {y | e.phase y.val = e.phase x} :=
      ⟨⟨x, hx⟩, rfl, rfl⟩
    filter_upwards [hopen.mem_nhds hmem] with y hy
    rcases hy with ⟨z, hz, rfl⟩
    exact hz
  change _ = e.phase x •
    KPContCotangentRealOrthogonalComplexification.operatorComplexification _ (Q e x) _
  apply differential_arrow_const e (e.phase x) f g x hx hf hg
  filter_upwards [he, hp] with y hy hpy
  simpa [hpy] using hy

private theorem differentiable_zext {a : ActualChart (U := U) (H := H)}
    {f : omega a → ℂ} (hf : SmoothOnLift a f) (x : omega a) :
    DifferentiableAt ℝ (scalarDifferentialZeroExtension a f) x.val :=
  ((smooth_zext hf).differentiableOn (by simp) x.val x.property).differentiableAt
    ((isOpen_omega a).mem_nhds x.property)

private theorem differential_measurable (f : ScalarFields F ζ hζ U R P H)
    (hf : ∀ a, SmoothOnLift a (f a)) (hc : ScalarCompatible f) :
    IsMeasurableCotangentFamily (fun a x => CotangentLogCoframe.j (d F)
      (HyperbolicChart.differential (d F) (scalarDifferentialZeroExtension a (f a)) x.val)) := by
  refine ⟨fun a => measurable_smooth (smooth_differential (hf a)), ?_, ?_⟩
  · intro a γ x hx
    apply differential_arrow (isotropyArrow a γ) (scalarDifferentialZeroExtension a (f a)) (scalarDifferentialZeroExtension a (f a)) x
      (omega_subset_larger a hx) (differentiable_zext (hf a) ⟨x, hx⟩)
      (differentiable_zext (hf a) ⟨_, isotropy_mem a γ x hx⟩)
    filter_upwards [(isOpen_omega a).mem_nhds hx] with y hy
    simpa [scalarDifferentialZeroExtension, hy, isotropy_mem a γ y hy] using hc.1 a γ y hy
  · intro a b e x hx
    apply differential_arrow e.arrow (scalarDifferentialZeroExtension a (f a)) (scalarDifferentialZeroExtension b (f b)) x hx
      (differentiable_zext (hf a) ⟨x, e.source_shrinking hx⟩)
      (differentiable_zext (hf b) ⟨_, e.target_shrinking hx⟩)
    filter_upwards [e.arrow.isOpen_domain.mem_nhds hx] with y hy
    simpa [scalarDifferentialZeroExtension, e.source_shrinking hy, e.target_shrinking hy] using hc.2 a b e y hy

private theorem support_normSquare (v : Family (U := U) (H := H)) :
    tsupport (normSquare v) = cotangentSupport v := by
  have hzero (a : ActualChart (U := U) (H := H)) (x : omega a)
      (hx : q a x.val ∉ cotangentSupport v) : coefficient v a x = 0 := by
    by_contra hn
    exact hx (subset_closure ⟨a, x, rfl, hn⟩)
  let g : KPFiniteCuspAtlas.rawXU F ζ hζ U → NNReal :=
    fun x => if x ∈ cotangentSupport v then normSquare v x else 0
  have hg : Measurable g := (measurable_normSquare v).piecewise
    isClosed_closure.measurableSet measurable_const
  have he : g = normSquare v := (Classical.choose_spec (normSquare_descends v)).2 g
    ⟨hg, by
      intro a x
      by_cases hx : q a x.val ∈ cotangentSupport v
      · simp [g, hx, normSquare_chart]
      · simp [g, hx, hzero a x hx]⟩
  apply Set.Subset.antisymm
  · apply closure_minimal _ isClosed_closure
    intro x hx
    by_contra hn
    change x ∉ cotangentSupport v at hn
    exact hx (by rw [← he]; simp only [g, if_neg hn])
  · apply closure_mono
    rintro x ⟨a, y, hq, hn⟩
    rw [← hq, Function.mem_support, normSquare_chart]
    simpa using hn

private theorem compact_family_of_support (v : Family (U := U) (H := H))
    {K : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U)} (hK : IsCompact K)
    (hs : cotangentSupport v ⊆ K) : HasCompactSupport (normSquare v) := by
  rw [HasCompactSupport, support_normSquare]
  exact hK.of_isClosed_subset isClosed_closure hs

private theorem smooth_smul {a : ActualChart (U := U) (H := H)}
    {f : omega a → ℂ} {W : omega a → E F} (hf : SmoothOnLift a f) (hW : SmoothOnLift a W) :
    SmoothOnLift a (fun x => f x • W x) := by
  obtain ⟨g, hg, he⟩ := hf
  obtain ⟨V, hV, he'⟩ := hW
  exact ⟨fun x => g x • V x, hg.smul hV, fun x => by dsimp; rw [he x, he' x]⟩

private theorem cutoff_cotangent (η : KPFiniteCuspAtlas.rawXU F ζ hζ U → ℝ)
    (hη : ∀ a : ActualChart (U := U) (H := H), SmoothOnLift a (fun x => η (q a x.val)))
    (W : T_U F ζ hζ U R P H) :
    IsMeasurableCotangentFamily (fun a x => (η (q a x.val) : ℂ) • coefficient W.val a x) := by
  refine ⟨fun a => measurable_smooth (smooth_smul (smooth_ofReal (hη a)) (W.property.1 a)),
    ?_, ?_⟩
  · intro a γ x hx
    change (η (q a ((isotropyArrow a γ).psi x)) : ℂ) • W.val.val a ⟨_, _⟩ = _
    rw [q_isotropy, W.val.property.2.1 a γ x hx, map_smul]
    rfl
  · intro a b e x hx
    change (η (q b (e.arrow.psi x)) : ℂ) • W.val.val b ⟨_, _⟩ = _
    rw [q_branch, W.val.property.2.2 a b e x hx, map_smul]
    rfl

private theorem smul_support_left (f : ScalarFields F ζ hζ U R P H)
    (v : ChartFields F ζ hζ U R P H)
    (hv : IsMeasurableCotangentFamily (fun a x => f a x • v a x)) :
    cotangentSupport ⟨_, hv⟩ ⊆ scalarSupport f := by
  apply closure_mono
  rintro x ⟨a, y, hq, hn⟩
  exact ⟨a, y, hq, (smul_ne_zero_iff.mp hn).1⟩

private theorem smul_support_right (f : ScalarFields F ζ hζ U R P H)
    (v : Family (U := U) (H := H))
    (hv : IsMeasurableCotangentFamily (fun a x => f a x • coefficient v a x)) :
    cotangentSupport ⟨_, hv⟩ ⊆ cotangentSupport v := by
  apply closure_mono
  rintro x ⟨a, y, hq, hn⟩
  exact ⟨a, y, hq, (smul_ne_zero_iff.mp hn).2⟩

private theorem cutoff_gradient (η : KPFiniteCuspAtlas.rawXU F ζ hζ U → ℝ)
    (hη : ∀ a : ActualChart (U := U) (H := H), SmoothOnLift a (fun x => η (q a x.val)))
    (f : S_U F ζ hζ U R P H) :
    IsMeasurableCotangentFamily (fun a x => f.val a x • CotangentLogCoframe.j (d F)
      (HyperbolicChart.differential (d F) (scalarDifferentialZeroExtension a (fun y => (η (q a y.val) : ℂ))) x.val)) := by
  let u : ScalarFields F ζ hζ U R P H := fun a y => (η (q a y.val) : ℂ)
  have hu a : SmoothOnLift a (u a) := smooth_ofReal (hη a)
  refine ⟨fun a => measurable_smooth (smooth_smul (f.property.1 a)
    (smooth_differential (hu a))), ?_, ?_⟩
  · intro a γ x hx
    have hd := differential_arrow_const (isotropyArrow a γ) 1 (scalarDifferentialZeroExtension a (u a)) (scalarDifferentialZeroExtension a (u a))
      x (omega_subset_larger a hx) (differentiable_zext (hu a) ⟨x, hx⟩)
      (differentiable_zext (hu a) ⟨_, isotropy_mem a γ x hx⟩) (by
        filter_upwards [(isOpen_omega a).mem_nhds hx] with y hy
        simp [scalarDifferentialZeroExtension, u, hy, isotropy_mem a γ y hy, q_isotropy])
    change f.val a ⟨_, _⟩ • _ = _
    rw [hd, one_smul, f.property.2.1.1 a γ x hx]
    change _ = (isotropyArrow a γ).phase x •
      KPContCotangentRealOrthogonalComplexification.operatorComplexification _
        (Q (isotropyArrow a γ) x) (f.val a ⟨x, hx⟩ • _)
    rw [map_smul, smul_smul]
  · intro a b e x hx
    have hd := differential_arrow_const e.arrow 1 (scalarDifferentialZeroExtension a (u a)) (scalarDifferentialZeroExtension b (u b)) x hx
      (differentiable_zext (hu a) ⟨x, e.source_shrinking hx⟩)
      (differentiable_zext (hu b) ⟨_, e.target_shrinking hx⟩) (by
        filter_upwards [e.arrow.isOpen_domain.mem_nhds hx] with y hy
        simp [scalarDifferentialZeroExtension, u, e.source_shrinking hy, e.target_shrinking hy, q_branch])
    change f.val b ⟨_, _⟩ • _ = _
    rw [hd, one_smul, f.property.2.1.2 a b e x hx]
    change _ = e.arrow.phase x •
      KPContCotangentRealOrthogonalComplexification.operatorComplexification _
        (Q e.arrow x) (f.val a ⟨x, e.source_shrinking hx⟩ • _)
    rw [map_smul, smul_smul]

theorem scalar_differential_descent :
  let L : (a : ActualChart (U := U) (H := H)) → (omega a → ℂ) → KPContCotangentActualOverlap.M F → ℂ :=
    fun a f x => if hx : x ∈ omega a then f ⟨x, hx⟩ else 0
  let D : (a : ActualChart (U := U) (H := H)) → (omega a → ℂ) → omega a → E F :=
    fun a f x => CotangentLogCoframe.j (d F)
      (HyperbolicChart.differential (d F) (L a f) x.val)
  let lift : (KPFiniteCuspAtlas.rawXU F ζ hζ U → ℝ) →
      (a : ActualChart (U := U) (H := H)) → omega a → ℂ :=
    fun η a x => (η (q a x.val) : ℂ)
  (∀ f : S_U F ζ hζ U R P H,
    IsMeasurableCotangentFamily (fun a => D a (f.val a)) ∧
    ∀ hv : IsMeasurableCotangentFamily (fun a => D a (f.val a)),
      (⟨fun a => D a (f.val a), hv⟩ : Family (U := U) (H := H)) ∈ cotangentTests ∧
      cotangentSupport ⟨fun a => D a (f.val a), hv⟩ ⊆ scalarSupport f.val) ∧
  (∀ (η : KPFiniteCuspAtlas.rawXU F ζ hζ U → ℝ)
      (hη : ∀ a : ActualChart (U := U) (H := H),
        SmoothOnLift a (fun x => η (q a x.val))),
    (∀ f : S_U F ζ hζ U R P H,
      (fun a x => lift η a x * f.val a x) ∈ scalarTests) ∧
    (∀ W : T_U F ζ hζ U R P H,
      IsMeasurableCotangentFamily (fun a x => lift η a x • coefficient W.val a x) ∧
      ∀ hv : IsMeasurableCotangentFamily (fun a x => lift η a x • coefficient W.val a x),
        (⟨fun a x => lift η a x • coefficient W.val a x, hv⟩ :
          Family (U := U) (H := H)) ∈ cotangentTests) ∧
    (∀ f : S_U F ζ hζ U R P H,
      IsMeasurableCotangentFamily (fun a x => f.val a x • D a (lift η a) x) ∧
      ∀ hv : IsMeasurableCotangentFamily (fun a x => f.val a x • D a (lift η a) x),
        (⟨fun a x => f.val a x • D a (lift η a) x, hv⟩ :
          Family (U := U) (H := H)) ∈ cotangentTests)) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · intro f
    refine ⟨differential_measurable f.val f.property.1 f.property.2.1, ?_⟩
    intro hv
    have hs := differential_support f.val hv
    refine ⟨?_, hs⟩
    exact ⟨fun a => smooth_differential (f.property.1 a),
      compact_family_of_support ⟨_, hv⟩ f.property.2.2 hs⟩
  · intro η hη
    refine ⟨scalar_cutoff η hη, ?_, ?_⟩
    · intro W
      refine ⟨cutoff_cotangent η hη W, ?_⟩
      intro hv
      refine ⟨fun a => smooth_smul (smooth_ofReal (hη a)) (W.property.1 a), ?_⟩
      have hs := smul_support_right (fun a x => (η (q a x.val) : ℂ)) W.val hv
      have hK : IsCompact (cotangentSupport W.val) := by
        rw [← support_normSquare]
        exact W.property.2
      exact compact_family_of_support ⟨_, hv⟩ hK hs
    · intro f
      refine ⟨cutoff_gradient η hη f, ?_⟩
      intro hv
      refine ⟨fun a => smooth_smul (f.property.1 a)
        (smooth_differential (smooth_ofReal (hη a))), ?_⟩
      exact compact_family_of_support ⟨_, hv⟩ f.property.2.2
        (smul_support_left f.val _ hv)

end DedekindZetaZeroFree.KPContActualSectorTestDifferentialDescentCalculus

end

end

-- Begin source: DedekindZetaZeroFree.Geometry.ArithmeticQuotients.DifferentialOperators.ScalarLaplacianGraph
section







set_option maxHeartbeats 400000
noncomputable section
open scoped Classical NumberField
open MeasureTheory Filter
namespace DedekindZetaZeroFree.KPCuspCutoffGraphApproximation
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
  (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
  (U : CompactOpenLevel (KPFiniteCuspAtlas.FiniteCover F ζ hζ))

abbrev Fiber := KPCuspGenuineMonodromy.scalarFiber F ζ hζ U
abbrev Coordinates := HyperbolicChart.Space (KPCuspLogShape.dimension F)
abbrev Arch := KPFiniteCuspAtlas.SymmetricSpace F

def toArch (p : Coordinates F) : Arch F :=
  fun i => (⟨p (i,0), p (i,1)⟩, p (i,2))

def fromArch (x : Arch F) : Coordinates F :=
  WithLp.toLp 2 (fun ik => ![(x ik.1).1.re, (x ik.1).1.im, (x ik.1).2] ik.2)

abbrev Cotangent := PiLp 2 (fun _ : Fin (KPCuspLogShape.dimension F) × Fin 3 =>
  Fiber F ζ hζ U)

variable (a : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)

abbrev Sections := ∀ i : Fin a.componentCount,
  KPCuspGenuineMonodromy.sections F ζ hζ U (a.representative i) (a.line i).rho

def basePoint (i : Fin a.componentCount) (x : Arch F) : KPFiniteCuspAtlas.rawXU F ζ hζ U :=
  KPFiniteCuspAtlas.componentMap F ζ hζ U (a.representative i)
    (KPCuspSiegel.projection F _ x)

def IsCompactlySupported (s : Sections F ζ hζ hF U a) : Prop :=
  ∃ K : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U), IsCompact K ∧
    ∀ i x, basePoint F ζ hζ hF U a i x ∉ K → (s i).val x = 0

def IsSmooth (s : Sections F ζ hζ hF U a) : Prop :=
  ∀ i, ContDiff ℝ (⊤ : ℕ∞) (s i).val

def scalarTests : Submodule ℂ (Sections F ζ hζ hF U a) where
  carrier := {s | IsSmooth F ζ hζ hF U a s ∧ IsCompactlySupported F ζ hζ hF U a s}
  zero_mem' := by
    refine ⟨fun i => contDiff_const, ∅, isCompact_empty, ?_⟩
    intro i x hx
    rfl
  add_mem' := by
    rintro s t ⟨hs, K, hK, hsK⟩ ⟨ht, L, hL, htL⟩
    refine ⟨fun i => (hs i).add (ht i), K ∪ L, hK.union hL, ?_⟩
    intro i x hx
    simp only [Set.mem_union, not_or] at hx
    change (s i).val x + (t i).val x = 0
    rw [hsK i x hx.1, htL i x hx.2, add_zero]
  smul_mem' := by
    rintro c s ⟨hs, K, hK, hsK⟩
    refine ⟨fun i => (hs i).const_smul c, K, hK, ?_⟩
    intro i x hx
    change c • (s i).val x = 0
    rw [hsK i x hx, smul_zero]

def smoothSections : Submodule ℂ (Sections F ζ hζ hF U a) where
  carrier := {s | IsSmooth F ζ hζ hF U a s}
  zero_mem' := by exact fun i => contDiff_const
  add_mem' := by intro s t hs ht; exact fun i => (hs i).add (ht i)
  smul_mem' := by intro c s hs; exact fun i => (hs i).const_smul c

def highEnds (T : ℝ) : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U) :=
  ⋃ i : Fin a.componentCount, ⋃ c : Fin (a.cuspAtlas i).cuspCount,
    KPFiniteCuspAtlas.componentMap F ζ hζ U (a.representative i) ''
      KPFiniteCuspAtlas.endSet F
        (KPCuspGenuineMonodromy.Component F ζ hζ U (a.representative i))
        ((a.cuspAtlas i).representative c) T

def closedHighEnds (T : ℝ) : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U) :=
  ⋃ i : Fin a.componentCount, ⋃ c : Fin (a.cuspAtlas i).cuspCount,
    KPFiniteCuspAtlas.componentMap F ζ hζ U (a.representative i) ''
      (KPCuspSiegel.projection F
        (KPCuspGenuineMonodromy.Component F ζ hζ U (a.representative i)) ''
        (KPCuspSiegel.action F ((a.cuspAtlas i).representative c) ''
          {x | T ≤ KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F) x}))

def core : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U) :=
  Set.univ \ highEnds F ζ hζ hF U a a.threshold

def scalarLift (r : KPFiniteCuspAtlas.rawXU F ζ hζ U → ℝ) (i : Fin a.componentCount) :
    Coordinates F → ℂ :=
  fun p => (r (basePoint F ζ hζ hF U a i (toArch F p)) : ℂ)

def scalarGradientNorm (r : KPFiniteCuspAtlas.rawXU F ζ hζ U → ℝ)
    (i : Fin a.componentCount) (x : Arch F) : ℝ :=
  Real.sqrt (∑ j : Fin (KPCuspLogShape.dimension F), ∑ k : Fin 3,
    ‖HyperbolicChart.differential (KPCuspLogShape.dimension F)
      (scalarLift F ζ hζ hF U a r i) (fromArch F x) j k‖ ^ 2)

def scalarLaplacian (r : KPFiniteCuspAtlas.rawXU F ζ hζ U → ℝ)
    (i : Fin a.componentCount) (x : Arch F) : ℂ :=
  HyperbolicChart.laplacian (KPCuspLogShape.dimension F)
    (scalarLift F ζ hζ hF U a r i) (fromArch F x)

structure Cutoffs where
  rho : ℕ → KPFiniteCuspAtlas.rawXU F ζ hζ U → ℝ
  smooth : ∀ n i, ContDiff ℝ (⊤ : ℕ∞)
    (fun x : Arch F => rho n (basePoint F ζ hζ hF U a i x))
  compact_support : ∀ n, HasCompactSupport (rho n)
  nonnegative : ∀ n x, 0 ≤ rho n x
  le_one : ∀ n x, rho n x ≤ 1

  height_bound : ℕ
  above_atlas_threshold : a.threshold < (height_bound : ℝ)
  on_core : ∀ n, height_bound ≤ n → ∀ x ∈ core F ζ hζ hF U a, rho n x = 1
  on_sublevel : ∀ n, height_bound ≤ n →
    ∀ x ∉ highEnds F ζ hζ hF U a n, rho n x = 1
  above_next : ∀ n, height_bound ≤ n →
    ∀ x ∈ closedHighEnds F ζ hζ hF U a (n+1), rho n x = 0
  bound : ℝ
  bound_nonnegative : 0 ≤ bound
  derivative_bound : ∀ n i x,
    scalarGradientNorm F ζ hζ hF U a (rho n) i x +
      ‖scalarLaplacian F ζ hζ hF U a (rho n) i x‖ ≤ bound

end DedekindZetaZeroFree.KPCuspCutoffGraphApproximation

end

end

-- Begin source: DedekindZetaZeroFree.Geometry.SymmetricSpaces.LogCoordinates.FirstOrderGreenIdentity
section






noncomputable section
open scoped Classical NumberField ContDiff
open MeasureTheory Filter Topology
open _root_.DedekindZetaZeroFree.HyperbolicChart renaming first_order_green → DedekindZetaZeroFree.HyperbolicChart.first_order_green
namespace DedekindZetaZeroFree.KPContinuation.RawFundamentalDomain.Green
open KPCuspCutoffGraphApproximation
variable (F : Type) [Field F] [NumberField F]

 lemma from_to (q : Coordinates F) : fromArch F (toArch F q) = q := by
  ext ⟨i,k⟩
  fin_cases k <;> rfl

 lemma to_from (x : Arch F) : toArch F (fromArch F x) = x := by
  ext i : 1
  apply Prod.ext
  · apply Complex.ext <;> rfl
  · rfl

 def coordEquiv : Coordinates F ≃L[ℝ] Arch F :=
  (show Coordinates F ≃ₗ[ℝ] Arch F from
    { toFun := toArch F
      invFun := fromArch F
      left_inv := from_to F
      right_inv := to_from F
      map_add' := by intros; ext i : 1; apply Prod.ext; apply Complex.ext <;> rfl; rfl
      map_smul' := by
        intros
        ext i : 1
        apply Prod.ext
        · apply Complex.ext <;> simp [toArch, PiLp.smul_apply]
        · rfl
    }).toContinuousLinearEquiv

private lemma phi_preserving :
    MeasurePreserving (fun p : Fin 3 → ℝ =>
      (Complex.measurableEquivPi.symm (fun j : Fin 2 => p (Fin.castSucc j)), p 2))
      (volume : Measure (Fin 3 → ℝ)) (volume : Measure (ℂ × ℝ)) := by
  have hp := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) (Fin.last 2)
  have hs := Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
    (ν := (volume : Measure (Fin 2 → ℝ)))
  have hc := (Complex.volume_preserving_equiv_pi).symm
  have hid : MeasurePreserving (id : ℝ → ℝ) (volume : Measure ℝ) (volume : Measure ℝ) :=
    MeasurePreserving.id _
  have hcomp := (hc.prod hid).comp (hs.comp hp)
  convert hcomp using 1
  funext p
  simp only [Function.comp_def, MeasurableEquiv.piFinSuccAbove_apply, Prod.map_apply,
    Prod.swap_prod_mk, Prod.fst_swap, Prod.snd_swap, id_eq, Fin.removeNth_apply,
    Fin.succAbove_last, Fin.castSucc_zero, Fin.castSucc_one, Fin.last]
  congr 1 <;> rfl

private lemma curry_preserving (d : ℕ) :
    MeasurePreserving (MeasurableEquiv.curry (Fin d) (Fin 3) ℝ)
      (volume : Measure (Fin d × Fin 3 → ℝ)) (volume : Measure (Fin d → Fin 3 → ℝ)) := by
  have key : (volume : Measure (Fin d × Fin 3 → ℝ)) =
      Measure.map (MeasurableEquiv.curry (Fin d) (Fin 3) ℝ).symm
        (volume : Measure (Fin d → Fin 3 → ℝ)) := by
    rw [show (volume : Measure (Fin d × Fin 3 → ℝ)) =
        Measure.pi (fun _ : Fin d × Fin 3 => (volume : Measure ℝ)) from rfl,
      show (volume : Measure (Fin d → Fin 3 → ℝ)) =
        Measure.pi (fun _ : Fin d => Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ))) from rfl]
    refine Measure.pi_eq (fun s hs => ?_)
    rw [Measure.map_apply (MeasurableEquiv.curry _ _ _).symm.measurable
      (MeasurableSet.pi (Set.to_countable _) fun i _ => hs i)]
    have hpre : (MeasurableEquiv.curry (Fin d) (Fin 3) ℝ).symm ⁻¹' (Set.pi Set.univ s) =
        Set.pi Set.univ (fun i : Fin d => Set.pi Set.univ (fun j : Fin 3 => s (i,j))) := by
      ext g
      simp [MeasurableEquiv.coe_curry_symm, Function.uncurry_apply_pair, Set.mem_univ_pi]
    rw [hpre]
    simp only [Measure.pi_pi]
    rw [Fintype.prod_prod_type]
  refine ⟨(MeasurableEquiv.curry _ _ _).measurable, ?_⟩
  rw [key, MeasurableEquiv.map_map_symm]

private lemma coord_volume_preserving :
    MeasurePreserving (toArch F) (volume : Measure (Coordinates F)) (volume : Measure (Arch F)) := by
  have h1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    (Fin (KPCuspLogShape.dimension F) × Fin 3)
  have h2 := curry_preserving (KPCuspLogShape.dimension F)
  have h3 := volume_preserving_pi (fun _ : Fin (KPCuspLogShape.dimension F) => phi_preserving)
  convert h3.comp (h2.comp h1) using 1
  funext p i
  simp [toArch, Function.comp_def, Complex.measurableEquivPi, mul_comm]
  apply Complex.ext <;> simp

private lemma coord_density (p : Coordinates F) :
    KPArch.volumeDensity _ (toArch F p) = HyperbolicChart.density _ p := by
  have he (u : ℝ) : (Real.exp u)⁻¹ ^ 2 = Real.exp (-2 * u) := by
    rw [← Real.exp_neg, ← Real.exp_nat_mul]; congr 1; ring
  simp only [KPArch.volumeDensity, KPArch.height, HyperbolicChart.density, toArch, he]
  rw [← Real.exp_sum]
  congr 1
  rw [Finset.mul_sum]

private lemma coord_measure_preserving :
    MeasurePreserving (toArch F) (HyperbolicChart.measure _) (KPArch.hyperbolicVolume _) := by
  have hf := coord_volume_preserving F
  refine ⟨hf.measurable, ?_⟩
  have hρ : Measurable (fun z : Arch F => ENNReal.ofReal (KPArch.volumeDensity _ z)) := by
    unfold KPArch.volumeDensity KPArch.height; fun_prop
  have hmap : Measure.map (toArch F)
      ((volume : Measure (Coordinates F)).withDensity
        ((fun z : Arch F => ENNReal.ofReal (KPArch.volumeDensity _ z)) ∘ toArch F)) =
      (volume : Measure (Arch F)).withDensity
        (fun z => ENNReal.ofReal (KPArch.volumeDensity _ z)) := by
    ext s hs
    rw [Measure.map_apply hf.measurable hs, withDensity_apply _ (hf.measurable hs),
      withDensity_apply _ hs]
    rw [← hf.map_eq]
    rw [← lintegral_indicator (hf.measurable hs), ← lintegral_indicator hs,
      lintegral_map (hρ.indicator hs) hf.measurable]
    congr 1
  simpa only [Function.comp_def, coord_density, HyperbolicChart.measure,
    KPArch.hyperbolicVolume] using hmap

private lemma cd_congr {d : ℕ} {W Z : HyperbolicChart.Space d → HyperbolicChart.Cotangent d}
    {q : HyperbolicChart.Space d} (h : W =ᶠ[𝓝 q] Z) :
    HyperbolicChart.codifferential d W q = HyperbolicChart.codifferential d Z q := by
  have hval := h.eq_of_nhds
  unfold HyperbolicChart.codifferential HyperbolicChart.coordinateDerivative
  congr 1
  funext i
  have hder (k : Fin 3) :
      fderiv ℝ (fun p => W p i k) q = fderiv ℝ (fun p => Z p i k) q :=
    (h.fun_comp (fun a => a i k)).fderiv_eq
  rw [hval, hder 0, hder 1, hder 2]

private lemma cd_off {d : ℕ} (W : HyperbolicChart.Space d → HyperbolicChart.Cotangent d)
    {q : HyperbolicChart.Space d} (hq : q ∉ tsupport W) :
    HyperbolicChart.codifferential d W q = 0 := by
  have h : W =ᶠ[𝓝 q] 0 := notMem_tsupport_iff_eventuallyEq.mp hq
  rw [cd_congr h]
  simp [HyperbolicChart.codifferential, HyperbolicChart.coordinateDerivative]

private lemma localized_green {d : ℕ} (f : HyperbolicChart.Space d → ℂ)
    (W : HyperbolicChart.Space d → HyperbolicChart.Cotangent d)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hW : ContDiff ℝ (⊤ : ℕ∞) W)
    (hc : HasCompactSupport W) :
    (∫ q, HyperbolicChart.pairing d (HyperbolicChart.differential d f q) (W q)
      ∂HyperbolicChart.measure d) =
    ∫ q, star (f q) * HyperbolicChart.codifferential d W q ∂HyperbolicChart.measure d := by
  obtain ⟨r, hr⟩ := hc.isBounded.subset_ball (0 : HyperbolicChart.Space d)
  let b : ContDiffBump (0 : HyperbolicChart.Space d) :=
    { rIn := max r 1
      rOut := max r 1 + 1
      rIn_pos := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      rIn_lt_rOut := lt_add_one _ }
  let g : HyperbolicChart.Space d → ℂ := fun q => (b q : ℂ) * f q
  have hb (q) (hq : q ∈ tsupport W) : b =ᶠ[𝓝 q] 1 := by
    apply b.eventuallyEq_one_of_mem_ball
    exact Metric.ball_subset_ball (le_max_left _ _) (hr hq)
  have hg (q) (hq : q ∈ tsupport W) : g =ᶠ[𝓝 q] f := by
    filter_upwards [hb q hq] with p hp
    simp [g, hp]
  have hleft (q) : HyperbolicChart.pairing d (HyperbolicChart.differential d g q) (W q) =
      HyperbolicChart.pairing d (HyperbolicChart.differential d f q) (W q) := by
    by_cases hq : q ∈ tsupport W
    · have hd := (hg q hq).fderiv_eq (𝕜 := ℝ)
      unfold HyperbolicChart.differential HyperbolicChart.coordinateDerivative
      rw [hd]
    · rw [image_eq_zero_of_notMem_tsupport hq]
      simp [HyperbolicChart.pairing]
  have hright (q) : star (g q) * HyperbolicChart.codifferential d W q =
      star (f q) * HyperbolicChart.codifferential d W q := by
    by_cases hq : q ∈ tsupport W
    · rw [(hg q hq).eq_of_nhds]
    · rw [cd_off W hq]; simp
  have hgc : HasCompactSupport g :=
    (b.hasCompactSupport.comp_left (g := Complex.ofReal) (by simp)).mul_right
  have hgs : ContDiff ℝ (⊤ : ℕ∞) g :=
    (Complex.ofRealCLM.contDiff.comp b.contDiff).mul hf
  have he := (DedekindZetaZeroFree.HyperbolicChart.first_order_green d g W hgs hgc hW hc).2.2
  simpa only [hleft, hright] using he

theorem standard_log_chart_first_order_green
    (S : Set (Arch F)) (hS : IsOpen S)
    (s : Arch F → ℂ)
    (V : Arch F → HyperbolicChart.Cotangent (KPCuspLogShape.dimension F))
    (hs : ContDiff ℝ (⊤ : ℕ∞) s)
    (hV : ContDiff ℝ (⊤ : ℕ∞) V)
    (hext : ContDiff ℝ (⊤ : ℕ∞) (S.indicator V))
    (hcompact : HasCompactSupport (S.indicator V))
    (hsupport : tsupport (S.indicator V) ⊆ S) :
    (∫ x in S, HyperbolicChart.pairing (KPCuspLogShape.dimension F)
      (HyperbolicChart.differential _ (s ∘ toArch F) (fromArch F x)) (V x)
      ∂KPArch.hyperbolicVolume (KPCuspLogShape.dimension F)) =
    ∫ x in S, star (s x) * HyperbolicChart.codifferential _
      (V ∘ toArch F) (fromArch F x)
      ∂KPArch.hyperbolicVolume (KPCuspLogShape.dimension F) := by
  let T := toArch F ⁻¹' S
  let W := S.indicator V ∘ toArch F
  have hT : IsOpen T := hS.preimage (coordEquiv F).continuous
  have hWs : tsupport W ⊆ T := by
    change tsupport (S.indicator V ∘ (coordEquiv F).toHomeomorph) ⊆ T
    rw [tsupport_comp_eq_preimage]
    exact Set.preimage_mono hsupport
  have hWc : HasCompactSupport W :=
    hcompact.comp_homeomorph (coordEquiv F).toHomeomorph
  have hW : ContDiff ℝ (⊤ : ℕ∞) W := hext.comp (coordEquiv F).contDiff
  have hf : ContDiff ℝ (⊤ : ℕ∞) (s ∘ toArch F) := hs.comp (coordEquiv F).contDiff
  have hloc (q) (hq : q ∈ T) : (V ∘ toArch F) =ᶠ[𝓝 q] W := by
    filter_upwards [hT.mem_nhds hq] with p hp
    exact (Set.indicator_of_mem (show toArch F p ∈ S from hp) V).symm
  let L : Arch F → ℂ := fun x => HyperbolicChart.pairing _
    (HyperbolicChart.differential _ (s ∘ toArch F) (fromArch F x)) (S.indicator V x)
  let R : Arch F → ℂ := fun x => star (s x) * HyperbolicChart.codifferential _ W (fromArch F x)
  have hLeq : (∫ x in S, HyperbolicChart.pairing _
      (HyperbolicChart.differential _ (s ∘ toArch F) (fromArch F x)) (V x)
      ∂KPArch.hyperbolicVolume _) = ∫ x, L x ∂KPArch.hyperbolicVolume _ := by
    calc
      _ = ∫ x in S, L x ∂KPArch.hyperbolicVolume _ := by
        apply setIntegral_congr_fun hS.measurableSet
        intro x hx
        simp only [L, Set.indicator_of_mem hx]
      _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero (by
        intro x hx
        simp [L, Set.indicator_of_notMem hx, HyperbolicChart.pairing])
  have hReq : (∫ x in S, star (s x) * HyperbolicChart.codifferential _
      (V ∘ toArch F) (fromArch F x) ∂KPArch.hyperbolicVolume _) =
      ∫ x, R x ∂KPArch.hyperbolicVolume _ := by
    calc
      _ = ∫ x in S, R x ∂KPArch.hyperbolicVolume _ := by
        apply setIntegral_congr_fun hS.measurableSet
        intro x hx
        have ht : fromArch F x ∈ T := by simpa [T, to_from] using hx
        exact congrArg (fun z => star (s x) * z) (cd_congr (hloc _ ht))
      _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero (by
        intro x hx
        have ht : fromArch F x ∉ tsupport W := by
          intro hm
          have := hWs hm
          exact hx (by simpa [T, to_from] using this)
        simp only [R, cd_off W ht, mul_zero])
  rw [hLeq, hReq]
  have hmp := coord_measure_preserving F
  have hemb : MeasurableEmbedding (toArch F) := (coordEquiv F).toHomeomorph.measurableEmbedding
  rw [← hmp.integral_comp hemb L, ← hmp.integral_comp hemb R]
  simpa only [L, R, W, from_to, Function.comp_apply] using
    localized_green (s ∘ toArch F) W hf hW hWc

end DedekindZetaZeroFree.KPContinuation.RawFundamentalDomain.Green

end

end

-- Begin source: DedekindZetaZeroFree.Geometry.ArithmeticQuotients.Cusps.HeightExhaustion
section






noncomputable section
open scoped Classical NumberField
open Filter
namespace DedekindZetaZeroFree.KPCuspCutoffGraphApproximation.ExhaustionGeometry
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
  (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
  (U : CompactOpenLevel (KPFiniteCuspAtlas.FiniteCover F ζ hζ))
  (a : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)

 theorem component_injective (i : Fin a.componentCount) :
    Function.Injective (KPFiniteCuspAtlas.componentMap F ζ hζ U (a.representative i)) := by
  intro x y h
  have he : a.components ⟨i,x⟩ = a.components ⟨i,y⟩ := by
    simpa only [a.components_formula] using h
  have hh := a.components.injective he
  cases hh
  rfl

 theorem end_height_bound (i : Fin a.componentCount) (c : Fin (a.cuspAtlas i).cuspCount)
    (z : KPFiniteCuspAtlas.rawXU F ζ hζ U) :
    ∃ B : ℝ, ∀ T : ℝ, B ≤ T → z ∉
      KPFiniteCuspAtlas.componentMap F ζ hζ U (a.representative i) ''
        KPFiniteCuspAtlas.endSet F
          (KPCuspGenuineMonodromy.Component F ζ hζ U (a.representative i))
          ((a.cuspAtlas i).representative c) T := by
  let A := a.cuspAtlas i
  let G := A.geometry c
  let Γ := KPCuspGenuineMonodromy.Component F ζ hζ U (a.representative i)
  let σ := A.representative c
  let q := A.cusp c
  let S := KPCuspArithmetic.conjugatedStabilizer F Γ q σ
  let f := KPFiniteCuspAtlas.componentMap F ζ hζ U (a.representative i)
  by_cases hz : z ∈ f '' KPFiniteCuspAtlas.endSet F Γ σ A.threshold
  · obtain ⟨y, hy, rfl⟩ := hz
    rw [← A.end_range c] at hy
    obtain ⟨v, rfl⟩ := hy
    let t := ((G.highPresentation A.threshold).symm v).2
    refine ⟨max A.threshold t.val, ?_⟩
    intro T hT hmem
    obtain ⟨y, ⟨x, ⟨w, hw, rfl⟩, rfl⟩, he⟩ := hmem
    let p := (KPCuspCharts.toArchHomeomorph F G.positive_dimension).symm w
    have hp : KPCuspCharts.toArch F p = w :=
      (KPCuspCharts.toArchHomeomorph F G.positive_dimension).apply_symm_apply w
    have hpt : T < p.2 := by
      rw [← KPCuspCharts.toArch_meanHeight F G.positive_dimension p, hp]
      exact hw
    have hpa : A.threshold < p.2 := lt_of_le_of_lt ((le_max_left _ _).trans hT) hpt
    let v' : KPCuspCharts.HighQuotient F S A.threshold := Quotient.mk _ ⟨p,hpa⟩
    have hv : v' = v := (A.end_embedding c).injective
      (component_injective F ζ hζ hF U a i (by
        change f (KPCuspSiegel.projection F Γ (KPCuspSiegel.action F σ (KPCuspCharts.toArch F p))) = f _
        rw [hp]
        exact he))
    have ht : ((G.highPresentation A.threshold).symm v').2 = ⟨p.2,hpa⟩ := by
      have hh := G.highPresentation_formula A.threshold p.1 (⟨p.2,hpa⟩ : Set.Ioi A.threshold)
      have hh' : G.highPresentation A.threshold (Quotient.mk _ p.1, ⟨p.2,hpa⟩) = v' := hh
      rw [← hh', Homeomorph.symm_apply_apply]
    have ht' : t.val = p.2 := by
      dsimp [t]
      rw [← hv, ht]
    have := (le_max_right A.threshold t.val).trans hT
    rw [ht'] at this
    exact (not_lt_of_ge this) hpt
  · refine ⟨A.threshold, ?_⟩
    intro T hT hmem
    apply hz
    obtain ⟨y, ⟨x, ⟨w, hw, rfl⟩, rfl⟩, he⟩ := hmem
    refine ⟨_, ⟨_, ⟨w, ?_, rfl⟩, rfl⟩, he⟩
    exact lt_of_le_of_lt hT hw

 theorem eventually_not_highEnds (z : KPFiniteCuspAtlas.rawXU F ζ hζ U) :
    ∀ᶠ n : ℕ in atTop, z ∉ highEnds F ζ hζ hF U a n := by
  have hh : ∀ i : Fin a.componentCount, ∀ c : Fin (a.cuspAtlas i).cuspCount,
      ∀ᶠ n : ℕ in atTop, z ∉ KPFiniteCuspAtlas.componentMap F ζ hζ U (a.representative i) ''
        KPFiniteCuspAtlas.endSet F
          (KPCuspGenuineMonodromy.Component F ζ hζ U (a.representative i))
          ((a.cuspAtlas i).representative c) n := by
    intro i c
    obtain ⟨B,hB⟩ := end_height_bound F ζ hζ hF U a i c z
    exact (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop B)).mono fun n hn => hB n hn
  have hh' := Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (hh i))
  filter_upwards [hh'] with n hn
  simpa only [highEnds, Set.mem_iUnion, not_exists] using hn
end DedekindZetaZeroFree.KPCuspCutoffGraphApproximation.ExhaustionGeometry

end

end

-- Begin source: DedekindZetaZeroFree.Geometry.ArithmeticQuotients.LineBundles.CotangentPullbackIsometry
section







open scoped BigOperators
noncomputable section
namespace DedekindZetaZeroFree.KPCuspCutoffGraphApproximation

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
  (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
  (U : CompactOpenLevel (KPFiniteCuspAtlas.FiniteCover F ζ hζ))

def coframeEvaluation (W : Cotangent F ζ hζ U) (x v : Arch F) : ℂ :=
  ∑ i, ((W (i,0) : ℂ) * (v i).2 + (Real.exp (-(x i).2) : ℂ) *
    ((W (i,1) : ℂ) * (v i).1.re + (W (i,2) : ℂ) * (v i).1.im))

end DedekindZetaZeroFree.KPCuspCutoffGraphApproximation

end

end

-- Begin source: DedekindZetaZeroFree.Geometry.ArithmeticQuotients.Cusps.CutoffGraphConvergence
section






noncomputable section
open scoped Classical NumberField ContDiff
open MeasureTheory Filter
namespace DedekindZetaZeroFree.KPCuspCutoffGraphApproximation

theorem coordinateDerivative_mul (d : ℕ) (i : Fin d) (k : Fin 3)
    (f g : HyperbolicChart.Space d → ℂ)
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (p : HyperbolicChart.Space d) :
    HyperbolicChart.coordinateDerivative d i k (fun q => f q * g q) p =
      f p * HyperbolicChart.coordinateDerivative d i k g p +
        g p * HyperbolicChart.coordinateDerivative d i k f p := by
  simpa [HyperbolicChart.coordinateDerivative, Pi.mul_def] using congrArg
    (fun A : HyperbolicChart.Space d →L[ℝ] ℂ => A (HyperbolicChart.coordinateVector d i k))
    ((hf p).hasFDerivAt.mul (hg p).hasFDerivAt).fderiv

theorem coordinateDerivative_add (d : ℕ) (i : Fin d) (k : Fin 3)
    (f g : HyperbolicChart.Space d → ℂ)
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    HyperbolicChart.coordinateDerivative d i k (fun q => f q + g q) =
      fun q => HyperbolicChart.coordinateDerivative d i k f q +
        HyperbolicChart.coordinateDerivative d i k g q := by
  funext p
  simp only [HyperbolicChart.coordinateDerivative]
  change (fderiv ℝ (f + g) p) (HyperbolicChart.coordinateVector d i k) =
    (fderiv ℝ f p) (HyperbolicChart.coordinateVector d i k) +
      (fderiv ℝ g p) (HyperbolicChart.coordinateVector d i k)
  rw [((hf p).hasFDerivAt.add (hg p).hasFDerivAt).fderiv]
  rfl

theorem differentiable_coordinateDerivative (d : ℕ) (i : Fin d) (k : Fin 3)
    (f : HyperbolicChart.Space d → ℂ) (hf : ContDiff ℝ ∞ f) :
    Differentiable ℝ (HyperbolicChart.coordinateDerivative d i k f) := by
  have : ContDiff ℝ ∞ (HyperbolicChart.coordinateDerivative d i k f) :=
    (hf.fderiv_right (by simp)).clm_apply contDiff_const
  exact this.differentiable (by simp)

theorem coordinateDerivative_mul2 (d : ℕ) (i : Fin d) (k : Fin 3)
    (f g : HyperbolicChart.Space d → ℂ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (p : HyperbolicChart.Space d) :
    HyperbolicChart.coordinateDerivative d i k
        (HyperbolicChart.coordinateDerivative d i k (fun q => f q * g q)) p =
      f p * HyperbolicChart.coordinateDerivative d i k
          (HyperbolicChart.coordinateDerivative d i k g) p +
      g p * HyperbolicChart.coordinateDerivative d i k
          (HyperbolicChart.coordinateDerivative d i k f) p +
      2 * HyperbolicChart.coordinateDerivative d i k f p *
        HyperbolicChart.coordinateDerivative d i k g p := by
  have hfm : Differentiable ℝ f := hf.differentiable (by simp)
  have hgm : Differentiable ℝ g := hg.differentiable (by simp)
  have hdf : Differentiable ℝ (HyperbolicChart.coordinateDerivative d i k f) :=
    differentiable_coordinateDerivative d i k f hf
  have hdg : Differentiable ℝ (HyperbolicChart.coordinateDerivative d i k g) :=
    differentiable_coordinateDerivative d i k g hg
  rw [show HyperbolicChart.coordinateDerivative d i k
        (HyperbolicChart.coordinateDerivative d i k (fun q => f q * g q)) p
      = HyperbolicChart.coordinateDerivative d i k
          (fun q => f q * HyperbolicChart.coordinateDerivative d i k g q +
            g q * HyperbolicChart.coordinateDerivative d i k f q) p from by
    congr 1
    funext q
    exact coordinateDerivative_mul d i k f g hfm hgm q]
  rw [coordinateDerivative_add d i k
      (fun q => f q * HyperbolicChart.coordinateDerivative d i k g q)
      (fun q => g q * HyperbolicChart.coordinateDerivative d i k f q)
      (hfm.mul hdg) (hgm.mul hdf)]
  simp only [Pi.add_apply]
  rw [coordinateDerivative_mul d i k f (HyperbolicChart.coordinateDerivative d i k g) hfm hdg p,
    coordinateDerivative_mul d i k g (HyperbolicChart.coordinateDerivative d i k f) hgm hdf p]
  ring

def rawPairing (d : ℕ) (U W : HyperbolicChart.Cotangent d) : ℂ :=
  ∑ i, ∑ k, U i k * W i k

theorem laplacian_mul (d : ℕ) (f g : HyperbolicChart.Space d → ℂ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (p : HyperbolicChart.Space d) :
    HyperbolicChart.laplacian d (fun q => f q * g q) p =
      f p * HyperbolicChart.laplacian d g p + g p * HyperbolicChart.laplacian d f p -
      2 * rawPairing d (HyperbolicChart.differential d f p)
        (HyperbolicChart.differential d g p) := by
  have hfm : Differentiable ℝ f := hf.differentiable (by simp)
  have hgm : Differentiable ℝ g := hg.differentiable (by simp)
  simp only [HyperbolicChart.laplacian, HyperbolicChart.differential, rawPairing,
    Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Matrix.empty_eq, Fin.zero_eta]
  rw [Finset.mul_sum, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  rw [Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coordinateDerivative_mul2 d i 2 f g hf hg p,
      coordinateDerivative_mul d i 2 f g hfm hgm p,
      coordinateDerivative_mul2 d i 0 f g hf hg p,
      coordinateDerivative_mul2 d i 1 f g hf hg p]
  have hexp : (↑(Real.exp (2 * p.ofLp (i, 2))) : ℂ) =
      (↑(Real.exp (p.ofLp (i, 2))) : ℂ) ^ 2 := by
    rw [show (2 : ℝ) * p.ofLp (i, 2) = p.ofLp (i, 2) + p.ofLp (i, 2) by ring, Real.exp_add]
    push_cast; ring
  rw [hexp]
  simp only [Function.comp_apply, Fin.succ_zero_eq_one, Matrix.cons_val_one, Matrix.cons_val_zero,
    Matrix.head_cons]
  ring

theorem cutoff_hyperbolic_laplacian_error_bound (d : ℕ)
    (f g : HyperbolicChart.Space d → ℂ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (p : HyperbolicChart.Space d) :
    ‖HyperbolicChart.laplacian d (fun q => f q * g q) p -
        f p * HyperbolicChart.laplacian d g p‖ ≤
      ‖g p‖ * ‖HyperbolicChart.laplacian d f p‖ +
      2 * Real.sqrt (∑ i : Fin d, ∑ k : Fin 3, ‖HyperbolicChart.differential d f p i k‖ ^ 2) *
        Real.sqrt (∑ i : Fin d, ∑ k : Fin 3, ‖HyperbolicChart.differential d g p i k‖ ^ 2) := by
  rw [laplacian_mul d f g hf hg p]
  unfold rawPairing
  rw [show f p * HyperbolicChart.laplacian d g p +
      g p * HyperbolicChart.laplacian d f p -
      2 * (∑ i : Fin d, ∑ k : Fin 3,
        HyperbolicChart.differential d f p i k * HyperbolicChart.differential d g p i k) -
      f p * HyperbolicChart.laplacian d g p =
      g p * HyperbolicChart.laplacian d f p -
      2 * (∑ i : Fin d, ∑ k : Fin 3,
        HyperbolicChart.differential d f p i k * HyperbolicChart.differential d g p i k) by ring]
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin d × Fin 3))
    (fun ik => ‖HyperbolicChart.differential d f p ik.1 ik.2‖)
    (fun ik => ‖HyperbolicChart.differential d g p ik.1 ik.2‖)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type] at hcs
  have hn : ‖∑ i : Fin d, ∑ k : Fin 3,
      HyperbolicChart.differential d f p i k * HyperbolicChart.differential d g p i k‖ ≤
      ∑ i : Fin d, ∑ k : Fin 3,
        ‖HyperbolicChart.differential d f p i k‖ * ‖HyperbolicChart.differential d g p i k‖ := by
    calc
      _ ≤ ∑ i : Fin d, ‖∑ k : Fin 3,
        HyperbolicChart.differential d f p i k * HyperbolicChart.differential d g p i k‖ :=
        norm_sum_le _ _
      _ ≤ _ := Finset.sum_le_sum fun i hi => by
        simpa only [norm_mul] using norm_sum_le Finset.univ
          (fun k : Fin 3 => HyperbolicChart.differential d f p i k * HyperbolicChart.differential d g p i k)
  calc
    _ ≤ ‖g p * HyperbolicChart.laplacian d f p‖ +
      ‖2 * (∑ i : Fin d, ∑ k : Fin 3,
        HyperbolicChart.differential d f p i k * HyperbolicChart.differential d g p i k)‖ := norm_sub_le _ _
    _ = ‖g p‖ * ‖HyperbolicChart.laplacian d f p‖ +
      2 * ‖∑ i : Fin d, ∑ k : Fin 3,
        HyperbolicChart.differential d f p i k * HyperbolicChart.differential d g p i k‖ := by
      simp [norm_mul]
    _ ≤ _ := by nlinarith [hn.trans hcs]

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
  (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
  (U : CompactOpenLevel (KPFiniteCuspAtlas.FiniteCover F ζ hζ))
  (a : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)

 theorem cutoff_toArch_contDiff : ContDiff ℝ (⊤ : ℕ∞) (toArch F) := by
  apply contDiff_pi.mpr
  intro i
  apply ContDiff.prodMk
  · have h : (fun p : Coordinates F => (⟨p (i,0), p (i,1)⟩ : ℂ)) =
        fun p => Complex.ofRealCLM (p (i,0)) + Complex.ofRealCLM (p (i,1)) * Complex.I := by
      funext p
      rw [Complex.mk_eq_add_mul_I, Complex.ofRealCLM_apply, Complex.ofRealCLM_apply]
    rw [h]; fun_prop
  · fun_prop
 theorem cutoff_toArch_fromArch (x : Arch F) : toArch F (fromArch F x) = x := by
  funext i
  apply Prod.ext
  · apply Complex.ext <;> simp [fromArch, toArch]
  · simp [fromArch, toArch]

end DedekindZetaZeroFree.KPCuspCutoffGraphApproximation

end

end

-- Begin source: DedekindZetaZeroFree.Geometry.ArithmeticQuotients.Cusps.UniformCutoffGraphConvergence
section






noncomputable section
open scoped Classical NumberField
open MeasureTheory Filter
namespace DedekindZetaZeroFree.KPCuspCutoffGraphApproximation

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
  (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
  (U : CompactOpenLevel (KPFiniteCuspAtlas.FiniteCover F ζ hζ))
  (a : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)

 theorem highEnds_subset_closedHighEnds (T : ℝ) :
    highEnds F ζ hζ hF U a T ⊆ closedHighEnds F ζ hζ hF U a T := by
  intro x hx
  simp only [highEnds, closedHighEnds, Set.mem_iUnion, Set.mem_image] at hx ⊢
  rcases hx with ⟨i,c,y,hy,hxy⟩
  refine ⟨i,c,y,?_,hxy⟩
  rcases hy with ⟨z,hz,rfl⟩
  rcases hz with ⟨w,hw,rfl⟩
  refine ⟨_,⟨w,?_,rfl⟩,rfl⟩
  change T ≤ KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F) w
  exact le_of_lt (show T < KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F) w from hw)

 theorem cutoff_next_eventually_one (r : Cutoffs F ζ hζ hF U a)
    (n : ℕ) (hn : r.height_bound ≤ n) (i : Fin a.componentCount) (x : Arch F)
    (hx : basePoint F ζ hζ hF U a i x ∉ highEnds F ζ hζ hF U a n) :
    (fun y : Arch F => r.rho (n+1) (basePoint F ζ hζ hF U a i y)) =ᶠ[nhds x] fun _ => 1 := by
  have hrx := r.on_sublevel n hn _ hx
  have hpos : ∀ᶠ y : Arch F in nhds x, 0 < r.rho n (basePoint F ζ hζ hF U a i y) :=
    (r.smooth n i).continuous.continuousAt.eventually (lt_mem_nhds (by simpa [hrx] : (0:ℝ) < r.rho n (basePoint F ζ hζ hF U a i x)))
  filter_upwards [hpos] with y hy
  apply r.on_sublevel (n+1) (by omega)
  intro hhigh
  have hclosed := highEnds_subset_closedHighEnds F ζ hζ hF U a (↑(n+1)) hhigh
  have hz := r.above_next n hn _ (by simpa only [Nat.cast_add, Nat.cast_one] using hclosed)
  linarith

 theorem laplacian_congr_nhds (d : ℕ) {f g : HyperbolicChart.Space d → ℂ}
    {x : HyperbolicChart.Space d} (h : f =ᶠ[nhds x] g) :
    HyperbolicChart.laplacian d f x = HyperbolicChart.laplacian d g x := by
  have hd (i : Fin d) (k : Fin 3) :
      HyperbolicChart.coordinateDerivative d i k f =ᶠ[nhds x]
        HyperbolicChart.coordinateDerivative d i k g := by
    filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
    exact congrArg (fun A : HyperbolicChart.Space d →L[ℝ] ℂ =>
      A (HyperbolicChart.coordinateVector d i k)) hy
  unfold HyperbolicChart.laplacian
  apply Finset.sum_congr rfl
  intro i hi
  have h2 (k : Fin 3) := (hd i k).fderiv_eq (𝕜 := ℝ)
  simp only [HyperbolicChart.coordinateDerivative, h2, h.fderiv_eq (𝕜 := ℝ)]

theorem norm_toLp_le_tail {X E W : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedAddCommGroup W]
    {μ : Measure X} {f : X → E} {g : X → W}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (t : Set X)
    {C : ℝ} (hC : 0 ≤ C) (hoff : ∀ x ∉ t, f x = 0)
    (hbound : ∀ x, ‖f x‖ ≤ C * ‖g x‖) :
    ‖hf.toLp f‖ ≤ C * (eLpNorm g 2 (μ.restrict t)).toReal := by
  rw [Lp.norm_toLp, ← eLpNorm_restrict_eq_of_support_subset hf.aestronglyMeasurable]
  · have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (hf.restrict t).aestronglyMeasurable (ae_of_all _ hbound) 2
    have hfin : ENNReal.ofReal C * eLpNorm g 2 (μ.restrict t) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hg.restrict t).eLpNorm_ne_top
    have hr := ENNReal.toReal_mono hfin h
    simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] using hr
  · intro x hx
    by_contra hxt
    exact hx (hoff x hxt)

theorem norm_toLp_le_tail_three {X E W₁ W₂ W₃ : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedAddCommGroup W₁]
    [NormedAddCommGroup W₂] [NormedAddCommGroup W₃]
    {μ : Measure X} {f : X → E} {g₁ : X → W₁} {g₂ : X → W₂} {g₃ : X → W₃}
    (hf : MemLp f 2 μ) (h₁ : MemLp g₁ 2 μ) (h₂ : MemLp g₂ 2 μ)
    (h₃ : MemLp g₃ 2 μ) (t : Set X)
    {C : ℝ} (hC : 0 ≤ C) (hoff : ∀ x ∉ t, f x = 0)
    (hbound : ∀ x, ‖f x‖ ≤ C * (‖g₁ x‖ + ‖g₂ x‖ + ‖g₃ x‖)) :
    ‖hf.toLp f‖ ≤ C * ((eLpNorm g₁ 2 (μ.restrict t)).toReal +
      (eLpNorm g₂ 2 (μ.restrict t)).toReal + (eLpNorm g₃ 2 (μ.restrict t)).toReal) := by
  have hsum : MemLp (fun x => ‖g₁ x‖ + ‖g₂ x‖ + ‖g₃ x‖) 2 μ :=
    (h₁.norm.add h₂.norm).add h₃.norm
  have hh := norm_toLp_le_tail hf hsum t hC hoff (by
    intro x
    simpa only [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ‖g₁ x‖ + ‖g₂ x‖ + ‖g₃ x‖)] using hbound x)
  have h12 := lpNorm_add_le ((h₁.restrict t).norm) (g := fun x => ‖g₂ x‖) (by norm_num : (1 : ENNReal) ≤ 2)
  have h123 := lpNorm_add_le (((h₁.restrict t).norm).add (h₂.restrict t).norm)
    (g := fun x => ‖g₃ x‖) (by norm_num : (1 : ENNReal) ≤ 2)
  simp only [lpNorm, Pi.add_apply] at h12 h123
  rw [eLpNorm_norm g₁ (h₁.restrict t).aestronglyMeasurable,
    eLpNorm_norm g₂ (h₂.restrict t).aestronglyMeasurable] at h12
  rw [eLpNorm_norm g₃ (h₃.restrict t).aestronglyMeasurable] at h123
  have hs : (eLpNorm (fun x => ‖g₁ x‖ + ‖g₂ x‖ + ‖g₃ x‖) 2 (μ.restrict t)).toReal ≤
      (eLpNorm g₁ 2 (μ.restrict t)).toReal + (eLpNorm g₂ 2 (μ.restrict t)).toReal +
        (eLpNorm g₃ 2 (μ.restrict t)).toReal :=
    h123.trans (add_le_add h12 (le_refl _))
  exact hh.trans (mul_le_mul_of_nonneg_left hs hC)

end DedekindZetaZeroFree.KPCuspCutoffGraphApproximation

end

end

-- Begin source: DedekindZetaZeroFree.Geometry.ArithmeticQuotients.DifferentialOperators.CodifferentialCovariance
section







noncomputable section
open scoped Classical ContDiff BigOperators
open Filter Topology
namespace DedekindZetaZeroFree.KPCuspCutoffGraphApproximation
private theorem codifferential_smul_const (d : ℕ) (W : HyperbolicChart.Space d → HyperbolicChart.Cotangent d)
    (x : HyperbolicChart.Space d) (hW : DifferentiableAt ℝ W x) (c : ℂ) :
    HyperbolicChart.codifferential d (fun y => c • W y) x =
      c * HyperbolicChart.codifferential d W x := by
  unfold HyperbolicChart.codifferential HyperbolicChart.coordinateDerivative
  have hc (i : Fin d) (k : Fin 3) : DifferentiableAt ℝ (fun y => W y i k) x := by
    exact (differentiableAt_pi.mp ((differentiableAt_pi.mp hW) i)) k
  simp only [Pi.smul_apply, smul_eq_mul]
  change (∑ i : Fin d, (-(fderiv ℝ (fun y => c * W y i 0) x) (HyperbolicChart.coordinateVector d i 2) +
      2 * (c * W x i 0) - (Real.exp (x (i, 2)) : ℂ) * (fderiv ℝ (fun y => c * W y i 1) x) (HyperbolicChart.coordinateVector d i 0) -
      (Real.exp (x (i, 2)) : ℂ) * (fderiv ℝ (fun y => c * W y i 2) x) (HyperbolicChart.coordinateVector d i 1))) = _
  simp only [fderiv_const_mul (hc _ _) c, ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring
 def part (d : ℕ) (f : ℂ →L[ℝ] ℝ) (v : EuclideanSpace ℂ (Fin d × Fin 3)) :
    EuclideanSpace ℝ (Fin d × Fin 3) := WithLp.toLp 2 (fun k => f (v k))
private theorem part_contDiffAt (d : ℕ) (f : ℂ →L[ℝ] ℝ)
    (V : HyperbolicChart.Space d → EuclideanSpace ℂ (Fin d × Fin 3))
    (x : HyperbolicChart.Space d) (hV : ContDiffAt ℝ (⊤ : ℕ∞) V x) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun y => part d f (V y)) x := by
  apply (contDiffAt_piLp 2).mpr
  intro k
  exact f.contDiff.contDiffAt.comp x (((EuclideanSpace.proj (𝕜 := ℂ) k).restrictScalars ℝ).contDiff.contDiffAt.comp x hV)
private theorem scalar_fderiv_map (d : ℕ) (f : ℂ →L[ℝ] ℝ)
    (g : HyperbolicChart.Space d → ℂ) (x v : HyperbolicChart.Space d)
    (hg : DifferentiableAt ℝ g x) :
    fderiv ℝ (fun y => f (g y)) x v = f (fderiv ℝ g x v) := by
  rw [show (fun y => f (g y)) = f ∘ g from rfl, fderiv_comp x f.differentiableAt hg,
    f.fderiv, ContinuousLinearMap.comp_apply]
private theorem part_codifferential (d : ℕ) (f : ℂ →L[ℝ] ℝ)
    (V : HyperbolicChart.Space d → EuclideanSpace ℂ (Fin d × Fin 3))
    (x : HyperbolicChart.Space d) (hV : ContDiffAt ℝ (⊤ : ℕ∞) V x) :
    f (HyperbolicChart.codifferential d ((CotangentLogCoframe.j d).symm ∘ V) x) =
      ∑ i : Fin d, (-(fderiv ℝ (fun y => (CotangentLogCoframe.H d y (part d f (V y))) (i, 2)) x
        (HyperbolicChart.coordinateVector d i 2)) + 2 * (CotangentLogCoframe.H d x (part d f (V x))) (i, 2) -
        fderiv ℝ (fun y => (CotangentLogCoframe.H d y (part d f (V y))) (i, 0)) x (HyperbolicChart.coordinateVector d i 0) -
        fderiv ℝ (fun y => (CotangentLogCoframe.H d y (part d f (V y))) (i, 1)) x (HyperbolicChart.coordinateVector d i 1)) := by
  have hv (k : Fin d × Fin 3) : DifferentiableAt ℝ (fun y => V y k) x :=
    (((EuclideanSpace.proj (𝕜 := ℂ) k).restrictScalars ℝ).differentiableAt.comp x (hV.differentiableAt (by simp)))
  have h_exp (i : Fin d) (k : Fin 3) (hk : k ≠ 2) :
      fderiv ℝ (fun y : HyperbolicChart.Space d => Real.exp (y (i,2))) x
        (HyperbolicChart.coordinateVector d i k) = 0 := by
    have hcoord : HasFDerivAt (fun y : HyperbolicChart.Space d => y (i,2)) (EuclideanSpace.proj (𝕜 := ℝ) (i,2)) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (i,2)).hasFDerivAt
    rw [hcoord.exp.fderiv]
    simp [HyperbolicChart.coordinateVector, hk, Ne.symm hk]
  have hprod (i : Fin d) (k l : Fin 3) (hk : k ≠ 2) :
      fderiv ℝ (fun y : HyperbolicChart.Space d => Real.exp (y (i,2)) * f (V y (i,l))) x
        (HyperbolicChart.coordinateVector d i k) =
      Real.exp (x (i,2)) * f (fderiv ℝ (fun y => V y (i,l)) x (HyperbolicChart.coordinateVector d i k)) := by
    have hexp : DifferentiableAt ℝ (fun y : HyperbolicChart.Space d => Real.exp (y (i,2))) x := by fun_prop
    have hf : DifferentiableAt ℝ (fun y => f (V y (i,l))) x := f.differentiableAt.comp x (hv (i,l))
    rw [fderiv_fun_mul hexp hf]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      h_exp i k hk, mul_zero, add_zero, scalar_fderiv_map d f _ x _ (hv (i,l))]
  unfold HyperbolicChart.codifferential HyperbolicChart.coordinateDerivative
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Function.comp_apply, CotangentLogCoframe.j, LinearEquiv.coe_mk, LinearEquiv.symm_mk,
    map_sub, map_add, map_neg]
  have h0 : (fun y => (CotangentLogCoframe.H d y (part d f (V y))) (i,0)) =
      fun y => Real.exp (y (i,2)) * f (V y (i,1)) := by funext y; rfl
  have h1 : (fun y => (CotangentLogCoframe.H d y (part d f (V y))) (i,1)) =
      fun y => Real.exp (y (i,2)) * f (V y (i,2)) := by funext y; rfl
  have h2 : (fun y => (CotangentLogCoframe.H d y (part d f (V y))) (i,2)) =
      fun y => f (V y (i,0)) := by funext y; rfl
  rw [h0, h1, h2, hprod i 0 1 (by decide), hprod i 1 2 (by decide),
    scalar_fderiv_map d f _ x _ (hv (i,0))]
  change -f ((fderiv ℝ (fun y => V y (i,0)) x) (HyperbolicChart.coordinateVector d i 2)) +
      f (2 * V x (i,0)) - f ((Real.exp (x (i,2)) : ℂ) * (fderiv ℝ (fun y => V y (i,1)) x) (HyperbolicChart.coordinateVector d i 0)) -
      f ((Real.exp (x (i,2)) : ℂ) * (fderiv ℝ (fun y => V y (i,2)) x) (HyperbolicChart.coordinateVector d i 1)) = _
  simp only [show 2 * V x (i,0) = (2 : ℝ) • V x (i,0) by simp [Complex.real_smul], map_smul, smul_eq_mul]
  have hmul (z : ℂ) : f ((Real.exp (x (i,2)) : ℂ) * z) = Real.exp (x (i,2)) * f z := by
    rw [show (Real.exp (x (i,2)) : ℂ) * z = Real.exp (x (i,2)) • z by simp [Complex.real_smul], map_smul]
    rfl
  rw [hmul, hmul]
  rfl

private theorem dual_push (d : ℕ) (ψ : HyperbolicChart.Space d → HyperbolicChart.Space d)
    (V W : EuclideanSpace ℂ (Fin d × Fin 3)) (y : HyperbolicChart.Space d)
    (hm : ∀ u v, HyperbolicChart.metric d (ψ y) (fderiv ℝ ψ y u) (fderiv ℝ ψ y v) =
      HyperbolicChart.metric d y u v)
    (hp : ∀ u, ∑ ik, W ik * ((CotangentLogCoframe.C d (ψ y) (fderiv ℝ ψ y u)) ik : ℂ) =
      ∑ ik, V ik * ((CotangentLogCoframe.C d y u) ik : ℂ)) (f : ℂ →L[ℝ] ℝ) :
    CotangentLogCoframe.H d (ψ y) (part d f W) =
      fderiv ℝ ψ y (CotangentLogCoframe.H d y (part d f V)) := by
  let Q : EuclideanSpace ℝ (Fin d × Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin d × Fin 3) :=
    (CotangentLogCoframe.C d (ψ y)).toContinuousLinearMap.comp
      ((fderiv ℝ ψ y).comp (CotangentLogCoframe.H d y).toContinuousLinearMap)
  have hinner (u v : EuclideanSpace ℝ (Fin d × Fin 3)) : inner ℝ (Q u) (Q v) = inner ℝ u v := by
    change inner ℝ (CotangentLogCoframe.C d (ψ y) _) (CotangentLogCoframe.C d (ψ y) _) = _
    rw [CotangentLogCoframe.inner_C]
    change HyperbolicChart.metric d (ψ y) (fderiv ℝ ψ y (CotangentLogCoframe.H d y u))
      (fderiv ℝ ψ y (CotangentLogCoframe.H d y v)) = _
    rw [hm, ← CotangentLogCoframe.inner_C]
    simp [CotangentLogCoframe.H]
  have hn (v : EuclideanSpace ℝ (Fin d × Fin 3)) : ‖Q v‖ = ‖v‖ := by
    have hh := hinner v v
    simp only [real_inner_self_eq_norm_sq] at hh
    nlinarith [norm_nonneg (Q v), norm_nonneg v]
  let li : EuclideanSpace ℝ (Fin d × Fin 3) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d × Fin 3) :=
    { Q.toLinearMap with norm_map' := hn }
  let q := li.toLinearIsometryEquiv rfl
  have he : part d f W = Q (part d f V) := by
    apply ext_inner_left ℝ
    intro w
    obtain ⟨v,rfl⟩ := q.surjective w
    change inner ℝ (Q v) (part d f W) = inner ℝ (Q v) (Q (part d f V))
    rw [hinner]
    have hh := congrArg f (hp (CotangentLogCoframe.H d y v))
    have hmul (z : ℂ) (r : ℝ) : f (z * (r : ℂ)) = r * f z := by
      rw [show z * (r : ℂ) = r • z by simp [Complex.real_smul, mul_comm], map_smul]
      rfl
    simpa [PiLp.inner_apply, part, map_sum, hmul, CotangentLogCoframe.H,
      Q, ContinuousLinearMap.comp_apply, mul_comm] using hh
  rw [he]
  simp [Q, CotangentLogCoframe.H]

theorem coframe_codifferential_isometry (d : ℕ)
    (ψ : HyperbolicChart.Space d → HyperbolicChart.Space d)
    (V W : HyperbolicChart.Space d → EuclideanSpace ℂ (Fin d × Fin 3))
    (x : HyperbolicChart.Space d) (hψ : ContDiffAt ℝ 2 ψ x)
    (hV : ContDiffAt ℝ (⊤ : ℕ∞) V x) (hW : ContDiffAt ℝ (⊤ : ℕ∞) W (ψ x))
    (hm : ∀ᶠ y in nhds x, ∀ u v, HyperbolicChart.metric d (ψ y) (fderiv ℝ ψ y u)
      (fderiv ℝ ψ y v) = HyperbolicChart.metric d y u v)
    (hp : ∀ᶠ y in nhds x, ∀ u,
      ∑ ik, W (ψ y) ik * ((CotangentLogCoframe.C d (ψ y) (fderiv ℝ ψ y u)) ik : ℂ) =
        ∑ ik, V y ik * ((CotangentLogCoframe.C d y u) ik : ℂ)) :
    HyperbolicChart.codifferential d ((CotangentLogCoframe.j d).symm ∘ W) (ψ x) =
      HyperbolicChart.codifferential d ((CotangentLogCoframe.j d).symm ∘ V) x := by
  have hr (f : ℂ →L[ℝ] ℝ) :
      f (HyperbolicChart.codifferential d ((CotangentLogCoframe.j d).symm ∘ W) (ψ x)) =
        f (HyperbolicChart.codifferential d ((CotangentLogCoframe.j d).symm ∘ V) x) := by
    let A : HyperbolicChart.Space d → HyperbolicChart.Space d :=
      fun y => CotangentLogCoframe.H d y (part d f (V y))
    let B : HyperbolicChart.Space d → HyperbolicChart.Space d :=
      fun y => CotangentLogCoframe.H d y (part d f (W y))
    have ha : ContDiffAt ℝ 1 A x :=
      ((CotangentLogCoframe.contDiff_H d).contDiffAt.clm_apply
        (part_contDiffAt d f V x hV)).of_le (by simp)
    have hb : ContDiffAt ℝ 1 B (ψ x) :=
      ((CotangentLogCoframe.contDiff_H d).contDiffAt.clm_apply
        (part_contDiffAt d f W (ψ x) hW)).of_le (by simp)
    have hpush : (B ∘ ψ) =ᶠ[nhds x] fun y => fderiv ℝ ψ y (A y) := by
      filter_upwards [hm, hp] with y hy hpy
      exact dual_push d ψ (V y) (W (ψ y)) y hy hpy f
    rw [part_codifferential d f W (ψ x) hW, part_codifferential d f V x hV]
    exact HyperbolicChart.real_divergence_isometry d ψ A B x hψ ha hb hm hpush
  exact Complex.ext (hr Complex.reCLM) (hr Complex.imCLM)

private theorem metric_polarization (d : ℕ) (x u v : HyperbolicChart.Space d) :
    HyperbolicChart.metric d x (u+v) (u+v) =
      HyperbolicChart.metric d x u u + 2 * HyperbolicChart.metric d x u v +
        HyperbolicChart.metric d x v v := by
  simp only [HyperbolicChart.metric, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [PiLp.add_apply]
  ring

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
  (U : CompactOpenLevel (KPFiniteCuspAtlas.FiniteCover F ζ hζ))

private theorem arch_coordinates (p : Coordinates F) :
    CotangentLogCoframe.A _ p = toArch F p := by
  funext i
  apply Prod.ext
  · apply Complex.ext <;> simp [CotangentLogCoframe.A, toArch]
  · rfl

private theorem evaluation_coordinates (Z : Cotangent F ζ hζ U) (p u : Coordinates F) :
    coframeEvaluation F ζ hζ U Z (toArch F p) (toArch F u) =
      ∑ ik, (Z ik : ℂ) * ((CotangentLogCoframe.C _ p u) ik : ℂ) := by
  rw [Fintype.sum_prod_type]
  unfold coframeEvaluation
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.sum_univ_three]
  obtain ⟨h0,h1,h2⟩ := CotangentLogCoframe.C_apply _ p u i
  rw [h0,h1,h2]
  simp [toArch, Complex.ofReal_mul]
  ring

theorem arithmetic_codifferential_covariant (W : Arch F → Cotangent F ζ hζ U)
    (hW : ContDiff ℝ (⊤ : ℕ∞) W) (γ : KPCuspArithmetic.PGL2 F) (c : ℂ)
    (hp : ∀ x v, coframeEvaluation F ζ hζ U (W (γ • x)) (γ • x)
      (fderiv ℝ (fun y : Arch F => γ • y) x v) =
        c * coframeEvaluation F ζ hζ U (W x) x v) (x : Arch F) :
    HyperbolicChart.codifferential _
        (fun p j k => (W (toArch F p) (j,k) : ℂ)) (fromArch F (γ • x)) =
      c * HyperbolicChart.codifferential _
        (fun p j k => (W (toArch F p) (j,k) : ℂ)) (fromArch F x) := by
  let d := KPCuspLogShape.dimension F
  let A := CotangentLogCoframe.A d
  let action : Arch F → Arch F := fun y => γ • y
  obtain ⟨B,hB⟩ := Matrix.ProjGenLinGroup.mk_surjective γ
  let g : Fin d → Matrix.GeneralLinearGroup (Fin 2) ℂ :=
    fun j => Matrix.GeneralLinearGroup.map (KPCusp.complexPlace F j).embedding B
  have he : action = KPArch.productAction d g := by
    funext y
    change KPCuspSiegel.action F _ y = _
    rw [← hB, KPCuspSiegel.action_mk]; rfl
  have hact : ContDiff ℝ (⊤ : ℕ∞) action := (he ▸ KPArch.productAction_contDiff d g).of_le le_top
  let ψ : Coordinates F → Coordinates F := fun p => A.symm (action (A p))
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := A.symm.contDiff.comp (hact.comp A.contDiff)
  have hd (p : Coordinates F) : HasFDerivAt ψ
      (A.symm.toContinuousLinearMap.comp ((fderiv ℝ action (A p)).comp A.toContinuousLinearMap)) p :=
    A.symm.hasFDerivAt.comp p
      (((hact.differentiable (by simp) (A p)).hasFDerivAt).comp p A.hasFDerivAt)
  have hm0 (p u : Coordinates F) : HyperbolicChart.metric d (ψ p)
      (fderiv ℝ ψ p u) (fderiv ℝ ψ p u) = HyperbolicChart.metric d p u u := by
    rw [← CotangentLogCoframe.metric_A, (hd p).fderiv]
    change KPArch.metric d (A (A.symm _)) (A (A.symm _)) = _
    rw [A.apply_symm_apply, A.apply_symm_apply, he]
    change KPArch.metric d (KPArch.productAction d g (A p))
      (fderiv ℝ (KPArch.productAction d g) (A p) (A u)) = _
    rw [KPArch.metric_invariant, CotangentLogCoframe.metric_A]
  have hm (p u v : Coordinates F) : HyperbolicChart.metric d (ψ p)
      (fderiv ℝ ψ p u) (fderiv ℝ ψ p v) = HyperbolicChart.metric d p u v := by
    have hh := hm0 p (u+v)
    rw [map_add, metric_polarization, metric_polarization, hm0, hm0] at hh
    linarith
  let Z : Coordinates F → EuclideanSpace ℂ (Fin d × Fin 3) :=
    fun p => WithLp.toLp 2 (fun ik => (W (A p) ik : ℂ))
  have hZ : ContDiff ℝ (⊤ : ℕ∞) Z := by
    apply (contDiff_piLp 2).mpr
    intro ik
    exact ((Fiber F ζ hζ U).subtypeL.restrictScalars ℝ).contDiff.comp
      ((contDiff_piLp 2).mp (hW.comp A.contDiff) ik)
  have hpc (p u : Coordinates F) :
      ∑ ik, Z (ψ p) ik * ((CotangentLogCoframe.C d (ψ p) (fderiv ℝ ψ p u)) ik : ℂ) =
        ∑ ik, (c • Z p) ik * ((CotangentLogCoframe.C d p u) ik : ℂ) := by
    have hh := hp (A p) (A u)
    have he1 : A (ψ p) = action (A p) := A.apply_symm_apply _
    have he2 : A (fderiv ℝ ψ p u) = fderiv ℝ action (A p) (A u) := by
      rw [(hd p).fderiv]; exact A.apply_symm_apply _
    change coframeEvaluation F ζ hζ U (W (action (A p))) (action (A p))
      (fderiv ℝ action (A p) (A u)) = _ at hh
    rw [← he1, ← he2] at hh
    simp_rw [show ∀ p, A p = toArch F p from arch_coordinates F] at hh
    rw [evaluation_coordinates, evaluation_coordinates, Finset.mul_sum] at hh
    simpa only [Z, show ∀ p, A p = toArch F p from arch_coordinates F,
      WithLp.ofLp_toLp, PiLp.smul_apply, smul_eq_mul, mul_assoc] using hh
  have ht := coframe_codifferential_isometry d ψ (fun p => c • Z p) Z (fromArch F x)
    (hψ.contDiffAt.of_le (by simp)) ((hZ.const_smul c).contDiffAt) hZ.contDiffAt
    (Eventually.of_forall hm) (Eventually.of_forall hpc)
  have hcx : A (fromArch F x) = x := A.apply_symm_apply x
  have harg : ((CotangentLogCoframe.j d).symm ∘ Z) =
      fun p j k => (W (toArch F p) (j,k) : ℂ) := by
    funext p j k
    change (W (A p) (j,k) : ℂ) = _
    rw [show A p = toArch F p from arch_coordinates F p]
  have harg' : ((CotangentLogCoframe.j d).symm ∘ (fun p => c • Z p)) =
      fun p => c • (((CotangentLogCoframe.j d).symm ∘ Z) p) := by
    funext p; exact map_smul _ _ _
  rw [harg', codifferential_smul_const d _ _ (by
    exact ((CotangentLogCoframe.j d).symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).differentiableAt.comp _
      (hZ.contDiffAt.differentiableAt (by simp))) c, harg] at ht
  change HyperbolicChart.codifferential d _ (A.symm (action (A (fromArch F x)))) = _ at ht
  rw [hcx] at ht
  exact ht

end DedekindZetaZeroFree.KPCuspCutoffGraphApproximation

end

end

-- Begin source: DedekindZetaZeroFree.Geometry.ArithmeticQuotients.LineBundles.MeasurableOrthonormalFrames
section






noncomputable section
open scoped Classical Pointwise
open MeasureTheory Set
namespace DedekindZetaZeroFree.CoreChartLocalizers

private theorem finite_orbit_compact {G Y : Type*} [Group G] [MulAction G Y]
    [TopologicalSpace Y] [ProperlyDiscontinuousSMul G Y]
    (x : Y) {K : Set Y} (hK : IsCompact K) :
    {y | y ∈ K ∧ ∃ g : G, g • x = y}.Finite := by
  have h := ProperlyDiscontinuousSMul.finite_disjoint_inter_image
    (Γ := G) (K := {x}) (L := K) isCompact_singleton hK
  apply (h.image (fun g : G => g • x)).subset
  rintro y ⟨hy, g, rfl⟩
  exact ⟨g, ⟨g • x, ⟨x, by simp, rfl⟩, hy⟩, rfl⟩

theorem measurable_exact_transversal {G Y : Type*} [Group G] [Countable G]
    [MulAction G Y] [TopologicalSpace Y] [T2Space Y] [SigmaCompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [StandardBorelSpace Y]
    [ContinuousConstSMul G Y] [ProperlyDiscontinuousSMul G Y] :
    ∃ S : Set Y, MeasurableSet S ∧ ∀ x : Y, ∃! y : Y, y ∈ S ∧ ∃ g : G, g • x = y := by
  obtain ⟨e, he⟩ := exists_measurableEmbedding_real Y
  let K := compactCovering Y
  have hK (n) : MeasurableSet (K n) := (isCompact_compactCovering Y n).isClosed.measurableSet
  let P (n : ℕ) (x : Y) := x ∈ K n ∧
    (∀ j < n, ∀ g : G, g • x ∉ K j) ∧
    (∀ g : G, g • x ∈ K n → e x ≤ e (g • x))
  let S := {x | ∃ n, P n x}
  have hP (n) : MeasurableSet {x | P n x} := by
    change MeasurableSet (K n ∩ ({x | ∀ j < n, ∀ g : G, g • x ∉ K j} ∩
      {x | ∀ g : G, g • x ∈ K n → e x ≤ e (g • x)}))
    apply (hK n).inter
    apply MeasurableSet.inter
    · change MeasurableSet {x | ∀ j < n, ∀ g : G, g • x ∉ K j}
      have heq : {x | ∀ j < n, ∀ g : G, g • x ∉ K j} =
          ⋂ j : ℕ, ⋂ (_ : j < n), ⋂ g : G, ((fun x => g • x) ⁻¹' K j)ᶜ := by
        ext x; simp
      rw [heq]
      exact MeasurableSet.iInter fun j : ℕ => MeasurableSet.iInter fun _ : j < n =>
        MeasurableSet.iInter fun g : G => ((hK j).preimage (measurable_const_smul g)).compl
    · change MeasurableSet {x | ∀ g : G, g • x ∈ K n → e x ≤ e (g • x)}
      have heq : {x | ∀ g : G, g • x ∈ K n → e x ≤ e (g • x)} =
          ⋂ g : G, (((fun x => g • x) ⁻¹' K n)ᶜ ∪ {x | e x ≤ e (g • x)}) := by
        ext x; simp [imp_iff_not_or]
      rw [heq]
      exact MeasurableSet.iInter fun g : G =>
        ((hK n).preimage (measurable_const_smul g)).compl.union
          (measurableSet_le he.measurable (he.measurable.comp (measurable_const_smul g)))
  refine ⟨S, by simpa [S, setOf_exists] using MeasurableSet.iUnion hP, ?_⟩
  intro x
  have hx : ∃ n, ∃ g : G, g • x ∈ K n := by
    obtain ⟨n, hn⟩ := mem_iUnion.mp (show x ∈ ⋃ n, K n by rw [iUnion_compactCovering]; trivial)
    exact ⟨n, 1, by simpa using hn⟩
  let n := Nat.find hx
  let T := {y | y ∈ K n ∧ ∃ g : G, g • x = y}
  have hT : T.Finite := finite_orbit_compact x (isCompact_compactCovering Y n)
  have hTne : T.Nonempty := by
    obtain ⟨g, hg⟩ := Nat.find_spec hx
    exact ⟨g • x, hg, g, rfl⟩
  obtain ⟨y, hy, hmin⟩ := Set.exists_min_image T e hT hTne
  have hyP : P n y := by
    refine ⟨hy.1, ?_, ?_⟩
    · intro j hj g hg
      apply Nat.find_min hx hj
      obtain ⟨a, ha⟩ := hy.2
      exact ⟨g * a, by simpa [mul_smul, ha] using hg⟩
    · intro g hg
      apply hmin
      refine ⟨hg, ?_⟩
      obtain ⟨a, ha⟩ := hy.2
      exact ⟨g * a, by simp [mul_smul, ha]⟩
  refine ⟨y, ⟨⟨n, hyP⟩, hy.2⟩, ?_⟩
  rintro z ⟨⟨m, hm⟩, b, hb⟩
  obtain ⟨a, ha⟩ := hy.2
  have hmy : m = n := by
    apply le_antisymm
    · by_contra! h
      apply hm.2.1 n h (a * b⁻¹)
      simpa [mul_smul, ← hb, ← ha] using hy.1
    · exact Nat.find_min' hx ⟨b, hb ▸ hm.1⟩
  subst m
  apply he.injective
  apply le_antisymm
  · have h := hm.2.2 (a * b⁻¹)
    simpa [mul_smul, ← hb, ← ha] using h (by simpa [mul_smul, ← hb, ← ha] using hy.1)
  · have h := hyP.2.2 (b * a⁻¹)
    simpa [mul_smul, ← hb, ← ha] using h (by simpa [mul_smul, ← hb, ← ha] using hm.1)

private theorem selector_of_transversal {G Y : Type*} [Group G] [Countable G]
    [MulAction G Y] [MeasurableSpace Y] [MeasurableConstSMul G Y]
    (S : Set Y) (hS : MeasurableSet S)
    (huniq : ∀ x : Y, ∃! y : Y, y ∈ S ∧ ∃ g : G, g • x = y) :
    ∃ r : Y → Y, Measurable r ∧ (∀ x, r x ∈ S ∧ ∃ g : G, g • x = r x) ∧
      (∀ g : G, ∀ x, r (g • x) = r x) := by
  obtain ⟨r, hr, heq⟩ := exists_measurable_piecewise
    (fun g : G => (fun x => g • x) ⁻¹' S)
    (fun g => hS.preimage (measurable_const_smul g))
    (fun g x => g • x) (fun g => measurable_const_smul g) (by
      intro g h _ x hx
      obtain ⟨y, hy, hu⟩ := huniq x
      exact (hu _ ⟨hx.1, g, rfl⟩).trans (hu _ ⟨hx.2, h, rfl⟩).symm)
  have hs (x) : r x ∈ S ∧ ∃ g : G, g • x = r x := by
    obtain ⟨y, hy, _⟩ := huniq x
    obtain ⟨g, hg⟩ := hy.2
    have hrx := heq g (show x ∈ (fun x => g • x) ⁻¹' S by simpa [hg] using hy.1)
    exact ⟨by rw [hrx]; simpa [hg] using hy.1, g, hrx.symm⟩
  refine ⟨r, hr, hs, ?_⟩
  intro g x
  obtain ⟨a, ha⟩ := (hs (g • x)).2
  obtain ⟨y, hy, hu⟩ := huniq x
  exact (hu _ ⟨(hs (g • x)).1, a * g, by simpa [mul_smul] using ha⟩).trans
    (hu _ (hs x)).symm

private theorem prioritize_domain {G Y : Type*} [Group G] [Countable G]
    [MulAction G Y] [TopologicalSpace Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y] [ContinuousConstSMul G Y]
    (S D : Set Y) (hS : MeasurableSet S) (hD : MeasurableSet D)
    (huniq : ∀ x : Y, ∃! y : Y, y ∈ S ∧ ∃ g : G, g • x = y) :
    ∃ T : Set Y, MeasurableSet T ∧
      (∀ x : Y, ∃! y : Y, y ∈ T ∧ ∃ g : G, g • x = y) ∧
      (∀ x, (∃! g : G, g • x ∈ D) → ∀ y ∈ T, (∃ g : G, g • x = y) → y ∈ D) := by
  let C := D ∩ {x | ∀ g : G, g • x ∈ D → g • x = x}
  have hC : MeasurableSet C := by
    have heq : {x | ∀ g : G, g • x ∈ D → g • x = x} =
        ⋂ g : G, (((fun x => g • x) ⁻¹' D)ᶜ ∪ {x | g • x = x}) := by
      ext x; simp [imp_iff_not_or]
    exact hD.inter (heq ▸ (MeasurableSet.iInter fun g =>
      (hD.preimage (measurable_const_smul g)).compl.union
        (isClosed_eq (continuous_const_smul g) continuous_id).measurableSet))
  let B := ⋃ g : G, (fun x => g • x) ⁻¹' C
  have hB : MeasurableSet B := MeasurableSet.iUnion fun g =>
    hC.preimage (measurable_const_smul g)
  have hBi (g : G) (x : Y) : g • x ∈ B ↔ x ∈ B := by
    simp only [B, mem_iUnion, mem_preimage]
    constructor
    · rintro ⟨a, ha⟩; exact ⟨a * g, by simpa [mul_smul] using ha⟩
    · rintro ⟨a, ha⟩; exact ⟨a * g⁻¹, by simpa [mul_smul] using ha⟩
  have hCu (x y : Y) (hx : x ∈ C) (hy : y ∈ C)
      (h : ∃ g : G, g • x = y) : y = x := by
    obtain ⟨g, rfl⟩ := h
    exact hx.2 g hy.1
  let T := C ∪ (S \ B)
  have hTu (x y : Y) (hx : x ∈ T) (hy : y ∈ T)
      (h : ∃ g : G, g • x = y) : y = x := by
    obtain ⟨g, rfl⟩ := h
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact hCu _ _ hx hy ⟨g, rfl⟩
    · exact False.elim (hy.2 ((hBi g x).mpr (mem_iUnion.mpr ⟨1, by simpa using hx⟩)))
    · exact False.elim (hx.2 (mem_iUnion.mpr ⟨g, hy⟩))
    · obtain ⟨z, hz, hu⟩ := huniq x
      exact (hu _ ⟨hy.1, g, rfl⟩).trans (hu _ ⟨hx.1, 1, one_smul _ _⟩).symm
  refine ⟨T, hC.union (hS.diff hB), ?_, ?_⟩
  · intro x
    have hex : ∃ y ∈ T, ∃ g : G, g • x = y := by
      by_cases hx : x ∈ B
      · obtain ⟨g, hg⟩ := mem_iUnion.mp hx
        exact ⟨g • x, Or.inl hg, g, rfl⟩
      · obtain ⟨y, hy, _⟩ := huniq x
        obtain ⟨g, hg⟩ := hy.2
        refine ⟨y, Or.inr ⟨hy.1, ?_⟩, g, hg⟩
        simpa [← hg, hBi] using hx
    obtain ⟨y, hy, a, ha⟩ := hex
    refine ⟨y, ⟨hy, a, ha⟩, ?_⟩
    rintro z ⟨hz, b, hb⟩
    apply hTu y z hy hz
    exact ⟨b * a⁻¹, by simp [← ha, ← hb, mul_smul]⟩
  · intro x hx y hy hxy
    obtain ⟨a, ha, hu⟩ := hx
    have hac : a • x ∈ C := by
      refine ⟨ha, ?_⟩
      intro g hg
      have he : g * a = a := hu _ (by simpa [mul_smul] using hg)
      simpa [← mul_smul, he]
    have hb : x ∈ B := mem_iUnion.mpr ⟨a, hac⟩
    obtain ⟨b, rfl⟩ := hxy
    rcases hy with hy | hy
    · exact hy.1
    · exact False.elim (hy.2 ((hBi b x).mpr hb))

theorem measurable_fundamental_domain_choice {G Y : Type*} [Group G] [Countable G]
    [MulAction G Y] [TopologicalSpace Y] [T2Space Y] [SigmaCompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [StandardBorelSpace Y]
    [ContinuousConstSMul G Y] [ProperlyDiscontinuousSMul G Y]
    (μ : Measure Y) [SMulInvariantMeasure G Y μ]
    (D : Set Y) (hD : MeasurableSet D) (hFD : IsFundamentalDomain G D μ) :
    ∃ r : Y → Y, Measurable r ∧
      (∀ x, ∃ g : G, g • x = r x) ∧
      (∀ g : G, ∀ x, r (g • x) = r x) ∧
      (∀ᵐ x ∂μ, r x ∈ D) ∧
      (∀ᵐ x ∂μ, ∀ g : G, g • r x = r x → g = 1) := by
  obtain ⟨S, hS, huniq⟩ := measurable_exact_transversal (G := G) (Y := Y)
  obtain ⟨T, hT, hTu, hTD⟩ := prioritize_domain S D hS hD huniq
  obtain ⟨r, hr, hs, hinv⟩ := selector_of_transversal T hT hTu
  refine ⟨r, hr, fun x => (hs x).2, hinv, ?_, ?_⟩
  · filter_upwards [KPFiniteAdelicCuspEnds.fd_ae_unique μ D hFD] with x hx
    exact hTD x hx (r x) (hs x).1 (hs x).2
  · filter_upwards [KPFiniteAdelicCuspEnds.fd_ae_free μ D hFD] with x hx
    intro g hg
    obtain ⟨a, ha⟩ := (hs x).2
    have he : (a⁻¹ * g * a) • x = x := by
      simpa only [mul_smul, ha, hg] using inv_smul_smul a x
    have h := hx _ he
    have := congrArg (fun b : G => a * b * a⁻¹) h
    simpa [mul_assoc] using this

theorem component_measurable_section (F : Type) [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (U : CompactOpenLevel (KPFiniteCuspAtlas.FiniteCover F ζ hζ))
    (g : KPFiniteCuspAtlas.FiniteCover F ζ hζ)
    (D : Set (KPFiniteCuspAtlas.SymmetricSpace F)) (hD : MeasurableSet D)
    (hFD : IsFundamentalDomain (KPCuspGenuineMonodromy.Component F ζ hζ U g) D
      (KPArch.hyperbolicVolume (KPCuspLogShape.dimension F))) :
    ∃ s : KPCuspSiegel.OrbitQuotient F (KPCuspGenuineMonodromy.Component F ζ hζ U g) →
        KPFiniteCuspAtlas.SymmetricSpace F,
      Measurable s ∧
      (∀ q, KPCuspSiegel.projection F _ (s q) = q) ∧
      (∀ᵐ q ∂KPFiniteCuspAtlas.quotientVolume F _ D, s q ∈ D) ∧
      (∀ᵐ q ∂KPFiniteCuspAtlas.quotientVolume F _ D,
        ∀ γ : KPCuspGenuineMonodromy.Component F ζ hζ U g,
          γ • s q = s q → γ = 1) := by
  let Γ := KPCuspGenuineMonodromy.Component F ζ hζ U g
  let μ := KPArch.hyperbolicVolume (KPCuspLogShape.dimension F)
  letI : Countable Γ := KPFiniteAdelicCuspEnds.arithmeticStabilizer_countable F _ _
  letI : ContinuousConstSMul Γ (KPFiniteCuspAtlas.SymmetricSpace F) :=
    KPFiniteAdelicCuspEnds.arithmeticStabilizer_continuousConstSMul F _ _
  letI : ProperlyDiscontinuousSMul Γ (KPFiniteCuspAtlas.SymmetricSpace F) :=
    KPFiniteAdelicCuspEnds.FundamentalDomainGeometry.arithmeticStabilizer_properlyDiscontinuous_of_compact
      F hF _ (KPCuspGenuineMonodromy.finiteBase_level_compact F ζ hζ U) _
  letI : SMulInvariantMeasure Γ (KPFiniteCuspAtlas.SymmetricSpace F) μ :=
    ⟨fun γ _ hs => (KPFiniteAdelicCuspEnds.arch_smul_measurePreserving F γ.val).measure_preimage hs.nullMeasurableSet⟩
  obtain ⟨r, hr, horbit, hinv, hmem, hfree⟩ := measurable_fundamental_domain_choice μ D hD hFD
  let s : KPCuspSiegel.OrbitQuotient F Γ → KPFiniteCuspAtlas.SymmetricSpace F :=
    Quotient.lift r (by
      intro x y h
      obtain ⟨γ, hγ⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
      simpa [← hγ] using (hinv γ y))
  have hsq (x) : s (KPCuspSiegel.projection F Γ x) = r x := rfl
  have hsm : Measurable s := measurable_from_quotient.mpr hr
  refine ⟨s, hsm, ?_, ?_, ?_⟩
  · intro q
    induction q using Quotient.inductionOn with
    | h x =>
      obtain ⟨γ, hγ⟩ := horbit x
      apply Quotient.sound
      apply MulAction.orbitRel_apply.mpr
      exact MulAction.mem_orbit_iff.mpr ⟨γ, hγ⟩
  · apply (ae_map_iff (show AEMeasurable (KPCuspSiegel.projection F Γ) (μ.restrict D) from
        measurable_quotient_mk''.aemeasurable) (hD.preimage hsm)).mpr
    exact (ae_restrict_of_ae hmem)
  · have hp : MeasurableSet {q | ∀ γ : Γ, γ • s q = s q → γ = 1} := by
      have heq : {q | ∀ γ : Γ, γ • s q = s q → γ = 1} =
          ⋂ γ : Γ, ((s ⁻¹' {y | γ • y = y})ᶜ ∪ {q | γ = 1}) := by
        ext q; simp [imp_iff_not_or]
      rw [heq]
      exact MeasurableSet.iInter fun γ : Γ =>
        ((isClosed_eq (continuous_const_smul γ) continuous_id).measurableSet.preimage hsm).compl.union
          (MeasurableSet.const (γ = 1))
    apply (ae_map_iff (show AEMeasurable (KPCuspSiegel.projection F Γ) (μ.restrict D) from
        measurable_quotient_mk''.aemeasurable) hp).mpr
    exact ae_restrict_of_ae hfree

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
variable (U : CompactOpenLevel (KPFiniteCuspAtlas.FiniteCover F ζ hζ))

theorem full_base_measurable_section (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U) :
    ∃ (c : X F ζ hζ U → Fin A.componentCount) (l : X F ζ hζ U → KPFiniteCuspAtlas.SymmetricSpace F),
      Measurable c ∧ Measurable l ∧
      (∀ x, KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative (c x))
        (KPCuspSiegel.projection F _ (l x)) = x) ∧
      (∀ᵐ x ∂quotientMeasure F ζ hζ hF U A, l x ∈ (A.cuspAtlas (c x)).fundamentalDomain) ∧
      (∀ᵐ x ∂quotientMeasure F ζ hζ hF U A, ∀ γ : KPCuspGenuineMonodromy.Component F ζ hζ U
        (A.representative (c x)), γ • l x = l x → γ = 1) := by
  letI : BorelSpace (X F ζ hζ U) := ⟨rfl⟩
  letI (i : Fin A.componentCount) : ContinuousConstSMul
      (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative i)) (KPFiniteCuspAtlas.SymmetricSpace F) :=
    KPFiniteAdelicCuspEnds.arithmeticStabilizer_continuousConstSMul F _ _
  letI (i : Fin A.componentCount) : ProperlyDiscontinuousSMul
      (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative i)) (KPFiniteCuspAtlas.SymmetricSpace F) :=
    KPFiniteAdelicCuspEnds.FundamentalDomainGeometry.arithmeticStabilizer_properlyDiscontinuous_of_compact
      F hF _ (KPCuspGenuineMonodromy.finiteBase_level_compact F ζ hζ U) _
  letI (i : Fin A.componentCount) : SecondCountableTopology (KPCuspSiegel.OrbitQuotient F
    (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative i))) :=
    ContinuousConstSMul.secondCountableTopology
  choose s hm hs hd hf using fun i : Fin A.componentCount =>
    component_measurable_section F ζ hζ hF U (A.representative i)
      (A.cuspAtlas i).fundamentalDomain (A.cuspAtlas i).measurable_fundamentalDomain
      (A.cuspAtlas i).isFundamentalDomain
  let c := fun x => (A.components.symm x).1
  let l := fun x => s (c x) (A.components.symm x).2
  letI : MeasurableSpace (Σ i : Fin A.componentCount, KPCuspSiegel.OrbitQuotient F
    (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative i))) := borel _
  letI : BorelSpace (Σ i : Fin A.componentCount, KPCuspSiegel.OrbitQuotient F
    (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative i))) := ⟨rfl⟩
  have hcm : Measurable c := ((continuous_sigma_iff.mpr (fun _ => continuous_const)).comp
    A.components.symm.continuous).measurable
  have hsm : Measurable (fun p : Σ i : Fin A.componentCount, KPCuspSiegel.OrbitQuotient F
      (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative i)) => s p.1 p.2) := by
    intro t ht
    have he : (fun p : Σ i : Fin A.componentCount, KPCuspSiegel.OrbitQuotient F
      (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative i)) => s p.1 p.2) ⁻¹' t =
        ⋃ i, Sigma.mk i '' ((s i) ⁻¹' t) := by
      ext ⟨i,q⟩
      constructor
      · intro h; exact mem_iUnion.mpr ⟨i, q, h, rfl⟩
      · intro h
        obtain ⟨j, z, hz, he⟩ := mem_iUnion.mp h
        cases he
        exact hz
    rw [he]
    exact MeasurableSet.iUnion fun i => Topology.IsOpenEmbedding.sigmaMk.measurableEmbedding.measurableSet_image.mpr (hm i ht)
  have hlm : Measurable l := hsm.comp A.components.symm.continuous.measurable
  have hc (i) (q) : c (KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative i) q) = i := by
    simp [c, ← A.components_formula]
  have hl (i) (q) : l (KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative i) q) = s i q := by
    change s (A.components.symm (KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative i) q)).1
      (A.components.symm (KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative i) q)).2 = _
    rw [← A.components_formula, A.components.symm_apply_apply]
  refine ⟨c, l, hcm, hlm, ?_, ?_, ?_⟩
  · intro x
    rw [hs]
    exact (A.components_formula _ _).symm.trans (A.components.apply_symm_apply x)
  · unfold quotientMeasure
    apply ae_finsetSum_measure_iff.mpr
    intro i hi
    have hme : MeasurableEmbedding (KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative i)) := by
      have h := A.components.measurableEmbedding.comp
        ((Topology.IsOpenEmbedding.sigmaMk (i := i)).measurableEmbedding)
      simpa only [Function.comp_def, A.components_formula] using h
    apply hme.ae_map_iff.mpr
    filter_upwards [hd i] with q hq
    rw [hl, hc]
    exact hq
  · unfold quotientMeasure
    apply ae_finsetSum_measure_iff.mpr
    intro i hi
    have hme : MeasurableEmbedding (KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative i)) := by
      have h := A.components.measurableEmbedding.comp
        ((Topology.IsOpenEmbedding.sigmaMk (i := i)).measurableEmbedding)
      simpa only [Function.comp_def, A.components_formula] using h
    apply hme.ae_map_iff.mpr
    filter_upwards [hf i] with q hq
    rw [hl, hc]
    exact hq

theorem quotient_line_frame_injective (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (i : Fin A.componentCount) (z : KPFiniteCuspAtlas.SymmetricSpace F)
    (hz : ∀ γ : KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative i),
      γ • z = z → γ = 1) :
    Function.Injective (fun a : V F ζ hζ U => (⟨i, Quotient.mk _ (z, a)⟩ : Line F ζ hζ hF U A)) := by
  intro a b h
  have he : (Quotient.mk _ (z,a) : KPCuspGenuineMonodromy.OrbifoldLine F ζ hζ U (A.representative i) (A.line i).rho) = Quotient.mk _ (z,b) := by
    exact eq_of_heq (Sigma.mk.inj h).2
  obtain ⟨γ, hg, ha⟩ := Quotient.exact he
  have hγ := hz γ hg.symm
  subst γ
  apply Subtype.ext
  simpa using ha.symm

theorem quotient_line_frame_surjective (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (i : Fin A.componentCount) (z : KPFiniteCuspAtlas.SymmetricSpace F)
    (l : Line F ζ hζ hF U A)
    (hl : lineBase F ζ hζ hF U A l = KPFiniteCuspAtlas.componentMap F ζ hζ U
      (A.representative i) (KPCuspSiegel.projection F _ z)) :
    ∃ a : V F ζ hζ U, (⟨i, Quotient.mk _ (z,a)⟩ : Line F ζ hζ hF U A) = l := by
  rcases l with ⟨j,l⟩
  induction l using Quotient.inductionOn with
  | h p =>
    rcases p with ⟨w,b⟩
    change KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative j)
      (KPCuspSiegel.projection F _ w) = _ at hl
    rw [← A.components_formula, ← A.components_formula] at hl
    have he := A.components.injective hl
    have hij := (Sigma.mk.inj he).1
    subst j
    have hq := eq_of_heq (Sigma.mk.inj he).2
    obtain ⟨γ,hγ⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact hq))
    let a : V F ζ hζ U := (KPCuspGenuineMonodromy.chi F ζ hζ ((A.line i).rho γ)⁻¹ : ℂ) • b
    refine ⟨a, ?_⟩
    apply congrArg (Sigma.mk i)
    apply Quotient.sound
    refine ⟨γ, hγ.symm, ?_⟩
    change (b : ℂ) = _ * (_ * (b : ℂ))
    rw [← mul_assoc, ← Units.val_mul]
    simp

theorem component_quotientVolume_locallyFinite (hF : NumberField.InfinitePlace.nrRealPlaces F = 0) (g : KPFiniteCuspAtlas.FiniteCover F ζ hζ)
    (D : Set (KPFiniteCuspAtlas.SymmetricSpace F)) (hD : MeasurableSet D)
    (hFD : IsFundamentalDomain (KPCuspGenuineMonodromy.Component F ζ hζ U g) D
      (KPArch.hyperbolicVolume (KPCuspLogShape.dimension F))) :
    IsLocallyFiniteMeasure (KPFiniteCuspAtlas.quotientVolume F
      (KPCuspGenuineMonodromy.Component F ζ hζ U g) D) := by
  let Γ := KPCuspGenuineMonodromy.Component F ζ hζ U g
  let μ := KPArch.hyperbolicVolume (KPCuspLogShape.dimension F)
  let π := KPCuspSiegel.projection F Γ
  letI : Countable Γ := KPFiniteAdelicCuspEnds.arithmeticStabilizer_countable F _ _
  letI : ContinuousConstSMul Γ (KPFiniteCuspAtlas.SymmetricSpace F) :=
    KPFiniteAdelicCuspEnds.arithmeticStabilizer_continuousConstSMul F _ _
  letI : ProperlyDiscontinuousSMul Γ (KPFiniteCuspAtlas.SymmetricSpace F) :=
    KPFiniteAdelicCuspEnds.FundamentalDomainGeometry.arithmeticStabilizer_properlyDiscontinuous_of_compact
      F hF _ (KPCuspGenuineMonodromy.finiteBase_level_compact F ζ hζ U) _
  letI : SecondCountableTopology (KPCuspSiegel.OrbitQuotient F Γ) :=
    ContinuousConstSMul.secondCountableTopology
  letI : IsLocallyFiniteMeasure μ := IsLocallyFiniteMeasure.withDensity_ofReal (by
    unfold KPArch.volumeDensity KPArch.height
    simp_rw [← Real.exp_neg]
    fun_prop)
  letI : SMulInvariantMeasure Γ (KPFiniteCuspAtlas.SymmetricSpace F) μ :=
    ⟨fun γ _ hs => (KPFiniteAdelicCuspEnds.arch_smul_measurePreserving F γ.val).measure_preimage hs.nullMeasurableSet⟩
  refine ⟨?_⟩
  intro q
  induction q using Quotient.inductionOn with
  | h x =>
    obtain ⟨K,hK,hKnh⟩ := exists_compact_mem_nhds x
    have hπ : Continuous π := continuous_quotient_mk'
    have hKm : MeasurableSet (π '' K) := (hK.image hπ).isClosed.measurableSet
    refine ⟨π '' K, ?_, ?_⟩
    · rw [← (MulAction.isOpenQuotientMap_quotientMk (Γ := Γ)).map_nhds_eq x]
      exact Filter.mem_map.mpr (Filter.mem_of_superset hKnh (subset_preimage_image _ _))
    · change Measure.map π (μ.restrict D) (π '' K) < ⊤
      rw [Measure.map_apply hπ.measurable hKm, Measure.restrict_apply' hD]
      have he : π ⁻¹' (π '' K) = ⋃ γ : Γ, γ • K :=
        MulAction.quotient_preimage_image_eq_union_mul K
      rw [he, iUnion_inter]
      apply lt_of_le_of_lt (measure_iUnion_le _)
      rw [← hFD.measure_eq_tsum K]
      exact hK.measure_lt_top

theorem quotientMeasure_finiteOnCompacts (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U) :
    IsFiniteMeasureOnCompacts (quotientMeasure F ζ hζ hF U A) := by
  letI : BorelSpace (X F ζ hζ U) := ⟨rfl⟩
  letI (i : Fin A.componentCount) : ContinuousConstSMul
      (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative i)) (KPFiniteCuspAtlas.SymmetricSpace F) :=
    KPFiniteAdelicCuspEnds.arithmeticStabilizer_continuousConstSMul F _ _
  letI (i : Fin A.componentCount) : ProperlyDiscontinuousSMul
      (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative i)) (KPFiniteCuspAtlas.SymmetricSpace F) :=
    KPFiniteAdelicCuspEnds.FundamentalDomainGeometry.arithmeticStabilizer_properlyDiscontinuous_of_compact
      F hF _ (KPCuspGenuineMonodromy.finiteBase_level_compact F ζ hζ U) _
  letI (i : Fin A.componentCount) : SecondCountableTopology (KPCuspSiegel.OrbitQuotient F
    (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative i))) :=
    ContinuousConstSMul.secondCountableTopology
  letI (i : Fin A.componentCount) : IsLocallyFiniteMeasure (KPFiniteCuspAtlas.quotientVolume F
    (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative i)) (A.cuspAtlas i).fundamentalDomain) :=
    component_quotientVolume_locallyFinite F ζ hζ U hF _ _ (A.cuspAtlas i).measurable_fundamentalDomain (A.cuspAtlas i).isFundamentalDomain
  letI : MeasurableSpace (Σ i : Fin A.componentCount, KPCuspSiegel.OrbitQuotient F
    (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative i))) := borel _
  letI : BorelSpace (Σ i : Fin A.componentCount, KPCuspSiegel.OrbitQuotient F
    (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative i))) := ⟨rfl⟩
  letI : T2Space (X F ζ hζ U) := A.components.symm.isEmbedding.t2Space
  refine ⟨fun K hK => ?_⟩
  unfold quotientMeasure
  rw [Measure.finsetSum_apply]
  apply ENNReal.sum_lt_top.mpr
  intro i hi
  have he : Topology.IsClosedEmbedding (KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative i)) := by
    have he := A.components.isClosedEmbedding.comp (Topology.IsClosedEmbedding.sigmaMk (i := i))
    simpa only [Function.comp_def, A.components_formula] using he
  rw [Measure.map_apply he.continuous.measurable hK.isClosed.measurableSet]
  exact (he.isCompact_preimage hK).measure_lt_top

theorem smooth_section_norm_continuous (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (c : X F ζ hζ U → Fin A.componentCount)
    (l : X F ζ hζ U → KPFiniteCuspAtlas.SymmetricSpace F)
    (hc : Measurable c) (hl : Measurable l)
    (hbase : ∀ x, KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative (c x))
      (KPCuspSiegel.projection F _ (l x)) = x)
    (s : KPFiniteCuspAtlas.genuineScalars F ζ hζ U)
    (hs : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun z => s.val (z, A.representative i))) :
    Continuous (fun x => ‖s.val (l x, A.representative (c x))‖) := by
  let n (i : Fin A.componentCount) : KPCuspSiegel.OrbitQuotient F
      (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative i)) → ℝ :=
    Quotient.lift (fun z => ‖s.val (z,A.representative i)‖) (by
      intro z w h
      obtain ⟨γ,hγ⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
      rw [← hγ, ← A.scalar_realization_formula]
      change ‖(A.scalar_realization s i).val ((γ : KPCuspArithmetic.PGL2 F) • w)‖ = _
      rw [(A.scalar_realization s i).property.2, norm_mul, (A.line i).unitary, one_mul]
      rw [A.scalar_realization_formula])
  have hn (i) : Continuous (n i) := (hs i).continuous.norm.quotient_lift _
  have he (x) : A.components.symm x = ⟨c x, KPCuspSiegel.projection F _ (l x)⟩ := by
    apply A.components.injective
    rw [A.components.apply_symm_apply, A.components_formula, hbase]
  have hcon : Continuous (fun x => n (A.components.symm x).1 (A.components.symm x).2) :=
    ((continuous_sigma_iff (f := fun p : Σ i : Fin A.componentCount, KPCuspSiegel.OrbitQuotient F
      (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative i)) => n p.1 p.2)).mpr hn).comp A.components.symm.continuous
  convert hcon using 1
  ext x
  rw [he]
  rfl

theorem measurable_realization (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U) :
    Nonempty (Realization F ζ hζ hF U A) := by
  letI : BorelSpace (X F ζ hζ U) := ⟨rfl⟩
  obtain ⟨c,l,hc,hl,hbase,hdom,hfree⟩ := full_base_measurable_section F ζ hζ hF U A
  let R : KPFiniteCuspAtlas.genuineScalars F ζ hζ U →ₗ[ℂ] (X F ζ hζ U → V F ζ hζ U) :=
    { toFun := fun s x => ⟨s.val (l x,A.representative (c x)), by
        rw [← A.scalar_realization_formula]
        exact (A.scalar_realization s (c x)).property.1 (l x)⟩
      map_add' := by intro s t; ext x; rfl
      map_smul' := by intro a s; ext x; rfl }
  let frame := fun x (a : V F ζ hζ U) => (⟨c x, Quotient.mk _ (l x,a)⟩ : Line F ζ hζ hF U A)
  refine ⟨{
    component := c
    lift := l
    measurable_component := hc
    measurable_lift := hl
    lift_formula := hbase
    lift_in_domain := hdom
    free_ae := hfree
    representative := R
    section_formula := fun _ _ => rfl
    frame := frame
    frame_formula := fun _ _ => rfl
    frame_base := fun x a => hbase x
    frame_injective_ae := ?_
    frame_surjective_ae := ?_
    smooth_test_memLp := ?_ }⟩
  · filter_upwards [hfree] with x hx
    exact quotient_line_frame_injective F ζ hζ hF U A (c x) (l x) hx
  · exact Filter.Eventually.of_forall fun x b hb =>
      quotient_line_frame_surjective F ζ hζ hF U A (c x) (l x) b (hb.trans (hbase x).symm)
  · intro s hs hcompact
    letI : IsFiniteMeasureOnCompacts (quotientMeasure F ζ hζ hF U A) :=
      quotientMeasure_finiteOnCompacts F ζ hζ hF U A
    have hnm : Continuous (fun x => ‖R s x‖) :=
      smooth_section_norm_continuous F ζ hζ hF U A c l hc hl hbase s hs
    have hrm : Measurable (R s) := by
      apply Measurable.subtype_mk
      have hg : Measurable (fun p : KPFiniteCuspAtlas.SymmetricSpace F × Fin A.componentCount =>
        s.val (p.1, A.representative p.2)) :=
        measurable_from_prod_countable_left (fun i => (hs i).continuous.measurable)
      exact hg.comp (hl.prodMk hc)
    have hncompact : HasCompactSupport (fun x => ‖R s x‖) := by
      have he : tsupport (fun x => ‖R s x‖) = tsupport (R s) := by
        unfold tsupport
        congr 1
        ext x
        simp [Function.mem_support]
      rw [HasCompactSupport, he]
      exact hcompact
    have hnp : MemLp (fun x => ‖R s x‖) 2 (quotientMeasure F ζ hζ hF U A) :=
      hnm.memLp_of_hasCompactSupport hncompact
    exact (memLp_norm_iff hrm.aestronglyMeasurable).mp hnp

end DedekindZetaZeroFree.CoreChartLocalizers

end

end
