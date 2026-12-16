-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0352
public import DZ436.P0386
public import DZ436.P0321
public import DZ436.P0425
public import DZ436.P0395
public import DZ436.P0388
public import DZ436.P0270
public import DZ436.P0394

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Geometry.ArithmeticQuotients.LocalCharts.LineBundleLocalization
section







noncomputable section
open scoped Classical ENNReal
open MeasureTheory Topology

namespace DedekindZetaZeroFree.CoreChartLocalizers
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
variable (U : CompactOpenLevel (KPFiniteCuspAtlas.FiniteCover F ζ hζ))

abbrev X := KPFiniteCuspAtlas.rawXU F ζ hζ U
abbrev V := KPCuspGenuineMonodromy.scalarFiber F ζ hζ U

instance : MeasurableSpace (X F ζ hζ U) := borel _

def quotientMeasure (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U) :
    Measure (X F ζ hζ U) :=
  ∑ i : Fin A.componentCount,
    Measure.map (KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative i))
      (KPFiniteCuspAtlas.quotientVolume F
        (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative i))
        (A.cuspAtlas i).fundamentalDomain)

abbrev Line (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U) :=
  Σ i : Fin A.componentCount, KPCuspGenuineMonodromy.OrbifoldLine F ζ hζ U
    (A.representative i) (A.line i).rho

def lineBase (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U) :
    Line F ζ hζ hF U A → X F ζ hζ U := fun p =>
  Quotient.lift (fun q => KPFiniteCuspAtlas.componentMap F ζ hζ U
    (A.representative p.1) (KPCuspSiegel.projection F _ q.1)) (by
      intro q q' h
      obtain ⟨γ, hbase, _⟩ := h
      rw [hbase]
      apply congrArg (KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative p.1))
      apply Quotient.sound
      apply MulAction.orbitRel_apply.mpr
      exact MulAction.mem_orbit_iff.mpr ⟨γ⁻¹, by
        change γ⁻¹ • (γ • q.1) = q.1
        simp⟩) p.2

structure Realization (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U) where
  component : X F ζ hζ U → Fin A.componentCount
  lift : X F ζ hζ U → KPFiniteCuspAtlas.SymmetricSpace F
  measurable_component : Measurable component
  measurable_lift : Measurable lift
  lift_formula : ∀ x, KPFiniteCuspAtlas.componentMap F ζ hζ U
    (A.representative (component x))
    (KPCuspSiegel.projection F _ (lift x)) = x
  lift_in_domain : ∀ᵐ x ∂quotientMeasure F ζ hζ hF U A,
    lift x ∈ (A.cuspAtlas (component x)).fundamentalDomain
  free_ae : ∀ᵐ x ∂quotientMeasure F ζ hζ hF U A,
    ∀ γ : KPCuspGenuineMonodromy.Component F ζ hζ U
      (A.representative (component x)),
      (γ : KPCuspArithmetic.PGL2 F) • lift x = lift x → γ = 1

  representative : KPFiniteCuspAtlas.genuineScalars F ζ hζ U →ₗ[ℂ]
    (X F ζ hζ U → V F ζ hζ U)
  section_formula : ∀ s x, (representative s x : ℂ) =
    s.val (lift x, A.representative (component x))

  frame : (x : X F ζ hζ U) → V F ζ hζ U → Line F ζ hζ hF U A
  frame_formula : ∀ x a, frame x a =
    ⟨component x, Quotient.mk _ (lift x, a)⟩
  frame_base : ∀ x a, lineBase F ζ hζ hF U A (frame x a) = x
  frame_injective_ae : ∀ᵐ x ∂quotientMeasure F ζ hζ hF U A,
    Function.Injective (frame x)
  frame_surjective_ae : ∀ᵐ x ∂quotientMeasure F ζ hζ hF U A,
    ∀ l : Line F ζ hζ hF U A, lineBase F ζ hζ hF U A l = x →
      ∃ a, frame x a = l

  smooth_test_memLp : ∀ s : KPFiniteCuspAtlas.genuineScalars F ζ hζ U,
    (∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun z => s.val (z, A.representative i))) →
    HasCompactSupport (representative s) →
    MemLp (representative s) 2 (quotientMeasure F ζ hζ hF U A)

abbrev H (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U) :=
  Lp (V F ζ hζ U) 2 (quotientMeasure F ζ hζ hF U A)

abbrev HK (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U) (K : Set (X F ζ hζ U)) :=
  Lp (V F ζ hζ U) 2 ((quotientMeasure F ζ hζ hF U A).restrict K)

def core (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (M : Realization F ζ hζ hF U A) : Set (H F ζ hζ hF U A) :=
  {v | ∃ s : KPFiniteCuspAtlas.genuineScalars F ζ hζ U,
    (∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun z => s.val (z, A.representative i))) ∧
    HasCompactSupport (M.representative s) ∧
    (v : X F ζ hζ U → V F ζ hζ U) =ᵐ[quotientMeasure F ζ hζ hF U A]
      M.representative s}

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

def cube (n : ℕ) (a : ℝ) : Set (E n) := {x | ∀ j, -a ≤ x j ∧ x j ≤ a}

structure Chart (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U) where
  n : ℕ
  positive_n : 0 < n
  dimension : n = 3 * KPCuspLogShape.dimension F
  a : ℝ
  positive_a : 0 < a
  radius : ℝ
  positive_radius : 0 < radius
  closed_ball_in_cube : closure (Metric.ball (0 : E n) radius) ⊆ interior (cube n a)
  component : Fin A.componentCount
  center : KPFiniteCuspAtlas.SymmetricSpace F
  finite_stabilizer : Fintype (MulAction.stabilizer
    (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative component)) center)
  orthogonal : MulAction.stabilizer
    (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative component)) center →*
      (E n ≃ₗᵢ[ℝ] E n)
  extendedDomain : Set (E n)
  open_extendedDomain : IsOpen extendedDomain
  closed_ball_in_extension : closure (Metric.ball (0 : E n) radius) ⊆ extendedDomain
  invariant_extension : ∀ g, orthogonal g '' extendedDomain = extendedDomain
  coordinates : E n → KPFiniteCuspAtlas.SymmetricSpace F
  coordinates_center : coordinates 0 = center
  smooth_coordinates : ContDiffOn ℝ (⊤ : ℕ∞) coordinates extendedDomain
  coordinates_embedding : Topology.IsEmbedding (Set.restrict extendedDomain coordinates)
  coordinates_open : IsOpen (coordinates '' extendedDomain)
  smooth_inverse : ∃ inv : KPFiniteCuspAtlas.SymmetricSpace F → E n,
    ContDiffOn ℝ (⊤ : ℕ∞) inv (coordinates '' extendedDomain) ∧
    (∀ x ∈ extendedDomain, inv (coordinates x) = x)
  equivariance : ∀ g x, x ∈ extendedDomain →
    coordinates (orthogonal g x) =
      ((g.val : KPCuspArithmetic.PGL2 F) • coordinates x)

  separated : ∀ γ : KPCuspGenuineMonodromy.Component F ζ hζ U
      (A.representative component), ∀ x y,
    x ∈ extendedDomain → y ∈ extendedDomain →
    (γ : KPCuspArithmetic.PGL2 F) • coordinates x = coordinates y →
      γ ∈ MulAction.stabilizer _ center
  weight : E n → ℝ
  smooth_weight : ContDiffOn ℝ (⊤ : ℕ∞) weight extendedDomain
  invariant_weight : ∀ g x, x ∈ extendedDomain → weight (orthogonal g x) = weight x
  lower : ℝ
  upper : ℝ
  positive_lower : 0 < lower
  finite_bounds : ∀ x ∈ closure (Metric.ball (0 : E n) radius),
    lower ≤ weight x ∧ weight x ≤ upper

  coordinate_volume : Measure.map coordinates
    ((volume.restrict (Metric.ball (0 : E n) radius)).withDensity
      (fun x => ENNReal.ofReal (weight x))) =
    (KPArch.hyperbolicVolume (KPCuspLogShape.dimension F)).restrict
      (coordinates '' Metric.ball (0 : E n) radius)

attribute [instance] Chart.finite_stabilizer

abbrev Chart.G {A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U}
    (C : Chart F ζ hζ hF U A) :=
  MulAction.stabilizer (KPCuspGenuineMonodromy.Component F ζ hζ U
    (A.representative C.component)) C.center

def Chart.rho {A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U}
    (C : Chart F ζ hζ hF U A) : C.G F ζ hζ hF U →* ℂˣ :=
  (KPCuspGenuineMonodromy.chi F ζ hζ).comp
    ((A.line C.component).rho.comp (MulAction.stabilizer _ C.center).subtype)

def Chart.toBase {A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U}
    (C : Chart F ζ hζ hF U A) (x : E C.n) : X F ζ hζ U :=
  KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative C.component)
    (KPCuspSiegel.projection F _ (C.coordinates x))

def Chart.toLine {A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U}
    (C : Chart F ζ hζ hF U A) (x : E C.n) (a : V F ζ hζ U) :
    Line F ζ hζ hF U A :=
  ⟨C.component, Quotient.mk _ (C.coordinates x, a)⟩

def Chart.lineRelation {A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U}
    (C : Chart F ζ hζ hF U A) :
    Setoid (Metric.ball (0 : E C.n) C.radius × V F ζ hζ U) :=
  Setoid.ker (fun p => C.toLine F ζ hζ hF U p.1.val p.2)

def Chart.O {A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U}
    (C : Chart F ζ hζ hF U A) : Set (X F ζ hζ U) :=
  C.toBase F ζ hζ hF U '' Metric.ball 0 C.radius

def Chart.relation {A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U}
    (C : Chart F ζ hζ hF U A) : Setoid (Metric.ball (0 : E C.n) C.radius) :=
  Setoid.ker (fun x => C.toBase F ζ hζ hF U x.val)

def Chart.average {A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U}
    (C : Chart F ζ hζ hF U A) (f : E C.n → ℂ) : E C.n → ℂ :=
  (Metric.ball 0 C.radius).indicator (fun x =>
    (Fintype.card (C.G F ζ hζ hF U) : ℂ)⁻¹ *
      ∑ g : C.G F ζ hζ hF U, ((C.rho F ζ hζ hF U g)⁻¹ : ℂˣ) *
        f (C.orthogonal g x))

def Chart.metricMatrix {A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U}
    (C : Chart F ζ hζ hF U A) (x : E C.n) : Matrix (Fin C.n) (Fin C.n) ℝ :=
  fun j k =>
    (KPArch.metric (KPCuspLogShape.dimension F) (C.coordinates x)
      (fderiv ℝ C.coordinates x (EuclideanSpace.single j 1 + EuclideanSpace.single k 1)) -
    KPArch.metric (KPCuspLogShape.dimension F) (C.coordinates x)
      (fderiv ℝ C.coordinates x (EuclideanSpace.single j 1)) -
    KPArch.metric (KPCuspLogShape.dimension F) (C.coordinates x)
      (fderiv ℝ C.coordinates x (EuclideanSpace.single k 1))) / 2

def Chart.energyMatrix {A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U}
    (C : Chart F ζ hζ hF U A) (x : E C.n) : Matrix (Fin C.n) (Fin C.n) ℝ :=
  (C.metricMatrix F ζ hζ hF U x)⁻¹

structure FiniteCutoffs (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (K : Set (X F ζ hζ U)) where
  count : ℕ
  empty_case : K = ∅ → count = 0
  chart : Fin count → Chart F ζ hζ hF U A

  chart_measure : ∀ i, Measure.map ((chart i).toBase F ζ hζ hF U)
    ((Fintype.card ((chart i).G F ζ hζ hF U) : ℝ≥0∞)⁻¹ •
      (volume.restrict (Metric.ball 0 (chart i).radius)).withDensity
        (fun x => ENNReal.ofReal ((chart i).weight x))) =
    (quotientMeasure F ζ hζ hF U A).restrict ((chart i).O F ζ hζ hF U)
  ellipticity : Fin count → ℝ
  positive_ellipticity : ∀ i, 0 < ellipticity i
  uniform_ellipticity : ∀ i x, x ∈ closure (Metric.ball (0 : E (chart i).n) (chart i).radius) →
    ∀ ξ : E (chart i).n,
      ellipticity i * ‖ξ‖ ^ 2 ≤
        ∑ j, ∑ k, (chart i).energyMatrix F ζ hζ hF U x j k * ξ j * ξ k
  phi : Fin count → X F ζ hζ U → ℝ
  nonnegative_phi : ∀ i x, 0 ≤ phi i x
  compact_phi : ∀ i, HasCompactSupport (phi i)
  support_phi : ∀ i, tsupport (phi i) ⊆ (chart i).O F ζ hζ hF U
  smooth_phi : ∀ i j, ContDiff ℝ (⊤ : ℕ∞)
    (fun z => phi i (KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative j)
      (KPCuspSiegel.projection F _ z)))
  neighborhood : Set (X F ζ hζ U)
  open_neighborhood : IsOpen neighborhood
  covers_compact : K ⊆ neighborhood
  partition : ∀ x ∈ neighborhood, ∑ i, phi i x = 1

  cutoff : ∀ i, E (chart i).n → ℝ
  cutoff_formula : ∀ i, cutoff i =
    (Metric.ball 0 (chart i).radius).indicator
      (fun x => phi i ((chart i).toBase F ζ hζ hF U x))
  smooth_cutoff : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (cutoff i)
  compact_cutoff : ∀ i, HasCompactSupport (cutoff i)
  support_cutoff : ∀ i, tsupport (cutoff i) ⊆ Metric.ball 0 (chart i).radius
  invariant_cutoff : ∀ i (g : (chart i).G F ζ hζ hF U) x,
    cutoff i ((chart i).orthogonal g x) = cutoff i x

structure FrameComparison (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (M : Realization F ζ hζ hF U A) {K : Set (X F ζ hζ U)}
    (C : FiniteCutoffs F ζ hζ hF U A K) where
  phase : ∀ i, E (C.chart i).n → ℂˣ
  measurable_phase : ∀ i, Measurable (phase i)
  unitary_phase : ∀ i x, ‖(phase i x : ℂ)‖ = 1
  frame_comparison : ∀ i (s : KPFiniteCuspAtlas.genuineScalars F ζ hζ U),
    ∀ᵐ x ∂volume.restrict (Metric.ball 0 (C.chart i).radius),
      s.val ((C.chart i).coordinates x, A.representative (C.chart i).component) =
        (phase i x : ℂ) * (M.representative s ((C.chart i).toBase F ζ hζ hF U x) : ℂ)
  phase_equivariance : ∀ i (g : (C.chart i).G F ζ hζ hF U),
    ∀ᵐ x ∂volume.restrict (Metric.ball 0 (C.chart i).radius),
      (phase i ((C.chart i).orthogonal g x) : ℂ) =
        ((C.chart i).rho F ζ hζ hF U g : ℂ) * (phase i x : ℂ)
  phase_frame : ∀ i,
    ∀ᵐ x ∂volume.restrict (Metric.ball 0 (C.chart i).radius),
      ∀ a : V F ζ hζ U,
        (C.chart i).toLine F ζ hζ hF U x ((phase i x : ℂ) • a) =
          M.frame ((C.chart i).toBase F ζ hζ hF U x) a

structure LocalOperators (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (M : Realization F ζ hζ hF U A) {K : Set (X F ζ hζ U)}
    (C : FiniteCutoffs F ζ hζ hF U A K)
    (P : FrameComparison F ζ hζ hF U A M C) where
  T : ∀ i, H F ζ hζ hF U A →L[ℂ]
    Lp ℂ 2 (volume.restrict (cube (C.chart i).n (C.chart i).a))
  T_formula : ∀ i v,
    T i v =ᵐ[volume.restrict (cube (C.chart i).n (C.chart i).a)]
      (Metric.ball 0 (C.chart i).radius).indicator (fun x =>
        (C.phi i ((C.chart i).toBase F ζ hζ hF U x) : ℂ) * (P.phase i x : ℂ) *
          (v ((C.chart i).toBase F ζ hζ hF U x) : ℂ))
  R : ∀ i, Lp ℂ 2 (volume.restrict (cube (C.chart i).n (C.chart i).a)) →L[ℂ]
    HK F ζ hζ hF U A K

  R_formula : ∀ i f,
    ∀ᵐ x ∂volume.restrict (Metric.ball 0 (C.chart i).radius),
      (C.chart i).toBase F ζ hζ hF U x ∈ K →
      R i f ((C.chart i).toBase F ζ hζ hF U x) =
        (V F ζ hζ U).orthogonalProjectionOnto
          (((P.phase i x)⁻¹ : ℂˣ) * (C.chart i).average F ζ hζ hF U f x)
  R_zero_extension : ∀ i f,
    ∀ᵐ x ∂(quotientMeasure F ζ hζ hF U A).restrict K,
      x ∉ (C.chart i).O F ζ hζ hF U → R i f x = 0
  smooth_core_image : ∀ i v, v ∈ core F ζ hζ hF U A M →
    ∃ f : E (C.chart i).n → ℂ,
      ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧
      tsupport f ⊆ interior (cube (C.chart i).n (C.chart i).a) ∧
      T i v =ᵐ[volume.restrict (cube (C.chart i).n (C.chart i).a)] f

end DedekindZetaZeroFree.CoreChartLocalizers

end

end

-- Begin source: DedekindZetaZeroFree.Geometry.ArithmeticQuotients.LocalCharts.FiniteIsotropyQuotientMeasure
section






noncomputable section
open scoped Classical ENNReal Pointwise
open MeasureTheory Topology

namespace DedekindZetaZeroFree.CoreChartLocalizers.CutoffConstruction

private theorem coset_param_bijective {G : Type*} [Group G] (H : Subgroup G) :
 Function.Bijective (fun p : (G ⧸ H) × H => p.1.out * p.2.val) := by
 constructor
 · rintro ⟨q,h⟩ ⟨r,k⟩ he
   have hq : (q.out * h.val : G ⧸ H) = q := by
     rw [← Quotient.out_eq' q]; exact QuotientGroup.eq.mpr (by simpa using h.property)
   have hr : (r.out * k.val : G ⧸ H) = r := by
     rw [← Quotient.out_eq' r]; exact QuotientGroup.eq.mpr (by simpa using k.property)
   have hqr : q = r := hq.symm.trans ((congrArg (fun g : G => (g : G ⧸ H)) he).trans hr)
   subst r
   have hhk : h = k := Subtype.ext (mul_left_cancel he)
   subst k; rfl
 · intro g
   let q : G ⧸ H := g
   have hg : q.out⁻¹ * g ∈ H := QuotientGroup.eq.mp (Quotient.out_eq' q)
   exact ⟨(q, ⟨q.out⁻¹ * g,hg⟩), by simp⟩

private theorem local_measure_card {G X : Type*} [Group G] [Countable G]
 [MeasurableSpace X] [MulAction G X] [MeasurableConstSMul G X]
 (μ : Measure X) [SMulInvariantMeasure G X μ]
 (H : Subgroup G) [Fintype H] (D T : Set X)
 (hD : MeasurableSet D) (hT : MeasurableSet T)
 (hFD : IsFundamentalDomain G D μ)
 (hinv : ∀ h : H, (h.val : G) • T = T)
 (hsep : ∀ g : G, ∀ x ∈ T, g • x ∈ T → g ∈ H) :
 μ T = (Fintype.card H : ℝ≥0∞) * μ ((⋃ g : G, g • T) ∩ D) := by
 letI : Countable (G ⧸ H) := Function.Surjective.countable Quotient.mk''_surjective
 let e : (G ⧸ H) × H ≃ G := Equiv.ofBijective _ (coset_param_bijective H)
 have he (q : G ⧸ H) (h : H) : e (q,h) = q.out * h.val := rfl
 have hi : (⋃ g : G, g • T) = ⋃ q : G ⧸ H, q.out • T := by
   apply Set.Subset.antisymm
   · intro x hx
     obtain ⟨g,hg⟩ := Set.mem_iUnion.mp hx
     obtain ⟨⟨q,h⟩,rfl⟩ := e.surjective g
     rw [he, mul_smul, hinv] at hg
     exact Set.mem_iUnion.mpr ⟨q,hg⟩
   · exact Set.iUnion_subset fun q => Set.subset_iUnion (fun g : G => g • T) q.out
 have hd : Pairwise (Function.onFun Disjoint (fun q : G ⧸ H => q.out • T ∩ D)) := by
   intro q r hqr
   apply Set.disjoint_left.mpr
   rintro x ⟨hx,_⟩ ⟨hy,_⟩
   obtain ⟨a,ha,heqa⟩ := hx
   obtain ⟨b,hb,heqb⟩ := hy
   change q.out • a = x at heqa
   change r.out • b = x at heqb
   have hab : (r.out⁻¹ * q.out) • a = b := by
     rw [mul_smul, heqa, ← heqb, inv_smul_smul]
   have hmem := hsep (r.out⁻¹ * q.out) a ha (hab ▸ hb)
   have heq : r = q := by
     rw [← Quotient.out_eq' r, ← Quotient.out_eq' q]
     exact QuotientGroup.eq.mpr hmem
   exact hqr heq.symm
 calc
  μ T = ∑' g : G, μ (g • T ∩ D) := hFD.measure_eq_tsum T
  _ = ∑' p : (G ⧸ H) × H, μ (e p • T ∩ D) := (e.tsum_eq _).symm
  _ = ∑' q : G ⧸ H, ∑' h : H, μ (q.out • T ∩ D) := by
    rw [ENNReal.tsum_prod']; congr 1; ext q; congr 1; ext h
    rw [he, mul_smul, hinv]
  _ = (Fintype.card H : ℝ≥0∞) * ∑' q : G ⧸ H, μ (q.out • T ∩ D) := by
    simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [ENNReal.tsum_mul_left]
  _ = (Fintype.card H : ℝ≥0∞) * μ ((⋃ g : G, g • T) ∩ D) := by
    rw [hi, Set.iUnion_inter, measure_iUnion hd (fun q => (hT.const_smul q.out).inter hD)]

private theorem local_quotient_card {G X : Type*} [Group G] [Countable G]
 [MeasurableSpace X] [MulAction G X] [MeasurableConstSMul G X]
 (μ : Measure X) [SMulInvariantMeasure G X μ]
 (H : Subgroup G) [Fintype H] (D S : Set X)
 (hD : MeasurableSet D) (hS : MeasurableSet S)
 (hFD : IsFundamentalDomain G D μ)
 (hinv : ∀ h : H, (h.val : G) • S = S)
 (hsep : ∀ g : G, ∀ x ∈ S, g • x ∈ S → g ∈ H) :
 Measure.map (Quotient.mk (MulAction.orbitRel G X))
   ((Fintype.card H : ℝ≥0∞)⁻¹ • μ.restrict S) =
 (Measure.map (Quotient.mk (MulAction.orbitRel G X)) (μ.restrict D)).restrict
   ((Quotient.mk (MulAction.orbitRel G X)) '' S) := by
 let π := Quotient.mk (MulAction.orbitRel G X)
 have hp : Measurable π := measurable_quotient_mk''
 have hpre : π ⁻¹' (π '' S) = ⋃ g : G, g • S := by
   ext x; constructor
   · rintro ⟨y,hy,he⟩
     obtain ⟨g,hg⟩ := Quotient.exact he
     change g • x = y at hg
     exact Set.mem_iUnion.mpr ⟨g⁻¹, y,hy, by simp [← hg]⟩
   · intro hx
     obtain ⟨g,y,hy,he⟩ := Set.mem_iUnion.mp hx
     refine ⟨y,hy,Quotient.sound ?_⟩
     exact ⟨g⁻¹, by change g⁻¹ • x = y; simpa only [← he, inv_smul_smul]⟩
 have hπS : MeasurableSet (π '' S) := by
   apply measurableSet_quotient.mpr
   rw [hpre]; exact .iUnion (fun g => hS.const_smul g)
 ext V hV
 rw [Measure.map_smul _ hp.aemeasurable, Measure.smul_apply,
   Measure.map_apply hp hV, Measure.restrict_apply (hp hV),
   Measure.restrict_apply hV, Measure.map_apply hp (hV.inter hπS),
   Measure.restrict_apply (hp (hV.inter hπS))]
 change (Fintype.card H : ℝ≥0∞)⁻¹ * μ (π ⁻¹' V ∩ S) = _
 have he : π ⁻¹' (V ∩ π '' S) = ⋃ g : G, g • (π ⁻¹' V ∩ S) := by
   rw [Set.preimage_inter, hpre]
   ext x; simp only [Set.mem_inter_iff, Set.mem_iUnion]
   constructor
   · rintro ⟨hx,g,y,hy,he⟩
     refine ⟨g,y,⟨?_,hy⟩,he⟩
     change π y ∈ V
     have hq : π y = π x := Quotient.sound ⟨g⁻¹, by change g⁻¹ • x = y; simpa only [← he, inv_smul_smul]⟩
     rwa [hq]
   · rintro ⟨g,y,⟨hy,hS⟩,he⟩
     refine ⟨?_,g,y,hS,he⟩
     change π x ∈ V
     have hq : π y = π x := Quotient.sound ⟨g⁻¹, by change g⁻¹ • x = y; simpa only [← he, inv_smul_smul]⟩
     rwa [← hq]
 rw [he]
 have hTinv (h : H) : (h.val : G) • (π ⁻¹' V ∩ S) = π ⁻¹' V ∩ S := by
   rw [Set.smul_set_inter, hinv]
   congr 1
   ext x; constructor
   · rintro ⟨y,hy,he⟩
     change π x ∈ V
     have hq : π y = π x := Quotient.sound ⟨h.val⁻¹, by change h.val⁻¹ • x = y; simpa only [← he, inv_smul_smul]⟩
     rwa [← hq]
   · intro hx
     refine ⟨h.val⁻¹ • x,?_,by simp⟩
     change π (h.val⁻¹ • x) ∈ V
     have hq : π x = π (h.val⁻¹ • x) := Quotient.sound ⟨h.val, by change h.val • (h.val⁻¹ • x) = x; simp⟩
     rwa [← hq]
 rw [local_measure_card μ H D (π ⁻¹' V ∩ S) hD ((hp hV).inter hS) hFD hTinv
   (fun g x hx hg => hsep g x hx.2 hg.2)]
 rw [← mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero)
   (by simp), one_mul]

theorem finite_isotropy_quotient_measure {G X : Type*} [Group G] [Countable G]
 [MeasurableSpace X] [MulAction G X] [MeasurableConstSMul G X]
 (μ : Measure X) [SMulInvariantMeasure G X μ]
 (H : Subgroup G) [Fintype H] (D S : Set X)
 (hD : MeasurableSet D) (hS : MeasurableSet S)
 (hFD : IsFundamentalDomain G D μ)
 (hinv : ∀ h : H, (h.val : G) • S = S)
 (hsep : ∀ g : G, ∀ x ∈ S, g • x ∈ S → g ∈ H) :
 Measure.map (Quotient.mk (MulAction.orbitRel G X))
   ((Fintype.card H : ℝ≥0∞)⁻¹ • μ.restrict S) =
 (Measure.map (Quotient.mk (MulAction.orbitRel G X)) (μ.restrict D)).restrict
   ((Quotient.mk (MulAction.orbitRel G X)) '' S) := by
  exact local_quotient_card μ H D S hD hS hFD hinv hsep

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
variable (U : CompactOpenLevel (KPFiniteCuspAtlas.FiniteCover F ζ hζ))

theorem chart_quotient_measure (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (C : Chart F ζ hζ hF U A) :
    Measure.map (C.toBase F ζ hζ hF U)
      ((Fintype.card (C.G F ζ hζ hF U) : ℝ≥0∞)⁻¹ •
        (volume.restrict (Metric.ball 0 C.radius)).withDensity
          (fun x => ENNReal.ofReal (C.weight x))) =
      (quotientMeasure F ζ hζ hF U A).restrict (C.O F ζ hζ hF U) := by
  letI : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ) (M := F)
  letI : Countable (Matrix (Fin 2) (Fin 2) F) := by
    change Countable (Fin 2 → Fin 2 → F); infer_instance
  letI : Countable (Matrix.GeneralLinearGroup (Fin 2) F) :=
    Function.Injective.countable Units.val_injective
  letI : Countable (KPCuspArithmetic.PGL2 F) :=
    Function.Surjective.countable Matrix.ProjGenLinGroup.mk_surjective
  let Γ := KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative C.component)
  let μ := KPArch.hyperbolicVolume (KPCuspLogShape.dimension F)
  let S := C.coordinates '' Metric.ball 0 C.radius
  let j := KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative C.component)
  let π := KPCuspSiegel.projection F Γ
  have hct : Topology.IsOpenEmbedding j := by
    have hj : j = A.components ∘ Sigma.mk C.component := by
      funext x; exact (A.components_formula C.component x).symm
    rw [hj]; exact A.components.isOpenEmbedding.comp IsOpenEmbedding.sigmaMk
  letI : OpensMeasurableSpace (KPCuspSiegel.OrbitQuotient F Γ) := ⟨by
    exact MeasurableSpace.generateFrom_le (fun s hs =>
      measurableSet_quotient.mpr ((hs.preimage (show Continuous π from continuous_quotient_mk')).measurableSet))⟩
  letI : BorelSpace (X F ζ hζ U) := ⟨rfl⟩
  have hjm : Measurable (j : _ → X F ζ hζ U) := hct.continuous.measurable
  have hπm : Measurable π := measurable_quotient_mk''
  have hS : IsOpen S := by
    let f := Set.restrict C.extendedDomain C.coordinates
    have hf : IsOpenEmbedding f := ⟨C.coordinates_embedding, by
      change IsOpen (Set.range (C.extendedDomain.domRestrict C.coordinates))
      rw [Set.range_domRestrict]; exact C.coordinates_open⟩
    have hball : Metric.ball (0 : E C.n) C.radius ⊆ C.extendedDomain :=
      Set.Subset.trans subset_closure C.closed_ball_in_extension
    have hi : S = f '' (Subtype.val ⁻¹' Metric.ball 0 C.radius) := by
      ext z; constructor
      · rintro ⟨x,hx,rfl⟩; exact ⟨⟨x,hball hx⟩,hx,rfl⟩
      · rintro ⟨x,hx,rfl⟩; exact ⟨x.val,hx,rfl⟩
    rw [hi]; exact hf.isOpenMap _ (Metric.isOpen_ball.preimage continuous_subtype_val)
  have hball : Metric.ball (0 : E C.n) C.radius ⊆ C.extendedDomain :=
    Set.Subset.trans subset_closure C.closed_ball_in_extension
  letI : MeasurableConstSMul Γ (KPFiniteCuspAtlas.SymmetricSpace F) :=
    ⟨fun g => (KPFiniteAdelicCuspEnds.arch_smul_measurePreserving F g.val).measurable⟩
  letI : ContinuousConstSMul Γ (KPFiniteCuspAtlas.SymmetricSpace F) :=
    ⟨fun g => (KPCuspCharts.projectiveHomeomorph F g.val).continuous⟩
  letI : SMulInvariantMeasure Γ (KPFiniteCuspAtlas.SymmetricSpace F) μ := by
    constructor; intro g s hs
    have hp := KPFiniteAdelicCuspEnds.arch_smul_measurePreserving F g.val
    change (KPArch.hyperbolicVolume _) ((fun z => g.val • z) ⁻¹' s) = _
    rw [← Measure.map_apply hp.measurable hs, hp.map_eq]
  have hSinv (g : C.G F ζ hζ hF U) : (g.val : Γ) • S = S := by
    have hgball (x : E C.n) : C.orthogonal g x ∈ Metric.ball 0 C.radius ↔ x ∈ Metric.ball 0 C.radius := by
      simp only [Metric.mem_ball, dist_zero_right, (C.orthogonal g).norm_map]
    apply Set.Subset.antisymm
    · rintro z ⟨y,⟨x,hx,rfl⟩,he⟩
      exact ⟨C.orthogonal g x, (hgball x).mpr hx, (C.equivariance g x (hball hx)).trans he⟩
    · rintro z ⟨x,hx,rfl⟩
      refine ⟨C.coordinates (C.orthogonal g⁻¹ x), ⟨C.orthogonal g⁻¹ x,?_,rfl⟩,?_⟩
      · simpa only [Metric.mem_ball, dist_zero_right, (C.orthogonal g⁻¹).norm_map] using hx
      · change (g.val.val : KPCuspArithmetic.PGL2 F) • C.coordinates (C.orthogonal g⁻¹ x) = _
        rw [← C.equivariance g _ (hball (by simpa only [Metric.mem_ball, dist_zero_right,
            (C.orthogonal g⁻¹).norm_map] using hx))]
        rw [map_inv]
        change C.coordinates ((C.orthogonal g) ((C.orthogonal g).symm x)) = _
        rw [LinearIsometryEquiv.apply_symm_apply]
  have hsep (g : Γ) (z : KPFiniteCuspAtlas.SymmetricSpace F) (hz : z ∈ S)
     (hg : g • z ∈ S) : g ∈ C.G F ζ hζ hF U := by
    obtain ⟨x,hx,rfl⟩ := hz
    obtain ⟨y,hy,he⟩ := hg
    exact C.separated g x y (hball hx) (hball hy) he.symm
  have hl := local_quotient_card μ (C.G F ζ hζ hF U)
    (A.cuspAtlas C.component).fundamentalDomain S
    (A.cuspAtlas C.component).measurable_fundamentalDomain hS.measurableSet
    (A.cuspAtlas C.component).isFundamentalDomain hSinv hsep
  have hπopen : IsOpen (π '' S) := isOpenMap_quotient_mk'_mul S hS
  have hO : IsOpen (C.O F ζ hζ hF U) := by
    change IsOpen ((j ∘ π ∘ C.coordinates) '' Metric.ball 0 C.radius)
    rw [Set.image_comp, Set.image_comp]; exact hct.isOpenMap _ hπopen
  let ν := (volume.restrict (Metric.ball (0 : E C.n) C.radius)).withDensity
    (fun x => ENNReal.ofReal (C.weight x))
  have hcoord : AEMeasurable C.coordinates ν :=
    (C.smooth_coordinates.continuousOn.mono hball).aemeasurable Metric.isOpen_ball.measurableSet
      |>.mono_ac (withDensity_absolutelyContinuous _ _)
  have hb : C.toBase F ζ hζ hF U = j ∘ π ∘ C.coordinates := rfl
  have hcomp : AEMeasurable (j ∘ π ∘ C.coordinates) ν :=
    ((hjm.comp hπm).aemeasurable).comp_aemeasurable hcoord
  rw [hb, Measure.map_smul _ hcomp]
  rw [← Function.comp_assoc]
  rw [← AEMeasurable.map_map_of_aemeasurable (hjm.comp hπm).aemeasurable hcoord,
    C.coordinate_volume, ← Measure.map_map hjm hπm,
    ← Measure.map_smul _ hjm.aemeasurable,
    ← Measure.map_smul _ hπm.aemeasurable]
  change Measure.map j (Measure.map π ((Fintype.card (C.G F ζ hζ hF U) : ℝ≥0∞)⁻¹ • μ.restrict S)) = _
  change Measure.map π ((Fintype.card (C.G F ζ hζ hF U) : ℝ≥0∞)⁻¹ • μ.restrict S) =
    (KPFiniteCuspAtlas.quotientVolume F Γ (A.cuspAtlas C.component).fundamentalDomain).restrict (π '' S) at hl
  rw [hl]
  have hOeq : C.O F ζ hζ hF U = j '' (π '' S) := by
    change (j ∘ π ∘ C.coordinates) '' Metric.ball 0 C.radius = _
    rw [Set.image_comp, Set.image_comp]
  have hpre : j ⁻¹' C.O F ζ hζ hF U = π '' S := by
    rw [hOeq, Set.preimage_image_eq _ hct.injective]
  have hjall (i : Fin A.componentCount) : Measurable
     (KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative i) : _ → X F ζ hζ U) := by
    apply measurable_from_quotient.mpr
    have hi : KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative i) =
        A.components ∘ Sigma.mk i := by
      funext x; exact (A.components_formula i x).symm
    rw [hi]
    exact ((A.components.continuous.comp continuous_sigmaMk).comp continuous_quotient_mk').measurable
  ext V hV
  rw [Measure.map_apply hjm hV, Measure.restrict_apply (hjm hV),
    Measure.restrict_apply hV]
  unfold quotientMeasure
  rw [Measure.finsetSum_apply]
  rw [Finset.sum_eq_single C.component]
  · rw [Measure.map_apply hjm (hV.inter hO.measurableSet),
      Set.preimage_inter, hpre]
  · intro i hi hne
    rw [Measure.map_apply (hjall i) (hV.inter hO.measurableSet)]
    have hempty : (KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative i)) ⁻¹' (V ∩ C.O F ζ hζ hF U) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨y,hy,he⟩ := hx.2
      have h := A.components.injective (a₁ := ⟨C.component,π (C.coordinates y)⟩) (a₂ := ⟨i,x⟩)
        (by rw [A.components_formula, A.components_formula]; exact he)
      exact hne (congrArg Sigma.fst h).symm
    rw [hempty, measure_empty]
  · simp

end DedekindZetaZeroFree.CoreChartLocalizers.CutoffConstruction

end

end

-- Begin source: DedekindZetaZeroFree.Geometry.ArithmeticQuotients.HausdorffTopology
section






noncomputable section
open scoped Classical ENNReal
open MeasureTheory Topology

namespace DedekindZetaZeroFree.CoreChartLocalizers

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
variable (U : CompactOpenLevel (KPFiniteCuspAtlas.FiniteCover F ζ hζ))

theorem quotient_hausdorff (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U) :
    T2Space (X F ζ hζ U) := by
  letI := KPFiniteAdelicCuspEnds.canonicalAction_continuousConstSMul F
  letI (i : Fin A.componentCount) : ContinuousConstSMul
      (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative i))
      (KPFiniteCuspAtlas.SymmetricSpace F) :=
    ⟨fun γ => continuous_const_smul (γ : KPCuspArithmetic.PGL2 F)⟩
  letI (i : Fin A.componentCount) : ProperlyDiscontinuousSMul
      (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative i))
      (KPFiniteCuspAtlas.SymmetricSpace F) :=
    KPFiniteAdelicCuspEnds.FundamentalDomainGeometry.arithmeticStabilizer_properlyDiscontinuous_of_compact
      F hF _ (KPCuspGenuineMonodromy.finiteBase_level_compact F ζ hζ U) _
  exact A.components.symm.isEmbedding.t2Space

end DedekindZetaZeroFree.CoreChartLocalizers

end

end

-- Begin source: DedekindZetaZeroFree.Geometry.ArithmeticQuotients.LocalCharts.NormalChartsAndHyperbolicDensity
section







noncomputable section
open scoped Classical ENNReal
open MeasureTheory Topology

namespace DedekindZetaZeroFree.CoreChartLocalizers.CutoffConstruction

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
variable (U : CompactOpenLevel (KPFiniteCuspAtlas.FiniteCover F ζ hζ))

private theorem invariant_neighborhood {G T : Type*} [Group G] [TopologicalSpace T]
    [MulAction G T] [ContinuousConstSMul G T] [T2Space T] [LocallyCompactSpace T]
    [ProperlyDiscontinuousSMul G T] (p : T) :
    ∃ V : Set T, IsOpen V ∧ p ∈ V ∧
      (∀ g : MulAction.stabilizer G p, (fun x => (g.val : G) • x) '' V = V) ∧
      (∀ g : G, ∀ x ∈ V, ∀ y ∈ V, g • x = y → g ∈ MulAction.stabilizer G p) := by
  letI : Finite (MulAction.stabilizer G p) :=
    (ProperlyDiscontinuousSMul.finite_stabilizer (Γ := G) p).to_subtype
  letI := Fintype.ofFinite (MulAction.stabilizer G p)
  obtain ⟨W, hW, hsep⟩ := ProperlyDiscontinuousSMul.exists_nhds_disjoint_image G p
  obtain ⟨W₀, hsub, hopen, hp⟩ := mem_nhds_iff.mp hW
  let V := ⋂ g : MulAction.stabilizer G p, (fun x => (g.val : G) • x) ⁻¹' W₀
  have hvopen : IsOpen V := isOpen_iInter_of_finite fun g =>
    hopen.preimage (continuous_const_smul (g.val : G))
  have hpv : p ∈ V := by
    apply Set.mem_iInter.mpr
    intro g
    change (g.val : G) • p ∈ W₀
    simpa only [MulAction.mem_stabilizer_iff.mp g.property] using hp
  have hvsub : V ⊆ W := by
    intro x hx
    apply hsub
    have hh := Set.mem_iInter.mp hx (1 : MulAction.stabilizer G p)
    simpa using hh
  refine ⟨V, hvopen, hpv, ?_, ?_⟩
  · intro g
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      apply Set.mem_iInter.mpr
      intro h
      change (h.val : G) • ((g.val : G) • y) ∈ W₀
      simpa only [Set.mem_preimage, Subgroup.coe_mul, Subgroup.coe_inv, ← mul_smul] using Set.mem_iInter.mp hy (h * g)
    · intro hx
      refine ⟨(g.val : G)⁻¹ • x, ?_, smul_inv_smul _ _⟩
      apply Set.mem_iInter.mpr
      intro h
      change (h.val : G) • ((g.val : G)⁻¹ • x) ∈ W₀
      simpa only [Set.mem_preimage, Subgroup.coe_mul, Subgroup.coe_inv, ← mul_smul] using Set.mem_iInter.mp hx (h * g⁻¹)
  · intro g x hx y hy hxy
    apply MulAction.mem_stabilizer_iff.mpr
    by_contra hnot
    have hd := hsep g hnot
    have : y ∈ (fun x => g • x) '' W ∩ W :=
      ⟨⟨x, hvsub hx, hxy⟩, hvsub hy⟩
    exact Set.disjoint_left.mp hd this.1 this.2

include hF in

theorem component_invariant_separated_neighborhood
    (g : KPFiniteCuspAtlas.FiniteCover F ζ hζ)
    (p : KPFiniteCuspAtlas.SymmetricSpace F) :
    ∃ V : Set (KPFiniteCuspAtlas.SymmetricSpace F), IsOpen V ∧ p ∈ V ∧
      (∀ h : MulAction.stabilizer (KPCuspGenuineMonodromy.Component F ζ hζ U g) p,
        (fun x => (h.val : KPCuspArithmetic.PGL2 F) • x) '' V = V) ∧
      (∀ γ : KPCuspGenuineMonodromy.Component F ζ hζ U g,
        ∀ x ∈ V, ∀ y ∈ V, (γ : KPCuspArithmetic.PGL2 F) • x = y →
          γ ∈ MulAction.stabilizer _ p) := by
  letI : ContinuousConstSMul (KPCuspGenuineMonodromy.Component F ζ hζ U g)
      (KPArch.Space (KPCuspLogShape.dimension F)) :=
    ⟨fun γ => KPCuspSiegel.continuous_action F γ.val⟩
  letI : ProperlyDiscontinuousSMul (KPCuspGenuineMonodromy.Component F ζ hζ U g)
      (KPArch.Space (KPCuspLogShape.dimension F)) :=
    KPFiniteAdelicCuspEnds.FundamentalDomainGeometry.arithmeticStabilizer_properlyDiscontinuous_of_compact
      F hF _ (KPCuspGenuineMonodromy.finiteBase_level_compact F ζ hζ U)
      (KPCuspGenuineMonodromy.finiteBase F ζ hζ g)
  exact invariant_neighborhood (G := KPCuspGenuineMonodromy.Component F ζ hζ U g) p

theorem chart_image_open (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (C : Chart F ζ hζ hF U A) : IsOpen (C.O F ζ hζ hF U) := by
  letI : ContinuousConstSMul (KPCuspArithmetic.PGL2 F)
      (KPArch.Space (KPCuspLogShape.dimension F)) :=
    ⟨KPCuspSiegel.continuous_action F⟩
  have hball : Metric.ball (0 : E C.n) C.radius ⊆ C.extendedDomain :=
    fun _ hx => C.closed_ball_in_extension (subset_closure hx)
  have hrange : Set.range (Set.restrict C.extendedDomain C.coordinates) =
      C.coordinates '' C.extendedDomain := by
    ext y
    simp [Set.restrict]
  have hopen : IsOpenMap (Set.restrict C.extendedDomain C.coordinates) :=
    C.coordinates_embedding.isInducing.isOpenMap (hrange.symm ▸ C.coordinates_open)
  have hcoord : IsOpen (C.coordinates '' Metric.ball (0 : E C.n) C.radius) := by
    have hh := hopen (Subtype.val ⁻¹' Metric.ball (0 : E C.n) C.radius)
      (Metric.isOpen_ball.preimage continuous_subtype_val)
    convert hh using 1
    ext y
    simp only [Set.mem_image, Set.mem_preimage, Set.restrict]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨⟨v, hball hv⟩, hv, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v.val, hv, rfl⟩
  letI : ContinuousConstSMul (KPCuspGenuineMonodromy.Component F ζ hζ U
      (A.representative C.component)) (KPArch.Space (KPCuspLogShape.dimension F)) :=
    ⟨fun γ => KPCuspSiegel.continuous_action F γ.val⟩
  have hproj : IsOpenMap (KPCuspSiegel.projection F
      (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative C.component))) :=
    isOpenMap_quotient_mk'_mul
  have hcomponent : IsOpenMap (KPFiniteCuspAtlas.componentMap F ζ hζ U
      (A.representative C.component)) := by
    have hh := A.components.isOpenMap.comp
      (isOpenMap_sigmaMk (i := C.component))
    convert hh using 1
    funext q
    exact (A.components_formula C.component q).symm
  have hh := hcomponent _ (hproj _ hcoord)
  change IsOpen ((fun x => KPFiniteCuspAtlas.componentMap F ζ hζ U
    (A.representative C.component) (KPCuspSiegel.projection F _ (C.coordinates x))) ''
    Metric.ball (0 : E C.n) C.radius)
  simpa only [Set.image_image, Function.comp_def] using hh

namespace StabilizerLinearization

variable (F : Type) [Field F] [NumberField F]

lemma rational_action_contDiff (γ : KPCuspArithmetic.PGL2 F) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : KPArch.Space (KPCuspLogShape.dimension F) => γ • p) := by
  obtain ⟨B, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective γ
  have he : (fun p : KPArch.Space (KPCuspLogShape.dimension F) =>
      (Matrix.ProjGenLinGroup.mk B : KPCuspArithmetic.PGL2 F) • p) = KPCuspSiegel.glAction F B := by
    funext p
    exact KPCuspSiegel.action_mk F B p
  rw [he]
  exact (KPArch.productAction_contDiff (KPCuspLogShape.dimension F)
      (fun i => Matrix.GeneralLinearGroup.map (KPCusp.complexPlace F i).embedding B)).of_le le_top
variable (Γ : Subgroup (KPCuspArithmetic.PGL2 F))
variable (p : KPArch.Space (KPCuspLogShape.dimension F))

def stabilizerDifferential : MulAction.stabilizer Γ p →*
    (KPArch.Space (KPCuspLogShape.dimension F) →L[ℝ] KPArch.Space (KPCuspLogShape.dimension F)) where
  toFun g := fderiv ℝ (fun q => (g.val.val : KPCuspArithmetic.PGL2 F) • q) p
  map_one' := by
    simp only [OneMemClass.coe_one, Subgroup.coe_one, one_smul]
    change fderiv ℝ id p = 1
    rw [fderiv_id]
    rfl
  map_mul' g h := by
    have hg := (rational_action_contDiff F g.val.val).differentiable (by simp) (h.val.val • p)
    have hh := (rational_action_contDiff F h.val.val).differentiable (by simp) p
    have hp : (h.val.val : KPCuspArithmetic.PGL2 F) • p = p :=
      MulAction.mem_stabilizer_iff.mp h.property
    change fderiv ℝ (fun q => (g.val.val * h.val.val : KPCuspArithmetic.PGL2 F) • q) p = _
    simp only [mul_smul]
    change fderiv ℝ ((fun q => (g.val.val : KPCuspArithmetic.PGL2 F) • q) ∘
      (fun q => (h.val.val : KPCuspArithmetic.PGL2 F) • q)) p = _
    rw [fderiv_comp p hg hh, hp]
    rfl
variable [Fintype (MulAction.stabilizer Γ p)]

def averagedStabilizerCoordinates (q : KPArch.Space (KPCuspLogShape.dimension F)) :
    KPArch.Space (KPCuspLogShape.dimension F) :=
  (Fintype.card (MulAction.stabilizer Γ p) : ℝ)⁻¹ •
    ∑ g : MulAction.stabilizer Γ p,
      stabilizerDifferential F Γ p g⁻¹ ((g.val.val : KPCuspArithmetic.PGL2 F) • q - p)

lemma averagedStabilizerCoordinates_center : averagedStabilizerCoordinates F Γ p p = 0 := by
  unfold averagedStabilizerCoordinates
  have hp (g : MulAction.stabilizer Γ p) : (g.val.val : KPCuspArithmetic.PGL2 F) • p = p :=
    MulAction.mem_stabilizer_iff.mp g.property
  simp only [hp, sub_self, map_zero, Finset.sum_const_zero, smul_zero]

lemma averagedStabilizerCoordinates_smooth :
    ContDiff ℝ (⊤ : ℕ∞) (averagedStabilizerCoordinates F Γ p) := by
  apply ContDiff.const_smul
  apply ContDiff.sum
  intro g _
  exact (stabilizerDifferential F Γ p g⁻¹).contDiff.comp
    ((rational_action_contDiff F g.val.val).sub contDiff_const)

lemma averagedStabilizerCoordinates_hasFDerivAt :
    HasFDerivAt (averagedStabilizerCoordinates F Γ p)
      (ContinuousLinearMap.id ℝ (KPArch.Space (KPCuspLogShape.dimension F))) p := by
  have hh (g : MulAction.stabilizer Γ p) :
      HasFDerivAt (fun q => stabilizerDifferential F Γ p g⁻¹
          ((g.val.val : KPCuspArithmetic.PGL2 F) • q - p))
        (ContinuousLinearMap.id ℝ (KPArch.Space (KPCuspLogShape.dimension F))) p := by
    have hi := (((rational_action_contDiff F g.val.val).differentiable (by simp) p).hasFDerivAt.sub_const p)
    have hd := ((stabilizerDifferential F Γ p g⁻¹).hasFDerivAt
      (x := (g.val.val : KPCuspArithmetic.PGL2 F) • p - p)).comp p
        (f := fun q => (g.val.val : KPCuspArithmetic.PGL2 F) • q - p) hi
    have he : (stabilizerDifferential F Γ p g⁻¹).comp
        (fderiv ℝ (fun q => (g.val.val : KPCuspArithmetic.PGL2 F) • q) p) =
        ContinuousLinearMap.id ℝ (KPArch.Space (KPCuspLogShape.dimension F)) := by
      change stabilizerDifferential F Γ p g⁻¹ * stabilizerDifferential F Γ p g = 1
      simp only [← map_mul, inv_mul_cancel, map_one]
    rw [he] at hd
    exact hd
  have hs := (HasFDerivAt.sum (u := Finset.univ) (fun g _ => hh g)).const_smul
    (Fintype.card (MulAction.stabilizer Γ p) : ℝ)⁻¹
  convert hs using 1
  · funext q
    simp [averagedStabilizerCoordinates, Finset.sum_apply]
  · simp only [Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    simp [Fintype.card_ne_zero]

lemma averagedStabilizerCoordinates_equivariant
    (h : MulAction.stabilizer Γ p) (q : KPArch.Space (KPCuspLogShape.dimension F)) :
    averagedStabilizerCoordinates F Γ p ((h.val.val : KPCuspArithmetic.PGL2 F) • q) =
      stabilizerDifferential F Γ p h (averagedStabilizerCoordinates F Γ p q) := by
  unfold averagedStabilizerCoordinates
  rw [map_smul, map_sum]
  congr 1
  apply Fintype.sum_equiv (Equiv.mulRight h)
  intro g
  change stabilizerDifferential F Γ p g⁻¹ (g.val.val • (h.val.val • q) - p) =
    stabilizerDifferential F Γ p h (stabilizerDifferential F Γ p (g * h)⁻¹
      ((g * h).val.val • q - p))
  have he : h * (g * h)⁻¹ = g⁻¹ := by group
  have hd := congrArg (fun L : KPArch.Space (KPCuspLogShape.dimension F) →L[ℝ] _ =>
    L ((g.val.val * h.val.val : KPCuspArithmetic.PGL2 F) • q - p))
      ((stabilizerDifferential F Γ p).map_mul h (g * h)⁻¹)
  rw [he] at hd
  simpa only [ContinuousLinearMap.mul_apply, Subgroup.coe_mul, mul_smul] using hd

lemma averagedStabilizerCoordinates_local_inverse :
    ∃ e : OpenPartialHomeomorph (KPArch.Space (KPCuspLogShape.dimension F))
        (KPArch.Space (KPCuspLogShape.dimension F)),
      (e : _ → _) = averagedStabilizerCoordinates F Γ p ∧
      p ∈ e.source ∧ (0 : KPArch.Space (KPCuspLogShape.dimension F)) ∈ e.target ∧
      e.symm 0 = p ∧ ContDiffAt ℝ (⊤ : ℕ∞) e.symm 0 := by
  let f := averagedStabilizerCoordinates F Γ p
  have hf := (averagedStabilizerCoordinates_smooth F Γ p).contDiffAt (x := p)
  have hd : HasFDerivAt f
      (ContinuousLinearEquiv.refl ℝ (KPArch.Space (KPCuspLogShape.dimension F)) : _ →L[ℝ] _) p :=
    averagedStabilizerCoordinates_hasFDerivAt F Γ p
  have hn : (↑(⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
  let e := hf.toOpenPartialHomeomorph f hd hn
  have he : (e : _ → _) = f := hf.toOpenPartialHomeomorph_coe hd hn
  have hc : f p = 0 := averagedStabilizerCoordinates_center F Γ p
  have hp : p ∈ e.source := hf.mem_toOpenPartialHomeomorph_source hd hn
  refine ⟨e, he, hp, ?_, ?_, ?_⟩
  · simpa only [he, hc] using e.map_source hp
  · have h := e.left_inv hp
    simpa only [he, hc] using h
  · have hs := hf.to_localInverse hd hn
    change ContDiffAt ℝ (⊤ : ℕ∞) (hf.localInverse hd hn) 0
    simpa only [averagedStabilizerCoordinates_center] using hs

lemma averagedStabilizerCoordinates_smooth_local_inverse :
    ∃ e : OpenPartialHomeomorph (KPArch.Space (KPCuspLogShape.dimension F))
        (KPArch.Space (KPCuspLogShape.dimension F)),
      (e : _ → _) = averagedStabilizerCoordinates F Γ p ∧
      p ∈ e.source ∧ (0 : KPArch.Space (KPCuspLogShape.dimension F)) ∈ e.target ∧
      e.symm 0 = p ∧ ContDiffOn ℝ (⊤ : ℕ∞) e.symm e.target ∧
      (∀ q ∈ e.source, (fderiv ℝ (averagedStabilizerCoordinates F Γ p) q).IsInvertible) := by
  obtain ⟨e, he, hp, h0, hc, _⟩ := averagedStabilizerCoordinates_local_inverse F Γ p
  let f := averagedStabilizerCoordinates F Γ p
  let D := {q | (fderiv ℝ f q).IsInvertible}
  have hf := averagedStabilizerCoordinates_smooth F Γ p
  have hD : IsOpen D := ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage
    (hf.continuous_fderiv (by simp))
  have hpD : p ∈ D := by
    change (fderiv ℝ f p).IsInvertible
    rw [(averagedStabilizerCoordinates_hasFDerivAt F Γ p).fderiv]
    exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
  let e' := e.restrOpen D hD
  have he' : (e' : _ → _) = f := he
  have hp' : p ∈ e'.source := ⟨hp, hpD⟩
  have hf0 : f p = 0 := averagedStabilizerCoordinates_center F Γ p
  refine ⟨e', he', hp', ?_, ?_, ?_, ?_⟩
  · simpa only [he', hf0] using e'.map_source hp'
  · simpa only [he', hf0] using e'.left_inv hp'
  · intro q hq
    have hqD : e'.symm q ∈ D := (e'.map_target hq).2
    obtain ⟨L, hL⟩ := hqD
    apply (e'.contDiffAt_symm hq (f₀' := L) ?_ ?_).contDiffWithinAt
    · rw [he', hL]
      exact (hf.differentiable (by simp) _).hasFDerivAt
    · rw [he']
      exact hf.contDiffAt
  · intro q hq
    exact hq.2

private lemma invariant_smooth_inverse (V : Set (KPArch.Space (KPCuspLogShape.dimension F)))
    (hV : IsOpen V) (hpV : p ∈ V) :
    ∃ e : OpenPartialHomeomorph (KPArch.Space (KPCuspLogShape.dimension F))
        (KPArch.Space (KPCuspLogShape.dimension F)),
      (e : _ → _) = averagedStabilizerCoordinates F Γ p ∧
      p ∈ e.source ∧ (0 : KPArch.Space (KPCuspLogShape.dimension F)) ∈ e.target ∧
      e.symm 0 = p ∧ ContDiffOn ℝ (⊤ : ℕ∞) e.symm e.target ∧
      (∀ q ∈ e.source, (fderiv ℝ (averagedStabilizerCoordinates F Γ p) q).IsInvertible) ∧
      e.source ⊆ V ∧
      (∀ g : MulAction.stabilizer Γ p,
        (fun q => (g.val.val : KPCuspArithmetic.PGL2 F) • q) '' e.source = e.source) ∧
      (∀ g : MulAction.stabilizer Γ p,
        stabilizerDifferential F Γ p g '' e.target = e.target) ∧
      (∀ g : MulAction.stabilizer Γ p, ∀ q ∈ e.target,
        e.symm (stabilizerDifferential F Γ p g q) =
          (g.val.val : KPCuspArithmetic.PGL2 F) • e.symm q) := by
  obtain ⟨e, he, hp, h0, hc, hs, hd⟩ := averagedStabilizerCoordinates_smooth_local_inverse F Γ p
  let W := ⋂ g : MulAction.stabilizer Γ p,
    (fun q => (g.val.val : KPCuspArithmetic.PGL2 F) • q) ⁻¹' (e.source ∩ V)
  have hW : IsOpen W := isOpen_iInter_of_finite fun g =>
    (e.open_source.inter hV).preimage (rational_action_contDiff F g.val.val).continuous
  have hpW : p ∈ W := by
    apply Set.mem_iInter.mpr
    intro g
    change (g.val.val : KPCuspArithmetic.PGL2 F) • p ∈ e.source ∩ V
    have hg : (g.val.val : KPCuspArithmetic.PGL2 F) • p = p :=
      MulAction.mem_stabilizer_iff.mp g.property
    rw [hg]
    exact ⟨hp, hpV⟩
  have hWsub : W ⊆ e.source ∩ V := by
    intro q hq
    have h := Set.mem_iInter.mp hq (1 : MulAction.stabilizer Γ p)
    simpa using h
  have hWsmul (g : MulAction.stabilizer Γ p) {q} (hq : q ∈ W) :
      (g.val.val : KPCuspArithmetic.PGL2 F) • q ∈ W := by
    apply Set.mem_iInter.mpr
    intro h
    change (h.val.val : KPCuspArithmetic.PGL2 F) •
      ((g.val.val : KPCuspArithmetic.PGL2 F) • q) ∈ e.source ∩ V
    simpa only [Set.mem_preimage, Subgroup.coe_mul, ← mul_smul] using
      Set.mem_iInter.mp hq (h * g)
  let e' := e.restrOpen W hW
  have he' : (e' : _ → _) = averagedStabilizerCoordinates F Γ p := he
  have hsource : e'.source = W := Set.inter_eq_right.mpr (fun q hq => (hWsub hq).1)
  have hp' : p ∈ e'.source := hsource.symm ▸ hpW
  have hf0 := averagedStabilizerCoordinates_center F Γ p
  have hsource_smul (g : MulAction.stabilizer Γ p) {q} (hq : q ∈ e'.source) :
      (g.val.val : KPCuspArithmetic.PGL2 F) • q ∈ e'.source := by
    rw [hsource] at hq ⊢
    exact hWsmul g hq
  have htarget (q) (hq : q ∈ e'.target) : q ∈ e.target := by
    have hx := e'.map_target hq
    have h := e.map_source hx.1
    have hinv : (e' : _ → _) (e'.symm q) = q := e'.right_inv hq
    rw [← hinv]
    exact h
  have htarget_smul (g : MulAction.stabilizer Γ p) {q} (hq : q ∈ e'.target) :
      stabilizerDifferential F Γ p g q ∈ e'.target := by
    have hinv := e'.right_inv hq
    rw [he'] at hinv
    rw [← hinv, ← averagedStabilizerCoordinates_equivariant]
    exact he' ▸ e'.map_source (hsource_smul g (e'.map_target hq))
  refine ⟨e', he', hp', ?_, ?_, ?_, (fun q hq => hd q hq.1), ?_, ?_, ?_, ?_⟩
  · simpa only [he', hf0] using e'.map_source hp'
  · simpa only [he', hf0] using e'.left_inv hp'
  · exact hs.mono htarget
  · intro q hq
    exact (hWsub (hsource ▸ hq)).2
  · intro g
    ext q
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact hsource_smul g hv
    · intro hq
      refine ⟨(g.val.val : KPCuspArithmetic.PGL2 F)⁻¹ • q, ?_, smul_inv_smul _ _⟩
      exact hsource_smul g⁻¹ hq
  · intro g
    ext q
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact htarget_smul g hv
    · intro hq
      refine ⟨stabilizerDifferential F Γ p g⁻¹ q, htarget_smul g⁻¹ hq, ?_⟩
      change (stabilizerDifferential F Γ p g * stabilizerDifferential F Γ p g⁻¹) q = q
      simp only [← map_mul, mul_inv_cancel, map_one, ContinuousLinearMap.one_apply]
  · intro g q hq
    apply e'.injOn (e'.map_target (htarget_smul g hq))
      (hsource_smul g (e'.map_target hq))
    rw [e'.right_inv (htarget_smul g hq), he',
      averagedStabilizerCoordinates_equivariant]
    have hh := e'.right_inv hq
    rw [he'] at hh
    rw [hh]

def tangentFrame (d : ℕ) (p : KPArch.Space d) :
    E (3 * d) ≃L[ℝ] KPArch.Space d :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun x i =>
      (KPArch.height (p i) •
        (⟨x ((finProdFinEquiv.trans (finCongr (Nat.mul_comm d 3))) (i, 0)),
          x ((finProdFinEquiv.trans (finCongr (Nat.mul_comm d 3))) (i, 1))⟩ : ℂ),
        x ((finProdFinEquiv.trans (finCongr (Nat.mul_comm d 3))) (i, 2)))
    invFun := fun v => WithLp.toLp 2 (fun k =>
      let ik := (finProdFinEquiv.trans (finCongr (Nat.mul_comm d 3))).symm k
      if ik.2 = 0 then (KPArch.height (p ik.1))⁻¹ * (v ik.1).1.re
      else if ik.2 = 1 then (KPArch.height (p ik.1))⁻¹ * (v ik.1).1.im
      else (v ik.1).2)
    left_inv := by
      intro x
      apply PiLp.ext
      intro k
      obtain ⟨⟨i,j⟩, rfl⟩ :=
        (finProdFinEquiv.trans (finCongr (Nat.mul_comm d 3))).surjective k
      fin_cases j <;> simp [show KPArch.height (p i) ≠ 0 from Real.exp_ne_zero _, ← mul_assoc]
    right_inv := by
      intro v
      funext i
      apply Prod.ext
      · apply Complex.ext <;> simp [show KPArch.height (p i) ≠ 0 from Real.exp_ne_zero _, ← mul_assoc]
      · simp
    map_add' := by
      intro x y
      funext i
      apply Prod.ext
      · apply Complex.ext <;> simp [mul_add]
      · simp
    map_smul' := by
      intro r x
      funext i
      apply Prod.ext
      · apply Complex.ext <;> simp <;> ring
      · simp }

lemma tangentFrame_metric (d : ℕ) (p : KPArch.Space d) (x : E (3 * d)) :
    KPArch.metric d p (tangentFrame d p x) = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  rw [← Fintype.sum_equiv
    (finProdFinEquiv.trans (finCongr (Nat.mul_comm d 3)))
    (fun ij : Fin d × Fin 3 => x ((finProdFinEquiv.trans (finCongr (Nat.mul_comm d 3))) ij) ^ 2)
    (fun k => x k ^ 2) (fun _ => rfl), Fintype.sum_prod_type]
  unfold KPArch.metric
  apply Finset.sum_congr rfl
  intro i _
  change (KPArch.height (p i))⁻¹ ^ 2 *
      ‖KPArch.height (p i) • (⟨x ((finProdFinEquiv.trans (finCongr (Nat.mul_comm d 3))) (i, 0)),
        x ((finProdFinEquiv.trans (finCongr (Nat.mul_comm d 3))) (i, 1))⟩ : ℂ)‖ ^ 2 +
      x ((finProdFinEquiv.trans (finCongr (Nat.mul_comm d 3))) (i, 2)) ^ 2 = _
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Fin.sum_univ_three]
  have h : KPArch.height (p i) ≠ 0 := Real.exp_ne_zero _
  field_simp
  <;> ring

lemma stabilizerDifferential_metric (h : MulAction.stabilizer Γ p)
    (v : KPArch.Space (KPCuspLogShape.dimension F)) :
    KPArch.metric _ p (stabilizerDifferential F Γ p h v) = KPArch.metric _ p v := by
  obtain ⟨B, hB⟩ := Matrix.ProjGenLinGroup.mk_surjective h.val.val
  have he : (fun q : KPArch.Space (KPCuspLogShape.dimension F) =>
      (h.val.val : KPCuspArithmetic.PGL2 F) • q) =
      KPArch.productAction _ (fun i => Matrix.GeneralLinearGroup.map
        (KPCusp.complexPlace F i).embedding B) := by
    funext q
    rw [← hB]
    exact KPCuspSiegel.action_mk F B q
  have hp : KPArch.productAction _ (fun i => Matrix.GeneralLinearGroup.map
      (KPCusp.complexPlace F i).embedding B) p = p := by
    rw [← he]
    exact MulAction.mem_stabilizer_iff.mp h.property
  have hm := KPArch.metric_invariant _
    (fun i => Matrix.GeneralLinearGroup.map (KPCusp.complexPlace F i).embedding B) p v
  rw [hp] at hm
  simpa only [stabilizerDifferential, MonoidHom.coe_mk, OneHom.coe_mk, he] using hm

def stabilizerDifferentialEquiv (h : MulAction.stabilizer Γ p) :
    KPArch.Space (KPCuspLogShape.dimension F) ≃L[ℝ]
      KPArch.Space (KPCuspLogShape.dimension F) :=
  LinearEquiv.toContinuousLinearEquiv {
    toLinearMap := (stabilizerDifferential F Γ p h).toLinearMap
    invFun := stabilizerDifferential F Γ p h⁻¹
    left_inv := by
      intro v
      change (stabilizerDifferential F Γ p h⁻¹ * stabilizerDifferential F Γ p h) v = v
      simp only [← map_mul, inv_mul_cancel, map_one, ContinuousLinearMap.one_apply]
    right_inv := by
      intro v
      change (stabilizerDifferential F Γ p h * stabilizerDifferential F Γ p h⁻¹) v = v
      simp only [← map_mul, mul_inv_cancel, map_one, ContinuousLinearMap.one_apply] }

def stabilizerOrthogonal : MulAction.stabilizer Γ p →*
    (E (3 * KPCuspLogShape.dimension F) ≃ₗᵢ[ℝ] E (3 * KPCuspLogShape.dimension F)) where
  toFun h := {
    toLinearEquiv := ((tangentFrame _ p).trans
      ((stabilizerDifferentialEquiv F Γ p h).trans (tangentFrame _ p).symm)).toLinearEquiv
    norm_map' := by
      intro x
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      change ‖(tangentFrame _ p).symm (stabilizerDifferential F Γ p h (tangentFrame _ p x))‖ ^ 2 = ‖x‖ ^ 2
      rw [← tangentFrame_metric _ p]
      rw [(tangentFrame _ p).apply_symm_apply, stabilizerDifferential_metric, tangentFrame_metric] }
  map_one' := by
    apply LinearIsometryEquiv.ext
    intro x
    change (tangentFrame _ p).symm (stabilizerDifferential F Γ p 1 (tangentFrame _ p x)) = x
    rw [map_one, ContinuousLinearMap.one_apply, (tangentFrame _ p).symm_apply_apply]
  map_mul' h k := by
    apply LinearIsometryEquiv.ext
    intro x
    change (tangentFrame _ p).symm (stabilizerDifferential F Γ p (h * k) (tangentFrame _ p x)) =
      (tangentFrame _ p).symm (stabilizerDifferential F Γ p h
        (tangentFrame _ p ((tangentFrame _ p).symm
          (stabilizerDifferential F Γ p k (tangentFrame _ p x)))))
    rw [map_mul, ContinuousLinearMap.mul_apply, (tangentFrame _ p).apply_symm_apply]

lemma tangentFrame_stabilizerOrthogonal (h : MulAction.stabilizer Γ p)
    (x : E (3 * KPCuspLogShape.dimension F)) :
    tangentFrame _ p (stabilizerOrthogonal F Γ p h x) =
      stabilizerDifferential F Γ p h (tangentFrame _ p x) := by
  exact (tangentFrame _ p).apply_symm_apply _

end StabilizerLinearization

include hF in

theorem component_invariant_separated_smooth_inverse
    (g : KPFiniteCuspAtlas.FiniteCover F ζ hζ)
    (p : KPFiniteCuspAtlas.SymmetricSpace F) :
    ∃ (H : Fintype (MulAction.stabilizer
          (KPCuspGenuineMonodromy.Component F ζ hζ U g) p))
      (e : OpenPartialHomeomorph (KPFiniteCuspAtlas.SymmetricSpace F)
        (KPFiniteCuspAtlas.SymmetricSpace F)),
      (e : _ → _) = @StabilizerLinearization.averagedStabilizerCoordinates F _ _
        (KPCuspGenuineMonodromy.Component F ζ hζ U g) p H ∧
      p ∈ e.source ∧ (0 : KPFiniteCuspAtlas.SymmetricSpace F) ∈ e.target ∧
      e.symm 0 = p ∧ ContDiffOn ℝ (⊤ : ℕ∞) e.symm e.target ∧
      (∀ q ∈ e.source, (fderiv ℝ (e : _ → _) q).IsInvertible) ∧
      (∀ h : MulAction.stabilizer (KPCuspGenuineMonodromy.Component F ζ hζ U g) p,
        (fun q => (h.val.val : KPCuspArithmetic.PGL2 F) • q) '' e.source = e.source) ∧
      (∀ h : MulAction.stabilizer (KPCuspGenuineMonodromy.Component F ζ hζ U g) p,
        StabilizerLinearization.stabilizerDifferential F
          (KPCuspGenuineMonodromy.Component F ζ hζ U g) p h '' e.target = e.target) ∧
      (∀ h : MulAction.stabilizer (KPCuspGenuineMonodromy.Component F ζ hζ U g) p,
        ∀ q ∈ e.target,
          e.symm (StabilizerLinearization.stabilizerDifferential F
            (KPCuspGenuineMonodromy.Component F ζ hζ U g) p h q) =
          (h.val.val : KPCuspArithmetic.PGL2 F) • e.symm q) ∧
      (∀ γ : KPCuspGenuineMonodromy.Component F ζ hζ U g,
        ∀ q ∈ e.source, ∀ r ∈ e.source,
          (γ : KPCuspArithmetic.PGL2 F) • q = r → γ ∈ MulAction.stabilizer _ p) := by
  let Γ := KPCuspGenuineMonodromy.Component F ζ hζ U g
  letI : ContinuousConstSMul Γ (KPArch.Space (KPCuspLogShape.dimension F)) :=
    ⟨fun γ => KPCuspSiegel.continuous_action F γ.val⟩
  letI : ProperlyDiscontinuousSMul Γ (KPArch.Space (KPCuspLogShape.dimension F)) :=
    KPFiniteAdelicCuspEnds.FundamentalDomainGeometry.arithmeticStabilizer_properlyDiscontinuous_of_compact
      F hF _ (KPCuspGenuineMonodromy.finiteBase_level_compact F ζ hζ U)
      (KPCuspGenuineMonodromy.finiteBase F ζ hζ g)
  letI : Finite (MulAction.stabilizer Γ p) :=
    (ProperlyDiscontinuousSMul.finite_stabilizer (Γ := Γ) p).to_subtype
  letI := Fintype.ofFinite (MulAction.stabilizer Γ p)
  obtain ⟨V, hV, hpV, _, hsep⟩ :=
    component_invariant_separated_neighborhood F ζ hζ hF U g p
  obtain ⟨e, he, hp, h0, hc, hs, hd, hsub, hsource, htarget, heq⟩ :=
    StabilizerLinearization.invariant_smooth_inverse F Γ p V hV hpV
  refine ⟨inferInstance, e, he, hp, h0, hc, hs, ?_, hsource, htarget, heq, ?_⟩
  · simpa only [he] using hd
  · intro γ q hq r hr hqr
    exact hsep γ q (hsub hq) r (hsub hr) hqr

include hF in

theorem component_orthogonal_separated_smooth_chart
    (g : KPFiniteCuspAtlas.FiniteCover F ζ hζ)
    (p : KPFiniteCuspAtlas.SymmetricSpace F) :
    ∃ (H : Fintype (MulAction.stabilizer
          (KPCuspGenuineMonodromy.Component F ζ hζ U g) p))
      (c : OpenPartialHomeomorph (E (3 * KPCuspLogShape.dimension F))
        (KPFiniteCuspAtlas.SymmetricSpace F)),
      (0 : E (3 * KPCuspLogShape.dimension F)) ∈ c.source ∧ c 0 = p ∧
      ContDiffOn ℝ (⊤ : ℕ∞) c c.source ∧
      ContDiffOn ℝ (⊤ : ℕ∞) c.symm c.target ∧
      (∀ h : MulAction.stabilizer (KPCuspGenuineMonodromy.Component F ζ hζ U g) p,
        StabilizerLinearization.stabilizerOrthogonal F
          (KPCuspGenuineMonodromy.Component F ζ hζ U g) p h '' c.source = c.source) ∧
      (∀ h : MulAction.stabilizer (KPCuspGenuineMonodromy.Component F ζ hζ U g) p,
        ∀ x ∈ c.source,
          c (StabilizerLinearization.stabilizerOrthogonal F
            (KPCuspGenuineMonodromy.Component F ζ hζ U g) p h x) =
            (h.val.val : KPCuspArithmetic.PGL2 F) • c x) ∧
      (∀ γ : KPCuspGenuineMonodromy.Component F ζ hζ U g,
        ∀ q ∈ c.target, ∀ r ∈ c.target,
          (γ : KPCuspArithmetic.PGL2 F) • q = r → γ ∈ MulAction.stabilizer _ p) := by
  obtain ⟨H, e, he, hp, h0, hc, hs, hd, hsource, htarget, heq, hsep⟩ :=
    component_invariant_separated_smooth_inverse F ζ hζ hF U g p
  letI := H
  let Γ := KPCuspGenuineMonodromy.Component F ζ hζ U g
  let L := StabilizerLinearization.tangentFrame (KPCuspLogShape.dimension F) p
  let c := L.toHomeomorph.toOpenPartialHomeomorph.trans e.symm
  have hcsource : c.source = L ⁻¹' e.target := by
    simp [c, OpenPartialHomeomorph.trans_source]
  have hctarget : c.target = e.source := by
    simp [c, OpenPartialHomeomorph.trans_target]
  have hcapply (x) : c x = e.symm (L x) := rfl
  have hcsymm (q) : c.symm q = L.symm (e q) := rfl
  refine ⟨H, c, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcsource]
    simpa using h0
  · simpa only [hcapply, map_zero] using hc
  · change ContDiffOn ℝ (⊤ : ℕ∞) (e.symm ∘ L) c.source
    apply hs.comp L.contDiff.contDiffOn
    intro x hx
    simpa only [hcsource, Set.mem_preimage] using hx
  · change ContDiffOn ℝ (⊤ : ℕ∞) (L.symm ∘ e) c.target
    apply L.symm.contDiff.contDiffOn.comp
      (by rw [he]; exact (StabilizerLinearization.averagedStabilizerCoordinates_smooth F Γ p).contDiffOn)
    exact Set.mapsTo_univ _ _
  · intro h
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [hcsource] at hy ⊢
      change L (StabilizerLinearization.stabilizerOrthogonal F Γ p h y) ∈ e.target
      rw [StabilizerLinearization.tangentFrame_stabilizerOrthogonal]
      exact htarget h ▸ Set.mem_image_of_mem _ hy
    · intro hx
      refine ⟨StabilizerLinearization.stabilizerOrthogonal F Γ p h⁻¹ x, ?_, ?_⟩
      · rw [hcsource] at hx ⊢
        change L (StabilizerLinearization.stabilizerOrthogonal F Γ p h⁻¹ x) ∈ e.target
        rw [StabilizerLinearization.tangentFrame_stabilizerOrthogonal]
        exact htarget h⁻¹ ▸ Set.mem_image_of_mem _ hx
      · change (StabilizerLinearization.stabilizerOrthogonal F Γ p h *
          StabilizerLinearization.stabilizerOrthogonal F Γ p h⁻¹) x = x
        rw [← map_mul, mul_inv_cancel, map_one]
        rfl
  · intro h x hx
    rw [hcapply, StabilizerLinearization.tangentFrame_stabilizerOrthogonal, hcapply]
    exact heq h (L x) (by simpa only [hcsource, Set.mem_preimage] using hx)
  · simpa only [hctarget] using hsep

namespace ChartDensityConstruction

lemma volumeDensity_smooth (d : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (KPArch.volumeDensity d) := by
  unfold KPArch.volumeDensity KPArch.height
  apply contDiff_prod
  intro i hi
  exact ((((contDiff_apply ℝ (fun _ => KPArch.H3) i).snd).exp).inv (fun _ => Real.exp_ne_zero _)).pow 2

lemma volumeDensity_positive (d : ℕ) (p : KPArch.Space d) :
    0 < KPArch.volumeDensity d p := by
  unfold KPArch.volumeDensity KPArch.height
  exact Finset.prod_pos fun _ _ => pow_pos (inv_pos.mpr (Real.exp_pos _)) 2

lemma weighted_jacobian_pushforward {n : ℕ} {s : Set (E n)}
    {f : E n → E n} {f' : E n → E n →L[ℝ] E n}
    (hs : MeasurableSet s)
    (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x)
    (hf : Set.InjOn f s) (g : E n → ℝ) :
    Measure.map f ((volume.restrict s).withDensity
      (fun x => ENNReal.ofReal (|(f' x).det| * g (f x)))) =
      (volume.withDensity (fun x => ENNReal.ofReal (g x))).restrict (f '' s) := by
  have hfm : AEMeasurable f (volume.restrict s) :=
    (show ContinuousOn f s from fun x hx =>
      (hf' x hx).continuousWithinAt).aemeasurable hs
  have hfw : AEMeasurable f ((volume.restrict s).withDensity
      (fun x => ENNReal.ofReal (|(f' x).det| * g (f x)))) :=
    hfm.mono_ac (withDensity_absolutelyContinuous _ _)
  have him : MeasurableSet (f '' s) :=
    measurable_image_of_fderivWithin hs hf' hf
  ext t ht
  rw [Measure.map_apply_of_aemeasurable hfw ht,
    withDensity_apply₀ _ (hfm.nullMeasurableSet_preimage ht),
    Measure.restrict_apply ht, withDensity_apply _ (ht.inter him)]
  have hcv := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs hf' hf
    (t.indicator (fun x => ENNReal.ofReal (g x)))
  rw [lintegral_indicator ht, Measure.restrict_restrict ht] at hcv
  rw [hcv]
  rw [← lintegral_indicator₀ (hfm.nullMeasurableSet_preimage ht)]
  apply lintegral_congr
  intro x
  by_cases hx : f x ∈ t
  · simp [hx, ENNReal.ofReal_mul (abs_nonneg _)]
  · simp [hx]

lemma smooth_det {n : ℕ} {s : Set (E n)} {L : E n → (E n →L[ℝ] E n)}
    (hL : ContDiffOn ℝ (⊤ : ℕ∞) L s) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (L x).det) s := by
  have hm (i j : Fin n) : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => L x (EuclideanSpace.single j 1) i) s := by
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffOn.comp
      (hL.clm_apply (contDiffOn_const (c := EuclideanSpace.single j 1))) (Set.mapsTo_univ _ _)
  have he (x : E n) : (L x).det =
      Matrix.det (fun i j : Fin n => L x (EuclideanSpace.single j 1) i) := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis]
    rfl
  have hefun : (fun x => (L x).det) = (fun x =>
      Matrix.det (fun i j : Fin n => L x (EuclideanSpace.single j 1) i)) := funext he
  have hexpand (x : E n) : Matrix.det (fun i j : Fin n => L x (EuclideanSpace.single j 1) i) =
      ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) *
        ∏ i, L x (EuclideanSpace.single i 1) (σ i) := Matrix.det_apply' _
  rw [hefun, funext hexpand]
  apply ContDiffOn.sum
  intro σ hσ
  apply contDiffOn_const.mul
  apply contDiffOn_prod
  intro i hi
  exact hm _ _

lemma derivative_density_smooth {n : ℕ} {s : Set (E n)} (hs : IsOpen s)
    {f : E n → E n} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f s)
    (hdet : ∀ x ∈ s, (fderiv ℝ f x).det ≠ 0)
    {g : E n → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => |(fderiv ℝ f x).det| * g (f x)) s := by
  exact ((smooth_det (hf.fderiv_of_isOpen hs (by simp))).abs hdet).mul
    (hg.contDiffOn.comp hf (Set.mapsTo_univ _ _))

lemma invertible_det_ne_zero {n : ℕ} {L : E n →L[ℝ] E n}
    (hL : L.IsInvertible) : L.det ≠ 0 := by
  obtain ⟨e, rfl⟩ := hL
  exact e.toLinearEquiv.isUnit_det'.ne_zero

lemma ball_subset_cube_interior (n : ℕ) {a : ℝ} :
    Metric.ball (0 : E n) a ⊆ interior (cube n a) := by
  apply interior_maximal _ Metric.isOpen_ball
  intro x hx j
  have hn : ‖x‖ < a := by simpa [dist_zero_right] using hx
  have hj : |x j| < a := lt_of_le_of_lt (PiLp.norm_apply_le x j) hn
  exact ⟨(abs_lt.mp hj).1.le, (abs_lt.mp hj).2.le⟩

lemma shrink_ball_with_density_bounds {n : ℕ} {D : Set (E n)}
    (hD : IsOpen D) (h0 : (0 : E n) ∈ D) {w : E n → ℝ}
    (hw : ContinuousOn w D) (hw₀ : ∀ x ∈ D, 0 < w x) :
    ∃ r a lower upper : ℝ, 0 < r ∧ 0 < a ∧ 0 < lower ∧
      closure (Metric.ball (0 : E n) r) ⊆ D ∧
      closure (Metric.ball (0 : E n) r) ⊆ interior (cube n a) ∧
      ∀ x ∈ closure (Metric.ball (0 : E n) r),
        lower ≤ w x ∧ w x ≤ upper := by
  obtain ⟨r, hr, hrD⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hD.mem_nhds h0)
  have hc : closure (Metric.ball (0 : E n) r) ⊆ Metric.closedBall 0 r :=
    Metric.closure_ball_subset_closedBall
  have hK : IsCompact (closure (Metric.ball (0 : E n) r)) :=
    (isCompact_closedBall (0 : E n) r).of_isClosed_subset isClosed_closure hc
  have hne : (closure (Metric.ball (0 : E n) r)).Nonempty :=
    ⟨0, subset_closure (Metric.mem_ball_self hr)⟩
  have hcont := hw.mono (hc.trans hrD)
  obtain ⟨p, hp, hmin⟩ := hK.exists_isMinOn hne hcont
  obtain ⟨q, hq, hmax⟩ := hK.exists_isMaxOn hne hcont
  refine ⟨r, r + 1, w p, w q, hr, by linarith, hw₀ p (hrD (hc hp)),
    hc.trans hrD, ?_, fun x hx => ⟨hmin hx, hmax hx⟩⟩
  apply Set.Subset.trans hc
  apply Set.Subset.trans (Metric.closedBall_subset_ball (by linarith : r < r + 1))
  exact ball_subset_cube_interior n

 def coordinatesLinear (d : ℕ) : EuclideanSpace ℝ (Fin (d * 3)) ≃L[ℝ] KPArch.Space d :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := KPArchRealCoordinates.coordinates d
    invFun := (KPArchRealCoordinates.coordinates d).symm
    left_inv := (KPArchRealCoordinates.coordinates d).left_inv
    right_inv := (KPArchRealCoordinates.coordinates d).right_inv
    map_add' := by
      intro x y
      funext i
      apply Prod.ext
      · apply Complex.ext <;> simp [KPArchRealCoordinates.coordinates]
      · simp [KPArchRealCoordinates.coordinates]
    map_smul' := by
      intro r x
      funext i
      apply Prod.ext
      · apply Complex.ext <;> simp [KPArchRealCoordinates.coordinates]
      · simp [KPArchRealCoordinates.coordinates] }
 lemma coordinates_contDiff (d : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (KPArchRealCoordinates.coordinates d) :=
  (coordinatesLinear d).contDiff
 lemma coordinates_symm_contDiff (d : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (KPArchRealCoordinates.coordinates d).symm :=
  (coordinatesLinear d).symm.contDiff

lemma openPartial_fderiv_invertible {n : ℕ} (c : OpenPartialHomeomorph (E n) (E n))
    (hc : ContDiffOn ℝ (⊤ : ℕ∞) c c.source)
    (hi : ContDiffOn ℝ (⊤ : ℕ∞) c.symm c.target) :
    ∀ x ∈ c.source, (fderiv ℝ c x).IsInvertible := by
  intro x hx
  have hd := (hc x hx).differentiableWithinAt (by simp)
  have hd' := hd.differentiableAt (c.open_source.mem_nhds hx)
  have he := ((hi (c x) (c.map_source hx)).differentiableWithinAt (by simp)).differentiableAt
    (c.open_target.mem_nhds (c.map_source hx))
  have hleft : (fun y => c.symm (c y)) =ᶠ[𝓝 x] id := by
    filter_upwards [c.open_source.mem_nhds hx] with y hy
    exact c.left_inv hy
  have hright : (fun y => c (c.symm y)) =ᶠ[𝓝 (c x)] id := by
    filter_upwards [c.open_target.mem_nhds (c.map_source hx)] with y hy
    exact c.right_inv hy
  apply ContinuousLinearMap.IsInvertible.of_inverse (g := fderiv ℝ c.symm (c x))
  · have hcxi : DifferentiableAt ℝ c (c.symm (c x)) := by rwa [c.left_inv hx]
    have h := fderiv_comp (c x) hcxi he
    simp only [c.left_inv hx, Function.comp_def] at h
    rw [hright.fderiv_eq, fderiv_id] at h
    exact h.symm
  · have h := fderiv_comp x he hd'
    simp only [Function.comp_def] at h
    rw [hleft.fderiv_eq, fderiv_id] at h
    exact h.symm

lemma hyperbolic_jacobian_pushforward (d : ℕ) {s : Set (E (d * 3))}
    {c : E (d * 3) → KPArch.Space d} (hs : MeasurableSet s)
    (hc : ∀ x ∈ s, DifferentiableWithinAt ℝ c s x)
    (hinj : Set.InjOn c s) :
    Measure.map c ((volume.restrict s).withDensity (fun x => ENNReal.ofReal
      (|(fderivWithin ℝ ((KPArchRealCoordinates.coordinates d).symm ∘ c) s x).det| *
        KPArch.volumeDensity d (c x)))) =
      (KPArch.hyperbolicVolume d).restrict (c '' s) := by
  let f := (KPArchRealCoordinates.coordinates d).symm ∘ c
  have hf : ∀ x ∈ s, HasFDerivWithinAt f (fderivWithin ℝ f s x) s x := by
    intro x hx
    exact (((coordinates_symm_contDiff d).differentiable (by simp)
      (c x)).comp_differentiableWithinAt x (hc x hx)).hasFDerivWithinAt
  have hfi : Set.InjOn f s := fun x hx y hy h =>
    hinj hx hy ((KPArchRealCoordinates.coordinates d).symm.injective h)
  have hcv := weighted_jacobian_pushforward hs hf hfi (KPArchRealCoordinates.density d)
  have hm := congrArg (Measure.map (KPArchRealCoordinates.coordinates d)) hcv
  have hfeq : KPArchRealCoordinates.coordinates d ∘ f = c := by
    funext x
    exact (KPArchRealCoordinates.coordinates d).apply_symm_apply _
  have hfmeas : AEMeasurable f (volume.restrict s) :=
    (show ContinuousOn f s from fun x hx => (hf x hx).continuousWithinAt).aemeasurable hs
  rw [AEMeasurable.map_map_of_aemeasurable
      (KPArchRealCoordinates.coordinates d).continuous.measurable.aemeasurable
      (hfmeas.mono_ac (withDensity_absolutelyContinuous _ _)), hfeq] at hm
  have hpre : (KPArchRealCoordinates.coordinates d) ⁻¹' (c '' s) = f '' s := by
    ext x
    constructor
    · rintro ⟨y, hy, he⟩
      exact ⟨y, hy, (congrArg (KPArchRealCoordinates.coordinates d).symm he).trans
        ((KPArchRealCoordinates.coordinates d).symm_apply_apply x)⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, ((KPArchRealCoordinates.coordinates d).apply_symm_apply _).symm⟩
  have hr := (KPArchRealCoordinates.coordinates d).toMeasurableEquiv.restrict_map
    (volume.withDensity (fun x => ENNReal.ofReal (KPArchRealCoordinates.density d x))) (c '' s)
  change (Measure.map (KPArchRealCoordinates.coordinates d)
    (volume.withDensity (fun x => ENNReal.ofReal (KPArchRealCoordinates.density d x)))).restrict (c '' s) =
    Measure.map (KPArchRealCoordinates.coordinates d) ((volume.withDensity
      (fun x => ENNReal.ofReal (KPArchRealCoordinates.density d x))).restrict
      ((KPArchRealCoordinates.coordinates d) ⁻¹' (c '' s))) at hr
  rw [← hpre, ← hr, KPArchRealCoordinates.metric_volume] at hm
  simpa [f, KPArchRealCoordinates.density] using hm

lemma density_unique_on_open {n : ℕ} {D : Set (E n)} (hD : IsOpen D)
    {w v : E n → ℝ} (hw : ContinuousOn w D) (hv : ContinuousOn v D)
    (hw₀ : ∀ x ∈ D, 0 ≤ w x) (hv₀ : ∀ x ∈ D, 0 ≤ v x)
    (h : (volume.restrict D).withDensity (fun x => ENNReal.ofReal (w x)) =
      (volume.restrict D).withDensity (fun x => ENNReal.ofReal (v x))) :
    Set.EqOn w v D := by
  have he := (withDensity_eq_iff_of_sigmaFinite
    ((ENNReal.continuous_ofReal.comp_continuousOn hw).aemeasurable hD.measurableSet)
    ((ENNReal.continuous_ofReal.comp_continuousOn hv).aemeasurable hD.measurableSet)).mp h
  have he' := Measure.eqOn_open_of_ae_eq he hD
    (ENNReal.continuous_ofReal.comp_continuousOn hw)
    (ENNReal.continuous_ofReal.comp_continuousOn hv)
  intro x hx
  have heq := congrArg ENNReal.toReal (he' hx)
  simpa [ENNReal.toReal_ofReal (hw₀ x hx), ENNReal.toReal_ofReal (hv₀ x hx)] using heq

lemma orthogonal_density_pushforward {n : ℕ} (A : E n ≃ₗᵢ[ℝ] E n)
    {D : Set (E n)} (hD : MeasurableSet D) (hAD : A '' D = D)
    {w : E n → ℝ} (hw : ContinuousOn w D) :
    Measure.map A ((volume.restrict D).withDensity (fun x => ENNReal.ofReal (w (A x)))) =
      (volume.restrict D).withDensity (fun x => ENNReal.ofReal (w x)) := by
  have hp : A ⁻¹' D = D := by
    calc
      A ⁻¹' D = A ⁻¹' (A '' D) := congrArg (fun s => A ⁻¹' s) hAD.symm
      _ = D := Set.preimage_image_eq _ A.injective
  have hmp : MeasurePreserving A (volume.restrict D) (volume.restrict D) := by
    refine ⟨A.continuous.measurable, ?_⟩
    have h := A.toMeasurableEquiv.restrict_map volume D
    change (Measure.map A volume).restrict D = Measure.map A (volume.restrict (A ⁻¹' D)) at h
    rw [A.measurePreserving.map_eq, hp] at h
    exact h.symm
  ext t ht
  rw [Measure.map_apply A.continuous.measurable ht,
    withDensity_apply _ (A.continuous.measurable ht), withDensity_apply _ ht]
  rw [← lintegral_indicator ht]
  conv_rhs => rw [← hmp.map_eq]
  have hm : AEMeasurable (t.indicator (fun x => ENNReal.ofReal (w x))) (volume.restrict D) :=
    ((ENNReal.continuous_ofReal.comp_continuousOn hw).aemeasurable hD).indicator ht
  have hm' : AEMeasurable (t.indicator (fun x => ENNReal.ofReal (w x)))
      (Measure.map A (volume.restrict D)) := by rwa [hmp.map_eq]
  conv_rhs => rw [lintegral_map' hm' A.continuous.measurable.aemeasurable]
  rw [← lintegral_indicator (A.continuous.measurable ht)]
  rfl

lemma partial_map_injective {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [MeasurableSpace α] [BorelSpace α] [MeasurableSpace β] [BorelSpace β]
    (c : OpenPartialHomeomorph α β) {μ ν : Measure α}
    (hμ : ∀ᵐ x ∂μ, x ∈ c.source) (hν : ∀ᵐ x ∂ν, x ∈ c.source)
    (h : Measure.map c μ = Measure.map c ν) : μ = ν := by
  have recover (m : Measure α) (hm : ∀ᵐ x ∂m, x ∈ c.source) :
      Measure.map c.symm (Measure.map c m) = m := by
    have hc : AEMeasurable c m :=
      (c.continuousOn.aemeasurable c.open_source.measurableSet).mono_measure
        (by rw [Measure.restrict_eq_self_of_ae_mem hm])
    have htarget : ∀ᵐ y ∂Measure.map c m, y ∈ c.target := by
      exact (ae_map_iff hc c.open_target.measurableSet).mpr
        (hm.mono fun x hx => c.map_source hx)
    have hi₀ : AEMeasurable c.symm ((Measure.map c m).restrict c.target) :=
      c.symm.continuousOn.aemeasurable c.open_target.measurableSet
    have hi : AEMeasurable c.symm (Measure.map c m) := by
      rwa [Measure.restrict_eq_self_of_ae_mem htarget] at hi₀
    rw [AEMeasurable.map_map_of_aemeasurable hi hc]
    have he : (c.symm ∘ c) =ᵐ[m] id := hm.mono fun x hx => c.left_inv hx
    rw [Measure.map_congr he, Measure.map_id]
  rw [← recover μ hμ, h, recover ν hν]

lemma orthogonal_density_invariant {n : ℕ} {β : Type*}
    [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β]
    (c : OpenPartialHomeomorph (E n) β) (A : E n ≃ₗᵢ[ℝ] E n)
    (B : β ≃ₜ β) (ν : Measure β)
    (hB : Measure.map B ν = ν)
    (hAD : A '' c.source = c.source) (hBT : B '' c.target = c.target)
    (heq : ∀ x ∈ c.source, c (A x) = B (c x))
    {w : E n → ℝ} (hw : ContinuousOn w c.source)
    (hw₀ : ∀ x ∈ c.source, 0 ≤ w x)
    (hcv : Measure.map c ((volume.restrict c.source).withDensity
      (fun x => ENNReal.ofReal (w x))) = ν.restrict c.target) :
    ∀ x ∈ c.source, w (A x) = w x := by
  let μ := (volume.restrict c.source).withDensity (fun x => ENNReal.ofReal (w x))
  have hμ : ∀ᵐ x ∂μ, x ∈ c.source :=
    (ae_restrict_mem c.open_source.measurableSet).filter_mono
      (withDensity_absolutelyContinuous _ _).ae_le
  have hAμ : ∀ᵐ x ∂Measure.map A μ, x ∈ c.source := by
    exact (ae_map_iff A.continuous.measurable.aemeasurable c.open_source.measurableSet).mpr
      (hμ.mono fun x hx => hAD.subset (Set.mem_image_of_mem A hx))
  have hcm : AEMeasurable c μ := by
    have hh : AEMeasurable c (μ.restrict c.source) :=
      c.continuousOn.aemeasurable c.open_source.measurableSet
    rwa [Measure.restrict_eq_self_of_ae_mem hμ] at hh
  have hcmA : AEMeasurable c (Measure.map A μ) := by
    have hh : AEMeasurable c ((Measure.map A μ).restrict c.source) :=
      c.continuousOn.aemeasurable c.open_source.measurableSet
    rwa [Measure.restrict_eq_self_of_ae_mem hAμ] at hh
  have hpre : B ⁻¹' c.target = c.target := by
    calc
      _ = B ⁻¹' (B '' c.target) := congrArg (fun s => B ⁻¹' s) hBT.symm
      _ = _ := Set.preimage_image_eq _ B.injective
  have hν : Measure.map B (ν.restrict c.target) = ν.restrict c.target := by
    have hr := B.toMeasurableEquiv.restrict_map ν c.target
    change (Measure.map B ν).restrict c.target = Measure.map B (ν.restrict (B ⁻¹' c.target)) at hr
    rw [hB, hpre] at hr
    exact hr.symm
  have hmaps : Measure.map c (Measure.map A μ) = Measure.map c μ := by
    rw [AEMeasurable.map_map_of_aemeasurable hcmA A.continuous.measurable.aemeasurable]
    have he : (c ∘ A) =ᵐ[μ] (B ∘ c) := hμ.mono fun x hx => heq x hx
    rw [Measure.map_congr he, ← AEMeasurable.map_map_of_aemeasurable
      B.continuous.measurable.aemeasurable hcm, hcv, hν]
  have hm : Measure.map A μ = μ := partial_map_injective c hAμ hμ hmaps
  have hv : ContinuousOn (fun x => w (A x)) c.source :=
    hw.comp A.continuous.continuousOn (fun x hx => hAD.subset (Set.mem_image_of_mem A hx))
  have hv₀ : ∀ x ∈ c.source, 0 ≤ w (A x) :=
    fun x hx => hw₀ _ (hAD.subset (Set.mem_image_of_mem A hx))
  have ht := orthogonal_density_pushforward A c.open_source.measurableSet hAD hw
  have hsame : (volume.restrict c.source).withDensity (fun x => ENNReal.ofReal (w (A x))) = μ := by
    apply A.toMeasurableEquiv.measurableEmbedding.map_injective
    exact ht.trans hm.symm
  exact density_unique_on_open c.open_source hv hw hv₀ hw₀ hsame

def reorder (d : ℕ) : E (3*d) ≃ₗᵢ[ℝ] E (d*3) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr (Nat.mul_comm 3 d))
def flattenThree (d : ℕ) : E (3*d) ≃L[ℝ] KPArch.Space d :=
  (reorder d).toContinuousLinearEquiv.trans (coordinatesLinear d)
lemma flattenThree_volume (d : ℕ) : Measure.map (flattenThree d) volume = volume := by
  have hm := Measure.map_map (coordinatesLinear d).continuous.measurable
    (reorder d).continuous.measurable (μ := volume)
  rw [(reorder d).measurePreserving.map_eq] at hm
  have hh : Measure.map (coordinatesLinear d) volume = volume := KPArchRealCoordinates.coordinate_volume d
  rw [hh] at hm
  exact hm.symm
lemma hyperbolic_jacobian_three (d : ℕ) {s : Set (E (3*d))}
    {c : E (3*d) → KPArch.Space d} (hs : MeasurableSet s)
    (hc : ∀ x ∈ s, DifferentiableWithinAt ℝ c s x)
    (hinj : Set.InjOn c s) :
    Measure.map c ((volume.restrict s).withDensity (fun x => ENNReal.ofReal
      (|(fderivWithin ℝ ((flattenThree d).symm ∘ c) s x).det| *
        KPArch.volumeDensity d (c x)))) =
      (KPArch.hyperbolicVolume d).restrict (c '' s) := by
  let L := flattenThree d
  let f := L.symm ∘ c
  let g := fun x => KPArch.volumeDensity d (L x)
  have hf : ∀ x ∈ s, HasFDerivWithinAt f (fderivWithin ℝ f s x) s x := by
    intro x hx
    exact ((L.symm.differentiable (c x)).comp_differentiableWithinAt x (hc x hx)).hasFDerivWithinAt
  have hfi : Set.InjOn f s := fun x hx y hy h => hinj hx hy (L.symm.injective h)
  have hm := congrArg (Measure.map L) (weighted_jacobian_pushforward hs hf hfi g)
  have hfmeas : AEMeasurable f (volume.restrict s) :=
    (show ContinuousOn f s from fun x hx => (hf x hx).continuousWithinAt).aemeasurable hs
  have hfeq : L ∘ f = c := by funext x; exact L.apply_symm_apply _
  rw [AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable
    (hfmeas.mono_ac (withDensity_absolutelyContinuous _ _)), hfeq] at hm
  have hpre : L ⁻¹' (c '' s) = f '' s := by
    ext x
    constructor
    · rintro ⟨y,hy,he⟩
      exact ⟨y,hy,(congrArg L.symm he).trans (L.symm_apply_apply x)⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y,hy,(L.apply_symm_apply _).symm⟩
  have hr := L.toHomeomorph.toMeasurableEquiv.restrict_map
    (volume.withDensity (fun x => ENNReal.ofReal (g x))) (c '' s)
  change (Measure.map L (volume.withDensity (fun x => ENNReal.ofReal (g x)))).restrict (c '' s) =
    Measure.map L ((volume.withDensity (fun x => ENNReal.ofReal (g x))).restrict (L ⁻¹' (c '' s))) at hr
  have hmetric : Measure.map L (volume.withDensity (fun x => ENNReal.ofReal (g x))) = KPArch.hyperbolicVolume d := by
    ext t ht
    rw [Measure.map_apply L.continuous.measurable ht, withDensity_apply _ (L.continuous.measurable ht),
      KPArch.hyperbolicVolume, withDensity_apply _ ht]
    have hh := flattenThree_volume d
    rw [← lintegral_indicator ht, ← hh]
    have hg : Measurable (t.indicator (fun x => ENNReal.ofReal (KPArch.volumeDensity d x))) :=
      (ENNReal.measurable_ofReal.comp (volumeDensity_smooth d).continuous.measurable).indicator ht
    rw [lintegral_map hg L.continuous.measurable, ← lintegral_indicator (L.continuous.measurable ht)]
    rfl
  rw [← hpre, ← hr, hmetric] at hm
  simpa [f,g] using hm

end ChartDensityConstruction

lemma action_volume (γ : KPCuspArithmetic.PGL2 F) :
    Measure.map (fun p : KPArch.Space (KPCuspLogShape.dimension F) => γ • p)
      (KPArch.hyperbolicVolume (KPCuspLogShape.dimension F)) =
      KPArch.hyperbolicVolume (KPCuspLogShape.dimension F) := by
  obtain ⟨B, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective γ
  have he : (fun p : KPArch.Space (KPCuspLogShape.dimension F) =>
      (Matrix.ProjGenLinGroup.mk B : KPCuspArithmetic.PGL2 F) • p) = KPCuspSiegel.glAction F B := by
    funext p
    exact KPCuspSiegel.action_mk F B p
  rw [he]
  exact KPArch.hyperbolicVolume_invariant _ _

open ChartDensityConstruction in
set_option maxHeartbeats 1000000 in
lemma component_chart (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (i : Fin A.componentCount) (p : KPFiniteCuspAtlas.SymmetricSpace F) :
    ∃ C : Chart F ζ hζ hF U A, C.component = i ∧ C.center = p := by
  have hc0 := component_orthogonal_separated_smooth_chart F ζ hζ hF U (A.representative i) p
  obtain ⟨H,c,h0,hp,hs,hi,hsource,heq,hsep⟩ := hc0
  have himage : (c : _ → _) '' c.source = c.target := c.toPartialHomeomorph.image_source_eq_target
  letI := H
  letI : ContinuousConstSMul (KPCuspArithmetic.PGL2 F) (KPArch.Space (KPCuspLogShape.dimension F)) :=
    ⟨KPCuspSiegel.continuous_action F⟩
  let d := KPCuspLogShape.dimension F
  let L := flattenThree d
  let f := L.symm ∘ c
  let e : OpenPartialHomeomorph (E (3*d)) (E (3*d)) := c.trans L.symm.toHomeomorph.toOpenPartialHomeomorph
  have hes : e.source = c.source := by simp [e, OpenPartialHomeomorph.trans_source]
  have hef (x) : e x = f x := rfl
  have heinv (x) : e.symm x = c.symm (L x) := rfl
  have hfs : ContDiffOn ℝ (⊤ : ℕ∞) f c.source :=
    L.symm.contDiff.contDiffOn.comp hs (Set.mapsTo_univ _ _)
  have hies : ContDiffOn ℝ (⊤ : ℕ∞) e.symm e.target := by
    change ContDiffOn ℝ (⊤ : ℕ∞) (c.symm ∘ L) e.target
    apply hi.comp L.contDiff.contDiffOn
    intro x hx
    exact hx.2
  have hdet : ∀ x ∈ c.source, (fderiv ℝ f x).det ≠ 0 := by
    intro x hx
    apply invertible_det_ne_zero
    have hh := openPartial_fderiv_invertible e (by change ContDiffOn ℝ (⊤ : ℕ∞) f e.source; rwa [hes]) hies x (hes ▸ hx)
    exact hh
  let w := fun x => |(fderiv ℝ f x).det| * KPArch.volumeDensity d (c x)
  have hws : ContDiffOn ℝ (⊤ : ℕ∞) w c.source := by
    exact ((smooth_det (hfs.fderiv_of_isOpen c.open_source (by simp))).abs hdet).mul
      ((volumeDensity_smooth d).contDiffOn.comp hs (Set.mapsTo_univ _ _))
  have hwpos : ∀ x ∈ c.source, 0 < w x := fun x hx =>
    mul_pos (abs_pos.mpr (hdet x hx)) (volumeDensity_positive d _)
  have hcv : Measure.map c ((volume.restrict c.source).withDensity
      (fun x => ENNReal.ofReal (w x))) = (KPArch.hyperbolicVolume d).restrict c.target := by
    have hh := hyperbolic_jacobian_three d c.open_source.measurableSet
      (fun x hx => (hs x hx).differentiableWithinAt (by simp)) c.injOn
    rw [himage] at hh
    have heder : ∀ x ∈ c.source, fderivWithin ℝ f c.source x = fderiv ℝ f x :=
      fun x hx => fderivWithin_of_isOpen c.open_source hx
    convert hh using 1
    apply congrArg (Measure.map c)
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem c.open_source.measurableSet] with x hx
    simp only [w, ← heder x hx]
    rfl
  have hwinv : ∀ g : MulAction.stabilizer (KPCuspGenuineMonodromy.Component F ζ hζ U
        (A.representative i)) p, ∀ x ∈ c.source,
      w (StabilizerLinearization.stabilizerOrthogonal F _ p g x) = w x := by
    intro g
    let B : KPArch.Space d ≃ₜ KPArch.Space d := Homeomorph.smul (g.val.val : KPCuspArithmetic.PGL2 F)
    apply orthogonal_density_invariant c
      (StabilizerLinearization.stabilizerOrthogonal F _ p g) B (KPArch.hyperbolicVolume d)
      (show Measure.map B (KPArch.hyperbolicVolume d) = KPArch.hyperbolicVolume d from action_volume F g.val.val) (hsource g) ?_ (heq g) hws.continuousOn
      (fun x hx => (hwpos x hx).le) hcv
    ext q
    constructor
    · rintro ⟨r, hr, rfl⟩
      obtain ⟨x,hx,rfl⟩ := himage.symm ▸ hr
      change (g.val.val : KPCuspArithmetic.PGL2 F) • c x ∈ c.target
      rw [← heq g x hx]
      exact c.map_source (hsource g ▸ Set.mem_image_of_mem _ hx)
    · intro hq
      obtain ⟨x,hx,rfl⟩ := himage.symm ▸ hq
      refine ⟨c (StabilizerLinearization.stabilizerOrthogonal F _ p g⁻¹ x),
        c.map_source (hsource g⁻¹ ▸ Set.mem_image_of_mem _ hx), ?_⟩
      rw [heq g⁻¹ x hx]
      change g.val.val • (g.val.val⁻¹ • c x) = c x
      simp
  obtain ⟨r,a,lo,up,hr,ha,hlo,hrD,hrcube,hbounds⟩ :=
    shrink_ball_with_density_bounds c.open_source h0 hws.continuousOn hwpos
  refine ⟨{
    n := 3*d
    positive_n := ?_
    dimension := rfl
    a := a
    positive_a := ha
    radius := r
    positive_radius := hr
    closed_ball_in_cube := hrcube
    component := i
    center := p
    finite_stabilizer := H
    orthogonal := StabilizerLinearization.stabilizerOrthogonal F _ p
    extendedDomain := c.source
    open_extendedDomain := c.open_source
    closed_ball_in_extension := hrD
    invariant_extension := hsource
    coordinates := c
    coordinates_center := hp
    smooth_coordinates := hs
    coordinates_embedding := c.toPartialHomeomorph.isEmbedding_restrict
    coordinates_open := himage.symm ▸ c.open_target
    smooth_inverse := ⟨c.symm, himage.symm ▸ hi, fun x hx => c.left_inv hx⟩
    equivariance := heq
    separated := fun γ x y hx hy hxy => hsep γ _ (c.map_source hx) _ (c.map_source hy) hxy
    weight := w
    smooth_weight := hws
    invariant_weight := hwinv
    lower := lo
    upper := up
    positive_lower := hlo
    finite_bounds := hbounds
    coordinate_volume := ?_
  }, rfl, rfl⟩
  · have hd : 0 < d := KPCuspLogShape.dimension_pos F hF
    omega
  · have hb : Metric.ball (0 : E (3*d)) r ⊆ c.source :=
      fun x hx => hrD (subset_closure hx)
    have hh := hyperbolic_jacobian_three d Metric.isOpen_ball.measurableSet
      (fun x hx => ((hs x (hb hx)).differentiableWithinAt (by simp)).mono hb) (c.injOn.mono hb)
    convert hh using 1
    apply congrArg (Measure.map c)
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    rw [fderivWithin_of_isOpen Metric.isOpen_ball hx]

theorem normal_charts_cover (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U) :
    ∀ x : X F ζ hζ U, ∃ C : Chart F ζ hζ hF U A,
      IsOpen (C.O F ζ hζ hF U) ∧ x ∈ C.O F ζ hζ hF U := by
  intro x
  obtain ⟨⟨i,q⟩,hqx⟩ := A.components.surjective x
  rw [A.components_formula] at hqx
  obtain ⟨p,rfl⟩ := Quotient.mk_surjective q
  obtain ⟨C,hCi,hCp⟩ := component_chart F ζ hζ hF U A i p
  refine ⟨C, chart_image_open F ζ hζ hF U A C, ?_⟩
  change x ∈ C.toBase F ζ hζ hF U '' Metric.ball 0 C.radius
  refine ⟨0,Metric.mem_ball_self C.positive_radius, ?_⟩
  change KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative C.component)
    (KPCuspSiegel.projection F _ (C.coordinates 0)) = x
  rw [C.coordinates_center,hCp]
  subst i
  exact hqx

end DedekindZetaZeroFree.CoreChartLocalizers.CutoffConstruction

end

end

-- Begin source: DedekindZetaZeroFree.Geometry.ArithmeticQuotients.LocalCharts.SmoothPartitions
section






noncomputable section
open scoped Classical ENNReal
open MeasureTheory Topology

namespace DedekindZetaZeroFree.CoreChartLocalizers.CutoffConstruction

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
variable (U : CompactOpenLevel (KPFiniteCuspAtlas.FiniteCover F ζ hζ))

structure FiniteSmoothChartPartition (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (K : Set (X F ζ hζ U)) where
  count : ℕ
  empty_case : K = ∅ → count = 0
  chart : Fin count → Chart F ζ hζ hF U A
  chart_open : ∀ i, IsOpen ((chart i).O F ζ hζ hF U)
  phi : Fin count → X F ζ hζ U → ℝ
  nonnegative_phi : ∀ i x, 0 ≤ phi i x
  compact_phi : ∀ i, HasCompactSupport (phi i)
  support_phi : ∀ i, tsupport (phi i) ⊆ (chart i).O F ζ hζ hF U
  smooth_phi : ∀ i j, ContDiff ℝ (⊤ : ℕ∞)
    (fun z => phi i (KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative j)
      (KPCuspSiegel.projection F _ z)))
  neighborhood : Set (X F ζ hζ U)
  open_neighborhood : IsOpen neighborhood
  covers_compact : K ⊆ neighborhood
  partition : ∀ x ∈ neighborhood, ∑ i, phi i x = 1

set_option maxHeartbeats 800000 in

theorem chart_base_fibers (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (C : Chart F ζ hζ hF U A) {x y : E C.n}
    (hx : x ∈ C.extendedDomain) (hy : y ∈ C.extendedDomain) :
    C.toBase F ζ hζ hF U x = C.toBase F ζ hζ hF U y ↔
      ∃ g : C.G F ζ hζ hF U, C.orthogonal g x = y := by
  constructor
  · intro h
    have hb : KPCuspSiegel.projection F
          (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative C.component))
          (C.coordinates x) =
        KPCuspSiegel.projection F
          (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative C.component))
          (C.coordinates y) := by
      have he := A.components.injective
        ((A.components_formula C.component _).trans
          (h.trans (A.components_formula C.component _).symm))
      exact eq_of_heq (Sigma.mk.inj he).2
    obtain ⟨γ, hγ⟩ := MulAction.mem_orbit_iff.mp
      (MulAction.orbitRel_apply.mp (Quotient.exact hb))
    have hγ' : ((γ⁻¹ : KPCuspGenuineMonodromy.Component F ζ hζ U
        (A.representative C.component)) : KPCuspArithmetic.PGL2 F) •
        C.coordinates x = C.coordinates y := by
      change γ⁻¹ • C.coordinates x = C.coordinates y
      rw [← hγ]
      simp
    let g : C.G F ζ hζ hF U := ⟨γ⁻¹, C.separated γ⁻¹ x y hx hy hγ'⟩
    have hgx : C.orthogonal g x ∈ C.extendedDomain := by
      rw [← C.invariant_extension g]
      exact ⟨x, hx, rfl⟩
    refine ⟨g, ?_⟩
    apply congrArg Subtype.val
      (C.coordinates_embedding.injective (a₁ := ⟨C.orthogonal g x, hgx⟩)
        (a₂ := ⟨y, hy⟩) ?_)
    change C.coordinates (C.orthogonal g x) = C.coordinates y
    exact (C.equivariance g x hx).trans hγ'
  · rintro ⟨g, rfl⟩
    unfold Chart.toBase
    rw [C.equivariance g x hx]
    apply congrArg (KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative C.component))
    apply Quotient.sound
    apply MulAction.orbitRel_apply.mpr
    exact MulAction.mem_orbit_iff.mpr ⟨g.val⁻¹, by
      change g.val⁻¹ • (g.val • C.coordinates x) = C.coordinates x
      simp⟩

set_option maxHeartbeats 800000 in

theorem chart_base_fiber_norm (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (C : Chart F ζ hζ hF U A) {x y : E C.n}
    (hx : x ∈ C.extendedDomain) (hy : y ∈ C.extendedDomain)
    (h : C.toBase F ζ hζ hF U x = C.toBase F ζ hζ hF U y) :
    ‖x‖ = ‖y‖ := by
  obtain ⟨g, rfl⟩ := (chart_base_fibers F ζ hζ hF U A C hx hy).mp h
  exact (C.orthogonal g).norm_map x |>.symm

set_option maxHeartbeats 800000 in

theorem chart_invariant_coordinate_bump (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (C : Chart F ζ hζ hF U A) {x : E C.n} (hx : x ∈ Metric.ball 0 C.radius) :
    ∃ b : E C.n → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) b ∧ HasCompactSupport b ∧
      tsupport b ⊆ Metric.ball 0 C.radius ∧
      (∀ y, 0 ≤ b y) ∧ 0 < b x ∧
      ∀ (g : C.G F ζ hζ hF U) y, b (C.orthogonal g y) = b y := by
  obtain ⟨f, hs, hc, hd, hb, hfx⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (Metric.isOpen_ball.mem_nhds hx)
  let b : E C.n → ℝ := fun y => ∑ g : C.G F ζ hζ hF U, f (C.orthogonal g y)
  have hb0 : ∀ y, 0 ≤ b y := by
    intro y
    exact Finset.sum_nonneg (fun g _ => (hb ⟨C.orthogonal g y, rfl⟩).1)
  have hbs : tsupport b ⊆ Metric.ball 0 C.radius := by
    have hfc : ∀ g : C.G F ζ hζ hF U,
        tsupport (fun y => f (C.orthogonal g y)) ⊆ Metric.ball 0 C.radius := by
      intro g y hy
      have ht : C.orthogonal g y ∈ tsupport f := by
        have hcont : Continuous (fun y : E C.n => C.orthogonal g y) :=
          (C.orthogonal g).continuous
        exact (hcont.closure_preimage_subset (Function.support f)) hy
      have hh := hs ht
      simpa only [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map] using hh
    have hsub : tsupport b ⊆ ⋃ g : C.G F ζ hζ hF U,
        tsupport (fun y => f (C.orthogonal g y)) := by
      apply closure_minimal
      · intro y hy
        by_contra hn
        have hz : ∀ g : C.G F ζ hζ hF U, f (C.orthogonal g y) = 0 := by
          intro g
          by_contra hnz
          exact hn (Set.mem_iUnion.mpr ⟨g, subset_tsupport _ hnz⟩)
        exact hy (by simp [b, hz])
      · exact isClosed_iUnion_of_finite (fun _ => isClosed_tsupport _)
    exact hsub.trans (Set.iUnion_subset hfc)
  refine ⟨b, ?_, ?_, hbs, hb0, ?_, ?_⟩
  · exact ContDiff.sum (fun g _ => hd.comp (C.orthogonal g).contDiff)
  · have hh : ∀ g : C.G F ζ hζ hF U,
        HasCompactSupport (fun y => f (C.orthogonal g y)) := by
      intro g
      exact hc.comp_homeomorph (C.orthogonal g).toHomeomorph
    convert (HasCompactSupport.finset_sum (s := Finset.univ) (fun g _ => hh g)) using 1
    ext y
    exact (Finset.sum_apply y Finset.univ (fun g y => f (C.orthogonal g y))).symm
  · have hle : f (C.orthogonal 1 x) ≤ b x :=
      Finset.single_le_sum (fun g _ => (hb ⟨C.orthogonal g x, rfl⟩).1) (Finset.mem_univ 1)
    have h1 : f (C.orthogonal 1 x) = 1 := by simpa using hfx
    linarith
  · intro g y
    apply Fintype.sum_bijective (fun h : C.G F ζ hζ hF U => h * g)
      (Group.mulRight_bijective g)
    intro h
    rw [map_mul]
    rfl

set_option maxHeartbeats 800000 in

theorem chart_ball_toBase_isOpenMap (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (C : Chart F ζ hζ hF U A) :
    IsOpenMap (Set.restrict (Metric.ball (0 : E C.n) C.radius)
      (C.toBase F ζ hζ hF U)) := by
  have he : IsOpenEmbedding (Set.restrict C.extendedDomain C.coordinates) := by
    refine ⟨C.coordinates_embedding, ?_⟩
    convert C.coordinates_open using 1
    ext z
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y.val, y.property, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, hy⟩, rfl⟩
  have hb : Metric.ball (0 : E C.n) C.radius ⊆ C.extendedDomain :=
    fun _ hx => C.closed_ball_in_extension (subset_closure hx)
  have hcoord : IsOpenMap
      (Set.restrict (Metric.ball (0 : E C.n) C.radius) C.coordinates) := by
    have hh := he.isOpenMap.comp (Metric.isOpen_ball.isOpenMap_inclusion hb)
    exact hh
  have hmap := A.components.isOpenMap.comp
    ((isOpenMap_sigmaMk (i := C.component)).comp
      ((KPCuspSiegel.isOpenMap_projection F
        (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative C.component))).comp hcoord))
  convert hmap using 1
  funext y
  change KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative C.component)
    (KPCuspSiegel.projection F _ (C.coordinates y.val)) =
    A.components ⟨C.component, KPCuspSiegel.projection F _ (C.coordinates y.val)⟩
  exact (A.components_formula C.component (KPCuspSiegel.projection F
      (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative C.component))
      (C.coordinates y.val))).symm

private theorem chart_toBase_continuousOn (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (C : Chart F ζ hζ hF U A) :
    ContinuousOn (C.toBase F ζ hζ hF U) C.extendedDomain := by
  have h : Continuous (fun z : KPFiniteCuspAtlas.SymmetricSpace F =>
      A.components ⟨C.component, KPCuspSiegel.projection F
        (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative C.component)) z⟩) :=
    A.components.continuous.comp (continuous_sigmaMk.comp continuous_quot_mk)
  convert h.comp_continuousOn C.smooth_coordinates.continuousOn using 1
  funext z
  exact (A.components_formula C.component _).symm

set_option maxHeartbeats 800000 in

theorem chart_descend_coordinate_bump (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (C : Chart F ζ hζ hF U A) (b : E C.n → ℝ)
    (hb : Continuous b) (hc : HasCompactSupport b)
    (hs : tsupport b ⊆ Metric.ball 0 C.radius)
    (hn : ∀ y, 0 ≤ b y)
    (hi : ∀ (g : C.G F ζ hζ hF U) y, b (C.orthogonal g y) = b y) :
    ∃ f : X F ζ hζ U → ℝ,
      Continuous f ∧ HasCompactSupport f ∧ tsupport f ⊆ C.O F ζ hζ hF U ∧
      (∀ x, 0 ≤ f x) ∧
      ∀ y ∈ C.extendedDomain, f (C.toBase F ζ hζ hF U y) = b y := by
  letI := quotient_hausdorff F ζ hζ hF U A
  let p := C.toBase F ζ hζ hF U
  let B := Metric.ball (0 : E C.n) C.radius
  have hBe : B ⊆ C.extendedDomain := fun _ hy =>
    C.closed_ball_in_extension (subset_closure hy)
  have hp := chart_toBase_continuousOn F ζ hζ hF U A C
  let lift : C.O F ζ hζ hF U → E C.n := fun x => x.property.choose
  have hl : ∀ x : C.O F ζ hζ hF U, lift x ∈ B ∧ p (lift x) = x :=
    fun x => x.property.choose_spec
  let f : X F ζ hζ U → ℝ := fun x =>
    if hx : x ∈ C.O F ζ hζ hF U then b (lift ⟨x, hx⟩) else 0
  have hformula : ∀ y ∈ B, f (p y) = b y := by
    intro y hy
    have hpy : p y ∈ C.O F ζ hζ hF U := ⟨y, hy, rfl⟩
    rw [show f (p y) = b (lift ⟨p y, hpy⟩) by simp [f, hpy]]
    obtain ⟨g, hg⟩ := (chart_base_fibers F ζ hζ hF U A C
      (hBe (hl ⟨p y, hpy⟩).1) (hBe hy)).mp (hl ⟨p y, hpy⟩).2
    exact (hi g _).symm.trans (congrArg b hg)
  have himage : IsCompact (p '' tsupport b) :=
    hc.image_of_continuousOn (hp.mono (hs.trans hBe))
  have hsupport : Function.support f ⊆ p '' tsupport b := by
    intro x hx
    by_cases hxO : x ∈ C.O F ζ hζ hF U
    · refine ⟨lift ⟨x, hxO⟩, ?_, (hl ⟨x, hxO⟩).2⟩
      apply subset_tsupport
      simpa [f, hxO] using hx
    · exact False.elim (hx (by simp [f, hxO]))
  have hts : tsupport f ⊆ p '' tsupport b :=
    closure_minimal hsupport himage.isClosed
  have hcont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hxO : x ∈ C.O F ζ hζ hF U
    · let y : B := ⟨lift ⟨x, hxO⟩, (hl ⟨x, hxO⟩).1⟩
      have hpB : Continuous (Set.restrict B p) :=
        continuousOn_iff_continuous_restrict.mp (hp.mono hBe)
      have hmap := (chart_ball_toBase_isOpenMap F ζ hζ hF U A C).map_nhds_eq
        (hpB.continuousAt (x := y))
      have hh : ContinuousAt (f ∘ Set.restrict B p) y := by
        have heq : f ∘ Set.restrict B p = b ∘ Subtype.val := by
          funext z
          exact hformula z z.property
        rw [heq]
        exact (hb.comp continuous_subtype_val).continuousAt
      change Filter.Tendsto f (nhds x) (nhds (f x))
      have hyx : Set.restrict B p y = x := (hl ⟨x, hxO⟩).2
      rw [hyx] at hmap
      rw [← hmap]
      simpa only [ContinuousAt, Filter.tendsto_map'_iff, Function.comp_apply, hyx] using hh
    · have hxS : x ∉ p '' tsupport b := by
        rintro ⟨y, hy, rfl⟩
        exact hxO ⟨y, hs hy, rfl⟩
      apply continuousAt_const.congr_of_eventuallyEq
      filter_upwards [himage.isClosed.isOpen_compl.mem_nhds hxS] with z hz
      exact (notMem_tsupport_iff_eventuallyEq.mp (fun ht => hz (hts ht))).self_of_nhds
  refine ⟨f, hcont, himage.of_isClosed_subset (isClosed_tsupport f) hts,
    hts.trans (Set.image_mono hs), ?_, ?_⟩
  · intro x
    dsimp [f]
    split_ifs
    · exact hn _
    · exact le_rfl
  · intro y hy
    by_cases hyB : y ∈ B
    · exact hformula y hyB
    · have hpy : p y ∉ C.O F ζ hζ hF U := by
        rintro ⟨z, hz, heq⟩
        have hnorm := chart_base_fiber_norm F ζ hζ hF U A C hy (hBe hz) heq.symm
        apply hyB
        simpa only [B, Metric.mem_ball, dist_zero_right, hnorm] using hz
      have hyb : b y = 0 := by
        by_contra hne
        exact hyB (hs (subset_tsupport b hne))
      change f (p y) = b y
      simp only [f, dif_neg hpy, hyb]

private theorem chart_action_smooth (γ : KPCuspArithmetic.PGL2 F) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : KPFiniteCuspAtlas.SymmetricSpace F => γ • z) := by
  change ContDiff ℝ (⊤ : ℕ∞) (KPCuspSiegel.action F γ)
  unfold KPCuspSiegel.action KPCuspSiegel.glAction
  exact (KPArch.productAction_contDiff _ _).of_le (by simp)

private theorem component_projection_invariant (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (j : Fin A.componentCount)
    (γ : KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative j))
    (z : KPFiniteCuspAtlas.SymmetricSpace F) :
    KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative j)
      (KPCuspSiegel.projection F _ (γ • z)) =
    KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative j)
      (KPCuspSiegel.projection F _ z) := by
  apply congrArg (KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative j))
  apply Quotient.sound
  apply MulAction.orbitRel_apply.mpr
  exact MulAction.mem_orbit_iff.mpr ⟨γ, rfl⟩

set_option maxHeartbeats 800000 in

theorem chart_descended_bump_smooth (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (C : Chart F ζ hζ hF U A) (b : E C.n → ℝ)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (f : X F ζ hζ U → ℝ)
    (hf : tsupport f ⊆ C.O F ζ hζ hF U)
    (hformula : ∀ y ∈ C.extendedDomain, f (C.toBase F ζ hζ hF U y) = b y)
    (j : Fin A.componentCount) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z =>
      f (KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative j)
        (KPCuspSiegel.projection F _ z))) := by
  let q : KPFiniteCuspAtlas.SymmetricSpace F → X F ζ hζ U := fun z =>
    KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative j)
      (KPCuspSiegel.projection F _ z)
  have hq : Continuous q := by
    convert A.components.continuous.comp (continuous_sigmaMk.comp
      (show Continuous (KPCuspSiegel.projection F
        (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative j))) from
          continuous_quot_mk)) using 1
    funext z
    exact (A.components_formula j _).symm
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : q z ∈ tsupport f
  · obtain ⟨y, hy, he⟩ := hf hz
    have heq := A.components.injective
      ((A.components_formula C.component _).trans
        (he.trans (A.components_formula j _).symm))
    have hj : C.component = j := (Sigma.mk.inj heq).1
    subst j
    have he' : KPCuspSiegel.projection F
        (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative C.component))
        (C.coordinates y) = KPCuspSiegel.projection F _ z :=
      eq_of_heq (Sigma.mk.inj heq).2
    obtain ⟨γ, hγ⟩ := MulAction.mem_orbit_iff.mp
      (MulAction.orbitRel_apply.mp (Quotient.exact he'))
    obtain ⟨inv, hinv, hleft⟩ := C.smooth_inverse
    let act : KPFiniteCuspAtlas.SymmetricSpace F → KPFiniteCuspAtlas.SymmetricSpace F :=
      fun w => (γ : KPCuspArithmetic.PGL2 F) • w
    have ha : ContDiff ℝ (⊤ : ℕ∞) act := chart_action_smooth F _
    have haz : act z ∈ C.coordinates '' C.extendedDomain := by
      refine ⟨y, C.closed_ball_in_extension (subset_closure hy), ?_⟩
      exact hγ.symm
    have hs : ContDiffAt ℝ (⊤ : ℕ∞) (fun w => b (inv (act w))) z :=
      hb.contDiffAt.comp z
        ((hinv.contDiffAt (C.coordinates_open.mem_nhds haz)).comp z ha.contDiffAt)
    apply hs.congr_of_eventuallyEq
    filter_upwards [ha.continuous.continuousAt.preimage_mem_nhds
      (C.coordinates_open.mem_nhds haz)] with w hw
    obtain ⟨v, hv, hev⟩ := hw
    have hh : inv (act w) = v := hev ▸ hleft v hv
    change f (q w) = b (inv (act w))
    rw [hh, ← hformula v hv]
    change f (q w) = f (q (C.coordinates v))
    rw [hev]
    exact congrArg f (component_projection_invariant F ζ hζ hF U A C.component γ w).symm
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hq.continuousAt.preimage_mem_nhds
      ((isClosed_tsupport f).isOpen_compl.mem_nhds hz)] with w hw
    exact image_eq_zero_of_notMem_tsupport hw

set_option maxHeartbeats 800000 in

theorem chart_scalar_bump (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (C : Chart F ζ hζ hF U A) {x : X F ζ hζ U}
    (hx : x ∈ C.O F ζ hζ hF U) :
    ∃ f : X F ζ hζ U → ℝ,
      Continuous f ∧ HasCompactSupport f ∧ tsupport f ⊆ C.O F ζ hζ hF U ∧
      (∀ y, 0 ≤ f y) ∧ 0 < f x ∧
      ∀ j, ContDiff ℝ (⊤ : ℕ∞) (fun z =>
        f (KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative j)
          (KPCuspSiegel.projection F _ z))) := by
  obtain ⟨y, hy, rfl⟩ := hx
  obtain ⟨b, hb, hc, hs, hn, hpos, hi⟩ :=
    chart_invariant_coordinate_bump F ζ hζ hF U A C hy
  obtain ⟨f, hfc, hfcomp, hfsub, hfn, hform⟩ :=
    chart_descend_coordinate_bump F ζ hζ hF U A C b hb.continuous hc hs hn hi
  refine ⟨f, hfc, hfcomp, hfsub, hfn, ?_, ?_⟩
  · rw [hform y (C.closed_ball_in_extension (subset_closure hy))]
    exact hpos
  · exact chart_descended_bump_smooth F ζ hζ hF U A C b hb f hfsub hform

theorem finite_smooth_chart_partition (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (hcharts : ∀ x : X F ζ hζ U, ∃ C : Chart F ζ hζ hF U A,
      IsOpen (C.O F ζ hζ hF U) ∧ x ∈ C.O F ζ hζ hF U)
    (K : Set (X F ζ hζ U)) (hK : IsCompact K) :
    Nonempty (FiniteSmoothChartPartition F ζ hζ hF U A K) := by
  classical
  by_cases hKe : K = ∅
  · refine ⟨{ count := 0
              empty_case := fun _ => rfl
              chart := Fin.elim0
              chart_open := fun i => Fin.elim0 i
              phi := Fin.elim0
              nonnegative_phi := fun i => Fin.elim0 i
              compact_phi := fun i => Fin.elim0 i
              support_phi := fun i => Fin.elim0 i
              smooth_phi := fun i => Fin.elim0 i
              neighborhood := ∅
              open_neighborhood := isOpen_empty
              covers_compact := by simp [hKe]
              partition := by simp }⟩
  choose C hCo hxC using hcharts
  choose b hb hc hs hn hpos hsm using
    fun x => chart_scalar_bump F ζ hζ hF U A (C x) (hxC x)
  obtain ⟨s, hcover⟩ := hK.elim_finite_subcover (fun x => {y | 0 < b x y})
    (fun x => isOpen_lt continuous_const (hb x)) (by
      intro x hx
      exact Set.mem_iUnion.mpr ⟨x, hpos x⟩)
  let e : Fin (Fintype.card s) ≃ s := (Fintype.equivFin s).symm
  let bs : Fin (Fintype.card s) → X F ζ hζ U → ℝ := fun i => b (e i)
  let S : X F ζ hζ U → ℝ := fun x => ∑ i, bs i x
  have hS : Continuous S := continuous_finsetSum _ (fun i _ => hb (e i))
  have hS0 : ∀ x, 0 ≤ S x := fun x => Finset.sum_nonneg (fun i _ => hn (e i) x)
  have hSK : ∀ x ∈ K, 0 < S x := by
    intro x hx
    obtain ⟨y, hys⟩ := Set.mem_iUnion.mp (hcover hx)
    obtain ⟨hy, hxy⟩ := Set.mem_iUnion.mp hys
    have he : (e (e.symm ⟨y, hy⟩) : X F ζ hζ U) = y := by simp
    have hle : bs (e.symm ⟨y, hy⟩) x ≤ S x :=
      Finset.single_le_sum (fun i _ => hn (e i) x) (Finset.mem_univ _)
    exact (show 0 < bs (e.symm ⟨y, hy⟩) x by simpa [bs, he] using hxy).trans_le hle
  obtain ⟨a, ha, haK⟩ := hK.exists_forall_le' hS.continuousOn hSK
  let δ := a / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let D : ℝ → ℝ := fun t => t + δ * Real.smoothTransition (2 - 2 * t / δ)
  have hD : ContDiff ℝ (⊤ : ℕ∞) D :=
    contDiff_id.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp
      (contDiff_const.sub ((contDiff_const.mul contDiff_id).div_const δ))))
  have hDpos : ∀ t, 0 ≤ t → 0 < D t := by
    intro t ht
    by_cases h : 0 < t
    · exact add_pos_of_pos_of_nonneg h
        (mul_nonneg hδ.le (Real.smoothTransition.nonneg _))
    · have ht0 : t = 0 := le_antisymm (not_lt.mp h) ht
      simp only [D, ht0, mul_zero, zero_div, sub_zero, zero_add,
        Real.smoothTransition.one_of_one_le (by norm_num : (1 : ℝ) ≤ 2), mul_one]
      exact hδ
  have hDeq : ∀ t, δ ≤ t → D t = t := by
    intro t ht
    have hd : 2 - 2 * t / δ ≤ 0 := by
      have hh := (le_div_iff₀ hδ).mpr (by nlinarith : 2 * δ ≤ 2 * t)
      linarith
    simp [D, Real.smoothTransition.zero_of_nonpos hd]
  let phi : Fin (Fintype.card s) → X F ζ hζ U → ℝ :=
    fun i x => bs i x / D (S x)
  have hts : ∀ i, tsupport (phi i) ⊆ tsupport (bs i) := by
    intro i
    apply closure_mono
    intro x hx
    exact fun hh => hx (by simp [phi, hh])
  refine ⟨{ count := Fintype.card s
            empty_case := fun hk => False.elim (hKe hk)
            chart := fun i => C (e i)
            chart_open := fun i => hCo (e i)
            phi := phi
            nonnegative_phi := fun i x => div_nonneg (hn (e i) x) (hDpos _ (hS0 x)).le
            compact_phi := fun i => (hc (e i)).of_isClosed_subset
              (isClosed_tsupport _) (hts i)
            support_phi := fun i => (hts i).trans (hs (e i))
            smooth_phi := ?_
            neighborhood := {x | δ < S x}
            open_neighborhood := isOpen_lt continuous_const hS
            covers_compact := ?_
            partition := ?_ }⟩
  · intro i j
    have hSj : ContDiff ℝ (⊤ : ℕ∞) (fun z =>
        S (KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative j)
          (KPCuspSiegel.projection F _ z))) :=
      ContDiff.sum (fun k _ => hsm (e k) j)
    exact (hsm (e i) j).div (hD.comp hSj) (fun z =>
      ne_of_gt (hDpos _ (hS0 _)))
  · intro x hx
    change δ < S x
    have hh := haK x hx
    dsimp [δ]
    linarith
  · intro x hx
    change δ < S x at hx
    change (∑ i, bs i x / D (S x)) = 1
    rw [← Finset.sum_div, hDeq _ hx.le]
    exact div_self (ne_of_gt (hδ.trans hx))

end DedekindZetaZeroFree.CoreChartLocalizers.CutoffConstruction

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.Cotangent.CountableShrinkingCharts
section







noncomputable section
open scoped Classical NumberField ENNReal
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContActualCotangentCountableShrinking

attribute [local instance 2000]
  KPContSectorQuotientRelationsComparison.instMeasurableSpaceRawXU

open KPContSectorPhaseComponentCharts KPContSectorCoveredQuotientVocabulary
open KPContSectorScalarLineAlgebra KPContSectorSmoothFramesSupport

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)

structure ShrunkChart where
  component : Fin (H.atlas U).componentCount
  center : SymmetricSpace F
  larger : OrbifoldChart F ζ hζ U R P H component center
  domain : Set (SymmetricSpace F)
  domain_open : IsOpen domain
  closure_compact : IsCompact (closure domain)
  closure_subset : closure domain ⊆ larger.neighborhood
  invariant : ∀ σ : MulAction.stabilizer (Component F ζ hζ U R P H component) center,
    (fun y : SymmetricSpace F => (σ.val : KPCuspArithmetic.PGL2 F) • y) '' domain = domain

namespace ShrunkChart

variable {F ζ hζ U R P H}
variable (C : ShrunkChart F ζ hζ U R P H)

abbrev Isotropy := MulAction.stabilizer (Component F ζ hζ U R P H C.component) C.center

def intoLarger (y : C.domain) : C.larger.neighborhood :=
  ⟨y.val, C.closure_subset (subset_closure y.property)⟩

def toBase (y : C.domain) : KPFiniteCuspAtlas.rawXU F ζ hζ U :=
  KPFiniteCuspAtlas.componentMap F ζ hζ U ((H.atlas U).representative C.component)
    (KPCuspSiegel.projection F (Component F ζ hζ U R P H C.component) y.val)

def baseDomain : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U) := Set.range C.toBase

def quotientMap (y : C.domain) : C.baseDomain := ⟨C.toBase y, Set.mem_range_self y⟩

def action (σ : C.Isotropy) (y : C.domain) : C.domain :=
  ⟨(σ.val : KPCuspArithmetic.PGL2 F) • y.val, by
    have h := Set.mem_image_of_mem
      (fun z : SymmetricSpace F => (σ.val : KPCuspArithmetic.PGL2 F) • z) y.property
    exact (congrArg (fun s : Set (SymmetricSpace F) =>
      (σ.val : KPCuspArithmetic.PGL2 F) • y.val ∈ s) (C.invariant σ)).mp h⟩

def lineAction (σ : C.Isotropy) (v : Coefficient F ζ hζ U) : Coefficient F ζ hζ U :=
  phaseTransport F ζ hζ U (((H.atlas U).line C.component).rho σ.val) v

def frame (y : C.domain) : Coefficient F ζ hζ U ≃ₗᵢ[ℂ] Coefficient F ζ hζ U :=
  liftFrame F ζ hζ U y.val

def coefficient (s : Sections F ζ hζ U R P H) (y : C.domain) : Coefficient F ζ hζ U :=
  liftCoefficient F ζ hζ U R P H s C.component y.val

def liftedMeasure : Measure C.domain :=
  ((H.disintegration U).componentWeight C.component /
    (Nat.card C.Isotropy : ℝ≥0∞)) •
      Measure.comap (Subtype.val : C.domain → SymmetricSpace F)
        ((KPArch.hyperbolicVolume (KPCuspLogShape.dimension F)).restrict C.domain)

structure Properties : Prop where
  finite_isotropy : Finite C.Isotropy
  base_open : IsOpen C.baseDomain
  base_measurable : MeasurableSet C.baseDomain
  domain_borel : BorelSpace C.domain
  base_borel : BorelSpace C.baseDomain
  continuous : Continuous C.toBase
  measurable : Measurable C.toBase
  quotient : IsQuotientMap C.quotientMap
  orbit_fibers : ∀ y z : C.domain,
    C.toBase y = C.toBase z ↔ ∃ σ : C.Isotropy, C.action σ y = z
  image_in_larger : C.baseDomain ⊆
    baseChartImage F ζ hζ U R P H C.component C.center C.larger
  normalization_positive : 0 < (H.disintegration U).componentWeight C.component
  normalization_finite : (H.disintegration U).componentWeight C.component < ⊤
  exact_pushforward : Measure.map C.toBase C.liftedMeasure =
    (KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U).restrict C.baseDomain
  frame_unitary : ∀ (y : C.domain) (v : Coefficient F ζ hζ U), ‖C.frame y v‖ = ‖v‖
  frame_equivariant : ∀ (σ : C.Isotropy) (y : C.domain) (v : Coefficient F ζ hζ U),
    C.frame (C.action σ y) (C.lineAction σ v) = C.lineAction σ (C.frame y v)
  coefficient_equivariant : ∀ (s : Sections F ζ hζ U R P H)
    (σ : C.Isotropy) (y : C.domain),
    C.coefficient s (C.action σ y) = C.lineAction σ (C.coefficient s y)
  scalar_restriction : ∀ (f : GenuineCoveredScalars F ζ hζ U) (y : C.domain),
    (C.coefficient (S F ζ hζ U R P H f) y : ℂ) =
      (J F ζ hζ U f).val (y.val, (H.atlas U).representative C.component)

end ShrunkChart

structure CountableCover where
  chart : ℕ → ShrunkChart F ζ hζ U R P H
  properties : ∀ n, (chart n).Properties
  covers : (⋃ n, (chart n).baseDomain) = Set.univ

structure QuotientRegularity : Prop where
  second_countable : SecondCountableTopology (KPFiniteCuspAtlas.rawXU F ζ hζ U)
  quotient_borel : BorelSpace (KPFiniteCuspAtlas.rawXU F ζ hζ U)
  lifted_second_countable : SecondCountableTopology (SymmetricSpace F)
  lifted_borel : BorelSpace (SymmetricSpace F)

namespace Construction

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}

private theorem component_open (i : Fin (H.atlas U).componentCount) :
    IsOpenEmbedding (KPFiniteCuspAtlas.componentMap F ζ hζ U ((H.atlas U).representative i)) := by
  have he : KPFiniteCuspAtlas.componentMap F ζ hζ U ((H.atlas U).representative i) =
      (H.atlas U).components ∘ Sigma.mk i := by
    funext x; exact ((H.atlas U).components_formula i x).symm
  rw [he]
  exact (H.atlas U).components.isOpenEmbedding.comp IsOpenEmbedding.sigmaMk

private theorem projection_open (i : Fin (H.atlas U).componentCount) :
    IsOpenMap (KPCuspSiegel.projection F (Component F ζ hζ U R P H i)) := by
  letI : ContinuousConstSMul (Component F ζ hζ U R P H i) (SymmetricSpace F) :=
    ⟨fun g => KPCuspSiegel.continuous_action F g.val⟩
  exact isOpenMap_quotient_mk'_mul

 theorem base_open (C : ShrunkChart F ζ hζ U R P H) : IsOpen C.baseDomain := by
  have he : C.baseDomain =
      KPFiniteCuspAtlas.componentMap F ζ hζ U ((H.atlas U).representative C.component) ''
        (KPCuspSiegel.projection F (Component F ζ hζ U R P H C.component) '' C.domain) := by
    ext z; simp [ShrunkChart.baseDomain, ShrunkChart.toBase]
  rw [he]
  exact (component_open C.component).isOpenMap _ ((projection_open C.component) _ C.domain_open)

private theorem base_continuous (C : ShrunkChart F ζ hζ U R P H) : Continuous C.toBase :=
  (component_open C.component).continuous.comp (continuous_quotient_mk'.comp continuous_subtype_val)

private theorem base_quotient (C : ShrunkChart F ζ hζ U R P H) : IsQuotientMap C.quotientMap := by
  have hopen : IsOpenMap C.toBase :=
    ((component_open C.component).isOpenMap.comp (projection_open C.component)).domRestrict C.domain_open
  exact (hopen.codRestrict (fun x => Set.mem_range_self x)).isQuotientMap
    ((base_continuous C).subtype_mk (fun x => Set.mem_range_self x))
    (fun ⟨x, y, hy⟩ => ⟨y, Subtype.ext hy⟩)

private theorem separated (C : ShrunkChart F ζ hζ U R P H)
    (g : Component F ζ hζ U R P H C.component) (x : SymmetricSpace F)
    (hx : x ∈ C.domain) (hg : g • x ∈ C.domain) : g ∈ C.Isotropy := by
  let g' : ArchComponent F ζ hζ U R P H C.component :=
    ⟨complexProjectiveEmbedding F g.val, Subgroup.mem_map.mpr ⟨g.val,g.property,rfl⟩⟩
  have hh : g' ∈ MulAction.stabilizer _ C.center :=
    C.larger.separated g' ⟨g • x,
      ⟨x,C.closure_subset (subset_closure hx),complexProjectiveEmbedding_smul F g.val x⟩,
      C.closure_subset (subset_closure hg)⟩
  apply MulAction.mem_stabilizer_iff.mpr
  have ht := MulAction.mem_stabilizer_iff.mp hh
  change complexProjectiveEmbedding F g.val • C.center = C.center at ht
  rwa [complexProjectiveEmbedding_smul] at ht

private theorem base_fibers (C : ShrunkChart F ζ hζ U R P H) (y z : C.domain) :
    C.toBase y = C.toBase z ↔ ∃ σ : C.Isotropy, C.action σ y = z := by
  constructor
  · intro he
    have hh := (component_open C.component).injective he
    obtain ⟨g,hg⟩ := Quotient.exact hh
    change g • z.val = y.val at hg
    refine ⟨⟨g⁻¹, separated C g⁻¹ y.val y.property ?_⟩, ?_⟩
    · simpa [← hg] using z.property
    · apply Subtype.ext; change g⁻¹ • y.val = z.val; rw [← hg, inv_smul_smul]
  · rintro ⟨σ,he⟩
    apply congrArg (KPFiniteCuspAtlas.componentMap F ζ hζ U ((H.atlas U).representative C.component))
    exact Quotient.sound ⟨σ.val⁻¹, by
      change σ.val⁻¹ • z.val = y.val
      have h := congrArg Subtype.val he
      change σ.val • y.val = z.val at h
      rw [← h, inv_smul_smul]⟩

private theorem shrink_exists (i : Fin (H.atlas U).componentCount) (p : SymmetricSpace F) :
    ∃ C : ShrunkChart F ζ hζ U R P H, C.component = i ∧ C.center = p ∧ p ∈ C.domain := by
  let O := Classical.choice (orbifoldChart_exists F ζ hζ U R P H i p)
  letI : Finite (MulAction.stabilizer (Component F ζ hζ U R P H i) p) :=
    chart_stabilizer_finite F ζ hζ U R P H i p O
  letI := Fintype.ofFinite (MulAction.stabilizer (Component F ζ hζ U R P H i) p)
  obtain ⟨W,hWo,hpW,hWsub,hWc⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x := p)) O.isOpen (Set.singleton_subset_iff.mpr O.center_mem)
  let V := ⋂ g : MulAction.stabilizer (Component F ζ hζ U R P H i) p,
    (fun x : SymmetricSpace F => (g.val : KPCuspArithmetic.PGL2 F) • x) ⁻¹' W
  have hopen : IsOpen V := isOpen_iInter_of_finite fun g =>
    hWo.preimage (KPCuspSiegel.continuous_action F g.val.val)
  have hsub : V ⊆ W := by
    intro x hx
    simpa using Set.mem_iInter.mp hx (1 : MulAction.stabilizer (Component F ζ hζ U R P H i) p)
  have hp : p ∈ V := by
    apply Set.mem_iInter.mpr; intro g
    change g.val • p ∈ W
    rw [MulAction.mem_stabilizer_iff.mp g.property]
    exact hpW (Set.mem_singleton p)
  refine ⟨⟨i,p,O,V,hopen,hWc.of_isClosed_subset isClosed_closure (closure_mono hsub),
    (closure_mono hsub).trans hWsub,?_⟩,rfl,rfl,hp⟩
  intro g
  ext x; constructor
  · rintro ⟨y,hy,rfl⟩
    apply Set.mem_iInter.mpr; intro h
    simpa only [Set.mem_preimage, Subgroup.coe_mul, ← mul_smul] using Set.mem_iInter.mp hy (h*g)
  · intro hx
    refine ⟨(g.val : KPCuspArithmetic.PGL2 F)⁻¹ • x,?_, smul_inv_smul _ _⟩
    apply Set.mem_iInter.mpr; intro h
    simpa only [Set.mem_preimage, Subgroup.coe_mul, Subgroup.coe_inv, ← mul_smul]
      using Set.mem_iInter.mp hx (h*g⁻¹)

private theorem exact_measure (C : ShrunkChart F ζ hζ U R P H) :
    Measure.map C.toBase C.liftedMeasure =
      (KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U).restrict C.baseDomain := by
  let Γ := Component F ζ hζ U R P H C.component
  let μ := KPArch.hyperbolicVolume (KPCuspLogShape.dimension F)
  let π := KPCuspSiegel.projection F Γ
  let j := KPFiniteCuspAtlas.componentMap F ζ hζ U ((H.atlas U).representative C.component)
  letI : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ) (M := F)
  letI : Countable (Matrix (Fin 2) (Fin 2) F) := by change Countable (Fin 2 → Fin 2 → F); infer_instance
  letI : Countable (Matrix.GeneralLinearGroup (Fin 2) F) :=
    Function.Injective.countable Units.val_injective
  letI : Countable (KPCuspArithmetic.PGL2 F) :=
    Function.Surjective.countable Matrix.ProjGenLinGroup.mk_surjective
  letI : Finite C.Isotropy := chart_stabilizer_finite F ζ hζ U R P H C.component C.center C.larger
  letI := Fintype.ofFinite C.Isotropy
  letI : MeasurableConstSMul Γ (SymmetricSpace F) :=
    ⟨fun g => (KPFiniteAdelicCuspEnds.arch_smul_measurePreserving F g.val).measurable⟩
  letI : SMulInvariantMeasure Γ (SymmetricSpace F) μ := by
    constructor; intro g s hs
    have hp := KPFiniteAdelicCuspEnds.arch_smul_measurePreserving F g.val
    change (KPArch.hyperbolicVolume _) ((fun z => g.val • z) ⁻¹' s) = _
    rw [← Measure.map_apply hp.measurable hs, hp.map_eq]
  have hp : Measurable π := measurable_quotient_mk''
  letI : OpensMeasurableSpace (KPCuspSiegel.OrbitQuotient F Γ) := ⟨by
    exact MeasurableSpace.generateFrom_le (fun s hs =>
      measurableSet_quotient.mpr ((hs.preimage (show Continuous π from continuous_quotient_mk')).measurableSet))⟩
  have hj : Measurable j := (component_open C.component).continuous.measurable
  open scoped Pointwise in
  have hinv (g : C.Isotropy) : (g.val : Γ) • C.domain = C.domain := C.invariant g
  have hl : Measure.map π ((Fintype.card C.Isotropy : ℝ≥0∞)⁻¹ • μ.restrict C.domain) =
      (KPFiniteCuspAtlas.quotientVolume F Γ ((H.atlas U).cuspAtlas C.component).fundamentalDomain).restrict
        (π '' C.domain) :=
    CoreChartLocalizers.CutoffConstruction.finite_isotropy_quotient_measure
      μ (MulAction.stabilizer Γ C.center) ((H.atlas U).cuspAtlas C.component).fundamentalDomain C.domain
      ((H.atlas U).cuspAtlas C.component).measurable_fundamentalDomain C.domain_open.measurableSet
      ((H.atlas U).cuspAtlas C.component).isFundamentalDomain hinv (separated C)
  have hB : C.baseDomain = j '' (π '' C.domain) := by
    ext z; simp [ShrunkChart.baseDomain, ShrunkChart.toBase, j, π, Γ]
  have hsub : C.baseDomain ⊆ Set.range j := by rw [hB]; exact Set.image_subset_range _ _
  have hpre : j ⁻¹' C.baseDomain = π '' C.domain := by
    rw [hB, Set.preimage_image_eq _ (component_open C.component).injective]
  have hb : C.toBase = j ∘ π ∘ Subtype.val := rfl
  have hμ : Measure.map C.toBase C.liftedMeasure =
      (H.disintegration U).componentWeight C.component •
        Measure.map j (Measure.map π ((Fintype.card C.Isotropy : ℝ≥0∞)⁻¹ • μ.restrict C.domain)) := by
    unfold ShrunkChart.liftedMeasure
    rw [Nat.card_eq_fintype_card, div_eq_mul_inv, mul_smul,
      Measure.map_smul _ (base_continuous C).measurable.aemeasurable]
    congr 1
    rw [Measure.map_smul _ (base_continuous C).measurable.aemeasurable, hb, ← Function.comp_assoc,
      ← Measure.map_map (hj.comp hp) measurable_subtype_coe,
      map_comap_subtype_coe C.domain_open.measurableSet,
      Measure.restrict_restrict_of_subset Set.Subset.rfl,
      ← Measure.map_map hj hp, Measure.map_smul _ hp.aemeasurable,
      Measure.map_smul _ hj.aemeasurable]
  rw [hμ, hl, ← hpre, ← Measure.restrict_map hj (base_open C).measurableSet,
    ← Measure.restrict_smul]
  have hm := congrArg (fun ν : Measure (KPFiniteCuspAtlas.rawXU F ζ hζ U) => ν.restrict C.baseDomain)
    ((H.disintegration U).component_measure C.component)
  rw [Measure.restrict_restrict_of_subset hsub] at hm
  exact hm.symm

private theorem all_properties (C : ShrunkChart F ζ hζ U R P H) : C.Properties := by
  refine ⟨chart_stabilizer_finite F ζ hζ U R P H C.component C.center C.larger,
    base_open C, (base_open C).measurableSet, inferInstance, inferInstance,
    base_continuous C, (base_continuous C).measurable, base_quotient C, base_fibers C, ?_,
    (H.disintegration U).positive_componentWeight C.component,
    (H.disintegration U).finite_componentWeight C.component, exact_measure C, ?_, ?_, ?_, ?_⟩
  · rintro z ⟨y,rfl⟩
    refine ⟨KPCuspSiegel.projection F (Component F ζ hζ U R P H C.component) y.val,
      ⟨y.val, C.closure_subset (subset_closure y.property),rfl⟩, ?_⟩
    exact (H.atlas U).components_formula C.component _
  · intro y v; exact liftFrame_unitary F ζ hζ U y.val v
  · intro σ y v
    exact liftFrame_equivariant F ζ hζ U R P H C.component σ.val y.val v
  · intro s σ y
    exact (liftCoefficient_transition F ζ hζ U R P H s C.component σ.val y.val).1
  · intro f y
    exact congrFun (lift_restriction_commutes F ζ hζ U R P H f C.component C.domain) y

private theorem regularity : QuotientRegularity F ζ hζ U := by
  exact ⟨inferInstance,inferInstance,inferInstance,inferInstance⟩

private theorem cover_exists : Nonempty (CountableCover F ζ hζ U R P H) := by
  have hcover : ∀ x : KPFiniteCuspAtlas.rawXU F ζ hζ U,
      ∃ C : ShrunkChart F ζ hζ U R P H, x ∈ C.baseDomain := by
    intro x
    obtain ⟨⟨i,q⟩,rfl⟩ := (H.atlas U).components.surjective x
    obtain ⟨p,rfl⟩ := Quotient.mk_surjective q
    obtain ⟨C,hi,hp,hmem⟩ := shrink_exists (H := H) i p
    refine ⟨C, ⟨⟨p,hmem⟩,?_⟩⟩
    change KPFiniteCuspAtlas.componentMap F ζ hζ U ((H.atlas U).representative C.component)
      (KPCuspSiegel.projection F (Component F ζ hζ U R P H C.component) p) = _
    rw [hi]
    exact ((H.atlas U).components_formula i _).symm
  choose chart hchart using hcover
  letI : Nonempty (KPFiniteCuspAtlas.rawXU F ζ hζ U) := ⟨Quotient.mk _ (0,1)⟩
  letI : SecondCountableTopology (KPFiniteCuspAtlas.rawXU F ζ hζ U) :=
    (regularity (F := F) (ζ := ζ) (hζ := hζ) (U := U)).second_countable
  letI : HereditarilyLindelofSpace (KPFiniteCuspAtlas.rawXU F ζ hζ U) :=
    SecondCountableTopology.toHereditarilyLindelof
  letI : LindelofSpace (KPFiniteCuspAtlas.rawXU F ζ hζ U) := HereditarilyLindelof.to_Lindelof
  obtain ⟨s,hsc,hscov⟩ := isLindelof_univ.elim_countable_subcover
    (fun x => (chart x).baseDomain) (fun x => base_open (chart x)) (by
      intro x hx; exact Set.mem_iUnion.mpr ⟨x,hchart x⟩)
  let x₀ : KPFiniteCuspAtlas.rawXU F ζ hζ U := Quotient.mk _ (0,1)
  obtain ⟨seq,hseq⟩ := (Set.countable_iff_exists_subset_range).mp hsc
  refine ⟨⟨fun n => chart (seq n), fun n => all_properties _, ?_⟩⟩
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp (hscov (Set.mem_univ x))
  obtain ⟨n,hn⟩ := hseq hy
  exact Set.mem_iUnion.mpr ⟨n, hn ▸ hxy⟩

end Construction

theorem every_shrunkChart_properties (C : ShrunkChart F ζ hζ U R P H) : C.Properties :=
  Construction.all_properties C

theorem quotientRegularity :
    QuotientRegularity F ζ hζ U :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

end DedekindZetaZeroFree.KPContActualCotangentCountableShrinking

namespace DedekindZetaZeroFree

theorem kp_cont_actual_cotangent_countable_shrinking
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P) :
    KPContActualCotangentCountableShrinking.QuotientRegularity F ζ hζ U ∧
      Nonempty (KPContActualCotangentCountableShrinking.CountableCover F ζ hζ U R P H) := by
  exact ⟨KPContActualCotangentCountableShrinking.quotientRegularity F ζ hζ U,
    KPContActualCotangentCountableShrinking.Construction.cover_exists⟩

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.Cotangent.BorelCoverRefinement
section






noncomputable section
open scoped Classical NumberField ENNReal
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContActualCotangentBorelRefinement

open KPContActualCotangentCountableShrinking

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}
variable (C : CountableCover F ζ hζ U R P H)

def basePiece (n : ℕ) : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U) :=
  disjointed (fun k => (C.chart k).baseDomain) n

def liftedPiece (n : ℕ) : Set (C.chart n).domain :=
  (C.chart n).toBase ⁻¹' basePiece C n

structure Properties : Prop where
  base_measurable : ∀ n, MeasurableSet (basePiece C n)
  base_subset : ∀ n, basePiece C n ⊆ (C.chart n).baseDomain
  pairwise_disjoint : Pairwise (fun n m => Disjoint (basePiece C n) (basePiece C m))
  covers : (⋃ n, basePiece C n) = Set.univ
  lifted_measurable : ∀ n, MeasurableSet (liftedPiece C n)
  lifted_invariant : ∀ n (σ : (C.chart n).Isotropy),
    (C.chart n).action σ '' liftedPiece C n = liftedPiece C n
  exact_pushforward : ∀ n,
    Measure.map (C.chart n).toBase
        ((C.chart n).liftedMeasure.restrict (liftedPiece C n)) =
      (KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U).restrict (basePiece C n)
  lintegral_eq_tsum : ∀ (h : KPFiniteCuspAtlas.rawXU F ζ hζ U → ℝ≥0∞),
    Measurable h →
      (∫⁻ x, h x ∂(KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U)) =
        ∑' n, ∫⁻ y in liftedPiece C n, h ((C.chart n).toBase y)
          ∂(C.chart n).liftedMeasure
  integrableOn_lifted : ∀ (h : KPFiniteCuspAtlas.rawXU F ζ hζ U → ℂ),
    Integrable h (KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U) →
      ∀ n, IntegrableOn (fun y => h ((C.chart n).toBase y))
        (liftedPiece C n) (C.chart n).liftedMeasure
  summable_integrals : ∀ (h : KPFiniteCuspAtlas.rawXU F ζ hζ U → ℂ),
    Integrable h (KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U) →
      Summable (fun n => ∫ y in liftedPiece C n, h ((C.chart n).toBase y)
        ∂(C.chart n).liftedMeasure)
  integral_eq_tsum : ∀ (h : KPFiniteCuspAtlas.rawXU F ζ hζ U → ℂ),
    Integrable h (KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U) →
      (∫ x, h x ∂(KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U)) =
        ∑' n, ∫ y in liftedPiece C n, h ((C.chart n).toBase y)
          ∂(C.chart n).liftedMeasure

end DedekindZetaZeroFree.KPContActualCotangentBorelRefinement

namespace DedekindZetaZeroFree

open KPContActualCotangentBorelRefinement

theorem kp_cont_actual_cotangent_borel_refinement
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (C : KPContActualCotangentCountableShrinking.CountableCover F ζ hζ U R P H) :
    KPContActualCotangentBorelRefinement.Properties C := by
  classical
  let μ : Measure (KPFiniteCuspAtlas.rawXU F ζ hζ U) :=
    KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U
  have hbase : ∀ n, MeasurableSet (basePiece C n) := fun n =>
    MeasurableSet.disjointed (fun k => (C.properties k).base_measurable) n
  have hsub : ∀ n, basePiece C n ⊆ (C.chart n).baseDomain := fun n =>
    disjointed_subset (fun k => (C.chart k).baseDomain) n
  have hdisj : Pairwise (fun n m => Disjoint (basePiece C n) (basePiece C m)) := by
    simpa only [basePiece] using disjoint_disjointed (fun k => (C.chart k).baseDomain)
  have hcov : (⋃ n, basePiece C n) = Set.univ := by
    have h : (⋃ n, basePiece C n) = ⋃ n, (C.chart n).baseDomain := by
      simp only [basePiece, iUnion_disjointed]
    rw [h]; exact C.covers
  have htoBase_action : ∀ (n : ℕ) (σ : (C.chart n).Isotropy) (y : (C.chart n).domain),
      (C.chart n).toBase ((C.chart n).action σ y) = (C.chart n).toBase y := by
    intro n σ y
    exact (((C.properties n).orbit_fibers y ((C.chart n).action σ y)).mpr ⟨σ, rfl⟩).symm
  have haction_cancel : ∀ (n : ℕ) (σ : (C.chart n).Isotropy) (y : (C.chart n).domain),
      (C.chart n).action σ ((C.chart n).action σ⁻¹ y) = y := by
    intro n σ y
    apply Subtype.ext
    simp only [KPContActualCotangentCountableShrinking.ShrunkChart.action, Subtype.coe_mk]
    rw [← mul_smul]
    have h1 : (σ.val : KPCuspArithmetic.PGL2 F) * (σ⁻¹).val = 1 := by
      have h2 : ((σ * σ⁻¹ : (C.chart n).Isotropy) : KPCuspArithmetic.PGL2 F) = 1 := by
        rw [mul_inv_cancel]; simp
      simpa using h2
    rw [h1, one_smul]
  have hlmeas : ∀ n, MeasurableSet (liftedPiece C n) := fun n =>
    (C.properties n).measurable (hbase n)
  have hinv : ∀ n (σ : (C.chart n).Isotropy),
      (C.chart n).action σ '' liftedPiece C n = liftedPiece C n := by
    intro n σ
    refine Set.Subset.antisymm ?_ ?_
    · rintro x ⟨y, hy, rfl⟩
      show (C.chart n).toBase ((C.chart n).action σ y) ∈ basePiece C n
      rw [htoBase_action n σ y]
      exact hy
    · intro y hy
      refine ⟨(C.chart n).action σ⁻¹ y, ?_, haction_cancel n σ y⟩
      show (C.chart n).toBase ((C.chart n).action σ⁻¹ y) ∈ basePiece C n
      rw [htoBase_action n σ⁻¹ y]
      exact hy
  have hexact : ∀ n,
      Measure.map (C.chart n).toBase ((C.chart n).liftedMeasure.restrict (liftedPiece C n)) =
        μ.restrict (basePiece C n) := by
    intro n
    rw [liftedPiece,
      ← Measure.restrict_map (C.properties n).measurable (hbase n),
      (C.properties n).exact_pushforward]
    rw [Measure.restrict_restrict (hbase n), Set.inter_eq_left.mpr (hsub n)]
  have hlin : ∀ (h : KPFiniteCuspAtlas.rawXU F ζ hζ U → ℝ≥0∞), Measurable h →
      (∫⁻ x, h x ∂μ) =
        ∑' n, ∫⁻ y in liftedPiece C n, h ((C.chart n).toBase y)
          ∂(C.chart n).liftedMeasure := by
    intro h hh
    have h1 : (∫⁻ x, h x ∂μ) = ∫⁻ x in ⋃ n, basePiece C n, h x ∂μ := by
      rw [hcov, Measure.restrict_univ]
    rw [h1, lintegral_iUnion (fun n => hbase n) hdisj h]
    refine tsum_congr fun n => ?_
    rw [← hexact n]
    exact lintegral_map hh (C.properties n).measurable
  have hterm : ∀ (h : KPFiniteCuspAtlas.rawXU F ζ hζ U → ℂ), Integrable h μ → ∀ n,
      (∫ x in basePiece C n, h x ∂μ) =
        ∫ y in liftedPiece C n, h ((C.chart n).toBase y)
          ∂(C.chart n).liftedMeasure := by
    intro h hint n
    have hmap := hexact n
    have haesm : AEStronglyMeasurable h
        (Measure.map (C.chart n).toBase
          ((C.chart n).liftedMeasure.restrict (liftedPiece C n))) := by
      rw [hmap]; exact hint.integrableOn.aestronglyMeasurable
    rw [← hmap]
    exact integral_map (C.properties n).measurable.aemeasurable haesm
  have hint_lifted : ∀ (h : KPFiniteCuspAtlas.rawXU F ζ hζ U → ℂ), Integrable h μ → ∀ n,
      IntegrableOn (fun y => h ((C.chart n).toBase y))
        (liftedPiece C n) (C.chart n).liftedMeasure := by
    intro h hint n
    have hmap := hexact n
    have hint' : Integrable h
        (Measure.map (C.chart n).toBase
          ((C.chart n).liftedMeasure.restrict (liftedPiece C n))) := by
      rw [hmap]; exact hint.integrableOn
    exact (integrable_map_measure hint'.aestronglyMeasurable
      (C.properties n).measurable.aemeasurable).mp hint'
  have hsum : ∀ (h : KPFiniteCuspAtlas.rawXU F ζ hζ U → ℂ), Integrable h μ →
      Summable (fun n => ∫ y in liftedPiece C n, h ((C.chart n).toBase y)
        ∂(C.chart n).liftedMeasure) := by
    intro h hint
    have hhs := hasSum_integral_iUnion (μ := μ) (s := fun n => basePiece C n) (f := h)
      (fun n => hbase n) hdisj (by rw [hcov]; exact hint.integrableOn)
    simpa only [hterm h hint] using hhs.summable
  have hint_eq : ∀ (h : KPFiniteCuspAtlas.rawXU F ζ hζ U → ℂ), Integrable h μ →
      (∫ x, h x ∂μ) =
        ∑' n, ∫ y in liftedPiece C n, h ((C.chart n).toBase y)
          ∂(C.chart n).liftedMeasure := by
    intro h hint
    have hhs := hasSum_integral_iUnion (μ := μ) (s := fun n => basePiece C n) (f := h)
      (fun n => hbase n) hdisj (by rw [hcov]; exact hint.integrableOn)
    have h1 : (∫ x, h x ∂μ) = ∫ x in ⋃ n, basePiece C n, h x ∂μ := by
      rw [hcov, Measure.restrict_univ]
    rw [h1, ← hhs.tsum_eq]
    exact tsum_congr fun n => hterm h hint n
  exact ⟨hbase, hsub, hdisj, hcov, hlmeas, hinv, hexact, hlin,
    hint_lifted, hsum, hint_eq⟩

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.SmoothPartitions.PositiveBumps
section






noncomputable section
open scoped Classical NumberField ENNReal
open MeasureTheory Topology
namespace DedekindZetaZeroFree.KPContActualSectorPositiveBumps
open KPContActualCotangentCountableShrinking KPContSectorCoveredQuotientVocabulary
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}

structure PositiveBumps {n : ℕ} (C : Fin n → ShrunkChart F ζ hζ U R P H) (K O : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U)) where
  bump : Fin n → KPFiniteCuspAtlas.rawXU F ζ hζ U → ℝ
  continuous : ∀ i, Continuous (bump i)
  smooth : ∀ i (c : KPFiniteCuspAtlas.FiniteCover F ζ hζ),
    ContDiff ℝ (⊤ : ℕ∞) (fun x : SymmetricSpace F => bump i (Quotient.mk _ (x,c)))
  nonnegative : ∀ i x, 0 ≤ bump i x
  compact_support : ∀ i, HasCompactSupport (bump i)
  support_subset : ∀ i, tsupport (bump i) ⊆ (C i).baseDomain ∩ O
  positive_sum : ∀ x ∈ K, 0 < ∑ i, bump i x
  lift : Fin n → SymmetricSpace F → ℝ
  lift_smooth : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (lift i)
  lift_compact_support : ∀ i, HasCompactSupport (lift i)
  lift_support_subset : ∀ i, tsupport (lift i) ⊆ (C i).domain
  lift_invariant : ∀ i (σ : (C i).Isotropy) x, lift i ((σ.val : KPCuspArithmetic.PGL2 F) • x) = lift i x
  lift_restriction : ∀ i (x : (C i).domain), lift i x.val = bump i ((C i).toBase x)
  lift_zero_outside : ∀ i x, x ∉ (C i).domain → lift i x = 0

namespace Construction
open KPContSectorPhaseComponentCharts

 def Q (C : ShrunkChart F ζ hζ U R P H) (x : SymmetricSpace F) : KPFiniteCuspAtlas.rawXU F ζ hζ U :=
  Quotient.mk _ (x,(H.atlas U).representative C.component)
private theorem Q_cont (C : ShrunkChart F ζ hζ U R P H) : Continuous (Q C) :=
  continuous_quotient_mk'.comp (continuous_id.prodMk continuous_const)
private theorem act_smooth (γ : KPCuspArithmetic.PGL2 F) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : SymmetricSpace F => γ • x) := by
  change ContDiff ℝ (⊤ : ℕ∞) (KPCuspSiegel.action F γ)
  unfold KPCuspSiegel.action KPCuspSiegel.glAction
  exact (KPArch.productAction_contDiff _ _).of_le (by simp)
private theorem Q_inv (C : ShrunkChart F ζ hζ U R P H) (σ : C.Isotropy) (x : SymmetricSpace F) :
    Q C ((σ.val : KPCuspArithmetic.PGL2 F) • x) = Q C x := by
  change KPFiniteCuspAtlas.componentMap F ζ hζ U ((H.atlas U).representative C.component)
    (KPCuspSiegel.projection F _ (σ.val • x)) =
    KPFiniteCuspAtlas.componentMap F ζ hζ U ((H.atlas U).representative C.component)
      (KPCuspSiegel.projection F _ x)
  apply congrArg (KPFiniteCuspAtlas.componentMap F ζ hζ U ((H.atlas U).representative C.component))
  apply Quotient.sound
  apply MulAction.orbitRel_apply.mpr
  exact MulAction.mem_orbit_iff.mpr ⟨σ.val,rfl⟩

private theorem upstairs (C : ShrunkChart F ζ hζ U R P H)
    (O : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U)) (hO : IsOpen O)
    (y : C.domain) (hy : C.toBase y ∈ O) :
    ∃ b : SymmetricSpace F → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) b ∧ HasCompactSupport b ∧
      tsupport b ⊆ C.domain ∩ Q C ⁻¹' O ∧ (∀ x, 0 ≤ b x) ∧ 0 < b y.val ∧
      ∀ (σ : C.Isotropy) x, b ((σ.val : KPCuspArithmetic.PGL2 F) • x) = b x := by
  let hp := every_shrunkChart_properties F ζ hζ U R P H C
  letI : Finite C.Isotropy := hp.finite_isotropy
  letI := Fintype.ofFinite C.Isotropy
  letI : ContinuousConstSMul (Component F ζ hζ U R P H C.component) (SymmetricSpace F) :=
    ⟨fun g => KPCuspSiegel.continuous_action F g.val⟩
  let W := C.domain ∩ Q C ⁻¹' O
  have hW : IsOpen W := C.domain_open.inter (hO.preimage (Q_cont C))
  have hyW : y.val ∈ W := ⟨y.property,hy⟩
  obtain ⟨f,hfs,hfc,hfd,hfr,hfy⟩ := exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (hW.mem_nhds hyW)
  let b : SymmetricSpace F → ℝ := fun x => ∑ σ : C.Isotropy, f ((σ.val : KPCuspArithmetic.PGL2 F) • x)
  have hfinv (σ : C.Isotropy) (x : SymmetricSpace F) :
      (σ.val : KPCuspArithmetic.PGL2 F) • x ∈ W ↔ x ∈ W := by
    have hdom : (σ.val : KPCuspArithmetic.PGL2 F) • x ∈ C.domain ↔ x ∈ C.domain := by
      constructor
      · intro hx
        have hh := Set.mem_image_of_mem (fun z : SymmetricSpace F => (σ.val⁻¹ : KPCuspArithmetic.PGL2 F) • z) hx
        have ht := C.invariant σ⁻¹
        have hh' : (σ.val⁻¹ : KPCuspArithmetic.PGL2 F) • ((σ.val : KPCuspArithmetic.PGL2 F) • x) ∈ C.domain :=
          (congrArg (fun S : Set (SymmetricSpace F) => _ ∈ S) ht).mp hh
        simpa using hh'
      · intro hx
        have hh := Set.mem_image_of_mem (fun z : SymmetricSpace F => (σ.val : KPCuspArithmetic.PGL2 F) • z) hx
        exact (congrArg (fun S : Set (SymmetricSpace F) => _ ∈ S) (C.invariant σ)).mp hh
    simp only [W, Set.mem_inter_iff,Set.mem_preimage,Q_inv,hdom]
  have hbc : HasCompactSupport b := by
    have hh (σ : C.Isotropy) : HasCompactSupport (fun x : SymmetricSpace F => f ((σ.val : KPCuspArithmetic.PGL2 F) • x)) :=
      hfc.comp_homeomorph (Homeomorph.smul σ.val)
    convert HasCompactSupport.finset_sum (s := Finset.univ) (fun σ _ => hh σ) using 1
    funext x; exact (Finset.sum_apply x (Finset.univ : Finset C.Isotropy)
      (fun σ (z : SymmetricSpace F) => f ((σ.val : KPCuspArithmetic.PGL2 F) • z))).symm
  have hbs : tsupport b ⊆ W := by
    have hfc' (σ : C.Isotropy) : tsupport (fun x : SymmetricSpace F => f ((σ.val : KPCuspArithmetic.PGL2 F) • x)) ⊆ W := by
      intro x hx
      exact (hfinv σ x).mp (hfs ((KPCuspSiegel.continuous_action F σ.val.val).closure_preimage_subset (Function.support f) hx))
    apply (show tsupport b ⊆ ⋃ σ : C.Isotropy, tsupport (fun x : SymmetricSpace F => f ((σ.val : KPCuspArithmetic.PGL2 F) • x)) from ?_).trans
      (Set.iUnion_subset hfc')
    apply closure_minimal
    · intro x hx
      by_contra hn
      have hz : ∀ σ : C.Isotropy, f ((σ.val : KPCuspArithmetic.PGL2 F) • x) = 0 := by
        intro σ; by_contra hh
        exact hn (Set.mem_iUnion.mpr ⟨σ,subset_tsupport _ hh⟩)
      exact hx (by simp [b,hz])
    · exact isClosed_iUnion_of_finite (fun _ => isClosed_tsupport _)
  refine ⟨b, ContDiff.sum (fun σ _ => hfd.comp (act_smooth σ.val.val)),hbc,hbs,?_,?_,?_⟩
  · intro x; exact Finset.sum_nonneg (fun σ _ => (hfr ⟨_,rfl⟩).1)
  · have hh := Finset.single_le_sum (s := Finset.univ) (a := (1 : C.Isotropy))
      (fun σ _ => (hfr ⟨(σ.val : KPCuspArithmetic.PGL2 F) • y.val,rfl⟩).1) (Finset.mem_univ 1)
    have ht : f (((1 : C.Isotropy).val : KPCuspArithmetic.PGL2 F) • y.val) = 1 := by simpa using hfy
    change 0 < ∑ σ : C.Isotropy, f ((σ.val : KPCuspArithmetic.PGL2 F) • y.val)
    linarith
  · intro σ x
    apply Fintype.sum_bijective (fun τ : C.Isotropy => τ*σ) (Group.mulRight_bijective σ)
    intro τ
    simp only [Subgroup.coe_mul,mul_smul]

private theorem descend (C : ShrunkChart F ζ hζ U R P H) (b : SymmetricSpace F → ℝ)
    (hb : Continuous b) (hc : HasCompactSupport b) (hs : tsupport b ⊆ C.domain)
    (hn : ∀ x, 0 ≤ b x)
    (hi : ∀ (σ : C.Isotropy) x, b ((σ.val : KPCuspArithmetic.PGL2 F) • x) = b x) :
    ∃ f : KPFiniteCuspAtlas.rawXU F ζ hζ U → ℝ,
      Continuous f ∧ HasCompactSupport f ∧ tsupport f ⊆ Q C '' tsupport b ∧
      (∀ x, 0 ≤ f x) ∧ ∀ y : C.domain, f (C.toBase y) = b y.val := by
  let hp := every_shrunkChart_properties F ζ hζ U R P H C
  let lift : C.baseDomain → C.domain := fun x => x.property.choose
  have hl : ∀ x : C.baseDomain, C.toBase (lift x) = x.val := fun x => x.property.choose_spec
  let f : KPFiniteCuspAtlas.rawXU F ζ hζ U → ℝ := fun x =>
    if hx : x ∈ C.baseDomain then b (lift ⟨x,hx⟩).val else 0
  have hformula : ∀ y : C.domain, f (C.toBase y) = b y.val := by
    intro y
    have hy : C.toBase y ∈ C.baseDomain := Set.mem_range_self y
    simp only [f,dif_pos hy]
    obtain ⟨σ,hσ⟩ := (hp.orbit_fibers (lift ⟨C.toBase y,hy⟩) y).mp (hl _)
    have hh := congrArg Subtype.val hσ
    exact (hi σ _).symm.trans (congrArg b hh)
  have him : IsCompact (Q C '' tsupport b) := hc.image (Q_cont C)
  have hsu : Function.support f ⊆ Q C '' tsupport b := by
    intro x hx
    by_cases hxB : x ∈ C.baseDomain
    · refine ⟨(lift ⟨x,hxB⟩).val,?_,hl _⟩
      exact subset_tsupport _ (by simpa [f,hxB] using hx)
    · exact (hx (by simp [f,hxB])).elim
  have hts : tsupport f ⊆ Q C '' tsupport b := closure_minimal hsu him.isClosed
  have hf : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hxB : x ∈ C.baseDomain
    · have hr : Continuous (fun y : C.baseDomain => f y.val) := by
        apply hp.quotient.continuous_iff.mpr
        have he : (fun y : C.baseDomain => f y.val) ∘ C.quotientMap = b ∘ Subtype.val := by
          funext y; exact hformula y
        rw [he]
        exact hb.comp continuous_subtype_val
      exact (continuousOn_iff_continuous_restrict.mpr hr).continuousAt (hp.base_open.mem_nhds hxB)
    · have hxS : x ∉ Q C '' tsupport b := by
        rintro ⟨y,hy,rfl⟩
        exact hxB ⟨⟨y,hs hy⟩,rfl⟩
      apply continuousAt_const.congr_of_eventuallyEq
      filter_upwards [him.isClosed.isOpen_compl.mem_nhds hxS] with z hz
      exact image_eq_zero_of_notMem_tsupport (fun ht => hz (hts ht))
  refine ⟨f,hf,him.of_isClosed_subset (isClosed_tsupport _) hts,hts,?_,hformula⟩
  intro x
  simp only [f]
  split_ifs
  · exact hn _
  · exact le_rfl

private theorem descend_smooth (C : ShrunkChart F ζ hζ U R P H)
    (b : SymmetricSpace F → ℝ) (hb : ContDiff ℝ (⊤ : ℕ∞) b)
    (f : KPFiniteCuspAtlas.rawXU F ζ hζ U → ℝ)
    (hs : tsupport f ⊆ C.baseDomain)
    (hform : ∀ y : C.domain, f (C.toBase y) = b y.val)
    (c : KPFiniteCuspAtlas.FiniteCover F ζ hζ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : SymmetricSpace F => f (Quotient.mk _ (x,c))) := by
  let q : SymmetricSpace F → KPFiniteCuspAtlas.rawXU F ζ hζ U := fun x => Quotient.mk _ (x,c)
  have hq : Continuous q := continuous_quotient_mk'.comp (continuous_id.prodMk continuous_const)
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : q x ∈ tsupport f
  · obtain ⟨y,hy⟩ := hs hx
    change (Quotient.mk _ (y.val,(H.atlas U).representative C.component) : KPFiniteCuspAtlas.rawXU F ζ hζ U) =
      Quotient.mk _ (x,c) at hy
    obtain ⟨γ,ε,u,hxγ,hc⟩ := Quotient.exact hy
    change x = γ • y.val at hxγ
    have hxD : γ⁻¹ • x ∈ C.domain := by rw [hxγ]; simpa using y.property
    have ha := act_smooth (F := F) γ⁻¹
    apply (hb.contDiffAt.comp x ha.contDiffAt).congr_of_eventuallyEq
    have hnh : (fun z : SymmetricSpace F => γ⁻¹ • z) ⁻¹' C.domain ∈ 𝓝 x :=
      (C.domain_open.preimage ha.continuous).mem_nhds hxD
    filter_upwards [hnh] with z hz
    have he : (Quotient.mk _ (γ⁻¹ • z,(H.atlas U).representative C.component) : KPFiniteCuspAtlas.rawXU F ζ hζ U) =
        Quotient.mk _ (z,c) := by
      apply Quotient.sound
      exact ⟨γ,ε,u,by simp,hc⟩
    change f (Quotient.mk _ (z,c)) = b (γ⁻¹ • z)
    rw [← he]
    exact hform ⟨γ⁻¹ • z,hz⟩
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hq.continuousAt.preimage_mem_nhds ((isClosed_tsupport f).isOpen_compl.mem_nhds hx)] with z hz
    exact image_eq_zero_of_notMem_tsupport hz

private theorem point_bump (C : ShrunkChart F ζ hζ U R P H)
    (O : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U)) (hO : IsOpen O)
    (x : KPFiniteCuspAtlas.rawXU F ζ hζ U) (hx : x ∈ C.baseDomain ∩ O) :
    ∃ (f : KPFiniteCuspAtlas.rawXU F ζ hζ U → ℝ) (b : SymmetricSpace F → ℝ),
      Continuous f ∧ HasCompactSupport f ∧ tsupport f ⊆ C.baseDomain ∩ O ∧
      (∀ c : KPFiniteCuspAtlas.FiniteCover F ζ hζ,
        ContDiff ℝ (⊤ : ℕ∞) (fun z : SymmetricSpace F => f (Quotient.mk _ (z,c)))) ∧
      (∀ z,0 ≤ f z) ∧ 0 < f x ∧ ContDiff ℝ (⊤ : ℕ∞) b ∧ HasCompactSupport b ∧
      tsupport b ⊆ C.domain ∧
      (∀ (σ : C.Isotropy) z, b ((σ.val : KPCuspArithmetic.PGL2 F) • z) = b z) ∧
      (∀ y : C.domain,f (C.toBase y) = b y.val) ∧
      (∀ z,z ∉ C.domain → b z = 0) := by
  obtain ⟨y,rfl⟩ := hx.1
  obtain ⟨b,hb,hbc,hbs,hbn,hby,hbi⟩ := upstairs C O hO y hx.2
  obtain ⟨f,hf,hfc,hfs,hfn,hform⟩ := descend C b hb.continuous hbc (fun z hz => (hbs hz).1) hbn hbi
  have hts : tsupport f ⊆ C.baseDomain ∩ O := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := hfs hz
    exact ⟨⟨⟨w,(hbs hw).1⟩,rfl⟩,(hbs hw).2⟩
  refine ⟨f,b,hf,hfc,hts,descend_smooth C b hb f (fun z hz => (hts hz).1) hform,hfn,?_,hb,hbc,
    (fun z hz => (hbs hz).1),hbi,hform,?_⟩
  · rw [hform]; exact hby
  · intro z hz
    exact image_eq_zero_of_notMem_tsupport (fun hh => hz (hbs hh).1)

private theorem sum_tsupport {X : Type*} [TopologicalSpace X] {ι : Type*}
    (s : Finset ι) (f : ι → X → ℝ) : tsupport (fun x => ∑ j ∈ s, f j x) ⊆
      ⋃ j ∈ s, tsupport (f j) := by
  apply closure_minimal
  · intro x hx
    by_contra hn
    have hz : ∀ j ∈ s, f j x = 0 := by
      intro j hj
      by_contra hh
      exact hn (Set.mem_iUnion₂.mpr ⟨j,hj,subset_tsupport _ hh⟩)
    exact hx (Finset.sum_eq_zero hz)
  · exact isClosed_biUnion_finset (fun _ _ => isClosed_tsupport _)

private theorem produce {n : ℕ} (C : Fin n → ShrunkChart F ζ hζ U R P H)
    (K O : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U)) (hK : IsCompact K)
    (hO : IsOpen O) (hKO : K ⊆ O) (hcover : K ⊆ ⋃ i, (C i).baseDomain) :
    Nonempty (PositiveBumps C K O) := by
  classical
  have hidx : ∀ x : K, ∃ i : Fin n, x.val ∈ (C i).baseDomain ∩ O := by
    intro x
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hcover x.property)
    exact ⟨i,hi,hKO x.property⟩
  choose idx hidx using hidx
  choose f b hfc hfcomp hfsub hfsm hfn hfpos hbsm hbcomp hbsub hbinv hform hbzero using
    (fun x : K => point_bump (C (idx x)) O hO x.val (hidx x))
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover (fun x : K => {z | 0 < f x z})
    (fun x => isOpen_lt continuous_const (hfc x)) (by
      intro x hx; exact Set.mem_iUnion.mpr ⟨⟨x,hx⟩,hfpos _⟩)
  let t : Fin n → Finset K := fun i => s.filter (fun x => idx x = i)
  let fs : Fin n → KPFiniteCuspAtlas.rawXU F ζ hζ U → ℝ := fun i z => ∑ x ∈ t i, f x z
  let B : Fin n → SymmetricSpace F → ℝ := fun i z => ∑ x ∈ t i, b x z
  have hidx' (i : Fin n) (x : K) (hx : x ∈ t i) : idx x = i := (Finset.mem_filter.mp hx).2
  have hsub (i : Fin n) : tsupport (fs i) ⊆ (C i).baseDomain ∩ O := by
    apply (sum_tsupport (t i) f).trans
    exact Set.iUnion₂_subset (fun x hx => by simpa [hidx' i x hx] using hfsub x)
  have hbsub' (i : Fin n) : tsupport (B i) ⊆ (C i).domain := by
    apply (sum_tsupport (t i) b).trans
    exact Set.iUnion₂_subset (fun x hx => by simpa [hidx' i x hx] using hbsub x)
  refine ⟨{ bump := fs
            continuous := fun i => continuous_finsetSum _ (fun x _ => hfc x)
            smooth := fun i c => ContDiff.sum (fun x _ => hfsm x c)
            nonnegative := fun i z => Finset.sum_nonneg (fun x _ => hfn x z)
            compact_support := ?_
            support_subset := hsub
            positive_sum := ?_
            lift := B
            lift_smooth := fun i => ContDiff.sum (fun x _ => hbsm x)
            lift_compact_support := ?_
            lift_support_subset := hbsub'
            lift_invariant := ?_
            lift_restriction := ?_
            lift_zero_outside := ?_ }⟩
  · intro i
    convert HasCompactSupport.finset_sum (s := t i) (fun x _ => hfcomp x) using 1
    funext z
    exact (Finset.sum_apply z (t i) f).symm
  · intro z hz
    obtain ⟨x,hxs,hxz⟩ := Set.mem_iUnion₂.mp (hs hz)
    have hxt : x ∈ t (idx x) := by simp [t,hxs]
    have h1 : f x z ≤ fs (idx x) z :=
      Finset.single_le_sum (fun y _ => hfn y z) hxt
    have h2 : fs (idx x) z ≤ ∑ i, fs i z :=
      Finset.single_le_sum (fun i _ => Finset.sum_nonneg (fun y _ => hfn y z)) (Finset.mem_univ _)
    exact hxz.trans_le (h1.trans h2)
  · intro i
    convert HasCompactSupport.finset_sum (s := t i) (fun x _ => hbcomp x) using 1
    funext z
    exact (Finset.sum_apply z (t i) b).symm
  · intro i σ z
    apply Finset.sum_congr rfl
    intro x hx
    have he := hidx' i x hx
    subst i
    exact hbinv x σ z
  · intro i y
    apply Finset.sum_congr rfl
    intro x hx
    have he := hidx' i x hx
    subst i
    exact (hform x y).symm
  · intro i z hz
    exact image_eq_zero_of_notMem_tsupport (fun hh => hz (hbsub' i hh))

end Construction

theorem actual_positive_bumps
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (n : ℕ) (C : Fin n → ShrunkChart F ζ hζ U R P H)
    (K O : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U))
    (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O)
    (hcover : K ⊆ ⋃ i, (C i).baseDomain) : Nonempty (PositiveBumps C K O) := by
  exact Construction.produce C K O hK hO hKO hcover

end DedekindZetaZeroFree.KPContActualSectorPositiveBumps

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Cubic.OrbifoldCharts.BorelDescent
section






noncomputable section
open scoped Classical NumberField ENNReal
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContCotangentFiniteQuotientBorel

def BorelDescends {Ω B S : Type*} [MeasurableSpace B] [MeasurableSpace S]
    (q : Ω → B) (f : Ω → S) : Prop :=
  ∃! fbar : B → S, Measurable fbar ∧ ∀ x, fbar (q x) = f x

private theorem borelDescends_of_continuous_surjective
    {Ω B S : Type*} [TopologicalSpace Ω] [PolishSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    [TopologicalSpace B] [T0Space B] [SecondCountableTopology B]
    [MeasurableSpace B] [BorelSpace B] [MeasurableSpace S]
    (q : Ω → B) (hq : Continuous q) (hsurj : Function.Surjective q)
    (f : Ω → S) (hf : Measurable f) (hcompat : ∀ x y, q x = q y → f x = f y) :
    BorelDescends q f := by
  set fbar : B → S := fun b => f (Function.surjInv hsurj b) with hfbar
  have hcomp : fbar ∘ q = f := by
    funext x
    simp only [Function.comp_apply, hfbar]
    exact (hcompat x (Function.surjInv hsurj (q x))
      (Function.surjInv_eq hsurj (q x)).symm).symm
  have hmeas : Measurable fbar := by
    rw [measurable_iff_comap_le]
    have hmap : MeasurableSpace.map q ‹MeasurableSpace Ω› = ‹MeasurableSpace B› := by
      rw [Continuous.map_eq_borel hq hsurj]
      exact (BorelSpace.measurable_eq (α := B)).symm
    rw [← hmap, ← MeasurableSpace.comap_le_iff_le_map,
      MeasurableSpace.comap_comp, hcomp]
    exact hf.comap_le
  refine ⟨fbar, ⟨hmeas, fun x => congrFun hcomp x⟩, ?_⟩
  rintro g ⟨hg, hgq⟩
  funext b
  obtain ⟨x, rfl⟩ := hsurj b
  rw [hgq x]
  exact (congrFun hcomp x).symm

open KPContSectorPhaseComponentCharts KPContSectorCoveredQuotientVocabulary
open KPContActualCotangentCountableShrinking

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)

private lemma projection_orbit {i : Fin (H.atlas U).componentCount}
    {y z : SymmetricSpace F}
    (h : KPCuspSiegel.projection F (Component F ζ hζ U R P H i) y =
      KPCuspSiegel.projection F (Component F ζ hζ U R P H i) z) :
    ∃ γ : Component F ζ hζ U R P H i, γ • z = y := by
  have hrel : MulAction.orbitRel (Component F ζ hζ U R P H i) (SymmetricSpace F) y z :=
    Quotient.exact h
  exact MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hrel)

private lemma exists_stabilizer_smul_of_projection_eq
    (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F)
    (O : OrbifoldChart F ζ hζ U R P H i x)
    {y z : SymmetricSpace F} (hy : y ∈ O.neighborhood) (hz : z ∈ O.neighborhood)
    (h : KPCuspSiegel.projection F (Component F ζ hζ U R P H i) y =
      KPCuspSiegel.projection F (Component F ζ hζ U R P H i) z) :
    ∃ σ : MulAction.stabilizer (Component F ζ hζ U R P H i) x,
      (σ.val : KPCuspArithmetic.PGL2 F) • z = y := by
  obtain ⟨γ, hγ⟩ := projection_orbit (F := F) (ζ := ζ) (hζ := hζ) (U := U)
    (R := R) (P := P) (H := H) h
  have himg : y ∈ (fun w : SymmetricSpace F => complexProjectiveEmbedding F γ • w) ''
      O.neighborhood :=
    ⟨z, hz, by
      show complexProjectiveEmbedding F γ • z = y
      rw [complexProjectiveEmbedding_smul F γ z]
      exact hγ⟩
  have hfix : complexProjectiveEmbedding F γ • x = x :=
    MulAction.mem_stabilizer_iff.mp (O.separated
      ⟨complexProjectiveEmbedding F γ, Subgroup.mem_map_of_mem _ γ.property⟩
      ⟨y, himg, hy⟩)
  refine ⟨⟨γ, ?_⟩, hγ⟩
  refine MulAction.mem_stabilizer_iff.mpr ?_
  show (γ : KPCuspArithmetic.PGL2 F) • x = x
  rw [← complexProjectiveEmbedding_smul F γ x]
  exact hfix

def actualChartProjection (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F)
    (O : OrbifoldChart F ζ hζ U R P H i x) :
    O.neighborhood → baseChartImage F ζ hζ U R P H i x O :=
  fun y => ⟨(H.atlas U).components
    ⟨i, KPCuspSiegel.projection F (Component F ζ hζ U R P H i) y.val⟩,
      ⟨KPCuspSiegel.projection F (Component F ζ hζ U R P H i) y.val,
        ⟨y.val, y.property, rfl⟩, rfl⟩⟩

def actualChartAction (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F)
    (O : OrbifoldChart F ζ hζ U R P H i x)
    (σ : MulAction.stabilizer (Component F ζ hζ U R P H i) x)
    (y : O.neighborhood) : O.neighborhood :=
  (σ • ((1 : PhaseSheets F ζ hζ U), y)).2

theorem actual_chart_borel_descent
    (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F)
    (O : OrbifoldChart F ζ hζ U R P H i x)
    {S : Type*} [MeasurableSpace S] (f : O.neighborhood → S) (hf : Measurable f)
    (hinv : ∀ σ y, f (actualChartAction F ζ hζ U R P H i x O σ y) = f y) :
    BorelDescends (actualChartProjection F ζ hζ U R P H i x O) f := by
  haveI : PolishSpace O.neighborhood := O.isOpen.polishSpace
  refine borelDescends_of_continuous_surjective (actualChartProjection F ζ hζ U R P H i x O)
    ?_ ?_ f hf ?_
  · have hF0 : Continuous (fun y : O.neighborhood =>
        (H.atlas U).components ⟨i,
          KPCuspSiegel.projection F (Component F ζ hζ U R P H i) y.val⟩) :=
      ((H.atlas U).components.continuous_toFun).comp
        (continuous_sigmaMk.comp
          (continuous_quotient_mk'.comp continuous_subtype_val))
    exact Continuous.subtype_mk hF0 (fun y =>
      ⟨KPCuspSiegel.projection F (Component F ζ hζ U R P H i) y.val,
        ⟨y.val, y.property, rfl⟩, rfl⟩)
  · intro b
    obtain ⟨v, ⟨w, hw, hvw⟩, hv⟩ := b.property
    refine ⟨⟨w, hw⟩, ?_⟩
    apply Subtype.ext
    simp only [actualChartProjection]
    rw [hvw]
    exact hv
  · intro y z hyz
    have hproj : KPCuspSiegel.projection F (Component F ζ hζ U R P H i) y.val =
        KPCuspSiegel.projection F (Component F ζ hζ U R P H i) z.val := by
      have h1 : (H.atlas U).components ⟨i,
            KPCuspSiegel.projection F (Component F ζ hζ U R P H i) y.val⟩ =
          (H.atlas U).components ⟨i,
            KPCuspSiegel.projection F (Component F ζ hζ U R P H i) z.val⟩ := by
        have := congrArg (fun t : baseChartImage F ζ hζ U R P H i x O =>
          (t : KPFiniteCuspAtlas.rawXU F ζ hζ U)) hyz
        simpa only [actualChartProjection] using this
      have h2 : Sigma.mk i (KPCuspSiegel.projection F (Component F ζ hζ U R P H i) y.val) =
          Sigma.mk i (KPCuspSiegel.projection F (Component F ζ hζ U R P H i) z.val) :=
        (H.atlas U).components.injective h1
      injection h2 with _ hbb
    obtain ⟨σ, hσ⟩ := exists_stabilizer_smul_of_projection_eq F ζ hζ U R P H i x O
      y.property z.property hproj
    have hact : actualChartAction F ζ hζ U R P H i x O σ z = y := by
      apply Subtype.ext
      show ((σ • ((1 : PhaseSheets F ζ hζ U), z)).2 : SymmetricSpace F) = (y : SymmetricSpace F)
      have h2 : ((σ • ((1 : PhaseSheets F ζ hζ U), z)).2 : SymmetricSpace F) =
          (σ.val : KPCuspArithmetic.PGL2 F) • (z : SymmetricSpace F) :=
        congrArg Prod.snd (chartProduct_smul F ζ hζ U R P H i x O σ
          (1 : PhaseSheets F ζ hζ U) z)
      rw [h2]
      exact hσ
    rw [← hact]
    exact hinv σ z

theorem shrunk_chart_borel_descent
    (C : ShrunkChart F ζ hζ U R P H)
    {S : Type*} [MeasurableSpace S] (f : C.domain → S) (hf : Measurable f)
    (hinv : ∀ σ y, f (C.action σ y) = f y) :
    BorelDescends C.quotientMap f := by
  haveI : PolishSpace C.domain := C.domain_open.polishSpace
  refine borelDescends_of_continuous_surjective C.quotientMap ?_ ?_ f hf ?_
  · have htoBase : C.toBase = fun y : C.domain => (H.atlas U).components ⟨C.component,
        KPCuspSiegel.projection F (Component F ζ hζ U R P H C.component) y.val⟩ := by
      funext y
      exact ((H.atlas U).components_formula C.component
        (KPCuspSiegel.projection F (Component F ζ hζ U R P H C.component) y.val)).symm
    have hcont : Continuous C.toBase := by
      rw [htoBase]
      exact ((H.atlas U).components.continuous_toFun).comp
        (continuous_sigmaMk.comp
          (continuous_quotient_mk'.comp continuous_subtype_val))
    exact Continuous.subtype_mk hcont (fun y => Set.mem_range_self y)
  · intro b
    obtain ⟨y, hy⟩ := b.property
    exact ⟨y, Subtype.ext hy⟩
  · intro y z hyz
    have hbase : C.toBase y = C.toBase z := Subtype.ext_iff.mp hyz
    have hproj : KPCuspSiegel.projection F (Component F ζ hζ U R P H C.component) y.val =
        KPCuspSiegel.projection F (Component F ζ hζ U R P H C.component) z.val := by
      have h1 : (H.atlas U).components ⟨C.component,
            KPCuspSiegel.projection F (Component F ζ hζ U R P H C.component) y.val⟩ =
          (H.atlas U).components ⟨C.component,
            KPCuspSiegel.projection F (Component F ζ hζ U R P H C.component) z.val⟩ := by
        rw [← ((H.atlas U).components_formula C.component
            (KPCuspSiegel.projection F (Component F ζ hζ U R P H C.component) y.val)).symm,
          ← ((H.atlas U).components_formula C.component
            (KPCuspSiegel.projection F (Component F ζ hζ U R P H C.component) z.val)).symm]
        exact hbase
      have h2 : Sigma.mk C.component
            (KPCuspSiegel.projection F (Component F ζ hζ U R P H C.component) y.val) =
          Sigma.mk C.component
            (KPCuspSiegel.projection F (Component F ζ hζ U R P H C.component) z.val) :=
        (H.atlas U).components.injective h1
      injection h2 with _ hbb
    obtain ⟨σ, hσ⟩ := exists_stabilizer_smul_of_projection_eq F ζ hζ U R P H C.component
      C.center C.larger (C.closure_subset (subset_closure y.property))
      (C.closure_subset (subset_closure z.property)) hproj
    have hact : C.action σ z = y := by
      apply Subtype.ext
      show (σ.val : KPCuspArithmetic.PGL2 F) • (z : SymmetricSpace F) = (y : SymmetricSpace F)
      exact hσ
    rw [← hact]
    exact hinv σ z

end DedekindZetaZeroFree.KPContCotangentFiniteQuotientBorel

namespace DedekindZetaZeroFree

open KPContCotangentFiniteQuotientBorel KPContActualCotangentCountableShrinking
open KPContSectorPhaseComponentCharts KPContSectorCoveredQuotientVocabulary

theorem kp_cont_cotangent_finite_quotient_borel
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (S : Type*) [MeasurableSpace S] :
    (∀ (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F)
      (O : OrbifoldChart F ζ hζ U R P H i x) (f : O.neighborhood → S),
      Measurable f →
      (∀ σ y, f (actualChartAction F ζ hζ U R P H i x O σ y) = f y) →
      BorelDescends (actualChartProjection F ζ hζ U R P H i x O) f) ∧
    (∀ (C : ShrunkChart F ζ hζ U R P H) (f : C.domain → S),
      Measurable f → (∀ σ y, f (C.action σ y) = f y) →
      BorelDescends C.quotientMap f) :=
  ⟨fun i x O f hf hinv => actual_chart_borel_descent F ζ hζ U R P H i x O f hf hinv,
    fun C f hf hinv => shrunk_chart_borel_descent F ζ hζ U R P H C f hf hinv⟩

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Cubic.OrbifoldCharts.IntegralDescent
section






noncomputable section
open scoped Classical NumberField ENNReal
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContCotangentChartDescentIntegrals

open KPContActualCotangentCountableShrinking KPContCotangentFiniteQuotientBorel

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)

def baseMeasure (C : ShrunkChart F ζ hζ U R P H) : Measure C.baseDomain :=
  Measure.comap (Subtype.val : C.baseDomain → KPFiniteCuspAtlas.rawXU F ζ hζ U)
    ((KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U).restrict C.baseDomain)

variable {F ζ hζ U R P H}

def NonnegativeDescentIdentities (C : ShrunkChart F ζ hζ U R P H)
    (f : C.domain → ℝ≥0∞) (fbar : C.baseDomain → ℝ≥0∞) : Prop :=
  (∫⁻ x, f x ∂C.liftedMeasure) =
      (∫⁻ b, fbar b ∂baseMeasure F ζ hζ U R P H C) ∧
    ∀ E : Set C.baseDomain, MeasurableSet E →
      (∫⁻ x, f x ∂(C.liftedMeasure.restrict (C.quotientMap ⁻¹' E))) =
        (∫⁻ b, fbar b ∂((baseMeasure F ζ hζ U R P H C).restrict E))

def ComplexDescentIdentities (C : ShrunkChart F ζ hζ U R P H)
    (f : C.domain → ℂ) (fbar : C.baseDomain → ℂ) : Prop :=
  (Integrable f C.liftedMeasure ↔ Integrable fbar (baseMeasure F ζ hζ U R P H C)) ∧
    ((Integrable f C.liftedMeasure ∨ Integrable fbar (baseMeasure F ζ hζ U R P H C)) →
      (∫ x, f x ∂C.liftedMeasure) = (∫ b, fbar b ∂baseMeasure F ζ hζ U R P H C)) ∧
    ∀ E : Set C.baseDomain, MeasurableSet E →
      (Integrable f (C.liftedMeasure.restrict (C.quotientMap ⁻¹' E)) ↔
        Integrable fbar ((baseMeasure F ζ hζ U R P H C).restrict E)) ∧
      ((Integrable f (C.liftedMeasure.restrict (C.quotientMap ⁻¹' E)) ∨
        Integrable fbar ((baseMeasure F ζ hζ U R P H C).restrict E)) →
        (∫ x, f x ∂(C.liftedMeasure.restrict (C.quotientMap ⁻¹' E))) =
          (∫ b, fbar b ∂((baseMeasure F ζ hζ U R P H C).restrict E)))

private theorem shrunk_descends {C : ShrunkChart F ζ hζ U R P H} {S : Type*}
    [MeasurableSpace S] (f : C.domain → S) (hf : Measurable f)
    (hinv : ∀ σ y, f (C.action σ y) = f y) :
    BorelDescends C.quotientMap f :=
  shrunk_chart_borel_descent F ζ hζ U R P H C f hf hinv

theorem chart_pushforward (C : ShrunkChart F ζ hζ U R P H) :
    Measurable C.quotientMap ∧
      Measure.map C.quotientMap C.liftedMeasure = baseMeasure F ζ hζ U R P H C := by
  have h := every_shrunkChart_properties F ζ hζ U R P H C
  have hq : Measurable C.quotientMap :=
    h.measurable.subtype_mk (h := fun y => Set.mem_range_self y)
  refine ⟨hq, ?_⟩
  have hemb : MeasurableEmbedding
      (Subtype.val : C.baseDomain → KPFiniteCuspAtlas.rawXU F ζ hζ U) :=
    MeasurableEmbedding.subtype_coe h.base_measurable
  have hval : Measure.map Subtype.val (baseMeasure F ζ hζ U R P H C) =
      (KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U).restrict
        C.baseDomain := by
    rw [show baseMeasure F ζ hζ U R P H C = Measure.comap Subtype.val
      ((KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U).restrict
        C.baseDomain) from rfl]
    rw [map_comap_subtype_coe h.base_measurable,
      Measure.restrict_restrict_of_subset (subset_refl C.baseDomain)]
  apply MeasurableEmbedding.map_injective hemb
  rw [Measure.map_map hemb.measurable hq]
  rw [show (Subtype.val ∘ C.quotientMap) = C.toBase from rfl]
  rw [h.exact_pushforward, hval]

theorem chart_restricted_pushforward (C : ShrunkChart F ζ hζ U R P H)
    (E : Set C.baseDomain) (hE : MeasurableSet E) :
    Measure.map C.quotientMap (C.liftedMeasure.restrict (C.quotientMap ⁻¹' E)) =
      (baseMeasure F ζ hζ U R P H C).restrict E := by
  rw [← (chart_pushforward C).2]
  exact (Measure.restrict_map (chart_pushforward C).1 hE).symm

theorem chart_lintegral_descent (C : ShrunkChart F ζ hζ U R P H)
    (f : C.domain → ℝ≥0∞) (hf : Measurable f)
    (hinv : ∀ σ y, f (C.action σ y) = f y)
    (fbar : C.baseDomain → ℝ≥0∞) (hbar : Measurable fbar)
    (hdesc : ∀ y, fbar (C.quotientMap y) = f y) :
    NonnegativeDescentIdentities C f fbar := by
  have hq := (chart_pushforward C).1
  have hmap := (chart_pushforward C).2
  refine ⟨?_, ?_⟩
  · rw [← hmap]
    exact ((lintegral_map hbar hq).trans (lintegral_congr fun y => hdesc y)).symm
  · intro E hE
    rw [← chart_restricted_pushforward C E hE]
    exact ((lintegral_map hbar hq).trans (lintegral_congr fun y => hdesc y)).symm

theorem chart_complex_descent (C : ShrunkChart F ζ hζ U R P H)
    (f : C.domain → ℂ) (hf : Measurable f)
    (hinv : ∀ σ y, f (C.action σ y) = f y)
    (fbar : C.baseDomain → ℂ) (hbar : Measurable fbar)
    (hdesc : ∀ y, fbar (C.quotientMap y) = f y) :
    ComplexDescentIdentities C f fbar := by
  have hq := (chart_pushforward C).1
  have hmap := (chart_pushforward C).2
  have hsm : AEStronglyMeasurable fbar
      (Measure.map C.quotientMap C.liftedMeasure) := hbar.aestronglyMeasurable
  refine ⟨?_, ?_, ?_⟩
  · rw [← hmap, integrable_map_measure hbar.aestronglyMeasurable hq.aemeasurable]
    exact integrable_congr (Filter.Eventually.of_forall fun y => (hdesc y).symm)
  · intro _
    rw [← hmap, integral_map hq.aemeasurable hsm]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => (hdesc y).symm)
  · intro E hE
    have hmapE := chart_restricted_pushforward C E hE
    refine ⟨?_, fun _ => ?_⟩
    · rw [← hmapE, integrable_map_measure hbar.aestronglyMeasurable hq.aemeasurable]
      exact integrable_congr (Filter.Eventually.of_forall fun y => (hdesc y).symm)
    · rw [← hmapE, integral_map hq.aemeasurable hbar.aestronglyMeasurable]
      exact integral_congr_ae (Filter.Eventually.of_forall fun y => (hdesc y).symm)

structure ChartDescentIntegrals (C : ShrunkChart F ζ hζ U R P H) : Prop where
  measurable : Measurable C.quotientMap
  exact_pushforward : Measure.map C.quotientMap C.liftedMeasure =
    baseMeasure F ζ hζ U R P H C
  restricted_pushforward : ∀ E : Set C.baseDomain, MeasurableSet E →
    Measure.map C.quotientMap (C.liftedMeasure.restrict (C.quotientMap ⁻¹' E)) =
      (baseMeasure F ζ hζ U R P H C).restrict E
  nonnegative : ∀ (f : C.domain → ℝ≥0∞), Measurable f →
    (∀ σ y, f (C.action σ y) = f y) →
    BorelDescends C.quotientMap f ∧
      ∀ fbar : C.baseDomain → ℝ≥0∞, Measurable fbar →
        (∀ y, fbar (C.quotientMap y) = f y) → NonnegativeDescentIdentities C f fbar
  complex : ∀ (f : C.domain → ℂ), Measurable f →
    (∀ σ y, f (C.action σ y) = f y) →
    BorelDescends C.quotientMap f ∧
      ∀ fbar : C.baseDomain → ℂ, Measurable fbar →
        (∀ y, fbar (C.quotientMap y) = f y) → ComplexDescentIdentities C f fbar

theorem chartDescentIntegrals (C : ShrunkChart F ζ hζ U R P H) :
    ChartDescentIntegrals C := by
  have hp := chart_pushforward C
  refine ⟨hp.1, hp.2, ?_, ?_, ?_⟩
  · intro E hE
    exact chart_restricted_pushforward C E hE
  · intro f hf hinv
    exact ⟨shrunk_descends f hf hinv, fun fbar hbar hdesc =>
      chart_lintegral_descent C f hf hinv fbar hbar hdesc⟩
  · intro f hf hinv
    exact ⟨shrunk_descends f hf hinv, fun fbar hbar hdesc =>
      chart_complex_descent C f hf hinv fbar hbar hdesc⟩

end DedekindZetaZeroFree.KPContCotangentChartDescentIntegrals

namespace DedekindZetaZeroFree

theorem kp_cont_cotangent_chart_descent_integrals
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P) :
    ∀ C : KPContActualCotangentCountableShrinking.ShrunkChart F ζ hζ U R P H,
      KPContCotangentChartDescentIntegrals.ChartDescentIntegrals C := by
  intro C
  exact KPContCotangentChartDescentIntegrals.chartDescentIntegrals C

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Cubic.OrbifoldCharts.FinitePartitionsOfUnity
section






noncomputable section
open scoped Classical NumberField ENNReal
open MeasureTheory Topology
namespace DedekindZetaZeroFree.KPContActualSectorFiniteSupportPartition
open KPContActualCotangentCountableShrinking KPContSectorCoveredQuotientVocabulary
open KPContSectorFixedPushforwardSupport KPContSectorSmoothFramesSupport
open KPContSectorLineL2Isometry
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)

def IsSmoothMultiplier (η : KPFiniteCuspAtlas.rawXU F ζ hζ U → ℝ) : Prop :=
  ∀ c : KPFiniteCuspAtlas.FiniteCover F ζ hζ,
    ContDiff ℝ (⊤ : ℕ∞) (fun x : SymmetricSpace F => η (Quotient.mk _ (x,c)))

structure FinitePartition {n : ℕ} (C : Fin n → ShrunkChart F ζ hζ U R P H)
    (K O : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U)) where
  neighborhood : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U)
  neighborhood_open : IsOpen neighborhood
  contains_compact : K ⊆ neighborhood
  neighborhood_subset : neighborhood ⊆ O
  multiplier : Fin n → KPFiniteCuspAtlas.rawXU F ζ hζ U → ℝ
  continuous : ∀ i, Continuous (multiplier i)
  smooth : ∀ i, IsSmoothMultiplier F ζ hζ U (multiplier i)
  nonnegative : ∀ i x, 0 ≤ multiplier i x
  at_most_one : ∀ i x, multiplier i x ≤ 1
  compact_support : ∀ i, HasCompactSupport (multiplier i)
  support_subset : ∀ i, tsupport (multiplier i) ⊆ (C i).baseDomain ∩ O
  partition : ∀ x ∈ neighborhood, ∑ i, multiplier i x = 1
  differential_cancel : ∀ (c : KPFiniteCuspAtlas.FiniteCover F ζ hζ)
    (x : SymmetricSpace F), Quotient.mk _ (x,c) ∈ neighborhood →
    (∑ i, fderiv ℝ (fun y : SymmetricSpace F => multiplier i (Quotient.mk _ (y,c))) x) = 0
  lift : Fin n → SymmetricSpace F → ℝ
  lift_smooth : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (lift i)
  lift_compact_support : ∀ i, HasCompactSupport (lift i)
  lift_support_subset : ∀ i, tsupport (lift i) ⊆ (C i).domain
  lift_invariant : ∀ i (σ : (C i).Isotropy) (x : SymmetricSpace F),
    lift i ((σ.val : KPCuspArithmetic.PGL2 F) • x) = lift i x
  lift_restriction : ∀ i (x : (C i).domain), lift i x.val = multiplier i ((C i).toBase x)
  lift_zero_outside : ∀ i x, x ∉ (C i).domain → lift i x = 0

  line_reconstruction : ∀ (s : Sections F ζ hζ U R P H),
    (∀ j, Measurable (s j).val) →
    (∀ᵐ v ∂coveredMeasure F ζ hζ R U,
      q F ζ hζ U v ∉ K → (scalarRepresentative F ζ hζ U R P H s).val v = 0) →
    (scalarRepresentative F ζ hζ U R P H s).val =ᵐ[coveredMeasure F ζ hζ R U]
      (fun v => ∑ i, (multiplier i (q F ζ hζ U v) : ℂ) *
        (scalarRepresentative F ζ hζ U R P H s).val v)

  chart_line_reconstruction : ∀ (s : Sections F ζ hζ U R P H),
    (∀ j, Measurable (s j).val) →
    (∀ᵐ b ∂KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U,
      b ∉ K → sectionNorm F ζ hζ U R P H s b = 0) →
    ∀ i, (C i).coefficient s =ᵐ[(C i).liftedMeasure]
      (fun y => ∑ j, (multiplier j ((C i).toBase y) : ℂ) • (C i).coefficient s y)
  same_chart_measure : ∀ i, Measure.map (C i).toBase (C i).liftedMeasure =
    (KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U).restrict (C i).baseDomain

namespace Construction
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}

 theorem line_identity {n : ℕ}
    (K N : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U)) (hKN : K ⊆ N)
    (η : Fin n → KPFiniteCuspAtlas.rawXU F ζ hζ U → ℝ)
    (hη : ∀ x ∈ N, ∑ i, η i x = 1)
    (s : Sections F ζ hζ U R P H)
    (hs : ∀ᵐ v ∂coveredMeasure F ζ hζ R U,
      q F ζ hζ U v ∉ K → (scalarRepresentative F ζ hζ U R P H s).val v = 0) :
    (scalarRepresentative F ζ hζ U R P H s).val =ᵐ[coveredMeasure F ζ hζ R U]
      (fun v => ∑ i, (η i (q F ζ hζ U v) : ℂ) * (scalarRepresentative F ζ hζ U R P H s).val v) := by
  filter_upwards [hs] with v hv
  by_cases h : q F ζ hζ U v ∈ K
  · rw [← Finset.sum_mul]
    have ht : (∑ i, (η i (q F ζ hζ U v) : ℂ)) = 1 := by
      exact_mod_cast hη _ (hKN h)
    rw [ht, one_mul]
  · rw [hv h]; simp

 theorem chart_identity {n : ℕ}
    (K N : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U)) (hKN : K ⊆ N)
    (η : Fin n → KPFiniteCuspAtlas.rawXU F ζ hζ U → ℝ)
    (hη : ∀ x ∈ N, ∑ i, η i x = 1)
    (s : Sections F ζ hζ U R P H) (C : ShrunkChart F ζ hζ U R P H)
    (hs : ∀ᵐ b ∂KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U,
      b ∉ K → sectionNorm F ζ hζ U R P H s b = 0) :
    C.coefficient s =ᵐ[C.liftedMeasure]
      (fun y => ∑ j, (η j (C.toBase y) : ℂ) • C.coefficient s y) := by
  have hp := every_shrunkChart_properties F ζ hζ U R P H C
  have ht := ae_of_ae_map hp.measurable.aemeasurable
    (show ∀ᵐ b ∂Measure.map C.toBase C.liftedMeasure,
      b ∉ K → sectionNorm F ζ hζ U R P H s b = 0 from by
        rw [hp.exact_pushforward]
        exact hs.filter_mono (ae_mono Measure.restrict_le_self))
  filter_upwards [ht] with y hy
  by_cases h : C.toBase y ∈ K
  · rw [← Finset.sum_smul]
    have hh : (∑ j, (η j (C.toBase y) : ℂ)) = 1 := by exact_mod_cast hη _ (hKN h)
    rw [hh, one_smul]
  · have hh := hy h
    have he : sectionNorm F ζ hζ U R P H s (C.toBase y) = ‖C.coefficient s y‖ := by
      change sectionNorm F ζ hζ U R P H s
        (KPFiniteCuspAtlas.componentMap F ζ hζ U ((H.atlas U).representative C.component)
          (KPCuspSiegel.projection F _ y.val)) = _
      rw [← (H.atlas U).components_formula]
      exact sectionNorm_component F ζ hζ U R P H s C.component y.val
    have hz : C.coefficient s y = 0 := norm_eq_zero.mp (he ▸ hh)
    rw [hz]; simp

private theorem derivative_identity {n : ℕ}
    (N : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U)) (hN : IsOpen N)
    (η : Fin n → KPFiniteCuspAtlas.rawXU F ζ hζ U → ℝ)
    (hη : ∀ x ∈ N, ∑ i, η i x = 1)
    (hsm : ∀ i, IsSmoothMultiplier F ζ hζ U (η i))
    (c : KPFiniteCuspAtlas.FiniteCover F ζ hζ) (x : SymmetricSpace F)
    (hx : Quotient.mk _ (x,c) ∈ N) :
    (∑ i, fderiv ℝ (fun y : SymmetricSpace F => η i (Quotient.mk _ (y,c))) x) = 0 := by
  have he : (fun y : SymmetricSpace F => ∑ i, η i (Quotient.mk _ (y,c))) =ᶠ[𝓝 x]
      (fun _ => (1 : ℝ)) := by
    have hc : Continuous (fun y : SymmetricSpace F => (Quotient.mk _ (y,c) : KPFiniteCuspAtlas.rawXU F ζ hζ U)) :=
      continuous_quotient_mk'.comp (continuous_id.prodMk continuous_const)
    filter_upwards [(hN.preimage hc).mem_nhds hx] with y hy
    exact hη _ hy
  have hh := he.fderiv_eq (𝕜 := ℝ)
  simp only [fderiv_fun_const] at hh
  have heq : (fun y : SymmetricSpace F => ∑ i, η i (Quotient.mk _ (y,c))) =
      ∑ i, (fun y : SymmetricSpace F => η i (Quotient.mk _ (y,c))) := by
    funext y; exact (Finset.sum_apply y (Finset.univ : Finset (Fin n))
      (fun i (z : SymmetricSpace F) => η i (Quotient.mk _ (z,c)))).symm
  rw [heq, fderiv_sum (fun i _ => (hsm i c).differentiable (by simp) x)] at hh
  exact hh

 def empty_partition {n : ℕ} (C : Fin n → ShrunkChart F ζ hζ U R P H)
    (O : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U)) : FinitePartition F ζ hζ U R P H C ∅ O := by
  refine { neighborhood := ∅
           neighborhood_open := isOpen_empty
           contains_compact := Set.Subset.rfl
           neighborhood_subset := Set.empty_subset O
           multiplier := fun _ _ => 0
           continuous := fun _ => continuous_const
           smooth := fun _ _ => contDiff_const
           nonnegative := fun _ _ => le_rfl
           at_most_one := fun _ _ => zero_le_one
           compact_support := by simp [HasCompactSupport]
           support_subset := by simp
           partition := by simp
           differential_cancel := by simp
           lift := fun _ _ => 0
           lift_smooth := fun _ => contDiff_const
           lift_compact_support := by simp [HasCompactSupport]
           lift_support_subset := by simp
           lift_invariant := fun _ _ _ => rfl
           lift_restriction := fun _ _ => rfl
           lift_zero_outside := fun _ _ _ => rfl
           line_reconstruction := ?_
           chart_line_reconstruction := ?_
           same_chart_measure := fun i => (every_shrunkChart_properties F ζ hζ U R P H (C i)).exact_pushforward }
  · intro s _ hs
    exact line_identity ∅ ∅ Set.Subset.rfl (fun _ _ => 0) (by simp) s hs
  · intro s _ hs i
    exact chart_identity ∅ ∅ Set.Subset.rfl (fun _ _ => 0) (by simp) s (C i) hs

private theorem normalize {n : ℕ} (C : Fin n → ShrunkChart F ζ hζ U R P H)
    (K O : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U)) (hK : IsCompact K) (hne : K.Nonempty)
    (B : KPContActualSectorPositiveBumps.PositiveBumps C K O) : Nonempty (FinitePartition F ζ hζ U R P H C K O) := by
  let S : KPFiniteCuspAtlas.rawXU F ζ hζ U → ℝ := fun x => ∑ i, B.bump i x
  have hS : Continuous S := continuous_finsetSum _ (fun i _ => B.continuous i)
  have hS0 : ∀ x, 0 ≤ S x := fun x => Finset.sum_nonneg (fun i _ => B.nonnegative i x)
  obtain ⟨a,ha,haK⟩ := hK.exists_forall_le' hS.continuousOn B.positive_sum
  let δ := a / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let D : ℝ → ℝ := fun t => t + δ * Real.smoothTransition (2 - 2 * t / δ)
  have hD : ContDiff ℝ (⊤ : ℕ∞) D :=
    contDiff_id.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp
      (contDiff_const.sub ((contDiff_const.mul contDiff_id).div_const δ))))
  have hDpos : ∀ t, 0 ≤ t → 0 < D t := by
    intro t ht
    by_cases h : 0 < t
    · exact add_pos_of_pos_of_nonneg h (mul_nonneg hδ.le (Real.smoothTransition.nonneg _))
    · have ht0 : t = 0 := le_antisymm (not_lt.mp h) ht
      simp only [D, ht0, mul_zero, zero_div, sub_zero, zero_add,
        Real.smoothTransition.one_of_one_le (by norm_num : (1 : ℝ) ≤ 2), mul_one]
      exact hδ
  have hDle : ∀ t, t ≤ D t := fun t => le_add_of_nonneg_right
    (mul_nonneg hδ.le (Real.smoothTransition.nonneg _))
  have hDeq : ∀ t, δ ≤ t → D t = t := by
    intro t ht
    have hd : 2 - 2*t/δ ≤ 0 := by
      have hh := (le_div_iff₀ hδ).mpr (by nlinarith : 2*δ ≤ 2*t)
      linarith
    simp [D, Real.smoothTransition.zero_of_nonpos hd]
  let η : Fin n → KPFiniteCuspAtlas.rawXU F ζ hζ U → ℝ := fun i x => B.bump i x / D (S x)
  let N : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U) := {x | δ < S x}
  have hN : IsOpen N := isOpen_lt continuous_const hS
  have hKN : K ⊆ N := by
    intro x hx
    have hh := haK x hx
    change δ < S x
    dsimp [δ]; linarith
  have hNO : N ⊆ O := by
    intro x hx
    change δ < S x at hx
    by_contra ho
    have hz : ∀ i, B.bump i x = 0 := by
      intro i
      apply image_eq_zero_of_notMem_tsupport
      intro hh; exact ho ((B.support_subset i hh).2)
    have : S x = 0 := by simp [S,hz]
    linarith
  have hηts : ∀ i, tsupport (η i) ⊆ tsupport (B.bump i) := by
    intro i
    apply closure_mono
    intro x hx
    exact fun hh => hx (by simp [η,hh])
  have hSS : ∀ c : KPFiniteCuspAtlas.FiniteCover F ζ hζ,
      ContDiff ℝ (⊤ : ℕ∞) (fun x : SymmetricSpace F => S (Quotient.mk _ (x,c))) :=
    fun c => ContDiff.sum (fun i _ => B.smooth i c)
  have hηsm : ∀ i, IsSmoothMultiplier F ζ hζ U (η i) := by
    intro i c
    exact (B.smooth i c).div (hD.comp (hSS c)) (fun x => ne_of_gt (hDpos _ (hS0 _)))
  have hpart : ∀ x ∈ N, ∑ i, η i x = 1 := by
    intro x hx
    change δ < S x at hx
    change (∑ i, B.bump i x / D (S x)) = 1
    rw [← Finset.sum_div,hDeq _ hx.le]
    exact div_self (ne_of_gt (hδ.trans hx))
  let Q : Fin n → SymmetricSpace F → KPFiniteCuspAtlas.rawXU F ζ hζ U := fun i x =>
    Quotient.mk _ (x,(H.atlas U).representative (C i).component)
  let L : Fin n → SymmetricSpace F → ℝ := fun i x => B.lift i x / D (S (Q i x))
  have hLts : ∀ i, tsupport (L i) ⊆ tsupport (B.lift i) := by
    intro i
    apply closure_mono
    intro x hx
    exact fun hh => hx (by simp [L,hh])
  have hQinv : ∀ i (σ : (C i).Isotropy) x, Q i ((σ.val : KPCuspArithmetic.PGL2 F) • x) = Q i x := by
    intro i σ x
    change KPFiniteCuspAtlas.componentMap F ζ hζ U ((H.atlas U).representative (C i).component)
      (KPCuspSiegel.projection F _ (σ.val • x)) =
      KPFiniteCuspAtlas.componentMap F ζ hζ U ((H.atlas U).representative (C i).component)
        (KPCuspSiegel.projection F _ x)
    apply congrArg (KPFiniteCuspAtlas.componentMap F ζ hζ U ((H.atlas U).representative (C i).component))
    apply Quotient.sound
    apply MulAction.orbitRel_apply.mpr
    exact MulAction.mem_orbit_iff.mpr ⟨σ.val,rfl⟩
  refine ⟨{ neighborhood := N
            neighborhood_open := hN
            contains_compact := hKN
            neighborhood_subset := hNO
            multiplier := η
            continuous := fun i => (B.continuous i).div (hD.continuous.comp hS)
              (fun x => ne_of_gt (hDpos _ (hS0 x)))
            smooth := hηsm
            nonnegative := fun i x => div_nonneg (B.nonnegative i x) (hDpos _ (hS0 x)).le
            at_most_one := ?_
            compact_support := fun i => (B.compact_support i).of_isClosed_subset (isClosed_tsupport _) (hηts i)
            support_subset := fun i => (hηts i).trans (B.support_subset i)
            partition := hpart
            differential_cancel := ?_
            lift := L
            lift_smooth := ?_
            lift_compact_support := fun i => (B.lift_compact_support i).of_isClosed_subset (isClosed_tsupport _) (hLts i)
            lift_support_subset := fun i => (hLts i).trans (B.lift_support_subset i)
            lift_invariant := ?_
            lift_restriction := ?_
            lift_zero_outside := ?_
            line_reconstruction := ?_
            chart_line_reconstruction := ?_
            same_chart_measure := fun i => (every_shrunkChart_properties F ζ hζ U R P H (C i)).exact_pushforward }⟩
  · intro i x
    apply (div_le_one (hDpos _ (hS0 x))).mpr
    exact (Finset.single_le_sum (fun j _ => B.nonnegative j x) (Finset.mem_univ i)).trans (hDle _)
  · exact derivative_identity N hN η hpart hηsm
  · intro i
    exact (B.lift_smooth i).div (hD.comp (hSS _)) (fun x => ne_of_gt (hDpos _ (hS0 _)))
  · intro i σ x
    change B.lift i _ / D (S (Q i _)) = _
    rw [B.lift_invariant,hQinv]
  · intro i x
    change B.lift i x.val / D (S (Q i x.val)) = _
    rw [B.lift_restriction]
    rfl
  · intro i x hx
    change B.lift i x / _ = 0
    rw [B.lift_zero_outside i x hx, zero_div]
  · intro s _ hs
    exact line_identity K N hKN η hpart s hs
  · intro s _ hs i
    exact chart_identity K N hKN η hpart s (C i) hs

end Construction

end DedekindZetaZeroFree.KPContActualSectorFiniteSupportPartition

namespace DedekindZetaZeroFree

theorem kp_cont_actual_sector_finite_support_partition_in_charts
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (n : ℕ) (C : Fin n → KPContActualCotangentCountableShrinking.ShrunkChart F ζ hζ U R P H)
    (K O : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U))
    (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O)
    (hcover : K ⊆ ⋃ i, (C i).baseDomain) :
    Nonempty (KPContActualSectorFiniteSupportPartition.FinitePartition F ζ hζ U R P H C K O) := by
  by_cases he : K = ∅
  · subst K
    exact ⟨KPContActualSectorFiniteSupportPartition.Construction.empty_partition C O⟩
  · obtain ⟨B⟩ := KPContActualSectorPositiveBumps.actual_positive_bumps
      F ζ hζ U R P H n C K O hK hO hKO hcover
    exact KPContActualSectorFiniteSupportPartition.Construction.normalize C K O hK
      (Set.nonempty_iff_ne_empty.mpr he) B

theorem kp_cont_actual_sector_finite_support_partition
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (K O : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U))
    (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) :
    ∃ (n : ℕ) (C : Fin n → KPContActualCotangentCountableShrinking.ShrunkChart F ζ hζ U R P H),
      (K = ∅ → n = 0) ∧ K ⊆ ⋃ i, (C i).baseDomain ∧
        Nonempty (KPContActualSectorFiniteSupportPartition.FinitePartition F ζ hζ U R P H C K O) := by
  by_cases he : K = ∅
  · let C : Fin 0 → KPContActualCotangentCountableShrinking.ShrunkChart F ζ hζ U R P H := Fin.elim0
    have hc : K ⊆ ⋃ i, (C i).baseDomain := by simp [he]
    exact ⟨0,C,fun _ => rfl,hc,
      kp_cont_actual_sector_finite_support_partition_in_charts F ζ hζ U R P H 0 C K O hK hO hKO hc⟩
  · obtain ⟨_, A⟩ := kp_cont_actual_cotangent_countable_shrinking F ζ hζ U R P H
    let A := Classical.choice A
    obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun n => (A.chart n).baseDomain)
      (fun n => (A.properties n).base_open) (by rw [A.covers]; exact Set.subset_univ K)
    let e : Fin (Fintype.card s) ≃ s := (Fintype.equivFin s).symm
    let C : Fin (Fintype.card s) → KPContActualCotangentCountableShrinking.ShrunkChart F ζ hζ U R P H := fun i => A.chart (e i)
    have hc : K ⊆ ⋃ i, (C i).baseDomain := by
      intro x hx
      obtain ⟨n, hn, hxn⟩ := Set.mem_iUnion₂.mp (hs hx)
      refine Set.mem_iUnion.mpr ⟨e.symm ⟨n,hn⟩, ?_⟩
      simpa [C] using hxn
    exact ⟨Fintype.card s,C,fun h => (he h).elim,hc,
      kp_cont_actual_sector_finite_support_partition_in_charts F ζ hζ U R P H _ C K O hK hO hKO hc⟩

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Approximation.UpperRoots.AngularAction
section






noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
open scoped Classical NumberField Matrix
namespace DedekindZetaZeroFree.KPMsActualAngularRootAlgebraSource

theorem projective_action_mk (g : Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (q : KPArch.H3) :
    KPArch.action (Matrix.ProjGenLinGroup.mk g).out q = KPArch.action g q := by
  have he : Matrix.ProjGenLinGroup.mk (Matrix.ProjGenLinGroup.mk g).out =
      Matrix.ProjGenLinGroup.mk g := Quotient.out_eq _
  obtain ⟨u, hu⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp he
  calc
    _ = KPArch.action ((Matrix.ProjGenLinGroup.mk g).out *
        Matrix.GeneralLinearGroup.scalar (Fin 2) u) q := by
      rw [(KPArch.action_laws _ _ _).2, KPArch.scalar_action]
    _ = KPArch.action g q := congrArg (fun k => KPArch.action k q) hu

theorem projective_action_mul (g h : Matrix.ProjGenLinGroup (Fin 2) ℂ)
    (q : KPArch.H3) :
    KPArch.action (g * h).out q =
      KPArch.action g.out (KPArch.action h.out q) := by
  have he : g * h = Matrix.ProjGenLinGroup.mk (g.out * h.out) := by
    rw [map_mul]
    exact congrArg₂ (· * ·) (Quotient.out_eq g).symm (Quotient.out_eq h).symm
  rw [he, projective_action_mk, (KPArch.action_laws _ _ _).2]

variable {F : Type} [Field F] [NumberField F]

theorem archBasepoint_mul (g h : KPSmoothActualFlowData.GInfinity F) :
    KPMsFixedHaarDisintegration.archBasepoint F (g * h) = fun i =>
      KPArch.action (g (KPCusp.complexPlace F i)).out
        (KPMsFixedHaarDisintegration.archBasepoint F h i) := by
  funext i
  exact projective_action_mul _ _ _

theorem projective_action_inv_cancel (g : Matrix.ProjGenLinGroup (Fin 2) ℂ)
    (q : KPArch.H3) :
    KPArch.action g⁻¹.out (KPArch.action g.out q) = q := by
  rw [← projective_action_mul, inv_mul_cancel]
  have he : (1 : Matrix.ProjGenLinGroup (Fin 2) ℂ) =
      Matrix.ProjGenLinGroup.mk 1 := (map_one _).symm
  rw [he, projective_action_mk]
  exact (KPArch.action_laws 1 1 q).1

def archRational (σ : KPCuspArithmetic.PGL2 F) :
    KPSmoothActualFlowData.GInfinity F := fun v =>
  Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map v.embedding σ.out)

theorem archRational_action (σ : KPCuspArithmetic.PGL2 F)
    (q : KPFiniteCuspAtlas.SymmetricSpace F) :
    (fun i => KPArch.action (archRational σ (KPCusp.complexPlace F i)).out (q i)) =
      KPCuspSiegel.action F σ q := by
  have he : σ = Matrix.ProjGenLinGroup.mk σ.out := (Quotient.out_eq σ).symm
  conv_rhs => rw [he, KPCuspSiegel.action_mk]
  funext i
  exact projective_action_mk _ _

variable {F : Type} [Field F] [NumberField F]
variable {ζ : F} {hζ : IsPrimitiveRoot ζ 12}

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

def finiteParameter (z : IsDedekindDomain.FiniteAdeleRing (NumberField.RingOfIntegers F) F) :
    KPGlobalTorusFunctionData.Adeles F := (0,z)

theorem finite_root_mem
    (z : IsDedekindDomain.FiniteAdeleRing (NumberField.RingOfIntegers F) F) :
    KPGlobalTorusFunctionData.N F ζ hζ (finiteParameter F z) ∈
      KPFiniteCuspAtlas.FiniteCover F ζ hζ := by
  rw [MonoidHom.mem_ker]
  unfold KPGlobalTorusFunctionData.N KPAdelicCoverRestrictedProduct.scalarQuotient
    KPCuspGenuineMonodromy.archProjection
  simp only [MonoidHom.comp_apply, QuotientGroup.mk'_apply]
  rw [QuotientGroup.lift_mk']
  simp only [MonoidHom.comp_apply, KPAdelicCoverRestrictedProduct.projection_amalgamation]
  funext w
  change Matrix.ProjGenLinGroup.mk
    (KPAdelicCoverRestrictedProduct.matrixEval F (Sum.inl w)
      (KPAdelicCoverRestrictedProduct.restrictedProjection F ζ hζ
        (KPGlobalTorusFunctionData.rootTuple F ζ hζ (finiteParameter F z)))) = 1
  change Matrix.ProjGenLinGroup.mk
    (KPLocalCover.projection F ζ hζ (Sum.inl w)
      (KPStandardLocalRootLifts.N F ζ hζ (Sum.inl w)
        (KPAdelicCoverRestrictedProduct.adeleEval F (Sum.inl w) (finiteParameter F z)))) = 1
  simp [finiteParameter, KPAdelicCoverRestrictedProduct.adeleEval,
    KPStandardLocalRootLifts.N, KPLocalCover.sectionMap, KPLocalCover.projection,
    KubotaRankTwo.n, RingHom.fst]
  have he : Matrix.GeneralLinearGroup.mkOfDetNeZero
      (!![1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) (KPHilbert.Completion F (Sum.inl w)))
      (by simp [Matrix.det_fin_two]) = 1 := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply]
  change Matrix.GeneralLinearGroup.mkOfDetNeZero
      (!![1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) (KPHilbert.Completion F (Sum.inl w))) _ ∈ _
  exact he.symm ▸ Subgroup.one_mem _

def finiteRoot
    (z : IsDedekindDomain.FiniteAdeleRing (NumberField.RingOfIntegers F) F) :
    KPFiniteCuspAtlas.FiniteCover F ζ hζ :=
  ⟨KPGlobalTorusFunctionData.N F ζ hζ (finiteParameter F z), finite_root_mem F ζ hζ z⟩

@[simp] theorem finiteRoot_zero : finiteRoot F ζ hζ 0 = 1 := by
  apply Subtype.ext
  change KPGlobalTorusFunctionData.N F ζ hζ 0 = 1
  change KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
    (KPRationalAdelicSplitting.N F ζ hζ 0) = 1
  rw [KPRationalAdelicSplitting.N_zero, map_one]

open KPAdelicCoverRestrictedProduct
attribute [local instance] localTopology

 def finiteRootTupleHom :
    Multiplicative (IsDedekindDomain.FiniteAdeleRing (NumberField.RingOfIntegers F) F) →*
      RestrictedCover F ζ hζ where
  toFun z := KPGlobalTorusFunctionData.rootTuple F ζ hζ (finiteParameter F z.toAdd)
  map_one' := by
    apply Subtype.ext
    funext v
    change KPStandardLocalRootLifts.N F ζ hζ v (adeleEval F v 0) = 1
    rw [map_zero, KPStandardLocalRootLifts.N_zero]
  map_mul' z w := by
    apply Subtype.ext
    funext v
    change KPStandardLocalRootLifts.N F ζ hζ v
      (adeleEval F v (finiteParameter F (z.toAdd + w.toAdd))) =
        KPStandardLocalRootLifts.N F ζ hζ v (adeleEval F v (finiteParameter F z.toAdd)) *
        KPStandardLocalRootLifts.N F ζ hζ v (adeleEval F v (finiteParameter F w.toAdd))
    have he : finiteParameter F (z.toAdd + w.toAdd) =
        finiteParameter F z.toAdd + finiteParameter F w.toAdd := by
      apply Prod.ext
      · exact (add_zero 0).symm
      · rfl
    rw [he, map_add, KPStandardLocalRootLifts.N_add]

end DedekindZetaZeroFree.KPMsActualAngularRootAlgebraSource

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Characters.LocalTraceNontriviality
section








noncomputable section
namespace DedekindZetaZeroFree.KPInterface.ResidueConstruction.Raw
open NumberField IsDedekindDomain
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable (F : Type) [Field F] [NumberField F]

def actualQuotientCircle (ψ : ContinuousAddChar (KPAdditiveQuotient F)) :
    AddChar (KPAdditiveQuotient F) Circle where
  toFun := characterCircle F ψ
  map_zero_eq_one' := by apply Subtype.ext; exact ψ.toAddChar.map_zero_eq_one
  map_add_eq_mul' := by
    intro x y
    apply Subtype.ext
    exact ψ.toAddChar.map_add_eq_mul x y

theorem actualQuotientCircle_trace_parameter
    (ψ : ContinuousAddChar (KPAdditiveQuotient F)) :
    ∃! t : F, ∀ x : KPAdeles F,
      ψ.toAddChar (QuotientAddGroup.mk x) =
        (adelicTraceCharacter F (algebraMap F (KPAdeles F) t * x) : ℂ) := by
  obtain ⟨t, ht, hu⟩ := KPAdelicQuotient.quotient_character_parametrization F
    (actualQuotientCircle F ψ) (characterCircle F ψ).continuous
  refine ⟨t, ?_, ?_⟩
  · intro x
    have h := congrArg (fun χ : AddChar (KPAdditiveQuotient F) Circle =>
      (χ (QuotientAddGroup.mk x) : ℂ)) ht
    exact h
  · intro s hs
    apply hu s
    apply AddChar.ext
    intro q
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    apply Subtype.ext
    exact hs x

theorem actualQuotientCircle_nonzero_trace_parameter
    (ψ : ContinuousAddChar (KPAdditiveQuotient F))
    (hψ : KPReflectionSpec.NontrivialCharacter ψ) :
    ∃ t : F, t ≠ 0 ∧ ∀ x : KPAdeles F,
      ψ.toAddChar (QuotientAddGroup.mk x) =
        (adelicTraceCharacter F (algebraMap F (KPAdeles F) t * x) : ℂ) := by
  obtain ⟨t, ht, _⟩ := actualQuotientCircle_trace_parameter F ψ
  refine ⟨t, ?_, ht⟩
  intro hz
  obtain ⟨q, hq⟩ := hψ
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
  have h := ht x
  simp only [hz, map_zero, zero_mul, AddChar.map_zero_eq_one, Circle.coe_one] at h
  exact hq h

theorem actualLocalAdditive_principal_mul (t : F) (v : KPHilbert.Place F)
    (x : KPHilbert.Completion F v) :
    algebraMap F (KPAdeles F) t * actualLocalAdditive F v x =
      actualLocalAdditive F v (algebraMap F (KPHilbert.Completion F v) t * x) := by
  cases v with
  | inl w =>
    apply Prod.ext
    · change (fun j : InfinitePlace F => algebraMap F j.Completion t) * Pi.single w x =
        Pi.single w (algebraMap F w.Completion t * x)
      exact (Pi.single_mul_right (α := fun j : InfinitePlace F => j.Completion)
        (f := fun j => algebraMap F j.Completion t) (i := w) x).symm
    · exact mul_zero _
  | inr q =>
    apply Prod.ext
    · exact mul_zero _
    · exact (RestrictedProduct.mul_single
        (fun w : HeightOneSpectrum (𝓞 F) => w.adicCompletionIntegers F) q x _).symm

theorem actualLocalPsi_nontrivial (ψ : ContinuousAddChar (KPAdditiveQuotient F))
    (hψ : KPReflectionSpec.NontrivialCharacter ψ) (v : KPHilbert.Place F) :
    ∃ x : KPHilbert.Completion F v, (actualLocalPsi F ψ v).toAddChar x ≠ 1 := by
  obtain ⟨t, ht, hf⟩ := actualQuotientCircle_nonzero_trace_parameter F ψ hψ
  by_contra hn
  push Not at hn
  have hall (x : KPHilbert.Completion F v) :
      adelicTraceCharacter F (actualLocalAdditive F v
        (algebraMap F (KPHilbert.Completion F v) t * x)) = 1 := by
    apply Subtype.ext
    have h := hf (actualLocalAdditive F v x)
    rw [actualLocalAdditive_principal_mul] at h
    exact h.symm.trans (hn x)
  have hzero : algebraMap F (KPHilbert.Completion F v) t = 0 := by
    cases v with
    | inl w =>
      apply (archTraceCharacter_nondegenerate w _).mp
      intro x
      have h := hall x
      change adelicTraceCharacter F ((Pi.single w
        (algebraMap F w.Completion t * x), 0) : KPAdeles F) = 1 at h
      rwa [adelicTraceCharacter_arch_single] at h
    | inr q =>
      apply (localFiniteCharacter_nondegenerate F q _).mp
      intro x
      have h := hall x
      change adelicTraceCharacter F ((0, RestrictedProduct.single
        (fun w : HeightOneSpectrum (𝓞 F) => w.adicCompletionIntegers F) q
        (algebraMap F (q.adicCompletion F) t * x)) : KPAdeles F) = 1 at h
      rwa [adelicTraceCharacter_finite_single] at h
  exact ht ((map_eq_zero (algebraMap F (KPHilbert.Completion F v))).mp hzero)

end DedekindZetaZeroFree.KPInterface.ResidueConstruction.Raw

end

end
