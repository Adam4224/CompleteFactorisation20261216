-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0352
public import DZ436.P0349
public import DZ436.P0316
public import DZ436.P0360
public import DZ436.P0245
public import DZ436.P0228
public import DZ436.P0248
public import DZ436.P0311
public import DZ436.P0357
public import DZ436.P0292

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.CenteredLogarithmicSlot
section






noncomputable section
open scoped Classical NumberField
namespace DedekindZetaZeroFree.KPMsFixedHaar

theorem single_slot_mean_zero
    (F : Type) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (w : NumberField.InfinitePlace F) (t : ℝ) :
    (fun i => (if KPCusp.complexPlace F i = w then t else 0) -
      t / (KPCuspLogShape.dimension F : ℝ)) ∈
        KPCuspLogShape.hyperplane (KPCuspLogShape.dimension F) := by

  haveI : IsEmpty {v : NumberField.InfinitePlace F // v.IsReal} := by
    rw [← Fintype.card_eq_zero_iff]
    exact hF
  have hw : w.IsComplex := NumberField.InfinitePlace.not_isReal_iff_isComplex.mp
    (fun h => isEmptyElim (⟨w, h⟩ : {v : NumberField.InfinitePlace F // v.IsReal}))
  have hdim : KPCuspLogShape.dimension F ≠ 0 := by
    haveI : Nonempty {v : NumberField.InfinitePlace F // v.IsComplex} := ⟨⟨w, hw⟩⟩
    have hc : Fintype.card {v : NumberField.InfinitePlace F // v.IsComplex} ≠ 0 :=
      Fintype.card_ne_zero
    simpa [KPCuspLogShape.dimension, NumberField.InfinitePlace.nrComplexPlaces] using hc
  have hd : (KPCuspLogShape.dimension F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdim

  let e : {v : NumberField.InfinitePlace F // v.IsComplex} ≃ Fin (KPCuspLogShape.dimension F) :=
    Fintype.equivFin _
  have hcp : ∀ i : Fin (KPCuspLogShape.dimension F), KPCusp.complexPlace F i = (e.symm i).val :=
    fun i => rfl
  have hinj : Function.Injective (KPCusp.complexPlace F) := by
    intro i j hij
    rw [hcp i, hcp j] at hij
    have h1 : e.symm i = e.symm j := Subtype.ext hij
    exact e.symm.injective h1
  have hi₀ : KPCusp.complexPlace F (e ⟨w, hw⟩) = w := by
    rw [hcp, Equiv.symm_apply_apply]

  have hsum1 : ∑ i, (if KPCusp.complexPlace F i = w then t else 0) = t := by
    have h : ∑ i, (if KPCusp.complexPlace F i = w then t else 0) =
        (if KPCusp.complexPlace F (e ⟨w, hw⟩) = w then t else 0) :=
      Finset.sum_eq_single (e ⟨w, hw⟩)
        (fun i _ hi => by
          have hne : KPCusp.complexPlace F i ≠ w :=
            fun hh => hi (hinj (hh.trans hi₀.symm))
          rw [if_neg hne])
        (fun hmem => absurd (Finset.mem_univ _) hmem)
    rw [h, hi₀, if_pos rfl]

  have hsum2 : ∑ i : Fin (KPCuspLogShape.dimension F),
      t / (KPCuspLogShape.dimension F : ℝ) = t := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
    exact div_mul_cancel₀ t hd
  rw [KPCuspLogShape.hyperplane, LinearMap.mem_ker]
  show (∑ i, ((if KPCusp.complexPlace F i = w then t else 0) -
      t / (KPCuspLogShape.dimension F : ℝ))) = 0
  rw [Finset.sum_sub_distrib, hsum1, hsum2, sub_self]

end DedekindZetaZeroFree.KPMsFixedHaar

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.CuspEnds.ParabolicOverlapRigidity
section






noncomputable section
open scoped Classical
open MeasureTheory
namespace DedekindZetaZeroFree.KPContGenericEndMapRigidity

private theorem actual_element_of_open_overlap
    {G X : Type*} [Group G] [Countable G] [TopologicalSpace X]
    [MeasurableSpace X] [MulAction G X] [ContinuousConstSMul G X]
    (μ : Measure X) [μ.IsOpenPosMeasure]
    (hnull : ∀ g : G, g ≠ 1 → μ {x : X | g • x = x} = 0)
    (Γ P : Subgroup G) (V : Set X) (hV : IsOpen V)
    (hlift : ∀ x ∈ V, ∀ y ∈ V, (∃ γ : Γ, γ • x = y) → ∃ p : P, p • x = y)
    (γ : Γ) (x : X) (hx : x ∈ V) (hγx : γ • x ∈ V) : (γ : G) ∈ P := by
  by_contra hnot
  let O := V ∩ ((fun y : X => (γ : G) • y) ⁻¹' V)
  have hO : IsOpen O := hV.inter (hV.preimage (continuous_const_smul (γ : G)))
  have hOne : O.Nonempty := ⟨x, hx, hγx⟩
  have hsub : O ⊆ ⋃ p : P, {y : X | ((p : G)⁻¹ * (γ : G)) • y = y} := by
    intro y hy
    obtain ⟨p, hp⟩ := hlift y hy.1 ((γ : G) • y) hy.2 ⟨γ, rfl⟩
    apply Set.mem_iUnion.mpr
    refine ⟨p, ?_⟩
    change ((p : G)⁻¹ * (γ : G)) • y = y
    change (p : G) • y = (γ : G) • y at hp
    rw [mul_smul, ← hp, inv_smul_smul]
  have hn : ∀ p : P, (p : G)⁻¹ * (γ : G) ≠ 1 := by
    intro p he
    have heq : (γ : G) = p := (inv_mul_eq_one.mp he).symm
    exact hnot (heq ▸ p.property)
  have hz : μ (⋃ p : P, {y : X | ((p : G)⁻¹ * (γ : G)) • y = y}) = 0 :=
    measure_iUnion_null (fun p => hnull _ (hn p))
  exact hO.measure_ne_zero μ hOne (measure_mono_null hsub hz)

theorem actual_high_intersection_of_endMap_injective
    (F : Type) [Field F] [NumberField F]
    (hd : 0 < KPCuspLogShape.dimension F)
    (Γ : Subgroup (KPCuspArithmetic.PGL2 F))
    (q : KPCuspArithmetic.Cusp F) (σ : KPCuspArithmetic.PGL2 F) (T : ℝ)
    (hembed : Function.Injective (KPFiniteCuspAtlas.endMap F Γ q σ T))
    (γ : Γ) (z : KPArch.Space (KPCuspLogShape.dimension F))
    (hz : z ∈ KPCuspSiegel.highCusp F σ T)
    (hγz : (γ : KPCuspArithmetic.PGL2 F) • z ∈ KPCuspSiegel.highCusp F σ T) :
    (γ : KPCuspArithmetic.PGL2 F) ∈ KPCuspSiegel.parabolic F Γ q := by
  let : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ) (M := F)
  let : Countable (Matrix (Fin 2) (Fin 2) F) := by
    change Countable (Fin 2 → Fin 2 → F); infer_instance
  let : Countable (Matrix.GeneralLinearGroup (Fin 2) F) :=
    Function.Injective.countable Units.val_injective
  let : Countable (KPCuspArithmetic.PGL2 F) :=
    Function.Surjective.countable Matrix.ProjGenLinGroup.mk_surjective
  let := KPFiniteAdelicCuspEnds.canonicalAction_continuousConstSMul F
  apply actual_element_of_open_overlap (volume : Measure (KPArch.Space (KPCuspLogShape.dimension F)))
    (KPFiniteAdelicCuspEnds.FundamentalDomainGeometry.rationalProjective_fixed_locus_volume_zero F hd)
    Γ (KPCuspSiegel.parabolic F Γ q) (KPCuspSiegel.highCusp F σ T)
    (KPCuspSiegel.isOpen_highCusp F σ T) _ γ z hz hγz
  intro x hx y hy hxy
  obtain ⟨x₀, hx₀, rfl⟩ := hx
  obtain ⟨y₀, hy₀, rfl⟩ := hy
  let c := (KPCuspCharts.toArchHomeomorph F hd).symm x₀
  let d := (KPCuspCharts.toArchHomeomorph F hd).symm y₀
  have hc : KPCuspCharts.toArch F c = x₀ :=
    (KPCuspCharts.toArchHomeomorph F hd).apply_symm_apply x₀
  have hd' : KPCuspCharts.toArch F d = y₀ :=
    (KPCuspCharts.toArchHomeomorph F hd).apply_symm_apply y₀
  have hcT : T < c.2 := by
    rw [← KPCuspCharts.toArch_meanHeight F hd c, hc]; exact hx₀
  have hdT : T < d.2 := by
    rw [← KPCuspCharts.toArch_meanHeight F hd d, hd']; exact hy₀
  have heq : KPFiniteCuspAtlas.endMap F Γ q σ T
      (Quotient.mk _ (⟨d, hdT⟩ : {p : KPCuspCharts.Coordinates F // T < p.2})) =
      KPFiniteCuspAtlas.endMap F Γ q σ T
      (Quotient.mk _ (⟨c, hcT⟩ : {p : KPCuspCharts.Coordinates F // T < p.2})) := by
    simp only [KPFiniteCuspAtlas.endMap, Quotient.lift_mk, hc, hd']
    exact Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr hxy))
  have hrel := Quotient.exact (hembed heq)
  obtain ⟨p, hp⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hrel)
  refine ⟨⟨KPCuspGenuineMonodromy.cuspInclusion F Γ q σ p, ?_⟩, ?_⟩
  · change (KPCuspGenuineMonodromy.cuspInclusion F Γ q σ p : KPCuspArithmetic.PGL2 F) ∈
      Γ ⊓ MulAction.stabilizer (KPCuspArithmetic.PGL2 F) q
    obtain ⟨k, hk, he⟩ := Subgroup.mem_map.mp p.property
    have he' : (KPCuspGenuineMonodromy.cuspInclusion F Γ q σ p : KPCuspArithmetic.PGL2 F) = k := by
      rw [KPCuspGenuineMonodromy.cuspInclusion_formula, ← he]
      simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, MulAut.conj_apply]
      group
    rw [he']; exact hk
  · change (KPCuspGenuineMonodromy.cuspInclusion F Γ q σ p : KPCuspArithmetic.PGL2 F) •
      (σ • x₀) = σ • y₀
    rw [KPCuspGenuineMonodromy.cuspInclusion_formula, mul_smul, mul_smul, inv_smul_smul]
    change (p : KPCuspArithmetic.PGL2 F) • KPCuspCharts.toArch F c = KPCuspCharts.toArch F d at hp
    rw [← hc, ← hd', hp]

end DedekindZetaZeroFree.KPContGenericEndMapRigidity

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.SmoothLocalCharts
section








section

noncomputable section
namespace DedekindZetaZeroFree.KPSmoothLocalQuotientCharts

open MeasureTheory Topology
open scoped NumberField Classical Topology ENNReal Matrix.Norms.Operator

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

abbrev ActualCover := KPCubicCoverConstruction.AdelicPGL2Cover F ζ hζ

abbrev rationalSplit := KPRationalAdelicSplitting.rationalPGLHom F ζ hζ

abbrev rationalSubgroup : Subgroup (ActualCover F ζ hζ) :=
  (rationalSplit F ζ hζ).range

abbrev X := _root_.Quotient (QuotientGroup.rightRel (rationalSubgroup F ζ hζ))

instance : MeasurableSpace (ActualCover F ζ hζ) := borel _

instance : MeasurableSpace (X F ζ hζ) := borel _

def finiteTuples : Subgroup (KPAdelicCoverRestrictedProduct.RestrictedCover F ζ hζ) where
  carrier := {g | ∀ w : NumberField.InfinitePlace F, g (Sum.inl w) = 1}
  one_mem' := by simp
  mul_mem' := by intro g h hg hh w; simp [hg w, hh w]
  inv_mem' := by intro g hg w; simp [hg w]

def finiteSubgroup : Subgroup (ActualCover F ζ hζ) :=
  (finiteTuples F ζ hζ).map
    ((KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ).comp
      (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ))

abbrev FiniteLevel := CompactOpenLevel (finiteSubgroup F ζ hζ)

def levelSubgroup (U : FiniteLevel F ζ hζ) : Subgroup (ActualCover F ζ hζ) :=
  U.toOpenSubgroup.toSubgroup.map (finiteSubgroup F ζ hζ).subtype

abbrev centreMap := KPAdelicCoverRestrictedProduct.pglCentralInjection F ζ hζ

def rightSubgroup (U : FiniteLevel F ζ hζ) (geometric : Bool) :
    Subgroup (ActualCover F ζ hζ) :=
  if geometric then levelSubgroup F ζ hζ U ⊔ (centreMap F ζ hζ).range
  else levelSubgroup F ζ hζ U

abbrev LevelSpace (U : FiniteLevel F ζ hζ) (geometric : Bool) :=
  DoubleCoset.Quotient (rationalSubgroup F ζ hζ : Set (ActualCover F ζ hζ))
    (rightSubgroup F ζ hζ U geometric : Set (ActualCover F ζ hζ))

instance (U : FiniteLevel F ζ hζ) (geometric : Bool) :
    TopologicalSpace (LevelSpace F ζ hζ U geometric) :=
  inferInstanceAs (TopologicalSpace (_root_.Quotient _))

instance (U : FiniteLevel F ζ hζ) (geometric : Bool) :
    MeasurableSpace (LevelSpace F ζ hζ U geometric) := borel _

abbrev ArchGroup := NumberField.InfinitePlace F → Matrix.ProjGenLinGroup (Fin 2) ℂ

instance : TopologicalSpace (ArchGroup F) := Pi.topologicalSpace
instance : MeasurableSpace (ArchGroup F) := borel _

abbrev Coordinates := (NumberField.InfinitePlace F × Fin 3 × Fin 2) → ℝ

def lieMatrix (x : Coordinates F) (w : NumberField.InfinitePlace F) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  let z : Fin 3 → ℂ := fun i => ⟨x (w, i, 0), x (w, i, 1)⟩
  !![z 0, z 1; z 2, -z 0]

def matrixExp (x : Coordinates F) : ArchGroup F := fun w =>
  Matrix.ProjGenLinGroup.mk
    ((NormedSpace.isUnit_exp (lieMatrix F x w)).unit)

end DedekindZetaZeroFree.KPSmoothLocalQuotientCharts

end

end

section

noncomputable section
namespace DedekindZetaZeroFree.KPSmoothLocalQuotientCharts

open MeasureTheory Topology
open scoped NumberField Classical Topology ENNReal Matrix.Norms.Operator

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

def quotientMap : ActualCover F ζ hζ → X F ζ hζ :=
  _root_.Quotient.mk _

theorem ordinary_genuine_norm (ε : rootsOfUnity 3 F) :
    ‖(KPLocalCover.coefficientEmbedding F ζ hζ (KPLocalCover.threeToSix F ε) : ℂ)‖ = 1 := by
  apply Complex.norm_eq_one_of_pow_eq_one (n := 6) _ (by decide)
  have hp : (KPLocalCover.threeToSix F ε) ^ 6 = 1 :=
    Subtype.ext (KPLocalCover.threeToSix F ε).property
  have hm := congrArg (fun z : ℂˣ => (z : ℂ))
    (congrArg (KPLocalCover.coefficientEmbedding F ζ hζ) hp)
  simpa using hm

def ordinaryGenuine : rootsOfUnity 3 F →* Circle where
  toFun ε := ⟨(KPLocalCover.coefficientEmbedding F ζ hζ
    (KPLocalCover.threeToSix F ε) : ℂ), by
      simpa [Submonoid.unitSphere] using ordinary_genuine_norm F ζ hζ ε⟩
  map_one' := by apply Subtype.ext; simp
  map_mul' := by
    intro a b
    apply Subtype.ext
    change ((KPLocalCover.coefficientEmbedding F ζ hζ)
      ((KPLocalCover.threeToSix F) (a * b)) : ℂ) = _ * _
    simp

def levelMap (U : FiniteLevel F ζ hζ) (geometric : Bool) :
    ActualCover F ζ hζ → LevelSpace F ζ hζ U geometric :=
  DoubleCoset.mk (rationalSubgroup F ζ hζ) (rightSubgroup F ζ hζ U geometric)

def levelMeasure (μX : Measure (X F ζ hζ)) (U : FiniteLevel F ζ hζ)
    (geometric : Bool) : Measure (LevelSpace F ζ hζ U geometric) :=
  Measure.map (_root_.Quotient.lift (levelMap F ζ hζ U geometric) (by
    intro a b hab
    apply _root_.Quotient.sound
    obtain ⟨γ, hγ, hγeq⟩ : ∃ γ ∈ rationalSubgroup F ζ hζ, b = γ * a := by
      refine ⟨b * a⁻¹, ?_, by simp⟩
      exact QuotientGroup.rightRel_apply.mp hab
    exact DoubleCoset.rel_iff.mpr ⟨γ, hγ, 1,
      (rightSubgroup F ζ hζ U geometric).one_mem, by simpa using hγeq⟩)) μX

def glArchProjection : KPAdelicCoverRestrictedProduct.AdelicGL2 F →* ArchGroup F where
  toFun g w := Matrix.ProjGenLinGroup.mk
    (Matrix.GeneralLinearGroup.map
      ((NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex
        (KPHilbert.infinite_isComplex F ζ hζ w)).toRingHom.comp
        (KPAdelicCoverRestrictedProduct.adeleEval F (Sum.inl w))) g)
  map_one' := by ext w; simp
  map_mul' := by intro g h; ext w; simp

theorem scalars_le_arch_kernel : KPAdelicCoverRestrictedProduct.scalarSubgroup F ≤
    (glArchProjection F ζ hζ).ker := by
  rintro g ⟨u, rfl⟩
  change glArchProjection F ζ hζ (Matrix.GeneralLinearGroup.scalar (Fin 2) u) = 1
  ext w
  change Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map _
    (Matrix.GeneralLinearGroup.scalar (Fin 2) u)) = 1
  rw [Matrix.GeneralLinearGroup.map_scalar, Matrix.ProjGenLinGroup.mk_scalar]

def archProjection : ActualCover F ζ hζ →* ArchGroup F :=
  (QuotientGroup.lift (KPAdelicCoverRestrictedProduct.scalarSubgroup F)
    (glArchProjection F ζ hζ) (scalars_le_arch_kernel F ζ hζ)).comp
      (KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ)

def ArchSupported (g : ActualCover F ζ hζ) : Prop :=
  ∀ q : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F),
    ∃ r : KPAdelicCoverRestrictedProduct.AdelicGL2 F,
      QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F) r =
        KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ g ∧
      Matrix.ProjGenLinGroup.mk
        (Matrix.GeneralLinearGroup.map
          (KPAdelicCoverRestrictedProduct.adeleEval F (Sum.inr q)) r) = 1

structure HaarRecipe where
  adelicHaar : Measure (ActualCover F ζ hζ)
  adelic_isHaar : adelicHaar.IsHaarMeasure
  archHaar : Measure (ArchGroup F)
  arch_isHaar : archHaar.IsHaarMeasure
  quotientHaar : Measure (X F ζ hζ)
  domain : Set (ActualCover F ζ hζ)
  domain_measurable : MeasurableSet domain
  domain_fundamental : IsFundamentalDomain (rationalSubgroup F ζ hζ) domain adelicHaar
  quotient_normalization :
    Measure.map (quotientMap F ζ hζ) (adelicHaar.restrict domain) = quotientHaar

def UFixedScalar (U : FiniteLevel F ζ hζ) (f : ActualCover F ζ hζ → ℂ) : Prop :=
  (∀ γ : rationalSubgroup F ζ hζ, ∀ g, f (γ * g) = f g) ∧
  (∀ u : levelSubgroup F ζ hζ U, ∀ g, f (g * u) = f g)

def ScalarAtLevel (U : FiniteLevel F ζ hζ) (χ : rootsOfUnity 3 F →* Circle)
    (f : ActualCover F ζ hζ → ℂ) : Prop :=
  (∀ γ : rationalSubgroup F ζ hζ, ∀ g, f (γ * g) = f g) ∧
  (∀ u : levelSubgroup F ζ hζ U, ∀ g, f (g * u) = f g) ∧
  (∀ ε : rootsOfUnity 3 F, ∀ g,
    f (g * centreMap F ζ hζ ε) = (χ ε : ℂ) * f g)

def ChartScalar (U : FiniteLevel F ζ hζ) (geometric : Bool)
    (χ : rootsOfUnity 3 F →* Circle) (f : ActualCover F ζ hζ → ℂ) : Prop :=
  if geometric then ScalarAtLevel F ζ hζ U χ f else UFixedScalar F ζ hζ U f

def DescendedNorm (U : FiniteLevel F ζ hζ) (geometric : Bool)
    (f : ActualCover F ζ hζ → ℂ)
    (q : LevelSpace F ζ hζ U geometric → ℝ≥0∞) : Prop :=
  ∀ g, q (levelMap F ζ hζ U geometric g) = ENNReal.ofReal (‖f g‖ ^ 2)

structure LiftedChart (U : FiniteLevel F ζ hζ) (geometric : Bool)
    (χ : rootsOfUnity 3 F →* Circle) where
  openSet : Set (ArchGroup F)
  openSet_open : IsOpen openSet
  stabilizer : Type
  stabilizer_group : Group stabilizer
  stabilizer_finite : Fintype stabilizer
  action : stabilizer →* (openSet ≃ₜ openSet)
  centralLabel : stabilizer →* rootsOfUnity 3 F
  lift : openSet → ActualCover F ζ hζ
  lift_continuous : Continuous lift

  finiteRepresentative : ActualCover F ζ hζ
  lift_arch_projection : ∀ x : openSet,
    archProjection F ζ hζ (lift x * finiteRepresentative⁻¹) = x.val
  lift_finite_support : ∀ x : openSet,
    ArchSupported F ζ hζ (lift x * finiteRepresentative⁻¹)
  chartMap : openSet → LevelSpace F ζ hζ U geometric
  chartMap_lift : ∀ x, chartMap x = levelMap F ζ hζ U geometric (lift x)
  neighborhood : Set (LevelSpace F ζ hζ U geometric)
  neighborhood_open : IsOpen neighborhood
  chartMap_range : Set.range chartMap = neighborhood
  chartMap_quotient : IsQuotientMap (fun x : openSet =>
    (⟨chartMap x, by rw [← chartMap_range]; exact Set.mem_range_self x⟩ : neighborhood))
  orbit_fibers : ∀ x y, chartMap x = chartMap y ↔
    ∃ s : stabilizer, action s x = y
  section_equivariance : ∀ f, ChartScalar F ζ hζ U geometric χ f →
    ∀ s : stabilizer, ∀ x, f (lift (action s x)) =
      (if geometric then (χ (centralLabel s) : ℂ) else 1) * f (lift x)

attribute [instance] LiftedChart.stabilizer_group LiftedChart.stabilizer_finite

structure SmallerChart {U : FiniteLevel F ζ hζ} {geometric : Bool}
    {χ : rootsOfUnity 3 F →* Circle} (C : LiftedChart F ζ hζ U geometric χ) where
  carrier : Set (ArchGroup F)
  isOpen : IsOpen carrier
  closure_compact : IsCompact (closure carrier)
  closure_subset : closure carrier ⊆ C.openSet

def liftedNorm {U : FiniteLevel F ζ hζ} {geometric : Bool}
    {χ : rootsOfUnity 3 F →* Circle} (C : LiftedChart F ζ hζ U geometric χ)
    (f : ActualCover F ζ hζ → ℂ) : C.openSet → ℝ≥0∞ :=
  fun x => ENNReal.ofReal (‖f (C.lift x)‖ ^ 2)

def liftedMeasure {U : FiniteLevel F ζ hζ} {geometric : Bool}
    {χ : rootsOfUnity 3 F →* Circle} (C : LiftedChart F ζ hζ U geometric χ)
    (μ : Measure (ArchGroup F)) : Measure C.openSet :=
  Measure.comap Subtype.val (μ.restrict C.openSet)

private def toRawRecipe (R : HaarRecipe F ζ hζ) :
    LocalQuotientCharts.Raw.HaarRecipe F ζ hζ where
  adelicHaar := R.adelicHaar
  adelic_isHaar := R.adelic_isHaar
  archHaar := R.archHaar
  arch_isHaar := R.arch_isHaar
  quotientHaar := R.quotientHaar
  domain := R.domain
  domain_measurable := R.domain_measurable
  domain_fundamental := R.domain_fundamental
  quotient_normalization := R.quotient_normalization

private def toRawChart {U : FiniteLevel F ζ hζ} {geometric : Bool}
    {χ : rootsOfUnity 3 F →* Circle} (C : LiftedChart F ζ hζ U geometric χ) :
    LocalQuotientCharts.Raw.LiftedChart F ζ hζ U geometric χ where
  openSet := C.openSet
  openSet_open := C.openSet_open
  stabilizer := C.stabilizer
  stabilizer_group := C.stabilizer_group
  stabilizer_finite := C.stabilizer_finite
  action := C.action
  centralLabel := C.centralLabel
  lift := C.lift
  lift_continuous := C.lift_continuous
  finiteRepresentative := C.finiteRepresentative
  lift_arch_projection := C.lift_arch_projection
  lift_finite_support := C.lift_finite_support
  chartMap := C.chartMap
  chartMap_lift := C.chartMap_lift
  neighborhood := C.neighborhood
  neighborhood_open := C.neighborhood_open
  chartMap_range := C.chartMap_range
  chartMap_quotient := C.chartMap_quotient
  orbit_fibers := C.orbit_fibers
  section_equivariance := C.section_equivariance

private def fromRawChart {U : FiniteLevel F ζ hζ} {geometric : Bool}
    {χ : rootsOfUnity 3 F →* Circle}
    (C : LocalQuotientCharts.Raw.LiftedChart F ζ hζ U geometric χ) :
    LiftedChart F ζ hζ U geometric χ where
  openSet := C.openSet
  openSet_open := C.openSet_open
  stabilizer := C.stabilizer
  stabilizer_group := C.stabilizer_group
  stabilizer_finite := C.stabilizer_finite
  action := C.action
  centralLabel := C.centralLabel
  lift := C.lift
  lift_continuous := C.lift_continuous
  finiteRepresentative := C.finiteRepresentative
  lift_arch_projection := C.lift_arch_projection
  lift_finite_support := C.lift_finite_support
  chartMap := C.chartMap
  chartMap_lift := C.chartMap_lift
  neighborhood := C.neighborhood
  neighborhood_open := C.neighborhood_open
  chartMap_range := C.chartMap_range
  chartMap_quotient := C.chartMap_quotient
  orbit_fibers := C.orbit_fibers
  section_equivariance := C.section_equivariance

private def toRawSmaller {U : FiniteLevel F ζ hζ} {geometric : Bool}
    {χ : rootsOfUnity 3 F →* Circle} {C : LiftedChart F ζ hζ U geometric χ}
    (C₀ : SmallerChart F ζ hζ C) :
    LocalQuotientCharts.Raw.SmallerChart F ζ hζ (toRawChart F ζ hζ C) where
  carrier := C₀.carrier
  isOpen := C₀.isOpen
  closure_compact := C₀.closure_compact
  closure_subset := C₀.closure_subset

private def fromRawSmaller {U : FiniteLevel F ζ hζ} {geometric : Bool}
    {χ : rootsOfUnity 3 F →* Circle}
    {C : LocalQuotientCharts.Raw.LiftedChart F ζ hζ U geometric χ}
    (C₀ : LocalQuotientCharts.Raw.SmallerChart F ζ hζ C) :
    SmallerChart F ζ hζ (fromRawChart F ζ hζ C) where
  carrier := C₀.carrier
  isOpen := C₀.isOpen
  closure_compact := C₀.closure_compact
  closure_subset := C₀.closure_subset

theorem quotient_full_support (R : HaarRecipe F ζ hζ) :
    R.quotientHaar.IsOpenPosMeasure ∧
      ∀ (U : FiniteLevel F ζ hζ) (geometric : Bool),
        (levelMeasure F ζ hζ R.quotientHaar U geometric).IsOpenPosMeasure := by
  letI : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  letI : Countable (Matrix (Fin 2) (Fin 2) F) :=
    inferInstanceAs (Countable (Fin 2 → Fin 2 → F))
  letI : Countable (KubotaRankTwo.GL2 F) := Units.val_injective.countable
  letI : Countable (KPRationalAdelicSplitting.RationalPGL2 F) :=
    (Quotient.mk'_surjective (s := QuotientGroup.leftRel
      (KPRationalAdelicSplitting.rationalScalars F))).countable
  letI : Countable (rationalSubgroup F ζ hζ) :=
    Set.Countable.to_subtype (Set.countable_range (rationalSplit F ζ hζ))
  have hfirst : R.quotientHaar.IsOpenPosMeasure := by
    letI : BorelSpace (ActualCover F ζ hζ) := ⟨rfl⟩
    letI : BorelSpace (X F ζ hζ) := ⟨rfl⟩
    letI : IsTopologicalGroup (ActualCover F ζ hζ) :=
      (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
    letI := R.adelic_isHaar
    let p := quotientMap F ζ hζ
    have hp : Continuous p := continuous_quotient_mk'
    have hinv : ∀ (γ : rationalSubgroup F ζ hζ) (g : ActualCover F ζ hζ),
        p (γ * g) = p g := by
      intro γ g
      apply Quotient.sound
      apply QuotientGroup.rightRel_apply.mpr
      simpa using (rationalSubgroup F ζ hζ).inv_mem γ.property
    refine ⟨fun V hVo hVn => ?_⟩
    rw [← R.quotient_normalization, Measure.map_apply hp.measurable hVo.measurableSet,
      Measure.restrict_apply (hVo.preimage hp).measurableSet]
    intro hz
    have hz' := R.domain_fundamental.measure_zero_of_invariant (p ⁻¹' V) ?_ hz
    · exact (hVo.preimage hp).measure_ne_zero R.adelicHaar
        ((Quotient.mk'_surjective (s := QuotientGroup.rightRel (rationalSubgroup F ζ hζ))).nonempty_preimage.mpr hVn) hz'
    · intro γ
      ext g
      simp only [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_preimage]
      change p ((γ⁻¹ : rationalSubgroup F ζ hζ) * g) ∈ V ↔ p g ∈ V
      rw [hinv]
  refine ⟨hfirst, ?_⟩
  intro U geometric
  letI : BorelSpace (X F ζ hζ) := ⟨rfl⟩
  letI : BorelSpace (LevelSpace F ζ hζ U geometric) := ⟨rfl⟩
  letI := hfirst
  unfold levelMeasure
  apply Continuous.isOpenPosMeasure_map
  · apply Continuous.quotient_lift
    exact continuous_quotient_mk'
  · intro x
    obtain ⟨g, rfl⟩ := (Quotient.mk'_surjective (s := DoubleCoset.setoid (rationalSubgroup F ζ hζ : Set (ActualCover F ζ hζ)) (rightSubgroup F ζ hζ U geometric : Set (ActualCover F ζ hζ)))) x
    exact ⟨quotientMap F ζ hζ g, rfl⟩

private theorem chartMap_open {U : FiniteLevel F ζ hζ} {geometric : Bool}
    {χ : rootsOfUnity 3 F →* Circle} (C : LiftedChart F ζ hζ U geometric χ) :
    IsOpenMap C.chartMap := by
  intro V hV
  let p : C.openSet → C.neighborhood := fun x => ⟨C.chartMap x, by
    rw [← C.chartMap_range]; exact Set.mem_range_self x⟩
  have hp : IsQuotientMap p := C.chartMap_quotient
  have hsat : p ⁻¹' (p '' V) = ⋃ s : C.stabilizer, (C.action s) ⁻¹' V := by
    ext x
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨y, hy, hyx⟩
      have hxy : C.chartMap x = C.chartMap y := (congrArg Subtype.val hyx).symm
      obtain ⟨s, hs⟩ := (C.orbit_fibers x y).mp hxy
      exact ⟨s, hs ▸ hy⟩
    · rintro ⟨s, hs⟩
      refine ⟨C.action s x, hs, ?_⟩
      apply Subtype.ext
      exact ((C.orbit_fibers x (C.action s x)).mpr ⟨s, rfl⟩).symm
  have ho : IsOpen (p '' V) := hp.isOpen_preimage.mp (by
    rw [hsat]
    exact isOpen_iUnion fun s => hV.preimage (C.action s).continuous)
  convert C.neighborhood_open.isOpenMap_subtype_val _ ho using 1
  simp only [Set.image_image]
  rfl

private theorem descendedNorm_right (U : FiniteLevel F ζ hζ) (geometric : Bool)
    (χ : rootsOfUnity 3 F →* Circle) (f : ActualCover F ζ hζ → ℂ)
    (hf : ChartScalar F ζ hζ U geometric χ f) :
    ∀ k ∈ rightSubgroup F ζ hζ U geometric, ∀ g, ‖f (g * k)‖ = ‖f g‖ := by
  cases geometric
  · intro k hk g
    exact congrArg norm ((hf.2 ⟨k, hk⟩) g)
  · change ScalarAtLevel F ζ hζ U χ f at hf
    intro k hk
    change k ∈ levelSubgroup F ζ hζ U ⊔ (centreMap F ζ hζ).range at hk
    let H : Subgroup (ActualCover F ζ hζ) :=
      { carrier := {k | ∀ g, ‖f (g * k)‖ = ‖f g‖}
        one_mem' := by intro g; simp
        mul_mem' := by intro a b ha hb g; rw [← mul_assoc, hb, ha]
        inv_mem' := by
          intro a ha g
          have h := ha (g * a⁻¹)
          simpa using h.symm }
    have hle : levelSubgroup F ζ hζ U ⊔ (centreMap F ζ hζ).range ≤ H := by
      refine sup_le ?_ ?_
      · intro k hk g
        exact congrArg norm (hf.2.1 ⟨k, hk⟩ g)
      · rintro k ⟨ε, rfl⟩ g
        simp [hf.2.2 ε g, norm_mul]
    exact hle hk
private theorem descendedNorm_rel (U : FiniteLevel F ζ hζ) (geometric : Bool)
    (χ : rootsOfUnity 3 F →* Circle) (f : ActualCover F ζ hζ → ℂ)
    (hf : ChartScalar F ζ hζ U geometric χ f) :
    ∀ a b, DoubleCoset.setoid
      (rationalSubgroup F ζ hζ : Set (ActualCover F ζ hζ))
      (rightSubgroup F ζ hζ U geometric : Set (ActualCover F ζ hζ)) a b →
        ENNReal.ofReal (‖f a‖ ^ 2) = ENNReal.ofReal (‖f b‖ ^ 2) := by
  intro a b hab
  obtain ⟨γ, hγ, k, hk, rfl⟩ := DoubleCoset.rel_iff.mp hab
  have hleft : ∀ (γ : rationalSubgroup F ζ hζ) g, f (γ * g) = f g := by
    cases geometric
    · exact hf.1
    · exact hf.1
  rw [descendedNorm_right F ζ hζ U geometric χ f hf k hk,
    hleft ⟨γ, hγ⟩ a]

structure ExponentialChart (g : ArchGroup F) where
  chart : PartialHomeomorph (Coordinates F) (ArchGroup F)
  zero_mem : (0 : Coordinates F) ∈ chart.source
  exponential_formula : ∀ x ∈ chart.source, chart x = g * matrixExp F x

private def toRawExponential {g : ArchGroup F} (E : ExponentialChart F g) :
    LocalQuotientCharts.Raw.ExponentialChart F g where
  chart := E.chart
  zero_mem := E.zero_mem
  exponential_formula := E.exponential_formula

private def fromRawExponential {g : ArchGroup F}
    (E : LocalQuotientCharts.Raw.ExponentialChart F g) :
    ExponentialChart F g where
  chart := E.chart
  zero_mem := E.zero_mem
  exponential_formula := E.exponential_formula

def cutoffLift {U : FiniteLevel F ζ hζ} {geometric : Bool}
    {χ : rootsOfUnity 3 F →* Circle} (C : LiftedChart F ζ hζ U geometric χ)
    (η : LevelSpace F ζ hζ U geometric → ℝ) (g : ArchGroup F) : ℝ :=
  if hg : g ∈ C.openSet then η (C.chartMap ⟨g, hg⟩) else 0

def rightLieField {g : ArchGroup F} (C : ExponentialChart F g)
    (b : NumberField.InfinitePlace F × Fin 3 × Fin 2) (x : Coordinates F) :
    Coordinates F :=
  deriv (fun t : ℝ => C.chart.symm
    (C.chart x * matrixExp F (t • Pi.single b 1))) 0

end DedekindZetaZeroFree.KPSmoothLocalQuotientCharts

end
end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.RationalQuotientCompactMass
section






noncomputable section
open MeasureTheory
open scoped Classical NumberField Topology ENNReal Pointwise

namespace DedekindZetaZeroFree.KPGlobalResidualKernel.RawStageL2.TruncatedEstimate.CompactCore.ArchimedeanGeometry

variable {F : Type} [Field F] [NumberField F]
variable {ζ : F} {hζ : IsPrimitiveRoot ζ 12}

theorem quotientHaar_compact_ne_top
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (K : Set (KPSmoothLocalQuotientCharts.X F ζ hζ)) (hK : IsCompact K) :
    R.quotientHaar K ≠ ⊤ := by
  let q := KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
  let ν := R.adelicHaar
  let D := R.domain
  haveI : T2Space (KPSmoothLocalQuotientCharts.ActualCover F ζ hζ) :=
    (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).1
  haveI : LocallyCompactSpace (KPSmoothLocalQuotientCharts.ActualCover F ζ hζ) :=
    (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).2.1
  haveI : IsTopologicalGroup (KPSmoothLocalQuotientCharts.ActualCover F ζ hζ) :=
    (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).2.2
  haveI : SecondCountableTopology (KPSmoothLocalQuotientCharts.ActualCover F ζ hζ) :=
    ActualQuotient.actual_cover_secondCountable F ζ hζ
  haveI : BorelSpace (KPSmoothLocalQuotientCharts.ActualCover F ζ hζ) := ⟨rfl⟩
  haveI : BorelSpace (KPSmoothLocalQuotientCharts.X F ζ hζ) := ⟨rfl⟩
  haveI : ν.IsHaarMeasure := R.adelic_isHaar
  haveI : Countable (KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ) := by
    have hΓ := ActualQuotient.actual_rational_closed_discrete F ζ hζ
    exact (IsLindelof.countable_of_isDiscrete hΓ.1.isLindelof hΓ.2).to_subtype
  haveI : SMulInvariantMeasure (KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ)
      (KPSmoothLocalQuotientCharts.ActualCover F ζ hζ) ν := inferInstance
  have hqcont : Continuous q := continuous_quot_mk
  have hqopen : IsOpenMap q := isOpenMap_quotient_mk'_mul

  have hpt : ∀ x : K, ∃ W : Set (KPSmoothLocalQuotientCharts.ActualCover F ζ hζ),
      IsOpen W ∧ (x : KPSmoothLocalQuotientCharts.X F ζ hζ) ∈ q '' W ∧ ν W < ⊤ := by
    intro x
    obtain ⟨g, hg⟩ := Quotient.mk_surjective (x : KPSmoothLocalQuotientCharts.X F ζ hζ)
    obtain ⟨C, hC, hCn⟩ := exists_compact_mem_nhds g
    refine ⟨interior C, isOpen_interior, ?_, ?_⟩
    · rw [← hg]
      exact ⟨g, mem_interior_iff_mem_nhds.2 hCn, rfl⟩
    · exact lt_of_le_of_lt (measure_mono interior_subset) hC.measure_lt_top
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun i : K => q '' (Classical.choose (hpt i)))
    (fun i => hqopen _ (Classical.choose_spec (hpt i)).1)
    (fun x hx => Set.mem_iUnion.2 ⟨⟨x, hx⟩, (Classical.choose_spec (hpt ⟨x, hx⟩)).2.1⟩)
  set W : Set (KPSmoothLocalQuotientCharts.ActualCover F ζ hζ) :=
    ⋃ i ∈ t, Classical.choose (hpt i) with hWdef
  have hWopen : IsOpen W := by
    rw [hWdef]
    exact isOpen_biUnion fun i _ => (Classical.choose_spec (hpt i)).1
  have hWtop : ν W < ⊤ := by
    rw [hWdef]
    calc ν (⋃ i ∈ t, Classical.choose (hpt i))
        ≤ ∑ i ∈ t, ν (Classical.choose (hpt i)) := measure_biUnion_finset_le _ _
      _ < ⊤ := ENNReal.sum_lt_top.mpr
          (fun i _ => (Classical.choose_spec (hpt i)).2.2)

  have hKsub : K ⊆ q '' W := by
    intro x hx
    obtain ⟨i, hit, w, hw, hqw⟩ := Set.mem_iUnion₂.1 (ht hx)
    refine ⟨w, ?_, hqw⟩
    rw [hWdef]
    exact Set.subset_biUnion_of_mem hit hw
  have hpre : q ⁻¹' (q '' W) ⊆
      ⋃ γ : KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ, γ • W := by
    intro y hy
    obtain ⟨w, hw, hyw⟩ := hy
    have hrel : QuotientGroup.rightRel (KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ)
        w y := Quotient.exact hyw
    rw [QuotientGroup.rightRel_apply] at hrel
    refine Set.mem_iUnion.2
      ⟨(⟨y * w⁻¹, hrel⟩ : KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ), ?_⟩
    refine Set.mem_smul_set.2 ⟨w, hw, ?_⟩
    show (y * w⁻¹ : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ) * w = y
    simp [mul_assoc]

  have hbound : ν (D ∩ ⋃ γ : KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ, γ • W) ≤
      ν W := by
    have htsum : ν W = ∑' γ : KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ,
        ν (W ∩ γ⁻¹ • D) :=
      (R.domain_fundamental.measure_eq_tsum' W).trans
        ((Equiv.inv (KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ)).tsum_eq
          (fun γ => ν (W ∩ γ • D))).symm
    have hsub : ν (D ∩ ⋃ γ : KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ, γ • W) ≤
        ∑' γ : KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ, ν (D ∩ γ • W) := by
      rw [Set.inter_iUnion]
      exact measure_iUnion_le _
    have hstep : ∀ γ : KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ,
        ν (D ∩ γ • W) = ν (W ∩ γ⁻¹ • D) := by
      intro γ
      rw [← measure_smul ν γ⁻¹ (D ∩ γ • W), Set.smul_set_inter, inv_smul_smul]
      exact congrArg ν (Set.inter_comm _ _)
    calc ν (D ∩ ⋃ γ : KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ, γ • W)
        ≤ ∑' γ : KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ, ν (D ∩ γ • W) := hsub
      _ = ∑' γ : KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ, ν (W ∩ γ⁻¹ • D) :=
          tsum_congr hstep
      _ = ν W := htsum.symm
  have hmeasUnion : MeasurableSet
      (⋃ γ : KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ, γ • W) :=
    MeasurableSet.iUnion fun γ => hWopen.measurableSet.const_smul γ
  have hmain : R.quotientHaar K ≤ ν W := by
    calc R.quotientHaar K
        = Measure.map q (ν.restrict D) K := by
          rw [show R.quotientHaar = Measure.map q (ν.restrict D) from
            R.quotient_normalization.symm]
      _ ≤ Measure.map q (ν.restrict D) (q '' W) := measure_mono hKsub
      _ = ν.restrict D (q ⁻¹' (q '' W)) :=
          Measure.map_apply hqcont.measurable (hqopen W hWopen).measurableSet
      _ ≤ ν.restrict D
            (⋃ γ : KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ, γ • W) :=
          measure_mono hpre
      _ = ν ((⋃ γ : KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ, γ • W) ∩ D) :=
          Measure.restrict_apply hmeasUnion
      _ = ν (D ∩ ⋃ γ : KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ, γ • W) :=
          congrArg ν (Set.inter_comm _ _)
      _ ≤ ν W := hbound
  exact ne_of_lt (lt_of_le_of_lt hmain hWtop)

end DedekindZetaZeroFree.KPGlobalResidualKernel.RawStageL2.TruncatedEstimate.CompactCore.ArchimedeanGeometry

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Approximation.RationalFlagDensity
section






section

namespace DedekindZetaZeroFree
namespace KPRationalFlag
noncomputable section
open scoped NumberField Pointwise

def borel (R : Type*) [CommRing R] : Subgroup (Matrix.GeneralLinearGroup (Fin 2) R) where
  carrier := {g | g 1 0 = 0}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    change a 1 0 = 0 at ha
    change b 1 0 = 0 at hb
    change ((a : Matrix (Fin 2) (Fin 2) R) * (b : Matrix (Fin 2) (Fin 2) R)) 1 0 = 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb]
  inv_mem' := by
    intro a ha
    change a 1 0 = 0 at ha
    change ((a⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 0 = 0
    rw [Matrix.GeneralLinearGroup.coe_inv, Matrix.inv_def]
    simp [Matrix.adjugate_fin_two, ha]

end
end KPRationalFlag

end DedekindZetaZeroFree

end

section

namespace DedekindZetaZeroFree.KPRationalFlagCylinderApproximation
noncomputable section
open scoped NumberField

abbrev LocalScalarProduct (F : Type) [Field F] [NumberField F] :=
  NumberField.InfiniteAdeleRing F ×
    ((v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) →
      IsDedekindDomain.HeightOneSpectrum.adicCompletion F v)

def scalarDiagonal (F : Type) [Field F] [NumberField F] (x : F) :
    LocalScalarProduct F :=
  (algebraMap F (NumberField.InfiniteAdeleRing F) x,
    fun v => algebraMap F (IsDedekindDomain.HeightOneSpectrum.adicCompletion F v) x)

def affineRepresentative {K : Type*} [Field K] (x : K) : GL (Fin 2) K :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 0; x, 1]
    (by simp [Matrix.det_fin_two])

end
end DedekindZetaZeroFree.KPRationalFlagCylinderApproximation

end

section

namespace DedekindZetaZeroFree.KPRationalFlagCylinderApproximation
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped NumberField Topology
open IsDedekindDomain

private abbrev Place (F : Type) [Field F] [NumberField F] :=
  NumberField.InfinitePlace F ⊕ HeightOneSpectrum (𝓞 F)

private abbrev abv (F : Type) [Field F] [NumberField F] : Place F → AbsoluteValue F ℝ :=
  Sum.elim (fun v => v.1) (fun v => NumberField.HeightOneSpectrum.adicAbv F v)

private theorem abv_nontrivial (F : Type) [Field F] [NumberField F] (i : Place F) :
    (abv F i).IsNontrivial := by
  cases i with
  | inl v => exact v.isNontrivial
  | inr v =>
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
    refine ⟨algebraMap (𝓞 F) F x, ?_, ne_of_lt ?_⟩
    · exact (IsFractionRing.injective (𝓞 F) F).ne (by simpa using hx0)
    · exact (v.adicAbv_coe_lt_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v) x).mpr hx

private theorem abv_inequivalent (F : Type) [Field F] [NumberField F] :
    Pairwise (fun i j : Place F => ¬ (abv F i).IsEquiv (abv F j)) := by
  intro i j hij he
  cases i with
  | inl v =>
    cases j with
    | inl w => exact hij (congrArg Sum.inl (NumberField.InfinitePlace.eq_iff_isEquiv.mpr he))
    | inr w =>
      have h := he.le_one_iff (x := (2 : F))
      have hw : abv F (Sum.inr w) (2 : F) ≤ 1 := by
        simpa only [abv, Sum.elim_inr, NumberField.HeightOneSpectrum.adicAbv, map_ofNat] using w.adicAbv_coe_le_one (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w) (2 : 𝓞 F)
      have hv : abv F (Sum.inl v) (2 : F) = 2 := by
        simpa [abv, NumberField.InfinitePlace.coe_apply] using v.map_natCast 2
      have := h.mpr hw
      rw [hv] at this
      norm_num at this
  | inr v =>
    cases j with
    | inl w =>
      have h := he.one_lt_iff (x := (2 : F))
      have hv : abv F (Sum.inr v) (2 : F) ≤ 1 := by
        simpa only [abv, Sum.elim_inr, NumberField.HeightOneSpectrum.adicAbv, map_ofNat] using v.adicAbv_coe_le_one (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v) (2 : 𝓞 F)
      have hw : abv F (Sum.inl w) (2 : F) = 2 := by
        simpa [abv, NumberField.InfinitePlace.coe_apply] using w.map_natCast 2
      have hh : 1 < abv F (Sum.inl w) (2 : F) := by rw [hw]; norm_num
      exact (not_lt_of_ge hv) (h.mpr hh)
    | inr w =>
      apply hij
      apply congrArg Sum.inr
      apply HeightOneSpectrum.ext
      apply Ideal.ext
      intro x
      exact (v.adicAbv_coe_lt_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v) x).symm.trans
        (he.lt_one_iff.trans (w.adicAbv_coe_lt_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w) x))

private theorem denseRange_abv_pi (F : Type) [Field F] [NumberField F] :
    DenseRange (algebraMap F ((i : Place F) → WithAbs (abv F i))) := by
  classical
  apply dense_iff_inter_open.mpr
  intro U hU hne
  obtain ⟨z, hz⟩ := hne
  obtain ⟨I, V, hV, hsub⟩ := isOpen_pi_iff.mp hU z hz
  have hd := AbsoluteValue.denseRange_algebraMap_pi
    (fun i : I => abv_nontrivial F i)
    (fun i j hij => abv_inequivalent F (fun h => hij (Subtype.ext h)))
  obtain ⟨x, hx⟩ := hd.exists_mem_open
    (isOpen_set_pi Set.finite_univ (fun i _ => (hV i i.property).1))
    (show (Set.pi Set.univ (fun i : I => V i)).Nonempty from
      ⟨fun i => z i, fun i _ => (hV i i.property).2⟩)
  refine ⟨algebraMap F _ x, hsub ?_, ⟨x, rfl⟩⟩
  intro i hi
  exact hx ⟨i, hi⟩ (Set.mem_univ _)

private def localMap (F : Type) [Field F] [NumberField F] :
    ((i : Place F) → WithAbs (abv F i)) → LocalScalarProduct F :=
  fun x => (fun v => ((show WithAbs v.1 from x (Sum.inl v)) : v.Completion),
    fun v => NumberField.FinitePlace.embedding v (WithAbs.equiv (abv F (Sum.inr v)) (x (Sum.inr v))))

private theorem finiteMap_isometry (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) :
    Isometry ((NumberField.FinitePlace.embedding v).comp
      (WithAbs.equiv (abv F (Sum.inr v))).toRingHom) := by
  apply AddMonoidHomClass.isometry_of_norm
  intro x
  rw [RingHom.comp_apply, NumberField.FinitePlace.norm_embedding]
  rfl

private theorem localMap_continuous (F : Type) [Field F] [NumberField F] :
    Continuous (localMap F) := by
  apply Continuous.prodMk
  · exact continuous_pi (fun v => (NumberField.InfinitePlace.Completion.continuous_coe v).comp (continuous_apply (Sum.inl v)))
  · exact continuous_pi (fun v => (finiteMap_isometry F v).continuous.comp
      (continuous_apply (Sum.inr v)))

private theorem localMap_denseRange (F : Type) [Field F] [NumberField F] :
    DenseRange (localMap F) := by
  have hinf : DenseRange (fun x : (v : NumberField.InfinitePlace F) → WithAbs v.1 =>
      fun v => (x v : v.Completion)) := DenseRange.piMap (fun v => NumberField.InfinitePlace.Completion.denseRange_coe v)
  have hfin : DenseRange (fun x : (v : HeightOneSpectrum (𝓞 F)) →
      WithAbs (abv F (Sum.inr v)) => fun v =>
        NumberField.FinitePlace.embedding v (WithAbs.equiv (abv F (Sum.inr v)) (x v))) := by
    apply DenseRange.piMap (f := fun v (x : WithAbs (abv F (Sum.inr v))) =>
      NumberField.FinitePlace.embedding v (WithAbs.equiv (abv F (Sum.inr v)) x))
    intro v
    have hr : Set.range (fun x : WithAbs (abv F (Sum.inr v)) =>
        NumberField.FinitePlace.embedding v (WithAbs.equiv (abv F (Sum.inr v)) x)) =
        Set.range (algebraMap F (v.adicCompletion F)) := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨WithAbs.equiv (abv F (Sum.inr v)) x, rfl⟩
      · rintro ⟨x, rfl⟩
        exact ⟨(WithAbs.equiv (abv F (Sum.inr v))).symm x, rfl⟩
    change Dense _
    rw [hr]
    exact v.denseRange_algebraMap F
  exact (hinf.prodMap hfin).comp
    (Homeomorph.sumPiEquivProdPi (NumberField.InfinitePlace F)
      (HeightOneSpectrum (𝓞 F)) (fun i => WithAbs (abv F i))).surjective.denseRange
    (Continuous.prodMap (continuous_pi (fun v => (NumberField.InfinitePlace.Completion.continuous_coe v).comp (continuous_apply v)))
      (continuous_pi (fun v => (finiteMap_isometry F v).continuous.comp (continuous_apply v))))

theorem scalarDiagonal_denseRange (F : Type) [Field F] [NumberField F] :
    DenseRange (scalarDiagonal F) := by
  have hd := (localMap_denseRange F).comp (denseRange_abv_pi F) (localMap_continuous F)
  convert hd using 1
  funext x
  apply Prod.ext <;> funext v
  · exact NumberField.InfiniteAdeleRing.algebraMap_apply F x v
  · rfl

end
end DedekindZetaZeroFree.KPRationalFlagCylinderApproximation

end

section

namespace DedekindZetaZeroFree.KPRationalFlagCylinderApproximation
noncomputable section
open scoped NumberField

namespace PrimitiveColumn

private lemma affine_val {K : Type*} [Field K] (x : K) :
    (affineRepresentative x).val = !![1, 0; x, 1] := rfl

private lemma affine_mul_neg {K : Type*} [Field K] (x : K) :
    affineRepresentative x * affineRepresentative (-x) = 1 := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [affine_val, Matrix.mul_apply, Fin.sum_univ_two]

private lemma affine_inv {K : Type*} [Field K] (x : K) :
    (affineRepresentative x)⁻¹ = affineRepresentative (-x) := by
  apply inv_eq_of_mul_eq_one_left
  simpa using affine_mul_neg (-x)

theorem affine_integral_completion {K : Type*} [Field K]
    (A : ValuationSubring K) (x : K) :
    ∃ k b : GL (Fin 2) K,
      (∀ i j, k i j ∈ A) ∧ (∀ i j, k⁻¹ i j ∈ A) ∧
      b 1 0 = 0 ∧ affineRepresentative x * b = k := by
  by_cases hx : x ∈ A
  · refine ⟨affineRepresentative x, 1, ?_, ?_, ?_, by simp⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [affine_val, hx]
    · intro i j
      rw [affine_inv]
      fin_cases i <;> fin_cases j <;> simp [affine_val, hx]
    · simp
  · have hx0 : x ≠ 0 := by
      intro h
      exact hx (h ▸ A.zero_mem)
    have hxi : x⁻¹ ∈ A := (A.mem_or_inv_mem x).resolve_left hx
    let k : GL (Fin 2) K := Matrix.GeneralLinearGroup.mkOfDetNeZero
      !![x⁻¹, -1; 1, 0] (by simp [Matrix.det_fin_two])
    let l : GL (Fin 2) K := Matrix.GeneralLinearGroup.mkOfDetNeZero
      !![0, 1; -1, x⁻¹] (by simp [Matrix.det_fin_two])
    have hkl : k * l = 1 := by
      apply Units.ext
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [k, l, Matrix.GeneralLinearGroup.mkOfDetNeZero,
          Matrix.mul_apply, Fin.sum_univ_two]
    have hkinv : k⁻¹ = l := inv_eq_of_mul_eq_one_right hkl
    refine ⟨k, affineRepresentative (-x) * k, ?_, ?_, ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;>
        simp [k, Matrix.GeneralLinearGroup.mkOfDetNeZero, hxi]
    · intro i j
      rw [hkinv]
      fin_cases i <;> fin_cases j <;>
        simp [l, Matrix.GeneralLinearGroup.mkOfDetNeZero, hxi]
    · simp [affine_val, k, Matrix.GeneralLinearGroup.mkOfDetNeZero,
        Matrix.mul_apply, Fin.sum_univ_two, hx0]
    · rw [← mul_assoc, affine_mul_neg, one_mul]

theorem factor_affine {K : Type*} [Field K] (g : GL (Fin 2) K)
    (h : g 0 0 ≠ 0) :
    ∃ x : K, ∃ b : GL (Fin 2) K, b 1 0 = 0 ∧ affineRepresentative x * b = g := by
  let x := g 1 0 / g 0 0
  refine ⟨x, affineRepresentative (-x) * g, ?_, ?_⟩
  · simp [affine_val, Matrix.mul_apply, Fin.sum_univ_two, x, h]
  · rw [← mul_assoc, affine_mul_neg, one_mul]

theorem local_affine_chart_hits_open {K : Type*} [Field K]
    [TopologicalSpace K] [IsTopologicalRing K] [PerfectSpace K]
    (U : Set (GL (Fin 2) K)) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ x : K, ∃ b : GL (Fin 2) K, b 1 0 = 0 ∧ affineRepresentative x * b ∈ U := by
  obtain ⟨g, hg⟩ := hne
  by_cases ha : g 0 0 ≠ 0
  · obtain ⟨x, b, hb, he⟩ := factor_affine g ha
    exact ⟨x, b, hb, he ▸ hg⟩
  · have ha' : g 0 0 = 0 := not_ne_iff.mp ha
    have hc : g 1 0 ≠ 0 := by
      intro hc
      have hd := (Matrix.GeneralLinearGroup.det g).ne_zero
      apply hd
      change Matrix.det g.val = 0
      simp [Matrix.det_fin_two, ha', hc]
    let f : K → GL (Fin 2) K := fun t => Matrix.GeneralLinearGroup.upperRightHom t * g
    have hf : Continuous f := by
      exact Matrix.GeneralLinearGroup.continuous_upperRightHom.mul continuous_const
    have hV : IsOpen (f ⁻¹' U) := hU.preimage hf
    have hnV : (f ⁻¹' U).Nonempty := ⟨0, by
      change Matrix.GeneralLinearGroup.upperRightHom 0 * g ∈ U
      rw [Matrix.GeneralLinearGroup.upperRightHom.map_zero_eq_one, one_mul]
      exact hg⟩
    obtain ⟨t, ht, ht0⟩ := (dense_compl_singleton (0 : K)).inter_open_nonempty _ hV hnV
    have ht0' : t ≠ 0 := by simpa using ht0
    have hft : f t 0 0 ≠ 0 := by
      simpa [f, Matrix.mul_apply, Fin.sum_univ_two, ha'] using mul_ne_zero ht0' hc
    obtain ⟨x, b, hb, he⟩ := factor_affine (f t) hft
    exact ⟨x, b, hb, he ▸ ht⟩

end PrimitiveColumn

open IsDedekindDomain NumberField Matrix Topology Filter
open scoped RestrictedProduct

namespace CylinderAssembly
variable (F : Type) [Field F] [NumberField F]
abbrev V := HeightOneSpectrum (𝓞 F)
abbrev KF (v : V F) := HeightOneSpectrum.adicCompletion F v
abbrev LF := ((v : InfinitePlace F) → GL (Fin 2) v.Completion) × ((v : V F) → GL (Fin 2) (KF F v))
def Good (S : Finset (V F)) (g : LF F) : Prop :=
  ∀ v, v ∉ S → (∀ i j, g.2 v i j ∈ v.adicCompletionIntegers F) ∧
    (∀ i j, (g.2 v)⁻¹ i j ∈ v.adicCompletionIntegers F)
abbrev Domain (S : Finset (V F)) := {g : LF F // Good F S g}
variable {F}
lemma ev {S : Finset (V F)} (g : Domain F S) (i j : Fin 2) :
    ∀ᶠ v in cofinite, g.val.2 v i j ∈ v.adicCompletionIntegers F := by
  filter_upwards [(Finset.finite_toSet S).compl_mem_cofinite] with v hv
  exact (g.property v hv).1 i j
lemma evi {S : Finset (V F)} (g : Domain F S) (i j : Fin 2) :
    ∀ᶠ v in cofinite, (g.val.2 v)⁻¹ i j ∈ v.adicCompletionIntegers F := by
  filter_upwards [(Finset.finite_toSet S).compl_mem_cofinite] with v hv
  exact (g.property v hv).2 i j
def val {S : Finset (V F)} (g : Domain F S) : Matrix (Fin 2) (Fin 2) (AdeleRing (𝓞 F) F) :=
  fun i j => (fun v => g.val.1 v i j, ⟨fun v => g.val.2 v i j, ev g i j⟩)
def inv {S : Finset (V F)} (g : Domain F S) : Matrix (Fin 2) (Fin 2) (AdeleRing (𝓞 F) F) :=
  fun i j => (fun v => (g.val.1 v)⁻¹ i j, ⟨fun v => (g.val.2 v)⁻¹ i j, evi g i j⟩)
set_option backward.isDefEq.respectTransparency false in
def assemble {S : Finset (V F)} (g : Domain F S) : GL (Fin 2) (AdeleRing (𝓞 F) F) where
  val := val g
  inv := inv g
  val_inv := by
    ext i j
    apply Prod.ext
    · funext v
      have hh := congrFun (congrFun (g.val.1 v).val_inv i) j
      fin_cases i <;> fin_cases j <;>
        simpa [AdeleRing, InfiniteAdeleRing, FiniteAdeleRing, val, inv, Matrix.mul_apply, Fin.sum_univ_two, Prod.fst_add, Prod.fst_mul, Prod.snd_add, Prod.snd_mul, Pi.add_apply, Pi.mul_apply, Matrix.one_apply] using hh
    · apply FiniteAdeleRing.ext F
      intro v
      have hh := congrFun (congrFun (g.val.2 v).val_inv i) j
      fin_cases i <;> fin_cases j <;>
        simpa [AdeleRing, InfiniteAdeleRing, FiniteAdeleRing, val, inv, Matrix.mul_apply, Fin.sum_univ_two, Prod.fst_add, Prod.fst_mul, Prod.snd_add, Prod.snd_mul, Pi.add_apply, Pi.mul_apply, Matrix.one_apply] using hh
  inv_val := by
    ext i j
    apply Prod.ext
    · funext v
      have hh := congrFun (congrFun (g.val.1 v).inv_val i) j
      fin_cases i <;> fin_cases j <;>
        simpa [AdeleRing, InfiniteAdeleRing, FiniteAdeleRing, val, inv, Matrix.mul_apply, Fin.sum_univ_two, Prod.fst_add, Prod.fst_mul, Prod.snd_add, Prod.snd_mul, Pi.add_apply, Pi.mul_apply, Matrix.one_apply] using hh
    · apply FiniteAdeleRing.ext F
      intro v
      have hh := congrFun (congrFun (g.val.2 v).inv_val i) j
      fin_cases i <;> fin_cases j <;>
        simpa [AdeleRing, InfiniteAdeleRing, FiniteAdeleRing, val, inv, Matrix.mul_apply, Fin.sum_univ_two, Prod.fst_add, Prod.fst_mul, Prod.snd_add, Prod.snd_mul, Pi.add_apply, Pi.mul_apply, Matrix.one_apply] using hh

set_option backward.isDefEq.respectTransparency false in
lemma continuous_assemble {S : Finset (V F)} : Continuous (assemble (F := F) (S := S)) := by
  rw [Units.continuous_iff]
  constructor
  · apply continuous_matrix
    intro i j
    apply Continuous.prodMk
    · exact continuous_pi fun v => by fun_prop
    · let f : Domain F S → Πʳ v : V F, [KF F v, v.adicCompletionIntegers F]_[𝓟 (↑S)ᶜ] :=
        fun g => ⟨fun v => g.val.2 v i j, fun v hv => (g.property v hv).1 i j⟩
      have hf : Continuous f := RestrictedProduct.continuous_rng_of_principal.mpr <|
        continuous_pi fun v => by change Continuous (fun a : Domain F S => a.val.2 v i j); fun_prop
      exact (RestrictedProduct.continuous_inclusion
        ((Finset.finite_toSet S).compl_mem_cofinite |> le_principal_iff.mpr)).comp hf
  · apply continuous_matrix
    intro i j
    apply Continuous.prodMk
    · exact continuous_pi fun v => by fun_prop
    · let f : Domain F S → Πʳ v : V F, [KF F v, v.adicCompletionIntegers F]_[𝓟 (↑S)ᶜ] :=
        fun g => ⟨fun v => (g.val.2 v)⁻¹ i j, fun v hv => (g.property v hv).2 i j⟩
      have hf : Continuous f := RestrictedProduct.continuous_rng_of_principal.mpr <|
        continuous_pi fun v => by change Continuous (fun a : Domain F S => (a.val.2 v)⁻¹ i j); fun_prop
      exact (RestrictedProduct.continuous_inclusion
        ((Finset.finite_toSet S).compl_mem_cofinite |> le_principal_iff.mpr)).comp hf

def arch (v : InfinitePlace F) : AdeleRing (𝓞 F) F →+* v.Completion :=
  (Pi.evalRingHom _ v).comp (RingHom.fst _ _)
def fin (v : V F) : AdeleRing (𝓞 F) F →+* KF F v :=
  (RestrictedProduct.evalRingHom _ v).comp (RingHom.snd _ _)
def localize (g : GL (Fin 2) (AdeleRing (𝓞 F) F)) : LF F :=
  (fun v => GeneralLinearGroup.map (arch v) g, fun v => GeneralLinearGroup.map (fin v) g)
set_option backward.isDefEq.respectTransparency false in
lemma localize_good (g : GL (Fin 2) (AdeleRing (𝓞 F) F)) :
    ∃ S : Finset (V F), Good F S (localize g) := by
  have h : ∀ᶠ v in cofinite, ∀ i j, (g i j).2 v ∈ v.adicCompletionIntegers F ∧
      (g⁻¹ i j).2 v ∈ v.adicCompletionIntegers F := by
    apply (Filter.eventually_all).mpr
    intro i
    apply (Filter.eventually_all).mpr
    intro j
    exact (g i j).2.property.and (g⁻¹ i j).2.property
  classical
  let S := Filter.eventually_cofinite.mp h
  refine ⟨S.toFinset, ?_⟩
  intro v hv
  have hh := (not_not.mp (show ¬ ¬ (∀ i j, (g i j).2 v ∈ v.adicCompletionIntegers F ∧
    (g⁻¹ i j).2 v ∈ v.adicCompletionIntegers F) from by simpa using hv))
  constructor <;> intro i j
  · exact (hh i j).1
  · exact (hh i j).2
set_option backward.isDefEq.respectTransparency false in
lemma assemble_localize (g : GL (Fin 2) (AdeleRing (𝓞 F) F))
    (S : Finset (V F)) (h : Good F S (localize g)) : assemble ⟨localize g, h⟩ = g := by
  apply Units.ext
  ext i j
  apply Prod.ext
  · rfl
  · rfl

set_option backward.isDefEq.respectTransparency false in
lemma integral_open (v : V F) : IsOpen {g : GL (Fin 2) (KF F v) |
    (∀ i j, g i j ∈ v.adicCompletionIntegers F) ∧
    (∀ i j, g⁻¹ i j ∈ v.adicCompletionIntegers F)} := by
  simp only [Set.setOf_and, Set.setOf_forall]
  apply IsOpen.inter
  · apply isOpen_iInter_of_finite
    intro i
    apply isOpen_iInter_of_finite
    intro j
    exact (Valued.isOpen_valuationSubring _).preimage (by fun_prop)
  · apply isOpen_iInter_of_finite
    intro i
    apply isOpen_iInter_of_finite
    intro j
    exact (Valued.isOpen_valuationSubring _).preimage (by fun_prop)
set_option backward.isDefEq.respectTransparency false in
lemma continuous_affine {K : Type*} [Field K] [TopologicalSpace K] [IsTopologicalRing K] :
    Continuous (affineRepresentative (K := K)) := by
  rw [Units.continuous_iff]
  constructor <;> apply continuous_matrix <;> intro i j <;>
    fin_cases i <;> fin_cases j <;>
    simp [affineRepresentative, GeneralLinearGroup.mkOfDetNeZero, Matrix.inv_def, Matrix.adjugate_fin_two] <;> fun_prop

set_option backward.isDefEq.respectTransparency false in
lemma assemble_arch {S : Finset (V F)} (r : Domain F S) (v : InfinitePlace F) :
    GeneralLinearGroup.map (arch v) (assemble r) = r.val.1 v := by
  apply Units.ext
  rfl
set_option backward.isDefEq.respectTransparency false in
lemma assemble_fin {S : Finset (V F)} (r : Domain F S) (v : V F) :
    GeneralLinearGroup.map (fin v) (assemble r) = r.val.2 v := by
  apply Units.ext
  rfl
end CylinderAssembly

open CylinderAssembly

set_option backward.isDefEq.respectTransparency false in

theorem affine_flag_cylinder
    (F : Type) [Field F] [NumberField F]
    (U : Set (GL (Fin 2) (NumberField.AdeleRing (𝓞 F) F)))
    (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ W : Set (LocalScalarProduct F), IsOpen W ∧ W.Nonempty ∧
      ∀ x : F, scalarDiagonal F x ∈ W →
        ∃ b : GL (Fin 2) (NumberField.AdeleRing (𝓞 F) F),
          b 1 0 = 0 ∧
            Matrix.GeneralLinearGroup.map
                (algebraMap F (NumberField.AdeleRing (𝓞 F) F))
                (affineRepresentative x) * b ∈ U := by
  classical
  obtain ⟨g, hg⟩ := hne
  obtain ⟨S, hS⟩ := localize_good g
  let p : Domain F S := ⟨localize g, hS⟩
  obtain ⟨T, hT, hTe⟩ := (IsInducing.subtypeVal (t := {g : LF F | Good F S g})).isOpen_iff.mp
    (hU.preimage (continuous_assemble (F := F) (S := S)))
  have hpT : p.val ∈ T := by
    change p ∈ (Subtype.val ⁻¹' T : Set (Domain F S))
    exact (Set.ext_iff.mp hTe p).mpr (by change assemble p ∈ U; simpa [p, assemble_localize] using hg)
  obtain ⟨A, B, hA, hB, hpA, hpB, hAB⟩ := isOpen_prod_iff.mp hT _ _ hpT
  obtain ⟨I, a, ha, hIa⟩ := isOpen_pi_iff.mp hA _ hpA
  obtain ⟨J, c, hc, hJc⟩ := isOpen_pi_iff.mp hB _ hpB
  let ao : (v : InfinitePlace F) → Set (GL (Fin 2) v.Completion) :=
    fun v => if v ∈ I then a v else Set.univ
  have hao : ∀ v, IsOpen (ao v) ∧ (localize g).1 v ∈ ao v := by
    intro v
    by_cases hv : v ∈ I
    · simpa [ao, localize, p, hv] using ha v hv
    · simp [ao, hv]
  let co : (v : V F) → Set (GL (Fin 2) (KF F v)) := fun v =>
    (if v ∈ J then c v else Set.univ) ∩
      (if v ∈ S then Set.univ else {k | (∀ i j, k i j ∈ v.adicCompletionIntegers F) ∧
        (∀ i j, k⁻¹ i j ∈ v.adicCompletionIntegers F)})
  have hco : ∀ v, IsOpen (co v) ∧ (localize g).2 v ∈ co v := by
    intro v
    have h1 : IsOpen (if v ∈ J then c v else Set.univ) ∧
        (localize g).2 v ∈ (if v ∈ J then c v else Set.univ) := by
      by_cases hv : v ∈ J
      · simpa [localize, p, hv] using hc v hv
      · simp [hv]
    have h2 : IsOpen (if v ∈ S then (Set.univ : Set (GL (Fin 2) (KF F v))) else
        {k | (∀ i j, k i j ∈ v.adicCompletionIntegers F) ∧
          (∀ i j, k⁻¹ i j ∈ v.adicCompletionIntegers F)}) ∧
        (localize g).2 v ∈ (if v ∈ S then Set.univ else
        {k | (∀ i j, k i j ∈ v.adicCompletionIntegers F) ∧
          (∀ i j, k⁻¹ i j ∈ v.adicCompletionIntegers F)}) := by
      by_cases hv : v ∈ S
      · simp [hv]
      · exact ⟨by simpa [hv] using integral_open v, by simpa [hv] using hS v hv⟩
    exact ⟨h1.1.inter h2.1, h1.2, h2.2⟩
  letI (v : InfinitePlace F) : ConnectedSpace v.Completion := by
    rcases v.isReal_or_isComplex with hv | hv
    · exact (InfinitePlace.Completion.isometryEquivRealOfIsReal hv).toHomeomorph.connectedSpace_iff.mpr inferInstance
    · exact (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hv).toHomeomorph.connectedSpace_iff.mpr inferInstance
  letI (v : V F) : NontriviallyNormedField (KF F v) := Valued.toNontriviallyNormedField _ (WithZero (Multiplicative ℤ))
  choose z d hd he using fun v => PrimitiveColumn.local_affine_chart_hits_open
    (ao v) (hao v).1 ⟨_, (hao v).2⟩
  choose w e he0 hec using fun v => PrimitiveColumn.local_affine_chart_hits_open
    (co v) (hco v).1 ⟨_, (hco v).2⟩
  let Q := S ∪ J
  let W : Set (LocalScalarProduct F) := {y |
    (∀ v, affineRepresentative (y.1 v) * d v ∈ ao v) ∧
    (∀ v ∈ Q, affineRepresentative (y.2 v) * e v ∈ co v)}
  have hW : IsOpen W := by
    simp only [W, Set.setOf_and, Set.setOf_forall]
    apply IsOpen.inter
    · apply isOpen_iInter_of_finite
      intro v
      exact (hao v).1.preimage ((continuous_affine.comp (by fun_prop)).mul continuous_const)
    · apply isOpen_biInter_finset
      intro v hv
      exact (hco v).1.preimage ((continuous_affine.comp (by fun_prop)).mul continuous_const)
  refine ⟨W, hW, ⟨(z, w), ?_⟩, ?_⟩
  · exact ⟨he, fun v hv => hec v⟩
  intro x hx
  change (∀ v, affineRepresentative ((scalarDiagonal F x).1 v) * d v ∈ ao v) ∧
    (∀ v ∈ Q, affineRepresentative ((scalarDiagonal F x).2 v) * e v ∈ co v) at hx
  choose k b hk hki hb hkb using fun v => PrimitiveColumn.affine_integral_completion
    (v.adicCompletionIntegers F) (algebraMap F (KF F v) x)
  let q : LF F :=
    (fun v => affineRepresentative ((scalarDiagonal F x).1 v) * d v,
     fun v => if v ∈ Q then affineRepresentative ((scalarDiagonal F x).2 v) * e v else k v)
  have hq : Good F S q := by
    intro v hv
    by_cases hvQ : v ∈ Q
    · have hh := (hx.2 v hvQ).2
      change (∀ i j, _ ∈ _) ∧ (∀ i j, _ ∈ _)
      simpa only [q, if_pos hvQ, if_neg hv, Set.mem_setOf_eq] using hh
    · simpa [q, hvQ] using And.intro (hk v) (hki v)
  let r : Domain F S := ⟨q, hq⟩
  have hqT : q ∈ T := by
    apply hAB
    constructor
    · apply hIa
      intro v hv
      have hh := hx.1 v
      simpa only [q, ao, if_pos (show v ∈ I from hv)] using hh
    · apply hJc
      intro v hv
      have hvQ : v ∈ Q := Finset.mem_union_right S hv
      have hh := (hx.2 v hvQ).1
      simpa only [q, if_pos hvQ, if_pos (show v ∈ J from hv)] using hh
  have hrU : assemble r ∈ U := by
    change r ∈ assemble ⁻¹' U
    rw [← hTe]
    exact hqT
  let ax := GeneralLinearGroup.map (algebraMap F (AdeleRing (𝓞 F) F)) (affineRepresentative x)
  refine ⟨ax⁻¹ * assemble r, ?_, by simpa [ax, ← mul_assoc] using hrU⟩
  apply Prod.ext
  · funext v
    have hh : GeneralLinearGroup.map (arch v) (ax⁻¹ * assemble r) = d v := by
      rw [map_mul, map_inv, assemble_arch]
      have hax : GeneralLinearGroup.map (arch v) ax =
          affineRepresentative ((scalarDiagonal F x).1 v) := by
        apply Units.ext
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [ax, arch, scalarDiagonal, affineRepresentative,
            GeneralLinearGroup.mkOfDetNeZero, GeneralLinearGroup.map_apply]
        exact InfiniteAdeleRing.algebraMap_apply F x v
      rw [hax]
      change (affineRepresentative _)⁻¹ * (affineRepresentative _ * d v) = d v
      simp
    have hentry := congrArg (fun k : GL (Fin 2) v.Completion => k 1 0) hh
    exact hentry.trans (hd v)
  · apply FiniteAdeleRing.ext F
    intro v
    have hax : GeneralLinearGroup.map (fin v) ax =
        affineRepresentative ((scalarDiagonal F x).2 v) := by
      apply Units.ext
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [ax, fin, scalarDiagonal, affineRepresentative,
          GeneralLinearGroup.mkOfDetNeZero, GeneralLinearGroup.map_apply] <;> rfl
    by_cases hv : v ∈ Q
    · have hh : GeneralLinearGroup.map (fin v) (ax⁻¹ * assemble r) = e v := by
        rw [map_mul, map_inv, assemble_fin, hax]
        change (affineRepresentative _)⁻¹ * (if v ∈ Q then _ else _) = e v
        rw [if_pos hv]
        simp
      have hentry := congrArg (fun k : GL (Fin 2) (KF F v) => k 1 0) hh
      exact hentry.trans (he0 v)
    · have hh : GeneralLinearGroup.map (fin v) (ax⁻¹ * assemble r) = b v := by
        rw [map_mul, map_inv, assemble_fin, hax]
        change (affineRepresentative _)⁻¹ * (if v ∈ Q then _ else _) = b v
        rw [if_neg hv, ← hkb v]
        simp [scalarDiagonal]
      have hentry := congrArg (fun k : GL (Fin 2) (KF F v) => k 1 0) hh
      exact hentry.trans (hb v)

end
end DedekindZetaZeroFree.KPRationalFlagCylinderApproximation

end

section

namespace DedekindZetaZeroFree
namespace KPRationalFlag
noncomputable section
open scoped NumberField Pointwise

abbrev AdelicGL (F : Type) [Field F] [NumberField F] :=
  Matrix.GeneralLinearGroup (Fin 2) (NumberField.AdeleRing (𝓞 F) F)

noncomputable def rationalMap (F : Type) [Field F] [NumberField F] :
    Matrix.GeneralLinearGroup (Fin 2) F →* AdelicGL F :=
  Matrix.GeneralLinearGroup.map (algebraMap F (NumberField.AdeleRing (𝓞 F) F))

def mirabolic (R : Type*) [CommRing R] : Subgroup (Matrix.GeneralLinearGroup (Fin 2) R) where
  carrier := {g | g 1 0 = 0 ∧ g 1 1 = 1}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    change (((a : Matrix (Fin 2) (Fin 2) R) * (b : Matrix (Fin 2) (Fin 2) R)) 1 0 = 0 ∧
      ((a : Matrix (Fin 2) (Fin 2) R) * (b : Matrix (Fin 2) (Fin 2) R)) 1 1 = 1)
    simp [Matrix.mul_apply, Fin.sum_univ_two, ha.1, ha.2, hb.1, hb.2]
  inv_mem' := by
    intro a ha
    have h₁ : a⁻¹ 1 0 = 0 := (borel R).inv_mem ha.1
    refine ⟨h₁, ?_⟩
    have hh := congrArg (fun m : Matrix (Fin 2) (Fin 2) R => m 1 1) a.inv_val
    simp only [Matrix.GeneralLinearGroup.coe_inv] at h₁ ⊢
    simpa [Matrix.mul_apply, Fin.sum_univ_two, h₁, ha.2] using hh

abbrev scalars (F : Type) [Field F] [NumberField F] :
    (NumberField.AdeleRing (𝓞 F) F)ˣ →* AdelicGL F :=
  Matrix.GeneralLinearGroup.scalar (Fin 2)

def fullBorelPreimage (F : Type) [Field F] [NumberField F]
    {G : Type*} [Group G] (π : G →* AdelicGL F) : Subgroup G :=
  (borel (NumberField.AdeleRing (𝓞 F) F)).comap π

end
end KPRationalFlag
open KPRationalFlag
open scoped NumberField Pointwise

private theorem borel_eq_mirabolic_mul_scalar (R : Type*) [CommRing R] :
    (KPRationalFlag.borel R : Set (GL (Fin 2) R)) =
      (KPRationalFlag.mirabolic R : Set (GL (Fin 2) R)) *
        Set.range (Matrix.GeneralLinearGroup.scalar (Fin 2) : Rˣ →* GL (Fin 2) R) := by
  ext g
  constructor
  · intro hg
    change g 1 0 = 0 at hg
    have hdet : (g : Matrix (Fin 2) (Fin 2) R).det = g 0 0 * g 1 1 := by
      rw [Matrix.det_fin_two]; simp [hg]
    have hunit : IsUnit (g 1 1) := by
      have h1 : IsUnit ((g : Matrix (Fin 2) (Fin 2) R).det) :=
        (Matrix.GeneralLinearGroup.det g).isUnit
      rw [hdet] at h1
      exact isUnit_of_mul_isUnit_right h1
    obtain ⟨u, hu⟩ : ∃ u : Rˣ, (↑u : R) = g 1 1 := hunit
    refine Set.mem_mul.mpr
      ⟨g * Matrix.GeneralLinearGroup.scalar (Fin 2) u⁻¹,
      ⟨?_, ?_⟩, Matrix.GeneralLinearGroup.scalar (Fin 2) u, ⟨_, rfl⟩, ?_⟩
    · show (((↑g : Matrix (Fin 2) (Fin 2) R) *
        (↑(Matrix.GeneralLinearGroup.scalar (Fin 2) u⁻¹) :
          Matrix (Fin 2) (Fin 2) R))) 1 0 = 0
      rw [Matrix.GeneralLinearGroup.coe_scalar]
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply, hg]
    · show (((↑g : Matrix (Fin 2) (Fin 2) R) *
        (↑(Matrix.GeneralLinearGroup.scalar (Fin 2) u⁻¹) :
          Matrix (Fin 2) (Fin 2) R))) 1 1 = 1
      rw [Matrix.GeneralLinearGroup.coe_scalar]
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply, hg, ← hu,
        Units.val_inv u]
    · show (g * Matrix.GeneralLinearGroup.scalar (Fin 2) u⁻¹) *
        Matrix.GeneralLinearGroup.scalar (Fin 2) u = g
      rw [map_inv (Matrix.GeneralLinearGroup.scalar (Fin 2)) u, mul_assoc,
        inv_mul_cancel, mul_one]
  · intro hg
    obtain ⟨p, hp, z, ⟨u, rfl⟩, rfl⟩ := Set.mem_mul.mp hg
    have hp10 : (p : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 := hp.1
    have hp11 : (p : Matrix (Fin 2) (Fin 2) R) 1 1 = 1 := hp.2
    show (((↑p : Matrix (Fin 2) (Fin 2) R) *
      (↑(Matrix.GeneralLinearGroup.scalar (Fin 2) u) : Matrix (Fin 2) (Fin 2) R))) 1 0 = 0
    rw [Matrix.GeneralLinearGroup.coe_scalar]
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply, hp10, hp11]

theorem kp_adelic_borel_eq_mirabolic_scalars
    (F : Type) [Field F] [NumberField F] :
    (borel (NumberField.AdeleRing (𝓞 F) F) : Set (AdelicGL F)) =
      (mirabolic (NumberField.AdeleRing (𝓞 F) F) : Set (AdelicGL F)) *
        Set.range (scalars F) := by
  exact borel_eq_mirabolic_mul_scalar (NumberField.AdeleRing (𝓞 F) F)

private lemma dense_preimage_of_dense_image {G H : Type*} [TopologicalSpace G]
    [TopologicalSpace H] {π : G → H} (hπopen : IsOpenMap π) {T : Set H} (hT : Dense T) :
    Dense (π ⁻¹' T) := by
  rw [dense_iff_inter_open] at hT ⊢
  intro U hU hUne
  obtain ⟨z, hzU, hzT⟩ := hT (π '' U) (hπopen U hU) (hUne.image π)
  obtain ⟨y, hyU, hyz⟩ := hzU
  refine ⟨y, hyU, ?_⟩
  show π y ∈ T
  rwa [hyz]

theorem kp_rational_adelic_flag_density
    (F : Type) [Field F] [NumberField F] :
    Dense (Set.range (rationalMap F) *
      (borel (NumberField.AdeleRing (𝓞 F) F) : Set (AdelicGL F))) ∧
    Set.range (rationalMap F) *
        (borel (NumberField.AdeleRing (𝓞 F) F) : Set (AdelicGL F)) =
      Set.range (rationalMap F) *
        (mirabolic (NumberField.AdeleRing (𝓞 F) F) : Set (AdelicGL F)) *
        Set.range (scalars F) := by
  constructor
  · rw [dense_iff_inter_open]
    intro U hU hUne
    obtain ⟨W, hW, hWne, hflags⟩ :=
      KPRationalFlagCylinderApproximation.affine_flag_cylinder F U hU hUne
    have hdiag := KPRationalFlagCylinderApproximation.scalarDiagonal_denseRange F
    rw [DenseRange, dense_iff_inter_open] at hdiag
    obtain ⟨w, hwW, x, hxw⟩ := hdiag W hW hWne
    have hxW : KPRationalFlagCylinderApproximation.scalarDiagonal F x ∈ W := by
      rwa [hxw]
    obtain ⟨b, hb, hmem⟩ := hflags x hxW
    refine ⟨rationalMap F (KPRationalFlagCylinderApproximation.affineRepresentative x) * b, hmem, ?_⟩
    exact Set.mul_mem_mul
      ⟨KPRationalFlagCylinderApproximation.affineRepresentative x, rfl⟩ hb
  · rw [kp_adelic_borel_eq_mirabolic_scalars F, mul_assoc]

theorem kp_rational_adelic_cover_flag_density
    (F : Type) [Field F] [NumberField F]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (π : G →* AdelicGL F) (hπcont : Continuous π) (hπopen : IsOpenMap π)
    (hπsurj : Function.Surjective π)
    (sF : Matrix.GeneralLinearGroup (Fin 2) F →* G)
    (hsF : π.comp sF = rationalMap F) :
    Dense (Set.range sF * (fullBorelPreimage F π : Set G)) := by
  have hS : (Set.range sF * (fullBorelPreimage F π : Set G)) =
      π ⁻¹' (Set.range (rationalMap F) *
        (KPRationalFlag.borel (NumberField.AdeleRing (𝓞 F) F) : Set (AdelicGL F))) := by
    ext x
    constructor
    · rintro ⟨a, ⟨γ, rfl⟩, c, hc, rfl⟩
      show π (sF γ * c) ∈ Set.range (rationalMap F) *
        (KPRationalFlag.borel (NumberField.AdeleRing (𝓞 F) F) : Set (AdelicGL F))
      rw [map_mul]
      have h1 : π (sF γ) = rationalMap F γ := DFunLike.congr_fun hsF γ
      rw [h1]
      exact Set.mul_mem_mul ⟨γ, rfl⟩ hc
    · intro hx
      obtain ⟨y, ⟨γ, rfl⟩, b, hb, hxb⟩ := Set.mem_mul.mp hx
      refine Set.mem_mul.mpr ⟨sF γ, ⟨γ, rfl⟩, (sF γ)⁻¹ * x, ?_, by group⟩
      show π ((sF γ)⁻¹ * x) ∈ KPRationalFlag.borel (NumberField.AdeleRing (𝓞 F) F)
      rw [map_mul, map_inv]
      have h1 : π (sF γ) = rationalMap F γ := DFunLike.congr_fun hsF γ
      rw [h1, ← hxb, inv_mul_cancel_left]
      exact hb
  rw [hS]
  exact dense_preimage_of_dense_image hπopen (kp_rational_adelic_flag_density F).1

theorem kp_rational_adelic_cover_borel_vanishing
    (F : Type) [Field F] [NumberField F]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (π : G →* AdelicGL F) (hπcont : Continuous π) (hπopen : IsOpenMap π)
    (hπsurj : Function.Surjective π)
    (sF : Matrix.GeneralLinearGroup (Fin 2) F →* G)
    (hsF : π.comp sF = rationalMap F)
    (f : G → ℂ) (hf : Continuous f)
    (hleft : ∀ γ g, f (sF γ * g) = f g)
    (hB : ∀ b ∈ fullBorelPreimage F π, f b = 0) :
    f = 0 := by
  refine Continuous.ext_on (kp_rational_adelic_cover_flag_density F π hπcont hπopen hπsurj sF hsF)
    hf continuous_const ?_
  rintro x ⟨a, ⟨γ, rfl⟩, b, hb, rfl⟩
  rw [hleft γ b, hB b hb]
  rfl

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.BorelBruhatTwoCells
section







noncomputable section

namespace DedekindZetaZeroFree.KPChamberBruhatTwoCells

open scoped MatrixGroups NumberField

variable (F : Type*) [Field F]

def rationalUnipotent (t : F) : PGL(2, F) :=
  Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.mkOfDetNeZero
    !![1, t; 0, 1] (by simp [Matrix.det_fin_two]))

def rationalWeyl : PGL(2, F) :=
  Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.mkOfDetNeZero
    !![0, -1; 1, 0] (by simp [Matrix.det_fin_two]))

def rationalBorel : Subgroup PGL(2, F) :=
  (KPRationalFlag.borel F).map Matrix.ProjGenLinGroup.mk

abbrev RationalQuotient := Quotient (QuotientGroup.rightRel (rationalBorel F))

def rationalCoset (g : PGL(2, F)) : RationalQuotient F :=
  Quotient.mk (QuotientGroup.rightRel (rationalBorel F)) g

def cellIndex : Option F → RationalQuotient F
  | none => rationalCoset F 1
  | some t => rationalCoset F (rationalWeyl F * rationalUnipotent F t)

def cellN (t : F) : GL (Fin 2) F := Matrix.GeneralLinearGroup.mkOfDetNeZero
  !![1, t; 0, 1] (by simp [Matrix.det_fin_two])

def cellW : GL (Fin 2) F := Matrix.GeneralLinearGroup.mkOfDetNeZero
  !![0, -1; 1, 0] (by simp [Matrix.det_fin_two])

private theorem cell_mem_mk (A : GL (Fin 2) F) :
    Matrix.ProjGenLinGroup.mk A ∈ rationalBorel F ↔ A 1 0 = 0 := by
  constructor
  · rintro ⟨B, hB, he⟩
    obtain ⟨u, hu⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp he
    have hc := congrArg (fun C : GL (Fin 2) F => C 1 0) hu
    change B 1 0 = 0 at hB
    simpa [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_scalar,
      Matrix.mul_apply, Fin.sum_univ_two, hB] using hc.symm
  · intro hA
    exact ⟨A, hA, rfl⟩

private theorem cell_coset_eq (A B : GL (Fin 2) F) :
    rationalCoset F (Matrix.ProjGenLinGroup.mk A) =
      rationalCoset F (Matrix.ProjGenLinGroup.mk B) ↔ (B * A⁻¹) 1 0 = 0 := by
  change Quotient.mk _ _ = Quotient.mk _ _ ↔ _
  rw [Quotient.eq, QuotientGroup.rightRel_apply, ← map_inv, ← map_mul, cell_mem_mk]

private theorem open_cell_eq (t u : F) :
    cellIndex F (some t) = cellIndex F (some u) ↔ t = u := by
  change rationalCoset F (Matrix.ProjGenLinGroup.mk (cellW F * cellN F t)) =
    rationalCoset F (Matrix.ProjGenLinGroup.mk (cellW F * cellN F u)) ↔ _
  rw [cell_coset_eq]
  simp [cellN, cellW, Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_inv,
    Matrix.inv_def, Matrix.adjugate_fin_two, Matrix.det_fin_two,
    Matrix.mul_apply, Fin.sum_univ_two, add_neg_eq_zero]

private theorem closed_ne_open (t : F) : cellIndex F none ≠ cellIndex F (some t) := by
  change rationalCoset F (Matrix.ProjGenLinGroup.mk 1) ≠
    rationalCoset F (Matrix.ProjGenLinGroup.mk (cellW F * cellN F t))
  rw [ne_eq, cell_coset_eq]
  simp [cellN, cellW, Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

private theorem cell_surjective (q : RationalQuotient F) :
    ∃ i, cellIndex F i = q := by
  obtain ⟨A, hA⟩ := Matrix.ProjGenLinGroup.mk_surjective (Quotient.out q)
  have hq : rationalCoset F (Matrix.ProjGenLinGroup.mk A) = q := by
    rw [hA]
    exact Quotient.out_eq q
  suffices ∃ i, cellIndex F i = rationalCoset F (Matrix.ProjGenLinGroup.mk A) by
    simpa [hq] using this
  by_cases hc : A 1 0 = 0
  · refine ⟨none, ?_⟩
    change rationalCoset F (Matrix.ProjGenLinGroup.mk 1) = _
    rw [cell_coset_eq]
    simpa using hc
  · refine ⟨some (A 1 1 / A 1 0), ?_⟩
    change rationalCoset F (Matrix.ProjGenLinGroup.mk
      (cellW F * cellN F (A 1 1 / A 1 0))) = _
    rw [cell_coset_eq]
    simp [cellN, cellW, Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_inv,
      Matrix.inv_def, Matrix.adjugate_fin_two, Matrix.det_fin_two,
      Matrix.mul_apply, Fin.sum_univ_two]
    field_simp
    ring

theorem cellIndex_bijective : Function.Bijective (cellIndex F) := by
  constructor
  · intro i j hij
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some t => exact False.elim ((closed_ne_open F t) hij)
    | some t =>
      cases j with
      | none => exact False.elim ((closed_ne_open F t) hij.symm)
      | some u => exact congrArg some ((open_cell_eq F t u).mp hij)
  · intro q
    exact cell_surjective F q

section Lifts

variable [NumberField F] {G : Type*} [Group G]

abbrev Adeles := NumberField.AdeleRing (𝓞 F) F

def CompatibleUnipotentLift (s : PGL(2, F) →* G)
    (n : Multiplicative (Adeles F) →* G) : Prop :=
  ∀ t : F, s (rationalUnipotent F t) =
    n (Multiplicative.ofAdd (algebraMap F (Adeles F) t))

def ScalarUnipotentInvariant (n : Multiplicative (Adeles F) →* G)
    (fR : G → ℂ) : Prop :=
  ∀ x g, fR (n (Multiplicative.ofAdd x) * g) = fR g

def ScalarRationalBorelInvariant (s : PGL(2, F) →* G) (fR : G → ℂ) : Prop :=
  ∀ b : rationalBorel F, ∀ g, fR (s b * g) = fR g

def rationalTerm (s : PGL(2, F) →* G) (fR : G → ℂ)
    (g : G) (q : RationalQuotient F) : ℂ :=
  fR (s (Quotient.out q) * g)

theorem rationalTerm_eq (s : PGL(2, F) →* G) (fR : G → ℂ)
    (hB : ScalarRationalBorelInvariant F s fR) (g : G) (a : PGL(2, F)) :
    rationalTerm F s fR g (rationalCoset F a) = fR (s a * g) := by
  have he : rationalCoset F (Quotient.out (rationalCoset F a)) = rationalCoset F a :=
    Quotient.out_eq _
  have hb : a * (Quotient.out (rationalCoset F a))⁻¹ ∈ rationalBorel F :=
    QuotientGroup.rightRel_apply.mp (Quotient.exact he)
  have hi := hB ⟨_, hb⟩ (s (Quotient.out (rationalCoset F a)) * g)
  simpa [rationalTerm, map_mul, map_inv, mul_assoc] using hi.symm

theorem open_cell_translate (s : PGL(2, F) →* G)
    (n : Multiplicative (Adeles F) →* G)
    (hcompat : CompatibleUnipotentLift F s n)
    (fR : G → ℂ) (t : F) (x : Adeles F) (g : G) :
    fR (s (rationalWeyl F * rationalUnipotent F t) *
      n (Multiplicative.ofAdd x) * g) =
    fR (s (rationalWeyl F) *
      n (Multiplicative.ofAdd (algebraMap F (Adeles F) t + x)) * g) := by
  rw [map_mul, hcompat t]
  simp only [ofAdd_add, map_mul, mul_assoc]

theorem eisenstein_two_cells (s : PGL(2, F) →* G) (fR : G → ℂ)
    (hB : ScalarRationalBorelInvariant F s fR) (g : G)
    (hsum : KPGlobalEisensteinData.EisensteinSummable
      (fun q : RationalQuotient F => s (Quotient.out q)) fR g) :
    KPGlobalEisensteinData.eisenstein
      (fun q : RationalQuotient F => s (Quotient.out q)) fR g hsum =
    fR g + ∑' t : F, fR (s (rationalWeyl F * rationalUnipotent F t) * g) := by
  let φ : RationalQuotient F → ℂ := rationalTerm F s fR g
  have hφ : Summable φ := hsum.of_norm
  let e : Option F ≃ RationalQuotient F := Equiv.ofBijective _ (cellIndex_bijective F)
  change (∑' q, φ q) = _
  rw [← e.tsum_eq φ]
  let d : (F ⊕ PUnit.{1}) ≃ Option F := (Equiv.optionEquivSumPUnit F).symm
  rw [← d.tsum_eq (fun i => φ (e i))]
  have hd : Summable (fun i => φ (e (d i))) :=
    d.summable_iff.mpr (e.summable_iff.mpr hφ)
  have hl := hd.comp_injective Sum.inl_injective
  have hr := hd.comp_injective Sum.inr_injective
  rw [hl.tsum_sum hr]
  simp only [d, Equiv.optionEquivSumPUnit_symm_inl,
    Equiv.optionEquivSumPUnit_symm_inr]
  rw [tsum_fintype (f := fun _ : PUnit.{1} => φ (e none))]
  simp only [Fintype.sum_unique]
  change (∑' t, rationalTerm F s fR g (cellIndex F (some t))) +
    rationalTerm F s fR g (cellIndex F none) = _
  simp only [cellIndex, rationalTerm_eq F s fR hB g, map_one, one_mul]
  exact add_comm _ _

end Lifts

end DedekindZetaZeroFree.KPChamberBruhatTwoCells

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Characters.GlobalTraceProductFormula
section








section

open scoped NumberField Classical Valued
open NumberField IsDedekindDomain
noncomputable section
namespace DedekindZetaZeroFree.ResidueTraceFactorProductFormula
variable {F : Type} [Field F] [NumberField F]

def residuePrime (v : HeightOneSpectrum (𝓞 F)) : Nat.Primes :=
  ⟨ringChar (𝓞 F ⧸ v.asIdeal), by
    letI : v.asIdeal.IsMaximal := v.isPrime.isMaximal v.ne_bot
    exact CharP.prime_ringChar _⟩

instance (v : HeightOneSpectrum (𝓞 F)) : Fact (residuePrime v).1.Prime :=
  ⟨(residuePrime v).2⟩

private lemma liesOver (v : HeightOneSpectrum (𝓞 F)) :
    v.asIdeal.LiesOver ((Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm (residuePrime v)).asIdeal := by
  letI : v.asIdeal.IsMaximal := v.isPrime.isMaximal v.ne_bot
  rw [Ideal.liesOver_iff]
  apply Ideal.ext
  intro x
  change x ∈ _ ↔ (algebraMap ℤ (𝓞 F) x) ∈ v.asIdeal
  have hspan : ((Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm (residuePrime v)).asIdeal =
       Ideal.span {((residuePrime v).1 : ℤ)} := by
    change (Ideal.span {((residuePrime v).1 : ℤ)}).map (Rat.IsIntegralClosure.intEquiv ℤ).symm = _
    have he : (Rat.IsIntegralClosure.intEquiv ℤ).symm = RingEquiv.refl ℤ := by ext; simp
    rw [he]
    exact Ideal.map_id _
  rw [hspan, Ideal.mem_span_singleton]
  constructor
  · intro hx
    have hh : ((residuePrime v).1 : 𝓞 F) ∈ v.asIdeal := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      exact (ringChar.spec (𝓞 F ⧸ v.asIdeal) _).mpr (dvd_refl _)
    obtain ⟨y, rfl⟩ := hx
    simpa using v.asIdeal.mul_mem_right (y : 𝓞 F) hh
  · intro hx
    have hh : (x : 𝓞 F ⧸ v.asIdeal) = 0 := by
      simpa using Ideal.Quotient.eq_zero_iff_mem.mpr hx
    exact (CharP.intCast_eq_zero_iff (𝓞 F ⧸ v.asIdeal) (ringChar (𝓞 F ⧸ v.asIdeal)) x).mp hh
private lemma extension (v : HeightOneSpectrum (𝓞 F)) :
    ∃ ι : ℚ_[residuePrime v] →+* v.adicCompletion F, Continuous ι := by
  let w : HeightOneSpectrum ℤ := (Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm (residuePrime v)
  letI : v.asIdeal.LiesOver w.asIdeal := liesOver v
  let f := algebraMap (WithVal (w.valuation ℚ)) (WithVal (v.valuation F))
  have hf : Continuous f := (HeightOneSpectrum.uniformContinuous_algebraMap_liesOver ℚ F w v).continuous
  let c := UniformSpace.Completion.mapRingHom f hf
  let e := Padic.adicCompletionEquiv ℤ (residuePrime v)
  let ι : ℚ_[residuePrime v] →+* v.adicCompletion F :=
    ((HeightOneSpectrum.adicCompletion.equiv F v).symm.toRingHom.comp c).comp
      ((HeightOneSpectrum.adicCompletion.equiv ℚ w).toRingHom.comp e.toAlgEquiv.toRingHom)
  refine ⟨ι, ?_⟩
  exact (HeightOneSpectrum.adicCompletion.uniformEquiv F v).symm.continuous.comp
    (UniformSpace.Completion.continuous_map.comp
      ((HeightOneSpectrum.adicCompletion.uniformEquiv ℚ w).continuous.comp e.continuous))

theorem existsUnique_rationalExtension (v : HeightOneSpectrum (𝓞 F)) :
    ∃! ι : ℚ_[residuePrime v] →+* v.adicCompletion F,
      Continuous ι ∧ ∀ q : ℚ, ι (q : ℚ_[residuePrime v]) =
        algebraMap F (v.adicCompletion F) (algebraMap ℚ F q) := by
  obtain ⟨ι, hι⟩ := extension v
  have heq : ∀ q : ℚ, ι (q : ℚ_[residuePrime v]) =
      algebraMap F (v.adicCompletion F) (algebraMap ℚ F q) := by
    intro q
    exact DFunLike.congr_fun (RingHom.ext_rat
      (ι.comp (algebraMap ℚ ℚ_[residuePrime v]))
      ((algebraMap F (v.adicCompletion F)).comp (algebraMap ℚ F))) q
  refine ⟨ι, ⟨hι, heq⟩, ?_⟩
  intro j hj
  apply DFunLike.coe_injective
  exact (Padic.denseRange_ratCast (residuePrime v)).equalizer hj.1 hι (funext fun q => (hj.2 q).trans (heq q).symm)

end DedekindZetaZeroFree.ResidueTraceFactorProductFormula

end

end

section

open scoped NumberField Classical Valued
open NumberField IsDedekindDomain
noncomputable section
namespace DedekindZetaZeroFree.ResidueTraceFactorProductFormula
variable {F : Type} [Field F] [NumberField F]

theorem finite_rationalExtension (v : HeightOneSpectrum (𝓞 F))
    (ι : ℚ_[residuePrime v] →+* v.adicCompletion F)
    (hι : Continuous ι)
    (hℚ : ∀ q : ℚ, ι (q : ℚ_[residuePrime v]) =
      algebraMap F (v.adicCompletion F) (algebraMap ℚ F q)) :
    letI := ι.toAlgebra
    Module.Finite ℚ_[residuePrime v] (v.adicCompletion F) := by
  letI := ι.toAlgebra

  haveI : ContinuousSMul ℚ_[residuePrime v] (v.adicCompletion F) := ⟨by
    show Continuous fun p : ℚ_[residuePrime v] × v.adicCompletion F => p.1 • p.2
    change Continuous fun p : ℚ_[residuePrime v] × v.adicCompletion F => ι p.1 * p.2
    exact (hι.comp continuous_fst).mul continuous_snd⟩

  set b := Module.finBasis ℚ F
  let S : Submodule ℚ_[residuePrime v] (v.adicCompletion F) :=
    Submodule.span ℚ_[residuePrime v]
      (Set.range fun i => algebraMap F (v.adicCompletion F) (b i))
  haveI : Module.Finite ℚ_[residuePrime v] S :=
    Module.Finite.span_of_finite ℚ_[residuePrime v] (Set.finite_range _)

  have hmem : ∀ x : F, algebraMap F (v.adicCompletion F) x ∈ S := by
    intro x
    have hx : x = ∑ i, b.repr x i • b i := (b.sum_repr x).symm
    rw [hx, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    have hthis : algebraMap F (v.adicCompletion F) (b.repr x i • b i) =
        (b.repr x i : ℚ_[residuePrime v]) •
          algebraMap F (v.adicCompletion F) (b i) := by
      simp only [Algebra.smul_def, map_mul, ← hℚ (b.repr x i)]
      rfl
    rw [hthis]
    exact S.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
  have hrange : Set.range (algebraMap F (v.adicCompletion F)) ⊆ (S : Set _) := by
    rintro _ ⟨x, rfl⟩
    exact hmem x

  have hclosed : IsClosed (S : Set (v.adicCompletion F)) :=
    Submodule.closed_of_finiteDimensional S
  have hdense : DenseRange (algebraMap F (v.adicCompletion F)) :=
    IsDedekindDomain.HeightOneSpectrum.denseRange_algebraMap F v
  have htop : S = ⊤ := by
    rw [eq_top_iff]
    intro x _
    exact (hclosed.closure_subset_iff.mpr hrange)
      (by rw [hdense.closure_range]; exact Set.mem_univ x)
  refine Module.Finite.of_surjective S.subtype fun y => ⟨⟨y, ?_⟩, rfl⟩
  rw [htop]; exact Submodule.mem_top

end DedekindZetaZeroFree.ResidueTraceFactorProductFormula

end

end

section

open scoped NumberField Classical Valued
open NumberField IsDedekindDomain
noncomputable section
namespace DedekindZetaZeroFree.ResidueTraceFactorProductFormula
variable {F : Type} [Field F] [NumberField F]

def traceFactor (v : HeightOneSpectrum (𝓞 F))
    (ι : ℚ_[residuePrime v] →+* v.adicCompletion F) :
    AddChar (v.adicCompletion F) Circle := by
  letI := ι.toAlgebra
  exact (rationalPadicCharacter (residuePrime v)).compAddMonoidHom
    (Algebra.trace ℚ_[residuePrime v] (v.adicCompletion F)).toAddMonoidHom

theorem traceFactors_finiteSupport
    (ι : (v : HeightOneSpectrum (𝓞 F)) →
      ℚ_[residuePrime v] →+* v.adicCompletion F)
    (hι : ∀ v, Continuous (ι v))
    (hℚ : ∀ v (q : ℚ), ι v (q : ℚ_[residuePrime v]) =
      algebraMap F (v.adicCompletion F) (algebraMap ℚ F q))
    (x : F) :
    Function.HasFiniteMulSupport (fun v : HeightOneSpectrum (𝓞 F) =>
      traceFactor v (ι v) (algebraMap F (v.adicCompletion F) x)) := by

  obtain ⟨n, hn, hint⟩ := exists_integral_multiples ℤ ℚ ({x} : Finset F)
  have hx : IsIntegral ℤ (n • x) := hint x (Finset.mem_singleton_self x)
  have hfin : {v : HeightOneSpectrum (𝓞 F) | (n : 𝓞 F) ∈ v.asIdeal}.Finite := by
    have h := Ideal.finite_factors (R := 𝓞 F)
      (I := Ideal.span {(n : 𝓞 F)}) (by simpa using hn)
    simpa only [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem] using h
  apply hfin.subset
  intro v hv
  by_contra hnv
  have hndvd : ¬ ((residuePrime v : ℕ) : ℤ) ∣ n := by
    intro h
    apply hnv
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    simpa using (CharP.intCast_eq_zero_iff (𝓞 F ⧸ v.asIdeal)
      (ringChar (𝓞 F ⧸ v.asIdeal)) n).mpr h
  have hnlocal : ‖(n : ℚ_[residuePrime v])‖ = 1 :=
    le_antisymm (Padic.norm_int_le_one n)
      (le_of_not_gt (mt Padic.norm_intCast_lt_one_iff.mp hndvd))
  letI := (ι v).toAlgebra
  letI := finite_rationalExtension v (ι v) (hι v) (hℚ v)

  have ht : IsIntegral ℤ (Algebra.trace ℚ_[residuePrime v] (v.adicCompletion F)
      (algebraMap F (v.adicCompletion F) (n • x))) :=
    Algebra.isIntegral_trace hx.algebraMap
  have ht' : IsIntegral ℤ_[residuePrime v] (Algebra.trace ℚ_[residuePrime v]
      (v.adicCompletion F) (algebraMap F (v.adicCompletion F) (n • x))) :=
    ht.tower_top
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp ht'
  have hnorm : ‖Algebra.trace ℚ_[residuePrime v] (v.adicCompletion F)
      (algebraMap F (v.adicCompletion F) (n • x))‖ ≤ 1 := by
    rw [← hz, PadicInt.algebraMap_apply]
    exact z.property
  have htrace : (Algebra.trace ℚ_[residuePrime v] (v.adicCompletion F))
      (algebraMap F (v.adicCompletion F) (n • x)) =
      (n : ℚ_[residuePrime v]) * (Algebra.trace ℚ_[residuePrime v]
        (v.adicCompletion F) (algebraMap F (v.adicCompletion F) x)) := by
    rw [map_zsmul, map_zsmul, zsmul_eq_mul]
  rw [htrace, norm_mul, hnlocal, one_mul] at hnorm
  apply hv
  change rationalPadicCharacter (residuePrime v) _ = 1
  exact (rationalPadicCharacter_eq_one_iff _ _).mpr ⟨⟨_, hnorm⟩, rfl⟩

end DedekindZetaZeroFree.ResidueTraceFactorProductFormula

end

end

section

open scoped NumberField Classical Valued
open NumberField IsDedekindDomain
noncomputable section
namespace DedekindZetaZeroFree.ResidueTraceFactorProductFormula
variable {F : Type} [Field F] [NumberField F]

theorem archTraceCharacter_product_eq_trace (x : F) :
    (∏ w : InfinitePlace F,
      archTraceCharacter w (algebraMap F w.Completion x)) =
      Circle.exp (2 * Real.pi * ((Algebra.trace ℚ F x : ℚ) : ℝ)) := by
  classical
  rw [trace_eq_sum_archTrace]
  have h (s : Finset (InfinitePlace F)) :
      (∏ w ∈ s, archTraceCharacter w (algebraMap F w.Completion x)) =
        Circle.exp (2 * Real.pi * ∑ w ∈ s,
          archTrace w (algebraMap F w.Completion x)) := by
    induction s using Finset.induction_on with
    | empty => simp [Circle.exp_zero]
    | @insert w s hw ih =>
      simp only [Finset.prod_insert hw, Finset.sum_insert hw]
      rw [ih]
      change Circle.exp (2 * Real.pi * archTrace w (algebraMap F w.Completion x)) *
        Circle.exp (2 * Real.pi * ∑ w ∈ s,
          archTrace w (algebraMap F w.Completion x)) = _
      rw [← Circle.exp_add]
      congr 1
      ring
  exact h Finset.univ

private theorem residuePrime_eq_adapter (v : HeightOneSpectrum (𝓞 F)) :
    residuePrime v = PlaceTraceAdapter.prime F v := by
  apply Subtype.ext
  change ringChar (𝓞 F ⧸ v.asIdeal) = _
  apply CharP.ringChar_of_prime_eq_zero (PlaceTraceAdapter.prime F v).2
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  have h : ((PlaceTraceAdapter.prime F v).1 : 𝓞 ℚ) ∈
      (PlaceTraceAdapter.rationalPlace F v).asIdeal := by
    have hgen := Rat.HeightOneSpectrum.natGenerator_dvd_iff
      (PlaceTraceAdapter.rationalPlace F v) (n := (PlaceTraceAdapter.prime F v).1)
    have hh := hgen.mp (dvd_refl _)
    rw [Ideal.mem_map_iff_of_surjective _
      (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).surjective] at hh
    obtain ⟨x, hx, he⟩ := hh
    have he' : x = ((PlaceTraceAdapter.prime F v).1 : 𝓞 ℚ) :=
      (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).injective (by simpa using he)
    exact he' ▸ hx
  have h' : (algebraMap (𝓞 ℚ) (𝓞 F)
      ((PlaceTraceAdapter.prime F v).1 : 𝓞 ℚ)) ∈ v.asIdeal := h
  simpa using h'

private theorem traceFactor_eq_localFiniteCharacter
    (ι : (v : HeightOneSpectrum (𝓞 F)) →
      ℚ_[residuePrime v] →+* v.adicCompletion F)
    (hι : ∀ v, Continuous (ι v))
    (hℚ : ∀ v (q : ℚ), ι v (q : ℚ_[residuePrime v]) =
      algebraMap F (v.adicCompletion F) (algebraMap ℚ F q))
    (v : HeightOneSpectrum (𝓞 F)) :
    traceFactor v (ι v) = localFiniteCharacter F v := by
  letI (p : Nat.Primes) : Fact p.1.Prime := ⟨p.2⟩
  have hpv := residuePrime_eq_adapter v
  have hgeneral (p : Nat.Primes) (m : ℚ_[p] →+* v.adicCompletion F)
      (hmc : Continuous m)
      (hmq : ∀ q : ℚ, m (q : ℚ_[p]) =
        algebraMap F (v.adicCompletion F) (algebraMap ℚ F q))
      (hp : p = PlaceTraceAdapter.prime F v) :
      (letI := m.toAlgebra
       (rationalPadicCharacter p).compAddMonoidHom
        (Algebra.trace ℚ_[p] (v.adicCompletion F)).toAddMonoidHom) =
        localFiniteCharacter F v := by
    subst p
    have hmap : m = PlaceTraceAdapter.padicMap F v := by
      apply DFunLike.coe_injective
      apply (Padic.denseRange_ratCast (PlaceTraceAdapter.prime F v)).equalizer hmc
      · letI : Algebra ℚ ((PlaceTraceAdapter.rationalPlace F v).adicCompletion ℚ) :=
          HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ _
        exact (finitePlaceAdicCompletionMap_continuous ℚ F _ _).comp
          (Rat.HeightOneSpectrum.adicCompletion.padicEquiv
            (PlaceTraceAdapter.rationalPlace F v)).symm.continuous
      · funext q
        exact (hmq q).trans (by simp [PlaceTraceAdapter.padicMap, map_ratCast])
    subst m
    rfl
  exact hgeneral (residuePrime v) (ι v) (hι v) (hℚ v) hpv

private theorem character_sum {A ι : Type*} [AddCommMonoid A]
    (χ : AddChar A Circle) (s : Finset ι) (f : ι → A) :
    χ (∑ i ∈ s, f i) = ∏ i ∈ s, χ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi, χ.map_add_eq_mul, ih]

private theorem character_cast (p q : Nat.Primes) (h : p = q) (x : ℚ_[p]) :
    rationalPadicCharacter p x = rationalPadicCharacter q
      (cast (congrArg (fun r : Nat.Primes => ℚ_[r]) h) x) := by
  subst q
  rfl

private theorem traceFactor_fiber_product
    (ι : (v : HeightOneSpectrum (𝓞 F)) →
      ℚ_[residuePrime v] →+* v.adicCompletion F)
    (hι : ∀ v, Continuous (ι v))
    (hℚ : ∀ v (q : ℚ), ι v (q : ℚ_[residuePrime v]) =
      algebraMap F (v.adicCompletion F) (algebraMap ℚ F q))
    (x : F) (p : Nat.Primes) :
    letI := finitePlacesAboveRationalPrimeFintype F p
    (∏ v : FinitePlacesAbove ℚ F (Rat.HeightOneSpectrum.primesEquiv.symm p),
      traceFactor v.val (ι v.val) (algebraMap F (v.val.adicCompletion F) x)) =
        rationalPadicCharacter p (algebraMap ℚ ℚ_[p] (Algebra.trace ℚ F x)) := by
  letI := finitePlacesAboveRationalPrimeFintype F p
  rw [trace_eq_sum_localTrace_padic F x p, character_sum]
  apply Finset.prod_congr rfl
  intro v _
  rw [traceFactor_eq_localFiniteCharacter ι hι hℚ v.val]
  change rationalPadicCharacter (PlaceTraceAdapter.prime F v.val)
      (PlaceTraceAdapter.trace F v.val (algebraMap F (v.val.adicCompletion F) x)) =
    rationalPadicCharacter p
      (PlaceTraceAdapter.traceAbove F p v (algebraMap F (v.val.adicCompletion F) x))
  exact character_cast _ p (PlaceTraceAdapter.prime_eq_of_above F p v) _

private theorem traceFactor_finprod_eq_rational
    (ι : (v : HeightOneSpectrum (𝓞 F)) →
      ℚ_[residuePrime v] →+* v.adicCompletion F)
    (hι : ∀ v, Continuous (ι v))
    (hℚ : ∀ v (q : ℚ), ι v (q : ℚ_[residuePrime v]) =
      algebraMap F (v.adicCompletion F) (algebraMap ℚ F q))
    (hsupport : ∀ x : F, Function.HasFiniteMulSupport
      (fun v : HeightOneSpectrum (𝓞 F) =>
        traceFactor v (ι v) (algebraMap F (v.adicCompletion F) x)))
    (x : F) :
    (∏ᶠ v : HeightOneSpectrum (𝓞 F),
      traceFactor v (ι v) (algebraMap F (v.adicCompletion F) x)) =
    (∏ᶠ p : Nat.Primes,
      rationalPadicCharacter p (algebraMap ℚ ℚ_[p] (Algebra.trace ℚ F x))) := by
  classical
  let g := fun v : HeightOneSpectrum (𝓞 F) =>
    traceFactor v (ι v) (algebraMap F (v.adicCompletion F) x)
  have hg := hsupport x
  rw [finprod_eq_prod _ hg]
  rw [← finprod_prod_filter (PlaceTraceAdapter.prime F) hg.toFinset g]
  apply finprod_congr
  intro p
  letI := finitePlacesAboveRationalPrimeFintype F p
  rw [← traceFactor_fiber_product ι hι hℚ x p]
  rw [← finprod_eq_prod_of_fintype]
  change (∏ y ∈ hg.toFinset with PlaceTraceAdapter.prime F y = p, g y) =
    ∏ᶠ i : {v : HeightOneSpectrum (𝓞 F) //
      finitePlaceBelow (K := ℚ) v = Rat.HeightOneSpectrum.primesEquiv.symm p}, g i.val
  rw [finprod_subtype_eq_finprod_cond]
  symm
  apply finprod_cond_eq_prod_of_cond_iff
  intro v hv
  rw [Finset.mem_filter]
  have hmem : v ∈ hg.toFinset := hg.mem_toFinset.mpr hv
  simp only [hmem, true_and]
  change finitePlaceBelow (K := ℚ) v = Rat.HeightOneSpectrum.primesEquiv.symm p ↔
    PlaceTraceAdapter.prime F v = p
  exact Rat.HeightOneSpectrum.primesEquiv.apply_eq_iff_eq_symm_apply.symm

theorem traceFactors_product_formula
    (ι : (v : HeightOneSpectrum (𝓞 F)) →
      ℚ_[residuePrime v] →+* v.adicCompletion F)
    (hι : ∀ v, Continuous (ι v))
    (hℚ : ∀ v (q : ℚ), ι v (q : ℚ_[residuePrime v]) =
      algebraMap F (v.adicCompletion F) (algebraMap ℚ F q))
    (hsupport : ∀ x : F, Function.HasFiniteMulSupport
      (fun v : HeightOneSpectrum (𝓞 F) =>
        traceFactor v (ι v) (algebraMap F (v.adicCompletion F) x)))
    (x : F) :
    (∏ w : InfinitePlace F, archTraceCharacter w (algebraMap F w.Completion x)) *
      (∏ᶠ v : HeightOneSpectrum (𝓞 F),
        traceFactor v (ι v) (algebraMap F (v.adicCompletion F) x)) = 1 := by
  rw [archTraceCharacter_product_eq_trace x,
    traceFactor_finprod_eq_rational ι hι hℚ hsupport x]
  exact rational_diagonal_additive_product (Algebra.trace ℚ F x)

end DedekindZetaZeroFree.ResidueTraceFactorProductFormula

end

end

section

open scoped NumberField Classical Valued
open NumberField IsDedekindDomain
noncomputable section
namespace DedekindZetaZeroFree.ResidueTraceFactorProductFormula
variable {F : Type} [Field F] [NumberField F]

private theorem locally_integral_cofinite (z : F) :
    ∃ T : Finset (HeightOneSpectrum (𝓞 F)), ∀ v ∉ T,
      algebraMap F (v.adicCompletion F) z ∈ v.adicCompletionIntegers F := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (𝓞 F) z
  let T : Finset (HeightOneSpectrum (𝓞 F)) :=
    (Ideal.finite_factors (I := Ideal.span {b})
      (by simpa [Ideal.span_singleton_eq_bot] using nonZeroDivisors.ne_zero hb)).toFinset
  refine ⟨T, ?_⟩
  intro v hv
  have hvb : b ∉ v.asIdeal := by
    simpa [T, Ideal.dvd_span_singleton] using hv
  rw [HeightOneSpectrum.mem_adicCompletionIntegers,
    HeightOneSpectrum.algebraMap_adicCompletion]
  simp only [Function.comp_apply, Algebra.algebraMap_self]
  rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
  exact (v.valuation_div_le_one_iff F a (nonZeroDivisors.ne_zero hb) (fun h => (hvb h).elim)).mpr hvb

private theorem continuous_traceFactor (v : HeightOneSpectrum (𝓞 F))
    (ι : ℚ_[residuePrime v] →+* v.adicCompletion F)
    (hι : Continuous ι)
    (hℚ : ∀ q : ℚ, ι (q : ℚ_[residuePrime v]) =
      algebraMap F (v.adicCompletion F) (algebraMap ℚ F q)) :
    Continuous (traceFactor v ι : v.adicCompletion F → Circle) := by
  letI := ι.toAlgebra
  letI := finite_rationalExtension v ι hι hℚ
  letI : ContinuousSMul ℚ_[residuePrime v] (v.adicCompletion F) := by
    constructor
    change Continuous (fun x : ℚ_[residuePrime v] × v.adicCompletion F => ι x.1 * x.2)
    exact (hι.comp continuous_fst).mul continuous_snd
  exact (continuous_rationalPadicCharacter (residuePrime v)).comp
    (Algebra.trace ℚ_[residuePrime v] (v.adicCompletion F)).continuous_of_finiteDimensional

theorem principalResidue_separation
    (ι : (v : HeightOneSpectrum (𝓞 F)) →
      ℚ_[residuePrime v] →+* v.adicCompletion F)
    (hι : ∀ v, Continuous (ι v))
    (hℚ : ∀ v (q : ℚ), ι v (q : ℚ_[residuePrime v]) =
      algebraMap F (v.adicCompletion F) (algebraMap ℚ F q))
    (A : SArithmeticData F)
    (hS : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ A.Sf →
      ∀ z : v.adicCompletion F,
        (∀ o : v.adicCompletionIntegers F,
          traceFactor v (ι v) (z * (o : v.adicCompletion F)) = 1) ↔
        z ∈ v.adicCompletionIntegers F)
    (I : A.Exterior) (c : A.R) (hc : A.Generates I c)
    (x : A.R) (hx : x ∉ A.extendIdeal I) :
    ∃ y : A.R,
      (∏ w : InfinitePlace F, archTraceCharacter w
        (algebraMap F w.Completion (((x : F) * (y : F)) / (c : F)))) *
      (∏ v : A.Sf, traceFactor v.1 (ι v.1)
        (algebraMap F (v.1.adicCompletion F) (((x : F) * (y : F)) / (c : F)))) ≠ 1 := by
  classical
  by_contra! hall
  let z : F := (x : F) / (c : F)
  obtain ⟨T, hT⟩ := locally_integral_cofinite z
  let P := T \ A.Sf
  have hout (v : HeightOneSpectrum (𝓞 F)) (hv : v ∉ A.Sf ∪ P)
      (o : v.adicCompletionIntegers F) :
      traceFactor v (ι v) (algebraMap F (v.adicCompletion F) z * o) = 1 := by
    have hvS : v ∉ A.Sf := fun h => hv (Finset.mem_union_left P h)
    have hvT : v ∉ T := by
      intro h
      exact hv (Finset.mem_union_right A.Sf (Finset.mem_sdiff.mpr ⟨h, hvS⟩))
    exact (hS v hvS _).mpr (hT v hvT) o
  let g := fun (o : (v : HeightOneSpectrum (𝓞 F)) → v.adicCompletionIntegers F) =>
    ∏ v ∈ P, traceFactor v (ι v) (algebraMap F (v.adicCompletion F) z * o v)
  have hg : Continuous g := by
    apply continuous_finsetProd
    intro v hv
    exact (continuous_traceFactor v (ι v) (hι v) (hℚ v)).comp
      (continuous_const.mul (continuous_subtype_val.comp (continuous_apply v)))
  have hmap (v : HeightOneSpectrum (𝓞 F)) (a : 𝓞 F) :
      (algebraMap (𝓞 F) (v.adicCompletionIntegers F) a : v.adicCompletion F) =
        algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) A.R a : F) := by
    rw [HeightOneSpectrum.algebraMap_adicCompletionIntegers_apply]
    change algebraMap (𝓞 F) (v.adicCompletion F) a =
      algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F a)
    exact IsScalarTower.algebraMap_apply (𝓞 F) F (v.adicCompletion F) a
  have hdiag (a : 𝓞 F) : g (ringOfIntegers_integralDiagonal F a) = 1 := by
    let y : A.R := algebraMap (𝓞 F) A.R a
    let t : F := z * (y : F)
    let f := fun v : HeightOneSpectrum (𝓞 F) =>
      traceFactor v (ι v) (algebraMap F (v.adicCompletion F) t)
    have hf : Function.mulSupport f ⊆ ↑(A.Sf ∪ P) := by
      intro v hv
      by_contra hn
      apply hv
      have hh := hout v hn (algebraMap (𝓞 F) (v.adicCompletionIntegers F) a)
      simpa only [f, t, y, map_mul, hmap] using hh
    have hd : Disjoint A.Sf P := by
      apply Finset.disjoint_left.mpr
      intro v hv hvP
      exact (Finset.mem_sdiff.mp hvP).2 hv
    have hp := traceFactors_product_formula ι hι hℚ
      (fun t => traceFactors_finiteSupport ι hι hℚ t) t
    rw [finprod_eq_prod_of_mulSupport_subset f hf, Finset.prod_union hd] at hp
    have hs := hall y
    have ht : t = ((x : F) * (y : F)) / (c : F) := by dsimp [t, z]; ring
    rw [← ht] at hs
    change (∏ w : InfinitePlace F, archTraceCharacter w (algebraMap F w.Completion t)) *
      (∏ v : A.Sf, f v) = 1 at hs
    rw [Finset.prod_coe_sort] at hs
    have hp' :
        ((∏ w : InfinitePlace F, archTraceCharacter w (algebraMap F w.Completion t)) *
          ∏ v ∈ A.Sf, f v) * (∏ v ∈ P, f v) = 1 := by
      simpa only [f, mul_assoc] using hp
    rw [show (∏ w : InfinitePlace F, archTraceCharacter w (algebraMap F w.Completion t)) *
      (∏ v ∈ A.Sf, f v) = 1 from hs, one_mul] at hp'
    simpa only [g, ringOfIntegers_integralDiagonal, f, t, y, map_mul, hmap] using hp'
  have heq : g = fun _ => (1 : Circle) :=
    (denseRange_ringOfIntegers_integralDiagonal F).equalizer hg continuous_const
      (funext hdiag)
  have hz : z ∈ A.R := by
    intro v hv
    change v ∉ A.Sf at hv
    have hvint : algebraMap F (v.adicCompletion F) z ∈ v.adicCompletionIntegers F := by
      apply (hS v hv _).mp
      intro o
      by_cases hvP : v ∈ P
      · let u : (w : HeightOneSpectrum (𝓞 F)) → w.adicCompletionIntegers F :=
          Function.update 0 v o
        have hu := congrFun heq u
        have hsingle : g u = traceFactor v (ι v) (algebraMap F (v.adicCompletion F) z * o) := by
          dsimp [g]
          rw [Finset.prod_eq_single v]
          · simp [u]
          · intro w hw hwv
            simp [u, Function.update_of_ne hwv]
          · exact fun h => (h hvP).elim
        exact hsingle.symm.trans hu
      · exact hout v (by simpa only [Finset.mem_union, not_or] using And.intro hv hvP) o
    rw [HeightOneSpectrum.mem_adicCompletionIntegers,
      HeightOneSpectrum.algebraMap_adicCompletion] at hvint
    simp only [Function.comp_apply, Algebra.algebraMap_self] at hvint
    rwa [HeightOneSpectrum.valuedAdicCompletion_eq_valuation'] at hvint
  apply hx
  rw [← hc.2]
  apply Ideal.mem_span_singleton.mpr
  refine ⟨⟨z, hz⟩, ?_⟩
  apply Subtype.ext
  change (x : F) = (c : F) * ((x : F) / (c : F))
  exact (mul_div_cancel₀ _ (by exact_mod_cast hc.1)).symm

end DedekindZetaZeroFree.ResidueTraceFactorProductFormula

end

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.AutomorphicHilbertFlows
section








section
noncomputable section
namespace DedekindZetaZeroFree.KPSmoothQuotientTranslationFlow
open NumberField
open scoped Classical
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

 def rawSection (v : InfinitePlace F) :
    Matrix.GeneralLinearGroup (Fin 2) ℂ →* KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inl v) where
  toFun g := KPLocalCover.sectionMap F ζ hζ (Sum.inl v)
    (Matrix.GeneralLinearGroup.map
      (InfinitePlace.Completion.ringEquivComplexOfIsComplex
        (KPHilbert.infinite_isComplex F ζ hζ v)).symm.toRingHom g)
  map_one' := by simp [KPLocalCover.sectionMap]; rfl
  map_mul' := by
    intro g h
    change KPLocalCover.CubicGL2Raw.mk _ 1 = KPLocalCover.CubicGL2Raw.mk _ _
    congr 1
    · simp
    · simp [KPLocalChartTopology.complex_sigmaTwo_eq_one]

 theorem scalar_killed (v : InfinitePlace F) (u : ℂˣ) :
    KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
      (KPAdelicCoverRestrictedProduct.localInjection F ζ hζ (Sum.inl v)
        (rawSection F ζ hζ v (Matrix.GeneralLinearGroup.scalar (Fin 2) u))) = 1 := by
  obtain ⟨j, _, _, hj⟩ := KPAdelicCoverRestrictedProduct.local_pgl_injection F ζ hζ (Sum.inl v)
  rw [← hj]
  have h : KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inl v)
      (rawSection F ζ hζ v (Matrix.GeneralLinearGroup.scalar (Fin 2) u)) = 1 := by
    apply (QuotientGroup.eq_one_iff _).mpr
    refine ⟨Units.map (InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (KPHilbert.infinite_isComplex F ζ hζ v)).symm.toRingHom u, ?_⟩
    simp [rawSection, KPScalarSplitCentral.scalarHom, KPScalarSplitCentral.scalarLift,
      KPScalarSplitCentral.scalarMatrix, Matrix.GeneralLinearGroup.map_scalar]
  rw [h, map_one]

 def localHom (v : InfinitePlace F) :
    Matrix.ProjGenLinGroup (Fin 2) ℂ →* ActualQuotient.actualCover F ζ hζ :=
  Matrix.ProjGenLinGroup.lift
    ((KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ).comp
      ((KPAdelicCoverRestrictedProduct.localInjection F ζ hζ (Sum.inl v)).comp
        (rawSection F ζ hζ v)))
    (by ext u; exact scalar_killed F ζ hζ v u)

theorem insertion_representative (r : InfinitePlace F → Matrix.GeneralLinearGroup (Fin 2) ℂ) :
    RepresentationTheory.ArchFiniteSplitting.insertion F ζ hζ (fun v => Matrix.ProjGenLinGroup.mk (r v)) =
      ((Finset.univ : Finset (InfinitePlace F)).toList.map fun v =>
        KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
          (KPAdelicCoverRestrictedProduct.localInjection F ζ hζ (Sum.inl v)
            (KPLocalCover.sectionMap F ζ hζ (Sum.inl v)
              (Matrix.GeneralLinearGroup.map
                (InfinitePlace.Completion.ringEquivComplexOfIsComplex
                  (KPHilbert.infinite_isComplex F ζ hζ v)).symm.toRingHom (r v))))).prod := by
  unfold RepresentationTheory.ArchFiniteSplitting.insertion
  congr 1
  apply List.map_congr_left
  intro v hv
  change ((KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ).comp
    ((KPAdelicCoverRestrictedProduct.localInjection F ζ hζ (Sum.inl v)).comp
      (rawSection F ζ hζ v))) (Matrix.ProjGenLinGroup.mk (r v)).out = _
  have hh : ∀ g, localHom F ζ hζ v g =
      ((KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ).comp
        ((KPAdelicCoverRestrictedProduct.localInjection F ζ hζ (Sum.inl v)).comp
          (rawSection F ζ hζ v))) g.out := by
    intro g
    conv_lhs => rw [← Quotient.out_eq g]
    rfl
  rw [← hh]
  rfl
end DedekindZetaZeroFree.KPSmoothQuotientTranslationFlow

end

end

section

noncomputable section

open MeasureTheory NumberField
open scoped NumberField Matrix ContDiff Manifold Classical Matrix.Norms.Operator ENNReal

namespace DedekindZetaZeroFree.KPSmoothActualFlowData

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

abbrev G := KPCubicCoverConstruction.AdelicPGL2Cover F ζ hζ

instance groupMeasurableSpace : MeasurableSpace (G F ζ hζ) := borel _

def rationalSubgroup : Subgroup (G F ζ hζ) :=
  (KPRationalAdelicSplitting.rationalPGLHom F ζ hζ).range

abbrev X := Quotient (QuotientGroup.rightRel (rationalSubgroup F ζ hζ))

instance quotientMeasurableSpace : MeasurableSpace (X F ζ hζ) := borel _

abbrev GInfinity := InfinitePlace F → Matrix.ProjGenLinGroup (Fin 2) ℂ

abbrev B := InfinitePlace F × Fin 6

abbrev LieCoordinates := B F → ℝ

def sl2Matrix (a : Fin 6 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(a 0 : ℂ) + Complex.I * (a 1 : ℂ), (a 2 : ℂ) + Complex.I * (a 3 : ℂ);
     (a 4 : ℂ) + Complex.I * (a 5 : ℂ), -((a 0 : ℂ) + Complex.I * (a 1 : ℂ))]

def matrixExponential (M : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.GeneralLinearGroup (Fin 2) ℂ :=
  (NormedSpace.isUnit_exp M).unit

def exponential (a : LieCoordinates F) : GInfinity F := fun v =>
  Matrix.ProjGenLinGroup.mk (matrixExponential (sl2Matrix (fun j => a (v, j))))

def flow (b : B F) (t : ℝ) : GInfinity F :=
  exponential F (fun c => if c = b then t else 0)

def archimedeanInsertion (g : GInfinity F) : G F ζ hζ :=
  ((Finset.univ : Finset (InfinitePlace F)).toList.map fun v =>
    KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
      (KPAdelicCoverRestrictedProduct.localInjection F ζ hζ (Sum.inl v)
        (KPLocalCover.sectionMap F ζ hζ (Sum.inl v)
          (Matrix.GeneralLinearGroup.map
            (InfinitePlace.Completion.ringEquivComplexOfIsComplex
              (KPHilbert.infinite_isComplex F ζ hζ v)).symm.toRingHom (g v).out)))).prod

theorem archimedean_insertion_properties :
    archimedeanInsertion F ζ hζ 1 = 1 ∧
    (∀ g h, archimedeanInsertion F ζ hζ (g * h) =
      archimedeanInsertion F ζ hζ g * archimedeanInsertion F ζ hζ h) ∧
    Continuous (archimedeanInsertion F ζ hζ) ∧
    Function.Injective (archimedeanInsertion F ζ hζ) ∧
    ∀ r : InfinitePlace F → Matrix.GeneralLinearGroup (Fin 2) ℂ,
      archimedeanInsertion F ζ hζ (fun v => Matrix.ProjGenLinGroup.mk (r v)) =
        ((Finset.univ : Finset (InfinitePlace F)).toList.map fun v =>
          KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
            (KPAdelicCoverRestrictedProduct.localInjection F ζ hζ (Sum.inl v)
              (KPLocalCover.sectionMap F ζ hζ (Sum.inl v)
                (Matrix.GeneralLinearGroup.map
                  (InfinitePlace.Completion.ringEquivComplexOfIsComplex
                    (KPHilbert.infinite_isComplex F ζ hζ v)).symm.toRingHom (r v))))).prod := by
  obtain ⟨s, hs⟩ := RepresentationTheory.ArchFiniteSplitting.insertion_hom F ζ hζ
  have hi : Function.Injective (archimedeanInsertion F ζ hζ) := by
    have hleft : Function.LeftInverse (PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ)
        (archimedeanInsertion F ζ hζ) :=
      PGLComplex.AdelicSlicesRaw.archProjection_archimedeanInsertion F ζ hζ
    exact hleft.injective
  refine ⟨?_, ?_, (RepresentationTheory.ArchFiniteSplitting.splitting_maps_continuous F ζ hζ).1,
    hi, KPSmoothQuotientTranslationFlow.insertion_representative F ζ hζ⟩
  · change RepresentationTheory.ArchFiniteSplitting.insertion F ζ hζ 1 = 1
    rw [← hs, map_one]
  · intro g h
    change RepresentationTheory.ArchFiniteSplitting.insertion F ζ hζ (g * h) =
      RepresentationTheory.ArchFiniteSplitting.insertion F ζ hζ g *
        RepresentationTheory.ArchFiniteSplitting.insertion F ζ hζ h
    rw [← hs, ← hs, ← hs, map_mul]

end DedekindZetaZeroFree.KPSmoothActualFlowData

end

end

section

noncomputable section
open MeasureTheory Topology
open scoped ContDiff ENNReal
namespace DedekindZetaZeroFree.KPSmoothQuotientTranslationFlow

theorem scalar_orbit_derivative {Y : Type*} (q : ℝ → Y → Y)
    (hadd : ∀ s t x, q (s + t) x = q t (q s x)) (f : Y → ℂ)
    (hsm : ∀ x, ContDiff ℝ (⊤ : ℕ∞) (fun t => f (q t x))) (x : Y) (t : ℝ) :
    HasDerivAt (fun s => f (q s x))
      (deriv (fun s => f (q s (q t x))) 0) t := by
  have hd := ((hsm (q t x)).differentiable (by simp)).differentiableAt (x := (0 : ℝ))
  have hd0 : HasDerivAt (fun s => f (q s (q t x)))
      (deriv (fun s => f (q s (q t x))) 0) (t - t) := by
    rw [sub_self]
    exact hd.hasDerivAt
  convert hd0.comp_sub_const t t using 1
  funext s
  rw [← hadd, add_sub_cancel]

end DedekindZetaZeroFree.KPSmoothQuotientTranslationFlow

end
end

section

noncomputable section
namespace DedekindZetaZeroFree.KPSmoothQuotientTranslationFlow
open MeasureTheory Topology
open scoped ENNReal
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (Γ : Subgroup G)

abbrev LeftQuotient := Quotient (QuotientGroup.rightRel Γ)

def rightTranslation (g : G) : LeftQuotient Γ → LeftQuotient Γ :=
  Quotient.map (fun a => a * g) (by
    intro a b hab
    apply QuotientGroup.rightRel_apply.mpr
    have hab' := QuotientGroup.rightRel_apply.mp hab
    simpa only [mul_inv_rev, mul_assoc, mul_inv_cancel_left] using hab')

theorem rightTranslation_one : rightTranslation Γ 1 = id := by
  funext x
  induction x using Quotient.inductionOn with
  | h a => exact congrArg Quotient.mk'' (mul_one a)

theorem rightTranslation_mul (g h : G) :
    rightTranslation Γ (g * h) = rightTranslation Γ h ∘ rightTranslation Γ g := by
  funext x
  induction x using Quotient.inductionOn with
  | h a => exact congrArg Quotient.mk'' (mul_assoc a g h).symm

def inversionHomeomorph : LeftQuotient Γ ≃ₜ (G ⧸ Γ) where
  __ := QuotientGroup.quotientRightRelEquivQuotientLeftRel Γ
  continuous_toFun := continuous_inv.quotient_map' (by
    intro a b h
    rw [QuotientGroup.leftRel_apply, QuotientGroup.rightRel_apply] at *
    simpa only [mul_inv_rev, inv_inv] using Γ.inv_mem h)
  continuous_invFun := continuous_inv.quotient_map' (by
    intro a b h
    rw [QuotientGroup.leftRel_apply, QuotientGroup.rightRel_apply] at *
    simpa only [mul_inv_rev, inv_inv] using Γ.inv_mem h)

theorem continuous_rightTranslation :
    Continuous (fun p : G × LeftQuotient Γ => rightTranslation Γ p.1 p.2) := by
  have hh : Continuous (fun p : G × LeftQuotient Γ =>
      p.1⁻¹ • inversionHomeomorph Γ p.2) :=
    continuous_fst.inv.smul ((inversionHomeomorph Γ).continuous.comp continuous_snd)
  convert (inversionHomeomorph Γ).symm.continuous.comp hh using 1
  funext p
  rcases p with ⟨g, x⟩
  induction x using Quotient.inductionOn with
  | h a =>
    simp [rightTranslation, inversionHomeomorph,
      QuotientGroup.quotientRightRelEquivQuotientLeftRel]

variable [MeasurableSpace (LeftQuotient Γ)] [BorelSpace (LeftQuotient Γ)]
  (μ : Measure (LeftQuotient Γ))
  (hμ : ∀ g, MeasurePreserving (rightTranslation Γ g) μ μ)

def translationIsometry (g : G) : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ :=
  { Lp.compMeasurePreservingₗᵢ ℂ (rightTranslation Γ g) (hμ g) with
    invFun := Lp.compMeasurePreserving (rightTranslation Γ g⁻¹) (hμ g⁻¹)
    left_inv := by
      intro f
      change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ f) = f
      rw [← Lp.compMeasurePreserving_comp_apply]
      have he : rightTranslation Γ g ∘ rightTranslation Γ g⁻¹ = id := by
        rw [← rightTranslation_mul, inv_mul_cancel, rightTranslation_one]
      simpa only [he] using Lp.compMeasurePreserving_id_apply f
    right_inv := by
      intro f
      change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ f) = f
      rw [← Lp.compMeasurePreserving_comp_apply]
      have he : rightTranslation Γ g⁻¹ ∘ rightTranslation Γ g = id := by
        rw [← rightTranslation_mul, mul_inv_cancel, rightTranslation_one]
      simpa only [he] using Lp.compMeasurePreserving_id_apply f }

def translationHom : G →* (Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ) where
  toFun := translationIsometry Γ μ hμ
  map_one' := by
    apply LinearIsometryEquiv.ext
    intro f
    change Lp.compMeasurePreserving (rightTranslation Γ 1) (hμ 1) f = f
    simpa only [rightTranslation_one] using Lp.compMeasurePreserving_id_apply f
  map_mul' g h := by
    apply LinearIsometryEquiv.ext
    intro f
    change Lp.compMeasurePreserving (rightTranslation Γ (g * h)) (hμ (g * h)) f =
      Lp.compMeasurePreserving (rightTranslation Γ g) (hμ g)
        (Lp.compMeasurePreserving (rightTranslation Γ h) (hμ h) f)
    rw [← Lp.compMeasurePreserving_comp_apply]
    simp only [rightTranslation_mul Γ g h]

theorem quotient_unitary_action (hμ : ∀ g, MeasurePreserving (rightTranslation Γ g) μ μ)
    (hΓ : IsClosed (Γ : Set G))
    [μ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure μ] :
    ∃ π : StronglyContinuousHilbertRepresentation
      (G := G) (H := Lp ℂ 2 μ),
      ∀ g f, (π.operator g f : LeftQuotient Γ → ℂ) =ᵐ[μ]
        fun x => f (rightTranslation Γ g x) := by
  have hq : IsOpenQuotientMap (Quotient.mk'' : G → LeftQuotient Γ) := by
    have he : (Quotient.mk'' : G → LeftQuotient Γ) =
        (inversionHomeomorph Γ).symm ∘ (QuotientGroup.mk ∘ Inv.inv) := by
      funext g
      simp [inversionHomeomorph, QuotientGroup.quotientRightRelEquivQuotientLeftRel]
    rw [he]
    exact (inversionHomeomorph Γ).symm.isOpenQuotientMap.comp
      ((QuotientGroup.isOpenQuotientMap_mk (N := Γ)).comp
        (Homeomorph.inv G).isOpenQuotientMap)
  haveI : T2Space (LeftQuotient Γ) :=
    (t2Space_iff_of_isOpenQuotientMap hq).mpr (by
      convert hΓ.preimage (continuous_snd.mul continuous_fst.inv) using 1
      ext p
      exact Quotient.eq.trans (QuotientGroup.rightRel_apply (s := Γ)))
  refine ⟨{ operator := translationHom Γ μ hμ, strongly_continuous := ?_ }, ?_⟩
  · intro f
    let c : C(G × LeftQuotient Γ, LeftQuotient Γ) :=
      ⟨_, continuous_rightTranslation Γ⟩
    exact (continuous_const.compMeasurePreservingLp c.curry.continuous hμ (by simp))
  · intro g f
    exact Lp.coeFn_compMeasurePreserving f (hμ g)

end DedekindZetaZeroFree.KPSmoothQuotientTranslationFlow

end
end

section

noncomputable section

open MeasureTheory NumberField
open scoped NumberField Matrix ContDiff Manifold Classical Matrix.Norms.Operator ENNReal

namespace DedekindZetaZeroFree.KPSmoothActualFlowData

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

def rightTranslate (g : G F ζ hζ) : X F ζ hζ → X F ζ hζ :=
  Quotient.map (fun a => a * g) (by
    intro a b hab
    apply QuotientGroup.rightRel_apply.mpr
    have hab' := QuotientGroup.rightRel_apply.mp hab
    simpa only [mul_inv_rev, mul_assoc, mul_inv_cancel_left] using hab')

abbrev H (μ : Measure (X F ζ hζ)) := Lp ℂ 2 μ

structure QuotientMeasureData where

  ambientHaar : Measure (G F ζ hζ)
  ambientHaarIsHaar : ambientHaar.IsHaarMeasure

  measure : Measure (X F ζ hζ)
  regular : measure.Regular
  finiteOnCompacts : IsFiniteMeasureOnCompacts measure
  openPositive : measure.IsOpenPosMeasure
  rightInvariant : ∀ g : G F ζ hζ,
    MeasurePreserving (rightTranslate F ζ hζ g) measure measure

  unfolding : ∀ φ : G F ζ hζ → ℝ≥0∞, Measurable φ →
    (∫⁻ g, φ g ∂ambientHaar) =
      ∫⁻ x : X F ζ hζ,
        ∑' γ : KPRationalAdelicSplitting.RationalPGL2 F,
          φ (KPRationalAdelicSplitting.rationalPGLHom F ζ hζ γ *
            (Quotient.out x)) ∂measure

theorem actual_quotient_unitary_action (μ : QuotientMeasureData F ζ hζ) :
    ∃ π : StronglyContinuousHilbertRepresentation
      (G := G F ζ hζ) (H := H F ζ hζ μ.measure),
      ∀ (g : G F ζ hζ) (f : H F ζ hζ μ.measure),
        (π.operator g f : X F ζ hζ → ℂ) =ᵐ[μ.measure]
          fun x => f (rightTranslate F ζ hζ g x) := by
  letI := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).2.2
  letI := μ.regular
  letI := μ.finiteOnCompacts
  letI := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).2.1
  haveI : BorelSpace (X F ζ hζ) := ⟨rfl⟩
  haveI : WeaklyLocallyCompactSpace (X F ζ hζ) := by
    let e := KPSmoothQuotientTranslationFlow.inversionHomeomorph (rationalSubgroup F ζ hζ)
    exact e.symm.isOpenQuotientMap.weaklyLocallyCompactSpace
  exact KPSmoothQuotientTranslationFlow.quotient_unitary_action
    (rationalSubgroup F ζ hζ) μ.measure μ.rightInvariant
    (ActualQuotient.actual_rational_closed_discrete F ζ hζ).1

def basisMatrix (j : Fin 6) : Matrix (Fin 2) (Fin 2) ℂ :=
  sl2Matrix (fun k => if k = j then 1 else 0)

def matrixCoordinates (M : Matrix (Fin 2) (Fin 2) ℂ) : Fin 6 → ℝ :=
  ![(M 0 0).re, (M 0 0).im, (M 0 1).re, (M 0 1).im, (M 1 0).re, (M 1 0).im]

def adjointMatrix (g : GInfinity F) : Matrix (B F) (B F) ℝ := fun a b =>
  if a.1 = b.1 then matrixCoordinates
    ((g a.1).out.val * basisMatrix b.2 * (g a.1).out⁻¹.val) a.2 else 0

theorem actual_archimedean_lie_data :
    ∃ C : ChartedSpace (LieCoordinates F) (GInfinity F),
      letI := C
      ∃ L : LieGroup (𝓘(ℝ, LieCoordinates F)) (↑(⊤ : ℕ∞) : ℕ∞ω) (GInfinity F),
        letI := L
        ∃ D : HilbertLieExponentialData (GInfinity F) (LieCoordinates F) (B F),
          D.exponential = exponential F ∧
          (∀ b c : B F, D.basis b c = if c = b then 1 else 0) ∧
          (∀ (g : GInfinity F) (a b : B F),
            D.basis.equivFun (D.adjoint g (D.basis b)) a = adjointMatrix F g a b) := by
  exact PGLComplex.product_lie_exponential_data (InfinitePlace F)

theorem flow_properties (b : B F) :
    flow F b 0 = 1 ∧
    (∀ s t, flow F b (s + t) = flow F b s * flow F b t) ∧
    Continuous (flow F b) := by
  have hr (t : ℝ) : (fun c : B F => if c = b then t else 0) =
      t • (fun c : B F => if c = b then (1 : ℝ) else 0) := by
    funext c
    simp only [Pi.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  refine ⟨?_, ?_, ?_⟩
  · unfold flow
    rw [hr, zero_smul]
    exact PGLComplex.productExponential_zero (InfinitePlace F)
  · intro s t
    unfold flow
    rw [hr (s + t), hr s, hr t]
    exact PGLComplex.productExponential_add_ray (InfinitePlace F)
        (fun c : B F => if c = b then (1 : ℝ) else 0) s t
  · have hc : Continuous (exponential F) := by
      change Continuous (PGLComplex.productExponential (InfinitePlace F))
      exact continuous_pi fun v => PGLComplex.exponential_continuous.comp
        (continuous_pi fun j => continuous_apply (v, j))
    unfold flow
    have hcoords : Continuous (fun t : ℝ => fun c : B F => if c = b then t else 0) := by
      apply continuous_pi
      intro c
      by_cases h : c = b
      · simp only [h, if_true]
        exact continuous_id
      · simp only [h, if_false]
        exact continuous_const
    exact hc.comp hcoords

def pi (μ : QuotientMeasureData F ζ hζ) :
    StronglyContinuousHilbertRepresentation
      (G := G F ζ hζ) (H := H F ζ hζ μ.measure) :=
  (actual_quotient_unitary_action F ζ hζ μ).choose

def flowGroups (μ : QuotientMeasureData F ζ hζ) :
    HilbertOneParameterGroups (H F ζ hζ μ.measure) (B F) where
  operator b t := (pi F ζ hζ μ).operator
    (archimedeanInsertion F ζ hζ (flow F b t))
  operator_zero b := by
    rw [(flow_properties F b).1, (archimedean_insertion_properties F ζ hζ).1, map_one]
  operator_add b s t := by
    rw [(flow_properties F b).2.1, (archimedean_insertion_properties F ζ hζ).2.1,
      map_mul]
  strongly_continuous b v := by
    exact ((pi F ζ hζ μ).strongly_continuous v).comp
      ((archimedean_insertion_properties F ζ hζ).2.2.1.comp
        (flow_properties F b).2.2)

def SmoothAutomorphic (f : X F ζ hζ → ℂ) : Prop :=
  Continuous f ∧ ∀ x : X F ζ hζ,
    ContDiff ℝ (⊤ : ℕ∞) (fun a : LieCoordinates F =>
      f (rightTranslate F ζ hζ (archimedeanInsertion F ζ hζ (exponential F a)) x))

def flowDerivative (b : B F) (f : X F ζ hζ → ℂ) : X F ζ hζ → ℂ := fun x =>
  deriv (fun t : ℝ =>
    f (rightTranslate F ζ hζ (archimedeanInsertion F ζ hζ (flow F b t)) x)) 0

def wordDerivative : List (B F) → (X F ζ hζ → ℂ) → X F ζ hζ → ℂ
  | [], f => f
  | b :: w, f => flowDerivative F ζ hζ b (wordDerivative w f)

end DedekindZetaZeroFree.KPSmoothActualFlowData

end
end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.DerivativeWordLinearity
section






noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Classical NumberField Topology Manifold ContDiff

namespace DedekindZetaZeroFree.KPMsClearedTruncationL2.ActualWordLinearity
open KPSmoothActualFlowData

private theorem rightTranslate_mul
    {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
    (a b : G F ζ hζ) (x : X F ζ hζ) :
    KPSmoothActualFlowData.rightTranslate F ζ hζ b (KPSmoothActualFlowData.rightTranslate F ζ hζ a x) =
      KPSmoothActualFlowData.rightTranslate F ζ hζ (a * b) x := by
  induction x using Quotient.inductionOn with
  | h g => change Quotient.mk _ ((g * a) * b) = Quotient.mk _ (g * (a * b)); rw [mul_assoc]

section Generic
variable {G : Type*} [Group G] [TopologicalSpace G]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [ChartedSpace V G] [LieGroup 𝓘(ℝ, V) (⊤ : ℕ∞) G]
variable {B : Type*} [Fintype B]

private theorem right_derivative_smooth (D : HilbertLieExponentialData G V B)
    (q : G → ℂ) (hq : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) q) (b : B) :
    ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℂ) (⊤ : ℕ∞)
      (fun a => deriv (fun t : ℝ => q (a * D.exponential (t • D.basis b))) 0) := by
  intro a
  let f : G → ℝ → ℂ := fun a t => q (a * D.exponential (t • D.basis b))
  have hp : ContMDiffAt ((𝓘(ℝ, V)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ)
      (⊤ : ℕ∞) (Function.uncurry f) (a, 0) := by
    exact hq.contMDiffAt.comp _ (contMDiffAt_fst.mul
      (D.exponential_smooth.contMDiffAt.comp _ (contMDiffAt_snd.smul contMDiffAt_const)))
  have hd := ContMDiffAt.mfderiv (m := (⊤ : ℕ∞)) f (fun _ : G => (0 : ℝ))
    hp contMDiffAt_const (by simp)
  simp +unfoldPartialApp only [inTangentCoordinates,
    inCoordinates_tangent_bundle_core_model_space] at hd
  have hd' := hd.clm_apply (contMDiffAt_const (c := (1 : ℝ)))
  convert hd' using 1
  funext g
  rw [mfderiv_eq_fderiv]
  rfl
end Generic

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

private theorem smooth_orbit_contMDiff
    [C : ChartedSpace (LieCoordinates F) (GInfinity F)]
    [L : LieGroup 𝓘(ℝ, LieCoordinates F) (⊤ : ℕ∞) (GInfinity F)]
    (D : HilbertLieExponentialData (GInfinity F) (LieCoordinates F) (B F))
    (hD : D.exponential = exponential F)
    (f : X F ζ hζ → ℂ) (hf : SmoothAutomorphic F ζ hζ f) (x : X F ζ hζ) :
    ContMDiff 𝓘(ℝ, LieCoordinates F) 𝓘(ℝ, ℂ) (⊤ : ℕ∞)
      (fun a => f (KPSmoothActualFlowData.rightTranslate F ζ hζ (archimedeanInsertion F ζ hζ a) x)) := by
  intro a
  let E := D.exponentialChart.toOpenPartialHomeomorph
  let q : GInfinity F → ℂ := fun g => f (KPSmoothActualFlowData.rightTranslate F ζ hζ (archimedeanInsertion F ζ hζ g) x)
  let φ : LieCoordinates F → ℂ := fun v => q (a * exponential F v)
  have hφ : ContDiff ℝ (⊤ : ℕ∞) φ := by
    convert hf.2 (KPSmoothActualFlowData.rightTranslate F ζ hζ (archimedeanInsertion F ζ hζ a) x) using 1
    funext v
    dsimp [φ, q]
    rw [rightTranslate_mul, ← (archimedean_insertion_properties F ζ hζ).2.1]
  have hi : ContMDiffAt 𝓘(ℝ, LieCoordinates F) 𝓘(ℝ, LieCoordinates F)
      (⊤ : ℕ∞) E.symm (1 : GInfinity F) := by
    have h1 : E 0 = (1 : GInfinity F) := (D.chart_eq_exponential 0 D.zero_mem_source).trans D.exponential_zero
    exact h1 ▸ D.exponentialChart.symm.contMDiffOn.contMDiffAt
      (E.open_target.mem_nhds (E.map_source D.zero_mem_source))
  have hψ : ContMDiffAt 𝓘(ℝ, LieCoordinates F) 𝓘(ℝ, LieCoordinates F)
      (⊤ : ℕ∞) (fun g : GInfinity F => E.symm (a⁻¹ * g)) a :=
    hi.comp_of_eq (contMDiffAt_const.mul contMDiffAt_id) (inv_mul_cancel a)
  have hh := hφ.contMDiff.contMDiffAt.comp a hψ
  apply hh.congr_of_eventuallyEq
  have hn : ∀ᶠ g in 𝓝 a, a⁻¹ * g ∈ E.target :=
    (show ContinuousAt (fun g : GInfinity F => a⁻¹ * g) a from
      continuousAt_const.mul continuousAt_id).preimage_mem_nhds (by
      change E.target ∈ 𝓝 (a⁻¹ * a)
      rw [inv_mul_cancel]
      have h1 : E 0 = (1 : GInfinity F) := (D.chart_eq_exponential 0 D.zero_mem_source).trans D.exponential_zero
      exact E.open_target.mem_nhds (h1 ▸ E.map_source D.zero_mem_source))
  filter_upwards [hn] with g hg
  dsimp [φ]
  rw [← hD, ← D.chart_eq_exponential _ (E.map_target hg)]
  change q g = q (a * E (E.symm (a⁻¹ * g)))
  rw [E.right_inv hg, ← mul_assoc, mul_inv_cancel, one_mul]

theorem word_orbit_contDiff (f : X F ζ hζ → ℂ)
    (hf : SmoothAutomorphic F ζ hζ f) (w : List (B F)) (x : X F ζ hζ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun a : LieCoordinates F =>
      wordDerivative F ζ hζ w f
        (KPSmoothActualFlowData.rightTranslate F ζ hζ (archimedeanInsertion F ζ hζ (exponential F a)) x)) := by
  obtain ⟨C, hC⟩ := actual_archimedean_lie_data F
  letI := C
  obtain ⟨L, D, hD, hbasis, _⟩ := hC
  letI := L
  have hflow (b : B F) (t : ℝ) : D.exponential (t • D.basis b) = flow F b t := by
    rw [hD]
    apply congrArg (exponential F)
    funext c
    simp only [Pi.smul_apply, hbasis, smul_eq_mul]
    split_ifs <;> simp
  let q : List (B F) → GInfinity F → ℂ := fun u a =>
    wordDerivative F ζ hζ u f (KPSmoothActualFlowData.rightTranslate F ζ hζ (archimedeanInsertion F ζ hζ a) x)
  have hq (u : List (B F)) : ContMDiff 𝓘(ℝ, LieCoordinates F) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) (q u) := by
    induction u with
    | nil => exact smooth_orbit_contMDiff F ζ hζ D hD f hf x
    | cons b u ih =>
      convert right_derivative_smooth D (q u) ih b using 1
      funext a
      apply congrArg (fun p : ℝ → ℂ => deriv p 0)
      funext t
      dsimp [q, wordDerivative, flowDerivative]
      rw [rightTranslate_mul, ← (archimedean_insertion_properties F ζ hζ).2.1, hflow]
  have he : ContMDiff 𝓘(ℝ, LieCoordinates F) 𝓘(ℝ, LieCoordinates F) (⊤ : ℕ∞)
      (exponential F) := hD ▸ D.exponential_smooth
  exact ((hq w).comp he).contDiff

theorem word_orbit_continuous (f : X F ζ hζ → ℂ)
    (hf : SmoothAutomorphic F ζ hζ f) (w : List (B F)) (x : X F ζ hζ) :
    Continuous (fun a : GInfinity F => wordDerivative F ζ hζ w f
      (KPSmoothActualFlowData.rightTranslate F ζ hζ (archimedeanInsertion F ζ hζ a) x)) := by
  obtain ⟨C, hC⟩ := actual_archimedean_lie_data F
  letI := C
  obtain ⟨L, D, hD, hbasis, _⟩ := hC
  letI := L
  have hflow (b : B F) (t : ℝ) : D.exponential (t • D.basis b) = flow F b t := by
    rw [hD]
    apply congrArg (exponential F)
    funext c
    simp only [Pi.smul_apply, hbasis, smul_eq_mul]
    split_ifs <;> simp
  let q : List (B F) → GInfinity F → ℂ := fun u a =>
    wordDerivative F ζ hζ u f (KPSmoothActualFlowData.rightTranslate F ζ hζ (archimedeanInsertion F ζ hζ a) x)
  have hq (u : List (B F)) : ContMDiff 𝓘(ℝ, LieCoordinates F) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) (q u) := by
    induction u with
    | nil => exact smooth_orbit_contMDiff F ζ hζ D hD f hf x
    | cons b u ih =>
      convert right_derivative_smooth D (q u) ih b using 1
      funext a
      apply congrArg (fun p : ℝ → ℂ => deriv p 0)
      funext t
      dsimp [q, wordDerivative, flowDerivative]
      rw [rightTranslate_mul, ← (archimedean_insertion_properties F ζ hζ).2.1, hflow]
  exact (hq w).continuous

theorem word_hasDerivAt_flow (f : X F ζ hζ → ℂ)
    (hf : SmoothAutomorphic F ζ hζ f) (w : List (B F)) (b : B F) (x : X F ζ hζ) :
    HasDerivAt (fun t : ℝ => wordDerivative F ζ hζ w f
      (KPSmoothActualFlowData.rightTranslate F ζ hζ (archimedeanInsertion F ζ hζ (flow F b t)) x))
      (wordDerivative F ζ hζ (b :: w) f x) 0 := by
  let c : ℝ → LieCoordinates F := fun t a => if a = b then t else 0
  have hc : ContDiff ℝ (⊤ : ℕ∞) c := by
    apply contDiff_pi.mpr
    intro a
    dsimp [c]
    split_ifs <;> fun_prop
  exact ((word_orbit_contDiff F ζ hζ f hf w x).comp hc).differentiable (by simp) 0 |>.hasDerivAt

theorem word_add (f g : X F ζ hζ → ℂ)
    (hf : SmoothAutomorphic F ζ hζ f) (hg : SmoothAutomorphic F ζ hζ g)
    (w : List (B F)) :
    wordDerivative F ζ hζ w (f + g) =
      wordDerivative F ζ hζ w f + wordDerivative F ζ hζ w g := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    funext x
    change deriv _ 0 = _
    simp only [ih, Pi.add_apply]
    exact ((word_hasDerivAt_flow F ζ hζ f hf w b x).add
      (word_hasDerivAt_flow F ζ hζ g hg w b x)).deriv

theorem word_smul (c : ℂ) (f : X F ζ hζ → ℂ)
    (hf : SmoothAutomorphic F ζ hζ f) (w : List (B F)) :
    wordDerivative F ζ hζ w (c • f) = c • wordDerivative F ζ hζ w f := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    funext x
    change deriv _ 0 = _
    simp only [ih, Pi.smul_apply]
    exact ((word_hasDerivAt_flow F ζ hζ f hf w b x).const_smul c).deriv

def wordLinearMap (V : Submodule ℂ (X F ζ hζ → ℂ))
    (hV : ∀ v : V, SmoothAutomorphic F ζ hζ v.val) (w : List (B F)) :
    V →ₗ[ℂ] (X F ζ hζ → ℂ) where
  toFun v := wordDerivative F ζ hζ w v.val
  map_add' v u := word_add F ζ hζ v.val u.val (hV v) (hV u) w
  map_smul' c v := word_smul F ζ hζ c v.val (hV v) w

@[simp] theorem wordLinearMap_apply (V : Submodule ℂ (X F ζ hζ → ℂ))
    (hV : ∀ v : V, SmoothAutomorphic F ζ hζ v.val) (w : List (B F))
    (v : V) (x : X F ζ hζ) :
    wordLinearMap F ζ hζ V hV w v x = wordDerivative F ζ hζ w v.val x := rfl

end DedekindZetaZeroFree.KPMsClearedTruncationL2.ActualWordLinearity

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.RightInvariantDifferentialWords
section







noncomputable section
open scoped Classical NumberField
open Topology

namespace DedekindZetaZeroFree.KPContSectorCoveredQuotientVocabulary

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

abbrev ActualCover := KPSmoothLocalQuotientCharts.ActualCover F ζ hζ

end DedekindZetaZeroFree.KPContSectorCoveredQuotientVocabulary

namespace DedekindZetaZeroFree.KPContActualSphericalRightFieldIdentification

open KPContSectorCoveredQuotientVocabulary
variable (F : Type) [Field F] [NumberField F]

abbrev LieIndex := NumberField.InfinitePlace F × Fin 3 × Fin 2
abbrev groupDimension := Fintype.card (LieIndex F)

def lieEnumeration : Fin (groupDimension F) ≃ LieIndex F :=
  (Fintype.equivFin _).symm

variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

def actualRight (b : Fin (groupDimension F)) (f : ActualCover F ζ hζ → ℂ)
    (g : ActualCover F ζ hζ) : ℂ :=
  deriv (fun t : ℝ => f (g * KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
    (KPSmoothLocalQuotientCharts.matrixExp F
      (t • Pi.single (lieEnumeration F b) 1)))) 0

def actualRightWord : List (Fin (groupDimension F)) →
    (ActualCover F ζ hζ → ℂ) → ActualCover F ζ hζ → ℂ
  | [], f => f
  | b :: w, f => actualRight F ζ hζ b (actualRightWord w f)

end DedekindZetaZeroFree.KPContActualSphericalRightFieldIdentification

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.NativeLieWordReindexing
section







noncomputable section
namespace DedekindZetaZeroFree.KPSmoothAutomorphicEvaluation.AmbientApproximation.OrbitSmoothing.Reconstruction.LocalSobolev.Scalar.CoordinateSource
open scoped NumberField Classical Matrix.Norms.Operator
variable (F : Type) [Field F] [NumberField F]

def actualBasisReindex : (NumberField.InfinitePlace F × Fin 3 × Fin 2) ≃
    KPSmoothActualFlowData.B F :=
  Equiv.prodCongr (Equiv.refl _) finProdFinEquiv

private theorem reindex_apply (x : KPSmoothLocalQuotientCharts.Coordinates F)
    (w : NumberField.InfinitePlace F) (i : Fin 3) (j : Fin 2) :
    LocalQuotientCharts.ExponentialHaarFrame.coordinateReindex F x
      (w, finProdFinEquiv (i, j)) = x (w, i, j) := by
  change (Equiv.piCongrLeft (fun _ => ℝ)
    (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv)) x
      ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv) (w, i, j)) = _
  exact Equiv.piCongrLeft_apply_apply _ _ _ _

theorem actual_exponential_coordinate_reindex
    (x : KPSmoothLocalQuotientCharts.Coordinates F) :
    KPSmoothActualFlowData.exponential F
      (LocalQuotientCharts.ExponentialHaarFrame.coordinateReindex F x) =
      KPSmoothLocalQuotientCharts.matrixExp F x := by
  funext w
  have hM : KPSmoothActualFlowData.sl2Matrix
      (fun j => LocalQuotientCharts.ExponentialHaarFrame.coordinateReindex F x (w, j)) =
      KPSmoothLocalQuotientCharts.lieMatrix F x w := by
    have h00 := reindex_apply F x w 0 0
    have h01 := reindex_apply F x w 0 1
    have h10 := reindex_apply F x w 1 0
    have h11 := reindex_apply F x w 1 1
    have h20 := reindex_apply F x w 2 0
    have h21 := reindex_apply F x w 2 1
    norm_num [finProdFinEquiv] at h00 h01 h10 h11 h20 h21
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [KPSmoothActualFlowData.sl2Matrix, KPSmoothLocalQuotientCharts.lieMatrix,
        h00, h01, h10, h11, h20, h21, Complex.ext_iff, mul_comm]
  simp only [KPSmoothActualFlowData.exponential, KPSmoothActualFlowData.matrixExponential,
    KPSmoothLocalQuotientCharts.matrixExp, hM]

theorem actual_frame_ray_eq_flow
    (b : NumberField.InfinitePlace F × Fin 3 × Fin 2) (t : ℝ) :
    KPSmoothLocalQuotientCharts.matrixExp F (t • Pi.single b 1) =
      KPSmoothActualFlowData.flow F (actualBasisReindex F b) t := by
  rw [← actual_exponential_coordinate_reindex]
  congr 1
  funext c
  obtain ⟨c, rfl⟩ := (actualBasisReindex F).surjective c
  have hr := reindex_apply F (t • Pi.single b 1) c.1 c.2.1 c.2.2
  change LocalQuotientCharts.ExponentialHaarFrame.coordinateReindex F
    (t • Pi.single b 1) (actualBasisReindex F c) = _ at hr
  rw [hr]
  change (t • Pi.single b 1) c = if actualBasisReindex F c = actualBasisReindex F b then t else 0
  simp [Pi.single_apply, Equiv.apply_eq_iff_eq, eq_comm]

end DedekindZetaZeroFree.KPSmoothAutomorphicEvaluation.AmbientApproximation.OrbitSmoothing.Reconstruction.LocalSobolev.Scalar.CoordinateSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.SphericalHaarDisintegrationData
section








noncomputable section

open scoped Classical NumberField ENNReal NNReal

open MeasureTheory

namespace DedekindZetaZeroFree.KPMsFixedHaar

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

abbrev Level := CompactOpenLevel (KPFiniteCuspAtlas.FiniteCover F ζ hζ)

abbrev Spherical (U : Level F ζ hζ) := KPFiniteCuspAtlas.rawXU F ζ hζ U

instance (U : Level F ζ hζ) : MeasurableSpace (Spherical F ζ hζ U) := borel _

instance (U : Level F ζ hζ) : BorelSpace (Spherical F ζ hζ U) := ⟨rfl⟩

end DedekindZetaZeroFree.KPMsFixedHaar

end

section

noncomputable section
open scoped Classical NumberField ENNReal NNReal
open MeasureTheory

namespace DedekindZetaZeroFree.KPMsFixedHaar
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
    convert single_slot_mean_zero F hF w (Real.log r.val / 2) using 1 <;>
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

structure FiberKernel where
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

structure GeometricDisintegration (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : SphericalTransport F ζ hζ) extends FiberKernel A where
  radial : RadialData F ζ hζ
  beta : Measure (Omega A)
  finite_beta : IsFiniteMeasure beta
  positive_beta : beta Set.univ ≠ 0
  probability_mass : IsProbabilityMeasure (probability A beta)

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

structure RadialIntegration (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : SphericalTransport F ζ hζ) (D : GeometricDisintegration A R P) : Prop where

  cusp_integral : ∀ Y (hY : AdmissibleCutoff A Y)
      (φ : Spherical F ζ hζ U → ℝ≥0∞), Measurable φ →
    (∫⁻ x in cuspEnds A Y, φ x ∂sphericalMeasure F ζ hζ R P U) =
      D.beta Set.univ *
        ∫⁻ r : Set.Ioi Y, ∫⁻ ω, ∫⁻ x,
          φ (D.chart Y hY (x,r)) ∂D.unipotent ω ∂probability A D.beta
          ∂Measure.comap (Subtype.val : Set.Ioi Y → ℝ) radialMeasure

  shell_coefficient : ∀ Y, AdmissibleCutoff A Y →
    D.beta Set.univ = ENNReal.ofReal (2 * Y) *
      sphericalMeasure F ζ hζ R P U
        (cuspEnds A Y ∩ {x | Y < D.modulus x ∧ D.modulus x ≤ 2 * Y})
  open_positive : (sphericalMeasure F ζ hζ R P U).IsOpenPosMeasure

def kappa (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : SphericalTransport F ζ hζ) (D : GeometricDisintegration A R P) : ℝ :=
  (D.beta Set.univ).toReal

end Atlas

structure LevelCompatibility
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : SphericalTransport F ζ hζ) {V U : Level F ζ hζ}
    (h : V.toOpenSubgroup.toSubgroup ≤ U.toOpenSubgroup.toSubgroup)
    (AV : KPFiniteCuspAtlas.Atlas F ζ hζ hF V)
    (AU : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (DV : GeometricDisintegration AV R P) (DU : GeometricDisintegration AU R P) where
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
  disintegration : ∀ U, GeometricDisintegration (atlas U) R P
  compatible : ∀ V U h, Nonempty
    (LevelCompatibility F ζ hζ R P h (atlas V) (atlas U)
      (disintegration V) (disintegration U))

end DedekindZetaZeroFree.KPMsFixedHaar

end
end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Archimedean.RightLieWords
section







noncomputable section
open scoped Classical NumberField
open Topology

namespace DedekindZetaZeroFree.AdelicRightLieWords

section

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

abbrev ActualCover := KPSmoothLocalQuotientCharts.ActualCover F ζ hζ

end

open AdelicRightLieWords
variable (F : Type) [Field F] [NumberField F]

abbrev LieIndex := NumberField.InfinitePlace F × Fin 3 × Fin 2
abbrev groupDimension := Fintype.card (LieIndex F)

def lieEnumeration : Fin (groupDimension F) ≃ LieIndex F :=
  (Fintype.equivFin _).symm

variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

def actualRight (b : Fin (groupDimension F)) (f : ActualCover F ζ hζ → ℂ)
    (g : ActualCover F ζ hζ) : ℂ :=
  deriv (fun t : ℝ => f (g * KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
    (KPSmoothLocalQuotientCharts.matrixExp F
      (t • Pi.single (lieEnumeration F b) 1)))) 0

def actualRightWord : List (Fin (groupDimension F)) →
    (ActualCover F ζ hζ → ℂ) → ActualCover F ζ hζ → ℂ
  | [], f => f
  | b :: w, f => actualRight F ζ hζ b (actualRightWord w f)

end DedekindZetaZeroFree.AdelicRightLieWords

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.DerivativeWordContinuity
section








noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Classical NumberField Topology
open Filter
namespace DedekindZetaZeroFree.KPMsClearedTruncationL2.ActualWordSpatial
open KPSmoothActualFlowData
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

theorem word_right_invariant (f : X F ζ hζ → ℂ) (u : G F ζ hζ)
    (hu : ∀ a : GInfinity F, Commute (archimedeanInsertion F ζ hζ a) u)
    (hf : ∀ g : G F ζ hζ, f (Quotient.mk _ (g * u)) = f (Quotient.mk _ g))
    (w : List (B F)) (g : G F ζ hζ) :
    wordDerivative F ζ hζ w f (Quotient.mk _ (g * u)) =
      wordDerivative F ζ hζ w f (Quotient.mk _ g) := by
  induction w generalizing g with
  | nil => exact hf g
  | cons b w ih =>
    change deriv _ 0 = deriv _ 0
    apply congrArg (fun q : ℝ → ℂ => deriv q 0)
    funext t
    change wordDerivative F ζ hζ w f
      (Quotient.mk _ ((g * u) * archimedeanInsertion F ζ hζ (flow F b t))) =
      wordDerivative F ζ hζ w f
        (Quotient.mk _ (g * archimedeanInsertion F ζ hζ (flow F b t)))
    rw [mul_assoc, (hu (flow F b t)).eq.symm, ← mul_assoc]
    exact ih _

theorem word_continuous_at_finite_level
    (W : OpenSubgroup (KPSmoothLocalQuotientCharts.finiteSubgroup F ζ hζ))
    (f : X F ζ hζ → ℂ) (hf : SmoothAutomorphic F ζ hζ f)
    (hlevel : ∀ g : G F ζ hζ, ∀ u : W,
      f (Quotient.mk _ (g * (u.val : G F ζ hζ))) = f (Quotient.mk _ g))
    (w : List (B F)) : Continuous (wordDerivative F ζ hζ w f) := by
  letI : IsTopologicalGroup (G F ζ hζ) :=
    (KPCubicCoverConstruction.adelic_topological_covers F ζ hζ).2.2.2.1
  obtain ⟨e, he, _⟩ := PGLComplex.AdelicSlicesRaw.actualArchFiniteSplitting F ζ hζ
  change (GInfinity F × KPSmoothLocalQuotientCharts.finiteSubgroup F ζ hζ) ≃ₜ* G F ζ hζ at e
  change ∀ (a : GInfinity F) (k : KPSmoothLocalQuotientCharts.finiteSubgroup F ζ hζ),
    e (a,k) = archimedeanInsertion F ζ hζ a * k at he
  have hcomm (a : GInfinity F)
      (k : KPSmoothLocalQuotientCharts.finiteSubgroup F ζ hζ) :
      Commute (archimedeanInsertion F ζ hζ a) (k : G F ζ hζ) :=
    RepresentationTheory.ArchFiniteSplitting.insertion_commutes_finite F ζ hζ a k
  have hinv (g : G F ζ hζ) (u : W) :
      wordDerivative F ζ hζ w f (Quotient.mk _ (g * (u.val : G F ζ hζ))) =
        wordDerivative F ζ hζ w f (Quotient.mk _ g) :=
    word_right_invariant F ζ hζ f _ (fun a => hcomm a u.val)
      (fun g => hlevel g u) w g
  apply isQuotientMap_quotient_mk'.continuous_iff.mpr
  apply e.toHomeomorph.isQuotientMap.continuous_iff.mpr
  apply continuous_iff_continuousAt.mpr
  intro p
  rcases p with ⟨a, k⟩
  have ho := ActualWordLinearity.word_orbit_continuous F ζ hζ f hf w (Quotient.mk _ (k : G F ζ hζ))
  have hc : ContinuousAt (fun p : GInfinity F × KPSmoothLocalQuotientCharts.finiteSubgroup F ζ hζ =>
      wordDerivative F ζ hζ w f (Quotient.mk _ (archimedeanInsertion F ζ hζ p.1 * k))) (a,k) := by
    convert (ho.comp continuous_fst).continuousAt using 1
    funext p
    change wordDerivative F ζ hζ w f (Quotient.mk _ (archimedeanInsertion F ζ hζ p.1 * k)) =
      wordDerivative F ζ hζ w f (Quotient.mk _ ((k : G F ζ hζ) * archimedeanInsertion F ζ hζ p.1))
    rw [(hcomm p.1 k).eq]
  apply hc.congr_of_eventuallyEq
  have hn : ∀ᶠ p : GInfinity F × KPSmoothLocalQuotientCharts.finiteSubgroup F ζ hζ in 𝓝 (a,k),
      k⁻¹ * p.2 ∈ W :=
    (continuous_const.mul continuous_snd).continuousAt.preimage_mem_nhds (by
      change (W : Set _) ∈ 𝓝 (k⁻¹ * k)
      rw [inv_mul_cancel]
      exact W.isOpen.mem_nhds W.one_mem)
  filter_upwards [hn] with p hp
  change wordDerivative F ζ hζ w f (Quotient.mk _ (e p)) =
    wordDerivative F ζ hζ w f (Quotient.mk _ (archimedeanInsertion F ζ hζ p.1 * k))
  rcases p with ⟨b, l⟩
  rw [he]
  have h := hinv (archimedeanInsertion F ζ hζ b * k) ⟨k⁻¹ * l, hp⟩
  simpa only [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc, mul_inv_cancel_left] using h

 theorem finitePart_eq : KPGlobalTorusFunctionData.finitePart F ζ hζ =
    KPSmoothLocalQuotientCharts.finiteSubgroup F ζ hζ := by
  unfold KPGlobalTorusFunctionData.finitePart KPSmoothLocalQuotientCharts.finiteSubgroup
  congr 1
  ext x
  simp [KPSmoothLocalQuotientCharts.finiteTuples, Subgroup.mem_iInf, MonoidHom.mem_ker]

theorem word_continuous (U : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
    (f : X F ζ hζ → ℂ) (hf : SmoothAutomorphic F ζ hζ f)
    (hlevel : ∀ g : G F ζ hζ, ∀ u : KPGlobalTorusFunctionData.globalLevel F ζ hζ U,
      f (Quotient.mk _ (g * u.val)) = f (Quotient.mk _ g))
    (w : List (B F)) : Continuous (wordDerivative F ζ hζ w f) := by
  have h : ∀ g : G F ζ hζ, ∀ u : U.toOpenSubgroup,
      f (Quotient.mk _ (g * (u.val : G F ζ hζ))) = f (Quotient.mk _ g) := by
    intro g u
    exact hlevel g ⟨u.val.val, ⟨u.val, u.property, rfl⟩⟩
  clear hlevel
  revert h
  change CompactOpenLevel (KPGlobalTorusFunctionData.finitePart F ζ hζ) at U
  revert U
  rw [finitePart_eq F ζ hζ]
  intro U h
  exact word_continuous_at_finite_level F ζ hζ U.toOpenSubgroup f hf h w

end DedekindZetaZeroFree.KPMsClearedTruncationL2.ActualWordSpatial

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.RankOne.RightDerivedAction
section






noncomputable section
open MeasureTheory NumberField
open scoped Matrix BigOperators Classical InnerProductSpace
namespace DedekindZetaZeroFree.RepresentationTheory.KPSmoothCoreCasimirEnergy.InfinitesimalAction

def noncompactMatrix (j : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / (Real.sqrt 2 : ℂ)) •
    (![!![1, 0; 0, -1], !![0, 1; 1, 0],
      !![0, Complex.I; -Complex.I, 0]] j)

def compactMatrix (j : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  Complex.I • noncompactMatrix j

abbrev LocalBasis := Bool × Fin 3

def cartanMatrix (b : LocalBasis) : Matrix (Fin 2) (Fin 2) ℂ :=
  if b.1 then compactMatrix b.2 else noncompactMatrix b.2

open scoped Matrix.Norms.Operator in
private theorem matrix_path_diff (g : KPCplxCharacterHaar.ComplexGL2)
    (M : Matrix (Fin 2) (Fin 2) ℂ) :
    ∀ i j, DifferentiableAt ℝ (fun t : ℝ => ((g : Matrix (Fin 2) (Fin 2) ℂ) * NormedSpace.exp ((t : ℂ) • M)) i j) 0 := by
  have hmat : DifferentiableAt ℝ (fun t : ℝ => (g : Matrix (Fin 2) (Fin 2) ℂ) * NormedSpace.exp ((t : ℂ) • M)) 0 := by
    exact (differentiableAt_const _).mul ((differentiable_exp_smul_const ℂ M).differentiableAt.restrictScalars ℝ |>.comp 0 Complex.ofRealCLM.differentiableAt)
  intro i j
  exact (ContinuousLinearMap.proj j).differentiableAt.comp 0
    ((ContinuousLinearMap.proj i).differentiableAt.comp 0 hmat)
open scoped Matrix.Norms.Elementwise in
private theorem local_path_differentiable (s : ℝ) (f : KPCplxPrincipalSeriesCharts.PrincipalSeries s) (g : KPCplxCharacterHaar.ComplexGL2)
    (M : Matrix (Fin 2) (Fin 2) ℂ) :
    DifferentiableAt ℝ (fun t : ℝ => f (g * KPSmoothActualFlowData.matrixExponential ((t : ℂ) • M))) 0 := by
  have hf := ((KPCplxPrincipalSeriesCharts.principalSeries_mem_iff s f.val).mp f.property).2
  have hmat : DifferentiableAt ℝ (fun t : ℝ => (g : Matrix (Fin 2) (Fin 2) ℂ) * NormedSpace.exp ((t : ℂ) • M)) 0 :=
    differentiableAt_pi.mpr (fun i => differentiableAt_pi.mpr (matrix_path_diff g M i))
  have hdet : ((g : Matrix (Fin 2) (Fin 2) ℂ) * NormedSpace.exp (((0 : ℝ) : ℂ) • M)).det ≠ 0 := by
    simpa using Matrix.GeneralLinearGroup.det_ne_zero g
  have hcont : Continuous (fun m : Matrix (Fin 2) (Fin 2) ℂ => m.det) := by fun_prop
  have hh := (hf.differentiableOn (by simp)).differentiableAt
    ((isOpen_ne.preimage hcont).mem_nhds hdet)
  have hc := hh.comp 0 hmat
  convert hc using 1
  funext t
  have hu := Matrix.GeneralLinearGroup.det_ne_zero (g * KPSmoothActualFlowData.matrixExponential ((t : ℂ) • M))
  have he : ((g * KPSmoothActualFlowData.matrixExponential ((t : ℂ) • M)) : Matrix (Fin 2) (Fin 2) ℂ) =
      (g : Matrix (Fin 2) (Fin 2) ℂ) * NormedSpace.exp ((t : ℂ) • M) := by
    congr 1
  dsimp only [Function.comp_def]
  rw [← he]
  unfold KPCplxPrincipalSeriesCharts.matrixFunction
  rw [dif_pos (show ((g : Matrix (Fin 2) (Fin 2) ℂ) *
    (KPSmoothActualFlowData.matrixExponential ((t : ℂ) • M) : Matrix (Fin 2) (Fin 2) ℂ)).det ≠ 0 from by
      simpa only [Units.val_mul] using hu)]
  apply congrArg f.val
  apply Units.ext
  rfl

open scoped Matrix.Norms.Operator in
private theorem matrix_path_hasDeriv_components (g : KPCplxCharacterHaar.ComplexGL2)
    (M : Matrix (Fin 2) (Fin 2) ℂ) :
    ∀ i j, HasDerivAt (fun t : ℝ => ((g : Matrix (Fin 2) (Fin 2) ℂ) * NormedSpace.exp ((t : ℂ) • M)) i j) (((g : Matrix (Fin 2) (Fin 2) ℂ) * M) i j) 0 := by
  have h := ((hasDerivAt_exp_smul_const (𝕂 := ℂ) M ((0 : ℝ) : ℂ)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt (f := fun t : ℝ => (t : ℂ)) 0 Complex.ofRealCLM.hasDerivAt
  have hmat := h.const_mul (g : Matrix (Fin 2) (Fin 2) ℂ)
  simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, ContinuousLinearMap.coe_restrictScalars, ContinuousLinearMap.toSpanSingleton_apply, one_smul, zero_smul, NormedSpace.exp_zero, mul_one, one_mul] at hmat
  intro i j
  have hi := (ContinuousLinearMap.proj i : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] Fin 2 → ℂ).hasFDerivAt.comp_hasDerivAt 0 hmat
  have hj := (ContinuousLinearMap.proj j : (Fin 2 → ℂ) →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt 0 hi
  change HasDerivAt (fun t : ℝ => ((g : Matrix (Fin 2) (Fin 2) ℂ) * NormedSpace.exp ((t : ℂ) • M)) i j)
    (((g : Matrix (Fin 2) (Fin 2) ℂ) *
      (ContinuousLinearMap.restrictScalars ℝ (ContinuousLinearMap.toSpanSingleton ℂ (NormedSpace.exp (((0 : ℝ) : ℂ) • M) * M))) 1) i j) 0 at hj
  simpa using hj

open scoped Matrix.Norms.Elementwise in
private theorem raw_derivative_eq (s : ℝ) (f : KPCplxPrincipalSeriesCharts.PrincipalSeries s)
    (g : KPCplxCharacterHaar.ComplexGL2) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    deriv (fun t : ℝ => f (g * KPSmoothActualFlowData.matrixExponential ((t : ℂ) • M))) 0 =
      fderiv ℝ (KPCplxPrincipalSeriesCharts.matrixFunction f.val) (g : Matrix (Fin 2) (Fin 2) ℂ)
        ((g : Matrix (Fin 2) (Fin 2) ℂ) * M) := by
  have hf := ((KPCplxPrincipalSeriesCharts.principalSeries_mem_iff s f.val).mp f.property).2
  have hmat : HasDerivAt (fun t : ℝ => (g : Matrix (Fin 2) (Fin 2) ℂ) * NormedSpace.exp ((t : ℂ) • M))
      ((g : Matrix (Fin 2) (Fin 2) ℂ) * M) 0 :=
    hasDerivAt_pi.mpr (fun i => hasDerivAt_pi.mpr (matrix_path_hasDeriv_components g M i))
  have hcont : Continuous (fun m : Matrix (Fin 2) (Fin 2) ℂ => m.det) := by fun_prop
  have hh := (hf.differentiableOn (by simp)).differentiableAt
    ((isOpen_ne.preimage hcont).mem_nhds (Matrix.GeneralLinearGroup.det_ne_zero g))
  have hc := hh.hasFDerivAt.comp_hasDerivAt_of_eq 0 hmat (by simp)
  have heq : (fun t : ℝ => f (g * KPSmoothActualFlowData.matrixExponential ((t : ℂ) • M))) =
      KPCplxPrincipalSeriesCharts.matrixFunction f.val ∘ (fun t : ℝ => (g : Matrix (Fin 2) (Fin 2) ℂ) * NormedSpace.exp ((t : ℂ) • M)) := by
    funext t
    have hu := Matrix.GeneralLinearGroup.det_ne_zero (g * KPSmoothActualFlowData.matrixExponential ((t : ℂ) • M))
    have he : ((g * KPSmoothActualFlowData.matrixExponential ((t : ℂ) • M)) : Matrix (Fin 2) (Fin 2) ℂ) =
        (g : Matrix (Fin 2) (Fin 2) ℂ) * NormedSpace.exp ((t : ℂ) • M) := by congr 1
    dsimp only [Function.comp_def]
    rw [← he]
    unfold KPCplxPrincipalSeriesCharts.matrixFunction
    rw [dif_pos (show ((g : Matrix (Fin 2) (Fin 2) ℂ) *
      (KPSmoothActualFlowData.matrixExponential ((t : ℂ) • M) : Matrix (Fin 2) (Fin 2) ℂ)).det ≠ 0 from by
        simpa only [Units.val_mul] using hu)]
    apply congrArg f.val
    apply Units.ext
    rfl
  rw [heq]
  exact hc.deriv

open scoped Matrix.Norms.Elementwise in
 theorem local_derivative_mem (s : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ) (f : KPCplxPrincipalSeriesCharts.PrincipalSeries s) :
    (fun g => deriv (fun t : ℝ => f (g * KPSmoothActualFlowData.matrixExponential ((t : ℂ) • M))) 0) ∈ KPCplxPrincipalSeriesCharts.principalSeriesSubmodule s := by
  apply (KPCplxPrincipalSeriesCharts.principalSeries_mem_iff s _).mpr
  constructor
  · intro a d b g
    have he : (fun t : ℝ => f (KPCplxPrincipalSeriesCharts.upperTriangular a d b * g * KPSmoothActualFlowData.matrixExponential ((t : ℂ) • M))) =
        (fun t : ℝ => (KPCplxPrincipalSeriesCharts.inductionWeight s a d : ℂ) • f (g * KPSmoothActualFlowData.matrixExponential ((t : ℂ) • M))) := by
      funext t
      rw [mul_assoc]
      exact f.property.1 a d b _
    dsimp only
    rw [he]
    exact deriv_const_smul (KPCplxPrincipalSeriesCharts.inductionWeight s a d : ℂ)
      (f := fun t : ℝ => f (g * KPSmoothActualFlowData.matrixExponential ((t : ℂ) • M))) (local_path_differentiable s f g M)
  · have hf := ((KPCplxPrincipalSeriesCharts.principalSeries_mem_iff s f.val).mp f.property).2
    have hcont : Continuous (fun m : Matrix (Fin 2) (Fin 2) ℂ => m.det) := by fun_prop
    have hs : IsOpen {m : Matrix (Fin 2) (Fin 2) ℂ | m.det ≠ 0} := isOpen_ne.preimage hcont
    have hd := hf.fderiv_of_isOpen hs (m := (⊤ : ℕ∞)) (by simp)
    have hm : ContDiff ℝ (⊤ : ℕ∞) (fun m : Matrix (Fin 2) (Fin 2) ℂ => m * M) := by
      change ContDiff ℝ (⊤ : ℕ∞) (fun m : Matrix (Fin 2) (Fin 2) ℂ => fun i j => ∑ k, m i k * M k j)
      fun_prop
    apply (hd.clm_apply hm.contDiffOn).congr
    intro m hm
    unfold KPCplxPrincipalSeriesCharts.matrixFunction
    rw [dif_pos (show m.det ≠ 0 from hm)]
    exact raw_derivative_eq s f (Matrix.GeneralLinearGroup.mkOfDetNeZero m hm) M

 def rightDerivative (s : ℝ) (X : Matrix (Fin 2) (Fin 2) ℂ)
    (f : KPCplxPrincipalSeriesCharts.PrincipalSeries s) :
    KPCplxPrincipalSeriesCharts.PrincipalSeries s :=
  ⟨fun g => deriv (fun t : ℝ =>
      f (g * KPSmoothActualFlowData.matrixExponential ((t : ℂ) • X))) 0,
    local_derivative_mem s X f⟩

private theorem rightDerivative_add (s : ℝ) (X : Matrix (Fin 2) (Fin 2) ℂ)
    (f h : KPCplxPrincipalSeriesCharts.PrincipalSeries s) :
    rightDerivative s X (f + h) = rightDerivative s X f + rightDerivative s X h := by
  apply Subtype.ext
  funext g
  have hfh : (fun t : ℝ => (f + h) (g * KPSmoothActualFlowData.matrixExponential ((t : ℂ) • X))) =
      (fun t : ℝ => f (g * KPSmoothActualFlowData.matrixExponential ((t : ℂ) • X))) +
        (fun t : ℝ => h (g * KPSmoothActualFlowData.matrixExponential ((t : ℂ) • X))) := by
    funext t
    rfl
  show deriv (fun t : ℝ =>
      (f + h) (g * KPSmoothActualFlowData.matrixExponential ((t : ℂ) • X))) 0 =
    deriv (fun t : ℝ =>
      f (g * KPSmoothActualFlowData.matrixExponential ((t : ℂ) • X))) 0 +
    deriv (fun t : ℝ =>
      h (g * KPSmoothActualFlowData.matrixExponential ((t : ℂ) • X))) 0
  rw [hfh]
  exact deriv_add (local_path_differentiable s f g X) (local_path_differentiable s h g X)

private theorem rightDerivative_smul (s : ℝ) (X : Matrix (Fin 2) (Fin 2) ℂ) (a : ℂ)
    (f : KPCplxPrincipalSeriesCharts.PrincipalSeries s) :
    rightDerivative s X (a • f) = a • rightDerivative s X f := by
  apply Subtype.ext
  funext g
  have hsf : (fun t : ℝ => (a • f) (g * KPSmoothActualFlowData.matrixExponential ((t : ℂ) • X))) =
      (fun t : ℝ => a • f (g * KPSmoothActualFlowData.matrixExponential ((t : ℂ) • X))) := by
    funext t
    rfl
  show deriv (fun t : ℝ =>
      (a • f) (g * KPSmoothActualFlowData.matrixExponential ((t : ℂ) • X))) 0 =
    a • deriv (fun t : ℝ =>
      f (g * KPSmoothActualFlowData.matrixExponential ((t : ℂ) • X))) 0
  rw [hsf]
  exact deriv_const_smul a (local_path_differentiable s f g X)

theorem right_derivative_linear_exists (s : ℝ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ D : KPCplxPrincipalSeriesCharts.PrincipalSeries s →ₗ[ℂ]
        KPCplxPrincipalSeriesCharts.PrincipalSeries s,
      ∀ f g, D f g = deriv (fun t : ℝ =>
        f (g * KPSmoothActualFlowData.matrixExponential ((t : ℂ) • X))) 0 := by
  let D : KPCplxPrincipalSeriesCharts.PrincipalSeries s →ₗ[ℂ]
      KPCplxPrincipalSeriesCharts.PrincipalSeries s :=
    { toFun := rightDerivative s X
      map_add' := rightDerivative_add s X
      map_smul' := rightDerivative_smul s X }
  exact ⟨D, fun f g => rfl⟩

def rightDerivativeLinear (s : ℝ) (X : Matrix (Fin 2) (Fin 2) ℂ) :=
  (right_derivative_linear_exists s X).choose

theorem rightDerivativeLinear_apply (s : ℝ) (X : Matrix (Fin 2) (Fin 2) ℂ)
    (f : KPCplxPrincipalSeriesCharts.PrincipalSeries s) (g) :
    rightDerivativeLinear s X f g = deriv (fun t : ℝ =>
      f (g * KPSmoothActualFlowData.matrixExponential ((t : ℂ) • X))) 0 :=
  (right_derivative_linear_exists s X).choose_spec f g

theorem right_derivative_mem (s : ℝ) (X : Matrix (Fin 2) (Fin 2) ℂ)
    (f : KPCplxPrincipalSeriesCharts.PrincipalSeries s) :
    (fun g => deriv (fun t : ℝ =>
      f (g * KPSmoothActualFlowData.matrixExponential ((t : ℂ) • X))) 0) ∈
      KPCplxPrincipalSeriesCharts.principalSeriesSubmodule s := by
  have he : (fun g => deriv (fun t : ℝ =>
      f (g * KPSmoothActualFlowData.matrixExponential ((t : ℂ) • X))) 0) =
      (rightDerivativeLinear s X f).val := by
    funext g
    exact (rightDerivativeLinear_apply s X f g).symm
  rw [he]
  exact (rightDerivativeLinear s X f).property

def localDerivative (s : ℝ) (b : LocalBasis)
    (f : KPCplxPrincipalSeriesCharts.PrincipalSeries s) :
    KPCplxPrincipalSeriesCharts.PrincipalSeries s :=
  ⟨fun g => deriv (fun t : ℝ =>
    f (g * KPSmoothActualFlowData.matrixExponential
      ((t : ℂ) • cartanMatrix b))) 0, by
      exact right_derivative_mem s (cartanMatrix b) f⟩

end DedekindZetaZeroFree.RepresentationTheory.KPSmoothCoreCasimirEnergy.InfinitesimalAction

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.TensorWords.MatrixWords
section






noncomputable section
open scoped Classical Topology BigOperators
namespace DedekindZetaZeroFree.FourierContinuation.ResidualPrincipalSlices
open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {ι : Type} [Fintype ι] [DecidableEq ι]
abbrev MatrixLetter (ι : Type) := ι × Matrix (Fin 2) (Fin 2) ℂ

def slotWords (i : ι) : List (MatrixLetter ι) → List (Matrix (Fin 2) (Fin 2) ℂ)
  | [] => []
  | b::w => if b.1 = i then b.2 :: slotWords i w else slotWords i w

def tupleWord : List (MatrixLetter ι) → ((ι → ComplexGL2) → ℂ) → (ι → ComplexGL2) → ℂ
  | [],f => f
  | b::w,f => fun a => deriv (fun t : ℝ => tupleWord w f
      (Function.update a b.1 (a b.1 * KPSmoothActualFlowData.matrixExponential ((t : ℂ) • b.2)))) 0

end DedekindZetaZeroFree.FourierContinuation.ResidualPrincipalSlices

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.LocalCharts.CompactLiftL2Bounds
section






noncomputable section
open MeasureTheory
open scoped ENNReal Pointwise
namespace DedekindZetaZeroFree.KPSmoothAutomorphicEvaluation.OrbitTubeComparison

theorem compact_orbit_count_bound {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G]
    (Γ : Subgroup G) (hΓ : IsClosed (Γ : Set G)) (dΓ : IsDiscrete (Γ : Set G))
    (C : Set G) (hC : IsCompact C) :
    ∃ N : ℕ, ∀ x : G, ∀ S : Finset Γ,
      (∀ γ ∈ S, (γ : G) * x ∈ C) → S.card ≤ N := by
  classical
  let T := (Γ : Set G) ∩ (C * C⁻¹)
  have hT : T.Finite := ((hC.mul hC.inv).inter_left hΓ).finite
    (dΓ.mono Set.inter_subset_left)
  refine ⟨hT.toFinset.card, ?_⟩
  intro x S hS
  by_cases hne : S.Nonempty
  · obtain ⟨γ₀, hγ₀⟩ := hne
    let j : Γ → G := fun γ => (γ : G) * (γ₀ : G)⁻¹
    have hj : Function.Injective j := by
      intro a b h
      apply Subtype.ext
      exact mul_right_cancel h
    have hjT : ∀ γ ∈ S, j γ ∈ hT.toFinset := by
      intro γ hγ
      rw [hT.mem_toFinset]
      refine ⟨Γ.mul_mem γ.property (Γ.inv_mem γ₀.property), ?_⟩
      apply Set.mem_mul.mpr
      refine ⟨(γ : G) * x, hS γ hγ, ((γ₀ : G) * x)⁻¹, ?_, ?_⟩
      · simpa only [Set.mem_inv, inv_inv] using hS γ₀ hγ₀
      · simp [j, mul_assoc]
    exact Finset.card_le_card_of_injOn j hjT (hj.injOn)
  · simp_all

theorem compact_orbit_indicator_bound {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G]
    (Γ : Subgroup G) (hΓ : IsClosed (Γ : Set G)) (dΓ : IsDiscrete (Γ : Set G))
    (C : Set G) (hC : IsCompact C) :
    ∃ N : ℕ, ∀ x : G,
      (∑' γ : Γ, C.indicator (fun _ => (1 : ℝ≥0∞)) ((γ : G) * x)) ≤ N := by
  classical
  obtain ⟨N, hN⟩ := compact_orbit_count_bound Γ hΓ dΓ C hC
  refine ⟨N, ?_⟩
  intro x
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro S
  let S' : Finset Γ := S.filter (fun γ => (γ : G) * x ∈ C)
  have hc : S'.card ≤ N := hN x S' (by
    intro γ hγ
    exact (Finset.mem_filter.mp hγ).2)
  calc
    (∑ γ ∈ S, C.indicator (fun _ => (1 : ℝ≥0∞)) ((γ : G) * x)) =
        (S'.card : ℝ≥0∞) := by
      simp [S', Set.indicator, Finset.sum_boole]
    _ ≤ N := by exact_mod_cast hc

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

end DedekindZetaZeroFree.KPSmoothAutomorphicEvaluation.OrbitTubeComparison

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.NormalizedPauliFlows
section






section

noncomputable section
namespace DedekindZetaZeroFree.RepresentationTheory.KPSmoothCoreCasimirEnergy.NoncompactAction.MatrixPaths
open KPCplxCharacterHaar KPCplxIntertwinerEigenvalues
open scoped Matrix Matrix.Norms.Elementwise

def rawRowNormSq (m : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  ‖m 1 0‖ ^ 2 + ‖m 1 1‖ ^ 2

 def liftRowSU2 (a b : ℂ) (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) : ComplexSU2 :=
  ⟨!![star b, -star a; a, b], by
    have h' : ‖b‖ ^ 2 + ‖a‖ ^ 2 = 1 := by linarith
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply,
          Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
          ← Complex.ofReal_add, h, h', mul_comm]
    · simp [Matrix.det_fin_two, Complex.star_def, Complex.mul_conj',
        mul_comm, ← Complex.ofReal_pow, ← Complex.ofReal_add, h, h']⟩

end DedekindZetaZeroFree.RepresentationTheory.KPSmoothCoreCasimirEnergy.NoncompactAction.MatrixPaths

end

end

section

noncomputable section
open scoped BigOperators
namespace DedekindZetaZeroFree.RepresentationTheory.KPSmoothCoreCasimirEnergy.NoncompactAction.PolynomialDerivatives

open KPCplxIntertwinerEigenvalues

open KPCplxCharacterHaar
open scoped Matrix Matrix.Norms.Elementwise
def normalizedNoncompactRowNormSq (m : (Matrix (Fin 2) (Fin 2) ℂ)) : ℝ := ‖m 1 0‖ ^ 2 + ‖m 1 1‖ ^ 2

open KPCplxPrincipalSeriesCharts
theorem normalizedNoncompactRowNormSq_pos (g : ComplexGL2) : 0 < normalizedNoncompactRowNormSq g := by
  have hn : 0 ≤ normalizedNoncompactRowNormSq g := by unfold normalizedNoncompactRowNormSq; positivity
  by_contra hp
  have hz : normalizedNoncompactRowNormSq g = 0 := le_antisymm (le_of_not_gt hp) hn
  have h0 : (g : (Matrix (Fin 2) (Fin 2) ℂ)) 1 0 = 0 := by
    have : ‖(g : (Matrix (Fin 2) (Fin 2) ℂ)) 1 0‖ ^ 2 = 0 := by
      unfold normalizedNoncompactRowNormSq at hz; nlinarith [sq_nonneg ‖(g : (Matrix (Fin 2) (Fin 2) ℂ)) 1 1‖]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
  have h1 : (g : (Matrix (Fin 2) (Fin 2) ℂ)) 1 1 = 0 := by
    have : ‖(g : (Matrix (Fin 2) (Fin 2) ℂ)) 1 1‖ ^ 2 = 0 := by
      unfold normalizedNoncompactRowNormSq at hz; nlinarith [sq_nonneg ‖(g : (Matrix (Fin 2) (Fin 2) ℂ)) 1 0‖]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
  have hd := Matrix.GeneralLinearGroup.det_ne_zero g
  exact hd (by simp [Matrix.det_fin_two, h0, h1])
 def noncompactRowSU2 (a b : ℂ) (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) : ComplexSU2 :=
  ⟨!![star b, -star a; a, b], by
    have h' : ‖b‖ ^ 2 + ‖a‖ ^ 2 = 1 := by linarith
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply,
          Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
          ← Complex.ofReal_add, h, h', mul_comm]
    · simp [Matrix.det_fin_two, Complex.star_def, Complex.mul_conj',
        mul_comm, ← Complex.ofReal_pow, ← Complex.ofReal_add, h, h']⟩
def noncompactNormalizedSU2 (g : ComplexGL2) : ComplexSU2 :=
  noncompactRowSU2 ((g : (Matrix (Fin 2) (Fin 2) ℂ)) 1 0 / Real.sqrt (normalizedNoncompactRowNormSq g))
    ((g : (Matrix (Fin 2) (Fin 2) ℂ)) 1 1 / Real.sqrt (normalizedNoncompactRowNormSq g)) (by
      have hp := normalizedNoncompactRowNormSq_pos g
      simp only [norm_div, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow]
      rw [Real.sq_sqrt hp.le, ← add_div]
      exact div_self hp.ne')

theorem noncompactNormalizedSU2_factor (g : ComplexGL2) :
    ∃ (a d : ℂˣ) (b : ℂ), g = upperTriangular a d b * complexSU2Embedding (noncompactNormalizedSU2 g) := by
  let r : ℝ := Real.sqrt (normalizedNoncompactRowNormSq g)
  have hr : 0 < r := Real.sqrt_pos.mpr (normalizedNoncompactRowNormSq_pos g)
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hr2 : (r : ℂ)^2 = (g : (Matrix (Fin 2) (Fin 2) ℂ)) 1 0 * star ((g : (Matrix (Fin 2) (Fin 2) ℂ)) 1 0) +
      (g : (Matrix (Fin 2) (Fin 2) ℂ)) 1 1 * star ((g : (Matrix (Fin 2) (Fin 2) ℂ)) 1 1) := by
    simp only [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_add]
    congr 1
    exact Real.sq_sqrt (normalizedNoncompactRowNormSq_pos g).le
  let d : ℂˣ := Units.mk0 (r : ℂ) hrc
  let a : ℂˣ := Matrix.GeneralLinearGroup.det g / d
  let b := ((g : (Matrix (Fin 2) (Fin 2) ℂ)) 0 0 * star ((g : (Matrix (Fin 2) (Fin 2) ℂ)) 1 0) + (g : (Matrix (Fin 2) (Fin 2) ℂ)) 0 1 * star ((g : (Matrix (Fin 2) (Fin 2) ℂ)) 1 1)) / r
  refine ⟨a, d, b, ?_⟩
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  change (g : (Matrix (Fin 2) (Fin 2) ℂ)) i j = ((!![(a : ℂ), b; 0, (d : ℂ)] : (Matrix (Fin 2) (Fin 2) ℂ)) * (noncompactNormalizedSU2 g : (Matrix (Fin 2) (Fin 2) ℂ))) i j
  fin_cases i <;> fin_cases j <;>
    simp [noncompactNormalizedSU2, noncompactRowSU2,
      Matrix.mul_apply, Fin.sum_univ_two, a, d, b,
      Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, map_div₀, r]
  all_goals rw [show Real.sqrt (normalizedNoncompactRowNormSq g) = r from rfl]
  all_goals field_simp [hrc]
  all_goals simp only [Complex.star_def] at hr2
  · linear_combination (g : (Matrix (Fin 2) (Fin 2) ℂ)) 0 0 * hr2
  · linear_combination (g : (Matrix (Fin 2) (Fin 2) ℂ)) 0 1 * hr2
end DedekindZetaZeroFree.RepresentationTheory.KPSmoothCoreCasimirEnergy.NoncompactAction.PolynomialDerivatives

end

end

section

noncomputable section
namespace DedekindZetaZeroFree.RepresentationTheory.KPSmoothCoreCasimirEnergy.NoncompactAction.MatrixPaths
open KPCplxCharacterHaar KPCplxIntertwinerEigenvalues
open DedekindZetaZeroFree.RepresentationTheory.KPSmoothCoreCasimirEnergy.InfinitesimalAction
open scoped Matrix Matrix.Norms.Elementwise

def rawNormalizedSphereCoordinate (m : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin 3) : ℂ :=
  (![ (2 * (m 1 0 * star (m 1 1)).re : ℝ),
    (2 * (m 1 0 * star (m 1 1)).im : ℝ),
    (‖m 1 0‖ ^ 2 - ‖m 1 1‖ ^ 2 : ℝ)] i : ℂ) / (rawRowNormSq m : ℂ)

def rawNoncompactPath (j : Fin 3) (k : ComplexSU2) (t : ℝ) : ComplexGL2 :=
  complexSU2Embedding k *
    KPSmoothActualFlowData.matrixExponential ((t : ℂ) • cartanMatrix (false, j))

def rawAxis (j : Fin 3) : Fin 3 := ![2, 0, 1] j

def rawCoefficient (j : Fin 3) : ℂ :=
  ![(Real.sqrt 2 : ℂ), (Real.sqrt 2 : ℂ), -(Real.sqrt 2 : ℂ)] j

private theorem rawRowNormSq_pos (g : ComplexGL2) : 0 < rawRowNormSq g := by
  have hn : 0 ≤ rawRowNormSq g := by unfold rawRowNormSq; positivity
  by_contra hp
  have hz : rawRowNormSq g = 0 := le_antisymm (le_of_not_gt hp) hn
  have h0 : (g : (Matrix (Fin 2) (Fin 2) ℂ)) 1 0 = 0 := by
    have : ‖(g : (Matrix (Fin 2) (Fin 2) ℂ)) 1 0‖ ^ 2 = 0 := by
      unfold rawRowNormSq at hz; nlinarith [sq_nonneg ‖(g : (Matrix (Fin 2) (Fin 2) ℂ)) 1 1‖]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
  have h1 : (g : (Matrix (Fin 2) (Fin 2) ℂ)) 1 1 = 0 := by
    have : ‖(g : (Matrix (Fin 2) (Fin 2) ℂ)) 1 1‖ ^ 2 = 0 := by
      unfold rawRowNormSq at hz; nlinarith [sq_nonneg ‖(g : (Matrix (Fin 2) (Fin 2) ℂ)) 1 0‖]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
  have hd := Matrix.GeneralLinearGroup.det_ne_zero g
  exact hd (by simp [Matrix.det_fin_two, h0, h1])

private def liftSU2 (g : ComplexGL2) : ComplexSU2 :=
  liftRowSU2 ((g : (Matrix (Fin 2) (Fin 2) ℂ)) 1 0 / Real.sqrt (rawRowNormSq g))
    ((g : (Matrix (Fin 2) (Fin 2) ℂ)) 1 1 / Real.sqrt (rawRowNormSq g)) (by
      have hp := rawRowNormSq_pos g
      simp only [norm_div, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow]
      rw [Real.sq_sqrt hp.le, ← add_div]
      exact div_self hp.ne')
private theorem liftSU2_coordinate (g : ComplexGL2) :
    compactSphereCoordinate (liftSU2 g) = rawNormalizedSphereCoordinate g := by
  have hp := rawRowNormSq_pos g
  have hr : (Real.sqrt (rawRowNormSq g) : ℂ) ^ 2 = (rawRowNormSq g : ℂ) := by
    exact_mod_cast Real.sq_sqrt hp.le
  ext i
  fin_cases i <;>
    simp [compactSphereCoordinate, rawNormalizedSphereCoordinate, liftSU2,
      liftRowSU2, map_div₀, Complex.star_def, Complex.mul_re, Complex.mul_im, norm_div,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt hp.le]
  all_goals push_cast
  all_goals field_simp [Complex.ofReal_ne_zero.mpr hp.ne', Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne']
  all_goals rw [hr]
  all_goals ring

open scoped Matrix.Norms.Operator in
private theorem exp_components (M : Matrix (Fin 2) (Fin 2) ℂ) (t : ℝ) (i j : Fin 2) :
    HasDerivAt (fun u : ℝ => (NormedSpace.exp ((u : ℂ) • M)) i j)
      ((NormedSpace.exp ((t : ℂ) • M) * M) i j) t := by
  have h := ((hasDerivAt_exp_smul_const (𝕂 := ℂ) M (t : ℂ)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt (f := fun u : ℝ => (u : ℂ)) t Complex.ofRealCLM.hasDerivAt
  have hi := (ContinuousLinearMap.proj i : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] Fin 2 → ℂ).hasFDerivAt.comp_hasDerivAt t h
  have hj := (ContinuousLinearMap.proj j : (Fin 2 → ℂ) →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt t hi
  change HasDerivAt (fun u : ℝ => NormedSpace.exp ((u : ℂ) • M) i j)
    (((ContinuousLinearMap.restrictScalars ℝ (ContinuousLinearMap.toSpanSingleton ℂ
      (NormedSpace.exp ((t : ℂ) • M) * M))) 1) i j) t at hj
  simpa using hj
open scoped Matrix.Norms.Operator in
private theorem pauli_exp_det (j : Fin 3) (t : ℝ) :
    (NormedSpace.exp ((t : ℂ) • noncompactMatrix j)).det = 1 := by
  let m := fun u : ℝ => NormedSpace.exp ((u : ℂ) • noncompactMatrix j)
  have hd : ∀ u, HasDerivAt (fun u => (m u).det) 0 u := by
    intro u
    have h := ((exp_components (noncompactMatrix j) u 0 0).mul
      (exp_components (noncompactMatrix j) u 1 1)).sub
      ((exp_components (noncompactMatrix j) u 0 1).mul
      (exp_components (noncompactMatrix j) u 1 0))
    convert h using 1
    · funext u; simp [m, Matrix.det_fin_two]
    · fin_cases j <;> simp [noncompactMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hc := is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt) (fun u => (hd u).deriv) t 0
  simpa [m] using hc

open KPCplxPrincipalSeriesCharts
private theorem lift_section (g : ComplexGL2) (hdet : (g : Matrix (Fin 2) (Fin 2) ℂ).det = 1)
    (s : ℝ) (f : KPCplxPrincipalSeriesCharts.PrincipalSeries s) :
    f g = ((rawRowNormSq g).rpow (-(1 + 2 * s)) : ℂ) * f (complexSU2Embedding (liftSU2 g)) := by
  let r : ℝ := Real.sqrt (rawRowNormSq g)
  have hr : 0 < r := Real.sqrt_pos.mpr (rawRowNormSq_pos g)
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hr2 : (r : ℂ)^2 = (g : (Matrix (Fin 2) (Fin 2) ℂ)) 1 0 * star ((g : (Matrix (Fin 2) (Fin 2) ℂ)) 1 0) +
      (g : (Matrix (Fin 2) (Fin 2) ℂ)) 1 1 * star ((g : (Matrix (Fin 2) (Fin 2) ℂ)) 1 1) := by
    simp only [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_add]
    congr 1
    exact Real.sq_sqrt (rawRowNormSq_pos g).le
  let d : ℂˣ := Units.mk0 (r : ℂ) hrc
  let a : ℂˣ := Matrix.GeneralLinearGroup.det g / d
  let b := ((g : (Matrix (Fin 2) (Fin 2) ℂ)) 0 0 * star ((g : (Matrix (Fin 2) (Fin 2) ℂ)) 1 0) + (g : (Matrix (Fin 2) (Fin 2) ℂ)) 0 1 * star ((g : (Matrix (Fin 2) (Fin 2) ℂ)) 1 1)) / r
  have hf : g = upperTriangular a d b * complexSU2Embedding (liftSU2 g) := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    change (g : (Matrix (Fin 2) (Fin 2) ℂ)) i j = ((!![(a : ℂ), b; 0, (d : ℂ)] : (Matrix (Fin 2) (Fin 2) ℂ)) * (liftSU2 g : (Matrix (Fin 2) (Fin 2) ℂ))) i j
    fin_cases i <;> fin_cases j <;>
      simp [liftSU2, liftRowSU2,
        Matrix.mul_apply, Fin.sum_univ_two, a, d, b,
        Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, map_div₀, r]
    all_goals rw [show Real.sqrt (rawRowNormSq g) = r from rfl]
    all_goals field_simp [hrc]
    all_goals simp only [Complex.star_def] at hr2
    · linear_combination (g : (Matrix (Fin 2) (Fin 2) ℂ)) 0 0 * hr2
    · linear_combination (g : (Matrix (Fin 2) (Fin 2) ℂ)) 0 1 * hr2
  calc
    f g = (inductionWeight s a d : ℂ) * f (complexSU2Embedding (liftSU2 g)) := by
      conv_lhs => rw [hf, f.property.1]
    _ = _ := ?_
  congr 1
  apply congrArg Complex.ofReal
  unfold inductionWeight complexAbs
  have ha : (a : ℂ) = 1 / (r : ℂ) := by
    simp [a, d, Matrix.GeneralLinearGroup.val_det_apply, hdet]
  rw [ha]
  simp only [d, Units.val_mk0, norm_div, norm_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hr]
  have hr2 : r ^ 2 = rawRowNormSq g := Real.sq_sqrt (rawRowNormSq_pos g).le
  rw [div_div, ← pow_two, hr2]
  change ((1 / rawRowNormSq g) ^ 2) ^ (1 / 2 + s) = (rawRowNormSq g) ^ (-(1 + 2 * s))
  rw [← Real.rpow_natCast_mul (one_div_nonneg.mpr (rawRowNormSq_pos g).le) 2]
  simp only [one_div]
  rw [← Real.rpow_neg_eq_inv_rpow]
  congr 1
  ring

theorem actual_noncompact_normalized_compact_lift (j : Fin 3) (k : ComplexSU2) :
    ∃ c : ℝ → ComplexSU2,
      c 0 = k ∧
      (∀ t i, compactSphereCoordinate (c t) i =
        rawNormalizedSphereCoordinate (rawNoncompactPath j k t) i) ∧
      (∀ (s : ℝ) (f : KPCplxPrincipalSeriesCharts.PrincipalSeries s) (t : ℝ),
        f (rawNoncompactPath j k t) =
          ((rawRowNormSq (rawNoncompactPath j k t)).rpow (-(1 + 2 * s)) : ℂ) *
            f (complexSU2Embedding (c t))) := by
  have hzero : rawNoncompactPath j k 0 = complexSU2Embedding k := by
    apply Units.ext
    change (k : Matrix (Fin 2) (Fin 2) ℂ) *
      NormedSpace.exp (((0 : ℝ) : ℂ) • cartanMatrix (false, j)) = _
    simp only [Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero, mul_one]
    rfl
  have hnorm : rawRowNormSq (complexSU2Embedding k) = 1 := by
    have h := (Matrix.mem_specialUnitaryGroup_iff.mp k.property).1
    rw [Matrix.mem_unitaryGroup_iff] at h
    have hh := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℂ => (m 1 1).re) h
    simpa [rawRowNormSq, complexSU2Embedding, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.star_apply, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow] using hh
  refine ⟨fun t => if t = 0 then k else liftSU2 (rawNoncompactPath j k t), by simp, ?_, ?_⟩
  · intro t i
    dsimp only
    split_ifs with ht
    · subst t
      rw [hzero]
      simp only [rawNormalizedSphereCoordinate, hnorm, Complex.ofReal_one, div_one]
      fin_cases i <;> rfl
    · exact congrFun (liftSU2_coordinate (rawNoncompactPath j k t)) i
  · intro s f t
    dsimp only
    split_ifs with ht
    · subst t
      rw [hzero, hnorm]
      change f (complexSU2Embedding k) = (((1 : ℝ) ^ (-(1 + 2 * s)) : ℝ) : ℂ) * f (complexSU2Embedding k)
      simp
    · apply lift_section
      change ((k : Matrix (Fin 2) (Fin 2) ℂ) *
        NormedSpace.exp ((t : ℂ) • cartanMatrix (false, j))).det = 1
      rw [Matrix.det_mul, (Matrix.mem_specialUnitaryGroup_iff.mp k.property).2, one_mul]
      exact pauli_exp_det j t

end DedekindZetaZeroFree.RepresentationTheory.KPSmoothCoreCasimirEnergy.NoncompactAction.MatrixPaths

end
end

section

noncomputable section
namespace DedekindZetaZeroFree.RepresentationTheory.KPSmoothCoreCasimirEnergy.NoncompactAction.MatrixPaths
open KPCplxCharacterHaar
open DedekindZetaZeroFree.RepresentationTheory.KPSmoothCoreCasimirEnergy.InfinitesimalAction
open scoped Matrix Matrix.Norms.Elementwise

open scoped Matrix.Norms.Operator in

theorem actual_noncompact_matrix_path_tangent (j : Fin 3) (k : ComplexSU2) :
    (rawNoncompactPath j k 0 : Matrix (Fin 2) (Fin 2) ℂ) = k ∧
      ∀ a b, HasDerivAt
        (fun t : ℝ => (rawNoncompactPath j k t : Matrix (Fin 2) (Fin 2) ℂ) a b)
        (((k : Matrix (Fin 2) (Fin 2) ℂ) * noncompactMatrix j) a b) 0 := by
  constructor
  · simp [rawNoncompactPath, KPSmoothActualFlowData.matrixExponential, complexSU2Embedding,
      IsUnit.unit_spec, cartanMatrix]
  · intro a b
    have hpoint : ∀ t : ℝ, (rawNoncompactPath j k t : Matrix (Fin 2) (Fin 2) ℂ) =
        (k : Matrix (Fin 2) (Fin 2) ℂ) * NormedSpace.exp ((t : ℂ) • noncompactMatrix j) := by
      intro t
      have h1 : ((KPSmoothActualFlowData.matrixExponential ((t : ℂ) • cartanMatrix (false, j)) :
          Matrix (Fin 2) (Fin 2) ℂ)) = NormedSpace.exp ((t : ℂ) • cartanMatrix (false, j)) :=
        IsUnit.unit_spec _
      have hk : ((complexSU2Embedding k : ComplexGL2) : Matrix (Fin 2) (Fin 2) ℂ) =
          (k : Matrix (Fin 2) (Fin 2) ℂ) := by simp [complexSU2Embedding]
      change (((complexSU2Embedding k : ComplexGL2) *
        KPSmoothActualFlowData.matrixExponential ((t : ℂ) • cartanMatrix (false, j))) :
          Matrix (Fin 2) (Fin 2) ℂ) = _
      rw [h1, hk]
      simp [cartanMatrix]
    have hgoal : (fun t : ℝ => (rawNoncompactPath j k t : Matrix (Fin 2) (Fin 2) ℂ) a b)
        = fun t : ℝ => ((k : Matrix (Fin 2) (Fin 2) ℂ) *
            NormedSpace.exp ((t : ℂ) • noncompactMatrix j)) a b := by
      funext t
      rw [hpoint t]
    rw [hgoal]
    have h := ((hasDerivAt_exp_smul_const (𝕂 := ℂ) (noncompactMatrix j) ((0 : ℝ) : ℂ)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt (f := fun t : ℝ => (t : ℂ)) 0 Complex.ofRealCLM.hasDerivAt
    have hmat := h.const_mul (k : Matrix (Fin 2) (Fin 2) ℂ)
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, ContinuousLinearMap.coe_restrictScalars,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul, zero_smul, NormedSpace.exp_zero,
      mul_one, one_mul] at hmat
    have hi := (ContinuousLinearMap.proj a : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] Fin 2 → ℂ).hasFDerivAt.comp_hasDerivAt 0 hmat
    have hj := (ContinuousLinearMap.proj b : (Fin 2 → ℂ) →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt 0 hi
    change HasDerivAt (fun t : ℝ => ((k : Matrix (Fin 2) (Fin 2) ℂ) *
      NormedSpace.exp ((t : ℂ) • noncompactMatrix j)) a b)
      (((k : Matrix (Fin 2) (Fin 2) ℂ) *
        (ContinuousLinearMap.restrictScalars ℝ (ContinuousLinearMap.toSpanSingleton ℂ
          (NormedSpace.exp (((0 : ℝ) : ℂ) • noncompactMatrix j) * noncompactMatrix j))) 1) a b) 0 at hj
    simpa using hj

end DedekindZetaZeroFree.RepresentationTheory.KPSmoothCoreCasimirEnergy.NoncompactAction.MatrixPaths

end
end

section

noncomputable section
namespace DedekindZetaZeroFree.RepresentationTheory.KPSmoothCoreCasimirEnergy.NoncompactAction.MatrixPaths
open KPCplxCharacterHaar KPCplxIntertwinerEigenvalues
open DedekindZetaZeroFree.RepresentationTheory.KPSmoothCoreCasimirEnergy.InfinitesimalAction
open scoped Matrix Matrix.Norms.Elementwise

theorem normalized_induction_weight_tangent
    (s : ℝ) (j : Fin 3) (k : ComplexSU2)
    (m : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (hm : m 0 = k)
    (hd : ∀ a b, HasDerivAt (fun t => m t a b)
      (((k : Matrix (Fin 2) (Fin 2) ℂ) * noncompactMatrix j) a b) 0) :
    ((rawRowNormSq (m 0)).rpow (-(1 + 2 * s)) : ℂ) = 1 ∧
      HasDerivAt (fun t => ((rawRowNormSq (m t)).rpow (-(1 + 2 * s)) : ℂ))
        (-rawCoefficient j * (1 + 2 * (s : ℂ)) *
          compactSphereCoordinate k (rawAxis j)) 0 := by
  have hrow : rawRowNormSq (k : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
    have hh := congrArg (fun B : Matrix (Fin 2) (Fin 2) ℂ => (B 1 1).re)
      (Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp k.property).1)
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply,
      Matrix.one_apply_eq] at hh
    change (((k : Matrix (Fin 2) (Fin 2) ℂ) 1 0 *
      (starRingEnd ℂ) ((k : Matrix (Fin 2) (Fin 2) ℂ) 1 0)) +
      ((k : Matrix (Fin 2) (Fin 2) ℂ) 1 1 *
      (starRingEnd ℂ) ((k : Matrix (Fin 2) (Fin 2) ℂ) 1 1))).re = 1 at hh
    simpa only [rawRowNormSq, Complex.mul_conj', Complex.add_re,
      ← Complex.ofReal_pow, Complex.ofReal_re] using hh
  have hB : rawRowNormSq (m 0) = 1 := by rw [hm, hrow]
  have hnorm : ∀ z : ℂ, ‖z‖ ^ 2 = (z * star z).re := by
    intro z
    simp [Complex.mul_re, Complex.sq_norm, Complex.normSq_apply, Complex.star_def]
  have ha := hd 1 0
  have hb := hd 1 1
  have haar := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (ha.mul ha.star)
  have hbbr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (hb.mul hb.star)
  have hderiv : HasDerivAt (fun t => rawRowNormSq (m t))
      (rawCoefficient j * compactSphereCoordinate k (rawAxis j)).re 0 := by
    convert haar.add hbbr using 1
    · simp [rawRowNormSq, hnorm, Function.comp_def]; rfl
    · fin_cases j <;>
        simp [hm, rawCoefficient, rawAxis, noncompactMatrix, Matrix.mul_apply,
          Fin.sum_univ_two, compactSphereCoordinate, hnorm, Complex.star_def,
          Complex.mul_re, Complex.mul_im] <;> ring
  refine ⟨by simp [hB], ?_⟩
  have ht := (hderiv.rpow_const (p := -(1 + 2 * s))
    (Or.inl (by rw [hB]; norm_num))).ofReal_comp
  convert ht using 1
  simp only [hB, Real.one_rpow, mul_one]
  fin_cases j <;> simp [rawCoefficient, rawAxis, compactSphereCoordinate,
    Complex.mul_re, Complex.mul_im, ← Complex.ofReal_pow] <;> ring

end DedekindZetaZeroFree.RepresentationTheory.KPSmoothCoreCasimirEnergy.NoncompactAction.MatrixPaths

end
end

section

noncomputable section
open scoped BigOperators
namespace DedekindZetaZeroFree.RepresentationTheory.KPSmoothCoreCasimirEnergy.NoncompactAction.PolynomialDerivatives

open KPCplxIntertwinerEigenvalues
open DedekindZetaZeroFree.RepresentationTheory.KPSmoothCoreCasimirEnergy.InfinitesimalAction

theorem polynomial_profile_curve_derivative
    (A : Fin 3 → MvPolynomial (Fin 3) ℂ) (x : Fin 3 → ℂ)
    (c : ℝ → Fin 3 → ℂ) (hc : c 0 = x)
    (hd : ∀ i, HasDerivAt (fun t => c t i) (MvPolynomial.eval x (A i)) 0)
    (p : MvPolynomial (Fin 3) ℂ) :
    HasDerivAt (fun t => MvPolynomial.eval (c t) p)
      (MvPolynomial.eval x (∑ i : Fin 3, A i * MvPolynomial.pderiv i p)) 0 := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const (0 : ℝ) a
  | add p q hp hq =>
    convert hp.add hq using 1
    · simp only [map_add]; rfl
    · simp only [map_add, mul_add, Finset.sum_add_distrib]
  | mul_X p i hp =>
    convert hp.mul (hd i) using 1
    · simp only [map_mul, MvPolynomial.eval_X]; rfl
    · simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, map_add,
        map_mul, MvPolynomial.eval_X, Finset.mul_sum, Finset.sum_mul, mul_add,
        Finset.sum_add_distrib, hc]
      simp only [map_sum, map_mul, MvPolynomial.eval_X, Pi.single_apply,
        apply_ite, map_one, map_zero, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [Finset.sum_mul]
      simp only [mul_comm, mul_left_comm, mul_assoc, add_comm]

def noncompactAxis (j : Fin 3) : Fin 3 := ![2, 0, 1] j

def noncompactCoefficient (j : Fin 3) : ℂ :=
  ![(Real.sqrt 2 : ℂ), (Real.sqrt 2 : ℂ), -(Real.sqrt 2 : ℂ)] j

def noncompactVectorPolynomial (j i : Fin 3) : MvPolynomial (Fin 3) ℂ :=
  MvPolynomial.C (noncompactCoefficient j) *
    (MvPolynomial.C (if i = noncompactAxis j then 1 else 0) -
      MvPolynomial.X (noncompactAxis j) * MvPolynomial.X i)

def noncompactWeightPolynomial (s : ℝ) (j : Fin 3) : MvPolynomial (Fin 3) ℂ :=
  MvPolynomial.C (-noncompactCoefficient j * (1 + 2 * (s : ℂ))) *
    MvPolynomial.X (noncompactAxis j)

theorem noncompactVectorPolynomial_degree (j i : Fin 3) :
    (noncompactVectorPolynomial j i).totalDegree ≤ 2 := by
  unfold noncompactVectorPolynomial
  apply (MvPolynomial.totalDegree_mul _ _).trans
  simp only [MvPolynomial.totalDegree_C, zero_add]
  apply (MvPolynomial.totalDegree_sub _ _).trans
  apply max_le
  · simp only [MvPolynomial.totalDegree_C]; omega
  · simpa only [MvPolynomial.totalDegree_X] using
      MvPolynomial.totalDegree_mul
        (MvPolynomial.X (noncompactAxis j) : MvPolynomial (Fin 3) ℂ)
        (MvPolynomial.X i)

theorem noncompactWeightPolynomial_degree (s : ℝ) (j : Fin 3) :
    (noncompactWeightPolynomial s j).totalDegree ≤ 1 := by
  unfold noncompactWeightPolynomial
  simpa only [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, zero_add]
    using MvPolynomial.totalDegree_mul
      (MvPolynomial.C (-noncompactCoefficient j * (1 + 2 * (s : ℂ))))
      (MvPolynomial.X (noncompactAxis j) : MvPolynomial (Fin 3) ℂ)

theorem weighted_polynomial_profile_curve_derivative
    (A : Fin 3 → MvPolynomial (Fin 3) ℂ) (B : MvPolynomial (Fin 3) ℂ)
    (x : Fin 3 → ℂ) (c : ℝ → Fin 3 → ℂ) (hc : c 0 = x)
    (hd : ∀ i, HasDerivAt (fun t => c t i) (MvPolynomial.eval x (A i)) 0)
    (w : ℝ → ℂ) (hw : w 0 = 1)
    (hwd : HasDerivAt w (MvPolynomial.eval x B) 0)
    (p : MvPolynomial (Fin 3) ℂ) :
    HasDerivAt (fun t => w t * MvPolynomial.eval (c t) p)
      (MvPolynomial.eval x (B * p + ∑ i : Fin 3, A i * MvPolynomial.pderiv i p)) 0 := by
  convert hwd.mul (polynomial_profile_curve_derivative A x c hc hd p) using 1
  simp only [hw, hc, one_mul, map_add, map_mul]

theorem noncompact_polynomial_profile_curve_derivative
    (s : ℝ) (j : Fin 3) (x : Fin 3 → ℂ) (c : ℝ → Fin 3 → ℂ)
    (hc : c 0 = x)
    (hd : ∀ i, HasDerivAt (fun t => c t i)
      (MvPolynomial.eval x (noncompactVectorPolynomial j i)) 0)
    (w : ℝ → ℂ) (hw : w 0 = 1)
    (hwd : HasDerivAt w (MvPolynomial.eval x (noncompactWeightPolynomial s j)) 0)
    (p : MvPolynomial (Fin 3) ℂ) :
    deriv (fun t => w t * MvPolynomial.eval (c t) p) 0 =
      MvPolynomial.eval x (noncompactWeightPolynomial s j * p +
        ∑ i : Fin 3, noncompactVectorPolynomial j i * MvPolynomial.pderiv i p) :=
  (weighted_polynomial_profile_curve_derivative
    (noncompactVectorPolynomial j) (noncompactWeightPolynomial s j)
    x c hc hd w hw hwd p).deriv

theorem noncompact_derivative_polynomial_coefficients_of_curves
    (s : ℝ) (j : Fin 3)
    (hcurve : ∀ k : KPCplxCharacterHaar.ComplexSU2,
      ∃ (c : ℝ → KPCplxCharacterHaar.ComplexSU2) (w : ℝ → ℂ),
        c 0 = k ∧ w 0 = 1 ∧
        (∀ i, HasDerivAt (fun t => compactSphereCoordinate (c t) i)
          (MvPolynomial.eval (compactSphereCoordinate k)
            (noncompactVectorPolynomial j i)) 0) ∧
        HasDerivAt w (MvPolynomial.eval (compactSphereCoordinate k)
          (noncompactWeightPolynomial s j)) 0 ∧
        (∀ (f : KPCplxPrincipalSeriesCharts.PrincipalSeries s) (t : ℝ),
          f (KPCplxCharacterHaar.complexSU2Embedding k *
            KPSmoothActualFlowData.matrixExponential ((t : ℂ) • cartanMatrix (false, j))) =
          w t * f (KPCplxCharacterHaar.complexSU2Embedding (c t)))) :
    ∃ (A : Fin 3 → MvPolynomial (Fin 3) ℂ) (B : MvPolynomial (Fin 3) ℂ),
      (∀ i, (A i).totalDegree ≤ 2) ∧ B.totalDegree ≤ 1 ∧
      ∀ (p : MvPolynomial (Fin 3) ℂ)
        (f : KPCplxPrincipalSeriesCharts.PrincipalSeries s),
        compactRestriction s f = polynomialCompactRestriction p →
        compactRestriction s (localDerivative s (false, j) f) =
          polynomialCompactRestriction
            (B * p + ∑ i : Fin 3, A i * MvPolynomial.pderiv i p) := by
  refine ⟨noncompactVectorPolynomial j, noncompactWeightPolynomial s j,
    noncompactVectorPolynomial_degree j, noncompactWeightPolynomial_degree s j, ?_⟩
  intro p f hpf
  funext k
  obtain ⟨c, w, hc, hw, hd, hwd, hfactor⟩ := hcurve k
  have he : (fun t : ℝ => f (KPCplxCharacterHaar.complexSU2Embedding k *
      KPSmoothActualFlowData.matrixExponential ((t : ℂ) • cartanMatrix (false, j)))) =
      (fun t => w t * MvPolynomial.eval (compactSphereCoordinate (c t)) p) := by
    funext t
    rw [hfactor f t]
    congr 1
    exact congrFun hpf (c t)
  change deriv (fun t : ℝ => f (KPCplxCharacterHaar.complexSU2Embedding k *
      KPSmoothActualFlowData.matrixExponential ((t : ℂ) • cartanMatrix (false, j)))) 0 = _
  rw [he]
  exact noncompact_polynomial_profile_curve_derivative s j (compactSphereCoordinate k)
    (fun t => compactSphereCoordinate (c t)) (congrArg compactSphereCoordinate hc)
    hd w hw hwd p

theorem noncompact_derivative_polynomial_coefficients_of_coordinate_tangents
    (s : ℝ) (j : Fin 3)
    (hcurve : ∀ k : KPCplxCharacterHaar.ComplexSU2,
      ∃ (c : ℝ → KPCplxCharacterHaar.ComplexSU2) (w : ℝ → ℂ),
        c 0 = k ∧ w 0 = 1 ∧
        (∀ i, HasDerivAt (fun t => compactSphereCoordinate (c t) i)
          (noncompactCoefficient j * ((if i = noncompactAxis j then 1 else 0) -
            compactSphereCoordinate k (noncompactAxis j) * compactSphereCoordinate k i)) 0) ∧
        HasDerivAt w (-noncompactCoefficient j * (1 + 2 * (s : ℂ)) *
          compactSphereCoordinate k (noncompactAxis j)) 0 ∧
        (∀ (f : KPCplxPrincipalSeriesCharts.PrincipalSeries s) (t : ℝ),
          f (KPCplxCharacterHaar.complexSU2Embedding k *
            KPSmoothActualFlowData.matrixExponential ((t : ℂ) • cartanMatrix (false, j))) =
          w t * f (KPCplxCharacterHaar.complexSU2Embedding (c t)))) :
    ∃ (A : Fin 3 → MvPolynomial (Fin 3) ℂ) (B : MvPolynomial (Fin 3) ℂ),
      (∀ i, (A i).totalDegree ≤ 2) ∧ B.totalDegree ≤ 1 ∧
      ∀ (p : MvPolynomial (Fin 3) ℂ)
        (f : KPCplxPrincipalSeriesCharts.PrincipalSeries s),
        compactRestriction s f = polynomialCompactRestriction p →
        compactRestriction s (localDerivative s (false, j) f) =
          polynomialCompactRestriction
            (B * p + ∑ i : Fin 3, A i * MvPolynomial.pderiv i p) := by
  apply noncompact_derivative_polynomial_coefficients_of_curves s j
  intro k
  obtain ⟨c, w, hc, hw, hd, hwd, hf⟩ := hcurve k
  refine ⟨c, w, hc, hw, ?_, ?_, hf⟩
  · simpa [noncompactVectorPolynomial] using hd
  · simpa [noncompactWeightPolynomial] using hwd
open KPCplxCharacterHaar
open scoped Matrix Matrix.Norms.Elementwise

def normalizedNoncompactSphereCoordinate (m : (Matrix (Fin 2) (Fin 2) ℂ)) (i : Fin 3) : ℂ :=
  (![ (2 * (m 1 0 * star (m 1 1)).re : ℝ),
    (2 * (m 1 0 * star (m 1 1)).im : ℝ),
    (‖m 1 0‖ ^ 2 - ‖m 1 1‖ ^ 2 : ℝ)] i : ℂ) / (normalizedNoncompactRowNormSq m : ℂ)
theorem normalizedNoncompactRowNormSq_compact (k : ComplexSU2) : normalizedNoncompactRowNormSq k = 1 := by
  have hrow := congrArg (fun B : (Matrix (Fin 2) (Fin 2) ℂ) => (B 1 1).re)
    (Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp k.property).1)
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply,
    Matrix.one_apply_eq] at hrow
  change (((k : (Matrix (Fin 2) (Fin 2) ℂ)) 1 0 * (starRingEnd ℂ) ((k : (Matrix (Fin 2) (Fin 2) ℂ)) 1 0)) +
    ((k : (Matrix (Fin 2) (Fin 2) ℂ)) 1 1 * (starRingEnd ℂ) ((k : (Matrix (Fin 2) (Fin 2) ℂ)) 1 1))).re = 1 at hrow
  simpa only [normalizedNoncompactRowNormSq, Complex.mul_conj', Complex.add_re, ← Complex.ofReal_pow,
    Complex.ofReal_re] using hrow

theorem noncompact_hopf_derivative_of_matrix_tangent (j : Fin 3) (k : ComplexSU2) (c : ℝ → (Matrix (Fin 2) (Fin 2) ℂ))
    (hc : c 0 = k)
    (hd : ∀ a b, HasDerivAt (fun t => c t a b) (((k : (Matrix (Fin 2) (Fin 2) ℂ)) * noncompactMatrix j) a b) 0) :
    ∀ i, HasDerivAt (fun t => normalizedNoncompactSphereCoordinate (c t) i)
      (MvPolynomial.eval (compactSphereCoordinate k) (noncompactVectorPolynomial j i)) 0 := by
  have ha := hd 1 0
  have hb := hd 1 1
  have hab := ha.mul hb.star
  have habr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hab
  have habi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hab
  have haar := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (ha.mul ha.star)
  have hbbr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (hb.mul hb.star)
  have hnorm : ∀ z : ℂ, ‖z‖ ^ 2 = (z * star z).re := by
    intro z
    simp [Complex.mul_re, Complex.sq_norm, Complex.normSq_apply, Complex.star_def]
  have hB : HasDerivAt (fun t => normalizedNoncompactRowNormSq (c t))
      (((((k : (Matrix (Fin 2) (Fin 2) ℂ)) * noncompactMatrix j) 1 0) * star ((k : (Matrix (Fin 2) (Fin 2) ℂ)) 1 0) +
        (k : (Matrix (Fin 2) (Fin 2) ℂ)) 1 0 * star (((k : (Matrix (Fin 2) (Fin 2) ℂ)) * noncompactMatrix j) 1 0)).re +
       ((((k : (Matrix (Fin 2) (Fin 2) ℂ)) * noncompactMatrix j) 1 1) * star ((k : (Matrix (Fin 2) (Fin 2) ℂ)) 1 1) +
        (k : (Matrix (Fin 2) (Fin 2) ℂ)) 1 1 * star (((k : (Matrix (Fin 2) (Fin 2) ℂ)) * noncompactMatrix j) 1 1)).re) 0 := by
    convert haar.add hbbr using 1
    · simp [normalizedNoncompactRowNormSq, hnorm, Function.comp_def]; rfl
    · simp [hc]
  have hne : (normalizedNoncompactRowNormSq (c 0) : ℂ) ≠ 0 := by rw [hc, normalizedNoncompactRowNormSq_compact]; simp
  have hr : ((‖(k : (Matrix (Fin 2) (Fin 2) ℂ)) 1 0‖ ^ 2 + ‖(k : (Matrix (Fin 2) (Fin 2) ℂ)) 1 1‖ ^ 2 : ℝ) : ℂ) = 1 := by
    exact_mod_cast normalizedNoncompactRowNormSq_compact k
  simp only [hnorm, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im] at hr
  push_cast at hr
  intro i
  fin_cases i
  · convert ((habr.const_mul 2).ofReal_comp.div hB.ofReal_comp hne) using 1
    · simp [normalizedNoncompactSphereCoordinate, Function.comp_def, hnorm]; rfl
    · simp only [hc, normalizedNoncompactRowNormSq_compact, Complex.ofReal_one, one_pow, div_one]
      fin_cases j <;>
        simp [hc, noncompactVectorPolynomial, noncompactCoefficient, noncompactAxis,
          noncompactMatrix, Matrix.mul_apply, Fin.sum_univ_two,
          compactSphereCoordinate, hnorm, Complex.star_def, Complex.mul_re, Complex.mul_im]
      all_goals push_cast
      all_goals first | ring1 | linear_combination -(Real.sqrt 2 : ℂ) * hr | linear_combination (Real.sqrt 2 : ℂ) * hr
      all_goals first | ring1 | linear_combination -(Real.sqrt 2 : ℂ) * hr | linear_combination (Real.sqrt 2 : ℂ) * hr
  · convert ((habi.const_mul 2).ofReal_comp.div hB.ofReal_comp hne) using 1
    · simp [normalizedNoncompactSphereCoordinate, Function.comp_def, hnorm]; rfl
    · simp only [hc, normalizedNoncompactRowNormSq_compact, Complex.ofReal_one, one_pow, div_one]
      fin_cases j <;>
        simp [hc, noncompactVectorPolynomial, noncompactCoefficient, noncompactAxis,
          noncompactMatrix, Matrix.mul_apply, Fin.sum_univ_two,
          compactSphereCoordinate, hnorm, Complex.star_def, Complex.mul_re, Complex.mul_im]
      all_goals push_cast
      all_goals first | ring1 | linear_combination -(Real.sqrt 2 : ℂ) * hr | linear_combination (Real.sqrt 2 : ℂ) * hr
      all_goals first | ring1 | linear_combination -(Real.sqrt 2 : ℂ) * hr | linear_combination (Real.sqrt 2 : ℂ) * hr
  · convert ((haar.sub hbbr).ofReal_comp.div hB.ofReal_comp hne) using 1
    · simp [normalizedNoncompactSphereCoordinate, Function.comp_def, hnorm]; rfl
    · simp only [hc, normalizedNoncompactRowNormSq_compact, Complex.ofReal_one, one_pow, div_one]
      fin_cases j <;>
        simp [hc, noncompactVectorPolynomial, noncompactCoefficient, noncompactAxis,
          noncompactMatrix, Matrix.mul_apply, Fin.sum_univ_two,
          compactSphereCoordinate, hnorm, Complex.star_def, Complex.mul_re, Complex.mul_im]
      all_goals push_cast
      all_goals first | ring1 | linear_combination -(Real.sqrt 2 : ℂ) * hr | linear_combination (Real.sqrt 2 : ℂ) * hr

theorem noncompact_derivative_polynomial_coefficients (s : ℝ) (j : Fin 3) :
    ∃ (A : Fin 3 → MvPolynomial (Fin 3) ℂ) (B : MvPolynomial (Fin 3) ℂ),
      (∀ i, (A i).totalDegree ≤ 2) ∧ B.totalDegree ≤ 1 ∧
      ∀ (p : MvPolynomial (Fin 3) ℂ)
        (f : KPCplxPrincipalSeriesCharts.PrincipalSeries s),
        compactRestriction s f = polynomialCompactRestriction p →
        compactRestriction s (localDerivative s (false, j) f) =
          polynomialCompactRestriction
            (B * p + ∑ i : Fin 3, A i * MvPolynomial.pderiv i p) := by
  apply noncompact_derivative_polynomial_coefficients_of_coordinate_tangents s j
  intro k
  obtain ⟨c, hc, hcoord, hfactor⟩ :=
    MatrixPaths.actual_noncompact_normalized_compact_lift j k
  obtain ⟨hm, hd⟩ := MatrixPaths.actual_noncompact_matrix_path_tangent j k
  obtain ⟨hw, hwd⟩ := MatrixPaths.normalized_induction_weight_tangent s j k
    (fun t => (MatrixPaths.rawNoncompactPath j k t : Matrix (Fin 2) (Fin 2) ℂ)) hm hd
  refine ⟨c, (fun t => ((MatrixPaths.rawRowNormSq
    (MatrixPaths.rawNoncompactPath j k t)).rpow (-(1 + 2 * s)) : ℂ)), hc, hw, ?_, ?_, ?_⟩
  · intro i
    have ht := noncompact_hopf_derivative_of_matrix_tangent j k
      (fun t => (MatrixPaths.rawNoncompactPath j k t : Matrix (Fin 2) (Fin 2) ℂ)) hm hd i
    have he : (fun t => compactSphereCoordinate (c t) i) =
        (fun t => normalizedNoncompactSphereCoordinate (MatrixPaths.rawNoncompactPath j k t) i) := by
      funext t
      exact hcoord t i
    rw [he]
    simpa only [noncompactVectorPolynomial, map_mul, map_sub, MvPolynomial.eval_C,
      MvPolynomial.eval_X] using ht
  · simpa only [MatrixPaths.rawCoefficient, MatrixPaths.rawAxis,
      noncompactCoefficient, noncompactAxis] using hwd
  · intro f t
    exact hfactor s f t

open KPCplxPrincipalSeriesCharts

end DedekindZetaZeroFree.RepresentationTheory.KPSmoothCoreCasimirEnergy.NoncompactAction.PolynomialDerivatives

end
end

end
