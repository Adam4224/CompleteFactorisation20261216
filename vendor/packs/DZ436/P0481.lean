-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0454
public import DZ436.P0417
public import DZ436.P0457
public import DZ436.P0395
public import DZ436.P0388
public import DZ436.P0370
public import DZ436.P0460

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.CuspDivergence.PeriodicShapeCancellation
section








noncomputable section
open MeasureTheory Topology Filter
open scoped Classical Topology
namespace DedekindZetaZeroFree.KPCompactGreen.ScalarFluxDisintegration.Slice
open KPMeanZeroWeightedEnergy HyperbolicChart
open KPMeanZeroWeightedEnergy.GapCoercivity.CrossSection

def horizontalDivergence (F : Type) [Field F] [NumberField F]
    (W : Space (KPCuspLogShape.dimension F) → Cotangent (KPCuspLogShape.dimension F))
    (c : KPCuspCharts.Cross F) (t : ℝ) : ℝ :=
  let d := KPCuspLogShape.dimension F
  let x := real d (KPCuspCharts.toArch F (c,t))
  ∑ i : Fin d,
    (((Real.exp (x (i,2)) : ℂ) * coordinateDerivative d i 0 (fun q => W q i 1) x).re +
    ((Real.exp (x (i,2)) : ℂ) * coordinateDerivative d i 1 (fun q => W q i 2) x).re)

def shapeDivergence (F : Type) [Field F] [NumberField F]
    (W : Space (KPCuspLogShape.dimension F) → Cotangent (KPCuspLogShape.dimension F))
    (c : KPCuspCharts.Cross F) (t : ℝ) : ℝ :=
  let d := KPCuspLogShape.dimension F
  let x := real d (KPCuspCharts.toArch F (c,t))
  ∑ i : Fin d,
    ((coordinateDerivative d i 2 (fun q => W q i 0) x).re -
    (∑ j : Fin d, (coordinateDerivative d j 2 (fun q => W q i 0) x).re) / (d : ℝ))

theorem tangentialDivergence_eq_horizontal_add_shape
    {F : Type} [Field F] [NumberField F]
    (W : Space (KPCuspLogShape.dimension F) → Cotangent (KPCuspLogShape.dimension F))
    (c : KPCuspCharts.Cross F) (t : ℝ) :
    tangentialDivergence F W c t = horizontalDivergence F W c t + shapeDivergence F W c t := by
  unfold tangentialDivergence horizontalDivergence shapeDivergence
  dsimp only
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

def projectedShapeDirection (d : ℕ) (hd : 0 < d) (i : Fin d) : KPCuspLogShape.hyperplane d :=
  ⟨fun j => (if j = i then 1 else 0) - 1 / (d : ℝ), by
    change (∑ j : Fin d, ((if j = i then 1 else 0) - 1 / (d : ℝ))) = 0
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.sum_ite_eq']
    simp [ne_of_gt hd, Nat.cast_ne_zero, mul_div_cancel₀]⟩

 def shapeEmbedding (d : ℕ) : KPCuspLogShape.hyperplane d →L[ℝ] Space d :=
  LinearMap.toContinuousLinearMap {
    toFun := fun b => WithLp.toLp 2 (fun j => if j.2 = 2 then b.val j.1 else 0)
    map_add' := by intro b c; ext ⟨i,k⟩; simp; split <;> simp_all
    map_smul' := by intro r b; ext ⟨i,k⟩; simp }

private theorem shapeEmbedding_direction (d : ℕ) (hd : 0 < d) (i : Fin d) :
    shapeEmbedding d (projectedShapeDirection d hd i) =
      coordinateVector d i 2 - (1 / (d : ℝ)) • ∑ j : Fin d, coordinateVector d j 2 := by
  ext ⟨j,k⟩
  simp [shapeEmbedding, projectedShapeDirection, coordinateVector]
  fin_cases k <;> simp
  have hh : (Finset.univ.filter (fun x : Fin d => j = x)) = {j} := by ext a; simp [eq_comm]
  rw [hh]
  simp

theorem restricted_verticalFlux_fderiv {F : Type} [Field F] [NumberField F]
    (hd : 0 < KPCuspLogShape.dimension F)
    (W : Space (KPCuspLogShape.dimension F) → Cotangent (KPCuspLogShape.dimension F))
    (hW : ∀ i, Differentiable ℝ (fun q => W q i 0))
    (c : KPCuspCharts.Cross F) (t : ℝ) (i : Fin (KPCuspLogShape.dimension F)) :
    fderiv ℝ (fun b : KPCuspCharts.Shape F =>
      W (real (KPCuspLogShape.dimension F) (KPCuspCharts.toArch F ((c.1,b),t))) i 0)
      c.2 (projectedShapeDirection _ hd i) =
      coordinateDerivative _ i 2 (fun q => W q i 0)
        (real _ (KPCuspCharts.toArch F (c,t))) -
      (∑ j, coordinateDerivative _ j 2 (fun q => W q i 0)
        (real _ (KPCuspCharts.toArch F (c,t)))) / (KPCuspLogShape.dimension F : ℝ) := by
  let d := KPCuspLogShape.dimension F
  let x := real d (KPCuspCharts.toArch F ((c.1,(0 : KPCuspCharts.Shape F)),t))
  have he : (fun b : KPCuspCharts.Shape F => real d (KPCuspCharts.toArch F ((c.1,b),t))) =
      fun b => x + shapeEmbedding d b := by
    funext b
    ext ⟨j,k⟩
    fin_cases k <;> simp [x, real, KPCuspCharts.toArch, shapeEmbedding]
  have hc := ((shapeEmbedding d).hasFDerivAt (x := c.2)).add_const x
  have he' : (fun b => shapeEmbedding d b + x) = fun b => x + shapeEmbedding d b := by
    funext b; exact add_comm _ _
  rw [he'] at hc
  have h := (hW i).differentiableAt.hasFDerivAt.comp c.2 hc
  rw [← he] at h
  dsimp only [Function.comp_def] at h
  rw [h.fderiv]
  rw [← congrFun he c.2]
  change (fderiv ℝ (fun q => W q i 0) (real d (KPCuspCharts.toArch F (c,t))))
      (shapeEmbedding d (projectedShapeDirection d hd i)) = _
  rw [shapeEmbedding_direction d hd i]
  simp only [map_sub, map_smul, map_sum, coordinateDerivative, one_div, smul_eq_mul, div_eq_mul_inv]
  simp only [d, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_one]
  ring

theorem shapeDivergence_eq_sum_restricted_fderiv
    {F : Type} [Field F] [NumberField F]
    (hd : 0 < KPCuspLogShape.dimension F)
    (W : Space (KPCuspLogShape.dimension F) → Cotangent (KPCuspLogShape.dimension F))
    (hW : ∀ i, Differentiable ℝ (fun q => W q i 0))
    (c : KPCuspCharts.Cross F) (t : ℝ) :
    shapeDivergence F W c t = ∑ i,
      (fderiv ℝ (fun b : KPCuspCharts.Shape F =>
        W (real _ (KPCuspCharts.toArch F ((c.1,b),t))) i 0)
        c.2 (projectedShapeDirection _ hd i)).re := by
  unfold shapeDivergence
  dsimp only
  apply Finset.sum_congr rfl
  intro i hi
  rw [restricted_verticalFlux_fderiv hd W hW c t i]
  simp only [Complex.sub_re, Complex.div_ofReal_re, Complex.re_sum]

theorem shapeDivergence_eq_zero_of_dimension_le_one
    {F : Type} [Field F] [NumberField F]
    (hd : KPCuspLogShape.dimension F ≤ 1)
    (W : Space (KPCuspLogShape.dimension F) → Cotangent (KPCuspLogShape.dimension F))
    (c : KPCuspCharts.Cross F) (t : ℝ) : shapeDivergence F W c t = 0 := by
  unfold shapeDivergence
  dsimp only
  apply Finset.sum_eq_zero
  intro i hi
  have hd1 : KPCuspLogShape.dimension F = 1 := by
    have hi := i.isLt
    omega
  have hu : (Finset.univ : Finset (Fin (KPCuspLogShape.dimension F))) = {i} := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    apply Fin.ext
    have hj := j.isLt
    have hi := i.isLt
    omega
  rw [hu]
  simp [hd1]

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
private theorem smooth_mean (d : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (KPCuspLogShape.meanHeight d) := by
  unfold KPCuspLogShape.meanHeight
  apply ContDiff.div_const
  apply ContDiff.sum
  intro i hi
  exact contDiff_snd.comp (contDiff_apply ℝ (fun _ => KPArch.H3) i)
 def verticalLine {F : Type} [Field F] [NumberField F]
    (hd : 0 < KPCuspLogShape.dimension F) (c : KPCuspCharts.Cross F) (t : ℝ)
    (i : Fin (KPCuspLogShape.dimension F)) (r : ℝ) : KPCuspCharts.Coordinates F :=
  ((c.1,c.2 + r • projectedShapeDirection _ hd i),t + r / (KPCuspLogShape.dimension F : ℝ))
private theorem real_verticalLine {F : Type} [Field F] [NumberField F]
    (hd : 0 < KPCuspLogShape.dimension F) (c : KPCuspCharts.Cross F) (t : ℝ)
    (i : Fin (KPCuspLogShape.dimension F)) (r : ℝ) :
    real _ (KPCuspCharts.toArch F (verticalLine hd c t i r)) =
      real _ (KPCuspCharts.toArch F (c,t)) + r • coordinateVector _ i 2 := by
  ext ⟨j,k⟩
  fin_cases k <;> simp [verticalLine, real, KPCuspCharts.toArch,
    projectedShapeDirection, coordinateVector]
  split_ifs <;> simp_all [div_eq_mul_inv] <;> ring

private theorem verticalFlux_eq_line_deriv
    {F : Type} [Field F] [NumberField F] {T : ℝ}
    (hd : 0 < KPCuspLogShape.dimension F)
    (u : KPArch.Space (KPCuspLogShape.dimension F) → ℝ)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) u
      {z | T < KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F) z})
    (a : ℝ → ℝ) (c : KPCuspCharts.Cross F) (t : ℝ) (ht : T < t)
    (i : Fin (KPCuspLogShape.dimension F)) :
    (cutoffScalarFlux _ u a (real _ (KPCuspCharts.toArch F (c,t))) i 0).re =
      a t * deriv (fun r => u (KPCuspCharts.toArch F (verticalLine hd c t i r))) 0 := by
  let d := KPCuspLogShape.dimension F
  let x := real d (KPCuspCharts.toArch F (c,t))
  let g : Space d → ℂ := fun q => (u (arch d q) : ℂ)
  have hx : T < KPCuspLogShape.meanHeight d (arch d x) := by
    rw [arch_real, KPCuspCharts.toArch_meanHeight F hd]; exact ht
  have hu' : ContDiffAt ℝ (⊤ : ℕ∞) g x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x
      ((hu.contDiffAt ((isOpen_lt continuous_const (smooth_mean d).continuous).mem_nhds hx)).comp x
        (smooth_arch d).contDiffAt)
  have hline : HasDerivAt (fun r : ℝ => real d (KPCuspCharts.toArch F (verticalLine hd c t i r)))
      (coordinateVector d i 2) 0 := by
    have he : (fun r : ℝ => real d (KPCuspCharts.toArch F (verticalLine hd c t i r))) =
        fun r => x + r • coordinateVector d i 2 := funext (real_verticalLine hd c t i)
    rw [he]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (coordinateVector d i 2)).const_add x
  have hbase : real d (KPCuspCharts.toArch F (verticalLine hd c t i 0)) = x := by
    simp [verticalLine, x]
  have hg : HasFDerivAt g (fderiv ℝ g x)
      (real d (KPCuspCharts.toArch F (verticalLine hd c t i 0))) := by
    rw [hbase]
    exact (hu'.differentiableAt (by simp)).hasFDerivAt
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0
    (hg.comp_hasDerivAt 0 hline)
  have hr' : HasDerivAt (fun r => u (KPCuspCharts.toArch F (verticalLine hd c t i r)))
      (coordinateDerivative d i 2 g x).re 0 := by
    simpa [Function.comp_def, g, arch_real, Complex.reCLM_apply, coordinateDerivative] using hr
  rw [hr'.deriv]
  simp [cutoffScalarFlux, scalarDifferential, differential, arch_real,
    KPCuspCharts.toArch_meanHeight F hd, d, x, g]

theorem cutoff_verticalFlux_crossAction_invariant
    {F : Type} [Field F] [NumberField F]
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {S : Subgroup (KPCuspArithmetic.PGL2 F)} {D : KPCuspCharts.ParabolicData F S}
    (G : KPCuspCharts.ChartOutput F hF S D)
    {T : ℝ} (u : KPArch.Space (KPCuspLogShape.dimension F) → ℝ)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) u
      {z | T < KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F) z})
    (hinv : ∀ p q : {p : KPCuspCharts.Coordinates F // T < p.2},
      KPCuspCharts.highRelation F S T p q →
      u (KPCuspCharts.toArch F p.val) = u (KPCuspCharts.toArch F q.val))
    (a : ℝ → ℝ) (ha : CompactRadialTest T a) (t : ℝ)
    (s : S) (c : KPCuspCharts.Cross F) (i : Fin (KPCuspLogShape.dimension F)) :
    (cutoffScalarFlux _ u a (real _ (KPCuspCharts.toArch F (G.crossAction s c,t))) i 0).re =
      (cutoffScalarFlux _ u a (real _ (KPCuspCharts.toArch F (c,t))) i 0).re := by
  by_cases ht : T < t
  · let hd := G.positive_dimension
    obtain ⟨A, hA, hc⟩ := D.upper s.val s.property
    have hact (r : ℝ) : KPCuspSiegel.action F s.val
        (KPCuspCharts.toArch F (verticalLine hd c t i r)) =
        KPCuspCharts.toArch F (verticalLine hd (G.crossAction s c) t i r) := by
      rw [G.actual_action s A hA hc, G.crossAction_formula s A hA hc]
      congr 1
      ext : 2
      · rfl
      · simp [KPCuspCharts.affine, KPCuspCharts.crossAffine, verticalLine, add_assoc, add_comm, add_left_comm]
      · rfl
    have huEv : (fun r => u (KPCuspCharts.toArch F (verticalLine hd (G.crossAction s c) t i r)))
        =ᶠ[nhds 0] fun r => u (KPCuspCharts.toArch F (verticalLine hd c t i r)) := by
      have hn : ∀ᶠ r : ℝ in nhds 0, T < t + r / (KPCuspLogShape.dimension F : ℝ) := by
        exact (isOpen_lt continuous_const (continuous_const.add (continuous_id.div_const _))).mem_nhds
          (by simpa using ht)
      filter_upwards [hn] with r hr
      apply hinv ⟨verticalLine hd (G.crossAction s c) t i r, hr⟩ ⟨verticalLine hd c t i r, hr⟩
      exact ⟨s, hact r⟩
    rw [verticalFlux_eq_line_deriv hd u hu a _ t ht,
      verticalFlux_eq_line_deriv hd u hu a _ t ht, huEv.deriv_eq]
  · have hat : a t = 0 := image_eq_zero_of_notMem_tsupport (fun hm => ht (ha.2.2 hm))
    simp [cutoffScalarFlux, arch_real, KPCuspCharts.toArch_meanHeight F G.positive_dimension, hat]

private theorem smooth_real (d : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (real d) := by
  apply (contDiff_piLp 2).mpr
  intro ⟨i,k⟩
  fin_cases k
  · simpa [real, Function.comp_def] using Complex.reCLM.contDiff.comp
      (contDiff_fst.comp (contDiff_apply ℝ (fun _ => KPArch.H3) i))
  · simpa [real, Function.comp_def] using Complex.imCLM.contDiff.comp
      (contDiff_fst.comp (contDiff_apply ℝ (fun _ => KPArch.H3) i))
  · simpa [real, Function.comp_def] using contDiff_snd.comp (contDiff_apply ℝ (fun _ => KPArch.H3) i)
set_option maxHeartbeats 600000 in

theorem cutoff_verticalFlux_haar_average_logLattice_periodic
    {F : Type} [Field F] [NumberField F]
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {S : Subgroup (KPCuspArithmetic.PGL2 F)} {D : KPCuspCharts.ParabolicData F S}
    {ρ : S →* rootsOfUnity 3 F}
    (G : KPCuspCharts.ChartOutput F hF S D)
    {T : ℝ} (u : KPArch.Space (KPCuspLogShape.dimension F) → ℝ)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) u
      {z | T < KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F) z})
    (hinv : ∀ p q : {p : KPCuspCharts.Coordinates F // T < p.2},
      KPCuspCharts.highRelation F S T p q →
      u (KPCuspCharts.toArch F p.val) = u (KPCuspCharts.toArch F q.val))
    (a : ℝ → ℝ) (ha : CompactRadialTest T a) (t : ℝ)
    (μ : Measure (KPCuspGenuineMonodromy.KernelTorus S D ρ))
    (hμ : μ.IsAddHaarMeasure) (hprob : IsProbabilityMeasure μ)
    (i : Fin (KPCuspLogShape.dimension F)) :
    ∃ f : KPCuspGenuineMonodromy.KernelTorus S D ρ → KPCuspCharts.Shape F → ℝ,
      (∀ (x : KPCuspCharts.Horizontal F) (b : KPCuspCharts.Shape F),
        f (QuotientAddGroup.mk x) b =
        (cutoffScalarFlux (KPCuspLogShape.dimension F) u a
          (real (KPCuspLogShape.dimension F) (KPCuspCharts.toArch F ((x,b),t))) i 0).re) ∧
      Continuous (fun b : KPCuspCharts.Shape F => ∫ z, f z b ∂μ) ∧
      (∀ (b : KPCuspCharts.Shape F)
        (v : KPCuspLogShape.logLattice F hF D.E D.integralUnits),
        (∫ z, f z (b + v.val) ∂μ) = ∫ z, f z b ∂μ) := by
  let d := KPCuspLogShape.dimension F
  let k : KPCuspCharts.Cross F → ℝ := fun c =>
    (cutoffScalarFlux d u a (real d (KPCuspCharts.toArch F (c,t))) i 0).re
  have hki (s : S) (c : KPCuspCharts.Cross F) : k (G.crossAction s c) = k c :=
    cutoff_verticalFlux_crossAction_invariant G u hu hinv a ha t s c i
  have hkc : Continuous k := by
    have hc : ContDiff ℝ (⊤ : ℕ∞) (fun c : KPCuspCharts.Cross F =>
        real d (KPCuspCharts.toArch F (c,t))) :=
      (smooth_real d).comp (((KPCuspCharts.toArch_contDiff F).of_le (by simp)).comp
        (contDiff_id.prodMk contDiff_const))
    exact (Complex.reCLM.contDiff.comp
      ((cutoff_flux_component_contDiff d u hu a ha i 0).comp hc)).continuous
  have hrel (b : KPCuspCharts.Shape F) (x y : KPCuspCharts.Horizontal F)
      (hxy : QuotientAddGroup.leftRel
        (KPCuspCharts.translationLattice F (KPCuspGenuineMonodromy.kernelLattice S D ρ)) x y) :
      k (x,b) = k (y,b) := by
    obtain ⟨l, hl, hel⟩ := QuotientAddGroup.leftRel_apply.mp hxy
    have hy : y = x + KPCuspCharts.embedding F l := by rw [hel]; abel
    rw [hy]
    simpa only [crossAction_inclusion] using (hki
      (D.inclusion (Multiplicative.ofAdd ⟨l,hl.1⟩)) (x,b)).symm
  let f : KPCuspGenuineMonodromy.KernelTorus S D ρ → KPCuspCharts.Shape F → ℝ :=
    fun z b => Quotient.lift (fun x => k (x,b)) (hrel b) z
  have hfm (x : KPCuspCharts.Horizontal F) (b : KPCuspCharts.Shape F) :
      f (QuotientAddGroup.mk x) b = k (x,b) := rfl
  obtain ⟨hc, hi⟩ := horizontal_average_continuous_invariant G μ hμ hprob f hkc hki
  refine ⟨f,hfm,?_,?_⟩
  · have hp : Continuous (fun b : KPCuspCharts.Shape F =>
        ((0 : KPCuspCharts.Horizontal F), b)) := continuous_const.prodMk continuous_id
    have hh := hc.comp hp
    change Continuous (fun b : KPCuspCharts.Shape F => ∫ z, f z b ∂μ) at hh
    exact hh
  · intro b v
    obtain ⟨e,he⟩ := v.property
    obtain ⟨s,hs⟩ := D.surjective e.toMul
    have hi' := hi s ((0 : KPCuspCharts.Horizontal F),b)
    obtain ⟨A,hA,hc⟩ := D.upper s.val s.property
    rw [G.crossAction_formula s A hA hc] at hi'
    change (∫ z, f z (b + KPCuspLogShape.logarithm F hF D.E D.integralUnits
      (Additive.ofMul (D.ratio s))) ∂μ) = _ at hi'
    rw [hs] at hi'
    change (∫ z, f z (b + KPCuspLogShape.logarithm F hF D.E D.integralUnits e) ∂μ) = _ at hi'
    rw [he] at hi'
    exact hi'

private theorem integral_lift_scale
    {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [MeasurableSpace X] [BorelSpace X] [PolishSpace X]
    {L : AddSubgroup X} [Countable L] [T2Space (X ⧸ L)] [SecondCountableTopology (X ⧸ L)]
    (ν : Measure X) [ν.IsAddHaarMeasure] [ν.IsAddRightInvariant] [SigmaFinite ν]
    (μ : Measure (X ⧸ L)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    {A : Set X} (hA : IsAddFundamentalDomain L.op A ν) (hAfin : ν A ≠ ⊤)
    (f : X ⧸ L → ℝ) (hf : AEStronglyMeasurable f μ) :
    (∫ x in A, f (QuotientAddGroup.mk x) ∂ν) = (ν A).toReal * ∫ z, f z ∂μ := by
  let μ' : Measure (X ⧸ L) := ν A • μ
  letI : Measure.IsAddLeftInvariant μ' := inferInstanceAs (Measure.IsAddLeftInvariant (ν A • μ))
  letI : IsFiniteMeasure μ' := by
    dsimp [μ']
    exact ⟨by simp [hAfin.lt_top]⟩
  letI : HasAddFundamentalDomain L.op X ν := hA.hasAddFundamentalDomain ν
  letI : AddQuotientMeasureEqMeasurePreimage ν μ' :=
    leftInvariantIsAddQuotientMeasureEqMeasurePreimage ν (by
      rw [hA.covolume_eq_volume ν]
      simp [μ'])
  have hmp := measurePreserving_quotientAddGroup_mk_of_AddQuotientMeasureEqMeasurePreimage ν hA μ'
  have hm : AEStronglyMeasurable f μ' := hf.smul_measure (ν A)
  rw [← hmp.map_eq] at hm
  rw [← integral_map hmp.measurable.aemeasurable hm, hmp.map_eq]
  simp [μ', integral_smul_measure]

private theorem kernelLattice_one {F : Type} [Field F] [NumberField F]
  {S : Subgroup (KPCuspArithmetic.PGL2 F)} (D : KPCuspCharts.ParabolicData F S) :
  KPCuspGenuineMonodromy.kernelLattice S D (1 : S →* rootsOfUnity 3 F) = D.L := by
  ext x
  simp [KPCuspGenuineMonodromy.kernelLattice]
private theorem fullTorus_probability_haar {F : Type} [Field F] [NumberField F]
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {S : Subgroup (KPCuspArithmetic.PGL2 F)} {D : KPCuspCharts.ParabolicData F S}
    (G : KPCuspCharts.ChartOutput F hF S D) :
    ∃ μ : Measure (KPCuspCharts.Torus F D.L), μ.IsAddHaarMeasure ∧ IsProbabilityMeasure μ := by
  obtain ⟨hd,hL⟩ := G.lattice
  letI := hd
  letI : DiscreteTopology (KPCuspCharts.translationLattice F D.L) := hd
  letI := G.compact_torus
  let μ := Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts (KPCuspCharts.Torus F D.L))
  refine ⟨μ,inferInstance,?_⟩
  constructor
  exact Measure.addHaarMeasure_self
set_option maxHeartbeats 600000 in

theorem cutoff_verticalFlux_exact_domain_logLattice_periodic
    {F : Type} [Field F] [NumberField F]
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {S : Subgroup (KPCuspArithmetic.PGL2 F)} {D : KPCuspCharts.ParabolicData F S}
    (G : KPCuspCharts.ChartOutput F hF S D)
    {T : ℝ} (u : KPArch.Space (KPCuspLogShape.dimension F) → ℝ)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) u
      {z | T < KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F) z})
    (hinv : ∀ p q : {p : KPCuspCharts.Coordinates F // T < p.2},
      KPCuspCharts.highRelation F S T p q →
      u (KPCuspCharts.toArch F p.val) = u (KPCuspCharts.toArch F q.val))
    (a : ℝ → ℝ) (ha : CompactRadialTest T a) (t : ℝ)
    (A : Set (KPCuspCharts.Horizontal F)) (hAm : MeasurableSet A) (hAb : Bornology.IsBounded A)
    (hA : ∀ y : KPCuspCharts.Horizontal F, ∃! l : D.L, y + KPCuspCharts.embedding F l.val ∈ A)
    (b : KPCuspCharts.Shape F) (v : KPCuspLogShape.logLattice F hF D.E D.integralUnits)
    (i : Fin (KPCuspLogShape.dimension F)) :
    (∫ x in A, (cutoffScalarFlux (KPCuspLogShape.dimension F) u a
      (real _ (KPCuspCharts.toArch F ((x,b + v.val),t))) i 0).re) =
    ∫ x in A, (cutoffScalarFlux (KPCuspLogShape.dimension F) u a
      (real _ (KPCuspCharts.toArch F ((x,b),t))) i 0).re := by
  obtain ⟨hd,hL⟩ := G.lattice
  letI := hd
  letI : DiscreteTopology (KPCuspCharts.translationLattice F D.L) := hd
  letI : Countable (KPCuspCharts.translationLattice F D.L) := countable_of_Lindelof_of_discrete
  obtain ⟨μ,hμ,hprob⟩ := fullTorus_probability_haar G
  letI := hμ
  letI := hprob
  let ρ : S →* rootsOfUnity 3 F := 1
  have heq : KPCuspGenuineMonodromy.kernelLattice S D ρ = D.L := kernelLattice_one D
  have hx := cutoff_verticalFlux_haar_average_logLattice_periodic (ρ := ρ) G u hu hinv a ha t
  unfold KPCuspGenuineMonodromy.KernelTorus at hx
  rw [heq] at hx
  obtain ⟨f,hf,hc,hp⟩ := hx μ hμ hprob i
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
    refine ⟨⟨AddOpposite.op l.val, l.property⟩, ?_, ?_⟩
    · exact ha
    · intro k hk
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
  have hfc (b : KPCuspCharts.Shape F) : Continuous (fun z => f z b) := by
    apply (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr
    simp_rw [Function.comp_def,hf]
    have hr : ContDiff ℝ (⊤ : ℕ∞) (fun x : KPCuspCharts.Horizontal F =>
        real (KPCuspLogShape.dimension F) (KPCuspCharts.toArch F ((x,b),t))) := by
      exact (smooth_real _).comp (((KPCuspCharts.toArch_contDiff F).of_le (by simp)).comp
        ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const))
    exact (Complex.reCLM.contDiff.comp
      ((cutoff_flux_component_contDiff _ u hu a ha i 0).comp hr)).continuous
  have hscale (b : KPCuspCharts.Shape F) := integral_lift_scale volume μ hfd
    hAb.measure_lt_top.ne (fun z => f z b) (hfc b).aestronglyMeasurable
  simp_rw [hf] at hscale
  rw [hscale,hscale,hp]

private theorem bounded_setIntegral_hasDerivAt
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    [MeasurableSpace H] [BorelSpace H]
    (μ : Measure H) [IsFiniteMeasureOnCompacts μ]
    (A : Set H) (hAm : MeasurableSet A) (hAb : Bornology.IsBounded A)
    (f : H → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (w : H) :
    HasDerivAt (fun r : ℝ => ∫ x in A, f (x + r • w) ∂μ)
      (∫ x in A, fderiv ℝ f x w ∂μ) 0 := by
  letI : IsFiniteMeasure (μ.restrict A) := isFiniteMeasure_restrict.mpr hAb.measure_lt_top.ne
  have hc : IsCompact (closure A) := Metric.isCompact_of_isClosed_isBounded isClosed_closure hAb.closure
  have hdc : Continuous (fun p : ℝ × H => fderiv ℝ f (p.2 + p.1 • w) w) :=
    ((hf.continuous_fderiv (by simp)).comp
      (continuous_snd.add (continuous_fst.smul continuous_const))).clm_apply continuous_const
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod hc).exists_bound_of_continuousOn hdc.continuousOn
  have hfi : Integrable f (μ.restrict A) :=
    hf.continuous.continuousOn.integrableOn_compact hc |>.mono_set subset_closure
  have hi := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ.restrict A) (x₀ := (0 : ℝ))
    (F := fun r x => f (x + r • w)) (F' := fun r x => fderiv ℝ f (x + r • w) w)
    (bound := fun _ => C) (Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))
    (Eventually.of_forall fun r => (hf.continuous.comp (continuous_id.add (continuous_const (y := r • w)))).aestronglyMeasurable)
    (by simpa using hfi)
    (by simpa using (hf.continuous_fderiv (by simp)).clm_apply continuous_const |>.aestronglyMeasurable)
    ?_ (integrable_const C) ?_
  · simpa using hi.2
  · filter_upwards [ae_restrict_mem hAm] with x hx
    intro r hr
    exact hC (r,x) ⟨hr,subset_closure hx⟩
  · apply Eventually.of_forall
    intro x r hr
    exact (hf.differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt r
      (by simpa using ((hasDerivAt_id r).smul_const w).const_add x)

private theorem periodic_setIntegral_translate_haar
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [μ.IsAddHaarMeasure]
    (K : AddSubgroup H) [Countable K]
    (A : Set H) (hAm : MeasurableSet A)
    (hA : ∀ x : H, ∃! k : K, x + k.val ∈ A)
    (f : H → ℝ) (hf : ∀ (k : K) x, f (x + k.val) = f x) (v : H) :
    (∫ x in A, f (x + v) ∂μ) = ∫ x in A, f x ∂μ := by
  have hd : IsAddFundamentalDomain K A μ := by
    apply IsAddFundamentalDomain.mk' hAm.nullMeasurableSet
    intro x
    change ∃! k : K, k.val + x ∈ A
    simpa [add_comm] using hA x
  let B := (fun x => x - v) ⁻¹' A
  have hd' : IsAddFundamentalDomain K B μ := by
    apply IsAddFundamentalDomain.mk'
    · exact (hAm.preimage (continuous_id.sub continuous_const).measurable).nullMeasurableSet
    · intro x
      change ∃! k : K, (k.val + x) - v ∈ A
      simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hA (x - v)
  have hm := measurePreserving_add_right μ v
  have hh := hm.setIntegral_preimage_emb (Homeomorph.addRight v).measurableEmbedding f B
  have he : (fun x => x + v) ⁻¹' B = A := by ext x; simp [B]
  rw [he] at hh
  refine hh.trans (hd'.setIntegral_eq hd ?_)
  intro k x
  change f (k.val + x) = f x
  simpa [add_comm] using hf k x

variable {F : Type} [Field F] [NumberField F]
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {S : Subgroup (KPCuspArithmetic.PGL2 F)} {D : KPCuspCharts.ParabolicData F S}

private theorem periodic_setIntegral_translate
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [MeasureSpace H] [BorelSpace H] [(volume : Measure H).IsAddHaarMeasure] (K : AddSubgroup H) [Countable K]
    (A : Set H) (hAm : MeasurableSet A)
    (hA : ∀ x : H, ∃! k : K, x + k.val ∈ A)
    (f : H → ℂ) (hf : ∀ (k : K) x, f (x + k.val) = f x) (v : H) :
    (∫ x in A, f (x + v) ∂volume) = ∫ x in A, f x ∂volume := by
  have hd : IsAddFundamentalDomain K A volume := by
    apply IsAddFundamentalDomain.mk' hAm.nullMeasurableSet
    intro x
    change ∃! k : K, k.val + x ∈ A
    simpa [add_comm] using hA x
  let B := (fun x => x - v) ⁻¹' A
  have hd' : IsAddFundamentalDomain K B volume := by
    apply IsAddFundamentalDomain.mk'
    · exact (hAm.preimage (continuous_id.sub continuous_const).measurable).nullMeasurableSet
    · intro x
      change ∃! k : K, (k.val + x) - v ∈ A
      simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hA (x - v)
  have hm := measurePreserving_add_right (volume : Measure H) v
  have hh := hm.setIntegral_preimage_emb (Homeomorph.addRight v).measurableEmbedding f B
  have he : (fun x => x + v) ⁻¹' B = A := by ext x; simp [B]
  rw [he] at hh
  refine hh.trans (hd'.setIntegral_eq hd ?_)
  intro k x
  change f (k.val + x) = f x
  simpa [add_comm] using hf k x
private theorem periodic_setIntegral_fderiv_zero
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    [MeasureSpace H] [BorelSpace H] [(volume : Measure H).IsAddHaarMeasure]
    (K : AddSubgroup H) [Countable K] (A : Set H) (hAm : MeasurableSet A)
    (hAb : Bornology.IsBounded A) (hA : ∀ x : H, ∃! k : K, x + k.val ∈ A)
    (f : H → ℂ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hp : ∀ (k : K) x, f (x + k.val) = f x) (w : H) :
    (∫ x in A, fderiv ℝ f x w ∂volume) = 0 := by
  letI : IsFiniteMeasure (volume.restrict A) := isFiniteMeasure_restrict.mpr hAb.measure_lt_top.ne
  have hc : IsCompact (closure A) := Metric.isCompact_of_isClosed_isBounded isClosed_closure hAb.closure
  have hdc : Continuous (fun p : ℝ × H => fderiv ℝ f (p.2 + p.1 • w) w) :=
    ((hf.continuous_fderiv (by simp)).comp
      (continuous_snd.add (continuous_fst.smul continuous_const))).clm_apply continuous_const
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hc).exists_bound_of_continuousOn hdc.continuousOn
  have hfi : Integrable f (volume.restrict A) :=
    (hf.continuous.continuousOn.integrableOn_compact hc).mono_set (subset_closure)
  have hi := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict A) (x₀ := (0 : ℝ))
    (F := fun s x => f (x + s • w)) (F' := fun s x => fderiv ℝ f (x + s • w) w)
    (bound := fun _ => C) (Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))
    (Eventually.of_forall fun s => (hf.continuous.comp (continuous_id.add (continuous_const (y := s • w)))).aestronglyMeasurable)
    (by simpa using hfi)
    (by simpa using ((hf.continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable)
    ?_ (integrable_const C) ?_
  · have he : (fun s : ℝ => ∫ x in A, f (x + s • w)) = fun _ => ∫ x in A, f x := by
      funext s
      exact periodic_setIntegral_translate K A hAm hA f hp (s • w)
    have hz := (hasDerivAt_const (0 : ℝ) (∫ x in A, f x)).unique (he ▸ hi.2)
    simpa using hz.symm
  · filter_upwards [ae_restrict_mem hAm] with x hx
    intro s hs
    exact hC (s,x) ⟨hs, subset_closure hx⟩
  · apply Eventually.of_forall
    intro x s hs
    exact (hf.differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt s
      (by simpa using ((hasDerivAt_id s).smul_const w |>.const_add x))
 def horizontalShift {F : Type} [Field F] [NumberField F] (l : F) : Space (KPCuspLogShape.dimension F) :=
  real (KPCuspLogShape.dimension F) (fun i => (KPCuspCharts.embedding F l i, 0))
private theorem shift_arch {F : Type} [Field F] [NumberField F]
    (l : F) (q : Space (KPCuspLogShape.dimension F)) :
    arch (KPCuspLogShape.dimension F) (q + horizontalShift l) =
      fun i => ((arch (KPCuspLogShape.dimension F) q i).1 + KPCuspCharts.embedding F l i,
        (arch (KPCuspLogShape.dimension F) q i).2) := by
  ext i <;> simp [arch, horizontalShift, real, Complex.ext_iff]
private theorem u_horizontalShift_invariant
    {F : Type} [Field F] [NumberField F]
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {S : Subgroup (KPCuspArithmetic.PGL2 F)} {D : KPCuspCharts.ParabolicData F S}
    (G : KPCuspCharts.ChartOutput F hF S D) {T : ℝ}
    (u : KPArch.Space (KPCuspLogShape.dimension F) → ℝ)
    (hinv : ∀ p q : {p : KPCuspCharts.Coordinates F // T < p.2},
      KPCuspCharts.highRelation F S T p q →
      u (KPCuspCharts.toArch F p.val) = u (KPCuspCharts.toArch F q.val))
    (l : D.L) (q : Space (KPCuspLogShape.dimension F))
    (hq : T < KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F) (arch (KPCuspLogShape.dimension F) q)) :
    u (arch (KPCuspLogShape.dimension F) (q + horizontalShift l.val)) =
      u (arch (KPCuspLogShape.dimension F) q) := by
  let z := arch (KPCuspLogShape.dimension F) q
  let p := (KPCuspCharts.toArchHomeomorph F G.positive_dimension).symm z
  have hp : T < p.2 := hq
  let p' : {p : KPCuspCharts.Coordinates F // T < p.2} := ⟨p, hp⟩
  let r' : {p : KPCuspCharts.Coordinates F // T < p.2} :=
    ⟨((p.1.1 + KPCuspCharts.embedding F l.val, p.1.2), p.2), hp⟩
  have he : KPCuspCharts.toArch F p = z := (KPCuspCharts.toArchHomeomorph F G.positive_dimension).apply_symm_apply z
  have hr : KPCuspCharts.highRelation F S T r' p' := by
    refine ⟨D.inclusion (Multiplicative.ofAdd l), ?_⟩
    change KPCuspSiegel.action F _ (KPCuspCharts.toArch F p) = _
    exact G.unipotent_action l p
  have hh := hinv r' p' hr
  rw [he] at hh
  rw [shift_arch]
  convert hh using 1
  congr 1
  ext i
  · have hei := congrFun he i
    simpa [KPCuspCharts.toArch, z, r'] using (congrArg Prod.fst hei).symm
  · have hei := congrFun he i
    simpa [KPCuspCharts.toArch, z, r'] using (congrArg Prod.snd hei).symm
private theorem cutoff_flux_horizontalShift_invariant
    {F : Type} [Field F] [NumberField F]
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {S : Subgroup (KPCuspArithmetic.PGL2 F)} {D : KPCuspCharts.ParabolicData F S}
    (G : KPCuspCharts.ChartOutput F hF S D) {T : ℝ}
    (u : KPArch.Space (KPCuspLogShape.dimension F) → ℝ)
    (hinv : ∀ p q : {p : KPCuspCharts.Coordinates F // T < p.2},
      KPCuspCharts.highRelation F S T p q →
      u (KPCuspCharts.toArch F p.val) = u (KPCuspCharts.toArch F q.val))
    (a : ℝ → ℝ) (ha : CompactRadialTest T a)
    (l : D.L) (q : Space (KPCuspLogShape.dimension F)) (i : Fin (KPCuspLogShape.dimension F)) (k : Fin 3) :
    cutoffScalarFlux (KPCuspLogShape.dimension F) u a (q + horizontalShift l.val) i k =
      cutoffScalarFlux (KPCuspLogShape.dimension F) u a q i k := by
  let d := KPCuspLogShape.dimension F
  let m := fun q : Space d => KPCuspLogShape.meanHeight d (arch d q)
  have hm (r : Space d) : m (r + horizontalShift l.val) = m r := by
    simp [m, arch, horizontalShift, real, KPCuspLogShape.meanHeight]
  by_cases hq : m q ∈ tsupport a
  · have hmc : Continuous m := by
      unfold m KPCuspLogShape.meanHeight
      apply Continuous.div_const
      apply continuous_finsetSum
      intro j hj
      exact (EuclideanSpace.proj (𝕜 := ℝ) (j, (2 : Fin 3))).continuous
    have hn : ∀ᶠ r in 𝓝 q, T < m r :=
      (isOpen_lt continuous_const hmc).mem_nhds (ha.2.2 hq)
    have he : (fun r : Space d => (u (arch d (r + horizontalShift l.val)) : ℂ)) =ᶠ[𝓝 q]
        (fun r : Space d => (u (arch d r) : ℂ)) := by
      filter_upwards [hn] with r hr
      rw [u_horizontalShift_invariant G u hinv l r hr]
    have hd : fderiv ℝ (fun r => (u (arch d r) : ℂ)) (q + horizontalShift l.val) =
        fderiv ℝ (fun r => (u (arch d r) : ℂ)) q := by
      rw [← fderiv_comp_add_right (𝕜 := ℝ) (x := q) (horizontalShift l.val)]
      exact he.fderiv_eq
    have hv : (q + horizontalShift l.val) (i,2) = q (i,2) := by
      simp [horizontalShift, real]
    change (a (m (q + horizontalShift l.val)) : ℂ) * scalarDifferential d u (q + horizontalShift l.val) i k =
      (a (m q) : ℂ) * scalarDifferential d u q i k
    rw [hm]
    congr 1
    fin_cases k <;> simp [differential, scalarDifferential, coordinateDerivative, hd, hv]
  · change (a (m (q + horizontalShift l.val)) : ℂ) * _ = (a (m q) : ℂ) * _
    simp [hm, image_eq_zero_of_notMem_tsupport hq]
 def horizontalRealLinear (d : ℕ) : (Fin d → ℂ) →L[ℝ] Space d :=
  LinearMap.toContinuousLinearMap {
    toFun x := real d (fun i => (x i, 0))
    map_add' := by intro x y; ext ⟨i,k⟩; fin_cases k <;> simp [real]
    map_smul' := by intro r x; ext ⟨i,k⟩; fin_cases k <;> simp [real, Complex.real_smul] }
 def sliceOrigin {F : Type} [Field F] [NumberField F] (b : KPCuspCharts.Shape F) (t : ℝ) :=
  real (KPCuspLogShape.dimension F) (KPCuspCharts.toArch F ((0,b),t))
private theorem slice_real_eq {F : Type} [Field F] [NumberField F]
    (b : KPCuspCharts.Shape F) (t : ℝ) (x : KPCuspCharts.Horizontal F) :
    real (KPCuspLogShape.dimension F) (KPCuspCharts.toArch F ((x,b),t)) =
      horizontalRealLinear (KPCuspLogShape.dimension F) x + sliceOrigin b t := by
  ext ⟨i,k⟩; fin_cases k <;> simp [real, KPCuspCharts.toArch, horizontalRealLinear, sliceOrigin]
private theorem horizontalRealLinear_coord (d : ℕ) (i : Fin d) (k : Fin 2) :
    horizontalRealLinear d (Pi.single i (if k = 0 then 1 else Complex.I)) =
      coordinateVector d i (k.castLE (by decide)) := by
  ext ⟨j,l⟩
  by_cases hj : j = i
  all_goals fin_cases k <;> fin_cases l <;>
    simp [horizontalRealLinear, real, coordinateVector, PiLp.toLp_apply, Pi.single_apply,
      PiLp.proj_apply, ← ite_and, and_comm, hj]
private theorem slice_coordinateDerivative_eq
    {F : Type} [Field F] [NumberField F]
    (f : Space (KPCuspLogShape.dimension F) → ℂ) (hf : Differentiable ℝ f)
    (b : KPCuspCharts.Shape F) (t : ℝ) (x : KPCuspCharts.Horizontal F)
    (i : Fin (KPCuspLogShape.dimension F)) (k : Fin 2) :
    fderiv ℝ (fun x => f (real (KPCuspLogShape.dimension F) (KPCuspCharts.toArch F ((x,b),t)))) x
      (Pi.single i (if k = 0 then 1 else Complex.I)) =
    coordinateDerivative (KPCuspLogShape.dimension F) i (k.castLE (by decide)) f
      (real (KPCuspLogShape.dimension F) (KPCuspCharts.toArch F ((x,b),t))) := by
  simp_rw [slice_real_eq]
  have hh := (hf _).hasFDerivAt.comp x
    (((horizontalRealLinear (KPCuspLogShape.dimension F)).hasFDerivAt).add_const (sliceOrigin b t))
  have hh' := hh.fderiv
  simp only [Function.comp_def] at hh'
  rw [hh']
  simp only [ContinuousLinearMap.comp_apply, horizontalRealLinear_coord, coordinateDerivative]
private theorem cutoff_flux_slice_periodic
    {F : Type} [Field F] [NumberField F]
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {S : Subgroup (KPCuspArithmetic.PGL2 F)} {D : KPCuspCharts.ParabolicData F S}
    (G : KPCuspCharts.ChartOutput F hF S D) {T : ℝ}
    (u : KPArch.Space (KPCuspLogShape.dimension F) → ℝ)
    (hinv : ∀ p q : {p : KPCuspCharts.Coordinates F // T < p.2},
      KPCuspCharts.highRelation F S T p q →
      u (KPCuspCharts.toArch F p.val) = u (KPCuspCharts.toArch F q.val))
    (a : ℝ → ℝ) (ha : CompactRadialTest T a) (b : KPCuspCharts.Shape F) (t : ℝ)
    (l : D.L) (x : KPCuspCharts.Horizontal F) (i : Fin (KPCuspLogShape.dimension F)) (k : Fin 3) :
    cutoffScalarFlux (KPCuspLogShape.dimension F) u a
      (real (KPCuspLogShape.dimension F) (KPCuspCharts.toArch F ((x + KPCuspCharts.embedding F l.val,b),t))) i k =
    cutoffScalarFlux (KPCuspLogShape.dimension F) u a
      (real (KPCuspLogShape.dimension F) (KPCuspCharts.toArch F ((x,b),t))) i k := by
  have he : real (KPCuspLogShape.dimension F) (KPCuspCharts.toArch F ((x + KPCuspCharts.embedding F l.val,b),t)) =
      real (KPCuspLogShape.dimension F) (KPCuspCharts.toArch F ((x,b),t)) + horizontalShift l.val := by
    ext ⟨j,r⟩; fin_cases r <;> simp [real, KPCuspCharts.toArch, horizontalShift]
  rw [he]
  exact cutoff_flux_horizontalShift_invariant G u hinv a ha l _ i k

theorem cutoff_horizontalDivergence_integral_zero
    (G : KPCuspCharts.ChartOutput F hF S D)
    {T : ℝ} (u : KPArch.Space (KPCuspLogShape.dimension F) → ℝ)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) u
      {z | T < KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F) z})
    (hinv : ∀ p q : {p : KPCuspCharts.Coordinates F // T < p.2},
      KPCuspCharts.highRelation F S T p q →
      u (KPCuspCharts.toArch F p.val) = u (KPCuspCharts.toArch F q.val))
    (a : ℝ → ℝ) (ha : CompactRadialTest T a) (t : ℝ)
    (A : Set (KPCuspCharts.Horizontal F))
    (hAm : MeasurableSet A) (hAb : Bornology.IsBounded A)
    (hA : ∀ y : KPCuspCharts.Horizontal F, ∃! l : D.L,
      y + KPCuspCharts.embedding F l.val ∈ A)
    (b : KPCuspCharts.Shape F) :
    (∫ x in A, horizontalDivergence F
      (cutoffScalarFlux (KPCuspLogShape.dimension F) u a) (x,b) t ∂volume) = 0 := by
  let d := KPCuspLogShape.dimension F
  let W := cutoffScalarFlux d u a
  let K := KPCuspCharts.translationLattice F D.L
  have hAK : ∀ x : KPCuspCharts.Horizontal F, ∃! k : K, x + k.val ∈ A := by
    intro x
    obtain ⟨l,hl,hlu⟩ := hA x
    refine ⟨⟨KPCuspCharts.embedding F l.val, ?_⟩,hl,?_⟩
    · exact ⟨l.val,l.property,rfl⟩
    · intro k hk
      obtain ⟨r,hr,he⟩ := k.property
      have hu' := hlu ⟨r,hr⟩ (by simpa [he] using hk)
      apply Subtype.ext
      simpa [he] using congrArg (fun l : D.L => KPCuspCharts.embedding F l.val) hu'
  letI : Countable F := (Module.finBasis ℚ F).repr.injective.countable
  letI : Countable K := by
    have hh : Function.Surjective (fun l : D.L => (⟨KPCuspCharts.embedding F l.val, ⟨l.val,l.property,rfl⟩⟩ : K)) := by
      intro k
      obtain ⟨r,hr,he⟩ := k.property
      exact ⟨⟨r,hr⟩, Subtype.ext he⟩
    exact Function.Surjective.countable hh
  have hs (i : Fin d) (k : Fin 3) : ContDiff ℝ (⊤ : ℕ∞) (fun x => W x i k) :=
    cutoff_flux_component_contDiff d u hu a ha i k
  have hp (i : Fin d) (k : Fin 3) (l : K) (x : KPCuspCharts.Horizontal F) :
      W (real d (KPCuspCharts.toArch F ((x + l.val,b),t))) i k =
      W (real d (KPCuspCharts.toArch F ((x,b),t))) i k := by
    obtain ⟨r,hr,he⟩ := l.property
    rw [← he]
    exact cutoff_flux_slice_periodic G u hinv a ha b t ⟨r,hr⟩ x i k
  have hsc : ContDiff ℝ (⊤ : ℕ∞) (fun x : KPCuspCharts.Horizontal F =>
      real d (KPCuspCharts.toArch F ((x,b),t))) := by
    change ContDiff ℝ (⊤ : ℕ∞) (fun x => real (KPCuspLogShape.dimension F) (KPCuspCharts.toArch F ((x,b),t)))
    simp_rw [slice_real_eq]
    exact (horizontalRealLinear d).contDiff.add contDiff_const
  have hz (i : Fin d) (k : Fin 2) :
      (∫ x in A, coordinateDerivative d i (k.castLE (by decide)) (fun q => W q i (if k = 0 then 1 else 2))
        (real d (KPCuspCharts.toArch F ((x,b),t)))) = 0 := by
    have hd' (x : KPCuspCharts.Horizontal F) := slice_coordinateDerivative_eq
      (fun q => W q i (if k = 0 then 1 else 2)) ((hs i _).differentiable (by simp)) b t x i k
    change (∫ x in A, coordinateDerivative (KPCuspLogShape.dimension F) i (k.castLE (by decide))
      (fun q => W q i (if k = 0 then 1 else 2))
      (real (KPCuspLogShape.dimension F) (KPCuspCharts.toArch F ((x,b),t)))) = 0
    simp_rw [← hd']
    exact periodic_setIntegral_fderiv_zero K A hAm hAb hAK _ ((hs i _).comp hsc)
      (hp i _) (Pi.single i (if k = 0 then 1 else Complex.I))
  have hc (i : Fin d) (j k : Fin 3) : Continuous (fun x : KPCuspCharts.Horizontal F =>
      coordinateDerivative d i j (fun q => W q i k) (real d (KPCuspCharts.toArch F ((x,b),t)))) :=
    (((hs i k).continuous_fderiv (by simp)).clm_apply continuous_const).comp hsc.continuous
  have hint (i : Fin d) (j k : Fin 3) : IntegrableOn (fun x : KPCuspCharts.Horizontal F =>
      coordinateDerivative d i j (fun q => W q i k) (real d (KPCuspCharts.toArch F ((x,b),t)))) A :=
    ((hc i j k).continuousOn.integrableOn_compact
      (Metric.isCompact_of_isClosed_isBounded isClosed_closure hAb.closure)).mono_set subset_closure
  have hre (i : Fin d) (j k : Fin 3) : IntegrableOn (fun x : KPCuspCharts.Horizontal F =>
      (coordinateDerivative d i j (fun q => W q i k) (real d (KPCuspCharts.toArch F ((x,b),t)))).re) A :=
    (hint i j k).re
  have hz0 (i : Fin d) : (∫ x in A, (coordinateDerivative d i 0 (fun q => W q i 1)
      (real d (KPCuspCharts.toArch F ((x,b),t)))).re) = 0 := by
    rw [show (∫ x in A, (coordinateDerivative d i 0 (fun q => W q i 1) (real d (KPCuspCharts.toArch F ((x,b),t)))).re) =
      (∫ x in A, coordinateDerivative d i 0 (fun q => W q i 1) (real d (KPCuspCharts.toArch F ((x,b),t)))).re from
      Complex.reCLM.integral_comp_comm (hint i 0 1)]
    simpa using congrArg Complex.re (hz i 0)
  have hz1 (i : Fin d) : (∫ x in A, (coordinateDerivative d i 1 (fun q => W q i 2)
      (real d (KPCuspCharts.toArch F ((x,b),t)))).re) = 0 := by
    rw [show (∫ x in A, (coordinateDerivative d i 1 (fun q => W q i 2) (real d (KPCuspCharts.toArch F ((x,b),t)))).re) =
      (∫ x in A, coordinateDerivative d i 1 (fun q => W q i 2) (real d (KPCuspCharts.toArch F ((x,b),t)))).re from
      Complex.reCLM.integral_comp_comm (hint i 1 2)]
    simpa using congrArg Complex.re (hz i 1)
  have he : (fun x : KPCuspCharts.Horizontal F => horizontalDivergence F W (x,b) t) =
      fun x => ∑ i : Fin d, (Real.exp (t + b.val i) *
        (coordinateDerivative d i 0 (fun q => W q i 1) (real d (KPCuspCharts.toArch F ((x,b),t)))).re +
        Real.exp (t + b.val i) *
        (coordinateDerivative d i 1 (fun q => W q i 2) (real d (KPCuspCharts.toArch F ((x,b),t)))).re) := by
    funext x
    unfold horizontalDivergence
    dsimp only
    apply Finset.sum_congr rfl
    intro i hi
    have hheight : (real d (KPCuspCharts.toArch F ((x,b),t))) (i,2) = t + b.val i := by
      simp [real, KPCuspCharts.toArch]
    dsimp only [d] at hheight
    rw [hheight]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rfl
  change (∫ x in A, horizontalDivergence F W (x,b) t) = 0
  rw [he, integral_finsetSum]
  · apply Finset.sum_eq_zero
    intro i hi
    rw [integral_add ((hre i 0 1).const_mul _) ((hre i 1 2).const_mul _),
      integral_const_mul, integral_const_mul, hz0, hz1]
    simp
  · intro i hi
    exact ((hre i 0 1).const_mul _).add ((hre i 1 2).const_mul _)

theorem cutoff_verticalFlux_shape_direction_integral_zero
    (G : KPCuspCharts.ChartOutput F hF S D)
    {T : ℝ} (u : KPArch.Space (KPCuspLogShape.dimension F) → ℝ)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) u
      {z | T < KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F) z})
    (hinv : ∀ p q : {p : KPCuspCharts.Coordinates F // T < p.2},
      KPCuspCharts.highRelation F S T p q →
      u (KPCuspCharts.toArch F p.val) = u (KPCuspCharts.toArch F q.val))
    (a : ℝ → ℝ) (ha : CompactRadialTest T a) (t : ℝ)
    (A : Set (KPCuspCharts.Horizontal F)) (B : Set (KPCuspCharts.Shape F))
    (hAm : MeasurableSet A) (hAb : Bornology.IsBounded A)
    (hBm : MeasurableSet B) (hBb : Bornology.IsBounded B)
    (hA : ∀ y : KPCuspCharts.Horizontal F, ∃! l : D.L,
      y + KPCuspCharts.embedding F l.val ∈ A)
    (hB : ∀ b : KPCuspCharts.Shape F,
      ∃! v : KPCuspLogShape.logLattice F hF D.E D.integralUnits, b + v.val ∈ B)
    (i : Fin (KPCuspLogShape.dimension F)) (w : KPCuspCharts.Shape F) :
    (∫ c in A ×ˢ B, fderiv ℝ (fun c : KPCuspCharts.Cross F =>
      (cutoffScalarFlux (KPCuspLogShape.dimension F) u a
        (real _ (KPCuspCharts.toArch F (c,t))) i 0).re) c (0,w)
      ∂volume.prod G.shapeMeasure) = 0 := by
  let d := KPCuspLogShape.dimension F
  let k : KPCuspCharts.Cross F → ℝ := fun c =>
    (cutoffScalarFlux d u a (real d (KPCuspCharts.toArch F (c,t))) i 0).re
  have hkc : ContDiff ℝ (⊤ : ℕ∞) k :=
    Complex.reCLM.contDiff.comp ((cutoff_flux_component_contDiff d u hu a ha i 0).comp
      ((smooth_real d).comp (((KPCuspCharts.toArch_contDiff F).of_le (by simp)).comp
        (contDiff_id.prodMk contDiff_const))))
  letI := G.haar_shapeMeasure
  let K := (KPCuspLogShape.logLattice F hF D.E D.integralUnits).toAddSubgroup
  letI : DiscreteTopology K := KPCuspLogShape.logarithm_discrete F hF D.E D.integralUnits
  letI : Countable K := countable_of_Lindelof_of_discrete
  have hav (v : K) (b : KPCuspCharts.Shape F) :
      (∫ x in A, k (x,b + v.val)) = ∫ x in A, k (x,b) :=
    cutoff_verticalFlux_exact_domain_logLattice_periodic G u hu hinv a ha t A hAm hAb hA b v i
  have hb : Bornology.IsBounded (A ×ˢ B) := hAb.prod hBb
  let μ : Measure (KPCuspCharts.Cross F) := volume.prod G.shapeMeasure
  letI : IsFiniteMeasureOnCompacts μ := inferInstance
  have hd := bounded_setIntegral_hasDerivAt (volume.prod G.shapeMeasure) (A ×ˢ B)
    (hAm.prod hBm) hb k hkc (0,w)
  have he : (fun r : ℝ => ∫ c in A ×ˢ B, k (c + r • (0,w)) ∂volume.prod G.shapeMeasure) =
      fun _ => ∫ c in A ×ˢ B, k c ∂volume.prod G.shapeMeasure := by
    funext r
    have hc : IsCompact (closure (A ×ˢ B)) :=
      Metric.isCompact_of_isClosed_isBounded isClosed_closure hb.closure
    have hi (r : ℝ) : IntegrableOn (fun c => k (c + r • (0,w))) (A ×ˢ B) (volume.prod G.shapeMeasure) :=
      ((hkc.continuous.comp (continuous_id.add continuous_const)).continuousOn.integrableOn_compact hc).mono_set subset_closure
    have hir := hi r
    rw [IntegrableOn, ← Measure.prod_restrict] at hir
    rw [← Measure.prod_restrict, integral_prod_symm _ hir]
    have hz := hi 0
    simp only [zero_smul,add_zero] at hz
    rw [IntegrableOn, ← Measure.prod_restrict] at hz
    rw [integral_prod_symm _ hz]
    simp only [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero]
    exact periodic_setIntegral_translate_haar G.shapeMeasure K B hBm hB
      (fun b => ∫ x in A, k (x,b)) hav (r • w)
  have hz := hd.unique (he ▸ hasDerivAt_const (0 : ℝ) (∫ c in A ×ˢ B, k c ∂volume.prod G.shapeMeasure))
  exact hz

theorem cutoff_shapeDivergence_rectangle_integral_zero
    (G : KPCuspCharts.ChartOutput F hF S D)
    {T : ℝ} (u : KPArch.Space (KPCuspLogShape.dimension F) → ℝ)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) u
      {z | T < KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F) z})
    (hinv : ∀ p q : {p : KPCuspCharts.Coordinates F // T < p.2},
      KPCuspCharts.highRelation F S T p q →
      u (KPCuspCharts.toArch F p.val) = u (KPCuspCharts.toArch F q.val))
    (a : ℝ → ℝ) (ha : CompactRadialTest T a) (t : ℝ)
    (A : Set (KPCuspCharts.Horizontal F)) (B : Set (KPCuspCharts.Shape F))
    (hAm : MeasurableSet A) (hAb : Bornology.IsBounded A)
    (hBm : MeasurableSet B) (hBb : Bornology.IsBounded B)
    (hA : ∀ y : KPCuspCharts.Horizontal F, ∃! l : D.L,
      y + KPCuspCharts.embedding F l.val ∈ A)
    (hB : ∀ b : KPCuspCharts.Shape F,
      ∃! v : KPCuspLogShape.logLattice F hF D.E D.integralUnits, b + v.val ∈ B) :
    (∫ c in A ×ˢ B, shapeDivergence F
      (cutoffScalarFlux (KPCuspLogShape.dimension F) u a) c t
      ∂volume.prod G.shapeMeasure) = 0 := by
  by_cases hd : KPCuspLogShape.dimension F ≤ 1
  · simp only [shapeDivergence_eq_zero_of_dimension_le_one hd, integral_zero]
  · let d := KPCuspLogShape.dimension F
    let W := cutoffScalarFlux d u a
    have hw (i : Fin d) : ContDiff ℝ (⊤ : ℕ∞) (fun q => W q i 0) :=
      cutoff_flux_component_contDiff d u hu a ha i 0
    let k : Fin d → KPCuspCharts.Cross F → ℝ := fun i c =>
      (W (real d (KPCuspCharts.toArch F (c,t))) i 0).re
    have hk (i : Fin d) : ContDiff ℝ (⊤ : ℕ∞) (k i) :=
      Complex.reCLM.contDiff.comp ((hw i).comp
        ((smooth_real d).comp (((KPCuspCharts.toArch_contDiff F).of_le (by simp)).comp
          (contDiff_id.prodMk contDiff_const))))
    have he (c : KPCuspCharts.Cross F) : shapeDivergence F W c t =
        ∑ i, fderiv ℝ (k i) c (0,projectedShapeDirection d G.positive_dimension i) := by
      rw [shapeDivergence_eq_sum_restricted_fderiv G.positive_dimension W
        (fun i => (hw i).differentiable (by simp))]
      apply Finset.sum_congr rfl
      intro i hi
      let g : KPCuspCharts.Cross F → ℂ := fun c => W (real d (KPCuspCharts.toArch F (c,t))) i 0
      have hg : Differentiable ℝ g := ((hw i).comp
        ((smooth_real d).comp (((KPCuspCharts.toArch_contDiff F).of_le (by simp)).comp
          (contDiff_id.prodMk contDiff_const)))).differentiable (by simp)
      have hb : HasFDerivAt (fun b : KPCuspCharts.Shape F => (c.1,b))
          (ContinuousLinearMap.inr ℝ (KPCuspCharts.Horizontal F) (KPCuspCharts.Shape F)) c.2 := by
        simpa using ((ContinuousLinearMap.inr ℝ (KPCuspCharts.Horizontal F) (KPCuspCharts.Shape F)).hasFDerivAt
          (x := c.2)).const_add (c.1,0)
      have h1 := (hg c).hasFDerivAt.comp c.2 hb
      have h2 := Complex.reCLM.hasFDerivAt.comp c (hg c).hasFDerivAt
      dsimp only [Function.comp_def] at h1 h2
      change HasFDerivAt (k i) (Complex.reCLM ∘L fderiv ℝ g c) c at h2
      rw [h1.fderiv, h2.fderiv]
      rfl
    letI := G.haar_shapeMeasure
    have hb : Bornology.IsBounded (A ×ˢ B) := hAb.prod hBb
    have hc : IsCompact (closure (A ×ˢ B)) :=
      Metric.isCompact_of_isClosed_isBounded isClosed_closure hb.closure
    have hint (i : Fin d) : IntegrableOn (fun c => fderiv ℝ (k i) c
        (0,projectedShapeDirection d G.positive_dimension i)) (A ×ˢ B) (volume.prod G.shapeMeasure) :=
      (((hk i).continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn.integrableOn_compact hc
        |>.mono_set subset_closure
    change (∫ c in A ×ˢ B, shapeDivergence F W c t ∂volume.prod G.shapeMeasure) = 0
    simp_rw [he]
    rw [integral_finsetSum Finset.univ (fun i hi => hint i)]
    apply Finset.sum_eq_zero
    intro i hi
    exact cutoff_verticalFlux_shape_direction_integral_zero G u hu hinv a ha t A B hAm hAb hBm hBb hA hB i
      (projectedShapeDirection d G.positive_dimension i)

end DedekindZetaZeroFree.KPCompactGreen.ScalarFluxDisintegration.Slice

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Sections.FullProductFlatFamily
section







noncomputable section
open scoped NumberField Classical NNReal
open NumberField

namespace DedekindZetaZeroFree.KPContFlatFullProductIwasawa

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

 def rawIwasawa (D : KPGlobalTorusBorelTwistCompatibility.IwasawaData F ζ hζ) :
    KPGlobalTorusBorelNormTwistTransport.IwasawaData F ζ hζ where
  K := D.K
  compact := D.compact
  decomposition := D.decomposition
  overlap := D.overlap

def iwasawaData : KPGlobalTorusBorelTwistCompatibility.IwasawaData F ζ hζ where
  K := PrincipalOfKP.iwasawaCompactSubgroupMax F ζ hζ
  compact := PrincipalOfKP.iwasawaCompactSubgroupMax_compact F ζ hζ
  decomposition := PrincipalOfKP.iwasawaCompactSubgroupMax_decomposition F ζ hζ
  overlap := KPLiteralChamber.compact_overlap F ζ hζ
    (PrincipalOfKP.iwasawaCompactSubgroupMax F ζ hζ)
    (PrincipalOfKP.iwasawaCompactSubgroupMax_compact F ζ hζ)

theorem complexCompactLift_mem
    (w : InfinitePlace F) (k : KPCplxCharacterHaar.ComplexSU2) :
    KPGlobalResidualConstruction.complexCompactLift F ζ hζ w k ∈
      (iwasawaData F ζ hζ).K :=
  PrincipalOfKP.complexCompactLift_mem_iwasawaCompactSubgroupMax F ζ hζ w k

def alpha (g : KPGlobalTorusFunctionData.G F ζ hζ) : ℝ :=
  Real.log (((KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ
    (iwasawaData F ζ hζ) g : ℝ≥0) : ℝ))

theorem alpha_borel_mul
    (h : KPGlobalTorusFunctionData.E F ζ hζ)
    (x : KPGlobalTorusFunctionData.Adeles F)
    (g : KPGlobalTorusFunctionData.G F ζ hζ) :
    alpha F ζ hζ ((h.val * KPGlobalTorusFunctionData.N F ζ hζ x) * g) =
      Real.log (((KPGlobalTorusFunctionData.delta F ζ hζ h : ℝ≥0) : ℝ)) +
        alpha F ζ hζ g := by
  have hnorm :
      KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ (iwasawaData F ζ hζ)
          ((h.val * KPGlobalTorusFunctionData.N F ζ hζ x) * g) =
        KPGlobalTorusFunctionData.delta F ζ hζ h *
          KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ
            (iwasawaData F ζ hζ) g :=
    KPGlobalTorusBorelNormTwistTransport.iwasawaNorm_borel_mul F ζ hζ
      (rawIwasawa F ζ hζ (iwasawaData F ζ hζ)) h x g
  have hd : (((KPGlobalTorusFunctionData.delta F ζ hζ h : ℝ≥0) : ℝ)) ≠ 0 :=
    NNReal.coe_ne_zero.mpr (Units.ne_zero _)
  have hn : (((KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ
      (iwasawaData F ζ hζ) g : ℝ≥0) : ℝ)) ≠ 0 :=
    NNReal.coe_ne_zero.mpr (Units.ne_zero _)
  simp only [alpha]
  rw [hnorm, Units.val_mul, NNReal.coe_mul, Real.log_mul hd hn]

theorem alpha_mul_compact
    (g : KPGlobalTorusFunctionData.G F ζ hζ)
    (k : (iwasawaData F ζ hζ).K) :
    alpha F ζ hζ (g * k.val) = alpha F ζ hζ g := by
  have hnorm :
      KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ (iwasawaData F ζ hζ)
          (g * k.val) =
        KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ
          (iwasawaData F ζ hζ) g :=
    KPGlobalTorusBorelNormTwistTransport.iwasawaNorm_right_compact F ζ hζ
      (rawIwasawa F ζ hζ (iwasawaData F ζ hζ)) g k
  simp only [alpha, hnorm]

end DedekindZetaZeroFree.KPContFlatFullProductIwasawa

end

section

noncomputable section
open scoped NumberField Classical NNReal
open NumberField

namespace DedekindZetaZeroFree.KPContFlatFullProductIwasawa

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

@[simp] theorem iwasawaData_K :
    (iwasawaData F ζ hζ).K =
      PrincipalOfKP.iwasawaCompactSubgroupMax F ζ hζ := rfl

@[simp] theorem alpha_one : alpha F ζ hζ 1 = 0 := by
  have hnorm :
      KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ (iwasawaData F ζ hζ) 1 = 1 :=
    KPGlobalTorusBorelNormTwistTransport.iwasawaNorm_compact F ζ hζ
      (rawIwasawa F ζ hζ (iwasawaData F ζ hζ)) (1 : (iwasawaData F ζ hζ).K)
  simp only [alpha, hnorm]
  norm_num

end DedekindZetaZeroFree.KPContFlatFullProductIwasawa

end
end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Sections.CanonicalFlatFamily
section








noncomputable section
open scoped Classical NumberField NNReal

namespace DedekindZetaZeroFree.KPContFlatSourceRecipe

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

abbrev D := KPContFlatFullProductIwasawa.iwasawaData F ζ hζ

abbrev alpha := KPContFlatFullProductIwasawa.alpha F ζ hζ

end DedekindZetaZeroFree.KPContFlatSourceRecipe

end

section

noncomputable section
set_option maxHeartbeats 10000000
open scoped Classical NumberField NNReal

namespace DedekindZetaZeroFree.KPContFlatSourceRecipe

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

abbrev P₀ := KPGlobalTorusBorelTwistCompatibility.rationalModel F ζ hζ

theorem sourcePolarization_zero :
    KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0 = P₀ F ζ hζ := by
  unfold KPMsRationalCompactCrossPairing.sourcePolarization
  unfold KPGlobalTorusBorelTwistCompatibility.twist
  congr 1
  ext h
  change ((P₀ F ζ hζ).character h : ℂ) *
    KPGlobalTorusBorelTwistCompatibility.normPower F ζ hζ 0 h.val =
      ((P₀ F ζ hζ).character h : ℂ)
  simp [KPGlobalTorusBorelTwistCompatibility.normPower]

private theorem scalarCastValue
    (Q Q' : KPGlobalTorusFunctionData.Polarization F ζ hζ) (h : Q = Q')
    (f : KPGlobalTorusFunctionData.BorelFunctions F ζ hζ Q)
    (g : KPGlobalTorusFunctionData.G F ζ hζ) :
    (((congrArg (fun T => ↥(KPGlobalTorusFunctionData.BorelFunctions F ζ hζ T))
      h).mp f).val g) = f.val g := by
  cases h
  rfl

def baseSection (f : KPMsRationalCompactCrossPairing.Vplus F ζ hζ (D F ζ hζ)) :
    KPGlobalTorusFunctionData.BorelFunctions F ζ hζ (P₀ F ζ hζ) :=
  (congrArg (fun Q => ↥(KPGlobalTorusFunctionData.BorelFunctions F ζ hζ Q))
    (sourcePolarization_zero F ζ hζ)).mp f.val

@[simp] theorem baseSection_formula
    (f : KPMsRationalCompactCrossPairing.Vplus F ζ hζ (D F ζ hζ))
    (g : KPGlobalTorusFunctionData.G F ζ hζ) :
    (baseSection F ζ hζ f).val g = f.val.val g := by
  exact scalarCastValue F ζ hζ _ _ (sourcePolarization_zero F ζ hζ) f.val g

def flatR (s : ℂ) :
    KPMsRationalCompactCrossPairing.Vplus F ζ hζ (D F ζ hζ) →ₗ[ℂ]
      KPMsRationalCompactCrossPairing.Source F ζ hζ s where
  toFun f := ⟨fun g => Complex.exp (s * (alpha F ζ hζ g : ℂ)) * f.val.val g,
    by
      intro h x g
      have hf := f.val.property h x g
      have ha := KPContFlatFullProductIwasawa.alpha_borel_mul F ζ hζ h.val x g
      change Complex.exp (s * (alpha F ζ hζ
        ((h.val.val * KPGlobalTorusFunctionData.N F ζ hζ x) * g) : ℂ)) *
          f.val.val ((h.val.val * KPGlobalTorusFunctionData.N F ζ hζ x) * g) = _
      change alpha F ζ hζ ((h.val.val * KPGlobalTorusFunctionData.N F ζ hζ x) * g) =
        Real.log (((KPGlobalTorusFunctionData.delta F ζ hζ h.val : ℝ≥0) : ℝ)) +
          alpha F ζ hζ g at ha
      rw [ha, Complex.ofReal_add, mul_add, Complex.exp_add, hf]
      change (Complex.exp (s * (Real.log
        (((KPGlobalTorusFunctionData.delta F ζ hζ h.val : ℝ≥0) : ℝ)) : ℂ)) *
          Complex.exp (s * (alpha F ζ hζ g : ℂ))) *
        (KPGlobalTorusFunctionData.deltaHalf F ζ hζ h.val *
          ((KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0).character h : ℂ) *
            f.val.val g) =
        KPGlobalTorusFunctionData.deltaHalf F ζ hζ h.val *
          ((P₀ F ζ hζ).character h *
            KPGlobalTorusBorelTwistCompatibility.normCharacter F ζ hζ s h.val : ℂ) *
              (Complex.exp (s * (alpha F ζ hζ g : ℂ)) * f.val.val g)
      change _ = KPGlobalTorusFunctionData.deltaHalf F ζ hζ h.val *
        (((P₀ F ζ hζ).character h : ℂ) *
          KPGlobalTorusBorelTwistCompatibility.normPower F ζ hζ s h.val) * _
      have hc : ((KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0).character h : ℂ) =
          ((P₀ F ζ hζ).character h : ℂ) := by
        change ((P₀ F ζ hζ).character h : ℂ) *
          KPGlobalTorusBorelTwistCompatibility.normPower F ζ hζ 0 h.val = _
        simp [KPGlobalTorusBorelTwistCompatibility.normPower]
      rw [hc]
      unfold KPGlobalTorusBorelTwistCompatibility.normPower
      ring⟩
  map_add' := by
    intro f j
    apply Subtype.ext
    funext g
    change _ * (f.val.val g + j.val.val g) = _
    exact mul_add _ _ _
  map_smul' := by
    intro c f
    apply Subtype.ext
    funext g
    change _ * (c * f.val.val g) = c * (_ * f.val.val g)
    ring

theorem flatR_formula (s : ℂ)
    (f : KPMsRationalCompactCrossPairing.Vplus F ζ hζ (D F ζ hζ))
    (g : KPGlobalTorusFunctionData.G F ζ hζ) :
    (flatR F ζ hζ s f).val g =
      Complex.exp (s * (alpha F ζ hζ g : ℂ)) * f.val.val g := by rfl

theorem flatR_zero
    (f : KPMsRationalCompactCrossPairing.Vplus F ζ hζ (D F ζ hζ)) :
    flatR F ζ hζ 0 f = f.val := by
  apply Subtype.ext
  funext g
  simp [flatR_formula]

theorem flatR_compact (s : ℂ)
    (f : KPMsRationalCompactCrossPairing.Vplus F ζ hζ (D F ζ hζ))
    (k : (D F ζ hζ).K) :
    (flatR F ζ hζ s f).val k.val = f.val.val k.val := by
  have ha : alpha F ζ hζ k.val = 0 := by
    have h := KPContFlatFullProductIwasawa.alpha_mul_compact F ζ hζ 1 k
    simpa using h
  simp [flatR_formula, ha]

variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)

end DedekindZetaZeroFree.KPContFlatSourceRecipe

namespace DedekindZetaZeroFree

end DedekindZetaZeroFree

end
end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Sections.ArchimedeanIwasawaNorm
section






noncomputable section
open scoped NumberField Classical Matrix
open NumberField
namespace DedekindZetaZeroFree.KPContFlatArchProjectionNorm
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

 def sectionTuple (r : InfinitePlace F → Matrix.GeneralLinearGroup (Fin 2) ℂ) :
    KPAdelicCoverRestrictedProduct.RestrictedCover F ζ hζ :=
  ⟨fun v => match v with
    | Sum.inl w => KPLocalCover.sectionMap F ζ hζ (Sum.inl w)
        (Matrix.GeneralLinearGroup.map (InfinitePlace.Completion.ringEquivComplexOfIsComplex
          (KPHilbert.infinite_isComplex F ζ hζ w)).symm.toRingHom (r w))
    | Sum.inr _ => 1,
    Filter.Eventually.of_forall (by
      intro v; cases v <;> simp [KPAdelicCoverRestrictedProduct.compact])⟩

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
      RestrictedProduct.mulSingleMonoidHom_apply]
    simp only [RestrictedProduct.evalMonoidHom_apply, RestrictedProduct.coe_mulSingle_apply]
    have he : (fun x : InfinitePlace F => Pi.mulSingle (Sum.inl x) (a (Sum.inl x)) (Sum.inl w)) =
        fun x => if x = w then a (Sum.inl w) else 1 := by
      funext x
      by_cases h : x = w
      · subst x; simp
      · simp [Pi.mulSingle_apply, Sum.inl_injective.ne h, h]
    rw [he]
    rw [List.prod_map_eq_pow_single w _ (by intro x hx _; simp [hx])]
    rw [List.nodup_iff_count_le_one.mp (Finset.nodup_toList _) w |>.antisymm
      (Nat.succ_le_of_lt (List.count_pos_iff.mpr (by simp)))]
    simp
  | inr q =>
    simp [ha, KPAdelicCoverRestrictedProduct.localToRestricted, Function.comp_def,
      RestrictedProduct.coe_mulSingle_apply, Pi.mulSingle_apply]

private theorem sectionTuple_insertion
    (r : InfinitePlace F → Matrix.GeneralLinearGroup (Fin 2) ℂ) :
    KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
        (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ (sectionTuple F ζ hζ r)) =
      PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ
        (fun w => Matrix.ProjGenLinGroup.mk (r w)) := by
  rw [tuple_prod F ζ hζ (sectionTuple F ζ hζ r) (by intro q; rfl)]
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

private lemma archDiagonalTuple_eq_sectionTuple (u : InfinitePlace F → ℂˣ) :
    KPGlobalTorusFunctionData.archDiagonalTuple F ζ hζ (fun w => (u w : ℂ)) =
      sectionTuple F ζ hζ (fun w => KubotaRankTwo.d ℂ (u w) 1) := by
  apply RestrictedProduct.ext
  intro v
  cases v with
  | inl w =>
    change KPLocalCover.sectionMap F ζ hζ (Sum.inl w)
        (KubotaRankTwo.d (KPHilbert.Completion F (Sum.inl w))
          (if h : ((u w : ℂˣ) : ℂ) = 0 then 1
            else Units.mk0 ((InfinitePlace.Completion.ringEquivComplexOfIsComplex
              (KPHilbert.infinite_isComplex F ζ hζ w)).symm ((u w : ℂˣ) : ℂ)) _) 1)
      = KPLocalCover.sectionMap F ζ hζ (Sum.inl w)
          (Matrix.GeneralLinearGroup.map
            (InfinitePlace.Completion.ringEquivComplexOfIsComplex
              (KPHilbert.infinite_isComplex F ζ hζ w)).symm.toRingHom
            (KubotaRankTwo.d ℂ (u w) 1))
    simp only [Units.ne_zero, ↓reduceDIte, gl_map_d]
    congr 1
    apply Units.ext
    simp [Units.coe_map]
  | inr q => rfl

 theorem archDiagonalLift_eq_insertion (u : InfinitePlace F → ℂˣ) :
    KPGlobalTorusFunctionData.archDiagonalLift F ζ hζ (fun w => (u w : ℂ)) =
      PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ
        (fun w => Matrix.ProjGenLinGroup.mk (KubotaRankTwo.d ℂ (u w) 1)) := by
  unfold KPGlobalTorusFunctionData.archDiagonalLift
  rw [archDiagonalTuple_eq_sectionTuple F ζ hζ u, sectionTuple_insertion]

 def adeleOfArch (c : InfinitePlace F → ℂ) : KPGlobalTorusFunctionData.Adeles F :=
  ((fun w => (InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (KPHilbert.infinite_isComplex F ζ hζ w)).symm (c w)), 0)

private theorem rootTuple_eq_sectionTuple (c : InfinitePlace F → ℂ) :
    KPGlobalTorusFunctionData.rootTuple F ζ hζ (adeleOfArch F ζ hζ c) =
      sectionTuple F ζ hζ (fun w => KubotaRankTwo.n ℂ (c w)) := by
  apply RestrictedProduct.ext
  intro v
  cases v with
  | inl w =>
    change KPLocalCover.sectionMap F ζ hζ (Sum.inl w)
        (KubotaRankTwo.n (KPHilbert.Completion F (Sum.inl w))
          ((InfinitePlace.Completion.ringEquivComplexOfIsComplex
            (KPHilbert.infinite_isComplex F ζ hζ w)).symm (c w)))
      = KPLocalCover.sectionMap F ζ hζ (Sum.inl w)
          (Matrix.GeneralLinearGroup.map
            (InfinitePlace.Completion.ringEquivComplexOfIsComplex
              (KPHilbert.infinite_isComplex F ζ hζ w)).symm.toRingHom
            (KubotaRankTwo.n ℂ (c w)))
    rw [gl_map_n]
    rfl
  | inr q =>
    change KPStandardLocalRootLifts.N F ζ hζ (Sum.inr q) 0 = 1
    simp

 theorem N_eq_insertion (c : InfinitePlace F → ℂ) :
    KPGlobalTorusFunctionData.N F ζ hζ (adeleOfArch F ζ hζ c) =
      PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ
        (fun w => Matrix.ProjGenLinGroup.mk (KubotaRankTwo.n ℂ (c w))) := by
  unfold KPGlobalTorusFunctionData.N
  rw [rootTuple_eq_sectionTuple F ζ hζ c, sectionTuple_insertion]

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
    (div_ne_zero hA (by
      simp only [ne_eq, Complex.ofReal_eq_zero]
      exact ne_of_gt (archDen_pos A hA)))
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
  rw [Complex.star_def]
  rw [Complex.conj_mul', Complex.conj_mul']
  rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_pow]
  rw [sub_neg_eq_add, ← Complex.ofReal_add, Complex.ofReal_inj, archS_sq]
  unfold archDen
  ring

private lemma archK_mem (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.det ≠ 0) :
    archK A ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  exact ⟨Matrix.mem_unitaryGroup_iff.mpr (archK_mul_star A hA), archK_det A hA⟩

end DedekindZetaZeroFree.KPContFlatArchProjectionNorm

namespace DedekindZetaZeroFree.KPContFlatArchProjectionNorm
open scoped Matrix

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

end DedekindZetaZeroFree.KPContFlatArchProjectionNorm

namespace DedekindZetaZeroFree.KPContFlatArchProjectionNorm
open scoped Matrix

private lemma archY_archX_right (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.det ≠ 0) :
    (archY A hA : ℂ) * (-star (A 1 0) + archX A * A 1 1) = A 0 1 := by
  have hden : ((archDen A : ℝ) : ℂ) ≠ 0 := by
    simp only [ne_eq, Complex.ofReal_eq_zero]; exact ne_of_gt (archDen_pos A hA)
  rw [archY, archX, Units.val_mk0]
  field_simp
  rw [Matrix.det_fin_two, Complex.star_def]
  ring_nf
  rw [mul_comm (A 1 1) (A 0 1), mul_assoc, mul_assoc, Complex.mul_conj',
    Complex.mul_conj']
  rw [← mul_add, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add]
  rw [show ‖A 1 1‖ ^ 2 + ‖A 1 0‖ ^ 2 = archDen A by unfold archDen; ring]

end DedekindZetaZeroFree.KPContFlatArchProjectionNorm

namespace DedekindZetaZeroFree.KPContFlatArchProjectionNorm
open scoped Matrix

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
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.empty_val',
      Matrix.cons_val_fin_one]
  · rw [← archY_archX_left A hA]; field_simp; rw [Complex.star_def]
  · rw [← archY_archX_right A hA]; field_simp; rw [Complex.star_def]
  · field_simp
  · field_simp

end DedekindZetaZeroFree.KPContFlatArchProjectionNorm

namespace DedekindZetaZeroFree.KPContFlatArchProjectionNorm
open scoped Matrix
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

theorem archimedean_factorization
    (a : PGLComplex.AdelicSlicesRaw.ArchGroup F) :
    ∃ (y : InfinitePlace F → ℂˣ)
      (x : KPGlobalTorusFunctionData.Adeles F)
      (u : InfinitePlace F → KPCplxCharacterHaar.ComplexSU2),
      PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ a =
        (KPGlobalTorusFunctionData.archDiagonalLift F ζ hζ (fun w => (y w : ℂ)) *
          KPGlobalTorusFunctionData.N F ζ hζ x) *
        PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ
          (fun w => Matrix.ProjGenLinGroup.mk
            (KPCplxCharacterHaar.complexSU2Embedding (u w))) ∧
      ∀ w : InfinitePlace F, ‖(y w : ℂ)‖ =
        ‖((a w).out : Matrix (Fin 2) (Fin 2) ℂ).det‖ /
          (‖(a w).out 1 0‖ ^ 2 + ‖(a w).out 1 1‖ ^ 2) := by
  classical
  let Aw : InfinitePlace F → Matrix (Fin 2) (Fin 2) ℂ :=
    fun w => ((a w).out : Matrix (Fin 2) (Fin 2) ℂ)
  have hAw : ∀ w, (Aw w).det ≠ 0 :=
    fun w => Matrix.GeneralLinearGroup.det_ne_zero (a w).out
  have hhom : ∀ g h : PGLComplex.AdelicSlicesRaw.ArchGroup F,
      PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ (g * h) =
        PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ g *
          PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ h :=
    (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.1
  refine ⟨fun w => archY (Aw w) (hAw w),
    adeleOfArch F ζ hζ (fun w => archX (Aw w)),
    fun w => ⟨archK (Aw w), archK_mem (Aw w) (hAw w)⟩, ?_, ?_⟩
  · have key : (KPGlobalTorusFunctionData.archDiagonalLift F ζ hζ
          (fun w => (archY (Aw w) (hAw w) : ℂ)) *
        KPGlobalTorusFunctionData.N F ζ hζ (adeleOfArch F ζ hζ (fun w => archX (Aw w)))) *
        PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ
          (fun w => Matrix.ProjGenLinGroup.mk
            (KPCplxCharacterHaar.complexSU2Embedding
              (⟨archK (Aw w), archK_mem (Aw w) (hAw w)⟩))) =
        PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ a := by
      rw [archDiagonalLift_eq_insertion F ζ hζ (fun w => archY (Aw w) (hAw w)),
        N_eq_insertion F ζ hζ (fun w => archX (Aw w))]
      rw [← hhom, ← hhom]
      congr 1
      funext w
      simp only [Pi.mul_apply]
      rw [← map_mul, ← map_mul]
      have hGL : (KubotaRankTwo.d ℂ (archY (Aw w) (hAw w)) 1 *
            KubotaRankTwo.n ℂ (archX (Aw w)) *
            KPCplxCharacterHaar.complexSU2Embedding
              (⟨archK (Aw w), archK_mem (Aw w) (hAw w)⟩)) =
          Matrix.GeneralLinearGroup.scalar (Fin 2)
            (Units.mk0 (((archS (Aw w) : ℝ) : ℂ)⁻¹) (by
              simp only [ne_eq, inv_eq_zero, Complex.ofReal_eq_zero]
              exact ne_of_gt (archS_pos (Aw w) (hAw w)))) * (a w).out := by
        apply Units.ext
        simp only [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar]
        exact arch_matrix_identity (Aw w) (hAw w)
      rw [hGL, map_mul, Matrix.ProjGenLinGroup.mk_scalar, one_mul]
      exact Quotient.out_eq (a w)
    exact key.symm
  · intro w
    rw [archY_norm]
    rfl

end DedekindZetaZeroFree.KPContFlatArchProjectionNorm

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.CuspFrames.FiniteOffsetData
section







noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Classical NumberField NNReal Topology BigOperators
namespace DedekindZetaZeroFree.KPMsAngularSourceRecipe
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
abbrev G := KPGlobalTorusFunctionData.G F ζ hζ
abbrev Level := KPGlobalTorusFunctionData.FiniteLevel F ζ hζ
abbrev D := KPContFlatFullProductIwasawa.iwasawaData F ζ hζ

def finiteComponent (g : G F ζ hζ) : G F ζ hζ :=
  (PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ
    (PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ g))⁻¹ * g

def finiteOffset (σ f : G F ζ hζ) : KPMsFixedHaarDisintegration.Radius :=
  ⟨((KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ (D F ζ hζ)
    (finiteComponent F ζ hζ (σ⁻¹ * f)) : ℝ≥0) : ℝ),
    NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Units.ne_zero _))⟩

def frame (a : KPSmoothActualFlowData.GInfinity F) (f : G F ζ hζ) : G F ζ hζ :=
  KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a * f

variable {F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}

structure OffsetSourceRecipe (F : Type) [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P) where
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
    let σ := KPMsActualCuspSource.rationalLift F ζ hζ
      (((H.atlas (atlasLevel U)).cuspAtlas j.1).representative j.2)
    let f := ((H.atlas (atlasLevel U)).representative j.1).val *
      KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε * u.val
    ((KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ (D F ζ hζ)
      (σ⁻¹ * frame F ζ hζ a f) : ℝ≥0) : ℝ) =
      (finiteOffset F ζ hζ σ f).val * Real.exp (2 * (KPCuspLogShape.dimension F : ℝ) * t)

end DedekindZetaZeroFree.KPMsAngularSourceRecipe

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.RankOne.Iwasawa.SphericalCompactInvariance
section







noncomputable section
open scoped NumberField Classical Matrix
open NumberField
namespace DedekindZetaZeroFree.KPContinuation.ArchCompact
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

private lemma row_det_identity (a b c d : ℂ) :
    ‖a * d - b * c‖ ^ 2 = (‖a‖ ^ 2 + ‖b‖ ^ 2) * (‖c‖ ^ 2 + ‖d‖ ^ 2) -
      ‖a * star c + b * star d‖ ^ 2 := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private lemma fixed_origin_rows (g : GL (Fin 2) ℂ)
    (h : KPArch.action g (0, 0) = (0, 0)) :
    (‖g 0 0‖ ^ 2 + ‖g 0 1‖ ^ 2 = ‖(g : Matrix (Fin 2) (Fin 2) ℂ).det‖) ∧
    (‖g 1 0‖ ^ 2 + ‖g 1 1‖ ^ 2 = ‖(g : Matrix (Fin 2) (Fin 2) ℂ).det‖) ∧
    g 0 0 * star (g 1 0) + g 0 1 * star (g 1 1) = 0 := by
  have hd := KPArch.actionDenominator_pos g (0, 0)
  have hbottom : 0 < ‖g 1 0‖ ^ 2 + ‖g 1 1‖ ^ 2 := by
    simpa [KPArch.actionDenominator, KPArch.height, add_comm] using hd
  have ht := congrArg Prod.snd h
  have hb : ‖g 1 0‖ ^ 2 + ‖g 1 1‖ ^ 2 = ‖(g : Matrix (Fin 2) (Fin 2) ℂ).det‖ := by
    have hh := congrArg Real.exp ht
    have hx := KPArch.action_height g (0, 0)
    change KPArch.height (KPArch.action g (0, 0)) = Real.exp 0 at hh
    rw [hx, Real.exp_zero] at hh
    simp only [KPArch.height, Real.exp_zero, mul_one, mul_zero, zero_add, norm_zero,
      zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero] at hh
    have he := (div_eq_one_iff_eq (by nlinarith :
      ‖g 1 1‖ ^ 2 + ‖g 1 0‖ ^ 2 * 1 ^ 2 ≠ 0)).mp hh
    nlinarith
  have hn := congrArg Prod.fst h
  have hz : g 0 0 * star (g 1 0) + g 0 1 * star (g 1 1) = 0 := by
    simp only [KPArch.action, KPArch.actionDenominator, KPArch.height, Real.exp_zero,
      mul_zero, zero_add, one_pow, Complex.ofReal_one, mul_one] at hn
    have hh : (‖g 1 1‖ ^ 2 + ‖g 1 0‖ ^ 2 : ℝ) ≠ 0 := by linarith
    simpa only [add_comm] using
      (div_eq_zero_iff).mp hn |>.resolve_right (by exact_mod_cast hh)
  refine ⟨?_, hb, hz⟩
  have hi := row_det_identity (g 0 0) (g 0 1) (g 1 0) (g 1 1)
  rw [← Matrix.det_fin_two, hz, norm_zero, zero_pow (by decide : 2 ≠ 0), sub_zero, hb] at hi
  have hp : 0 < ‖(g : Matrix (Fin 2) (Fin 2) ℂ).det‖ := norm_pos_iff.mpr g.det_ne_zero
  nlinarith

theorem fixed_origin_has_su2 (g : GL (Fin 2) ℂ)
    (h : KPArch.action g (0, 0) = (0, 0)) :
    ∃ k : KPCplxCharacterHaar.ComplexSU2,
      Matrix.ProjGenLinGroup.mk (KPCplxCharacterHaar.complexSU2Embedding k) =
        Matrix.ProjGenLinGroup.mk g := by
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (g : Matrix (Fin 2) (Fin 2) ℂ).det
    (by decide : 0 < 2)
  have ht0 : t ≠ 0 := by
    intro he
    rw [he, zero_pow (by decide : 2 ≠ 0)] at ht
    exact g.det_ne_zero ht.symm
  let A : Matrix (Fin 2) (Fin 2) ℂ := t⁻¹ • (g : Matrix (Fin 2) (Fin 2) ℂ)
  have hdet : A.det = 1 := by
    dsimp only [A]
    rw [Matrix.det_smul]
    simp only [Fintype.card_fin]
    rw [← ht, ← mul_pow, inv_mul_cancel₀ ht0, one_pow]
  obtain ⟨ha, hb, hz⟩ := fixed_origin_rows g h
  have htNorm : ‖t‖ ^ 2 = ‖(g : Matrix (Fin 2) (Fin 2) ℂ).det‖ := by
    rw [← norm_pow, ht]
  have hnorm : ‖t⁻¹‖ ^ 2 * ‖(g : Matrix (Fin 2) (Fin 2) ℂ).det‖ = 1 := by
    rw [← htNorm, norm_inv, ← mul_pow, inv_mul_cancel₀ (norm_ne_zero_iff.mpr ht0), one_pow]
  have ha' : ‖A 0 0‖ ^ 2 + ‖A 0 1‖ ^ 2 = 1 := by
    simp only [A, Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow]
    rw [← mul_add, ha, hnorm]
  have hb' : ‖A 1 0‖ ^ 2 + ‖A 1 1‖ ^ 2 = 1 := by
    simp only [A, Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow]
    rw [← mul_add, hb, hnorm]
  have hz' : A 0 0 * star (A 1 0) + A 0 1 * star (A 1 1) = 0 := by
    simp only [A, Matrix.smul_apply, smul_eq_mul, star_mul]
    calc
      _ = (t⁻¹ * star t⁻¹) * (g 0 0 * star (g 1 0) + g 0 1 * star (g 1 1)) := by ring
      _ = 0 := by rw [hz, mul_zero]
  have hu : A ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j
    · simpa [Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_conj, Complex.normSq_eq_norm_sq] using
        congrArg (fun r : ℝ => (r : ℂ)) ha'
    · simpa [Matrix.mul_apply, Fin.sum_univ_two] using hz'
    · have hh := congrArg star hz'
      simpa [Matrix.mul_apply, Fin.sum_univ_two, star_add, star_mul, mul_comm] using hh
    · simpa [Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_conj, Complex.normSq_eq_norm_sq] using
        congrArg (fun r : ℝ => (r : ℂ)) hb'
  let k : KPCplxCharacterHaar.ComplexSU2 :=
    ⟨A, Matrix.mem_specialUnitaryGroup_iff.mpr ⟨hu, hdet⟩⟩
  refine ⟨k, ?_⟩
  have he : KPCplxCharacterHaar.complexSU2Embedding k =
      Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 t⁻¹ (inv_ne_zero ht0)) * g := by
    apply Units.ext
    ext i j
    simp [KPCplxCharacterHaar.complexSU2Embedding, k, A,
      Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar,
      Matrix.mul_apply, Matrix.diagonal]
  rw [he, map_mul, Matrix.ProjGenLinGroup.mk_scalar, one_mul]

include ζ hζ in

theorem KInfinity_has_su2 (k : KPContSectorArchSphericalFibers.KInfinity F) :
    ∃ r : InfinitePlace F → KPCplxCharacterHaar.ComplexSU2,
      ∀ w, Matrix.ProjGenLinGroup.mk (KPCplxCharacterHaar.complexSU2Embedding (r w)) =
        k.val w := by
  have hk := (KPContSectorArchSphericalFibers.mem_KInfinity_iff F k.val).mp k.property
  have hw (w : InfinitePlace F) : KPArch.action (k.val w).out (0, 0) = (0, 0) := by
    let i := KPContSectorArchSphericalFibers.infinitePlaceEquiv F ζ hζ w
    have he : KPCusp.complexPlace F i = w :=
      (KPContSectorArchSphericalFibers.infinitePlaceEquiv F ζ hζ).left_inv w
    have hi := congrFun hk i
    change KPArch.action (k.val (KPCusp.complexPlace F i)).out (0, 0) = (0, 0) at hi
    simpa only [he] using hi
  choose r hr using fun w => fixed_origin_has_su2 (k.val w).out (hw w)
  refine ⟨r, fun w => ?_⟩
  exact (hr w).trans (Quotient.out_eq (k.val w))

theorem archimedeanInsertion_mem_iwasawaCompact
    (k : KPContSectorArchSphericalFibers.KInfinity F) :
    KPSmoothActualFlowData.archimedeanInsertion F ζ hζ k.val ∈
      (KPContFlatFullProductIwasawa.iwasawaData F ζ hζ).K := by
  obtain ⟨r, hr⟩ := KInfinity_has_su2 F ζ hζ k
  have he : k.val = fun w =>
      Matrix.ProjGenLinGroup.mk (KPCplxCharacterHaar.complexSU2Embedding (r w)) := by
    funext w
    exact (hr w).symm
  rw [he, (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.2.2.2]
  apply Subgroup.list_prod_mem
  intro g hg
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp hg
  exact KPContFlatFullProductIwasawa.complexCompactLift_mem F ζ hζ w (r w)

theorem alpha_archimedeanInsertion_right
    (g : KPGlobalTorusFunctionData.G F ζ hζ)
    (k : KPContSectorArchSphericalFibers.KInfinity F) :
    KPContFlatFullProductIwasawa.alpha F ζ hζ
      (g * KPSmoothActualFlowData.archimedeanInsertion F ζ hζ k.val) =
        KPContFlatFullProductIwasawa.alpha F ζ hζ g :=
  KPContFlatFullProductIwasawa.alpha_mul_compact F ζ hζ g
    ⟨_, archimedeanInsertion_mem_iwasawaCompact F ζ hζ k⟩

end DedekindZetaZeroFree.KPContinuation.ArchCompact

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.CuspFrames.FiniteCoverLevelIdentification
section






noncomputable section
open scoped Classical NumberField Topology
namespace DedekindZetaZeroFree.KPMsAngularSourceRecipe
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

 theorem finitePart_eq_finiteCover :
    KPGlobalTorusFunctionData.finitePart F ζ hζ =
      KPFiniteCuspAtlas.FiniteCover F ζ hζ := by
  rw [KPGlobalTorusFiniteStagesCofinality.finitePart_eq_closure,
    ActualFiniteFactor.finiteSubgroup_eq_ker]
  ext g
  change PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ g = 1 ↔
    KPCuspGenuineMonodromy.archProjection F ζ hζ g = 1
  constructor
  · intro h
    funext w
    have hw := congrFun h w
    rw [KPMsActualCuspSource.projection_compare] at hw
    let e := NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (KPHilbert.infinite_isComplex F ζ hζ w)
    have hh := congrArg (Matrix.ProjGenLinGroup.map e.symm.toRingHom) hw
    dsimp only [e] at hh
    simpa only [← MonoidHom.comp_apply, ← Matrix.ProjGenLinGroup.map_comp,
      RingEquiv.symm_toRingHom_comp_toRingHom, Matrix.ProjGenLinGroup.map_id,
      MonoidHom.id_apply, map_one, Pi.one_apply] using hh
  · intro h
    funext w
    rw [KPMsActualCuspSource.projection_compare, h]
    exact map_one _

private theorem matching_of_subgroup_eq {G : Type*} [Group G] [TopologicalSpace G]
    (J K : Subgroup G) (h : J = K) :
    ∃ L : CompactOpenLevel J → CompactOpenLevel K,
      ∀ U, U.toOpenSubgroup.toSubgroup.map J.subtype =
        (L U).toOpenSubgroup.toSubgroup.map K.subtype := by
  subst K
  exact ⟨id, fun _ => rfl⟩

theorem matching_levels :
    ∃ L : Level F ζ hζ → KPMsFixedHaarDisintegration.Level F ζ hζ,
      ∀ U, KPGlobalTorusFunctionData.globalLevel F ζ hζ U =
        (L U).toOpenSubgroup.toSubgroup.map (KPFiniteCuspAtlas.FiniteCover F ζ hζ).subtype := by
  exact matching_of_subgroup_eq _ _ (finitePart_eq_finiteCover F ζ hζ)
end DedekindZetaZeroFree.KPMsAngularSourceRecipe

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.ScalarFiniteLevelTransport
section






noncomputable section
open scoped Classical NumberField
namespace DedekindZetaZeroFree.EisensteinSmoothGerms.ScalarSource
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
def atlasLevel : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ →
    KPMsFixedHaarDisintegration.Level F ζ hζ :=
  (KPMsAngularSourceRecipe.matching_levels F ζ hζ).choose

theorem level_matching (U : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) :
    KPGlobalTorusFunctionData.globalLevel F ζ hζ U =
      (atlasLevel F ζ hζ U).toOpenSubgroup.toSubgroup.map
        (KPFiniteCuspAtlas.FiniteCover F ζ hζ).subtype :=
  (KPMsAngularSourceRecipe.matching_levels F ζ hζ).choose_spec U
end DedekindZetaZeroFree.EisensteinSmoothGerms.ScalarSource

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.Complex.HarmonicLieGeneration
section






section

namespace DedekindZetaZeroFree.RepresentationTheory.KPContHolomorphicKGenerationProve

open KPCplxPrincipalSeriesCharts KPCplxCharacterHaar Matrix

abbrev RawMat := Matrix (Fin 2) (Fin 2) ℂ

end DedekindZetaZeroFree.RepresentationTheory.KPContHolomorphicKGenerationProve

end

section

namespace DedekindZetaZeroFree.RepresentationTheory.KPContHolomorphicKGenerationProve

open KPCplxPrincipalSeriesCharts KPCplxCharacterHaar

open scoped Matrix.Norms.Elementwise ContDiff

attribute [local instance] Complex.instNormedAddCommGroup

end DedekindZetaZeroFree.RepresentationTheory.KPContHolomorphicKGenerationProve

end

section

namespace DedekindZetaZeroFree.RepresentationTheory.KPContHolomorphicKGenerationProve

open KPCplxPrincipalSeriesCharts KPCplxCharacterHaar

noncomputable instance instNormedAddCommGroupHarmonicLieRawMat : NormedAddCommGroup RawMat :=
  { Matrix.normedAddCommGroup.replaceTopology (by rfl) with
    norm := Matrix.normedAddCommGroup.norm
    dist_eq := Matrix.normedAddCommGroup.dist_eq }

noncomputable instance instNormedSpaceRealHarmonicLieRawMat : NormedSpace ℝ RawMat := Matrix.normedSpace

end DedekindZetaZeroFree.RepresentationTheory.KPContHolomorphicKGenerationProve

end

section

namespace DedekindZetaZeroFree.RepresentationTheory.KPContHolomorphicKGenerationProve

open KPCplxPrincipalSeriesCharts KPCplxCharacterHaar Matrix

abbrev RawWord := List RawMat

noncomputable def rawLie (X : RawMat) (f : ComplexGL2 → ℂ) (g : ComplexGL2) : ℂ :=
  fderiv ℝ (matrixFunction f) (g : RawMat) ((g : RawMat) * X)

noncomputable def rawWord (w : RawWord) (f : ComplexGL2 → ℂ) : ComplexGL2 → ℂ :=
  w.foldr rawLie f

end DedekindZetaZeroFree.RepresentationTheory.KPContHolomorphicKGenerationProve

end

section

namespace DedekindZetaZeroFree.RepresentationTheory.KPContHolomorphicKGenerationProve

open KPCplxPrincipalSeriesCharts KPCplxCharacterHaar

open scoped Matrix.Norms.Elementwise ContDiff
attribute [local instance] Complex.instNormedAddCommGroup
private theorem locus_open : IsOpen {g : RawMat | g.det ≠ 0} := by
  apply isOpen_ne.preimage
  change Continuous (fun g : RawMat => g.det)
  simp only [Matrix.det_fin_two]
  fun_prop
private theorem tangent_smooth (X : RawMat) : ContDiff ℝ ∞ (fun g : RawMat => g * X) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  simp only [Matrix.mul_apply]
  apply ContDiff.sum
  intro k _
  exact (contDiff_apply_apply ℝ i k).mul contDiff_const
private theorem lie_smooth (X : RawMat) (f : ComplexGL2 → ℂ)
    (hf : ContDiffOn ℝ ∞ (matrixFunction f) {g | g.det ≠ 0}) :
    ContDiffOn ℝ ∞ (matrixFunction (rawLie X f)) {g | g.det ≠ 0} := by
  have hd := (contDiffOn_infty_iff_fderiv_of_isOpen locus_open).mp hf
  apply (hd.2.clm_apply (tangent_smooth X).contDiffOn).congr
  intro g hg
  change g.det ≠ 0 at hg
  dsimp only [matrixFunction]
  rw [dif_pos hg]
  rfl
private theorem word_smooth (s : ℝ) (w : RawWord) :
    ContDiffOn ℝ ∞ (matrixFunction (rawWord w (sphericalSection s : ComplexGL2 → ℂ)))
      {g | g.det ≠ 0} := by
  induction w with
  | nil =>
    exact ((principalSeries_mem_iff s _).mp (sphericalSection s).property).2
  | cons X w ih => exact lie_smooth X _ ih
private theorem matrix_add (f h : ComplexGL2 → ℂ) :
    matrixFunction (f + h) = matrixFunction f + matrixFunction h := by
  funext g
  simp only [matrixFunction, Pi.add_apply]
  split <;> simp
private theorem matrix_smul (a : ℂ) (f : ComplexGL2 → ℂ) :
    matrixFunction (a • f) = a • matrixFunction f := by
  funext g
  simp only [matrixFunction, Pi.smul_apply]
  split <;> simp
private theorem matrix_zero : matrixFunction (0 : ComplexGL2 → ℂ) = 0 := by
  funext g
  simp [matrixFunction]
private theorem lie_add (X : RawMat) (f h : ComplexGL2 → ℂ)
    (hf : ContDiffOn ℝ ∞ (matrixFunction f) {g | g.det ≠ 0})
    (hh : ContDiffOn ℝ ∞ (matrixFunction h) {g | g.det ≠ 0}) :
    rawLie X (f + h) = rawLie X f + rawLie X h := by
  funext g
  have hgf : DifferentiableAt ℝ (matrixFunction f) (g : RawMat) :=
    (hf.differentiableOn (by simp)).differentiableAt (locus_open.mem_nhds g.det_ne_zero)
  have hgh : DifferentiableAt ℝ (matrixFunction h) (g : RawMat) :=
    (hh.differentiableOn (by simp)).differentiableAt (locus_open.mem_nhds g.det_ne_zero)
  simp only [rawLie, matrix_add, Pi.add_apply]
  convert congrArg (fun T : RawMat →L[ℝ] ℂ => T ((g : RawMat) * X))
    (fderiv_add hgf hgh) using 1 <;> rfl
private theorem lie_smul (X : RawMat) (a : ℂ) (f : ComplexGL2 → ℂ)
    (hf : ContDiffOn ℝ ∞ (matrixFunction f) {g | g.det ≠ 0}) :
    rawLie X (a • f) = a • rawLie X f := by
  funext g
  have hgf : DifferentiableAt ℝ (matrixFunction f) (g : RawMat) :=
    (hf.differentiableOn (by simp)).differentiableAt (locus_open.mem_nhds g.det_ne_zero)
  simp only [rawLie, matrix_smul, Pi.smul_apply]
  convert congrArg (fun T : RawMat →L[ℝ] ℂ => T ((g : RawMat) * X))
    (fderiv_const_smul hgf a) using 1 <;> rfl

theorem raw_spherical_span_lie_stable (s : ℝ) (X : RawMat)
    (f : PrincipalSeries s)
    (hf : (f : ComplexGL2 → ℂ) ∈ Submodule.span ℂ
      (Set.range (fun w : RawWord =>
        rawWord w (sphericalSection s : ComplexGL2 → ℂ)))) :
    rawLie X (f : ComplexGL2 → ℂ) ∈ Submodule.span ℂ
      (Set.range (fun w : RawWord =>
        rawWord w (sphericalSection s : ComplexGL2 → ℂ))) := by
  have h : ∀ (u : ComplexGL2 → ℂ), u ∈ Submodule.span ℂ
      (Set.range (fun w : RawWord => rawWord w (sphericalSection s : ComplexGL2 → ℂ))) →
      ContDiffOn ℝ ∞ (matrixFunction u) {g | g.det ≠ 0} ∧
      rawLie X u ∈ Submodule.span ℂ
        (Set.range (fun w : RawWord => rawWord w (sphericalSection s : ComplexGL2 → ℂ))) := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      rcases hu with ⟨w, rfl⟩
      exact ⟨word_smooth s w, Submodule.subset_span ⟨X :: w, rfl⟩⟩
    | zero =>
      constructor
      · rw [matrix_zero]; exact contDiffOn_const
      · have hz : rawLie X (0 : ComplexGL2 → ℂ) = 0 := by
          funext g
          simp [rawLie, matrix_zero]
        rw [hz]
        exact Submodule.zero_mem _
    | add u v hu hv ihu ihv =>
      constructor
      · rw [matrix_add]; exact ihu.1.add ihv.1
      · rw [lie_add X u v ihu.1 ihv.1]
        exact Submodule.add_mem _ ihu.2 ihv.2
    | smul a u hu ihu =>
      constructor
      · rw [matrix_smul]; exact ihu.1.const_smul a
      · rw [lie_smul X a u ihu.1]
        exact Submodule.smul_mem _ a ihu.2
  exact (h _ hf).2

end DedekindZetaZeroFree.RepresentationTheory.KPContHolomorphicKGenerationProve

end

section

namespace DedekindZetaZeroFree.RepresentationTheory.KPContHolomorphicKGenerationProve

open KPCplxPrincipalSeriesCharts KPCplxCharacterHaar

private noncomputable def translate (a : ComplexGL2) :
    (ComplexGL2 → ℂ) →ₗ[ℂ] (ComplexGL2 → ℂ) where
  toFun f g := f (g * a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def matrixRight (a : ComplexGL2) : RawMat ≃L[ℝ] RawMat :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun m => m * (a : RawMat)
      invFun := fun m => m * ((a⁻¹ : ComplexGL2) : RawMat)
      left_inv := by intro m; simp [Matrix.mul_assoc, ← Units.val_mul]
      right_inv := by intro m; simp [Matrix.mul_assoc, ← Units.val_mul]
      map_add' := by intro m n; exact Matrix.add_mul _ _ _
      map_smul' := by intro c m; exact Matrix.smul_mul _ _ _ }

private lemma matrixFunction_translate (a : ComplexGL2) (f : ComplexGL2 → ℂ) :
    matrixFunction (translate a f) = matrixFunction f ∘ matrixRight a := by
  funext m
  have hd := Matrix.GeneralLinearGroup.det_ne_zero a
  have he : (m * (a : RawMat)).det ≠ 0 ↔ m.det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero_iff.trans (and_iff_left hd)
  change (if h : m.det ≠ 0 then
    translate a f (Matrix.GeneralLinearGroup.mkOfDetNeZero m h) else 0) =
    (if h : (m * (a : RawMat)).det ≠ 0 then
      f (Matrix.GeneralLinearGroup.mkOfDetNeZero (m * (a : RawMat)) h) else 0)
  by_cases hm : m.det ≠ 0
  · rw [dif_pos hm, dif_pos (he.mpr hm)]
    change f (_ * a) = f _
    congr 1
    apply Units.ext
    rfl
  · rw [dif_neg hm, dif_neg (fun h => hm (he.mp h))]

private lemma translate_rawLie (a : ComplexGL2) (X : RawMat)
    (f : ComplexGL2 → ℂ) :
    translate a (rawLie X f) =
      rawLie ((a : RawMat) * X * ((a⁻¹ : ComplexGL2) : RawMat)) (translate a f) := by
  funext g
  change fderiv ℝ (matrixFunction f) ((g * a : ComplexGL2) : RawMat)
      (((g * a : ComplexGL2) : RawMat) * X) =
    fderiv ℝ (matrixFunction (translate a f)) (g : RawMat)
      ((g : RawMat) * ((a : RawMat) * X * ((a⁻¹ : ComplexGL2) : RawMat)))
  rw [matrixFunction_translate]
  have hd := (matrixRight a).comp_right_fderiv (f := matrixFunction f) (x := (g : RawMat))
  erw [hd]
  change fderiv ℝ (matrixFunction f) ((g : RawMat) * (a : RawMat))
      (((g : RawMat) * (a : RawMat)) * X) =
    fderiv ℝ (matrixFunction f) ((g : RawMat) * (a : RawMat))
      (((g : RawMat) * ((a : RawMat) * X * ((a⁻¹ : ComplexGL2) : RawMat))) * (a : RawMat))
  congr 1
  have ha : ((a⁻¹ : ComplexGL2) : RawMat) * (a : RawMat) = 1 := a.inv_val
  simpa only [Matrix.mul_assoc, ha, Matrix.mul_one]

private lemma translate_rawWord (a : ComplexGL2) (w : RawWord)
    (f : ComplexGL2 → ℂ) :
    translate a (rawWord w f) =
      rawWord (w.map (fun X => (a : RawMat) * X * ((a⁻¹ : ComplexGL2) : RawMat))) (translate a f) := by
  induction w with
  | nil => rfl
  | cons X w ih =>
    simp only [rawWord, List.foldr_cons, List.map_cons] at *
    rw [translate_rawLie, ih]

theorem raw_spherical_span_compact_stable (s : ℝ) (k : compactSubgroup)
    (f : PrincipalSeries s)
    (hf : (f : ComplexGL2 → ℂ) ∈ Submodule.span ℂ
      (Set.range (fun w : RawWord =>
        rawWord w (sphericalSection s : ComplexGL2 → ℂ)))) :
    (KPCplxPrincipalSeriesCharts.pi s k f : ComplexGL2 → ℂ) ∈ Submodule.span ℂ
      (Set.range (fun w : RawWord =>
        rawWord w (sphericalSection s : ComplexGL2 → ℂ))) := by
  obtain ⟨u, hu⟩ := k.property
  let a := complexSU2Embedding u
  have hk : Matrix.ProjGenLinGroup.mk a = (k : ComplexPGL2) := hu
  have hfixed : translate a (sphericalSection s : ComplexGL2 → ℂ) =
      (sphericalSection s : ComplexGL2 → ℂ) := by
    have h := sphericalSection_fixed s k
    rw [← hk, pi_mk] at h
    exact congrArg (fun t : PrincipalSeries s => (t : ComplexGL2 → ℂ)) h
  have hspan : ∀ v : ComplexGL2 → ℂ,
      v ∈ Submodule.span ℂ (Set.range (fun w : RawWord =>
        rawWord w (sphericalSection s : ComplexGL2 → ℂ))) →
      translate a v ∈ Submodule.span ℂ (Set.range (fun w : RawWord =>
        rawWord w (sphericalSection s : ComplexGL2 → ℂ))) := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨w, rfl⟩ := hv
      rw [translate_rawWord, hfixed]
      exact Submodule.subset_span ⟨_, rfl⟩
    | zero =>
      rw [map_zero]
      exact Submodule.zero_mem _
    | add v z hv hz iv iz =>
      rw [map_add]
      exact Submodule.add_mem _ iv iz
    | smul c v hv iv =>
      rw [map_smul]
      exact Submodule.smul_mem _ c iv
  rw [← hk, pi_mk]
  exact hspan (f : ComplexGL2 → ℂ) hf

end DedekindZetaZeroFree.RepresentationTheory.KPContHolomorphicKGenerationProve

end

section

namespace DedekindZetaZeroFree.RepresentationTheory.KPContHolomorphicKGenerationProve

open KPCplxPrincipalSeriesCharts KPCplxIntertwinerEigenvalues KPCplxCharacterHaar

namespace RaisingCalculation
open MvPolynomial
open scoped Matrix Matrix.Norms.Elementwise

noncomputable def transverse : MvPolynomial (Fin 3) ℂ := X 0 + C Complex.I * X 1
theorem transverse_homogeneous (ℓ : ℕ) :
    (transverse ^ ℓ).IsHomogeneous ℓ := by
  simpa [transverse] using ((isHomogeneous_X ℂ (0 : Fin 3)).add
    ((isHomogeneous_X ℂ (1 : Fin 3)).C_mul Complex.I)).pow ℓ
theorem lap_mul_transverse (p : MvPolynomial (Fin 3) ℂ) :
    polynomialLaplacian (transverse * p) = transverse * polynomialLaplacian p +
      2 * (pderiv 0 p + C Complex.I * pderiv 1 p) := by
  simp [polynomialLaplacian, LinearMap.sum_apply, LinearMap.comp_apply,
    Fin.sum_univ_succ, transverse, pderiv_mul, pderiv_C_mul]
  ring
theorem transverse_direction (ℓ : ℕ) :
    pderiv 0 (transverse ^ ℓ) + C Complex.I * pderiv 1 (transverse ^ ℓ) = 0 := by
  simp only [pderiv_pow]
  simp [transverse, pderiv_C_mul, Pi.single_apply]
  have hI : (C Complex.I : MvPolynomial (Fin 3) ℂ) ^ 2 = -1 := by
    rw [← map_pow]; norm_num
  linear_combination (ℓ : MvPolynomial (Fin 3) ℂ) *
    (X 0 + C Complex.I * X 1) ^ (ℓ - 1) * hI
theorem transverse_harmonic (ℓ : ℕ) : transverse ^ ℓ ∈ harmonicPolynomials ℓ := by
  refine ⟨transverse_homogeneous ℓ, ?_⟩
  change polynomialLaplacian (transverse ^ ℓ) = 0
  induction ℓ with
  | zero => simp [polynomialLaplacian, LinearMap.sum_apply, LinearMap.comp_apply]
  | succ n ih =>
    rw [pow_succ', lap_mul_transverse, ih, transverse_direction]
    simp
theorem lap_mul_height (p : MvPolynomial (Fin 3) ℂ) :
    polynomialLaplacian (X 2 * p) = X 2 * polynomialLaplacian p + 2 * pderiv 2 p := by
  simp [polynomialLaplacian, LinearMap.sum_apply, LinearMap.comp_apply,
    Fin.sum_univ_succ, pderiv_mul]
  ring
theorem height_transverse_harmonic (ℓ : ℕ) :
    X 2 * transverse ^ ℓ ∈ harmonicPolynomials (ℓ + 1) := by
  constructor
  · simpa [Nat.add_comm] using (isHomogeneous_X ℂ (2 : Fin 3)).mul (transverse_homogeneous ℓ)
  · change polynomialLaplacian (X 2 * transverse ^ ℓ) = 0
    rw [lap_mul_height, (transverse_harmonic ℓ).2]
    simp [pderiv_pow, transverse, pderiv_C_mul, Pi.single_apply]

noncomputable def rowB (m : RawMat) : ℝ := ‖m 1 0‖ ^ 2 + ‖m 1 1‖ ^ 2
noncomputable def rowW (m : RawMat) : ℂ := 2 * m 1 0 * star (m 1 1) / (rowB m : ℂ)
theorem rowB_pos (g : ComplexGL2) : 0 < rowB g :=
  KPCplxRotatedKernelEstimates.bottomRowNormSq_pos g
theorem rowW_smooth : ContDiffOn ℝ (⊤ : ℕ∞) rowW {m | m.det ≠ 0} := by
  have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun m : RawMat => m 1 0) := by fun_prop
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun m : RawMat => m 1 1) := by fun_prop
  have hb : ContDiff ℝ (⊤ : ℕ∞) rowB := (h0.norm_sq (𝕜 := ℂ)).add (h1.norm_sq (𝕜 := ℂ))
  unfold rowW
  simp only [div_eq_mul_inv]
  apply ContDiffOn.mul
  · exact ((contDiff_const.mul h0).mul (Complex.conjCLE.contDiff.comp h1)).contDiffOn
  · apply ContDiffOn.inv (Complex.ofRealCLM.contDiff.comp hb |>.contDiffOn)
    intro m hm
    exact Complex.ofReal_ne_zero.mpr (rowB_pos (Matrix.GeneralLinearGroup.mkOfDetNeZero m hm)).ne'
theorem rowW_left (a d : ℂˣ) (b : ℂ) (g : ComplexGL2) :
    rowW (upperTriangular a d b * g) = rowW g := by
  have hup : (upperTriangular a d b : RawMat) = !![(a : ℂ), b; 0, (d : ℂ)] := rfl
  have he : rowB (upperTriangular a d b * g) = ‖(d : ℂ)‖ ^ 2 * rowB g := by
    change rowB ((upperTriangular a d b : RawMat) * (g : RawMat)) = _
    rw [hup]
    simp [rowB, Matrix.mul_apply, Fin.sum_univ_two, norm_mul, mul_pow, mul_add]
  unfold rowW
  rw [he]
  change 2 * ((!![(a : ℂ), b; 0, (d : ℂ)] * (g : RawMat)) 1 0) *
    star ((!![(a : ℂ), b; 0, (d : ℂ)] * (g : RawMat)) 1 1) /
    (‖(d : ℂ)‖ ^ 2 * rowB g : ℝ) = _
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  change 2 * ((0 : ℂ) * (g : RawMat) 0 0 + (d : ℂ) * (g : RawMat) 1 0) *
    star ((0 : ℂ) * (g : RawMat) 0 1 + (d : ℂ) * (g : RawMat) 1 1) / _ = _
  simp only [zero_mul, zero_add, star_mul]
  rw [show 2 * ((d : ℂ) * (g : RawMat) 1 0) * (star ((g : RawMat) 1 1) * star (d : ℂ)) =
    ((d : ℂ) * star (d : ℂ)) * (2 * (g : RawMat) 1 0 * star ((g : RawMat) 1 1)) by ring]
  simp only [Complex.star_def, Complex.mul_conj']
  push_cast
  exact mul_div_mul_left _ _ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr d.ne_zero)))
noncomputable def harmonicFunction (s : ℝ) (ℓ : ℕ) (g : ComplexGL2) : ℂ :=
  sphericalSection s g * rowW g ^ ℓ
theorem harmonicFunction_mem (s : ℝ) (ℓ : ℕ) :
    harmonicFunction s ℓ ∈ principalSeriesSubmodule s := by
  apply (principalSeries_mem_iff s _).mpr
  constructor
  · intro a d b g
    have hc := (sphericalSection s).property.1 a d b g
    unfold harmonicFunction
    rw [hc]
    change _ * _ * rowW ((upperTriangular a d b : RawMat) * (g : RawMat)) ^ ℓ = _
    rw [rowW_left]
    ring
  · have hs := ((principalSeries_mem_iff s _).mp (sphericalSection s).property).2
    have hh := hs.mul (rowW_smooth.pow ℓ)
    apply hh.congr
    intro m hm
    change m.det ≠ 0 at hm
    simp only [matrixFunction, dif_pos hm, harmonicFunction]
    rfl
noncomputable def harmonicSection (s : ℝ) (ℓ : ℕ) : PrincipalSeries s :=
  ⟨harmonicFunction s ℓ, harmonicFunction_mem s ℓ⟩

noncomputable def rowZ (m : RawMat) : ℂ := ((‖m 1 0‖ ^ 2 - ‖m 1 1‖ ^ 2 : ℝ) : ℂ) / (rowB m : ℂ)
theorem rowB_compact (k : ComplexSU2) : rowB k = 1 := by
  have hrow := congrArg (fun B : RawMat => (B 1 1).re)
    (Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp k.property).1)
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply,
    Matrix.one_apply_eq] at hrow
  change (((k : RawMat) 1 0 * (starRingEnd ℂ) ((k : RawMat) 1 0)) +
    ((k : RawMat) 1 1 * (starRingEnd ℂ) ((k : RawMat) 1 1))).re = 1 at hrow
  simpa only [rowB, Complex.mul_conj', Complex.add_re, ← Complex.ofReal_pow,
    Complex.ofReal_re] using hrow
theorem spherical_compact (s : ℝ) (k : ComplexSU2) :
    sphericalSection s (complexSU2Embedding k) = 1 := by
  have hd := (Matrix.mem_specialUnitaryGroup_iff.mp k.property).2
  change (Real.rpow (‖(k : RawMat).det‖ / rowB k) (1 + 2 * s) : ℂ) = 1
  rw [hd, rowB_compact]; simp
theorem rowW_compact (k : ComplexSU2) :
    rowW k = compactSphereCoordinate k 0 + Complex.I * compactSphereCoordinate k 1 := by
  simp only [rowW, rowB_compact, Complex.ofReal_one, div_one, compactSphereCoordinate,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have hr := Complex.re_add_im ((k : RawMat) 1 0 * star ((k : RawMat) 1 1))
  push_cast
  linear_combination 2 * hr.symm
theorem rowZ_compact (k : ComplexSU2) : rowZ k = compactSphereCoordinate k 2 := by
  simp [rowZ, rowB_compact, compactSphereCoordinate]

theorem harmonicSection_compact (s : ℝ) (ℓ : ℕ) :
    compactRestriction s (harmonicSection s ℓ) = polynomialCompactRestriction (transverse ^ ℓ) := by
  ext k
  change sphericalSection s (complexSU2Embedding k) * rowW k ^ ℓ =
    MvPolynomial.eval (compactSphereCoordinate k) (transverse ^ ℓ)
  rw [spherical_compact, rowW_compact]
  simp [transverse]

theorem harmonicSection_harmonic (s : ℝ) (ℓ : ℕ) :
    harmonicSection s ℓ ∈ harmonicKType s ℓ := by
  exact ⟨transverse ^ ℓ, transverse_harmonic ℓ, (harmonicSection_compact s ℓ).symm⟩

theorem height_harmonic_of_formula (s : ℝ) (ℓ : ℕ) (c : ℂ)
    (v : PrincipalSeries s)
    (hv : ∀ g, v g = c * rowZ g * harmonicSection s ℓ g) :
    v ∈ harmonicKType s (ℓ + 1) := by
  refine ⟨c • (X 2 * transverse ^ ℓ),
    (harmonicPolynomials (ℓ + 1)).smul_mem c (height_transverse_harmonic ℓ), ?_⟩
  ext k
  change MvPolynomial.eval (compactSphereCoordinate k) (c • (X 2 * transverse ^ ℓ)) =
    v (complexSU2Embedding k)
  rw [hv]
  change _ = c * rowZ k * (sphericalSection s (complexSU2Embedding k) * rowW k ^ ℓ)
  rw [spherical_compact, rowZ_compact, rowW_compact]
  simp [transverse, mul_assoc]

theorem rawLie_section_exists (s : ℝ) (X : RawMat) (u : PrincipalSeries s) :
    ∃ v : PrincipalSeries s, (v : ComplexGL2 → ℂ) = rawLie X u := by
  let D := RepresentationTheory.KPSmoothCoreCasimirEnergy.InfinitesimalAction.rightDerivativeLinear s X
  refine ⟨D u, ?_⟩
  funext g
  rw [RepresentationTheory.KPSmoothCoreCasimirEnergy.InfinitesimalAction.rightDerivativeLinear_apply,
    RepresentationTheory.KPSmoothCoreCasimirEnergy.CasimirHessian.rightDerivative_fderiv]
  rfl

theorem height_ne_zero_of_formula (s : ℝ) (ℓ : ℕ) (c : ℂ) (hc : c ≠ 0)
    (v : PrincipalSeries s)
    (hv : ∀ g, v g = c * rowZ g * harmonicSection s ℓ g) : v ≠ 0 := by
  let g : ComplexGL2 := Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 0; 1, 2] (by
    norm_num [Matrix.det_fin_two])
  have hZ : rowZ g = -(3 / 5 : ℂ) := by
    norm_num [rowZ, rowB, g]
  have hW : rowW g = (4 / 5 : ℂ) := by
    norm_num [rowW, rowB, g]
  have hS : sphericalSection s g ≠ 0 := by
    change (Real.rpow _ (1 + 2 * s) : ℂ) ≠ 0
    apply Complex.ofReal_ne_zero.mpr
    apply ne_of_gt
    apply Real.rpow_pos_of_pos
    apply div_pos
    · exact norm_pos_iff.mpr (Matrix.GeneralLinearGroup.det g).ne_zero
    · exact rowB_pos g
  intro he
  have hz := congrArg (fun f : PrincipalSeries s => f g) he
  change v g = 0 at hz
  rw [hv] at hz
  change c * rowZ g * (sphericalSection s g * rowW g ^ ℓ) = 0 at hz
  rw [hZ, hW] at hz
  exact (mul_ne_zero (mul_ne_zero hc (by norm_num))
    (mul_ne_zero hS (pow_ne_zero ℓ (by norm_num)))) hz

noncomputable def boostUnit (t : ℝ) : ℂˣ := Units.mk0 (Real.exp t : ℂ) (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero t))
noncomputable def boost (t : ℝ) : ComplexGL2 := diagonal (boostUnit t)
noncomputable def boostMatrix : RawMat := !![1, 0; 0, 0]
theorem boost_zero : boost 0 = 1 := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [boost, diagonal, boostUnit, Matrix.one_apply]
theorem boost_bottom (g : ComplexGL2) (t : ℝ) :
    rowB (g * boost t) = ‖(g : RawMat) 1 0‖ ^ 2 * Real.exp t ^ 2 + ‖(g : RawMat) 1 1‖ ^ 2 := by
  have hb : (boost t : RawMat) = !![(Real.exp t : ℂ), 0; 0, 1] := rfl
  change rowB ((g : RawMat) * (boost t : RawMat)) = _
  rw [hb]
  simp [rowB, Matrix.mul_apply, Fin.sum_univ_two, norm_mul, mul_pow, le_of_lt (Real.exp_pos t)]
theorem boost_transverse (g : ComplexGL2) (t : ℝ) :
    rowW (g * boost t) =
      (2 * (g : RawMat) 1 0 * star ((g : RawMat) 1 1)) * (Real.exp t : ℂ) / (rowB (g * boost t) : ℂ) := by
  have hb : (boost t : RawMat) = !![(Real.exp t : ℂ), 0; 0, 1] := rfl
  unfold rowW
  change 2 * (((g : RawMat) * (boost t : RawMat)) 1 0) *
    star (((g : RawMat) * (boost t : RawMat)) 1 1) / _ = _
  rw [hb]
  simp [Matrix.mul_apply, Fin.sum_univ_two, mul_assoc, mul_comm, mul_left_comm]
theorem boost_det_norm (g : ComplexGL2) (t : ℝ) :
    ‖((Matrix.GeneralLinearGroup.det (g * boost t) : ℂˣ) : ℂ)‖ =
      ‖((Matrix.GeneralLinearGroup.det g : ℂˣ) : ℂ)‖ * Real.exp t := by
  simp [map_mul, boost, diagonal, boostUnit, Matrix.det_fin_two, norm_mul, le_of_lt (Real.exp_pos t)]
theorem boost_bottom_hasDerivAt (g : ComplexGL2) :
    HasDerivAt (fun t : ℝ => rowB (g * boost t)) (2 * ‖(g : RawMat) 1 0‖ ^ 2) 0 := by
  simp_rw [boost_bottom]
  convert ((Real.hasDerivAt_exp (0 : ℝ)).pow 2).const_mul (‖(g : RawMat) 1 0‖ ^ 2) |>.add_const
    (‖(g : RawMat) 1 1‖ ^ 2) using 1 <;> simp <;> ring
theorem boost_transverse_hasDerivAt (g : ComplexGL2) :
    HasDerivAt (fun t : ℝ => rowW (g * boost t)) (-rowZ g * rowW g) 0 := by
  let A := ‖(g : RawMat) 1 0‖ ^ 2
  let B := rowB g
  let W := 2 * (g : RawMat) 1 0 * star ((g : RawMat) 1 1)
  have hB : B ≠ 0 := (rowB_pos g).ne'
  have hh := ((Real.hasDerivAt_exp (0 : ℝ)).ofReal_comp.const_mul W).div
    (boost_bottom_hasDerivAt g).ofReal_comp (by simpa [boost_zero] using Complex.ofReal_ne_zero.mpr hB)
  simp only [Real.exp_zero, Complex.ofReal_one, mul_one, boost_zero, mul_one] at hh
  simp_rw [boost_transverse]
  convert hh using 1
  dsimp [rowZ, rowW, W, B, A, rowB]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hB]
  ring

theorem boost_spherical_hasDerivAt (s : ℝ) (g : ComplexGL2) :
    HasDerivAt (fun t : ℝ => sphericalSection s (g * boost t))
      (-((1 + 2 * s : ℝ) : ℂ) * rowZ g * sphericalSection s g) 0 := by
  let a := ‖((Matrix.GeneralLinearGroup.det g : ℂˣ) : ℂ)‖
  let B := rowB g
  let A := ‖(g : RawMat) 1 0‖ ^ 2
  let e := 1 + 2 * s
  have ha : 0 < a := norm_pos_iff.mpr (Matrix.GeneralLinearGroup.det g).ne_zero
  have hB : 0 < B := rowB_pos g
  have hz : rowB (g * boost 0) = B := by simp [boost_zero, B]
  have hq := ((Real.hasDerivAt_exp (0 : ℝ)).const_mul a).div
    (boost_bottom_hasDerivAt g) (by rw [hz]; exact hB.ne')
  have hp := hq.rpow_const (p := e) (Or.inl (by change a * Real.exp 0 / rowB (g * boost 0) ≠ 0; rw [hz]; positivity))
  have hh := hp.ofReal_comp
  have he : (fun t : ℝ => sphericalSection s (g * boost t)) =
      fun t : ℝ => (((a * Real.exp t / rowB (g * boost t)) ^ e : ℝ) : ℂ) := by
    funext t
    change (Real.rpow _ _ : ℂ) = _
    rw [boost_det_norm]
    rfl
  rw [he]
  convert hh using 1
  simp only [Real.exp_zero, mul_one, hz, Pi.div_apply]
  change -((e : ℝ) : ℂ) * rowZ g * ((a / B) ^ e : ℝ) = _
  have hepow : (a / B) ^ e = (a / B) ^ (e - 1) * (a / B) := by
    conv_rhs => rhs; rw [← Real.rpow_one (a / B)]
    rw [← Real.rpow_add (div_pos ha hB)]
    congr 1; ring
  rw [hepow]
  dsimp [rowZ, B, A, rowB]
  push_cast
  field_simp
  ring

private theorem boost_path_hasDerivAt (g : ComplexGL2) :
    HasDerivAt (fun t : ℝ => ((g * boost t : ComplexGL2) : RawMat))
      ((g : RawMat) * boostMatrix) 0 := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  have hb (t : ℝ) : (boost t : RawMat) = !![(Real.exp t : ℂ), 0; 0, 1] := rfl
  change HasDerivAt (fun t : ℝ => ((g : RawMat) * (boost t : RawMat)) i j) _ 0
  simp_rw [hb]
  fin_cases j
  · simpa [boostMatrix, Matrix.mul_apply, Fin.sum_univ_two] using
      (Real.hasDerivAt_exp (0 : ℝ)).ofReal_comp.const_mul ((g : RawMat) i 0)
  · simpa [boostMatrix, Matrix.mul_apply, Fin.sum_univ_two] using
      hasDerivAt_const (0 : ℝ) ((g : RawMat) i 1)

private theorem rawLie_boost_deriv (s : ℝ) (u : PrincipalSeries s) (g : ComplexGL2) :
    HasDerivAt (fun t : ℝ => u (g * boost t)) (rawLie boostMatrix u g) 0 := by
  have hf := ((principalSeries_mem_iff s u.val).mp u.property).2
  have hcont : Continuous (fun m : RawMat => m.det) := by fun_prop
  have hd := (hf.differentiableOn (by simp)).differentiableAt
    ((isOpen_ne.preimage hcont).mem_nhds (Matrix.GeneralLinearGroup.det_ne_zero g))
  have hh := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 (boost_path_hasDerivAt g)
    (by simp [boost_zero])
  have he : (fun t : ℝ => u (g * boost t)) =
      matrixFunction u.val ∘ (fun t : ℝ => ((g * boost t : ComplexGL2) : RawMat)) := by
    funext t
    simp only [Function.comp_def, matrixFunction,
      dif_pos (Matrix.GeneralLinearGroup.det_ne_zero (g * boost t))]
    apply congrArg (u : ComplexGL2 → ℂ)
    apply Units.ext
    rfl
  rw [he]
  exact hh

private theorem harmonic_boost_hasDerivAt (s : ℝ) (ℓ : ℕ) (g : ComplexGL2) :
    HasDerivAt (fun t : ℝ => harmonicSection s ℓ (g * boost t))
      (-(((ℓ : ℝ) + 1 + 2 * s : ℝ) : ℂ) * rowZ g * harmonicSection s ℓ g) 0 := by
  have hh := (boost_spherical_hasDerivAt s g).mul ((boost_transverse_hasDerivAt g).pow ℓ)
  simp only [boost_zero, mul_one] at hh
  change HasDerivAt (fun t : ℝ => sphericalSection s (g * boost t) * rowW (g * boost t) ^ ℓ) _ 0
  convert hh using 1
  change -(((ℓ : ℝ) + 1 + 2 * s : ℝ) : ℂ) * rowZ g *
    (sphericalSection s g * rowW g ^ ℓ) = _
  push_cast
  cases ℓ with
  | zero => simp
  | succ n =>
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, Pi.pow_apply,
      boost_zero, Units.val_one, Matrix.mul_one, pow_succ]
    ring

private theorem rawLie_harmonic_boost (s : ℝ) (ℓ : ℕ) (g : ComplexGL2) :
    rawLie boostMatrix (harmonicSection s ℓ) g =
      (-(((ℓ : ℝ) + 1 + 2 * s : ℝ) : ℂ)) * rowZ g * harmonicSection s ℓ g := by
  exact (rawLie_boost_deriv s (harmonicSection s ℓ) g).unique
    (harmonic_boost_hasDerivAt s ℓ g)

end RaisingCalculation

theorem harmonic_noncompact_raising (s : ℝ) (ℓ : ℕ)
    (hcoeff : (ℓ : ℝ) + 1 + 2 * s ≠ 0) :
    ∃ (X : RawMat) (u v h : PrincipalSeries s),
      u ∈ harmonicKType s ℓ ∧
      v ∈ harmonicKType s (ℓ + 1) ∧
      v ≠ 0 ∧
      h ∈ harmonicKType s (ℓ - 1) ∧
      rawLie X (u : ComplexGL2 → ℂ) =
        (v : ComplexGL2 → ℂ) + (h : ComplexGL2 → ℂ) := by
  let c : ℂ := -(((ℓ : ℝ) + 1 + 2 * s : ℝ) : ℂ)
  have hc : c ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hcoeff)
  obtain ⟨v, hv⟩ := RaisingCalculation.rawLie_section_exists s
    RaisingCalculation.boostMatrix (RaisingCalculation.harmonicSection s ℓ)
  have hformula (g : ComplexGL2) : v g = c * RaisingCalculation.rowZ g *
      RaisingCalculation.harmonicSection s ℓ g := by
    rw [show v g = rawLie RaisingCalculation.boostMatrix
      (RaisingCalculation.harmonicSection s ℓ) g from congrFun hv g]
    exact RaisingCalculation.rawLie_harmonic_boost s ℓ g
  refine ⟨RaisingCalculation.boostMatrix, RaisingCalculation.harmonicSection s ℓ,
    v, 0, RaisingCalculation.harmonicSection_harmonic s ℓ,
    RaisingCalculation.height_harmonic_of_formula s ℓ c v hformula,
    RaisingCalculation.height_ne_zero_of_formula s ℓ c hc v hformula,
    (harmonicKType s (ℓ - 1)).zero_mem, ?_⟩
  simpa using hv.symm

end DedekindZetaZeroFree.RepresentationTheory.KPContHolomorphicKGenerationProve

end

section

namespace DedekindZetaZeroFree.RepresentationTheory.KPContHolomorphicKGenerationProve

open KPCplxPrincipalSeriesCharts KPCplxIntertwinerEigenvalues KPCplxCharacterHaar

private lemma spherical_compact_value (s : ℝ) (k : ComplexSU2) :
    sphericalSection s (complexSU2Embedding k) = 1 := by
  let k' : compactSubgroup :=
    ⟨Matrix.ProjGenLinGroup.mk (complexSU2Embedding k), ⟨k, rfl⟩⟩
  have he := congrArg (fun f : PrincipalSeries s => f 1)
    (sphericalSection_fixed s k')
  change (KPCplxPrincipalSeriesCharts.pi s (Matrix.ProjGenLinGroup.mk (complexSU2Embedding k))
    (sphericalSection s)) 1 = sphericalSection s 1 at he
  rw [pi_mk] at he
  change sphericalSection s (1 * complexSU2Embedding k) = sphericalSection s 1 at he
  simpa only [one_mul, sphericalSection_one] using he

theorem harmonic_zero_mem_raw_spherical_span
    (f : PrincipalSeries positiveParameter)
    (hf : f ∈ harmonicKType positiveParameter 0) :
    (f : ComplexGL2 → ℂ) ∈ Submodule.span ℂ
      (Set.range (fun w : RawWord =>
        rawWord w (sphericalSection positiveParameter : ComplexGL2 → ℂ))) := by
  change compactRestriction positiveParameter f ∈
    (harmonicPolynomials 0).map polynomialCompactRestriction at hf
  obtain ⟨p, hp, he⟩ := hf
  have hp0 : p.IsHomogeneous 0 := hp.1
  have hpC : p = MvPolynomial.C (p.coeff 0) := by
    exact (MvPolynomial.homogeneousComponent_eq_self hp0).symm.trans
      (MvPolynomial.homogeneousComponent_zero p)
  have hfeq : f = (p.coeff 0) • sphericalSection positiveParameter := by
    apply (harmonicKType_compact_identification positiveParameter positiveParameter 0).1
    rw [← he, map_smul]
    ext k
    change MvPolynomial.eval (compactSphereCoordinate k) p =
      (p.coeff 0) * sphericalSection positiveParameter (complexSU2Embedding k)
    rw [hpC, MvPolynomial.eval_C, spherical_compact_value, mul_one]
    simp
  rw [hfeq]
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨[], rfl⟩

theorem harmonic_mem_raw_spherical_span (ℓ : ℕ)
    (f : PrincipalSeries positiveParameter)
    (hf : f ∈ harmonicKType positiveParameter ℓ) :
    (f : ComplexGL2 → ℂ) ∈ Submodule.span ℂ
      (Set.range (fun w : RawWord =>
        rawWord w (sphericalSection positiveParameter : ComplexGL2 → ℂ))) := by
  induction ℓ using Nat.strong_induction_on generalizing f with
  | ind n ih =>
    cases n with
    | zero => exact harmonic_zero_mem_raw_spherical_span f hf
    | succ ℓ =>
      let S : Submodule ℂ (ComplexGL2 → ℂ) := Submodule.span ℂ
        (Set.range (fun w : RawWord =>
          rawWord w (sphericalSection positiveParameter : ComplexGL2 → ℂ)))
      let U : Submodule ℂ (PrincipalSeries positiveParameter) :=
        S.comap (principalSeriesSubmodule positiveParameter).subtype
      let W : Submodule ℂ (PrincipalSeries positiveParameter) :=
        harmonicKType positiveParameter (ℓ + 1) ⊓ U
      have hcoeff : (ℓ : ℝ) + 1 + 2 * positiveParameter ≠ 0 := by
        dsimp only [positiveParameter]
        positivity
      obtain ⟨X, u, v, h, hu, hv, hvne, hh, he⟩ :=
        harmonic_noncompact_raising positiveParameter ℓ hcoeff
      have huS : (u : ComplexGL2 → ℂ) ∈ S :=
        ih ℓ (Nat.lt_succ_self ℓ) u hu
      have hhS : (h : ComplexGL2 → ℂ) ∈ S :=
        ih (ℓ - 1) (by omega) h hh
      have hvS : (v : ComplexGL2 → ℂ) ∈ S := by
        have hlie := raw_spherical_span_lie_stable positiveParameter X u huS
        have he' : (v : ComplexGL2 → ℂ) =
            rawLie X (u : ComplexGL2 → ℂ) - (h : ComplexGL2 → ℂ) := by
          rw [he]
          abel
        rw [he']
        exact S.sub_mem hlie hhS
      have hvW : v ∈ W := ⟨hv, hvS⟩
      have hW : IsKInvariant positiveParameter W := by
        intro k g hg
        refine ⟨(harmonicKType_multiplicity_one positiveParameter (ℓ + 1)).1 k g hg.1,
          ?_⟩
        exact raw_spherical_span_compact_stable positiveParameter k g hg.2
      have hcases := (harmonicKType_multiplicity_one positiveParameter (ℓ + 1)).2.2.1
        W inf_le_left hW
      have hWeq : W = harmonicKType positiveParameter (ℓ + 1) := by
        rcases hcases with hzero | hfull
        · have : v = 0 := by
            have hvbot : v ∈ (⊥ : Submodule ℂ (PrincipalSeries positiveParameter)) := by
              rw [← hzero]
              exact hvW
            simpa only [Submodule.mem_bot] using hvbot
          exact (hvne this).elim
        · exact hfull
      have hfW : f ∈ W := by
        rw [hWeq]
        exact hf
      exact hfW.2

end DedekindZetaZeroFree.RepresentationTheory.KPContHolomorphicKGenerationProve

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.HolomorphicKTypeGeneration
section






section

namespace DedekindZetaZeroFree.RepresentationTheory.KPContHolomorphicKGenerationProve

open KPCplxPrincipalSeriesCharts KPCplxIntertwinerEigenvalues
open scoped Topology

private lemma pi_add (s : ℝ) (k : KPCplxCharacterHaar.ComplexPGL2)
    (f g : PrincipalSeries s) : KPCplxPrincipalSeriesCharts.pi s k (f + g) = KPCplxPrincipalSeriesCharts.pi s k f + KPCplxPrincipalSeriesCharts.pi s k g := by
  induction k using Quotient.inductionOn with
  | h k => rfl

private lemma pi_smul (s : ℝ) (k : KPCplxCharacterHaar.ComplexPGL2)
    (c : ℂ) (f : PrincipalSeries s) : KPCplxPrincipalSeriesCharts.pi s k (c • f) = c • KPCplxPrincipalSeriesCharts.pi s k f := by
  induction k using Quotient.inductionOn with
  | h k => rfl

 lemma orbit_span_invariant (s : ℝ) (f : PrincipalSeries s) :
    IsKInvariant s (Submodule.span ℂ
      (Set.range (fun k : compactSubgroup => KPCplxPrincipalSeriesCharts.pi s k f))) := by
  intro k v hv
  let U := Submodule.span ℂ (Set.range (fun k : compactSubgroup => KPCplxPrincipalSeriesCharts.pi s k f))
  induction hv using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨h, rfl⟩ := hx
      rw [← pi_mul]
      exact Submodule.subset_span ⟨k * h, rfl⟩
  | zero =>
      have hz := pi_smul s k 0 f
      have hz' : KPCplxPrincipalSeriesCharts.pi s k 0 = 0 := by simpa using hz
      rw [hz']
      exact U.zero_mem
  | add x y hx hy ihx ihy =>
      rw [pi_add]
      exact U.add_mem ihx ihy
  | smul c x hx ih =>
      rw [pi_smul]
      exact U.smul_mem c ih

end DedekindZetaZeroFree.RepresentationTheory.KPContHolomorphicKGenerationProve

end

section

noncomputable section

namespace DedekindZetaZeroFree.KPContHolomorphicKGeneration

open KPCplxPrincipalSeriesCharts KPCplxCharacterHaar Matrix
open scoped Classical

def IsKFinite (s : ℝ) (f : PrincipalSeries s) : Prop :=
  FiniteDimensional ℂ
    (Submodule.span ℂ
      (Set.range (fun k : compactSubgroup => KPCplxPrincipalSeriesCharts.pi s k f)))

end DedekindZetaZeroFree.KPContHolomorphicKGeneration

end

end

section

namespace DedekindZetaZeroFree.RepresentationTheory.KPContHolomorphicKGenerationProve

open KPCplxPrincipalSeriesCharts KPCplxIntertwinerEigenvalues
open scoped Topology

theorem kFinite_finite_harmonic_decomposition (s : ℝ) (f : PrincipalSeries s)
    (hf : FiniteDimensional ℂ
      (Submodule.span ℂ (Set.range (fun k : compactSubgroup => KPCplxPrincipalSeriesCharts.pi s k f)))) :
    ∃ (I : Finset ℕ) (a : ℕ → PrincipalSeries s),
      (∀ ℓ ∈ I, a ℓ ∈ harmonicKType s ℓ) ∧ (∑ ℓ ∈ I, a ℓ) = f := by
  classical
  let U := Submodule.span ℂ (Set.range (fun k : compactSubgroup => KPCplxPrincipalSeriesCharts.pi s k f))
  letI : FiniteDimensional ℂ U := hf
  letI : T2Space (PrincipalSeries s) := principalSeries_t2 s
  letI : ContinuousSMul ℂ (PrincipalSeries s) :=
    (show WithSeminorms (chartSeminorm s) from ⟨rfl⟩).continuousSMul
  have hclosed : IsClosed (U : Set (PrincipalSeries s)) := U.closed_of_finiteDimensional
  have hinv : IsKInvariant s U := orbit_span_invariant s f
  obtain ⟨μ, hhaar, hprob⟩ := KPCplxHarmonicExtraction.exists_su2_probability_haar
  obtain ⟨a, hint, havg, htype, hlim⟩ :=
    KPCplxHarmonicExtraction.character_average_harmonic_expansion s μ hhaar hprob f
  have haU (ℓ : ℕ) : a ℓ ∈ U := by
    have h := KPCplxHarmonicExtraction.character_average_mem_orbit_closure
      s μ hhaar hprob ℓ f (a ℓ) (hint ℓ) (havg ℓ)
    rwa [hclosed.closure_eq] at h
  have hbound (ℓ : ℕ) (hne : a ℓ ≠ 0) : ℓ < Module.finrank ℂ U := by
    have ht := harmonicKType_multiplicity_one s ℓ
    have hi : IsKInvariant s (U ⊓ harmonicKType s ℓ) := by
      intro k v hv
      exact ⟨hinv k v hv.1, ht.1 k v hv.2⟩
    have hn : U ⊓ harmonicKType s ℓ ≠ ⊥ := by
      intro he
      have hm : a ℓ ∈ U ⊓ harmonicKType s ℓ := ⟨haU ℓ, htype ℓ⟩
      rw [he] at hm
      exact hne (by simpa using hm)
    have he := (ht.2.2.1 (U ⊓ harmonicKType s ℓ) inf_le_right hi).resolve_left hn
    have hle : harmonicKType s ℓ ≤ U := by
      rw [← he]
      exact inf_le_left
    have hd := Submodule.finrank_mono hle
    rw [ht.2.1] at hd
    omega
  have hzero (ℓ : ℕ) (hℓ : Module.finrank ℂ U ≤ ℓ) : a ℓ = 0 := by
    by_contra hn
    have := hbound ℓ hn
    omega
  refine ⟨Finset.range (Module.finrank ℂ U), a, fun ℓ _ => htype ℓ, ?_⟩
  have hsum (N : ℕ) (hN : Module.finrank ℂ U ≤ N) :
      (∑ ℓ ∈ Finset.range N, a ℓ) = ∑ ℓ ∈ Finset.range (Module.finrank ℂ U), a ℓ := by
    symm
    apply Finset.sum_subset (Finset.range_mono hN)
    intro ℓ hℓ hnot
    exact hzero ℓ (by simpa using hnot)
  have hevent : (fun N => ∑ ℓ ∈ Finset.range N, a ℓ) =ᶠ[Filter.atTop]
      (fun _ : ℕ => ∑ ℓ ∈ Finset.range (Module.finrank ℂ U), a ℓ) := by
    filter_upwards [Filter.eventually_ge_atTop (Module.finrank ℂ U)] with N hN
    exact hsum N hN
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' hevent.symm) hlim

end DedekindZetaZeroFree.RepresentationTheory.KPContHolomorphicKGenerationProve

end

section

noncomputable section

namespace DedekindZetaZeroFree.KPContHolomorphicKGeneration

open KPCplxPrincipalSeriesCharts KPCplxCharacterHaar Matrix
open scoped Classical

abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
abbrev RealLieWord := List Mat

noncomputable def rightLieFunction (X : Mat) (f : ComplexGL2 → ℂ)
    (g : ComplexGL2) : ℂ :=
  fderiv ℝ (matrixFunction f) (g : Mat) ((g : Mat) * X)

section
open scoped ContDiff Matrix.Norms.Elementwise
set_option backward.isDefEq.respectTransparency false
private theorem lie_inv_open : IsOpen {g : Mat | g.det ≠ 0} := by
  have hc : Continuous (fun g : Mat => g.det) := by
    simp only [Matrix.det_fin_two]; fun_prop
  exact isOpen_ne_fun hc continuous_const
private theorem lie_matrix_function_gl (f : ComplexGL2 → ℂ) (g : ComplexGL2) :
    matrixFunction f (g : Mat) = f g := by
  unfold matrixFunction
  rw [dif_pos (Matrix.GeneralLinearGroup.det_ne_zero g)]
  congr 1
  exact Units.ext rfl

theorem rightLieFunction_mem (s : ℝ) (X : Mat) (f : PrincipalSeries s) :
    rightLieFunction X f ∈ principalSeriesSubmodule s := by
  have hF := (principalSeries_mem_iff s f).mp f.property
  let F := matrixFunction (f : ComplexGL2 → ℂ)
  have hdiff (g : ComplexGL2) : DifferentiableAt ℝ F (g : Mat) :=
    (hF.2.contDiffAt (lie_inv_open.mem_nhds (Matrix.GeneralLinearGroup.det_ne_zero g))).differentiableAt (by simp)
  apply (principalSeries_mem_iff _ _).mpr
  constructor
  · intro a d b g
    let u := upperTriangular a d b
    let L : Mat →ₗ[ℝ] Mat := {
      toFun := fun h => (u : Mat) * h
      map_add' := fun h k => Matrix.mul_add _ _ _
      map_smul' := fun c h => Matrix.mul_smul _ _ _ }
    let C := L.toContinuousLinearMap
    have hh : (fun h => F (C h)) =ᶠ[nhds (g : Mat)]
        (fun h => (inductionWeight s a d : ℂ) * F h) := by
      filter_upwards [lie_inv_open.mem_nhds (Matrix.GeneralLinearGroup.det_ne_zero g)] with h hh
      let q := Matrix.GeneralLinearGroup.mkOfDetNeZero h hh
      change F ((u : Mat) * h) = _
      change F ((u * q : ComplexGL2) : Mat) = _
      dsimp only [F]
      rw [lie_matrix_function_gl]
      change _ = (inductionWeight s a d : ℂ) * matrixFunction _ (q : Mat)
      rw [lie_matrix_function_gl]
      exact hF.1 a d b q
    have hcomp := (hdiff (u * g)).hasFDerivAt.comp (g : Mat) C.hasFDerivAt
    have hmul := (hdiff g).hasFDerivAt.const_mul (inductionWeight s a d : ℂ)
    have he := hh.fderiv_eq (𝕜 := ℝ)
    change fderiv ℝ (F ∘ C) (g : Mat) = _ at he
    rw [hcomp.fderiv, hmul.fderiv] at he
    have he' := congrArg (fun D : Mat →L[ℝ] ℂ => D ((g : Mat) * X)) he
    simpa [rightLieFunction, F, C, L, Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_assoc] using he'
  · have hd := hF.2.fderiv_of_isOpen lie_inv_open (m := ∞) (by simp)
    have hv : ContDiff ℝ ∞ (fun h : Mat => h * X) := by
      apply contDiff_pi.mpr
      intro i
      apply contDiff_pi.mpr
      intro j
      simp only [Matrix.mul_apply]
      fun_prop
    have hd' := hd.clm_apply hv.contDiffOn
    apply hd'.congr
    intro h hh
    let q := Matrix.GeneralLinearGroup.mkOfDetNeZero h hh
    change matrixFunction (rightLieFunction X f) (q : Mat) = _
    rw [lie_matrix_function_gl]
    rfl

end

noncomputable def rightLieDerivative (s : ℝ) (X : Mat)
    (f : PrincipalSeries s) : PrincipalSeries s :=
  ⟨rightLieFunction X f, rightLieFunction_mem s X f⟩

noncomputable def rightWord (s : ℝ) (w : RealLieWord)
    (f : PrincipalSeries s) : PrincipalSeries s :=
  w.foldr (rightLieDerivative s) f

private lemma rightWord_coe (s : ℝ) (w : RealLieWord) (f : PrincipalSeries s) :
    (rightWord s w f : ComplexGL2 → ℂ) =
      w.foldr (fun X h => rightLieFunction X h) (f : ComplexGL2 → ℂ) := by
  induction w generalizing f with
  | nil => rfl
  | cons X w ih =>
    simp only [rightWord, List.foldr_cons]
    rw [← ih]
    rfl

noncomputable def complexSpherical (z : ℂ) (g : ComplexGL2) : ℂ :=
  let ratio : ℝ :=
    ‖((GeneralLinearGroup.det g : ℂˣ) : ℂ)‖ / bottomRowNormSq g
  Complex.exp ((1 + 2 * ((positiveParameter : ℂ) + z)) * (Real.log ratio : ℂ))

private lemma bottomRowNormSq_pos (g : ComplexGL2) : 0 < bottomRowNormSq g := by
  unfold bottomRowNormSq
  have hdet : (g : Matrix (Fin 2) (Fin 2) ℂ).det ≠ 0 :=
    Matrix.GeneralLinearGroup.det_ne_zero g
  by_contra h
  push Not at h
  have h10 : (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by
    have h1 : ‖(g : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖ = 0 := by
      nlinarith [norm_nonneg ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0),
        norm_nonneg ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 1)]
    simpa using h1
  have h11 : (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 0 := by
    have h1 : ‖(g : Matrix (Fin 2) (Fin 2) ℂ) 1 1‖ = 0 := by
      nlinarith [norm_nonneg ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0),
        norm_nonneg ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 1)]
    simpa using h1
  exact hdet (by rw [det_fin_two, h10, h11]; ring)

theorem complexSpherical_zero (g : ComplexGL2) :
    complexSpherical 0 g = sphericalSection positiveParameter g := by
  have hratio : 0 < ‖((GeneralLinearGroup.det g : ℂˣ) : ℂ)‖ / bottomRowNormSq g :=
    div_pos (norm_pos_iff.mpr (Units.ne_zero _)) (bottomRowNormSq_pos g)
  change complexSpherical 0 g = sphericalFunction positiveParameter g
  unfold complexSpherical sphericalFunction
  dsimp only
  change Complex.exp ((1 + 2 * ((positiveParameter : ℂ) + 0)) *
      (Real.log (‖((GeneralLinearGroup.det g : ℂˣ) : ℂ)‖ / bottomRowNormSq g) : ℂ)) =
    (((‖((GeneralLinearGroup.det g : ℂˣ) : ℂ)‖ / bottomRowNormSq g) ^
      (1 + 2 * positiveParameter) : ℝ) : ℂ)
  rw [Real.rpow_def_of_pos hratio, Complex.ofReal_exp]
  congr 1
  push_cast
  ring

noncomputable def complexSphericalWord (w : RealLieWord)
    (z : ℂ) (g : ComplexGL2) : ℂ :=
  (w.foldr (fun X f => rightLieFunction X f) (complexSpherical z)) g

theorem complexSphericalWord_zero (w : RealLieWord) (g : ComplexGL2) :
    complexSphericalWord w 0 g =
      rightWord positiveParameter w (sphericalSection positiveParameter) g := by
  have hbase : (complexSpherical 0 : ComplexGL2 → ℂ) =
      (sphericalSection positiveParameter : ComplexGL2 → ℂ) := by
    funext g
    exact complexSpherical_zero g
  rw [complexSphericalWord, rightWord_coe, hbase]

section
open scoped ContDiff Matrix.Norms.Elementwise
set_option backward.isDefEq.respectTransparency false
 def invDomain : Set Mat := {h | h.det ≠ 0}
 theorem inv_open : IsOpen invDomain := by
  have hc : Continuous (fun g : Mat => g.det) := by
    simp only [Matrix.det_fin_two]; fun_prop
  exact isOpen_ne_fun hc continuous_const
 def phase (h : Mat) : ℂ :=
  (Real.log (‖h.det‖ / (‖h 1 0‖ ^ 2 + ‖h 1 1‖ ^ 2)) : ℂ)
 def exponent (z : ℂ) := 1 + 2 * ((positiveParameter : ℂ) + z)
private theorem exponent_analytic : AnalyticOnNhd ℂ exponent Set.univ := by
  unfold exponent
  exact analyticOnNhd_const.add (analyticOnNhd_const.mul
    (analyticOnNhd_const.add analyticOnNhd_id))
private theorem row_pos (h : Mat) (hh : h ∈ invDomain) :
    0 < ‖h 1 0‖ ^ 2 + ‖h 1 1‖ ^ 2 := by
  by_contra hn
  push Not at hn
  have h10 : h 1 0 = 0 := by
    apply norm_eq_zero.mp
    nlinarith [norm_nonneg (h 1 0), norm_nonneg (h 1 1)]
  have h11 : h 1 1 = 0 := by
    apply norm_eq_zero.mp
    nlinarith [norm_nonneg (h 1 0), norm_nonneg (h 1 1)]
  exact hh (by rw [det_fin_two, h10, h11]; ring)
 theorem phase_smooth : ContDiffOn ℝ ∞ phase invDomain := by
  have hdet : ContDiff ℝ ∞ (fun h : Mat => h.det) := by
    simp only [Matrix.det_fin_two]; fun_prop
  have hnorm := (hdet.contDiffOn (s := invDomain)).norm ℂ (fun h hh => hh)
  have hrow : ContDiff ℝ ∞ (fun h : Mat => ‖h 1 0‖ ^ 2 + ‖h 1 1‖ ^ 2) := by
    apply ContDiff.add
    · exact (by fun_prop : ContDiff ℝ ∞ (fun h : Mat => h 1 0)).norm_sq (𝕜 := ℂ)
    · exact (by fun_prop : ContDiff ℝ ∞ (fun h : Mat => h 1 1)).norm_sq (𝕜 := ℂ)
  have hr := hnorm.div hrow.contDiffOn (fun h hh => ne_of_gt (row_pos h hh))
  have hl := hr.log (fun h hh => ne_of_gt (div_pos (norm_pos_iff.mpr hh) (row_pos h hh)))
  exact Complex.ofRealCLM.contDiff.comp_contDiffOn hl

 def atom (a : ℂ → ℂ) (b : Mat → ℂ) (z : ℂ) (h : Mat) : ℂ :=
  Complex.exp (exponent z * phase h) * a z * b h
 inductive Separated : (ℂ → Mat → ℂ) → Prop
  | atom (a : ℂ → ℂ) (b : Mat → ℂ)
      (ha : AnalyticOnNhd ℂ a Set.univ) (hb : ContDiffOn ℝ ∞ b invDomain) :
      Separated (atom a b)
  | add {f g} : Separated f → Separated g → Separated (fun z h => f z h + g z h)
 theorem separated_smooth {H} (hH : Separated H) (z : ℂ) :
    ContDiffOn ℝ ∞ (H z) invDomain := by
  induction hH with
  | atom a b ha hb =>
    exact ((contDiffOn_const.mul phase_smooth).cexp.mul contDiffOn_const).mul hb
  | add hf hg ihf ihg => exact ihf.add ihg
 theorem separated_analytic {H} (hH : Separated H) (h : Mat) :
    AnalyticOnNhd ℂ (fun z => H z h) Set.univ := by
  induction hH with
  | atom a b ha hb =>
    exact ((exponent_analytic.mul analyticOnNhd_const).cexp.mul ha).mul analyticOnNhd_const
  | add hf hg ihf ihg => exact ihf.add ihg
 def direction (X : Mat) (b : Mat → ℂ) (h : Mat) : ℂ :=
  fderiv ℝ b h (h * X)
private theorem direction_smooth (X : Mat) {b} (hb : ContDiffOn ℝ ∞ b invDomain) :
    ContDiffOn ℝ ∞ (direction X b) invDomain := by
  apply (hb.fderiv_of_isOpen inv_open (m := ∞) (by simp)).clm_apply
  have hv : ContDiff ℝ ∞ (fun h : Mat => h * X) := by
    apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro j
    simp only [Matrix.mul_apply]
    fun_prop
  exact hv.contDiffOn

 theorem separated_derivative {H} (hH : Separated H) (X : Mat) :
    ∃ H', Separated H' ∧ ∀ z h, h ∈ invDomain →
      H' z h = direction X (H z) h := by
  induction hH with
  | atom a b ha hb =>
    refine ⟨fun z h => atom (fun z => a z * exponent z)
        (fun h => b h * direction X phase h) z h +
        atom a (direction X b) z h,
      Separated.add (Separated.atom _ _ (ha.mul exponent_analytic)
        (hb.mul (direction_smooth X phase_smooth)))
        (Separated.atom _ _ ha (direction_smooth X hb)), ?_⟩
    intro z h hh
    have hp := (phase_smooth.contDiffAt (inv_open.mem_nhds hh)).differentiableAt (by simp)
    have hd := (hb.contDiffAt (inv_open.mem_nhds hh)).differentiableAt (by simp)
    have he := (hp.hasFDerivAt.const_mul (exponent z)).cexp
    have he' := (he.mul_const (a z)).mul hd.hasFDerivAt
    change _ = (fderiv ℝ (((fun y => Complex.exp (exponent z * phase y) * a z) * b)) h) (h * X)
    rw [he'.fderiv]
    simp [atom, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      direction]
    ring
  | @add H G hf hg ihf ihg =>
    obtain ⟨H', hH', eH⟩ := ihf
    obtain ⟨G', hG', eG⟩ := ihg
    refine ⟨fun z h => H' z h + G' z h, hH'.add hG', ?_⟩
    intro z h hh
    dsimp only
    rw [eH z h hh, eG z h hh]
    have hdH := ((separated_smooth hf z).contDiffAt (inv_open.mem_nhds hh)).differentiableAt (by simp)
    have hdG := ((separated_smooth hg z).contDiffAt (inv_open.mem_nhds hh)).differentiableAt (by simp)
    simp only [direction, fderiv_fun_add hdH hdG, ContinuousLinearMap.add_apply]
 theorem matrix_eventually_eq {H : Mat → ℂ} {f : ComplexGL2 → ℂ}
    (he : ∀ g : ComplexGL2, f g = H (g : Mat)) (g : ComplexGL2) :
    matrixFunction f =ᶠ[nhds (g : Mat)] H := by
  filter_upwards [inv_open.mem_nhds (Matrix.GeneralLinearGroup.det_ne_zero g)] with h hh
  unfold matrixFunction
  change h.det ≠ 0 at hh
  rw [dif_pos hh]
  exact he (Matrix.GeneralLinearGroup.mkOfDetNeZero h hh)
private theorem word_separated (w : RealLieWord) :
    ∃ H, Separated H ∧ ∀ z g,
      complexSphericalWord w z g = H z (g : Mat) := by
  induction w with
  | nil =>
    refine ⟨atom (fun _ => 1) (fun _ => 1),
      Separated.atom _ _ analyticOnNhd_const contDiffOn_const, ?_⟩
    intro z g
    simp only [complexSphericalWord, List.foldr_nil, complexSpherical, atom,
      exponent, phase, bottomRowNormSq, mul_one]
    rfl
  | cons X w ih =>
    obtain ⟨H, hH, he⟩ := ih
    obtain ⟨H', hH', hd⟩ := separated_derivative hH X
    refine ⟨H', hH', ?_⟩
    intro z g
    change rightLieFunction X (complexSphericalWord w z) g = _
    unfold rightLieFunction
    rw [(matrix_eventually_eq (he z) g).fderiv_eq]
    exact (hd z (g : Mat) (Matrix.GeneralLinearGroup.det_ne_zero g)).symm

theorem complexSphericalWord_holomorphic (w : RealLieWord) (g : ComplexGL2) :
    AnalyticOnNhd ℂ (fun z => complexSphericalWord w z g) Set.univ := by
  obtain ⟨H, hH, he⟩ := word_separated w
  have eq : (fun z => complexSphericalWord w z g) = (fun z => H z (g : Mat)) :=
    funext (fun z => he z g)
  rw [eq]
  exact separated_analytic hH _

end

end DedekindZetaZeroFree.KPContHolomorphicKGeneration

end
end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.FiniteHarmonicSampling
section







noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open scoped Classical BigOperators TensorProduct Topology

namespace DedekindZetaZeroFree.KPLiteralScalarArchIndependentSlices

 def pointEvaluation {X : Type*} (S : Submodule ℂ (X → ℂ)) (x : X) :
    Module.Dual ℂ S := (LinearMap.proj x).comp S.subtype

theorem finite_interpolation {X : Type*}
    (S : Submodule ℂ (X → ℂ)) [FiniteDimensional ℂ S] :
    ∃ (n : ℕ) (x : Fin n → X) (b : Fin n → S),
      ∀ (f : S) (y : X), f.val y = ∑ i, f.val (x i) * (b i).val y := by
  have htop : Submodule.span ℂ (Set.range (pointEvaluation S)) = ⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro f hf
    have hx : ∃ x, f.val x ≠ 0 := by
      by_contra! hn
      exact hf (Subtype.ext (funext hn))
    obtain ⟨x, hx⟩ := hx
    exact ⟨pointEvaluation S x, ⟨x, rfl⟩, hx⟩
  have hfg : (Submodule.span ℂ (Set.range (pointEvaluation S))).FG := by
    rw [htop]
    exact Module.Finite.fg_top
  obtain ⟨s, hs, he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp hfg
  choose x hx using fun e : s => hs e.property
  let E := Fintype.equivFin s
  let p : Fin (Fintype.card s) → X := fun i => x (E.symm i)
  have hr : Set.range (fun i => pointEvaluation S (p i)) =
      (s : Set (Module.Dual ℂ S)) := by
    ext e
    constructor
    · rintro ⟨i, rfl⟩
      dsimp [p]
      rw [hx]
      exact (E.symm i).property
    · intro he
      exact ⟨E ⟨e, he⟩, by simpa [p] using hx ⟨e, he⟩⟩
  have hp : Submodule.span ℂ (Set.range (fun i => pointEvaluation S (p i))) = ⊤ := by
    rw [hr, ← he, htop]
  let B := Module.finBasis ℂ S
  have hc : ∀ j, ∃ c : Fin (Fintype.card s) → ℂ,
      ∑ i, c i • pointEvaluation S (p i) = B.coord j := by
    intro j
    apply (Submodule.mem_span_range_iff_exists_fun ℂ).mp
    rw [hp]
    exact Submodule.mem_top
  choose c hc using hc
  refine ⟨Fintype.card s, p, fun i => ∑ j, c j i • B j, ?_⟩
  intro f y
  have hb := congrArg (fun z : S => z.val y) (B.sum_repr f)
  simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul,
    Pi.smul_apply, smul_eq_mul] at hb
  rw [← hb]
  simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  have hj := congrArg (fun l : Module.Dual ℂ S => l f) (hc j)
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    pointEvaluation, LinearMap.comp_apply, LinearMap.proj_apply,
    Submodule.subtype_apply, Module.Basis.coord_apply] at hj
  rw [← hj, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

 def partialProducts {ι X : Type*} [Fintype ι] (S : ι → Submodule ℂ (X → ℂ))
    (s : Finset ι) : Submodule ℂ ((ι → X) → ℂ) :=
  Submodule.span ℂ (Set.range (fun f : ∀ i, S i => fun a => ∏ i ∈ s, (f i).val (a i)))

private theorem partialProducts_mul {ι X : Type*} [Fintype ι] [DecidableEq ι]
    (S : ι → Submodule ℂ (X → ℂ)) (s : Finset ι) (w : ι) (hw : w ∉ s)
    (f : S w) (h : (ι → X) → ℂ) (hh : h ∈ partialProducts S s) :
    (fun a => f.val (a w) * h a) ∈ partialProducts S (insert w s) := by
  refine Submodule.span_induction
    (p := fun h _ => (fun a => f.val (a w) * h a) ∈ partialProducts S (insert w s))
    ?_ ?_ ?_ ?_ hh
  · rintro _ ⟨g, rfl⟩
    apply Submodule.subset_span
    refine ⟨Function.update g w f, ?_⟩
    funext a
    dsimp only
    rw [Finset.prod_insert hw]
    simp only [Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hw)]
  · simpa only [Pi.zero_def, mul_zero] using
      (Submodule.zero_mem (partialProducts S (insert w s)))
  · intro h k _ _ hh hk
    simpa only [Pi.add_def, mul_add] using Submodule.add_mem _ hh hk
  · intro c h _ hh
    simpa only [Pi.smul_def, smul_eq_mul, mul_left_comm] using Submodule.smul_mem _ c hh

private theorem tensor_interpolation {ι X : Type*} [Fintype ι] [DecidableEq ι]
    (S : ι → Submodule ℂ (X → ℂ)) (n : ι → ℕ)
    (x : ∀ i, Fin (n i) → X) (b : ∀ i, Fin (n i) → S i)
    (s : Finset ι) (h : (ι → X) → ℂ) (a₀ : ι → X)
    (hh : ∀ w ∈ s, ∀ a, h a = ∑ j, h (Function.update a w (x w j)) * (b w j).val (a w))
    (hd : ∀ a, h a = h (fun i => if i ∈ s then a i else a₀ i)) :
    h ∈ partialProducts S s := by
  induction s using Finset.induction_on generalizing h with
  | empty =>
    have he : h = fun _ => h a₀ := by funext a; simpa using hd a
    rw [he]
    have h1 : (fun _ : ι → X => (1 : ℂ)) ∈ partialProducts S ∅ :=
      Submodule.subset_span ⟨fun _ => 0, by simp⟩
    simpa only [Pi.smul_def, smul_eq_mul, mul_one] using Submodule.smul_mem _ (h a₀) h1
  | @insert w s hw ih =>
    have hqi : ∀ j : Fin (n w), (fun a => h (Function.update a w (x w j))) ∈ partialProducts S s := by
      intro j
      apply ih
      · intro v hv a
        have hne : v ≠ w := ne_of_mem_of_not_mem hv hw
        have hi := hh v (Finset.mem_insert_of_mem hv) (Function.update a w (x w j))
        simpa only [Function.update_of_ne hne, Function.update_comm hne] using hi
      · intro a
        have hi := hd (Function.update a w (x w j))
        have hj := hd (Function.update (fun i => if i ∈ s then a i else a₀ i) w (x w j))
        rw [hi, hj]
        congr 1
        funext i
        by_cases hi : i = w
        · subst i; simp
        · by_cases his : i ∈ s <;> simp [hi, his]
    have he : h = ∑ j, (fun a => (b w j).val (a w) * h (Function.update a w (x w j))) := by
      funext a
      simpa only [Finset.sum_apply, mul_comm] using hh w (Finset.mem_insert_self w s) a
    rw [he]
    exact Submodule.sum_mem _ (fun j _ => partialProducts_mul S s w hw (b w j) _ (hqi j))

theorem independent_slices_mem_product_span
    {ι X : Type*} [Fintype ι] [DecidableEq ι] [Nonempty X]
    (S : ι → Submodule ℂ (X → ℂ)) [∀ i, FiniteDimensional ℂ (S i)]
    (h : (ι → X) → ℂ)
    (hh : ∀ i a, (fun x => h (Function.update a i x)) ∈ S i) :
    h ∈ Submodule.span ℂ (Set.range (fun f : ∀ i, S i => fun a => ∏ i, (f i).val (a i))) := by
  choose n x b hb using fun i => finite_interpolation (S i)
  apply tensor_interpolation S n x b Finset.univ h (fun _ => Classical.choice ‹Nonempty X›)
  · intro i _ a
    have hi := hb i ⟨_, hh i a⟩ (a i)
    simpa only [Function.update_eq_self] using hi
  · intro a
    simp only [Finset.mem_univ, ite_true]

open KPCplxPrincipalSeriesCharts KPCplxIntertwinerEigenvalues

abbrev harmonicBand (s : ℝ) (N : ℕ) : Submodule ℂ (PrincipalSeries s) :=
  (Finset.range (N + 1)).sup (harmonicKType s)

theorem harmonicBand_finite (s : ℝ) (N : ℕ) :
    Module.Finite ℂ (harmonicBand s N) := by
  have h (I : Finset ℕ) : Module.Finite ℂ ↥(I.sup (harmonicKType s)) := by
    induction I using Finset.induction_on with
    | empty =>
      rw [Finset.sup_empty]
      infer_instance
    | @insert i I hi ih =>
      let : Module.Finite ℂ (harmonicKType s i) :=
        KPCplxHarmonicIntertwinerSpectrum.harmonicKType_finite s i
      let : Module.Finite ℂ ↥(I.sup (harmonicKType s)) := ih
      rw [Finset.sup_insert]
      infer_instance
  exact h _

def harmonicBandEvaluation (s : ℝ) (N : ℕ) :
    harmonicBand s N →ₗ[ℂ] (KPCplxCharacterHaar.ComplexGL2 → ℂ) :=
  (principalSeriesSubmodule s).subtype.comp (harmonicBand s N).subtype

end DedekindZetaZeroFree.KPLiteralScalarArchIndependentSlices

namespace DedekindZetaZeroFree.KPLiteralScalarArchUniformBands
open KPCplxPrincipalSeriesCharts KPCplxIntertwinerEigenvalues
open KPLiteralScalarArchIndependentSlices

theorem invariant_subspace_le_band (s : ℝ)
    (U : Submodule ℂ (PrincipalSeries s)) [FiniteDimensional ℂ U]
    (hU : IsKInvariant s U) :
    U ≤ harmonicBand s (Module.finrank ℂ U) := by
  intro f hf
  let : T2Space (PrincipalSeries s) := principalSeries_t2 s
  let : ContinuousSMul ℂ (PrincipalSeries s) :=
    (show WithSeminorms (chartSeminorm s) from ⟨rfl⟩).continuousSMul
  have hclosed : IsClosed (U : Set (PrincipalSeries s)) := U.closed_of_finiteDimensional
  obtain ⟨μ, hhaar, hprob⟩ := KPCplxHarmonicExtraction.exists_su2_probability_haar
  obtain ⟨a, hint, havg, htype, hlim⟩ :=
    KPCplxHarmonicExtraction.character_average_harmonic_expansion s μ hhaar hprob f
  have horbit : Submodule.span ℂ (Set.range (fun k : compactSubgroup => KPCplxPrincipalSeriesCharts.pi s k f)) ≤ U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    exact hU k f hf
  have haU (ℓ : ℕ) : a ℓ ∈ U := by
    have h := KPCplxHarmonicExtraction.character_average_mem_orbit_closure
      s μ hhaar hprob ℓ f (a ℓ) (hint ℓ) (havg ℓ)
    have h' : a ℓ ∈ closure (U : Set (PrincipalSeries s)) := closure_mono horbit h
    rwa [hclosed.closure_eq] at h'
  have hbound (ℓ : ℕ) (hne : a ℓ ≠ 0) : ℓ < Module.finrank ℂ U := by
    have ht := harmonicKType_multiplicity_one s ℓ
    have hi : IsKInvariant s (U ⊓ harmonicKType s ℓ) := by
      intro k v hv
      exact ⟨hU k v hv.1, ht.1 k v hv.2⟩
    have hn : U ⊓ harmonicKType s ℓ ≠ ⊥ := by
      intro he
      have hm : a ℓ ∈ U ⊓ harmonicKType s ℓ := ⟨haU ℓ, htype ℓ⟩
      rw [he] at hm
      exact hne (by simpa using hm)
    have he := (ht.2.2.1 (U ⊓ harmonicKType s ℓ) inf_le_right hi).resolve_left hn
    have hle : harmonicKType s ℓ ≤ U := by
      rw [← he]
      exact inf_le_left
    have hd := Submodule.finrank_mono hle
    rw [ht.2.1] at hd
    omega
  have hzero (ℓ : ℕ) (hℓ : Module.finrank ℂ U ≤ ℓ) : a ℓ = 0 := by
    by_contra hn
    exact (not_lt.mpr hℓ) (hbound ℓ hn)
  have hsum (N : ℕ) (hN : Module.finrank ℂ U ≤ N) :
      (∑ ℓ ∈ Finset.range N, a ℓ) = ∑ ℓ ∈ Finset.range (Module.finrank ℂ U), a ℓ := by
    symm
    apply Finset.sum_subset (Finset.range_mono hN)
    intro ℓ hℓ hnot
    exact hzero ℓ (by simpa using hnot)
  have hevent : (fun N => ∑ ℓ ∈ Finset.range N, a ℓ) =ᶠ[Filter.atTop]
      (fun _ : ℕ => ∑ ℓ ∈ Finset.range (Module.finrank ℂ U), a ℓ) := by
    filter_upwards [Filter.eventually_ge_atTop (Module.finrank ℂ U)] with N hN
    exact hsum N hN
  have heq : (∑ ℓ ∈ Finset.range (Module.finrank ℂ U), a ℓ) = f :=
    tendsto_nhds_unique (tendsto_const_nhds.congr' hevent.symm) hlim
  rw [← heq]
  apply Submodule.sum_mem
  intro ℓ hℓ
  exact (Finset.le_sup (Finset.mem_range_succ_iff.mpr
    (Nat.le_of_lt (Finset.mem_range.mp hℓ))) :
    harmonicKType s ℓ ≤ harmonicBand s (Module.finrank ℂ U)) (htype ℓ)

end DedekindZetaZeroFree.KPLiteralScalarArchUniformBands

namespace DedekindZetaZeroFree.KPLiteralScalarArchCoefficientGeneration
open KPLiteralScalarArchIndependentSlices

def tensorEvaluation {ι X : Type*} [Fintype ι] (S : ι → Submodule ℂ (X → ℂ)) :
    PiTensorProduct ℂ (fun i => S i) →ₗ[ℂ] ((ι → X) → ℂ) :=
  PiTensorProduct.lift
    ((MultilinearMap.mkPiAlgebra ℂ ι ((ι → X) → ℂ)).compLinearMap
      (fun i =>
        ({ toFun := fun f a => f.val (a i)
           map_add' := fun _ _ => rfl
           map_smul' := by
             intro c f
             funext a
             simp only [RingHom.id_apply, Submodule.coe_smul_of_tower, Pi.smul_apply] } :
          S i →ₗ[ℂ] ((ι → X) → ℂ))))

@[simp] theorem tensorEvaluation_pure {ι X : Type*} [Fintype ι]
    (S : ι → Submodule ℂ (X → ℂ)) (f : ∀ i, S i) (a : ι → X) :
    tensorEvaluation S (PiTensorProduct.tprod ℂ f) a = ∏ i, (f i).val (a i) := by
  simp [tensorEvaluation]

private theorem product_span_eq_range {ι X : Type*} [Fintype ι]
    (S : ι → Submodule ℂ (X → ℂ)) :
    Submodule.span ℂ (Set.range (fun f : ∀ i, S i => fun a => ∏ i, (f i).val (a i))) =
      (tensorEvaluation S).range := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨f, rfl⟩
    exact ⟨PiTensorProduct.tprod ℂ f, funext (tensorEvaluation_pure S f)⟩
  · rintro h ⟨t, rfl⟩
    induction t using PiTensorProduct.induction_on with
    | smul_tprod c f =>
      rw [map_smul]
      apply Submodule.smul_mem
      exact Submodule.subset_span ⟨f, (funext (tensorEvaluation_pure S f)).symm⟩
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy

theorem uniform_pure_sampling
    {ι X : Type*} [Fintype ι]
    (S : ι → Submodule ℂ (X → ℂ)) [∀ i, FiniteDimensional ℂ (S i)] :
    ∃ (n : ℕ) (p : Fin n → (ι → X)) (c : Fin n → ℂ) (f : Fin n → ∀ i, S i),
      ∀ h ∈ Submodule.span ℂ (Set.range
        (fun f : ∀ i, S i => fun a => ∏ i, (f i).val (a i))),
        ∀ a, h a = ∑ j, c j * h (p j) * ∏ i, (f j i).val (a i) := by
  let R : Submodule ℂ ((ι → X) → ℂ) := Submodule.span ℂ (Set.range
    (fun f : ∀ i, S i => fun a => ∏ i, (f i).val (a i)))
  have hfin : Module.Finite ℂ R := by
    rw [show R = (tensorEvaluation S).range from product_span_eq_range S]
    infer_instance
  let : Module.Finite ℂ R := hfin
  obtain ⟨m, p, b, hb⟩ := finite_interpolation R
  have hx (i : Fin m) : ∃ d : (∀ j, S j) →₀ ℂ,
      d.sum (fun f c => c • (fun a => ∏ j, (f j).val (a j))) = (b i).val :=
    Finsupp.mem_span_range_iff_exists_finsupp.mp (b i).property
  choose d hd using hx
  let J := (i : Fin m) × (d i).support
  let E := Fintype.equivFin J
  refine ⟨Fintype.card J, fun j => p (E.symm j).1,
    fun j => d (E.symm j).1 (E.symm j).2.val,
    fun j => (E.symm j).2.val, ?_⟩
  intro h hh a
  have hbase := hb (⟨h, hh⟩ : R) a
  change h a = _ at hbase
  rw [hbase]
  have he (i : Fin m) : (b i).val a =
      ∑ f ∈ (d i).support, d i f * ∏ j, (f j).val (a j) := by
    have hi := congrFun (hd i) a
    simpa only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hi.symm
  simp_rw [he, Finset.mul_sum]
  have hs : (∑ i : Fin m, ∑ f ∈ (d i).support,
      h (p i) * (d i f * ∏ j, (f j).val (a j))) =
      ∑ j : J, d j.1 j.2.val * h (p j.1) * ∏ i, (j.2.val i).val (a i) := by
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_attach]
    apply Finset.sum_congr rfl
    intro f _
    ring
  rw [hs]
  exact Fintype.sum_equiv E _ _ (fun j => by
    exact (congrArg (fun u : J => d u.1 u.2.val * h (p u.1) *
      ∏ i, (u.2.val i).val (a i)) (E.symm_apply_apply j)).symm)

open KPCplxPrincipalSeriesCharts KPCplxIntertwinerEigenvalues

theorem harmonic_band_uniform_sampling
    {ι : Type*} [Fintype ι] (N : ι → ℕ) :
    ∃ (n : ℕ) (p : Fin n → (ι → KPCplxCharacterHaar.ComplexGL2))
      (c : Fin n → ℂ) (f : Fin n → ι → KPLiteralTensor.harmonicPlus),
      ∀ h : (ι → KPCplxCharacterHaar.ComplexGL2) → ℂ,
        h ∈ Submodule.span ℂ (Set.range
          (fun f : ∀ i, (harmonicBandEvaluation positiveParameter (N i)).range =>
            fun a => ∏ i, (f i).val (a i))) →
        ∀ a, h a = ∑ j, c j * h (p j) * ∏ i, (f j i).val (a i) := by
  let : ∀ i, Module.Finite ℂ (harmonicBand positiveParameter (N i)) :=
    fun i => harmonicBand_finite _ _
  obtain ⟨n, p, c, f, hp⟩ := uniform_pure_sampling
    (fun i => (harmonicBandEvaluation positiveParameter (N i)).range)
  choose b hb using fun j i => (f j i).property
  have hle (i : ι) : harmonicBand positiveParameter (N i) ≤
      KPLiteralTensor.harmonicPlus := by
    apply Finset.sup_le
    intro k _
    exact le_iSup _ k
  refine ⟨n, p, c, fun j i => ⟨(b j i).val, hle i (b j i).property⟩, ?_⟩
  intro h hh a
  rw [hp h hh a]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  exact (congrFun (hb j i) (a i)).symm

theorem harmonic_family_sampling
    {ι Y : Type*} [Fintype ι] [DecidableEq ι] (N : ι → ℕ)
    (h : Y → (ι → KPCplxCharacterHaar.ComplexGL2) → ℂ)
    (hh : ∀ y i a, (fun x => h y (Function.update a i x)) ∈
      (harmonicBandEvaluation positiveParameter (N i)).range) :
    ∃ (n : ℕ) (p : Fin n → (ι → KPCplxCharacterHaar.ComplexGL2))
      (c : Fin n → ℂ) (f : Fin n → ι → KPLiteralTensor.harmonicPlus),
      ∀ y a, h y a = ∑ j, c j * h y (p j) * ∏ i, (f j i).val (a i) := by
  let : ∀ i, Module.Finite ℂ (harmonicBand positiveParameter (N i)) :=
    fun i => harmonicBand_finite _ _
  obtain ⟨n, p, c, f, hp⟩ := harmonic_band_uniform_sampling N
  exact ⟨n, p, c, f, fun y => hp (h y)
    (independent_slices_mem_product_span _ (h y) (hh y))⟩

end DedekindZetaZeroFree.KPLiteralScalarArchCoefficientGeneration

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.Complex.SphericalWordHarmonicBand
section






noncomputable section

namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualRaisingLocal

open KPCplxPrincipalSeriesCharts KPCplxCharacterHaar KPCplxIntertwinerEigenvalues
open ComplexFractionalInverse

theorem polynomialHopf_native_band (p : MvPolynomial (Fin 3) ℂ) :
    ∃ (N : ℕ) (h : PrincipalSeries positiveParameter),
      h ∈ (Finset.range (N + 1)).sup (harmonicKType positiveParameter) ∧
      ∀ k : ComplexSU2, h (complexSU2Embedding k) =
        MvPolynomial.eval (compactSphereCoordinate k) p := by
  classical
  obtain ⟨I, q, hq, he⟩ := finite_fischer_spanning p
  have hlift : ∀ ℓ, ∃ h : PrincipalSeries positiveParameter,
      sphereProfile positiveParameter h = polynomialSphere (q ℓ) := by
    intro ℓ
    exact sphereProfile_surjective positiveParameter _ (polynomialSphere_smooth _)
  choose h hh using hlift
  have hmem : ∀ ℓ ∈ I, h ℓ ∈ harmonicKType positiveParameter ℓ := by
    intro ℓ hℓ
    refine ⟨q ℓ, hq ℓ hℓ, ?_⟩
    funext k
    rw [KPCplxActualImageProof.polynomialCompactRestriction_eq_hopf,
      (sphereProfile_spec positiveParameter (h ℓ)).2 k, hh]
  let N := I.sup id
  refine ⟨N, ∑ ℓ ∈ I, h ℓ, ?_, ?_⟩
  · apply Submodule.sum_mem
    intro ℓ hℓ
    have hℓN : ℓ ≤ N := Finset.le_sup (f := id) hℓ
    exact (Finset.le_sup (s := Finset.range (N + 1))
      (f := harmonicKType positiveParameter) (Finset.mem_range.mpr (Nat.lt_succ_of_le hℓN)))
      (hmem ℓ hℓ)
  · intro k
    have hp := KPCplxActualImageProof.polynomialCompactRestriction_eq_hopf p k
    change MvPolynomial.eval (compactSphereCoordinate k) p = polynomialSphere p (hopf k) at hp
    rw [hp, he]
    simp only [Submodule.coe_sum, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro ℓ hℓ
    exact ((sphereProfile_spec positiveParameter (h ℓ)).2 k).trans (congrFun (hh ℓ) (hopf k))

open scoped Matrix

def bottomRowMass (g : KPContHolomorphicKGeneration.Mat) : ℂ :=
  g 1 0 * star (g 1 0) + g 1 1 * star (g 1 1)

def bottomRowProjector (g : KPContHolomorphicKGeneration.Mat) :
    Matrix (Fin 2) (Fin 2) ℂ := fun i j => star (g 1 i) * g 1 j / bottomRowMass g

def projectorMassDirection (X P : KPContHolomorphicKGeneration.Mat) : ℂ :=
  Matrix.trace (Xᴴ * P + P * X)

def projectorDirection (X P : KPContHolomorphicKGeneration.Mat) :
    KPContHolomorphicKGeneration.Mat :=
  Xᴴ * P + P * X - projectorMassDirection X P • P

theorem bottomRowMass_eq (g : KPContHolomorphicKGeneration.Mat) :
    bottomRowMass g = ((‖g 1 0‖ ^ 2 + ‖g 1 1‖ ^ 2 : ℝ) : ℂ) := by
  simp [bottomRowMass, KPCplxPrincipalSeriesCharts.bottomRowNormSq,
    Complex.star_def, Complex.mul_conj', Complex.ofReal_add]

private theorem mass_ne_zero (g : ComplexGL2) : bottomRowMass g ≠ 0 := by
  rw [bottomRowMass_eq]
  apply Complex.ofReal_ne_zero.mpr
  have hd := Matrix.GeneralLinearGroup.det_ne_zero g
  intro hz
  have h10 : (g : KPContHolomorphicKGeneration.Mat) 1 0 = 0 := by
    apply norm_eq_zero.mp
    nlinarith [norm_nonneg ((g : KPContHolomorphicKGeneration.Mat) 1 0),
      norm_nonneg ((g : KPContHolomorphicKGeneration.Mat) 1 1)]
  have h11 : (g : KPContHolomorphicKGeneration.Mat) 1 1 = 0 := by
    apply norm_eq_zero.mp
    nlinarith [norm_nonneg ((g : KPContHolomorphicKGeneration.Mat) 1 0),
      norm_nonneg ((g : KPContHolomorphicKGeneration.Mat) 1 1)]
  exact hd (by rw [Matrix.det_fin_two, h10, h11]; ring)

private theorem mass_direction_identity (X g : KPContHolomorphicKGeneration.Mat)
    (hg : bottomRowMass g ≠ 0) :
    ((∑ i : Fin 2, ((g * X) 1 i * star (g 1 i) + g 1 i * star ((g * X) 1 i))) /
      bottomRowMass g) = projectorMassDirection X (bottomRowProjector g) := by
  simp only [projectorMassDirection, Matrix.trace, Matrix.diag, Matrix.add_apply,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, bottomRowProjector,
    star_add, star_mul]
  field_simp
  <;> ring

theorem bottomRowMass_hasDerivAt
    (X : KPContHolomorphicKGeneration.Mat) (g : ComplexGL2)
    (c : ℝ → KPContHolomorphicKGeneration.Mat)
    (hc : c 0 = g)
    (hd : ∀ i, HasDerivAt (fun t => c t 1 i) (((g : KPContHolomorphicKGeneration.Mat) * X) 1 i) 0) :
    HasDerivAt (fun t => bottomRowMass (c t))
      (bottomRowMass g * projectorMassDirection X (bottomRowProjector g)) 0 := by
  have hraw := ((hd 0).mul (hd 0).star).add ((hd 1).mul (hd 1).star)
  simp only [hc] at hraw
  have he := mass_direction_identity X g (mass_ne_zero g)
  have hn : (∑ i : Fin 2, (((g : KPContHolomorphicKGeneration.Mat) * X) 1 i * star ((g : KPContHolomorphicKGeneration.Mat) 1 i) +
      (g : KPContHolomorphicKGeneration.Mat) 1 i * star (((g : KPContHolomorphicKGeneration.Mat) * X) 1 i))) =
      bottomRowMass g * projectorMassDirection X (bottomRowProjector g) := by
    exact (div_eq_iff (mass_ne_zero g)).mp he |>.trans (mul_comm _ _)
  simp only [Fin.sum_univ_two] at hn
  rw [hn] at hraw
  exact hraw

theorem bottomRowProjector_hasDerivAt
    (X : KPContHolomorphicKGeneration.Mat) (g : ComplexGL2)
    (c : ℝ → KPContHolomorphicKGeneration.Mat)
    (hc : c 0 = g)
    (hd : ∀ i, HasDerivAt (fun t => c t 1 i) (((g : KPContHolomorphicKGeneration.Mat) * X) 1 i) 0)
    (i j : Fin 2) :
    HasDerivAt (fun t => bottomRowProjector (c t) i j)
      (projectorDirection X (bottomRowProjector g) i j) 0 := by
  have hm := bottomRowMass_hasDerivAt X g c hc hd
  have hn := ((hd i).star.mul (hd j)).div hm (by simpa [hc] using mass_ne_zero g)
  simp only [hc] at hn
  change HasDerivAt (fun t => bottomRowProjector (c t) i j) _ 0 at hn
  apply hn.congr_deriv
  dsimp only [Pi.mul_apply]
  rw [hc]
  simp only [projectorDirection, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
    bottomRowProjector, star_add, star_mul]
  field_simp
  <;> ring

 def bottomRowOuter (g : KPContHolomorphicKGeneration.Mat) :
    KPContHolomorphicKGeneration.Mat := fun i j => star (g 1 i) * g 1 j
private theorem bottomRowOuter_mul (g k : KPContHolomorphicKGeneration.Mat) :
    bottomRowOuter (g * k) = kᴴ * bottomRowOuter g * k := by
  ext i j
  simp only [bottomRowOuter, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.conjTranspose_apply, star_add, star_mul]
  ring
private theorem mass_trace_outer (g : KPContHolomorphicKGeneration.Mat) :
    bottomRowMass g = Matrix.trace (bottomRowOuter g) := by
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, bottomRowOuter, bottomRowMass]
  ring

theorem bottomRowMass_right_su2 (g : KPContHolomorphicKGeneration.Mat) (k : ComplexSU2) :
    bottomRowMass (g * (k : KPContHolomorphicKGeneration.Mat)) = bottomRowMass g := by
  rw [mass_trace_outer, bottomRowOuter_mul, Matrix.trace_mul_cycle]
  have hk : (k : KPContHolomorphicKGeneration.Mat) * (k : KPContHolomorphicKGeneration.Mat)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp k.property).1
  rw [hk, Matrix.one_mul, ← mass_trace_outer]

def sphericalRatio (g : ComplexGL2) : ℝ :=
  ‖((Matrix.GeneralLinearGroup.det g : ℂˣ) : ℂ)‖ / bottomRowNormSq g

theorem sphericalRatio_right_su2 (g : ComplexGL2) (k : ComplexSU2) :
    sphericalRatio (g * complexSU2Embedding k) = sphericalRatio g := by
  have hrow : bottomRowNormSq (g * complexSU2Embedding k) = bottomRowNormSq g := by
    have hm := bottomRowMass_right_su2 (g : KPContHolomorphicKGeneration.Mat) k
    rw [bottomRowMass_eq, bottomRowMass_eq] at hm
    exact Complex.ofReal_injective hm
  unfold sphericalRatio
  rw [hrow, map_mul]
  have hk : ((Matrix.GeneralLinearGroup.det (complexSU2Embedding k) : ℂˣ) : ℂ) = 1 :=
    (Matrix.mem_specialUnitaryGroup_iff.mp k.property).2
  rw [Units.val_mul, hk, mul_one]

def projectorSpherePolynomial (i j : Fin 2) : MvPolynomial (Fin 3) ℂ :=
  if i = 0 then
    if j = 0 then MvPolynomial.C (1 / 2) * (1 + MvPolynomial.X 2)
    else MvPolynomial.C (1 / 2) * (MvPolynomial.X 0 - MvPolynomial.C Complex.I * MvPolynomial.X 1)
  else
    if j = 0 then MvPolynomial.C (1 / 2) * (MvPolynomial.X 0 + MvPolynomial.C Complex.I * MvPolynomial.X 1)
    else MvPolynomial.C (1 / 2) * (1 - MvPolynomial.X 2)

theorem bottomRowProjector_compact (k : ComplexSU2) (i j : Fin 2) :
    bottomRowProjector k i j =
      MvPolynomial.eval (compactSphereCoordinate k) (projectorSpherePolynomial i j) := by
  have hm : bottomRowMass k = 1 := by
    have hk := RepresentationTheory.KPContHolomorphicKGenerationProve.RaisingCalculation.rowB_compact k
    rw [bottomRowMass_eq]
    exact_mod_cast hk
  have hn : ‖(k : KPContHolomorphicKGeneration.Mat) 1 0‖ ^ 2 +
      ‖(k : KPContHolomorphicKGeneration.Mat) 1 1‖ ^ 2 = 1 :=
    RepresentationTheory.KPContHolomorphicKGenerationProve.RaisingCalculation.rowB_compact k
  have hc := Complex.re_add_im ((k : KPContHolomorphicKGeneration.Mat) 1 0 *
    star ((k : KPContHolomorphicKGeneration.Mat) 1 1))
  fin_cases i <;> fin_cases j <;>
    simp [bottomRowProjector, hm, projectorSpherePolynomial, compactSphereCoordinate,
      Complex.star_def, Complex.mul_conj'] at *
  all_goals apply Complex.ext <;>
    simp [Complex.mul_re, Complex.mul_im, ← Complex.ofReal_pow, Complex.sq_norm, Complex.normSq_apply] at * <;> nlinarith

theorem projectorPolynomial_native_band
    (p : MvPolynomial (Fin 2 × Fin 2) ℂ) :
    ∃ (N : ℕ) (h : PrincipalSeries positiveParameter),
      h ∈ (Finset.range (N + 1)).sup (harmonicKType positiveParameter) ∧
      ∀ k : ComplexSU2, h (complexSU2Embedding k) =
        MvPolynomial.eval (fun ij => bottomRowProjector k ij.1 ij.2) p := by
  let q := MvPolynomial.eval₂Hom MvPolynomial.C
    (fun ij : Fin 2 × Fin 2 => projectorSpherePolynomial ij.1 ij.2) p
  obtain ⟨N, h, hh, he⟩ := polynomialHopf_native_band q
  refine ⟨N, h, hh, ?_⟩
  intro k
  rw [he]
  dsimp only [q]
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval_eval₂]
  have hc : (MvPolynomial.eval (compactSphereCoordinate k)).comp MvPolynomial.C = RingHom.id ℂ := by
    ext z
    simp
  rw [hc, MvPolynomial.eval₂_id]
  have hi : (fun ij : Fin 2 × Fin 2 => MvPolynomial.eval (compactSphereCoordinate k)
      (projectorSpherePolynomial ij.1 ij.2)) =
      (fun ij => bottomRowProjector k ij.1 ij.2) := by
    funext ij
    exact (bottomRowProjector_compact k ij.1 ij.2).symm
  rw [hi]

theorem determinant_right_hasDerivAt
    (X : KPContHolomorphicKGeneration.Mat) (g : ComplexGL2)
    (c : ℝ → KPContHolomorphicKGeneration.Mat) (hc : c 0 = g)
    (hd : ∀ i j, HasDerivAt (fun t => c t i j)
      (((g : KPContHolomorphicKGeneration.Mat) * X) i j) 0) :
    HasDerivAt (fun t => (c t).det)
      ((g : KPContHolomorphicKGeneration.Mat).det * Matrix.trace X) 0 := by
  have he := ((hd 0 0).mul (hd 1 1)).sub ((hd 0 1).mul (hd 1 0))
  simp only [hc] at he
  simp only [Matrix.det_fin_two]
  apply he.congr_deriv
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace, Matrix.diag,
    Matrix.det_fin_two]
  ring

section NormalizedCalculus
open scoped ContDiff Matrix.Norms.Elementwise
set_option backward.isDefEq.respectTransparency false
 abbrev LM := KPContHolomorphicKGeneration.Mat

theorem projectorMassDirection_real (X g : LM) :
    ((projectorMassDirection X (bottomRowProjector g)).re : ℂ) =
      projectorMassDirection X (bottomRowProjector g) := by
  have hm : star (bottomRowMass g) = bottomRowMass g := by
    simp only [bottomRowMass, star_add, star_mul, star_star]
  have hs : star (projectorMassDirection X (bottomRowProjector g)) =
      projectorMassDirection X (bottomRowProjector g) := by
    simp only [projectorMassDirection, Matrix.trace, Matrix.diag, Matrix.add_apply,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, bottomRowProjector]
    simp only [star_add, star_mul, star_div, star_inv₀, star_star, hm]
    simp only [Complex.star_def, map_add, map_mul, map_div₀, map_inv₀, Complex.conj_conj]
    have hm' : star (bottomRowMass g) = bottomRowMass g := hm
    simp only [Complex.star_def] at hm'
    rw [hm']
    ring
  apply Complex.ext
  · simp
  · have hi := congrArg Complex.im hs
    simp only [Complex.star_def, Complex.conj_im] at hi
    simpa using (show 0 = (projectorMassDirection X (bottomRowProjector g)).im by linarith)
private theorem logNormDeriv {f : ℝ → ℂ} {d : ℂ} (hf : HasDerivAt f d 0) (h0 : f 0 ≠ 0) :
    HasDerivAt (fun t => Real.log ‖f t‖) ((d / f 0).re) 0 := by
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (hf.mul hf.star)
  change HasDerivAt (fun t => (f t * star (f t)).re) _ 0 at h
  have he : (fun t => (f t * star (f t)).re) = (fun t => ‖f t‖ ^ 2) := by
    funext t
    simp [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
  rw [he] at h
  have hl := (h.log (pow_ne_zero 2 (norm_ne_zero_iff.mpr h0))).div_const 2
  have hl' : (fun t => Real.log (‖f t‖ ^ 2) / 2) = (fun t => Real.log ‖f t‖) := by
    funext t; rw [Real.log_pow]; ring
  rw [hl'] at hl
  apply hl.congr_deriv
  simp only [Complex.reCLM_apply, Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re,
    Complex.conj_im, Complex.div_re, Complex.normSq_apply, Complex.sq_norm]
  field_simp
  <;> ring

theorem sphericalLogRatio_hasDerivAt (X : LM) (g : ComplexGL2) (c : ℝ → LM) (hc : c 0 = g)
    (hd : ∀ i j, HasDerivAt (fun t => c t i j) (((g : LM) * X) i j) 0) :
    HasDerivAt (fun t => Real.log (‖(c t).det‖ /
      (‖c t 1 0‖ ^ 2 + ‖c t 1 1‖ ^ 2)))
      ((Matrix.trace X).re - (projectorMassDirection X (bottomRowProjector g)).re) 0 := by
  have hdet := determinant_right_hasDerivAt X g c hc hd
  have hne := Matrix.GeneralLinearGroup.det_ne_zero g
  have hnorm : HasDerivAt (fun t => Real.log ‖(c t).det‖) (Matrix.trace X).re 0 := by
    have h := logNormDeriv hdet (by simpa [hc] using hne)
    simpa [hc, mul_div_cancel_left₀ _ hne] using h
  have hm := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0
    (bottomRowMass_hasDerivAt X g c hc (hd 1))
  change HasDerivAt (fun t => (bottomRowMass (c t)).re) _ 0 at hm
  simp only [bottomRowMass_eq, Complex.reCLM_apply, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    zero_mul, sub_zero] at hm
  have hrow : 0 < ‖(g : LM) 1 0‖ ^ 2 + ‖(g : LM) 1 1‖ ^ 2 := by
    exact RepresentationTheory.KPContHolomorphicKGenerationProve.RaisingCalculation.rowB_pos g
  have hlog := hm.log (by simpa [hc] using ne_of_gt hrow)
  simp only [hc] at hlog
  have he : (((‖(g : LM) 1 0‖ ^ 2 + ‖(g : LM) 1 1‖ ^ 2) *
      (projectorMassDirection X (bottomRowProjector g)).re) /
      (‖(g : LM) 1 0‖ ^ 2 + ‖(g : LM) 1 1‖ ^ 2)) =
      (projectorMassDirection X (bottomRowProjector g)).re :=
    mul_div_cancel_left₀ _ (ne_of_gt hrow)
  rw [he] at hlog
  apply (hnorm.sub hlog).congr_of_eventuallyEq
  have hct : ContinuousAt (fun t => (c t).det) 0 := hdet.continuousAt
  have hcr : ContinuousAt (fun t => ‖c t 1 0‖ ^ 2 + ‖c t 1 1‖ ^ 2) 0 := hm.continuousAt
  filter_upwards [hct.eventually_ne (by simpa [hc] using hne),
    hcr.eventually_ne (by simpa [hc] using ne_of_gt hrow)] with t ht hr
  exact (Real.log_div (norm_ne_zero_iff.mpr ht) hr)

end NormalizedCalculus

section PolynomialProjectorWords
open scoped Matrix ContDiff Matrix.Norms.Elementwise
set_option backward.isDefEq.respectTransparency false

 abbrev BM := KPContHolomorphicKGeneration.Mat
 abbrev PP := MvPolynomial (Fin 2 × Fin 2) ℂ
 def pCoord : Matrix (Fin 2) (Fin 2) PP := fun i j => MvPolynomial.X (i,j)
 def pMass (X : BM) : PP :=
  Matrix.trace ((Xᴴ).map MvPolynomial.C * pCoord + pCoord * X.map MvPolynomial.C)
 def pField (X : BM) : Matrix (Fin 2) (Fin 2) PP :=
  (Xᴴ).map MvPolynomial.C * pCoord + pCoord * X.map MvPolynomial.C - pMass X • pCoord
 def peval (p : PP) (g : BM) : ℂ :=
  MvPolynomial.eval (fun ij => bottomRowProjector g ij.1 ij.2) p
private theorem peval_mass (X g : BM) :
    peval (pMass X) g = projectorMassDirection X (bottomRowProjector g) := by
  simp [peval, pMass, pCoord, projectorMassDirection, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply]
private theorem peval_field (X g : BM) (i j : Fin 2) :
    peval (pField X i j) g = projectorDirection X (bottomRowProjector g) i j := by
  simp [peval, pField, pMass, pCoord, projectorDirection, projectorMassDirection,
    Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply]
private theorem p_derivative (X : BM) (p : PP) : ∃ q : PP,
    ∀ (g : ComplexGL2) (c : ℝ → BM), c 0 = g →
      (∀ i, HasDerivAt (fun t => c t 1 i) (((g : BM) * X) 1 i) 0) →
      HasDerivAt (fun t => peval p (c t)) (peval q g) 0 := by
  induction p using MvPolynomial.induction_on with
  | C z => exact ⟨0, by intro g c hc hd; simpa [peval] using hasDerivAt_const (0 : ℝ) z⟩
  | add p r hp hr =>
    obtain ⟨q,hq⟩ := hp
    obtain ⟨u,hu⟩ := hr
    refine ⟨q+u, ?_⟩
    intro g c hc hd
    convert (hq g c hc hd).add (hu g c hc hd) using 1 <;> simp [peval] <;> rfl
  | mul_X p ij hp =>
    obtain ⟨q,hq⟩ := hp
    refine ⟨q * MvPolynomial.X ij + p * pField X ij.1 ij.2, ?_⟩
    intro g c hc hd
    have hf := bottomRowProjector_hasDerivAt X g c hc hd ij.1 ij.2
    have hh := (hq g c hc hd).mul hf
    convert hh using 1 <;> simp [peval, hc, ← peval_field X (g : BM) ij.1 ij.2] <;> rfl
 def bDomain : Set BM := {g | g.det ≠ 0}
private theorem bDomain_open : IsOpen bDomain := by
  have hc : Continuous (fun g : BM => g.det) := by
    simp only [Matrix.det_fin_two]; fun_prop
  exact isOpen_ne_fun hc continuous_const
private theorem peval_smooth (p : PP) : ContDiffOn ℝ ∞ (peval p) bDomain := by
  have hcoord : ∀ ij : Fin 2 × Fin 2,
      ContDiffOn ℝ ∞ (fun g : BM => bottomRowProjector g ij.1 ij.2) bDomain := by
    intro ij
    have he (i : Fin 2) : ContDiff ℝ ∞ (fun g : BM => g 1 i) := by fun_prop
    have hm : ContDiff ℝ ∞ bottomRowMass :=
      ((he 0).mul ((Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp (he 0))).add ((he 1).mul ((Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp (he 1)))
    have hn : ContDiff ℝ ∞ (fun g : BM => star (g 1 ij.1) * g 1 ij.2) := by
      convert (((Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp (he ij.1)).mul (he ij.2)) using 1
      rfl
    have hz : ∀ g ∈ bDomain, bottomRowMass g ≠ 0 := by
      intro g hg
      have hz : bottomRowMass g ≠ 0 := by
        rw [bottomRowMass_eq]
        apply Complex.ofReal_ne_zero.mpr
        have hr := RepresentationTheory.KPContHolomorphicKGenerationProve.RaisingCalculation.rowB_pos
          (Matrix.GeneralLinearGroup.mkOfDetNeZero g hg)
        exact ne_of_gt hr
      exact hz
    convert hn.contDiffOn.mul (hm.contDiffOn.inv hz) using 1
    funext g; simp [bottomRowProjector, div_eq_mul_inv]
  induction p using MvPolynomial.induction_on with
  | C z =>
    convert (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : BM => z) bDomain) using 1
    funext g; simp [peval]
  | add p q hp hq =>
    convert hp.add hq using 1
    funext g; simp [peval]
  | mul_X p ij hp =>
    convert hp.mul (hcoord ij) using 1
    funext g; simp [peval]
 def bDirection (X : BM) (h : BM → ℂ) (g : BM) : ℂ := fderiv ℝ h g (g * X)
private theorem along_right (X : BM) (g : ComplexGL2) (h : BM → ℂ)
    (hh : DifferentiableAt ℝ h (g : BM)) (d : ℂ)
    (hd : HasDerivAt (fun t : ℝ => h ((g : BM) + t • ((g : BM) * X))) d 0) :
    bDirection X h g = d := by
  have hc : HasDerivAt (fun t : ℝ => (g : BM) + t • ((g : BM) * X)) ((g : BM) * X) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const ((g : BM) * X) |>.const_add (g : BM)
  have he := hh.hasFDerivAt.comp_hasDerivAt_of_eq 0 hc (by simp)
  exact he.unique hd
private theorem p_direction (X : BM) (p : PP) : ∃ q : PP,
    ∀ g : ComplexGL2, bDirection X (peval p) g = peval q g := by
  obtain ⟨q,hq⟩ := p_derivative X p
  refine ⟨q, ?_⟩
  intro g
  apply along_right X g _
    (((peval_smooth p).contDiffAt (bDomain_open.mem_nhds (Matrix.GeneralLinearGroup.det_ne_zero g))).differentiableAt (by simp))
  apply hq g _ (by simp)
  intro i
  change HasDerivAt (fun t : ℝ => (g : BM) 1 i + t • (((g : BM) * X) 1 i)) _ 0
  simpa using (hasDerivAt_id (0 : ℝ)).smul_const (((g : BM) * X) 1 i) |>.const_add ((g : BM) 1 i)
 def bPhase (g : BM) : ℂ :=
  (Real.log (‖g.det‖ / (‖g 1 0‖ ^ 2 + ‖g 1 1‖ ^ 2)) : ℂ)
 def bExponent : Polynomial ℂ :=
  Polynomial.C (1 + 2 * (positiveParameter : ℂ)) + Polynomial.C 2 * Polynomial.X
 def bLog (X : BM) : PP := MvPolynomial.C ((Matrix.trace X).re : ℂ) - pMass X
private theorem bPhase_smooth : ContDiffOn ℝ ∞ bPhase bDomain := by
  have hd : ContDiff ℝ ∞ (fun g : BM => g.det) := by
    simp only [Matrix.det_fin_two]; fun_prop
  have hr : ContDiff ℝ ∞ (fun g : BM => ‖g 1 0‖ ^ 2 + ‖g 1 1‖ ^ 2) := by
    apply ContDiff.add
    · exact (by fun_prop : ContDiff ℝ ∞ (fun g : BM => g 1 0)).norm_sq (𝕜 := ℂ)
    · exact (by fun_prop : ContDiff ℝ ∞ (fun g : BM => g 1 1)).norm_sq (𝕜 := ℂ)
  have hp : ∀ g ∈ bDomain, 0 < ‖g 1 0‖ ^ 2 + ‖g 1 1‖ ^ 2 := by
    intro g hg
    exact RepresentationTheory.KPContHolomorphicKGenerationProve.RaisingCalculation.rowB_pos
      (Matrix.GeneralLinearGroup.mkOfDetNeZero g hg)
  have hl := ((hd.contDiffOn.norm ℂ (fun g hg => hg)).div hr.contDiffOn
    (fun g hg => ne_of_gt (hp g hg))).log
    (fun g hg => ne_of_gt (div_pos (norm_pos_iff.mpr hg) (hp g hg)))
  exact Complex.ofRealCLM.contDiff.comp_contDiffOn hl
private theorem phase_direction (X : BM) (g : ComplexGL2) :
    bDirection X bPhase g = peval (bLog X) g := by
  apply along_right X g _
    ((bPhase_smooth.contDiffAt (bDomain_open.mem_nhds (Matrix.GeneralLinearGroup.det_ne_zero g))).differentiableAt (by simp))
  have hc : ∀ i j, HasDerivAt (fun t : ℝ => ((g : BM) + t • ((g : BM) * X)) i j)
      (((g : BM) * X) i j) 0 := by
    intro i j
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (((g : BM) * X) i j) |>.const_add ((g : BM) i j)
  have hl := (sphericalLogRatio_hasDerivAt X g _ (by simp) hc).ofReal_comp
  convert hl using 1
  · rfl
  · change peval (MvPolynomial.C ((Matrix.trace X).re : ℂ) - pMass X) (g : BM) = _
    rw [show peval (MvPolynomial.C ((Matrix.trace X).re : ℂ) - pMass X) (g : BM) =
      ((Matrix.trace X).re : ℂ) - peval (pMass X) (g : BM) by simp [peval]]
    rw [peval_mass, Complex.ofReal_sub, projectorMassDirection_real]

 def bAtom (p : Polynomial ℂ) (q : PP) (s : ℂ) (g : BM) : ℂ :=
  Complex.exp (bExponent.eval s * bPhase g) * p.eval s * peval q g
 inductive ProjectorSeparated : (ℂ → BM → ℂ) → Prop
  | atom (p : Polynomial ℂ) (q : PP) : ProjectorSeparated (bAtom p q)
  | add {H G} : ProjectorSeparated H → ProjectorSeparated G →
      ProjectorSeparated (fun s g => H s g + G s g)
private theorem projectorSeparated_smooth {H} (hH : ProjectorSeparated H) (s : ℂ) :
    ContDiffOn ℝ ∞ (H s) bDomain := by
  induction hH with
  | atom p q => exact ((contDiffOn_const.mul bPhase_smooth).cexp.mul contDiffOn_const).mul (peval_smooth q)
  | add hH hG ihH ihG => exact ihH.add ihG
private theorem projectorSeparated_derivative {H} (hH : ProjectorSeparated H) (X : BM) :
    ∃ H', ProjectorSeparated H' ∧ ∀ s (a : ComplexGL2), H' s (a : BM) = bDirection X (H s) a := by
  induction hH with
  | atom p q =>
    obtain ⟨u,hu⟩ := p_direction X q
    refine ⟨fun s g => bAtom (p * bExponent) (q * bLog X) s g + bAtom p u s g,
      ProjectorSeparated.add (ProjectorSeparated.atom _ _) (ProjectorSeparated.atom _ _), ?_⟩
    intro s a
    have ha := Matrix.GeneralLinearGroup.det_ne_zero a
    have hp := (bPhase_smooth.contDiffAt (bDomain_open.mem_nhds ha)).differentiableAt (by simp)
    have hq := ((peval_smooth q).contDiffAt (bDomain_open.mem_nhds ha)).differentiableAt (by simp)
    have he := (((hp.hasFDerivAt.const_mul (bExponent.eval s)).cexp).mul_const (p.eval s)).mul hq.hasFDerivAt
    change _ = fderiv ℝ ((fun g => Complex.exp (bExponent.eval s * bPhase g) * p.eval s) * peval q) (a : BM) ((a : BM) * X)
    rw [he.fderiv]
    have hphase : fderiv ℝ bPhase (a : BM) ((a : BM) * X) = peval (bLog X) a := phase_direction X a
    have hpoly : fderiv ℝ (peval q) (a : BM) ((a : BM) * X) = peval u a := hu a
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply, smul_eq_mul,
      hphase, hpoly, bAtom, Polynomial.eval_mul, peval, map_mul]
    ring
  | @add H G hH hG ihH ihG =>
    obtain ⟨H',hH',eH⟩ := ihH
    obtain ⟨G',hG',eG⟩ := ihG
    refine ⟨fun s g => H' s g + G' s g, ProjectorSeparated.add hH' hG', ?_⟩
    intro s a
    change H' s (a : BM) + G' s (a : BM) = _
    rw [eH s a, eG s a]
    have hdH := ((projectorSeparated_smooth hH s).contDiffAt
      (bDomain_open.mem_nhds (Matrix.GeneralLinearGroup.det_ne_zero a))).differentiableAt (by simp)
    have hdG := ((projectorSeparated_smooth hG s).contDiffAt
      (bDomain_open.mem_nhds (Matrix.GeneralLinearGroup.det_ne_zero a))).differentiableAt (by simp)
    simp only [bDirection, fderiv_fun_add hdH hdG, ContinuousLinearMap.add_apply]
private theorem projectorSeparated_finite {H} (hH : ProjectorSeparated H) :
    ∃ (n : ℕ) (p : Fin n → Polynomial ℂ) (q : Fin n → PP), ∀ s g,
      H s g = Complex.exp (bExponent.eval s * bPhase g) * ∑ j, (p j).eval s * peval (q j) g := by
  induction hH with
  | atom p q =>
    refine ⟨1, fun _ => p, fun _ => q, ?_⟩
    intro s g
    simp [Fin.sum_univ_one, bAtom, mul_assoc]
  | @add H G hH hG ihH ihG =>
    obtain ⟨n,p,q,he⟩ := ihH
    obtain ⟨m,r,u,ge⟩ := ihG
    refine ⟨n+m,Fin.append p r,Fin.append q u,?_⟩
    intro s g
    change H s g + G s g = _
    rw [he,ge,Fin.sum_univ_add]
    simp only [Fin.append_left,Fin.append_right,mul_add]
private theorem sphericalWord_projector_separated (w : KPContHolomorphicKGeneration.RealLieWord) :
    ∃ H, ProjectorSeparated H ∧ ∀ s a,
      KPContHolomorphicKGeneration.complexSphericalWord w s a = H s (a : BM) := by
  induction w with
  | nil =>
    refine ⟨bAtom 1 1, ProjectorSeparated.atom _ _, ?_⟩
    intro s a
    simp only [KPContHolomorphicKGeneration.complexSphericalWord, List.foldr_nil,
      KPContHolomorphicKGeneration.complexSpherical, bAtom, bExponent,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_one, mul_one, bPhase, bottomRowNormSq, peval, map_one]
    congr 1
    congr 1
    ring
  | cons X w ih =>
    obtain ⟨H,hH,he⟩ := ih
    obtain ⟨H',hH',hd⟩ := projectorSeparated_derivative hH X
    refine ⟨H',hH',?_⟩
    intro s a
    have heq : matrixFunction (KPContHolomorphicKGeneration.complexSphericalWord w s) =ᶠ[nhds (a : BM)] H s := by
      filter_upwards [bDomain_open.mem_nhds (Matrix.GeneralLinearGroup.det_ne_zero a)] with g hg
      unfold matrixFunction
      change g.det ≠ 0 at hg
      rw [dif_pos hg]
      exact he s (Matrix.GeneralLinearGroup.mkOfDetNeZero g hg)
    change fderiv ℝ (matrixFunction (KPContHolomorphicKGeneration.complexSphericalWord w s))
      (a : BM) ((a : BM) * X) = _
    rw [heq.fderiv_eq]
    exact (hd s a).symm

theorem sphericalWord_polynomial_projector_factors
    (w : KPContHolomorphicKGeneration.RealLieWord) :
    ∃ (n : ℕ) (p : Fin n → Polynomial ℂ) (q : Fin n → PP),
      ∀ (s : ℂ) (g : ComplexGL2),
      KPContHolomorphicKGeneration.complexSphericalWord w s g =
        KPContHolomorphicKGeneration.complexSpherical s g *
          ∑ j, (p j).eval s * MvPolynomial.eval
            (fun ij => bottomRowProjector g ij.1 ij.2) (q j) := by
  obtain ⟨H,hH,he⟩ := sphericalWord_projector_separated w
  obtain ⟨n,p,q,hrep⟩ := projectorSeparated_finite hH
  refine ⟨n,p,q,?_⟩
  intro s g
  rw [he,hrep]
  have hexp : Complex.exp (bExponent.eval s * bPhase g) = KPContHolomorphicKGeneration.complexSpherical s g := by
    simp only [bExponent, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_X, bPhase, KPContHolomorphicKGeneration.complexSpherical, bottomRowNormSq]
    congr 1
    congr 1
    ring
  rw [hexp]
  rfl
end PolynomialProjectorWords

theorem sphericalWord_polynomial_harmonic_band :
    ∀ w : KPContHolomorphicKGeneration.RealLieWord,
      ∃ (N n : ℕ)
        (h : Fin n → KPCplxPrincipalSeriesCharts.PrincipalSeries
          KPCplxPrincipalSeriesCharts.positiveParameter)
        (a : Fin n → Polynomial ℂ),
        (∀ j, h j ∈ (Finset.range (N + 1)).sup
          (KPCplxIntertwinerEigenvalues.harmonicKType
            KPCplxPrincipalSeriesCharts.positiveParameter)) ∧
        ∀ (s : ℂ) (k : KPCplxCharacterHaar.ComplexSU2),
          KPContHolomorphicKGeneration.complexSphericalWord w s
            (KPCplxCharacterHaar.complexSU2Embedding k) =
          ∑ j, (a j).eval s * h j (KPCplxCharacterHaar.complexSU2Embedding k) := by
  intro w
  classical
  obtain ⟨n,p,q,he⟩ := sphericalWord_polynomial_projector_factors w
  choose N h hh eh using (fun j => projectorPolynomial_native_band (q j))
  let M := Finset.univ.sup N
  refine ⟨M,n,h,p,?_,?_⟩
  · intro j
    apply (Finset.sup_mono (f := KPCplxIntertwinerEigenvalues.harmonicKType positiveParameter)
      (Finset.range_mono (Nat.add_le_add_right (Finset.le_sup (f := N) (Finset.mem_univ j)) 1)))
    exact hh j
  · intro s k
    rw [he]
    have hb := RepresentationTheory.KPContHolomorphicKGenerationProve.RaisingCalculation.rowB_compact k
    have hd : (k : BM).det = 1 := (Matrix.mem_specialUnitaryGroup_iff.mp k.property).2
    have hs : KPContHolomorphicKGeneration.complexSpherical s (complexSU2Embedding k) = 1 := by
      simp only [KPContHolomorphicKGeneration.complexSpherical]
      change Complex.exp ((1 + 2 * ((positiveParameter : ℂ) + s)) *
        (Real.log (‖(k : BM).det‖ / (‖(k : BM) 1 0‖ ^ 2 + ‖(k : BM) 1 1‖ ^ 2)) : ℂ)) = 1
      change ‖(k : BM) 1 0‖ ^ 2 + ‖(k : BM) 1 1‖ ^ 2 = 1 at hb
      rw [hd,hb]
      simp
    rw [hs,one_mul]
    apply Finset.sum_congr rfl
    intro j hj
    rw [eh j]
    rfl

end DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualRaisingLocal

end

end
