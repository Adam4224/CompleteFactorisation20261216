-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0530
public import DZ436.P0541
public import DZ436.P0534
public import DZ436.P0506
public import DZ436.P0526
public import DZ436.P0456
public import DZ436.P0505
public import DZ436.P0537
public import DZ436.P0543
public import DZ436.P0484
public import DZ436.P0535
public import DZ436.P0362
public import DZ436.P0468
public import DZ436.P0460
public import DZ436.P0395
public import DZ436.P0503
public import DZ436.P0523
public import DZ436.P0252
public import DZ436.P0388
public import DZ436.P0457
public import DZ436.P0331
public import DZ436.P0349
public import DZ436.P0254
public import DZ436.P0327
public import DZ436.P0251
public import DZ436.P0385

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.Friedrichs.WeakChartEquations
section








attribute [-instance] DedekindZetaZeroFree.PGLComplex.AdelicSlices.instMeasurableSpaceActualCover

noncomputable section
open scoped Classical NumberField ContDiff
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContActualFriedrichsWeakChart

open KPContLocalNorm KPContActualChartRestrictionDensity
open KPContSectorCoveredQuotientVocabulary KPContSectorPhaseComponentCharts
open KPContSectorSmoothFramesSupport KPContSectorLineL2Isometry

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)

def inverseMetric (p : Space (KPCuspLogShape.dimension F * 3)) :
    Matrix (Fin (KPCuspLogShape.dimension F * 3))
      (Fin (KPCuspLogShape.dimension F * 3)) ℝ :=
  Matrix.diagonal (fun j =>
    let ik := finProdFinEquiv.symm j
    if ik.2 = 2 then 1 else
      Real.exp (2 * (coordinates F p ik.1).2))

structure ChartCoefficients (A : LocalBall (KPCuspLogShape.dimension F * 3)) where
  lowerDensity : ℝ
  upperDensity : ℝ
  lowerEllipticity : ℝ
  upperEllipticity : ℝ
  lowerDensity_pos : 0 < lowerDensity
  upperDensity_pos : 0 < upperDensity
  lowerEllipticity_pos : 0 < lowerEllipticity
  upperEllipticity_pos : 0 < upperEllipticity
  data : KPContLocalEnergy.Coefficients A lowerDensity upperDensity
    lowerEllipticity upperEllipticity
  density_exact : data.density = density F
  matrix_exact : data.matrix = inverseMetric F
  smooth_near_closed : ∃ V : Set (Space (KPCuspLogShape.dimension F * 3)),
    IsOpen V ∧ KPContLocalCubeEmbedding.closedCarrier A ⊆ V ∧
      ContDiffOn ℝ (⊤ : ℕ∞) data.density V ∧
      ∀ i j, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => data.matrix p i j) V
  closed_density_bounds : ∀ p ∈ KPContLocalCubeEmbedding.closedCarrier A,
    lowerDensity ≤ data.density p ∧ data.density p ≤ upperDensity
  closed_ellipticity_bounds : ∀ p ∈ KPContLocalCubeEmbedding.closedCarrier A,
    ∀ v : Space (KPCuspLogShape.dimension F * 3),
      lowerEllipticity * ‖v‖ ^ 2 ≤ ∑ i, ∑ j, data.matrix p i j * v i * v j
  closed_upper_bound : ∀ p ∈ KPContLocalCubeEmbedding.closedCarrier A,
    ∀ v : Space (KPCuspLogShape.dimension F * 3),
      (∑ i, ∑ j, data.matrix p i j * v i * v j) ≤ upperEllipticity * ‖v‖ ^ 2

private lemma coordinates_snd (p : Space (KPCuspLogShape.dimension F * 3))
    (i : Fin (KPCuspLogShape.dimension F)) :
    (coordinates F p i).2 = p (finProdFinEquiv (i, 2)) := rfl

 def diagFun (p : Space (KPCuspLogShape.dimension F * 3)) :
    Fin (KPCuspLogShape.dimension F * 3) → ℝ :=
  fun j => let ik := finProdFinEquiv.symm j
    if ik.2 = 2 then 1 else Real.exp (2 * p (finProdFinEquiv (ik.1, 2)))

 lemma inverseMetric_eq_diagonal (p : Space (KPCuspLogShape.dimension F * 3)) :
    inverseMetric F p = Matrix.diagonal (diagFun F p) := by
  funext i j
  rw [inverseMetric, Matrix.diagonal_apply, Matrix.diagonal_apply]
  by_cases h : i = j
  · rw [if_pos h, if_pos h]; simp only [diagFun, coordinates_snd]
  · rw [if_neg h, if_neg h]

private lemma contDiff_diagFun (j : Fin (KPCuspLogShape.dimension F * 3)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : Space (KPCuspLogShape.dimension F * 3) => diagFun F p j) := by
  by_cases h : (finProdFinEquiv.symm j).2 = 2
  · simp only [diagFun, h, if_true]; fun_prop
  · simp only [diagFun, h, if_false]; fun_prop

 lemma contDiff_inverseMetric_entry (i j : Fin (KPCuspLogShape.dimension F * 3)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : Space (KPCuspLogShape.dimension F * 3) => inverseMetric F p i j) := by
  by_cases h : i = j
  · have he : (fun p => inverseMetric F p i j) = (fun p => diagFun F p i) := by
      funext p; rw [inverseMetric_eq_diagonal, ← h, Matrix.diagonal_apply_eq]
    rw [he]; exact contDiff_diagFun F i
  · have he : (fun p => inverseMetric F p i j) = (fun _ => (0 : ℝ)) := by
      funext p; rw [inverseMetric_eq_diagonal, Matrix.diagonal_apply_ne _ h]
    rw [he]; exact contDiff_const

 def entryLo (A : LocalBall (KPCuspLogShape.dimension F * 3))
    (j : Fin (KPCuspLogShape.dimension F * 3)) : ℝ :=
  let ik := finProdFinEquiv.symm j
  if ik.2 = 2 then 1
  else Real.exp (2 * (A.center (finProdFinEquiv (ik.1, 2)) - A.radius))

 def entryHi (A : LocalBall (KPCuspLogShape.dimension F * 3))
    (j : Fin (KPCuspLogShape.dimension F * 3)) : ℝ :=
  let ik := finProdFinEquiv.symm j
  if ik.2 = 2 then 1
  else Real.exp (2 * (A.center (finProdFinEquiv (ik.1, 2)) + A.radius))

 lemma entryLo_pos (A : LocalBall (KPCuspLogShape.dimension F * 3))
    (j : Fin (KPCuspLogShape.dimension F * 3)) : 0 < entryLo F A j := by
  by_cases h : (finProdFinEquiv.symm j).2 = 2
  · simp only [entryLo, h, if_true]; norm_num
  · simp only [entryLo, h, if_false]; exact Real.exp_pos _

 lemma entry_bounds (A : LocalBall (KPCuspLogShape.dimension F * 3))
    (j : Fin (KPCuspLogShape.dimension F * 3))
    {p : Space (KPCuspLogShape.dimension F * 3)} (hp : p ∈ KPContLocalCubeEmbedding.closedCarrier A) :
    entryLo F A j ≤ diagFun F p j ∧ diagFun F p j ≤ entryHi F A j := by
  have hd : dist p A.center ≤ A.radius := Metric.mem_closedBall.mp hp
  by_cases h : (finProdFinEquiv.symm j).2 = 2
  · simp only [entryLo, entryHi, diagFun, h, if_true]; exact ⟨le_rfl, le_rfl⟩
  · simp only [entryLo, entryHi, diagFun, h, if_false]
    have hk : |p (finProdFinEquiv ((finProdFinEquiv.symm j).1, 2)) -
        A.center (finProdFinEquiv ((finProdFinEquiv.symm j).1, 2))| ≤ A.radius := by
      have h1 := PiLp.norm_apply_le (p - A.center)
        (finProdFinEquiv ((finProdFinEquiv.symm j).1, 2))
      rw [PiLp.sub_apply] at h1
      rw [dist_eq_norm] at hd
      simpa using h1.trans hd
    have hlo : A.center (finProdFinEquiv ((finProdFinEquiv.symm j).1, 2)) - A.radius ≤
        p (finProdFinEquiv ((finProdFinEquiv.symm j).1, 2)) := by
      have := (abs_le.mp hk).1; linarith
    have hhi : p (finProdFinEquiv ((finProdFinEquiv.symm j).1, 2)) ≤
        A.center (finProdFinEquiv ((finProdFinEquiv.symm j).1, 2)) + A.radius := by
      have := (abs_le.mp hk).2; linarith
    exact ⟨Real.exp_le_exp.mpr (by linarith), Real.exp_le_exp.mpr (by linarith)⟩

 lemma entryHi_pos (A : LocalBall (KPCuspLogShape.dimension F * 3))
    (j : Fin (KPCuspLogShape.dimension F * 3)) : 0 < entryHi F A j := by
  by_cases h : (finProdFinEquiv.symm j).2 = 2
  · simp only [entryHi, h, if_true]; norm_num
  · simp only [entryHi, h, if_false]; exact Real.exp_pos _

 lemma diag_quad (d : Fin (KPCuspLogShape.dimension F * 3) → ℝ)
    (v : Space (KPCuspLogShape.dimension F * 3)) :
    ∑ i, ∑ j, Matrix.diagonal d i j * v i * v j = ∑ i, d i * (v i) ^ 2 := by
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_eq_single i]
  · rw [Matrix.diagonal_apply_eq]; ring
  · intro j _ hj; rw [Matrix.diagonal_apply_ne' _ hj]; ring
  · intro hi; exact absurd (Finset.mem_univ i) hi

def chartCoefficients (A : LocalBall (KPCuspLogShape.dimension F * 3)) :
    ChartCoefficients F A := by
  classical
  let hbnd := density_bounds F A
  let a : ℝ := hbnd.choose
  let b : ℝ := hbnd.choose_spec.choose
  have ha : 0 < a := hbnd.choose_spec.choose_spec.1
  have hb : ∀ p ∈ KPContLocalCubeEmbedding.closedCarrier A, a ≤ density F p ∧ density F p ≤ b :=
    hbnd.choose_spec.choose_spec.2
  have hbc : 0 < b := by
    have hmem : A.center ∈ KPContLocalCubeEmbedding.closedCarrier A := Metric.mem_closedBall_self A.radius_pos.le
    exact (lt_of_lt_of_le ha (hb A.center hmem).1).trans_le (hb A.center hmem).2
  haveI : Nonempty (Fin (KPCuspLogShape.dimension F * 3)) :=
    ⟨⟨0, A.dimension_pos⟩⟩
  let κ : ℝ := Finset.univ.inf' Finset.univ_nonempty (entryLo F A)
  let Λ : ℝ := Finset.univ.sup' Finset.univ_nonempty (entryHi F A)
  have hκpos : 0 < κ :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr (fun j _ => entryLo_pos F A j)
  have hΛpos : 0 < Λ := by
    obtain ⟨j, -⟩ := Finset.univ_nonempty (α := Fin (KPCuspLogShape.dimension F * 3))
    exact (entryHi_pos F A j).trans_le (Finset.le_sup' (entryHi F A) (Finset.mem_univ j))
  refine
    { lowerDensity := a
      upperDensity := b
      lowerEllipticity := κ
      upperEllipticity := Λ
      lowerDensity_pos := ha
      upperDensity_pos := hbc
      lowerEllipticity_pos := hκpos
      upperEllipticity_pos := hΛpos
      data :=
        { density := density F
          matrix := inverseMetric F
          density_smooth := (density_smooth F).contDiffOn
          matrix_smooth := fun i j => (contDiff_inverseMetric_entry F i j).contDiffOn
          density_bounds := fun x hx => hb x (Metric.ball_subset_closedBall hx)
          symmetric := fun x _ i j => by
            rw [inverseMetric_eq_diagonal]
            by_cases hij : i = j
            · rw [hij]
            · rw [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ (Ne.symm hij)]
          ellipticity := fun x hx ξ => by
            calc κ * ‖ξ‖ ^ 2 = κ * ∑ i, (ξ i) ^ 2 := by
                  rw [EuclideanSpace.real_norm_sq_eq]
              _ = ∑ i, κ * (ξ i) ^ 2 := by rw [Finset.mul_sum]
              _ ≤ ∑ i, diagFun F x i * (ξ i) ^ 2 :=
                  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
                    ((Finset.inf'_le (entryLo F A) (Finset.mem_univ i)).trans
                      (entry_bounds F A i (Metric.ball_subset_closedBall hx)).1) (sq_nonneg _)
              _ = ∑ i, ∑ j, inverseMetric F x i j * ξ i * ξ j := by
                  rw [inverseMetric_eq_diagonal, diag_quad]
          upper_bound := fun x hx ξ => by
            calc ∑ i, ∑ j, inverseMetric F x i j * ξ i * ξ j
                = ∑ i, diagFun F x i * (ξ i) ^ 2 := by
                  rw [inverseMetric_eq_diagonal, diag_quad]
              _ ≤ ∑ i, Λ * (ξ i) ^ 2 :=
                  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
                    ((entry_bounds F A i (Metric.ball_subset_closedBall hx)).2.trans
                      (Finset.le_sup' (entryHi F A) (Finset.mem_univ i))) (sq_nonneg _)
              _ = Λ * ∑ i, (ξ i) ^ 2 := by rw [Finset.mul_sum]
              _ = Λ * ‖ξ‖ ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq] }
      density_exact := rfl
      matrix_exact := rfl
      smooth_near_closed :=
        ⟨Set.univ, isOpen_univ, fun _ _ => trivial,
          (density_smooth F).contDiffOn,
          fun i j => (contDiff_inverseMetric_entry F i j).contDiffOn⟩
      closed_density_bounds := fun p hp => hb p hp
      closed_ellipticity_bounds := fun p hp v => by
        calc κ * ‖v‖ ^ 2 = κ * ∑ i, (v i) ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq]
          _ = ∑ i, κ * (v i) ^ 2 := by rw [Finset.mul_sum]
          _ ≤ ∑ i, diagFun F p i * (v i) ^ 2 :=
              Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
                ((Finset.inf'_le (entryLo F A) (Finset.mem_univ i)).trans
                  (entry_bounds F A i hp).1) (sq_nonneg _)
          _ = ∑ i, ∑ j, inverseMetric F p i j * v i * v j := by
              rw [inverseMetric_eq_diagonal, diag_quad]
      closed_upper_bound := fun p hp v => by
        calc ∑ i, ∑ j, inverseMetric F p i j * v i * v j
            = ∑ i, diagFun F p i * (v i) ^ 2 := by
              rw [inverseMetric_eq_diagonal, diag_quad]
          _ ≤ ∑ i, Λ * (v i) ^ 2 :=
              Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
                ((entry_bounds F A i hp).2.trans
                  (Finset.le_sup' (entryHi F A) (Finset.mem_univ i))) (sq_nonneg _)
          _ = Λ * ∑ i, (v i) ^ 2 := by rw [Finset.mul_sum]
          _ = Λ * ‖v‖ ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq] }

private theorem matrix_pin (A : LocalBall (KPCuspLogShape.dimension F * 3)) :
    (chartCoefficients F A).data.matrix =
      (fun p => Matrix.diagonal (fun j =>
        let ik := finProdFinEquiv.symm j
        if ik.2 = 2 then 1 else Real.exp (2 * (coordinates F p ik.1).2))) := by
  funext p
  rw [show (chartCoefficients F A).data.matrix = inverseMetric F from
    (chartCoefficients F A).matrix_exact, inverseMetric_eq_diagonal F p]
  apply congrArg Matrix.diagonal
  funext j
  simp only [diagFun, coordinates_snd]

private theorem restriction_section
    (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F)
    (O : OrbifoldChart F ζ hζ U R P H i x) (m : PhaseSheets F ζ hζ U)
    (A : LocalBall (KPCuspLogShape.dimension F * 3))
    (hA : KPContLocalCubeEmbedding.closedCarrier A ⊆ chartDomain F ζ hζ U R P H i x O)
    (u : KPContSectorClosedLpSubspace.H F ζ hζ R U)
    (s : BorelL2Sections F ζ hζ U R P H)
    (hs : sectorLineIsometry F ζ hζ U R P H u = mk F ζ hζ U R P H s) :
    ∀ᵐ p ∂volume.restrict A.carrier,
      restriction F ζ hζ U R P H i x O m A hA u p =
        (liftFrame F ζ hζ U (coordinates F p)
          (phaseCoefficient F ζ hζ U R P H s.val i m (coordinates F p)) : ℂ) := by
  let f := (borelS F ζ hζ U R P H).symm s
  have hf : scalarEmbedding F ζ hζ U R P H f = u := by
    apply (sectorLineIsometry F ζ hζ U R P H).injective
    change sectorLineIsometry F ζ hζ U R P H
      (toSector F ζ hζ U R P H (borelS F ζ hζ U R P H f)) = _
    rw [sectorLineIsometry_toSector, show borelS F ζ hζ U R P H f = s from
      (borelS F ζ hζ U R P H).apply_symm_apply s, hs]
  have ha := restriction_representative F ζ hζ U R P H i x O m A hA u f hf
  have hS : KPContSectorScalarLineAlgebra.S F ζ hζ U R P H f.val = s.val :=
    congrArg Subtype.val ((borelS F ζ hζ U R P H).apply_symm_apply s)
  change _ =ᵐ[_] (fun p => (liftFrame F ζ hζ U (coordinates F p)
    (phaseCoefficient F ζ hζ U R P H (KPContSectorScalarLineAlgebra.S F ζ hζ U R P H f.val)
      i m (coordinates F p)) : ℂ)) at ha
  filter_upwards [ha] with p hp
  rw [hS] at hp
  exact hp

private theorem value_stabilizer
    (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F)
    (O : OrbifoldChart F ζ hζ U R P H i x) (m : PhaseSheets F ζ hζ U)
    (A : LocalBall (KPCuspLogShape.dimension F * 3))
    (hA : KPContLocalCubeEmbedding.closedCarrier A ⊆ chartDomain F ζ hζ U R P H i x O)
    (u : KPContSectorClosedLpSubspace.H F ζ hζ R U) (ξ : IntegerSobolev A 1)
    (hξ : KPContLocalEnergy.value ξ = restriction F ζ hζ U R P H i x O m A hA u)
    (σ : MulAction.stabilizer (Component F ζ hζ U R P H i) x) :
    ∀ᵐ p ∂volume.restrict
      (A.carrier ∩ overlapCoordinate F ζ hζ U R P H i σ.val ⁻¹' A.carrier),
      KPContLocalEnergy.value ξ (overlapCoordinate F ζ hζ U R P H i σ.val p) =
        (KPCuspGenuineMonodromy.chi F ζ hζ (((H.atlas U).line i).rho σ.val) : ℂ) *
          KPContLocalEnergy.value ξ p := by
  rw [hξ]
  exact (restrictionFamily F ζ hζ U R P H).stabilizer i x O m A hA σ u

private theorem ballLp_locallyIntegrable {n : ℕ} (B : LocalBall n) (u : BallL2 B) :
    LocallyIntegrableOn u B.carrier (volume.restrict B.carrier) := by
  apply (locallyIntegrableOn_iff (μ := volume.restrict B.carrier)
    (f := (fun x => u x)) (s := B.carrier) B.toOpens.isOpen.isLocallyClosed).2
  intro K hK hKc
  haveI : IsFiniteMeasure (volume.restrict K) :=
    isFiniteMeasure_restrict.2 hKc.measure_ne_top
  change Integrable _ ((volume.restrict B.carrier).restrict K)
  rw [Measure.restrict_restrict hKc.measurableSet, Set.inter_eq_left.mpr hK]
  exact ((Lp.memLp u).mono_measure (Measure.restrict_mono hK le_rfl)).integrable (by norm_num)

private theorem weakDerivative_unique {n k : ℕ} (B : LocalBall n) (α : MultiIndex n k)
    (u₁ u₂ d₁ d₂ : BallL2 B)
    (hu : u₁ =ᵐ[volume.restrict B.carrier] u₂)
    (h₁ : IsWeakDerivative B α u₁ d₁) (h₂ : IsWeakDerivative B α u₂ d₂) : d₁ = d₂ := by
  have hi₁ := ballLp_locallyIntegrable B d₁
  have hi₂ := ballLp_locallyIntegrable B d₂
  have hz : ∀ᵐ x ∂volume.restrict B.carrier, x ∈ B.carrier → d₁ x - d₂ x = 0 := by
    apply Metric.isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hi₁.sub hi₂)
    intro φ hφ hφc hφs
    have hcast : ContDiff ℝ ∞ (fun x => (φ x : ℂ)) := Complex.ofRealCLM.contDiff.comp hφ
    have hsupp : tsupport (fun x => (φ x : ℂ)) = tsupport φ := by
      unfold tsupport
      congr 1
      ext x
      simp
    let ψ : TestFunction B.toOpens ℂ ⊤ :=
      ⟨fun x => (φ x : ℂ), hcast, by change IsCompact _; rw [hsupp]; exact hφc,
        hsupp ▸ hφs⟩
    let ψR : TestFunction B.toOpens ℝ ⊤ := ⟨φ, hφ, hφc, hφs⟩
    have heq : (∫ x in B.carrier, d₁ x * ψ x) = ∫ x in B.carrier, d₂ x * ψ x := by
      apply mul_left_cancel₀ (pow_ne_zero α.degree (by norm_num : (-1 : ℂ) ≠ 0))
      rw [← h₁ ψ, ← h₂ ψ]
      apply integral_congr_ae
      filter_upwards [hu] with x hx
      rw [hx]
    have heq' : (∫ x in B.carrier, φ x • d₁ x) = ∫ x in B.carrier, φ x • d₂ x := by
      simpa only [show (fun x => ψ x) = (fun x => (φ x : ℂ)) from rfl,
        Complex.real_smul, mul_comm] using heq
    change (∫ x in B.carrier, ψR x • (d₁ x - d₂ x)) = 0
    simp only [smul_sub]
    rw [integral_sub (ψR.integrable_smul hi₁) (ψR.integrable_smul hi₂)]
    change (∫ x in B.carrier, φ x • d₁ x) - (∫ x in B.carrier, φ x • d₂ x) = 0
    rw [heq', sub_self]
  apply Lp.ext
  filter_upwards [hz, ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx hxB
  exact sub_eq_zero.mp (hx hxB)

private theorem derivatives_smaller_ball {n k : ℕ} (A B : LocalBall n)
    (hBA : B.carrier ⊆ A.carrier) (ξA : IntegerSobolev A k) (ξB : IntegerSobolev B k)
    (hvalue : ∀ᵐ p ∂volume.restrict B.carrier,
      KPContLocalEnergy.value ξB p = KPContLocalEnergy.value ξA p) :
    ∀ α : MultiIndex n k, ∀ᵐ p ∂volume.restrict B.carrier,
      ξB.derivatives α p = ξA.derivatives α p := by
  obtain ⟨ξR, hR, _⟩ := KPContLocalEnergy.SobolevEnergyEstimates.restrict_integerSobolev B A hBA ξA
  have hzero : ξB.derivatives (KPContLocalEnergy.zeroIndex n k) =ᵐ[volume.restrict B.carrier]
      ξR.derivatives (KPContLocalEnergy.zeroIndex n k) :=
    by
      filter_upwards [hvalue, hR (KPContLocalEnergy.zeroIndex n k)] with p hp hRp
      exact hp.trans hRp.symm
  intro α
  have heq := weakDerivative_unique B α _ _ _ _ hzero
    (ξB.weak_derivatives α) (ξR.weak_derivatives α)
  rw [heq]
  exact hR α

private theorem actual_derivatives_smaller_ball
    (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F)
    (O : OrbifoldChart F ζ hζ U R P H i x) (m : PhaseSheets F ζ hζ U)
    (A B : LocalBall (KPCuspLogShape.dimension F * 3))
    (hA : KPContLocalCubeEmbedding.closedCarrier A ⊆ chartDomain F ζ hζ U R P H i x O)
    (hB : KPContLocalCubeEmbedding.closedCarrier B ⊆ chartDomain F ζ hζ U R P H i x O)
    (u : KPContSectorClosedLpSubspace.H F ζ hζ R U) (ξA : IntegerSobolev A 1)
    (ξB : IntegerSobolev B 1)
    (hξA : KPContLocalEnergy.value ξA = restriction F ζ hζ U R P H i x O m A hA u)
    (hξB : KPContLocalEnergy.value ξB = restriction F ζ hζ U R P H i x O m B hB u)
    (hBA : B.carrier ⊆ A.carrier) :
    ∀ α : MultiIndex (KPCuspLogShape.dimension F * 3) 1,
      ∀ᵐ p ∂volume.restrict B.carrier, ξB.derivatives α p = ξA.derivatives α p := by
  apply derivatives_smaller_ball A B hBA ξA ξB
  rw [hξA, hξB]
  exact restriction_smaller_ball F ζ hζ U R P H i x O m B A hB hA hBA u

variable (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ))
variable (hμG : μG.IsHaarMeasure) (hR : R.adelicHaar = μG)
variable (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H)

local notation "Δ" => KPContActualSectorFriedrichsSynthesis.Δ_U
  F ζ hζ U R P H μG hμG hR realization

structure SolutionFamily where
  coefficients : ∀ A : LocalBall (KPCuspLogShape.dimension F * 3), ChartCoefficients F A

  differential_on_tests : ∀ (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F)
    (O : OrbifoldChart F ζ hζ U R P H i x) (m : PhaseSheets F ζ hζ U)
    (A : LocalBall (KPCuspLogShape.dimension F * 3))
    (hA : KPContLocalCubeEmbedding.closedCarrier A ⊆ chartDomain F ζ hζ U R P H i x O)
    (f : KPContActualSectorSmoothTestModules.S_U F ζ hζ U R P H),
    ∀ᵐ p ∂volume.restrict A.carrier,
      restriction F ζ hζ U R P H i x O m A hA
        (KPContActualSectorTestEmbeddings.iota
          (KPContActualSectorTestDifferentialDescent.δ_U
            (KPContActualSectorTestDifferentialDescent.D_U f))) p =
      KPContLocalEnergy.divergenceOperator (coefficients A).data
        (fun q => (liftFrame F ζ hζ U (coordinates F q)
          (phaseCoefficient F ζ hζ U R P H
            (KPContActualSectorSmoothTestModules.scalarSections f) i m
              (coordinates F q)) : ℂ)) p
  xi : ∀ (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F)
    (O : OrbifoldChart F ζ hζ U R P H i x) (m : PhaseSheets F ζ hζ U)
    (A : LocalBall (KPCuspLogShape.dimension F * 3))
    (hA : KPContLocalCubeEmbedding.closedCarrier A ⊆ chartDomain F ζ hζ U R P H i x O)
    (u : (Δ).domain) (z : ℂ), IntegerSobolev A 1
  rhs : ∀ (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F)
    (O : OrbifoldChart F ζ hζ U R P H i x) (m : PhaseSheets F ζ hζ U)
    (A : LocalBall (KPCuspLogShape.dimension F * 3))
    (hA : KPContLocalCubeEmbedding.closedCarrier A ⊆ chartDomain F ζ hζ U R P H i x O)
    (u : (Δ).domain) (z : ℂ), BallL2 A
  value_restriction : ∀ i x O m A hA u z,
    KPContLocalEnergy.value (xi i x O m A hA u z) =
      restriction F ζ hζ U R P H i x O m A hA u.val
  rhs_restriction : ∀ i x O m A hA u z,
    rhs i x O m A hA u z =
      restriction F ζ hζ U R P H i x O m A hA ((Δ) u - z • u.val)
  weak_equation : ∀ i x O m A hA u z,
    KPContLocalEnergy.WeakEquation (coefficients A).data z
      (xi i x O m A hA u z) (rhs i x O m A hA u z)

  stabilizer : ∀ i x O m A hA u z
    (σ : MulAction.stabilizer (Component F ζ hζ U R P H i) x),
    ∀ᵐ p ∂volume.restrict
      (A.carrier ∩ overlapCoordinate F ζ hζ U R P H i σ.val ⁻¹' A.carrier),
      KPContLocalEnergy.value (xi i x O m A hA u z)
          (overlapCoordinate F ζ hζ U R P H i σ.val p) =
        (KPCuspGenuineMonodromy.chi F ζ hζ (((H.atlas U).line i).rho σ.val) : ℂ) *
          KPContLocalEnergy.value (xi i x O m A hA u z) p
  smaller_ball : ∀ i x O m A B hA hB u z, B.carrier ⊆ A.carrier →
    ∀ α : MultiIndex (KPCuspLogShape.dimension F * 3) 1,
    ∀ᵐ p ∂volume.restrict B.carrier,
      (xi i x O m B hB u z).derivatives α p =
        (xi i x O m A hA u z).derivatives α p
  smaller_ball_rhs : ∀ i x O m A B hA hB u z, B.carrier ⊆ A.carrier →
    ∀ᵐ p ∂volume.restrict B.carrier,
      rhs i x O m B hB u z p = rhs i x O m A hA u z p

  source_representative : ∀ i x O m A hA u z
    (f : BorelL2Scalars F ζ hζ U R),
    scalarEmbedding F ζ hζ U R P H f = ((Δ) u - z • u.val) →
    ∀ᵐ p ∂volume.restrict A.carrier,
      rhs i x O m A hA u z p = frameCoefficient F ζ hζ U R P H f.val i m p

  smooth_local_source : ∀ i x O m A hA u z
    (s : BorelL2Sections F ζ hζ U R P H)
    (localH : Space (KPCuspLogShape.dimension F * 3) → ℂ),
    sectorLineIsometry F ζ hζ U R P H ((Δ) u - z • u.val) = mk F ζ hζ U R P H s →
    ContDiffOn ℝ (⊤ : ℕ∞) localH (chartDomain F ζ hζ U R P H i x O) →
    (∀ᵐ p ∂volume.restrict A.carrier, localH p =
      (liftFrame F ζ hζ U (coordinates F p)
        (phaseCoefficient F ζ hζ U R P H s.val i m (coordinates F p)) : ℂ)) →
    ∀ᵐ p ∂volume.restrict A.carrier, rhs i x O m A hA u z p = localH p

end DedekindZetaZeroFree.KPContActualFriedrichsWeakChart

namespace DedekindZetaZeroFree

open KPContLocalNorm KPContActualChartRestrictionDensity
open KPContSectorCoveredQuotientVocabulary KPContSectorPhaseComponentCharts
open KPContSectorSmoothFramesSupport KPContSectorLineL2Isometry

theorem kp_cont_actual_friedrichs_weak_chart
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ))
    (hμG : μG.IsHaarMeasure) (hR : R.adelicHaar = μG)
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H) :
    Nonempty (KPContActualFriedrichsWeakChart.SolutionFamily
      F ζ hζ U R P H μG hμG hR realization) := by
  classical
  let Δ := KPContActualSectorFriedrichsSynthesis.Δ_U F ζ hζ U R P H μG hμG hR realization
  let coeffs : ∀ A : KPContLocalNorm.LocalBall (KPCuspLogShape.dimension F * 3),
      KPContActualFriedrichsWeakChart.ChartCoefficients F A :=
    fun A => KPContActualFriedrichsWeakChart.chartCoefficients F A
  have hpin : ∀ A : KPContLocalNorm.LocalBall (KPCuspLogShape.dimension F * 3),
      (coeffs A).data.matrix =
        (fun p => Matrix.diagonal (fun j =>
          let ik := finProdFinEquiv.symm j
          if ik.2 = 2 then 1 else
            Real.exp (2 * (KPContActualChartRestrictionDensity.coordinates F p ik.1).2))) := by
    intro A
    exact KPContActualFriedrichsWeakChart.matrix_pin F A
  let xi : ∀ (i : Fin (H.atlas U).componentCount)
      (x : KPContSectorCoveredQuotientVocabulary.SymmetricSpace F)
      (O : KPContSectorPhaseComponentCharts.OrbifoldChart F ζ hζ U R P H i x)
      (m : KPContSectorPhaseComponentCharts.PhaseSheets F ζ hζ U)
      (A : KPContLocalNorm.LocalBall (KPCuspLogShape.dimension F * 3))
      (hA : KPContLocalCubeEmbedding.closedCarrier A ⊆
        KPContActualChartRestrictionDensity.chartDomain F ζ hζ U R P H i x O)
      (u : (Δ).domain) (z : ℂ), KPContLocalNorm.IntegerSobolev A 1 :=
    fun i x O m A hA u z =>
      (KPContFriedrichsChartVariational.exists_xi F ζ hζ U R P H μG hμG hR realization
        i x O m A hA (coeffs A).data (coeffs A).density_exact (hpin A) u z).choose
  let rhs : ∀ (i : Fin (H.atlas U).componentCount)
      (x : KPContSectorCoveredQuotientVocabulary.SymmetricSpace F)
      (O : KPContSectorPhaseComponentCharts.OrbifoldChart F ζ hζ U R P H i x)
      (m : KPContSectorPhaseComponentCharts.PhaseSheets F ζ hζ U)
      (A : KPContLocalNorm.LocalBall (KPCuspLogShape.dimension F * 3))
      (hA : KPContLocalCubeEmbedding.closedCarrier A ⊆
        KPContActualChartRestrictionDensity.chartDomain F ζ hζ U R P H i x O)
      (u : (Δ).domain) (z : ℂ), KPContLocalNorm.BallL2 A :=
    fun i x O m A hA u z =>
      KPContActualChartRestrictionDensity.restriction F ζ hζ U R P H i x O m A hA
        ((Δ) u - z • u.val)
  refine ⟨coeffs, ?_, xi, rhs, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i x O m A hA f
    exact KPContFriedrichsChartTestDifferential.differential_on_tests F ζ hζ U R P H
      μG hμG hR realization i x O m A hA (coeffs A).data (coeffs A).density_exact
      (hpin A) f
  · intro i x O m A hA u z
    exact (KPContFriedrichsChartVariational.exists_xi F ζ hζ U R P H μG hμG hR realization
      i x O m A hA (coeffs A).data (coeffs A).density_exact (hpin A) u z).choose_spec.1
  · intro i x O m A hA u z
    rfl
  · intro i x O m A hA u z
    exact (KPContFriedrichsChartVariational.exists_xi F ζ hζ U R P H μG hμG hR realization
      i x O m A hA (coeffs A).data (coeffs A).density_exact (hpin A) u z).choose_spec.2
  · intro i x O m A hA u z σ
    exact KPContActualFriedrichsWeakChart.value_stabilizer F ζ hζ U R P H i x O m A hA u.val
      (xi i x O m A hA u z)
      ((KPContFriedrichsChartVariational.exists_xi F ζ hζ U R P H μG hμG hR realization
        i x O m A hA (coeffs A).data (coeffs A).density_exact (hpin A) u z).choose_spec.1)
      σ
  · intro i x O m A B hA hB u z hBA α
    exact KPContActualFriedrichsWeakChart.actual_derivatives_smaller_ball F ζ hζ U R P H
      i x O m A B hA hB u.val (xi i x O m A hA u z) (xi i x O m B hB u z)
      ((KPContFriedrichsChartVariational.exists_xi F ζ hζ U R P H μG hμG hR realization
        i x O m A hA (coeffs A).data (coeffs A).density_exact (hpin A) u z).choose_spec.1)
      ((KPContFriedrichsChartVariational.exists_xi F ζ hζ U R P H μG hμG hR realization
        i x O m B hB (coeffs B).data (coeffs B).density_exact (hpin B) u z).choose_spec.1)
      hBA α
  · intro i x O m A B hA hB u z hBA
    exact KPContActualChartRestrictionDensity.restriction_smaller_ball F ζ hζ U R P H i x O m B A hB hA hBA ((Δ) u - z • u.val)
  · intro i x O m A hA u z f hf
    exact KPContActualChartRestrictionDensity.restriction_representative F ζ hζ U R P H i x O m A hA ((Δ) u - z • u.val) f hf
  · intro i x O m A hA u z s localH hs hcont hloc
    filter_upwards [KPContActualFriedrichsWeakChart.restriction_section F ζ hζ U R P H i x O m A hA
      ((Δ) u - z • u.val) s hs, hloc] with p h1 h2
    rw [h1, h2]

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.Spherical.LocalSmoothSolutionFamilies
section











noncomputable section
open scoped Classical NumberField
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContActualLocalSolutionFamily

open KPContLocalNorm KPContActualChartRestrictionDensity
open KPContSectorCoveredQuotientVocabulary KPContSectorPhaseComponentCharts
open KPContSectorScalarLineAlgebra KPContSectorSmoothFramesSupport

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)

def localFrameCoefficient {i : Fin (H.atlas U).componentCount} {x : SymmetricSpace F}
    {chart : OrbifoldChart F ζ hζ U R P H i x}
    (w : KPContActualSphericalRightFieldIdentification.LocalSection
      F ζ hζ U R P H i x chart)
    (m : PhaseSheets F ζ hζ U) (p : Space (KPCuspLogShape.dimension F * 3)) : ℂ :=
  (liftFrame F ζ hζ U (coordinates F p)
    (Quotient.lift (fun ε => phaseTransport F ζ hζ U ε (w.coefficient (coordinates F p)))
      (by
        intro a b hab
        have hmem : KPCuspGenuineMonodromy.central F ζ hζ (b⁻¹ * a) ∈ U.toOpenSubgroup := by
          have h1 := QuotientGroup.leftRel_apply.mp hab
          have hmem' : KPCuspGenuineMonodromy.central F ζ hζ (a⁻¹ * b) ∈ U.toOpenSubgroup := by
            simpa [KPContSectorPhaseComponentCharts.centralLevel] using h1
          have heq : KPCuspGenuineMonodromy.central F ζ hζ (b⁻¹ * a) =
              (KPCuspGenuineMonodromy.central F ζ hζ (a⁻¹ * b))⁻¹ := by
            simp only [map_inv, map_mul]
            group
          rw [heq]
          exact U.toOpenSubgroup.inv_mem hmem'
        exact phaseTransport_level_ambiguity F ζ hζ U a b hmem
          (w.coefficient (coordinates F p))) m) : ℂ)

set_option maxHeartbeats 1000000 in

structure Promotion (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F)
    (chart : OrbifoldChart F ζ hζ U R P H i x) (m : PhaseSheets F ζ hζ U)
    (A : LocalBall (KPCuspLogShape.dimension F * 3))
    (hA : KPContLocalCubeEmbedding.closedCarrier A ⊆ chartDomain F ζ hζ U R P H i x chart)
    (Ω : Set ℂ) (u : ℂ → KPContSectorClosedLpSubspace.H F ζ hζ R U) where
  representative : ℂ → Space (KPCuspLogShape.dimension F * 3) → ℂ
  smooth : ∀ s ∈ Ω, ContDiffOn ℝ (⊤ : ℕ∞) (representative s) A.carrier
  represents : ∀ s ∈ Ω, representative s =ᵐ[volume.restrict A.carrier]
    (fun p => restriction F ζ hζ U R P H i x chart m A hA (u s) p)
  unique : ∀ s ∈ Ω, ∀ f : Space (KPCuspLogShape.dimension F * 3) → ℂ,
    ContDiffOn ℝ (⊤ : ℕ∞) f A.carrier →
    (f =ᵐ[volume.restrict A.carrier]
      (fun p => restriction F ζ hζ U R P H i x chart m A hA (u s) p)) →
    Set.EqOn f (representative s) A.carrier

  stabilizer : ∀ s ∈ Ω,
    ∀ σ : MulAction.stabilizer (Component F ζ hζ U R P H i) x,
    ∀ p ∈ A.carrier ∩ overlapCoordinate F ζ hζ U R P H i σ.val ⁻¹' A.carrier,
      representative s (overlapCoordinate F ζ hζ U R P H i σ.val p) =
        (KPCuspGenuineMonodromy.chi F ζ hζ (((H.atlas U).line i).rho σ.val) : ℂ) *
          representative s p
  holomorphic : KPCutoffSource.ChartSmoothHolomorphicOn A representative Ω

  disks : ∀ (c : ℂ) (r : ℝ), 0 < r → Metric.closedBall c r ⊆ Ω →
    ∃ b : ℕ → Space (KPCuspLogShape.dimension F * 3) → ℂ,
      (∀ j, b j =ᵐ[volume.restrict A.carrier]
        (fun p => restriction F ζ hζ U R P H i x chart m A hA
          ((cauchyPowerSeries u c r j) (fun _ => 1)) p)) ∧
      SmoothPowerSeriesOn A c r b representative ∧
      (∀ j (f : Space (KPCuspLogShape.dimension F * 3) → ℂ),
        ContDiffOn ℝ (⊤ : ℕ∞) f A.carrier →
        (f =ᵐ[volume.restrict A.carrier]
          (fun p => restriction F ζ hζ U R P H i x chart m A hA
            ((cauchyPowerSeries u c r j) (fun _ => 1)) p)) →
        Set.EqOn f (b j) A.carrier)

theorem representative_family_core
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ))
    (hμG : μG.IsHaarMeasure) (hR : R.adelicHaar = μG)
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H)
    (SF : KPContActualFriedrichsWeakChart.SolutionFamily
      F ζ hζ U R P H μG hμG hR realization)
    (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F)
    (chart : OrbifoldChart F ζ hζ U R P H i x) (m : PhaseSheets F ζ hζ U)
    (A : LocalBall (KPCuspLogShape.dimension F * 3))
    (hA : KPContLocalCubeEmbedding.closedCarrier A ⊆ chartDomain F ζ hζ U R P H i x chart)
    (Ω : Set ℂ) (hΩ : IsOpen Ω) (a : ℂ → ℂ) (ha : DifferentiableOn ℂ a Ω)
    (u : ℂ → KPContSectorClosedLpSubspace.H F ζ hζ R U) (hu : DifferentiableOn ℂ u Ω)
    (forcing : ℂ → KPContActualSphericalRightFieldIdentification.LocalSection
      F ζ hζ U R P H i x chart)
    (hforcing_smooth : KPCutoffSource.ChartSmoothHolomorphicOn A
      (fun s => localFrameCoefficient F ζ hζ U R P H (forcing s) m) Ω)
    (hforcing_sobolev : ∀ B : LocalBall (KPCuspLogShape.dimension F * 3),
      KPContLocalCubeEmbedding.closedCarrier B ⊆ A.carrier →
      KPCutoffSource.ChartSobolevHolomorphicOn B
        (fun s => localFrameCoefficient F ζ hζ U R P H (forcing s) m) Ω)
    (hdom : ∀ s ∈ Ω, u s ∈
      (KPContActualSectorFriedrichsSynthesis.Δ_U F ζ hζ U R P H μG hμG hR realization).domain)
    (hsource : ∀ s (hs : s ∈ Ω),
      localFrameCoefficient F ζ hζ U R P H (forcing s) m =ᵐ[volume.restrict A.carrier]
        (fun p => restriction F ζ hζ U R P H i x chart m A hA
          ((KPContActualSectorFriedrichsSynthesis.Δ_U F ζ hζ U R P H μG hμG hR realization)
            ⟨u s, hdom s hs⟩ - a s • u s) p)) :
    ∃ f : ℂ → Space (KPCuspLogShape.dimension F * 3) → ℂ,
      (∀ s ∈ Ω, ContDiffOn ℝ (⊤ : ℕ∞) (f s) A.carrier ∧
        (f s =ᵐ[volume.restrict A.carrier]
          (fun p => restriction F ζ hζ U R P H i x chart m A hA (u s) p)) ∧
        (∀ g : Space (KPCuspLogShape.dimension F * 3) → ℂ,
          ContDiffOn ℝ (⊤ : ℕ∞) g A.carrier →
          (g =ᵐ[volume.restrict A.carrier]
            (fun p => restriction F ζ hζ U R P H i x chart m A hA (u s) p)) →
          Set.EqOn g (f s) A.carrier)) ∧
      SmoothCompactOpenHolomorphicOn A f Ω ∧
      (∀ s ∈ Ω, ∀ σ : MulAction.stabilizer (Component F ζ hζ U R P H i) x,
        ∀ p ∈ A.carrier ∩ overlapCoordinate F ζ hζ U R P H i σ.val ⁻¹' A.carrier,
          f s (overlapCoordinate F ζ hζ U R P H i σ.val p) =
            (KPCuspGenuineMonodromy.chi F ζ hζ (((H.atlas U).line i).rho σ.val) : ℂ) *
              f s p) := by
  classical
  let RA := restriction F ζ hζ U R P H i x chart m A hA
  let h := fun s => localFrameCoefficient F ζ hζ U R P H (forcing s) m
  let D := SF.coefficients A
  have hweak : ∀ s ∈ Ω, ∃ w : IntegerSobolev A 1,
      KPContLocalEnergy.value w = RA (u s) ∧ ∃ g : BallL2 A,
        (h s =ᵐ[volume.restrict A.carrier] (fun p => g p)) ∧
          KPContLocalEnergy.WeakEquation D.data (a s) w g := by
    intro s hs
    refine ⟨SF.xi i x chart m A hA ⟨u s, hdom s hs⟩ (a s),
      SF.value_restriction i x chart m A hA ⟨u s, hdom s hs⟩ (a s),
      SF.rhs i x chart m A hA ⟨u s, hdom s hs⟩ (a s), ?_,
      SF.weak_equation i x chart m A hA ⟨u s, hdom s hs⟩ (a s)⟩
    simpa only [SF.rhs_restriction] using hsource s hs
  have hex : ∀ s ∈ Ω, ∃ f : Space (KPCuspLogShape.dimension F * 3) → ℂ,
      ContDiffOn ℝ (⊤ : ℕ∞) f A.carrier ∧
        (f =ᵐ[volume.restrict A.carrier] (fun p => RA (u s) p)) := by
    intro s hs
    obtain ⟨w, hw, g, hg, heq⟩ := hweak s hs
    obtain ⟨f, hf, hrep⟩ := CoefficientRestriction.weighted_smooth_representative A D.data
      D.lowerDensity_pos D.lowerEllipticity_pos D.smooth_near_closed
      (a s) w g (h s) (hforcing_smooth.1 s hs) hg heq
    exact ⟨f, hf, by simpa only [hw] using hrep⟩
  let f : ℂ → Space (KPCuspLogShape.dimension F * 3) → ℂ := fun s =>
    if hs : s ∈ Ω then (hex s hs).choose else 0
  have hf : ∀ s ∈ Ω, ContDiffOn ℝ (⊤ : ℕ∞) (f s) A.carrier ∧
      (f s =ᵐ[volume.restrict A.carrier] (fun p => RA (u s) p)) := by
    intro s hs
    simpa only [f, dif_pos hs] using (hex s hs).choose_spec
  have hjets := CoefficientRestriction.weighted_solution_jet_continuity A D.data
    D.lowerDensity_pos D.lowerEllipticity_pos D.smooth_near_closed Ω hΩ a ha.continuousOn
    (fun s => RA (u s)) (RA.continuous.comp_continuousOn hu.continuousOn)
    h hforcing_smooth hforcing_sobolev hweak f hf
  have hhol := KPContLocalHolomorphyUpgrade.CauchyAssembly.holomorphy_of_jet_continuity
    A RA Ω hΩ u hu f hf hjets
  refine ⟨f, ?_, hhol.1, ?_⟩
  · intro s hs
    refine ⟨(hf s hs).1, (hf s hs).2, ?_⟩
    intro g hg hgae
    exact KPContLocalHolomorphyUpgrade.CauchyAssembly.eqOn_of_ae_eq_of_contDiffOn
      hg (hf s hs).1 (hgae.trans (hf s hs).2.symm)
  · intro s hs σ
    let τ := overlapCoordinate F ζ hζ U R P H i σ.val
    have hτ : Continuous τ := by
      letI := KPFiniteAdelicCuspEnds.canonicalAction_continuousConstSMul F
      exact (coordinates F).symm.continuous.comp
        ((continuous_const_smul (σ.val : KPCuspArithmetic.PGL2 F)).comp
          (coordinates F).continuous)
    have hrep : f s =ᵐ[volume.restrict A.carrier]
        (fun p => KPContLocalEnergy.value
          (SF.xi i x chart m A hA ⟨u s, hdom s hs⟩ (a s)) p) := by
      simpa only [SF.value_restriction] using (hf s hs).2
    exact CoefficientRestriction.continuous_covariance_of_ae A τ hτ
      (overlapCoordinate_quasiMeasurePreserving F ζ hζ U R P H i σ.val)
      _ (f s) (hf s hs).1.continuousOn hrep _
      (SF.stabilizer i x chart m A hA ⟨u s, hdom s hs⟩ (a s) σ)

end DedekindZetaZeroFree.KPContActualLocalSolutionFamily

namespace DedekindZetaZeroFree

open KPContLocalNorm KPContActualChartRestrictionDensity
open KPContSectorCoveredQuotientVocabulary KPContSectorPhaseComponentCharts
open KPContActualLocalSolutionFamily

theorem kp_cont_actual_local_solution_family
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ))
    (hμG : μG.IsHaarMeasure) (hR : R.adelicHaar = μG)
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H)
    (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F)
    (chart : OrbifoldChart F ζ hζ U R P H i x) (m : PhaseSheets F ζ hζ U)
    (A : LocalBall (KPCuspLogShape.dimension F * 3))
    (hA : KPContLocalCubeEmbedding.closedCarrier A ⊆ chartDomain F ζ hζ U R P H i x chart)
    (Ω : Set ℂ) (hΩ : IsOpen Ω) (a : ℂ → ℂ) (ha : DifferentiableOn ℂ a Ω)
    (u : ℂ → KPContSectorClosedLpSubspace.H F ζ hζ R U) (hu : DifferentiableOn ℂ u Ω)
    (forcing : ℂ → KPContActualSphericalRightFieldIdentification.LocalSection
      F ζ hζ U R P H i x chart)
    (hforcing_smooth : KPCutoffSource.ChartSmoothHolomorphicOn A
      (fun s => localFrameCoefficient F ζ hζ U R P H (forcing s) m) Ω)
    (hforcing_sobolev : ∀ B : LocalBall (KPCuspLogShape.dimension F * 3),
      KPContLocalCubeEmbedding.closedCarrier B ⊆ A.carrier →
      KPCutoffSource.ChartSobolevHolomorphicOn B
        (fun s => localFrameCoefficient F ζ hζ U R P H (forcing s) m) Ω)
    (hdom : ∀ s ∈ Ω, u s ∈
      (KPContActualSectorFriedrichsSynthesis.Δ_U F ζ hζ U R P H μG hμG hR realization).domain)
    (hsource : ∀ s (hs : s ∈ Ω),
      localFrameCoefficient F ζ hζ U R P H (forcing s) m =ᵐ[volume.restrict A.carrier]
        (fun p => restriction F ζ hζ U R P H i x chart m A hA
          ((KPContActualSectorFriedrichsSynthesis.Δ_U F ζ hζ U R P H μG hμG hR realization)
            ⟨u s, hdom s hs⟩ - a s • u s) p)) :
    Nonempty (Promotion F ζ hζ U R P H i x chart m A hA Ω u) := by
  classical
  obtain ⟨SF⟩ := kp_cont_actual_friedrichs_weak_chart F ζ hζ U R P H μG hμG hR realization
  obtain ⟨f, hf, hSCO, hcov⟩ := representative_family_core F ζ hζ U R P H μG hμG hR
    realization SF i x chart m A hA Ω hΩ a ha u hu forcing hforcing_smooth hforcing_sobolev
    hdom hsource
  refine ⟨⟨f, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact fun s hs => (hf s hs).1
  · exact fun s hs => (hf s hs).2.1
  · exact fun s hs g hg hgae => (hf s hs).2.2 g hg hgae
  · exact hcov
  · exact KPContSmoothPromotion.power_series_jet_holomorphy A Ω hΩ f hSCO
  · intro c r hr hclosed
    have hf' : ∀ s ∈ Ω, ContDiffOn ℝ (⊤ : ℕ∞) (f s) A.carrier ∧
        (f s =ᵐ[volume.restrict A.carrier]
          (fun p => restriction F ζ hζ U R P H i x chart m A hA (u s) p)) :=
      fun s hs => ⟨(hf s hs).1, (hf s hs).2.1⟩
    have hjets := KPContLocalHolomorphyUpgrade.CauchyAssembly.smooth_holomorphic_jet_continuous A Ω f hSCO
    obtain ⟨coeff, hspec, hsmooth⟩ :=
      KPContLocalHolomorphyUpgrade.CauchyAssembly.cauchy_coefficients_of_jet_continuity A
        (restriction F ζ hζ U R P H i x chart m A hA) Ω u hu f hf' hjets c r hr hclosed
    exact ⟨coeff, fun j => (hspec j).1, hsmooth, fun j g hg hgae => (hspec j).2 g hg hgae⟩

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.Spherical.HolomorphicSmoothSectionGluing
section






noncomputable section
open scoped Classical NumberField
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContActualSmoothLineGluing

open KPContLocalNorm KPContActualChartRestrictionDensity
open KPContSectorCoveredQuotientVocabulary KPContSectorPhaseComponentCharts
open KPContSectorScalarLineAlgebra KPContSectorSmoothFramesSupport
open KPContSectorLineL2Isometry KPContSectorFixedPushforwardSupport

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)

structure LocalSection (V : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U)) where
  scalar : GenuineCoveredScalars F ζ hζ U
  outside : ∀ v, q F ζ hζ U v ∉ V → scalar.val v = 0

structure Separation : Prop where
  local_sections : ∀ (V : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U)), IsOpen V →
    ∀ w w' : LocalSection F ζ hζ U V,
      ContinuousOn w.scalar.val (q F ζ hζ U ⁻¹' V) →
      ContinuousOn w'.scalar.val (q F ζ hζ U ⁻¹' V) →
      (w.scalar.val =ᵐ[(coveredMeasure F ζ hζ R U).restrict (q F ζ hζ U ⁻¹' V)]
        w'.scalar.val) →
      Set.EqOn w.scalar.val w'.scalar.val (q F ζ hζ U ⁻¹' V)

  frame_overlaps : ∀ (i : Fin (H.atlas U).componentCount)
    (γ : Component F ζ hζ U R P H i) (ε : rootsOfUnity 3 F)
    (D : Set (Space (KPCuspLogShape.dimension F * 3))), IsOpen D →
    ∀ f g : Space (KPCuspLogShape.dimension F * 3) → ℂ,
      ContinuousOn f D →
      ContinuousOn (fun p => (overlapTransition F ζ hζ U R P H i γ ε : ℂ) *
        g (overlapCoordinate F ζ hζ U R P H i γ p)) D →
      (f =ᵐ[volume.restrict D]
        (fun p => (overlapTransition F ζ hζ U R P H i γ ε : ℂ) *
          g (overlapCoordinate F ζ hζ U R P H i γ p))) →
      Set.EqOn f (fun p => (overlapTransition F ζ hζ U R P H i γ ε : ℂ) *
        g (overlapCoordinate F ζ hζ U R P H i γ p)) D

structure ChartBall where
  component : Fin (H.atlas U).componentCount
  center : SymmetricSpace F
  chart : OrbifoldChart F ζ hζ U R P H component center
  phase : PhaseSheets F ζ hζ U
  ball : LocalBall (KPCuspLogShape.dimension F * 3)
  contained : KPContLocalCubeEmbedding.closedCarrier ball ⊆
    chartDomain F ζ hζ U R P H component center chart

def coefficient (w : Sections F ζ hζ U R P H) (A : ChartBall F ζ hζ U R P H) :
    Space (KPCuspLogShape.dimension F * 3) → ℂ :=
  frameCoefficient F ζ hζ U R P H (scalarRepresentative F ζ hζ U R P H w)
    A.component A.phase

def Represents (w : Sections F ζ hζ U R P H)
    (v : KPContSectorClosedLpSubspace.H F ζ hζ R U) : Prop :=
  ∃ hf : MemLp (scalarRepresentative F ζ hζ U R P H w).val 2
      (coveredMeasure F ζ hζ R U),
    hf.toLp (scalarRepresentative F ζ hζ U R P H w).val =
      (v : KPContSectorClosedLpSubspace.CoveredL2 F ζ hζ R U)

theorem section_ext (w w' : Sections F ζ hζ U R P H)
    (h : ∀ A : ChartBall F ζ hζ U R P H,
      Set.EqOn (coefficient F ζ hζ U R P H w A)
        (coefficient F ζ hζ U R P H w' A) A.ball.carrier) :
    w = w' := by
  funext i
  refine Subtype.ext (funext fun x => ?_)
  obtain ⟨O⟩ := orbifoldChart_exists F ζ hζ U R P H i x
  let p : Space (KPCuspLogShape.dimension F * 3) := (coordinates F).symm x
  have hpx : coordinates F p = x := (coordinates F).apply_symm_apply x
  have hmem : p ∈ chartDomain F ζ hζ U R P H i x O := by
    show coordinates F p ∈ O.neighborhood
    rw [hpx]; exact O.center_mem
  have hOpen : IsOpen (chartDomain F ζ hζ U R P H i x O) :=
    O.isOpen.preimage (coordinates F).continuous
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hOpen.mem_nhds hmem)
  let B : LocalBall (KPCuspLogShape.dimension F * 3) :=
    ⟨Nat.mul_pos (KPCuspLogShape.dimension_pos F H.totallyComplex) (by norm_num),
      p, r, hr⟩
  have hBc : KPContLocalCubeEmbedding.closedCarrier B ⊆
      chartDomain F ζ hζ U R P H i x O := hrU
  have hpB : p ∈ B.carrier := by
    rw [KPContLocalNorm.LocalBall.carrier]; exact Metric.mem_ball_self hr
  let A : ChartBall F ζ hζ U R P H := ⟨i, x, O, phaseClass F ζ hζ U 1, B, hBc⟩
  have hval : ∀ v : Sections F ζ hζ U R P H,
      coefficient F ζ hζ U R P H v A p = (v i).val x := by
    intro v
    show frameCoefficient F ζ hζ U R P H (scalarRepresentative F ζ hζ U R P H v) i
      (phaseClass F ζ hζ U 1) p = _
    rw [frameCoefficient_class, map_one,
      scalarRepresentative_eq_symm, LinearEquiv.apply_symm_apply, hpx]
    simp
  have := h A hpB
  rw [hval w, hval w'] at this
  exact this

theorem overlapCoordinate_continuous (i : Fin (H.atlas U).componentCount)
    (γ : Component F ζ hζ U R P H i) :
    Continuous (overlapCoordinate F ζ hζ U R P H i γ) :=
  (coordinates F).symm.continuous.comp
    ((KPCuspSiegel.continuous_action F γ.val).comp (coordinates F).continuous)

theorem exists_canonicalData (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F) :
    ∃ (O : OrbifoldChart F ζ hζ U R P H i x)
      (B : LocalBall (KPCuspLogShape.dimension F * 3)),
      KPContLocalCubeEmbedding.closedCarrier B ⊆ chartDomain F ζ hζ U R P H i x O ∧
      (coordinates F).symm x ∈ B.carrier := by
  obtain ⟨O⟩ := orbifoldChart_exists F ζ hζ U R P H i x
  let p : Space (KPCuspLogShape.dimension F * 3) := (coordinates F).symm x
  have hpx : coordinates F p = x := (coordinates F).apply_symm_apply x
  have hmem : p ∈ chartDomain F ζ hζ U R P H i x O := by
    show coordinates F p ∈ O.neighborhood
    rw [hpx]; exact O.center_mem
  have hOpen : IsOpen (chartDomain F ζ hζ U R P H i x O) :=
    O.isOpen.preimage (coordinates F).continuous
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hOpen.mem_nhds hmem)
  refine ⟨O, ⟨Nat.mul_pos (KPCuspLogShape.dimension_pos F H.totallyComplex) (by norm_num),
    p, r, hr⟩, hrU, ?_⟩
  rw [KPContLocalNorm.LocalBall.carrier]
  exact Metric.mem_ball_self hr

def canonicalChart (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F) :
    OrbifoldChart F ζ hζ U R P H i x :=
  Classical.choose (exists_canonicalData F ζ hζ U R P H i x)

def canonicalBall (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F) :
    LocalBall (KPCuspLogShape.dimension F * 3) :=
  Classical.choose (Classical.choose_spec (exists_canonicalData F ζ hζ U R P H i x))

theorem canonicalBall_contained (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F) :
    KPContLocalCubeEmbedding.closedCarrier (canonicalBall F ζ hζ U R P H i x) ⊆
      chartDomain F ζ hζ U R P H i x (canonicalChart F ζ hζ U R P H i x) :=
  (Classical.choose_spec (Classical.choose_spec (exists_canonicalData F ζ hζ U R P H i x))).1

theorem canonicalBall_mem (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F) :
    (coordinates F).symm x ∈ (canonicalBall F ζ hζ U R P H i x).carrier :=
  (Classical.choose_spec (Classical.choose_spec (exists_canonicalData F ζ hζ U R P H i x))).2

def canonicalChartBall (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F)
    (m : PhaseSheets F ζ hζ U) : ChartBall F ζ hζ U R P H :=
  ⟨i, x, canonicalChart F ζ hζ U R P H i x, m, canonicalBall F ζ hζ U R P H i x,
    canonicalBall_contained F ζ hζ U R P H i x⟩

theorem canonicalChartBall_mem (i : Fin (H.atlas U).componentCount)
    (x : SymmetricSpace F) (m : PhaseSheets F ζ hζ U) :
    (coordinates F).symm x ∈ (canonicalChartBall F ζ hζ U R P H i x m).ball.carrier :=
  canonicalBall_mem F ζ hζ U R P H i x

theorem exists_canonicalChartBall (i : Fin (H.atlas U).componentCount)
    (x : SymmetricSpace F) (m : PhaseSheets F ζ hζ U) :
    ∃ A : ChartBall F ζ hζ U R P H,
      A.component = i ∧ A.center = x ∧ A.phase = m ∧
        (coordinates F).symm x ∈ A.ball.carrier :=
  ⟨canonicalChartBall F ζ hζ U R P H i x m, rfl, rfl, rfl,
    canonicalChartBall_mem F ζ hζ U R P H i x m⟩

structure LocalRepresentatives (Ω : Set ℂ)
    (u : ℂ → KPContSectorClosedLpSubspace.H F ζ hζ R U) where
  coefficient : ChartBall F ζ hζ U R P H → ℂ → Space (KPCuspLogShape.dimension F * 3) → ℂ
  smooth : ∀ A s, s ∈ Ω → ContDiffOn ℝ (⊤ : ℕ∞) (coefficient A s) A.ball.carrier
  represents : ∀ A s, s ∈ Ω →
    coefficient A s =ᵐ[volume.restrict A.ball.carrier]
      (fun p => restriction F ζ hζ U R P H A.component A.center A.chart A.phase
        A.ball A.contained (u s) p)

theorem local_overlap (Ω : Set ℂ)
    (u : ℂ → KPContSectorClosedLpSubspace.H F ζ hζ R U)
    (locals : LocalRepresentatives F ζ hζ U R P H Ω u)
    (i : Fin (H.atlas U).componentCount) (x y : SymmetricSpace F)
    (O : OrbifoldChart F ζ hζ U R P H i x) (O' : OrbifoldChart F ζ hζ U R P H i y)
    (m m' : PhaseSheets F ζ hζ U) (ε : rootsOfUnity 3 F)
    (γ : Component F ζ hζ U R P H i)
    (B B' : LocalBall (KPCuspLogShape.dimension F * 3))
    (hB : KPContLocalCubeEmbedding.closedCarrier B ⊆ chartDomain F ζ hζ U R P H i x O)
    (hB' : KPContLocalCubeEmbedding.closedCarrier B' ⊆ chartDomain F ζ hζ U R P H i y O')
    (hm : m = phaseClass F ζ hζ U ε * m') (s : ℂ) (hs : s ∈ Ω) :
    ∀ p ∈ B.carrier ∩ overlapCoordinate F ζ hζ U R P H i γ ⁻¹' B'.carrier,
      locals.coefficient ⟨i, x, O, m, B, hB⟩ s p =
        (overlapTransition F ζ hζ U R P H i γ ε : ℂ) *
          locals.coefficient ⟨i, y, O', m', B', hB'⟩ s
            (overlapCoordinate F ζ hζ U R P H i γ p) := by
  intro p hp
  have hcont : Continuous (overlapCoordinate F ζ hζ U R P H i γ) :=
    overlapCoordinate_continuous F ζ hζ U R P H i γ
  have hU : IsOpen (B.carrier ∩ overlapCoordinate F ζ hζ U R P H i γ ⁻¹' B'.carrier) :=
    Metric.isOpen_ball.inter (hcont.isOpen_preimage _ Metric.isOpen_ball)
  have ha : locals.coefficient ⟨i, x, O, m, B, hB⟩ s =ᵐ[volume.restrict B.carrier]
      restriction F ζ hζ U R P H i x O m B hB (u s) :=
    locals.represents ⟨i, x, O, m, B, hB⟩ s hs
  have hb : locals.coefficient ⟨i, y, O', m', B', hB'⟩ s =ᵐ[volume.restrict B'.carrier]
      restriction F ζ hζ U R P H i y O' m' B' hB' (u s) :=
    locals.represents ⟨i, y, O', m', B', hB'⟩ s hs
  have hb' : ∀ᵐ q ∂volume, q ∈ B'.carrier →
      locals.coefficient ⟨i, y, O', m', B', hB'⟩ s q =
        restriction F ζ hζ U R P H i y O' m' B' hB' (u s) q :=
    (ae_restrict_iff' Metric.isOpen_ball.measurableSet).mp hb
  have hτ := (overlapCoordinate_quasiMeasurePreserving F ζ hζ U R P H i γ).ae hb'
  have hrel := restriction_overlap F ζ hζ U R P H i x y O O' m m' ε γ B B' hB hB' hm (u s)
  have haS : locals.coefficient ⟨i, x, O, m, B, hB⟩ s =ᵐ[
      volume.restrict (B.carrier ∩ overlapCoordinate F ζ hζ U R P H i γ ⁻¹' B'.carrier)]
      restriction F ζ hζ U R P H i x O m B hB (u s) :=
    ha.filter_mono (Measure.absolutelyContinuous_of_le
      (Measure.restrict_mono (s := B.carrier ∩ overlapCoordinate F ζ hζ U R P H i γ ⁻¹' B'.carrier)
        Set.inter_subset_left le_rfl)).ae_le
  have hrelS : restriction F ζ hζ U R P H i x O m B hB (u s) =ᵐ[
      volume.restrict (B.carrier ∩ overlapCoordinate F ζ hζ U R P H i γ ⁻¹' B'.carrier)]
      (fun q => (overlapTransition F ζ hζ U R P H i γ ε : ℂ) *
        restriction F ζ hζ U R P H i y O' m' B' hB' (u s)
          (overlapCoordinate F ζ hζ U R P H i γ q)) :=
    hrel
  have hτS : ∀ᵐ q ∂volume.restrict
      (B.carrier ∩ overlapCoordinate F ζ hζ U R P H i γ ⁻¹' B'.carrier),
      overlapCoordinate F ζ hζ U R P H i γ q ∈ B'.carrier →
        locals.coefficient ⟨i, y, O', m', B', hB'⟩ s
            (overlapCoordinate F ζ hζ U R P H i γ q) =
          restriction F ζ hζ U R P H i y O' m' B' hB' (u s)
            (overlapCoordinate F ζ hζ U R P H i γ q) :=
    hτ.filter_mono (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).ae_le
  have hae : locals.coefficient ⟨i, x, O, m, B, hB⟩ s =ᵐ[
      volume.restrict (B.carrier ∩ overlapCoordinate F ζ hζ U R P H i γ ⁻¹' B'.carrier)]
      (fun q => (overlapTransition F ζ hζ U R P H i γ ε : ℂ) *
        locals.coefficient ⟨i, y, O', m', B', hB'⟩ s
          (overlapCoordinate F ζ hζ U R P H i γ q)) := by
    filter_upwards [haS, hrelS, hτS, ae_restrict_mem hU.measurableSet] with q h1 h2 h3 hmem
    rw [h1, h2, h3 hmem.2]
  have hcont1 : ContinuousOn (locals.coefficient ⟨i, x, O, m, B, hB⟩ s)
      (B.carrier ∩ overlapCoordinate F ζ hζ U R P H i γ ⁻¹' B'.carrier) :=
    (locals.smooth ⟨i, x, O, m, B, hB⟩ s hs).continuousOn.mono Set.inter_subset_left
  have hcont2 : ContinuousOn (fun q => (overlapTransition F ζ hζ U R P H i γ ε : ℂ) *
      locals.coefficient ⟨i, y, O', m', B', hB'⟩ s
        (overlapCoordinate F ζ hζ U R P H i γ q))
      (B.carrier ∩ overlapCoordinate F ζ hζ U R P H i γ ⁻¹' B'.carrier) :=
    continuousOn_const.mul
      (((locals.smooth ⟨i, y, O', m', B', hB'⟩ s hs).continuousOn).comp
        hcont.continuousOn (fun q hq => hq.2))
  exact Measure.eqOn_open_of_ae_eq hae hU hcont1 hcont2 hp

theorem overlapCoordinate_one (i : Fin (H.atlas U).componentCount)
    (p : Space (KPCuspLogShape.dimension F * 3)) :
    overlapCoordinate F ζ hζ U R P H i 1 p = p := by
  simp [overlapCoordinate]

theorem overlapTransition_one (i : Fin (H.atlas U).componentCount)
    (ε : rootsOfUnity 3 F) :
    (overlapTransition F ζ hζ U R P H i 1 ε : ℂ) = (chi F ζ hζ ε : ℂ) := by
  simp [overlapTransition, map_one]

structure Gluing (Ω : Set ℂ)
    (u : ℂ → KPContSectorClosedLpSubspace.H F ζ hζ R U)
    (locals : LocalRepresentatives F ζ hζ U R P H Ω u) where
  representative : ℂ → smoothSections F ζ hζ U R P H
  coefficients : ∀ s ∈ Ω, ∀ A,
    Set.EqOn (coefficient F ζ hζ U R P H (representative s).val A)
      (locals.coefficient A s) A.ball.carrier
  represents : ∀ s ∈ Ω, Represents F ζ hζ U R P H (representative s).val (u s)
  unique : ∀ s ∈ Ω, ∀ w : smoothSections F ζ hζ U R P H,
    (∀ A, Set.EqOn (coefficient F ζ hζ U R P H w.val A)
      (locals.coefficient A s) A.ball.carrier) → w = representative s

  group_lift : ∀ s ∈ Ω, ∀ (a : KPSmoothActualFlowData.GInfinity F)
    (c : FiniteCover F ζ hζ),
    (scalarRepresentative F ζ hζ U R P H (representative s).val).val
      (KPContSectorQuotientRelationsComparison.piTilde F ζ hζ U
        (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
          (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a *
            (c : ActualCover F ζ hζ)))) =
      (J F ζ hζ U (scalarRepresentative F ζ hζ U R P H (representative s).val)).val
        (KPMsFixedHaarDisintegration.archBasepoint F a, c)

def HasLocalPromotions (Ω : Set ℂ)
    (u : ℂ → KPContSectorClosedLpSubspace.H F ζ hζ R U)
    (locals : LocalRepresentatives F ζ hζ U R P H Ω u) : Prop :=
  ∀ A : ChartBall F ζ hζ U R P H,
    ∃ promotion : KPContActualLocalSolutionFamily.Promotion F ζ hζ U R P H
      A.component A.center A.chart A.phase A.ball A.contained Ω u,
      ∀ s ∈ Ω, Set.EqOn (promotion.representative s) (locals.coefficient A s) A.ball.carrier

structure HolomorphicData (Ω : Set ℂ)
    (u : ℂ → KPContSectorClosedLpSubspace.H F ζ hζ R U)
    (W : ℂ → smoothSections F ζ hζ U R P H) : Prop where
  holomorphic : ∀ A : ChartBall F ζ hζ U R P H,
    KPCutoffSource.ChartSmoothHolomorphicOn A.ball
      (fun s => coefficient F ζ hζ U R P H (W s).val A) Ω
  disks : ∀ (c : ℂ) (r : ℝ), 0 < r → Metric.closedBall c r ⊆ Ω →
    ∃ b : ℕ → smoothSections F ζ hζ U R P H,
      (∀ j, Represents F ζ hζ U R P H (b j).val
        ((cauchyPowerSeries u c r j) (fun _ => 1))) ∧
      (∀ j (w : smoothSections F ζ hζ U R P H),
        Represents F ζ hζ U R P H w.val ((cauchyPowerSeries u c r j) (fun _ => 1)) →
        w = b j) ∧
      (∀ A : ChartBall F ζ hζ U R P H,
        SmoothPowerSeriesOn A.ball c r
          (fun j => coefficient F ζ hζ U R P H (b j).val A)
          (fun s => coefficient F ζ hζ U R P H (W s).val A)) ∧

      (∀ (A : ChartBall F ζ hζ U R P H) j
        (f : Space (KPCuspLogShape.dimension F * 3) → ℂ),
        ContDiffOn ℝ (⊤ : ℕ∞) f A.ball.carrier →
        (f =ᵐ[volume.restrict A.ball.carrier]
          (fun p => restriction F ζ hζ U R P H A.component A.center A.chart A.phase
            A.ball A.contained ((cauchyPowerSeries u c r j) (fun _ => 1)) p)) →
        Set.EqOn f (coefficient F ζ hζ U R P H (b j).val A) A.ball.carrier)

structure Contract : Prop where
  separation : Separation F ζ hζ U R P H
  gluing : ∀ (Ω : Set ℂ), IsOpen Ω →
    ∀ (u : ℂ → KPContSectorClosedLpSubspace.H F ζ hζ R U)
      (locals : LocalRepresentatives F ζ hζ U R P H Ω u),
      Nonempty (Gluing F ζ hζ U R P H Ω u locals)
  promotion : ∀ (Ω : Set ℂ), IsOpen Ω →
    ∀ (u : ℂ → KPContSectorClosedLpSubspace.H F ζ hζ R U)
      (locals : LocalRepresentatives F ζ hζ U R P H Ω u)
      (glued : Gluing F ζ hζ U R P H Ω u locals),
      HasLocalPromotions F ζ hζ U R P H Ω u locals →
      HolomorphicData F ζ hζ U R P H Ω u glued.representative

theorem separation_of_realization
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H) :
    Separation F ζ hζ U R P H := by
  haveI : (coveredMeasure F ζ hζ R U).IsOpenPosMeasure :=
    realization.support.covered_open_positive
  refine ⟨?_, ?_⟩
  · intro V hV w w' hw hw' hae
    exact MeasureTheory.Measure.eqOn_open_of_ae_eq hae
      (hV.preimage (KPContSectorQuotientRelationsComparison.q_continuous F ζ hζ U)) hw hw'
  · intro i γ ε D hD f g hf hg hae
    exact MeasureTheory.Measure.eqOn_open_of_ae_eq hae hD hf hg

def patchedCoefficient (Ω : Set ℂ)
    (u : ℂ → KPContSectorClosedLpSubspace.H F ζ hζ R U)
    (locals : LocalRepresentatives F ζ hζ U R P H Ω u)
    (i : Fin (H.atlas U).componentCount) (m : PhaseSheets F ζ hζ U)
    (s : ℂ) (p : Space (KPCuspLogShape.dimension F * 3)) : ℂ :=
  locals.coefficient (canonicalChartBall F ζ hζ U R P H i (coordinates F p) m) s p

theorem patchedCoefficient_eq_local (Ω : Set ℂ)
    (u : ℂ → KPContSectorClosedLpSubspace.H F ζ hζ R U)
    (locals : LocalRepresentatives F ζ hζ U R P H Ω u)
    (s : ℂ) (hs : s ∈ Ω) (A : ChartBall F ζ hζ U R P H)
    (p : Space (KPCuspLogShape.dimension F * 3)) (hp : p ∈ A.ball.carrier) :
    patchedCoefficient F ζ hζ U R P H Ω u locals A.component A.phase s p =
      locals.coefficient A s p := by
  have hcan : p ∈ (canonicalBall F ζ hζ U R P H A.component (coordinates F p)).carrier := by
    simpa only [Homeomorph.symm_apply_apply] using
      canonicalBall_mem F ζ hζ U R P H A.component (coordinates F p)
  have h := local_overlap F ζ hζ U R P H Ω u locals A.component (coordinates F p) A.center
    (canonicalChart F ζ hζ U R P H A.component (coordinates F p)) A.chart
    A.phase A.phase 1 1
    (canonicalBall F ζ hζ U R P H A.component (coordinates F p)) A.ball
    (canonicalBall_contained F ζ hζ U R P H A.component (coordinates F p)) A.contained
    (by simp) s hs p ⟨hcan, by simpa only [Set.mem_preimage, overlapCoordinate_one] using hp⟩
  simpa only [patchedCoefficient, canonicalChartBall, overlapCoordinate_one,
    overlapTransition_one, map_one, Circle.coe_one, one_mul] using h

theorem patchedCoefficient_smooth (Ω : Set ℂ)
    (u : ℂ → KPContSectorClosedLpSubspace.H F ζ hζ R U)
    (locals : LocalRepresentatives F ζ hζ U R P H Ω u)
    (i : Fin (H.atlas U).componentCount) (m : PhaseSheets F ζ hζ U)
    (s : ℂ) (hs : s ∈ Ω) :
    ContDiff ℝ (⊤ : ℕ∞) (patchedCoefficient F ζ hζ U R P H Ω u locals i m s) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  let A := canonicalChartBall F ζ hζ U R P H i (coordinates F p) m
  have hp : p ∈ A.ball.carrier := by
    simpa only [Homeomorph.symm_apply_apply] using
      canonicalChartBall_mem F ζ hζ U R P H i (coordinates F p) m
  have he : patchedCoefficient F ζ hζ U R P H Ω u locals i m s =ᶠ[𝓝 p]
      locals.coefficient A s :=
    Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hp) fun q hq =>
      patchedCoefficient_eq_local F ζ hζ U R P H Ω u locals s hs A q hq
  exact ((locals.smooth A s hs p hp).contDiffAt (Metric.isOpen_ball.mem_nhds hp)).congr_of_eventuallyEq he

theorem patchedCoefficient_overlap (Ω : Set ℂ)
    (u : ℂ → KPContSectorClosedLpSubspace.H F ζ hζ R U)
    (locals : LocalRepresentatives F ζ hζ U R P H Ω u)
    (i : Fin (H.atlas U).componentCount) (m m' : PhaseSheets F ζ hζ U)
    (ε : rootsOfUnity 3 F) (γ : Component F ζ hζ U R P H i)
    (hm : m = phaseClass F ζ hζ U ε * m') (s : ℂ) (hs : s ∈ Ω)
    (p : Space (KPCuspLogShape.dimension F * 3)) :
    patchedCoefficient F ζ hζ U R P H Ω u locals i m s p =
      (overlapTransition F ζ hζ U R P H i γ ε : ℂ) *
        patchedCoefficient F ζ hζ U R P H Ω u locals i m' s
          (overlapCoordinate F ζ hζ U R P H i γ p) := by
  let q := overlapCoordinate F ζ hζ U R P H i γ p
  have hp : p ∈ (canonicalBall F ζ hζ U R P H i (coordinates F p)).carrier := by
    simpa only [Homeomorph.symm_apply_apply] using canonicalBall_mem F ζ hζ U R P H i (coordinates F p)
  have hq : q ∈ (canonicalBall F ζ hζ U R P H i (coordinates F q)).carrier := by
    simpa only [Homeomorph.symm_apply_apply] using canonicalBall_mem F ζ hζ U R P H i (coordinates F q)
  exact local_overlap F ζ hζ U R P H Ω u locals i (coordinates F p) (coordinates F q)
    (canonicalChart F ζ hζ U R P H i (coordinates F p))
    (canonicalChart F ζ hζ U R P H i (coordinates F q)) m m' ε γ
    (canonicalBall F ζ hζ U R P H i (coordinates F p))
    (canonicalBall F ζ hζ U R P H i (coordinates F q))
    (canonicalBall_contained F ζ hζ U R P H i (coordinates F p))
    (canonicalBall_contained F ζ hζ U R P H i (coordinates F q)) hm s hs p ⟨hp, hq⟩

theorem patchedCoefficient_mem_fiber (Ω : Set ℂ)
    (u : ℂ → KPContSectorClosedLpSubspace.H F ζ hζ R U)
    (locals : LocalRepresentatives F ζ hζ U R P H Ω u)
    (i : Fin (H.atlas U).componentCount) (s : ℂ) (hs : s ∈ Ω)
    (p : Space (KPCuspLogShape.dimension F * 3)) :
    patchedCoefficient F ζ hζ U R P H Ω u locals i (phaseClass F ζ hζ U 1) s p ∈
      KPCuspGenuineMonodromy.scalarFiber F ζ hζ U := by
  intro ε hε
  have hphase : phaseClass F ζ hζ U ε = 1 :=
    (QuotientGroup.eq_one_iff _).mpr hε
  have he := patchedCoefficient_overlap F ζ hζ U R P H Ω u locals i
    (phaseClass F ζ hζ U 1) (phaseClass F ζ hζ U 1) ε 1
    (by rw [hphase, one_mul]) s hs p
  simpa only [overlapCoordinate_one, overlapTransition_one, chi_coe] using he.symm

def patchedSections (Ω : Set ℂ)
    (u : ℂ → KPContSectorClosedLpSubspace.H F ζ hζ R U)
    (locals : LocalRepresentatives F ζ hζ U R P H Ω u)
    (s : ℂ) (hs : s ∈ Ω) : Sections F ζ hζ U R P H := by
  intro i
  refine ⟨fun x => patchedCoefficient F ζ hζ U R P H Ω u locals i
    (phaseClass F ζ hζ U 1) s ((coordinates F).symm x), ?_, ?_⟩
  · intro x
    exact patchedCoefficient_mem_fiber F ζ hζ U R P H Ω u locals i s hs _
  · intro γ x
    let a : ℂ := (KPCuspGenuineMonodromy.chi F ζ hζ (((H.atlas U).line i).rho γ) : ℂ)
    have ha : a ≠ 0 := Units.ne_zero _
    have he := patchedCoefficient_overlap F ζ hζ U R P H Ω u locals i
      (phaseClass F ζ hζ U 1) (phaseClass F ζ hζ U 1) 1 γ (by simp) s hs
      ((coordinates F).symm x)
    have he' : patchedCoefficient F ζ hζ U R P H Ω u locals i
        (phaseClass F ζ hζ U 1) s ((coordinates F).symm x) = a⁻¹ *
      patchedCoefficient F ζ hζ U R P H Ω u locals i (phaseClass F ζ hζ U 1) s
        ((coordinates F).symm ((γ : KPCuspArithmetic.PGL2 F) • x)) := by
      simpa only [overlapCoordinate, Homeomorph.apply_symm_apply, overlapTransition,
        map_one, Circle.coe_mul, Circle.coe_one, one_mul, map_inv, Circle.coe_inv] using
        (show _ from he.trans (congrArg (fun z : ℂ => z *
          patchedCoefficient F ζ hζ U R P H Ω u locals i (phaseClass F ζ hζ U 1) s
            (overlapCoordinate F ζ hζ U R P H i γ ((coordinates F).symm x)))
          (by simp only [overlapTransition, map_one, Circle.coe_mul, Circle.coe_one, one_mul,
            map_inv, Circle.coe_inv]; rw [chi_coe])))
    calc
      _ = a * (a⁻¹ * patchedCoefficient F ζ hζ U R P H Ω u locals i
          (phaseClass F ζ hζ U 1) s ((coordinates F).symm ((γ : KPCuspArithmetic.PGL2 F) • x))) := by
        rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]
      _ = a * patchedCoefficient F ζ hζ U R P H Ω u locals i
          (phaseClass F ζ hζ U 1) s ((coordinates F).symm x) := congrArg (fun z : ℂ => a * z) he'.symm

def patchedSmoothSections (Ω : Set ℂ)
    (u : ℂ → KPContSectorClosedLpSubspace.H F ζ hζ R U)
    (locals : LocalRepresentatives F ζ hζ U R P H Ω u)
    (s : ℂ) (hs : s ∈ Ω) : smoothSections F ζ hζ U R P H := by
  refine ⟨patchedSections F ζ hζ U R P H Ω u locals s hs, ?_⟩
  intro i
  exact (patchedCoefficient_smooth F ζ hζ U R P H Ω u locals i (phaseClass F ζ hζ U 1) s hs).comp
    (CoreChartLocalizers.CutoffConstruction.ChartDensityConstruction.coordinates_symm_contDiff
      (KPCuspLogShape.dimension F))

theorem patchedSmoothSections_coefficients (Ω : Set ℂ)
    (u : ℂ → KPContSectorClosedLpSubspace.H F ζ hζ R U)
    (locals : LocalRepresentatives F ζ hζ U R P H Ω u)
    (s : ℂ) (hs : s ∈ Ω) (A : ChartBall F ζ hζ U R P H) :
    Set.EqOn (coefficient F ζ hζ U R P H
      (patchedSmoothSections F ζ hζ U R P H Ω u locals s hs).val A)
      (locals.coefficient A s) A.ball.carrier := by
  intro p hp
  obtain ⟨ε, hε⟩ := (QuotientGroup.mk'_surjective (centralLevel F ζ hζ U)) A.phase
  change phaseClass F ζ hζ U ε = A.phase at hε
  have he := patchedCoefficient_overlap F ζ hζ U R P H Ω u locals A.component
    A.phase (phaseClass F ζ hζ U 1) ε 1 (by simpa only [map_one, mul_one] using hε.symm) s hs p
  have he' : patchedCoefficient F ζ hζ U R P H Ω u locals A.component A.phase s p =
      (chi F ζ hζ ε : ℂ) * patchedCoefficient F ζ hζ U R P H Ω u locals A.component
        (phaseClass F ζ hζ U 1) s p := by
    simpa only [overlapCoordinate_one, overlapTransition_one] using he
  calc
    _ = (KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ) *
      patchedCoefficient F ζ hζ U R P H Ω u locals A.component (phaseClass F ζ hζ U 1) s p := by
        change frameCoefficient F ζ hζ U R P H
          (scalarRepresentative F ζ hζ U R P H
            (patchedSmoothSections F ζ hζ U R P H Ω u locals s hs).val)
            A.component A.phase p = _
        rw [← hε, frameCoefficient_class, scalarRepresentative_eq_symm, LinearEquiv.apply_symm_apply]
        exact congrArg (fun z : ℂ => (KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ) * z)
          (congrArg (patchedCoefficient F ζ hζ U R P H Ω u locals A.component
            (phaseClass F ζ hζ U 1) s) ((coordinates F).symm_apply_apply p))
    _ = patchedCoefficient F ζ hζ U R P H Ω u locals A.component A.phase s p := by
      rw [← chi_coe]
      exact he'.symm
    _ = _ := patchedCoefficient_eq_local F ζ hζ U R P H Ω u locals s hs A p hp

theorem canonicalBalls_countable_cover (i : Fin (H.atlas U).componentCount) :
    ∃ T : Set (Space (KPCuspLogShape.dimension F * 3)), T.Countable ∧
      (Set.univ : Set (Space (KPCuspLogShape.dimension F * 3))) ⊆
        ⋃ p ∈ T, (canonicalBall F ζ hζ U R P H i (coordinates F p)).carrier := by
  apply isLindelof_univ.elim_countable_subcover
    (fun p => (canonicalBall F ζ hζ U R P H i (coordinates F p)).carrier)
    (fun _ => Metric.isOpen_ball)
  intro p _
  apply Set.mem_iUnion.mpr
  refine ⟨p, ?_⟩
  simpa only [Homeomorph.symm_apply_apply] using
    canonicalBall_mem F ζ hζ U R P H i (coordinates F p)

theorem patchedCoefficient_ae_representative (Ω : Set ℂ)
    (u : ℂ → KPContSectorClosedLpSubspace.H F ζ hζ R U)
    (locals : LocalRepresentatives F ζ hζ U R P H Ω u)
    (i : Fin (H.atlas U).componentCount) (m : PhaseSheets F ζ hζ U)
    (s : ℂ) (hs : s ∈ Ω) (f : BorelL2Scalars F ζ hζ U R)
    (hf : scalarEmbedding F ζ hζ U R P H f = u s) :
    patchedCoefficient F ζ hζ U R P H Ω u locals i m s =ᵐ[volume]
      frameCoefficient F ζ hζ U R P H f.val i m := by
  obtain ⟨T, hT, hcover⟩ := canonicalBalls_countable_cover F ζ hζ U R P H i
  let D := fun p : Space (KPCuspLogShape.dimension F * 3) =>
    (canonicalBall F ζ hζ U R P H i (coordinates F p)).carrier
  have hall : ∀ p ∈ T,
      patchedCoefficient F ζ hζ U R P H Ω u locals i m s =ᵐ[volume.restrict (D p)]
        frameCoefficient F ζ hζ U R P H f.val i m := by
    intro p _
    let A := canonicalChartBall F ζ hζ U R P H i (coordinates F p) m
    have hlocal := locals.represents A s hs
    have hexact := restriction_representative F ζ hζ U R P H A.component A.center A.chart
      A.phase A.ball A.contained (u s) f hf
    have hpoint : patchedCoefficient F ζ hζ U R P H Ω u locals i m s =ᵐ[volume.restrict A.ball.carrier]
        locals.coefficient A s := by
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with q hq
      exact patchedCoefficient_eq_local F ζ hζ U R P H Ω u locals s hs A q hq
    exact hpoint.trans (hlocal.trans hexact)
  have hae := (ae_restrict_biUnion_iff D hT
    (fun p => patchedCoefficient F ζ hζ U R P H Ω u locals i m s p =
      frameCoefficient F ζ hζ U R P H f.val i m p)).mpr hall
  have hfull : (⋃ p ∈ T, D p) = Set.univ := Set.eq_univ_of_univ_subset hcover
  rwa [hfull, Measure.restrict_univ] at hae

private theorem patchedComponent_ae (Ω : Set ℂ)
    (u : ℂ → KPContSectorClosedLpSubspace.H F ζ hζ R U)
    (locals : LocalRepresentatives F ζ hζ U R P H Ω u)
    (s : ℂ) (hs : s ∈ Ω) (f : BorelL2Scalars F ζ hζ U R)
    (hf : scalarEmbedding F ζ hζ U R P H f = u s)
    (i : Fin (H.atlas U).componentCount) :
    ((patchedSmoothSections F ζ hζ U R P H Ω u locals s hs).val i).val =ᵐ[
      KPArch.hyperbolicVolume (KPCuspLogShape.dimension F)]
      (S F ζ hζ U R P H f.val i).val := by
  have ha := patchedCoefficient_ae_representative F ζ hζ U R P H Ω u locals i
    (phaseClass F ζ hζ U 1) s hs f hf
  have hb := (withDensity_absolutelyContinuous volume (fun p => ENNReal.ofReal (density F p))).ae_eq ha
  have hc : (fun p => ((patchedSmoothSections F ζ hζ U R P H Ω u locals s hs).val i).val
      (coordinates F p)) =ᵐ[volume.withDensity (fun p => ENNReal.ofReal (density F p))]
      (fun p => (S F ζ hζ U R P H f.val i).val (coordinates F p)) := by
    filter_upwards [hb] with p hp
    have hχ : (chi F ζ hζ (1 : rootsOfUnity 3 F) : ℂ) = 1 := by
      rw [chi_coe]
      exact congrArg (fun z : ℂˣ => (z : ℂ)) (map_one (KPCuspGenuineMonodromy.chi F ζ hζ))
    rw [frameCoefficient_class, hχ, one_mul] at hp
    simpa only [patchedSmoothSections, patchedSections, Homeomorph.symm_apply_apply] using hp
  have hmeas : ∀ i, Measurable (S F ζ hζ U R P H f.val i).val := by
    apply (borel_iff F ζ hζ U R P H (S F ζ hζ U R P H f.val)).mpr
    rw [scalarRepresentative_eq_symm, LinearEquiv.symm_apply_apply]
    exact f.property.1
  have he : ((patchedSmoothSections F ζ hζ U R P H Ω u locals s hs).val i).val =ᵐ[
      Measure.map (coordinates F) (volume.withDensity (fun p => ENNReal.ofReal (density F p)))]
      (S F ζ hζ U R P H f.val i).val :=
    (ae_map_iff ((coordinates F).continuous.measurable.aemeasurable)
      (measurableSet_eq_fun
        ((patchedSmoothSections F ζ hζ U R P H Ω u locals s hs).property i).continuous.measurable
        (hmeas i))).mpr hc
  rwa [metric_volume] at he

private theorem scalar_ae_of_component_ae (f g : GenuineCoveredScalars F ζ hζ U)
    (hf : Measurable f.val) (hg : Measurable g.val)
    (he : ∀ i, (S F ζ hζ U R P H f i).val =ᵐ[KPArch.hyperbolicVolume (KPCuspLogShape.dimension F)]
      (S F ζ hζ U R P H g i).val) : f.val =ᵐ[coveredMeasure F ζ hζ R U] g.val := by
  let d := f - g
  have hd : Measurable d.val := hf.sub hg
  let N := kp_cont_sector_fixed_line_norm_integrals F ζ hζ U R P H d hd
  letI : ∀ i : Fin (H.atlas U).componentCount,
      OpensMeasurableSpace (KPCuspSiegel.OrbitQuotient F (Component F ζ hζ U R P H i)) :=
    fun i => ⟨MeasurableSpace.generateFrom_le (fun s hs => measurableSet_quotient.mpr
      ((show IsOpen s from hs).preimage continuous_quotient_mk').measurableSet)⟩
  have hcomp : ∀ i, KPContSectorFixedLineNormIntegrals.componentLineNorm F ζ hζ U R P H d i =ᵐ[
      KPFiniteCuspAtlas.quotientVolume F (Component F ζ hζ U R P H i)
        ((H.atlas U).cuspAtlas i).fundamentalDomain] 0 := by
    intro i
    haveI : OpensMeasurableSpace (KPCuspSiegel.OrbitQuotient F (Component F ζ hζ U R P H i)) :=
      ⟨MeasurableSpace.generateFrom_le (fun s hs => measurableSet_quotient.mpr
        ((show IsOpen s from hs).preimage continuous_quotient_mk').measurableSet)⟩
    have hpoint : (fun x : SymmetricSpace F =>
        KPContSectorFixedLineNormIntegrals.componentLineNorm F ζ hζ U R P H d i
          (KPCuspSiegel.projection F (Component F ζ hζ U R P H i) x)) =ᵐ[
          (KPArch.hyperbolicVolume (KPCuspLogShape.dimension F)).restrict
            ((H.atlas U).cuspAtlas i).fundamentalDomain] 0 := by
      filter_upwards [ae_restrict_of_ae (he i)] with x hx
      have hn : (S F ζ hζ U R P H d i).val x = 0 := by
        change (S F ζ hζ U R P H (f - g) i).val x = 0
        rw [map_sub]
        exact sub_eq_zero.mpr hx
      change ENNReal.ofReal (‖(S F ζ hζ U R P H d i).val x‖ ^ 2) = 0
      rw [hn]
      simp
    exact (ae_map_iff
      (show AEMeasurable (KPCuspSiegel.projection F (Component F ζ hζ U R P H i)) _ from
        measurable_quotient_mk''.aemeasurable)
      (measurableSet_eq_fun (N.component_borel i) measurable_const)).mpr hpoint
  have hi : ∫⁻ v, ENNReal.ofReal (‖d.val v‖ ^ 2) ∂coveredMeasure F ζ hζ R U = 0 := by
    have hp := N.restricted_pushforward Set.univ MeasurableSet.univ
    have hc := N.component_integral Set.univ MeasurableSet.univ
    simp only [Set.preimage_univ, Measure.restrict_univ] at hp hc
    rw [hp, hc]
    apply Finset.sum_eq_zero
    intro i _
    rw [lintegral_congr_ae (hcomp i)]
    change (H.disintegration U).componentWeight i * ∫⁻ _ : KPCuspSiegel.OrbitQuotient F
      (Component F ζ hζ U R P H i), (0 : ENNReal) ∂KPFiniteCuspAtlas.quotientVolume F
        (Component F ζ hζ U R P H i) ((H.atlas U).cuspAtlas i).fundamentalDomain = 0
    rw [lintegral_zero, mul_zero]
  have hz : (fun v => ENNReal.ofReal (‖d.val v‖ ^ 2)) =ᵐ[coveredMeasure F ζ hζ R U] 0 :=
    (lintegral_eq_zero_iff (ENNReal.measurable_ofReal.comp (hd.norm.pow_const 2))).mp hi
  filter_upwards [hz] with v hv
  have hnorm : ‖d.val v‖ ^ 2 = 0 := le_antisymm (ENNReal.ofReal_eq_zero.mp hv) (sq_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))

private theorem patchedScalar_ae (Ω : Set ℂ)
    (u : ℂ → KPContSectorClosedLpSubspace.H F ζ hζ R U)
    (locals : LocalRepresentatives F ζ hζ U R P H Ω u)
    (s : ℂ) (hs : s ∈ Ω) (f : BorelL2Scalars F ζ hζ U R)
    (hf : scalarEmbedding F ζ hζ U R P H f = u s) :
    (scalarRepresentative F ζ hζ U R P H
      (patchedSmoothSections F ζ hζ U R P H Ω u locals s hs).val).val =ᵐ[coveredMeasure F ζ hζ R U] f.val.val := by
  let w := patchedSmoothSections F ζ hζ U R P H Ω u locals s hs
  apply scalar_ae_of_component_ae F ζ hζ U R P H _ f.val
    ((borel_iff F ζ hζ U R P H w.val).mp (fun i => (w.property i).continuous.measurable)) f.property.1
  intro i
  have he := patchedComponent_ae F ζ hζ U R P H Ω u locals s hs f hf i
  rw [scalarRepresentative_eq_symm, LinearEquiv.apply_symm_apply]
  exact he

private theorem patched_represents (Ω : Set ℂ)
    (u : ℂ → KPContSectorClosedLpSubspace.H F ζ hζ R U)
    (locals : LocalRepresentatives F ζ hζ U R P H Ω u)
    (s : ℂ) (hs : s ∈ Ω) : Represents F ζ hζ U R P H
      (patchedSmoothSections F ζ hζ U R P H Ω u locals s hs).val (u s) := by
  obtain ⟨f,hf⟩ := scalarEmbedding_surjective F ζ hζ U R P H (u s)
  have he := patchedScalar_ae F ζ hζ U R P H Ω u locals s hs f hf
  have hm := MemLp.ae_eq he.symm f.property.2
  refine ⟨hm, ?_⟩
  exact (MemLp.toLp_congr _ _ he).trans ((scalarEmbedding_coe F ζ hζ U R P H f).symm.trans
    (congrArg (fun v : KPContSectorClosedLpSubspace.H F ζ hζ R U =>
      (v : KPContSectorClosedLpSubspace.CoveredL2 F ζ hζ R U)) hf))

private theorem smooth_represents_unique (w w' : smoothSections F ζ hζ U R P H)
    (v : KPContSectorClosedLpSubspace.H F ζ hζ R U)
    (hw : Represents F ζ hζ U R P H w.val v) (hw' : Represents F ζ hζ U R P H w'.val v) : w = w' := by
  letI := (levelSupport F ζ hζ R P
    (KPSmoothLocalQuotientCharts.quotient_full_support F ζ hζ R).1 U).covered_open_positive
  obtain ⟨hf,hh⟩ := hw
  obtain ⟨hg,hg'⟩ := hw'
  have hae := (hf.toLp_eq_toLp_iff hg).mp (hh.trans hg'.symm)
  have hc := (continuous_iff F ζ hζ U R P H w.val).mp (fun i => (w.property i).continuous)
  have hd := (continuous_iff F ζ hζ U R P H w'.val).mp (fun i => (w'.property i).continuous)
  have he := (hc.ae_eq_iff_eq (coveredMeasure F ζ hζ R U) hd).mp hae
  apply Subtype.ext
  exact (S F ζ hζ U R P H).symm.injective (Subtype.ext he)

theorem localRepresentatives_gluing (Ω : Set ℂ) (hΩ : IsOpen Ω)
    (u : ℂ → KPContSectorClosedLpSubspace.H F ζ hζ R U)
    (locals : LocalRepresentatives F ζ hζ U R P H Ω u) :
    Nonempty (Gluing F ζ hζ U R P H Ω u locals) := by
  let W : ℂ → smoothSections F ζ hζ U R P H := fun s =>
    if hs : s ∈ Ω then patchedSmoothSections F ζ hζ U R P H Ω u locals s hs else 0
  have hW : ∀ s (hs : s ∈ Ω), W s = patchedSmoothSections F ζ hζ U R P H Ω u locals s hs := by
    intro s hs
    exact dif_pos hs
  refine ⟨{ representative := W
            coefficients := ?_
            represents := ?_
            unique := ?_
            group_lift := ?_ }⟩
  · intro s hs A
    rw [hW s hs]
    exact patchedSmoothSections_coefficients F ζ hζ U R P H Ω u locals s hs A
  · intro s hs
    rw [hW s hs]
    exact patched_represents F ζ hζ U R P H Ω u locals s hs
  · intro s hs w hw
    apply Subtype.ext
    apply section_ext F ζ hζ U R P H
    intro A
    apply (hw A).trans
    rw [hW s hs]
    exact (patchedSmoothSections_coefficients F ζ hζ U R P H Ω u locals s hs A).symm
  · intro s hs a c
    exact group_lift_formula F ζ hζ U _ a c

private theorem derivativeList_eqOn {n : ℕ} {B : LocalBall n}
    {f g : Space n → ℂ} (h : Set.EqOn f g B.carrier) (l : List (Fin n)) :
    Set.EqOn (coordinateDerivativeList l f) (coordinateDerivativeList l g) B.carrier := by
  induction l with
  | nil => exact h
  | cons i l ih =>
    intro x hx
    have he : coordinateDerivativeList l f =ᶠ[𝓝 x] coordinateDerivativeList l g :=
      Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hx) (fun y hy => ih hy)
    change fderiv ℝ (coordinateDerivativeList l f) x (EuclideanSpace.single i 1) =
      fderiv ℝ (coordinateDerivativeList l g) x (EuclideanSpace.single i 1)
    rw [he.fderiv_eq]

theorem chartHolomorphic_congr {n : ℕ} (B : LocalBall n) (Ω : Set ℂ)
    (f g : ℂ → Space n → ℂ)
    (hf : KPCutoffSource.ChartSmoothHolomorphicOn B f Ω)
    (he : ∀ s ∈ Ω, Set.EqOn (g s) (f s) B.carrier) :
    KPCutoffSource.ChartSmoothHolomorphicOn B g Ω := by
  refine ⟨fun s hs => (hf.1 s hs).congr (he s hs), ?_⟩
  intro K hK hKB m
  obtain ⟨j, hj, hv⟩ := hf.2 K hK hKB m
  refine ⟨j, hj, ?_⟩
  intro s hs α x
  exact (hv s hs α x).trans ((derivativeList_eqOn (he s hs) α.directions (hKB x.property)).symm)

theorem smoothPowerSeries_congr {n : ℕ} (B : LocalBall n) (c : ℂ) (r : ℝ)
    (b d : ℕ → Space n → ℂ) (f g : ℂ → Space n → ℂ)
    (hf : SmoothPowerSeriesOn B c r b f)
    (hb : ∀ j, Set.EqOn (d j) (b j) B.carrier)
    (hg : ∀ s ∈ Metric.ball c r, Set.EqOn (g s) (f s) B.carrier) :
    SmoothPowerSeriesOn B c r d g := by
  refine ⟨fun j => (hf.1 j).congr (hb j), fun s hs => (hf.2.1 s hs).congr (hg s hs), ?_⟩
  intro K hK hKB m ρ hρ hρr ε hε
  obtain ⟨N, hN⟩ := hf.2.2 K hK hKB m ρ hρ hρr ε hε
  refine ⟨N, ?_⟩
  intro M hM s hs α x
  have he : Set.EqOn
      (fun y => (∑ j ∈ Finset.range M, (s - c) ^ j * d j y) - g s y)
      (fun y => (∑ j ∈ Finset.range M, (s - c) ^ j * b j y) - f s y) B.carrier := by
    intro y hy
    dsimp only
    rw [hg s (Metric.closedBall_subset_ball hρr hs) hy]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [hb j hy]
  have hd := derivativeList_eqOn he α.directions (hKB x.property)
  change ‖coordinateDerivativeList α.directions _ _‖ < ε
  rw [hd]
  exact hN M hM s hs α x

theorem hasLocalPromotions_holomorphic (Ω : Set ℂ)
    (u : ℂ → KPContSectorClosedLpSubspace.H F ζ hζ R U)
    (locals : LocalRepresentatives F ζ hζ U R P H Ω u)
    (glued : Gluing F ζ hζ U R P H Ω u locals)
    (h : HasLocalPromotions F ζ hζ U R P H Ω u locals) :
    ∀ A : ChartBall F ζ hζ U R P H,
      KPCutoffSource.ChartSmoothHolomorphicOn A.ball
        (fun s => coefficient F ζ hζ U R P H (glued.representative s).val A) Ω := by
  intro A
  obtain ⟨p, hp⟩ := h A
  apply chartHolomorphic_congr A.ball Ω p.representative _ p.holomorphic
  intro s hs x hx
  exact (glued.coefficients s hs A hx).trans (hp s hs hx).symm

theorem hasLocalPromotions_coefficientLocals (Ω : Set ℂ)
    (u : ℂ → KPContSectorClosedLpSubspace.H F ζ hζ R U)
    (locals : LocalRepresentatives F ζ hζ U R P H Ω u)
    (h : HasLocalPromotions F ζ hζ U R P H Ω u locals)
    (c : ℂ) (r : ℝ) (hr : 0 < r) (hdisk : Metric.closedBall c r ⊆ Ω) :
    ∃ (b : ChartBall F ζ hζ U R P H → ℕ → Space (KPCuspLogShape.dimension F * 3) → ℂ)
      (L : ∀ j, LocalRepresentatives F ζ hζ U R P H Set.univ
        (fun _ => (cauchyPowerSeries u c r j) (fun _ => 1))),
      (∀ A j s, (L j).coefficient A s = b A j) ∧
      (∀ A, SmoothPowerSeriesOn A.ball c r (b A) (locals.coefficient A)) ∧
      (∀ A j, b A j =ᵐ[volume.restrict A.ball.carrier]
        (fun p => restriction F ζ hζ U R P H A.component A.center A.chart A.phase
          A.ball A.contained ((cauchyPowerSeries u c r j) (fun _ => 1)) p)) ∧
      (∀ A j (f : Space (KPCuspLogShape.dimension F * 3) → ℂ),
        ContDiffOn ℝ (⊤ : ℕ∞) f A.ball.carrier →
        (f =ᵐ[volume.restrict A.ball.carrier]
          (fun p => restriction F ζ hζ U R P H A.component A.center A.chart A.phase
            A.ball A.contained ((cauchyPowerSeries u c r j) (fun _ => 1)) p)) →
        Set.EqOn f (b A j) A.ball.carrier) := by
  choose promotion hpromotion using h
  choose b hb hseries hunique using fun A => (promotion A).disks c r hr hdisk
  let L : ∀ j, LocalRepresentatives F ζ hζ U R P H Set.univ
      (fun _ => (cauchyPowerSeries u c r j) (fun _ => 1)) := fun j =>
    { coefficient := fun A _ => b A j
      smooth := fun A _ _ => (hseries A).1 j
      represents := fun A _ _ => hb A j }
  refine ⟨b, L, fun _ _ _ => rfl, ?_, hb, hunique⟩
  intro A
  apply smoothPowerSeries_congr A.ball c r (b A) (b A)
    (promotion A).representative (locals.coefficient A) (hseries A)
  · intro j x hx
    rfl
  · intro s hs
    exact (hpromotion A s (hdisk (Metric.ball_subset_closedBall hs))).symm

theorem coefficientSeries_transfer (Ω : Set ℂ)
    (u : ℂ → KPContSectorClosedLpSubspace.H F ζ hζ R U)
    (locals : LocalRepresentatives F ζ hζ U R P H Ω u)
    (glued : Gluing F ζ hζ U R P H Ω u locals)
    (c : ℂ) (r : ℝ) (hdisk : Metric.closedBall c r ⊆ Ω)
    (b : ChartBall F ζ hζ U R P H → ℕ → Space (KPCuspLogShape.dimension F * 3) → ℂ)
    (hseries : ∀ A, SmoothPowerSeriesOn A.ball c r (b A) (locals.coefficient A))
    (W : ℕ → smoothSections F ζ hζ U R P H)
    (hW : ∀ A j, Set.EqOn (coefficient F ζ hζ U R P H (W j).val A) (b A j) A.ball.carrier) :
    ∀ A, SmoothPowerSeriesOn A.ball c r
      (fun j => coefficient F ζ hζ U R P H (W j).val A)
      (fun s => coefficient F ζ hζ U R P H (glued.representative s).val A) := by
  intro A
  apply smoothPowerSeries_congr A.ball c r (b A) _ (locals.coefficient A) _ (hseries A)
  · exact hW A
  · intro s hs
    exact glued.coefficients s (hdisk (Metric.ball_subset_closedBall hs)) A

theorem hasLocalPromotions_holomorphicData (Ω : Set ℂ) (hΩ : IsOpen Ω)
    (u : ℂ → KPContSectorClosedLpSubspace.H F ζ hζ R U)
    (locals : LocalRepresentatives F ζ hζ U R P H Ω u)
    (glued : Gluing F ζ hζ U R P H Ω u locals) :
    HasLocalPromotions F ζ hζ U R P H Ω u locals →
      HolomorphicData F ζ hζ U R P H Ω u glued.representative := by
  intro h
  refine ⟨hasLocalPromotions_holomorphic F ζ hζ U R P H Ω u locals glued h, ?_⟩
  intro c r hr hdisk
  obtain ⟨b, L, hL, hseries, hb, hunique⟩ :=
    hasLocalPromotions_coefficientLocals F ζ hζ U R P H Ω u locals h c r hr hdisk
  let B := fun j => patchedSmoothSections F ζ hζ U R P H Set.univ
    (fun _ => (cauchyPowerSeries u c r j) (fun _ => 1)) (L j) 0 (Set.mem_univ _)
  have hB : ∀ A j, Set.EqOn (coefficient F ζ hζ U R P H (B j).val A)
      (b A j) A.ball.carrier := by
    intro A j x hx
    exact (patchedSmoothSections_coefficients F ζ hζ U R P H Set.univ
      (fun _ => (cauchyPowerSeries u c r j) (fun _ => 1)) (L j) 0
      (Set.mem_univ _) A hx).trans (congrFun (hL A j 0) x)
  have hrep : ∀ j, Represents F ζ hζ U R P H (B j).val
      ((cauchyPowerSeries u c r j) (fun _ => 1)) := by
    intro j
    exact patched_represents F ζ hζ U R P H Set.univ
      (fun _ => (cauchyPowerSeries u c r j) (fun _ => 1)) (L j) 0 (Set.mem_univ _)
  refine ⟨B, hrep, ?_, coefficientSeries_transfer F ζ hζ U R P H Ω u locals
    glued c r hdisk b hseries B hB, ?_⟩
  · intro j w hw
    exact smooth_represents_unique F ζ hζ U R P H w (B j) _ hw (hrep j)
  · intro A j f hf hfae
    exact (hunique A j f hf hfae).trans (hB A j).symm

end DedekindZetaZeroFree.KPContActualSmoothLineGluing

namespace DedekindZetaZeroFree

theorem kp_cont_actual_smooth_line_gluing
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H) :
    KPContActualSmoothLineGluing.Contract F ζ hζ U R P H :=
  ⟨KPContActualSmoothLineGluing.separation_of_realization F ζ hζ U R P H realization,
    fun Ω hΩ u locals =>
      KPContActualSmoothLineGluing.localRepresentatives_gluing F ζ hζ U R P H Ω hΩ u locals,
    fun Ω hΩ u locals glued h =>
      KPContActualSmoothLineGluing.hasLocalPromotions_holomorphicData
        F ζ hζ U R P H Ω hΩ u locals glued h⟩

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.RightJets.CompactChartRefinement
section






noncomputable section
open scoped Classical NumberField
open Topology Filter

namespace DedekindZetaZeroFree.KPContActualRightCanonicalRefinement

open KPContLocalNorm KPContActualSphericalRightFieldIdentification
open KPContActualSmoothLineGluing KPContActualChartRestrictionDensity
open KPContSectorSmoothFramesSupport KPContSectorScalarLineAlgebra KPContSectorLineL2Isometry
open KPContSectorCoveredQuotientVocabulary KPContSectorPhaseComponentCharts

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}

structure Piece where
  group : GroupChart F ζ hζ U R P H
  chart : KPContActualSmoothLineGluing.ChartBall F ζ hζ U R P H
  openSet : Set (Space (groupDimension F))
  isOpen : IsOpen openSet
  contained : openSet ⊆ group.T.carrier
  compact : Set (Space (groupDimension F))
  isCompact : IsCompact compact
  compact_inside : compact ⊆ openSet
  projection : Space (groupDimension F) → Space (KPCuspLogShape.dimension F * 3)
  projection_eq : projection = fun x => (KPContActualChartRestrictionDensity.coordinates F).symm
    (baseCoordinates F (group.π x))
  smooth_projection : ContDiffOn ℝ (⊤ : ℕ∞) projection openSet
  projection_inside : Set.MapsTo projection openSet chart.ball.carrier
  compact_projection : IsCompact (projection '' compact)
  fields_smooth : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (group.fields i) openSet
  base_formula : ∀ x ∈ openSet,
    KPContSectorCoveredQuotientVocabulary.q F ζ hζ U
      (KPContSectorQuotientRelationsComparison.piTilde F ζ hζ U
        (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ (group.groupLift x))) =
      KPContActualChartRestrictionDensity.basePoint F ζ hζ U R P H chart.component (projection x)
  scalar_formula : ∀ u : KPContSectorSmoothFramesSupport.Sections F ζ hζ U R P H,
    ∀ x ∈ openSet,
      (KPContSectorLineL2Isometry.scalarRepresentative F ζ hζ U R P H u).val
        (KPContSectorQuotientRelationsComparison.piTilde F ζ hζ U
          (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ (group.groupLift x))) =
        KPContActualSmoothLineGluing.coefficient F ζ hζ U R P H u chart (projection x)
  piece_compact : IsCompact (group.piece compact)
  local_word : ∀ f : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ → ℂ,
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => f (group.groupLift x)) openSet →
      ∀ w, ∀ x ∈ openSet,
        actualRightWord F ζ hζ w f (group.groupLift x) =
          KPContRightJets.rightWord group.fields w (fun y => f (group.groupLift y)) x

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 100000

 def canonicalProjection (D : GroupChart F ζ hζ U R P H) :
    Space (groupDimension F) → Space (KPCuspLogShape.dimension F * 3) :=
  fun x => (coordinates F).symm (baseCoordinates F (D.π x))
private lemma canonicalProjection_smooth (D : GroupChart F ζ hζ U R P H) :
    ContDiffOn ℝ (⊤ : ℕ∞) (canonicalProjection D) D.T.carrier :=
  (CoreChartLocalizers.CutoffConstruction.ChartDensityConstruction.coordinates_symm_contDiff
    (KPCuspLogShape.dimension F)).comp_contDiffOn ((baseCoordinates F).contDiff.comp_contDiffOn D.π_smooth)
private lemma canonicalProjection_zero (D : GroupChart F ζ hζ U R P H) :
    canonicalProjection D 0 = (coordinates F).symm D.baseCenter := by
  unfold canonicalProjection GroupChart.π
  rw [ContinuousLinearEquiv.apply_symm_apply, map_zero,
    D.exponential.exponential_formula _ D.exponential.zero_mem]
  have he : KPSmoothLocalQuotientCharts.matrixExp F 0 = 1 := by
    letI := actualLieChartedSpace F
    letI := actualLieGroup F
    simpa only [actualLieData_exponential] using (actualLieData F).exponential_zero
  rw [he, mul_one, ← D.baseCenter_actual]

 def shrink (D : GroupChart F ζ hζ U R P H)
    (T : LocalBall (groupDimension F)) (h0 : (0 : Space (groupDimension F)) ∈ T.carrier)
    (hT : closure T.carrier ⊆ D.T.carrier) : GroupChart F ζ hζ U R P H :=
  { D with
    T := T
    zero_mem := h0
    closure_source := fun y hy => by
      obtain ⟨x, hx, rfl⟩ := hy
      exact D.closure_source ⟨x, subset_closure (hT hx), rfl⟩
    image_inside := fun x hx => D.image_inside x (subset_closure (hT hx)) }

private lemma local_piece (D : GroupChart F ζ hζ U R P H) :
    ∃ p : Piece (F := F) (ζ := ζ) (hζ := hζ) (U := U) (R := R) (P := P) (H := H),
      p.group.groupLift 0 = D.groupLift 0 ∧ p.group.piece p.compact ∈ 𝓝 (D.groupLift 0) := by
  let A := canonicalChartBall F ζ hζ U R P H D.component D.baseCenter (phaseClass F ζ hζ U D.phase)
  have hproj0 : canonicalProjection D 0 ∈ A.ball.carrier := by
    rw [canonicalProjection_zero]
    exact canonicalBall_mem F ζ hζ U R P H D.component D.baseCenter
  have hnh : D.T.carrier ∩ canonicalProjection D ⁻¹' A.ball.carrier ∈ 𝓝 (0 : Space (groupDimension F)) := by
    apply inter_mem (Metric.isOpen_ball.mem_nhds D.zero_mem)
    exact ((canonicalProjection_smooth D).continuousOn.continuousAt
      (Metric.isOpen_ball.mem_nhds D.zero_mem)).preimage_mem_nhds
        (Metric.isOpen_ball.mem_nhds hproj0)
  obtain ⟨r, hr, hrV⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hnh
  let T : LocalBall (groupDimension F) := ⟨D.T.dimension_pos, 0, r, hr⟩
  have hT : closure T.carrier ⊆ D.T.carrier := by
    rw [LocalBall.carrier, closure_ball _ hr.ne']
    exact fun x hx => (hrV hx).1
  let E := shrink D T (Metric.mem_ball_self hr) hT
  obtain ⟨K, hK, hKT, hpK, hKn⟩ := E.compact_piece_nhds
  have hinside : Set.MapsTo (canonicalProjection E) E.T.carrier A.ball.carrier := by
    intro x hx
    exact (hrV (Metric.ball_subset_closedBall hx)).2
  refine ⟨{
    group := E
    chart := A
    openSet := E.T.carrier
    isOpen := Metric.isOpen_ball
    contained := Set.Subset.rfl
    compact := K
    isCompact := hK
    compact_inside := hKT
    projection := canonicalProjection E
    projection_eq := rfl
    smooth_projection := canonicalProjection_smooth E
    projection_inside := hinside
    compact_projection := hK.image_of_continuousOn ((canonicalProjection_smooth E).continuousOn.mono hKT)
    fields_smooth := E.fields_smooth_actual
    base_formula := ?_
    scalar_formula := ?_
    piece_compact := hpK
    local_word := E.identification.right_iteration }, rfl, hKn⟩
  · intro x hx
    rw [E.actual_base_chart x hx, coveredChart_mk, ← z_mk, q_z, q_mk]
    simp only [basePoint, canonicalProjection, Homeomorph.apply_symm_apply]
    exact ((H.atlas U).components_formula E.component (Quotient.mk _ (baseCoordinates F (E.π x)))).symm
  · intro u x hx
    rw [E.global_scalar_pullback _ x hx]
    simp only [coefficient, A, canonicalChartBall, frameCoefficient_class,
      scalarRepresentative_eq_symm, LinearEquiv.apply_symm_apply,
      KPContRightJets.scalarLift, GroupChart.frame, canonicalProjection, Homeomorph.apply_symm_apply]
    rfl

theorem compact_refinement
    (actual : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H)
    (C : Set (KPSmoothLocalQuotientCharts.ActualCover F ζ hζ)) (hC : IsCompact C) :
    ∃ n : ℕ, ∃ p : Fin n → Piece (F := F) (ζ := ζ) (hζ := hζ) (U := U) (R := R) (P := P) (H := H),
      C ⊆ ⋃ j, (p j).group.piece (p j).compact := by
  choose D hD using chart_at_point F ζ hζ U R P H
  choose p hp hn using (fun g => local_piece (D g))
  obtain ⟨S, _, hS⟩ := hC.elim_nhds_subcover (fun g => (p g).group.piece (p g).compact)
    (fun g _ => by simpa only [hD] using hn g)
  let e : Fin S.card ≃ S := S.equivFin.symm
  refine ⟨S.card, fun j => p (e j).val, ?_⟩
  intro g hg
  obtain ⟨x, hx, hgx⟩ := Set.mem_iUnion₂.mp (hS hg)
  obtain ⟨j, hj⟩ := e.surjective ⟨x, hx⟩
  exact Set.mem_iUnion.mpr ⟨j, by simpa only [hj] using hgx⟩

end DedekindZetaZeroFree.KPContActualRightCanonicalRefinement

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.CompactFiniteEvaluationSeparation
section






noncomputable section
open scoped Classical NumberField BigOperators
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualRaisingLocal.SphericalReseeding

namespace UniformAssembly
section
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
 def diagonalUnit (x : ℂ) : ℂˣ := if h : x = 0 then 1 else Units.mk0 x h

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
      KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (fun w => Matrix.ProjGenLinGroup.mk (r w)) := by
  rw [tuple_prod F ζ hζ (sectionTuple F ζ hζ r) (by intro q; rfl)]
  rw [map_list_prod, map_list_prod, List.map_map, List.map_map]
  exact (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.2.2.2 r |>.symm

private theorem mapped_diagonalUnit (w : InfinitePlace F) (x : ℂ) :
    Units.map (InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (KPHilbert.infinite_isComplex F ζ hζ w)).symm.toRingHom (diagonalUnit x) =
      (if h : x = 0 then (1 : (w.Completion)ˣ) else Units.mk0
        ((InfinitePlace.Completion.ringEquivComplexOfIsComplex
          (KPHilbert.infinite_isComplex F ζ hζ w)).symm x)
        (by
          intro hx
          apply h
          simpa using congrArg (InfinitePlace.Completion.ringEquivComplexOfIsComplex
            (KPHilbert.infinite_isComplex F ζ hζ w)) hx)) := by
  by_cases hx : x = 0
  · simp [diagonalUnit, hx]
  · simp only [diagonalUnit, hx, ↓reduceDIte]
    apply Units.ext; rfl

end

private theorem update_left_mul
    (F : Type) [Field F] [NumberField F] (w : InfinitePlace F)
    (a : KPSmoothActualFlowData.GInfinity F)
    (g h : Matrix.ProjGenLinGroup (Fin 2) ℂ) :
    Function.update (fun _ => 1) w g * Function.update a w h =
      Function.update a w (g * h) := by
  funext v
  by_cases hv : v = w <;> simp [hv]

 def singleDiagonal (F : Type) [Field F] [NumberField F]
    (w : InfinitePlace F) (z : ℂˣ) : KPGlobalTorusFunctionData.TorusArch F :=
  Function.update (fun _ => 1) w z

private theorem diagonal_insertion
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (z : KPGlobalTorusFunctionData.TorusArch F) :
    (KPGlobalTorusFunctionData.torusArchChart F ζ hζ z).val =
      KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (fun w => Matrix.ProjGenLinGroup.mk (KubotaRankTwo.d ℂ (diagonalUnit (z w)) 1)) := by
  rw [← sectionTuple_insertion]
  change KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
    (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ _) = _
  congr 2
  apply RestrictedProduct.ext
  intro v
  cases v with
  | inr q => rfl
  | inl w =>
    change KPStandardLocalRootLifts.A F ζ hζ (Sum.inl w) _ = _
    unfold KPStandardLocalRootLifts.A
    rw [← mapped_diagonalUnit F ζ hζ]
    congr 1
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.map]

 def singleAdele (F : Type) [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (w : InfinitePlace F) (u : ℂ) :
    KPGlobalTorusFunctionData.Adeles F :=
  (Pi.single w ((InfinitePlace.Completion.ringEquivComplexOfIsComplex
    (KPHilbert.infinite_isComplex F ζ hζ w)).symm u), 0)

private theorem unipotent_insertion
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (w : InfinitePlace F) (u : ℂ) :
    KPGlobalTorusFunctionData.N F ζ hζ (singleAdele F ζ hζ w u) =
      KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (Function.update (fun _ => 1) w
          (Matrix.ProjGenLinGroup.mk (KPCplxCharacterHaar.upperUnipotent u))) := by
  let r : InfinitePlace F → KPCplxCharacterHaar.ComplexGL2 :=
    fun v => KPCplxCharacterHaar.upperUnipotent (if v = w then u else 0)
  have he : (fun v => Matrix.ProjGenLinGroup.mk (r v)) =
      Function.update (fun _ => 1) w (Matrix.ProjGenLinGroup.mk (KPCplxCharacterHaar.upperUnipotent u)) := by
    funext v
    by_cases hv : v = w
    · subst v; simp [r]
    · have hzero : KPCplxCharacterHaar.upperUnipotent 0 = 1 := by
        apply Matrix.GeneralLinearGroup.ext
        intro i j
        fin_cases i <;> fin_cases j <;> simp [KPCplxCharacterHaar.upperUnipotent]
      simp [r, hv, hzero]
  rw [← he, ← sectionTuple_insertion]
  unfold KPGlobalTorusFunctionData.N
  congr 2
  apply RestrictedProduct.ext
  intro v
  cases v with
  | inr q =>
    change KPStandardLocalRootLifts.N F ζ hζ (Sum.inr q) 0 = 1
    exact KPStandardLocalRootLifts.N_zero F ζ hζ (Sum.inr q)
  | inl v =>
    change KPStandardLocalRootLifts.N F ζ hζ (Sum.inl v) _ = _
    unfold KPStandardLocalRootLifts.N
    congr 1
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    by_cases hv : v = w
    · subst v
      fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.map,
        singleAdele, KPAdelicCoverRestrictedProduct.adeleEval, r,
        KPCplxCharacterHaar.upperUnipotent, Pi.single_apply, RingHom.comp_apply, RingHom.fst, Pi.evalRingHom_apply]
      change Pi.single w _ w = _
      simp
    · fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.map,
        singleAdele, KPAdelicCoverRestrictedProduct.adeleEval, r, hv,
        KPCplxCharacterHaar.upperUnipotent, Pi.single_apply, RingHom.comp_apply, RingHom.fst, Pi.evalRingHom_apply]
      change Pi.single w _ v = 0
      simp [Pi.single_apply, hv]

private theorem upper_projective (a d : ℂˣ) (b : ℂ) :
    Matrix.ProjGenLinGroup.mk (KPCplxPrincipalSeriesCharts.upperTriangular a d b) =
      Matrix.ProjGenLinGroup.mk (KubotaRankTwo.d ℂ (a / d) 1 *
        KPCplxCharacterHaar.upperUnipotent (b / a)) := by
  apply (Matrix.ProjGenLinGroup.mk_eq_mk_iff).mpr
  refine ⟨Units.mk0 ((d : ℂ)⁻¹) (inv_ne_zero d.ne_zero), ?_⟩
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [KPCplxPrincipalSeriesCharts.upperTriangular, KPCplxCharacterHaar.upperUnipotent,
      Matrix.mul_apply, Fin.sum_univ_two, div_eq_mul_inv]
  field_simp

private theorem slice_covariance
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (t : KPMsRationalCompactCrossPairing.Vplus F ζ hζ (KPContFlatSourceRecipe.D F ζ hζ))
    (w : InfinitePlace F) (a₀ : KPSmoothActualFlowData.GInfinity F)
    (c : KPGlobalTorusFunctionData.finitePart F ζ hζ) :
    KPCplxPrincipalSeriesCharts.HasCovariance KPCplxPrincipalSeriesCharts.positiveParameter
      (fun g => t.val.val (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (Function.update a₀ w (Matrix.ProjGenLinGroup.mk g)) * c.val)) := by
  intro a d b g
  let z := singleDiagonal F w (a / d)
  have hz : z ∈ KPGlobalTorusFunctionData.torusArchDomain F := by
    intro v
    by_cases hv : v = w
    · subst v; simp [z, singleDiagonal, Units.ne_zero]
    · simp [z, singleDiagonal, hv]
  have hd : (KPGlobalTorusFunctionData.torusArchChart F ζ hζ z).val =
      KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (Function.update (fun _ => 1) w (Matrix.ProjGenLinGroup.mk (KubotaRankTwo.d ℂ (a / d) 1))) := by
    rw [diagonal_insertion]
    congr 1
    funext v
    by_cases hv : v = w
    · subst v
      simp only [z, singleDiagonal, Function.update_self]
      have hh : diagonalUnit ((a / d : ℂˣ) : ℂ) = a / d := by
        apply Units.ext; simp [diagonalUnit, Units.ne_zero]
      rw [hh]
    · have hh : KubotaRankTwo.d ℂ 1 1 = 1 := by
        apply Matrix.GeneralLinearGroup.ext
        intro i j
        fin_cases i <;> fin_cases j <;> simp
      simp [z, singleDiagonal, diagonalUnit, hv, hh]
  have he : ((KPGlobalTorusFunctionData.torusArchChart F ζ hζ z).val *
        KPGlobalTorusFunctionData.N F ζ hζ (singleAdele F ζ hζ w (b / a))) *
        (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
          (Function.update a₀ w (Matrix.ProjGenLinGroup.mk g)) * c.val) =
      KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (Function.update a₀ w (Matrix.ProjGenLinGroup.mk
          (KPCplxPrincipalSeriesCharts.upperTriangular a d b * g))) * c.val := by
    rw [hd, unipotent_insertion, ← mul_assoc,
      ← (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.1,
      ← (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.1]
    rw [update_left_mul]
    congr 2
    funext v
    by_cases hv : v = w
    · subst v
      simp only [Pi.mul_apply, Function.update_self, map_mul, upper_projective]
    · simp [hv]
  have hp : (∏ v : InfinitePlace F, ‖z v‖ ^ 2) = ‖(a : ℂ) / (d : ℂ)‖ ^ 2 := by
    calc _ = ∏ v : InfinitePlace F, if v = w then ‖(a : ℂ) / (d : ℂ)‖ ^ 2 else 1 := by
          apply Finset.prod_congr rfl
          intro v _
          by_cases hv : v = w <;> simp [z, singleDiagonal, hv]
      _ = _ := by simp
  have hc := ActualRaisingGeometry.source_arch_borel_covariance F ζ hζ t z hz
    (singleAdele F ζ hζ w (b / a))
    (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
      (Function.update a₀ w (Matrix.ProjGenLinGroup.mk g)) * c.val)
  rw [he, hp] at hc
  convert hc using 2
  unfold KPCplxPrincipalSeriesCharts.inductionWeight KPCplxPrincipalSeriesCharts.complexAbs
  norm_num [KPCplxPrincipalSeriesCharts.positiveParameter]

 theorem su2_fixes (u : KPCplxCharacterHaar.ComplexSU2) :
    KPArch.action (KPCplxCharacterHaar.complexSU2Embedding u) (0, 0) = (0, 0) := by
  have hu := Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp u.property).1
  have hb := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 1 1) hu
  have hz := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 0 1) hu
  have hd := (Matrix.mem_specialUnitaryGroup_iff.mp u.property).2
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply,
    Matrix.one_apply, ite_true, show (0 : Fin 2) ≠ 1 by decide, ite_false] at hb hz
  have hn : ‖(u : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖ ^ 2 +
      ‖(u : Matrix (Fin 2) (Fin 2) ℂ) 1 1‖ ^ 2 = 1 := by
    simpa [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow] using congrArg Complex.re hb
  have hn' : ‖(u : Matrix (Fin 2) (Fin 2) ℂ) 1 1‖ ^ 2 +
      ‖(u : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖ ^ 2 = 1 := by simpa [add_comm] using hn
  ext
  · simpa [KPArch.action, KPArch.actionDenominator, KPArch.height,
      KPCplxCharacterHaar.complexSU2Embedding, hn', add_comm] using hz
  · simp [KPArch.action, KPArch.actionDenominator, KPArch.height,
      KPCplxCharacterHaar.complexSU2Embedding, hn', hd]

 def compactTuple (F : Type) [Field F] [NumberField F]
    (u : InfinitePlace F → KPCplxCharacterHaar.ComplexSU2) :
    KPContSectorArchSphericalFibers.KInfinity F :=
  ⟨fun w => Matrix.ProjGenLinGroup.mk (KPCplxCharacterHaar.complexSU2Embedding (u w)), by
    rw [KPContSectorArchSphericalFibers.KInfinity, Subgroup.mem_comap,
      MulAction.mem_stabilizer_iff]
    funext i
    change Matrix.ProjGenLinGroup.mk (KPCplxCharacterHaar.complexSU2Embedding
      (u (KPCusp.complexPlace F i))) • ((0, 0) : KPArch.H3) = (0, 0)
    rw [Matrix.ProjGenLinGroup.mk_smul KPArch.scalar_action]
    exact su2_fixes _⟩

private theorem section_mk_eq (s : ℝ)
    (f : KPCplxPrincipalSeriesCharts.PrincipalSeries s)
    (a b : KPCplxCharacterHaar.ComplexGL2)
    (h : Matrix.ProjGenLinGroup.mk a = Matrix.ProjGenLinGroup.mk b) : f a = f b := by
  obtain ⟨z, hz⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp h
  rw [← hz, ← Matrix.GeneralLinearGroup.scalar_commute]
  exact (KPCplxPrincipalSeriesCharts.central_invariance s f z a).symm

 abbrev band (N : ℕ) := (Finset.range (N + 1)).sup
  (KPCplxIntertwinerEigenvalues.harmonicKType KPCplxPrincipalSeriesCharts.positiveParameter)

private theorem band_finite (N : ℕ) : FiniteDimensional ℂ (band N) := by
  haveI (i : ℕ) : FiniteDimensional ℂ (KPCplxIntertwinerEigenvalues.harmonicKType KPCplxPrincipalSeriesCharts.positiveParameter i) := by
    haveI : Module.Finite ℂ (MvPolynomial.homogeneousSubmodule (Fin 3) ℂ i) :=
      Module.Finite.of_fg (MvPolynomial.homogeneousSubmodule_fg (Fin 3) ℂ i)
    haveI : FiniteDimensional ℂ (KPCplxIntertwinerEigenvalues.harmonicPolynomials i) :=
      Submodule.finiteDimensional_of_le inf_le_left
    have hi := KPCplxIntertwinerEigenvalues.compactRestriction_injective KPCplxPrincipalSeriesCharts.positiveParameter
    haveI : FiniteDimensional ℂ ((KPCplxIntertwinerEigenvalues.harmonicKType KPCplxPrincipalSeriesCharts.positiveParameter i).map
        (KPCplxIntertwinerEigenvalues.compactRestriction KPCplxPrincipalSeriesCharts.positiveParameter)) := by
      rw [KPCplxIntertwinerEigenvalues.harmonicKType, Submodule.map_comap_eq]
      exact Submodule.finiteDimensional_of_le inf_le_right
    exact Module.Finite.of_injective
      ((KPCplxIntertwinerEigenvalues.harmonicKType KPCplxPrincipalSeriesCharts.positiveParameter i).equivMapOfInjective _ hi).toLinearMap
      ((KPCplxIntertwinerEigenvalues.harmonicKType KPCplxPrincipalSeriesCharts.positiveParameter i).equivMapOfInjective _ hi).injective
  infer_instance

private theorem band_kfinite (N : ℕ) (f : band N) :
    KPContHolomorphicKGeneration.IsKFinite KPCplxPrincipalSeriesCharts.positiveParameter f.val := by
  letI := band_finite N
  let R : KPCplxPrincipalSeriesCharts.PrincipalSeries KPCplxPrincipalSeriesCharts.positiveParameter →ₗ[ℂ]
      KPCplxPrincipalSeriesCharts.PrincipalSeries KPCplxPrincipalSeriesCharts.positiveParameter :=
    { toFun := KPCplxPrincipalSeriesCharts.pi _ (1 : KPCplxCharacterHaar.ComplexPGL2)
      map_add' := by intros; simp [KPCplxPrincipalSeriesCharts.pi_one]
      map_smul' := by intros; simp [KPCplxPrincipalSeriesCharts.pi_one] }
  change FiniteDimensional ℂ (Submodule.span ℂ (Set.range (fun k : KPCplxPrincipalSeriesCharts.compactSubgroup => KPCplxPrincipalSeriesCharts.pi _ k f.val)))
  apply Submodule.finiteDimensional_of_le (S₂ := band N)
  apply Submodule.span_le.mpr
  rintro _ ⟨k, rfl⟩
  let L : KPCplxPrincipalSeriesCharts.PrincipalSeries KPCplxPrincipalSeriesCharts.positiveParameter →ₗ[ℂ]
      KPCplxPrincipalSeriesCharts.PrincipalSeries KPCplxPrincipalSeriesCharts.positiveParameter :=
    { toFun := KPCplxPrincipalSeriesCharts.pi _ k
      map_add' := by intro a b; induction k.val using Quotient.inductionOn with | h g => rfl
      map_smul' := by intro a b; induction k.val using Quotient.inductionOn with | h g => rfl }
  have hs : (band N).map L ≤ band N := by
    apply Submodule.map_le_iff_le_comap.mpr
    apply Finset.sup_le
    intro i hi
    intro g hg
    exact (Finset.le_sup (f := KPCplxIntertwinerEigenvalues.harmonicKType KPCplxPrincipalSeriesCharts.positiveParameter) hi) ((KPCplxIntertwinerEigenvalues.harmonicKType_multiplicity_one _ i).1 k g hg)
  exact hs (Submodule.mem_map.mpr ⟨f.val, f.property, rfl⟩)

private theorem extend_covariant_identity
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U V : (ι → KPCplxCharacterHaar.ComplexGL2) → ℂ)
    (hU : ∀ w a, KPCplxPrincipalSeriesCharts.HasCovariance KPCplxPrincipalSeriesCharts.positiveParameter
      (fun g => U (Function.update a w g)))
    (hV : ∀ w a, KPCplxPrincipalSeriesCharts.HasCovariance KPCplxPrincipalSeriesCharts.positiveParameter
      (fun g => V (Function.update a w g)))
    (hk : ∀ r : ι → KPCplxCharacterHaar.ComplexSU2,
      U (fun w => KPCplxCharacterHaar.complexSU2Embedding (r w)) =
      V (fun w => KPCplxCharacterHaar.complexSU2Embedding (r w))) : ∀ a, U a = V a := by
  have hp : ∀ s : Finset ι, ∀ a,
      (∀ w ∉ s, ∃ k, a w = KPCplxCharacterHaar.complexSU2Embedding k) → U a = V a := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro a ha
      choose r hr using fun w => ha w (by simp)
      have he : a = fun w => KPCplxCharacterHaar.complexSU2Embedding (r w) := funext hr
      rw [he]; exact hk r
    | @insert w s hw ih =>
      intro a ha
      obtain ⟨b, d, z, he⟩ := RepresentationTheory.KPSmoothCoreCasimirEnergy.NoncompactAction.PolynomialDerivatives.noncompactNormalizedSU2_factor (a w)
      let k := RepresentationTheory.KPSmoothCoreCasimirEnergy.NoncompactAction.PolynomialDerivatives.noncompactNormalizedSU2 (a w)
      have heq := ih (Function.update a w (KPCplxCharacterHaar.complexSU2Embedding k)) (by
        intro v hv
        by_cases hvw : v = w
        · subst v; exact ⟨k, by simp⟩
        · simpa [hvw] using ha v (by simp [hvw, hv]))
      have hu := hU w a b d z (KPCplxCharacterHaar.complexSU2Embedding k)
      have hv := hV w a b d z (KPCplxCharacterHaar.complexSU2Embedding k)
      rw [← he] at hu hv
      simpa only [Function.update_eq_self] using hu.trans ((congrArg (fun x => (KPCplxPrincipalSeriesCharts.inductionWeight _ b d : ℂ) * x) heq).trans hv.symm)
  intro a
  exact hp Finset.univ a (by simp)

private theorem span_finite_expansion {X M : Type*} [AddCommGroup M] [Module ℂ M]
    (v : X → M) (h : M) (hh : h ∈ Submodule.span ℂ (Set.range v)) :
    ∃ (n : ℕ) (x : Fin n → X) (c : Fin n → ℂ), ∑ i, c i • v (x i) = h := by
  obtain ⟨d, hd⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hh
  let E := Fintype.equivFin d.support
  refine ⟨Fintype.card d.support, fun i => (E.symm i).val, fun i => d (E.symm i).val, ?_⟩
  rw [← E.sum_comp]
  simp only [Equiv.symm_apply_apply]
  have he : (∑ x : d.support, d x.val • v x.val) = ∑ x ∈ d.support, d x • v x := by
    exact Finset.sum_coe_sort d.support (fun x => d x • v x)
  rw [he]
  exact hd

private theorem product_covariance {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → KPCplxPrincipalSeriesCharts.PrincipalSeries KPCplxPrincipalSeriesCharts.positiveParameter)
    (w : ι) (a : ι → KPCplxCharacterHaar.ComplexGL2) :
    KPCplxPrincipalSeriesCharts.HasCovariance KPCplxPrincipalSeriesCharts.positiveParameter
      (fun g => ∏ v, f v (Function.update a w g v)) := by
  intro b d z g
  dsimp only
  rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ w)]
  conv_rhs => rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ w)]
  simp only [Function.update_self]
  rw [(f w).property.1, mul_assoc]
  congr 1
  congr 1
  apply Finset.prod_congr rfl
  intro v hv
  have hvw : v ≠ w := by simpa using (Finset.mem_sdiff.mp hv).2
  simp [Function.update_of_ne hvw]

private theorem compact_uniform_pure
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (t : KPMsRationalCompactCrossPairing.Vplus F ζ hζ (KPContFlatSourceRecipe.D F ζ hζ)) :
    ∃ (n m : ℕ) (k : Fin m → KPContSectorArchSphericalFibers.KInfinity F)
      (A : Fin n → Fin m → ℂ)
      (f : Fin n → InfinitePlace F → KPCplxPrincipalSeriesCharts.PrincipalSeries KPCplxPrincipalSeriesCharts.positiveParameter),
      (∀ j w, KPContHolomorphicKGeneration.IsKFinite KPCplxPrincipalSeriesCharts.positiveParameter (f j w)) ∧
      ∀ a : KPContSectorArchSphericalFibers.KInfinity F, ∀ c : KPGlobalTorusFunctionData.finitePart F ζ hζ,
        t.val.val (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a.val * c.val) =
          ∑ j, evalCoefficient F ζ hζ t k (A j) c * ∏ w, f j w ((a.val w).out) := by
  classical
  obtain ⟨N, hN⟩ := UniformCompactSeparation.actual_compact_translate_space_mem_uniform_native_bands F ζ hζ t
  obtain ⟨n, m, k, A, b, hb⟩ := UniformCompactSeparation.actual_source_uniform_compact_evaluation_reconstruction F ζ hζ t
  let V : Type := (w : InfinitePlace F) → band (N w)
  let p : V → KPContSectorArchSphericalFibers.KInfinity F → ℂ :=
    fun f a => ∏ w, (f w).val ((a.val w).out)
  have he : ∀ j : Fin n, ∃ (l : ℕ) (f : Fin l → V) (C : Fin l → ℂ),
      ∑ i, C i • p (f i) = (b j).val := by
    intro j
    exact span_finite_expansion p (b j).val (hN (b j).property)
  choose l f C hC using he
  let I := (j : Fin n) × Fin (l j)
  let E := Fintype.equivFin I
  let B : Fin (Fintype.card I) → Fin m → ℂ := fun i v => C (E.symm i).1 (E.symm i).2 * A (E.symm i).1 v
  let g := fun i w => (f (E.symm i).1 (E.symm i).2 w).val
  refine ⟨Fintype.card I, m, k, B, g, ?_, ?_⟩
  · intro i w
    exact band_kfinite _ (f (E.symm i).1 (E.symm i).2 w)
  · intro a c
    rw [hb]
    have hev (j : Fin n) := congrFun (hC j) a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hev
    simp_rw [← hev, Finset.mul_sum]
    change (∑ j : Fin n, ∑ i : Fin (l j), evalCoefficient F ζ hζ t k (A j) c * (C j i * p (f j i) a)) = _
    rw [← Fintype.sum_sigma (fun q : I => evalCoefficient F ζ hζ t k (A q.1) c * (C q.1 q.2 * p (f q.1 q.2) a))]
    rw [← E.symm.sum_comp]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [B, g, p]
    have hc : evalCoefficient F ζ hζ t k (fun v => C (E.symm i).1 (E.symm i).2 * A (E.symm i).1 v) c =
        C (E.symm i).1 (E.symm i).2 * evalCoefficient F ζ hζ t k (A (E.symm i).1) c := by
      simp only [evalCoefficient, Finset.mul_sum, mul_assoc]
    rw [hc]
    ring

end UniformAssembly

theorem actual_source_uniform_finite_evaluation_separation
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (t : KPMsRationalCompactCrossPairing.Vplus F ζ hζ
      (KPContFlatSourceRecipe.D F ζ hζ)) :
    ∃ (n m : ℕ) (k : Fin m → KPContSectorArchSphericalFibers.KInfinity F)
      (A : Fin n → Fin m → ℂ)
      (f : Fin n → NumberField.InfinitePlace F →
        KPCplxPrincipalSeriesCharts.PrincipalSeries KPCplxPrincipalSeriesCharts.positiveParameter),
      (∀ j w, KPContHolomorphicKGeneration.IsKFinite
        KPCplxPrincipalSeriesCharts.positiveParameter (f j w)) ∧
      ∀ (a : NumberField.InfinitePlace F → KPCplxCharacterHaar.ComplexGL2)
        (c : KPGlobalTorusFunctionData.finitePart F ζ hζ),
        t.val.val (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
          (fun w => Matrix.ProjGenLinGroup.mk (a w)) * c.val) =
          ∑ j, evalCoefficient F ζ hζ t k (A j) c * ∏ w, f j w (a w) := by
  obtain ⟨n, m, k, A, f, hf, he⟩ := UniformAssembly.compact_uniform_pure F ζ hζ t
  refine ⟨n, m, k, A, f, hf, ?_⟩
  intro a c
  let U := fun a : NumberField.InfinitePlace F → KPCplxCharacterHaar.ComplexGL2 =>
    t.val.val (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
      (fun w => Matrix.ProjGenLinGroup.mk (a w)) * c.val)
  let V := fun a : NumberField.InfinitePlace F → KPCplxCharacterHaar.ComplexGL2 =>
    ∑ j, evalCoefficient F ζ hζ t k (A j) c * ∏ w, f j w (a w)
  apply UniformAssembly.extend_covariant_identity U V
  · intro w a₀
    have hc := UniformAssembly.slice_covariance F ζ hζ t w
      (fun v => Matrix.ProjGenLinGroup.mk (a₀ v)) c
    have hu (g : KPCplxCharacterHaar.ComplexGL2) :
        (fun v => Matrix.ProjGenLinGroup.mk (Function.update a₀ w g v)) =
          Function.update (fun v => Matrix.ProjGenLinGroup.mk (a₀ v)) w (Matrix.ProjGenLinGroup.mk g) := by
      funext v
      by_cases hv : v = w <;> simp [hv]
    simpa only [U, hu] using hc
  · intro w a₀ b d z g
    have hp := fun j => UniformAssembly.product_covariance (f j) w a₀ b d z g
    dsimp only [V]
    simp_rw [hp]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  · intro r
    let q := UniformAssembly.compactTuple F r
    have hq := he q c
    have hh (j : Fin n) (w : NumberField.InfinitePlace F) :
        f j w ((q.val w).out) = f j w (KPCplxCharacterHaar.complexSU2Embedding (r w)) := by
      apply UniformAssembly.section_mk_eq
      exact Quotient.out_eq (q.val w)
    simp_rw [hh] at hq
    exact hq

end DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualRaisingLocal.SphericalReseeding

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.TensorProducts.FinitePureCoreExpansion
section








noncomputable section
open scoped Classical NumberField NNReal
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualRaisingGeometry
private theorem sourceCore_le_scalarSmooth_port
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12) :
    KPMsRationalCompactCrossPairing.sourceCore F ζ hζ (KPContFlatSourceRecipe.D F ζ hζ) ≤
      KPMsRationalCompactCrossPairing.scalarSmooth F ζ hζ
        (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0) := by
  unfold KPMsRationalCompactCrossPairing.sourceCore KPGlobalEisensteinData.hcHeckeCore
  exact iSup_le fun _ => iSup_le fun _ => inf_le_left.trans inf_le_left
private theorem source_common_level_port
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (t : KPMsRationalCompactCrossPairing.Vplus F ζ hζ (KPContFlatSourceRecipe.D F ζ hζ)) :
    ∃ U : KPMsRationalCompactCrossPairing.Level F ζ hζ,
      t ∈ KPContFlatCommonLevelKernel.CommonLevel F ζ hζ U ∧
      KPGlobalTorusFunctionData.globalLevel F ζ hζ U ≤ (KPContFlatSourceRecipe.D F ζ hζ).K ∧
      ∀ s g (u : KPGlobalTorusFunctionData.globalLevel F ζ hζ U),
        (KPContFlatSourceRecipe.flatR F ζ hζ s t).val (g * u.val) =
          (KPContFlatSourceRecipe.flatR F ζ hζ s t).val g := by
  obtain ⟨V, hV⟩ := KPGlobalResidualKernel.ScatteringResidue.scalarSmooth_exists_right_level
    (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0) t.val
    (sourceCore_le_scalarSmooth_port F ζ hζ t.property)
  obtain ⟨K, hK⟩ := KPCompactFiniteLevel.exists_level F ζ hζ
  let U : KPMsRationalCompactCrossPairing.Level F ζ hζ :=
    ⟨V.toOpenSubgroup ⊓ K.toOpenSubgroup, V.isCompact.inter_right K.toOpenSubgroup.isClosed⟩
  have hUV : KPGlobalTorusFunctionData.globalLevel F ζ hζ U ≤
      KPGlobalTorusFunctionData.globalLevel F ζ hζ V := Subgroup.map_mono inf_le_left
  have hUK : KPGlobalTorusFunctionData.globalLevel F ζ hζ U ≤
      KPGlobalTorusFunctionData.globalLevel F ζ hζ K := Subgroup.map_mono inf_le_right
  have halpha (g : KPGlobalTorusFunctionData.G F ζ hζ)
      (u : KPGlobalTorusFunctionData.globalLevel F ζ hζ U) :
      KPContFlatSourceRecipe.alpha F ζ hζ (g * u.val) = KPContFlatSourceRecipe.alpha F ζ hζ g :=
    KPContFlatFullProductIwasawa.alpha_mul_compact F ζ hζ g ⟨u.val, hK (hUK u.property)⟩
  refine ⟨U, ?_, hUK.trans hK, ?_⟩
  · intro g u
    refine ⟨hV g ⟨u.val, hUV u.property⟩, ?_⟩
    rw [halpha g u, sub_self, Complex.ofReal_zero, zero_mul]
  · intro s g u
    rw [KPContFlatSourceRecipe.flatR_formula, KPContFlatSourceRecipe.flatR_formula,
      halpha g u, hV g ⟨u.val, hUV u.property⟩]

open ActualRaisingLocal.SphericalReseeding

theorem actual_source_finite_pure_core
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (t : KPMsRationalCompactCrossPairing.Vplus F ζ hζ (KPContFlatSourceRecipe.D F ζ hζ)) :
    ∃ (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
      (n : ℕ) (v : Fin n → KPContActualSphericalFlatStage.Stage F ζ hζ U)
      (f : Fin n → NumberField.InfinitePlace F →
        KPCplxPrincipalSeriesCharts.PrincipalSeries KPCplxPrincipalSeriesCharts.positiveParameter),
      KPGlobalTorusFunctionData.globalLevel F ζ hζ U ≤ (KPContFlatSourceRecipe.D F ζ hζ).K ∧
      (∀ j w, KPContHolomorphicKGeneration.IsKFinite KPCplxPrincipalSeriesCharts.positiveParameter (f j w)) ∧
      ∀ (a : NumberField.InfinitePlace F → KPCplxCharacterHaar.ComplexGL2)
        (c : KPGlobalTorusFunctionData.finitePart F ζ hζ),
        t.val.val (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
          (fun w => Matrix.ProjGenLinGroup.mk (a w)) * c.val) =
          ∑ j, (v j).val.val.val c.val * ∏ w, f j w (a w) := by
  obtain ⟨U₀,htU,hUK,_⟩ := source_common_level_port F ζ hζ t
  obtain ⟨n,m,k,A,f,hf,he⟩ := actual_source_uniform_finite_evaluation_separation F ζ hζ t
  have hb := fun j : Fin n => actual_source_finite_evaluation_spherical_reseeding F ζ hζ t
    U₀ htU hUK m k (A j)
  choose V v hV hVK hv hvfiber using hb
  let H := U₀.toOpenSubgroup ⊓ Finset.univ.inf (fun j : Fin n => (V j).toOpenSubgroup)
  let U : KPMsRationalCompactCrossPairing.Level F ζ hζ :=
    ⟨H, U₀.isCompact.of_isClosed_subset H.isClosed (fun _ hx => hx.1)⟩
  have hUU : U.toOpenSubgroup ≤ U₀.toOpenSubgroup := inf_le_left
  have hUV (j : Fin n) : U.toOpenSubgroup ≤ (V j).toOpenSubgroup :=
    inf_le_right.trans (Finset.inf_le (Finset.mem_univ j))
  have hglobal (j : Fin n) : KPGlobalTorusFunctionData.globalLevel F ζ hζ U ≤
      KPGlobalTorusFunctionData.globalLevel F ζ hζ (V j) := Subgroup.map_mono (hUV j)
  let vv : Fin n → KPContActualSphericalFlatStage.Stage F ζ hζ U := fun j =>
    ⟨(v j).val, (fun g u => (v j).property.1 g ⟨u.val,hglobal j u.property⟩), (v j).property.2⟩
  refine ⟨U,n,vv,f,(Subgroup.map_mono hUU).trans hUK,hf,?_⟩
  intro a c
  rw [he]
  apply Finset.sum_congr rfl
  intro j hj
  have hc := hv j (fun _ => 1) c
  simp only [sphericalProduct_one, one_mul] at hc
  have hInsertion : KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
      (fun w => Matrix.ProjGenLinGroup.mk (1 : KPCplxCharacterHaar.ComplexGL2)) = 1 := by
    have h := (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).1
    convert h using 1
    congr 1
  rw [hInsertion,one_mul] at hc
  exact congrArg (fun z => z * ∏ w, f j w (a w)) hc.symm
end DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualRaisingGeometry

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.Complex.SixRealLieWordExpansion
section







noncomputable section
open scoped Classical

namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualRaisingGeometry

def slotLieMatrix (i : Fin 3) (j : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  let z : Fin 3 → ℂ := fun k => if k = i then (if j = 0 then 1 else Complex.I) else 0
  !![z 0, z 1; z 2, -z 0]

private theorem complex_spherical_twist (s : ℂ) (g : KPCplxCharacterHaar.ComplexGL2) :
    Complex.exp (s * (KPContFlatLogNormSmooth.complexMatrixLogNorm g : ℂ)) *
      KPCplxPrincipalSeriesCharts.sphericalSection KPCplxPrincipalSeriesCharts.positiveParameter g =
        KPContHolomorphicKGeneration.complexSpherical s g := by
  have hr : 0 < ‖((g : Matrix (Fin 2) (Fin 2) ℂ).det)‖ /
      (‖g 1 0‖^2+‖g 1 1‖^2) := by
    have hsq := KPContFlatLogNormSmooth.complexMatrixLogNorm_argument_pos g
    have hn : 0 ≤ ‖((g : Matrix (Fin 2) (Fin 2) ℂ).det)‖ /
        (‖g 1 0‖^2+‖g 1 1‖^2) := by positivity
    nlinarith
  rw [← KPContHolomorphicKGeneration.complexSpherical_zero]
  unfold KPContFlatLogNormSmooth.complexMatrixLogNorm KPContHolomorphicKGeneration.complexSpherical
  dsimp only [KPCplxPrincipalSeriesCharts.bottomRowNormSq]
  rw [Real.log_pow, ← Complex.exp_add]
  push_cast
  congr 1
  change s * (2 * (Real.log (‖((g : Matrix (Fin 2) (Fin 2) ℂ).det)‖ /
    (‖g 1 0‖^2+‖g 1 1‖^2)) : ℂ)) + _ = _
  have hdet : ((Matrix.GeneralLinearGroup.det g : ℂˣ) : ℂ) =
      (g : Matrix (Fin 2) (Fin 2) ℂ).det := rfl
  rw [hdet]
  ring

private theorem spherical_word_matrix_smooth (w : KPContHolomorphicKGeneration.RealLieWord) (s : ℂ) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (KPCplxPrincipalSeriesCharts.matrixFunction (KPContHolomorphicKGeneration.complexSphericalWord w s))
      {g | g.det ≠ 0} := by
  obtain ⟨n,p,h,hh,he⟩ := ActualRaisingLocal.sphericalWord_polynomial_smooth_factors w
  have hs : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun g => s * (KPContFlatLogNormSmooth.complexMatrixLogNorm g : ℂ)) {g | g.det ≠ 0} := by
    apply ContDiffOn.mul contDiffOn_const
    exact Complex.ofRealCLM.contDiff.comp_contDiffOn
      (KPContFlatLogNormSmooth.complexMatrixLogNorm_contDiffOn.of_le (by simp))
  have hf := ((KPCplxPrincipalSeriesCharts.principalSeries_mem_iff _ _).mp
    (KPCplxPrincipalSeriesCharts.sphericalSection KPCplxPrincipalSeriesCharts.positiveParameter).property).2
  have hsum : ContDiffOn ℝ (⊤ : ℕ∞) (fun g => ∑ j, (p j).eval s * h j g) {g | g.det ≠ 0} := by
    apply ContDiffOn.sum
    intro j hj
    exact contDiffOn_const.mul (hh j)
  apply ((hs.cexp.mul hf).mul hsum).congr
  intro g hg
  let a := Matrix.GeneralLinearGroup.mkOfDetNeZero g hg
  have hm (f : KPCplxCharacterHaar.ComplexGL2 → ℂ) :
      KPCplxPrincipalSeriesCharts.matrixFunction f g = f a := by
    simp only [KPCplxPrincipalSeriesCharts.matrixFunction]
    rw [dite_eq_left (show g.det ≠ 0 from hg)]
  rw [hm, he, ← complex_spherical_twist]
  rw [hm (KPCplxPrincipalSeriesCharts.sphericalSection KPCplxPrincipalSeriesCharts.positiveParameter)]
  rfl

 def tracelessCoordinates (X : Matrix (Fin 2) (Fin 2) ℂ) : Fin 3 → ℂ :=
  ![(X 0 0 - X 1 1)/2, X 0 1, X 1 0]

private theorem matrix_six_real_decomposition (X : Matrix (Fin 2) (Fin 2) ℂ) :
    X = ((X 0 0 + X 1 1)/2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      ∑ i : Fin 3, ∑ j : Fin 2,
        (if j = 0 then (tracelessCoordinates X i).re else (tracelessCoordinates X i).im) •
          slotLieMatrix i j := by
  have hz (z : ℂ) : (z.re : ℂ) + (z.im : ℂ)*Complex.I = z := by
    exact Complex.re_add_im z
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Fin.sum_univ_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      slotLieMatrix, tracelessCoordinates, Complex.real_smul] <;>
    try simp only [hz]
  all_goals apply Complex.ext <;>
    simp [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im] <;> ring

 abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
 abbrev CGL := KPCplxCharacterHaar.ComplexGL2
 abbrev ambient := KPCplxPrincipalSeriesCharts.matrixFunction

private theorem ambient_gl (f : CGL → ℂ) (g : CGL) : ambient f (g : Mat) = f g := by
  simp only [KPCplxPrincipalSeriesCharts.matrixFunction]
  rw [dite_eq_left (Matrix.GeneralLinearGroup.det_ne_zero g)]
  congr 1
  apply Units.ext
  rfl

private theorem ambient_scalar (f : CGL → ℂ)
    (hf : ∀ (c : ℂˣ) (g : CGL), f (Matrix.GeneralLinearGroup.scalar (Fin 2) c * g) = f g)
    (c : ℂˣ) (g : Mat) : ambient f ((c : ℂ) • g) = ambient f g := by
  by_cases hg : g.det = 0
  · have hc : ((c : ℂ) • g).det = 0 := by rw [Matrix.det_smul, hg]; simp
    simp [ambient, KPCplxPrincipalSeriesCharts.matrixFunction, hg, hc]
  · let a := Matrix.GeneralLinearGroup.mkOfDetNeZero g hg
    have he : ((Matrix.GeneralLinearGroup.scalar (Fin 2) c * a : CGL) : Mat) = (c : ℂ) • g := by
      ext i j
      simp [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_scalar,
        Matrix.scalar_apply, Matrix.diagonal_mul, a]
    rw [← he, ambient_gl, hf]
    exact (ambient_gl f a).symm

private theorem spherical_scalar (s : ℂ) (c : ℂˣ) (g : CGL) :
    KPContHolomorphicKGeneration.complexSpherical s (Matrix.GeneralLinearGroup.scalar (Fin 2) c * g) =
      KPContHolomorphicKGeneration.complexSpherical s g := by
  rw [← complex_spherical_twist, ← complex_spherical_twist,
    KPContFlatLogNormSmooth.complexMatrixLogNorm_scalar,
    KPCplxPrincipalSeriesCharts.central_invariance]

private theorem right_scalar (f : CGL → ℂ) (X : Mat)
    (hf : ∀ (c : ℂˣ) (g : CGL), f (Matrix.GeneralLinearGroup.scalar (Fin 2) c * g) = f g)
    (hs : ContDiffOn ℝ (⊤ : ℕ∞) (ambient f) {g | g.det ≠ 0})
    (c : ℂˣ) (g : CGL) :
    KPContHolomorphicKGeneration.rightLieFunction X f (Matrix.GeneralLinearGroup.scalar (Fin 2) c * g) =
      KPContHolomorphicKGeneration.rightLieFunction X f g := by
  let L : Mat →L[ℝ] Mat := ((c : ℂ) • (ContinuousLinearMap.id ℂ Mat)).restrictScalars ℝ
  have hco : ambient f ∘ L = ambient f := funext (ambient_scalar f hf c)
  have hg : DifferentiableAt ℝ (ambient f) (g : Mat) :=
    (hs.contDiffAt ((isOpen_ne.preimage (by fun_prop : Continuous (fun g : Mat => g.det))).mem_nhds
      (Matrix.GeneralLinearGroup.det_ne_zero g))).differentiableAt (by simp)
  have hcg : DifferentiableAt ℝ (ambient f) (L (g : Mat)) := by
    apply (hs.contDiffAt ((isOpen_ne.preimage (by fun_prop : Continuous (fun g : Mat => g.det))).mem_nhds _)).differentiableAt (by simp)
    change ((c : ℂ) • (g : Mat)).det ≠ 0
    rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero c)) (Matrix.GeneralLinearGroup.det_ne_zero g)
  have he := (hcg.hasFDerivAt.comp (g : Mat) L.hasFDerivAt).fderiv
  rw [hco] at he
  have hx := congrArg (fun D : Mat →L[ℝ] ℂ => D ((g : Mat)*X)) he
  unfold KPContHolomorphicKGeneration.rightLieFunction
  have hmat : ((Matrix.GeneralLinearGroup.scalar (Fin 2) c * g : CGL) : Mat) = L (g : Mat) := by
    ext i j
    simp [L, Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_scalar,
      Matrix.scalar_apply, Matrix.diagonal_mul]
  rw [hmat]
  change fderiv ℝ (ambient f) (L (g : Mat)) (L (g : Mat) * X) = _
  have hLX : L (g : Mat) * X = L ((g : Mat) * X) := smul_mul_assoc (c : ℂ) (g : Mat) X
  rw [hLX]
  exact hx.symm

private theorem spherical_word_scalar (W : KPContHolomorphicKGeneration.RealLieWord)
    (s : ℂ) (c : ℂˣ) (g : CGL) :
    KPContHolomorphicKGeneration.complexSphericalWord W s (Matrix.GeneralLinearGroup.scalar (Fin 2) c * g) =
      KPContHolomorphicKGeneration.complexSphericalWord W s g := by
  induction W generalizing c g with
  | nil => exact spherical_scalar s c g
  | cons X W ih =>
    exact right_scalar _ X ih (spherical_word_matrix_smooth W s) c g

private theorem central_derivative_zero (f : CGL → ℂ)
    (hf : ∀ (c : ℂˣ) (g : CGL), f (Matrix.GeneralLinearGroup.scalar (Fin 2) c * g) = f g)
    (hs : ContDiffOn ℝ (⊤ : ℕ∞) (ambient f) {g | g.det ≠ 0}) (z : ℂ) (g : CGL) :
    fderiv ℝ (ambient f) (g : Mat) (z • (g : Mat)) = 0 := by
  have hg : DifferentiableAt ℝ (ambient f) (g : Mat) :=
    (hs.contDiffAt ((isOpen_ne.preimage (by fun_prop : Continuous (fun g : Mat => g.det))).mem_nhds
      (Matrix.GeneralLinearGroup.det_ne_zero g))).differentiableAt (by simp)
  have hp : HasDerivAt (fun t : ℝ => (1 + (t : ℂ)*z) • (g : Mat)) (z • (g : Mat)) 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    apply hasDerivAt_pi.mpr
    intro j
    simpa only [Matrix.smul_apply, smul_eq_mul, Complex.ofRealCLM_apply, Complex.ofReal_one,
      zero_mul, add_zero, one_mul] using
      (((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const z).const_add 1).mul_const ((g : Mat) i j)
  have hne : ∀ᶠ t : ℝ in nhds 0, 1 + (t : ℂ)*z ≠ 0 := by
    exact (by fun_prop : Continuous (fun t : ℝ => 1 + (t : ℂ)*z)).continuousAt.eventually_ne (by simp)
  have he : (fun t : ℝ => ambient f ((1 + (t : ℂ)*z) • (g : Mat))) =ᶠ[nhds 0] fun _ => ambient f (g : Mat) := by
    filter_upwards [hne] with t ht
    exact ambient_scalar f hf (Units.mk0 _ ht) (g : Mat)
  have hd := hg.hasFDerivAt.comp_hasDerivAt_of_eq 0 hp (by simp)
  have hz := hd.congr_of_eventuallyEq he.symm
  exact hz.unique (hasDerivAt_const 0 (ambient f (g : Mat)))

private theorem right_six (X : Mat) (W : KPContHolomorphicKGeneration.RealLieWord) (s : ℂ) (g : CGL) :
    KPContHolomorphicKGeneration.rightLieFunction X (KPContHolomorphicKGeneration.complexSphericalWord W s) g =
      ∑ i : Fin 3, ∑ j : Fin 2,
        ((if j = 0 then (tracelessCoordinates X i).re else (tracelessCoordinates X i).im) : ℂ) *
          KPContHolomorphicKGeneration.rightLieFunction (slotLieMatrix i j)
            (KPContHolomorphicKGeneration.complexSphericalWord W s) g := by
  unfold KPContHolomorphicKGeneration.rightLieFunction
  let D := fderiv ℝ (ambient (KPContHolomorphicKGeneration.complexSphericalWord W s)) (g : Mat)
  change D ((g : Mat)*X) = _
  conv_lhs => rw [matrix_six_real_decomposition X]
  rw [mul_add, Finset.mul_sum]
  simp_rw [Finset.mul_sum, mul_smul_comm]
  rw [D.map_add]
  have hcentral : D (((X 0 0 + X 1 1)/2) • (g : Mat)) = 0 :=
    central_derivative_zero _ (spherical_word_scalar W s) (spherical_word_matrix_smooth W s) _ g
  simp only [mul_one, hcentral, zero_add]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [map_smul]
  simp only [Complex.real_smul, smul_eq_mul, apply_ite, Complex.ofReal_re, Complex.ofReal_im]
  rfl

private theorem word_differentiable (W : KPContHolomorphicKGeneration.RealLieWord) (s : ℂ) (g : CGL) :
    DifferentiableAt ℝ (ambient (KPContHolomorphicKGeneration.complexSphericalWord W s)) (g : Mat) :=
  ((spherical_word_matrix_smooth W s).contDiffAt
    ((isOpen_ne.preimage (by fun_prop : Continuous (fun g : Mat => g.det))).mem_nhds
      (Matrix.GeneralLinearGroup.det_ne_zero g))).differentiableAt (by simp)

private theorem derivative_word_sum (X : Mat) (W : KPContHolomorphicKGeneration.RealLieWord)
    {n : ℕ} (r : Fin n → List (Fin 3 × Fin 2)) (c : Fin n → ℂ)
    (he : ∀ s g, KPContHolomorphicKGeneration.complexSphericalWord W s g =
      ∑ j, c j * KPContHolomorphicKGeneration.complexSphericalWord
        ((r j).map (fun ij => slotLieMatrix ij.1 ij.2)) s g) (s : ℂ) (g : CGL) :
    KPContHolomorphicKGeneration.rightLieFunction X (KPContHolomorphicKGeneration.complexSphericalWord W s) g =
      ∑ j, c j * KPContHolomorphicKGeneration.rightLieFunction X
        (KPContHolomorphicKGeneration.complexSphericalWord ((r j).map (fun ij => slotLieMatrix ij.1 ij.2)) s) g := by
  have hfun : ambient (KPContHolomorphicKGeneration.complexSphericalWord W s) =
      fun a : Mat => ∑ j, c j * ambient (KPContHolomorphicKGeneration.complexSphericalWord
        ((r j).map (fun ij => slotLieMatrix ij.1 ij.2)) s) a := by
    funext a
    by_cases ha : a.det ≠ 0
    · let ga := Matrix.GeneralLinearGroup.mkOfDetNeZero a ha
      simpa only [ambient, KPCplxPrincipalSeriesCharts.matrixFunction, dite_eq_left ha] using he s ga
    · simp [ambient, KPCplxPrincipalSeriesCharts.matrixFunction, ha]
  unfold KPContHolomorphicKGeneration.rightLieFunction
  change fderiv ℝ (ambient (KPContHolomorphicKGeneration.complexSphericalWord W s)) (g : Mat) _ = _
  rw [hfun]
  have hdiff := (HasFDerivAt.fun_sum (u := Finset.univ) (fun j hj =>
    ((word_differentiable ((r j).map (fun ij => slotLieMatrix ij.1 ij.2)) s g).hasFDerivAt.const_mul (c j))))
  have hd := congrArg (fun D : Mat →L[ℝ] ℂ => D ((g : Mat)*X)) hdiff.fderiv
  refine hd.trans ?_
  change (∑ j : Fin n, c j • fderiv ℝ (ambient (KPContHolomorphicKGeneration.complexSphericalWord
    ((r j).map (fun ij => slotLieMatrix ij.1 ij.2)) s)) (g : Mat)) ((g : Mat)*X) = _
  rw [ContinuousLinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro j hj
  rw [ContinuousLinearMap.smul_apply]
  rfl

theorem complex_spherical_word_six_real_expansion
    (W : KPContHolomorphicKGeneration.RealLieWord) :
    ∃ (n : ℕ) (r : Fin n → List (Fin 3 × Fin 2)) (c : Fin n → ℂ),
      ∀ (s : ℂ) (g : KPCplxCharacterHaar.ComplexGL2),
        KPContHolomorphicKGeneration.complexSphericalWord W s g =
          ∑ j, c j * KPContHolomorphicKGeneration.complexSphericalWord
            ((r j).map (fun ij => slotLieMatrix ij.1 ij.2)) s g := by
  induction W with
  | nil =>
    refine ⟨1, fun _ => [], fun _ => 1, ?_⟩
    intro s g
    simp [KPContHolomorphicKGeneration.complexSphericalWord]
  | cons X W ih =>
    obtain ⟨n,r,c,he⟩ := ih
    let idx : Type := Fin 3 × Fin 2 × Fin n
    let e := Fintype.equivFin idx
    let rr : idx → List (Fin 3 × Fin 2) := fun k => (k.1,k.2.1) :: r k.2.2
    let cc : idx → ℂ := fun k =>
      ((if k.2.1 = 0 then (tracelessCoordinates X k.1).re else
        (tracelessCoordinates X k.1).im) : ℂ)*c k.2.2
    refine ⟨Fintype.card idx, fun k => rr (e.symm k), fun k => cc (e.symm k), ?_⟩
    intro s g
    change KPContHolomorphicKGeneration.rightLieFunction X
      (KPContHolomorphicKGeneration.complexSphericalWord W s) g = _
    rw [right_six X W s g]
    simp_rw [derivative_word_sum _ W r c he s g, Finset.mul_sum]
    have hsum : (∑ k : idx, cc k * KPContHolomorphicKGeneration.complexSphericalWord
        ((rr k).map (fun ij => slotLieMatrix ij.1 ij.2)) s g) =
        ∑ i : Fin 3, ∑ j : Fin 2, ∑ k : Fin n,
          ((if j = 0 then (tracelessCoordinates X i).re else (tracelessCoordinates X i).im) : ℂ) *
            c k * KPContHolomorphicKGeneration.rightLieFunction (slotLieMatrix i j)
              (KPContHolomorphicKGeneration.complexSphericalWord
                ((r k).map (fun ij => slotLieMatrix ij.1 ij.2)) s) g := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Fintype.sum_prod_type]
      rfl
    simp_rw [← mul_assoc]
    rw [← hsum]
    exact (Equiv.sum_comp e.symm _).symm

end DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualRaisingGeometry

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.RightWords.SupportLocality
section








noncomputable section
open scoped Classical NumberField Topology
open Filter
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.CanonicalWholeCoreNative.SourceInverse.IncomingLocality
open KPContActualSphericalRightFieldIdentification
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
local notation "G" => KPSmoothLocalQuotientCharts.ActualCover F ζ hζ

open KPSmoothAutomorphicEvaluation.AmbientApproximation.OrbitSmoothing.Reconstruction.LocalSobolev.Scalar.CoordinateSource

private theorem actual_ray_tendsto (b : Fin (groupDimension F)) (g : G) :
    Tendsto (fun t : ℝ => g * KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
      (KPSmoothLocalQuotientCharts.matrixExp F (t • Pi.single (lieEnumeration F b) 1)))
      (𝓝 0) (𝓝 g) := by
  simp_rw [actual_frame_ray_eq_flow F]
  have hc : Continuous (fun t : ℝ => g * KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
      (KPSmoothActualFlowData.flow F (actualBasisReindex F (lieEnumeration F b)) t)) :=
    continuous_const.mul
      ((KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.2.1.comp
        (KPSmoothActualFlowData.flow_properties F _).2.2)
  simpa only [ContinuousAt, (KPSmoothActualFlowData.flow_properties F _).1,
    (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).1, mul_one] using
    hc.continuousAt (x := (0 : ℝ))

theorem actualRight_germ_congr (b : Fin (groupDimension F))
    {f h : G → ℂ} {g : G} (he : f =ᶠ[𝓝 g] h) :
    actualRight F ζ hζ b f g = actualRight F ζ hζ b h g := by
  exact (he.comp_tendsto (actual_ray_tendsto b g)).deriv_eq

theorem actualRightWord_germ_congr (w : List (Fin (groupDimension F)))
    {f h : G → ℂ} {g : G} (he : f =ᶠ[𝓝 g] h) :
    actualRightWord F ζ hζ w f =ᶠ[𝓝 g] actualRightWord F ζ hζ w h := by
  induction w with
  | nil => exact he
  | cons b w ih =>
    filter_upwards [ih.eventuallyEq_nhds] with a ha
    exact actualRight_germ_congr b ha

private theorem six_ray_tendsto (b : KPSmoothActualFlowData.B F) (g : G) :
    Tendsto (fun t : ℝ => g * KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
      (KPSmoothActualFlowData.flow F b t)) (𝓝 0) (𝓝 g) := by
  have hc : Continuous (fun t : ℝ => g * KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
      (KPSmoothActualFlowData.flow F b t)) := continuous_const.mul
    ((KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.2.1.comp
      (KPSmoothActualFlowData.flow_properties F b).2.2)
  simpa only [ContinuousAt, (KPSmoothActualFlowData.flow_properties F b).1,
    (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).1, mul_one] using hc.continuousAt (x := (0 : ℝ))

theorem rightDerivative_germ_congr (b : KPSmoothActualFlowData.B F)
    {f h : G → ℂ} {g : G} (he : f =ᶠ[𝓝 g] h) :
    KPMsGreenFlux.rightDerivative F ζ hζ b.1 b.2 f g =
      KPMsGreenFlux.rightDerivative F ζ hζ b.1 b.2 h g :=
  (he.comp_tendsto (six_ray_tendsto b g)).deriv_eq

private theorem rightDerivative_germ (b : KPSmoothActualFlowData.B F)
    {f h : G → ℂ} {g : G} (he : f =ᶠ[𝓝 g] h) :
    KPMsGreenFlux.rightDerivative F ζ hζ b.1 b.2 f =ᶠ[𝓝 g]
      KPMsGreenFlux.rightDerivative F ζ hζ b.1 b.2 h := by
  filter_upwards [he.eventuallyEq_nhds] with a ha
  exact rightDerivative_germ_congr b ha

theorem casimir_germ_congr {f h : G → ℂ} {g : G} (he : f =ᶠ[𝓝 g] h) :
    KPMsGreenFlux.casimir F ζ hζ f g = KPMsGreenFlux.casimir F ζ hζ h g := by
  have hd (v : NumberField.InfinitePlace F) (i j : Fin 6) :=
    rightDerivative_germ_congr (v,i) (rightDerivative_germ (v,j) he)
  simp only [KPMsGreenFlux.casimir, hd]

theorem actualRightWord_zero_of_zero_germ (w : List (Fin (groupDimension F)))
    {f : G → ℂ} {g : G} (he : f =ᶠ[𝓝 g] (0 : G → ℂ)) :
    actualRightWord F ζ hζ w f g = 0 := by
  have hz : actualRightWord F ζ hζ w (0 : G → ℂ) = 0 := by
    induction w with
    | nil => rfl
    | cons b w ih =>
      rw [actualRightWord, ih]
      funext a
      change deriv (fun _ : ℝ => (0 : ℂ)) 0 = 0
      exact deriv_const _ _
  simpa only [hz, Pi.zero_apply] using (actualRightWord_germ_congr w he).eq_of_nhds

end DedekindZetaZeroFree.KPGlobalResidualConstruction.CanonicalWholeCoreNative.SourceInverse.IncomingLocality

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.ArchimedeanMatrixParametrization
section






noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Classical NumberField Topology Manifold ContDiff Matrix.Norms.Elementwise
open Filter Topology
namespace DedekindZetaZeroFree.KPMsSameContinuationGreen.CanonicalSmoothBridge
open KPMsGreenFlux

private theorem smooth_arch_orbit
    {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
    [C : ChartedSpace (KPSmoothActualFlowData.LieCoordinates F) (KPSmoothActualFlowData.GInfinity F)]
    [L : LieGroup (𝓘(ℝ, KPSmoothActualFlowData.LieCoordinates F)) (⊤ : ℕ∞) (KPSmoothActualFlowData.GInfinity F)]
    (D : PartialDiffeomorph 𝓘(ℝ, KPSmoothActualFlowData.LieCoordinates F)
      𝓘(ℝ, KPSmoothActualFlowData.LieCoordinates F)
      (KPSmoothActualFlowData.LieCoordinates F) (KPSmoothActualFlowData.GInfinity F) (⊤ : ℕ∞))
    (h0 : (0 : KPSmoothActualFlowData.LieCoordinates F) ∈ D.source)
    (hD : ∀ a ∈ D.source, D a = KPSmoothActualFlowData.exponential F a)
    (hz : KPSmoothActualFlowData.exponential F 0 = 1)
    (u : Cover F ζ hζ → ℂ) (hu : Smooth F ζ hζ u) (g : Cover F ζ hζ) :
    ContMDiff 𝓘(ℝ, KPSmoothActualFlowData.LieCoordinates F) 𝓘(ℝ, ℂ) (⊤ : ℕ∞)
      (fun a => u (g * KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a)) := by
  intro a
  let E := D.toOpenPartialHomeomorph
  let q : KPSmoothActualFlowData.GInfinity F → ℂ :=
    fun b => u (g * KPSmoothActualFlowData.archimedeanInsertion F ζ hζ b)
  let φ : KPSmoothActualFlowData.LieCoordinates F → ℂ :=
    fun v => q (a * KPSmoothActualFlowData.exponential F v)
  have hφ : ContDiff ℝ (⊤ : ℕ∞) φ := by
    convert hu.2 (g * KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a) using 1
    funext v
    dsimp [φ, q]
    rw [(KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.1, mul_assoc]
  have h1 : E 0 = (1 : KPSmoothActualFlowData.GInfinity F) :=
    (hD 0 h0).trans hz
  have hi : ContMDiffAt 𝓘(ℝ, KPSmoothActualFlowData.LieCoordinates F)
      𝓘(ℝ, KPSmoothActualFlowData.LieCoordinates F) (⊤ : ℕ∞) E.symm
      (1 : KPSmoothActualFlowData.GInfinity F) := by
    exact h1 ▸ D.symm.contMDiffOn.contMDiffAt
      (E.open_target.mem_nhds (E.map_source h0))
  have hψ : ContMDiffAt 𝓘(ℝ, KPSmoothActualFlowData.LieCoordinates F)
      𝓘(ℝ, KPSmoothActualFlowData.LieCoordinates F) (⊤ : ℕ∞)
      (fun b : KPSmoothActualFlowData.GInfinity F => E.symm (a⁻¹ * b)) a :=
    hi.comp_of_eq (contMDiffAt_const.mul contMDiffAt_id) (inv_mul_cancel a)
  have hh := hφ.contMDiff.contMDiffAt.comp a hψ
  apply hh.congr_of_eventuallyEq
  have hn : ∀ᶠ b in 𝓝 a, a⁻¹ * b ∈ E.target :=
    (show ContinuousAt (fun b : KPSmoothActualFlowData.GInfinity F => a⁻¹ * b) a from
      continuousAt_const.mul continuousAt_id).preimage_mem_nhds (by
        change E.target ∈ 𝓝 (a⁻¹ * a)
        rw [inv_mul_cancel]
        exact E.open_target.mem_nhds (h1 ▸ E.map_source h0))
  filter_upwards [hn] with b hb
  dsimp [φ]
  rw [← hD _ (E.map_target hb)]
  change q b = q (a * E (E.symm (a⁻¹ * b)))
  rw [E.right_inv hb, ← mul_assoc, mul_inv_cancel, one_mul]

 def matrixClass (M : Matrix (Fin 2) (Fin 2) ℂ) : PGLComplex.Group :=
  Matrix.ProjGenLinGroup.mk (if h : M.det ≠ 0 then Matrix.GeneralLinearGroup.mkOfDetNeZero M h else 1)

open scoped Matrix.Norms.Operator in
private theorem matrixClass_continuousAt (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : M.det ≠ 0) :
    ContinuousAt matrixClass M := by
  apply (QuotientGroup.continuous_mk).continuousAt.comp
  apply (Units.isOpenEmbedding_val (R := Matrix (Fin 2) (Fin 2) ℂ)).isEmbedding.isInducing.continuousAt_iff.mpr
  apply ContinuousAt.congr_of_eventuallyEq continuousAt_id
  filter_upwards [(isOpen_ne_fun continuous_id.matrix_det continuous_const).mem_nhds hM] with N hN
  change (if h : N.det ≠ 0 then Matrix.GeneralLinearGroup.mkOfDetNeZero N h else 1).val = N
  change N.det ≠ 0 at hN
  rw [dite_eq_left hN]
  rfl

private theorem matrixClass_contMDiffAt
    {C : ChartedSpace PGLComplex.Coordinates PGLComplex.Group}
    (hC : ∀ g : PGLComplex.Group, chartAt PGLComplex.Coordinates g =
      ((PGLComplex.affineChart.trans (Homeomorph.mulLeft g).toOpenPartialHomeomorph).symm))
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (M : V → Matrix (Fin 2) (Fin 2) ℂ) (x : V)
    (hM : ContDiffAt ℝ (⊤ : ℕ∞) M x) (hx : (M x).det ≠ 0) :
    ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, PGLComplex.Coordinates) (⊤ : ℕ∞)
      (fun y => matrixClass (M y)) x := by
  have hc := (matrixClass_continuousAt (M x) hx).comp hM.continuousAt
  apply contMDiffAt_iff.mpr
  refine ⟨hc, ?_⟩
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.comp_id,
    extChartAt_coe, modelWithCornersSelf_coe, Function.id_comp]
  rw [hC]
  let g := matrixClass (M x)
  let m := g.out⁻¹
  have hmg : Matrix.ProjGenLinGroup.mk m = g⁻¹ := by
    rw [map_inv]; exact congrArg Inv.inv (Quotient.out_eq g)
  simp only [Function.comp_def, PartialEquiv.refl_symm, PartialEquiv.refl_coe, Set.range_id]
  change ContDiffWithinAt ℝ (⊤ : ℕ∞)
    (fun y => PGLComplex.affineChart.symm (g⁻¹ * matrixClass (M y))) Set.univ x
  have hn : ∀ᶠ y in 𝓝 x, (M y).det ≠ 0 :=
    hM.continuousAt.preimage_mem_nhds
      ((isOpen_ne_fun continuous_id.matrix_det continuous_const).mem_nhds hx)
  have ht : ∀ᶠ y in 𝓝 x, g⁻¹ * matrixClass (M y) ∈ PGLComplex.affineTarget := by
    have hopen : IsOpen PGLComplex.affineTarget := by
      rw [← PGLComplex.affineChart_target]; exact PGLComplex.affineChart.open_target
    exact (continuousAt_const.mul hc).preimage_mem_nhds (by
      simpa [g] using hopen.mem_nhds PGLComplex.one_mem_affineTarget)
  have he : (fun y => PGLComplex.affineChart.symm (g⁻¹ * matrixClass (M y))) =ᶠ[𝓝 x]
      (fun y => PGLComplex.matrixRatios (m.val * M y)) := by
    filter_upwards [hn, ht] with y hy hyt
    rw [PGLComplex.affineChart_symm_apply _ hyt]
    have hmk : g⁻¹ * matrixClass (M y) =
        Matrix.ProjGenLinGroup.mk (m * Matrix.GeneralLinearGroup.mkOfDetNeZero (M y) hy) := by
      rw [map_mul, hmg]; simp [matrixClass, hy]
    rw [hmk, PGLComplex.matrixRatios_mk]
    rfl
  have hd : (m.val * M x) 0 0 ≠ 0 := by
    have hmk : Matrix.ProjGenLinGroup.mk (m * Matrix.GeneralLinearGroup.mkOfDetNeZero (M x) hx) = 1 := by
      rw [map_mul, hmg]
      change g⁻¹ * Matrix.ProjGenLinGroup.mk _ = 1
      rw [show Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.mkOfDetNeZero (M x) hx) = g by simp [g, matrixClass, hx]]
      exact inv_mul_cancel g
    have hh := PGLComplex.mk_mem_affineTarget_iff (m * Matrix.GeneralLinearGroup.mkOfDetNeZero (M x) hx)
    exact hh.mp (hmk ▸ PGLComplex.one_mem_affineTarget)
  apply ContDiffAt.contDiffWithinAt
  apply ContDiffAt.congr_of_eventuallyEq _ he
  have hmul : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => m.val * M y) x := by
    apply contDiffAt_pi.mpr
    intro i
    apply contDiffAt_pi.mpr
    intro j
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    exact (contDiffAt_const.mul (contDiffAt_pi.mp (contDiffAt_pi.mp hM 0) j)).add
      (contDiffAt_const.mul (contDiffAt_pi.mp (contDiffAt_pi.mp hM 1) j))
  exact (PGLComplex.contDiffAt_matrixRatios _ hd).comp x hmul

 theorem smooth_matrix_parametrization
    {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (u : Cover F ζ hζ → ℂ) (hu : Smooth F ζ hζ u) (g : Cover F ζ hζ)
    (M : V → NumberField.InfinitePlace F → Matrix (Fin 2) (Fin 2) ℂ) (x : V)
    (hM : ContDiffAt ℝ (⊤ : ℕ∞) M x) (hx : ∀ w, (M x w).det ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞)
      (fun y => u (g * KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (fun w => matrixClass (M y w)))) x := by
  obtain ⟨C, L, hC⟩ := PGLComplex.affine_lie_structure
  letI := C
  letI := L
  obtain ⟨D, hD, _, _⟩ := PGLComplex.single_lie_exponential_data hC
  let CP := PGLComplex.productAffineChartedSpace (NumberField.InfinitePlace F) (C := C)
  letI := CP
  let LP := PGLComplex.productAffineLieGroup (NumberField.InfinitePlace F) (C := C)
  letI := LP
  let EP := PGLComplex.productExponentialDiffeomorph (NumberField.InfinitePlace F) D
  have h0 : (0 : KPSmoothActualFlowData.LieCoordinates F) ∈ EP.source := by
    refine ⟨Set.mem_univ _, ?_⟩
    intro w hw
    simpa using D.zero_mem_source
  have he (a : KPSmoothActualFlowData.LieCoordinates F) (ha : a ∈ EP.source) :
      EP a = KPSmoothActualFlowData.exponential F a := by
    funext w
    change D.exponentialChart ((PGLComplex.productCoordinatesFlatten (NumberField.InfinitePlace F)).symm a w) = _
    have hw : (PGLComplex.productCoordinatesFlatten (NumberField.InfinitePlace F)).symm a w ∈ D.exponentialChart.source :=
      ha.2 w (Set.mem_univ w)
    rw [D.chart_eq_exponential _ hw, hD]
    rfl
  have hz : KPSmoothActualFlowData.exponential F 0 = 1 := by
    change PGLComplex.productExponential (NumberField.InfinitePlace F) 0 = 1
    exact PGLComplex.productExponential_zero _
  have ho := smooth_arch_orbit EP h0 he hz u hu g
  have hm : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, KPSmoothActualFlowData.LieCoordinates F)
      (⊤ : ℕ∞) (fun y => fun w => matrixClass (M y w)) x := by
    have hi (w : NumberField.InfinitePlace F) :=
      matrixClass_contMDiffAt hC (fun y => M y w) x (contDiffAt_pi.mp hM w) (hx w)
    apply contMDiffAt_iff.mpr
    refine ⟨continuousAt_pi.mpr (fun w => (hi w).continuousAt), ?_⟩
    have hc (w : NumberField.InfinitePlace F) := (contMDiffAt_iff.mp (hi w)).2
    simp only [extChartAt_coe, modelWithCornersSelf_coe, Function.id_comp] at hc ⊢
    change ContDiffWithinAt ℝ (⊤ : ℕ∞)
      (fun a => PGLComplex.productCoordinatesFlatten (NumberField.InfinitePlace F)
        (fun w => chartAt PGLComplex.Coordinates (matrixClass (M x w))
          (matrixClass (M ((extChartAt 𝓘(ℝ, V) x).symm a) w)))) _ _
    apply (PGLComplex.productCoordinatesFlatten (NumberField.InfinitePlace F)).contDiff.contDiffAt.comp_contDiffWithinAt
    exact contDiffWithinAt_pi.mpr hc
  exact (ho.contMDiffAt.comp x hm).contDiffAt

 def rightPolynomial {ι : Type*} (x : ι → Fin 3 → ℂ) : ι → Matrix (Fin 2) (Fin 2) ℂ :=
  fun w => !![x w 1 + x w 0 * x w 2, x w 0; x w 2, 1]

 theorem rightPolynomial_smooth {ι : Type*} [Fintype ι] :
    ContDiff ℝ (⊤ : ℕ∞) (rightPolynomial (ι := ι)) := by
  apply contDiff_pi.mpr
  intro w
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  fin_cases i <;> fin_cases j
  · change ContDiff ℝ (⊤ : ℕ∞) (fun x : ι → Fin 3 → ℂ => x w 1 + x w 0 * x w 2)
    fun_prop
  · change ContDiff ℝ (⊤ : ℕ∞) (fun x : ι → Fin 3 → ℂ => x w 0)
    fun_prop
  · change ContDiff ℝ (⊤ : ℕ∞) (fun x : ι → Fin 3 → ℂ => x w 2)
    fun_prop
  · change ContDiff ℝ (⊤ : ℕ∞) (fun _ : ι → Fin 3 → ℂ => (1 : ℂ))
    fun_prop

 theorem rightPolynomial_det {ι : Type*} (x : ι → Fin 3 → ℂ) (w : ι) :
    (rightPolynomial x w).det = x w 1 := by
  simp [rightPolynomial, Matrix.det_fin_two]

end DedekindZetaZeroFree.KPMsSameContinuationGreen.CanonicalSmoothBridge

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.FiniteLevelChartRegularity
section








noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Classical NumberField Topology Matrix.Norms.Elementwise
namespace DedekindZetaZeroFree.KPMsSameContinuationGreen.CanonicalFiniteLevelSmooth
open KPMsGreenFlux
open _root_.DedekindZetaZeroFree.KPMsSameContinuationGreen.CanonicalSmoothBridge renaming matrixClass → matrixClass
open _root_.DedekindZetaZeroFree.KPMsSameContinuationGreen.CanonicalSmoothBridge renaming smooth_matrix_parametrization → smooth_matrix_parametrization
open _root_.DedekindZetaZeroFree.KPMsSameContinuationGreen.CanonicalSmoothBridge renaming rightPolynomial → rightPolynomial
open _root_.DedekindZetaZeroFree.KPMsSameContinuationGreen.CanonicalSmoothBridge renaming rightPolynomial_smooth → rightPolynomial_smooth
open _root_.DedekindZetaZeroFree.KPMsSameContinuationGreen.CanonicalSmoothBridge renaming rightPolynomial_det → rightPolynomial_det

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}

private theorem native_chart_contDiffOn
    (u : Cover F ζ hζ → ℂ) (hu : Smooth F ζ hζ u) (g : Cover F ζ hζ) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => u (g * KPGlobalResidualConstruction.archChart F ζ hζ x))
      (KPGlobalResidualConstruction.archDomain F) := by
  intro x hx
  have hdet : ∀ w, (rightPolynomial x w).det ≠ 0 := by
    intro w
    rw [rightPolynomial_det]
    exact hx w
  have hd := smooth_matrix_parametrization u hu g rightPolynomial x
    rightPolynomial_smooth.contDiffAt hdet
  apply hd.contDiffWithinAt.congr_of_eventuallyEq_of_mem
  · filter_upwards [self_mem_nhdsWithin] with y hy
    congr 2
    rw [KPLiteralChamber.right_insertion F ζ hζ y]
    congr 1
    funext w
    have hyw : (rightPolynomial y w).det ≠ 0 := by
      rw [rightPolynomial_det]
      exact hy w
    simp only [matrixClass, dite_eq_left hyw]
    congr 1
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    change (KPLiteralChamber.rightMatrix (y w)).val i j = rightPolynomial y w i j
    rw [KPLiteralChamber.rightMatrix_val _ (hy w)]
    rfl
  · exact hx

 theorem upstairs_smooth_finiteLevel_rawSmooth
    (u : Cover F ζ hζ → ℂ) (hu : Smooth F ζ hζ u)
    (U : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
    (hU : ∀ g a, a ∈ KPGlobalTorusFunctionData.globalLevel F ζ hζ U → u (g * a) = u g) :
    KPLiteralRaw.Smooth F ζ hζ u := by
  exact ⟨hu.1, native_chart_contDiffOn u hu, U, hU⟩

end DedekindZetaZeroFree.KPMsSameContinuationGreen.CanonicalFiniteLevelSmooth

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.RankOne.ComplexProjectiveLogNorm
section






noncomputable section
open scoped Classical Matrix Matrix.Norms.Elementwise
namespace DedekindZetaZeroFree.HeightGeometry

def complexMatrixLogNorm (A : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  Real.log ((‖A.det‖ / (‖A 1 0‖ ^ 2 + ‖A 1 1‖ ^ 2)) ^ 2)
 def ratio (A : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  ‖A.det‖ / (‖A 1 0‖ ^ 2 + ‖A 1 1‖ ^ 2)
private lemma ratio_denom_pos (A : Matrix (Fin 2) (Fin 2) ℂ) (h : A.det ≠ 0) :
    0 < ‖A 1 0‖ ^ 2 + ‖A 1 1‖ ^ 2 := by
  have hr : A 1 0 ≠ 0 ∨ A 1 1 ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h (by rw [Matrix.det_fin_two]; simp [hc.1, hc.2])
  rcases hr with h0 | h1
  · have : 0 < ‖A 1 0‖ := norm_pos_iff.mpr h0
    nlinarith [sq_nonneg ‖A 1 1‖, sq_nonneg ‖A 1 0‖]
  · have : 0 < ‖A 1 1‖ := norm_pos_iff.mpr h1
    nlinarith [sq_nonneg ‖A 1 1‖, sq_nonneg ‖A 1 0‖]
private lemma ratio_pos (A : Matrix (Fin 2) (Fin 2) ℂ) (h : A.det ≠ 0) : 0 < ratio A :=
  div_pos (norm_pos_iff.mpr h) (ratio_denom_pos A h)
private lemma ratio_mul_scalar (c : ℂ) (hc : c ≠ 0) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ratio (A * Matrix.scalar (Fin 2) c) = ratio A := by
  have hc2 : ‖c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hc)
  have hent : ∀ i j, (A * Matrix.scalar (Fin 2) c) i j = A i j * c := by
    intro i j
    rw [Matrix.scalar_apply, Matrix.mul_diagonal]
  have hdet : (A * Matrix.scalar (Fin 2) c).det = A.det * c ^ 2 := by
    rw [Matrix.det_fin_two, Matrix.det_fin_two, hent 0 0, hent 0 1, hent 1 0, hent 1 1]
    ring
  have hnum : ‖(A * Matrix.scalar (Fin 2) c).det‖ = ‖A.det‖ * ‖c‖ ^ 2 := by
    rw [hdet, norm_mul, norm_pow]
  have hden : ‖(A * Matrix.scalar (Fin 2) c) 1 0‖ ^ 2 +
      ‖(A * Matrix.scalar (Fin 2) c) 1 1‖ ^ 2 =
      (‖A 1 0‖ ^ 2 + ‖A 1 1‖ ^ 2) * ‖c‖ ^ 2 := by
    rw [hent 1 0, hent 1 1, norm_mul, norm_mul]; ring
  unfold ratio
  rw [hnum, hden, mul_comm (‖A.det‖) (‖c‖ ^ 2),
    mul_comm (‖A 1 0‖ ^ 2 + ‖A 1 1‖ ^ 2) (‖c‖ ^ 2)]
  exact mul_div_mul_left _ _ hc2

theorem complexMatrixLogNorm_eq_of_mk_eq
    (A B : Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (h : Matrix.ProjGenLinGroup.mk A = Matrix.ProjGenLinGroup.mk B) :
    complexMatrixLogNorm (A : Matrix (Fin 2) (Fin 2) ℂ) =
      complexMatrixLogNorm (B : Matrix (Fin 2) (Fin 2) ℂ) := by
  obtain ⟨u, hu⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp h
  have hcoe : (B : Matrix (Fin 2) (Fin 2) ℂ) =
      (A : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.scalar (Fin 2) (u : ℂ) := by
    rw [← hu, Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_scalar]
  change Real.log ((ratio _) ^ 2) = Real.log ((ratio _) ^ 2)
  rw [hcoe, ratio_mul_scalar _ (Units.ne_zero u) _]

def complexProjectiveLogNorm (a : Matrix.ProjGenLinGroup (Fin 2) ℂ) : ℝ :=
  complexMatrixLogNorm (a.out : Matrix (Fin 2) (Fin 2) ℂ)
theorem complexProjectiveLogNorm_mk (A : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
    complexProjectiveLogNorm (Matrix.ProjGenLinGroup.mk A) =
      complexMatrixLogNorm (A : Matrix (Fin 2) (Fin 2) ℂ) := by
  unfold complexProjectiveLogNorm
  exact complexMatrixLogNorm_eq_of_mk_eq _ _ (Quotient.out_eq _)

theorem complexMatrixLogNorm_contDiffOn :
    ContDiffOn ℝ ⊤ complexMatrixLogNorm
      {A : Matrix (Fin 2) (Fin 2) ℂ | A.det ≠ 0} := by
  have hdet : ContDiff ℝ ⊤ (fun A : Matrix (Fin 2) (Fin 2) ℂ => A.det) := by
    have h : (fun A : Matrix (Fin 2) (Fin 2) ℂ => A.det) =
        fun A => A 0 0 * A 1 1 - A 0 1 * A 1 0 := by
      funext A; rw [Matrix.det_fin_two]
    rw [h]; fun_prop
  have hnum : ContDiffOn ℝ ⊤ (fun A : Matrix (Fin 2) (Fin 2) ℂ => ‖A.det‖)
      {A : Matrix (Fin 2) (Fin 2) ℂ | A.det ≠ 0} :=
    ContDiffOn.norm ℂ hdet.contDiffOn (fun A hA => hA)
  have hd0 : ContDiffOn ℝ ⊤ (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 1 0)
      {A : Matrix (Fin 2) (Fin 2) ℂ | A.det ≠ 0} := by fun_prop
  have hd1 : ContDiffOn ℝ ⊤ (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 1 1)
      {A : Matrix (Fin 2) (Fin 2) ℂ | A.det ≠ 0} := by fun_prop
  have hden : ContDiffOn ℝ ⊤
      (fun A : Matrix (Fin 2) (Fin 2) ℂ => ‖A 1 0‖ ^ 2 + ‖A 1 1‖ ^ 2)
      {A : Matrix (Fin 2) (Fin 2) ℂ | A.det ≠ 0} :=
    (ContDiffOn.norm_sq ℂ hd0).add (ContDiffOn.norm_sq ℂ hd1)
  have hratio : ContDiffOn ℝ ⊤ ratio
      {A : Matrix (Fin 2) (Fin 2) ℂ | A.det ≠ 0} :=
    hnum.div hden (fun A hA => ne_of_gt (ratio_denom_pos A hA))
  exact (hratio.pow 2).log (fun A hA => pow_ne_zero 2 (ne_of_gt (ratio_pos A hA)))
end DedekindZetaZeroFree.HeightGeometry

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.Height.IwasawaRegularity
section






noncomputable section
open scoped NumberField Classical BigOperators Matrix.Norms.Elementwise NNReal
open NumberField
namespace DedekindZetaZeroFree.HeightGeometry
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
local notation "G" => KPGlobalTorusFunctionData.G F ζ hζ
variable (D : KPGlobalTorusBorelTwistCompatibility.IwasawaData F ζ hζ)

def logModulus (g : G) : ℝ :=
  Real.log ((KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ D g : NNReal) : ℝ)

def finiteFactor (g : G) : G :=
  (PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ
    (PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ g))⁻¹ * g

private theorem finiteFactor_mem (g : G) :
    finiteFactor F ζ hζ g ∈ PGLComplex.AdelicSlicesRaw.finiteSubgroup F ζ hζ := by
  apply RepresentationTheory.ArchFiniteSplitting.arch_kernel_le_finite F ζ hζ
  change PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ (finiteFactor F ζ hζ g) = 1
  unfold finiteFactor
  rw [map_mul, map_inv, PGLComplex.AdelicSlicesRaw.archProjection_archimedeanInsertion]
  simp

private theorem logModulus_borel_mul
    (t : KPGlobalTorusFunctionData.E F ζ hζ) (x : KPAdeles F) (g : G) :
    logModulus F ζ hζ D ((t.val * KPGlobalTorusFunctionData.N F ζ hζ x) * g) =
      Real.log ((KPGlobalTorusFunctionData.delta F ζ hζ t : NNReal) : ℝ) + logModulus F ζ hζ D g := by
  unfold logModulus
  rw [KPGlobalTorusBorelTwistCompatibility.iwasawaNorm_borel_mul]
  simp only [Units.val_mul, NNReal.coe_mul]
  exact Real.log_mul (NNReal.coe_ne_zero.mpr (Units.ne_zero _))
    (NNReal.coe_ne_zero.mpr (Units.ne_zero _))

theorem logModulus_continuous : Continuous (logModulus F ζ hζ D) := by
  have h := KPMsResidualTailRestoration.OutgoingTailL2.CoordinateDescent.fullCusp_iwasawaNorm_continuous F ζ hζ D
  exact h.log (fun g => NNReal.coe_ne_zero.mpr (Units.ne_zero _))

variable (hSU : ∀ (w : InfinitePlace F) (k : KPCplxCharacterHaar.ComplexSU2),
  KPGlobalResidualConstruction.complexCompactLift F ζ hζ w k ∈ D.K)

include hSU in
private theorem compact_insertion_mem (u : InfinitePlace F → KPCplxCharacterHaar.ComplexSU2) :
    PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ
      (fun w => Matrix.ProjGenLinGroup.mk (KPCplxCharacterHaar.complexSU2Embedding (u w))) ∈ D.K := by
  rw [show PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ =
      KPSmoothActualFlowData.archimedeanInsertion F ζ hζ from rfl,
    (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.2.2.2]
  apply list_prod_mem
  intro k hk
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp hk
  exact hSU w (u w)

include hSU in

theorem logModulus_eq_arch_sum_add_finite (g : G) :
    logModulus F ζ hζ D g =
      (∑ w : InfinitePlace F, complexProjectiveLogNorm
        (PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ g w)) +
      logModulus F ζ hζ D (finiteFactor F ζ hζ g) := by
  let a := PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ g
  obtain ⟨y, x, u, hfac, hy⟩ := archimedean_factorization F ζ hζ a
  let k := PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ
    (fun w => Matrix.ProjGenLinGroup.mk (KPCplxCharacterHaar.complexSU2Embedding (u w)))
  have hk : k ∈ D.K := compact_insertion_mem F ζ hζ D hSU u
  have hc : Commute k (finiteFactor F ζ hζ g) :=
    RepresentationTheory.ArchFiniteSplitting.insertion_commutes_finite F ζ hζ _ ⟨_, finiteFactor_mem F ζ hζ g⟩
  have hg : g = ((KPGlobalTorusFunctionData.archDiagonalLift F ζ hζ
      (fun w => (y w : ℂ)) * KPGlobalTorusFunctionData.N F ζ hζ x) * finiteFactor F ζ hζ g) * k := by
    calc
      g = PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ a * finiteFactor F ζ hζ g := by
        dsimp [a, finiteFactor]; group
      _ = _ := by rw [hfac]; dsimp [k] at hc ⊢; rw [mul_assoc, hc.eq, ← mul_assoc]
  have hinv : logModulus F ζ hζ D g = logModulus F ζ hζ D
      ((KPGlobalTorusFunctionData.archDiagonalLift F ζ hζ (fun w => (y w : ℂ)) *
        KPGlobalTorusFunctionData.N F ζ hζ x) * finiteFactor F ζ hζ g) := by
    conv_lhs => rw [hg]
    unfold logModulus
    rw [KPGlobalTorusBorelTwistCompatibility.iwasawaNorm_right_compact F ζ hζ D _ ⟨k, hk⟩]
  rw [hinv]
  have hb := logModulus_borel_mul F ζ hζ D (KPGlobalTorusFunctionData.torusArchChart F ζ hζ
    (fun w => (y w : ℂ))) x (finiteFactor F ζ hζ g)
  change logModulus F ζ hζ D ((KPGlobalTorusFunctionData.archDiagonalLift F ζ hζ
    (fun w => (y w : ℂ)) * KPGlobalTorusFunctionData.N F ζ hζ x) * finiteFactor F ζ hζ g) = _ at hb
  rw [hb]
  congr 1
  rw [KPGlobalTorusBorelNormTwistTransport.AnalyticInputs.delta_chart_formula F ζ hζ _
    (fun w => (y w).ne_zero)]
  rw [Real.log_prod (fun w _ => pow_ne_zero 2 (norm_ne_zero_iff.mpr (y w).ne_zero))]
  apply Finset.sum_congr rfl
  intro w _
  unfold complexProjectiveLogNorm complexMatrixLogNorm
  rw [hy w]

theorem finiteFactor_right_chart (g : G) (z : KPGlobalResidualConstruction.ArchCoordinates F) :
    finiteFactor F ζ hζ (g * KPGlobalResidualConstruction.archChart F ζ hζ z) = finiteFactor F ζ hζ g := by
  let p := PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ
  let i := PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ
  let b := fun w => Matrix.ProjGenLinGroup.mk (KPLiteralChamber.rightMatrix (z w))
  have hm : ∀ u v : PGLComplex.AdelicSlicesRaw.ArchGroup F, i (u*v) = i u * i v :=
    (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.1
  have hc : Commute (i b) (finiteFactor F ζ hζ g) :=
    RepresentationTheory.ArchFiniteSplitting.insertion_commutes_finite F ζ hζ b ⟨_, finiteFactor_mem F ζ hζ g⟩
  have hχ : KPGlobalResidualConstruction.archChart F ζ hζ z = i b := KPLiteralChamber.right_insertion F ζ hζ z
  have hp : p (i b) = b := PGLComplex.AdelicSlicesRaw.archProjection_archimedeanInsertion F ζ hζ b
  change (i (p (g * KPGlobalResidualConstruction.archChart F ζ hζ z)))⁻¹ *
    (g * KPGlobalResidualConstruction.archChart F ζ hζ z) = _
  rw [hχ, map_mul, hp, hm]
  rw [mul_inv_rev, ← mul_assoc, mul_assoc (i b)⁻¹]
  change (i b)⁻¹ * finiteFactor F ζ hζ g * i b = finiteFactor F ζ hζ g
  rw [mul_assoc, ← hc.eq]
  group

include hSU in
set_option maxHeartbeats 800000 in

theorem logModulus_right_chart_smooth (g : G) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z => logModulus F ζ hζ D
      (g * KPGlobalResidualConstruction.archChart F ζ hζ z)) (KPGlobalResidualConstruction.archDomain F) := by
  let M : InfinitePlace F → Matrix.GeneralLinearGroup (Fin 2) ℂ :=
    fun w => (PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ g w).out
  let A : InfinitePlace F → KPGlobalResidualConstruction.ArchCoordinates F →
      Matrix.GeneralLinearGroup (Fin 2) ℂ := fun w z => M w * KPLiteralChamber.rightMatrix (z w)
  let B : InfinitePlace F → KPGlobalResidualConstruction.ArchCoordinates F → Matrix (Fin 2) (Fin 2) ℂ :=
    fun w z => (M w : Matrix (Fin 2) (Fin 2) ℂ) * !![z w 1 + z w 0*z w 2, z w 0; z w 2, 1]
  have hBA : ∀ w z, z ∈ KPGlobalResidualConstruction.archDomain F → B w z = (A w z : Matrix (Fin 2) (Fin 2) ℂ) := by
    intro w z hz
    dsimp [B, A]
    rw [KPLiteralChamber.rightMatrix_val _ (hz w)]
  have hA : ∀ z w, Matrix.ProjGenLinGroup.mk (A w z) =
      PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ (g * KPGlobalResidualConstruction.archChart F ζ hζ z) w := by
    intro z w
    rw [KPLiteralChamber.right_insertion]
    change Matrix.ProjGenLinGroup.mk (A w z) = PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ
      (g * PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ
        (fun w => Matrix.ProjGenLinGroup.mk (KPLiteralChamber.rightMatrix (z w)))) w
    rw [map_mul (PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ),
      PGLComplex.AdelicSlicesRaw.archProjection_archimedeanInsertion]
    dsimp [A, M]
    rw [map_mul]
    congr 1
    exact Quotient.out_eq _
  have hB : ∀ w, ContDiff ℝ (⊤ : ℕ∞) (B w) := by
    intro w
    apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro j
    fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply, Fin.sum_univ_two] <;> fun_prop
  have hl : ∀ w, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => complexMatrixLogNorm (B w z))
      (KPGlobalResidualConstruction.archDomain F) := by
    intro w
    apply (complexMatrixLogNorm_contDiffOn.of_le le_top).comp (hB w).contDiffOn
    intro z hz
    rw [Set.mem_setOf_eq, hBA w z hz]
    exact Matrix.GeneralLinearGroup.det_ne_zero (A w z)
  have hs : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => (∑ w : InfinitePlace F, complexMatrixLogNorm (B w z)) +
      logModulus F ζ hζ D (finiteFactor F ζ hζ g)) (KPGlobalResidualConstruction.archDomain F) :=
    (ContDiffOn.sum (fun w _ => hl w)).add contDiffOn_const
  apply hs.congr
  intro z hz
  rw [logModulus_eq_arch_sum_add_finite F ζ hζ D hSU, finiteFactor_right_chart]
  congr 1
  apply Finset.sum_congr rfl
  intro w _
  rw [hBA w z hz, ← hA z w, complexProjectiveLogNorm_mk]
end DedekindZetaZeroFree.HeightGeometry

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.RightTranslation
section






noncomputable section
open scoped NumberField Classical Topology
open NumberField MeasureTheory ValuativeRel

namespace DedekindZetaZeroFree.KPLiteralPeriod.NonzeroResidue
open KPLiteralRaw

variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

theorem smooth_right_translate (v : Functions F ζ hζ)
    (hv : Smooth F ζ hζ v) (a : G F ζ hζ) :
    Smooth F ζ hζ ((rightAction F ζ hζ) a v) := by
  rcases hv with ⟨hvcont, hvarch, U, hU⟩
  have hleft (g : G F ζ hζ) : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z => v (KPGlobalTorusBorelTwistCompatibility.groupArchChart F ζ hζ z * g))
      (KPGlobalTorusBorelTwistCompatibility.groupArchDomain F) := by
    apply contDiffOn_of_locally_contDiffOn
    intro z₀ hz₀
    obtain ⟨O, q, hO, hzO, hq, hqO, heq⟩ :=
      KPLiteralChamber.literal_group_chart_local_transition F ζ hζ g z₀ hz₀
    refine ⟨O, hO, hzO, ?_⟩
    have hc := (hvarch
      (KPGlobalTorusBorelTwistCompatibility.groupArchChart F ζ hζ z₀ * g)).comp hq hqO
    exact (hc.congr (fun z hz => congrArg v (heq z hz))).mono
      Set.inter_subset_right
  refine ⟨?_, ?_, ?_⟩
  · change Continuous (fun g => v (g * a))
    exact hvcont.comp (continuous_id.mul continuous_const)
  · intro g
    change ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => v ((g * KPGlobalResidualConstruction.archChart F ζ hζ x) * a))
      (KPGlobalResidualConstruction.archDomain F)
    apply contDiffOn_of_locally_contDiffOn
    intro x₀ hx₀
    obtain ⟨O, q, hO, hxO, hq, hqO, heq⟩ :=
      KPLiteralChamber.literal_right_to_left_chart_local_transition F ζ hζ g x₀ hx₀
    refine ⟨O, hO, hxO, ?_⟩
    have hc := (hleft ((g * KPGlobalResidualConstruction.archChart F ζ hζ x₀) * a)).comp
      hq hqO
    apply (hc.congr (fun x hx => ?_)).mono Set.inter_subset_right
    rw [heq x hx, mul_assoc]
    rfl
  · obtain ⟨V, hV⟩ :=
      KPGlobalTorusBorelTwistCompatibilityBorelInduction.UniformFiberLevel.exists_conjugate_finite_level
        F ζ hζ U a
    refine ⟨V, ?_⟩
    intro g u hu
    change v ((g * u) * a) = v (g * a)
    have h := hU (g * a) (a⁻¹ * u * a) (hV ⟨u, hu⟩)
    simpa only [mul_assoc, mul_inv_cancel_left] using h

end DedekindZetaZeroFree.KPLiteralPeriod.NonzeroResidue

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.FourierPeriodRegularity
section









noncomputable section
open scoped Classical NumberField Topology
open NumberField MeasureTheory Filter
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.SheetRescaling
open MomentSources KPGlobalResidualConstruction
open CanonicalComplexSmoothAction.TranslatedGenerators.NativeApproximation
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable {R : PrincipalMellin.ActualRecipe S η} {Q : AdmissibleFlatSources R}

theorem theta_quotient_joint_continuous (T : Realization R Q) (v : R.A.UnitQuotient) :
    Continuous (fun p : KPAdditiveQuotient F × Group R => T.theta v
      (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out p.1) * p.2)) := by
  letI : IsTopologicalGroup (Group R) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F R.A.zeta12 R.A.primitive_zeta12).2.2.1
  apply ((QuotientAddGroup.isOpenQuotientMap_mk
    (N := AdeleRing.principalSubgroup (𝓞 F) F)).prodMap
    (IsOpenQuotientMap.id (X := Group R))).continuous_comp_iff.mp
  have hc := (T.smooth v 0 (Metric.mem_ball_self T.radius_pos)).1.comp
    (((KPWildIndependentGenericity.NonzeroPeriod.actual_upper_root_continuous
      F R.A.zeta12 R.A.primitive_zeta12).comp
        (continuous_fst : Continuous (Prod.fst : KPAdeles F × Group R → KPAdeles F))).mul continuous_snd)
  simpa only [Function.comp_def, Prod.map, id_eq, Realization.theta, Pi.mul_apply,
    CompactPeriodAnalyticity.CompactPeriod.cleared_integrand_mk T v 0 (Metric.mem_ball_self T.radius_pos)] using hc

def thetaQuotientChart (T : Realization R Q) (v : R.A.UnitQuotient)
    (g a : Group R) (x : ArchCoordinates F) : C(KPAdditiveQuotient F, ℂ) :=
  ⟨fun q => T.theta v (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12
    (Quotient.out q) * ((g * archChart F R.A.zeta12 R.A.primitive_zeta12 x) * a)),
    CompactPeriodAnalyticity.CompactPeriod.cleared_integrand_continuous T v 0
      (Metric.mem_ball_self T.radius_pos) _⟩

theorem theta_quotient_chart_jets (T : Realization R Q) (v : R.A.UnitQuotient)
    (g a : Group R) (n : ℕ) :
    ContinuousOn (fun p : ArchCoordinates F × KPAdditiveQuotient F => iteratedFDeriv ℝ n
      (fun x => T.theta v (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12
        (Quotient.out p.2) * ((g * archChart F R.A.zeta12 R.A.primitive_zeta12 x) * a))) p.1)
      (archDomain F ×ˢ Set.univ) := by
  let q : KPAdeles F → KPAdditiveQuotient F := QuotientAddGroup.mk
  let H := fun p : archDomain F × KPAdditiveQuotient F => iteratedFDeriv ℝ n
    (fun x => T.theta v (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12
      (Quotient.out p.2) * ((g * archChart F R.A.zeta12 R.A.primitive_zeta12 x) * a))) p.1.val
  have hc := two_sided_adelic_spatial_jets F R.A.zeta12 R.A.primitive_zeta12
    (T.theta v) (T.smooth v 0 (Metric.mem_ball_self T.radius_pos))
    (fun b : KPAdeles F => KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 b * g)
    (fun _ => a)
    ((KPWildIndependentGenericity.NonzeroPeriod.actual_upper_root_continuous
      F R.A.zeta12 R.A.primitive_zeta12).mul continuous_const) continuous_const n
  have hH : Continuous H := by
    apply (((IsOpenQuotientMap.id (X := archDomain F)).prodMap
      (QuotientAddGroup.isOpenQuotientMap_mk
        (N := AdeleRing.principalSubgroup (𝓞 F) F))).continuous_comp_iff (g := H)).mp
    have hs := hc.comp (continuous_subtype_val.prodMap continuous_id).continuousOn
      (show Set.MapsTo (fun p : archDomain F × KPAdeles F => (p.1.val, p.2)) Set.univ
        (archDomain F ×ˢ Set.univ) from fun p _ => ⟨p.1.property, Set.mem_univ _⟩)
    have he : H ∘ Prod.map id q = (fun p : archDomain F × KPAdeles F => iteratedFDeriv ℝ n
      (fun x => T.theta v ((KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 p.2 * g) *
        archChart F R.A.zeta12 R.A.primitive_zeta12 x * a)) p.1.val) := by
      funext p
      change iteratedFDeriv ℝ n _ p.1.val = iteratedFDeriv ℝ n _ p.1.val
      apply congrArg (fun f : ArchCoordinates F → ℂ => iteratedFDeriv ℝ n f p.1.val)
      funext x
      simpa only [H, q, Prod.map, id_eq, Function.comp_def, Realization.theta, mul_assoc] using
        CompactPeriodAnalyticity.CompactPeriod.cleared_integrand_mk T v 0 (Metric.mem_ball_self T.radius_pos) p.2
          ((g * archChart F R.A.zeta12 R.A.primitive_zeta12 x) * a)
    rw [he]
    simpa only [Function.comp_def, Prod.map, id_eq, continuousOn_univ] using hs
  let e : (archDomain F ×ˢ (Set.univ : Set (KPAdditiveQuotient F))) →
      archDomain F × KPAdditiveQuotient F := fun p => (⟨p.val.1, p.property.1⟩, p.val.2)
  have he : Continuous e := by
    apply Continuous.prodMk
    · exact (continuous_fst.comp continuous_subtype_val).subtype_mk (fun p => p.property.1)
    · exact continuous_snd.comp continuous_subtype_val
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (H ∘ e)
  exact hH.comp he

theorem thetaQuotientChart_contDiffOn (T : Realization R Q) (v : R.A.UnitQuotient)
    (g a : Group R) :
    ContDiffOn ℝ (⊤ : ℕ∞) (thetaQuotientChart T v g a) (archDomain F) := by
  apply ActualNativeActionGeometry.compact_family_contDiffOn_of_joint_jets
    _ _ (ActualDifferentialData.archDomain_isOpen F)
  · intro q
    have hs := KPLiteralPeriod.NonzeroResidue.smooth_right_translate
      F R.A.zeta12 R.A.primitive_zeta12 (T.theta v)
      (T.smooth v 0 (Metric.mem_ball_self T.radius_pos)) a
    have h := hs.2.1 (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out q) * g)
    change ContDiffOn ℝ (⊤ : ℕ∞) (fun x => T.theta v
      ((KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out q) * g) *
        archChart F R.A.zeta12 R.A.primitive_zeta12 x * a)) (archDomain F) at h
    simpa only [thetaQuotientChart, ContinuousMap.coe_mk, mul_assoc] using h
  · exact theta_quotient_chart_jets T v g a

def fourierExtraction (R : PrincipalMellin.ActualRecipe S η)
    (dq : Measure (KPAdditiveQuotient F)) [IsFiniteMeasure dq] :
    C(KPAdditiveQuotient F, ℂ) →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun h => ∫ q, h q * star (adelicTraceQuotientCharacter F q : ℂ) ∂dq
      map_add' := fun h k => by
        simp only [ContinuousMap.add_apply, add_mul]
        apply integral_add
        all_goals
          exact (Continuous.mul (by fun_prop)
            ((continuous_subtype_val.comp (continuous_adelicTraceQuotientCharacter F)).star)).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
      map_smul' := fun c h => by
        simp only [ContinuousMap.smul_apply, smul_mul_assoc]
        exact integral_smul c _ }
    (dq.real Set.univ) (fun h => by
      change ‖∫ q, h q * star (adelicTraceQuotientCharacter F q : ℂ) ∂dq‖ ≤ dq.real Set.univ * ‖h‖
      rw [mul_comm]
      apply norm_integral_le_of_norm_le_const
      apply Eventually.of_forall
      intro q
      simpa only [norm_mul, norm_star, Circle.norm_coe, mul_one] using h.norm_coe_le_norm q)

theorem fourier_chart_contDiffOn (T : Realization R Q) (v : R.A.UnitQuotient)
    (g a : Group R) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => fourier R Q.dq (T.theta v)
      ((g * archChart F R.A.zeta12 R.A.primitive_zeta12 x) * a)) (archDomain F) := by
  letI : IsProbabilityMeasure Q.dq := ⟨Q.probability⟩
  exact (fourierExtraction R Q.dq).contDiff.comp_contDiffOn (thetaQuotientChart_contDiffOn T v g a)

theorem fourier_continuous (T : Realization R Q) (v : R.A.UnitQuotient) :
    Continuous (fourier R Q.dq (T.theta v)) := by
  letI : IsProbabilityMeasure Q.dq := ⟨Q.probability⟩
  apply continuousOn_univ.mp
  apply continuousOn_integral_of_compact_support (k := Set.univ) isCompact_univ
  · exact (((theta_quotient_joint_continuous T v).comp continuous_swap).mul
      (((continuous_subtype_val.comp (continuous_adelicTraceQuotientCharacter F)).star).comp continuous_snd)).continuousOn
  · intro p x hp hx
    exact False.elim (hx (Set.mem_univ x))
end DedekindZetaZeroFree.SheetRescaling

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Torus.UniformRadialCoordinates
section







noncomputable section
open scoped Classical NumberField Topology
open NumberField MeasureTheory
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.SheetRescaling
open MomentSources KPGlobalResidualConstruction KPAdelicCoverRestrictedProduct
open _root_.DedekindZetaZeroFree.KPRationalAdelicSplitting renaming eval_localIdele → eval_localIdele
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

theorem localIdele_eval_arch (y : R.A.G) (w : InfinitePlace F) :
    Units.map (adeleEval F (Sum.inl w)) (localIdele R y) = y.1 w := by
  have h : Units.map (adeleEval F (Sum.inl w)).toMonoidHom (localIdele R y) = y.1 w := by
    unfold localIdele
    simp only [map_mul, map_prod]
    have he (p : KPHilbert.Place F) (z : (KPHilbert.Completion F p)ˣ) :
        Units.map (adeleEval F (Sum.inl w)).toMonoidHom (KPRationalAdelicSplitting.localIdele F p z) =
          Pi.mulSingle (M := fun v => (KPHilbert.Completion F v)ˣ) p z (Sum.inl w) := by
      apply Units.ext
      exact congrArg Units.val (eval_localIdele F p (Sum.inl w) z)
    simp only [he]
    have hf : (∏ p : R.A.Sf, Pi.mulSingle (M := fun v => (KPHilbert.Completion F v)ˣ)
        (Sum.inr p.val) (y.2 p) (Sum.inl w)) = 1 := by
      apply Finset.prod_eq_one
      intro p hp
      exact Pi.mulSingle_eq_of_ne (by simp) _
    rw [hf, mul_one, Finset.prod_eq_single w]
    · simp
    · intro b hb hbw
      exact Pi.mulSingle_eq_of_ne (Sum.inl_injective.ne hbw.symm) _
    · simp
  exact congrArg Units.val h |> Units.ext

theorem localIdele_eval_finite (y : R.A.G) (q : KPFinitePlace F) :
    Units.map (adeleEval F (Sum.inr q)) (localIdele R y) =
      ∏ p : R.A.Sf, Pi.mulSingle (M := fun v => (KPHilbert.Completion F v)ˣ)
        (Sum.inr p.val) (y.2 p) (Sum.inr q) := by
  have h : Units.map (adeleEval F (Sum.inr q)).toMonoidHom (localIdele R y) =
      ∏ p : R.A.Sf, Pi.mulSingle (M := fun v => (KPHilbert.Completion F v)ˣ)
        (Sum.inr p.val) (y.2 p) (Sum.inr q) := by
    unfold localIdele
    simp only [map_mul, map_prod]
    have he (p : KPHilbert.Place F) (z : (KPHilbert.Completion F p)ˣ) :
        Units.map (adeleEval F (Sum.inr q)).toMonoidHom (KPRationalAdelicSplitting.localIdele F p z) =
          Pi.mulSingle (M := fun v => (KPHilbert.Completion F v)ˣ) p z (Sum.inr q) := by
      apply Units.ext
      exact congrArg Units.val (eval_localIdele F p (Sum.inr q) z)
    simp only [he]
    simp
  exact congrArg Units.val h |> Units.ext

def uniformCoordinates (_R : PrincipalMellin.ActualRecipe S η) (t : ℝ) : ArchCoordinates F :=
  fun _ i => if i = 1 then (Real.exp (t / (2 * (InfinitePlace.nrComplexPlaces F : ℝ))) : ℂ) else 0

theorem uniformCoordinates_smooth : ContDiff ℝ (⊤ : ℕ∞) (uniformCoordinates R) := by
  apply contDiff_pi.mpr
  intro w
  apply contDiff_pi.mpr
  intro i
  by_cases hi : i = 1
  · simp only [uniformCoordinates, hi, ↓reduceIte]
    exact Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (contDiff_id.div_const _))
  · simp only [uniformCoordinates, hi, ↓reduceIte]
    exact contDiff_const

theorem uniformCoordinates_mem (t : ℝ) : uniformCoordinates R t ∈ archDomain F := by
  intro w
  simp only [uniformCoordinates, ↓reduceIte]
  exact Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)

theorem radial_arch_value (t : ℝ) (w : InfinitePlace F) :
    (InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (KPHilbert.infinite_isComplex F R.A.zeta12 R.A.primitive_zeta12 w))
      ((R.A.radialSection (Real.exp t) (Real.exp_pos t)).1 w : w.Completion) =
        (Real.exp (t / (2 * (InfinitePlace.nrComplexPlaces F : ℝ))) : ℂ) := by
  change (InfinitePlace.Completion.ringEquivComplexOfIsComplex _)
    ((InfinitePlace.Completion.ringEquivComplexOfIsComplex _).symm _) = _
  simp only [RingEquiv.apply_symm_apply, Units.val_mk0]
  congr 1
  rw [← Real.exp_mul]
  congr 1
  ring

theorem diagonal_uniform_radial (y : R.A.G) (t : ℝ) :
    diagonal R (y * R.A.radialSection (Real.exp t) (Real.exp_pos t)) =
      diagonal R y * archChart F R.A.zeta12 R.A.primitive_zeta12 (uniformCoordinates R t) := by
  unfold diagonal KPRationalAdelicSplitting.pglA KPRationalAdelicSplitting.A archChart
  rw [← map_mul, ← map_mul]
  apply congrArg (scalarQuotient F R.A.zeta12 R.A.primitive_zeta12)
  apply congrArg (amalgamation F R.A.zeta12 R.A.primitive_zeta12)
  apply RestrictedProduct.ext
  intro p
  cases p with
  | inl w =>
    change KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inl w)
      (Units.map (adeleEval F (Sum.inl w)) (localIdele R _)) =
        KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inl w)
          (Units.map (adeleEval F (Sum.inl w)) (localIdele R y)) *
          (KPStandardLocalRootLifts.N F R.A.zeta12 R.A.primitive_zeta12 (Sum.inl w)
            ((InfinitePlace.Completion.ringEquivComplexOfIsComplex
              (KPHilbert.infinite_isComplex F R.A.zeta12 R.A.primitive_zeta12 w)).symm (uniformCoordinates R t w 0)) *
          KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inl w)
            (if h : uniformCoordinates R t w 1 = 0 then 1 else Units.mk0
              ((InfinitePlace.Completion.ringEquivComplexOfIsComplex
                (KPHilbert.infinite_isComplex F R.A.zeta12 R.A.primitive_zeta12 w)).symm (uniformCoordinates R t w 1)) _) *
          KPStandardLocalRootLifts.LowerN F R.A.zeta12 R.A.primitive_zeta12 (Sum.inl w)
            ((InfinitePlace.Completion.ringEquivComplexOfIsComplex
              (KPHilbert.infinite_isComplex F R.A.zeta12 R.A.primitive_zeta12 w)).symm (uniformCoordinates R t w 2)))
    rw [localIdele_eval_arch, localIdele_eval_arch]
    have hne : (Real.exp (t / (2 * (InfinitePlace.nrComplexPlaces F : ℝ))) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
    simp only [Prod.fst_mul, Pi.mul_apply, uniformCoordinates, ↓reduceIte,
      show (0 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 1 by decide, map_zero,
      KPStandardLocalRootLifts.N_zero, KPStandardLocalRootLifts.LowerN_zero, one_mul, mul_one,
      dif_neg hne]
    rw [KPStandardLocalRootLifts.A_mul]
    simp only [KPHilbert.B3, KPHilbert.B6_infinite, map_one, one_pow, one_mul]
    congr 1
    apply Units.ext
    simp only [Units.val_mul, Units.val_mk0]
    congr 1
    exact (RingEquiv.eq_symm_apply _).mpr (radial_arch_value R t w)
  | inr q =>
    change KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q)
      (Units.map (adeleEval F (Sum.inr q)) (localIdele R _)) =
        KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q)
          (Units.map (adeleEval F (Sum.inr q)) (localIdele R y)) * 1
    rw [localIdele_eval_finite, localIdele_eval_finite, mul_one]
    congr 1
    apply Finset.prod_congr rfl
    intro p hp
    congr 1
    change y.2 p * 1 = y.2 p
    exact mul_one _

theorem localIdele_eval_continuous (v : KPHilbert.Place F) :
    Continuous (fun y : R.A.G => Units.map (adeleEval F v).toMonoidHom (localIdele R y)) := by
  cases v with
  | inl w =>
    have he : (fun y : R.A.G => Units.map (adeleEval F (Sum.inl w)).toMonoidHom (localIdele R y)) =
        (fun y => y.1 w) := funext (fun y => localIdele_eval_arch R y w)
    rw [he]
    exact (continuous_apply w).comp continuous_fst
  | inr q =>
    have he : (fun y : R.A.G => Units.map (adeleEval F (Sum.inr q)).toMonoidHom (localIdele R y)) =
        (fun y => ∏ p : R.A.Sf, Pi.mulSingle (M := fun v => (KPHilbert.Completion F v)ˣ)
          (Sum.inr p.val) (y.2 p) (Sum.inr q)) := funext (fun y => localIdele_eval_finite R y q)
    rw [he]
    apply continuous_finsetProd
    intro p hp
    exact ((continuous_apply (Sum.inr q)).comp (continuous_mulSingle (Sum.inr p.val))).comp
      ((continuous_apply p).comp continuous_snd)

theorem diagonal_continuous : Continuous (diagonal R) := by
  letI : ∀ v : KPHilbert.Place F, TopologicalSpace (KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 v) :=
    localTopology F R.A.zeta12 R.A.primitive_zeta12
  let U : Set (KPHilbert.Place F) := {v | match v with
    | .inl _ => False
    | .inr q => q ∉ R.A.Sf}
  have hU : Filter.cofinite ≤ Filter.principal U := by
    rw [Filter.le_principal_iff]
    change ∀ᶠ v in Filter.cofinite, v ∈ U
    rw [Filter.eventually_cofinite, ← Set.finite_preimage_inl_and_inr]
    exact ⟨Set.toFinite _, by simpa [U] using R.A.Sf.finite_toSet⟩
  have hm (y : R.A.G) (v : KPHilbert.Place F) (hv : v ∈ U) :
      KPRationalAdelicSplitting.ATuple F R.A.zeta12 R.A.primitive_zeta12 (localIdele R y) v ∈
        compact F R.A.zeta12 R.A.primitive_zeta12 v := by
    cases v with
    | inl w => exact False.elim hv
    | inr q =>
      change KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q)
        (Units.map (adeleEval F (Sum.inr q)) (localIdele R y)) ∈ _
      rw [localIdele_eval_finite]
      have he : (∏ p : R.A.Sf, Pi.mulSingle (M := fun v => (KPHilbert.Completion F v)ˣ)
          (Sum.inr p.val) (y.2 p) (Sum.inr q)) = 1 := by
        apply Finset.prod_eq_one
        intro p hp
        exact Pi.mulSingle_eq_of_ne (Sum.inr_injective.ne (by
          intro h; exact hv (h.symm ▸ p.property))) _
      rw [he, KPStandardLocalRootLifts.A_one]
      exact (compact F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q)).one_mem
  let f : R.A.G → RestrictedProduct
      (fun v => KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 v)
      (fun v => (compact F R.A.zeta12 R.A.primitive_zeta12 v : Set _)) (Filter.principal U) :=
    fun y => ⟨KPRationalAdelicSplitting.ATuple F R.A.zeta12 R.A.primitive_zeta12 (localIdele R y), hm y⟩
  have hf : Continuous f := by
    apply RestrictedProduct.continuous_rng_of_principal.mpr
    apply continuous_pi
    intro v
    have ha : Continuous (KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 v) := by
      cases v with
      | inl w => exact KPStandardLocalRootLifts.complex_A_continuous F R.A.zeta12 R.A.primitive_zeta12 w
      | inr q =>
        exact KPStandardLocalRootLifts.finite_A_continuous F R.A.zeta12 R.A.primitive_zeta12 q
          (depth F R.A.zeta12 R.A.primitive_zeta12 q)
          (depth_admissible F R.A.zeta12 R.A.primitive_zeta12 q)
    exact ha.comp (localIdele_eval_continuous R v)
  exact QuotientGroup.continuous_mk.comp
    (QuotientGroup.continuous_mk.comp ((RestrictedProduct.continuous_inclusion hU).comp hf))
end DedekindZetaZeroFree.SheetRescaling

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Kubota.AdelicMaximalCompactSubgroup
section






noncomputable section
namespace DedekindZetaZeroFree.ThetaExpansion
open MomentSources NumberField
open scoped Classical NumberField Topology
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

def complexSU2Compact (R : PrincipalMellin.ActualRecipe S η) (w : InfinitePlace F) :
    Subgroup (KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inl w)) :=
  Subgroup.closure {x | ∃ k : KPCplxCharacterHaar.ComplexSU2,
    x = KPLocalCover.sectionMap F R.A.zeta12 R.A.primitive_zeta12 (Sum.inl w)
      (Matrix.GeneralLinearGroup.map
        (InfinitePlace.Completion.ringEquivComplexOfIsComplex
          (KPHilbert.infinite_isComplex F R.A.zeta12 R.A.primitive_zeta12 w)).symm.toRingHom
        (KPCplxCharacterHaar.complexSU2Embedding k))}

def integralRawCompact (R : PrincipalMellin.ActualRecipe S η) (q : KPFinitePlace F) :
    Subgroup (KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q)) :=
  (KPTameCompact.inclusion F q).range.comap
    (KPLocalCover.projection F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q))

def iwasawaCompactFactor (R : PrincipalMellin.ActualRecipe S η) (v : KPHilbert.Place F) :
    Subgroup (KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 v) :=
  match v with
  | Sum.inl w => complexSU2Compact R w
  | Sum.inr q => if KPAdelicCoverRestrictedProduct.Bad F q then integralRawCompact R q
      else KPAdelicCoverRestrictedProduct.finiteCompact F R.A.zeta12 R.A.primitive_zeta12 q

theorem finite_compact_le_iwasawa_compact_factor (R : PrincipalMellin.ActualRecipe S η) (q : KPFinitePlace F) :
    KPAdelicCoverRestrictedProduct.finiteCompact F R.A.zeta12 R.A.primitive_zeta12 q ≤
      iwasawaCompactFactor R (Sum.inr q) := by
  intro r hr
  dsimp only [iwasawaCompactFactor]
  split_ifs with hb
  · rw [KPAdelicCoverRestrictedProduct.finiteCompact, dif_pos hb] at hr
    obtain ⟨g, rfl⟩ := hr
    obtain ⟨k, hk, hkg⟩ := g.property
    exact ⟨k, hkg⟩
  · exact hr

def fullProductCompactPreimage (R : PrincipalMellin.ActualRecipe S η) :
    Subgroup (KPAdelicCoverRestrictedProduct.RestrictedCover F R.A.zeta12 R.A.primitive_zeta12) where
  carrier := {x | ∀ v, x v ∈ iwasawaCompactFactor R v}
  one_mem' := by intro v; exact (iwasawaCompactFactor R v).one_mem
  mul_mem' := by intro x y hx hy v; exact (iwasawaCompactFactor R v).mul_mem (hx v) (hy v)
  inv_mem' := by intro x hx v; exact (iwasawaCompactFactor R v).inv_mem (hx v)

def fullProductCompact (R : PrincipalMellin.ActualRecipe S η) : Subgroup (Group R) :=
  (fullProductCompactPreimage R).map
    ((KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12).comp
      (KPAdelicCoverRestrictedProduct.amalgamation F R.A.zeta12 R.A.primitive_zeta12))

theorem complex_compact_lift_mem_full_product_compact (R : PrincipalMellin.ActualRecipe S η)
    (w : InfinitePlace F) (k : KPCplxCharacterHaar.ComplexSU2) :
    KPGlobalResidualConstruction.complexCompactLift F R.A.zeta12 R.A.primitive_zeta12 w k ∈ fullProductCompact R := by
  refine Subgroup.mem_map.mpr ⟨
    KPAdelicCoverRestrictedProduct.localToRestricted F R.A.zeta12 R.A.primitive_zeta12 (Sum.inl w)
      (KPLocalCover.sectionMap F R.A.zeta12 R.A.primitive_zeta12 (Sum.inl w)
        (Matrix.GeneralLinearGroup.map
          (InfinitePlace.Completion.ringEquivComplexOfIsComplex
            (KPHilbert.infinite_isComplex F R.A.zeta12 R.A.primitive_zeta12 w)).symm.toRingHom
          (KPCplxCharacterHaar.complexSU2Embedding k))), ?_, rfl⟩
  intro v
  rw [KPAdelicCoverRestrictedProduct.localToRestricted, RestrictedProduct.mulSingleMonoidHom_apply,
    RestrictedProduct.coe_mulSingle_apply]
  rcases eq_or_ne v (Sum.inl w) with rfl | hne
  · rw [Pi.mulSingle_eq_same]
    exact Subgroup.subset_closure ⟨k, rfl⟩
  · rw [Pi.mulSingle_eq_of_ne hne]
    exact (iwasawaCompactFactor R v).one_mem

theorem iwasawa_compact_factor_eq_arithmetic_compact_eventually (R : PrincipalMellin.ActualRecipe S η) :
    ∀ᶠ v in Filter.cofinite, iwasawaCompactFactor R v =
      KPAdelicCoverRestrictedProduct.compact F R.A.zeta12 R.A.primitive_zeta12 v := by
  have hf : {v : KPHilbert.Place F | ∃ w : InfinitePlace F, v = Sum.inl w}.Finite := by
    exact (Set.finite_range Sum.inl).subset (by rintro v ⟨w,rfl⟩; exact ⟨w,rfl⟩)
  have hb := (KPAdelicCoverRestrictedProduct.bad_finite F).image
    (Sum.inr : KPFinitePlace F → KPHilbert.Place F)
  have hfi : ∀ᶠ v : KPHilbert.Place F in Filter.cofinite,
      ¬ (∃ w : InfinitePlace F, v = Sum.inl w) := by
    exact Filter.eventually_cofinite.mpr (by simpa using hf)
  have hbi : ∀ᶠ v : KPHilbert.Place F in Filter.cofinite,
      v ∉ Sum.inr '' {q | KPAdelicCoverRestrictedProduct.Bad F q} := by
    apply Filter.eventually_cofinite.mpr
    simpa only [not_not, Set.setOf_mem_eq] using hb
  filter_upwards [hfi, hbi] with v hv hvb
  cases v with
  | inl w => exact False.elim (hv ⟨w,rfl⟩)
  | inr q =>
    have hn : ¬ KPAdelicCoverRestrictedProduct.Bad F q := by
      intro h
      exact hvb ⟨q,h,rfl⟩
    simp [iwasawaCompactFactor, hn, KPAdelicCoverRestrictedProduct.compact]

end DedekindZetaZeroFree.ThetaExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Kubota.AdelicMaximalCompactness
section







noncomputable section
namespace DedekindZetaZeroFree.ThetaExpansion
open MomentSources NumberField
open scoped Classical NumberField Topology
set_option backward.isDefEq.respectTransparency false
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

local instance rawTopology (R : PrincipalMellin.ActualRecipe S η) (v : KPHilbert.Place F) :
    TopologicalSpace (KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 v) :=
  KPAdelicCoverRestrictedProduct.localTopology F R.A.zeta12 R.A.primitive_zeta12 v

 def archSectionHom (R : PrincipalMellin.ActualRecipe S η) (w : InfinitePlace F) :
    KPCplxCharacterHaar.ComplexSU2 →*
      KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inl w) where
  toFun k := KPLocalCover.sectionMap F R.A.zeta12 R.A.primitive_zeta12 (Sum.inl w)
    (Matrix.GeneralLinearGroup.map
      (InfinitePlace.Completion.ringEquivComplexOfIsComplex
        (KPHilbert.infinite_isComplex F R.A.zeta12 R.A.primitive_zeta12 w)).symm.toRingHom
      (KPCplxCharacterHaar.complexSU2Embedding k))
  map_one' := by simp [KPLocalCover.sectionMap]; rfl
  map_mul' k l := by
    change KPLocalCover.CubicGL2Raw.mk _ 1 = KPLocalCover.CubicGL2Raw.mk _ _
    congr 1
    · simp only [map_mul, KPLocalCover.sectionMap_g]
    · simp [KPLocalChartTopology.complex_sigmaTwo_eq_one]

private theorem archSectionHom_continuous (R : PrincipalMellin.ActualRecipe S η)
    (w : InfinitePlace F) : Continuous (archSectionHom R w) := by
  letI : TopologicalSpace (rootsOfUnity 3 F) := ⊥
  change @Continuous _ _ _ (TopologicalSpace.induced
    (KPLocalChartTopology.complexCoordinates F R.A.zeta12 R.A.primitive_zeta12 w) _) _
  apply continuous_induced_rng.mpr
  have he := (InfinitePlace.Completion.isometryEquivComplexOfIsComplex
    (KPHilbert.infinite_isComplex F R.A.zeta12 R.A.primitive_zeta12 w)).symm.continuous
  have hc : Continuous (fun k : KPCplxCharacterHaar.ComplexSU2 =>
      Matrix.GeneralLinearGroup.map
        (InfinitePlace.Completion.ringEquivComplexOfIsComplex
          (KPHilbert.infinite_isComplex F R.A.zeta12 R.A.primitive_zeta12 w)).symm.toRingHom
        (KPCplxCharacterHaar.complexSU2Embedding k)) := by
    apply Units.continuous_iff.mpr
    constructor
    · apply continuous_pi; intro i; apply continuous_pi; intro j
      exact he.comp ((continuous_apply j).comp
        ((continuous_apply i).comp continuous_subtype_val))
    · apply continuous_pi; intro i; apply continuous_pi; intro j
      have hi (k : KPCplxCharacterHaar.ComplexSU2) :
          (↑(KPCplxCharacterHaar.complexSU2Embedding k)⁻¹ :
            Matrix (Fin 2) (Fin 2) ℂ) = star k.val := by
        rw [← map_inv]
        rfl
      change Continuous (fun k : KPCplxCharacterHaar.ComplexSU2 =>
        (InfinitePlace.Completion.ringEquivComplexOfIsComplex
          (KPHilbert.infinite_isComplex F R.A.zeta12 R.A.primitive_zeta12 w)).symm
          ((↑(KPCplxCharacterHaar.complexSU2Embedding k)⁻¹ :
            Matrix (Fin 2) (Fin 2) ℂ) i j))
      simp_rw [hi]
      change Continuous (fun k : KPCplxCharacterHaar.ComplexSU2 =>
        (InfinitePlace.Completion.ringEquivComplexOfIsComplex
          (KPHilbert.infinite_isComplex F R.A.zeta12 R.A.primitive_zeta12 w)).symm (star (k.val j i)))
      have hij : Continuous (fun k : KPCplxCharacterHaar.ComplexSU2 => k.val j i) :=
        (continuous_apply i).comp ((continuous_apply j).comp continuous_subtype_val)
      exact he.comp hij.star
  exact hc.prodMk continuous_const

theorem complex_su2_compact_is_compact (R : PrincipalMellin.ActualRecipe S η) (w : InfinitePlace F) :
    IsCompact (complexSU2Compact R w :
      Set (KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inl w))) := by
  have hset : {x | ∃ k : KPCplxCharacterHaar.ComplexSU2,
      x = archSectionHom R w k} = ((archSectionHom R w).range : Set _) := by
    rw [MonoidHom.coe_range]
    ext x
    exact ⟨fun ⟨k, hk⟩ => ⟨k, hk.symm⟩, fun ⟨k, hk⟩ => ⟨k, hk.symm⟩⟩
  change IsCompact (↑(Subgroup.closure {x | ∃ k, x = archSectionHom R w k}) :
    Set (KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inl w)))
  rw [hset, Subgroup.closure_eq, MonoidHom.coe_range]
  letI : CompactSpace KPCplxCharacterHaar.ComplexSU2 := by
    apply isCompact_iff_compactSpace.mp
    convert KPCplxCharacterHaar.complexSU2_isCompact using 1
    exact Subtype.range_coe.symm
  exact isCompact_range (archSectionHom_continuous R w)

theorem iwasawa_compact_factor_is_compact (R : PrincipalMellin.ActualRecipe S η) (v : KPHilbert.Place F) :
    IsCompact (iwasawaCompactFactor R v :
      Set (KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 v)) := by
  cases v with
  | inl w => exact complex_su2_compact_is_compact R w
  | inr q =>
    dsimp only [iwasawaCompactFactor]
    split_ifs with hb
    · exact (PrincipalOfKP.integralRawCompact_compact_open F R.A.zeta12 R.A.primitive_zeta12 q).1
    · exact (KPAdelicCoverRestrictedProduct.finiteCompact_compact_open F R.A.zeta12 R.A.primitive_zeta12 q).1

theorem full_product_compact_preimage_is_compact (R : PrincipalMellin.ActualRecipe S η) :
    IsCompact (fullProductCompactPreimage R :
      Set (KPAdelicCoverRestrictedProduct.RestrictedCover F R.A.zeta12 R.A.primitive_zeta12)) := by
  let A' : (v : KPHilbert.Place F) → Set (KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 v) :=
    fun v => (iwasawaCompactFactor R v : Set _)
  let A : (v : KPHilbert.Place F) → Set (KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 v) :=
    fun v => (KPAdelicCoverRestrictedProduct.compact F R.A.zeta12 R.A.primitive_zeta12 v : Set _)
  have hle : ∀ᶠ v in Filter.cofinite, A' v ⊆ A v := by
    filter_upwards [iwasawa_compact_factor_eq_arithmetic_compact_eventually R] with v hv
    dsimp only [A', A]
    rw [hv]
  haveI hcp : ∀ v, CompactSpace (A' v) := fun v => isCompact_iff_compactSpace.mp
    (iwasawa_compact_factor_is_compact R v)
  let inc := RestrictedProduct.mapAlong
      (KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12)
      (KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12) (𝓕₁ := Filter.cofinite) (𝓕₂ := Filter.cofinite)
      id Filter.tendsto_id
      (fun v => (id : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 v →
        KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 v)) hle
  have hcont : Continuous inc :=
    RestrictedProduct.mapAlong_continuous _ _ _ _ _ _ (fun v => continuous_id)
  have hstr : IsCompact (Set.range (RestrictedProduct.structureMap
      (KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12) A' Filter.cofinite)) := by
    rw [← Set.image_univ]
    exact isCompact_univ.image
      (RestrictedProduct.isEmbedding_structureMap (R := KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12)
        (A := A') (𝓕 := Filter.cofinite)).continuous
  have himg : inc '' Set.range (RestrictedProduct.structureMap
      (KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12) A' Filter.cofinite) =
      (fullProductCompactPreimage R : Set (KPAdelicCoverRestrictedProduct.RestrictedCover F R.A.zeta12 R.A.primitive_zeta12)) := by
    ext y
    rw [Set.mem_image, RestrictedProduct.range_structureMap]
    constructor
    · rintro ⟨x,hx,rfl⟩ v
      change (inc x) v ∈ iwasawaCompactFactor R v
      dsimp only [inc]
      rw [RestrictedProduct.mapAlong_apply]
      exact hx v
    · intro hy
      refine ⟨⟨fun v => y v, Filter.Eventually.of_forall hy⟩, hy, ?_⟩
      apply RestrictedProduct.ext
      intro v
      simp only [inc, RestrictedProduct.mapAlong_apply, id_eq, RestrictedProduct.mk_apply]
  rw [← himg]
  exact hstr.image hcont

theorem full_product_compact_is_compact (R : PrincipalMellin.ActualRecipe S η) :
    IsCompact (fullProductCompact R : Set (Group R)) := by
  rw [fullProductCompact, Subgroup.coe_map]
  exact (full_product_compact_preimage_is_compact R).image
    ((QuotientGroup.continuous_mk).comp QuotientGroup.continuous_mk)

end DedekindZetaZeroFree.ThetaExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Kubota.PGLIwasawaDecomposition
section








noncomputable section
namespace DedekindZetaZeroFree.ThetaExpansion
open MomentSources NumberField
open scoped Classical NumberField Topology
set_option backward.isDefEq.respectTransparency false
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem complex_borel_compact_decomposition (R : PrincipalMellin.ActualRecipe S η)
    (w : InfinitePlace F)
    (g : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inl w)) :
    ∃ (b : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inl w))
      (k : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inl w)),
      (∃ A : KPLocalCover.LocalGL2 F (Sum.inl w),
        A = KPLocalCover.projection F R.A.zeta12 R.A.primitive_zeta12 (Sum.inl w) b ∧ A 1 0 = 0) ∧
      k ∈ complexSU2Compact R w ∧ g = b * k := by
  let e := InfinitePlace.Completion.ringEquivComplexOfIsComplex
    (KPHilbert.infinite_isComplex F R.A.zeta12 R.A.primitive_zeta12 w)
  let G := Matrix.GeneralLinearGroup.map e.toRingHom g.g
  obtain ⟨a,d,x,hG⟩ := RepresentationTheory.KPSmoothCoreCasimirEnergy.NoncompactAction.PolynomialDerivatives.noncompactNormalizedSU2_factor G
  let u := RepresentationTheory.KPSmoothCoreCasimirEnergy.NoncompactAction.PolynomialDerivatives.noncompactNormalizedSU2 G
  let B := Matrix.GeneralLinearGroup.map e.symm.toRingHom
    (KPCplxPrincipalSeriesCharts.upperTriangular a d x)
  let K := Matrix.GeneralLinearGroup.map e.symm.toRingHom
    (KPCplxCharacterHaar.complexSU2Embedding u)
  have hg : g.g = B * K := by
    have hi : Matrix.GeneralLinearGroup.map e.symm.toRingHom G = g.g := by
      dsimp [G]
      rw [← MonoidHom.comp_apply, ← Matrix.GeneralLinearGroup.map_comp]
      simp
    rw [← hi, hG, map_mul]
  refine ⟨⟨B,g.epsilon⟩, KPLocalCover.sectionMap F R.A.zeta12 R.A.primitive_zeta12 (Sum.inl w) K, ?_, ?_, ?_⟩
  · refine ⟨B,rfl,?_⟩
    simp [B, Matrix.GeneralLinearGroup.map_apply, KPCplxPrincipalSeriesCharts.upperTriangular]
  · apply Subgroup.subset_closure
    exact ⟨u,rfl⟩
  · change g = KPLocalCover.CubicGL2Raw.mk (B * K)
      (g.epsilon * 1 * KPLocalCover.sigmaTwo F R.A.zeta12 R.A.primitive_zeta12 (Sum.inl w) B K)
    simp only [mul_one, KPLocalChartTopology.complex_sigmaTwo_eq_one]
    cases g
    congr 1

theorem local_triangularize_by_iwasawa_compact (R : PrincipalMellin.ActualRecipe S η)
    (v : KPHilbert.Place F) (g : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 v) :
    ∃ k : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 v,
      k ∈ iwasawaCompactFactor R v ∧ (g.g * k.g⁻¹) 1 0 = 0 := by
  cases v with
  | inl w =>
    obtain ⟨b,k,⟨A,hA,h10⟩,hk,hg⟩ := complex_borel_compact_decomposition R w g
    refine ⟨k,hk,?_⟩
    have he : g.g = b.g * k.g := congrArg KPLocalCover.CubicGL2Raw.g hg
    rw [he, mul_assoc, mul_inv_cancel, mul_one]
    change A = b.g at hA
    rw [← hA]
    exact h10
  | inr q =>
    obtain ⟨r,hr⟩ := ActualFiniteBorel.IwasawaProof.triangularize F q g.g
    by_cases hb : KPAdelicCoverRestrictedProduct.Bad F q
    · refine ⟨KPLocalCover.sectionMap F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q)
        (KPTameCompact.inclusion F q r⁻¹), ?_, ?_⟩
      · simp only [iwasawaCompactFactor, if_pos hb]
        exact ⟨r⁻¹,rfl⟩
      · simpa only [KPLocalCover.sectionMap_g, map_inv, inv_inv] using hr
    · let k := KPGoodCompactSplitting.kStar F R.A.zeta12 R.A.primitive_zeta12 q
        (fun h3 => hb (Or.inr h3)) r⁻¹
      refine ⟨k,?_,?_⟩
      · simp only [iwasawaCompactFactor, if_neg hb, KPAdelicCoverRestrictedProduct.finiteCompact]
        rw [dif_neg hb]
        exact ⟨r⁻¹,rfl⟩
      · have he : k.g = KPTameCompact.inclusion F q r⁻¹ := rfl
        rw [he, map_inv, inv_inv]
        exact hr

private theorem adele_ext {a b : KPAdelicCoverRestrictedProduct.Adeles F}
    (h : ∀ v, KPAdelicCoverRestrictedProduct.adeleEval F v a =
      KPAdelicCoverRestrictedProduct.adeleEval F v b) : a = b := by
  apply Prod.ext
  · funext w
    exact h (Sum.inl w)
  · apply RestrictedProduct.ext
    intro q
    exact h (Sum.inr q)

theorem adelic_pgl_iwasawa_decomposition (R : PrincipalMellin.ActualRecipe S η)
    (g : KPAdelicCoverRestrictedProduct.AdelicPGL2 F) :
    ∃ b : KPGlobalTorusFunctionData.ordinaryBorel F,
      ∃ k : fullProductCompact R,
        g = b.val * KPAdelicCoverRestrictedProduct.pglProjection F R.A.zeta12 R.A.primitive_zeta12 k.val := by
  obtain ⟨G,rfl⟩ := QuotientGroup.mk'_surjective (KPAdelicCoverRestrictedProduct.scalarSubgroup F) g
  obtain ⟨x,hx⟩ := KPAdelicCoverRestrictedProduct.restrictedProjection_surjective F R.A.zeta12 R.A.primitive_zeta12 G
  choose k hk ht using (fun v => local_triangularize_by_iwasawa_compact R v (x v))
  let y : KPAdelicCoverRestrictedProduct.RestrictedCover F R.A.zeta12 R.A.primitive_zeta12 :=
    ⟨k, by
      filter_upwards [iwasawa_compact_factor_eq_arithmetic_compact_eventually R] with v hv
      rw [← hv]
      exact hk v⟩
  have hy : y ∈ fullProductCompactPreimage R := hk
  let K := (KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12)
    (KPAdelicCoverRestrictedProduct.amalgamation F R.A.zeta12 R.A.primitive_zeta12 y)
  have hK : K ∈ fullProductCompact R := ⟨y,hy,rfl⟩
  let B := G * (KPAdelicCoverRestrictedProduct.restrictedProjection F R.A.zeta12 R.A.primitive_zeta12 y)⁻¹
  have hB : B 1 0 = 0 := by
    apply adele_ext
    intro v
    change (KPAdelicCoverRestrictedProduct.matrixEval F v B) 1 0 =
      KPAdelicCoverRestrictedProduct.adeleEval F v 0
    dsimp only [B]
    rw [map_mul, map_inv,
      KPAdelicCoverRestrictedProduct.restrictedProjection_eval]
    rw [← hx, KPAdelicCoverRestrictedProduct.restrictedProjection_eval]
    simpa only [KPLocalCover.projection_apply, map_zero, y, RestrictedProduct.mk_apply] using ht v
  refine ⟨⟨QuotientGroup.mk' _ B,⟨B,rfl,hB⟩⟩,⟨K,hK⟩,?_⟩
  change QuotientGroup.mk' _ G = QuotientGroup.mk' _ B *
    QuotientGroup.mk' _ (KPAdelicCoverRestrictedProduct.restrictedProjection F R.A.zeta12 R.A.primitive_zeta12 y)
  rw [← map_mul]
  congr 1
  simp only [B, mul_assoc, inv_mul_cancel, mul_one]

theorem covered_iwasawa_decomposition (R : PrincipalMellin.ActualRecipe S η) (g : Group R) :
    ∃ (t : KPGlobalTorusFunctionData.E F R.A.zeta12 R.A.primitive_zeta12) (x : KPAdeles F)
      (k : fullProductCompact R),
      g = (t.val * KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 x) * k.val := by
  obtain ⟨b,k,hbk⟩ := adelic_pgl_iwasawa_decomposition R
    (KPAdelicCoverRestrictedProduct.pglProjection F R.A.zeta12 R.A.primitive_zeta12 g)
  have hmem : g * k.val⁻¹ ∈ KPGlobalTorusFunctionData.borel F R.A.zeta12 R.A.primitive_zeta12 := by
    rw [KPGlobalTorusFunctionData.borel, Subgroup.mem_comap]
    rw [map_mul, map_inv, hbk, mul_assoc, mul_inv_cancel, mul_one]
    exact b.property
  obtain ⟨t,x,htx⟩ := KPGlobalTorusBorelTwistCompatibility.actual_borel_factorization
    F R.A.zeta12 R.A.primitive_zeta12 ⟨g * k.val⁻¹,hmem⟩
  refine ⟨t,x,k,?_⟩
  rw [← htx, mul_assoc, inv_mul_cancel, mul_one]

end DedekindZetaZeroFree.ThetaExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.CompactIwasawaGeometry
section








noncomputable section
namespace DedekindZetaZeroFree.ThetaExpansion
open MomentSources NumberField
open scoped Classical NumberField Topology
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem full_product_compact_geometry (R : PrincipalMellin.ActualRecipe S η) :
    IsCompact (fullProductCompact R : Set (Group R)) ∧
    ∀ g : Group R, ∃ (t : KPGlobalTorusFunctionData.E F R.A.zeta12 R.A.primitive_zeta12)
      (x : KPAdeles F) (k : fullProductCompact R),
      g = (t.val * KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 x) * k.val := by
  exact ⟨full_product_compact_is_compact R, covered_iwasawa_decomposition R⟩

theorem full_product_compact_iwasawa (R : PrincipalMellin.ActualRecipe S η) :
    KPLiteralRaw.IwasawaCompact F R.A.zeta12 R.A.primitive_zeta12 (fullProductCompact R) :=
  ⟨(full_product_compact_geometry R).1, (full_product_compact_geometry R).2, complex_compact_lift_mem_full_product_compact R⟩

def fullProductIwasawaData (R : PrincipalMellin.ActualRecipe S η) :
    KPGlobalTorusBorelTwistCompatibility.IwasawaData F R.A.zeta12 R.A.primitive_zeta12 where
  K := fullProductCompact R
  compact := (full_product_compact_iwasawa R).1
  decomposition := (full_product_compact_iwasawa R).2.1
  overlap := KPLiteralChamber.compact_overlap F R.A.zeta12 R.A.primitive_zeta12
    (fullProductCompact R) (full_product_compact_iwasawa R).1

def iwasawaLogHeight (R : PrincipalMellin.ActualRecipe S η) (g : Group R) : ℝ :=
  Real.log ((KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F R.A.zeta12 R.A.primitive_zeta12
    (fullProductIwasawaData R) g : NNReal) : ℝ)

end DedekindZetaZeroFree.ThetaExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.CompactOpenLevels
section







noncomputable section
open scoped Classical NumberField Topology
open NumberField IsDedekindDomain
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace DedekindZetaZeroFree.EisensteinReferenceSections.SourceLevels
open KPAdelicCoverRestrictedProduct KPGlobalTorusFiniteStages
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (P : CompatibleModelData F ζ hζ) (C : LocalFiberData F ζ hζ P)
attribute [local instance] KPAdelicCoverRestrictedProduct.localTopology
attribute [local instance] KPAdelicCoverRestrictedProduct.pglLocalTopology

theorem finite_eq : ActualFiniteFactor.finiteSubgroup F ζ hζ =
    KPGlobalTorusFunctionData.finitePart F ζ hζ := by
  rw [ActualFiniteFactor.finiteSubgroup_eq_tupleFactor]
  unfold ActualFiniteFactor.tupleFactor PGLComplex.AdelicSlicesRaw.finiteSubgroup
    KPGlobalTorusFunctionData.finitePart
  congr 1
  ext x
  simp [PGLComplex.AdelicSlicesRaw.finiteTuples, Subgroup.mem_iInf]

def refined : ActualFiniteFactor.ProductLevelData F ζ hζ where
  localLevel q :=
    ⟨(FiniteLevels.localLevel F ζ hζ P C q).toOpenSubgroup ⊓
      ⟨pglCompact F ζ hζ (Sum.inr q),
        (ActualFiniteFactor.pgl_standard_compact_open F ζ hζ q).2⟩,
      (FiniteLevels.localLevel F ζ hζ P C q).isCompact.inter_right
        (Subgroup.isClosed_of_isOpen _
          (ActualFiniteFactor.pgl_standard_compact_open F ζ hζ q).2)⟩
  cofinally_standard := by
    filter_upwards [FiniteLevels.localLevel_standard F ζ hζ P C] with q hq
    change (FiniteLevels.localLevel F ζ hζ P C q).toOpenSubgroup.toSubgroup ⊓
      pglCompact F ζ hζ (Sum.inr q) = _
    rw [hq, inf_idem]

theorem refined_le : ActualFiniteFactor.productSubgroup F ζ hζ (refined F ζ hζ P C) ≤
    ActualFiniteFactor.productSubgroup F ζ hζ (FiniteLevels.productLevel F ζ hζ P C) := by
  apply Subgroup.map_mono
  intro x hx
  refine ⟨hx.1, Subgroup.mem_iInf.mpr (fun q => ?_)⟩
  exact ((Subgroup.mem_iInf.mp hx.2) q).1

variable {F ζ hζ}
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem refined_compact_le (R : PrincipalMellin.ActualRecipe S η)
    (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
    (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P) :
    ActualFiniteFactor.productSubgroup F R.A.zeta12 R.A.primitive_zeta12
      (refined F R.A.zeta12 R.A.primitive_zeta12 P C) ≤ ThetaExpansion.fullProductCompact R := by
  intro u hu
  obtain ⟨x, hx, hxu⟩ := hu
  have hq (q : HeightOneSpectrum (𝓞 F)) :
      KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q)
        (x (Sum.inr q)) ∈ pglCompact F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) :=
    ((Subgroup.mem_iInf.mp hx.2) q).2
  choose y hy he using hq
  let raw : RestrictedCover F R.A.zeta12 R.A.primitive_zeta12 :=
    ⟨fun v => match v with | Sum.inl _ => 1 | Sum.inr q => y q,
      Filter.Eventually.of_forall (by intro v; cases v with
        | inl w => trivial
        | inr q => exact hy q)⟩
  refine Subgroup.mem_map.mpr ⟨raw, ?_, ?_⟩
  · intro v
    cases v with
    | inl w => exact Subgroup.one_mem _
    | inr q => exact ThetaExpansion.finite_compact_le_iwasawa_compact_factor R q (hy q)
  · change scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
        (amalgamation F R.A.zeta12 R.A.primitive_zeta12 raw) = u
    change scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
        (amalgamation F R.A.zeta12 R.A.primitive_zeta12 x) = u at hxu
    rw [← hxu]
    obtain ⟨e, _, _, herule⟩ := scalar_quotient_commutes_with_amalgamation
      F R.A.zeta12 R.A.primitive_zeta12
    apply e.injective
    rw [herule, herule]
    congr 1
    ext v
    cases v with
    | inl w =>
      change KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (Sum.inl w) 1 =
        KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (Sum.inl w) (x (Sum.inl w))
      rw [hx.1 w]
    | inr q => exact he q

variable (F ζ hζ)

def level : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ := by
  let J := ActualFiniteFactor.productSubgroup F ζ hζ (refined F ζ hζ P C)
  have hc := ActualFiniteFactor.productSubgroup_compact_open F ζ hζ (refined F ζ hζ P C)
  rw [finite_eq F ζ hζ] at hc
  exact ⟨⟨J.comap (KPGlobalTorusFunctionData.finitePart F ζ hζ).subtype, hc.2⟩, hc.1⟩

theorem globalLevel_eq : KPGlobalTorusFunctionData.globalLevel F ζ hζ (level F ζ hζ P C) =
    ActualFiniteFactor.productSubgroup F ζ hζ (refined F ζ hζ P C) := by
  change ((ActualFiniteFactor.productSubgroup F ζ hζ (refined F ζ hζ P C)).comap
      (KPGlobalTorusFunctionData.finitePart F ζ hζ).subtype).map
        (KPGlobalTorusFunctionData.finitePart F ζ hζ).subtype = _
  rw [Subgroup.map_comap_eq]
  apply inf_eq_right.mpr
  rw [Subgroup.range_subtype, ← finite_eq F ζ hζ]
  exact ActualFiniteFactor.productSubgroup_le_finite F ζ hζ _

theorem scalar_fixed (g u : KPGlobalTorusFunctionData.G F ζ hζ)
    (hu : u ∈ KPGlobalTorusFunctionData.globalLevel F ζ hζ (level F ζ hζ P C)) :
    RawSource.scalarValue F ζ hζ P C (g * u) = RawSource.scalarValue F ζ hζ P C g := by
  rw [globalLevel_eq] at hu
  exact RawSource.scalarValue_right_product F ζ hζ P C g u (refined_le F ζ hζ P C hu)

end DedekindZetaZeroFree.EisensteinReferenceSections.SourceLevels

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.CompactInvariance
section








noncomputable section
open scoped Classical NumberField Topology
open NumberField IsDedekindDomain
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace DedekindZetaZeroFree.EisensteinReferenceSections.CompactSource
open KPAdelicCoverRestrictedProduct KPGlobalTorusFiniteStages
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12

theorem arch_fixed (w : InfinitePlace F)
    (k : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inl w))
    (hk : k ∈ ThetaExpansion.complexSU2Compact R w)
    (g : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inl w)) :
    LocalCovariance.arch F ζ hζ w (g * k) = LocalCovariance.arch F ζ hζ w g := by
  let J : Subgroup (KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inl w)) := {
    carrier := {k | ∀ g, LocalCovariance.arch F ζ hζ w (g * k) = LocalCovariance.arch F ζ hζ w g}
    one_mem' := by intro g; rw [mul_one]
    mul_mem' := by intro k l hk hl g; rw [← mul_assoc, hl, hk]
    inv_mem' := by
      intro k hk g
      have h := hk (g * k⁻¹)
      simpa using h.symm }
  have hJ : ThetaExpansion.complexSU2Compact R w ≤ J := by
    apply (Subgroup.closure_le J).2
    rintro k ⟨a, rfl⟩ g
    exact LocalCovariance.arch_right_su2 F ζ hζ w a g
  exact hJ hk g

theorem value_right_arch (g u : RestrictedCover F ζ hζ)
    (hu : ∀ q, u (Sum.inr q) = 1)
    (hk : ∀ w, u (Sum.inl w) ∈ ThetaExpansion.complexSU2Compact R w) :
    RawSource.value F ζ hζ P C (g * u) = RawSource.value F ζ hζ P C g := by
  have ht : SourceTensor.evaluatedTensor F ζ hζ P C (g * u) =
      SourceTensor.evaluatedTensor F ζ hζ P C g := by
    apply SourceTensor.evaluatedTensor_congr
    intro q
    change (LocalSeed.finite F ζ hζ P C q).val
      (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (g (Sum.inr q) * u (Sum.inr q))) = _
    rw [hu, mul_one]
  rw [RawSource.value, RawSource.value, ht]
  congr 1
  apply Finset.prod_congr rfl
  intro w _
  exact arch_fixed R w _ (hk w) _

theorem scalar_spherical (hC : C.exceptional = R.A.Sf)
    (q : HeightOneSpectrum (𝓞 F)) (hq : q ∉ R.A.Sf)
    (k : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr q))
    (hk : k ∈ compact F ζ hζ (Sum.inr q)) (g : KPGlobalTorusFunctionData.G F ζ hζ) :
    RawSource.scalarValue F ζ hζ P C (g * scalarQuotient F ζ hζ (localInjection F ζ hζ (Sum.inr q) k)) =
      RawSource.scalarValue F ζ hζ P C g := by
  apply RawSource.scalarValue_right_spherical F ζ hζ P C q (by simpa [hC] using hq) k hk
  exact FrozenTorus.outside_good R.A q hq

theorem sourceLevel_le :
    KPGlobalTorusFunctionData.globalLevel F ζ hζ (SourceLevels.level F ζ hζ P C) ≤
      ThetaExpansion.fullProductCompact R := by
  rw [SourceLevels.globalLevel_eq]
  exact SourceLevels.refined_compact_le R P C

end DedekindZetaZeroFree.EisensteinReferenceSections.CompactSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.FiniteLocalSectionContinuity
section






noncomputable section
open scoped Classical NumberField Topology
open NumberField IsDedekindDomain
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1600000
namespace DedekindZetaZeroFree.EisensteinReferenceSections.FiniteSourceTopology
open KPAdelicCoverRestrictedProduct KPGlobalTorusFiniteStages
attribute [local instance] KPAdelicCoverRestrictedProduct.localTopology
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (P : CompatibleModelData F ζ hζ) (C : LocalFiberData F ζ hζ P)

 def finiteProjection : RestrictedCover F ζ hζ →* RestrictedCover F ζ hζ :=
  RestrictedProduct.mapAlongMonoidHom
    (KPLocalCover.CubicGL2Raw F ζ hζ) (KPLocalCover.CubicGL2Raw F ζ hζ)
    id Filter.tendsto_id
    (fun v => match v with | Sum.inl _ => 1 | Sum.inr _ => MonoidHom.id _)
    (Filter.Eventually.of_forall (by intro v a ha; cases v <;> simpa using ha))

 theorem finiteProjection_continuous : Continuous (finiteProjection F ζ hζ) := by
  unfold finiteProjection RestrictedProduct.mapAlongMonoidHom
  exact RestrictedProduct.mapAlong_continuous _ _ id Filter.tendsto_id _
    (Filter.Eventually.of_forall (by intro v a ha; cases v <;> simpa using ha))
    (fun v => by cases v <;> first | exact continuous_const | exact continuous_id)

 def finiteQuotient (g : RestrictedCover F ζ hζ) :
    KPGlobalTorusFunctionData.finitePart F ζ hζ :=
  ⟨scalarQuotient F ζ hζ (amalgamation F ζ hζ (finiteProjection F ζ hζ g)), by
    refine Subgroup.mem_map.mpr ⟨finiteProjection F ζ hζ g, ?_, rfl⟩
    simp only [Subgroup.mem_iInf, MonoidHom.mem_ker]
    intro w
    rfl⟩

 theorem finiteQuotient_continuous : Continuous (finiteQuotient F ζ hζ) := by
  exact ((QuotientGroup.continuous_mk.comp QuotientGroup.continuous_mk).comp
    (finiteProjection_continuous F ζ hζ)).subtype_mk _

 theorem finite_scalar_locallyConstant : IsLocallyConstant
    (fun g : KPGlobalTorusFunctionData.finitePart F ζ hζ => RawSource.scalarValue F ζ hζ P C g.val) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  let U := SourceLevels.level F ζ hζ P C
  have hc : Continuous (fun y : KPGlobalTorusFunctionData.finitePart F ζ hζ => g⁻¹*y) :=
    continuous_const.mul continuous_id
  have he : ∀ᶠ y in nhds g, g⁻¹*y ∈ U.toOpenSubgroup :=
    hc.continuousAt.preimage_mem_nhds (by simpa using U.toOpenSubgroup.isOpen.mem_nhds U.toOpenSubgroup.one_mem)
  filter_upwards [he] with y hy
  have hmem : (g⁻¹*y).val ∈ KPGlobalTorusFunctionData.globalLevel F ζ hζ U :=
    Subgroup.mem_map.mpr ⟨g⁻¹*y, hy, rfl⟩
  have hf := SourceLevels.scalar_fixed F ζ hζ P C g.val (g⁻¹*y).val hmem
  simpa using hf

 theorem finite_scalar_continuous : Continuous
    (fun g : KPGlobalTorusFunctionData.finitePart F ζ hζ => RawSource.scalarValue F ζ hζ P C g.val) :=
  (finite_scalar_locallyConstant F ζ hζ P C).continuous

 theorem value_factor (g : RestrictedCover F ζ hζ) :
    RawSource.value F ζ hζ P C g = RawSource.archProduct F ζ hζ g •
      RawSource.value F ζ hζ P C (finiteProjection F ζ hζ g) := by
  have ht : SourceTensor.evaluatedTensor F ζ hζ P C g =
      SourceTensor.evaluatedTensor F ζ hζ P C (finiteProjection F ζ hζ g) := by
    apply SourceTensor.evaluatedTensor_congr
    intro q
    rfl
  have ha : RawSource.archProduct F ζ hζ (finiteProjection F ζ hζ g) = 1 := by
    unfold RawSource.archProduct
    simp only [show ∀ w, (finiteProjection F ζ hζ g) (Sum.inl w) = 1 from fun _ => rfl,
      LocalCovariance.arch_one, Finset.prod_const_one]
  rw [RawSource.value, RawSource.value, ht, ha, one_smul]

 theorem scalar_raw_factor (g : RestrictedCover F ζ hζ) :
    RawSource.scalarValue F ζ hζ P C (scalarQuotient F ζ hζ (amalgamation F ζ hζ g)) =
      RawSource.archProduct F ζ hζ g * RawSource.scalarValue F ζ hζ P C (finiteQuotient F ζ hζ g).val := by
  unfold RawSource.scalarValue
  rw [RawSource.quotientValue_raw, value_factor, map_smul]
  rfl

end DedekindZetaZeroFree.EisensteinReferenceSections.FiniteSourceTopology

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.ScalarSections.UniformFiniteLevels
section







noncomputable section
open scoped Classical NumberField
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open NumberField IsDedekindDomain KPGlobalTorusFiniteStages KPAdelicCoverRestrictedProduct
variable {F : Type} [Field F] [NumberField F] (A : SArithmeticData F)
variable (P : CompatibleModelData F A.zeta12 A.primitive_zeta12)
variable (C : LocalFiberData F A.zeta12 A.primitive_zeta12 P)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
attribute [local instance] KPAdelicCoverRestrictedProduct.pglLocalTopology
attribute [local instance] KPAdelicCoverRestrictedProduct.localTopology

private theorem local_compact_level (q : KPFinitePlace F) (f : Plus A P C (Sum.inr q)) :
    ∃ L : CompactOpenLevel (KPLocalExceptionalConstruction.ActualCover F A.zeta12 A.primitive_zeta12 q),
      ∀ (k : L.toOpenSubgroup) g, f.val (g * k.val) = f.val g := by
  obtain ⟨U, hU⟩ := f.property.2
  obtain ⟨L, hL⟩ := KPLocalPrincipalSeriesCuspidalExclusion.actual_cover_compact_open_basis
    F A.zeta12 A.primitive_zeta12 q (depth F A.zeta12 A.primitive_zeta12 q)
    (depth_admissible F A.zeta12 A.primitive_zeta12 q) (U : Set _) U.mem_nhds_one
  exact ⟨L, fun k g => congrFun (hU k.val (hL k.property)) g⟩

 def pureComponent (s : RestrictedTensorSimple.Level (bad A P C))
    (x : ∀ j : s.val, Plus A P C j.val) (v : KPHilbert.Place F) : Plus A P C v :=
  if h : v ∈ s.val then x ⟨v, h⟩ else plusReference A P C v

 theorem exists_pure_product_level (s : RestrictedTensorSimple.Level (bad A P C))
    (x : ∀ j : s.val, Plus A P C j.val) :
    ∃ D : ActualFiniteFactor.ProductLevelData F A.zeta12 A.primitive_zeta12,
      ∀ q (k : (D.localLevel q).toOpenSubgroup) g,
        (pureComponent A P C s x (Sum.inr q)).val (g * k.val) =
          (pureComponent A P C s x (Sum.inr q)).val g := by
  choose L hL using fun q => local_compact_level A P C q (pureComponent A P C s x (Sum.inr q))
  have hfin : ∀ᶠ q in Filter.cofinite, Sum.inr q ∉ s.val := by
    apply Filter.eventually_cofinite.mpr
    convert s.val.finite_toSet.preimage Sum.inr_injective.injOn using 1
    ext q
    simp
  let D : ActualFiniteFactor.ProductLevelData F A.zeta12 A.primitive_zeta12 :=
    ⟨fun q => if h : Sum.inr q ∈ s.val then L q else (C.canonical q).iwasawa.compact, by
      filter_upwards [hfin, (bad_finite F).eventually_cofinite_notMem] with q hq hb
      simp only [dif_neg hq]
      have hnot : q ∉ C.exceptional := by
        intro h
        apply hq
        apply s.property
        simp [bad, KPGlobalResidualConstruction.ScalarAbsorption.fullBad, h]
      obtain ⟨ht, hc⟩ := C.actual_compact q hnot
      rw [hc]
      change (KPLocalExceptionalConstruction.actualGoodCompactSplit F A.zeta12 A.primitive_zeta12 q ht).range =
        (finiteCompact F A.zeta12 A.primitive_zeta12 q).map
          (KPPGLLocalCover.coverQuotient F A.zeta12 A.primitive_zeta12 (Sum.inr q))
      simp only [finiteCompact, dif_neg hb]
      rw [KPLocalExceptionalConstruction.actualGoodCompactSplit, MonoidHom.range_comp]⟩
  refine ⟨D, ?_⟩
  intro q k g
  by_cases hq : Sum.inr q ∈ s.val
  · have hk : k.val ∈ (L q).toOpenSubgroup := by simpa only [D, dif_pos hq] using k.property
    exact hL q ⟨k.val, hk⟩ g
  · have hk : k.val ∈ (C.canonical q).iwasawa.compact.toOpenSubgroup := by
      simpa only [D, dif_neg hq] using k.property
    have hnot : q ∉ C.exceptional := by
      intro h
      apply hq
      apply s.property
      simp [bad, KPGlobalResidualConstruction.ScalarAbsorption.fullBad, h]
    have hf := congrArg (fun f : Plus A P C (Sum.inr q) => f.val g)
      (plusReference_fixed A P C q hnot ⟨k.val, hk⟩)
    change (plusReference A P C (Sum.inr q)).val (g * k.val) =
      (plusReference A P C (Sum.inr q)).val g at hf
    simpa only [pureComponent, dite_eq_right hq] using hf

 theorem pure_raw_fixed (s : RestrictedTensorSimple.Level (bad A P C))
    (x : ∀ j : s.val, Plus A P C j.val) (g u : Raw A)
    (harch : ∀ w, u (Sum.inl w) = 1)
    (hfinite : ∀ q, (pureComponent A P C s x (Sum.inr q)).val
      (KPPGLLocalCover.coverQuotient F A.zeta12 A.primitive_zeta12 (Sum.inr q) (g (Sum.inr q) * u (Sum.inr q))) =
      (pureComponent A P C s x (Sum.inr q)).val
        (KPPGLLocalCover.coverQuotient F A.zeta12 A.primitive_zeta12 (Sum.inr q) (g (Sum.inr q)))) :
    rawCoreInsertion A P C (RestrictedTensorSimple.stageInclusion _ _ _ s (PiTensorProduct.tprod ℂ x)) (g * u) =
      rawCoreInsertion A P C (RestrictedTensorSimple.stageInclusion _ _ _ s (PiTensorProduct.tprod ℂ x)) g := by
  obtain ⟨v, hv⟩ := exists_reference_stage A P C g
  let t : RestrictedTensorSimple.Level (bad A P C) := ⟨s.val ∪ v.val, s.property.trans Finset.subset_union_left⟩
  have hst : s ≤ t := Finset.subset_union_left
  let y : ∀ j : t.val, Plus A P C j.val := fun j => pureComponent A P C s x j.val
  have he : RestrictedTensorSimple.stageInclusion (Plus A P C) (plusReference A P C) (bad A P C) t
      (PiTensorProduct.tprod ℂ y) =
      RestrictedTensorSimple.stageInclusion (Plus A P C) (plusReference A P C) (bad A P C) s
        (PiTensorProduct.tprod ℂ x) := by
    change RestrictedTensorSimple.stageInclusion (Plus A P C) (plusReference A P C) (bad A P C) t
      (PiTensorProduct.tprod ℂ (fun j : t.val => if h : j.val ∈ s.val then x ⟨j.val, h⟩
        else plusReference A P C j.val)) = _
    have hi := RestrictedTensorSimple.insert_pure (Plus A P C) (plusReference A P C) s.val t.val hst x
    have hi' := congrArg (RestrictedTensorSimple.stageInclusion (Plus A P C)
      (plusReference A P C) (bad A P C) t) hi
    convert hi'.symm.trans Module.DirectLimit.of_f using 1
    · congr 2
      funext j
      split_ifs <;> rfl
    · rfl
  have hloc (j : KPHilbert.Place F) :
      localValue A P C j ((g * u) j) (pureComponent A P C s x j) =
      localValue A P C j (g j) (pureComponent A P C s x j) := by
    cases j with
    | inl w => change localValue A P C _ (g _ * u _) _ = _; rw [harch, mul_one]
    | inr q => exact hfinite q
  have ht : ∀ j, j ∉ t.val → localValue A P C j (g j) (plusReference A P C j) = reference A P C j :=
    fun j hj => hv j (fun h => hj (Finset.mem_union_right _ h))
  have ht' : ∀ j, j ∉ t.val → localValue A P C j ((g * u) j) (plusReference A P C j) = reference A P C j := by
    intro j hj
    have hjs : j ∉ s.val := fun h => hj (Finset.mem_union_left _ h)
    simpa only [pureComponent, dif_neg hjs] using (hloc j).trans (by
      simpa only [pureComponent, dif_neg hjs] using ht j hj)
  rw [← he, rawCoreInsertion_stage A P C t _ (g * u) ht', rawCoreInsertion_stage A P C t _ g ht]
  have hm : (fun j : t.val => localValueMap A P C j.val ((g * u) j.val) (y j)) =
      (fun j : t.val => localValueMap A P C j.val (g j.val) (y j)) := by
    funext j
    exact hloc j.val
  simp only [rawStageValue, LinearMap.comp_apply, PiTensorProduct.map_tprod, hm]

 theorem pure_quotientCoreValue_uniform_level (s : RestrictedTensorSimple.Level (bad A P C))
    (x : ∀ j : s.val, Plus A P C j.val) :
    ∃ J : KPGlobalTorusFunctionData.FiniteLevel F A.zeta12 A.primitive_zeta12,
      ∀ g (j : KPGlobalTorusFunctionData.globalLevel F A.zeta12 A.primitive_zeta12 J),
        quotientCoreValue A P C (RestrictedTensorSimple.stageInclusion _ _ _ s (PiTensorProduct.tprod ℂ x))
          (g * j.val) =
        quotientCoreValue A P C (RestrictedTensorSimple.stageInclusion _ _ _ s (PiTensorProduct.tprod ℂ x)) g := by
  obtain ⟨D, hD⟩ := exists_pure_product_level A P C s x
  have hc := ActualFiniteFactor.productSubgroup_compact_open F A.zeta12 A.primitive_zeta12 D
  rw [EisensteinReferenceSections.SourceLevels.finite_eq F A.zeta12 A.primitive_zeta12] at hc
  let J : KPGlobalTorusFunctionData.FiniteLevel F A.zeta12 A.primitive_zeta12 :=
    ⟨⟨(ActualFiniteFactor.productSubgroup F A.zeta12 A.primitive_zeta12 D).comap
      (KPGlobalTorusFunctionData.finitePart F A.zeta12 A.primitive_zeta12).subtype, hc.2⟩, hc.1⟩
  refine ⟨J, ?_⟩
  intro g j
  obtain ⟨u, hu, heu⟩ := j.property
  obtain ⟨raw, hr, he⟩ := hu
  have hj : scalarQuotient F A.zeta12 A.primitive_zeta12
      (amalgamation F A.zeta12 A.primitive_zeta12 raw) = j.val := he.trans heu
  rw [← hj]
  induction g using QuotientGroup.induction_on with
  | H g =>
    induction g using QuotientGroup.induction_on with
    | H g =>
      change quotientCoreValue A P C _
        (scalarQuotient F A.zeta12 A.primitive_zeta12 (amalgamation F A.zeta12 A.primitive_zeta12 g) *
        scalarQuotient F A.zeta12 A.primitive_zeta12 (amalgamation F A.zeta12 A.primitive_zeta12 raw)) = _
      rw [← map_mul, ← map_mul, quotientCoreValue_raw]
      apply pure_raw_fixed A P C s x g raw hr.1
      intro q
      rw [map_mul]
      exact hD q ⟨_, Subgroup.mem_iInf.mp hr.2 q⟩ _

 def commonLevel (J L : KPGlobalTorusFunctionData.FiniteLevel F A.zeta12 A.primitive_zeta12) :
    KPGlobalTorusFunctionData.FiniteLevel F A.zeta12 A.primitive_zeta12 :=
  ⟨J.toOpenSubgroup ⊓ L.toOpenSubgroup, J.isCompact.inter_right L.toOpenSubgroup.isClosed⟩

 theorem stage_quotientCoreValue_uniform_level (s : RestrictedTensorSimple.Level (bad A P C))
    (x : RestrictedTensorSimple.Stage (Plus A P C) s.val) :
    ∃ J : KPGlobalTorusFunctionData.FiniteLevel F A.zeta12 A.primitive_zeta12,
      ∀ g (j : KPGlobalTorusFunctionData.globalLevel F A.zeta12 A.primitive_zeta12 J),
        quotientCoreValue A P C (RestrictedTensorSimple.stageInclusion _ _ _ s x) (g * j.val) =
          quotientCoreValue A P C (RestrictedTensorSimple.stageInclusion _ _ _ s x) g := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    obtain ⟨J, hJ⟩ := pure_quotientCoreValue_uniform_level A P C s x
    refine ⟨J, ?_⟩
    intro g j
    change (quotientCoreEvaluator A P C (RestrictedTensorSimple.stageInclusion _ _ _ s
      (c • PiTensorProduct.tprod ℂ x))) _ = (quotientCoreEvaluator A P C
        (RestrictedTensorSimple.stageInclusion _ _ _ s (c • PiTensorProduct.tprod ℂ x))) g
    simp only [map_smul, Pi.smul_apply]
    exact congrArg (fun a : ℂ => c • a) (hJ g j)
  | add x y hx hy =>
    obtain ⟨J, hJ⟩ := hx
    obtain ⟨L, hL⟩ := hy
    refine ⟨commonLevel A J L, ?_⟩
    intro g j
    change (quotientCoreEvaluator A P C (RestrictedTensorSimple.stageInclusion _ _ _ s (x + y))) _ =
      (quotientCoreEvaluator A P C (RestrictedTensorSimple.stageInclusion _ _ _ s (x + y))) g
    simp only [map_add, Pi.add_apply]
    exact congrArg₂ (fun a b : ℂ => a + b)
      (hJ g ⟨j.val, Subgroup.map_mono inf_le_left j.property⟩)
      (hL g ⟨j.val, Subgroup.map_mono inf_le_right j.property⟩)

theorem quotientCoreValue_uniform_level
    (x : RestrictedTensorSimple.Core (Plus A P C) (plusReference A P C) (bad A P C)) :
    ∃ J : KPGlobalTorusFunctionData.FiniteLevel F A.zeta12 A.primitive_zeta12,
      ∀ g u, u ∈ KPGlobalTorusFunctionData.globalLevel F A.zeta12 A.primitive_zeta12 J →
        quotientCoreEvaluator A P C x (g * u) = quotientCoreEvaluator A P C x g := by
  letI : Nonempty (RestrictedTensorSimple.Level (bad A P C)) := ⟨⟨bad A P C, le_rfl⟩⟩
  induction x using Module.DirectLimit.induction_on with
  | ih s x =>
    obtain ⟨J, hJ⟩ := stage_quotientCoreValue_uniform_level A P C s x
    exact ⟨J, fun g u hu => hJ g ⟨u, hu⟩⟩
end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.SectionContinuity
section






noncomputable section
open scoped Classical NumberField Topology Matrix.Norms.Elementwise
open NumberField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace DedekindZetaZeroFree.EisensteinReferenceSections.SourceContinuity
open KPAdelicCoverRestrictedProduct KPGlobalTorusFiniteStages
attribute [local instance] KPAdelicCoverRestrictedProduct.localTopology
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (P : CompatibleModelData F ζ hζ) (C : LocalFiberData F ζ hζ P)

 theorem principal_continuous (s : ℝ) (f : KPCplxPrincipalSeriesCharts.PrincipalSeries s) :
    Continuous (fun g : KPCplxCharacterHaar.ComplexGL2 => f g) := by
  have hf := ((KPCplxPrincipalSeriesCharts.principalSeries_mem_iff s f).mp f.property).2.continuousOn
  have hm : Continuous (fun g : KPCplxCharacterHaar.ComplexGL2 =>
      (g : Matrix (Fin 2) (Fin 2) ℂ)) := Units.continuous_val
  have hd : ∀ g : KPCplxCharacterHaar.ComplexGL2, (g : Matrix (Fin 2) (Fin 2) ℂ).det ≠ 0 := by
    intro g
    exact Matrix.GeneralLinearGroup.det_ne_zero g
  have hc := hf.comp_continuous hm hd
  convert hc using 1
  funext g
  dsimp only [Function.comp_def, KPCplxPrincipalSeriesCharts.matrixFunction]
  rw [dif_pos (hd g)]
  exact congrArg (fun g : KPCplxCharacterHaar.ComplexGL2 => f g) (Units.ext rfl)

 theorem arch_continuous (w : InfinitePlace F) : Continuous (LocalCovariance.arch F ζ hζ w) := by
  letI : TopologicalSpace (rootsOfUnity 3 F) := ⊥
  letI : DiscreteTopology (rootsOfUnity 3 F) := ⟨rfl⟩
  have hc : Continuous (KPLocalChartTopology.complexCoordinates F ζ hζ w) := continuous_induced_dom
  have hm : Continuous (LocalCovariance.complexMatrix F ζ hζ w) := by
    have hg : Continuous (fun g : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inl w) => g.g) :=
      continuous_fst.comp hc
    have he := (InfinitePlace.Completion.isometryEquivComplexOfIsComplex
      (KPHilbert.infinite_isComplex F ζ hζ w)).continuous
    apply Units.continuous_iff.mpr
    constructor
    · have hv : Continuous (fun g : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inl w) =>
          (g.g : Matrix (Fin 2) (Fin 2) w.Completion)) := Units.continuous_val.comp hg
      apply continuous_pi
      intro i
      apply continuous_pi
      intro j
      exact he.comp ((continuous_apply j).comp ((continuous_apply i).comp hv))
    · have hv : Continuous (fun g : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inl w) =>
          g.g.inv) := Units.continuous_coe_inv.comp hg
      apply continuous_pi
      intro i
      apply continuous_pi
      intro j
      exact he.comp ((continuous_apply j).comp ((continuous_apply i).comp hv))
  have hphase : Continuous (fun g : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inl w) =>
      (KPSourceConvention.ordinaryGenuineCharacter F ζ hζ g.epsilon : ℂ)) :=
    (continuous_of_discreteTopology : Continuous (fun ε : rootsOfUnity 3 F =>
      (KPSourceConvention.ordinaryGenuineCharacter F ζ hζ ε : ℂ))).comp (continuous_snd.comp hc)
  exact hphase.mul ((principal_continuous _ (KPCplxPrincipalSeriesCharts.sphericalSection _)).comp hm)

 theorem archProduct_continuous : Continuous (RawSource.archProduct F ζ hζ) := by
  unfold RawSource.archProduct
  apply continuous_finsetProd
  intro w _
  exact (arch_continuous F ζ hζ w).comp (RestrictedProduct.continuous_eval _)

 theorem scalar_continuous : Continuous (RawSource.scalarValue F ζ hζ P C) := by
  apply (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
  apply (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
  change Continuous (fun g : RestrictedCover F ζ hζ =>
    RawSource.scalarValue F ζ hζ P C (scalarQuotient F ζ hζ (amalgamation F ζ hζ g)))
  simp_rw [FiniteSourceTopology.scalar_raw_factor]
  exact (archProduct_continuous F ζ hζ).mul
    ((FiniteSourceTopology.finite_scalar_continuous F ζ hζ P C).comp
      (FiniteSourceTopology.finiteQuotient_continuous F ζ hζ))

end DedekindZetaZeroFree.EisensteinReferenceSections.SourceContinuity

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.Height.ContinuityAndSmoothness
section







noncomputable section
open scoped NumberField Classical NNReal
open NumberField
namespace DedekindZetaZeroFree.HeightGeometry
open ThetaExpansion MomentSources
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem height_continuous (R : PrincipalMellin.ActualRecipe S η) : Continuous (iwasawaLogHeight R) :=
  logModulus_continuous F R.A.zeta12 R.A.primitive_zeta12 (fullProductIwasawaData R)

theorem height_right_chart_smooth (R : PrincipalMellin.ActualRecipe S η) (g : Group R) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z => iwasawaLogHeight R (g * KPGlobalResidualConstruction.archChart
        F R.A.zeta12 R.A.primitive_zeta12 z)) (KPGlobalResidualConstruction.archDomain F) :=
  logModulus_right_chart_smooth F R.A.zeta12 R.A.primitive_zeta12
    (fullProductIwasawaData R) (complex_compact_lift_mem_full_product_compact R) g
end DedekindZetaZeroFree.HeightGeometry

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.IwasawaHeightRegularity
section






noncomputable section
namespace DedekindZetaZeroFree.ThetaExpansion
open MomentSources NumberField
open scoped Classical NumberField Topology
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem iwasawa_log_height_regular (R : PrincipalMellin.ActualRecipe S η) :
    Continuous (iwasawaLogHeight R) ∧
    ∀ g, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => iwasawaLogHeight R (g * KPGlobalResidualConstruction.archChart
        F R.A.zeta12 R.A.primitive_zeta12 x))
      (KPGlobalResidualConstruction.archDomain F) := by
  exact ⟨HeightGeometry.height_continuous R,
    HeightGeometry.height_right_chart_smooth R⟩

end DedekindZetaZeroFree.ThetaExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.Unramified.SphericalEulerNormalization
section







namespace DedekindZetaZeroFree.KPGlobalGoodEulerFactor

open KPLocalStoneVonNeumann KPLocalPrincipalSeries MeasureTheory
open scoped Valued

noncomputable section

def convergenceChamber : Set ℂ := {s | -(1 / 6 : ℝ) < s.re}

def sphericalCoefficient (q m : ℝ) (s : ℂ) : ℂ :=
  (m : ℂ) *
    (1 - Complex.exp ((-2 - 6 * s) * (Real.log q : ℂ))) /
    (1 - Complex.exp ((-1 - 6 * s) * (Real.log q : ℂ)))

def traceSelfDualIntegerMass (q : ℝ) (differentExponent : ℕ) : ℝ :=
  q ^ (-(differentExponent : ℝ) / 2)

@[simp] theorem traceSelfDualIntegerMass_unramified (q : ℝ) :
    traceSelfDualIntegerMass q 0 = 1 := by
  simp [traceSelfDualIntegerMass]

variable {K : Type*} [Field K] [CharZero K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [MeasurableSpace K]
variable {G H D : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CommGroup D] [Finite D]
variable {T : LocalHeisenbergData H D}

end

end DedekindZetaZeroFree.KPGlobalGoodEulerFactor

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.Global.FiniteSetEnlargement
section










noncomputable section
namespace DedekindZetaZeroFree.KPGlobalFiniteSIntertwiner

open IsDedekindDomain Filter
open scoped NumberField Topology TensorProduct Classical

variable (F : Type) [Field F] [NumberField F]

def residueSize (v : HeightOneSpectrum (𝓞 F)) : ℝ :=
  Ideal.absNorm v.asIdeal

def goodFactor (v : HeightOneSpectrum (𝓞 F)) (s : ℂ) : ℂ :=
  KPGlobalGoodEulerFactor.sphericalCoefficient (residueSize F v) 1 s

def enlargementFactor (S T : Finset (HeightOneSpectrum (𝓞 F))) (s : ℂ) : ℂ :=
  ∏ v ∈ T \ S, goodFactor F v s

abbrev normalizer
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (S : Finset (HeightOneSpectrum (𝓞 F))) : ℂ → ℂ :=
  GlobalZetaNormalizer.exceptionalNormalizer  F ζ hζ S

def residueNormalizer
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (S : Finset (HeightOneSpectrum (𝓞 F))) : ℂ :=
  (PositiveZetaResidue.exteriorResidue F S : ℂ) /
    (6 * GlobalZetaNormalizer.exteriorZeta  F ζ hζ S 2)

theorem residueNormalizer_pos
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    (residueNormalizer F  ζ hζ S).im = 0 ∧
    0 < (residueNormalizer F  ζ hζ S).re := by
  obtain ⟨ε, hε, hd, hm, hg, heq, hzero, him, hre, hrest⟩ :=
    GlobalZetaNormalizer.positive_simple_exceptional_normalizer  F ζ hζ S
  exact ⟨by simpa [residueNormalizer, hzero] using him,
    by simpa [residueNormalizer, hzero] using hre⟩

section TensorFormulas

universe u v
variable (V : KPHilbert.Place F → Type u) (W : KPHilbert.Place F → Type v)
  [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]

end TensorFormulas

end DedekindZetaZeroFree.KPGlobalFiniteSIntertwiner

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.Residues.RationalVectorCofactor
section








noncomputable section
open scoped NumberField Classical
open MeasureTheory ValuativeRel
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue.ActualCofactor
open KPLocalPrincipalSeries KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPRankOneShellRepair

private theorem finite_image_at_one_nonzero
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (q : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F))
    (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
    (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
    (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1) :
    ∃ f : sectionSpace S.borel P .plus 0,
      (actualCanonicalForwardMap F ζ hζ q S P μ hμ f).val 1 ≠ 0 := by
  have hn := (actual_zero_maps_nonzero F ζ hζ q S P μ hμ).1
  have hex : ∃ (f : sectionSpace S.borel P .plus 0) (g : ActualCover F ζ hζ q),
      (actualCanonicalForwardMap F ζ hζ q S P μ hμ f).val g ≠ 0 := by
    by_contra he
    push Not at he
    apply hn
    ext f g h
    exact congrArg (fun v => v.val h) (he f g)
  obtain ⟨f,g,hg⟩ := hex
  refine ⟨IPlus S.borel P g f, ?_⟩
  have he := actualCanonicalForwardLinear_intertwines F ζ hζ q S P μ hμ g f
  change (actualCanonicalForwardLinear F ζ hζ q S P μ hμ (IPlus S.borel P g f)).val 1 ≠ 0
  rw [he]
  change (actualCanonicalForwardMap F ζ hζ q S P μ hμ f).val (1 * g) ≠ 0
  simpa only [one_mul] using hg

private theorem finite_tensor_nonzero
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (P₀ : KPGlobalTorusFiniteStages.CompatibleModelData F ζ hζ)
    (C₀ : KPGlobalTorusFiniteStages.LocalFiberData F ζ hζ P₀)
    (E : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)))
    (y : ∀ q : E, KPGlobalTorusFiniteStages.LocalFiber F ζ hζ P₀ C₀ q.val)
    (hy : ∀ q, y q ≠ 0) : PiTensorProduct.tprod ℂ y ≠ 0 := by
  have hex (q : E) : ∃ t : actualTorus F ζ hζ q.val, (y q).val t ≠ 0 := by
    by_contra he
    push Not at he
    apply hy q
    apply Subtype.ext
    funext t
    exact he t
  choose t ht using hex
  let e : ∀ q : E, KPGlobalTorusFiniteStages.LocalFiber F ζ hζ P₀ C₀ q.val →ₗ[ℂ] ℂ := fun q =>
    { toFun := fun v => v.val (t q)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let L := PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℂ E ℂ).compLinearMap e)
  intro hz
  have he := congrArg L hz
  simp only [L, PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply, map_zero] at he
  exact (Finset.prod_ne_zero_iff.mpr (fun q _ => ht q)) he

private theorem actual_rational_image_nonzero
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (P₀ : KPGlobalTorusFiniteStages.CompatibleModelData F ζ hζ)
    (C₀ : KPGlobalTorusFiniteStages.LocalFiberData F ζ hζ P₀)
    (E : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)))
    (hE : C₀.exceptional ⊆ E)
    (y : ∀ q : E, KPGlobalTorusFiniteStages.LocalFiber F ζ hζ P₀ C₀ q.val)
    (hy : ∀ q, y q ≠ 0) :
    ∃ t : KPGlobalTorusFunctionData.E F ζ hζ,
      ((PrincipalOfKP.ResidueCoreBridge.CanonicalBinding.productUnitaryToRational F ζ hζ P₀
        (KPGlobalTorusFiniteStages.finiteTensorRealization F ζ hζ P₀ C₀ E hE
          (PiTensorProduct.tprod ℂ y))).val.val t) ≠ 0 := by
  have hn := finite_tensor_nonzero F ζ hζ P₀ C₀ E y hy
  have hp : KPGlobalTorusFiniteStages.finiteTensorRealization F ζ hζ P₀ C₀ E hE
      (PiTensorProduct.tprod ℂ y) ≠ 0 := by
    intro hz
    apply hn
    exact (KPGlobalTorusFiniteStages.finiteTensorRealization_injective F ζ hζ P₀ C₀ E hE)
      (hz.trans (map_zero _).symm)
  have hr : PrincipalOfKP.ResidueCoreBridge.CanonicalBinding.productUnitaryToRational F ζ hζ P₀
      (KPGlobalTorusFiniteStages.finiteTensorRealization F ζ hζ P₀ C₀ E hE
        (PiTensorProduct.tprod ℂ y)) ≠ 0 := by
    intro hz
    apply hp
    exact (PrincipalOfKP.ResidueCoreBridge.CanonicalBinding.productUnitaryToRational_injective F ζ hζ P₀)
      (hz.trans (map_zero _).symm)
  by_contra he
  push Not at he
  apply hr
  apply Subtype.ext
  apply Subtype.ext
  funext t
  exact he t

theorem unit_mass (F : Type) [Field F] [NumberField F]
    (q : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)) :
    Measure.addHaarMeasure (finiteCompletionIntegersPositiveCompacts F q)
      ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1 := by
  have he : (valuation (LocalField F q)).integer = (q.adicCompletionIntegers F).toSubring := by
    let : (Valued.v : Valuation (LocalField F q) (WithZero (Multiplicative ℤ))).Compatible :=
      Valuation.Compatible.ofValuation _
    ext x
    change valuation (LocalField F q) x ≤ 1 ↔ Valued.v x ≤ 1
    exact (ValuativeRel.isEquiv (valuation (LocalField F q)) (Valued.v)).le_one_iff_le_one
  rw [he]
  exact Measure.addHaarMeasure_self (K₀ := finiteCompletionIntegersPositiveCompacts F q)

private theorem actual_finite_output_rational_nonzero
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (P₀ : KPGlobalTorusFiniteStages.CompatibleModelData F ζ hζ)
    (C₀ : KPGlobalTorusFiniteStages.LocalFiberData F ζ hζ P₀)
    (E : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)))
    (hE : C₀.exceptional ⊆ E) :
    let μ : ∀ q : E, Measure (LocalField F q.val) := fun q =>
      Measure.addHaarMeasure (finiteCompletionIntegersPositiveCompacts F q.val)
    ∃ (f : ∀ q : E, sectionSpace (C₀.canonical q.val).borel (C₀.polarization q.val) .plus 0)
      (t : KPGlobalTorusFunctionData.E F ζ hζ),
      ((PrincipalOfKP.ResidueCoreBridge.CanonicalBinding.productUnitaryToRational F ζ hζ P₀
        (KPGlobalTorusFiniteStages.finiteTensorRealization F ζ hζ P₀ C₀ E hE
          (PiTensorProduct.tprod ℂ (fun q => (localHalfDifferentFactor F q.val : ℂ) •
            (actualCanonicalForwardMap F ζ hζ q.val (C₀.canonical q.val) (C₀.polarization q.val)
              (μ q) (unit_mass F q.val) (f q)).val 1)))).val.val t) ≠ 0 := by
  dsimp only
  let μ : ∀ q : E, Measure (LocalField F q.val) := fun q =>
    Measure.addHaarMeasure (finiteCompletionIntegersPositiveCompacts F q.val)
  let : ∀ q : E, (μ q).IsAddHaarMeasure := fun q => inferInstance
  have hex (q : E) := finite_image_at_one_nonzero F ζ hζ q.val (C₀.canonical q.val)
    (C₀.polarization q.val) (μ q) (unit_mass F q.val)
  choose f hf using hex
  obtain ⟨t,ht⟩ := actual_rational_image_nonzero F ζ hζ P₀ C₀ E hE
    (fun q => (localHalfDifferentFactor F q.val : ℂ) •
      (actualCanonicalForwardMap F ζ hζ q.val (C₀.canonical q.val) (C₀.polarization q.val)
        (μ q) (unit_mass F q.val) (f q)).val 1)
    (fun q => smul_ne_zero (Complex.ofReal_ne_zero.mpr (localHalfDifferentFactor_pos F q.val).ne') (hf q))
  exact ⟨f,t,ht⟩

private theorem finite_laurent_multilinear_regular
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (L : MultilinearMap (RingHom.id ℂ) V ℂ)
    (N : ι → Finset ℤ) (v : ∀ i, ℤ → V i)
    (a : ∀ _i, ℤ → ℂ → ℂ) (ha : ∀ i n, Differentiable ℂ (a i n))
    (d : ι → ℂ → ℂ) (hd : ∀ i, Differentiable ℂ (d i))
    (hd0 : ∀ i, d i 0 ≠ 0) :
    MeromorphicOn (fun s => L (fun i => (d i s)⁻¹ • ∑ n ∈ N i, a i n s • v i n)) Set.univ ∧
      AnalyticAt ℂ (fun s => L (fun i => (d i s)⁻¹ • ∑ n ∈ N i, a i n s • v i n)) 0 := by
  have he (s : ℂ) : L (fun i => (d i s)⁻¹ • ∑ n ∈ N i, a i n s • v i n) =
      (∏ i, (d i s)⁻¹) * ∑ r ∈ Fintype.piFinset N, (∏ i, a i (r i) s) * L (fun i => v i (r i)) := by
    rw [L.map_smul_univ, L.map_sum_finset, Finset.sum_congr rfl
      (fun r _ => L.map_smul_univ (fun i => a i (r i) s) (fun i => v i (r i)))]
    rfl
  simp_rw [he]
  have hn : AnalyticOnNhd ℂ
      (fun s => ∑ r ∈ Fintype.piFinset N, (∏ i, a i (r i) s) * L (fun i => v i (r i))) Set.univ := by
    intro s _
    apply Finset.analyticAt_fun_sum
    intro r _
    exact (Finset.analyticAt_fun_prod Finset.univ (fun i _ => (ha i (r i)).analyticAt s)).mul analyticAt_const
  constructor
  · intro s _
    have hm : MeromorphicAt (fun s => ∏ i, (d i s)⁻¹) s := by
      have hprod : MeromorphicAt (∏ i, (d i)⁻¹) s :=
        MeromorphicAt.prod (fun i _ => ((hd i).analyticAt s).meromorphicAt.inv)
      convert hprod using 1
      funext z
      simp
    exact hm.mul (hn s (Set.mem_univ s)).meromorphicAt
  · exact (Finset.analyticAt_fun_prod Finset.univ
      (fun i _ => ((hd i).analyticAt 0).inv (hd0 i))).mul (hn 0 (Set.mem_univ 0))

open KPRankOneShellContinuation
open _root_.DedekindZetaZeroFree.KPRankOneShellContinuation renaming eval_diff → eval_diff
open _root_.DedekindZetaZeroFree.KPRankOneShellContinuation renaming denom_diff → denom_diff

private theorem actual_local_vector_expansion
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (q : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F))
    (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
    (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
    (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1)
    (φ : compactPicture S.borel P S.iwasawa .plus)
    (k : S.iwasawa.compact.toOpenSubgroup) :
    ∃ (N : Finset ℤ) (v : ℤ → InducedModule P), ∀ s : ℂ,
      (actualCanonicalContinued F q ζ hζ S P μ hμ .plus s φ).val k =
        (denominator (LocalField F q) .plus s)⁻¹ •
          ∑ n ∈ N, (evaluationUnit (LocalField F q) .plus s : ℂ)^n • v n := by
  obtain ⟨J,hJ,hφ⟩ := actual_common_level F ζ hζ q S P .plus φ
  let p := actualCanonicalLevelNumerator F ζ hζ q S P J hJ μ hμ .plus
  refine ⟨p.support,fun n => (((p n) ⟨φ,hφ⟩).val.val k),?_⟩
  intro s
  rw [actualCanonicalContinued_eq_level F q ζ hζ S P μ hμ .plus s J hJ ⟨φ,hφ⟩]
  apply Subtype.ext
  funext t
  simp [continuedLevel,evaluate,Finsupp.sum,p]

def rationalStageEval
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (P₀ : KPGlobalTorusFiniteStages.CompatibleModelData F ζ hζ)
    (C₀ : KPGlobalTorusFiniteStages.LocalFiberData F ζ hζ P₀)
    (E : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)))
    (hE : C₀.exceptional ⊆ E) (t : KPGlobalTorusFunctionData.E F ζ hζ) :
    MultilinearMap (RingHom.id ℂ) (fun q : E => KPGlobalTorusFiniteStages.LocalFiber F ζ hζ P₀ C₀ q.val) ℂ :=
  let ev : smoothRationalFiber F ζ hζ →ₗ[ℂ] ℂ :=
    { toFun := fun v => v.val.val t
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  (ev.comp ((PrincipalOfKP.ResidueCoreBridge.CanonicalBinding.productUnitaryToRational F ζ hζ P₀).comp
    (KPGlobalTorusFiniteStages.finiteTensorRealization F ζ hζ P₀ C₀ E hE))).compMultilinearMap
    (PiTensorProduct.tprod ℂ)

 theorem actual_rational_family_regular
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (P₀ : KPGlobalTorusFiniteStages.CompatibleModelData F ζ hζ)
    (C₀ : KPGlobalTorusFiniteStages.LocalFiberData F ζ hζ P₀)
    (E : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)))
    (hE : C₀.exceptional ⊆ E)
    (μ : ∀ q : E, Measure (LocalField F q.val)) [∀ q : E, (μ q).IsAddHaarMeasure]
    (hμ : ∀ q : E, μ q ((valuation (LocalField F q.val)).integer : Set (LocalField F q.val)) = 1)
    (φ : ∀ q : E, compactPicture (C₀.canonical q.val).borel (C₀.polarization q.val)
      (C₀.canonical q.val).iwasawa .plus)
    (k : ∀ q : E, (C₀.canonical q.val).iwasawa.compact.toOpenSubgroup)
    (t : KPGlobalTorusFunctionData.E F ζ hζ) :
    let b : ℂ → ℂ := fun s => rationalStageEval F ζ hζ P₀ C₀ E hE t
      (fun q => (localHalfDifferentFactor F q.val : ℂ) •
        (actualCanonicalContinued F q.val ζ hζ (C₀.canonical q.val) (C₀.polarization q.val)
          (μ q) (hμ q) .plus s (φ q)).val (k q))
    MeromorphicOn b Set.univ ∧ AnalyticAt ℂ b 0 := by
  dsimp only
  have hex (q : E) := actual_local_vector_expansion F ζ hζ q.val (C₀.canonical q.val)
    (C₀.polarization q.val) (μ q) (hμ q) (φ q) (k q)
  choose N v hv using hex
  have he (s : ℂ) (q : E) : (localHalfDifferentFactor F q.val : ℂ) •
      (actualCanonicalContinued F q.val ζ hζ (C₀.canonical q.val) (C₀.polarization q.val)
        (μ q) (hμ q) .plus s (φ q)).val (k q) =
      (denominator (LocalField F q.val) .plus s)⁻¹ • ∑ n ∈ N q,
        (evaluationUnit (LocalField F q.val) .plus s : ℂ)^n •
          ((localHalfDifferentFactor F q.val : ℂ) • v q n) := by
    rw [hv, smul_comm, Finset.smul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro n _
    exact smul_comm _ _ _
  simp_rw [he]
  apply finite_laurent_multilinear_regular
  · intro q n
    exact (eval_diff (LocalField F q.val) .plus).zpow (Or.inl (fun s => Units.ne_zero _))
  · intro q
    exact denom_diff (LocalField F q.val) .plus
  · intro q
    exact denominator_ne_zero_at_zero (LocalField F q.val) .plus

private theorem compact_zero_at_one
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (q : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F))
    (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
    (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
    (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1)
    (f : sectionSpace S.borel P .plus 0) :
    (actualCanonicalContinued F q ζ hζ S P μ hμ .plus 0
      ((compactTrivialization S.borel P S.iwasawa .plus 0).symm f)).val 1 =
    (actualCanonicalForwardMap F ζ hζ q S P μ hμ f).val 1 := by
  let v := actualCanonicalContinued F q ζ hζ S P μ hμ .plus 0
    ((compactTrivialization S.borel P S.iwasawa .plus 0).symm f)
  have he := (compactTrivialization S.borel P S.iwasawa .minus 0).symm_apply_apply v
  change v.val 1 = (actualCanonicalForwardLinear F ζ hζ q S P μ hμ f).val 1
  rw [forwardIntegralLinear_eq_continuationWitness]
  exact (congrArg (fun v : compactPicture S.borel P S.iwasawa .minus => v.val 1) he).symm

theorem actual_rational_nonzero_cofactor
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (P₀ : KPGlobalTorusFiniteStages.CompatibleModelData F ζ hζ)
    (C₀ : KPGlobalTorusFiniteStages.LocalFiberData F ζ hζ P₀)
    (E : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)))
    (hE : C₀.exceptional ⊆ E) :
    let μ : ∀ q : E, Measure (LocalField F q.val) := fun q =>
      Measure.addHaarMeasure (finiteCompletionIntegersPositiveCompacts F q.val)
    ∃ (φ : ∀ q : E, compactPicture (C₀.canonical q.val).borel (C₀.polarization q.val)
        (C₀.canonical q.val).iwasawa .plus)
      (t : KPGlobalTorusFunctionData.E F ζ hζ) (b : ℂ → ℂ),
      MeromorphicOn b Set.univ ∧ AnalyticAt ℂ b 0 ∧ b 0 ≠ 0 ∧
      ∀ s : ℂ, b s = rationalStageEval F ζ hζ P₀ C₀ E hE t
        (fun q => (localHalfDifferentFactor F q.val : ℂ) •
          (actualCanonicalContinued F q.val ζ hζ (C₀.canonical q.val) (C₀.polarization q.val)
            (μ q) (unit_mass F q.val) .plus s (φ q)).val 1) *
        ∏ _w : NumberField.InfinitePlace F, 2 * (Real.pi : ℂ) / ((1/3 : ℂ) + 2*s) := by
  let μ : ∀ q : E, Measure (LocalField F q.val) := fun q =>
    Measure.addHaarMeasure (finiteCompletionIntegersPositiveCompacts F q.val)
  let : ∀ q : E, (μ q).IsAddHaarMeasure := fun q => inferInstance
  obtain ⟨f,t,ht⟩ := actual_finite_output_rational_nonzero F ζ hζ P₀ C₀ E hE
  let φ (q : E) := (compactTrivialization (C₀.canonical q.val).borel (C₀.polarization q.val)
    (C₀.canonical q.val).iwasawa .plus 0).symm (f q)
  let c : ℂ → ℂ := fun s => rationalStageEval F ζ hζ P₀ C₀ E hE t
    (fun q => (localHalfDifferentFactor F q.val : ℂ) •
      (actualCanonicalContinued F q.val ζ hζ (C₀.canonical q.val) (C₀.polarization q.val)
        (μ q) (unit_mass F q.val) .plus s (φ q)).val 1)
  have hc := actual_rational_family_regular F ζ hζ P₀ C₀ E hE μ
    (fun q => unit_mass F q.val) φ (fun _ => 1) t
  have hcn : c 0 ≠ 0 := by
    dsimp [c,φ]
    simp_rw [compact_zero_at_one]
    exact ht
  let a : ℂ → ℂ := fun s => 2 * (Real.pi : ℂ) / ((1/3 : ℂ) + 2*s)
  have ha : MeromorphicOn a Set.univ := fun s _ =>
    analyticAt_const.meromorphicAt.div (by fun_prop)
  have ha0 : AnalyticAt ℂ a 0 := analyticAt_const.div (by fun_prop) (by norm_num)
  have han : a 0 ≠ 0 := by
    dsimp [a]
    exact div_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) (by norm_num)
  let b : ℂ → ℂ := fun s => c s * ∏ _w : NumberField.InfinitePlace F, a s
  refine ⟨φ,t,b,?_,?_,?_,fun _ => rfl⟩
  · intro s _
    have hp : MeromorphicAt (∏ _w : NumberField.InfinitePlace F, a) s :=
      MeromorphicAt.prod (fun _ _ => ha s (Set.mem_univ s))
    convert (hc.1 s (Set.mem_univ s)).mul hp using 1
    funext z
    simp [b,c]
  · exact hc.2.mul (Finset.analyticAt_fun_prod Finset.univ (fun _ _ => ha0))
  · exact mul_ne_zero hcn (Finset.prod_ne_zero_iff.mpr (fun _ _ => han))

end DedekindZetaZeroFree.KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue.ActualCofactor

end

end
