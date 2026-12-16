-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0507
public import DZ436.P0530
public import DZ436.P0523
public import DZ436.P0535
public import DZ436.P0244
public import DZ436.P0537
public import DZ436.P0356
public import DZ436.P0349
public import DZ436.P0488
public import DZ436.P0534
public import DZ436.P0512

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.Friedrichs.ProjectedTestPairings
section







noncomputable section
open scoped Classical NumberField ContDiff ENNReal
open MeasureTheory Topology
namespace DedekindZetaZeroFree.KPContFriedrichsChartProjectedPairings
open KPContLocalNorm KPContActualChartRestrictionDensity
open KPContSectorCoveredQuotientVocabulary KPContSectorPhaseComponentCharts
open KPContSectorSmoothFramesSupport KPContSectorLineL2Isometry
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}
private theorem overlap_mul (i : Fin (H.atlas U).componentCount)
    (γ δ : Component F ζ hζ U R P H i) (p : Space (KPCuspLogShape.dimension F * 3)) :
    overlapCoordinate F ζ hζ U R P H i (γ * δ) p =
      overlapCoordinate F ζ hζ U R P H i γ (overlapCoordinate F ζ hζ U R P H i δ p) := by
  simp only [overlapCoordinate, Homeomorph.apply_symm_apply, Subgroup.coe_mul, mul_smul]

def reynolds (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F)
    [Fintype (MulAction.stabilizer (Component F ζ hζ U R P H i) x)]
    (φ : Space (KPCuspLogShape.dimension F * 3) → ℂ) :
    Space (KPCuspLogShape.dimension F * 3) → ℂ := fun p =>
  (Nat.card (MulAction.stabilizer (Component F ζ hζ U R P H i) x) : ℂ)⁻¹ *
    ∑ σ : MulAction.stabilizer (Component F ζ hζ U R P H i) x,
      (chi F ζ hζ (((H.atlas U).line i).rho σ.val) : ℂ)⁻¹ *
        (KPCuspGenuineMonodromy.scalarFiber F ζ hζ U).starProjection
          (φ (overlapCoordinate F ζ hζ U R P H i σ.val p))

theorem reynolds_covariant (i : Fin (H.atlas U).componentCount)
    (x : SymmetricSpace F)
    [Fintype (MulAction.stabilizer (Component F ζ hζ U R P H i) x)]
    (φ : Space (KPCuspLogShape.dimension F * 3) → ℂ)
    (δ : MulAction.stabilizer (Component F ζ hζ U R P H i) x)
    (p : Space (KPCuspLogShape.dimension F * 3)) :
    reynolds i x φ (overlapCoordinate F ζ hζ U R P H i δ.val p) =
      (chi F ζ hζ (((H.atlas U).line i).rho δ.val) : ℂ) * reynolds i x φ p := by
  unfold reynolds
  rw [mul_left_comm (chi F ζ hζ (((H.atlas U).line i).rho δ.val) : ℂ)]
  congr 1
  rw [Finset.mul_sum]
  apply Fintype.sum_equiv (Equiv.mulRight δ)
  intro σ
  change (chi F ζ hζ (((H.atlas U).line i).rho σ.val) : ℂ)⁻¹ *
    (KPCuspGenuineMonodromy.scalarFiber F ζ hζ U).starProjection
      (φ (overlapCoordinate F ζ hζ U R P H i σ.val
        (overlapCoordinate F ζ hζ U R P H i δ.val p))) =
    (chi F ζ hζ (((H.atlas U).line i).rho δ.val) : ℂ) *
    ((chi F ζ hζ (((H.atlas U).line i).rho (σ.val * δ.val)) : ℂ)⁻¹ *
      (KPCuspGenuineMonodromy.scalarFiber F ζ hζ U).starProjection
        (φ (overlapCoordinate F ζ hζ U R P H i (σ.val * δ.val) p)))
  rw [overlap_mul, map_mul, map_mul, Circle.coe_mul, mul_inv_rev]
  have hd : (chi F ζ hζ (((H.atlas U).line i).rho δ.val) : ℂ) ≠ 0 := Circle.coe_ne_zero _
  field_simp

theorem reynolds_mem_fiber (i : Fin (H.atlas U).componentCount)
    (x : SymmetricSpace F)
    [Fintype (MulAction.stabilizer (Component F ζ hζ U R P H i) x)]
    (φ : Space (KPCuspLogShape.dimension F * 3) → ℂ)
    (p : Space (KPCuspLogShape.dimension F * 3)) :
    reynolds i x φ p ∈ KPCuspGenuineMonodromy.scalarFiber F ζ hζ U := by
  unfold reynolds
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro σ _
  exact Submodule.smul_mem _ _ (Submodule.starProjection_apply_mem _ _)

private theorem overlap_smooth (i : Fin (H.atlas U).componentCount)
    (γ : Component F ζ hζ U R P H i) :
    ContDiff ℝ (⊤ : ℕ∞) (overlapCoordinate F ζ hζ U R P H i γ) := by
  exact (CoreChartLocalizers.CutoffConstruction.ChartDensityConstruction.coordinates_symm_contDiff _).comp
    ((CoreChartLocalizers.CutoffConstruction.StabilizerLinearization.rational_action_contDiff F γ.val).comp
      (CoreChartLocalizers.CutoffConstruction.ChartDensityConstruction.coordinates_contDiff _))

theorem reynolds_smooth (i : Fin (H.atlas U).componentCount)
    (x : SymmetricSpace F)
    [Fintype (MulAction.stabilizer (Component F ζ hζ U R P H i) x)]
    (φ : Space (KPCuspLogShape.dimension F * 3) → ℂ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    ContDiff ℝ (⊤ : ℕ∞) (reynolds i x φ) := by
  apply ContDiff.mul contDiff_const
  apply ContDiff.sum
  intro σ _
  apply ContDiff.mul contDiff_const
  exact ((KPCuspGenuineMonodromy.scalarFiber F ζ hζ U).starProjection.restrictScalars ℝ).contDiff.comp
    (hφ.comp (overlap_smooth i σ.val))

def overlapHomeomorph (i : Fin (H.atlas U).componentCount)
    (γ : Component F ζ hζ U R P H i) :
    Space (KPCuspLogShape.dimension F * 3) ≃ₜ Space (KPCuspLogShape.dimension F * 3) := by
  letI : ContinuousConstSMul (KPCuspArithmetic.PGL2 F) (SymmetricSpace F) :=
    ⟨KPCuspSiegel.continuous_action F⟩
  exact ((coordinates F).trans (Homeomorph.smul γ.val)).trans (coordinates F).symm

theorem reynolds_support (i : Fin (H.atlas U).componentCount)
    (x : SymmetricSpace F)
    [Fintype (MulAction.stabilizer (Component F ζ hζ U R P H i) x)]
    (φ : Space (KPCuspLogShape.dimension F * 3) → ℂ) (hφ : HasCompactSupport φ) :
    HasCompactSupport (reynolds i x φ) ∧
      tsupport (reynolds i x φ) ⊆ ⋃ σ : MulAction.stabilizer (Component F ζ hζ U R P H i) x,
        overlapHomeomorph i σ.val⁻¹ '' tsupport φ := by
  let K := ⋃ σ : MulAction.stabilizer (Component F ζ hζ U R P H i) x,
    overlapHomeomorph i σ.val⁻¹ '' tsupport φ
  have hK : IsCompact K := isCompact_iUnion fun σ =>
    hφ.image (overlapHomeomorph i σ.val⁻¹).continuous
  have hz : ∀ p ∉ K, reynolds i x φ p = 0 := by
    intro p hp
    have hzero : ∀ σ : MulAction.stabilizer (Component F ζ hζ U R P H i) x,
        φ (overlapCoordinate F ζ hζ U R P H i σ.val p) = 0 := by
      intro σ
      apply image_eq_zero_of_notMem_tsupport
      intro hn
      apply hp
      refine Set.mem_iUnion.mpr ⟨σ, overlapCoordinate F ζ hζ U R P H i σ.val p, hn, ?_⟩
      change overlapCoordinate F ζ hζ U R P H i σ.val⁻¹
        (overlapCoordinate F ζ hζ U R P H i σ.val p) = p
      simp only [overlapCoordinate, Homeomorph.apply_symm_apply, Subgroup.coe_inv,
        inv_smul_smul, Homeomorph.symm_apply_apply]
    simp [reynolds, hzero]
  have hs : tsupport (reynolds i x φ) ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro p hp
    by_contra hn
    exact hp (hz p hn)
  exact ⟨hK.of_isClosed_subset isClosed_closure hs, hs⟩

theorem overlap_preserving (i : Fin (H.atlas U).componentCount)
    (γ : Component F ζ hζ U R P H i) :
    MeasurePreserving (overlapCoordinate F ζ hζ U R P H i γ)
      (volume.withDensity (fun p => ENNReal.ofReal (density F p)))
      (volume.withDensity (fun p => ENNReal.ofReal (density F p))) := by
  have hc : MeasurePreserving (coordinates F)
      (volume.withDensity (fun p => ENNReal.ofReal (density F p)))
      (KPArch.hyperbolicVolume (KPCuspLogShape.dimension F)) :=
    ⟨(coordinates F).continuous.measurable, metric_volume F⟩
  exact (hc.symm (coordinates F).toMeasurableEquiv).comp
    ((KPFiniteAdelicCuspEnds.arch_smul_measurePreserving F γ.val).comp hc)
private theorem fiber_projection_pairing (w t : ℂ)
    (hw : w ∈ KPCuspGenuineMonodromy.scalarFiber F ζ hζ U) :
    w * star ((KPCuspGenuineMonodromy.scalarFiber F ζ hζ U).starProjection t) =
      w * star t := by
  have h := Submodule.inner_starProjection_left_eq_right
    (KPCuspGenuineMonodromy.scalarFiber F ζ hζ U) w t
  rw [Submodule.starProjection_eq_self_iff.mpr hw] at h
  have hc := congrArg star h
  simpa only [RCLike.inner_apply', Complex.star_def, star_mul, map_mul, Complex.conj_conj, mul_comm] using hc.symm

theorem reynolds_fixed (i : Fin (H.atlas U).componentCount)
    (x : SymmetricSpace F)
    [Fintype (MulAction.stabilizer (Component F ζ hζ U R P H i) x)]
    (φ : Space (KPCuspLogShape.dimension F * 3) → ℂ)
    (hφ : ∀ p, φ p ∈ KPCuspGenuineMonodromy.scalarFiber F ζ hζ U)
    (hcov : ∀ σ : MulAction.stabilizer (Component F ζ hζ U R P H i) x, ∀ p,
      φ (overlapCoordinate F ζ hζ U R P H i σ.val p) =
        (chi F ζ hζ (((H.atlas U).line i).rho σ.val) : ℂ) * φ p)
    (p : Space (KPCuspLogShape.dimension F * 3)) : reynolds i x φ p = φ p := by
  have hterm : ∀ σ : MulAction.stabilizer (Component F ζ hζ U R P H i) x,
    (chi F ζ hζ (((H.atlas U).line i).rho σ.val) : ℂ)⁻¹ *
      (KPCuspGenuineMonodromy.scalarFiber F ζ hζ U).starProjection
        (φ (overlapCoordinate F ζ hζ U R P H i σ.val p)) = φ p := by
    intro σ
    rw [Submodule.starProjection_eq_self_iff.mpr (hφ _), hcov]
    rw [← mul_assoc, inv_mul_cancel₀ (Circle.coe_ne_zero _), one_mul]
  simp only [reynolds, hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Nat.card_eq_fintype_card, ← mul_assoc,
    inv_mul_cancel₀ (by exact_mod_cast (Fintype.card_pos :
      0 < Fintype.card (MulAction.stabilizer (Component F ζ hζ U R P H i) x)).ne'), one_mul]
set_option synthInstance.maxHeartbeats 200000 in
private theorem chart_action_mem (i : Fin (H.atlas U).componentCount)
    (x : SymmetricSpace F) (O : OrbifoldChart F ζ hζ U R P H i x)
    (σ : MulAction.stabilizer (Component F ζ hζ U R P H i) x)
    (p : Space (KPCuspLogShape.dimension F * 3))
    (hp : p ∈ chartDomain F ζ hζ U R P H i x O) :
    overlapCoordinate F ζ hζ U R P H i σ.val p ∈ chartDomain F ζ hζ U R P H i x O := by
  let τ : MulAction.stabilizer (ArchComponent F ζ hζ U R P H i) x :=
    ⟨⟨complexProjectiveEmbedding F σ.val.val,
      ⟨σ.val.val, σ.val.property, rfl⟩⟩, by
      change complexProjectiveEmbedding F σ.val.val • x = x
      rw [complexProjectiveEmbedding_smul]
      exact σ.property⟩
  have h := Set.mem_image_of_mem (fun z : SymmetricSpace F => τ • z)
    (show coordinates F p ∈ O.neighborhood from hp)
  rw [O.invariant τ] at h
  change complexProjectiveEmbedding F σ.val.val • coordinates F p ∈ O.neighborhood at h
  simpa only [chartDomain, Set.mem_preimage, overlapCoordinate,
    Homeomorph.apply_symm_apply, complexProjectiveEmbedding_smul] using h

theorem reynolds_support_inside_chart (i : Fin (H.atlas U).componentCount)
    (x : SymmetricSpace F) (O : OrbifoldChart F ζ hζ U R P H i x)
    [Fintype (MulAction.stabilizer (Component F ζ hζ U R P H i) x)]
    (φ : Space (KPCuspLogShape.dimension F * 3) → ℂ) (hφ : HasCompactSupport φ)
    (hs : tsupport φ ⊆ chartDomain F ζ hζ U R P H i x O) :
    tsupport (reynolds i x φ) ⊆ chartDomain F ζ hζ U R P H i x O := by
  intro p hp
  obtain ⟨σ, q, hq, rfl⟩ := Set.mem_iUnion.mp ((reynolds_support i x φ hφ).2 hp)
  exact chart_action_mem i x O σ⁻¹ q (hs hq)

theorem chart_action_preserving (i : Fin (H.atlas U).componentCount)
    (x : SymmetricSpace F) (O : OrbifoldChart F ζ hζ U R P H i x)
    (σ : MulAction.stabilizer (Component F ζ hζ U R P H i) x) :
    MeasurePreserving (overlapCoordinate F ζ hζ U R P H i σ.val)
      ((volume.withDensity (fun p => ENNReal.ofReal (density F p))).restrict
        (chartDomain F ζ hζ U R P H i x O))
      ((volume.withDensity (fun p => ENNReal.ofReal (density F p))).restrict
        (chartDomain F ζ hζ U R P H i x O)) := by
  have he : overlapCoordinate F ζ hζ U R P H i σ.val ⁻¹'
      chartDomain F ζ hζ U R P H i x O = chartDomain F ζ hζ U R P H i x O := by
    ext p
    constructor
    · intro hp
      have h := chart_action_mem i x O σ⁻¹ _ hp
      simpa only [overlapCoordinate, Homeomorph.apply_symm_apply, Subgroup.coe_inv,
        inv_smul_smul, Homeomorph.symm_apply_apply] using h
    · exact chart_action_mem i x O σ p
  have h := (overlap_preserving i σ.val).restrict_preimage_emb
    (overlapHomeomorph i σ.val).measurableEmbedding (chartDomain F ζ hζ U R P H i x O)
  rwa [he] at h
private theorem reynolds_pairing_term (i : Fin (H.atlas U).componentCount)
    (x : SymmetricSpace F)
    (φ w : Space (KPCuspLogShape.dimension F * 3) → ℂ)
    (hw : ∀ p, w p ∈ KPCuspGenuineMonodromy.scalarFiber F ζ hζ U)
    (hcov : ∀ σ : MulAction.stabilizer (Component F ζ hζ U R P H i) x, ∀ p,
      w (overlapCoordinate F ζ hζ U R P H i σ.val p) =
        (chi F ζ hζ (((H.atlas U).line i).rho σ.val) : ℂ) * w p)
    (σ : MulAction.stabilizer (Component F ζ hζ U R P H i) x)
    (p : Space (KPCuspLogShape.dimension F * 3)) :
    w p * star ((chi F ζ hζ (((H.atlas U).line i).rho σ.val) : ℂ)⁻¹ *
      (KPCuspGenuineMonodromy.scalarFiber F ζ hζ U).starProjection
        (φ (overlapCoordinate F ζ hζ U R P H i σ.val p))) =
    w (overlapCoordinate F ζ hζ U R P H i σ.val p) *
      star (φ (overlapCoordinate F ζ hζ U R P H i σ.val p)) := by
  have hc : star (chi F ζ hζ (((H.atlas U).line i).rho σ.val) : ℂ)⁻¹ =
      (chi F ζ hζ (((H.atlas U).line i).rho σ.val) : ℂ) := by
    rw [← Circle.coe_inv, Complex.star_def, ← Circle.coe_inv_eq_conj, inv_inv]
  rw [star_mul, hc, hcov]
  calc
    _ = (chi F ζ hζ (((H.atlas U).line i).rho σ.val) : ℂ) *
        (w p * star ((KPCuspGenuineMonodromy.scalarFiber F ζ hζ U).starProjection
          (φ (overlapCoordinate F ζ hζ U R P H i σ.val p)))) := by ring
    _ = _ := by rw [fiber_projection_pairing _ _ (hw p)]; ring

theorem reynolds_integral_pairing (i : Fin (H.atlas U).componentCount)
    (x : SymmetricSpace F) (O : OrbifoldChart F ζ hζ U R P H i x)
    [Fintype (MulAction.stabilizer (Component F ζ hζ U R P H i) x)]
    (φ w : Space (KPCuspLogShape.dimension F * 3) → ℂ)
    (hw : ∀ p, w p ∈ KPCuspGenuineMonodromy.scalarFiber F ζ hζ U)
    (hcov : ∀ σ : MulAction.stabilizer (Component F ζ hζ U R P H i) x, ∀ p,
      w (overlapCoordinate F ζ hζ U R P H i σ.val p) =
        (chi F ζ hζ (((H.atlas U).line i).rho σ.val) : ℂ) * w p)
    (hi : Integrable (fun p => w p * star (φ p))
      ((volume.withDensity (fun p => ENNReal.ofReal (density F p))).restrict
        (chartDomain F ζ hζ U R P H i x O))) :
    (∫ p in chartDomain F ζ hζ U R P H i x O, w p * star (reynolds i x φ p)
      ∂volume.withDensity (fun p => ENNReal.ofReal (density F p))) =
    ∫ p in chartDomain F ζ hζ U R P H i x O, w p * star (φ p)
      ∂volume.withDensity (fun p => ENNReal.ofReal (density F p)) := by
  let G := MulAction.stabilizer (Component F ζ hζ U R P H i) x
  have he : ∀ p, w p * star (reynolds i x φ p) =
      (Nat.card G : ℂ)⁻¹ * ∑ σ : G,
        w (overlapCoordinate F ζ hζ U R P H i σ.val p) *
          star (φ (overlapCoordinate F ζ hζ U R P H i σ.val p)) := by
    intro p
    simp only [reynolds, Complex.star_def, map_mul, map_inv₀, map_natCast, map_sum]
    rw [mul_left_comm (w p), Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro σ _
    simpa only [Complex.star_def, map_mul, map_inv₀] using
      reynolds_pairing_term i x φ w hw hcov σ p
  simp_rw [he]
  have hci : ∀ σ : G, Integrable (fun p =>
      w (overlapCoordinate F ζ hζ U R P H i σ.val p) *
        star (φ (overlapCoordinate F ζ hζ U R P H i σ.val p)))
      ((volume.withDensity (fun p => ENNReal.ofReal (density F p))).restrict
        (chartDomain F ζ hζ U R P H i x O)) := fun σ =>
    (chart_action_preserving i x O σ).integrable_comp_emb
      (overlapHomeomorph i σ.val).measurableEmbedding |>.mpr hi
  rw [integral_const_mul, integral_finsetSum Finset.univ (fun σ _ => hci σ)]
  simp_rw [(chart_action_preserving i x O _).integral_comp
    (overlapHomeomorph i _).measurableEmbedding (fun p => w p * star (φ p))]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Nat.card_eq_fintype_card, ← mul_assoc,
    inv_mul_cancel₀ (by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card G).ne'), one_mul]

open KPContActualCotangentCountableShrinking KPContCotangentActualOverlap
open KPContCotangentActualGenuineTwistIsotropy KPContCotangentOverlapRationalBranches
open KPContActualSectorSmoothTestModules

private theorem central_commute (ε : rootsOfUnity 3 F)
    (c : KPCuspGenuineMonodromy.FiniteCover F ζ hζ) :
    KPCuspGenuineMonodromy.central F ζ hζ ε * c =
      c * KPCuspGenuineMonodromy.central F ζ hζ ε := by
  apply Subtype.ext
  exact (Subgroup.mem_center_iff.mp
    (KPAdelicCoverRestrictedProduct.pglCentralInjection_central F ζ hζ ⟨ε, rfl⟩) c).symm

set_option maxHeartbeats 1000000 in
private theorem root_ambiguity {i} {a b : LiftedChart (F := F) (ζ := ζ) (hζ := hζ)
    (U := U) (R := R) (P := P) (H := H) i} (e : Arrow a b)
    (v : KPCuspGenuineMonodromy.scalarFiber F ζ hζ U) :
    (KPCuspGenuineMonodromy.chi F ζ hζ (((H.atlas U).line i).rho e.gamma) : ℂ) * v.val =
      (KPCuspGenuineMonodromy.chi F ζ hζ e.root : ℂ) * v.val := by
  let ρ := ((H.atlas U).line i).rho
  obtain ⟨u, hu⟩ := ((H.atlas U).line i).finite_comparison e.gamma
  have he := e.finite_comparison.symm.trans hu
  rw [central_commute, central_commute] at he
  have hc : KPCuspGenuineMonodromy.central F ζ hζ e.root⁻¹ * e.levelLift.val =
      KPCuspGenuineMonodromy.central F ζ hζ (ρ e.gamma)⁻¹ * u.val := by
    apply mul_left_cancel (a := (H.atlas U).representative i)
    simpa [mul_assoc] using he
  have hh : KPCuspGenuineMonodromy.central F ζ hζ (ρ e.gamma * e.root⁻¹) =
      u.val * e.levelLift.val⁻¹ := by
    have hd := congrArg (fun z : KPCuspGenuineMonodromy.FiniteCover F ζ hζ =>
      KPCuspGenuineMonodromy.central F ζ hζ (ρ e.gamma) * z * e.levelLift.val⁻¹) hc
    simpa [map_mul, map_inv, mul_assoc] using hd
  have hm : KPCuspGenuineMonodromy.central F ζ hζ (ρ e.gamma * e.root⁻¹) ∈ U.toOpenSubgroup := by
    rw [hh]
    exact U.toOpenSubgroup.mul_mem u.property (U.toOpenSubgroup.inv_mem e.levelLift.property)
  have hv := v.property (ρ e.gamma * e.root⁻¹) hm
  have hd := congrArg (fun z : ℂ => (KPCuspGenuineMonodromy.chi F ζ hζ e.root : ℂ) * z) hv
  change (KPCuspGenuineMonodromy.chi F ζ hζ (ρ e.gamma) : ℂ) * v.val =
    (KPCuspGenuineMonodromy.chi F ζ hζ e.root : ℂ) * v.val
  simp only [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val] at hd
  rw [mul_comm (KPCuspGenuineMonodromy.chi F ζ hζ (ρ e.gamma) : ℂ),
    ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (Units.ne_zero _), one_mul] at hd
  exact hd

private theorem labeledA_smooth :
    ContDiff ℝ (⊤ : ℕ∞) (labeledA (placeEquiv F ζ hζ)) := by
  unfold labeledA
  fun_prop

private theorem labeledA_roundtrip (p : SymmetricSpace F) :
    labeledA (placeEquiv F ζ hζ) (labeledAInv (placeEquiv F ζ hζ) p) = p := by
  funext k
  simp [labeledA, labeledAInv]

private theorem lifted_scalar_covariant
    (a : ShrunkChart F ζ hζ U R P H)
    (f : SymmetricSpace F → ℂ)
    (hf : ∀ p, f p ∈ KPCuspGenuineMonodromy.scalarFiber F ζ hζ U)
    (he : ∀ σ : a.Isotropy, ∀ p,
      f ((σ.val : KPCuspArithmetic.PGL2 F) • p) =
        (chi F ζ hζ (((H.atlas U).line a.component).rho σ.val) : ℂ) * f p) :
    ScalarEquivariant a (fun p => f (labeledA (placeEquiv F ζ hζ) p.val)) := by
  intro γ p hp
  have h := he γ.val.1 (labeledA (placeEquiv F ζ hζ) p)
  have hr := root_ambiguity (isotropyArrow a γ)
    (⟨f (labeledA (placeEquiv F ζ hζ) p), hf _⟩ : KPCuspGenuineMonodromy.scalarFiber F ζ hζ U)
  change _ = (chi F ζ hζ (((H.atlas U).line a.component).rho γ.val.1.val) : ℂ) *
      f (labeledA (placeEquiv F ζ hζ) p) at h
  change (chi F ζ hζ (((H.atlas U).line a.component).rho γ.val.1.val) : ℂ) *
    f (labeledA (placeEquiv F ζ hζ) p) =
      (chi F ζ hζ γ.val.2 : ℂ) * f (labeledA (placeEquiv F ζ hζ) p) at hr
  rw [hr] at h
  simpa only [Arrow.psi, coordinateMap, isotropyArrow, isotropyChart,
    ChartKind.representative, inv_one, mul_one, one_mul,
    labeledA_roundtrip, Arrow.phase, mul_inv_cancel, map_one,
    chi_coe] using h

private theorem local_support_compact (a : ShrunkChart F ζ hζ U R P H)
    (f : SymmetricSpace F → ℂ) (hcompact : HasCompactSupport f)
    (hs : tsupport f ⊆ a.domain) :
    IsCompact (localSupport a (fun p => f (labeledA (placeEquiv F ζ hζ) p.val))) ∧
      localSupport a (fun p => f (labeledA (placeEquiv F ζ hζ) p.val)) ⊆ a.baseDomain := by
  let projection : SymmetricSpace F → KPFiniteCuspAtlas.rawXU F ζ hζ U :=
    fun p => (H.atlas U).components ⟨a.component, Quotient.mk _ p⟩
  have hp : Continuous projection :=
    (H.atlas U).components.continuous.comp (continuous_sigmaMk.comp continuous_quot_mk)
  have hK := hcompact.image hp
  have hsubset : localSupport a (fun p => f (labeledA (placeEquiv F ζ hζ) p.val)) ⊆
      projection '' tsupport f := by
    apply closure_minimal _ hK.isClosed
    rintro z ⟨p, ⟨hp, hn⟩, rfl⟩
    refine ⟨labeledA (placeEquiv F ζ hζ) p, subset_tsupport f hn, ?_⟩
    simp only [projection, KPContCotangentOverlapRationalBranches.q,
      (H.atlas U).components_formula]
    rfl
  refine ⟨hK.of_isClosed_subset isClosed_closure hsubset, ?_⟩
  intro z hz
  obtain ⟨p, hp, rfl⟩ := hsubset hz
  refine ⟨⟨p, hs hp⟩, ?_⟩
  simp only [projection, ShrunkChart.toBase, (H.atlas U).components_formula]
  rfl

theorem local_test_of_coefficient (a : ShrunkChart F ζ hζ U R P H)
    (f : SymmetricSpace F → ℂ) (hsm : ContDiff ℝ (⊤ : ℕ∞) f)
    (hcompact : HasCompactSupport f) (hs : tsupport f ⊆ a.domain)
    (hf : ∀ p, f p ∈ KPCuspGenuineMonodromy.scalarFiber F ζ hζ U)
    (he : ∀ σ : a.Isotropy, ∀ p,
      f ((σ.val : KPCuspArithmetic.PGL2 F) • p) =
        (chi F ζ hζ (((H.atlas U).line a.component).rho σ.val) : ℂ) * f p) :
    (fun p : omega a => f (labeledA (placeEquiv F ζ hζ) p.val)) ∈ localScalarTests a := by
  refine ⟨?_, lifted_scalar_covariant a f hf he, local_support_compact a f hcompact hs⟩
  exact ⟨_, (hsm.comp labeledA_smooth).contDiffOn, fun _ => rfl⟩

theorem global_test_of_coefficient
    (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ))
    (hμG : μG.IsHaarMeasure) (hR : R.adelicHaar = μG)
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H)
    (a : ShrunkChart F ζ hζ U R P H)
    (f : SymmetricSpace F → ℂ) (hsm : ContDiff ℝ (⊤ : ℕ∞) f)
    (hcompact : HasCompactSupport f) (hs : tsupport f ⊆ a.domain)
    (hf : ∀ p, f p ∈ KPCuspGenuineMonodromy.scalarFiber F ζ hζ U)
    (he : ∀ σ : a.Isotropy, ∀ p,
      f ((σ.val : KPCuspArithmetic.PGL2 F) • p) =
        (chi F ζ hζ (((H.atlas U).line a.component).rho σ.val) : ℂ) * f p) :
    ∃ t : S_U F ζ hζ U R P H,
      (∀ p : omega a, t.val a p = f (labeledA (placeEquiv F ζ hζ) p.val)) ∧
      scalarSupport t.val ⊆ a.baseDomain := by
  let l : localScalarTests a := ⟨_, local_test_of_coefficient a f hsm hcompact hs hf he⟩
  let t := scalarZeroExtension a l
  have h := kp_cont_actual_sector_smooth_test_modules F ζ hζ μG hμG U R hR P H realization
  refine ⟨t, ?_, ?_⟩
  · intro p
    exact congrFun (h.scalar_restriction_extension a l) p
  · rw [h.scalar_extension_support a l]
    exact (local_support_compact a f hcompact hs).2

theorem reynolds_global_test
    (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ))
    (hμG : μG.IsHaarMeasure) (hR : R.adelicHaar = μG)
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H)
    (a : ShrunkChart F ζ hζ U R P H)
    [Fintype a.Isotropy]
    (φ : Space (KPCuspLogShape.dimension F * 3) → ℂ)
    (hsm : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ)
    (hs : coordinates F '' tsupport φ ⊆ a.domain) :
    ∃ t : S_U F ζ hζ U R P H,
      (∀ p : omega a, t.val a p =
        reynolds a.component a.center φ
          ((coordinates F).symm (labeledA (placeEquiv F ζ hζ) p.val))) ∧
      scalarSupport t.val ⊆ a.baseDomain := by
  let f := fun p : SymmetricSpace F =>
    reynolds a.component a.center φ ((coordinates F).symm p)
  have hfsm : ContDiff ℝ (⊤ : ℕ∞) f :=
    (reynolds_smooth a.component a.center φ hsm).comp
      (CoreChartLocalizers.CutoffConstruction.ChartDensityConstruction.coordinates_symm_contDiff _)
  have hfc : HasCompactSupport f :=
    (reynolds_support a.component a.center φ hc).1.comp_homeomorph (coordinates F).symm
  have hfs : tsupport f ⊆ a.domain := by
    have hsupport : tsupport f = (coordinates F).symm ⁻¹' tsupport (reynolds a.component a.center φ) :=
      tsupport_comp_eq_preimage (reynolds a.component a.center φ) (coordinates F).symm
    rw [hsupport]
    intro p hp
    obtain ⟨σ, q, hq, heq⟩ := Set.mem_iUnion.mp
      ((reynolds_support a.component a.center φ hc).2 hp)
    have hqdom := hs (Set.mem_image_of_mem (coordinates F) hq)
    have hmem := Set.mem_image_of_mem
      (fun p : SymmetricSpace F => (σ.val⁻¹ : KPCuspArithmetic.PGL2 F) • p) hqdom
    have hinv := a.invariant σ⁻¹
    simp only [Subgroup.coe_inv] at hinv
    rw [hinv] at hmem
    have hpcoord := congrArg (coordinates F) heq
    simp only [overlapHomeomorph, Homeomorph.trans_apply, Homeomorph.smul_apply,
      Homeomorph.apply_symm_apply, Subgroup.coe_inv] at hpcoord
    rwa [hpcoord] at hmem
  have hff : ∀ p, f p ∈ KPCuspGenuineMonodromy.scalarFiber F ζ hζ U :=
    fun p => reynolds_mem_fiber a.component a.center φ _
  have hfe : ∀ σ : a.Isotropy, ∀ p,
      f ((σ.val : KPCuspArithmetic.PGL2 F) • p) =
        (chi F ζ hζ (((H.atlas U).line a.component).rho σ.val) : ℂ) * f p := by
    intro σ p
    simpa only [f, overlapCoordinate, Homeomorph.apply_symm_apply] using
      reynolds_covariant a.component a.center φ σ ((coordinates F).symm p)
  exact global_test_of_coefficient μG hμG hR realization a f hfsm hfc hfs hff hfe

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

theorem reynolds_phase_test
    (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ))
    (hμG : μG.IsHaarMeasure) (hR : R.adelicHaar = μG)
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H)
    (a : ShrunkChart F ζ hζ U R P H) [Fintype a.Isotropy]
    (m : PhaseSheets F ζ hζ U)
    (φ : Space (KPCuspLogShape.dimension F * 3) → ℂ)
    (hsm : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ)
    (hs : coordinates F '' tsupport φ ⊆ a.domain) :
    ∃ t : S_U F ζ hζ U R P H,
      (∀ p, coordinates F p ∈ a.domain →
        frameCoefficient F ζ hζ U R P H (scalarCovered t) a.component m p =
          reynolds a.component a.center φ p) ∧ scalarSupport t.val ⊆ a.baseDomain := by
  obtain ⟨ε, rfl⟩ := QuotientGroup.mk'_surjective (centralLevel F ζ hζ U) m
  obtain ⟨t, ht, hts⟩ := reynolds_global_test μG hμG hR realization a φ hsm hc hs
  let t' : S_U F ζ hζ U R P H := (chi F ζ hζ ε : ℂ)⁻¹ • t
  have hP := kp_cont_actual_sector_smooth_test_modules F ζ hζ μG hμG U R hR P H realization
  refine ⟨t', ?_, (hP.scalar_smul_support _ t).trans hts⟩
  intro p hp
  have htval := ht (KPContActualCotangentPieceHilbertSum.coordinates a ⟨coordinates F p, hp⟩)
  have hsection : (scalarSections t a.component).val (coordinates F p) =
      reynolds a.component a.center φ p := by
    have hrep := congrFun (congrFun (hP.scalar_represented t) a)
      (KPContActualCotangentPieceHilbertSum.coordinates a ⟨coordinates F p, hp⟩)
    rw [sectionFields_apply] at hrep
    have he : labeledA (placeEquiv F ζ hζ)
      (KPContActualCotangentPieceHilbertSum.coordinates a ⟨coordinates F p, hp⟩).val = coordinates F p := by
      funext k
      simp [KPContActualCotangentPieceHilbertSum.coordinates, labeledA, labeledAInv]
    rw [he] at hrep htval
    simpa only [Homeomorph.symm_apply_apply] using hrep.trans htval
  change frameCoefficient F ζ hζ U R P H (scalarCovered t') a.component
    (phaseClass F ζ hζ U ε) p = _
  rw [frameCoefficient_class, hP.covered_realization]
  have hsmul : (scalarSections t' a.component).val (coordinates F p) =
      (chi F ζ hζ ε : ℂ)⁻¹ * (scalarSections t a.component).val (coordinates F p) := by
    simp only [t', map_smul, Pi.smul_apply]
    rfl
  rw [hsmul, hsection, ← mul_assoc, mul_inv_cancel₀ (Circle.coe_ne_zero _), one_mul]

private theorem orbifold_action_mem (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P) (i : Fin (H.atlas U).componentCount)
    (x : SymmetricSpace F) (O : OrbifoldChart F ζ hζ U R P H i x)
    (σ : MulAction.stabilizer (Component F ζ hζ U R P H i) x)
    (y : SymmetricSpace F) (hy : y ∈ O.neighborhood) :
    (σ.val : KPCuspArithmetic.PGL2 F) • y ∈ O.neighborhood := by
  let τ : MulAction.stabilizer (ArchComponent F ζ hζ U R P H i) x :=
    ⟨⟨complexProjectiveEmbedding F σ.val.val,
      ⟨σ.val.val, σ.val.property, rfl⟩⟩, by
      change complexProjectiveEmbedding F σ.val.val • x = x
      rw [complexProjectiveEmbedding_smul]
      exact σ.property⟩
  have h := Set.mem_image_of_mem (fun z : SymmetricSpace F => τ • z) hy
  rw [O.invariant τ] at h
  change complexProjectiveEmbedding F σ.val.val • y ∈ O.neighborhood at h
  simpa only [complexProjectiveEmbedding_smul] using h

private theorem supplied_compact_shrinking (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P) (i : Fin (H.atlas U).componentCount)
    (x : SymmetricSpace F) (O : OrbifoldChart F ζ hζ U R P H i x)
    (K : Set (SymmetricSpace F)) (hK : IsCompact K) (hKO : K ⊆ O.neighborhood) :
    ∃ a : ShrunkChart F ζ hζ U R P H,
      a.component = i ∧ a.center = x ∧ K ⊆ a.domain ∧ a.domain ⊆ O.neighborhood := by
  let G := MulAction.stabilizer (Component F ζ hζ U R P H i) x
  letI : Finite G := chart_stabilizer_finite F ζ hζ U R P H i x O
  letI := Fintype.ofFinite G
  let L := ⋃ g : G, (fun y : SymmetricSpace F => (g.val : KPCuspArithmetic.PGL2 F) • y) '' K
  have hLc : IsCompact L := isCompact_iUnion fun g =>
    hK.image (KPCuspSiegel.continuous_action F g.val.val)
  have hLO : L ⊆ O.neighborhood := by
    intro y hy
    obtain ⟨g, z, hz, rfl⟩ := Set.mem_iUnion.mp hy
    exact orbifold_action_mem F ζ hζ U R P H i x O g z (hKO hz)
  obtain ⟨W, hWo, hLW, hWsub, hWc⟩ :=
    exists_open_between_and_isCompact_closure hLc O.isOpen hLO
  let V := ⋂ g : G, (fun y : SymmetricSpace F => (g.val : KPCuspArithmetic.PGL2 F) • y) ⁻¹' W
  have hVo : IsOpen V := isOpen_iInter_of_finite fun g =>
    hWo.preimage (KPCuspSiegel.continuous_action F g.val.val)
  have hVW : V ⊆ W := by
    intro y hy
    simpa using Set.mem_iInter.mp hy (1 : G)
  have hKV : K ⊆ V := by
    intro y hy
    apply Set.mem_iInter.mpr
    intro g
    exact hLW (Set.mem_iUnion.mpr ⟨g, y, hy, rfl⟩)
  refine ⟨⟨i, x, O, V, hVo,
    hWc.of_isClosed_subset isClosed_closure (closure_mono hVW),
    (closure_mono hVW).trans hWsub, ?_⟩, rfl, rfl, hKV, subset_closure.trans ((closure_mono hVW).trans hWsub)⟩
  intro g
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    apply Set.mem_iInter.mpr
    intro h
    simpa only [Set.mem_preimage, Subgroup.coe_mul, ← mul_smul] using
      Set.mem_iInter.mp hz (h * g)
  · intro hy
    refine ⟨(g.val : KPCuspArithmetic.PGL2 F)⁻¹ • y, ?_, smul_inv_smul _ _⟩
    apply Set.mem_iInter.mpr
    intro h
    simpa only [Set.mem_preimage, Subgroup.coe_mul, Subgroup.coe_inv, ← mul_smul] using
      Set.mem_iInter.mp hy (h * g⁻¹)

private theorem shrinking_saturated (a : ShrunkChart F ζ hζ U R P H)
    (O : OrbifoldChart F ζ hζ U R P H a.component a.center)
    (hdom : a.domain ⊆ O.neighborhood) (p : SymmetricSpace F)
    (hp : p ∈ O.neighborhood)
    (hbase : (H.atlas U).components ⟨a.component, Quotient.mk _ p⟩ ∈ a.baseDomain) :
    p ∈ a.domain := by
  obtain ⟨y, hy⟩ := hbase
  have hh : Quotient.mk (MulAction.orbitRel
      (Component F ζ hζ U R P H a.component) (SymmetricSpace F)) y.val =
      Quotient.mk _ p := by
    have he : (H.atlas U).components ⟨a.component, Quotient.mk _ y.val⟩ =
      (H.atlas U).components ⟨a.component, Quotient.mk _ p⟩ := by
      simpa only [ShrunkChart.toBase, KPCuspSiegel.projection,
        (H.atlas U).components_formula] using hy
    exact eq_of_heq (Sigma.mk.inj ((H.atlas U).components.injective he)).2
  obtain ⟨g, hg⟩ := Quotient.exact hh
  change g • p = y.val at hg
  let g' : ArchComponent F ζ hζ U R P H a.component :=
    ⟨complexProjectiveEmbedding F g.val, Subgroup.mem_map.mpr ⟨g.val, g.property, rfl⟩⟩
  have hstab : g' ∈ MulAction.stabilizer _ a.center := by
    apply O.separated g'
    refine ⟨y.val, ⟨p, hp, ?_⟩, hdom y.property⟩
    change complexProjectiveEmbedding F g.val • p = y.val
    rw [complexProjectiveEmbedding_smul]
    exact hg
  have hgc : g ∈ a.Isotropy := by
    apply MulAction.mem_stabilizer_iff.mpr
    have h := MulAction.mem_stabilizer_iff.mp hstab
    change complexProjectiveEmbedding F g.val • a.center = a.center at h
    rwa [complexProjectiveEmbedding_smul] at h
  have h := Set.mem_image_of_mem
    (fun z : SymmetricSpace F => ((g⁻¹ : Component F ζ hζ U R P H a.component) :
      KPCuspArithmetic.PGL2 F) • z) y.property
  have hinv := a.invariant (⟨g, hgc⟩ : a.Isotropy)⁻¹
  simp only [Subgroup.coe_inv] at hinv
  simp only [Subgroup.coe_inv] at h
  rw [hinv] at h
  change g⁻¹ • y.val ∈ a.domain at h
  simpa only [← hg, inv_smul_smul] using h

private theorem test_coefficient_zero_off_base
    (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ))
    (hμG : μG.IsHaarMeasure) (hR : R.adelicHaar = μG)
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H)
    (t : S_U F ζ hζ U R P H) (a : ShrunkChart F ζ hζ U R P H)
    (ht : scalarSupport t.val ⊆ a.baseDomain)
    (m : PhaseSheets F ζ hζ U) (p : Space (KPCuspLogShape.dimension F * 3))
    (hp : basePoint F ζ hζ U R P H a.component p ∉ a.baseDomain) :
    frameCoefficient F ζ hζ U R P H (scalarCovered t) a.component m p = 0 := by
  have hP := kp_cont_actual_sector_smooth_test_modules F ζ hζ μG hμG U R hR P H realization
  have hn : sectionNorm F ζ hζ U R P H (scalarSections t)
      (basePoint F ζ hζ U R P H a.component p) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    rw [← hP.scalar_support t]
    exact fun h => hp (ht h)
  rw [basePoint, sectionNorm_component, norm_eq_zero] at hn
  obtain ⟨ε, rfl⟩ := QuotientGroup.mk'_surjective (centralLevel F ζ hζ U) m
  change frameCoefficient F ζ hζ U R P H (scalarCovered t) a.component
    (phaseClass F ζ hζ U ε) p = _
  rw [frameCoefficient_class, hP.covered_realization, hn, mul_zero]

theorem projected_test_exists
    (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ))
    (hμG : μG.IsHaarMeasure) (hR : R.adelicHaar = μG)
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H)
    (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F)
    (O : OrbifoldChart F ζ hζ U R P H i x) (m : PhaseSheets F ζ hζ U)
    (A : LocalBall (KPCuspLogShape.dimension F * 3))
    (hA : KPContLocalCubeEmbedding.closedCarrier A ⊆ chartDomain F ζ hζ U R P H i x O) :
    let G := MulAction.stabilizer (Component F ζ hζ U R P H i) x
    letI : Finite G := chart_stabilizer_finite F ζ hζ U R P H i x O
    letI := Fintype.ofFinite G
    ∀ φ : TestFunction A.toOpens ℂ ⊤, ∃ t : S_U F ζ hζ U R P H,
      (∀ p ∈ chartDomain F ζ hζ U R P H i x O,
        frameCoefficient F ζ hζ U R P H (scalarCovered t) i m p = reynolds i x φ p) ∧
      scalarSupport t.val ⊆ baseChartImage F ζ hζ U R P H i x O := by
  dsimp only
  intro φ
  obtain ⟨a, ha, hx, hK, hdom⟩ := supplied_compact_shrinking F ζ hζ U R P H i x O
    (coordinates F '' KPContLocalCubeEmbedding.closedCarrier A)
    ((isCompact_closedBall A.center A.radius).image (coordinates F).continuous)
    (by rintro y ⟨p, hp, rfl⟩; exact hA hp)
  rcases a with ⟨j, y, O', V, hVo, hVc, hVsub, hVi⟩
  dsimp only at ha hx
  subst j
  subst y
  let a : ShrunkChart F ζ hζ U R P H := ⟨i, x, O', V, hVo, hVc, hVsub, hVi⟩
  letI : Finite a.Isotropy := by
    change Finite (MulAction.stabilizer (Component F ζ hζ U R P H i) x)
    exact chart_stabilizer_finite F ζ hζ U R P H i x O
  letI : Fintype a.Isotropy := Fintype.ofFinite a.Isotropy
  have hs : coordinates F '' tsupport (fun p => φ p) ⊆ a.domain :=
    (Set.image_mono (φ.tsupport_subset.trans Metric.ball_subset_closedBall)).trans hK
  obtain ⟨t, ht, hts⟩ := reynolds_phase_test μG hμG hR realization a m φ φ.contDiff
    φ.hasCompactSupport hs
  have hbase : a.baseDomain ⊆ baseChartImage F ζ hζ U R P H i x O := by
    rintro z ⟨q, rfl⟩
    refine ⟨Quotient.mk _ q.val, ⟨q.val, hdom q.property, rfl⟩, ?_⟩
    simp only [ShrunkChart.toBase, (H.atlas U).components_formula]
    rfl
  refine ⟨t, ?_, hts.trans hbase⟩
  intro p hp
  by_cases hpa : coordinates F p ∈ a.domain
  · exact ht p hpa
  have hb : basePoint F ζ hζ U R P H i p ∉ a.baseDomain := by
    intro hb
    exact hpa (shrinking_saturated a O hdom _ hp hb)
  rw [test_coefficient_zero_off_base μG hμG hR realization t a hts m p hb]
  symm
  apply image_eq_zero_of_notMem_tsupport
  intro hpn
  obtain ⟨σ, q, hq, heq⟩ := Set.mem_iUnion.mp ((reynolds_support i x φ φ.hasCompactSupport).2 hpn)
  have hqdom := hs (Set.mem_image_of_mem (coordinates F) hq)
  have hmem := Set.mem_image_of_mem
    (fun p : SymmetricSpace F => (σ.val⁻¹ : KPCuspArithmetic.PGL2 F) • p) hqdom
  have hinv := a.invariant σ⁻¹
  simp only [Subgroup.coe_inv] at hinv
  rw [hinv] at hmem
  have hpcoord := congrArg (coordinates F) heq
  simp only [overlapHomeomorph, Homeomorph.trans_apply, Homeomorph.smul_apply,
    Homeomorph.apply_symm_apply, Subgroup.coe_inv] at hpcoord
  exact hpa (hpcoord ▸ hmem)

open KPContActualSectorTestEmbeddings
open TopologicalSpace

private theorem scalarPairing_continuous_iff_isQuotientMap {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] {q : X → Y} (hq : IsQuotientMap q)
    (f : Y → Z) : Continuous f ↔ Continuous (f ∘ q) := by
  refine ⟨fun h => h.comp hq.continuous, fun h => ?_⟩
  exact Continuous.mk fun s hs => by
    rw [← hq.isOpen_preimage]
    exact h.isOpen_preimage s hs

private theorem scalarPairing_chi_unit (i : Fin (H.atlas U).componentCount) (ε : rootsOfUnity 3 F) :
    ‖(KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ)‖ = 1 :=
  ((H.atlas U).line i).unitary ε

private theorem scalarPairing_inner_mul_mul_of_norm_one (c a b : ℂ) (hc : ‖c‖ = 1) :
    inner ℂ (c * a) (c * b) = inner ℂ a b := by
  rw [← smul_eq_mul, ← smul_eq_mul, inner_smul_left, inner_smul_right, ← mul_assoc]
  have h : (starRingEnd ℂ) c * c = 1 := by
    rw [RCLike.conj_mul, hc]
    simp
  rw [h, one_mul]

private theorem scalarPairing_scalarPair_covariant (s t : Sections F ζ hζ U R P H)
    (i : Fin (H.atlas U).componentCount)
    (γ : KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative i))
    (x : SymmetricSpace F) :
    inner ℂ ((s i).val ((γ : KPCuspArithmetic.PGL2 F) • x))
        ((t i).val ((γ : KPCuspArithmetic.PGL2 F) • x)) =
      inner ℂ ((s i).val x) ((t i).val x) := by
  rw [(s i).property.2 γ x, (t i).property.2 γ x]
  exact scalarPairing_inner_mul_mul_of_norm_one _ _ _ (scalarPairing_chi_unit (H := H) i (((H.atlas U).line i).rho γ))

 theorem scalarPairing_scalarPair_invariant (s t : Sections F ζ hζ U R P H)
    (i : Fin (H.atlas U).componentCount) (x y : SymmetricSpace F)
    (hxy : MulAction.orbitRel
      (KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative i))
      (SymmetricSpace F) x y) :
    inner ℂ ((s i).val x) ((t i).val x) = inner ℂ ((s i).val y) ((t i).val y) := by
  obtain ⟨γ, hγ⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hxy)
  rw [← hγ]
  exact scalarPairing_scalarPair_covariant s t i γ y

 def scalarPairing_pairOnSigma (s t : Sections F ζ hζ U R P H) :
    (Σ i : Fin (H.atlas U).componentCount,
      KPCuspSiegel.OrbitQuotient F
        (KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative i))) → ℂ :=
  fun p => Quotient.lift (fun x => inner ℂ ((s p.1).val x) ((t p.1).val x))
    (scalarPairing_scalarPair_invariant s t p.1) p.2

 def scalarPairing_scalarPairSections (s t : Sections F ζ hζ U R P H) :
    KPFiniteCuspAtlas.rawXU F ζ hζ U → ℂ :=
  fun b => scalarPairing_pairOnSigma s t ((H.atlas U).components.symm b)

private theorem scalarPairing_scalarPairSections_components (s t : Sections F ζ hζ U R P H)
    (i : Fin (H.atlas U).componentCount) (z : SymmetricSpace F) :
    scalarPairing_scalarPairSections s t ((H.atlas U).components ⟨i, Quotient.mk _ z⟩) =
      inner ℂ ((s i).val z) ((t i).val z) := by
  have h1 : scalarPairing_pairOnSigma s t
      ((H.atlas U).components.symm ((H.atlas U).components ⟨i, Quotient.mk _ z⟩)) =
      scalarPairing_pairOnSigma s t ⟨i, Quotient.mk _ z⟩ :=
    congrArg (scalarPairing_pairOnSigma s t) (Homeomorph.symm_apply_apply _ _)
  refine h1.trans ?_
  exact Quotient.lift_mk
    (s := MulAction.orbitRel
      (KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative i))
      (SymmetricSpace F))
    (f := fun x => inner ℂ ((s i).val x) ((t i).val x))
    (h := scalarPairing_scalarPair_invariant s t i) z

private theorem scalarPairing_sectionFields_apply (s : Sections F ζ hζ U R P H)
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

private theorem scalarPairing_scalarPairSections_chart (s t : Sections F ζ hζ U R P H)
    (a : ActualChart (U := U) (H := H)) (x : omega a) :
    scalarPairing_scalarPairSections s t (q a x.val) =
      inner ℂ (sectionFields s a x) (sectionFields t a x) := by
  have hq : q a x.val = (H.atlas U).components
      ⟨a.component, Quotient.mk _ (labeledA (placeEquiv F ζ hζ) x.val)⟩ := by
    simp only [KPContCotangentOverlapRationalBranches.q, KPCuspSiegel.projection,
      (H.atlas U).components_formula]
  rw [hq, scalarPairing_scalarPairSections_components, scalarPairing_sectionFields_apply, scalarPairing_sectionFields_apply]

private theorem scalarPairing_scalarPair_eq_sections (f g : S_U F ζ hζ U R P H) :
    scalarPair f g = scalarPairing_scalarPairSections (scalarSections f) (scalarSections g) := by
  have hfs := Classical.choose_spec (scalar_gluing (F := F) (ζ := ζ) (hζ := hζ)
    (U := U) (R := R) (P := P) (H := H) f)
  have hgs := Classical.choose_spec (scalar_gluing (F := F) (ζ := ζ) (hζ := hζ)
    (U := U) (R := R) (P := P) (H := H) g)
  have hfsmooth : IsSmoothSections F ζ hζ U R P H (scalarSections f) := hfs.1.1
  have hgsmooth : IsSmoothSections F ζ hζ U R P H (scalarSections g) := hgs.1.1
  have hfval : sectionFields (scalarSections f) = f.val := hfs.1.2.2
  have hgval : sectionFields (scalarSections g) = g.val := hgs.1.2.2
  have hcont : Continuous (scalarPairing_scalarPairSections (scalarSections f) (scalarSections g)) := by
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
      refine (scalarPairing_continuous_iff_isQuotientMap hP.quotient
        (fun z : a.baseDomain =>
          scalarPairing_scalarPairSections (scalarSections f) (scalarSections g) z.val)).mpr ?_
      change Continuous (fun y : a.domain =>
        scalarPairing_scalarPairSections (scalarSections f) (scalarSections g) (a.toBase y))
      have hbase : (fun y : a.domain =>
            scalarPairing_scalarPairSections (scalarSections f) (scalarSections g) (a.toBase y)) =
          fun y : a.domain => inner ℂ ((scalarSections f a.component).val y.val)
            ((scalarSections g a.component).val y.val) := by
        funext y
        have h1 : a.toBase y = (H.atlas U).components
            ⟨a.component, Quotient.mk _ y.val⟩ := by
          simp only [ShrunkChart.toBase, KPCuspSiegel.projection,
            (H.atlas U).components_formula]
        rw [h1, scalarPairing_scalarPairSections_components]
      rw [hbase]
      exact continuous_inner.comp
        (((hfsmooth a.component).continuous.comp continuous_subtype_val).prodMk
          ((hgsmooth a.component).continuous.comp continuous_subtype_val))
  have hchart : ∀ (a : ActualChart (U := U) (H := H)) (x : omega a),
      scalarPairing_scalarPairSections (scalarSections f) (scalarSections g) (q a x.val) =
        inner ℂ (f.val a x) (g.val a x) := by
    intro a x
    rw [scalarPairing_scalarPairSections_chart, hfval, hgval]
  exact ((Classical.choose_spec (scalarPair_descends f g)).2
    (scalarPairing_scalarPairSections (scalarSections f) (scalarSections g)) ⟨hcont, hchart⟩).symm

private theorem scalarPairing_scalarPair_coordinates (f g : S_U F ζ hζ U R P H)
    (i : Fin (H.atlas U).componentCount) (m : PhaseSheets F ζ hζ U)
    (p : Space (KPCuspLogShape.dimension F * 3)) :
    scalarPair f g (basePoint F ζ hζ U R P H i p) =
      inner ℂ (frameCoefficient F ζ hζ U R P H (scalarCovered f) i m p)
        (frameCoefficient F ζ hζ U R P H (scalarCovered g) i m p) := by
  obtain ⟨ε, rfl⟩ := QuotientGroup.mk'_surjective (centralLevel F ζ hζ U) m
  change _ = inner ℂ (frameCoefficient F ζ hζ U R P H (scalarCovered f) i (phaseClass F ζ hζ U ε) p)
    (frameCoefficient F ζ hζ U R P H (scalarCovered g) i (phaseClass F ζ hζ U ε) p)
  rw [frameCoefficient_class, frameCoefficient_class, S_scalarCovered, S_scalarCovered,
    scalarPairing_inner_mul_mul_of_norm_one _ _ _ (Circle.norm_coe _), scalarPairing_scalarPair_eq_sections]
  exact scalarPairing_scalarPairSections_components _ _ i _

set_option maxHeartbeats 1000000 in

theorem scalar_test_chart_pairing
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H)
    (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F)
    (O : OrbifoldChart F ζ hζ U R P H i x) (m : PhaseSheets F ζ hζ U)
    (f g : S_U F ζ hζ U R P H)
    (hg : scalarSupport g.val ⊆ baseChartImage F ζ hζ U R P H i x O) :
    star (inner ℂ (iota f) (iota g)) =
      (((H.disintegration U).componentWeight i /
        (isotropyOrder F ζ hζ U R P H i x : ℝ≥0∞)).toReal : ℂ) *
      ∫ p in chartDomain F ζ hζ U R P H i x O, (density F p : ℂ) *
        frameCoefficient F ζ hζ U R P H (scalarCovered f) i m p *
        star (frameCoefficient F ζ hζ U R P H (scalarCovered g) i m p) := by
  have he := scalar_inner realization f g
  have hz : ∀ b ∉ baseChartImage F ζ hζ U R P H i x O, scalarPair f g b = 0 := by
    intro b hb
    apply image_eq_zero_of_notMem_tsupport
    exact fun h => hb (hg (tsupport_scalarPair_subset f g h))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz] at he
  change _ = ∫ b in baseChartImage F ζ hζ U R P H i x O, scalarPair f g b
    ∂KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U at he
  rw [← quotient_measure F ζ hζ U R P H i x O,
    integral_map (basePoint_measurable F ζ hζ U R P H i).aemeasurable
      (scalar_pair_continuous f g).aestronglyMeasurable,
    chartMeasure, integral_smul_measure] at he
  have hd := integral_withDensity_eq_integral_toReal_smul₀
    (μ := volume.restrict (chartDomain F ζ hζ U R P H i x O))
    (f := fun p => ENNReal.ofReal (density F p))
    (ENNReal.measurable_ofReal.comp (density_smooth F).continuous.measurable).aemeasurable
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)
    (fun p => scalarPair f g (basePoint F ζ hζ U R P H i p))
  rw [hd] at he
  have hstar := congrArg star he
  simp only [Complex.star_def, map_mul, RCLike.real_smul_eq_coe_mul,
    ENNReal.toReal_ofReal (density_positive F _).le, Complex.conj_ofReal,
    ← integral_conj] at hstar
  rw [Complex.star_def]
  rw [hstar]
  congr 1
  · exact RCLike.conj_ofReal _
  apply integral_congr_ae
  filter_upwards with p
  rw [scalarPairing_scalarPair_coordinates f g i m p]
  simp only [RCLike.inner_apply', map_mul, Complex.conj_conj, Complex.star_def,
    RCLike.conj_ofReal]
  exact (mul_assoc (density F p : ℂ)
    (frameCoefficient F ζ hζ U R P H (scalarCovered f) i m p)
    (starRingEnd ℂ (frameCoefficient F ζ hζ U R P H (scalarCovered g) i m p))).symm

open KPContSectorScalarLineAlgebra
private theorem smooth_frameCoefficient (f : S_U F ζ hζ U R P H)
    (i : Fin (H.atlas U).componentCount) (m : PhaseSheets F ζ hζ U) :
    ContDiff ℝ (⊤ : ℕ∞) (frameCoefficient F ζ hζ U R P H (scalarCovered f) i m) := by
  obtain ⟨ε, rfl⟩ := QuotientGroup.mk'_surjective (centralLevel F ζ hζ U) m
  have he : frameCoefficient F ζ hζ U R P H (scalarCovered f) i
      ((QuotientGroup.mk' (centralLevel F ζ hζ U)) ε) =
      fun p => (chi F ζ hζ ε : ℂ) * (scalarSections f i).val (coordinates F p) := by
    funext p
    change frameCoefficient F ζ hζ U R P H (scalarCovered f) i (phaseClass F ζ hζ U ε) p = _
    rw [frameCoefficient_class, S_scalarCovered]
  rw [he]
  apply ContDiff.mul contDiff_const
  exact (Classical.choose_spec (scalar_gluing f)).1.1 i |>.comp
    (CoreChartLocalizers.CutoffConstruction.ChartDensityConstruction.coordinates_contDiff _)

set_option maxHeartbeats 1500000 in

theorem projected_scalar_pairing_on_tests
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H)
    (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F)
    (O : OrbifoldChart F ζ hζ U R P H i x) (m : PhaseSheets F ζ hζ U)
    (A : LocalBall (KPCuspLogShape.dimension F * 3))
    (hA : KPContLocalCubeEmbedding.closedCarrier A ⊆ chartDomain F ζ hζ U R P H i x O)
    [Fintype (MulAction.stabilizer (Component F ζ hζ U R P H i) x)]
    (φ : TestFunction A.toOpens ℂ ⊤) (g : S_U F ζ hζ U R P H)
    (hgc : ∀ p ∈ chartDomain F ζ hζ U R P H i x O,
      frameCoefficient F ζ hζ U R P H (scalarCovered g) i m p = reynolds i x φ p)
    (hgs : scalarSupport g.val ⊆ baseChartImage F ζ hζ U R P H i x O)
    (f : S_U F ζ hζ U R P H) :
    star (inner ℂ (iota f) (iota g)) =
      (((H.disintegration U).componentWeight i /
        (isotropyOrder F ζ hζ U R P H i x : ℝ≥0∞)).toReal : ℂ) *
      ∫ p in A.carrier, (density F p : ℂ) *
        frameCoefficient F ζ hζ U R P H (scalarCovered f) i m p * star (φ p) := by
  let w := frameCoefficient F ζ hζ U R P H (scalarCovered f) i m
  have hw : ∀ p, w p ∈ KPCuspGenuineMonodromy.scalarFiber F ζ hζ U := by
    intro p
    exact (phaseCoefficient F ζ hζ U R P H (S F ζ hζ U R P H (scalarCovered f)) i m
      (coordinates F p)).property
  have hc : ∀ σ : MulAction.stabilizer (Component F ζ hζ U R P H i) x, ∀ p,
      w (overlapCoordinate F ζ hζ U R P H i σ.val p) =
        (chi F ζ hζ (((H.atlas U).line i).rho σ.val) : ℂ) * w p := by
    intro σ p
    obtain ⟨ε, rfl⟩ := QuotientGroup.mk'_surjective (centralLevel F ζ hζ U) m
    change frameCoefficient F ζ hζ U R P H (scalarCovered f) i (phaseClass F ζ hζ U ε) _ =
      _ * frameCoefficient F ζ hζ U R P H (scalarCovered f) i (phaseClass F ζ hζ U ε) _
    rw [frameCoefficient_class, frameCoefficient_class]
    simp only [overlapCoordinate, Homeomorph.apply_symm_apply]
    rw [(S F ζ hζ U R P H (scalarCovered f) i).property.2]
    exact mul_left_comm _ _ _
  have hi : Integrable (fun p => w p * star (φ p))
      ((volume.withDensity (fun p => ENNReal.ofReal (density F p))).restrict
        (chartDomain F ζ hζ U R P H i x O)) := by
    have hD : MeasurableSet (chartDomain F ζ hζ U R P H i x O) :=
      (O.isOpen.preimage (coordinates F).continuous).measurableSet
    rw [restrict_withDensity hD]
    apply (integrable_withDensity_iff_integrable_smul₀'
      (μ := volume.restrict (chartDomain F ζ hζ U R P H i x O))
      (f := fun p => ENNReal.ofReal (density F p))
      ((ENNReal.measurable_ofReal.comp (density_smooth F).continuous.measurable).aemeasurable)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mpr
    have hi : Integrable (fun p => (density F p : ℂ) * (w p * star (φ p))) volume := by
      apply Continuous.integrable_of_hasCompactSupport
      · exact ((Complex.ofRealCLM.continuous.comp (density_smooth F).continuous).mul
          ((smooth_frameCoefficient f i m).continuous.mul φ.continuous.star))
      · apply φ.hasCompactSupport.of_isClosed_subset isClosed_closure
        apply closure_mono
        intro p hp
        contrapose! hp
        have hz : φ p = 0 := Function.notMem_support.mp hp
        apply Function.notMem_support.mpr
        rw [hz]
        simp only [star_zero, mul_zero]
    have hr := hi.mono_measure (Measure.restrict_le_self (s := chartDomain F ζ hζ U R P H i x O))
    convert hr using 1
    funext p
    simp only [ENNReal.toReal_ofReal (density_positive F p).le,
      RCLike.real_smul_eq_coe_mul]
    rfl
  rw [scalar_test_chart_pairing realization i x O m f g hgs]
  congr 1
  have hd : ∀ (b : Space (KPCuspLogShape.dimension F * 3) → ℂ),
      (∫ p in chartDomain F ζ hζ U R P H i x O, b p
        ∂volume.withDensity (fun p => ENNReal.ofReal (density F p))) =
      ∫ p in chartDomain F ζ hζ U R P H i x O, (density F p : ℂ) * b p := by
    intro b
    have hD : MeasurableSet (chartDomain F ζ hζ U R P H i x O) :=
      (O.isOpen.preimage (coordinates F).continuous).measurableSet
    have hd := setIntegral_withDensity_eq_setIntegral_toReal_smul₀
      (μ := volume) (f := fun p => ENNReal.ofReal (density F p))
      ((ENNReal.measurable_ofReal.comp (density_smooth F).continuous.measurable).aemeasurable)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) b hD
    simp only [ENNReal.toReal_ofReal (density_positive F _).le,
      RCLike.real_smul_eq_coe_mul] at hd
    exact hd
  have he := reynolds_integral_pairing i x O φ w hw hc hi
  rw [hd, hd] at he
  calc
    _ = ∫ p in chartDomain F ζ hζ U R P H i x O,
        (density F p : ℂ) * (w p * star (reynolds i x φ p)) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (O.isOpen.preimage (coordinates F).continuous).measurableSet] with p hp
      rw [hgc p hp]
      exact mul_assoc _ _ _
    _ = _ := he
    _ = ∫ p in A.carrier, (density F p : ℂ) * (w p * star (φ p)) := by
      apply setIntegral_eq_of_subset_of_ae_diff_eq_zero
        (O.isOpen.preimage (coordinates F).continuous).measurableSet.nullMeasurableSet
        (Metric.ball_subset_closedBall.trans hA)
      filter_upwards with p hp
      have hz : φ p = 0 := image_eq_zero_of_notMem_tsupport
        (fun ht => hp.2 (φ.tsupport_subset ht))
      simp only [hz, star_zero, mul_zero]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with p
      exact (mul_assoc _ _ _).symm

private theorem restriction_iota_ae (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F)
    (O : OrbifoldChart F ζ hζ U R P H i x) (m : PhaseSheets F ζ hζ U)
    (A : LocalBall (KPCuspLogShape.dimension F * 3))
    (hA : KPContLocalCubeEmbedding.closedCarrier A ⊆ chartDomain F ζ hζ U R P H i x O)
    (f : S_U F ζ hζ U R P H) :
    restriction F ζ hζ U R P H i x O m A hA (iota f) =ᵐ[volume.restrict A.carrier]
      frameCoefficient F ζ hζ U R P H (scalarCovered f) i m := by
  have hfcont : Continuous (scalarCovered f).val := by
    change Continuous (scalarRepresentative F ζ hζ U R P H (scalarSections f)).val
    exact (KPContSectorLineL2Isometry.continuous_iff F ζ hζ U R P H _).mp
      (fun i => ((Classical.choose_spec (scalar_gluing f)).1.1 i).continuous)
  let b : BorelL2Scalars F ζ hζ U R := ⟨scalarCovered f, hfcont.measurable, scalar_memLp f⟩
  apply restriction_representative F ζ hζ U R P H i x O m A hA (iota f) b
  apply Subtype.ext
  rw [scalarEmbedding_coe, scalar_represented]

private theorem weighted_test_memLp (A : LocalBall (KPCuspLogShape.dimension F * 3))
    (φ : TestFunction A.toOpens ℂ ⊤) :
    MemLp (fun p => (density F p : ℂ) * φ p) 2 (volume.restrict A.carrier) := by
  apply Continuous.memLp_of_hasCompactSupport
  · exact (Complex.ofRealCLM.continuous.comp (density_smooth F).continuous).mul φ.continuous
  · exact φ.hasCompactSupport.mul_left

set_option maxHeartbeats 1200000 in

theorem projected_scalar_pairing
    (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ))
    (hμG : μG.IsHaarMeasure) (hR : R.adelicHaar = μG)
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H)
    (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F)
    (O : OrbifoldChart F ζ hζ U R P H i x) (m : PhaseSheets F ζ hζ U)
    (A : LocalBall (KPCuspLogShape.dimension F * 3))
    (hA : KPContLocalCubeEmbedding.closedCarrier A ⊆ chartDomain F ζ hζ U R P H i x O)
    [Fintype (MulAction.stabilizer (Component F ζ hζ U R P H i) x)]
    (φ : TestFunction A.toOpens ℂ ⊤) (g : S_U F ζ hζ U R P H)
    (hgc : ∀ p ∈ chartDomain F ζ hζ U R P H i x O,
      frameCoefficient F ζ hζ U R P H (scalarCovered g) i m p = reynolds i x φ p)
    (hgs : scalarSupport g.val ⊆ baseChartImage F ζ hζ U R P H i x O)
    (w : KPContSectorClosedLpSubspace.H F ζ hζ R U) :
    star (inner ℂ w (iota g)) =
      (((H.disintegration U).componentWeight i /
        (isotropyOrder F ζ hζ U R P H i x : ℝ≥0∞)).toReal : ℂ) *
      ∫ p in A.carrier, (density F p : ℂ) *
        restriction F ζ hζ U R P H i x O m A hA w p * star (φ p) := by
  let b : BallL2 A := (weighted_test_memLp A φ).toLp (fun p => (density F p : ℂ) * φ p)
  have hb : ∀ v : BallL2 A, inner ℂ b v =
      ∫ p in A.carrier, (density F p : ℂ) * v p * star (φ p) := by
    intro v
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(weighted_test_memLp A φ).coeFn_toLp] with p hp
    rw [hp]
    simp only [RCLike.inner_apply', map_mul, RCLike.conj_ofReal, Complex.star_def]
    have hreal : starRingEnd ℂ (density F p : ℂ) = (density F p : ℂ) := RCLike.conj_ofReal _
    rw [hreal]
    exact mul_right_comm (density F p : ℂ) (starRingEnd ℂ (φ p)) (v p)
  let c : ℂ := (((H.disintegration U).componentWeight i /
    (isotropyOrder F ζ hζ U R P H i x : ℝ≥0∞)).toReal : ℂ)
  have he : (fun v : KPContSectorClosedLpSubspace.H F ζ hζ R U => star (inner ℂ v (iota g))) =
      (fun v => c * inner ℂ b (restriction F ζ hζ U R P H i x O m A hA v)) := by
    apply (KPContActualSectorFriedrichsSynthesis.scalarDense F ζ hζ U R P H μG hμG hR realization).equalizer
    · have h : Continuous (fun v : KPContSectorClosedLpSubspace.H F ζ hζ R U =>
          inner ℂ (v : KPContSectorClosedLpSubspace.CoveredL2 F ζ hζ R U) (iota g)) :=
        continuous_subtype_val.inner continuous_const
      exact h.star
    · exact continuous_const.mul (continuous_const.inner
        (restriction F ζ hζ U R P H i x O m A hA).continuous)
    · funext f
      simp only [Function.comp_apply]
      rw [projected_scalar_pairing_on_tests realization i x O m A hA φ g hgc hgs f, hb]
      congr 1
      apply integral_congr_ae
      filter_upwards [restriction_iota_ae i x O m A hA f] with p hp
      rw [hp]
  rw [congrFun he w, hb]

open KPContActualCotangentChartRestriction KPContActualCotangentMeasurableFamilies

 def cotangentDecode (p : Space (KPCuspLogShape.dimension F * 3))
    (v : KPContCotangentActualGenuineTwistIsotropy.E F)
    (j : Fin (KPCuspLogShape.dimension F * 3)) : ℂ :=
  let ik := finProdFinEquiv.symm j
  let q := labeledAInv (placeEquiv F ζ hζ) (coordinates F p)
  let k := (placeEquiv F ζ hζ).symm ik.1
  ![(Real.exp (-q (k, 2)) : ℂ) * v (k, 1),
    (Real.exp (-q (k, 2)) : ℂ) * v (k, 2), v (k, 0)] ik.2
private theorem cotangent_inv_height (p : Space (KPCuspLogShape.dimension F * 3))
    (i : Fin (d F)) :
    (labeledAInv (placeEquiv F ζ hζ) (coordinates F p)) (i, 2) =
      (coordinates F p ((placeEquiv F ζ hζ) i)).2 := by
  simp [labeledAInv, CotangentLogCoframe.A]
private theorem cotangent_exp_cancel (t : ℝ) :
    (Real.exp (2 * t) : ℂ) * (Real.exp (-t) : ℂ) * (Real.exp (-t) : ℂ) = 1 := by
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.exp_add, ← Real.exp_add]
  convert Complex.ofReal_one using 1
  ring_nf
  simp
private theorem cotangent_decode_pair (p : Space (KPCuspLogShape.dimension F * 3))
    (v w : KPContCotangentActualGenuineTwistIsotropy.E F) :
    (∑ j : Fin (KPCuspLogShape.dimension F * 3),
      ((if (finProdFinEquiv.symm j).2 = 2 then 1 else
        Real.exp (2 * (coordinates F p (finProdFinEquiv.symm j).1).2)) : ℂ) *
      cotangentDecode (ζ := ζ) (hζ := hζ) p v j * star (cotangentDecode (ζ := ζ) (hζ := hζ) p w j)) =
      inner ℂ w v := by
  rw [← Equiv.sum_comp finProdFinEquiv]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
  rw [← Equiv.sum_comp (placeEquiv F ζ hζ)]
  rw [PiLp.inner_apply]
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Fin.sum_univ_three, cotangentDecode, Equiv.symm_apply_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, cotangent_inv_height]
  simp only [show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
    ite_false, ite_true, star_mul, Complex.star_def,
    Complex.conj_ofReal, RCLike.inner_apply']
  dsimp only [Matrix.vecHead, Matrix.vecTail, Function.comp_apply]
  simp only [Matrix.cons_val_succ, Matrix.cons_val_zero]
  have he := cotangent_exp_cancel (coordinates F p ((placeEquiv F ζ hζ) i)).2
  calc
    _ = ((Real.exp (2 * (coordinates F p ((placeEquiv F ζ hζ) i)).2) : ℂ) *
      (Real.exp (-(coordinates F p ((placeEquiv F ζ hζ) i)).2) : ℂ) *
      (Real.exp (-(coordinates F p ((placeEquiv F ζ hζ) i)).2) : ℂ)) *
      (starRingEnd ℂ (w (i, 1)) * v (i, 1) + starRingEnd ℂ (w (i, 2)) * v (i, 2)) +
      starRingEnd ℂ (w (i, 0)) * v (i, 0) := by ring
    _ = _ := by rw [he]; ring

private theorem shrinking_coordinate_integral (a : ShrunkChart F ζ hζ U R P H)
    (f : KPFiniteCuspAtlas.rawXU F ζ hζ U → ℂ) (hf : Measurable f) :
    (∫ z in a.baseDomain, f z ∂KPContActualSectorCotangentL2.muU F ζ hζ U R P) =
      (((H.disintegration U).componentWeight a.component /
        (Nat.card a.Isotropy : ℝ≥0∞)).toReal : ℂ) *
      ∫ p in (coordinates F) ⁻¹' a.domain,
        (density F p : ℂ) * f (basePoint F ζ hζ U R P H a.component p) := by
  have hP := every_shrunkChart_properties F ζ hζ U R P H a
  rw [← hP.exact_pushforward,
    integral_map hP.measurable.aemeasurable hf.aestronglyMeasurable,
    ShrunkChart.liftedMeasure, integral_smul_measure]
  simp only [RCLike.real_smul_eq_coe_mul]
  congr 1
  have hsub := integral_subtype_comap (μ :=
    (KPArch.hyperbolicVolume (KPCuspLogShape.dimension F)).restrict a.domain)
    a.domain_open.measurableSet
    (fun z => f ((H.atlas U).components ⟨a.component, Quotient.mk _ z⟩))
  have hbase : a.toBase = fun z : a.domain =>
      (H.atlas U).components ⟨a.component, Quotient.mk _ z.val⟩ := by
    funext z
    simp only [ShrunkChart.toBase, KPCuspSiegel.projection, (H.atlas U).components_formula]
  rw [hbase]
  rw [hsub, Measure.restrict_restrict a.domain_open.measurableSet, Set.inter_self]
  rw [← metric_volume F, Measure.restrict_map (coordinates F).continuous.measurable
      a.domain_open.measurableSet]
  have hmeas : Measurable (fun z : SymmetricSpace F =>
      f ((H.atlas U).components ⟨a.component, Quotient.mk _ z⟩)) := by
    have hb := hf.comp ((basePoint_measurable F ζ hζ U R P H a.component).comp
      (coordinates F).symm.continuous.measurable)
    have he : (f ∘ basePoint F ζ hζ U R P H a.component ∘ (coordinates F).symm) =
        (fun z => f ((H.atlas U).components ⟨a.component, Quotient.mk _ z⟩)) := by
      funext z
      simp only [basePoint, Function.comp_apply, Homeomorph.apply_symm_apply]
    rw [he] at hb
    exact hb
  rw [integral_map (coordinates F).continuous.measurable.aemeasurable hmeas.aestronglyMeasurable]
  have hD : MeasurableSet ((coordinates F) ⁻¹' a.domain) :=
    (coordinates F).continuous.measurable a.domain_open.measurableSet
  have hd := setIntegral_withDensity_eq_setIntegral_toReal_smul₀
    (μ := volume) (f := fun p => ENNReal.ofReal (density F p))
    (ENNReal.measurable_ofReal.comp (density_smooth F).continuous.measurable).aemeasurable
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)
    (fun p => f (basePoint F ζ hζ U R P H a.component p)) hD
  simp only [basePoint] at hd
  rw [hd]
  simp only [ENNReal.toReal_ofReal (density_positive F _).le,
    RCLike.real_smul_eq_coe_mul, basePoint]
  rfl
open KPContActualSectorSmoothTestModules KPContCotangentOverlapRationalBranches
open KPContActualSectorTestDifferentialDescent
private theorem cotangent_pair_zero_off_support
    (r z : Family (U := U) (H := H))
    (b : KPFiniteCuspAtlas.rawXU F ζ hζ U) (hb : b ∉ cotangentSupport z) :
    pair r z b = 0 := by
  let cover := KPContActualSectorCotangentL2.chosenCover F ζ hζ U R P H
  have hbcover : b ∈ ⋃ n, (cover.chart n).baseDomain := by rw [cover.covers]; trivial
  obtain ⟨n, y, hy⟩ := Set.mem_iUnion.mp hbcover
  let a := cover.chart n
  let x := KPContActualCotangentPieceHilbertSum.coordinates a y
  have hq : q a x.val = b := by
    have hround : ∀ y : SymmetricSpace F,
        labeledA (placeEquiv F ζ hζ) (labeledAInv (placeEquiv F ζ hζ) y) = y := by
      intro y
      funext k
      simp [labeledA, labeledAInv]
    change q a (labeledAInv (placeEquiv F ζ hζ) y.val) = b
    rw [KPContCotangentOverlapRationalBranches.q, hround]
    exact hy
  have hz : coefficient z a x = 0 := by
    by_contra hn
    exact hb (subset_closure ⟨a, x, hq, hn⟩)
  rw [← hq, pair_chart, hz, inner_zero_right]

private theorem cotangent_chart_normalization (a : ShrunkChart F ζ hζ U R P H)
    (r z : Family (U := U) (H := H)) (hz : cotangentSupport z ⊆ a.baseDomain) :
    star (∫ b, pair r z b ∂KPContActualSectorCotangentL2.muU F ζ hζ U R P) =
      (((H.disintegration U).componentWeight a.component /
        (Nat.card a.Isotropy : ℝ≥0∞)).toReal : ℂ) *
      ∫ p in (coordinates F) ⁻¹' a.domain,
        (density F p : ℂ) * star (pair r z (basePoint F ζ hζ U R P H a.component p)) := by
  have hout : ∀ b ∉ a.baseDomain, pair r z b = 0 := by
    intro b hb
    exact cotangent_pair_zero_off_support r z b (fun hc => hb (hz hc))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout,
    shrinking_coordinate_integral a _ (measurable_pair r z)]
  simp only [Complex.star_def, map_mul, Complex.conj_ofReal, ← integral_conj]

private theorem cotangent_pair_coordinates (a : ShrunkChart F ζ hζ U R P H)
    (r z : Family (U := U) (H := H))
    (p : Space (KPCuspLogShape.dimension F * 3)) (hp : coordinates F p ∈ a.domain) :
    pair r z (basePoint F ζ hζ U R P H a.component p) =
      inner ℂ
        (liftExtension a (coefficient r a) (labeledAInv (placeEquiv F ζ hζ) (coordinates F p)))
        (liftExtension a (coefficient z a) (labeledAInv (placeEquiv F ζ hζ) (coordinates F p))) := by
  have hround : labeledA (placeEquiv F ζ hζ)
      (labeledAInv (placeEquiv F ζ hζ) (coordinates F p)) = coordinates F p := by
    funext k
    simp [labeledA, labeledAInv]
  have hq : labeledAInv (placeEquiv F ζ hζ) (coordinates F p) ∈ omega a := by
    change labeledA (placeEquiv F ζ hζ) _ ∈ a.domain
    rwa [hround]
  have he : basePoint F ζ hζ U R P H a.component p =
      q a (labeledAInv (placeEquiv F ζ hζ) (coordinates F p)) := by
    simp only [basePoint, KPContCotangentOverlapRationalBranches.q, hround, KPCuspSiegel.projection, (H.atlas U).components_formula]
  rw [he, pair_chart r z a ⟨_, hq⟩, liftExtension, liftExtension,
    dite_eq_left hq, dite_eq_left hq]

private theorem projected_test_in_shrinking
    (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ))
    (hμG : μG.IsHaarMeasure) (hR : R.adelicHaar = μG)
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H)
    (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F)
    (O : OrbifoldChart F ζ hζ U R P H i x) (m : PhaseSheets F ζ hζ U)
    (A : LocalBall (KPCuspLogShape.dimension F * 3))
    (hA : KPContLocalCubeEmbedding.closedCarrier A ⊆ chartDomain F ζ hζ U R P H i x O) :
    let G := MulAction.stabilizer (Component F ζ hζ U R P H i) x
    letI : Finite G := chart_stabilizer_finite F ζ hζ U R P H i x O
    letI := Fintype.ofFinite G
    ∀ φ : TestFunction A.toOpens ℂ ⊤,
      ∃ a : ShrunkChart F ζ hζ U R P H,
        a.component = i ∧ a.center = x ∧
        coordinates F '' KPContLocalCubeEmbedding.closedCarrier A ⊆ a.domain ∧
        a.domain ⊆ O.neighborhood ∧ ∃ t : S_U F ζ hζ U R P H,
          (∀ p ∈ chartDomain F ζ hζ U R P H i x O,
            frameCoefficient F ζ hζ U R P H (scalarCovered t) i m p = reynolds i x φ p) ∧
          scalarSupport t.val ⊆ a.baseDomain := by
  dsimp only
  intro φ
  obtain ⟨a, ha, hx, hK, hdom⟩ := supplied_compact_shrinking F ζ hζ U R P H i x O
    (coordinates F '' KPContLocalCubeEmbedding.closedCarrier A)
    ((isCompact_closedBall A.center A.radius).image (coordinates F).continuous)
    (by rintro y ⟨p, hp, rfl⟩; exact hA hp)
  rcases a with ⟨j, y, O', V, hVo, hVc, hVsub, hVi⟩
  dsimp only at ha hx
  subst j
  subst y
  let a : ShrunkChart F ζ hζ U R P H := ⟨i, x, O', V, hVo, hVc, hVsub, hVi⟩
  letI : Finite a.Isotropy := by
    change Finite (MulAction.stabilizer (Component F ζ hζ U R P H i) x)
    exact chart_stabilizer_finite F ζ hζ U R P H i x O
  letI : Fintype a.Isotropy := Fintype.ofFinite a.Isotropy
  have hs : coordinates F '' tsupport (fun p => φ p) ⊆ a.domain :=
    (Set.image_mono (φ.tsupport_subset.trans Metric.ball_subset_closedBall)).trans hK
  obtain ⟨t, ht, hts⟩ := reynolds_phase_test μG hμG hR realization a m φ φ.contDiff
    φ.hasCompactSupport hs
  have hbase : a.baseDomain ⊆ baseChartImage F ζ hζ U R P H i x O := by
    rintro z ⟨q, rfl⟩
    refine ⟨Quotient.mk _ q.val, ⟨q.val, hdom q.property, rfl⟩, ?_⟩
    simp only [ShrunkChart.toBase, (H.atlas U).components_formula]
    rfl
  refine ⟨a, rfl, rfl, hK, hdom, t, ?_, hts⟩
  intro p hp
  by_cases hpa : coordinates F p ∈ a.domain
  · exact ht p hpa
  have hb : basePoint F ζ hζ U R P H i p ∉ a.baseDomain := by
    intro hb
    exact hpa (shrinking_saturated a O hdom _ hp hb)
  rw [test_coefficient_zero_off_base μG hμG hR realization t a hts m p hb]
  symm
  apply image_eq_zero_of_notMem_tsupport
  intro hpn
  obtain ⟨σ, q, hq, heq⟩ := Set.mem_iUnion.mp ((reynolds_support i x φ φ.hasCompactSupport).2 hpn)
  have hqdom := hs (Set.mem_image_of_mem (coordinates F) hq)
  have hmem := Set.mem_image_of_mem
    (fun p : SymmetricSpace F => (σ.val⁻¹ : KPCuspArithmetic.PGL2 F) • p) hqdom
  have hinv := a.invariant σ⁻¹
  simp only [Subgroup.coe_inv] at hinv
  rw [hinv] at hmem
  have hpcoord := congrArg (coordinates F) heq
  simp only [overlapHomeomorph, Homeomorph.trans_apply, Homeomorph.smul_apply,
    Homeomorph.apply_symm_apply, Subgroup.coe_inv] at hpcoord
  exact hpa (hpcoord ▸ hmem)

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
 def canonicalLinear : Space (KPCuspLogShape.dimension F * 3) ≃ₗᵢ[ℝ] KPContCotangentActualOverlap.M F :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (finProdFinEquiv.symm.trans (Equiv.prodCongr (placeEquiv F ζ hζ).symm (Equiv.refl (Fin 3))))
private theorem canonicalLinear_apply (p : Space (KPCuspLogShape.dimension F * 3)) :
    canonicalLinear (F := F) (ζ := ζ) (hζ := hζ) p =
      labeledAInv (placeEquiv F ζ hζ) (coordinates F p) := by
  ext ik
  obtain ⟨i,k⟩ := ik
  fin_cases k <;> simp [canonicalLinear, LinearIsometryEquiv.piLpCongrLeft_apply,
    labeledAInv, coordinates, KPArchRealCoordinates.coordinates, CotangentLogCoframe.A]
private theorem canonicalLinear_single (j : Fin (KPCuspLogShape.dimension F * 3)) :
    canonicalLinear (F := F) (ζ := ζ) (hζ := hζ) (EuclideanSpace.single j 1) =
      HyperbolicChart.coordinateVector (d F) ((placeEquiv F ζ hζ).symm (finProdFinEquiv.symm j).1)
        (finProdFinEquiv.symm j).2 := by
  ext ik
  simp only [canonicalLinear, LinearIsometryEquiv.piLpCongrLeft_apply, HyperbolicChart.coordinateVector]
  simp only [EuclideanSpace.single, Equiv.piCongrLeft'_apply, PiLp.ofLp_single, Pi.single_apply]
  change (if finProdFinEquiv ((placeEquiv F ζ hζ) ik.1,ik.2) = j then 1 else 0) =
    (if ik = ((placeEquiv F ζ hζ).symm (finProdFinEquiv.symm j).1, (finProdFinEquiv.symm j).2) then 1 else 0)
  congr 1
  exact propext (Equiv.apply_eq_iff_eq_symm_apply
    (finProdFinEquiv.symm.trans (Equiv.prodCongr (placeEquiv F ζ hζ).symm (Equiv.refl (Fin 3)))).symm)

private theorem decode_differential (a : ShrunkChart F ζ hζ U R P H)
    (f : S_U F ζ hζ U R P H) (p : Space (KPCuspLogShape.dimension F * 3))
    (hp : coordinates F p ∈ a.domain) (j : Fin (KPCuspLogShape.dimension F * 3)) :
    cotangentDecode (ζ := ζ) (hζ := hζ) p
      (liftExtension a (coefficient (D_U f).val a) (labeledAInv (placeEquiv F ζ hζ) (coordinates F p))) j =
      coordinateDerivativeList [j] (fun p => (scalarSections f a.component).val (coordinates F p)) p := by
  let q := labeledAInv (placeEquiv F ζ hζ) (coordinates F p)
  have hq : q ∈ omega a := by change labeledA (placeEquiv F ζ hζ) q ∈ a.domain; rwa [labeledA_roundtrip]
  have hg : (fun y => liftExtension a (f.val a) y) =ᶠ[𝓝 q]
      (fun y => (scalarSections f a.component).val (labeledA (placeEquiv F ζ hζ) y)) := by
    have hopen : IsOpen (omega a) := a.domain_open.preimage
      (labeledA_smooth (F := F) (ζ := ζ) (hζ := hζ)).continuous
    filter_upwards [hopen.mem_nhds hq] with y hy
    rw [liftExtension, dite_eq_left hy]
    have hs := congrFun (Classical.choose_spec (scalar_gluing f)).1.2.2 a
    rw [← hs]
    exact sectionFields_apply _ a ⟨y,hy⟩
  have hd : DifferentiableAt ℝ (liftExtension a (f.val a)) q :=
    (((Classical.choose_spec (scalar_gluing f)).1.1 a.component).comp (labeledA_smooth (F := F) (ζ := ζ) (hζ := hζ))).differentiable (by simp) |>.differentiableAt |>.congr_of_eventuallyEq hg
  have hqp : canonicalLinear (F := F) (ζ := ζ) (hζ := hζ) p = q := canonicalLinear_apply p
  rw [← hqp] at hd
  have hc := hd.hasFDerivAt.comp p
    ((canonicalLinear (F := F) (ζ := ζ) (hζ := hζ)).toContinuousLinearEquiv.hasFDerivAt)
  have he : (fun y => liftExtension a (f.val a) (canonicalLinear (F := F) (ζ := ζ) (hζ := hζ) y)) =ᶠ[𝓝 p]
      (fun y => (scalarSections f a.component).val (coordinates F y)) := by
    have hn := hg.comp_tendsto (hqp ▸ (canonicalLinear (F := F) (ζ := ζ) (hζ := hζ)).continuous.tendsto p)
    filter_upwards [hn] with y hy
    change liftExtension a (f.val a) (canonicalLinear (F := F) (ζ := ζ) (hζ := hζ) y) = _ at hy
    rw [hy]
    simp only [Function.comp_apply]
    rw [canonicalLinear_apply, labeledA_roundtrip]
  have hc' := hc.fderiv
  change fderiv ℝ (fun y => liftExtension a (f.val a) (canonicalLinear (F := F) (ζ := ζ) (hζ := hζ) y)) p = _ at hc'
  rw [he.fderiv_eq] at hc'
  change _ = fderiv ℝ (fun y => (scalarSections f a.component).val (coordinates F y)) p (EuclideanSpace.single j 1)
  rw [hc']
  simp only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearEquiv.coe_coe]
  rw [canonicalLinear_single, hqp]
  unfold cotangentDecode
  change _ = HyperbolicChart.coordinateDerivative (d F) _ _ _ q
  rw [liftExtension, dite_eq_left hq]
  have hdf : coefficient (D_U f).val a ⟨q,hq⟩ = chartDifferential a (f.val a) ⟨q,hq⟩ := rfl
  change _ = _
  rw [hdf]
  change _ = _
  generalize hi : finProdFinEquiv.symm j = ik
  obtain ⟨i,k⟩ := ik
  fin_cases k <;> simp [chartDifferential, CotangentLogCoframe.j_apply,
    HyperbolicChart.differential, q, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
    ← Complex.exp_add]

private theorem test_gradient_class
    (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ)) (hμG : μG.IsHaarMeasure) (hR : R.adelicHaar = μG)
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H)
    (f : S_U F ζ hζ U R P H) :
    KPContActualSectorCotangentL2.ofFamily F ζ hζ U R P H (cotangentSquareFamily (D_U f)) =
      (KPContActualSectorFriedrichsSynthesis.A_U F ζ hζ U R P H μG hμG hR realization).closure
        (KPContActualSectorFriedrichsSynthesis.formTest F ζ hζ U R P H μG hμG hR realization f) := by
  let A := KPContActualSectorFriedrichsSynthesis.A_U F ζ hζ U R P H μG hμG hR realization
  have hh := A.le_closure.2 (x := ⟨iota f, LinearMap.mem_range_self iota f⟩)
    (y := KPContActualSectorFriedrichsSynthesis.formTest F ζ hζ U R P H μG hμG hR realization f) rfl
  refine Eq.trans ?_ hh
  change j (D_U f) = A ⟨iota f, _⟩
  unfold A KPContActualSectorFriedrichsSynthesis.A_U
  exact (KPTestOperator.descend_image (S := S_U F ζ hζ U R P H) (T := T_U F ζ hζ U R P H)
    (iota (F := F) (ζ := ζ) (hζ := hζ) (U := U) (H := H))
    (KPContActualSectorFriedrichsSynthesis.scalarInjective F ζ hζ U R P H μG hμG hR realization)
    (j (F := F) (ζ := ζ) (hζ := hζ) (U := U) (H := H))
    (D_U (F := F) (ζ := ζ) (hζ := hζ) (U := U) (H := H)) f).symm

private theorem phased_differential (a : ShrunkChart F ζ hζ U R P H)
    (f : S_U F ζ hζ U R P H) (p : Space (KPCuspLogShape.dimension F * 3))
    (hp : coordinates F p ∈ a.domain) (ε : rootsOfUnity 3 F)
    (j : Fin (KPCuspLogShape.dimension F * 3)) :
    (chi F ζ hζ ε : ℂ) * cotangentDecode (ζ := ζ) (hζ := hζ) p
      (liftExtension a (coefficient (D_U f).val a) (labeledAInv (placeEquiv F ζ hζ) (coordinates F p))) j =
      coordinateDerivativeList [j] (frameCoefficient F ζ hζ U R P H (scalarCovered f) a.component (phaseClass F ζ hζ U ε)) p := by
  rw [decode_differential a f p hp j]
  have hf : frameCoefficient F ζ hζ U R P H (scalarCovered f) a.component (phaseClass F ζ hζ U ε) =
      (chi F ζ hζ ε : ℂ) • (fun p => (scalarSections f a.component).val (coordinates F p)) := by
    funext p
    rw [frameCoefficient_class, S_scalarCovered]
    rfl
  rw [hf]
  change _ = fderiv ℝ ((chi F ζ hζ ε : ℂ) • _) p (EuclideanSpace.single j 1)
  rw [fderiv_const_smul_field]
  rfl

private theorem phased_decode_pair (p : Space (KPCuspLogShape.dimension F * 3))
    (v w : KPContCotangentActualGenuineTwistIsotropy.E F) (ε : rootsOfUnity 3 F) :
    (∑ j : Fin (KPCuspLogShape.dimension F * 3),
      ((if (finProdFinEquiv.symm j).2 = 2 then 1 else Real.exp (2 * (coordinates F p (finProdFinEquiv.symm j).1).2)) : ℂ) *
      ((chi F ζ hζ ε : ℂ) * cotangentDecode (ζ := ζ) (hζ := hζ) p v j) *
      star ((chi F ζ hζ ε : ℂ) * cotangentDecode (ζ := ζ) (hζ := hζ) p w j)) = inner ℂ w v := by
  have he : (chi F ζ hζ ε : ℂ) * star (chi F ζ hζ ε : ℂ) = 1 := by
    simpa [Complex.mul_conj] using (chi F ζ hζ ε).normSq_coe
  have hf : ∀ j, ((if (finProdFinEquiv.symm j).2 = 2 then 1 else Real.exp (2 * (coordinates F p (finProdFinEquiv.symm j).1).2)) : ℂ) *
      ((chi F ζ hζ ε : ℂ) * cotangentDecode (ζ := ζ) (hζ := hζ) p v j) *
      star ((chi F ζ hζ ε : ℂ) * cotangentDecode (ζ := ζ) (hζ := hζ) p w j) =
      ((if (finProdFinEquiv.symm j).2 = 2 then 1 else Real.exp (2 * (coordinates F p (finProdFinEquiv.symm j).1).2)) : ℂ) *
        cotangentDecode (ζ := ζ) (hζ := hζ) p v j * star (cotangentDecode (ζ := ζ) (hζ := hζ) p w j) := by
    intro j
    rw [star_mul]
    calc _ = ((chi F ζ hζ ε : ℂ) * star (chi F ζ hζ ε : ℂ)) *
      (((if (finProdFinEquiv.symm j).2 = 2 then 1 else Real.exp (2 * (coordinates F p (finProdFinEquiv.symm j).1).2)) : ℂ) *
        cotangentDecode (ζ := ζ) (hζ := hζ) p v j * star (cotangentDecode (ζ := ζ) (hζ := hζ) p w j)) := by ring
         _ = _ := by rw [he,one_mul]
  simp_rw [hf]
  exact cotangent_decode_pair p v w

private theorem tensor_test_pairing
    (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ)) (hμG : μG.IsHaarMeasure) (hR : R.adelicHaar = μG)
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H)
    (a : ShrunkChart F ζ hζ U R P H)
    (A : LocalBall (KPCuspLogShape.dimension F * 3))
    (hA : coordinates F '' KPContLocalCubeEmbedding.closedCarrier A ⊆ a.domain)
    (ε : rootsOfUnity 3 F) (W : SquareFiniteFamily (U := U) (H := H))
    (φ : TestFunction A.toOpens ℂ ⊤) (f : S_U F ζ hζ U R P H)
    [Fintype a.Isotropy]
    (hfc : ∀ p, coordinates F p ∈ a.domain → frameCoefficient F ζ hζ U R P H (scalarCovered f)
      a.component (phaseClass F ζ hζ U ε) p = reynolds a.component a.center φ p)
    (hfs : scalarSupport f.val ⊆ a.baseDomain) :
    star (∫ b, pair W.val (D_U f).val b ∂KPContActualSectorCotangentL2.muU F ζ hζ U R P) =
      (((H.disintegration U).componentWeight a.component / (Nat.card a.Isotropy : ℝ≥0∞)).toReal : ℂ) *
        ∫ p in A.carrier, (density F p : ℂ) * ∑ j : Fin (KPCuspLogShape.dimension F * 3),
          ((if (finProdFinEquiv.symm j).2 = 2 then 1 else Real.exp (2 * (coordinates F p (finProdFinEquiv.symm j).1).2)) : ℂ) *
          ((chi F ζ hζ ε : ℂ) * cotangentDecode (ζ := ζ) (hζ := hζ) p
            (liftExtension a (coefficient W.val a) (labeledAInv (placeEquiv F ζ hζ) (coordinates F p))) j) *
          star (coordinateDerivativeList [j] (fun q => φ q) p) := by
  have hds : cotangentSupport (D_U f).val ⊆ scalarSupport f.val :=
    (kp_cont_actual_sector_test_differential_descent F ζ hζ μG hμG U R hR P H realization).differential_support f
  rw [cotangent_chart_normalization a W.val (D_U f).val (hds.trans hfs)]
  congr 1
  trans ∫ p in (coordinates F) ⁻¹' a.domain, (density F p : ℂ) *
      ∑ j : Fin (KPCuspLogShape.dimension F * 3),
        ((if (finProdFinEquiv.symm j).2 = 2 then 1 else Real.exp (2 * (coordinates F p (finProdFinEquiv.symm j).1).2)) : ℂ) *
          ((chi F ζ hζ ε : ℂ) * cotangentDecode (ζ := ζ) (hζ := hζ) p
            (liftExtension a (coefficient W.val a) (labeledAInv (placeEquiv F ζ hζ) (coordinates F p))) j) *
          star (coordinateDerivativeList [j] (reynolds a.component a.center φ) p)
  · apply setIntegral_congr_fun (a.domain_open.preimage (coordinates F).continuous).measurableSet
    intro p hp
    dsimp only
    rw [cotangent_pair_coordinates a W.val (D_U f).val p hp]
    simp only [Complex.star_def, inner_conj_symm]
    congr 1
    rw [← phased_decode_pair (ζ := ζ) (hζ := hζ) p _ _ ε]
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    have hne : frameCoefficient F ζ hζ U R P H (scalarCovered f) a.component (phaseClass F ζ hζ U ε) =ᶠ[𝓝 p]
        reynolds a.component a.center φ :=
      Filter.eventuallyEq_of_mem ((a.domain_open.preimage (coordinates F).continuous).mem_nhds hp) hfc
    change star (_ * _) = star (fderiv ℝ (reynolds a.component a.center φ) p (EuclideanSpace.single j 1))
    rw [← hne.fderiv_eq]
    exact congrArg star (phased_differential a f p hp ε j)
  · have h := KPContFriedrichsTensorReynolds.tensor_reynolds_integral a A hA ε W φ
    dsimp only at h
    convert h using 1
    · apply setIntegral_congr_fun (a.domain_open.preimage (coordinates F).continuous).measurableSet
      intro p hp
      dsimp only
      simp only [← chi_coe, cotangentDecode, apply_ite, Complex.ofReal_one]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      congr 1
      congr 1
      congr 2
      exact Subsingleton.elim _ _
    · apply setIntegral_congr_fun A.toOpens.isOpen.measurableSet
      intro p hp
      simp only [← chi_coe, cotangentDecode, apply_ite, Complex.ofReal_one]

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)

theorem projected_test_pairings (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ))
    (hμG : μG.IsHaarMeasure) (hR : R.adelicHaar = μG)
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H)
    (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F)
    (O : OrbifoldChart F ζ hζ U R P H i x) (m : PhaseSheets F ζ hζ U)
    (A : LocalBall (KPCuspLogShape.dimension F * 3))
    (hA : KPContLocalCubeEmbedding.closedCarrier A ⊆ chartDomain F ζ hζ U R P H i x O) :
    let G := MulAction.stabilizer (Component F ζ hζ U R P H i) x
    letI : Finite G := chart_stabilizer_finite F ζ hζ U R P H i x O
    letI := Fintype.ofFinite G
    let c : ℂ := (((H.disintegration U).componentWeight i /
      (isotropyOrder F ζ hζ U R P H i x : ℝ≥0∞)).toReal : ℝ)
    ∀ φ : TestFunction A.toOpens ℂ ⊤,
    ∃ f : KPContActualSectorSmoothTestModules.S_U F ζ hζ U R P H,
      (∀ p ∈ chartDomain F ζ hζ U R P H i x O,
        frameCoefficient F ζ hζ U R P H
          (KPContActualSectorSmoothTestModules.scalarCovered f) i m p =
        (Nat.card G : ℂ)⁻¹ * ∑ σ : G,
          (chi F ζ hζ (((H.atlas U).line i).rho σ.val) : ℂ)⁻¹ *
            (KPCuspGenuineMonodromy.scalarFiber F ζ hζ U).starProjection
              (φ (overlapCoordinate F ζ hζ U R P H i σ.val p))) ∧
      KPContActualSectorSmoothTestModules.scalarSupport f.val ⊆
        baseChartImage F ζ hζ U R P H i x O ∧
      (∀ w : KPContSectorClosedLpSubspace.H F ζ hζ R U,
        star (inner ℂ w (KPContActualSectorTestEmbeddings.iota f)) =
          c * ∫ p in A.carrier, (density F p : ℂ) *
            restriction F ζ hζ U R P H i x O m A hA w p * star (φ p)) ∧
      (∀ v : (KPContActualSectorFriedrichsSynthesis.A_U
          F ζ hζ U R P H μG hμG hR realization).closure.domain,
        ∀ ξ : IntegerSobolev A 1,
        KPContLocalEnergy.value ξ =
          restriction F ζ hζ U R P H i x O m A hA v.val →
        star (closedGradientForm
          (KPContActualSectorFriedrichsSynthesis.A_U
            F ζ hζ U R P H μG hμG hR realization) v
          (KPContActualSectorFriedrichsSynthesis.formTest
            F ζ hζ U R P H μG hμG hR realization f)) =
          c * ∫ p in A.carrier, (density F p : ℂ) *
            ∑ j : Fin (KPCuspLogShape.dimension F * 3),
              (((if (finProdFinEquiv.symm j).2 = 2 then 1 else
                Real.exp (2 * (coordinates F p (finProdFinEquiv.symm j).1).2)) : ℝ) : ℂ) *
                KPContLocalEnergy.gradient ξ j p *
                star (coordinateDerivativeList [j] (fun q => φ q) p)) := by
  letI : Finite (MulAction.stabilizer (Component F ζ hζ U R P H i) x) := chart_stabilizer_finite F ζ hζ U R P H i x O
  letI := Fintype.ofFinite (MulAction.stabilizer (Component F ζ hζ U R P H i) x)
  dsimp only
  intro φ
  obtain ⟨a,hai,hax,haA,haO,f,hfc,hfs⟩ := projected_test_in_shrinking μG hμG hR realization i x O m A hA φ
  have hsbase : scalarSupport f.val ⊆ baseChartImage F ζ hζ U R P H i x O := by
    intro z hz
    obtain ⟨y,hy⟩ := hfs hz
    refine ⟨Quotient.mk _ y.val, ⟨y.val, haO y.property, rfl⟩, ?_⟩
    subst i
    simp only [ShrunkChart.toBase, (H.atlas U).components_formula] at hy ⊢
    exact hy
  refine ⟨f,hfc,hsbase,?_,?_⟩
  · intro w
    exact projected_scalar_pairing μG hμG hR realization i x O m A hA φ f hfc hsbase w
  · intro v ξ hξ
    obtain ⟨ε,hε⟩ := QuotientGroup.mk'_surjective (centralLevel F ζ hζ U) m
    have hl := kp_cont_actual_sector_form_weak_localization F ζ hζ μG hμG U R hR P H realization
    obtain ⟨s,W,hs,hW,hweak⟩ := hl.closed_gradient v
    have hsξ : (fun p => KPContLocalEnergy.value ξ p) =ᵐ[volume.restrict A.carrier]
        (fun p => (KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ) * (s.val a.component).val (coordinates F p)) := by
      let b := (borelS F ζ hζ U R P H).symm s
      have hb : scalarEmbedding F ζ hζ U R P H b = v.val := by
        apply (sectorLineIsometry F ζ hζ U R P H).injective
        change (sectorLineIsometry F ζ hζ U R P H) ((toSector F ζ hζ U R P H) ((borelS F ζ hζ U R P H) b)) = _
        rw [sectorLineIsometry_toSector]
        simpa only [b, LinearEquiv.apply_symm_apply] using hs.symm
      have ht := restriction_representative F ζ hζ U R P H i x O m A hA v.val b hb
      have he : frameCoefficient F ζ hζ U R P H b.val i m =
          (fun p => (KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ) * (s.val a.component).val (coordinates F p)) := by
        rw [← hε]
        funext p
        change frameCoefficient F ζ hζ U R P H b.val i (phaseClass F ζ hζ U ε) p = _
        rw [frameCoefficient_class]
        have hbS : (KPContSectorScalarLineAlgebra.S F ζ hζ U R P H) b.val = s.val := by
          exact congrArg Subtype.val ((borelS F ζ hζ U R P H).apply_symm_apply s)
        rw [hbS,hai]
        rw [← chi_coe]
      rw [he] at ht
      rw [hξ]
      exact ht
    have hdecode := KPContFriedrichsWeakGradientCoordinates.coordinate_weak_gradient_decode s W.val hweak a A haA ε ξ hsξ
    have hgrad := test_gradient_class μG hμG hR realization f
    have hform := (hl.form_integral v (KPContActualSectorFriedrichsSynthesis.formTest F ζ hζ U R P H μG hμG hR realization f)
      W (cotangentSquareFamily (D_U f)) hW hgrad).2
    letI : Finite a.Isotropy := chart_stabilizer_finite F ζ hζ U R P H a.component a.center a.larger
    letI : Fintype a.Isotropy := Fintype.ofFinite a.Isotropy
    have hft : ∀ p, coordinates F p ∈ a.domain →
        frameCoefficient F ζ hζ U R P H (scalarCovered f) a.component (phaseClass F ζ hζ U ε) p =
          reynolds a.component a.center φ p := by
      intro p hp
      have hh := hfc p (haO hp)
      subst i
      subst x
      rw [← hε] at hh
      change frameCoefficient F ζ hζ U R P H (scalarCovered f) a.component (phaseClass F ζ hζ U ε) p = _ at hh
      convert hh using 1
    have hp := tensor_test_pairing μG hμG hR realization a A haA ε W φ f hft hfs
    rw [hform]
    change star (∫ b, pair W.val (D_U f).val b ∂KPContActualSectorCotangentL2.muU F ζ hζ U R P) = _
    rw [hp]
    have hc : (((H.disintegration U).componentWeight a.component / (Nat.card a.Isotropy : ℝ≥0∞)).toReal : ℂ) =
        (((H.disintegration U).componentWeight i / (isotropyOrder F ζ hζ U R P H i x : ℝ≥0∞)).toReal : ℂ) := by
      subst i
      subst x
      rfl
    rw [hc]
    congr 1
    apply integral_congr_ae
    have hdall : ∀ᵐ p ∂volume.restrict A.carrier, ∀ j, KPContLocalEnergy.gradient ξ j p =
        (KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ) * cotangentDecode (ζ := ζ) (hζ := hζ) p
          (liftExtension a (coefficient W.val a) (labeledAInv (placeEquiv F ζ hζ) (coordinates F p))) j := by
      exact (ae_all_iff).mpr hdecode
    filter_upwards [hdall] with p hp
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [hp j,← chi_coe]
    simp only [apply_ite,Complex.ofReal_one]

end DedekindZetaZeroFree.KPContFriedrichsChartProjectedPairings

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.Archimedean.CompactTranslateReconstruction
section







noncomputable section
open scoped Classical NumberField BigOperators

namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualRaisingLocal.SphericalReseeding

namespace UniformCompactSeparation

 def pointEvaluation {X : Type*} (S : Submodule ℂ (X → ℂ)) (x : X) :
    Module.Dual ℂ S := (LinearMap.proj x).comp S.subtype

private theorem finite_evaluation_dual_span {X : Type*}
    (S : Submodule ℂ (X → ℂ)) [FiniteDimensional ℂ S] :
    ∃ (m : ℕ) (x : Fin m → X),
      Submodule.span ℂ (Set.range (fun i => pointEvaluation S (x i))) = ⊤ := by
  have htop : Submodule.span ℂ (Set.range (pointEvaluation S)) = ⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro h hh
    have hx : ∃ x, h.val x ≠ 0 := by
      by_contra! hn
      apply hh
      apply Subtype.ext
      funext x
      exact hn x
    obtain ⟨x, hx⟩ := hx
    exact ⟨pointEvaluation S x, ⟨x, rfl⟩, hx⟩
  have hfg : (Submodule.span ℂ (Set.range (pointEvaluation S))).FG := by
    rw [htop]
    exact Module.Finite.fg_top
  obtain ⟨s, hs, he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp hfg
  have hx : ∀ e : s, ∃ x, pointEvaluation S x = e.val := by
    intro e
    exact hs e.property
  choose x hx using hx
  let E := Fintype.equivFin s
  refine ⟨Fintype.card s, fun i => x (E.symm i), ?_⟩
  have hr : Set.range (fun i => pointEvaluation S (x (E.symm i))) = (s : Set (Module.Dual ℂ S)) := by
    ext e
    constructor
    · rintro ⟨i, rfl⟩
      dsimp only
      rw [hx]
      exact (E.symm i).property
    · intro he
      refine ⟨E ⟨e, he⟩, ?_⟩
      simp only [Equiv.symm_apply_apply]
      exact hx ⟨e, he⟩
  rw [hr, ← he, htop]

theorem finite_evaluation_reconstruction {X : Type*}
    (S : Submodule ℂ (X → ℂ)) [FiniteDimensional ℂ S] :
    ∃ (n m : ℕ) (x : Fin m → X) (A : Fin n → Fin m → ℂ)
      (b : Fin n → S),
      ∀ (h : S) (y : X), h.val y = ∑ j, (∑ i, A j i * h.val (x i)) * (b j).val y := by
  obtain ⟨m, x, hx⟩ := finite_evaluation_dual_span S
  let b := Module.finBasis ℂ S
  have hc : ∀ j, ∃ A : Fin m → ℂ,
      ∑ i, A i • pointEvaluation S (x i) = b.coord j := by
    intro j
    apply (Submodule.mem_span_range_iff_exists_fun ℂ).mp
    rw [hx]
    exact Submodule.mem_top
  choose A hA using hc
  refine ⟨Module.finrank ℂ S, m, x, A, b, ?_⟩
  intro h y
  have hr := congrArg (fun z : S => z.val y) (b.sum_repr h)
  simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul,
    Pi.smul_apply, smul_eq_mul] at hr
  rw [← hr]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  have he := congrArg (fun e : Module.Dual ℂ S => e h) (hA j)
  simpa only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    pointEvaluation, LinearMap.comp_apply, LinearMap.proj_apply,
    Submodule.subtype_apply, Module.Basis.coord_apply] using he.symm

private theorem finite_evaluation_interpolation {X : Type*}
    (S : Submodule ℂ (X → ℂ)) [FiniteDimensional ℂ S] :
    ∃ (m : ℕ) (x : Fin m → X) (B : Fin m → X → ℂ),
      ∀ (h : S) (y : X), h.val y = ∑ i, B i y * h.val (x i) := by
  obtain ⟨n, m, x, A, b, hb⟩ := finite_evaluation_reconstruction S
  refine ⟨m, x, fun i y => ∑ j, A j i * (b j).val y, ?_⟩
  intro h y
  rw [hb]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (t : KPMsRationalCompactCrossPairing.Vplus F ζ hζ (KPContFlatSourceRecipe.D F ζ hζ))

def actualCompactTranslateSpace : Submodule ℂ (KPContSectorArchSphericalFibers.KInfinity F → ℂ) :=
  Submodule.span ℂ (Set.range (fun p :
    KPGlobalTorusFunctionData.finitePart F ζ hζ × KPContSectorArchSphericalFibers.KInfinity F =>
    fun k : KPContSectorArchSphericalFibers.KInfinity F =>
      t.val.val (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (k * p.2).val * p.1.val)))

private theorem insertion_commutes_finite
    (a : KPSmoothActualFlowData.GInfinity F)
    (c : KPGlobalTorusFunctionData.finitePart F ζ hζ) :
    Commute (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a) c.val := by
  apply DedekindZetaZeroFree.RepresentationTheory.ArchFiniteSplitting.insertion_commutes_finite
    F ζ hζ a ⟨c.val, ?_⟩
  obtain ⟨x, hx, he⟩ := c.property
  exact Subgroup.mem_map.mpr ⟨x, fun w => Subgroup.mem_iInf.mp hx w, he⟩

theorem actualCompactTranslateSpace_finiteDimensional :
    FiniteDimensional ℂ (actualCompactTranslateSpace F ζ hζ t) := by
  let O := Submodule.span ℂ (Set.range (fun u : (KPContFlatSourceRecipe.D F ζ hζ).K =>
    fun g => t.val.val (g * u.val)))
  letI : FiniteDimensional ℂ O :=
    KPGlobalResidualKernel.ScatteringResidue.source_raw_compact_orbit_finiteDimensional_public t
  obtain ⟨m, x, B, hB⟩ := finite_evaluation_interpolation O
  let L : (Fin m → O) →ₗ[ℂ] (KPContSectorArchSphericalFibers.KInfinity F → ℂ) :=
    { toFun := fun q k => ∑ i, (q i).val
        (x i * KPSmoothActualFlowData.archimedeanInsertion F ζ hζ k.val)
      map_add' := by intros; ext k; simp [Finset.sum_add_distrib]
      map_smul' := by intros; ext k; simp [Finset.mul_sum] }
  have hle : actualCompactTranslateSpace F ζ hζ t ≤ L.range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨c, u⟩, rfl⟩
    let tu : O := ⟨fun g => t.val.val
      (g * KPSmoothActualFlowData.archimedeanInsertion F ζ hζ u.val),
      Submodule.subset_span ⟨⟨_,
        KPContinuation.ArchCompact.archimedeanInsertion_mem_iwasawaCompact F ζ hζ u⟩, rfl⟩⟩
    refine ⟨fun i => B i c.val • tu, ?_⟩
    funext k
    let v : O := ⟨fun g => t.val.val
      (g * KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (k * u).val),
      Submodule.subset_span ⟨⟨_,
        KPContinuation.ArchCompact.archimedeanInsertion_mem_iwasawaCompact F ζ hζ (k * u)⟩, rfl⟩⟩
    have hv := hB v c.val
    have hi := (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.1 k.val u.val
    have hc := insertion_commutes_finite F ζ hζ (k * u).val c
    change (∑ i, B i c.val * t.val.val
      ((x i * KPSmoothActualFlowData.archimedeanInsertion F ζ hζ k.val) *
        KPSmoothActualFlowData.archimedeanInsertion F ζ hζ u.val)) = _
    have he : KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (k * u).val =
        KPSmoothActualFlowData.archimedeanInsertion F ζ hζ k.val *
        KPSmoothActualFlowData.archimedeanInsertion F ζ hζ u.val := hi
    change (∑ i, B i c.val * t.val.val
      ((x i * KPSmoothActualFlowData.archimedeanInsertion F ζ hζ k.val) *
        KPSmoothActualFlowData.archimedeanInsertion F ζ hζ u.val)) =
      t.val.val (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (k * u).val * c.val)
    rw [hc.eq]
    simpa only [v, he, mul_assoc] using hv.symm
  exact Submodule.finiteDimensional_of_le hle

theorem actualCompactTranslateSpace_right_invariant
    (h : actualCompactTranslateSpace F ζ hζ t)
    (u : KPContSectorArchSphericalFibers.KInfinity F) :
    (fun k => h.val (k * u)) ∈ actualCompactTranslateSpace F ζ hζ t := by
  refine Submodule.span_induction (p := fun f _ =>
    (fun k => f (k * u)) ∈ actualCompactTranslateSpace F ζ hζ t) ?_ ?_ ?_ ?_ h.property
  · rintro f ⟨⟨c, v⟩, rfl⟩
    apply Submodule.subset_span
    refine ⟨(c, u * v), ?_⟩
    funext k
    simp only [mul_assoc]
  · exact Submodule.zero_mem _
  · intro f g hf hg htf htg
    exact Submodule.add_mem _ htf htg
  · intro a f hf htf
    exact Submodule.smul_mem _ a htf

theorem actual_source_uniform_compact_evaluation_reconstruction :
    ∃ (n m : ℕ) (k : Fin m → KPContSectorArchSphericalFibers.KInfinity F)
      (A : Fin n → Fin m → ℂ)
      (b : Fin n → actualCompactTranslateSpace F ζ hζ t),
      ∀ (a : KPContSectorArchSphericalFibers.KInfinity F)
        (c : KPGlobalTorusFunctionData.finitePart F ζ hζ),
        t.val.val (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a.val * c.val) =
          ∑ j, evalCoefficient F ζ hζ t k (A j) c * (b j).val a := by
  let S := actualCompactTranslateSpace F ζ hζ t
  letI : FiniteDimensional ℂ S := actualCompactTranslateSpace_finiteDimensional F ζ hζ t
  obtain ⟨n, m, k, A, b, hb⟩ := finite_evaluation_reconstruction S
  refine ⟨n, m, k, A, b, ?_⟩
  intro a c
  have hh : (fun a : KPContSectorArchSphericalFibers.KInfinity F => t.val.val
    (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a.val * c.val)) ∈ S := by
    exact Submodule.subset_span ⟨(c, 1), by simp⟩
  exact hb ⟨_, hh⟩ a

end UniformCompactSeparation

end DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualRaisingLocal.SphericalReseeding

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.Archimedean.UniformHarmonicBands
section






noncomputable section
open scoped Classical NumberField BigOperators

namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualRaisingLocal.SphericalReseeding.UniformCompactSeparation

open NumberField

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
  rw [← hz]
  rw [← Matrix.GeneralLinearGroup.scalar_commute]
  exact (KPCplxPrincipalSeriesCharts.central_invariance s f z a).symm

private theorem kfinite_pi (s : ℝ)
    (f : KPCplxPrincipalSeriesCharts.PrincipalSeries s)
    (hf : KPContHolomorphicKGeneration.IsKFinite s f)
    (u : KPCplxPrincipalSeriesCharts.compactSubgroup) :
    KPContHolomorphicKGeneration.IsKFinite s (KPCplxPrincipalSeriesCharts.pi s u f) := by
  letI : FiniteDimensional ℂ (Submodule.span ℂ
    (Set.range (fun k : KPCplxPrincipalSeriesCharts.compactSubgroup => KPCplxPrincipalSeriesCharts.pi s k f))) := hf
  change FiniteDimensional ℂ (Submodule.span ℂ
    (Set.range (fun k : KPCplxPrincipalSeriesCharts.compactSubgroup => KPCplxPrincipalSeriesCharts.pi s k (KPCplxPrincipalSeriesCharts.pi s u f))))
  apply Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ
    (Set.range (fun k : KPCplxPrincipalSeriesCharts.compactSubgroup => KPCplxPrincipalSeriesCharts.pi s k f)))
  apply Submodule.span_le.mpr
  rintro _ ⟨k, rfl⟩
  dsimp only
  rw [← KPCplxPrincipalSeriesCharts.pi_mul]
  exact Submodule.subset_span ⟨k * u, rfl⟩

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (t : KPMsRationalCompactCrossPairing.Vplus F ζ hζ (KPContFlatSourceRecipe.D F ζ hζ))

 def singleCompact (w : InfinitePlace F) (x : KPCplxCharacterHaar.ComplexSU2) :
    KPContSectorArchSphericalFibers.KInfinity F :=
  compactTuple F (Function.update (fun _ => 1) w x)

 def slotRestriction (w : InfinitePlace F) :
    (KPContSectorArchSphericalFibers.KInfinity F → ℂ) →ₗ[ℂ]
      (KPCplxCharacterHaar.ComplexSU2 → ℂ) where
  toFun h x := h (singleCompact F w x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem slot_generator_native (w : InfinitePlace F)
    (c : KPGlobalTorusFunctionData.finitePart F ζ hζ)
    (u : KPContSectorArchSphericalFibers.KInfinity F) :
    ∃ f : KPCplxPrincipalSeriesCharts.PrincipalSeries KPCplxPrincipalSeriesCharts.positiveParameter,
      KPContHolomorphicKGeneration.IsKFinite KPCplxPrincipalSeriesCharts.positiveParameter f ∧
      ∀ x, f (KPCplxCharacterHaar.complexSU2Embedding x) = t.val.val
        (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (singleCompact F w x * u).val * c.val) := by
  obtain ⟨f, hf, he⟩ := actual_one_slot_source_principal_series F ζ hζ t w u c
  obtain ⟨r, hr⟩ := KPContinuation.ArchCompact.KInfinity_has_su2 F ζ hζ u
  let uw : KPCplxPrincipalSeriesCharts.compactSubgroup := ⟨u.val w, ⟨r w, hr w⟩⟩
  refine ⟨KPCplxPrincipalSeriesCharts.pi _ uw f, kfinite_pi _ f hf uw, ?_⟩
  intro x
  dsimp only [uw]
  rw [← hr w, KPCplxPrincipalSeriesCharts.pi_mk]
  change f (KPCplxCharacterHaar.complexSU2Embedding x * KPCplxCharacterHaar.complexSU2Embedding (r w)) = _
  rw [he]
  apply congrArg (fun a => t.val.val (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a * c.val))
  funext v
  by_cases hv : v = w
  · subst v
    simp [singleCompact, compactTuple, map_mul, hr]
  · simp [singleCompact, compactTuple, hv]

 abbrev nativeBand (N : ℕ) := (Finset.range (N + 1)).sup
  (KPCplxIntertwinerEigenvalues.harmonicKType KPCplxPrincipalSeriesCharts.positiveParameter)

private theorem nativeBand_mono {N M : ℕ} (h : N ≤ M) : nativeBand N ≤ nativeBand M :=
  Finset.sup_mono (Finset.range_mono (Nat.add_le_add_right h 1))

private theorem kfinite_in_band
    (f : KPCplxPrincipalSeriesCharts.PrincipalSeries KPCplxPrincipalSeriesCharts.positiveParameter)
    (hf : KPContHolomorphicKGeneration.IsKFinite KPCplxPrincipalSeriesCharts.positiveParameter f) :
    ∃ N, f ∈ nativeBand N := by
  obtain ⟨I, a, ha, he⟩ := RepresentationTheory.KPContHolomorphicKGenerationProve.kFinite_finite_harmonic_decomposition _ f hf
  refine ⟨I.sup id, ?_⟩
  rw [← he]
  apply Submodule.sum_mem
  intro i hi
  exact (Finset.le_sup (f := KPCplxIntertwinerEigenvalues.harmonicKType KPCplxPrincipalSeriesCharts.positiveParameter)
    (show i ∈ Finset.range (I.sup id + 1) from Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)))) (ha i hi)

 def coordinateSpace (w : InfinitePlace F) : Submodule ℂ (KPCplxCharacterHaar.ComplexSU2 → ℂ) :=
  (actualCompactTranslateSpace F ζ hζ t).map (slotRestriction F w)

private theorem coordinateSpace_finite (w : InfinitePlace F) :
    FiniteDimensional ℂ (coordinateSpace F ζ hζ t w) := by
  letI := actualCompactTranslateSpace_finiteDimensional F ζ hζ t
  exact inferInstanceAs (FiniteDimensional ℂ ((actualCompactTranslateSpace F ζ hζ t).map (slotRestriction F w)))

private theorem coordinateSpace_uniform_band (w : InfinitePlace F) :
    ∃ N, coordinateSpace F ζ hζ t w ≤
      (nativeBand N).map (KPCplxIntertwinerEigenvalues.compactRestriction _) := by
  let R := KPCplxIntertwinerEigenvalues.compactRestriction KPCplxPrincipalSeriesCharts.positiveParameter
  let g := fun p : KPGlobalTorusFunctionData.finitePart F ζ hζ × KPContSectorArchSphericalFibers.KInfinity F =>
    fun x : KPCplxCharacterHaar.ComplexSU2 => t.val.val
      (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (singleCompact F w x * p.2).val * p.1.val)
  have hT : coordinateSpace F ζ hζ t w = Submodule.span ℂ (Set.range g) := by
    unfold coordinateSpace actualCompactTranslateSpace
    rw [Submodule.map_span]
    congr 1
    ext f
    simp only [Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
      exact ⟨p, rfl⟩
    · rintro ⟨p, rfl⟩
      exact ⟨_, ⟨p, rfl⟩, rfl⟩
  letI := coordinateSpace_finite F ζ hζ t w
  have hfg : (Submodule.span ℂ (Set.range g)).FG := by
    rw [← hT]
    exact Module.Finite.iff_fg.mp inferInstance
  obtain ⟨s, hs, he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp hfg
  have hn : ∀ b : s, ∃ N, b.val ∈ (nativeBand N).map R := by
    intro b
    obtain ⟨⟨c, u⟩, hp⟩ := hs b.property
    obtain ⟨f, hf, hfe⟩ := slot_generator_native F ζ hζ t w c u
    obtain ⟨N, hN⟩ := kfinite_in_band f hf
    refine ⟨N, Submodule.mem_map.mpr ⟨f, hN, ?_⟩⟩
    rw [← hp]
    exact funext hfe
  choose N hN using hn
  refine ⟨s.attach.sup N, ?_⟩
  rw [hT, he]
  apply Submodule.span_le.mpr
  intro b hb
  exact Submodule.map_mono (nativeBand_mono (Finset.le_sup (Finset.mem_attach s ⟨b, hb⟩))) (hN ⟨b, hb⟩)

private theorem all_slices_coordinate (h : actualCompactTranslateSpace F ζ hζ t)
    (w : InfinitePlace F) (a : InfinitePlace F → KPCplxCharacterHaar.ComplexSU2) :
    (fun x => h.val (compactTuple F (Function.update a w x))) ∈ coordinateSpace F ζ hζ t w := by
  let b := compactTuple F (Function.update a w 1)
  have hm := actualCompactTranslateSpace_right_invariant F ζ hζ t h b
  refine Submodule.mem_map.mpr ⟨fun k => h.val (k * b), hm, ?_⟩
  funext x
  apply congrArg h.val
  apply Subtype.ext
  funext v
  by_cases hv : v = w <;> simp [singleCompact, b, compactTuple, hv]

private theorem coordinate_interpolation (w : InfinitePlace F) (N : ℕ)
    (hN : coordinateSpace F ζ hζ t w ≤ (nativeBand N).map (KPCplxIntertwinerEigenvalues.compactRestriction _)) :
    ∃ (n : ℕ) (x : Fin n → KPCplxCharacterHaar.ComplexSU2) (b : Fin n → nativeBand N),
      ∀ (h : coordinateSpace F ζ hζ t w) (y : KPCplxCharacterHaar.ComplexSU2),
        h.val y = ∑ i, h.val (x i) * (b i).val (KPCplxCharacterHaar.complexSU2Embedding y) := by
  let S := coordinateSpace F ζ hζ t w
  letI : FiniteDimensional ℂ S := coordinateSpace_finite F ζ hζ t w
  obtain ⟨n, m, x, A, b, hb⟩ := finite_evaluation_reconstruction S
  have hc : ∀ i : Fin m, (∑ j, A j i • (b j).val) ∈ S := by
    intro i
    exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (b j).property)
  have he : ∀ i : Fin m, ∃ f : nativeBand N,
      KPCplxIntertwinerEigenvalues.compactRestriction _ f.val = ∑ j, A j i • (b j).val := by
    intro i
    obtain ⟨f, hf, he⟩ := Submodule.mem_map.mp (hN (hc i))
    exact ⟨⟨f, hf⟩, he⟩
  choose f hf using he
  refine ⟨m, x, f, ?_⟩
  intro h y
  rw [hb]
  have hy (i : Fin m) := congrFun (hf i) y
  simp only [KPCplxIntertwinerEigenvalues.compactRestriction, LinearMap.coe_mk,
    AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hy
  simp_rw [hy, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

 def partialProducts {ι X : Type*} [Fintype ι] (V : ι → Type*)
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (E : ∀ i, V i →ₗ[ℂ] (X → ℂ)) (s : Finset ι) : Submodule ℂ ((ι → X) → ℂ) :=
  Submodule.span ℂ (Set.range (fun v : ∀ i, V i => fun a => ∏ i ∈ s, E i (v i) (a i)))

private theorem partialProducts_mul {ι X : Type*} [Fintype ι] [DecidableEq ι]
    (V : ι → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (E : ∀ i, V i →ₗ[ℂ] (X → ℂ)) (s : Finset ι) (w : ι) (hw : w ∉ s)
    (v : V w) (q : (ι → X) → ℂ) (hq : q ∈ partialProducts V E s) :
    (fun a => E w v (a w) * q a) ∈ partialProducts V E (insert w s) := by
  refine Submodule.span_induction (p := fun q _ => (fun a => E w v (a w) * q a) ∈ partialProducts V E (insert w s)) ?_ ?_ ?_ ?_ hq
  · rintro _ ⟨b, rfl⟩
    apply Submodule.subset_span
    refine ⟨Function.update b w v, ?_⟩
    funext a
    dsimp only
    rw [Finset.prod_insert hw]
    simp only [Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hw)]
  · simpa only [Pi.zero_def, mul_zero] using (Submodule.zero_mem (partialProducts V E (insert w s)))
  · intro f g hf hg hf' hg'
    simpa only [Pi.add_def, mul_add] using Submodule.add_mem _ hf' hg'
  · intro c f hf hf'
    simpa only [Pi.smul_def, smul_eq_mul, mul_left_comm] using Submodule.smul_mem _ c hf'

private theorem tensor_interpolation {ι X : Type*} [Fintype ι] [DecidableEq ι]
    (V : ι → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (E : ∀ i, V i →ₗ[ℂ] (X → ℂ)) (n : ι → ℕ)
    (x : ∀ i, Fin (n i) → X) (b : ∀ i, Fin (n i) → V i)
    (s : Finset ι) (f : (ι → X) → ℂ) (a₀ : ι → X)
    (hf : ∀ w ∈ s, ∀ a, f a = ∑ j, f (Function.update a w (x w j)) * E w (b w j) (a w))
    (hd : ∀ a, f a = f (fun i => if i ∈ s then a i else a₀ i)) :
    f ∈ partialProducts V E s := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    have he : f = fun _ => f a₀ := by funext a; simpa using hd a
    rw [he]
    have h1 : (fun _ : ι → X => (1 : ℂ)) ∈ partialProducts V E ∅ :=
      Submodule.subset_span ⟨fun _ => 0, by simp⟩
    simpa only [Pi.smul_def, smul_eq_mul, mul_one] using Submodule.smul_mem _ (f a₀) h1
  | @insert w s hw ih =>
    have hqi : ∀ j : Fin (n w), (fun a => f (Function.update a w (x w j))) ∈ partialProducts V E s := by
      intro j
      apply ih
      · intro v hv a
        have hne : v ≠ w := ne_of_mem_of_not_mem hv hw
        have hh := hf v (Finset.mem_insert_of_mem hv) (Function.update a w (x w j))
        simpa only [Function.update_of_ne hne, Function.update_comm hne] using hh
      · intro a
        have hh := hd (Function.update a w (x w j))
        have hh' := hd (Function.update (fun i => if i ∈ s then a i else a₀ i) w (x w j))
        rw [hh, hh']
        congr 1
        funext i
        by_cases hi : i = w
        · subst i; simp
        · by_cases his : i ∈ s <;> simp [hi, his]
    have he : f = ∑ j, (fun a => E w (b w j) (a w) * f (Function.update a w (x w j))) := by
      funext a
      simpa only [Finset.sum_apply, mul_comm] using hf w (Finset.mem_insert_self w s) a
    rw [he]
    exact Submodule.sum_mem _ (fun j _ => partialProducts_mul V E s w hw (b w j) _ (hqi j))

theorem actual_compact_translate_space_mem_uniform_native_bands
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (t : KPMsRationalCompactCrossPairing.Vplus F ζ hζ
      (KPContFlatSourceRecipe.D F ζ hζ)) :
    ∃ N : NumberField.InfinitePlace F → ℕ,
      actualCompactTranslateSpace F ζ hζ t ≤
        Submodule.span ℂ (Set.range (fun f :
          (w : NumberField.InfinitePlace F) →
            ↥((Finset.range (N w + 1)).sup
              (KPCplxIntertwinerEigenvalues.harmonicKType
                KPCplxPrincipalSeriesCharts.positiveParameter)) =>
          fun k : KPContSectorArchSphericalFibers.KInfinity F =>
            ∏ w, (f w).val ((k.val w).out))) := by
  classical
  have hn := fun w => coordinateSpace_uniform_band F ζ hζ t w
  choose N hN using hn
  have hc := fun w => coordinate_interpolation F ζ hζ t w (N w) (hN w)
  choose n x b hb using hc
  let V : InfinitePlace F → Type := fun w => ↥(nativeBand (N w))
  let E := fun w : InfinitePlace F =>
    (KPCplxIntertwinerEigenvalues.compactRestriction KPCplxPrincipalSeriesCharts.positiveParameter).domRestrict (nativeBand (N w))
  have hprod (h : actualCompactTranslateSpace F ζ hζ t) :
      (fun a => h.val (compactTuple F a)) ∈ partialProducts V E Finset.univ := by
    apply tensor_interpolation V E n x b Finset.univ _ (fun _ => 1)
    · intro w hw a
      have hm := all_slices_coordinate F ζ hζ t h w a
      have hi := hb w ⟨_, hm⟩ (a w)
      change h.val (compactTuple F a) = ∑ j,
        h.val (compactTuple F (Function.update a w (x w j))) *
          (b w j).val (KPCplxCharacterHaar.complexSU2Embedding (a w))
      simpa only [Function.update_eq_self] using hi
    · intro a
      simp only [Finset.mem_univ, ite_true]
  choose r hr using KPContinuation.ArchCompact.KInfinity_has_su2 F ζ hζ
  let L : ((InfinitePlace F → KPCplxCharacterHaar.ComplexSU2) → ℂ) →ₗ[ℂ]
      (KPContSectorArchSphericalFibers.KInfinity F → ℂ) :=
    { toFun := fun f k => f (r k)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨N, ?_⟩
  intro h hh
  have hL : (partialProducts V E Finset.univ).map L ≤
      Submodule.span ℂ (Set.range (fun f : ∀ w : InfinitePlace F, nativeBand (N w) =>
        fun k : KPContSectorArchSphericalFibers.KInfinity F => ∏ w, (f w).val ((k.val w).out))) := by
    unfold partialProducts
    rw [Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨f, rfl⟩, rfl⟩
    apply Submodule.subset_span
    refine ⟨f, ?_⟩
    funext k
    apply Finset.prod_congr rfl
    intro w _
    apply section_mk_eq
    exact (Quotient.out_eq (k.val w)).trans (hr k w).symm
  apply hL
  refine Submodule.mem_map.mpr ⟨fun a => h (compactTuple F a), hprod ⟨h, hh⟩, ?_⟩
  funext k
  apply congrArg h
  apply Subtype.ext
  funext w
  exact hr k w

end DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualRaisingLocal.SphericalReseeding.UniformCompactSeparation

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.TorusTensorFormula
section







noncomputable section
open scoped Classical NumberField NNReal BigOperators
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.EisensteinReferenceSections.FullTorusFormula
open KPGlobalProductPolarizationCharacter KPAdelicCoverRestrictedProduct
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (P : KPGlobalTorusFiniteStages.CompatibleModelData F ζ hζ)
variable (C : KPGlobalTorusFiniteStages.LocalFiberData F ζ hζ P)

private theorem rawProduct_arch_only (x : rawB F ζ hζ P.localData)
    (hf : ∀ q, x.val (Sum.inr q) = 1) :
    rawProduct F ζ hζ P.localData P.adjustment x =
      ∏ w, KPGlobalCenterRationalCharacter.localValue F ζ hζ (Sum.inl w) (x.val (Sum.inl w)) := by
  have he (v : KPHilbert.Place F) :
      adjustedLocalValue F ζ hζ P.localData P.adjustment v (rawCoordinate F ζ hζ P.localData x v) =
      (match v with
      | Sum.inl w => KPGlobalCenterRationalCharacter.localValue F ζ hζ (Sum.inl w) (x.val (Sum.inl w))
      | Sum.inr _ => 1) := by
    have hv := Classical.choose_spec (raw_coordinate_mem F ζ hζ P.localData x v)
    change (rawCoordinate F ζ hζ P.localData x v).val.val = _ at hv
    cases v with
    | inl w =>
      let := KPGlobalCubicIdelePairing.local_complex_trivial F w
      let z : localCenter F ζ hζ (Sum.inl w) :=
        ⟨(rawCoordinate F ζ hζ P.localData x (Sum.inl w)).val, by exact Subsingleton.elim _ _⟩
      simp only [adjustedLocalValue, P.adjustment.complex_unchanged]
      change (P.localData.localData (Sum.inl w)).lambda _ * 1 = _
      rw [mul_one, (P.localData.localData (Sum.inl w)).extends_center _ z rfl]
      exact localOmega_raw_formula F ζ hζ (Sum.inl w) z _ hv.symm
    | inr q =>
      have hc : rawCoordinate F ζ hζ P.localData x (Sum.inr q) = 1 := by
        apply Subtype.ext
        apply Subtype.ext
        rw [hv, hf q, map_one]
        rfl
      rw [hc]
      simp only [adjustedLocalValue, map_one, one_mul]
      convert map_one (P.adjustment.chi (Sum.inr q)) using 1
      congr 1
      apply Subtype.ext
      exact map_one _
  unfold rawProduct
  simp_rw [he]
  let S : Finset (KPHilbert.Place F) := Finset.univ.image Sum.inl
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := S)]
  · exact Finset.prod_image (by intros a ha b hb hab; exact Sum.inl_injective hab)
  · intro v hv
    cases v with
    | inl w => simp [S]
    | inr q => exact False.elim (hv rfl)

theorem lambdaB_arch_only
    (b : B F ζ hζ P.localData) (x : rawB F ζ hζ P.localData)
    (hf : ∀ q, x.val (Sum.inr q) = 1)
    (hx : scalarQuotient F ζ hζ (amalgamation F ζ hζ x.val) = b.val.val) :
    lambdaB F ζ hζ P.localData P.adjustment b =
      ∏ w, KPGlobalCenterRationalCharacter.localValue F ζ hζ (Sum.inl w) (x.val (Sum.inl w)) := by
  exact (lambdaB_raw_formula F ζ hζ P.localData P.adjustment b x hx).trans
    (rawProduct_arch_only F ζ hζ P x hf)

private theorem norm_phase (ε : rootsOfUnity 3 F) :
    ‖(KPSourceConvention.ordinaryGenuineCharacter F ζ hζ ε : ℂ)‖ = 1 := by
  apply Complex.norm_eq_one_of_pow_eq_one (n := 3) _ (by decide)
  have h : ε ^ 3 = 1 := Subtype.ext ε.property
  have hc : KPSourceConvention.ordinaryGenuineCharacter F ζ hζ ε ^ 3 = 1 := by
    rw [← map_pow, h, map_one]
  exact congrArg (fun z : ℂˣ => (z : ℂ)) hc

private theorem productUnit_arch_only
    (b : B F ζ hζ P.localData) (x : rawB F ζ hζ P.localData)
    (hf : ∀ q, x.val (Sum.inr q) = 1)
    (hx : scalarQuotient F ζ hζ (amalgamation F ζ hζ x.val) = b.val.val) :
    (KPGlobalTorusFiniteStages.productUnitCharacter F ζ hζ P.localData P.adjustment b : ℂ) =
      ∏ w, (KPSourceConvention.ordinaryGenuineCharacter F ζ hζ (x.val (Sum.inl w)).epsilon : ℂ) := by
  let g := b.val
  let h w := (KPGlobalCenterRationalCharacterModulus.raw_torus_local_ratio F ζ hζ x.val g hx (Sum.inl w)).choose
  let p w : (ℝ≥0)ˣ := KPGlobalCenterRationalCharacter.sixthPower (Units.mk0
    (KPGlobalCenterRationalCharacter.localAbs F (Sum.inl w) ((h w).1.unit * (h w).2.unit⁻¹))
    (ne_of_gt (KPGlobalCenterRationalCharacter.localAbs_pos F (Sum.inl w) _)))
  have hv w : KPGlobalCenterRationalCharacter.localValue F ζ hζ (Sum.inl w) (x.val (Sum.inl w)) =
      KPSourceConvention.ordinaryGenuineCharacter F ζ hζ (x.val (Sum.inl w)).epsilon *
        KPGlobalCenterRationalCharacter.positiveComplex (p w) := by
    rw [KPGlobalCenterRationalCharacter.localValue, dite_eq_left (h w)]
    rfl
  have hl := lambdaB_arch_only F ζ hζ P b x hf hx
  simp_rw [hv] at hl
  rw [Finset.prod_mul_distrib] at hl
  rw [← map_prod KPGlobalCenterRationalCharacter.positiveComplex] at hl
  let φ := ∏ w, KPSourceConvention.ordinaryGenuineCharacter F ζ hζ (x.val (Sum.inl w)).epsilon
  let pAll := ∏ w, p w
  have hnφ : ‖(φ : ℂ)‖ = 1 := by
    rw [show (φ : ℂ) = ∏ w, (KPSourceConvention.ordinaryGenuineCharacter F ζ hζ (x.val (Sum.inl w)).epsilon : ℂ) from
      map_prod (Units.coeHom ℂ) _ _]
    rw [norm_prod]
    simp_rw [norm_phase]
    simp
  have hp (u : (ℝ≥0)ˣ) : ‖(KPGlobalCenterRationalCharacter.positiveComplex u : ℂ)‖ = ((u : ℝ≥0) : ℝ) := by
    change ‖(((u : ℝ≥0) : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hn := lambdaB_norm F ζ hζ P.localData P.adjustment b
  rw [hl, Units.val_mul, norm_mul, hnφ, one_mul, hp] at hn
  have heq : pAll = KPGlobalCenterRationalCharacter.nu F ζ hζ b.val := by
    apply Units.ext
    exact NNReal.eq hn
  change ((lambdaB F ζ hζ P.localData P.adjustment b /
    KPGlobalCenterRationalCharacter.positiveComplex (KPGlobalCenterRationalCharacter.nu F ζ hζ b.val) : ℂˣ) : ℂ) = _
  rw [hl, ← heq]
  change ((φ * KPGlobalCenterRationalCharacter.positiveComplex pAll /
    KPGlobalCenterRationalCharacter.positiveComplex pAll : ℂˣ) : ℂ) = _
  rw [mul_div_cancel_right]
  exact map_prod (Units.coeHom ℂ) _ _

theorem raw_diagonal (g : KPGlobalTorusFunctionData.E F ζ hζ)
    (x : RestrictedCover F ζ hζ)
    (hx : scalarQuotient F ζ hζ (amalgamation F ζ hζ x) = g.val) :
    ∀ v, (x v).g 1 0 = 0 ∧ (x v).g 0 1 = 0 := by
  obtain ⟨A, hA, h10, h01⟩ := g.property
  have he : QuotientGroup.mk' (scalarSubgroup F) (restrictedProjection F ζ hζ x) =
      QuotientGroup.mk' (scalarSubgroup F) A := by
    change pglProjection F ζ hζ (scalarQuotient F ζ hζ (amalgamation F ζ hζ x)) = _
    rw [hx, hA]
  obtain ⟨s, ⟨u, hu⟩, hs⟩ := (QuotientGroup.mk'_eq_mk' (scalarSubgroup F)).mp he
  have hm : restrictedProjection F ζ hζ x = A * (Matrix.GeneralLinearGroup.scalar (Fin 2) u)⁻¹ := by
    rw [← hu] at hs
    exact eq_mul_inv_of_mul_eq hs
  have hd : (restrictedProjection F ζ hζ x) 1 0 = 0 ∧
      (restrictedProjection F ζ hζ x) 0 1 = 0 := by
    rw [hm]
    simp [← map_inv, Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_apply, Matrix.scalar, h10, h01]
  intro v
  have h := congrArg (adeleEval F v) hd.1
  have h' := congrArg (adeleEval F v) hd.2
  have hev := restrictedProjection_eval F ζ hζ x v
  have hh := congrArg (fun M : KPLocalCover.LocalGL2 F v => M 1 0) hev
  have hh' := congrArg (fun M : KPLocalCover.LocalGL2 F v => M 0 1) hev
  exact ⟨hh.symm.trans (by simpa [matrixEval] using h),
    hh'.symm.trans (by simpa [matrixEval] using h')⟩

theorem raw_image_torus (x : RestrictedCover F ζ hζ)
    (hd : ∀ v, (x v).g 1 0 = 0 ∧ (x v).g 0 1 = 0) :
    scalarQuotient F ζ hζ (amalgamation F ζ hζ x) ∈ KPGlobalTorusFunctionData.E F ζ hζ := by
  refine ⟨restrictedProjection F ζ hζ x, rfl, ?_, ?_⟩
  · apply Prod.ext
    · funext w; exact (hd (Sum.inl w)).1
    · apply RestrictedProduct.ext; intro q; exact (hd (Sum.inr q)).1
  · apply Prod.ext
    · funext w; exact (hd (Sum.inl w)).2
    · apply RestrictedProduct.ext; intro q; exact (hd (Sum.inr q)).2

private theorem arch_mem_product (raw : RestrictedCover F ζ hζ)
    (e : KPGlobalTorusFunctionData.E F ζ hζ)
    (he : scalarQuotient F ζ hζ (amalgamation F ζ hζ raw) = e.val)
    (hf : ∀ q, raw (Sum.inr q) = 1) : e ∈ B F ζ hζ P.localData := by
  change ∀ v, KPGlobalCubicIdelePairing.classComparison F (pD F ζ hζ e) v ∈ (P.localData.localData v).L
  intro v
  cases v with
  | inl w => rw [P.localData.complex_full]; trivial
  | inr q =>
    change KPGlobalCubicIdelePairing.localClass F (Sum.inr q)
      (KPGlobalCubicIdelePairing.ideleEval F (Sum.inr q) (KPGlobalTorusFunctionData.p F ζ hζ e)) ∈ _
    obtain ⟨h, hr⟩ := KPGlobalCenterRationalCharacterModulus.raw_torus_local_ratio F ζ hζ raw e he (Sum.inr q)
    have hval : KPGlobalCubicIdelePairing.ideleEval F (Sum.inr q) (KPGlobalTorusFunctionData.p F ζ hζ e) = 1 := by
      apply Units.ext
      rw [← hr, Units.val_mul, Units.val_inv_eq_inv_val, IsUnit.unit_spec, IsUnit.unit_spec, hf q]
      simp
    rw [hval, map_one]
    exact Subgroup.one_mem _

theorem finiteTensorRealization_full_raw_formula
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) (hS : C.exceptional ⊆ S)
    (f : ∀ q : S, KPGlobalTorusFiniteStages.LocalFiber F ζ hζ P C q)
    (raw : RestrictedCover F ζ hζ)
    (t : ∀ q, KPLocalExceptionalConstruction.actualTorus F ζ hζ q)
    (e : KPGlobalTorusFunctionData.E F ζ hζ)
    (ht : ∀ q, (t q).val = KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (raw (Sum.inr q)))
    (he : scalarQuotient F ζ hζ (amalgamation F ζ hζ raw) = e.val) :
    (KPGlobalTorusFiniteStages.finiteTensorRealization F ζ hζ P C S hS
      (PiTensorProduct.tprod ℂ f)).val.val e =
      (∏ w, (KPSourceConvention.ordinaryGenuineCharacter F ζ hζ (raw (Sum.inl w)).epsilon : ℂ)) *
      ∏ᶠ q, KPGlobalTorusFiniteStages.localUntwistedEvaluation F ζ hζ P C q
        (if h : q ∈ S then f ⟨q, h⟩ else KPGlobalTorusFiniteStages.localReference F ζ hζ P C q) (t q) := by
  have hd := raw_diagonal F ζ hζ e raw he
  let xi : RestrictedCover F ζ hζ :=
    ⟨fun v => match v with | Sum.inl w => raw (Sum.inl w) | Sum.inr _ => 1,
      Filter.Eventually.of_forall (by intro v; cases v <;> simp [compact])⟩
  let xf : RestrictedCover F ζ hζ :=
    ⟨fun v => match v with | Sum.inl _ => 1 | Sum.inr q => raw (Sum.inr q),
      raw.property.mono (by intro v hv; cases v with | inl w => trivial | inr q => exact hv)⟩
  have hdi : ∀ v, (xi v).g 1 0 = 0 ∧ (xi v).g 0 1 = 0 := by
    intro v; cases v with
    | inl w => exact hd (Sum.inl w)
    | inr q => simp [xi, KPLocalCover.one_g]
  have hdf : ∀ v, (xf v).g 1 0 = 0 ∧ (xf v).g 0 1 = 0 := by
    intro v; cases v with
    | inl w => simp [xf, KPLocalCover.one_g]
    | inr q => exact hd (Sum.inr q)
  let ei : KPGlobalTorusFunctionData.E F ζ hζ :=
    ⟨scalarQuotient F ζ hζ (amalgamation F ζ hζ xi), raw_image_torus F ζ hζ xi hdi⟩
  let ef : KPGlobalTorusFunctionData.E F ζ hζ :=
    ⟨scalarQuotient F ζ hζ (amalgamation F ζ hζ xf), raw_image_torus F ζ hζ xf hdf⟩
  have hsplit : e = ei * ef := by
    apply Subtype.ext
    change e.val = scalarQuotient F ζ hζ (amalgamation F ζ hζ xi) *
      scalarQuotient F ζ hζ (amalgamation F ζ hζ xf)
    rw [← map_mul, ← map_mul, ← he]
    congr 2
    apply RestrictedProduct.ext
    intro v
    change raw v = xi v * xf v
    cases v <;> simp [xi, xf]
  let b : B F ζ hζ P.localData := ⟨ei, arch_mem_product F ζ hζ P xi ei rfl (fun _ => rfl)⟩
  let x : rawB F ζ hζ P.localData := ⟨xi, by
    change scalarQuotient F ζ hζ (amalgamation F ζ hζ xi) ∈ (B F ζ hζ P.localData).map _
    exact ⟨ei, b.property, rfl⟩⟩
  have hχ := productUnit_arch_only F ζ hζ P b x (fun _ => rfl) rfl
  let u := KPGlobalTorusFiniteStages.finiteTensorRealization F ζ hζ P C S hS (PiTensorProduct.tprod ℂ f)
  have hu := u.val.property b ef
  change u.val.val (b.val * ef) =
    (KPGlobalTorusFiniteStages.productUnitCharacter F ζ hζ P.localData P.adjustment b : ℂ) * u.val.val ef at hu
  rw [hsplit]
  change u.val.val (b.val * ef) = _
  rw [hu, hχ]
  rw [KPGlobalTorusFiniteStages.finiteTensorRealization_formula F ζ hζ P C S hS f xf t ef
    (fun _ => rfl) ht rfl]
  rfl
end DedekindZetaZeroFree.EisensteinReferenceSections.FullTorusFormula

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.RestrictedTensorRealization
section









noncomputable section
open scoped NumberField Classical BigOperators
open NumberField IsDedekindDomain
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace DedekindZetaZeroFree.EisensteinReferenceSections.SourceTensor
open KPGlobalTorusFiniteStages KPAdelicCoverRestrictedProduct
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (P : CompatibleModelData F ζ hζ) (C : LocalFiberData F ζ hζ P)

abbrev Core := RestrictedTensorSimple.Core (LocalFiber F ζ hζ P C)
  (localReference F ζ hζ P C) C.exceptional

def realization : Core F ζ hζ P C →ₗ[ℂ]
    KPGlobalTorusPeriodizationInverse.ProductUnitary F ζ hζ P :=
  Module.DirectLimit.lift ℂ (RestrictedTensorSimple.Level C.exceptional)
    (fun s => TensorStage F ζ hζ P C s.val)
    (RestrictedTensorSimple.transition (LocalFiber F ζ hζ P C)
      (localReference F ζ hζ P C) C.exceptional)
    (fun s => finiteTensorRealization F ζ hζ P C s.val s.property)
    (by
      intro s t hst x
      exact congrArg (fun l => l x)
        (tensor_insertion_compatible F ζ hζ P C s.val t.val s.property hst))

@[simp] theorem realization_stage (s : RestrictedTensorSimple.Level C.exceptional)
    (x : TensorStage F ζ hζ P C s.val) :
    realization F ζ hζ P C
      (RestrictedTensorSimple.stageInclusion (LocalFiber F ζ hζ P C)
        (localReference F ζ hζ P C) C.exceptional s x) =
      finiteTensorRealization F ζ hζ P C s.val s.property x := by
  unfold realization RestrictedTensorSimple.stageInclusion
  rw [Module.DirectLimit.lift_of]

theorem evaluated_tail (raw : RestrictedCover F ζ hζ) :
    ∀ᶠ q in Filter.cofinite,
      (LocalSeed.finite F ζ hζ P C q).val
        (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (raw (Sum.inr q))) =
          localReference F ζ hζ P C q := by
  have hraw : ∀ᶠ q in Filter.cofinite,
      raw (Sum.inr q) ∈ finiteCompact F ζ hζ q := by
    exact Sum.inr_injective.tendsto_cofinite.eventually raw.property
  filter_upwards [hraw, C.exceptional.finite_toSet.eventually_cofinite_notMem,
    (bad_finite F).eventually_cofinite_notMem] with q hr hq hb
  obtain ⟨ht, hc⟩ := C.actual_compact q hq
  have hk : KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (raw (Sum.inr q)) ∈
      (C.canonical q).iwasawa.compact.toOpenSubgroup := by
    change _ ∈ (C.canonical q).iwasawa.compact.toOpenSubgroup.toSubgroup
    rw [hc]
    rw [finiteCompact, dif_neg hb] at hr
    obtain ⟨k, hk⟩ := hr
    exact ⟨k, by rw [← hk]; rfl⟩
  have hf := LocalSeed.finite_right_fixed F ζ hζ P C q hq ⟨_, hk⟩ 1
  rw [one_mul, LocalSeed.finite_one] at hf
  exact hf

def evaluatedStage (raw : RestrictedCover F ζ hζ) :
    RestrictedTensorSimple.Level C.exceptional :=
  ⟨C.exceptional ∪ (Filter.eventually_cofinite.mp (evaluated_tail F ζ hζ P C raw)).toFinset,
    Finset.subset_union_left⟩

def evaluatedTensor (raw : RestrictedCover F ζ hζ) : Core F ζ hζ P C :=
  RestrictedTensorSimple.stageInclusion (LocalFiber F ζ hζ P C)
    (localReference F ζ hζ P C) C.exceptional (evaluatedStage F ζ hζ P C raw)
    (PiTensorProduct.tprod ℂ (fun q => (LocalSeed.finite F ζ hζ P C q.val).val
      (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q.val) (raw (Sum.inr q.val)))))

theorem evaluatedTensor_one :
    realization F ζ hζ P C (evaluatedTensor F ζ hζ P C 1) =
      TorusReference.finiteReference F ζ hζ P C C.exceptional le_rfl := by
  rw [evaluatedTensor, realization_stage]
  change finiteTensorRealization F ζ hζ P C _ _
    (PiTensorProduct.tprod ℂ (fun q => (LocalSeed.finite F ζ hζ P C q.val).val
      (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q.val) 1))) = _
  simp only [map_one, LocalSeed.finite_one]
  have hi := LinearMap.congr_fun (tensor_insertion_compatible F ζ hζ P C C.exceptional
    (evaluatedStage F ζ hζ P C 1).val le_rfl (evaluatedStage F ζ hζ P C 1).property)
    (PiTensorProduct.tprod ℂ (fun q : C.exceptional => localReference F ζ hζ P C q.val))
  simp only [LinearMap.comp_apply, RestrictedTensorSimple.insert_pure, dite_eq_ite, ite_self] at hi
  exact hi

theorem evaluatedStage_tail (raw : RestrictedCover F ζ hζ)
    (q : HeightOneSpectrum (𝓞 F)) (hq : q ∉ (evaluatedStage F ζ hζ P C raw).val) :
    (LocalSeed.finite F ζ hζ P C q).val
      (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (raw (Sum.inr q))) =
        localReference F ζ hζ P C q := by
  by_contra h
  apply hq
  apply Finset.mem_union_right
  exact (Filter.eventually_cofinite.mp (evaluated_tail F ζ hζ P C raw)).mem_toFinset.mpr h

theorem evaluatedTensor_stage (raw : RestrictedCover F ζ hζ)
    (s : RestrictedTensorSimple.Level C.exceptional)
    (hs : ∀ q, q ∉ s.val → (LocalSeed.finite F ζ hζ P C q).val
      (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (raw (Sum.inr q))) =
        localReference F ζ hζ P C q) :
    evaluatedTensor F ζ hζ P C raw =
      RestrictedTensorSimple.stageInclusion (LocalFiber F ζ hζ P C)
        (localReference F ζ hζ P C) C.exceptional s
        (PiTensorProduct.tprod ℂ (fun q => (LocalSeed.finite F ζ hζ P C q.val).val
          (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q.val) (raw (Sum.inr q.val))))) := by
  let t := evaluatedStage F ζ hζ P C raw
  let u : RestrictedTensorSimple.Level C.exceptional :=
    ⟨t.val ∪ s.val, t.property.trans Finset.subset_union_left⟩
  have htu : t ≤ u := Finset.subset_union_left
  have hsu : s ≤ u := Finset.subset_union_right
  have hins (v : RestrictedTensorSimple.Level C.exceptional) (hv : v ≤ u)
      (htail : ∀ q, q ∉ v.val → (LocalSeed.finite F ζ hζ P C q).val
        (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (raw (Sum.inr q))) =
          localReference F ζ hζ P C q) :
      RestrictedTensorSimple.stageInclusion (LocalFiber F ζ hζ P C)
        (localReference F ζ hζ P C) C.exceptional v
        (PiTensorProduct.tprod ℂ (fun q => (LocalSeed.finite F ζ hζ P C q.val).val
          (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q.val) (raw (Sum.inr q.val))))) =
      RestrictedTensorSimple.stageInclusion (LocalFiber F ζ hζ P C)
        (localReference F ζ hζ P C) C.exceptional u
        (PiTensorProduct.tprod ℂ (fun q => (LocalSeed.finite F ζ hζ P C q.val).val
          (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q.val) (raw (Sum.inr q.val))))) := by
    have hi : RestrictedTensorSimple.stageInclusion (LocalFiber F ζ hζ P C)
        (localReference F ζ hζ P C) C.exceptional u
        (RestrictedTensorSimple.transition (LocalFiber F ζ hζ P C)
          (localReference F ζ hζ P C) C.exceptional v u hv
          (PiTensorProduct.tprod ℂ (fun q => (LocalSeed.finite F ζ hζ P C q.val).val
            (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q.val) (raw (Sum.inr q.val)))))) =
        RestrictedTensorSimple.stageInclusion (LocalFiber F ζ hζ P C)
          (localReference F ζ hζ P C) C.exceptional v
          (PiTensorProduct.tprod ℂ (fun q => (LocalSeed.finite F ζ hζ P C q.val).val
            (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q.val) (raw (Sum.inr q.val))))) :=
      Module.DirectLimit.of_f
    rw [← hi]
    change RestrictedTensorSimple.stageInclusion _ _ _ u
      (RestrictedTensorSimple.insert _ _ v.val u.val hv _) = _
    rw [RestrictedTensorSimple.insert_pure]
    congr 2
    funext q
    split_ifs with h
    · rfl
    · exact (htail q.val h).symm
  exact (hins t htu (evaluatedStage_tail F ζ hζ P C raw)).trans (hins s hsu hs).symm

theorem evaluatedTensor_congr (g h : RestrictedCover F ζ hζ)
    (he : ∀ q, (LocalSeed.finite F ζ hζ P C q).val
      (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (g (Sum.inr q))) =
      (LocalSeed.finite F ζ hζ P C q).val
        (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (h (Sum.inr q)))) :
    evaluatedTensor F ζ hζ P C g = evaluatedTensor F ζ hζ P C h := by
  have ht : ∀ q, q ∉ (evaluatedStage F ζ hζ P C g).val →
      (LocalSeed.finite F ζ hζ P C q).val
        (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (h (Sum.inr q))) =
          localReference F ζ hζ P C q := by
    intro q hq
    rw [← he]
    exact evaluatedStage_tail F ζ hζ P C g q hq
  rw [evaluatedTensor_stage F ζ hζ P C h (evaluatedStage F ζ hζ P C g) ht]
  unfold evaluatedTensor
  congr 2
  funext q
  exact he q.val

theorem evaluatedTensor_upper (raw : RestrictedCover F ζ hζ)
    (y : KPAdelicCoverRestrictedProduct.Adeles F) :
    evaluatedTensor F ζ hζ P C (KPGlobalTorusFunctionData.rootTuple F ζ hζ y * raw) =
      evaluatedTensor F ζ hζ P C raw := by
  apply evaluatedTensor_congr
  intro q
  exact LocalCovariance.finite_upper F ζ hζ P C q _ _

theorem evaluatedTensor_scalar (raw : RestrictedCover F ζ hζ)
    (z : KPAdelicCoverRestrictedProduct.Ideles F) :
    evaluatedTensor F ζ hζ P C (scalarTuple F ζ hζ z * raw) =
      evaluatedTensor F ζ hζ P C raw := by
  apply evaluatedTensor_congr
  intro q
  exact LocalCovariance.finite_scalar F ζ hζ P C q _ _

theorem evaluatedTensor_right_level (raw u : RestrictedCover F ζ hζ)
    (hu : u ∈ ActualFiniteFactor.productTuples F ζ hζ
      (FiniteLevels.productLevel F ζ hζ P C)) :
    evaluatedTensor F ζ hζ P C (raw * u) = evaluatedTensor F ζ hζ P C raw := by
  apply evaluatedTensor_congr
  intro q
  change (LocalSeed.finite F ζ hζ P C q).val
    (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (raw (Sum.inr q) * u (Sum.inr q))) = _
  rw [map_mul]
  exact FiniteLevels.raw_local_fixed F ζ hζ P C u hu q _

end DedekindZetaZeroFree.EisensteinReferenceSections.SourceTensor

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Torus.ReferencePeriodization
section







noncomputable section
open scoped Classical NumberField NNReal BigOperators
open NumberField IsDedekindDomain
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace DedekindZetaZeroFree.EisensteinReferenceSections.ReferencePeriodization
open KPGlobalProductPolarizationCharacter KPAdelicCoverRestrictedProduct
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (P : KPGlobalTorusFiniteStages.CompatibleModelData F ζ hζ)
variable (C : KPGlobalTorusFiniteStages.LocalFiberData F ζ hζ P)
open _root_.DedekindZetaZeroFree.KPGlobalProductPolarizationCharacter renaming localRatioValue_eq → localRatioValue_eq
open _root_.DedekindZetaZeroFree.ProductPolarization.FiniteAdjustmentSupport renaming baseEval → baseEval
open _root_.DedekindZetaZeroFree.ProductPolarization.FiniteAdjustmentSupport renaming eval_diagonal → eval_diagonal
open _root_.DedekindZetaZeroFree.ProductPolarization.FiniteAdjustmentSupport renaming diagonal_formula → diagonal_formula

theorem local_class_of_raw (raw : RestrictedCover F ζ hζ)
    (e : KPGlobalTorusFunctionData.E F ζ hζ)
    (he : scalarQuotient F ζ hζ (amalgamation F ζ hζ raw) = e.val)
    (v : KPHilbert.Place F) (b : localTorus F ζ hζ v)
    (hb : b.val = KPPGLLocalCover.coverQuotient F ζ hζ v (raw v)) :
    localProjection F ζ hζ v b = KPGlobalCubicIdelePairing.classComparison F
      (pD F ζ hζ e) v := by
  have hproj : pglProjection F ζ hζ e.val =
      KPGlobalCubicIdelePairing.diagonalPGL F (KPGlobalTorusFunctionData.p F ζ hζ e) :=
    (diagonal_formula F ⟨_, e.property⟩).symm
  have hlocal : KPPGLLocalCover.projection F ζ hζ v b.val =
      KPPGLLocalCover.baseQuotient F v (ProductPolarization.diagonalHom F v
        (KPGlobalCubicIdelePairing.ideleEval F v (KPGlobalTorusFunctionData.p F ζ hζ e))) := by
    have h := congrArg (baseEval F v) hproj
    rw [eval_diagonal] at h
    rw [← he] at h
    change KPPGLLocalCover.baseQuotient F v
      (matrixEval F v (restrictedProjection F ζ hζ raw)) = _ at h
    rw [restrictedProjection_eval] at h
    rw [hb]
    exact h
  have hr := (localRatioValue_eq F ζ hζ v hlocal.symm).symm
  change KPGlobalCubicIdelePairing.localClass F v (localRatioValue F ζ hζ v b) = _
  rw [hr]
  rfl

theorem reference_local_mem (q : HeightOneSpectrum (𝓞 F))
    (t : KPLocalExceptionalConstruction.actualTorus F ζ hζ q)
    (ht : KPGlobalTorusFiniteStages.localUntwistedEvaluation F ζ hζ P C q
      (KPGlobalTorusFiniteStages.localReference F ζ hζ P C q) t ≠ 0) :
    t.val ∈ (localPreimage F ζ hζ (Sum.inr q)
      (P.localData.localData (Sum.inr q)).L).map
        (localTorus F ζ hζ (Sum.inr q)).subtype := by
  have hm : (C.canonical q).heisenberg.π t ∈ (C.polarization q).L := by
    by_contra hm
    apply ht
    simp [KPGlobalTorusFiniteStages.localUntwistedEvaluation,
      KPGlobalTorusFiniteStages.localReference, hm]
  rw [← C.subgroup_matches q]
  exact Subgroup.mem_map.mpr ⟨t, hm, rfl⟩

theorem finiteReference_support (T : Finset (HeightOneSpectrum (𝓞 F)))
    (hT : C.exceptional ⊆ T) (e : KPGlobalTorusFunctionData.E F ζ hζ)
    (hne : (TorusReference.finiteReference F ζ hζ P C T hT).val.val e ≠ 0) :
    e ∈ B F ζ hζ P.localData := by
  have hsur : Function.Surjective (fun raw : RestrictedCover F ζ hζ =>
      scalarQuotient F ζ hζ (amalgamation F ζ hζ raw)) :=
    (QuotientGroup.mk'_surjective _).comp (QuotientGroup.mk'_surjective _)
  obtain ⟨raw, he⟩ := hsur e.val
  have hd := FullTorusFormula.raw_diagonal F ζ hζ e raw he
  let t (q : HeightOneSpectrum (𝓞 F)) : KPLocalExceptionalConstruction.actualTorus F ζ hζ q :=
    ⟨KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (raw (Sum.inr q)), by
      exact ⟨(raw (Sum.inr q)).g, rfl, (hd (Sum.inr q)).1, (hd (Sum.inr q)).2⟩⟩
  have hf := FullTorusFormula.finiteTensorRealization_full_raw_formula F ζ hζ P C T hT
    (fun q => KPGlobalTorusFiniteStages.localReference F ζ hζ P C q.val) raw t e
    (fun _ => rfl) he
  change (TorusReference.finiteReference F ζ hζ P C T hT).val.val e = _ at hf
  simp only [dite_eq_ite, ite_self] at hf
  have hprod : (∏ᶠ q, KPGlobalTorusFiniteStages.localUntwistedEvaluation F ζ hζ P C q
      (KPGlobalTorusFiniteStages.localReference F ζ hζ P C q) (t q)) ≠ 0 := by
    intro hh
    exact hne (by rw [hf, hh, mul_zero])
  have hs := KPGlobalTorusFiniteStages.local_evaluation_finiteSupport F ζ hζ P C T hT
    (fun q => KPGlobalTorusFiniteStages.localReference F ζ hζ P C q.val) raw t (fun _ => rfl)
  simp only [dite_eq_ite, ite_self] at hs
  change ∀ v, KPGlobalCubicIdelePairing.classComparison F (pD F ζ hζ e) v ∈
    (P.localData.localData v).L
  intro v
  cases v with
  | inl w => rw [P.localData.complex_full]; trivial
  | inr q =>
    have hn : KPGlobalTorusFiniteStages.localUntwistedEvaluation F ζ hζ P C q
        (KPGlobalTorusFiniteStages.localReference F ζ hζ P C q) (t q) ≠ 0 :=
      fun hz => hprod (finprod_eq_zero _ q hz hs)
    obtain ⟨b, hb, heq⟩ := reference_local_mem F ζ hζ P C q (t q) hn
    rw [← local_class_of_raw F ζ hζ raw e he (Sum.inr q) b heq]
    exact hb

open KPGlobalTorusPeriodizationInverse

theorem reference_periodization_one (T : Finset (HeightOneSpectrum (𝓞 F)))
    (hT : C.exceptional ⊆ T) :
    (unitaryPeriodization F ζ hζ P
      (TorusReference.finiteReference F ζ hζ P C T hT)).val.val 1 = 1 := by
  let s := (rational_representatives_exist F ζ hζ P).choose
  let f := TorusReference.finiteReference F ζ hζ P C T hT
  rw [unitaryPeriodization_formula F ζ hζ P s f 1]
  simp only [mul_one]
  have memB (a : PeriodizationIndex F ζ hζ P) (ha : a = 1) :
      (s.lift a).val ∈ B F ζ hζ P.localData := by
    subst a
    have hh := s.projects 1
    have hj := (QuotientGroup.eq_one_iff _).mp hh
    exact hj.2
  have hzero : ∀ a : PeriodizationIndex F ζ hζ P, a ≠ 1 →
      (((KPGlobalTorusFiniteStages.rationalUnitCharacter F ζ hζ (s.lift a))⁻¹ : ℂˣ) : ℂ) *
        f.val.val (s.lift a).val = 0 := by
    intro a ha
    suffices hf : f.val.val (s.lift a).val = 0 by rw [hf, mul_zero]
    by_contra hf
    have hb := finiteReference_support F ζ hζ P C T hT (s.lift a).val hf
    apply ha
    rw [← s.projects a]
    apply (QuotientGroup.eq_one_iff _).mpr
    exact ⟨(rationalClass F ζ hζ (s.lift a)).property, hb⟩
  rw [tsum_eq_single (1 : PeriodizationIndex F ζ hζ P) (fun a ha => hzero a ha)]
  let b : B F ζ hζ P.localData := ⟨(s.lift 1).val, memB 1 rfl⟩
  have hc : KPGlobalTorusFiniteStages.productUnitCharacter F ζ hζ P.localData P.adjustment b =
      KPGlobalTorusFiniteStages.rationalUnitCharacter F ζ hζ (s.lift 1) := by
    change lambdaB F ζ hζ P.localData P.adjustment b /
        KPGlobalCenterRationalCharacter.positiveComplex
          (KPGlobalCenterRationalCharacter.nu F ζ hζ b.val) =
      KPGlobalCenterRationalCharacter.lambdaR F ζ hζ (s.lift 1) /
        KPGlobalCenterRationalCharacter.positiveComplex
          (KPGlobalCenterRationalCharacter.nu F ζ hζ (s.lift 1).val)
    rw [P.agrees b (s.lift 1) rfl]
  have hv := f.val.property b 1
  change f.val.val (b.val * 1) =
    (KPGlobalTorusFiniteStages.productUnitCharacter F ζ hζ P.localData P.adjustment b : ℂ) *
      f.val.val 1 at hv
  rw [mul_one, TorusReference.finiteReference_one F ζ hζ P C T hT, mul_one, hc] at hv
  rw [show f.val.val (s.lift 1).val = _ from hv]
  simp

end DedekindZetaZeroFree.EisensteinReferenceSections.ReferencePeriodization

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.AdelicSectionDescent
section







noncomputable section
open scoped Classical NumberField BigOperators
open NumberField IsDedekindDomain
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.EisensteinReferenceSections.RawSource
open KPAdelicCoverRestrictedProduct KPGlobalTorusFiniteStages
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (P : CompatibleModelData F ζ hζ) (C : LocalFiberData F ζ hζ P)

def archProduct (g : RestrictedCover F ζ hζ) : ℂ :=
  ∏ w, LocalCovariance.arch F ζ hζ w (g (Sum.inl w))

def value (g : RestrictedCover F ζ hζ) :
    KPGlobalTorusPeriodizationInverse.ProductUnitary F ζ hζ P :=
  archProduct F ζ hζ g • SourceTensor.realization F ζ hζ P C
    (SourceTensor.evaluatedTensor F ζ hζ P C g)

@[simp] theorem archProduct_one : archProduct F ζ hζ 1 = 1 := by
  unfold archProduct
  simp only [RestrictedProduct.one_apply, LocalCovariance.arch_one, Finset.prod_const_one]

@[simp] theorem value_one : value F ζ hζ P C 1 =
    TorusReference.finiteReference F ζ hζ P C C.exceptional le_rfl := by
  rw [value, archProduct_one, one_smul, SourceTensor.evaluatedTensor_one]

theorem value_upper (g : RestrictedCover F ζ hζ) (y : Adeles F) :
    value F ζ hζ P C (KPGlobalTorusFunctionData.rootTuple F ζ hζ y * g) =
      value F ζ hζ P C g := by
  rw [value, value, SourceTensor.evaluatedTensor_upper]
  congr 1
  apply Finset.prod_congr rfl
  intro w _
  exact LocalCovariance.arch_upper F ζ hζ w _ _

theorem value_scalar (g : RestrictedCover F ζ hζ) (z : Ideles F) :
    value F ζ hζ P C (scalarTuple F ζ hζ z * g) = value F ζ hζ P C g := by
  rw [value, value, SourceTensor.evaluatedTensor_scalar]
  congr 1
  apply Finset.prod_congr rfl
  intro w _
  exact LocalCovariance.arch_scalar F ζ hζ w _ _

theorem periodized_value_one :
    (KPGlobalTorusPeriodizationInverse.unitaryPeriodization F ζ hζ P
      (value F ζ hζ P C 1)).val.val 1 = 1 := by
  rw [value_one]
  exact ReferencePeriodization.reference_periodization_one F ζ hζ P C _ _

theorem value_right_level (g u : RestrictedCover F ζ hζ)
    (hu : u ∈ ActualFiniteFactor.productTuples F ζ hζ
      (FiniteLevels.productLevel F ζ hζ P C)) :
    value F ζ hζ P C (g * u) = value F ζ hζ P C g := by
  rw [value, value, SourceTensor.evaluatedTensor_right_level F ζ hζ P C g u hu]
  congr 1
  apply Finset.prod_congr rfl
  intro w _
  change LocalCovariance.arch F ζ hζ w (g (Sum.inl w) * u (Sum.inl w)) = _
  rw [hu.1 w, mul_one]

theorem evaluated_central (g : RestrictedCover F ζ hζ) (e : CentralTuples F) :
    SourceTensor.realization F ζ hζ P C
      (SourceTensor.evaluatedTensor F ζ hζ P C (centralTupleMap F ζ hζ e * g)) =
    (∏ᶠ q, (KPSourceConvention.ordinaryGenuineCharacter F ζ hζ (e (Sum.inr q)) : ℂ)) •
      SourceTensor.realization F ζ hζ P C (SourceTensor.evaluatedTensor F ζ hζ P C g) := by
  let t := SourceTensor.evaluatedStage F ζ hζ P C g
  have hefin : {q : HeightOneSpectrum (𝓞 F) | e (Sum.inr q) ≠ 1}.Finite :=
    (centralTuples_finiteSupport F e).preimage Sum.inr_injective.injOn
  let u : RestrictedTensorSimple.Level C.exceptional :=
    ⟨t.val ∪ hefin.toFinset, t.property.trans Finset.subset_union_left⟩
  have htail q (hq : q ∉ u.val) :
      (LocalSeed.finite F ζ hζ P C q).val
        (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (g (Sum.inr q))) =
        localReference F ζ hζ P C q := by
    exact SourceTensor.evaluatedStage_tail F ζ hζ P C g q
      (fun h => hq (Finset.mem_union_left _ h))
  have hetail q (hq : q ∉ u.val) : e (Sum.inr q) = 1 := by
    by_contra h
    exact hq (Finset.mem_union_right _ (hefin.mem_toFinset.mpr h))
  have htail' q (hq : q ∉ u.val) :
      (LocalSeed.finite F ζ hζ P C q).val
        (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)
          ((centralTupleMap F ζ hζ e * g) (Sum.inr q))) =
        localReference F ζ hζ P C q := by
    change (LocalSeed.finite F ζ hζ P C q).val
      (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)
        (KPLocalCover.centralInjection F ζ hζ (Sum.inr q) (e (Sum.inr q)) * g (Sum.inr q))) = _
    rw [LocalCovariance.finite_central, hetail q hq, map_one, Units.val_one, one_smul]
    exact htail q hq
  rw [SourceTensor.evaluatedTensor_stage F ζ hζ P C _ u htail',
    SourceTensor.evaluatedTensor_stage F ζ hζ P C g u htail,
    SourceTensor.realization_stage, SourceTensor.realization_stage]
  have hv : (fun q : u.val => (LocalSeed.finite F ζ hζ P C q.val).val
      (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q.val)
        ((centralTupleMap F ζ hζ e * g) (Sum.inr q.val)))) =
      fun q : u.val => (KPSourceConvention.ordinaryGenuineCharacter F ζ hζ (e (Sum.inr q.val)) : ℂ) •
        (LocalSeed.finite F ζ hζ P C q.val).val
          (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q.val) (g (Sum.inr q.val))) := by
    funext q
    exact LocalCovariance.finite_central F ζ hζ P C q.val _ _
  rw [hv, MultilinearMap.map_smul_univ, map_smul]
  simp only [RingHom.id_apply]
  congr 1
  have hp := Finset.prod_coe_sort u.val
    (fun q => (KPSourceConvention.ordinaryGenuineCharacter F ζ hζ (e (Sum.inr q)) : ℂ))
  refine hp.trans ?_
  symm
  apply finprod_eq_prod_of_mulSupport_subset
  intro q hq
  by_contra h
  exact hq (by dsimp only; rw [hetail q h, map_one, Units.val_one])

theorem finprod_places {f : KPHilbert.Place F → ℂ} (hf : Function.HasFiniteMulSupport f) :
    ∏ᶠ v, f v = (∏ w, f (Sum.inl w)) * ∏ᶠ q, f (Sum.inr q) := by
  have hq : Function.HasFiniteMulSupport (fun q => f (Sum.inr q)) :=
    hf.comp_of_injective Sum.inr_injective
  let S : Finset (KPHilbert.Place F) := Finset.univ.disjSum hq.toFinset
  rw [finprod_eq_prod_of_mulSupport_subset f (s := S)]
  · rw [Finset.prod_disjSum, finprod_eq_prod_of_mulSupport_toFinset_subset _ hq (by exact le_rfl)]
  · intro v hv
    cases v with
    | inl w => simp [S]
    | inr q => simpa [S] using hq.mem_toFinset.mpr hv

theorem value_central (g : RestrictedCover F ζ hζ) (e : CentralTuples F) :
    value F ζ hζ P C (centralTupleMap F ζ hζ e * g) =
      (KPSourceConvention.ordinaryGenuineCharacter F ζ hζ (centralProduct F e) : ℂ) •
        value F ζ hζ P C g := by
  rw [value, value, evaluated_central, smul_smul, smul_smul]
  have ha : archProduct F ζ hζ (centralTupleMap F ζ hζ e * g) =
      (∏ w, (KPSourceConvention.ordinaryGenuineCharacter F ζ hζ (e (Sum.inl w)) : ℂ)) *
        archProduct F ζ hζ g := by
    unfold archProduct
    simp_rw [show ∀ w, ((centralTupleMap F ζ hζ e * g) (Sum.inl w)) =
      KPLocalCover.centralInjection F ζ hζ (Sum.inl w) (e (Sum.inl w)) * g (Sum.inl w) from fun _ => rfl,
      LocalCovariance.arch_central]
    exact Finset.prod_mul_distrib
  rw [ha]
  have hefin : Function.HasFiniteMulSupport
      (fun v => (KPSourceConvention.ordinaryGenuineCharacter F ζ hζ (e v) : ℂ)) :=
    (centralTuples_finiteSupport F e).comp (g := fun x =>
      (KPSourceConvention.ordinaryGenuineCharacter F ζ hζ x : ℂ)) (by simp)
  have hc : (KPSourceConvention.ordinaryGenuineCharacter F ζ hζ (centralProduct F e) : ℂ) =
      (∏ w, (KPSourceConvention.ordinaryGenuineCharacter F ζ hζ (e (Sum.inl w)) : ℂ)) *
        ∏ᶠ q, (KPSourceConvention.ordinaryGenuineCharacter F ζ hζ (e (Sum.inr q)) : ℂ) := by
    change ((KPSourceConvention.ordinaryGenuineCharacter F ζ hζ) (∏ᶠ v, e v) : ℂ) = _
    rw [MonoidHom.map_finprod _ (centralTuples_finiteSupport F e)]
    have hs : Function.HasFiniteMulSupport (fun v =>
        KPSourceConvention.ordinaryGenuineCharacter F ζ hζ (e v)) :=
      (centralTuples_finiteSupport F e).comp
        (g := KPSourceConvention.ordinaryGenuineCharacter F ζ hζ) (map_one _)
    exact (MonoidHom.map_finprod (Units.coeHom ℂ) hs).trans (finprod_places F hefin)
  rw [hc]
  congr 1
  ring

theorem value_amalgamation (g : RestrictedCover F ζ hζ) (m : KPAdelicCoverRestrictedProduct.M F ζ hζ) :
    value F ζ hζ P C (m.val * g) = value F ζ hζ P C g := by
  obtain ⟨e, he, hm⟩ := Subgroup.mem_map.mp m.property
  change centralProduct F e = 1 at he
  rw [← hm, value_central, he, map_one, Units.val_one, one_smul]

 theorem value_amalgamation_eq (g h : RestrictedCover F ζ hζ)
    (he : amalgamation F ζ hζ g = amalgamation F ζ hζ h) :
    value F ζ hζ P C g = value F ζ hζ P C h := by
  have hm : g⁻¹ * h ∈ KPAdelicCoverRestrictedProduct.M F ζ hζ := QuotientGroup.eq.mp he
  have hc := M_central F ζ hζ hm
  have hh : (⟨g⁻¹ * h, hm⟩ : KPAdelicCoverRestrictedProduct.M F ζ hζ).val * g = h := by
    change (g⁻¹ * h) * g = h
    rw [← Subgroup.mem_center_iff.mp hc g, ← mul_assoc, mul_inv_cancel, one_mul]
  have hi := value_amalgamation F ζ hζ P C g ⟨_, hm⟩
  rw [hh] at hi
  exact hi.symm

def amalgamatedValue : CubicGL2Adelic F ζ hζ → KPGlobalTorusPeriodizationInverse.ProductUnitary F ζ hζ P :=
  Quotient.lift (value F ζ hζ P C)
    (fun g h he => value_amalgamation_eq F ζ hζ P C g h (Quotient.sound he))

@[simp] theorem amalgamatedValue_raw (g : RestrictedCover F ζ hζ) :
    amalgamatedValue F ζ hζ P C (amalgamation F ζ hζ g) = value F ζ hζ P C g := rfl

theorem amalgamatedValue_scalar (z : Ideles F) (g : CubicGL2Adelic F ζ hζ) :
    amalgamatedValue F ζ hζ P C (scalarHom F ζ hζ z * g) =
      amalgamatedValue F ζ hζ P C g := by
  induction g using QuotientGroup.induction_on with
  | H g =>
    change amalgamatedValue F ζ hζ P C
      (amalgamation F ζ hζ (scalarTuple F ζ hζ z) * amalgamation F ζ hζ g) = _
    rw [← map_mul, amalgamatedValue_raw]
    change value F ζ hζ P C (scalarTuple F ζ hζ z * g) = value F ζ hζ P C g
    exact value_scalar F ζ hζ P C g z

 theorem amalgamatedValue_quotient_eq (g h : CubicGL2Adelic F ζ hζ)
    (he : scalarQuotient F ζ hζ g = scalarQuotient F ζ hζ h) :
    amalgamatedValue F ζ hζ P C g = amalgamatedValue F ζ hζ P C h := by
  obtain ⟨z, hz⟩ := QuotientGroup.eq.mp he
  have hc := scalarHom_central F ζ hζ (MonoidHom.mem_range.mpr ⟨z, rfl⟩)
  have hh : scalarHom F ζ hζ z * g = h := by
    rw [← Subgroup.mem_center_iff.mp hc g, hz, ← mul_assoc, mul_inv_cancel, one_mul]
  have hi := amalgamatedValue_scalar F ζ hζ P C z g
  rw [hh] at hi
  exact hi.symm

def quotientValue : KPGlobalTorusFunctionData.G F ζ hζ →
    KPGlobalTorusPeriodizationInverse.ProductUnitary F ζ hζ P :=
  Quotient.lift (amalgamatedValue F ζ hζ P C)
    (fun g h he => amalgamatedValue_quotient_eq F ζ hζ P C g h (Quotient.sound he))

@[simp] theorem quotientValue_raw (g : RestrictedCover F ζ hζ) :
    quotientValue F ζ hζ P C (scalarQuotient F ζ hζ (amalgamation F ζ hζ g)) =
      value F ζ hζ P C g := rfl

theorem quotientValue_one :
    (KPGlobalTorusPeriodizationInverse.unitaryPeriodization F ζ hζ P
      (quotientValue F ζ hζ P C 1)).val.val 1 = 1 := by
  change (KPGlobalTorusPeriodizationInverse.unitaryPeriodization F ζ hζ P
    (quotientValue F ζ hζ P C (scalarQuotient F ζ hζ (amalgamation F ζ hζ 1)))).val.val 1 = 1
  rw [quotientValue_raw]
  exact periodized_value_one F ζ hζ P C

theorem value_right_spherical (q : HeightOneSpectrum (𝓞 F)) (hq : q ∉ C.exceptional)
    (k : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr q))
    (hk : k ∈ compact F ζ hζ (Sum.inr q)) (hb : ¬ Bad F q)
    (g : RestrictedCover F ζ hζ) :
    value F ζ hζ P C (g * localToRestricted F ζ hζ (Sum.inr q) k) = value F ζ hζ P C g := by
  apply value_right_level
  constructor
  · intro w
    simp [localToRestricted]
  · apply Subgroup.mem_iInf.mpr
    intro r
    change KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr r)
      ((localToRestricted F ζ hζ (Sum.inr q) k) (Sum.inr r)) ∈
        (FiniteLevels.localLevel F ζ hζ P C r).toOpenSubgroup
    by_cases hr : r = q
    · subst r
      simp only [localToRestricted, RestrictedProduct.mulSingleMonoidHom_apply,
        RestrictedProduct.coe_mulSingle_apply, Pi.mulSingle_eq_same]
      rw [FiniteLevels.localLevel, dif_neg hq]
      obtain ⟨ht, hc⟩ := C.actual_compact q hq
      change _ ∈ (C.canonical q).iwasawa.compact.toOpenSubgroup.toSubgroup
      rw [hc]
      change k ∈ finiteCompact F ζ hζ q at hk
      rw [finiteCompact, dif_neg hb] at hk
      obtain ⟨a, ha⟩ := hk
      exact ⟨a, by rw [← ha]; rfl⟩
    · simp [localToRestricted, hr]

theorem quotientValue_right_product (g : KPGlobalTorusFunctionData.G F ζ hζ)
    (u : KPGlobalTorusFunctionData.G F ζ hζ)
    (hu : u ∈ ActualFiniteFactor.productSubgroup F ζ hζ
      (FiniteLevels.productLevel F ζ hζ P C)) :
    quotientValue F ζ hζ P C (g * u) = quotientValue F ζ hζ P C g := by
  obtain ⟨rawu, hrawu, rfl⟩ := hu
  induction g using QuotientGroup.induction_on with
  | H g =>
    induction g using QuotientGroup.induction_on with
    | H g =>
      change quotientValue F ζ hζ P C
        (scalarQuotient F ζ hζ (amalgamation F ζ hζ g) *
          scalarQuotient F ζ hζ (amalgamation F ζ hζ rawu)) = _
      rw [← map_mul, ← map_mul, quotientValue_raw]
      exact value_right_level F ζ hζ P C g rawu hrawu

def scalarValue (g : KPGlobalTorusFunctionData.G F ζ hζ) : ℂ :=
  (KPGlobalTorusPeriodizationInverse.unitaryPeriodization F ζ hζ P
    (quotientValue F ζ hζ P C g)).val.val 1

@[simp] theorem scalarValue_one : scalarValue F ζ hζ P C 1 = 1 :=
  quotientValue_one F ζ hζ P C

theorem scalarValue_right_product (g u : KPGlobalTorusFunctionData.G F ζ hζ)
    (hu : u ∈ ActualFiniteFactor.productSubgroup F ζ hζ
      (FiniteLevels.productLevel F ζ hζ P C)) :
    scalarValue F ζ hζ P C (g * u) = scalarValue F ζ hζ P C g := by
  rw [scalarValue, scalarValue, quotientValue_right_product F ζ hζ P C g u hu]

theorem quotientValue_upper (y : Adeles F) (g : KPGlobalTorusFunctionData.G F ζ hζ) :
    quotientValue F ζ hζ P C (KPGlobalTorusFunctionData.N F ζ hζ y * g) =
      quotientValue F ζ hζ P C g := by
  induction g using QuotientGroup.induction_on with
  | H g =>
    induction g using QuotientGroup.induction_on with
    | H g =>
      change quotientValue F ζ hζ P C
        (scalarQuotient F ζ hζ (amalgamation F ζ hζ (KPGlobalTorusFunctionData.rootTuple F ζ hζ y)) *
          scalarQuotient F ζ hζ (amalgamation F ζ hζ g)) = _
      rw [← map_mul, ← map_mul, quotientValue_raw]
      exact value_upper F ζ hζ P C g y

theorem quotientValue_right_spherical (q : HeightOneSpectrum (𝓞 F)) (hq : q ∉ C.exceptional)
    (k : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr q))
    (hk : k ∈ compact F ζ hζ (Sum.inr q)) (hb : ¬ Bad F q)
    (g : KPGlobalTorusFunctionData.G F ζ hζ) :
    quotientValue F ζ hζ P C (g * scalarQuotient F ζ hζ (localInjection F ζ hζ (Sum.inr q) k)) =
      quotientValue F ζ hζ P C g := by
  induction g using QuotientGroup.induction_on with
  | H g =>
    induction g using QuotientGroup.induction_on with
    | H g =>
      change quotientValue F ζ hζ P C
        (scalarQuotient F ζ hζ (amalgamation F ζ hζ g) *
          scalarQuotient F ζ hζ (amalgamation F ζ hζ (localToRestricted F ζ hζ (Sum.inr q) k))) = _
      rw [← map_mul, ← map_mul, quotientValue_raw]
      exact value_right_spherical F ζ hζ P C q hq k hk hb g

theorem scalarValue_right_spherical (q : HeightOneSpectrum (𝓞 F)) (hq : q ∉ C.exceptional)
    (k : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr q))
    (hk : k ∈ compact F ζ hζ (Sum.inr q)) (hb : ¬ Bad F q)
    (g : KPGlobalTorusFunctionData.G F ζ hζ) :
    scalarValue F ζ hζ P C (g * scalarQuotient F ζ hζ (localInjection F ζ hζ (Sum.inr q) k)) =
      scalarValue F ζ hζ P C g := by
  rw [scalarValue, scalarValue, quotientValue_right_spherical F ζ hζ P C q hq k hk hb g]

end DedekindZetaZeroFree.EisensteinReferenceSections.RawSource

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Torus.LocalNorms
section







noncomputable section
open scoped Classical NumberField NNReal BigOperators
open NumberField IsDedekindDomain
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace DedekindZetaZeroFree.EisensteinReferenceSections.TorusNorms
open KPAdelicCoverRestrictedProduct
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (P : KPGlobalTorusFiniteStages.CompatibleModelData F ζ hζ)
variable (C : KPGlobalTorusFiniteStages.LocalFiberData F ζ hζ P)

 def localNorm (t : ∀ q, KPLocalExceptionalConstruction.actualTorus F ζ hζ q)
    (a d : InfinitePlace F → ℂˣ) : KPHilbert.Place F → ℝ
  | Sum.inl w => KPCplxPrincipalSeriesCharts.complexAbs ((a w : ℂ) / (d w : ℂ))
  | Sum.inr q => KPGlobalCenterRationalCharacter.localAbs F (Sum.inr q)
      ((C.canonical q).borel.coordinate (t q))

 theorem finite_coordinate (q : HeightOneSpectrum (𝓞 F))
    (g : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr q))
    (t : KPLocalExceptionalConstruction.actualTorus F ζ hζ q)
    (ht : t.val = KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) g)
    (h10 : g.g 1 0 = 0) :
    ((C.canonical q).borel.coordinate t : q.adicCompletion F) = g.g 0 0 / g.g 1 1 := by
  let S := C.canonical q
  have hp : Matrix.ProjGenLinGroup.mk (KubotaRankTwo.d (q.adicCompletion F) (S.borel.coordinate t) 1) =
      Matrix.ProjGenLinGroup.mk g.g := by
    rw [← S.borel.torus_projection, S.torus_full, ht]
    exact (S.openCell (C.polarization q)).projection_eq g
  let b : KPRankOneInduction.upperBorel F q := ⟨Matrix.ProjGenLinGroup.mk g.g, g.g, rfl, h10⟩
  have h1 := KPRankOneInduction.borelRatio_eq F q b
    (KubotaRankTwo.d (q.adicCompletion F) (S.borel.coordinate t) 1) hp (by simp [KubotaRankTwo.d])
  have h2 := KPRankOneInduction.borelRatio_eq F q b g.g rfl h10
  simpa [KubotaRankTwo.coe_d] using h1.symm.trans h2

 theorem arch_matrix (w : InfinitePlace F)
    (g : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inl w))
    (h : IsUnit (g.g 0 0) ∧ IsUnit (g.g 1 1))
    (h10 : g.g 1 0 = 0) (h01 : g.g 0 1 = 0) :
    LocalCovariance.complexMatrix F ζ hζ w g = KPCplxPrincipalSeriesCharts.upperTriangular
      (Units.map (InfinitePlace.Completion.ringEquivComplexOfIsComplex
        (KPHilbert.infinite_isComplex F ζ hζ w)).toRingHom h.1.unit)
      (Units.map (InfinitePlace.Completion.ringEquivComplexOfIsComplex
        (KPHilbert.infinite_isComplex F ζ hζ w)).toRingHom h.2.unit) 0 := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [LocalCovariance.complexMatrix, KPCplxPrincipalSeriesCharts.upperTriangular,
      Matrix.GeneralLinearGroup.map_apply, Units.coe_map, IsUnit.unit_spec, h10, h01]

 theorem arch_norm (w : InfinitePlace F) (x y : w.Completionˣ) :
    KPCplxPrincipalSeriesCharts.complexAbs
      (((Units.map (InfinitePlace.Completion.ringEquivComplexOfIsComplex
        (KPHilbert.infinite_isComplex F ζ hζ w)).toRingHom x : ℂˣ) : ℂ) /
      ((Units.map (InfinitePlace.Completion.ringEquivComplexOfIsComplex
        (KPHilbert.infinite_isComplex F ζ hζ w)).toRingHom y : ℂˣ) : ℂ)) =
    (KPGlobalCenterRationalCharacterExtension.localAbs F (Sum.inl w) (x * y⁻¹) : ℝ) := by
  let E := InfinitePlace.Completion.ringEquivComplexOfIsComplex
    (KPHilbert.infinite_isComplex F ζ hζ w)
  have hn (z : w.Completion) : ‖E z‖ = ‖z‖ :=
    (InfinitePlace.Completion.isometryEquivComplexOfIsComplex
      (KPHilbert.infinite_isComplex F ζ hζ w)).isometry.norm_map_of_map_zero (map_zero E) z
  simp only [KPCplxPrincipalSeriesCharts.complexAbs, Units.coe_map, RingHom.coe_coe,
    ← map_div₀, KPGlobalCenterRationalCharacterExtension.localAbs, Units.val_mul,
    Units.val_inv_eq_inv_val, NNReal.coe_pow, coe_nnnorm]
  change ‖E (x : w.Completion) / E (y : w.Completion)‖ ^ 2 = _
  rw [← map_div₀, hn, div_eq_mul_inv]

 theorem given_raw_norm (u : RestrictedCover F ζ hζ)
    (t : ∀ q, KPLocalExceptionalConstruction.actualTorus F ζ hζ q)
    (a d : InfinitePlace F → ℂˣ) (b : InfinitePlace F → ℂ)
    (e : KPGlobalTorusFunctionData.E F ζ hζ)
    (ht : ∀ q, (t q).val = KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (u (Sum.inr q)))
    (hp : ∀ w, LocalCovariance.complexMatrix F ζ hζ w (u (Sum.inl w)) =
      KPCplxPrincipalSeriesCharts.upperTriangular (a w) (d w) (b w))
    (he : scalarQuotient F ζ hζ (amalgamation F ζ hζ u) = e.val) :
    Function.HasFiniteMulSupport (localNorm F ζ hζ P C t a d) ∧
      (((KPGlobalCenterRationalCharacter.nu F ζ hζ e : ℝ≥0) : ℝ)) =
        ∏ᶠ v, Real.rpow (localNorm F ζ hζ P C t a d v) (1/6 : ℝ) := by
  have hd := FullTorusFormula.raw_diagonal F ζ hζ e u he
  let h v := (KPGlobalCenterRationalCharacterModulus.raw_torus_local_ratio F ζ hζ u e he v).choose
  have hr v := (KPGlobalCenterRationalCharacterModulus.raw_torus_local_ratio F ζ hζ u e he v).choose_spec
  let abs v := KPGlobalCenterRationalCharacterModulus.localAbsUnit F v
    (KPGlobalCubicIdelePairing.ideleEval F v (KPGlobalTorusFunctionData.p F ζ hζ e))
  have hn v : localNorm F ζ hζ P C t a d v = ((abs v : ℝ≥0) : ℝ) := by
    cases v with
    | inl w =>
      change KPCplxPrincipalSeriesCharts.complexAbs ((a w : ℂ) / (d w : ℂ)) = _
      have hm := arch_matrix F ζ hζ w (u (Sum.inl w)) (h (Sum.inl w)) (hd _).1 (hd _).2
      have hm' := hm.symm.trans (hp w)
      have h00 := congrArg (fun M : KPCplxCharacterHaar.ComplexGL2 => M 0 0) hm'
      have h11 := congrArg (fun M : KPCplxCharacterHaar.ComplexGL2 => M 1 1) hm'
      simp only [KPCplxPrincipalSeriesCharts.upperTriangular, Matrix.GeneralLinearGroup.val_mkOfDetNeZero,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h11
      rw [← h00, ← h11, arch_norm F ζ hζ w (h (Sum.inl w)).1.unit (h (Sum.inl w)).2.unit, hr]
      rfl
    | inr q =>
      have hc : (C.canonical q).borel.coordinate (t q) =
          KPGlobalCubicIdelePairing.ideleEval F (Sum.inr q) (KPGlobalTorusFunctionData.p F ζ hζ e) := by
        apply Units.ext
        rw [finite_coordinate F ζ hζ P C q (u (Sum.inr q)) (t q) (ht q) (hd _).1]
        rw [← hr (Sum.inr q), Units.val_mul, Units.val_inv_eq_inv_val, IsUnit.unit_spec,
          IsUnit.unit_spec, div_eq_mul_inv]
      change (KPGlobalCenterRationalCharacter.localAbs F (Sum.inr q)
        ((C.canonical q).borel.coordinate (t q)) : ℝ) = _
      rw [hc]
      rfl
  obtain ⟨ha, hprod⟩ := KPGlobalCenterRationalCharacterModulus.idele_abs_finite_product F
    (InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt (by norm_num) hζ)
    (KPGlobalTorusFunctionData.p F ζ hζ e)
  have ha' : Function.HasFiniteMulSupport abs := ha
  have hreal : Function.HasFiniteMulSupport (fun v => ((abs v : ℝ≥0) : ℝ)) :=
    ha'.comp (map_one (NNReal.toRealHom.toMonoidHom.comp (Units.coeHom ℝ≥0)))
  constructor
  · convert hreal using 1
    funext v
    exact hn v
  · rw [KPGlobalCenterRationalCharacter.nu_formula]
    have hroot := MonoidHom.map_finprod KPGlobalCenterRationalCharacter.sixthPower ha'
    have hcoe := MonoidHom.map_finprod
      (NNReal.toRealHom.toMonoidHom.comp (Units.coeHom ℝ≥0))
      (ha'.comp (map_one KPGlobalCenterRationalCharacter.sixthPower))
    rw [hprod] at hroot
    have hrootcoe := congrArg (fun x : (ℝ≥0)ˣ => ((x : ℝ≥0) : ℝ)) hroot
    change _ = ((NNReal.toRealHom.toMonoidHom.comp (Units.coeHom ℝ≥0))
      (∏ᶠ v, (KPGlobalCenterRationalCharacter.sixthPower ∘ abs) v)) at hrootcoe
    rw [hcoe] at hrootcoe
    convert hrootcoe using 1
    · simp [KPGlobalCenterRationalCharacter.sixthPower, NNReal.coe_rpow]
    · apply finprod_congr
      intro v
      rw [hn]
      simp [KPGlobalCenterRationalCharacter.sixthPower, NNReal.coe_rpow]

 theorem raw_lifts (e : KPGlobalTorusFunctionData.E F ζ hζ) :
    ∃ (u : RestrictedCover F ζ hζ)
      (t : ∀ q, KPLocalExceptionalConstruction.actualTorus F ζ hζ q)
      (a d : InfinitePlace F → ℂˣ),
      (∀ q, (t q).val = KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (u (Sum.inr q))) ∧
      (∀ w, LocalCovariance.complexMatrix F ζ hζ w (u (Sum.inl w)) =
        KPCplxPrincipalSeriesCharts.upperTriangular (a w) (d w) 0) ∧
      scalarQuotient F ζ hζ (amalgamation F ζ hζ u) = e.val := by
  have hsur : Function.Surjective (fun u : RestrictedCover F ζ hζ =>
      scalarQuotient F ζ hζ (amalgamation F ζ hζ u)) :=
    (QuotientGroup.mk'_surjective _).comp (QuotientGroup.mk'_surjective _)
  obtain ⟨u, he⟩ := hsur e.val
  have hd := FullTorusFormula.raw_diagonal F ζ hζ e u he
  let h v := (KPGlobalCenterRationalCharacterModulus.raw_torus_local_ratio F ζ hζ u e he v).choose
  let t : ∀ q, KPLocalExceptionalConstruction.actualTorus F ζ hζ q := fun q =>
    ⟨KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (u (Sum.inr q)),
      (u (Sum.inr q)).g, rfl, (hd _).1, (hd _).2⟩
  let E w := (InfinitePlace.Completion.ringEquivComplexOfIsComplex
    (KPHilbert.infinite_isComplex F ζ hζ w)).toRingHom
  refine ⟨u, t, (fun w => Units.map (E w) (h (Sum.inl w)).1.unit),
    (fun w => Units.map (E w) (h (Sum.inl w)).2.unit), fun _ => rfl, ?_, he⟩
  intro w
  exact arch_matrix F ζ hζ w _ (h _) (hd _).1 (hd _).2

end DedekindZetaZeroFree.EisensteinReferenceSections.TorusNorms

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.TorusEvaluation
section







noncomputable section
open scoped Classical NumberField NNReal BigOperators
open NumberField IsDedekindDomain
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace DedekindZetaZeroFree.EisensteinReferenceSections.SourceTorusEvaluation
open KPAdelicCoverRestrictedProduct KPGlobalTorusFiniteStages
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (P : CompatibleModelData F ζ hζ) (C : LocalFiberData F ζ hζ P)

 def evaluation (g : RestrictedCover F ζ hζ) (q : HeightOneSpectrum (𝓞 F))
    (x : KPLocalExceptionalConstruction.actualTorus F ζ hζ q) : ℂ :=
  localUntwistedEvaluation F ζ hζ P C q ((LocalSeed.finite F ζ hζ P C q).val
    (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (g (Sum.inr q)))) x

 theorem formula (g raw : RestrictedCover F ζ hζ)
    (t : ∀ q, KPLocalExceptionalConstruction.actualTorus F ζ hζ q)
    (e : KPGlobalTorusFunctionData.E F ζ hζ)
    (ht : ∀ q, (t q).val = KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (raw (Sum.inr q)))
    (he : scalarQuotient F ζ hζ (amalgamation F ζ hζ raw) = e.val) :
    (RawSource.value F ζ hζ P C g).val.val e = RawSource.archProduct F ζ hζ g *
      (∏ w, (KPSourceConvention.ordinaryGenuineCharacter F ζ hζ (raw (Sum.inl w)).epsilon : ℂ)) *
      ∏ᶠ q, evaluation F ζ hζ P C g q (t q) := by
  let s := SourceTensor.evaluatedStage F ζ hζ P C g
  have hf := FullTorusFormula.finiteTensorRealization_full_raw_formula F ζ hζ P C s.val s.property
    (fun q => (LocalSeed.finite F ζ hζ P C q.val).val
      (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q.val) (g (Sum.inr q.val)))) raw t e ht he
  change RawSource.archProduct F ζ hζ g *
    (SourceTensor.realization F ζ hζ P C (SourceTensor.evaluatedTensor F ζ hζ P C g)).val.val e = _
  rw [SourceTensor.evaluatedTensor, SourceTensor.realization_stage, hf]
  rw [mul_assoc]
  congr 2
  apply finprod_congr
  intro q
  unfold evaluation
  congr 1
  split_ifs with hq
  · rfl
  · exact (SourceTensor.evaluatedStage_tail F ζ hζ P C g q hq).symm

 theorem evaluation_finiteSupport (g raw : RestrictedCover F ζ hζ)
    (t : ∀ q, KPLocalExceptionalConstruction.actualTorus F ζ hζ q)
    (ht : ∀ q, (t q).val = KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (raw (Sum.inr q))) :
    Function.HasFiniteMulSupport (fun q => evaluation F ζ hζ P C g q (t q)) := by
  let s := SourceTensor.evaluatedStage F ζ hζ P C g
  have hf := local_evaluation_finiteSupport F ζ hζ P C s.val s.property
    (fun q => (LocalSeed.finite F ζ hζ P C q.val).val
      (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q.val) (g (Sum.inr q.val)))) raw t ht
  convert hf using 1
  funext q
  unfold evaluation
  congr 1
  split_ifs with hq
  · rfl
  · exact SourceTensor.evaluatedStage_tail F ζ hζ P C g q hq

 theorem norm_mul (q : HeightOneSpectrum (𝓞 F))
    (x t : KPLocalExceptionalConstruction.actualTorus F ζ hζ q) :
    (Real.rpow (KPGlobalCenterRationalCharacter.localAbs F (Sum.inr q)
      ((C.canonical q).borel.coordinate (x*t))) (1/6 : ℝ) : ℂ) =
    (Real.rpow (KPGlobalCenterRationalCharacter.localAbs F (Sum.inr q)
      ((C.canonical q).borel.coordinate x)) (1/6 : ℝ) : ℂ) *
    (Real.rpow (KPGlobalCenterRationalCharacter.localAbs F (Sum.inr q)
      ((C.canonical q).borel.coordinate t)) (1/6 : ℝ) : ℂ) := by
  rw [map_mul]
  simp only [KPGlobalCenterRationalCharacter.localAbs, Units.val_mul, nnnorm_mul, NNReal.coe_mul]
  exact (congrArg (fun z : ℝ => (z : ℂ)) (Real.mul_rpow
    (NNReal.coe_nonneg ‖((C.canonical q).borel.coordinate x : q.adicCompletion F)‖₊)
    (NNReal.coe_nonneg ‖((C.canonical q).borel.coordinate t : q.adicCompletion F)‖₊))).trans
      (Complex.ofReal_mul _ _)

 theorem untwisted_tau (q : HeightOneSpectrum (𝓞 F))
    (v : LocalFiber F ζ hζ P C q) (x t : KPLocalExceptionalConstruction.actualTorus F ζ hζ q) :
    localUntwistedEvaluation F ζ hζ P C q (localTau F ζ hζ P C q t v) x =
    localUntwistedEvaluation F ζ hζ P C q v (x*t) *
      (Real.rpow (KPGlobalCenterRationalCharacter.localAbs F (Sum.inr q)
        ((C.canonical q).borel.coordinate t)) (1/6 : ℝ) : ℂ) := by
  unfold localUntwistedEvaluation
  change v.val (x*t) / _ = _
  rw [norm_mul F ζ hζ P C]
  have hx : (Real.rpow (KPGlobalCenterRationalCharacter.localAbs F (Sum.inr q)
    ((C.canonical q).borel.coordinate x)) (1/6 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.rpow_pos_of_pos (by exact_mod_cast KPGlobalCenterRationalCharacter.localAbs_pos F _ _) _).ne'
  have ht : (Real.rpow (KPGlobalCenterRationalCharacter.localAbs F (Sum.inr q)
    ((C.canonical q).borel.coordinate t)) (1/6 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.rpow_pos_of_pos (by exact_mod_cast KPGlobalCenterRationalCharacter.localAbs_pos F _ _) _).ne'
  field_simp

 theorem evaluation_left (u g : RestrictedCover F ζ hζ)
    (q : HeightOneSpectrum (𝓞 F)) (x t : KPLocalExceptionalConstruction.actualTorus F ζ hζ q)
    (ht : t.val = KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (u (Sum.inr q))) :
    evaluation F ζ hζ P C (u*g) q x =
      (Real.rpow (KPGlobalCenterRationalCharacter.localAbs F (Sum.inr q)
        ((C.canonical q).borel.coordinate t)) (1/2 : ℝ) : ℂ) *
      (Real.rpow (KPGlobalCenterRationalCharacter.localAbs F (Sum.inr q)
        ((C.canonical q).borel.coordinate t)) (1/6 : ℝ) : ℂ) *
      evaluation F ζ hζ P C g q (x*t) := by
  unfold evaluation
  change localUntwistedEvaluation F ζ hζ P C q ((LocalSeed.finite F ζ hζ P C q).val
    (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (u (Sum.inr q)*g (Sum.inr q)))) x = _
  rw [LocalTorus.finite, LocalTorus.finite_deltaHalf]
  change (Real.rpow _ (1/2 : ℝ) : ℂ) *
    ((localTau F ζ hζ P C q t _).val x) / _ = _
  rw [mul_div_assoc]
  change (Real.rpow _ (1/2 : ℝ) : ℂ) * localUntwistedEvaluation F ζ hζ P C q
    (localTau F ζ hζ P C q t _) x = _
  rw [untwisted_tau]
  ring
  exact ht

 theorem phase_mul (x u : RestrictedCover F ζ hζ) :
    (∏ w, (KPSourceConvention.ordinaryGenuineCharacter F ζ hζ ((x*u) (Sum.inl w)).epsilon : ℂ)) =
    (∏ w, (KPSourceConvention.ordinaryGenuineCharacter F ζ hζ (x (Sum.inl w)).epsilon : ℂ)) *
    (∏ w, (KPSourceConvention.ordinaryGenuineCharacter F ζ hζ (u (Sum.inl w)).epsilon : ℂ)) := by
  have hm w : ((x*u) (Sum.inl w)).epsilon = (x (Sum.inl w)).epsilon * (u (Sum.inl w)).epsilon := by
    change (x (Sum.inl w) * u (Sum.inl w)).epsilon = _
    rw [KPLocalCover.mul_epsilon, KPLocalChartTopology.complex_sigmaTwo_eq_one, mul_one]
  simp_rw [hm, map_mul, Units.val_mul]
  exact Finset.prod_mul_distrib

end DedekindZetaZeroFree.EisensteinReferenceSections.SourceTorusEvaluation

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.TorusCovariance
section






noncomputable section
open scoped Classical NumberField NNReal BigOperators
open NumberField IsDedekindDomain
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace DedekindZetaZeroFree.EisensteinReferenceSections.SourceTorusCovariance
open KPAdelicCoverRestrictedProduct KPGlobalTorusFiniteStages
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (P : CompatibleModelData F ζ hζ) (C : LocalFiberData F ζ hζ P)

 theorem rpow_factor (x : ℝ) (hx : 0 < x) :
    (Real.rpow x (1/2 : ℝ) : ℂ) * (Real.rpow x (1/6 : ℝ) : ℂ) =
      (Real.rpow x (2/3 : ℝ) : ℂ) := by
  simp only [Real.rpow_eq_pow]
  rw [← Complex.ofReal_mul, ← Real.rpow_add hx]
  norm_num

 theorem localNorm_pos (t : ∀ q, KPLocalExceptionalConstruction.actualTorus F ζ hζ q)
    (a d : InfinitePlace F → ℂˣ) (v : KPHilbert.Place F) :
    0 < TorusNorms.localNorm F ζ hζ P C t a d v := by
  cases v with
  | inr q => exact_mod_cast KPGlobalCenterRationalCharacter.localAbs_pos F (Sum.inr q) _
  | inl w => exact pow_pos (norm_pos_iff.mpr (div_ne_zero (a w).ne_zero (d w).ne_zero)) 2

 theorem archProduct_left (u g : RestrictedCover F ζ hζ)
    (a d : InfinitePlace F → ℂˣ) (b : InfinitePlace F → ℂ)
    (hp : ∀ w, LocalCovariance.complexMatrix F ζ hζ w (u (Sum.inl w)) =
      KPCplxPrincipalSeriesCharts.upperTriangular (a w) (d w) (b w)) :
    RawSource.archProduct F ζ hζ (u*g) =
      (∏ w, (Real.rpow (KPCplxPrincipalSeriesCharts.complexAbs ((a w : ℂ)/(d w : ℂ))) (2/3 : ℝ) : ℂ)) *
      (∏ w, (KPSourceConvention.ordinaryGenuineCharacter F ζ hζ (u (Sum.inl w)).epsilon : ℂ)) *
      RawSource.archProduct F ζ hζ g := by
  unfold RawSource.archProduct
  simp_rw [show ∀ w, ((u*g) (Sum.inl w)) = u (Sum.inl w)*g (Sum.inl w) from fun _ => rfl,
    LocalTorus.arch F ζ hζ _ _ _ _ _ _ (hp _)]
  simp only [KPCplxPrincipalSeriesCharts.inductionWeight,
    KPCplxPrincipalSeriesCharts.positiveParameter]
  norm_num
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]

 theorem multiplier (u : RestrictedCover F ζ hζ)
    (t : ∀ q, KPLocalExceptionalConstruction.actualTorus F ζ hζ q)
    (a d : InfinitePlace F → ℂˣ) (b : InfinitePlace F → ℂ)
    (e : KPGlobalTorusFunctionData.E F ζ hζ)
    (ht : ∀ q, (t q).val = KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (u (Sum.inr q)))
    (hp : ∀ w, LocalCovariance.complexMatrix F ζ hζ w (u (Sum.inl w)) =
      KPCplxPrincipalSeriesCharts.upperTriangular (a w) (d w) (b w))
    (he : scalarQuotient F ζ hζ (amalgamation F ζ hζ u) = e.val) :
    (∏ w, (Real.rpow (TorusNorms.localNorm F ζ hζ P C t a d (Sum.inl w)) (2/3 : ℝ) : ℂ)) *
      ∏ᶠ q, (Real.rpow (TorusNorms.localNorm F ζ hζ P C t a d (Sum.inr q)) (2/3 : ℝ) : ℂ) =
    KPGlobalTorusFunctionData.deltaHalf F ζ hζ e *
      ((KPGlobalCenterRationalCharacter.nu F ζ hζ e : ℝ≥0) : ℂ) := by
  obtain ⟨hs, hn⟩ := TorusNorms.given_raw_norm F ζ hζ P C u t a d b e ht hp he
  have hroot : Function.HasFiniteMulSupport (fun v =>
      (Real.rpow (TorusNorms.localNorm F ζ hζ P C t a d v) (1/6 : ℝ) : ℂ)) :=
    hs.comp (g := fun x : ℝ => (Real.rpow x (1/6 : ℝ) : ℂ)) (by norm_num)
  have hweight : Function.HasFiniteMulSupport (fun v =>
      (Real.rpow (TorusNorms.localNorm F ζ hζ P C t a d v) (2/3 : ℝ) : ℂ)) :=
    hs.comp (g := fun x : ℝ => (Real.rpow x (2/3 : ℝ) : ℂ)) (by norm_num)
  rw [← RawSource.finprod_places F hweight]
  have hw (v : KPHilbert.Place F) :
      (Real.rpow (TorusNorms.localNorm F ζ hζ P C t a d v) (2/3 : ℝ) : ℂ) =
      (Real.rpow (TorusNorms.localNorm F ζ hζ P C t a d v) (1/6 : ℝ) : ℂ) ^ (4 : ℕ) := by
    simp only [Real.rpow_eq_pow]
    rw [← Complex.ofReal_pow, ← Real.rpow_natCast,
      ← Real.rpow_mul (le_of_lt (localNorm_pos F ζ hζ P C t a d v))]
    norm_num
  simp_rw [hw]
  rw [← finprod_pow hroot 4]
  have hnC : ((KPGlobalCenterRationalCharacter.nu F ζ hζ e : ℝ≥0) : ℂ) =
      ∏ᶠ v, (Real.rpow (TorusNorms.localNorm F ζ hζ P C t a d v) (1/6 : ℝ) : ℂ) := by
    rw [show ((KPGlobalCenterRationalCharacter.nu F ζ hζ e : ℝ≥0) : ℂ) =
      ((((KPGlobalCenterRationalCharacter.nu F ζ hζ e : ℝ≥0) : ℝ)) : ℂ) from rfl, hn]
    exact MonoidHom.map_finprod Complex.ofRealHom.toMonoidHom
      (hs.comp (g := fun x : ℝ => Real.rpow x (1/6 : ℝ)) (by norm_num))
  rw [← hnC]
  have hhalf : KPGlobalTorusFunctionData.deltaHalf F ζ hζ e =
      ((KPGlobalCenterRationalCharacter.nu F ζ hζ e : ℝ≥0) : ℂ) ^ (3 : ℕ) := by
    unfold KPGlobalTorusFunctionData.deltaHalf
    rw [Real.sqrt_eq_rpow]
    have hν : (((KPGlobalTorusFunctionData.delta F ζ hζ e : ℝ≥0) : ℝ)) =
        (((KPGlobalCenterRationalCharacter.nu F ζ hζ e : ℝ≥0) : ℝ)) ^ (6 : ℕ) := by
      simp only [KPGlobalCenterRationalCharacter.nu, MonoidHom.comp_apply,
        KPGlobalCenterRationalCharacter.sixthPower, Units.coe_map,
        NNReal.rpowMonoidHom_apply, NNReal.coe_rpow]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [hν, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [hhalf]
  ring

 theorem raw_torus (u g : RestrictedCover F ζ hζ)
    (t : ∀ q, KPLocalExceptionalConstruction.actualTorus F ζ hζ q)
    (a d : InfinitePlace F → ℂˣ) (b : InfinitePlace F → ℂ)
    (e : KPGlobalTorusFunctionData.E F ζ hζ)
    (ht : ∀ q, (t q).val = KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (u (Sum.inr q)))
    (hp : ∀ w, LocalCovariance.complexMatrix F ζ hζ w (u (Sum.inl w)) =
      KPCplxPrincipalSeriesCharts.upperTriangular (a w) (d w) (b w))
    (he : scalarQuotient F ζ hζ (amalgamation F ζ hζ u) = e.val) :
    RawSource.value F ζ hζ P C (u*g) =
      (KPGlobalTorusFunctionData.deltaHalf F ζ hζ e *
        ((KPGlobalCenterRationalCharacter.nu F ζ hζ e : ℝ≥0) : ℂ)) •
      KPGlobalTorusPeriodizationInverse.rightAction F ζ hζ
        (productModel F ζ hζ P) e (RawSource.value F ζ hζ P C g) := by
  apply Subtype.ext
  apply Subtype.ext
  funext x
  obtain ⟨raw, tx, ax, dx, htx, hpx, hex⟩ := TorusNorms.raw_lifts F ζ hζ x
  have hmul q : (tx q*t q).val = KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)
      ((raw*u) (Sum.inr q)) := by
    change (tx q).val*(t q).val = _
    rw [htx, ht, ← map_mul]
    rfl
  have hemul : scalarQuotient F ζ hζ (amalgamation F ζ hζ (raw*u)) = (x*e).val := by
    rw [map_mul, map_mul, hex, he]
    rfl
  change (RawSource.value F ζ hζ P C (u*g)).val.val x =
    (KPGlobalTorusFunctionData.deltaHalf F ζ hζ e *
      ((KPGlobalCenterRationalCharacter.nu F ζ hζ e : ℝ≥0) : ℂ)) *
    (RawSource.value F ζ hζ P C g).val.val (x*e)
  rw [SourceTorusEvaluation.formula F ζ hζ P C (u*g) raw tx x htx hex,
    SourceTorusEvaluation.formula F ζ hζ P C g (raw*u) (fun q => tx q*t q) (x*e) hmul hemul,
    archProduct_left F ζ hζ u g a d b hp, SourceTorusEvaluation.phase_mul]
  let n q : ℂ := (Real.rpow (TorusNorms.localNorm F ζ hζ P C t a d (Sum.inr q)) (2/3 : ℝ) : ℂ)
  have hl q : SourceTorusEvaluation.evaluation F ζ hζ P C (u*g) q (tx q) =
      n q * SourceTorusEvaluation.evaluation F ζ hζ P C g q (tx q*t q) := by
    rw [SourceTorusEvaluation.evaluation_left F ζ hζ P C u g q (tx q) (t q) (ht q)]
    have hpos := localNorm_pos F ζ hζ P C t a d (Sum.inr q)
    change 0 < ((KPGlobalCenterRationalCharacter.localAbs F (Sum.inr q)
      ((C.canonical q).borel.coordinate (t q)) : ℝ≥0) : ℝ) at hpos
    rw [rpow_factor _ hpos]
    rfl
  simp_rw [hl]
  have hs := (TorusNorms.given_raw_norm F ζ hζ P C u t a d b e ht hp he).1
  have hns : Function.HasFiniteMulSupport n :=
    (hs.comp (g := fun x : ℝ => (Real.rpow x (2/3 : ℝ) : ℂ)) (by norm_num)).comp_of_injective Sum.inr_injective
  have hvs := SourceTorusEvaluation.evaluation_finiteSupport F ζ hζ P C g (raw*u)
    (fun q => tx q*t q) hmul
  rw [finprod_mul_distrib hns hvs]
  have hm := multiplier F ζ hζ P C u t a d b e ht hp he
  change (∏ w, (Real.rpow (KPCplxPrincipalSeriesCharts.complexAbs ((a w : ℂ)/(d w : ℂ))) (2/3 : ℝ) : ℂ)) *
    ∏ᶠ q, n q = _ at hm
  rw [← hm]
  ring

 theorem quotient_torus (e : KPGlobalTorusFunctionData.E F ζ hζ)
    (g : KPGlobalTorusFunctionData.G F ζ hζ) :
    RawSource.quotientValue F ζ hζ P C (e.val*g) =
      (KPGlobalTorusFunctionData.deltaHalf F ζ hζ e *
        ((KPGlobalCenterRationalCharacter.nu F ζ hζ e : ℝ≥0) : ℂ)) •
      KPGlobalTorusPeriodizationInverse.rightAction F ζ hζ
        (productModel F ζ hζ P) e (RawSource.quotientValue F ζ hζ P C g) := by
  obtain ⟨u,t,a,d,ht,hp,he⟩ := TorusNorms.raw_lifts F ζ hζ e
  induction g using QuotientGroup.induction_on with
  | H g =>
    induction g using QuotientGroup.induction_on with
    | H g =>
      rw [← he]
      change RawSource.quotientValue F ζ hζ P C
        (scalarQuotient F ζ hζ (amalgamation F ζ hζ u) *
          scalarQuotient F ζ hζ (amalgamation F ζ hζ g)) = _
      rw [← map_mul, ← map_mul, RawSource.quotientValue_raw]
      exact raw_torus F ζ hζ P C u g t a d (fun _ => 0) e ht hp he

end DedekindZetaZeroFree.EisensteinReferenceSections.SourceTorusCovariance

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.ConstantTerms.MeanZero.CuspSectionCasimirEquation
section







noncomputable section

namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualMeanZeroSection

open scoped Classical NumberField Topology
open MeasureTheory KPContFlatCuspIncomingEvaluation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

section CompactIntegration
variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 [NormedAddCommGroup X] [NormedSpace ℝ X]

end CompactIntegration

open KPContFlatCuspCasimirSpecialization

section Algebra
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
variable (a : Cusps F ζ hζ C R P H U)
variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
variable (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
variable (hι : Function.Injective ι) (f : ℂ → S)
variable (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
variable (s : ℂ) (hs : s ∈ KPContActualChamberNormalSeries.V)

include hs in

theorem actual_component_casimir
 (i : Fin (H.atlas (atlasLevel F ζ hζ C R P H U)).componentCount)
 (z : KPArch.Space (KPCuspLogShape.dimension F)) :
 KPContActualSphericalFlatStage.localLaplacian (KPCuspLogShape.dimension F)
   (KPContActualChamberCasimirJets.lineJet F ζ hζ C R P H U ι f hι hf 0 s i).val z =
 KPContActualChamberCasimirJets.lambda F s *
   (KPContActualChamberCasimirJets.lineJet F ζ hζ C R P H U ι f hι hf 0 s i).val z := by
 obtain ⟨O⟩ := KPContSectorPhaseComponentCharts.orbifoldChart_exists F ζ hζ
   (atlasLevel F ζ hζ C R P H U) R P H i z
 let p := KPContCotangentActualOverlap.placeEquiv F ζ hζ
 let a : KPContActualChamberCasimirJets.Frame F ζ hζ C R P H U i :=
   { kind := .orbifold z O
     places := p
     splitting := fun _ => 1
     splitting_locallyConstant := IsLocallyConstant.const 1 }
 let x := KPContCotangentActualOverlap.labeledAInv p z
 have hxz : KPContCotangentActualOverlap.labeledA p x = z := by
   funext k
   simp only [x, KPContCotangentActualOverlap.labeledAInv, KPContCotangentActualOverlap.labeledA]
   rw [ContinuousLinearEquiv.apply_symm_apply, Equiv.apply_symm_apply]
 have hx : x ∈ a.omega := by
   change KPContCotangentActualOverlap.labeledA p x ∈ O.neighborhood
   rw [hxz]
   exact O.center_mem
 have hh := KPContActualChamberCasimirJets.casimir F ζ hζ C R P H U ι f hι hf s hs a x hx
 have he : KPContActualChamberCasimirJets.frameJet F ζ hζ C R P H U ι f hι hf 0 s a =
   fun y => (KPContActualChamberCasimirJets.lineJet F ζ hζ C R P H U ι f hι hf 0 s i).val
     (KPContCotangentActualOverlap.labeledA p y) := by
   funext y
   simp [KPContActualChamberCasimirJets.frameJet, KPContCotangentActualOverlap.LiftedChart.coefficient,
     a, KPContCotangentActualOverlap.ChartKind.representative]
 rw [he] at hh
 have hb := KPContArchLaplacianCoordinateBridge.bridge_equiv _ _ p
   (KPContActualChamberCasimirJets.lineJet F ζ hζ C R P H U ι f hι hf 0 s i).val
   (KPContActualChamberCasimirJets.lineJet_smooth F ζ hζ C R P H U ι f hι hf 0 s hs i) x
 change _ = HyperbolicChart.laplacian _ (fun y =>
   (KPContActualChamberCasimirJets.lineJet F ζ hζ C R P H U ι f hι hf 0 s i).val
     (KPContCotangentActualOverlap.labeledA p y)) x at hb
 rw [←hb] at hh
 change KPContActualSphericalFlatStage.localLaplacian _ _
   (KPContCotangentActualOverlap.labeledA p x) = _ at hh
 simpa only [hxz] using hh

include hι hf hs in

theorem actual_parameterScalar_zero_fiber (z : KPArch.Space (KPCuspLogShape.dimension F)) :
    KPContActualChamberMeanZeroAdapter.parameterScalar F ζ hζ C R P H U a ι f 0 s z ∈
      KPCuspGenuineMonodromy.scalarFiber F ζ hζ (atlasLevel F ζ hζ C R P H U) := by
  let e := KPCuspCharts.toArchHomeomorph F (geometry F ζ hζ C R P H U a).positive_dimension
  obtain ⟨p, rfl⟩ := e.surjective z
  change KPContActualChamberMeanZeroAdapter.parameterScalar F ζ hζ C R P H U a ι f 0 s
    (KPCuspCharts.toArch F p) ∈ _
  rw [parameterScalar_zero_coordinates]
  unfold KPContActualChamberMeanZeroAdapter.meanZeroJetSheet
  simp only [map_one, Units.val_one, one_mul]
  apply Submodule.sub_mem
  · intro ε hε
    exact actualCuspSheet_central_fixed F ζ hζ C R P H U a ι hι f hf s hs p.2 p.1.2
      ⟨ε, hε⟩ p.1.1
  · exact (KPContActualChamberCasimirJets.cuspProjection F ζ hζ C R P H U ι f a
      (KPContActualChamberOutgoingAdapter.fiberMeasure F ζ hζ C R P H U a)
      0 s p.2 p.1.2).property.1.1 _

include hι hf hs in

theorem actual_parameterScalar_zero_equivariant
    (h : (actualEnd F ζ hζ C R P H U a).parabolicGroup)
    (z : KPArch.Space (KPCuspLogShape.dimension F)) :
    KPContActualChamberMeanZeroAdapter.parameterScalar F ζ hζ C R P H U a ι f 0 s
      (KPCuspSiegel.action F h.val z) =
    (KPCuspGenuineMonodromy.chi F ζ hζ ((actualEnd F ζ hζ C R P H U a).rho h) : ℂ) *
      KPContActualChamberMeanZeroAdapter.parameterScalar F ζ hζ C R P H U a ι f 0 s z := by
  let e := KPCuspCharts.toArchHomeomorph F (geometry F ζ hζ C R P H U a).positive_dimension
  obtain ⟨p, rfl⟩ := e.surjective z
  change KPContActualChamberMeanZeroAdapter.parameterScalar F ζ hζ C R P H U a ι f 0 s
    (KPCuspSiegel.action F h.val (KPCuspCharts.toArch F p)) =
    (KPCuspGenuineMonodromy.chi F ζ hζ ((actualEnd F ζ hζ C R P H U a).rho h) : ℂ) *
      KPContActualChamberMeanZeroAdapter.parameterScalar F ζ hζ C R P H U a ι f 0 s
        (KPCuspCharts.toArch F p)
  obtain ⟨A, hA, hc⟩ := (parabolic F ζ hζ C R P H U a).upper h h.property
  rw [(geometry F ζ hζ C R P H U a).actual_action h A hA hc]
  rw [parameterScalar_zero_coordinates, parameterScalar_zero_coordinates]
  have hp := (geometry F ζ hζ C R P H U a).crossAction_formula h A hA hc p.1
  have hv := actualMeanZeroSheet_crossAction F ζ hζ C R P H U a ι hι f hf s hs
    p.2 p.1.2 h p.1.1
  rw [hp] at hv
  exact hv

end Algebra

end DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualMeanZeroSection

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.MeanZero.JetSections
section






noncomputable section
open scoped Classical NumberField BigOperators

namespace DedekindZetaZeroFree.KPContActualChamberMeanZeroAdapter

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
variable (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U) (f : ℂ → S)

open MeasureTheory Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
section CompactIntegration
variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 [NormedAddCommGroup X] [NormedSpace ℝ X]
private theorem partialJets_smooth (f : E → X → ℂ)
 (hf : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry f)) (n : ℕ) :
 ContDiff ℝ (⊤ : ℕ∞) (fun p : E × X => iteratedFDeriv ℝ n (fun g => f g p.2) p.1) := by
 induction n with
 | zero =>
   simp only [iteratedFDeriv_zero_eq_comp, Function.comp_def]
   exact (continuousMultilinearCurryFin0 ℝ E ℂ).symm.contDiff.comp hf
 | succ n ih =>
   letI : TopologicalSpace (E [×(n+1)]→L[ℝ] ℂ) :=
     (inferInstance : NormedAddCommGroup (E [×(n+1)]→L[ℝ] ℂ)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
   letI : TopologicalSpace (E →L[ℝ] E [×n]→L[ℝ] ℂ) :=
     (inferInstance : NormedAddCommGroup (E →L[ℝ] E [×n]→L[ℝ] ℂ)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
   simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp_def]
   let L := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E) ℂ).symm
   let Lc : (E →L[ℝ] E [×n]→L[ℝ] ℂ) →L[ℝ] E [×(n+1)]→L[ℝ] ℂ :=
     { toLinearMap := L.toLinearEquiv.toLinearMap
       cont := by convert L.continuous using 1 }
   apply ContDiff.continuousLinearMap_comp (𝕜 := ℝ) (E := E × X)
     (F := E →L[ℝ] E [×n]→L[ℝ] ℂ) (G := E [×(n+1)]→L[ℝ] ℂ) (g := Lc)
   apply ContDiff.fderiv (f := fun p : E × X => fun g => iteratedFDeriv ℝ n (fun g => f g p.2) g)
   · exact ih.comp (contDiff_snd.prodMk (contDiff_fst.snd))
   · exact contDiff_fst
   · simp

private theorem periodic_integral_smooth [FiniteDimensional ℝ E]
    (L : AddSubgroup X) [CompactSpace (X ⧸ L)] [MeasurableSpace (X ⧸ L)] [BorelSpace (X ⧸ L)]
    (μ : Measure (X ⧸ L)) [IsProbabilityMeasure μ]
    (f : E → X → ℂ) (hf : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry f))
    (hrep : ∀ g x y, (QuotientAddGroup.mk x : X ⧸ L) = QuotientAddGroup.mk y → f g x = f g y) :
    ContDiff ℝ (⊤ : ℕ∞) (fun g => ∫ q, f g (Quotient.out q) ∂μ) ∧
      ∀ n g, iteratedFDeriv ℝ n (fun g => ∫ q, f g (Quotient.out q) ∂μ) g =
        ∫ q, iteratedFDeriv ℝ n (fun g => f g (Quotient.out q)) g ∂μ := by
  apply DedekindZetaZeroFree.KPCompactPeriod.compact_integral_smooth
  · intro q
    exact hf.comp (contDiff_id.prodMk contDiff_const)
  · intro n
    have hm := (IsOpenQuotientMap.id (X := E)).prodMap
      (QuotientAddGroup.isOpenQuotientMap_mk (N := L))
    apply hm.continuous_comp_iff.mp
    have he (x : X) : (fun g => f g (Quotient.out (QuotientAddGroup.mk x : X ⧸ L))) =
        (fun g => f g x) := by
      funext g
      exact hrep g _ _ (Quotient.out_eq _)
    change Continuous (fun p : E × X =>
      iteratedFDeriv ℝ n (fun g => f g (Quotient.out (QuotientAddGroup.mk p.2 : X ⧸ L))) p.1)
    simp_rw [he]
    exact (partialJets_smooth f hf n).continuous

private theorem periodic_jet_integrable [FiniteDimensional ℝ E]
    (L : AddSubgroup X) [CompactSpace (X ⧸ L)] [MeasurableSpace (X ⧸ L)] [BorelSpace (X ⧸ L)]
    (μ : Measure (X ⧸ L)) [IsProbabilityMeasure μ]
    (f : E → X → ℂ) (hf : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry f))
    (hrep : ∀ g x y, (QuotientAddGroup.mk x : X ⧸ L) = QuotientAddGroup.mk y → f g x = f g y)
    (n : ℕ) (g : E) :
    Integrable (fun q => iteratedFDeriv ℝ n (fun w => f w (Quotient.out q)) g) μ := by
  have hm := (IsOpenQuotientMap.id (X := E)).prodMap
    (QuotientAddGroup.isOpenQuotientMap_mk (N := L))
  have he (x : X) : (fun g => f g (Quotient.out (QuotientAddGroup.mk x : X ⧸ L))) =
      (fun g => f g x) := by
    funext g
    exact hrep g _ _ (Quotient.out_eq _)
  have hc : Continuous (fun p : E × (X ⧸ L) =>
      iteratedFDeriv ℝ n (fun w => f w (Quotient.out p.2)) p.1) := by
    apply hm.continuous_comp_iff.mp
    change Continuous (fun p : E × X =>
      iteratedFDeriv ℝ n (fun g => f g (Quotient.out (QuotientAddGroup.mk p.2 : X ⧸ L))) p.1)
    simp_rw [he]
    exact (partialJets_smooth f hf n).continuous
  exact (hc.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

end CompactIntegration

open KPContFlatCuspCasimirSpecialization
private theorem second_eq_jet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 (f : E → ℂ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (z v : E) :
 fderiv ℝ (fun y => fderiv ℝ f y v) z v = iteratedFDeriv ℝ 2 f z (fun _ => v) := by
 rw [iteratedFDeriv_two_apply]
 have hd := (hf.fderiv_right (m := 1) (by simp)).differentiable (by norm_num) z
 rw [fderiv_clm_apply hd (differentiableAt_const v)]
 simp
private theorem laplacian_jets (d : ℕ) (f : KPArch.Space d → ℂ)
 (hf : ContDiff ℝ (⊤ : ℕ∞) f) (z : KPArch.Space d) :
 KPContActualSphericalFlatStage.localLaplacian d f z =
 ∑ i : Fin d,
   (-(iteratedFDeriv ℝ 2 f z (fun _ => coordinateDirection d i 2)) +
   2 * iteratedFDeriv ℝ 1 f z (fun _ => coordinateDirection d i 2) -
   (KPArch.height (z i) ^ 2 : ℂ) *
     (iteratedFDeriv ℝ 2 f z (fun _ => coordinateDirection d i 0) +
      iteratedFDeriv ℝ 2 f z (fun _ => coordinateDirection d i 1))) := by
 change Δloc d f z = _
 rw [Δloc_coordinate_expression d f (hf.of_le (by norm_num))]
 simp_rw [second_eq_jet f hf, iteratedFDeriv_one_apply]
 simp only [smul_eq_mul, Complex.ofReal_pow]

private theorem localLaplacian_sub (d : ℕ) (f g : KPArch.Space d → ℂ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (z : KPArch.Space d) :
    KPContActualSphericalFlatStage.localLaplacian d (fun y => f y - g y) z =
      KPContActualSphericalFlatStage.localLaplacian d f z -
        KPContActualSphericalFlatStage.localLaplacian d g z := by
  have hd (y) := hf.differentiable (by simp) y
  have he (y) := hg.differentiable (by simp) y
  have hj (i : Fin d) (j : Fin 3) :
      (fun y => fderiv ℝ (fun x => f x - g x) y (coordinateDirection d i j)) =
        (fun y => fderiv ℝ f y (coordinateDirection d i j) -
          fderiv ℝ g y (coordinateDirection d i j)) := by
    funext y
    have hh := congrArg (fun L : KPArch.Space d →L[ℝ] ℂ => L (coordinateDirection d i j))
      (fderiv_sub (hd y) (he y))
    exact hh
  have hdf (i : Fin d) (j : Fin 3) : DifferentiableAt ℝ
      (fun y => fderiv ℝ f y (coordinateDirection d i j)) z := by
    exact ((hf.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const).differentiable (by norm_num) z
  have hdg (i : Fin d) (j : Fin 3) : DifferentiableAt ℝ
      (fun y => fderiv ℝ g y (coordinateDirection d i j)) z := by
    exact ((hg.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const).differentiable (by norm_num) z
  change Δloc d (fun y => f y - g y) z = Δloc d f z - Δloc d g z
  rw [Δloc_coordinate_expression d _ ((hf.sub hg).of_le (by norm_num)),
    Δloc_coordinate_expression d f (hf.of_le (by norm_num)),
    Δloc_coordinate_expression d g (hg.of_le (by norm_num)), ←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [hj]
  have hs (j : Fin 3) : fderiv ℝ
      (fun y => fderiv ℝ f y (coordinateDirection d i j) - fderiv ℝ g y (coordinateDirection d i j)) z =
      fderiv ℝ (fun y => fderiv ℝ f y (coordinateDirection d i j)) z -
        fderiv ℝ (fun y => fderiv ℝ g y (coordinateDirection d i j)) z := fderiv_sub (hdf i j) (hdg i j)
  have hfirst : fderiv ℝ (fun y => f y - g y) z = fderiv ℝ f z - fderiv ℝ g z :=
    fderiv_sub (hd z) (he z)
  rw [hs 2, hs 0, hs 1, hfirst]
  simp only [ContinuousLinearMap.sub_apply, smul_eq_mul]
  ring

section Helpers
variable (a : Cusps F ζ hζ C R P H U)
variable (hι : Function.Injective ι) (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
 def wholeJet (k : ℕ) (s : ℂ) (z : KPArch.Space (d F)) : ℂ :=
  (KPContSectorScalarLineAlgebra.J F ζ hζ (level F ζ hζ C R P H U)
    (KPContActualChamberCasimirJets.coveredJet F ζ hζ C R P H U ι f hι hf k s)).val
      (z, KPContFlatCuspIncomingEvaluation.finiteRepresentative F ζ hζ C R P H U a 1)

private theorem wholeJet_coordinates (k : ℕ) (s : ℂ) (hs : s ∈ V) (p : KPCuspCharts.Coordinates F) :
    wholeJet F ζ hζ C R P H U ι f a hι hf k s (KPCuspCharts.toArch F p) =
      KPContActualChamberCasimirJets.cuspSheet F ζ hζ C R P H U ι f a k s p.2 p.1.1 p.1.2 1 := by
  unfold wholeJet
  rw [← KPContSectorArchSphericalFibers.archBasepoint_iwasawaSection F ζ hζ (KPCuspCharts.toArch F p)]
  rw [← KPContSectorScalarLineAlgebra.group_lift_formula]
  rw [KPContActualChamberCasimirJets.coveredJet_projection F ζ hζ C R P H U ι f hι hf k s hs]
  change KPContActualChamberCasimirJets.jet F ζ hζ U ι f k s
    (KPContFlatCuspIncomingEvaluation.localGroup F ζ hζ C R P H U a p.2 p.1.1 p.1.2 1) =
    KPContActualChamberCasimirJets.jet F ζ hζ U ι f k s
    (KPContFlatCuspIncomingEvaluation.cuspGroup F ζ hζ C R P H U a p.2 p.1.1 p.1.2 1)
  unfold KPContActualChamberCasimirJets.jet
  apply iteratedDerivWithin_congr _ hs
  intro z hz
  exact ((KPContActualChamberNormalSeries.covariance F ζ hζ U ι f hι hf z hz).1
    (KPContFlatCuspIncomingEvaluation.sigma F ζ hζ C R P H U a) _).symm

private theorem wholeJet_smooth (k : ℕ) (s : ℂ) (hs : s ∈ V) :
    ContDiff ℝ (⊤ : ℕ∞) (wholeJet F ζ hζ C R P H U ι f a hι hf k s) := by
  exact ((KPContSectorSmoothFramesSupport.smooth_iff F ζ hζ (level F ζ hζ C R P H U)
    R P H (KPContActualChamberCasimirJets.coveredJet F ζ hζ C R P H U ι f hι hf k s)).mpr
      (KPContActualChamberCasimirJets.lineJet_smooth F ζ hζ C R P H U ι f hι hf k s hs))
        (KPContFlatCuspIncomingEvaluation.finiteRepresentative F ζ hζ C R P H U a 1)

private theorem integral_extension {B T : Type*}
    [TopologicalSpace B] [CompactSpace B] [TopologicalSpace T] [CompactSpace T]
    [MeasurableSpace T] [BorelSpace T]
    (μ : Measure T) [IsProbabilityMeasure μ]
    (π : C(B,T)) (hπ : Function.Surjective π) :
    ∃ I : C(B,ℂ) →L[ℂ] ℂ, ∀ u : C(T,ℂ), I (u.comp π) = ∫ q, u q ∂μ := by
  let J : C(T,ℂ) →L[ℂ] ℂ := LinearMap.mkContinuous
    { toFun := fun u => ∫ q, u q ∂μ
      map_add' := fun u v => integral_add
        (u.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (v.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      map_smul' := fun c u => integral_smul c u }
    1 (by
      intro u
      simpa using norm_integral_le_of_norm_le_const (μ := μ)
        (Filter.Eventually.of_forall (u.norm_coe_le_norm)))
  let j : C(T,ℂ) →ₗᵢ[ℂ] C(B,ℂ) :=
    { toLinearMap := (ContinuousMap.compCLM ℂ ℂ π).toLinearMap
      norm_map' := by
        intro u
        apply le_antisymm
        · exact (ContinuousMap.norm_le _ (norm_nonneg u)).mpr (fun x => u.norm_coe_le_norm (π x))
        · exact (ContinuousMap.norm_le _ (norm_nonneg (u.comp π))).mpr (fun q => by
            obtain ⟨x, rfl⟩ := hπ q
            exact (u.comp π).norm_coe_le_norm x) }
  obtain ⟨I,hI,_⟩ := exists_extension_norm_eq j.toLinearMap.range
    (J.comp j.equivRange.symm.toContinuousLinearEquiv.toContinuousLinearMap)
  refine ⟨I, fun u => ?_⟩
  have h := hI (j.equivRange u)
  have hi : (j.equivRange u).val = u.comp π := by
    rw [LinearIsometry.equivRange_apply_coe]; rfl
  have hj : (J.comp j.equivRange.symm.toContinuousLinearEquiv.toContinuousLinearMap) (j.equivRange u) = J u := by
    change J (j.equivRange.symm (j.equivRange u)) = J u
    rw [LinearIsometryEquiv.symm_apply_apply]
  rw [hi, hj] at h
  exact h

private theorem kernel_integral_holomorphic (hι : Function.Injective ι)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    (t : ℝ) (b : KPCuspCharts.Shape F) (ε : rootsOfUnity 3 F) :
    DifferentiableOn ℂ (fun s => ∫ z : KernelTorus F ζ hζ C R P H U a,
      KPContActualChamberNormalSeries.E F ζ hζ U ι f s
        (KPContFlatCuspIncomingEvaluation.cuspGroup F ζ hζ C R P H U a t (Quotient.out z) b ε)
      ∂fiberMeasure F ζ hζ C R P H U a) V := by
  letI := (KPContFlatCuspIncomingEvaluation.monodromy F ζ hζ C R P H U a).compact
  letI := KPContActualChamberOutgoingAdapter.kernelTorus_borelSpace F ζ hζ C R P H U a
  letI := KPContActualChamberOutgoingAdapter.fiber_probability F ζ hζ C R P H U a
  obtain ⟨B,hB,hrep⟩ := KPContinuation.ChamberModerateGrowth.compact_kernel_representatives F ζ hζ C R P H U a
  letI : CompactSpace B := isCompact_iff_compactSpace.mp hB
  let π : C(B,KernelTorus F ζ hζ C R P H U a) :=
    ⟨fun x => QuotientAddGroup.mk x.val, QuotientAddGroup.continuous_mk.comp continuous_subtype_val⟩
  have hπ : Function.Surjective π := fun q => by
    obtain ⟨x,hx,he⟩ := hrep q
    exact ⟨⟨x,hx⟩,he⟩
  obtain ⟨I,hI⟩ := integral_extension (fiberMeasure F ζ hζ C R P H U a) π hπ
  let c : KPCuspCharts.Horizontal F → KPContActualChamberNormalSeries.G F ζ hζ :=
    fun x => KPContFlatCuspIncomingEvaluation.cuspGroup F ζ hζ C R P H U a t x b ε
  have hc : Continuous c := by
    have harch : Continuous (fun x : KPCuspCharts.Horizontal F => KPCuspCharts.toArch F ((x,b),t)) :=
      (KPCuspCharts.toArch_contDiff F).continuous.comp
        ((continuous_id.prodMk continuous_const).prodMk continuous_const)
    have hsec := (KPContSectorArchSphericalFibers.section_continuous F ζ hζ).comp harch
    have hins := (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.2.1.comp hsec
    exact continuous_const.mul (hins.mul continuous_const)
  let A := c '' B
  have hA : IsCompact A := hB.image hc
  letI : CompactSpace A := isCompact_iff_compactSpace.mp hA
  let cB : C(B,A) := ⟨fun x => ⟨c x.val, ⟨x.val,x.property,rfl⟩⟩,
    (hc.comp continuous_subtype_val).subtype_mk _⟩
  let g : ℂ → C(B,ℂ) := fun s =>
    (KPContActualChamberNormalSeries.compactMixedJet F ζ hζ U ι f hι hf 0 [] A s).comp cB
  have hg : DifferentiableOn ℂ g V :=
    (ContinuousMap.compCLM ℂ ℂ cB).differentiable.comp_differentiableOn
      (KPContActualChamberNormalSeries.compactMixedJet_holomorphic F ζ hζ U ι f hι hf 0 [] A hA)
  apply (I.differentiable.comp_differentiableOn hg).congr
  intro s hs
  let u : C(KernelTorus F ζ hζ C R P H U a,ℂ) :=
    ⟨fun q => KPContActualChamberNormalSeries.E F ζ hζ U ι f s
      (KPContFlatCuspIncomingEvaluation.cuspGroup F ζ hζ C R P H U a t (Quotient.out q) b ε), by
      simpa only [KPContActualChamberCasimirJets.cuspSheet, KPContActualChamberCasimirJets.jet,
        iteratedDerivWithin_zero] using
        KPContinuation.ChamberModerateGrowth.actualCuspSheet_kernel_continuous F ζ hζ C R P H U ι hι f hf a s hs t b ε⟩
  have he : g s = u.comp π := by
    ext x
    have hp := KPContinuation.ChamberModerateGrowth.actualCuspSheet_kernel_representative F ζ hζ C R P H U
      ι hι f hf a s hs t x.val (Quotient.out (π x)) b ε (Quotient.out_eq (π x)).symm
    simpa [g, KPContActualChamberNormalSeries.compactMixedJet, hs, cB, c,
      KPContActualChamberNormalSeries.mixedJet, KPContActualChamberNormalSeries.rightWord,
      KPContActualChamberCasimirJets.cuspSheet, KPContActualChamberCasimirJets.jet, u] using hp
  change (∫ z, u z ∂fiberMeasure F ζ hζ C R P H U a) = I (g s)
  rw [he]
  exact (hI u).symm

include hι hf in
private theorem projection_holomorphic (t : ℝ) (b : KPCuspCharts.Shape F)
    (q : KernelTorus F ζ hζ C R P H U a) :
    DifferentiableOn ℂ (fun z => (KPContActualChamberCasimirJets.cuspProjection F ζ hζ C R P H U
      ι f a (fiberMeasure F ζ hζ C R P H U a) 0 z t b).val q) V := by
  letI := Fintype.ofFinite (rootsOfUnity 3 F)
  let J : (rootsOfUnity 3 F → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun e => (KPContFlatCuspIncomingEvaluation.zeroProjection F ζ hζ C R P H U a e).val q
      map_add' := fun x y => by rw [map_add]; rfl
      map_smul' := fun c x => by rw [map_smul]; rfl }
  have he : DifferentiableOn ℂ (fun z ε => ∫ q : KernelTorus F ζ hζ C R P H U a,
      KPContActualChamberNormalSeries.E F ζ hζ U ι f z
        (KPContFlatCuspIncomingEvaluation.cuspGroup F ζ hζ C R P H U a t (Quotient.out q) b ε)
      ∂fiberMeasure F ζ hζ C R P H U a) V :=
    differentiableOn_pi.mpr (fun ε => kernel_integral_holomorphic F ζ hζ C R P H U ι f a hι hf t b ε)
  exact J.toContinuousLinearMap.differentiable.comp_differentiableOn he

include hι hf in
private theorem sheet_holomorphic (t : ℝ) (x : KPCuspCharts.Horizontal F)
    (b : KPCuspCharts.Shape F) (ε : rootsOfUnity 3 F) :
    DifferentiableOn ℂ (fun z => KPContActualChamberCasimirJets.cuspSheet F ζ hζ C R P H U
      ι f a 0 z t x b ε) V := by
  let g := KPContFlatCuspIncomingEvaluation.cuspGroup F ζ hζ C R P H U a t x b ε
  let A : Set (KPContActualChamberNormalSeries.G F ζ hζ) := {g}
  letI : CompactSpace A := isCompact_iff_compactSpace.mp isCompact_singleton
  have hg := KPContActualChamberNormalSeries.compactMixedJet_holomorphic F ζ hζ U ι f hι hf 0 [] A isCompact_singleton
  exact ((ContinuousMap.evalCLM ℂ (⟨g,Set.mem_singleton g⟩ : A)).differentiable.comp_differentiableOn hg).congr
    (fun z hz => by simp [KPContActualChamberNormalSeries.compactMixedJet,hz,
      KPContActualChamberNormalSeries.mixedJet,KPContActualChamberNormalSeries.rightWord,
      KPContActualChamberCasimirJets.cuspSheet,KPContActualChamberCasimirJets.jet,g])

include hι hf in
private theorem complement_jet (k : ℕ) (s : ℂ) (hs : s ∈ V) (t : ℝ)
    (x : KPCuspCharts.Horizontal F) (b : KPCuspCharts.Shape F) (ε : rootsOfUnity 3 F) :
    iteratedDerivWithin k (fun z => meanZeroJetSheet F ζ hζ C R P H U a ι f 0 z t x b ε) V s =
      meanZeroJetSheet F ζ hζ C R P H U a ι f k s t x b ε := by
  letI := KPContActualChamberOutgoingAdapter.fiber_probability F ζ hζ C R P H U a
  letI := KPContinuation.ChamberOutgoingSource.actual_fiberMeasure_isAddHaarMeasure F ζ hζ C R P H U a
  unfold meanZeroJetSheet
  change iteratedDerivWithin k
    ((fun z => KPContActualChamberCasimirJets.cuspSheet F ζ hζ C R P H U ι f a 0 z t x b ε) -
      (fun z => (KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ) *
        (KPContActualChamberCasimirJets.cuspProjection F ζ hζ C R P H U ι f a
          (fiberMeasure F ζ hζ C R P H U a) 0 z t b).val (QuotientAddGroup.mk x))) V s = _
  rw [iteratedDerivWithin_sub hs KPChamberL2Defect.chamber_isOpen.uniqueDiffOn
    (((sheet_holomorphic F ζ hζ C R P H U ι f a hι hf t x b ε).contDiffOn KPChamberL2Defect.chamber_isOpen).contDiffWithinAt hs)
    ((((projection_holomorphic F ζ hζ C R P H U ι f a hι hf t b (QuotientAddGroup.mk x)).const_mul _).contDiffOn
      KPChamberL2Defect.chamber_isOpen).contDiffWithinAt hs),iteratedDerivWithin_const_mul_field,
    KPContActualChamberCasimirJets.cusp_projection_commute F ζ hζ C R P H U ι f hι hf,
    KPContActualChamberCasimirJets.cusp_restriction_commute F ζ hζ C R P H U ι f hι hf] <;> exact hs

include hι hf in
private theorem parameterScalar_coordinates (k : ℕ) (s : ℂ) (hs : s ∈ V)
    (p : KPCuspCharts.Coordinates F) :
    parameterScalar F ζ hζ C R P H U a ι f k s (KPCuspCharts.toArch F p) =
      meanZeroJetSheet F ζ hζ C R P H U a ι f k s p.2 p.1.1 p.1.2 1 := by
  unfold parameterScalar meanZero
  have he := (KPCuspCharts.toArchHomeomorph F (geometry F ζ hζ C R P H U a).positive_dimension).symm_apply_apply p
  change (KPCuspCharts.toArchHomeomorph F (geometry F ζ hζ C R P H U a).positive_dimension).symm
    (KPCuspCharts.toArch F p) = p at he
  rw [he]
  exact complement_jet F ζ hζ C R P H U ι f a hι hf k s hs p.2 p.1.1 p.1.2 1

include hι hf in
private theorem projection_rawMean (k : ℕ) (s : ℂ) (hs : s ∈ V) (t : ℝ) (b : KPCuspCharts.Shape F) :
    (KPContActualChamberCasimirJets.cuspProjection F ζ hζ C R P H U ι f a
      (fiberMeasure F ζ hζ C R P H U a) k s t b).val 0 =
    ∫ q : KernelTorus F ζ hζ C R P H U a,
      KPContActualChamberCasimirJets.cuspSheet F ζ hζ C R P H U ι f a k s t (Quotient.out q) b 1
      ∂fiberMeasure F ζ hζ C R P H U a := by
  letI := KPContActualChamberOutgoingAdapter.fiber_probability F ζ hζ C R P H U a
  letI := KPContinuation.ChamberOutgoingSource.actual_fiberMeasure_isAddHaarMeasure F ζ hζ C R P H U a
  rw [← KPContActualChamberCasimirJets.cusp_projection_commute F ζ hζ C R P H U ι f hι hf a
    (fiberMeasure F ζ hζ C R P H U a) k s hs,
    ← KPContActualChamberCasimirJets.cusp_integral_commute F ζ hζ C R P H U ι f hι hf a
    (fiberMeasure F ζ hζ C R P H U a) k s hs]
  exact iteratedDerivWithin_congr (fun z hz =>
    KPGlobalResidualConstruction.ActualMeanZeroSection.actualCuspSheet_projection_eq_rawMean
      F ζ hζ C R P H U a ι hι f hf z hz t b) hs

private theorem wholeJet_horizontal_representative (k : ℕ) (s : ℂ) (hs : s ∈ V)
    (z : KPArch.Space (d F)) (x y : KPCuspCharts.Horizontal F)
    (hxy : (QuotientAddGroup.mk x : KernelTorus F ζ hζ C R P H U a) = QuotientAddGroup.mk y) :
    wholeJet F ζ hζ C R P H U ι f a hι hf k s (fun i => (x i, (z i).2)) =
      wholeJet F ζ hζ C R P H U ι f a hι hf k s (fun i => (y i, (z i).2)) := by
  let e := KPCuspCharts.toArchHomeomorph F (geometry F ζ hζ C R P H U a).positive_dimension
  obtain ⟨p, rfl⟩ := e.surjective z
  change wholeJet F ζ hζ C R P H U ι f a hι hf k s (KPCuspCharts.toArch F ((x,p.1.2),p.2)) =
    wholeJet F ζ hζ C R P H U ι f a hι hf k s (KPCuspCharts.toArch F ((y,p.1.2),p.2))
  rw [wholeJet_coordinates F ζ hζ C R P H U ι f a hι hf k s hs,
    wholeJet_coordinates F ζ hζ C R P H U ι f a hι hf k s hs,
    ← KPContActualChamberCasimirJets.cusp_restriction_commute F ζ hζ C R P H U ι f hι hf a k s hs,
    ← KPContActualChamberCasimirJets.cusp_restriction_commute F ζ hζ C R P H U ι f hι hf a k s hs]
  exact iteratedDerivWithin_congr (fun z hz =>
    KPContinuation.ChamberModerateGrowth.actualCuspSheet_kernel_representative
      F ζ hζ C R P H U ι hι f hf a z hz p.2 x y p.1.2 1 hxy) hs

private theorem parameterScalar_eq_whole_sub_rawMean (k : ℕ) (s : ℂ) (hs : s ∈ V)
    (z : KPArch.Space (KPCuspLogShape.dimension F)) :
    parameterScalar F ζ hζ C R P H U a ι f k s z =
      wholeJet F ζ hζ C R P H U ι f a hι hf k s z -
        ∫ q : KernelTorus F ζ hζ C R P H U a,
          wholeJet F ζ hζ C R P H U ι f a hι hf k s
            (fun i => (Quotient.out q i, (z i).2))
          ∂KPContActualChamberOutgoingAdapter.fiberMeasure F ζ hζ C R P H U a := by
  let e := KPCuspCharts.toArchHomeomorph F (geometry F ζ hζ C R P H U a).positive_dimension
  obtain ⟨p, rfl⟩ := e.surjective z
  change parameterScalar F ζ hζ C R P H U a ι f k s
    (KPCuspCharts.toArch F p) =
    wholeJet F ζ hζ C R P H U ι f a hι hf k s (KPCuspCharts.toArch F p) -
      ∫ q : KernelTorus F ζ hζ C R P H U a,
        wholeJet F ζ hζ C R P H U ι f a hι hf k s
          (fun i => (Quotient.out q i, (KPCuspCharts.toArch F p i).2))
        ∂KPContActualChamberOutgoingAdapter.fiberMeasure F ζ hζ C R P H U a
  rw [parameterScalar_coordinates F ζ hζ C R P H U ι f a hι hf k s hs]
  unfold meanZeroJetSheet
  simp only [map_one, Units.val_one, one_mul]
  rw [(KPContActualChamberCasimirJets.cuspProjection F ζ hζ C R P H U ι f a
    (KPContActualChamberOutgoingAdapter.fiberMeasure F ζ hζ C R P H U a)
    k s p.2 p.1.2).property.2 (QuotientAddGroup.mk p.1.1)]
  rw [projection_rawMean F ζ hζ C R P H U ι f a hι hf k s hs p.2 p.1.2]
  rw [wholeJet_coordinates F ζ hζ C R P H U ι f a hι hf k s hs]
  apply congrArg (fun c : ℂ =>
    KPContActualChamberCasimirJets.cuspSheet F ζ hζ C R P H U ι f a k s p.2 p.1.1 p.1.2 1 - c)
  apply integral_congr_ae
  filter_upwards [] with q
  change KPContActualChamberCasimirJets.cuspSheet F ζ hζ C R P H U ι f a k s
      p.2 (Quotient.out q) p.1.2 1 =
    wholeJet F ζ hζ C R P H U ι f a hι hf k s
      (KPCuspCharts.toArch F ((Quotient.out q,p.1.2),p.2))
  exact (wholeJet_coordinates F ζ hζ C R P H U ι f a hι hf k s hs
    ((Quotient.out q,p.1.2),p.2)).symm

section JetSpatial
variable (k : ℕ) (s : ℂ) (hs : s ∈ V)
include hι hf hs
private theorem componentJet_casimir
 (i : Fin (H.atlas (KPContFlatCuspIncomingEvaluation.atlasLevel F ζ hζ C R P H U)).componentCount)
 (z : KPArch.Space (KPCuspLogShape.dimension F)) :
 KPContActualSphericalFlatStage.localLaplacian (KPCuspLogShape.dimension F)
   (KPContActualChamberCasimirJets.lineJet F ζ hζ C R P H U ι f hι hf k s i).val z =
 KPContActualChamberCasimirJets.lambda F s *
   (KPContActualChamberCasimirJets.lineJet F ζ hζ C R P H U ι f hι hf k s i).val z +
   ∑ j ∈ Finset.Icc 1 (min k 2), (Nat.choose k j : ℂ) * KPContActualChamberCasimirJets.lambdaJet F j s *
     (KPContActualChamberCasimirJets.lineJet F ζ hζ C R P H U ι f hι hf (k-j) s i).val z := by
 obtain ⟨O⟩ := KPContSectorPhaseComponentCharts.orbifoldChart_exists F ζ hζ
   (KPContFlatCuspIncomingEvaluation.atlasLevel F ζ hζ C R P H U) R P H i z
 let p := KPContCotangentActualOverlap.placeEquiv F ζ hζ
 let a : KPContActualChamberCasimirJets.Frame F ζ hζ C R P H U i :=
   { kind := .orbifold z O
     places := p
     splitting := fun _ => 1
     splitting_locallyConstant := IsLocallyConstant.const 1 }
 let x := KPContCotangentActualOverlap.labeledAInv p z
 have hxz : KPContCotangentActualOverlap.labeledA p x = z := by
   funext k
   simp only [x, KPContCotangentActualOverlap.labeledAInv, KPContCotangentActualOverlap.labeledA]
   rw [ContinuousLinearEquiv.apply_symm_apply, Equiv.apply_symm_apply]
 have hx : x ∈ a.omega := by
   change KPContCotangentActualOverlap.labeledA p x ∈ O.neighborhood
   rw [hxz]
   exact O.center_mem
 have hh := KPContActualChamberCasimirJets.casimir_jets F ζ hζ C R P H U ι f hι hf k s hs a x hx
 have he (n : ℕ) : KPContActualChamberCasimirJets.frameJet F ζ hζ C R P H U ι f hι hf n s a =
   fun y => (KPContActualChamberCasimirJets.lineJet F ζ hζ C R P H U ι f hι hf n s i).val
     (KPContCotangentActualOverlap.labeledA p y) := by
   funext y
   simp [KPContActualChamberCasimirJets.frameJet, KPContCotangentActualOverlap.LiftedChart.coefficient,
     a, KPContCotangentActualOverlap.ChartKind.representative]
 simp_rw [he] at hh
 have hb := KPContArchLaplacianCoordinateBridge.bridge_equiv _ _ p
   (KPContActualChamberCasimirJets.lineJet F ζ hζ C R P H U ι f hι hf k s i).val
   (KPContActualChamberCasimirJets.lineJet_smooth F ζ hζ C R P H U ι f hι hf k s hs i) x
 change _ = HyperbolicChart.laplacian _ (fun y =>
   (KPContActualChamberCasimirJets.lineJet F ζ hζ C R P H U ι f hι hf k s i).val
     (KPContCotangentActualOverlap.labeledA p y)) x at hb
 rw [←hb] at hh
 change KPContActualSphericalFlatStage.localLaplacian _ _
   (KPContCotangentActualOverlap.labeledA p x) = _ at hh
 simpa only [hxz] using hh

private theorem wholeJet_component (z : KPArch.Space (KPCuspLogShape.dimension F)) :
    wholeJet F ζ hζ C R P H U ι f a hι hf k s z =
      (KPContActualChamberCasimirJets.lineJet F ζ hζ C R P H U ι f hι hf k s a.1).val
        (KPCuspSiegel.action F (KPContFlatCuspIncomingEvaluation.sigma F ζ hζ C R P H U a) z) := by
  let e := KPContActualChamberCasimirJets.coveredJet F ζ hζ C R P H U ι f hι hf k s
  let j := KPContSectorScalarLineAlgebra.J F ζ hζ (KPContFlatCuspIncomingEvaluation.atlasLevel F ζ hζ C R P H U) e
  have hr := j.property.1 z (KPContFlatCuspIncomingEvaluation.finiteRepresentative F ζ hζ C R P H U a 1)
    (KPContFlatCuspIncomingEvaluation.sigma F ζ hζ C R P H U a)
  have hc : KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ
      (KPContFlatCuspIncomingEvaluation.sigma F ζ hζ C R P H U a) * KPContFlatCuspIncomingEvaluation.finiteRepresentative F ζ hζ C R P H U a 1 =
      (KPContFlatCuspIncomingEvaluation.atlas F ζ hζ C R P H U).representative a.1 := by
    simp [KPContFlatCuspIncomingEvaluation.finiteRepresentative, mul_assoc]
  rw [hc] at hr
  rw [wholeJet, KPContActualChamberCasimirJets.lineJet,
    KPContSectorScalarLineAlgebra.S_apply]
  exact hr.symm

include hs in

private theorem wholeJet_casimir (z : KPArch.Space (KPCuspLogShape.dimension F)) :
    KPContActualSphericalFlatStage.localLaplacian (KPCuspLogShape.dimension F)
      (wholeJet F ζ hζ C R P H U ι f a hι hf k s) z =
    KPContActualChamberCasimirJets.lambda F s *
      wholeJet F ζ hζ C R P H U ι f a hι hf k s z +
      ∑ j ∈ Finset.Icc 1 (min k 2), (Nat.choose k j : ℂ) * KPContActualChamberCasimirJets.lambdaJet F j s *
        wholeJet F ζ hζ C R P H U ι f a hι hf (k-j) s z := by
  have he (n : ℕ) := funext (wholeJet_component F ζ hζ C R P H U ι f a hι hf n s hs)
  simp_rw [he]
  obtain ⟨B, hB⟩ := Matrix.ProjGenLinGroup.mk_surjective (KPContFlatCuspIncomingEvaluation.sigma F ζ hζ C R P H U a)
  have hact : (fun y : KPArch.Space (KPCuspLogShape.dimension F) =>
      KPCuspSiegel.action F (KPContFlatCuspIncomingEvaluation.sigma F ζ hζ C R P H U a) y) =
    KPArch.productAction (KPCuspLogShape.dimension F)
      (fun i => Matrix.GeneralLinearGroup.map (KPCusp.complexPlace F i).embedding B) := by
    funext y
    rw [←hB]
    exact KPCuspSiegel.action_mk F B y
  simp only [show ∀ y, KPCuspSiegel.action F (KPContFlatCuspIncomingEvaluation.sigma F ζ hζ C R P H U a) y =
    KPArch.productAction (KPCuspLogShape.dimension F)
      (fun i => Matrix.GeneralLinearGroup.map (KPCusp.complexPlace F i).embedding B) y
      from fun y => congrFun hact y]
  rw [KPContArchLaplacianNaturality.pullback _ _ _
    (KPContActualChamberCasimirJets.lineJet_smooth F ζ hζ C R P H U ι f hι hf k s hs a.1)]
  exact componentJet_casimir F ζ hζ C R P H U ι f hι hf k s hs a.1 _

 def horizontalInsertion (x : KPCuspCharts.Horizontal F) :
    KPArch.Space (KPCuspLogShape.dimension F) := fun i => (x i, 0)
 def shiftedMean (z : KPArch.Space (KPCuspLogShape.dimension F)) : ℂ :=
  ∫ q : KernelTorus F ζ hζ C R P H U a,
    wholeJet F ζ hζ C R P H U ι f a hι hf k s (z + horizontalInsertion F (Quotient.out q))
      ∂KPContActualChamberOutgoingAdapter.fiberMeasure F ζ hζ C R P H U a

include hs in
private theorem shiftedMean_eq_rawMean (z : KPArch.Space (KPCuspLogShape.dimension F)) :
    shiftedMean F ζ hζ C R P H U ι f a hι hf k s z =
      ∫ q : KernelTorus F ζ hζ C R P H U a,
        wholeJet F ζ hζ C R P H U ι f a hι hf k s
          (fun i => (Quotient.out q i, (z i).2))
        ∂KPContActualChamberOutgoingAdapter.fiberMeasure F ζ hζ C R P H U a := by
  letI := KPContActualChamberOutgoingAdapter.kernelTorus_borelSpace F ζ hζ C R P H U a
  letI := KPContinuation.ChamberOutgoingSource.actual_fiberMeasure_isAddHaarMeasure F ζ hζ C R P H U a
  let φ : KernelTorus F ζ hζ C R P H U a → ℂ := fun q =>
    wholeJet F ζ hζ C R P H U ι f a hι hf k s (fun i => (Quotient.out q i, (z i).2))
  let x : KPCuspCharts.Horizontal F := fun i => (z i).1
  have he (q : KernelTorus F ζ hζ C R P H U a) :
      φ (q + QuotientAddGroup.mk x) =
        wholeJet F ζ hζ C R P H U ι f a hι hf k s (z + horizontalInsertion F (Quotient.out q)) := by
    dsimp only [φ]
    have hh := wholeJet_horizontal_representative F ζ hζ C R P H U ι f a hι hf k s hs z
      (Quotient.out (q + QuotientAddGroup.mk x)) (Quotient.out q + x)
      (by
        rw [QuotientAddGroup.mk_add]
        exact (Quotient.out_eq (q + QuotientAddGroup.mk x)).trans
          (congrArg (fun r : KernelTorus F ζ hζ C R P H U a => r + QuotientAddGroup.mk x)
            (Quotient.out_eq q).symm))
    apply hh.trans
    apply congrArg (wholeJet F ζ hζ C R P H U ι f a hι hf k s)
    funext i
    apply Prod.ext <;> simp [horizontalInsertion, x, add_comm]
  unfold shiftedMean
  rw [show (fun q : KernelTorus F ζ hζ C R P H U a =>
    wholeJet F ζ hζ C R P H U ι f a hι hf k s (z + horizontalInsertion F (Quotient.out q))) =
      (fun q => φ (q + QuotientAddGroup.mk x)) from funext (fun q => (he q).symm)]
  exact integral_add_right_eq_self φ (QuotientAddGroup.mk x)

include hs in
private theorem shiftedMean_spatial_jets :
    ContDiff ℝ (⊤ : ℕ∞) (shiftedMean F ζ hζ C R P H U ι f a hι hf k s) ∧
      ∀ n : ℕ, ∀ z : KPArch.Space (KPCuspLogShape.dimension F),
        iteratedFDeriv ℝ n (shiftedMean F ζ hζ C R P H U ι f a hι hf k s) z =
          ∫ q : KernelTorus F ζ hζ C R P H U a,
            iteratedFDeriv ℝ n
              (fun w => wholeJet F ζ hζ C R P H U ι f a hι hf k s
                (w + horizontalInsertion F (Quotient.out q))) z
            ∂KPContActualChamberOutgoingAdapter.fiberMeasure F ζ hζ C R P H U a := by
  letI := (KPContFlatCuspIncomingEvaluation.monodromy F ζ hζ C R P H U a).compact
  letI := KPContActualChamberOutgoingAdapter.kernelTorus_borelSpace F ζ hζ C R P H U a
  letI := KPContActualChamberOutgoingAdapter.fiber_probability F ζ hζ C R P H U a
  apply periodic_integral_smooth
    (E := KPArch.Space (KPCuspLogShape.dimension F)) (X := KPCuspCharts.Horizontal F)
    (KPCuspCharts.translationLattice F (KPCuspGenuineMonodromy.kernelLattice
      (KPContFlatCuspIncomingEvaluation.stabilizer F ζ hζ C R P H U a) (KPContFlatCuspIncomingEvaluation.parabolic F ζ hζ C R P H U a)
      (KPContFlatCuspIncomingEvaluation.rho F ζ hζ C R P H U a)))
    (KPContActualChamberOutgoingAdapter.fiberMeasure F ζ hζ C R P H U a)
    (fun z x => wholeJet F ζ hζ C R P H U ι f a hι hf k s (z + horizontalInsertion F x))
  · apply (wholeJet_smooth F ζ hζ C R P H U ι f a hι hf k s hs).comp
    apply contDiff_fst.add
    apply contDiff_pi.mpr
    intro i
    exact (((contDiff_apply ℝ (fun _ => ℂ) i).comp contDiff_snd).prodMk contDiff_const)
  · intro z x y hxy
    have hh := wholeJet_horizontal_representative F ζ hζ C R P H U ι f a hι hf k s hs z
      (x := (fun i => (z i).1) + x) (y := (fun i => (z i).1) + y)
      (by rw [QuotientAddGroup.mk_add, QuotientAddGroup.mk_add, hxy])
    have hz (u : KPCuspCharts.Horizontal F) :
        z + horizontalInsertion F u = (fun i => ((z i).1 + u i, (z i).2)) := by
      funext i
      apply Prod.ext <;> simp [horizontalInsertion]
    rw [hz x, hz y]
    exact hh

include hs in
private theorem shiftedMean_jet_integrable (n : ℕ) (z : KPArch.Space (KPCuspLogShape.dimension F)) :
    Integrable (fun q : KernelTorus F ζ hζ C R P H U a =>
      iteratedFDeriv ℝ n
        (fun w => wholeJet F ζ hζ C R P H U ι f a hι hf k s
          (w + horizontalInsertion F (Quotient.out q))) z)
      (KPContActualChamberOutgoingAdapter.fiberMeasure F ζ hζ C R P H U a) := by
  letI := (KPContFlatCuspIncomingEvaluation.monodromy F ζ hζ C R P H U a).compact
  letI := KPContActualChamberOutgoingAdapter.kernelTorus_borelSpace F ζ hζ C R P H U a
  letI := KPContActualChamberOutgoingAdapter.fiber_probability F ζ hζ C R P H U a
  apply periodic_jet_integrable
    (E := KPArch.Space (KPCuspLogShape.dimension F)) (X := KPCuspCharts.Horizontal F)
    (KPCuspCharts.translationLattice F (KPCuspGenuineMonodromy.kernelLattice
      (KPContFlatCuspIncomingEvaluation.stabilizer F ζ hζ C R P H U a) (KPContFlatCuspIncomingEvaluation.parabolic F ζ hζ C R P H U a)
      (KPContFlatCuspIncomingEvaluation.rho F ζ hζ C R P H U a)))
    (KPContActualChamberOutgoingAdapter.fiberMeasure F ζ hζ C R P H U a)
    (fun z x => wholeJet F ζ hζ C R P H U ι f a hι hf k s (z + horizontalInsertion F x))
    (n := n) (g := z)
  · apply (wholeJet_smooth F ζ hζ C R P H U ι f a hι hf k s hs).comp
    apply contDiff_fst.add
    apply contDiff_pi.mpr
    intro i
    exact (((contDiff_apply ℝ (fun _ => ℂ) i).comp contDiff_snd).prodMk contDiff_const)
  · intro z x y hxy
    have hh := wholeJet_horizontal_representative F ζ hζ C R P H U ι f a hι hf k s hs z
      (x := (fun i => (z i).1) + x) (y := (fun i => (z i).1) + y)
      (by rw [QuotientAddGroup.mk_add, QuotientAddGroup.mk_add, hxy])
    have hz (u : KPCuspCharts.Horizontal F) :
        z + horizontalInsertion F u = (fun i => ((z i).1 + u i, (z i).2)) := by
      funext i
      apply Prod.ext <;> simp [horizontalInsertion]
    rw [hz x, hz y]
    exact hh

include hs in
private theorem shiftedMean_evaluated_jet (n : ℕ)
    (z : KPArch.Space (KPCuspLogShape.dimension F))
    (m : Fin n → KPArch.Space (KPCuspLogShape.dimension F)) :
    iteratedFDeriv ℝ n (shiftedMean F ζ hζ C R P H U ι f a hι hf k s) z m =
      ∫ q : KernelTorus F ζ hζ C R P H U a,
        iteratedFDeriv ℝ n (wholeJet F ζ hζ C R P H U ι f a hι hf k s)
          (z + horizontalInsertion F (Quotient.out q)) m
        ∂KPContActualChamberOutgoingAdapter.fiberMeasure F ζ hζ C R P H U a := by
  rw [(shiftedMean_spatial_jets F ζ hζ C R P H U ι f a hι hf k s hs).2 n z,
    ContinuousMultilinearMap.integral_apply
      (shiftedMean_jet_integrable F ζ hζ C R P H U ι f a hι hf k s hs n z)]
  simp only [iteratedFDeriv_comp_add_right]

include hs in
private theorem shiftedMean_laplacian_commute (z : KPArch.Space (KPCuspLogShape.dimension F)) :
    KPContActualSphericalFlatStage.localLaplacian (KPCuspLogShape.dimension F)
      (shiftedMean F ζ hζ C R P H U ι f a hι hf k s) z =
      ∫ q : KernelTorus F ζ hζ C R P H U a,
        KPContActualSphericalFlatStage.localLaplacian (KPCuspLogShape.dimension F)
          (wholeJet F ζ hζ C R P H U ι f a hι hf k s)
          (z + horizontalInsertion F (Quotient.out q))
        ∂KPContActualChamberOutgoingAdapter.fiberMeasure F ζ hζ C R P H U a := by
  let μ := KPContActualChamberOutgoingAdapter.fiberMeasure F ζ hζ C R P H U a
  let w := wholeJet F ζ hζ C R P H U ι f a hι hf k s
  let D := KPCuspLogShape.dimension F
  let A (n : ℕ) (i : Fin D) (j : Fin 3) (q : KernelTorus F ζ hζ C R P H U a) : ℂ :=
    iteratedFDeriv ℝ n w (z + horizontalInsertion F (Quotient.out q))
      (fun _ => coordinateDirection D i j)
  have hAi (n : ℕ) (i : Fin D) (j : Fin 3) : Integrable (A n i j) μ := by
    have hi := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => KPArch.Space D) ℂ
      (fun _ => coordinateDirection D i j)).integrable_comp
      (shiftedMean_jet_integrable F ζ hζ C R P H U ι f a hι hf k s hs n z)
    simpa only [iteratedFDeriv_comp_add_right, ContinuousMultilinearMap.apply_apply] using hi
  have hheight (q : KernelTorus F ζ hζ C R P H U a) (i : Fin D) :
      KPArch.height ((z + horizontalInsertion F (Quotient.out q)) i) = KPArch.height (z i) := by
    simp [KPArch.height, horizontalInsertion]
  rw [laplacian_jets _ _ (shiftedMean_spatial_jets F ζ hζ C R P H U ι f a hι hf k s hs).1]
  simp_rw [shiftedMean_evaluated_jet F ζ hζ C R P H U ι f a hι hf k s hs]
  simp_rw [laplacian_jets _ _ (wholeJet_smooth F ζ hζ C R P H U ι f a hι hf k s hs), hheight]
  change (∑ i : Fin D, (-(∫ q, A 2 i 2 q ∂μ) + 2 * (∫ q, A 1 i 2 q ∂μ) -
      (KPArch.height (z i) : ℂ)^2 * ((∫ q, A 2 i 0 q ∂μ) + (∫ q, A 2 i 1 q ∂μ)))) =
    ∫ q, ∑ i : Fin D, (-A 2 i 2 q + 2 * A 1 i 2 q -
      (KPArch.height (z i) : ℂ)^2 * (A 2 i 0 q + A 2 i 1 q)) ∂μ
  have hi (i : Fin D) : Integrable (fun q => -A 2 i 2 q + 2 * A 1 i 2 q -
      (KPArch.height (z i) : ℂ)^2 * (A 2 i 0 q + A 2 i 1 q)) μ :=
    ((hAi 2 i 2).neg.add ((hAi 1 i 2).const_mul 2)).sub
      (((hAi 2 i 0).add (hAi 2 i 1)).const_mul _)
  rw [integral_finsetSum Finset.univ (fun i _ => hi i)]
  apply Finset.sum_congr rfl
  intro i _
  have hsub : Integrable (fun q => -A 2 i 2 q + 2 * A 1 i 2 q) μ :=
    (hAi 2 i 2).neg.add ((hAi 1 i 2).const_mul 2)
  have hmul : Integrable (fun q => (KPArch.height (z i) : ℂ)^2 * (A 2 i 0 q + A 2 i 1 q)) μ :=
    ((hAi 2 i 0).add (hAi 2 i 1)).const_mul _
  rw [integral_sub hsub hmul]
  have hn : Integrable (fun q => -A 2 i 2 q) μ := (hAi 2 i 2).neg
  have hc : Integrable (fun q => (2 : ℂ) * A 1 i 2 q) μ := (hAi 1 i 2).const_mul 2
  rw [integral_add hn hc, integral_neg, integral_const_mul, integral_const_mul,
    integral_add (hAi 2 i 0) (hAi 2 i 1)]

private theorem shiftedMean_integrable (z : KPArch.Space (d F)) :
    Integrable (fun q : KernelTorus F ζ hζ C R P H U a =>
      wholeJet F ζ hζ C R P H U ι f a hι hf k s (z + horizontalInsertion F (Quotient.out q)))
      (fiberMeasure F ζ hζ C R P H U a) := by
  have hi := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => KPArch.Space (d F)) ℂ
    (fun _ => 0)).integrable_comp
    (shiftedMean_jet_integrable F ζ hζ C R P H U ι f a hι hf k s hs 0 z)
  simpa only [ContinuousMultilinearMap.apply_apply, iteratedFDeriv_zero_apply] using hi

private theorem shiftedMean_casimir (z : KPArch.Space (d F)) :
    KPContActualSphericalFlatStage.localLaplacian (d F)
      (shiftedMean F ζ hζ C R P H U ι f a hι hf k s) z =
      KPContActualChamberCasimirJets.lambda F s * shiftedMean F ζ hζ C R P H U ι f a hι hf k s z +
      ∑ j ∈ Finset.Icc 1 (min k 2), (Nat.choose k j : ℂ) * KPContActualChamberCasimirJets.lambdaJet F j s *
        shiftedMean F ζ hζ C R P H U ι f a hι hf (k-j) s z := by
  rw [shiftedMean_laplacian_commute F ζ hζ C R P H U ι f a hι hf k s hs]
  simp_rw [wholeJet_casimir F ζ hζ C R P H U ι f a hι hf k s hs]
  rw [integral_add ((shiftedMean_integrable F ζ hζ C R P H U ι f a hι hf k s hs z).const_mul _)
    (integrable_finsetSum _ (fun j _ =>
      (shiftedMean_integrable F ζ hζ C R P H U ι f a hι hf (k-j) s hs z).const_mul _)),
    integral_finsetSum _ (fun j _ =>
      (shiftedMean_integrable F ζ hζ C R P H U ι f a hι hf (k-j) s hs z).const_mul _)]
  simp_rw [integral_const_mul]
  rfl

private theorem parameterScalar_eq_sub_shifted :
    parameterScalar F ζ hζ C R P H U a ι f k s =
      fun z => wholeJet F ζ hζ C R P H U ι f a hι hf k s z -
        shiftedMean F ζ hζ C R P H U ι f a hι hf k s z := by
  funext z
  rw [parameterScalar_eq_whole_sub_rawMean F ζ hζ C R P H U ι f a hι hf k s hs,
    shiftedMean_eq_rawMean F ζ hζ C R P H U ι f a hι hf k s hs]

private theorem parameterScalar_smooth :
    ContDiff ℝ (⊤ : ℕ∞) (parameterScalar F ζ hζ C R P H U a ι f k s) := by
  rw [parameterScalar_eq_sub_shifted F ζ hζ C R P H U ι f a hι hf k s hs]
  exact (wholeJet_smooth F ζ hζ C R P H U ι f a hι hf k s hs).sub
    (shiftedMean_spatial_jets F ζ hζ C R P H U ι f a hι hf k s hs).1

private theorem parameterScalar_casimir (z : KPArch.Space (d F)) :
    KPContActualSphericalFlatStage.localLaplacian (d F)
      (parameterScalar F ζ hζ C R P H U a ι f k s) z =
      KPContActualChamberCasimirJets.lambda F s * parameterScalar F ζ hζ C R P H U a ι f k s z +
      ∑ j ∈ Finset.Icc 1 (min k 2), (Nat.choose k j : ℂ) * KPContActualChamberCasimirJets.lambdaJet F j s *
        parameterScalar F ζ hζ C R P H U a ι f (k-j) s z := by
  have he (n : ℕ) := parameterScalar_eq_sub_shifted F ζ hζ C R P H U ι f a hι hf n s hs
  rw [he k, localLaplacian_sub _ _ _
    (wholeJet_smooth F ζ hζ C R P H U ι f a hι hf k s hs)
    (shiftedMean_spatial_jets F ζ hζ C R P H U ι f a hι hf k s hs).1,
    wholeJet_casimir F ζ hζ C R P H U ι f a hι hf k s hs,
    shiftedMean_casimir F ζ hζ C R P H U ι f a hι hf k s hs]
  simp_rw [he, mul_sub]
  rw [Finset.sum_sub_distrib]
  ring

private theorem parameterScalar_jet (z : KPArch.Space (d F)) :
    iteratedDerivWithin k (fun w => parameterScalar F ζ hζ C R P H U a ι f 0 w z) V s =
      parameterScalar F ζ hζ C R P H U a ι f k s z := by
  simp only [parameterScalar, iteratedDerivWithin_zero]

private theorem parameterScalar_fiber (z : KPArch.Space (d F)) :
    parameterScalar F ζ hζ C R P H U a ι f k s z ∈
      KPCuspGenuineMonodromy.scalarFiber F ζ hζ (level F ζ hζ C R P H U) := by
  intro ε hε
  rw [← parameterScalar_jet F ζ hζ C R P H U ι f a hι hf k s hs,
    ← iteratedDerivWithin_const_mul_field]
  exact iteratedDerivWithin_congr (fun w hw =>
    KPGlobalResidualConstruction.ActualMeanZeroSection.actual_parameterScalar_zero_fiber
      F ζ hζ C R P H U a ι hι f hf w hw z ε hε) hs

set_option backward.isDefEq.respectTransparency true in
private theorem parameterScalar_equivariant
    (h : (KPGlobalResidualConstruction.ActualMeanZeroSection.actualEnd F ζ hζ C R P H U a).parabolicGroup)
    (z : KPArch.Space (d F)) :
    parameterScalar F ζ hζ C R P H U a ι f k s
      (KPCuspSiegel.action F h.val z) =
      (KPCuspGenuineMonodromy.chi F ζ hζ
        ((KPGlobalResidualConstruction.ActualMeanZeroSection.actualEnd F ζ hζ C R P H U a).rho h) : ℂ) *
      parameterScalar F ζ hζ C R P H U a ι f k s z := by
  have he : Set.EqOn
      (fun w => parameterScalar F ζ hζ C R P H U a ι f 0 w
        (KPCuspSiegel.action F h.val z))
      (fun w => (KPCuspGenuineMonodromy.chi F ζ hζ
        ((KPGlobalResidualConstruction.ActualMeanZeroSection.actualEnd F ζ hζ C R P H U a).rho h) : ℂ) *
        parameterScalar F ζ hζ C R P H U a ι f 0 w z) V := by
    intro w hw
    exact KPGlobalResidualConstruction.ActualMeanZeroSection.actual_parameterScalar_zero_equivariant
      F ζ hζ C R P H U a ι hι f hf w hw h z
  have hd := iteratedDerivWithin_congr (n := k) he hs
  rw [iteratedDerivWithin_const_mul_field,
    parameterScalar_jet F ζ hζ C R P H U ι f a hι hf k s hs,
    parameterScalar_jet F ζ hζ C R P H U ι f a hι hf k s hs] at hd
  exact hd

private theorem wholeJet_raw_integrable (z : KPArch.Space (d F)) :
    Integrable (fun q : KernelTorus F ζ hζ C R P H U a =>
      wholeJet F ζ hζ C R P H U ι f a hι hf k s (fun i => (Quotient.out q i, (z i).2)))
      (fiberMeasure F ζ hζ C R P H U a) := by
  have hi := shiftedMean_integrable F ζ hζ C R P H U ι f a hι hf k s hs (fun i => (0,(z i).2))
  have he (q : KernelTorus F ζ hζ C R P H U a) :
      (fun i => (0, (z i).2)) + horizontalInsertion F (Quotient.out q) =
        (fun i => (Quotient.out q i, (z i).2)) := by
    funext i
    apply Prod.ext <;> simp [horizontalInsertion]
  simp_rw [he] at hi
  exact hi

private theorem sheet_raw_integrable (t : ℝ) (b : KPCuspCharts.Shape F) :
    Integrable (fun q : KernelTorus F ζ hζ C R P H U a =>
      KPContActualChamberCasimirJets.cuspSheet F ζ hζ C R P H U ι f a k s t (Quotient.out q) b 1)
      (fiberMeasure F ζ hζ C R P H U a) := by
  have hi := wholeJet_raw_integrable F ζ hζ C R P H U ι f a hι hf k s hs
    (KPCuspCharts.toArch F ((0,b),t))
  have he (q : KernelTorus F ζ hζ C R P H U a) :
      wholeJet F ζ hζ C R P H U ι f a hι hf k s
        (fun i => (Quotient.out q i, (KPCuspCharts.toArch F ((0,b),t) i).2)) =
      KPContActualChamberCasimirJets.cuspSheet F ζ hζ C R P H U ι f a k s t (Quotient.out q) b 1 :=
    wholeJet_coordinates F ζ hζ C R P H U ι f a hι hf k s hs ((Quotient.out q,b),t)
  simp_rw [he] at hi
  exact hi

private theorem meanZeroJet_rawMean_zero (t : ℝ) (b : KPCuspCharts.Shape F) :
    (∫ q : KernelTorus F ζ hζ C R P H U a,
      meanZeroJetSheet F ζ hζ C R P H U a ι f k s t (Quotient.out q) b 1
      ∂fiberMeasure F ζ hζ C R P H U a) = 0 := by
  letI := KPContActualChamberOutgoingAdapter.fiber_probability F ζ hζ C R P H U a
  unfold meanZeroJetSheet
  simp only [map_one, Units.val_one, one_mul]
  simp_rw [(KPContActualChamberCasimirJets.cuspProjection F ζ hζ C R P H U ι f a
    (fiberMeasure F ζ hζ C R P H U a) k s t b).property.2]
  rw [integral_sub (sheet_raw_integrable F ζ hζ C R P H U ι f a hι hf k s hs t b)
    (integrable_const _), integral_const,
    projection_rawMean F ζ hζ C R P H U ι f a hι hf k s hs t b]
  simp only [probReal_univ, one_smul, sub_self]

private theorem section_torusSlice {T : ℝ}
    (v : KPMeanZeroWeightedEnergy.Section
      (KPGlobalResidualConstruction.ActualMeanZeroSection.actualEnd F ζ hζ C R P H U a) T)
    (hv : v.val = parameterScalar F ζ hζ C R P H U a ι f k s)
    (b : KPCuspCharts.Shape F) (t : Set.Ioi T)
    (q : (KPGlobalResidualConstruction.ActualMeanZeroSection.actualEnd F ζ hζ C R P H U a).KernelTorus) :
    v.torusSlice b t q = meanZeroJetSheet F ζ hζ C R P H U a ι f k s t.val (Quotient.out q) b 1 := by
  have hr := (KPGlobalResidualConstruction.ActualMeanZeroSection.actualEnd F ζ hζ C R P H U a).monodromy.realization_formula
    ((KPGlobalResidualConstruction.ActualMeanZeroSection.actualEnd F ζ hζ C R P H U a).monodromy.realization.symm (v.horizontalSlice b t))
    (Quotient.out q)
  simp only [LinearEquiv.apply_symm_apply, Quotient.out_eq] at hr
  change v.scalar (((Quotient.out q), b), t.val) = v.torusSlice b t q at hr
  rw [← hr]
  unfold KPMeanZeroWeightedEnergy.Section.scalar
  rw [hv, parameterScalar_coordinates F ζ hζ C R P H U ι f a hι hf k s hs]

private theorem section_rawMeanZero {T : ℝ}
    (v : KPMeanZeroWeightedEnergy.Section
      (KPGlobalResidualConstruction.ActualMeanZeroSection.actualEnd F ζ hζ C R P H U a) T)
    (hv : v.val = parameterScalar F ζ hζ C R P H U a ι f k s) :
    KPMeanZeroWeightedEnergy.MeanZero
      (KPGlobalResidualConstruction.ActualMeanZeroSection.actualEnd F ζ hζ C R P H U a)
      (fiberMeasure F ζ hζ C R P H U a) v := by
  intro b t
  unfold KPMeanZeroWeightedEnergy.average
  simp_rw [section_torusSlice F ζ hζ C R P H U ι f a hι hf k s hs v hv]
  exact meanZeroJet_rawMean_zero F ζ hζ C R P H U ι f a hι hf k s hs t.val b

end JetSpatial

end Helpers

theorem actual_meanZero_jet_sections
    (hι : Function.Injective ι)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    (a : Cusps F ζ hζ C R P H U) (s : ℂ) (hs : s ∈ V) (T : ℝ) :
    let E : KPMeanZeroWeightedEnergy.End F ζ hζ H.totallyComplex
        (KPContFlatCuspIncomingEvaluation.atlasLevel F ζ hζ C R P H U) :=
      { atlas := KPContFlatCuspIncomingEvaluation.atlas F ζ hζ C R P H U
        component := a.1
        cusp := a.2 }
    ∃ v : ℕ → KPMeanZeroWeightedEnergy.Section E T,
      (∀ k, (v k).val = parameterScalar F ζ hζ C R P H U a ι f k s) ∧
      (∀ k, KPMeanZeroWeightedEnergy.MeanZero E
        (fiberMeasure F ζ hζ C R P H U a) (v k)) ∧
      ∀ k (p : KPCuspCharts.Coordinates F), T < p.2 →
        (v k).laplacian p = KPContActualChamberCasimirJets.lambda F s * (v k).scalar p +
          ∑ j ∈ Finset.Icc 1 (min k 2), (Nat.choose k j : ℂ) *
            KPContActualChamberCasimirJets.lambdaJet F j s * (v (k-j)).scalar p := by
  let E := KPGlobalResidualConstruction.ActualMeanZeroSection.actualEnd F ζ hζ C R P H U a
  let v (k : ℕ) : KPMeanZeroWeightedEnergy.Section E T :=
    { val := parameterScalar F ζ hζ C R P H U a ι f k s
      smooth := (parameterScalar_smooth F ζ hζ C R P H U ι f a hι hf k s hs).contDiffOn
      fiber := fun z _ => parameterScalar_fiber F ζ hζ C R P H U ι f a hι hf k s hs z
      equivariant := fun h z _ =>
        parameterScalar_equivariant F ζ hζ C R P H U ι f a hι hf k s hs h z }
  refine ⟨v, fun _ => rfl, ?_, ?_⟩
  · intro k
    exact section_rawMeanZero F ζ hζ C R P H U ι f a hι hf k s hs (v k) rfl
  · intro k p _
    unfold KPMeanZeroWeightedEnergy.Section.laplacian KPMeanZeroWeightedEnergy.Section.scalar
    change HyperbolicChart.laplacian (d F)
      (parameterScalar F ζ hζ C R P H U a ι f k s ∘ KPMeanZeroWeightedEnergy.archCoordinates (d F))
      (KPMeanZeroWeightedEnergy.realCoordinates (d F) (KPCuspCharts.toArch F p)) = _
    have hb := KPContArchLaplacianCoordinateBridge.bridge F
      (parameterScalar F ζ hζ C R P H U a ι f k s)
      (parameterScalar_smooth F ζ hζ C R P H U ι f a hι hf k s hs)
      (KPCuspCharts.toArch F p)
    change KPContActualSphericalFlatStage.localLaplacian (d F)
        (parameterScalar F ζ hζ C R P H U a ι f k s) (KPCuspCharts.toArch F p) =
      HyperbolicChart.laplacian (d F)
        (parameterScalar F ζ hζ C R P H U a ι f k s ∘ KPMeanZeroWeightedEnergy.archCoordinates (d F))
        (KPMeanZeroWeightedEnergy.realCoordinates (d F) (KPCuspCharts.toArch F p)) at hb
    rw [← hb]
    exact parameterScalar_casimir F ζ hζ C R P H U ι f a hι hf k s hs (KPCuspCharts.toArch F p)

end DedekindZetaZeroFree.KPContActualChamberMeanZeroAdapter

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.ConstantTerms.Cubic.ZeroModeProjectionContraction
section






noncomputable section
open scoped Classical NumberField

namespace DedekindZetaZeroFree.KPContinuation.ChamberModerateGrowth

open KPContFlatCuspIncomingEvaluation

private lemma norm_card_inv_mul_sum_le {ι : Type*} [Fintype ι]
    (f : ι → ℂ) (C : ℝ) (hC : 0 ≤ C) (hf : ∀ i, ‖f i‖ ≤ C) :
    ‖(Fintype.card ι : ℂ)⁻¹ * ∑ i, f i‖ ≤ C := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hpos
  · have hempty : IsEmpty ι := Fintype.card_eq_zero_iff.mp h0
    have hsum : (∑ i, f i) = 0 := Finset.sum_eq_zero (fun i _ => (hempty.false i).elim)
    rw [hsum, mul_zero, norm_zero]; exact hC
  · have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hpos)
    have h1 : ‖((Fintype.card ι : ℂ))⁻¹‖ = (Fintype.card ι : ℝ)⁻¹ := by
      rw [norm_inv, Complex.norm_natCast]
    rw [norm_mul, h1]
    have hsum : ‖∑ i, f i‖ ≤ (Fintype.card ι : ℝ) * C := by
      calc ‖∑ i, f i‖ ≤ ∑ i, ‖f i‖ := norm_sum_le _ _
        _ ≤ ∑ _i : ι, C := Finset.sum_le_sum (fun i _ => hf i)
        _ = Fintype.card ι * C := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc (Fintype.card ι : ℝ)⁻¹ * ‖∑ i, f i‖
        ≤ (Fintype.card ι : ℝ)⁻¹ * ((Fintype.card ι : ℝ) * C) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = C := by field_simp

private lemma chi_norm_aux (F : Type) [Field F] [NumberField F] (ζ : F)
    (hζ : IsPrimitiveRoot ζ 12) (ε : rootsOfUnity 3 F) :
    ‖(KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ)‖ = 1 := by
  apply IsOfFinOrder.norm_eq_one
  apply isOfFinOrder_iff_pow_eq_one.mpr
  refine ⟨3, by decide, ?_⟩
  have hp : ε ^ 3 = 1 := by
    apply Subtype.ext
    exact (mem_rootsOfUnity 3 _).mp ε.property
  simpa only [map_pow, map_one, Units.val_pow_eq_pow_val, Units.val_one] using
    congrArg (fun x => (KPCuspGenuineMonodromy.chi F ζ hζ x : ℂ)) hp

theorem zeroProjection_norm_le
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
    (a : KPContFlatCuspIncomingEvaluation.Cusps F ζ hζ C R P H U)
    (e : rootsOfUnity 3 F → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (he : ∀ ε, ‖e ε‖ ≤ B) :
    ∀ q : KPContFlatCuspIncomingEvaluation.KernelTorus F ζ hζ C R P H U a,
      ‖(KPContFlatCuspIncomingEvaluation.zeroProjection F ζ hζ C R P H U a e).val q‖ ≤ B := by
  intro q
  rw [KPContFlatCuspIncomingEvaluation.zeroProjection_formula]
  letI : Fintype (rootsOfUnity 3 F) := Fintype.ofFinite _
  letI : Finite (TranslationDeck F ζ hζ C R P H U a) :=
    (monodromy F ζ hζ C R P H U a).finite_deck
  letI : Fintype (TranslationDeck F ζ hζ C R P H U a) := Fintype.ofFinite _
  letI : Fintype (KPContSectorPhaseComponentCharts.centralLevel F ζ hζ
    (atlasLevel F ζ hζ C R P H U)) := Fintype.ofFinite _
  rw [projectedScalar]
  have hA : ‖(Fintype.card (TranslationDeck F ζ hζ C R P H U a) : ℂ)⁻¹ *
      ∑ q : TranslationDeck F ζ hζ C R P H U a,
        deckCoefficient F ζ hζ C R P H U a q‖ ≤ 1 := by
    apply norm_card_inv_mul_sum_le _ 1 zero_le_one
    intro q
    rw [deckCoefficient, norm_inv, chi_norm_aux F ζ hζ _]
    norm_num
  have hBc : ‖(Fintype.card (KPContSectorPhaseComponentCharts.centralLevel F ζ hζ
        (atlasLevel F ζ hζ C R P H U)) : ℂ)⁻¹ *
      ∑ η : KPContSectorPhaseComponentCharts.centralLevel F ζ hζ
        (atlasLevel F ζ hζ C R P H U),
        (KPCuspGenuineMonodromy.chi F ζ hζ η.val : ℂ)⁻¹‖ ≤ 1 := by
    apply norm_card_inv_mul_sum_le _ 1 zero_le_one
    intro η
    rw [norm_inv, chi_norm_aux F ζ hζ _]
    norm_num
  have hD : ‖(Fintype.card (rootsOfUnity 3 F) : ℂ)⁻¹ *
      ∑ ε : rootsOfUnity 3 F,
        (KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ)⁻¹ * e ε‖ ≤ B := by
    apply norm_card_inv_mul_sum_le _ B hB
    intro ε
    rw [norm_mul, norm_inv, chi_norm_aux F ζ hζ ε, inv_one, one_mul]
    exact he ε
  calc ‖((Fintype.card (TranslationDeck F ζ hζ C R P H U a) : ℂ)⁻¹ *
      ∑ q : TranslationDeck F ζ hζ C R P H U a,
        deckCoefficient F ζ hζ C R P H U a q) *
      ((Fintype.card (KPContSectorPhaseComponentCharts.centralLevel F ζ hζ
        (atlasLevel F ζ hζ C R P H U)) : ℂ)⁻¹ *
      ∑ η : KPContSectorPhaseComponentCharts.centralLevel F ζ hζ
        (atlasLevel F ζ hζ C R P H U),
        (KPCuspGenuineMonodromy.chi F ζ hζ η.val : ℂ)⁻¹) *
      ((Fintype.card (rootsOfUnity 3 F) : ℂ)⁻¹ *
      ∑ ε : rootsOfUnity 3 F,
        (KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ)⁻¹ * e ε)‖
      = _ * _ * _ := by rw [norm_mul, norm_mul]
    _ ≤ 1 * 1 * B := by
        apply mul_le_mul
        · apply mul_le_mul hA hBc (norm_nonneg _) zero_le_one
        · exact hD
        · exact norm_nonneg _
        · positivity
    _ = B := by ring

end DedekindZetaZeroFree.KPContinuation.ChamberModerateGrowth

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.ConstantTerms.Residual.IncomingProjection
section






noncomputable section
open scoped Classical NumberField BigOperators
namespace DedekindZetaZeroFree.FourierContinuation.ResidualIncomingProjection
open KPContFlatCuspIncomingEvaluation
open _root_.DedekindZetaZeroFree.KPContFlatCuspIncomingEvaluation renaming central_comm → central_comm
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
variable (a : Cusps F ζ hζ C R P H U)
variable {S : Type*} [AddCommGroup S] [Module ℂ S] [FiniteDimensional ℂ S]
variable (ι : S →ₗ[ℂ] KPContFlatCommonLevelKernel.CommonSphericalStage F ζ hζ U)

private theorem inverse_fix (a z : ℂ) (ha : a ≠ 0) (h : a * z = z) : a⁻¹ * z = z := by
  calc
    a⁻¹ * z = a⁻¹ * (a * z) := congrArg (a⁻¹ * ·) h.symm
    _ = z := by rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]

private theorem average_fix {T : Type*} [Fintype T] [Nonempty T]
    (c : T → ℂ) (z : ℂ) (h : ∀ t, c t * z = z) :
    ((Fintype.card T : ℂ)⁻¹ * ∑ t, c t) * z = z := by
  rw [mul_assoc, Finset.sum_mul]
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]

private theorem sheet_central_level (s : ℂ) (hs : s ∈ KPContinuation.spectralDomain) (v : S)
    (ε : KPContSectorPhaseComponentCharts.centralLevel F ζ hζ
      (atlasLevel F ζ hζ C R P H U)) :
    (KPCuspGenuineMonodromy.chi F ζ hζ ε.val : ℂ) *
      sheetEvaluation F ζ hζ C R P H U a ι s v 1 =
    sheetEvaluation F ζ hζ C R P H U a ι s v 1 := by
  have hphase := sheetEvaluation_phase F ζ hζ C R P H U a ι s v ε.val 1
  have hf := (KPContFlatCommonLevelKernel.stage_properties F ζ hζ U ι s hs).1 v
    (finiteRepresentative F ζ hζ C R P H U a 1).val
    ⟨(KPCuspGenuineMonodromy.central F ζ hζ ε.val).val,
      atlasLevel_mem_globalLevel F ζ hζ C R P H U
        ⟨KPCuspGenuineMonodromy.central F ζ hζ ε.val, ε.property⟩⟩
  have hc := congrArg (fun x : KPFiniteCuspAtlas.FiniteCover F ζ hζ => x.val)
    (central_comm F ζ hζ ε.val (finiteRepresentative F ζ hζ C R P H U a 1))
  have he : (finiteRepresentative F ζ hζ C R P H U a ε.val).val =
      (finiteRepresentative F ζ hζ C R P H U a 1).val *
        (KPCuspGenuineMonodromy.central F ζ hζ ε.val).val := by
    simp only [finiteRepresentative, map_one, one_mul, Subgroup.coe_mul]
    simpa only [finiteRepresentative, map_one, one_mul, Subgroup.coe_mul, mul_assoc] using hc
  rw [mul_one] at hphase
  rw [← hphase]
  change KPContFlatCommonLevelKernel.L F ζ hζ U ι s v
    (finiteRepresentative F ζ hζ C R P H U a ε.val).val = _
  rw [he]
  exact hf

theorem projected_sheet_evaluation (s : ℂ) (hs : s ∈ KPContinuation.spectralDomain) (v : S) :
    (zeroProjection F ζ hζ C R P H U a
      (sheetEvaluation F ζ hζ C R P H U a ι s v)).val 0 =
      sheetEvaluation F ζ hζ C R P H U a ι s v 1 := by
  letI : Fintype (rootsOfUnity 3 F) := Fintype.ofFinite _
  letI : Finite (TranslationDeck F ζ hζ C R P H U a) :=
    (monodromy F ζ hζ C R P H U a).finite_deck
  letI : Fintype (TranslationDeck F ζ hζ C R P H U a) := Fintype.ofFinite _
  letI : Fintype (KPContSectorPhaseComponentCharts.centralLevel F ζ hζ
    (atlasLevel F ζ hζ C R P H U)) := Fintype.ofFinite _
  let z := sheetEvaluation F ζ hζ C R P H U a ι s v 1
  have hsheets : (Fintype.card (rootsOfUnity 3 F) : ℂ)⁻¹ *
      ∑ ε : rootsOfUnity 3 F, (KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ)⁻¹ *
        sheetEvaluation F ζ hζ C R P H U a ι s v ε = z := by
    have hp (ε : rootsOfUnity 3 F) :
        (KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ)⁻¹ *
          sheetEvaluation F ζ hζ C R P H U a ι s v ε = z := by
      have he := sheetEvaluation_phase F ζ hζ C R P H U a ι s v ε 1
      rw [mul_one] at he
      rw [he, ← mul_assoc, inv_mul_cancel₀ (Units.ne_zero _), one_mul]
    simp only [hp, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]
  have hcentral := average_fix
    (fun ε : KPContSectorPhaseComponentCharts.centralLevel F ζ hζ
      (atlasLevel F ζ hζ C R P H U) => (KPCuspGenuineMonodromy.chi F ζ hζ ε.val : ℂ)⁻¹) z
    (fun ε => inverse_fix _ _ (Units.ne_zero _)
      (sheet_central_level F ζ hζ C R P H U a ι s hs v ε))
  have hdeck := average_fix (deckCoefficient F ζ hζ C R P H U a) z (fun q =>
    inverse_fix _ _ (Units.ne_zero _)
      (sheetEvaluation_stabilizer F ζ hζ C R P H U a ι s hs v
        ((parabolic F ζ hζ C R P H U a).inclusion (Multiplicative.ofAdd (Quotient.out q))) 1))
  change projectedScalar F ζ hζ C R P H U a _ = z
  dsimp only [projectedScalar]
  rw [hsheets, mul_assoc, hcentral, hdeck]
end DedekindZetaZeroFree.FourierContinuation.ResidualIncomingProjection

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.ChamberJets.NormalSeries
section







noncomputable section
open scoped Classical NumberField ContDiff BigOperators
open Topology Filter

namespace DedekindZetaZeroFree.KPContActualChamberCasimirJets

theorem normalSeries_compact_holomorphic {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (O : Set ℂ) (hO : IsOpen O) (j : ℂ → C(X, ℂ))
    (hc : ContinuousOn (fun p : ℂ × X => j p.1 p.2) (O ×ˢ Set.univ))
    (hd : ∀ x : X, DifferentiableOn ℂ (fun z => j z x) O) :
    DifferentiableOn ℂ j O := by
  have hj : ContinuousOn j O := by
    apply continuousOn_iff_continuous_restrict.mpr
    apply ContinuousMap.continuous_of_continuous_uncurry
    let a : O × X → ℂ × X := fun p => (p.1.val,p.2)
    have ha : Continuous a := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
    exact hc.comp_continuous ha (fun p => ⟨p.1.property, Set.mem_univ _⟩)
  intro s hs
  obtain ⟨r, hr, hrO⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds hs)
  let R := r/2
  have hR : 0 < R := by dsimp [R]; positivity
  have hclosed : Metric.closedBall s R ⊆ O :=
    (Metric.closedBall_subset_ball (by dsimp [R]; linarith)).trans hrO
  have hcircle : CircleIntegrable j s R :=
    (hj.mono (Metric.sphere_subset_closedBall.trans hclosed)).circleIntegrable hR.le
  let g : ℂ → C(X,ℂ) := fun w => (2 * Real.pi * Complex.I : ℂ)⁻¹ •
    circleIntegral (fun z => (z-w)⁻¹ • j z) s R
  have heq : Set.EqOn g j (Metric.ball s R) := by
    intro w hw
    ext x
    let L : C(X,ℂ) →L[ℂ] ℂ := ContinuousMap.evalCLM ℂ x
    have hw' : w ∉ Metric.sphere s |R| := by
      rw [abs_of_pos hR]
      intro hh
      exact (ne_of_lt (Metric.mem_ball.mp hw)) hh
    have hi := hcircle.sub_zpow_smul (-1) hw'
    have hL : L (circleIntegral (fun z => (z-w)⁻¹ • j z) s R) =
        circleIntegral (fun z => (z-w)⁻¹ • j z x) s R := by
      rw [circleIntegral, circleIntegral, ← L.intervalIntegral_comp_comm (by simpa using hi.out)]
      simp only [map_smul]
      rfl
    change L ((2 * Real.pi * Complex.I : ℂ)⁻¹ • _) = _
    rw [map_smul, hL]
    exact (((hd x).mono hclosed).mono Metric.closure_ball_subset_closedBall).diffContOnCl
      |>.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hw
  have hg : DifferentiableAt ℂ g s := by
    change DifferentiableAt ℂ (fun w => (2 * Real.pi * Complex.I : ℂ)⁻¹ •
      circleIntegral (fun z => (z-w)⁻¹ • j z) s R) s
    exact ((Complex.hasDerivAt_circleIntegral_sub_inv_smul (w := s) hcircle (by
      simpa [abs_of_pos hR] using (ne_of_gt hR).symm)).const_smul (2 * Real.pi * Complex.I : ℂ)⁻¹).differentiableAt
  have he : g =ᶠ[𝓝 s] j := Filter.eventually_of_mem (Metric.ball_mem_nhds s hR) (fun w hw => heq hw)
  exact (hg.congr_of_eventuallyEq he.symm).differentiableWithinAt

theorem normalSeries_compact_family_of_local {E : Type*} [TopologicalSpace E]
    (O : Set ℂ) (hO : IsOpen O) (U : Set E) (f : ℂ → E → ℂ)
    (hl : ∀ x ∈ U, ∃ (K : Set E) (hK : IsCompact K), x ∈ interior K ∧ K ⊆ U ∧
      (letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
       ∃ j : ℂ → C(K,ℂ), DifferentiableOn ℂ j O ∧ ∀ z ∈ O, ∀ y : K, j z y = f z y.val))
    (C : Set E) (hC : IsCompact C) (hCU : C ⊆ U) :
    letI : CompactSpace C := isCompact_iff_compactSpace.mp hC
    ∃ j : ℂ → C(C,ℂ), DifferentiableOn ℂ j O ∧ ∀ z ∈ O, ∀ x : C, j z x = f z x.val := by
  have hc : ContinuousOn (fun p : ℂ × E => f p.1 p.2) (O ×ˢ U) := by
    intro p hp
    obtain ⟨K,hK,hpK,hKU,j,hj,heq⟩ := hl p.2 hp.2
    letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
    have hcont : ContinuousOn (fun q : ℂ × K => j q.1 q.2) (O ×ˢ Set.univ) :=
      continuous_eval.comp_continuousOn ((hj.continuousOn.comp continuous_fst.continuousOn
        (fun p (hq : p ∈ O ×ˢ (Set.univ : Set K)) => hq.1)).prodMk continuous_snd.continuousOn)
    have hfK : ContinuousOn (fun q : ℂ × E => f q.1 q.2) (O ×ˢ K) := by
      apply continuousOn_iff_continuous_restrict.mpr
      let a : (O ×ˢ K) → ℂ × K := fun q => (q.val.1, ⟨q.val.2,q.property.2⟩)
      have ha : Continuous a := (continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
      exact (hcont.comp_continuous ha (fun q => ⟨q.property.1, Set.mem_univ _⟩)).congr
        (fun q => heq q.val.1 q.property.1 ⟨q.val.2,q.property.2⟩)
    apply (hfK.continuousAt ?_).continuousWithinAt
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod (hO.mem_nhds hp.1) (mem_interior_iff_mem_nhds.mp hpK)
  have hd : ∀ x ∈ U, DifferentiableOn ℂ (fun z => f z x) O := by
    intro x hx
    obtain ⟨K,hK,hxK,hKU,j,hj,heq⟩ := hl x hx
    letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let L : C(K,ℂ) →L[ℂ] ℂ := ContinuousMap.evalCLM ℂ ⟨x, interior_subset hxK⟩
    exact (L.differentiable.comp_differentiableOn hj).congr
      (fun z hz => (heq z hz ⟨x,interior_subset hxK⟩).symm)
  letI : CompactSpace C := isCompact_iff_compactSpace.mp hC
  have hcC : ContinuousOn (fun p : ℂ × C => f p.1 p.2.val) (O ×ˢ Set.univ) :=
    hc.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousOn
      (fun p hp => ⟨hp.1,hCU p.2.property⟩)
  have hslice : ∀ z ∈ O, Continuous (fun x : C => f z x.val) := by
    intro z hz
    exact hcC.comp_continuous (continuous_const.prodMk continuous_id) (fun x => ⟨hz,Set.mem_univ _⟩)
  let j : ℂ → C(C,ℂ) := fun z => if hz : z ∈ O then ⟨fun x => f z x.val, hslice z hz⟩ else 0
  have hjval : ∀ z ∈ O, ∀ x : C, j z x = f z x.val := by
    intro z hz x
    simp only [j, dif_pos hz]
    rfl
  refine ⟨j,normalSeries_compact_holomorphic O hO j ?_ ?_,hjval⟩
  · exact hcC.congr (fun p hp => hjval p.1 hp.1 p.2)
  · intro x
    exact (hd x.val (hCU x.property)).congr (fun z hz => hjval z hz x)

namespace ChartCalculus
open RightFrame.PullbackWords
variable {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype B]
private theorem cauchy_identify (O : Set ℂ) (hO : IsOpen O)
    (h : ℂ → E → ℂ) (s : ℂ) (hs : s ∈ O)
    (r : ℝ) (hr : 0 < r) (hdisk : Metric.closedBall s r ⊆ O)
    (x : E) (hx : DifferentiableOn ℂ (fun z => h z x) O) (k : ℕ) :
    iteratedDerivWithin k (fun z => h z x) O s =
      (k.factorial : ℂ) * RightFrame.CauchyCoefficient.cauchyCoefficient h s r k x := by
  rw [iteratedDerivWithin_of_isOpen hO hs]
  have hi := (hx.mono hdisk).circleIntegral_one_div_sub_center_pow_smul hr k
  have hkernel : (fun z => (z-s) ^ (-((k : ℤ)+1)) * h z x) =
      (fun z => (1 / (z-s) ^ (k+1)) • h z x) := by
    funext z
    rw [show -((k : ℤ)+1) = -((k+1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
    simp only [one_div, smul_eq_mul]
  unfold RightFrame.CauchyCoefficient.cauchyCoefficient
  rw [hkernel, hi, smul_eq_mul]
  have hfac : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  field_simp

private theorem parameter_jet_smooth
    (U : Set E) (hU : IsOpen U) (fields : B → E → E)
    (hf : ∀ b, ContDiffOn ℝ (⊤ : ℕ∞) (fields b) U)
    (hframe : ∀ x ∈ U, ∃ e : Module.Basis B ℝ E, ∀ b, e b = fields b x)
    (O : Set ℂ) (hO : IsOpen O) (h : ℂ → E → ℂ)
    (hsp : ∀ z ∈ O, ContDiffOn ℝ (⊤ : ℕ∞) (h z) U)
    (hj : ∀ w K, IsCompact K → K ⊆ U →
      ContinuousOn (fun p : ℂ × E => directionalWord fields w (h p.1) p.2) (O ×ˢ K))
    (hhol : ∀ w x, x ∈ U →
      DifferentiableOn ℂ (fun z => directionalWord fields w (h z) x) O)
    (k : ℕ) (s : ℂ) (hs : s ∈ O) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => iteratedDerivWithin k (fun z => h z x) O s) U := by
  obtain ⟨ε,hε,hεO⟩ := Metric.isOpen_iff.mp hO s hs
  let r := ε/2
  have hr : 0 < r := by dsimp [r]; positivity
  have hdisk : Metric.closedBall s r ⊆ O := fun z hz =>
    hεO (lt_of_le_of_lt hz (by change ε / 2 < ε; linarith))
  have hc := RightFrame.CauchyCoefficient.coefficient_smooth U hU fields hf hframe
    O hO h s r hr hdisk hsp
    (fun w K hK hKU => (hj w K hK hKU).mono (Set.prod_mono hdisk (Set.Subset.refl K)))
    (fun x hx => hhol [] x hx) k
  exact (contDiffOn_const.mul hc).congr
    (fun x hx => cauchy_identify O hO h s hs r hr hdisk x (hhol [] x hx) k)

private theorem word_smooth (U : Set E) (hU : IsOpen U) (fields : B → E → E)
    (hf : ∀ b, ContDiffOn ℝ (⊤ : ℕ∞) (fields b) U)
    (u : E → ℂ) (hu : ContDiffOn ℝ (⊤ : ℕ∞) u U) (w : List B) :
    ContDiffOn ℝ (⊤ : ℕ∞) (directionalWord fields w u) U := by
  induction w with
  | nil => exact hu
  | cons b w ih => exact (ih.fderiv_of_isOpen hU (by simp)).clm_apply (hf b)
private theorem word_const_mul (U : Set E) (hU : IsOpen U) (fields : B → E → E)
    (hf : ∀ b, ContDiffOn ℝ (⊤ : ℕ∞) (fields b) U)
    (u : E → ℂ) (hu : ContDiffOn ℝ (⊤ : ℕ∞) u U) (c : ℂ) (w : List B) :
    ∀ x ∈ U, directionalWord fields w (fun y => c * u y) x =
      c * directionalWord fields w u x := by
  induction w with
  | nil => intro x hx; rfl
  | cons b w ih =>
    intro x hx
    change (fderiv ℝ (directionalWord fields w (fun y => c * u y)) x) (fields b x) = _
    have he : directionalWord fields w (fun y => c * u y) =ᶠ[𝓝 x]
        fun y => c * directionalWord fields w u y :=
      Filter.eventually_of_mem (hU.mem_nhds hx) (fun y hy => ih y hy)
    rw [he.fderiv_eq]
    have hd := ((word_smooth U hU fields hf u hu w) x hx).contDiffAt (hU.mem_nhds hx)
    have he' : (fun y => c * directionalWord fields w u y) =
        fun y => c • directionalWord fields w u y := rfl
    rw [he', fderiv_fun_const_smul (hd.differentiableAt (by simp))]
    rfl
 theorem parameter_word_commute
    (U : Set E) (hU : IsOpen U) (fields : B → E → E)
    (hf : ∀ b, ContDiffOn ℝ (⊤ : ℕ∞) (fields b) U)
    (hframe : ∀ x ∈ U, ∃ e : Module.Basis B ℝ E, ∀ b, e b = fields b x)
    (O : Set ℂ) (hO : IsOpen O) (h : ℂ → E → ℂ)
    (hsp : ∀ z ∈ O, ContDiffOn ℝ (⊤ : ℕ∞) (h z) U)
    (hj : ∀ w K, IsCompact K → K ⊆ U →
      ContinuousOn (fun p : ℂ × E => directionalWord fields w (h p.1) p.2) (O ×ˢ K))
    (hhol : ∀ w x, x ∈ U →
      DifferentiableOn ℂ (fun z => directionalWord fields w (h z) x) O)
    (k : ℕ) (s : ℂ) (hs : s ∈ O) (w : List B) (x : E) (hx : x ∈ U) :
    directionalWord fields w (fun y => iteratedDerivWithin k (fun z => h z y) O s) x =
      iteratedDerivWithin k (fun z => directionalWord fields w (h z) x) O s := by
  obtain ⟨ε,hε,hεO⟩ := Metric.isOpen_iff.mp hO s hs
  let r := ε/2
  have hr : 0 < r := by dsimp [r]; positivity
  have hdisk : Metric.closedBall s r ⊆ O := fun z hz =>
    hεO (lt_of_le_of_lt hz (by change ε / 2 < ε; linarith))
  have hj' := fun w K hK hKU => (hj w K hK hKU).mono (Set.prod_mono hdisk (Set.Subset.refl K))
  have hc := RightFrame.CauchyCoefficient.coefficient_smooth U hU fields hf hframe
    O hO h s r hr hdisk hsp hj' (fun x hx => hhol [] x hx) k
  have he : (fun y => iteratedDerivWithin k (fun z => h z y) O s) =ᶠ[𝓝 x]
      fun y => (k.factorial : ℂ) * RightFrame.CauchyCoefficient.cauchyCoefficient h s r k y :=
    Filter.eventually_of_mem (hU.mem_nhds hx)
      (fun y hy => cauchy_identify O hO h s hs r hr hdisk y (hhol [] y hy) k)
  have word_local {u v : E → ℂ} (heq : u =ᶠ[𝓝 x] v) :
      directionalWord fields w u x = directionalWord fields w v x := by
    have heq' : ∀ w, directionalWord fields w u =ᶠ[𝓝 x] directionalWord fields w v := by
      intro w
      induction w with
      | nil => exact heq
      | cons b w ih =>
        have hd := ih.fderiv (𝕜 := ℝ)
        filter_upwards [hd] with y hy
        change fderiv ℝ (directionalWord fields w u) y (fields b y) =
          fderiv ℝ (directionalWord fields w v) y (fields b y)
        rw [hy]
    exact (heq' w).self_of_nhds
  rw [word_local he, word_const_mul U hU fields hf _ hc _ w x hx,
    RightFrame.CauchyCoefficient.word_commute U hU fields hf hframe O hO h s r hr hdisk
      hsp hj' (fun y hy => hhol [] y hy) k w x hx]
  exact (cauchy_identify O hO (fun z => directionalWord fields w (h z)) s hs r hr hdisk
    x (hhol w x hx) k).symm

 theorem joint_of_compact_family
    (O : Set ℂ) (U : Set E) (h : ℂ → E → ℂ)
    (hh : ∀ (K : Set E) (hK : IsCompact K), K ⊆ U →
      letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
      ∃ j : ℂ → C(K,ℂ), DifferentiableOn ℂ j O ∧
        ∀ z ∈ O, ∀ x : K, j z x = h z x.val)
    (K : Set E) (hK : IsCompact K) (hKU : K ⊆ U) :
    ContinuousOn (fun p : ℂ × E => h p.1 p.2) (O ×ˢ K) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨j,hj,heq⟩ := hh K hK hKU
  have hc : ContinuousOn (fun p : ℂ × K => j p.1 p.2) (O ×ˢ Set.univ) :=
    continuous_eval.comp_continuousOn ((hj.continuousOn.comp continuous_fst.continuousOn
      (fun p (hp : p ∈ O ×ˢ (Set.univ : Set K)) => hp.1)).prodMk continuous_snd.continuousOn)
  apply continuousOn_iff_continuous_restrict.mpr
  let a : (O ×ˢ K) → ℂ × K := fun p => (p.val.1, ⟨p.val.2,p.property.2⟩)
  have ha : Continuous a := (continuous_fst.comp continuous_subtype_val).prodMk
    ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
  exact (hc.comp_continuous ha (fun p => ⟨p.property.1, Set.mem_univ _⟩)).congr
    (fun p => heq p.val.1 p.property.1 ⟨p.val.2,p.property.2⟩)

 theorem point_of_compact_family
    (O : Set ℂ) (U : Set E) (h : ℂ → E → ℂ)
    (hh : ∀ (K : Set E) (hK : IsCompact K), K ⊆ U →
      letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
      ∃ j : ℂ → C(K,ℂ), DifferentiableOn ℂ j O ∧
        ∀ z ∈ O, ∀ x : K, j z x = h z x.val)
    (x : E) (hx : x ∈ U) : DifferentiableOn ℂ (fun z => h z x) O := by
  letI : CompactSpace ({x} : Set E) := isCompact_iff_compactSpace.mp isCompact_singleton
  obtain ⟨j,hj,heq⟩ := hh {x} isCompact_singleton (Set.singleton_subset_iff.mpr hx)
  let L : C(({x} : Set E),ℂ) →L[ℂ] ℂ := ContinuousMap.evalCLM ℂ ⟨x,rfl⟩
  exact (L.differentiable.comp_differentiableOn hj).congr
    (fun z hz => (heq z hz ⟨x,rfl⟩).symm)

end ChartCalculus

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 theorem jet_constant_word (n : ℕ) (u : E → ℂ) (U : Set E) (hU : IsOpen U)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) u U) (x : E) (hx : x ∈ U) (v : Fin n → E) :
    iteratedFDerivWithin ℝ n u U x v =
      RightFrame.PullbackWords.constantDirectionWord (List.ofFn v) u x := by
  rw [iteratedFDerivWithin_of_isOpen n hU hx]
  induction n generalizing x with
  | zero => simp [RightFrame.PullbackWords.constantDirectionWord,
      RightFrame.PullbackWords.directionalWord, iteratedFDeriv_zero_apply]
  | succ n ih =>
    rw [((hu x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt_iteratedFDeriv
      (m := n) (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n)) |>.iteratedFDeriv_succ_apply_left']
    have heq : (fun y => iteratedFDeriv ℝ n u y (Fin.tail v)) =ᶠ[𝓝 x]
        RightFrame.PullbackWords.constantDirectionWord (List.ofFn (Fin.tail v)) u :=
      eventually_of_mem (hU.mem_nhds hx) fun y hy => ih y hy _
    rw [heq.fderiv_eq]
    simp only [List.ofFn_succ, RightFrame.PullbackWords.constantDirectionWord,
      RightFrame.PullbackWords.directionalWord]
    rfl

private theorem jet_germ_eq (n : ℕ) (f g : E → ℂ) (U W : Set E)
    (hU : IsOpen U) (hW : IsOpen W) (x : E) (hxU : x ∈ U) (hxW : x ∈ W)
    (heq : f =ᶠ[𝓝 x] g) :
    iteratedFDerivWithin ℝ n f U x = iteratedFDerivWithin ℝ n g W x := by
  rw [iteratedFDerivWithin_of_isOpen n hU hxU, iteratedFDerivWithin_of_isOpen n hW hxW]
  have he : f =ᶠ[𝓝[Set.univ] x] g := by simpa only [nhdsWithin_univ] using heq
  simpa only [iteratedFDerivWithin_univ] using he.iteratedFDerivWithin_eq heq.self_of_nhds n

theorem normalSeries_transported_compact_jet {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [FiniteDimensional ℝ P] [FiniteDimensional ℝ E]
    {B : Type*} [Fintype B]
    (U : Set E) (hU : IsOpen U) (W : Set P) (hW : IsOpen W)
    (fields : B → E → E) (hfields : ∀ b, ContDiffOn ℝ (⊤ : ℕ∞) (fields b) U)
    (hframe : ∀ x ∈ U, ∃ e : Module.Basis B ℝ E, ∀ b, e b = fields b x)
    (ψ : P → E) (hψ : ContDiffOn ℝ (⊤ : ℕ∞) ψ W) (hψU : Set.MapsTo ψ W U)
    (O : Set ℂ) (h : ℂ → E → ℂ) (hs : ∀ z ∈ O, ContDiffOn ℝ (⊤ : ℕ∞) (h z) U)
    (hw : ∀ (w : List B) (K : Set E) (hK : IsCompact K), K ⊆ U →
      letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
      ∃ j : ℂ → C(K,ℂ), DifferentiableOn ℂ j O ∧
        ∀ z ∈ O, ∀ x : K, j z x = RightFrame.PullbackWords.directionalWord fields w (h z) x.val)
    (K : Set P) (hK : IsCompact K) (hKW : K ⊆ W) (n : ℕ) (v : Fin n → P) :
    letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
    ∃ j : ℂ → C(K,ℂ), DifferentiableOn ℂ j O ∧ ∀ z ∈ O, ∀ x : K,
      j z x = iteratedFDerivWithin ℝ n (h z ∘ ψ) W x.val v := by
  let A := ψ '' K
  have hA : IsCompact A := hK.image_of_continuousOn (hψ.continuousOn.mono hKW)
  have hAU : A ⊆ U := by rintro _ ⟨x,hx,rfl⟩; exact hψU (hKW hx)
  letI : CompactSpace A := isCompact_iff_compactSpace.mp hA
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let q : C(K,A) := ⟨fun x => ⟨ψ x.val, ⟨x.val,x.property,rfl⟩⟩,
    (continuousOn_iff_continuous_restrict.mp (hψ.continuousOn.mono hKW)).subtype_mk _⟩
  obtain ⟨N,c,w,hc,_,heq⟩ := RightFrame.PullbackWords.transport U W hU hW
    fields hfields hframe ψ hψ hψU (List.ofFn v)
  choose j hj hjval using fun i : Fin N => hw (w i) A hA hAU
  let a : Fin N → C(K,ℂ) := fun i => ⟨fun x => (c i x.val : ℂ),
    Complex.continuous_ofReal.comp (continuousOn_iff_continuous_restrict.mp ((hc i).continuousOn.mono hKW))⟩
  refine ⟨fun z => ∑ i : Fin N, a i * (j i z).comp q, ?_, ?_⟩
  · apply DifferentiableOn.fun_sum
    intro i _
    exact ((ContinuousMap.compCLM ℂ ℂ q).differentiable.comp_differentiableOn (hj i)).const_mul (a i)
  · intro z hz x
    rw [jet_constant_word n _ W hW ((hs z hz).comp hψ hψU) x.val (hKW x.property) v,
      heq _ (hs z hz) x.val (hKW x.property)]
    simp only [ContinuousMap.sum_apply, ContinuousMap.mul_apply, ContinuousMap.comp_apply, a]
    apply Finset.sum_congr rfl
    intro i _
    rw [hjval i z hz]
    change (c i x.val : ℂ) * _ = c i x.val • _
    exact Complex.real_smul.symm

end

section Actual
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
variable (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U) (f : ℂ → S)

private theorem compact_mixed_pullback (hι : Function.Injective ι)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    {X : Type*} [TopologicalSpace X] (O : Set X)
    (ℓ : X → KPContActualChamberNormalSeries.G F ζ hζ) (hℓ : ContinuousOn ℓ O)
    (K : Set X) (hK : IsCompact K) (hKO : K ⊆ O)
    (k : ℕ) (w : KPContActualChamberNormalSeries.Word F) :
    letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
    ∃ j : ℂ → C(K,ℂ), DifferentiableOn ℂ j V ∧ ∀ z ∈ V, ∀ x : K,
      j z x = KPContActualChamberNormalSeries.mixedJet F ζ hζ
        (KPContActualChamberNormalSeries.E F ζ hζ U ι f) k w z (ℓ x.val) := by
  let A := ℓ '' K
  have hA : IsCompact A := hK.image_of_continuousOn (hℓ.mono hKO)
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  letI : CompactSpace A := isCompact_iff_compactSpace.mp hA
  let c : C(K,A) := ⟨fun x => ⟨ℓ x.val, ⟨x.val,x.property,rfl⟩⟩,
    (continuousOn_iff_continuous_restrict.mp (hℓ.mono hKO)).subtype_mk _⟩
  let g := KPContActualChamberNormalSeries.compactMixedJet F ζ hζ U ι f hι hf k w A
  refine ⟨fun z => (g z).comp c,
    (ContinuousMap.compCLM ℂ ℂ c).differentiable.comp_differentiableOn
      (KPContActualChamberNormalSeries.compactMixedJet_holomorphic F ζ hζ U ι f hι hf k w A hA), ?_⟩
  intro z hz x
  simp only [ContinuousMap.comp_apply, g, KPContActualChamberNormalSeries.compactMixedJet,
    dite_eq_ite, hz, ↓reduceDIte]
  rfl

private theorem iwasawa_compact_jet
    (hι : Function.Injective ι) (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (O : Set (KPSmoothActualFlowData.B F → ℝ)) (hO : IsOpen O)
    (ℓ : (KPSmoothActualFlowData.B F → ℝ) → KPContActualChamberNormalSeries.G F ζ hζ)
    (hℓ : ContinuousOn ℓ O) (fields : KPSmoothActualFlowData.B F →
      (KPSmoothActualFlowData.B F → ℝ) → (KPSmoothActualFlowData.B F → ℝ))
    (hfields : ∀ b, ContDiffOn ℝ (⊤ : ℕ∞) (fields b) O)
    (hframe : ∀ x ∈ O, ∃ e : Module.Basis (KPSmoothActualFlowData.B F) ℝ
      (KPSmoothActualFlowData.B F → ℝ), ∀ b, e b = fields b x)
    (hpull : ∀ u, KPMsGreenFlux.Smooth F ζ hζ u →
      ContDiffOn ℝ (⊤ : ℕ∞) (u ∘ ℓ) O ∧ ∀ w x, x ∈ O →
        KPContActualChamberNormalSeries.rightWord F ζ hζ w u (ℓ x) =
          RightFrame.PullbackWords.directionalWord fields w (u ∘ ℓ) x)
    (W : Set X) (hW : IsOpen W) (ψ : X → (KPSmoothActualFlowData.B F → ℝ))
    (hψ : ContDiffOn ℝ (⊤ : ℕ∞) ψ W) (hψO : Set.MapsTo ψ W O)
    (k : ℕ) (K : Set X) (hK : IsCompact K) (hKW : K ⊆ W) (n : ℕ) (v : Fin n → X) :
    letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
    ∃ j : ℂ → C(K,ℂ), DifferentiableOn ℂ j V ∧ ∀ z ∈ V, ∀ x : K,
      j z x = iteratedFDerivWithin ℝ n
        (fun y => jet F ζ hζ U ι f k z (ℓ (ψ y))) W x.val v := by
  let h := fun z x => KPContActualChamberNormalSeries.E F ζ hζ U ι f z (ℓ x)
  have hsp : ∀ z ∈ V, ContDiffOn ℝ (⊤ : ℕ∞) (h z) O := fun z hz =>
    (hpull _ (KPContActualChamberNormalSeries.smooth F ζ hζ U ι f hι hf z hz)).1
  have hw : ∀ (w : List (KPSmoothActualFlowData.B F)) (K : Set (KPSmoothActualFlowData.B F → ℝ))
      (hK : IsCompact K), K ⊆ O →
      letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
      ∃ j : ℂ → C(K,ℂ), DifferentiableOn ℂ j V ∧ ∀ z ∈ V, ∀ x : K,
        j z x = RightFrame.PullbackWords.directionalWord fields w (h z) x.val := by
    intro w K hK hKO
    obtain ⟨j,hj,heq⟩ := compact_mixed_pullback F ζ hζ U ι f hι hf O ℓ hℓ K hK hKO 0 w
    refine ⟨j,hj,?_⟩
    intro z hz x
    rw [heq z hz]
    exact (hpull _ (KPContActualChamberNormalSeries.smooth F ζ hζ U ι f hι hf z hz)).2 w x.val (hKO x.property)
  have hjoint := fun w K hK hKO => ChartCalculus.joint_of_compact_family V O
    (fun z x => RightFrame.PullbackWords.directionalWord fields w (h z) x) (hw w) K hK hKO
  have hpoint := fun w x hx => ChartCalculus.point_of_compact_family V O
    (fun z x => RightFrame.PullbackWords.directionalWord fields w (h z) x) (hw w) x hx
  let hk := fun z x => iteratedDerivWithin k (fun t => h t x) V z
  have hks : ∀ z ∈ V, ContDiffOn ℝ (⊤ : ℕ∞) (hk z) O := fun z hz =>
    ChartCalculus.parameter_jet_smooth O hO fields hfields hframe V
      KPChamberL2Defect.chamber_isOpen h hsp hjoint hpoint k z hz
  have hwk : ∀ (w : List (KPSmoothActualFlowData.B F)) (K : Set (KPSmoothActualFlowData.B F → ℝ))
      (hK : IsCompact K), K ⊆ O →
      letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
      ∃ j : ℂ → C(K,ℂ), DifferentiableOn ℂ j V ∧ ∀ z ∈ V, ∀ x : K,
        j z x = RightFrame.PullbackWords.directionalWord fields w (hk z) x.val := by
    intro w K hK hKO
    obtain ⟨j,hj,heq⟩ := compact_mixed_pullback F ζ hζ U ι f hι hf O ℓ hℓ K hK hKO k w
    refine ⟨j,hj,?_⟩
    intro z hz x
    rw [ChartCalculus.parameter_word_commute O hO fields hfields hframe V
      KPChamberL2Defect.chamber_isOpen h hsp hjoint hpoint k z hz w x.val (hKO x.property)]
    rw [heq z hz, ← KPContActualChamberNormalSeries.mixedJet_commute F ζ hζ U ι f hι hf k w z hz]
    exact iteratedDerivWithin_congr (fun t ht =>
      (hpull _ (KPContActualChamberNormalSeries.smooth F ζ hζ U ι f hι hf t ht)).2 w x.val (hKO x.property)) hz
  exact normalSeries_transported_compact_jet O hO W hW fields hfields hframe ψ hψ hψO
    V hk hks hwk K hK hKW n v

private theorem component_value (hι : Function.Injective ι)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain) (k : ℕ) (s : ℂ) (hs : s ∈ V)
    (i : Fin (H.atlas (level F ζ hζ C R P H U)).componentCount)
    (z : KPContSectorCoveredQuotientVocabulary.SymmetricSpace F) :
    (lineJet F ζ hζ C R P H U ι f hι hf k s i).val z =
      jet F ζ hζ U ι f k s
        (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
          (KPContSectorArchSphericalFibers.iwasawaSection F ζ hζ z) *
          ((H.atlas (level F ζ hζ C R P H U)).representative i).val) := by
  rw [← coveredJet_projection F ζ hζ C R P H U ι f hι hf k s hs]
  rw [KPContSectorQuotientRelationsComparison.piTilde_quotientMap,
    KPContSectorArchSphericalFibers.archBasepoint_iwasawaSection]
  exact KPContSectorScalarLineAlgebra.S_apply F ζ hζ (level F ζ hζ C R P H U) R P H _ i z

private theorem actual_compact_jet_local
    (hι : Function.Injective ι) (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    (k : ℕ) (a : KPContActualSectorSmoothTestModules.ActualChart
      (U := level F ζ hζ C R P H U) (H := H))
    (x : M F) (hx : x ∈ KPContCotangentOverlapRationalBranches.omega a)
    (n : ℕ) (v : Fin n → M F) :
    ∃ (K : Set (M F)) (hK : IsCompact K), x ∈ interior K ∧
      K ⊆ KPContCotangentOverlapRationalBranches.omega a ∧
      (letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
       ∃ j : ℂ → C(K,ℂ), DifferentiableOn ℂ j V ∧ ∀ z ∈ V, ∀ y : K,
         j z y = iteratedFDerivWithin ℝ n
           ((KPContCotangentActualGenuineTwistIsotropy.isotropyChart a).coefficient
             (lineJet F ζ hζ C R P H U ι f hι hf k z))
           (KPContCotangentOverlapRationalBranches.omega a) y.val v) := by
  let q := KPContCotangentActualGenuineTwistIsotropy.isotropyChart a
  let A := KPContCotangentActualOverlap.labeledA q.places
  have hA : ContDiff ℝ (⊤ : ℕ∞) A := by
    apply contDiff_pi.mpr
    intro i
    exact (contDiff_apply ℝ (fun _ => (ℂ × ℝ)) (q.places.symm i)).comp (CotangentLogCoframe.A (d F)).contDiff
  obtain ⟨O,W,ℓ,ψ,fields,hO,hW,hxW,hℓ,hψ,hψO,hfields,hframe,hrec,hpull⟩ :=
    KPContinuation.ChamberJetGeometry.local_iwasawa_frame F ζ hζ
      ((H.atlas (level F ζ hζ C R P H U)).representative a.component) (A x)
  let D := A ⁻¹' W
  have hD : IsOpen D := hW.preimage hA.continuous
  have hxD : x ∈ D := hxW
  have hω : IsOpen (KPContCotangentOverlapRationalBranches.omega a) := by
    unfold KPContCotangentOverlapRationalBranches.omega
    exact a.domain_open.preimage (by
      apply continuous_pi
      intro i
      exact (continuous_apply _).comp (CotangentLogCoframe.A (d F)).continuous)
  obtain ⟨K,hK,hxK,hKD⟩ := exists_compact_subset (hD.inter hω) ⟨hxD,hx⟩
  have hKW : K ⊆ D := fun y hy => (hKD hy).1
  have hKω : K ⊆ KPContCotangentOverlapRationalBranches.omega a := fun y hy => (hKD hy).2
  refine ⟨K,hK,hxK,hKω,?_⟩
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hψA : ContDiffOn ℝ (⊤ : ℕ∞) (ψ ∘ A) D := hψ.comp hA.contDiffOn (fun y hy => hy)
  have hψAO : Set.MapsTo (ψ ∘ A) D O := fun y hy => hψO hy
  obtain ⟨j,hj,hjval⟩ := iwasawa_compact_jet F ζ hζ U ι f hι hf
    O hO ℓ hℓ fields hfields hframe hpull D hD (ψ ∘ A) hψA hψAO k K hK hKW n v
  refine ⟨j,hj,?_⟩
  intro z hz y
  rw [hjval z hz y]
  have heq : (fun t => jet F ζ hζ U ι f k z (ℓ ((ψ ∘ A) t))) =ᶠ[𝓝 y.val]
      q.coefficient (lineJet F ζ hζ C R P H U ι f hι hf k z) := by
    filter_upwards [hD.mem_nhds (hKW y.property)] with t ht
    dsimp only [Function.comp_apply]
    rw [hrec (A t) ht]
    dsimp only [q, KPContCotangentActualGenuineTwistIsotropy.isotropyChart,
      KPContCotangentActualOverlap.LiftedChart.coefficient,
      KPContCotangentActualOverlap.ChartKind.representative]
    simp only [map_one, Units.val_one, one_mul, one_smul]
    exact (component_value F ζ hζ C R P H U ι f hι hf k z hz a.component (A t)).symm
  exact congrArg (fun t => t v) (jet_germ_eq n _ _ D _ hD hω y.val (hKW y.property) (hKω y.property) heq)

end Actual

theorem actual_normal_series_chart_holomorphic
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
    (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
    (f : ℂ → S) (hι : Function.Injective ι)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    (k : ℕ) (a : KPContActualSectorSmoothTestModules.ActualChart
      (U := level F ζ hζ C R P H U) (H := H)) :
    KPContActualCompactSectionL2Jets.ChartHolomorphicOn a
      (lineJet F ζ hζ C R P H U ι f hι hf k) V := by
  intro K hK hKω n v
  apply normalSeries_compact_family_of_local V KPChamberL2Defect.chamber_isOpen
    (KPContCotangentOverlapRationalBranches.omega a)
    (fun z x => iteratedFDerivWithin ℝ n
      ((KPContCotangentActualGenuineTwistIsotropy.isotropyChart a).coefficient
        (lineJet F ζ hζ C R P H U ι f hι hf k z))
      (KPContCotangentOverlapRationalBranches.omega a) x v)
    (fun x hx => actual_compact_jet_local F ζ hζ C R P H U ι f hι hf k a x hx n v) K hK hKω

end DedekindZetaZeroFree.KPContActualChamberCasimirJets

end

end
