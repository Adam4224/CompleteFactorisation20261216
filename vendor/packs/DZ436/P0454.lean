-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0427
public import DZ436.P0425
public import DZ436.P0429
public import DZ436.P0380
public import DZ436.P0394
public import DZ436.P0395
public import DZ436.P0248
public import DZ436.P0349
public import DZ436.P0442
public import DZ436.P0243
public import DZ436.P0426
public import DZ436.P0219
public import DZ436.P0416

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Metaplectic.Cubic.Cotangent.GenuineTwistAndIsotropy
section








noncomputable section
open scoped Classical NumberField
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContCotangentActualGenuineTwistIsotropy

open KPContCotangentActualOverlap
open KPContCotangentRealOrthogonalComplexification

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}

abbrev V (F : Type) [Field F] [NumberField F] :=
  EuclideanSpace ℝ (Fin (d F) × Fin 3)
abbrev E (F : Type) [Field F] [NumberField F] :=
  EuclideanSpace ℂ (Fin (d F) × Fin 3)

variable {i : Fin (H.atlas U).componentCount}
variable {a b c : LiftedChart (F := F) (ζ := ζ) (hζ := hζ)
  (U := U) (R := R) (P := P) (H := H) i}

def Q (ψ : Arrow a b) (x : KPContCotangentActualOverlap.M F) : V F →L[ℝ] V F :=
  (CotangentLogCoframe.C (d F) (ψ.psi x)).toContinuousLinearMap.comp
    ((fderiv ℝ ψ.psi x).comp
      (CotangentLogCoframe.H (d F) x).toContinuousLinearMap)

theorem Q_inner (ψ : Arrow a b) (x : KPContCotangentActualOverlap.M F) (hx : x ∈ ψ.domain) (v w : V F) :
    inner ℝ (Q ψ x v) (Q ψ x w) = inner ℝ v w := by
  change inner ℝ
    (CotangentLogCoframe.C (d F) (ψ.psi x)
      (fderiv ℝ ψ.psi x (CotangentLogCoframe.H (d F) x v)))
    (CotangentLogCoframe.C (d F) (ψ.psi x)
      (fderiv ℝ ψ.psi x (CotangentLogCoframe.H (d F) x w))) = _
  rw [CotangentLogCoframe.inner_C, (smooth_metric ψ).2 x hx]
  rw [← CotangentLogCoframe.inner_C]
  simp [CotangentLogCoframe.H]

def q (ψ : Arrow a b) (x : KPContCotangentActualOverlap.M F) (hx : x ∈ ψ.domain) : V F ≃ₗᵢ[ℝ] V F :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := (Q ψ x).toLinearMap
      norm_map' := (LinearMap.norm_map_iff_inner_map_map (Q ψ x)).2 (Q_inner ψ x hx) }
    (by
      apply LinearMap.surjective_of_injective
      exact (show V F →ₗᵢ[ℝ] V F from
        { toLinearMap := (Q ψ x).toLinearMap
          norm_map' := (LinearMap.norm_map_iff_inner_map_map (Q ψ x)).2 (Q_inner ψ x hx) }).injective)

theorem q_toContinuousLinearMap (ψ : Arrow a b) (x : KPContCotangentActualOverlap.M F) (hx : x ∈ ψ.domain) :
    (q ψ x hx).toContinuousLinearEquiv.toContinuousLinearMap = Q ψ x := by
  ext v
  rfl

 theorem complexification_Q_apply (ψ : Arrow a b) (x : KPContCotangentActualOverlap.M F)
    (hx : x ∈ ψ.domain) (v : E F) :
    operatorComplexification (Fin (d F) × Fin 3) (Q ψ x) v =
      orthogonalComplexification (Fin (d F) × Fin 3) (q ψ x hx) v := by
  rw [← q_toContinuousLinearMap ψ x hx,
    ← orthogonalComplexification_toContinuousLinearMap]
  rfl

def twistedOperator (ψ : Arrow a b) (x : KPContCotangentActualOverlap.M F) : E F →L[ℂ] E F :=
  ψ.phase x • operatorComplexification (Fin (d F) × Fin 3) (Q ψ x)

def T (ψ : Arrow a b) (x : KPContCotangentActualOverlap.M F) (hx : x ∈ ψ.domain) : E F ≃ₗᵢ[ℂ] E F :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := (twistedOperator ψ x).toLinearMap
      norm_map' := by
        intro v
        change ‖ψ.phase x • operatorComplexification (Fin (d F) × Fin 3) (Q ψ x) v‖ = _
        rw [norm_smul, (unitary_phase ψ).2.2.1 x hx,
          complexification_Q_apply ψ x hx, LinearIsometryEquiv.norm_map, one_mul] }
    (by
      apply LinearMap.surjective_of_injective
      intro v w h
      change ψ.phase x • operatorComplexification (Fin (d F) × Fin 3) (Q ψ x) v =
        ψ.phase x • operatorComplexification (Fin (d F) × Fin 3) (Q ψ x) w at h
      rw [complexification_Q_apply ψ x hx, complexification_Q_apply ψ x hx] at h
      apply (orthogonalComplexification (Fin (d F) × Fin 3) (q ψ x hx)).injective
      have hz : ψ.phase x ≠ 0 := by
        intro hz
        have hn := (unitary_phase ψ).2.2.1 x hx
        simp [hz] at hn
      exact (smul_right_injective _ hz) h)

theorem T_apply (ψ : Arrow a b) (x : KPContCotangentActualOverlap.M F) (hx : x ∈ ψ.domain) (v : E F) :
    T ψ x hx v = ψ.phase x •
      orthogonalComplexification (Fin (d F) × Fin 3) (q ψ x hx) v := by
  change twistedOperator ψ x v = _
  exact congrArg (ψ.phase x • ·) (complexification_Q_apply ψ x hx v)

theorem T_toContinuousLinearMap (ψ : Arrow a b) (x : KPContCotangentActualOverlap.M F) (hx : x ∈ ψ.domain) :
    (T ψ x hx).toContinuousLinearEquiv.toContinuousLinearMap =
      twistedOperator ψ x := by
  ext v
  rfl

theorem smooth_operators (ψ : Arrow a b) :
    ContDiffOn ℝ (⊤ : ℕ∞) (Q ψ) ψ.domain ∧
    ContDiffOn ℝ (⊤ : ℕ∞) (twistedOperator ψ) ψ.domain := by
  have hψ := (smooth_metric ψ).1
  have hQ : ContDiffOn ℝ (⊤ : ℕ∞) (Q ψ) ψ.domain :=
    ((CotangentLogCoframe.contDiff_C (d F)).contDiffOn.comp hψ
      (Set.mapsTo_univ _ _)).clm_comp
        ((hψ.fderiv_of_isOpen ψ.isOpen_domain (by simp)).clm_comp
          (CotangentLogCoframe.contDiff_H (d F)).contDiffOn)
  exact ⟨hQ, (unitary_phase ψ).2.1.smul
    (contDiffOn_operatorComplexification (Fin (d F) × Fin 3) ψ.isOpen_domain hQ)⟩

theorem q_identity (a : LiftedChart (F := F) (ζ := ζ) (hζ := hζ)
    (U := U) (R := R) (P := P) (H := H) i) (x : KPContCotangentActualOverlap.M F)
    (hx : x ∈ a.omega) :
    q (identity a) x hx = LinearIsometryEquiv.refl ℝ (V F) := by
  apply LinearIsometryEquiv.ext
  intro v
  change Q (identity a) x v = v
  simp [Q, KPContCotangentActualGroupoidIdentities.identity_psi, CotangentLogCoframe.H]

theorem T_identity (a : LiftedChart (F := F) (ζ := ζ) (hζ := hζ)
    (U := U) (R := R) (P := P) (H := H) i) (x : KPContCotangentActualOverlap.M F)
    (hx : x ∈ a.omega) :
    T (identity a) x hx = LinearIsometryEquiv.refl ℂ (E F) := by
  apply LinearIsometryEquiv.ext
  intro v
  have h := T_apply (identity a) x hx v
  rw [KPContCotangentActualGroupoidIdentities.identity_phase, q_identity,
    orthogonalComplexification_refl] at h
  simpa using h

theorem Q_comp (θ : Arrow b c) (ψ : Arrow a b) (x : KPContCotangentActualOverlap.M F)
    (hx : x ∈ ψ.domain) (hθ : ψ.psi x ∈ θ.domain) :
    Q (comp θ ψ) x = (Q θ (ψ.psi x)).comp (Q ψ x) := by
  have hψ : DifferentiableAt ℝ ψ.psi x :=
    ((smooth_metric ψ).1.differentiableOn (by simp) x hx).differentiableAt
      (ψ.isOpen_domain.mem_nhds hx)
  have hθ : DifferentiableAt ℝ θ.psi (ψ.psi x) :=
    ((smooth_metric θ).1.differentiableOn (by simp) _ hθ).differentiableAt
      (θ.isOpen_domain.mem_nhds hθ)
  unfold Q
  rw [KPContCotangentActualGroupoidIdentities.comp_psi, fderiv_comp x hθ hψ]
  ext v k
  simp [Function.comp_apply, CotangentLogCoframe.H]

theorem T_comp (θ : Arrow b c) (ψ : Arrow a b) (x : KPContCotangentActualOverlap.M F)
    (hx : x ∈ ψ.domain) (hθ : ψ.psi x ∈ θ.domain) :
    T (comp θ ψ) x ⟨hx, hθ⟩ = (T ψ x hx).trans (T θ (ψ.psi x) hθ) := by
  apply LinearIsometryEquiv.ext
  intro v
  change twistedOperator (comp θ ψ) x v =
    twistedOperator θ (ψ.psi x) (twistedOperator ψ x v)
  simp only [twistedOperator, KPContCotangentActualGroupoidIdentities.comp_phase,
    Q_comp θ ψ x hx hθ, operatorComplexification_comp, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smul_apply, map_smul, smul_smul]
  rw [mul_comm (θ.phase (ψ.psi x)) (ψ.phase x)]

theorem T_inner (ψ : Arrow a b) (x : KPContCotangentActualOverlap.M F) (hx : x ∈ ψ.domain) (v w : E F) :
    inner ℂ (T ψ x hx v) (T ψ x hx w) = inner ℂ v w := by
  exact (T ψ x hx).inner_map_map v w

def B (ψ : Arrow a b) (x : KPContCotangentActualOverlap.M F) :
    Matrix (Fin (d F) × Fin 3) (Fin (d F) × Fin 3) ℝ :=
  fun k l => Q ψ x (EuclideanSpace.basisFun (Fin (d F) × Fin 3) ℝ l) k

theorem inverse_transpose (ψ : Arrow a b) (x : KPContCotangentActualOverlap.M F) (hx : x ∈ ψ.domain) :
    (B ψ x).transpose * B ψ x = 1 ∧
    B ψ x * (B ψ x).transpose = 1 ∧
    ((B ψ x).transpose)⁻¹ = B ψ x := by
  have hleft : (B ψ x).transpose * B ψ x = 1 := by
    ext j k
    rw [Matrix.mul_apply, Matrix.one_apply]
    change (∑ l, Q ψ x (EuclideanSpace.basisFun _ ℝ j) l *
      Q ψ x (EuclideanSpace.basisFun _ ℝ k) l) = _
    rw [show (∑ l, Q ψ x (EuclideanSpace.basisFun _ ℝ j) l *
        Q ψ x (EuclideanSpace.basisFun _ ℝ k) l) =
      inner ℝ (Q ψ x (EuclideanSpace.basisFun _ ℝ j))
        (Q ψ x (EuclideanSpace.basisFun _ ℝ k)) by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        simp only [star_trivial]
        exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)]
    rw [Q_inner ψ x hx]
    exact (orthonormal_iff_ite.mp (EuclideanSpace.basisFun _ ℝ).orthonormal) j k
  have hright : B ψ x * (B ψ x).transpose = 1 := mul_eq_one_comm.mp hleft
  exact ⟨hleft, hright, Matrix.inv_eq_left_inv hright⟩

theorem covector_evaluation (ψ : Arrow a b) (x : KPContCotangentActualOverlap.M F) (hx : x ∈ ψ.domain)
    (v : V F) (u : KPContCotangentActualOverlap.M F) :
    inner ℝ (q ψ x hx v)
        (CotangentLogCoframe.C (d F) (ψ.psi x) (fderiv ℝ ψ.psi x u)) =
      inner ℝ v (CotangentLogCoframe.C (d F) x u) := by
  have hq (w : V F) : q ψ x hx w = Q ψ x w :=
    congrArg (fun f : V F →L[ℝ] V F => f w) (q_toContinuousLinearMap ψ x hx)
  rw [hq]
  have h := Q_inner ψ x hx v (CotangentLogCoframe.C (d F) x u)
  simpa [Q, CotangentLogCoframe.H] using h

open KPContActualCotangentCountableShrinking

variable (A : ShrunkChart F ζ hζ U R P H)

def isotropyChart : LiftedChart (F := F) (ζ := ζ) (hζ := hζ)
    (U := U) (R := R) (P := P) (H := H) A.component where
  kind := .orbifold A.center A.larger
  places := placeEquiv F ζ hζ
  splitting := fun _ => 1
  splitting_locallyConstant := IsLocallyConstant.const 1

 theorem central_comm (ε : rootsOfUnity 3 F)
    (c : KPCuspGenuineMonodromy.FiniteCover F ζ hζ) :
    KPCuspGenuineMonodromy.central F ζ hζ ε * c =
      c * KPCuspGenuineMonodromy.central F ζ hζ ε := by
  apply Subtype.ext
  exact (Subgroup.mem_center_iff.mp
    (KPAdelicCoverRestrictedProduct.pglCentralInjection_central F ζ hζ
      ⟨ε, rfl⟩) c).symm

def liftedIsotropy : Subgroup (A.Isotropy × rootsOfUnity 3 F) where
  carrier := {p | ∃ u : U.toOpenSubgroup,
    KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ p.1.val *
        (H.atlas U).representative A.component =
      KPCuspGenuineMonodromy.central F ζ hζ p.2⁻¹ *
        (H.atlas U).representative A.component * u.val}
  one_mem' := by
    refine ⟨1, ?_⟩
    simp
  mul_mem' := by
    rintro p q ⟨u, hu⟩ ⟨v, hv⟩
    refine ⟨u * v, ?_⟩
    change KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ (p.1.val * q.1.val) *
      (H.atlas U).representative A.component =
      KPCuspGenuineMonodromy.central F ζ hζ (p.2 * q.2)⁻¹ *
        (H.atlas U).representative A.component * (u.val * v.val)
    rw [map_mul, mul_assoc, hv]
    calc
      _ = KPCuspGenuineMonodromy.central F ζ hζ q.2⁻¹ *
        (KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ p.1.val *
          (H.atlas U).representative A.component) * v.val := by
            rw [← mul_assoc, ← mul_assoc, ← central_comm q.2⁻¹]
            group
      _ = _ := by
        rw [hu]
        simp only [mul_inv_rev, map_mul]
        group
  inv_mem' := by
    rintro p ⟨u, hu⟩
    refine ⟨u⁻¹, ?_⟩
    change KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ p.1.val⁻¹ *
      (H.atlas U).representative A.component =
      KPCuspGenuineMonodromy.central F ζ hζ (p.2⁻¹)⁻¹ *
        (H.atlas U).representative A.component * u.val⁻¹
    rw [map_inv, inv_inv]
    have he := congrArg (fun y =>
      (KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ p.1.val)⁻¹ * y * u.val⁻¹) hu
    simp only [← mul_assoc, inv_mul_cancel, one_mul, mul_inv_cancel, mul_one] at he
    rw [mul_assoc _ u.val u.val⁻¹, mul_inv_cancel, mul_one,
      ← central_comm p.2⁻¹] at he
    rw [map_inv] at he
    have := congrArg (fun y => KPCuspGenuineMonodromy.central F ζ hζ p.2 * y) he
    simpa [← mul_assoc] using this.symm

abbrev Gamma := ↥(liftedIsotropy A)

theorem finite_Gamma : Finite (Gamma A) := by
  letI : Finite A.Isotropy := KPContSectorPhaseComponentCharts.chart_stabilizer_finite
    F ζ hζ U R P H A.component A.center A.larger
  infer_instance

theorem central_label_mem (ε : rootsOfUnity 3 F)
    (hε : KPCuspGenuineMonodromy.central F ζ hζ ε ∈ U.toOpenSubgroup) :
    (1, ε) ∈ liftedIsotropy A := by
  refine ⟨⟨KPCuspGenuineMonodromy.central F ζ hζ ε, hε⟩, ?_⟩
  change KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ 1 *
    (H.atlas U).representative A.component =
    KPCuspGenuineMonodromy.central F ζ hζ ε⁻¹ *
      (H.atlas U).representative A.component * KPCuspGenuineMonodromy.central F ζ hζ ε
  rw [map_one, one_mul, central_comm ε⁻¹, map_inv]
  simp [mul_assoc]

def isotropyArrow (γ : Gamma A) : Arrow (isotropyChart A) (isotropyChart A) where
  gamma := γ.val.1.val
  root := γ.val.2
  levelLift := Classical.choose γ.property
  finite_comparison := Classical.choose_spec γ.property
  domain := (isotropyChart A).omega
  isOpen_domain := (isotropyChart A).isOpen_omega
  source := Set.Subset.refl _
  target := by
    intro x hx
    let δ : KPContSectorPhaseComponentCharts.ArchComponent F ζ hζ U R P H A.component :=
      ⟨KPContSectorPhaseComponentCharts.complexProjectiveEmbedding F
        (γ.val.1.val : KPCuspArithmetic.PGL2 F),
        Subgroup.mem_map.mpr ⟨γ.val.1.val, γ.val.1.val.property, rfl⟩⟩
    have hδ : δ • A.center = A.center := by
      change KPContSectorPhaseComponentCharts.complexProjectiveEmbedding F
        (γ.val.1.val : KPCuspArithmetic.PGL2 F) • A.center = A.center
      rw [KPContSectorPhaseComponentCharts.complexProjectiveEmbedding_smul]
      exact γ.val.1.property
    have hi := A.larger.invariant ⟨δ, hδ⟩
    have hm := Set.mem_image_of_mem (fun y : KPCuspGenuineMonodromy.SymmetricSpace F => (⟨δ, hδ⟩ :
      MulAction.stabilizer (KPContSectorPhaseComponentCharts.ArchComponent
        F ζ hζ U R P H A.component) A.center) • y)
      (show labeledA (placeEquiv F ζ hζ) x ∈ A.larger.neighborhood from hx)
    rw [hi] at hm
    change labeledA (placeEquiv F ζ hζ)
      (coordinateMap (isotropyChart A) (isotropyChart A) γ.val.1.val x) ∈ A.larger.neighborhood
    simp only [coordinateMap, isotropyChart, ChartKind.representative, inv_one,
      one_mul, mul_one]
    have hr (places) (y : KPCuspGenuineMonodromy.SymmetricSpace F) :
        labeledA places (labeledAInv places y) = y := by
      funext k
      simp [labeledA, labeledAInv]
    rw [hr]
    change KPContSectorPhaseComponentCharts.complexProjectiveEmbedding F
      (γ.val.1.val : KPCuspArithmetic.PGL2 F) • labeledA (placeEquiv F ζ hζ) x ∈
        A.larger.neighborhood at hm
    rw [KPContSectorPhaseComponentCharts.complexProjectiveEmbedding_smul] at hm
    exact hm

instance gammaMulAction : MulAction (Gamma A) (KPContCotangentActualOverlap.M F) where
  smul γ x := (isotropyArrow A γ).psi x
  one_smul := by
    intro x
    change (identity (isotropyChart A)).psi x = x
    rw [KPContCotangentActualGroupoidIdentities.identity_psi]
    rfl
  mul_smul := by
    intro γ δ x
    change (comp (isotropyArrow A γ) (isotropyArrow A δ)).psi x =
      (isotropyArrow A γ).psi ((isotropyArrow A δ).psi x)
    rw [KPContCotangentActualGroupoidIdentities.comp_psi]
    rfl

 theorem T_same_labels (e f : Arrow a b) (hγ : e.gamma = f.gamma)
    (hroot : e.root = f.root) (x : KPContCotangentActualOverlap.M F) (he : x ∈ e.domain) (hf : x ∈ f.domain) :
    T e x he = T f x hf := by
  apply LinearIsometryEquiv.ext
  intro v
  change twistedOperator e x v = twistedOperator f x v
  simp only [twistedOperator, Arrow.phase, Arrow.psi, Q, hγ, hroot]

def stabilizerRepresentation (x : KPContCotangentActualOverlap.M F) (hx : x ∈ (isotropyChart A).omega) :
    MulAction.stabilizer (Gamma A) x →* (E F ≃ₗᵢ[ℂ] E F) where
  toFun γ := T (isotropyArrow A γ.val) x hx
  map_one' := by
    change T (isotropyArrow A 1) x hx = LinearIsometryEquiv.refl ℂ (E F)
    exact (T_same_labels (isotropyArrow A 1) (identity (isotropyChart A))
      rfl rfl x hx hx).trans (T_identity _ x hx)
  map_mul' := by
    intro γ δ
    change T (isotropyArrow A (γ.val * δ.val)) x hx =
      (T (isotropyArrow A δ.val) x hx).trans (T (isotropyArrow A γ.val) x hx)
    have hδ : (isotropyArrow A δ.val).psi x = x := δ.property
    have htarget : (isotropyArrow A δ.val).psi x ∈ (isotropyArrow A γ.val).domain := by
      change (isotropyArrow A δ.val).psi x ∈ (isotropyChart A).omega
      rw [hδ]
      exact hx
    have hc := T_comp (isotropyArrow A γ.val) (isotropyArrow A δ.val) x hx htarget
    have hs := T_same_labels (isotropyArrow A (γ.val * δ.val))
      (comp (isotropyArrow A γ.val) (isotropyArrow A δ.val)) rfl rfl x hx ⟨hx, htarget⟩
    exact hs.trans (by simpa only [hδ] using hc)

def Fixed (x : KPContCotangentActualOverlap.M F) (hx : x ∈ (isotropyChart A).omega) : Submodule ℂ (E F) :=
  ⨅ γ : MulAction.stabilizer (Gamma A) x,
    LinearMap.ker ((T (isotropyArrow A γ.val) x hx).toLinearEquiv.toLinearMap -
      LinearMap.id)

theorem mem_Fixed_iff (x : KPContCotangentActualOverlap.M F) (hx : x ∈ (isotropyChart A).omega) (v : E F) :
    v ∈ Fixed A x hx ↔ ∀ γ : Gamma A, (gammaMulAction A).smul γ x = x →
      T (isotropyArrow A γ) x hx v = v := by
  simp only [Fixed, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
  constructor
  · intro h γ hγ
    exact h ⟨γ, hγ⟩
  · intro h γ
    exact h γ.val γ.property

def EquivariantTensorField (W : KPContCotangentActualOverlap.M F → E F) : Prop :=
  ∀ (γ : Gamma A) (x : KPContCotangentActualOverlap.M F) (hx : x ∈ (isotropyChart A).omega),
    W ((gammaMulAction A).smul γ x) = T (isotropyArrow A γ) x hx (W x)

theorem equivariant_mem_Fixed (W : KPContCotangentActualOverlap.M F → E F) (hW : EquivariantTensorField A W)
    (x : KPContCotangentActualOverlap.M F) (hx : x ∈ (isotropyChart A).omega) :
    W x ∈ Fixed A x hx := by
  rw [mem_Fixed_iff]
  intro γ hγ
  simpa [hγ] using (hW γ x hx).symm

theorem Fixed_eq_bot_of_central_phase (ε : rootsOfUnity 3 F)
    (hε : KPCuspGenuineMonodromy.central F ζ hζ ε ∈ U.toOpenSubgroup)
    (hχ : (KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ) ≠ 1)
    (x : KPContCotangentActualOverlap.M F) (hx : x ∈ (isotropyChart A).omega) :
    Fixed A x hx = ⊥ := by
  apply eq_bot_iff.mpr
  intro v hv
  rw [Submodule.mem_bot]
  let γ : Gamma A := ⟨(1, ε), central_label_mem A ε hε⟩
  have hγ : (isotropyArrow A γ).psi = id := by
    change (identity (isotropyChart A)).psi = id
    exact KPContCotangentActualGroupoidIdentities.identity_psi _
  have hfix := (mem_Fixed_iff A x hx v).mp hv γ
    (show (gammaMulAction A).smul γ x = x from congrFun hγ x)
  change twistedOperator (isotropyArrow A γ) x v = v at hfix
  have hQ : Q (isotropyArrow A γ) x = ContinuousLinearMap.id ℝ (V F) := by
    ext w k
    simp [Q, hγ, CotangentLogCoframe.H]
  have hphase : (isotropyArrow A γ).phase x = (KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ) := by
    change (KPCuspGenuineMonodromy.chi F ζ hζ (1 * ε * 1⁻¹) : ℂ) = _
    simp
  simp only [twistedOperator, hQ, hphase, operatorComplexification_id,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply] at hfix
  have hz : ((KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ) - 1) • v = 0 := by
    rw [sub_smul, one_smul, hfix, sub_self]
  exact (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hχ)

end DedekindZetaZeroFree.KPContCotangentActualGenuineTwistIsotropy

namespace DedekindZetaZeroFree

open KPContCotangentActualOverlap KPContCotangentActualGenuineTwistIsotropy
open KPContCotangentRealOrthogonalComplexification
open KPContActualCotangentCountableShrinking

theorem kp_cont_cotangent_actual_genuine_twist_isotropy
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ)) (hμG : μG.IsHaarMeasure)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (hR : R.adelicHaar = μG)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H) :
    (∀ (i : Fin (H.atlas U).componentCount)
      (a b : LiftedChart (F := F) (ζ := ζ) (hζ := hζ)
        (U := U) (R := R) (P := P) (H := H) i) (ψ : Arrow a b),
      ContDiffOn ℝ (⊤ : ℕ∞) (Q ψ) ψ.domain ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (twistedOperator ψ) ψ.domain ∧
      ∀ (x : KPContCotangentActualOverlap.M F) (hx : x ∈ ψ.domain),
        (q ψ x hx).toContinuousLinearEquiv.toContinuousLinearMap = Q ψ x ∧
        (T ψ x hx).toContinuousLinearEquiv.toContinuousLinearMap = twistedOperator ψ x ∧
        (∀ v : E F, T ψ x hx v = ψ.phase x •
          orthogonalComplexification (Fin (d F) × Fin 3) (q ψ x hx) v) ∧
        (∀ v w : E F, inner ℂ (T ψ x hx v) (T ψ x hx w) = inner ℂ v w) ∧
        (B ψ x).transpose * B ψ x = 1 ∧
        B ψ x * (B ψ x).transpose = 1 ∧
        ((B ψ x).transpose)⁻¹ = B ψ x ∧
        (∀ (v : V F) (u : KPContCotangentActualOverlap.M F),
          inner ℝ (q ψ x hx v)
              (CotangentLogCoframe.C (d F) (ψ.psi x) (fderiv ℝ ψ.psi x u)) =
            inner ℝ v (CotangentLogCoframe.C (d F) x u))) ∧
    (∀ (i : Fin (H.atlas U).componentCount)
      (a : LiftedChart (F := F) (ζ := ζ) (hζ := hζ)
        (U := U) (R := R) (P := P) (H := H) i)
      (x : KPContCotangentActualOverlap.M F) (hx : x ∈ a.omega),
      q (identity a) x hx = LinearIsometryEquiv.refl ℝ (V F) ∧
      T (identity a) x hx = LinearIsometryEquiv.refl ℂ (E F)) ∧
    (∀ (i : Fin (H.atlas U).componentCount)
      (a b c : LiftedChart (F := F) (ζ := ζ) (hζ := hζ)
        (U := U) (R := R) (P := P) (H := H) i)
      (θ : Arrow b c) (ψ : Arrow a b) (x : KPContCotangentActualOverlap.M F)
      (hx : x ∈ ψ.domain) (hθ : ψ.psi x ∈ θ.domain),
      Q (comp θ ψ) x = (Q θ (ψ.psi x)).comp (Q ψ x) ∧
      T (comp θ ψ) x ⟨hx, hθ⟩ = (T ψ x hx).trans (T θ (ψ.psi x) hθ)) ∧
    (∀ (A : ShrunkChart F ζ hζ U R P H),
      Finite (Gamma A) ∧
      (∀ (ε : rootsOfUnity 3 F),
        KPCuspGenuineMonodromy.central F ζ hζ ε ∈ U.toOpenSubgroup →
          (1, ε) ∈ liftedIsotropy A) ∧
      ∀ (x : KPContCotangentActualOverlap.M F) (hx : x ∈ (isotropyChart A).omega),
        (∀ γ : MulAction.stabilizer (Gamma A) x,
          stabilizerRepresentation A x hx γ = T (isotropyArrow A γ.val) x hx) ∧
        (∀ v : E F, v ∈ Fixed A x hx ↔ ∀ γ : Gamma A,
          (gammaMulAction A).smul γ x = x → T (isotropyArrow A γ) x hx v = v) ∧
        (∀ W : KPContCotangentActualOverlap.M F → E F, EquivariantTensorField A W → W x ∈ Fixed A x hx) ∧
        (∀ (ε : rootsOfUnity 3 F),
          KPCuspGenuineMonodromy.central F ζ hζ ε ∈ U.toOpenSubgroup →
          (KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ) ≠ 1 → Fixed A x hx = ⊥)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i a b ψ
    refine ⟨(smooth_operators ψ).1, (smooth_operators ψ).2, ?_⟩
    intro x hx
    obtain ⟨hl, hr, hi⟩ := inverse_transpose ψ x hx
    exact ⟨q_toContinuousLinearMap ψ x hx, T_toContinuousLinearMap ψ x hx,
      T_apply ψ x hx, T_inner ψ x hx, hl, hr, hi, covector_evaluation ψ x hx⟩
  · intro i a x hx
    exact ⟨q_identity a x hx, T_identity a x hx⟩
  · intro i a b c θ ψ x hx hθ
    exact ⟨Q_comp θ ψ x hx hθ, T_comp θ ψ x hx hθ⟩
  · intro A
    refine ⟨finite_Gamma A, central_label_mem A, ?_⟩
    intro x hx
    exact ⟨fun _ => rfl, mem_Fixed_iff A x hx,
      fun W hW => equivariant_mem_Fixed A W hW x hx,
      fun ε hε hχ => Fixed_eq_bot_of_central_phase A ε hε hχ x hx⟩

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Cubic.OrbifoldCharts.RationalOverlapBranches
section






noncomputable section
open scoped Classical NumberField
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContCotangentOverlapRationalBranches

open KPContActualCotangentCountableShrinking KPContCotangentActualOverlap
open KPContCotangentActualGenuineTwistIsotropy

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}

def omega (a : ShrunkChart F ζ hζ U R P H) : Set (KPContCotangentActualOverlap.M F) :=
  labeledA (placeEquiv F ζ hζ) ⁻¹' a.domain

def q (a : ShrunkChart F ζ hζ U R P H) (x : KPContCotangentActualOverlap.M F) :
    KPFiniteCuspAtlas.rawXU F ζ hζ U :=
  KPFiniteCuspAtlas.componentMap F ζ hζ U ((H.atlas U).representative a.component)
    (KPCuspSiegel.projection F
      (KPContSectorPhaseComponentCharts.Component F ζ hζ U R P H a.component)
      (labeledA (placeEquiv F ζ hζ) x))

def targetChart (a b : ShrunkChart F ζ hζ U R P H)
    (h : a.component = b.component) :
    LiftedChart (F := F) (ζ := ζ) (hζ := hζ)
      (U := U) (R := R) (P := P) (H := H) a.component :=
  h.symm ▸ isotropyChart b

structure ActualBranch (a b : ShrunkChart F ζ hζ U R P H) where
  component_eq : a.component = b.component
  arrow : Arrow (isotropyChart a) (targetChart a b component_eq)
  source_shrinking : arrow.domain ⊆ omega a
  target_shrinking : Set.MapsTo arrow.psi arrow.domain (omega b)
  target_larger : Set.MapsTo arrow.psi arrow.domain (isotropyChart b).omega

abbrev Branch (a b : ShrunkChart F ζ hζ U R P H) := Option (ActualBranch a b)

namespace Branch

variable {a b : ShrunkChart F ζ hζ U R P H}

def domain : Branch a b → Set (KPContCotangentActualOverlap.M F)
  | none => ∅
  | some e => e.arrow.domain

def psi : Branch a b → KPContCotangentActualOverlap.M F → KPContCotangentActualOverlap.M F
  | none => id
  | some e => e.arrow.psi

def inverse : Branch a b → KPContCotangentActualOverlap.M F → KPContCotangentActualOverlap.M F
  | none => id
  | some e => coordinateMap (targetChart a b e.component_eq) (isotropyChart a)
      e.arrow.gamma⁻¹

def targetDomain (e : Branch a b) : Set (KPContCotangentActualOverlap.M F) := e.psi '' e.domain

def transport : (e : Branch a b) → (x : KPContCotangentActualOverlap.M F) → x ∈ e.domain → E F ≃ₗᵢ[ℂ] E F
  | none, _, hx => False.elim hx
  | some e, x, hx => T e.arrow x hx

theorem target_mem (e : Branch a b) (x : KPContCotangentActualOverlap.M F) (hx : x ∈ e.domain) :
    e.psi x ∈ (isotropyChart b).omega := by
  cases e with
  | none => exact False.elim hx
  | some e => exact e.target_larger hx

structure Properties (e : Branch a b) : Prop where
  source_open : IsOpen e.domain
  target_open : IsOpen e.targetDomain
  source_subset : e.domain ⊆ omega a
  target_subset : e.targetDomain ⊆ omega b
  inverse_target : Set.MapsTo e.inverse e.targetDomain e.domain
  left_inverse : ∀ x ∈ e.domain, e.inverse (e.psi x) = x
  right_inverse : ∀ x ∈ e.targetDomain, e.psi (e.inverse x) = x
  smooth : ContDiffOn ℝ (⊤ : ℕ∞) e.psi e.domain
  inverse_smooth : ContDiffOn ℝ (⊤ : ℕ∞) e.inverse e.targetDomain
  quotient_compatibility : ∀ x ∈ e.domain, q b (e.psi x) = q a x

end Branch

structure Enumeration (a b : ShrunkChart F ζ hζ U R P H) where
  branch : ℕ → Branch a b
  properties : ∀ k, (branch k).Properties
  covers : (⋃ k, (branch k).domain) =
    {x | x ∈ omega a ∧ q a x ∈ b.baseDomain}
  local_comparison : ∀ (k l : ℕ) (x : KPContCotangentActualOverlap.M F),
    x ∈ (branch k).domain ∩ (branch l).domain →
    ∃ (γ : Gamma b) (V : Set (KPContCotangentActualOverlap.M F)),
      IsOpen V ∧ x ∈ V ∧ V ⊆ (branch k).domain ∩ (branch l).domain ∧
      ∀ (y : KPContCotangentActualOverlap.M F) (hy : y ∈ V),
        ∃ (hk : y ∈ (branch k).domain) (hl : y ∈ (branch l).domain),
          (branch l).psi y = (isotropyArrow b γ).psi ((branch k).psi y) ∧
          (branch l).transport y hl = ((branch k).transport y hk).trans
            (T (isotropyArrow b γ) ((branch k).psi y) ((branch k).target_mem y hk))

open scoped ContDiff

open Branch
private theorem component_countable (i : Fin (H.atlas U).componentCount) :
    Countable (KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative i)) := by
  letI : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  letI : Countable (Matrix (Fin 2) (Fin 2) F) := by change Countable (Fin 2 → Fin 2 → F); infer_instance
  letI : Countable (Matrix.GeneralLinearGroup (Fin 2) F) := Units.val_injective.countable
  letI : Countable (KPCuspArithmetic.PGL2 F) := Matrix.ProjGenLinGroup.mk_surjective.countable
  infer_instance
private theorem la (x : KPCuspGenuineMonodromy.SymmetricSpace F) :
    labeledA (placeEquiv F ζ hζ) (labeledAInv (placeEquiv F ζ hζ) x) = x := by
  funext k
  simp [labeledA, labeledAInv]
private theorem al (x : KPContCotangentActualOverlap.M F) :
    labeledAInv (placeEquiv F ζ hζ) (labeledA (placeEquiv F ζ hζ) x) = x := by
  simp [labeledA, labeledAInv]
 def coord (g : KPCuspArithmetic.PGL2 F) (x : KPContCotangentActualOverlap.M F) :=
  labeledAInv (placeEquiv F ζ hζ) (g • labeledA (placeEquiv F ζ hζ) x)
local notation "cmap" => coord (ζ:=ζ) (hζ:=hζ)
 theorem coord_mul (g h : KPCuspArithmetic.PGL2 F) (x : KPContCotangentActualOverlap.M F) :
    cmap (g*h) x = cmap g (cmap h x) := by
  simp [coord, la, mul_smul]
 theorem coord_one (x : KPContCotangentActualOverlap.M F) : cmap (1 : KPCuspArithmetic.PGL2 F) x = x := by
  simp [coord, al]
 theorem coord_continuous (g : KPCuspArithmetic.PGL2 F) : Continuous (coord (ζ:=ζ) (hζ:=hζ) g) := by
  apply (CotangentLogCoframe.A (d F)).symm.continuous.comp
  apply continuous_pi
  intro k
  exact (continuous_apply _).comp ((KPCuspSiegel.continuous_action F g).comp (by
    apply continuous_pi
    intro k
    exact (continuous_apply _).comp (CotangentLogCoframe.A (d F)).continuous))
 theorem chart_coord (a b : ShrunkChart F ζ hζ U R P H)
    (h : a.component = b.component)
    (g : KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative a.component)) :
    coordinateMap (isotropyChart a) (targetChart a b h) g = cmap g.val := by
  rcases a with ⟨i,ca,oa,da,dao,dac,das,dai⟩
  rcases b with ⟨j,cb,ob,db,dbo,dbc,dbs,dbi⟩
  dsimp at h
  subst j
  funext x
  simp [coordinateMap, isotropyChart, targetChart, ChartKind.representative, coord]
 theorem chart_omega (a b : ShrunkChart F ζ hζ U R P H)
    (h : a.component = b.component) :
    (targetChart a b h).omega = (isotropyChart b).omega := by
  rcases a with ⟨i,ca,oa,da,dao,dac,das,dai⟩
  rcases b with ⟨j,cb,ob,db,dbo,dbc,dbs,dbi⟩
  dsimp at h
  subst j
  rfl
 theorem omega_open (a : ShrunkChart F ζ hζ U R P H) : IsOpen (omega a) := by
  apply a.domain_open.preimage
  apply continuous_pi
  intro k
  exact (continuous_apply _).comp (CotangentLogCoframe.A (d F)).continuous
 theorem omega_subset (a : ShrunkChart F ζ hζ U R P H) :
    omega a ⊆ (isotropyChart a).omega := by
  intro x hx
  exact a.closure_subset (subset_closure hx)
 def make (a b : ShrunkChart F ζ hζ U R P H) (h : a.component = b.component)
    (g : KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative a.component)) :
    ActualBranch a b := by
  let he := KPCuspGenuineMonodromy.finiteComparison_exists F ζ hζ U _ g
  let r := he.choose
  let u := he.choose_spec.choose
  have hu := he.choose_spec.choose_spec
  have ht : Set.MapsTo (coordinateMap (isotropyChart a) (targetChart a b h) g)
      (omega a ∩ cmap g.val ⁻¹' omega b) (isotropyChart b).omega := by
    rw [chart_coord a b h g]
    exact fun _ hx => omega_subset b hx.2
  exact {
    component_eq := h
    arrow := {
      gamma := g, root := r⁻¹, levelLift := u,
      finite_comparison := by simpa only [inv_inv] using hu
      domain := omega a ∩ cmap g.val ⁻¹' omega b
      isOpen_domain := (omega_open a).inter ((omega_open b).preimage (coord_continuous g.val))
      source := fun _ hx => omega_subset a hx.1
      target := by rw [chart_omega a b h]; exact ht }
    source_shrinking := fun _ hx => hx.1
    target_shrinking := by
      change Set.MapsTo (coordinateMap (isotropyChart a) (targetChart a b h) g)
        (omega a ∩ cmap g.val ⁻¹' omega b) (omega b)
      rw [chart_coord a b h g]
      exact fun _ hx => hx.2
    target_larger := ht }
private theorem coord_smooth (g : KPCuspArithmetic.PGL2 F) :
    ContDiff ℝ (⊤ : ℕ∞) (cmap g) := by
  obtain ⟨B, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective g
  let G : Fin (d F) → Matrix.GeneralLinearGroup (Fin 2) ℂ := fun k =>
    Matrix.GeneralLinearGroup.map (KPCusp.complexPlace F ((placeEquiv F ζ hζ) k)).embedding B
  have he : cmap (Matrix.ProjGenLinGroup.mk B) =
      fun x => (CotangentLogCoframe.A (d F)).symm
        (KPArch.productAction (d F) G (CotangentLogCoframe.A (d F) x)) := by
    funext x
    simp only [coord, labeledAInv]
    congr 1
    funext k
    change KPCuspSiegel.action F (Matrix.ProjGenLinGroup.mk B) (labeledA (placeEquiv F ζ hζ) x) ((placeEquiv F ζ hζ) k) = _
    rw [KPCuspSiegel.action_mk]
    simp [labeledA, KPCuspSiegel.glAction, KPArch.productAction, G]
  rw [he]
  exact (CotangentLogCoframe.A (d F)).symm.contDiff.comp
    (((KPArch.productAction_contDiff (d F) G).of_le
      (show (⊤ : ℕ∞) ≤ (⊤ : ℕ∞ω) from le_top)).comp (CotangentLogCoframe.A (d F)).contDiff)
 def coordHomeo (g : KPCuspArithmetic.PGL2 F) : KPContCotangentActualOverlap.M F ≃ₜ KPContCotangentActualOverlap.M F where
  toFun := cmap g
  invFun := cmap g⁻¹
  left_inv := by intro x; rw [← coord_mul, inv_mul_cancel, coord_one]
  right_inv := by intro x; rw [← coord_mul, mul_inv_cancel, coord_one]
  continuous_toFun := coord_continuous g
  continuous_invFun := coord_continuous g⁻¹
private theorem q_coord (a b : ShrunkChart F ζ hζ U R P H)
    (h : a.component = b.component)
    (g : KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative a.component))
    (x : KPContCotangentActualOverlap.M F) : q b (cmap g.val x) = q a x := by
  rcases a with ⟨i,ca,oa,da,dao,dac,das,dai⟩
  rcases b with ⟨j,cb,ob,db,dbo,dbc,dbs,dbi⟩
  dsimp at h
  subst j
  apply congrArg (KPFiniteCuspAtlas.componentMap F ζ hζ U ((H.atlas U).representative i))
  simp only [coord, la]
  apply Quotient.sound
  exact ⟨g, rfl⟩
private theorem make_psi (a b : ShrunkChart F ζ hζ U R P H)
    (h : a.component = b.component)
    (g : KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative a.component)) :
    (make a b h g).arrow.psi = cmap g.val := chart_coord a b h g
private theorem make_inverse (a b : ShrunkChart F ζ hζ U R P H)
    (h : a.component = b.component)
    (g : KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative a.component)) :
    Branch.inverse (some (make a b h g)) = cmap g.val⁻¹ := by
  rcases a with ⟨i,ca,oa,da,dao,dac,das,dai⟩
  rcases b with ⟨j,cb,ob,db,dbo,dbc,dbs,dbi⟩
  dsimp at h
  subst j
  funext x
  simp [Branch.inverse, coordinateMap, isotropyChart, targetChart, ChartKind.representative, coord, make]
private theorem make_properties (a b : ShrunkChart F ζ hζ U R P H)
    (h : a.component = b.component)
    (g : KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative a.component)) :
    Branch.Properties (some (make a b h g)) := by
  have hp : Branch.psi (some (make a b h g)) = cmap g.val := make_psi a b h g
  have hd : Branch.domain (some (make a b h g)) = omega a ∩ cmap g.val ⁻¹' omega b := rfl
  have hi := make_inverse a b h g
  have ht : Branch.targetDomain (some (make a b h g)) =
      cmap g.val '' (omega a ∩ cmap g.val ⁻¹' omega b) := by rw [Branch.targetDomain, hp, hd]
  have hl (x : KPContCotangentActualOverlap.M F) : cmap g.val⁻¹ (cmap g.val x) = x := (coordHomeo g.val).left_inv x
  have hr (x : KPContCotangentActualOverlap.M F) : cmap g.val (cmap g.val⁻¹ x) = x := (coordHomeo g.val).right_inv x
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (make a b h g).arrow.isOpen_domain
  · rw [ht]; exact (coordHomeo g.val).isOpenMap _ (make a b h g).arrow.isOpen_domain
  · exact (make a b h g).source_shrinking
  · rintro _ ⟨x,hx,rfl⟩; exact (make a b h g).target_shrinking hx
  · rw [hi, ht, hd]; rintro _ ⟨x,hx,rfl⟩; rwa [hl]
  · rw [hi, hp]; exact fun x _ => hl x
  · rw [hi, hp]; exact fun x _ => hr x
  · rw [hp]; exact (coord_smooth g.val).contDiffOn
  · rw [hi]; exact (coord_smooth g.val⁻¹).contDiffOn
  · rw [hp]; exact fun x _ => q_coord a b h g x
private theorem overlap_component (a b : ShrunkChart F ζ hζ U R P H)
    (x : KPContCotangentActualOverlap.M F) (hx : q a x ∈ b.baseDomain) : a.component = b.component := by
  obtain ⟨y, hy⟩ := hx
  have hh : (H.atlas U).components
      ⟨b.component, KPCuspSiegel.projection F
        (KPContSectorPhaseComponentCharts.Component F ζ hζ U R P H b.component) y.val⟩ =
    (H.atlas U).components
      ⟨a.component, KPCuspSiegel.projection F
        (KPContSectorPhaseComponentCharts.Component F ζ hζ U R P H a.component)
          (labeledA (placeEquiv F ζ hζ) x)⟩ := by
    simpa only [(H.atlas U).components_formula, ShrunkChart.toBase, q] using hy
  exact (congrArg Sigma.fst ((H.atlas U).components.injective hh)).symm
private theorem overlap_iff (a b : ShrunkChart F ζ hζ U R P H)
    (h : a.component = b.component) (x : KPContCotangentActualOverlap.M F) :
    (x ∈ omega a ∧ q a x ∈ b.baseDomain) ↔
      ∃ g : KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative a.component),
        x ∈ (make a b h g).arrow.domain := by
  rcases a with ⟨i,ca,oa,da,dao,dac,das,dai⟩
  rcases b with ⟨j,cb,ob,db,dbo,dbc,dbs,dbi⟩
  dsimp at h
  subst j
  constructor
  · rintro ⟨hx, y, hy⟩
    have hi : Function.Injective (KPFiniteCuspAtlas.componentMap F ζ hζ U
        ((H.atlas U).representative i)) := by
      intro u v huv
      have he : (H.atlas U).components ⟨i,u⟩ = (H.atlas U).components ⟨i,v⟩ := by
        simpa only [(H.atlas U).components_formula] using huv
      exact eq_of_heq (Sigma.mk.inj ((H.atlas U).components.injective he)).2
    obtain ⟨g,hg⟩ := Quotient.exact (hi hy)
    change g • labeledA (placeEquiv F ζ hζ) x = y.val at hg
    refine ⟨g, hx, ?_⟩
    change labeledA (placeEquiv F ζ hζ) (cmap g.val x) ∈ db
    rw [coord, la]
    change g • labeledA (placeEquiv F ζ hζ) x ∈ db
    rw [hg]
    exact y.property
  · rintro ⟨g,hx,hg⟩
    refine ⟨hx, ⟨⟨labeledA (placeEquiv F ζ hζ) (cmap g.val x), hg⟩, ?_⟩⟩
    exact q_coord _ _ rfl g x
private theorem none_properties (a b : ShrunkChart F ζ hζ U R P H) :
    Branch.Properties (none : Branch a b) := by
  refine ⟨isOpen_empty, ?_, Set.empty_subset _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [Branch.targetDomain, Branch.psi, Branch.inverse, Branch.domain, Set.MapsTo,
    contDiffOn_empty]
private theorem central_comm (r : rootsOfUnity 3 F)
    (c : KPCuspGenuineMonodromy.FiniteCover F ζ hζ) :
    KPCuspGenuineMonodromy.central F ζ hζ r * c =
      c * KPCuspGenuineMonodromy.central F ζ hζ r := by
  apply Subtype.ext
  exact (Subgroup.mem_center_iff.mp
    (KPAdelicCoverRestrictedProduct.pglCentralInjection_central F ζ hζ ⟨r,rfl⟩) c).symm
private theorem comparison_delta {i : Fin (H.atlas U).componentCount}
    {a b : LiftedChart (F:=F) (ζ:=ζ) (hζ:=hζ) (U:=U) (R:=R) (P:=P) (H:=H) i}
    (k l : Arrow a b) :
    ∃ u : U.toOpenSubgroup,
      KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ (l.gamma * k.gamma⁻¹) *
          (H.atlas U).representative i =
        KPCuspGenuineMonodromy.central F ζ hζ (l.root * k.root⁻¹)⁻¹ *
          (H.atlas U).representative i * u.val := by
  refine ⟨l.levelLift * k.levelLift⁻¹, ?_⟩
  let f := KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ
  let c := KPCuspGenuineMonodromy.central F ζ hζ
  let t := (H.atlas U).representative i
  have hk : f k.gamma = c k.root⁻¹ * t * k.levelLift.val * t⁻¹ := by
    have hh := congrArg (fun z => z * t⁻¹) k.finite_comparison
    simpa [t, mul_assoc] using hh
  have hl : f l.gamma = c l.root⁻¹ * t * l.levelLift.val * t⁻¹ := by
    have hh := congrArg (fun z => z * t⁻¹) l.finite_comparison
    simpa [t, mul_assoc] using hh
  change f (l.gamma * k.gamma⁻¹) * t = c (l.root * k.root⁻¹)⁻¹ * t * _
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv]
  rw [hk, hl]
  simp only [mul_inv_rev, inv_inv, map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv]
  have hc (z : KPCuspGenuineMonodromy.FiniteCover F ζ hζ) : c k.root * z = z * c k.root := central_comm k.root z
  have hc2 : c k.root * (c l.root)⁻¹ = (c l.root)⁻¹ * c k.root := hc _
  change _ = c k.root * (c l.root)⁻¹ * t * (l.levelLift.val * k.levelLift.val⁻¹)
  calc
    _ = (c l.root)⁻¹ * (t * l.levelLift.val * k.levelLift.val⁻¹ * t⁻¹) * c k.root * t := by group
    _ = (c l.root)⁻¹ * c k.root * (t * l.levelLift.val * k.levelLift.val⁻¹ * t⁻¹) * t := by simpa only [mul_assoc] using congrArg (fun z => (c l.root)⁻¹ * z * t) (hc (t * l.levelLift.val * k.levelLift.val⁻¹ * t⁻¹)).symm
    _ = _ := by rw [← hc2]; group
private theorem separated (b : ShrunkChart F ζ hζ U R P H)
    (g : KPContSectorPhaseComponentCharts.Component F ζ hζ U R P H b.component)
    (x : KPCuspGenuineMonodromy.SymmetricSpace F)
    (hx : x ∈ b.domain) (hg : g • x ∈ b.domain) : g ∈ b.Isotropy := by
  open KPContSectorPhaseComponentCharts in
    let g' : ArchComponent F ζ hζ U R P H b.component :=
      ⟨complexProjectiveEmbedding F g.val, Subgroup.mem_map.mpr ⟨g.val,g.property,rfl⟩⟩
    have hh : g' ∈ MulAction.stabilizer _ b.center :=
      b.larger.separated g' ⟨g • x,
        ⟨x,b.closure_subset (subset_closure hx),complexProjectiveEmbedding_smul F g.val x⟩,
        b.closure_subset (subset_closure hg)⟩
    apply MulAction.mem_stabilizer_iff.mpr
    have ht := MulAction.mem_stabilizer_iff.mp hh
    change complexProjectiveEmbedding F g.val • b.center = b.center at ht
    rwa [complexProjectiveEmbedding_smul] at ht
private theorem T_labels {i : Fin (H.atlas U).componentCount}
    {a b : LiftedChart (F:=F) (ζ:=ζ) (hζ:=hζ) (U:=U) (R:=R) (P:=P) (H:=H) i}
    (k l : Arrow a b) (hg : k.gamma = l.gamma) (hr : k.root = l.root)
    (x : KPContCotangentActualOverlap.M F) (hk : x ∈ k.domain) (hl : x ∈ l.domain) : T k x hk = T l x hl := by
  apply LinearIsometryEquiv.ext
  intro v
  change twistedOperator k x v = twistedOperator l x v
  simp only [twistedOperator, Q, Arrow.phase, Arrow.psi, hg, hr]
private theorem make_comparison (a b : ShrunkChart F ζ hζ U R P H)
    (h : a.component = b.component)
    (g f : KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative a.component))
    (x : KPContCotangentActualOverlap.M F) (hx : x ∈ (make a b h g).arrow.domain ∩ (make a b h f).arrow.domain) :
    ∃ (γ : Gamma b) (V : Set (KPContCotangentActualOverlap.M F)),
      IsOpen V ∧ x ∈ V ∧ V ⊆ (make a b h g).arrow.domain ∩ (make a b h f).arrow.domain ∧
      ∀ (y : KPContCotangentActualOverlap.M F) (hy : y ∈ V),
        ∃ (hk : y ∈ (make a b h g).arrow.domain) (hl : y ∈ (make a b h f).arrow.domain),
          (make a b h f).arrow.psi y = (isotropyArrow b γ).psi ((make a b h g).arrow.psi y) ∧
          T (make a b h f).arrow y hl = (T (make a b h g).arrow y hk).trans
            (T (isotropyArrow b γ) ((make a b h g).arrow.psi y)
              ((make a b h g).target_larger hk)) := by
  rcases a with ⟨i,ca,oa,da,dao,dac,das,dai⟩
  rcases b with ⟨j,cb,ob,db,dbo,dbc,dbs,dbi⟩
  dsimp at h
  subst j
  let a : ShrunkChart F ζ hζ U R P H := ⟨i,ca,oa,da,dao,dac,das,dai⟩
  let b : ShrunkChart F ζ hζ U R P H := ⟨i,cb,ob,db,dbo,dbc,dbs,dbi⟩
  let k := (make a b rfl g).arrow
  let l := (make a b rfl f).arrow
  let δ := f * g⁻¹
  have hδ (y : KPContCotangentActualOverlap.M F) : cmap δ.val (cmap g.val y) = cmap f.val y := by
    rw [← coord_mul]
    congr 1
    simp [δ, mul_assoc]
  have hs : δ ∈ b.Isotropy := separated b δ
    (labeledA (placeEquiv F ζ hζ) (cmap g.val x)) hx.1.2 (by
      change δ.val • labeledA (placeEquiv F ζ hζ) (cmap g.val x) ∈ b.domain
      rw [← la (δ.val • labeledA (placeEquiv F ζ hζ) (cmap g.val x))]
      change labeledA (placeEquiv F ζ hζ) (cmap δ.val (cmap g.val x)) ∈ b.domain
      rw [hδ]
      exact hx.2.2)
  let γ : Gamma b := ⟨(⟨δ,hs⟩, l.root * k.root⁻¹), comparison_delta k l⟩
  refine ⟨γ, k.domain ∩ l.domain, k.isOpen_domain.inter l.isOpen_domain, hx,
    Set.Subset.refl _, ?_⟩
  intro y hy
  refine ⟨hy.1, hy.2, ?_, ?_⟩
  · have ht : (isotropyArrow b γ).psi = cmap δ.val := chart_coord b b rfl δ
    rw [make_psi a b rfl f, make_psi a b rfl g, ht]
    exact (hδ y).symm
  · have hc := T_comp (isotropyArrow b γ) k y hy.1 ((make a b rfl g).target_larger hy.1)
    refine Eq.trans ?_ hc
    apply T_labels
    · change f = (f * g⁻¹) * g
      group
    · change l.root = (l.root * k.root⁻¹) * k.root
      group
private theorem build (a b : ShrunkChart F ζ hζ U R P H) : Nonempty (Enumeration a b) := by
  by_cases h : a.component = b.component
  · let G := KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative a.component)
    letI : Countable G := component_countable a.component
    obtain ⟨enum, henum⟩ := exists_surjective_nat G
    refine ⟨{
      branch := fun k => some (make a b h (enum k))
      properties := fun k => make_properties a b h (enum k)
      covers := ?_
      local_comparison := ?_ }⟩
    · ext x
      simp only [Set.mem_iUnion, Set.mem_setOf_eq]
      constructor
      · rintro ⟨k,hk⟩
        exact (overlap_iff a b h x).mpr ⟨enum k,hk⟩
      · intro hx
        obtain ⟨g,hg⟩ := (overlap_iff a b h x).mp hx
        obtain ⟨k,rfl⟩ := henum g
        exact ⟨k,hg⟩
    · intro k l x hx
      exact make_comparison a b h (enum k) (enum l) x hx
  · refine ⟨{
      branch := fun _ => none
      properties := fun _ => none_properties a b
      covers := ?_
      local_comparison := ?_ }⟩
    · ext x
      simp only [Branch.domain, Set.iUnion_empty, Set.mem_empty_iff_false, Set.mem_setOf_eq,
        false_iff, not_and]
      intro _ hb
      exact h (overlap_component a b x hb)
    · intro k l x hx
      exact False.elim hx.1

theorem enumeration_exists (a b : ShrunkChart F ζ hζ U R P H) :
    Nonempty (Enumeration a b) :=
  build a b

end DedekindZetaZeroFree.KPContCotangentOverlapRationalBranches

namespace DedekindZetaZeroFree

theorem kp_cont_cotangent_overlap_rational_branches
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ)) (hμG : μG.IsHaarMeasure)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (hR : R.adelicHaar = μG)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H)
    (cover : KPContActualCotangentCountableShrinking.CountableCover F ζ hζ U R P H)
    (a : KPContActualCotangentCountableShrinking.ShrunkChart F ζ hζ U R P H)
    (ha : a.Properties) (n : ℕ) :
    Nonempty (KPContCotangentOverlapRationalBranches.Enumeration a (cover.chart n)) := by
  exact KPContCotangentOverlapRationalBranches.build a (cover.chart n)

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Cubic.OrbifoldCharts.OverlapMeasureNonsingularity
section






noncomputable section
open scoped Classical NumberField ENNReal
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContCotangentOverlapNullEquivalence

open KPContActualCotangentCountableShrinking KPContCotangentActualOverlap
open KPContCotangentOverlapRationalBranches

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}

def liftedMeasure (a : ShrunkChart F ζ hζ U R P H) : Measure (KPContCotangentActualOverlap.M F) :=
  Measure.map (fun y : a.domain => labeledAInv (placeEquiv F ζ hζ) y.val)
    a.liftedMeasure

variable {a b : ShrunkChart F ζ hζ U R P H}

def forward (e : Branch a b) : e.domain → e.targetDomain :=
  fun x => ⟨e.psi x.val, Set.mem_image_of_mem e.psi x.property⟩

def backward (e : Branch a b) (he : e.Properties) : e.targetDomain → e.domain :=
  fun x => ⟨e.inverse x.val, he.inverse_target x.property⟩

structure NullEquivalence (e : Branch a b) (he : e.Properties) : Prop where
  forward_quasiMeasurePreserving :
    MeasureTheory.QuasiMeasurePreserving (forward e)
      (Measure.comap (Subtype.val : e.domain → KPContCotangentActualOverlap.M F)
        ((liftedMeasure a).restrict e.domain))
      (Measure.comap (Subtype.val : e.targetDomain → KPContCotangentActualOverlap.M F)
        ((liftedMeasure b).restrict e.targetDomain))
  backward_quasiMeasurePreserving :
    MeasureTheory.QuasiMeasurePreserving (backward e he)
      (Measure.comap (Subtype.val : e.targetDomain → KPContCotangentActualOverlap.M F)
        ((liftedMeasure b).restrict e.targetDomain))
      (Measure.comap (Subtype.val : e.domain → KPContCotangentActualOverlap.M F)
        ((liftedMeasure a).restrict e.domain))
  image_null_iff : ∀ (S : Set (KPContCotangentActualOverlap.M F)), S ⊆ e.domain →
    ((liftedMeasure a).restrict e.domain) S = 0 ↔
      ((liftedMeasure b).restrict e.targetDomain) (e.psi '' S) = 0
  preimage_null_iff : ∀ (Z : Set (KPContCotangentActualOverlap.M F)), Z ⊆ e.targetDomain →
    ((liftedMeasure b).restrict e.targetDomain) Z = 0 ↔
      ((liftedMeasure a).restrict e.domain) (e.psi ⁻¹' Z) = 0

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
    liftedMeasure a =
      ((H.disintegration U).componentWeight a.component / (Nat.card a.Isotropy : ℝ≥0∞)) •
        (coordinateMeasure (F := F) (ζ := ζ) (hζ := hζ)).restrict (omega a) := by
  let c := coordHomeomorph (F := F) (ζ := ζ) (hζ := hζ)
  rw [liftedMeasure, ShrunkChart.liftedMeasure, Measure.map_smul]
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

private theorem lifted_equivalent (a : ShrunkChart F ζ hζ U R P H) :
    liftedMeasure a ≪ (coordinateMeasure (F := F) (ζ := ζ) (hζ := hζ)).restrict (omega a) ∧
    (coordinateMeasure (F := F) (ζ := ζ) (hζ := hζ)).restrict (omega a) ≪ liftedMeasure a := by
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
      (targetChart a b h).places = placeEquiv F ζ hζ := by
  exact cast_fields h.symm (KPContCotangentActualGenuineTwistIsotropy.isotropyChart b)

private theorem branch_quasi (e : Branch a b) :
    MeasureTheory.QuasiMeasurePreserving e.psi
      (coordinateMeasure (F := F) (ζ := ζ) (hζ := hζ))
      (coordinateMeasure (F := F) (ζ := ζ) (hζ := hζ)) ∧
    MeasureTheory.QuasiMeasurePreserving e.inverse
      (coordinateMeasure (F := F) (ζ := ζ) (hζ := hζ))
      (coordinateMeasure (F := F) (ζ := ζ) (hζ := hζ)) := by
  cases e with
  | none => exact ⟨MeasureTheory.QuasiMeasurePreserving.id _, MeasureTheory.QuasiMeasurePreserving.id _⟩
  | some e =>
    have ht := target_chart_fields a b e.component_eq
    constructor
    · convert (rational_preserving (F := F) (ζ := ζ) (hζ := hζ)
        (e.arrow.gamma : KPCuspArithmetic.PGL2 F)).quasiMeasurePreserving using 1
      funext x
      change labeledAInv (targetChart a b e.component_eq).places
        (((targetChart a b e.component_eq).kind.representative⁻¹ *
          (e.arrow.gamma : KPCuspArithmetic.PGL2 F) * 1) •
            labeledA (placeEquiv F ζ hζ) x) = _
      rw [ht.1, ht.2]
      simp only [inv_one, one_mul, mul_one]
    · convert (rational_preserving (F := F) (ζ := ζ) (hζ := hζ)
        (e.arrow.gamma⁻¹ : KPCuspArithmetic.PGL2 F)).quasiMeasurePreserving using 1
      funext x
      change labeledAInv (placeEquiv F ζ hζ)
        ((1⁻¹ * (e.arrow.gamma⁻¹ : KPCuspArithmetic.PGL2 F) *
          (targetChart a b e.component_eq).kind.representative) •
            labeledA (targetChart a b e.component_eq).places x) = _
      rw [ht.1, ht.2]
      simp only [inv_one, one_mul, mul_one, Subgroup.coe_inv]

private theorem ambient_quasi (e : Branch a b) (he : e.Properties) :
    MeasureTheory.QuasiMeasurePreserving e.psi
      ((liftedMeasure a).restrict e.domain) ((liftedMeasure b).restrict e.targetDomain) ∧
    MeasureTheory.QuasiMeasurePreserving e.inverse
      ((liftedMeasure b).restrict e.targetDomain) ((liftedMeasure a).restrict e.domain) := by
  have ha := lifted_equivalent a
  have hb := lifted_equivalent b
  have har := ha.1.restrict e.domain
  have ha'r := ha.2.restrict e.domain
  have hbr := hb.1.restrict e.targetDomain
  have hb'r := hb.2.restrict e.targetDomain
  rw [Measure.restrict_restrict_of_subset he.source_subset] at har ha'r
  rw [Measure.restrict_restrict_of_subset he.target_subset] at hbr hb'r
  have hf := (branch_quasi e).1.restrict (Set.mapsTo_image e.psi e.domain)
  have hg := (branch_quasi e).2.restrict he.inverse_target
  exact ⟨(hf.mono_left har).mono_right hb'r, (hg.mono_left hbr).mono_right ha'r⟩

private theorem subtype_quasi (s t : Set (KPContCotangentActualOverlap.M F)) (hs : MeasurableSet s)
    (ht : MeasurableSet t) (μ ν : Measure (KPContCotangentActualOverlap.M F)) (f : KPContCotangentActualOverlap.M F → KPContCotangentActualOverlap.M F)
    (hq : MeasureTheory.QuasiMeasurePreserving f μ ν) (hf : Set.MapsTo f s t) :
    MeasureTheory.QuasiMeasurePreserving (fun x : s => (⟨f x.val, hf x.property⟩ : t))
      (Measure.comap (Subtype.val : s → KPContCotangentActualOverlap.M F) μ)
      (Measure.comap (Subtype.val : t → KPContCotangentActualOverlap.M F) ν) := by
  let g := fun x : s => (⟨f x.val, hf x.property⟩ : t)
  have hf' : AEMeasurable (f ∘ (Subtype.val : s → KPContCotangentActualOverlap.M F))
      (Measure.comap Subtype.val μ) :=
    (aemeasurable_restrict_iff_comap_subtype hs).mp hq.aemeasurable.restrict
  have hg : AEMeasurable g (Measure.comap Subtype.val μ) :=
    (MeasurableEmbedding.subtype_coe ht).aemeasurable_comp_iff.mp hf'
  refine ⟨hg, Measure.AbsolutelyContinuous.mk ?_⟩
  intro Z hZ hnull
  rw [(MeasurableEmbedding.subtype_coe ht).comap_apply] at hnull
  rw [Measure.map_apply_of_aemeasurable hg hZ, (MeasurableEmbedding.subtype_coe hs).comap_apply]
  apply measure_mono_null _ (hq.preimage_null hnull)
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨g x, hx, rfl⟩

private theorem image_null (e : Branch a b) (he : e.Properties)
    (S : Set (KPContCotangentActualOverlap.M F)) (hS : S ⊆ e.domain) :
    ((liftedMeasure a).restrict e.domain) S = 0 ↔
      ((liftedMeasure b).restrict e.targetDomain) (e.psi '' S) = 0 := by
  have hq := ambient_quasi e he
  constructor
  · intro hnull
    apply measure_mono_null _ (hq.2.preimage_null hnull)
    rintro _ ⟨x, hx, rfl⟩
    simpa only [Set.mem_preimage, he.left_inverse x (hS hx)] using hx
  · intro hnull
    exact measure_mono_null (Set.subset_preimage_image e.psi S) (hq.1.preimage_null hnull)

private theorem preimage_null (e : Branch a b) (he : e.Properties)
    (Z : Set (KPContCotangentActualOverlap.M F)) (hZ : Z ⊆ e.targetDomain) :
    ((liftedMeasure b).restrict e.targetDomain) Z = 0 ↔
      ((liftedMeasure a).restrict e.domain) (e.psi ⁻¹' Z) = 0 := by
  have hq := ambient_quasi e he
  constructor
  · exact hq.1.preimage_null
  · intro hnull
    apply measure_mono_null _ (hq.2.preimage_null hnull)
    intro x hx
    simpa only [Set.mem_preimage, he.right_inverse x (hZ hx)] using hx

theorem actual_nonsingularity (e : Branch a b) (he : e.Properties) :
    MeasureTheory.QuasiMeasurePreserving (forward e)
      (Measure.comap (Subtype.val : e.domain → KPContCotangentActualOverlap.M F) ((liftedMeasure a).restrict e.domain))
      (Measure.comap (Subtype.val : e.targetDomain → KPContCotangentActualOverlap.M F) ((liftedMeasure b).restrict e.targetDomain)) ∧
    MeasureTheory.QuasiMeasurePreserving (backward e he)
      (Measure.comap (Subtype.val : e.targetDomain → KPContCotangentActualOverlap.M F) ((liftedMeasure b).restrict e.targetDomain))
      (Measure.comap (Subtype.val : e.domain → KPContCotangentActualOverlap.M F) ((liftedMeasure a).restrict e.domain)) ∧
    (∀ S : Set (KPContCotangentActualOverlap.M F), S ⊆ e.domain →
      (((liftedMeasure a).restrict e.domain) S = 0 ↔
        ((liftedMeasure b).restrict e.targetDomain) (e.psi '' S) = 0)) ∧
    (∀ Z : Set (KPContCotangentActualOverlap.M F), Z ⊆ e.targetDomain →
      (((liftedMeasure b).restrict e.targetDomain) Z = 0 ↔
        ((liftedMeasure a).restrict e.domain) (e.psi ⁻¹' Z) = 0)) := by
  have hq := ambient_quasi e he
  refine ⟨?_, ?_, image_null e he, preimage_null e he⟩
  · exact subtype_quasi _ _ he.source_open.measurableSet he.target_open.measurableSet
      _ _ _ hq.1 (Set.mapsTo_image e.psi e.domain)
  · exact subtype_quasi _ _ he.target_open.measurableSet he.source_open.measurableSet
      _ _ _ hq.2 he.inverse_target

end DedekindZetaZeroFree.KPContCotangentOverlapNullEquivalence

namespace DedekindZetaZeroFree

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.Cotangent.OverlapNullEquivalence
section






noncomputable section
open scoped Classical NumberField ENNReal
open MeasureTheory Topology
namespace DedekindZetaZeroFree.KPContCotangentCorrectedNullEquivalence
open KPContActualCotangentCountableShrinking KPContCotangentActualOverlap
open KPContCotangentOverlapRationalBranches KPContCotangentOverlapNullEquivalence
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}
variable {a b : ShrunkChart F ζ hζ U R P H}
structure NullEquivalence2 (e : Branch a b) (he : e.Properties) : Prop where
  forward_quasiMeasurePreserving : MeasureTheory.QuasiMeasurePreserving (forward e)
    (Measure.comap (Subtype.val : e.domain → KPContCotangentActualOverlap.M F) ((liftedMeasure a).restrict e.domain))
    (Measure.comap (Subtype.val : e.targetDomain → KPContCotangentActualOverlap.M F) ((liftedMeasure b).restrict e.targetDomain))
  backward_quasiMeasurePreserving : MeasureTheory.QuasiMeasurePreserving (backward e he)
    (Measure.comap (Subtype.val : e.targetDomain → KPContCotangentActualOverlap.M F) ((liftedMeasure b).restrict e.targetDomain))
    (Measure.comap (Subtype.val : e.domain → KPContCotangentActualOverlap.M F) ((liftedMeasure a).restrict e.domain))
  image_null_iff : ∀ S : Set (KPContCotangentActualOverlap.M F), S ⊆ e.domain →
    (((liftedMeasure a).restrict e.domain) S = 0 ↔
      ((liftedMeasure b).restrict e.targetDomain) (e.psi '' S) = 0)
  preimage_null_iff : ∀ Z : Set (KPContCotangentActualOverlap.M F), Z ⊆ e.targetDomain →
    (((liftedMeasure b).restrict e.targetDomain) Z = 0 ↔
      ((liftedMeasure a).restrict e.domain) (e.psi ⁻¹' Z) = 0)
theorem actual_nullEquivalence2 (e : Branch a b) (he : e.Properties) : NullEquivalence2 e he := by
  obtain ⟨hf,hb,hi,hp⟩ := actual_nonsingularity e he
  exact ⟨hf,hb,hi,hp⟩
structure NonsingularEnumeration2 (a b : ShrunkChart F ζ hζ U R P H)
    extends Enumeration a b where
  nonsingular : ∀ k, NullEquivalence2 (branch k) (properties k)
def withNonsingularity2 (e : Enumeration a b) : NonsingularEnumeration2 a b where
  toEnumeration := e
  nonsingular := fun k => actual_nullEquivalence2 (e.branch k) (e.properties k)
end DedekindZetaZeroFree.KPContCotangentCorrectedNullEquivalence

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.Cotangent.BorelOverlapDescent
section







noncomputable section
open scoped Classical NumberField ENNReal
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContActualCotangentBorelOverlapDescent

open KPContActualCotangentCountableShrinking
open KPContCotangentOverlapRationalBranches KPContCotangentOverlapNullEquivalence

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}

structure NonsingularEnumeration (a b : ShrunkChart F ζ hζ U R P H)
    extends Enumeration a b where
  nonsingular : ∀ k, NullEquivalence (branch k) (properties k)

end DedekindZetaZeroFree.KPContActualCotangentBorelOverlapDescent

namespace DedekindZetaZeroFree

open KPContActualCotangentCountableShrinking
open KPContActualCotangentBorelOverlapDescent
open KPContCotangentFiniteQuotientBorel KPContCotangentChartDescentIntegrals

section LevelRealizationHelper

open KPContSectorCoveredQuotientVocabulary KPContSectorQuotientRelationsComparison
open KPContSectorFixedPushforwardSupport KPContSectorScalarLineAlgebra
open KPContSectorSmoothFramesSupport KPMsFixedHaarDisintegration

private theorem levelRealization_of_recipe
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P) :
    KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H := by
  have hpos : R.quotientHaar.IsOpenPosMeasure :=
    (KPSmoothLocalQuotientCharts.quotient_full_support F ζ hζ R).1
  refine
    { actual_projection := rfl
      quotient_projection := (piTilde_isOpenMap F ζ hζ U).isQuotientMap
        (piTilde_continuous F ζ hζ U) (piTilde_surjective F ζ hζ U)
      covered_pushforward := rfl
      support := levelSupport F ζ hζ R P hpos U
      local_finiteness :=
        KPContSectorFixedMeasureLocalFiniteness.levelLocalFiniteness F ζ hζ R P H U
      central_measure_preserving := fun ε =>
        KPContSectorCentralHaarInvariance.z_measurePreserving F ζ hζ R U ε
      sector_closed := KPContSectorClosedLpSubspace.H_isClosed F ζ hζ R U
      sector_complete := inferInstance
      sector_membership := KPContSectorClosedLpSubspace.mem_H_iff F ζ hζ R U
      line_l2 := kp_cont_sector_line_l2_isometry F ζ hζ U R P H
      sector_line_norm := by
        intro u
        obtain ⟨g, hg, hgLp, hgu, f, hf, hfLp, hfavg, hfLp_toLp, heq, hzero⟩ :=
          KPContSectorExactBorelRepresentatives.exists_exact_borel_representative
            F ζ hζ R U u
        let f' : GenuineCoveredScalars F ζ hζ U := ⟨f, heq⟩
        let Fb : KPContSectorLineL2Isometry.BorelL2Scalars F ζ hζ U R :=
          ⟨f', ⟨hf, by simpa [f'] using hfLp⟩⟩
        have hFb : Fb.property.2.toLp Fb.val.val =
            (u : KPContSectorClosedLpSubspace.CoveredL2 F ζ hζ R U) := by
          simpa [Fb, f'] using hfLp_toLp
        refine ⟨KPContSectorLineL2Isometry.borelS F ζ hζ U R P H Fb, ?_, ?_⟩
        · exact KPContSectorLineL2Isometry.sectorLineIsometry_representative
            F ζ hζ U R P H u Fb hFb
        · rw [show ‖u‖ =
              ‖KPContSectorLineL2Isometry.sectorLineIsometry F ζ hζ U R P H u‖ from
              (LinearIsometryEquiv.norm_map _ u).symm,
            KPContSectorLineL2Isometry.sectorLineIsometry_representative
              F ζ hζ U R P H u Fb hFb]
          exact (kp_cont_sector_line_l2_isometry F ζ hζ U R P H).norm_formula
            (KPContSectorLineL2Isometry.borelS F ζ hζ U R P H Fb)
      norm_integrals := fun f hf =>
        kp_cont_sector_fixed_line_norm_integrals F ζ hζ U R P H f hf
      orbit_stabilizer := fun v =>
        KPContSectorFiniteOrbitIntegral.orbit_card_mul_stabilizer_card F ζ hζ U v
      fiber_repetitions := fun v w h =>
        KPContSectorFiniteOrbitIntegral.fiber_point_repetitions F ζ hζ U v w h
      finite_fiber_average := fun ψ v =>
        KPContSectorFiniteOrbitIntegral.centralAverage_eq_distinctOrbitAverage F ζ hζ U ψ v
      scalar_descent := fun f x c => J_apply F ζ hζ U f x c
      group_lift := fun f a c => group_lift_formula F ζ hζ U f a c
      smooth_realization := fun f => smoothS_apply F ζ hζ U R P H f
      smooth_iff := fun f => smooth_iff F ζ hζ U R P H f
      smooth_actual_charts :=
        (kp_cont_sector_smooth_frames_support F ζ hζ U R P H).2.1
      phase_formula := (kp_cont_sector_smooth_frames_support F ζ hζ U R P H).2.2.1
      chart_exists := fun i x =>
        KPContSectorPhaseComponentCharts.orbifoldChart_exists F ζ hζ U R P H i x
      chart_isotropy_finite := fun i x O =>
        KPContSectorPhaseComponentCharts.chart_stabilizer_finite F ζ hζ U R P H i x O
      frame_unitary := fun x v => liftFrame_unitary F ζ hζ U x v
      frame_equivariant := fun i γ x v => liftFrame_equivariant F ζ hζ U R P H i γ x v
      chart_restriction := fun f i x O m y =>
        orbifold_restriction_commutes F ζ hζ U R P H f i x O m y
      cusp_restriction := fun f i j p t =>
        cusp_restriction_commutes F ζ hζ U R P H f i j p t
      cusp_transition := fun s i j g p t =>
        cuspCoefficient_transition F ζ hζ U R P H s i j g p t
      cusp_atlas_overlap := fun s i j => actual_cusp_atlas_overlap F ζ hζ U R P H s i j
      support_image := fun f => tsupport_sectionNorm F ζ hζ U R P H f
      compact_support := fun f => hasCompactSupport_iff F ζ hζ U R P H f }

theorem actual_levelRealization_of_recipe
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P) :
    KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H :=
  levelRealization_of_recipe F ζ hζ U R P H

end LevelRealizationHelper

theorem kp_cont_actual_cotangent_borel_overlap_descent
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ)) (hμG : μG.IsHaarMeasure)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (hR : R.adelicHaar = μG)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (cover : CountableCover F ζ hζ U R P H)
    (S : Type*) [MeasurableSpace S] :
    ∀ a : ShrunkChart F ζ hζ U R P H,
      (∀ n : ℕ, Nonempty (KPContCotangentCorrectedNullEquivalence.NonsingularEnumeration2
        a (cover.chart n))) ∧
      (∀ f : a.domain → S, Measurable f →
        (∀ σ y, f (a.action σ y) = f y) → BorelDescends a.quotientMap f) ∧
      ChartDescentIntegrals a := by
  have realization :
      KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H :=
    levelRealization_of_recipe F ζ hζ U R P H
  intro a
  have ha : a.Properties := every_shrunkChart_properties F ζ hζ U R P H a
  refine ⟨?_, ?_, ?_⟩
  · intro n
    obtain ⟨e⟩ :=
      kp_cont_cotangent_overlap_rational_branches F ζ hζ μG hμG U R hR P H
        realization cover a ha n
    exact ⟨KPContCotangentCorrectedNullEquivalence.withNonsingularity2 e⟩
  · intro f hf hinv
    exact (kp_cont_cotangent_finite_quotient_borel F ζ hζ U R P H S).2 a f hf hinv
  · exact kp_cont_cotangent_chart_descent_integrals F ζ hζ U R P H a

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.CotangentCharts.MeasurableScalarDescent
section






noncomputable section
open scoped Classical NumberField ENNReal NNReal
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContActualCotangentMeasurableMeasure
open KPContActualCotangentCountableShrinking KPContCotangentActualOverlap
open KPContCotangentActualGenuineTwistIsotropy KPContCotangentOverlapRationalBranches
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}
attribute [local instance 2000]
  KPContSectorQuotientRelationsComparison.instMeasurableSpaceRawXU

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

theorem omega_open (a : ShrunkChart F ζ hζ U R P H) : IsOpen (omega a) :=
  a.domain_open.preimage (coordHomeomorph (F := F) (ζ := ζ) (hζ := hζ)).continuous

def chartHomeomorph (a : ShrunkChart F ζ hζ U R P H) : omega a ≃ₜ a.domain :=
  (coordHomeomorph (F := F) (ζ := ζ) (hζ := hζ)).subtype (by
    intro x
    rfl)

def chartMeasure (a : ShrunkChart F ζ hζ U R P H) : Measure (omega a) :=
  Measure.comap (Subtype.val : omega a → KPContCotangentActualOverlap.M F)
    ((KPContCotangentOverlapNullEquivalence.liftedMeasure a).restrict (omega a))

theorem coordinate_lift (a : ShrunkChart F ζ hζ U R P H) :
    chartMeasure a = Measure.map (chartHomeomorph a).symm a.liftedMeasure := by
  let c := coordHomeomorph (F := F) (ζ := ζ) (hζ := hζ)
  let e := chartHomeomorph a
  have hv : MeasurableEmbedding (Subtype.val : omega a → KPContCotangentActualOverlap.M F) :=
    MeasurableEmbedding.subtype_coe (omega_open a).measurableSet
  apply hv.map_injective
  rw [chartMeasure, map_comap_subtype_coe (omega_open a).measurableSet,
    Measure.restrict_restrict_of_subset (subset_refl (omega a))]
  rw [Measure.map_map hv.measurable e.symm.measurable]
  have hcomp : (Subtype.val : omega a → KPContCotangentActualOverlap.M F) ∘ e.symm =
      fun y : a.domain => labeledAInv (placeEquiv F ζ hζ) y.val := rfl
  rw [hcomp, ← KPContCotangentOverlapNullEquivalence.liftedMeasure]
  apply Measure.restrict_eq_self_of_ae_mem
  have hmem : ∀ᵐ x ∂KPContCotangentOverlapNullEquivalence.liftedMeasure a,
      x ∈ omega a := by
    rw [KPContCotangentOverlapNullEquivalence.liftedMeasure]
    apply ae_map_iff (c.symm.measurable.comp measurable_subtype_coe).aemeasurable
      (omega_open a).measurableSet |>.2
    exact Filter.Eventually.of_forall fun y => by
      change c (c.symm y.val) ∈ a.domain
      simpa using y.property
  exact hmem

theorem q_pushforward (a : ShrunkChart F ζ hζ U R P H) :
    Measurable (fun x : omega a => q a x.val) ∧
    Measure.map (fun x : omega a => q a x.val) (chartMeasure a) =
      (KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U).restrict a.baseDomain := by
  have hp := every_shrunkChart_properties F ζ hζ U R P H a
  have hm : (fun x : omega a => q a x.val) = a.toBase ∘ chartHomeomorph a := rfl
  refine ⟨by rw [hm]; exact hp.measurable.comp (chartHomeomorph a).measurable, ?_⟩
  have hq : Measurable (fun x : omega a => q a x.val) := by
    rw [hm]
    exact hp.measurable.comp (chartHomeomorph a).measurable
  rw [coordinate_lift, Measure.map_map hq (chartHomeomorph a).symm.measurable]
  have hc : (fun x : omega a => q a x.val) ∘ (chartHomeomorph a).symm = a.toBase := by
    funext y
    change a.toBase (chartHomeomorph a ((chartHomeomorph a).symm y)) = a.toBase y
    rw [Homeomorph.apply_symm_apply]
  rw [hc, hp.exact_pushforward]

theorem ae_chart_iff (a : ShrunkChart F ζ hζ U R P H)
    (p : KPFiniteCuspAtlas.rawXU F ζ hζ U → Prop) (hp : MeasurableSet {x | p x}) :
    (∀ᵐ x ∂chartMeasure a, p (q a x.val)) ↔
      ∀ᵐ x ∂(KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U).restrict a.baseDomain, p x := by
  rw [← (q_pushforward a).2]
  exact (ae_map_iff (q_pushforward a).1.aemeasurable hp).symm

theorem ae_cover_iff (cover : CountableCover F ζ hζ U R P H)
    (p : KPFiniteCuspAtlas.rawXU F ζ hζ U → Prop) (hp : MeasurableSet {x | p x}) :
    (∀ᵐ x ∂KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U, p x) ↔
      ∀ n, ∀ᵐ x ∂chartMeasure (cover.chart n), p (q (cover.chart n) x.val) := by
  simp_rw [ae_chart_iff _ p hp]
  constructor
  · intro h n
    exact ae_restrict_of_ae h
  · intro h
    have hh : ∀ᵐ x ∂KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U,
        ∀ n, x ∈ (cover.chart n).baseDomain → p x := by
      apply ae_all_iff.mpr
      intro n
      exact (ae_restrict_iff' (cover.properties n).base_measurable).mp (h n)
    filter_upwards [hh] with x hx
    have hm : x ∈ ⋃ n, (cover.chart n).baseDomain := by rw [cover.covers]; trivial
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hm
    exact hx n hn

 theorem chart_coord (a b : ShrunkChart F ζ hζ U R P H)
    (h : a.component = b.component)
    (g : KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative a.component)) :
    coordinateMap (isotropyChart a) (targetChart a b h) g =
      fun x => (coordHomeomorph (F := F) (ζ := ζ) (hζ := hζ)).symm
        (g.val • coordHomeomorph (F := F) (ζ := ζ) (hζ := hζ) x) := by
  rcases a with ⟨i,ca,oa,da,dao,dac,das,dai⟩
  rcases b with ⟨j,cb,ob,db,dbo,dbc,dbs,dbi⟩
  dsimp at h
  subst j
  funext x
  simp [coordinateMap, isotropyChart, targetChart, ChartKind.representative, coordHomeomorph]

 theorem chart_omega (a b : ShrunkChart F ζ hζ U R P H)
    (h : a.component = b.component) :
    (targetChart a b h).omega = (isotropyChart b).omega := by
  rcases a with ⟨i,ca,oa,da,dao,dac,das,dai⟩
  rcases b with ⟨j,cb,ob,db,dbo,dbc,dbs,dbi⟩
  dsimp at h
  subst j
  rfl

 theorem omega_subset (a : ShrunkChart F ζ hζ U R P H) :
    omega a ⊆ (isotropyChart a).omega := by
  intro x hx
  exact a.closure_subset (subset_closure hx)

 def rationalBranch (a b : ShrunkChart F ζ hζ U R P H)
    (h : a.component = b.component)
    (g : KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative a.component)) :
    ActualBranch a b := by
  let c := coordHomeomorph (F := F) (ζ := ζ) (hζ := hζ)
  let ψ := coordinateMap (isotropyChart a) (targetChart a b h) g
  have hψ : Continuous ψ := by
    dsimp [ψ]
    rw [chart_coord]
    exact c.symm.continuous.comp ((KPCuspSiegel.continuous_action F g.val).comp c.continuous)
  let hex := KPCuspGenuineMonodromy.finiteComparison_exists F ζ hζ U _ g
  let r := hex.choose
  let u := hex.choose_spec.choose
  have hu := hex.choose_spec.choose_spec
  exact {
    component_eq := h
    arrow := {
      gamma := g, root := r⁻¹, levelLift := u
      finite_comparison := by simpa only [inv_inv] using hu
      domain := omega a ∩ ψ ⁻¹' omega b
      isOpen_domain := (omega_open a).inter ((omega_open b).preimage hψ)
      source := fun _ hx => omega_subset a hx.1
      target := by rw [chart_omega a b h]; exact fun _ hx => omega_subset b hx.2 }
    source_shrinking := fun _ hx => hx.1
    target_shrinking := fun _ hx => hx.2
    target_larger := fun _ hx => omega_subset b hx.2 }

private theorem equal_component (a b : ShrunkChart F ζ hζ U R P H)
    (x : omega a) (y : omega b) (h : q a x.val = q b y.val) : a.component = b.component := by
  have hh : (H.atlas U).components
      ⟨a.component, KPCuspSiegel.projection F
        (KPContSectorPhaseComponentCharts.Component F ζ hζ U R P H a.component)
          (labeledA (placeEquiv F ζ hζ) x.val)⟩ =
    (H.atlas U).components
      ⟨b.component, KPCuspSiegel.projection F
        (KPContSectorPhaseComponentCharts.Component F ζ hζ U R P H b.component)
          (labeledA (placeEquiv F ζ hζ) y.val)⟩ := by
    simpa only [(H.atlas U).components_formula, KPContCotangentOverlapRationalBranches.q] using h
  exact congrArg Sigma.fst ((H.atlas U).components.injective hh)

private theorem connecting_branch (a b : ShrunkChart F ζ hζ U R P H)
    (x : omega a) (y : omega b) (h : q a x.val = q b y.val) :
    ∃ e : ActualBranch a b, ∃ hx : x.val ∈ e.arrow.domain, e.arrow.psi x.val = y.val := by
  have hc := equal_component a b x y h
  rcases a with ⟨i,ca,oa,da,dao,dac,das,dai⟩
  rcases b with ⟨j,cb,ob,db,dbo,dbc,dbs,dbi⟩
  dsimp at hc
  subst j
  have hi : Function.Injective (KPFiniteCuspAtlas.componentMap F ζ hζ U
      ((H.atlas U).representative i)) := by
    intro u v huv
    have he : (H.atlas U).components ⟨i,u⟩ = (H.atlas U).components ⟨i,v⟩ := by
      simpa only [(H.atlas U).components_formula] using huv
    exact eq_of_heq (Sigma.mk.inj ((H.atlas U).components.injective he)).2
  obtain ⟨g,hg⟩ := Quotient.exact (hi h.symm)
  change g • labeledA (placeEquiv F ζ hζ) x.val = labeledA (placeEquiv F ζ hζ) y.val at hg
  let a : ShrunkChart F ζ hζ U R P H := ⟨i,ca,oa,da,dao,dac,das,dai⟩
  let b : ShrunkChart F ζ hζ U R P H := ⟨i,cb,ob,db,dbo,dbc,dbs,dbi⟩
  let e := rationalBranch a b rfl g
  have he : e.arrow.psi x.val = y.val := by
    change coordinateMap (isotropyChart a) (targetChart a b rfl) g x.val = y.val
    rw [chart_coord]
    change (coordHomeomorph (F := F) (ζ := ζ) (hζ := hζ)).symm
      (g • labeledA (placeEquiv F ζ hζ) x.val) = y.val
    rw [hg]
    exact (coordHomeomorph (F := F) (ζ := ζ) (hζ := hζ)).symm_apply_apply y.val
  refine ⟨e, ?_, he⟩
  change x.val ∈ omega a ∩ e.arrow.psi ⁻¹' omega b
  exact ⟨x.property, by rw [Set.mem_preimage, he]; exact y.property⟩

theorem scalar_fibers {S : Type*}
    (f : ∀ a : ShrunkChart F ζ hζ U R P H, omega a → S)
    (hcompat : ∀ (a b) (e : ActualBranch a b) (x : KPContCotangentActualOverlap.M F) (hx : x ∈ e.arrow.domain),
      f b ⟨e.arrow.psi x, e.target_shrinking hx⟩ = f a ⟨x,e.source_shrinking hx⟩)
    (a b : ShrunkChart F ζ hζ U R P H) (x : omega a) (y : omega b)
    (h : q a x.val = q b y.val) : f a x = f b y := by
  obtain ⟨e,hx,he⟩ := connecting_branch a b x y h
  have hh := hcompat a b e x.val hx
  have hy : (⟨e.arrow.psi x.val, e.target_shrinking hx⟩ : omega b) = y := Subtype.ext he
  rw [hy] at hh
  exact hh.symm

theorem scalar_descends {S : Type*} [MeasurableSpace S]
    (f : ∀ a : ShrunkChart F ζ hζ U R P H, omega a → S)
    (hf : ∀ a, Measurable (f a))
    (hcompat : ∀ (a b) (e : ActualBranch a b) (x : KPContCotangentActualOverlap.M F) (hx : x ∈ e.arrow.domain),
      f b ⟨e.arrow.psi x, e.target_shrinking hx⟩ = f a ⟨x,e.source_shrinking hx⟩) :
    ∃! g : KPFiniteCuspAtlas.rawXU F ζ hζ U → S,
      Measurable g ∧ ∀ a (x : omega a), g (q a x.val) = f a x := by
  have local_desc (a : ShrunkChart F ζ hζ U R P H) :
      KPContCotangentFiniteQuotientBorel.BorelDescends a.quotientMap
        (f a ∘ (chartHomeomorph a).symm) := by
    apply KPContCotangentFiniteQuotientBorel.shrunk_chart_borel_descent F ζ hζ U R P H a
      (f a ∘ (chartHomeomorph a).symm) ((hf a).comp (chartHomeomorph a).symm.measurable)
    intro σ y
    apply scalar_fibers f hcompat a a
    have hq (z : a.domain) : q a ((chartHomeomorph a).symm z).val = a.toBase z := by
      change a.toBase (chartHomeomorph a ((chartHomeomorph a).symm z)) = a.toBase z
      rw [Homeomorph.apply_symm_apply]
    rw [hq, hq]
    exact (every_shrunkChart_properties F ζ hζ U R P H a).orbit_fibers _ _ |>.mpr
      ⟨σ⁻¹, by apply Subtype.ext; simp [ShrunkChart.action]⟩
  let g : ∀ a : ShrunkChart F ζ hζ U R P H, a.baseDomain → S :=
    fun a => (local_desc a).choose
  have hg (a) : Measurable (g a) ∧
      ∀ x : omega a, g a ⟨q a x.val, Set.mem_range_self (chartHomeomorph a x)⟩ = f a x := by
    refine ⟨(local_desc a).choose_spec.1.1, ?_⟩
    intro x
    have hh := (local_desc a).choose_spec.1.2 (chartHomeomorph a x)
    change g a ⟨q a x.val, _⟩ = (f a ∘ (chartHomeomorph a).symm) (chartHomeomorph a x) at hh
    simpa only [Function.comp_apply, Homeomorph.symm_apply_apply] using hh
  have gg (a b : ShrunkChart F ζ hζ U R P H) (z : KPFiniteCuspAtlas.rawXU F ζ hζ U)
      (ha : z ∈ a.baseDomain) (hb : z ∈ b.baseDomain) : g a ⟨z,ha⟩ = g b ⟨z,hb⟩ := by
    obtain ⟨x,hx⟩ := ha
    obtain ⟨y,hy⟩ := hb
    have he : q a ((chartHomeomorph a).symm x).val =
        q b ((chartHomeomorph b).symm y).val := by
      change a.toBase (chartHomeomorph a ((chartHomeomorph a).symm x)) =
        b.toBase (chartHomeomorph b ((chartHomeomorph b).symm y))
      simpa only [Homeomorph.apply_symm_apply] using hx.trans hy.symm
    have ha' := (hg a).2 ((chartHomeomorph a).symm x)
    have hb' := (hg b).2 ((chartHomeomorph b).symm y)
    have haz : q a ((chartHomeomorph a).symm x).val = z := by
      change a.toBase (chartHomeomorph a ((chartHomeomorph a).symm x)) = z
      simpa only [Homeomorph.apply_symm_apply] using hx
    have hbz : q b ((chartHomeomorph b).symm y).val = z := by
      change b.toBase (chartHomeomorph b ((chartHomeomorph b).symm y)) = z
      simpa only [Homeomorph.apply_symm_apply] using hy
    have hea : (⟨q a ((chartHomeomorph a).symm x).val,
        Set.mem_range_self (chartHomeomorph a ((chartHomeomorph a).symm x))⟩ : a.baseDomain) =
        ⟨z,⟨x,hx⟩⟩ := Subtype.ext haz
    have heb : (⟨q b ((chartHomeomorph b).symm y).val,
        Set.mem_range_self (chartHomeomorph b ((chartHomeomorph b).symm y))⟩ : b.baseDomain) =
        ⟨z,⟨y,hy⟩⟩ := Subtype.ext hbz
    rw [hea] at ha'
    rw [heb] at hb'
    exact ha'.trans ((scalar_fibers f hcompat a b _ _ he).trans hb'.symm)
  let cover := Classical.choice (kp_cont_actual_cotangent_countable_shrinking F ζ hζ U R P H).2
  let G := Set.liftCover (fun n => (cover.chart n).baseDomain)
    (fun n => g (cover.chart n)) (fun n m => gg (cover.chart n) (cover.chart m)) cover.covers
  have hG : Measurable G := measurable_liftCover _
    (fun n => (cover.properties n).base_measurable) _ (fun n => (hg _).1) _ _
  have hGchart (a : ShrunkChart F ζ hζ U R P H) (x : omega a) :
      G (q a x.val) = f a x := by
    have hz : q a x.val ∈ ⋃ n, (cover.chart n).baseDomain := by rw [cover.covers]; trivial
    obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hz
    dsimp only [G]
    rw [Set.liftCover_of_mem (f := fun n => g (cover.chart n))
      (hf := fun n m => gg (cover.chart n) (cover.chart m)) (hS := cover.covers) hn]
    exact (gg _ a _ hn (Set.mem_range_self (chartHomeomorph a x))).trans ((hg a).2 x)
  refine ⟨G, ⟨hG,hGchart⟩, ?_⟩
  intro G' hG'
  funext z
  have hz : z ∈ ⋃ n, (cover.chart n).baseDomain := by rw [cover.covers]; trivial
  obtain ⟨n,x,hx⟩ := Set.mem_iUnion.mp hz
  have he : q (cover.chart n) ((chartHomeomorph (cover.chart n)).symm x).val = z := by
    change (cover.chart n).toBase
      (chartHomeomorph (cover.chart n) ((chartHomeomorph (cover.chart n)).symm x)) = z
    simpa only [Homeomorph.apply_symm_apply] using hx
  rw [← he, hG'.2, hGchart]

end DedekindZetaZeroFree.KPContActualCotangentMeasurableMeasure

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.Cotangent.MeasurableFamilies
section






noncomputable section
open scoped Classical NumberField ENNReal NNReal
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContActualCotangentMeasurableFamilies

attribute [local instance 2000]
  KPContSectorQuotientRelationsComparison.instMeasurableSpaceRawXU

open KPContActualCotangentCountableShrinking KPContCotangentActualOverlap
open KPContCotangentActualGenuineTwistIsotropy KPContCotangentOverlapRationalBranches

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}

abbrev Coefficients (F : Type) [Field F] [NumberField F] :=
  EuclideanSpace ℂ (Fin (d F) × Fin 3)

abbrev Chart := ShrunkChart F ζ hζ U R P H

abbrev ChartFields (F : Type) [Field F] [NumberField F] (ζ : F)
    (hζ : IsPrimitiveRoot ζ 12) (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P) :=
  ∀ a : ShrunkChart F ζ hζ U R P H, omega a → Coefficients F

theorem omega_subset_larger (a : Chart (U := U) (H := H)) :
    omega a ⊆ (isotropyChart a).omega := by
  intro x hx
  exact a.closure_subset (subset_closure hx)

theorem isotropy_mem (a : Chart (U := U) (H := H)) (γ : Gamma a)
    (x : KPContCotangentActualOverlap.M F) (hx : x ∈ omega a) : (isotropyArrow a γ).psi x ∈ omega a := by
  have hm := (a.action γ.val.1 ⟨labeledA (placeEquiv F ζ hζ) x, hx⟩).property
  change labeledA (placeEquiv F ζ hζ)
    (coordinateMap (isotropyChart a) (isotropyChart a) γ.val.1.val x) ∈ a.domain
  simp only [coordinateMap, isotropyChart, ChartKind.representative,
    inv_one, one_mul, mul_one]
  have hr (places) (y : KPCuspGenuineMonodromy.SymmetricSpace F) :
      labeledA places (labeledAInv places y) = y := by
    funext k
    simp [labeledA, labeledAInv]
  rw [hr]
  exact hm

def IsMeasurableCotangentFamily (v : ChartFields F ζ hζ U R P H) : Prop :=
  (∀ a, Measurable (v a)) ∧
  (∀ (a : Chart (U := U) (H := H)) (γ : Gamma a) (x : KPContCotangentActualOverlap.M F) (hx : x ∈ omega a),
    v a ⟨(isotropyArrow a γ).psi x, isotropy_mem a γ x hx⟩ =
      T (isotropyArrow a γ) x (omega_subset_larger a hx) (v a ⟨x, hx⟩)) ∧
  (∀ (a b : Chart (U := U) (H := H)) (e : ActualBranch a b) (x : KPContCotangentActualOverlap.M F)
      (hx : x ∈ e.arrow.domain),
    v b ⟨e.arrow.psi x, e.target_shrinking hx⟩ =
      T e.arrow x hx (v a ⟨x, e.source_shrinking hx⟩))

def familySubmodule : Submodule ℂ (ChartFields F ζ hζ U R P H) where
  carrier := {v | IsMeasurableCotangentFamily v}
  zero_mem' := by
    refine ⟨fun a => measurable_const, ?_, ?_⟩
    · intro a γ x hx
      simp only [Pi.zero_apply, map_zero]
    · intro a b e x hx
      simp only [Pi.zero_apply, map_zero]
  add_mem' := by
    intro v w hv hw
    refine ⟨fun a => (hv.1 a).add (hw.1 a), ?_, ?_⟩
    · intro a γ x hx
      simp only [Pi.add_apply, hv.2.1 a γ x hx, hw.2.1 a γ x hx, map_add]
    · intro a b e x hx
      simp only [Pi.add_apply, hv.2.2 a b e x hx, hw.2.2 a b e x hx, map_add]
  smul_mem' := by
    intro c v hv
    refine ⟨fun a => (hv.1 a).const_smul c, ?_, ?_⟩
    · intro a γ x hx
      simp only [Pi.smul_apply, hv.2.1 a γ x hx, map_smul]
    · intro a b e x hx
      simp only [Pi.smul_apply, hv.2.2 a b e x hx, map_smul]

abbrev MeasurableCotangentFamily (F : Type) [Field F] [NumberField F] (ζ : F)
    (hζ : IsPrimitiveRoot ζ 12) (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P) :=
  ↥(familySubmodule (F := F) (ζ := ζ) (hζ := hζ) (U := U) (R := R) (P := P) (H := H))

abbrev Family := MeasurableCotangentFamily F ζ hζ U R P H

def coefficient (v : Family (U := U) (H := H)) (a : Chart (U := U) (H := H)) (x : omega a) :
    Coefficients F := v.val a x

theorem normSquare_descends (v : Family (U := U) (H := H)) :
    ∃! f : KPFiniteCuspAtlas.rawXU F ζ hζ U → ℝ≥0,
      Measurable f ∧ ∀ (a : Chart (U := U) (H := H)) (x : omega a),
        f (q a x.val) = ‖coefficient v a x‖₊ ^ 2 := by
  apply KPContActualCotangentMeasurableMeasure.scalar_descends
    (fun a x => ‖coefficient v a x‖₊ ^ 2)
  · intro a
    exact (v.property.1 a).nnnorm.pow_const 2
  · intro a b e x hx
    change ‖v.val b ⟨e.arrow.psi x, e.target_shrinking hx⟩‖₊ ^ 2 = _
    rw [v.property.2.2 a b e x hx, LinearIsometryEquiv.nnnorm_map]
    rfl

def normSquare (v : Family (U := U) (H := H)) : KPFiniteCuspAtlas.rawXU F ζ hζ U → ℝ≥0 :=
  Classical.choose (normSquare_descends v)

theorem pairing_descends (v w : Family (U := U) (H := H)) :
    ∃! f : KPFiniteCuspAtlas.rawXU F ζ hζ U → ℂ,
      Measurable f ∧ ∀ (a : Chart (U := U) (H := H)) (x : omega a),
        f (q a x.val) = inner ℂ (coefficient v a x) (coefficient w a x) := by
  apply KPContActualCotangentMeasurableMeasure.scalar_descends
    (fun a x => inner ℂ (coefficient v a x) (coefficient w a x))
  · intro a
    exact (v.property.1 a).inner (w.property.1 a)
  · intro a b e x hx
    change inner ℂ (v.val b ⟨e.arrow.psi x, e.target_shrinking hx⟩)
      (w.val b ⟨e.arrow.psi x, e.target_shrinking hx⟩) = _
    rw [v.property.2.2 a b e x hx, w.property.2.2 a b e x hx,
      LinearIsometryEquiv.inner_map_map]
    rfl

def pair (v w : Family (U := U) (H := H)) : KPFiniteCuspAtlas.rawXU F ζ hζ U → ℂ :=
  Classical.choose (pairing_descends v w)

theorem measurable_normSquare (v : Family (U := U) (H := H)) : Measurable (normSquare v) := by
  exact (Classical.choose_spec (normSquare_descends v)).1.1

theorem normSquare_chart (v : Family (U := U) (H := H)) (a : Chart (U := U) (H := H)) (x : omega a) :
    normSquare v (q a x.val) = ‖coefficient v a x‖₊ ^ 2 := by
  exact (Classical.choose_spec (normSquare_descends v)).1.2 a x

theorem measurable_pair (v w : Family (U := U) (H := H)) : Measurable (pair v w) := by
  exact (Classical.choose_spec (pairing_descends v w)).1.1

theorem pair_chart (v w : Family (U := U) (H := H)) (a : Chart (U := U) (H := H)) (x : omega a) :
    pair v w (q a x.val) = inner ℂ (coefficient v a x) (coefficient w a x) := by
  exact (Classical.choose_spec (pairing_descends v w)).1.2 a x

abbrev baseMeasure := KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U

def chartMeasure (a : Chart (U := U) (H := H)) : Measure (omega a) :=
  Measure.comap (Subtype.val : omega a → KPContCotangentActualOverlap.M F)
    ((KPContCotangentOverlapNullEquivalence.liftedMeasure a).restrict (omega a))

private theorem exists_lift (x : KPFiniteCuspAtlas.rawXU F ζ hζ U) :
    ∃ (a : Chart (U := U) (H := H)) (y : omega a), q a y.val = x := by
  let cover := Classical.choice (kp_cont_actual_cotangent_countable_shrinking F ζ hζ U R P H).2
  have hx : x ∈ ⋃ n, (cover.chart n).baseDomain := by rw [cover.covers]; trivial
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
  obtain ⟨z, hz⟩ := hn
  let y : omega (cover.chart n) := ⟨labeledAInv (placeEquiv F ζ hζ) z.val, by
    change labeledA (placeEquiv F ζ hζ) (labeledAInv (placeEquiv F ζ hζ) z.val) ∈ (cover.chart n).domain
    have he : labeledA (placeEquiv F ζ hζ) (labeledAInv (placeEquiv F ζ hζ) z.val) = z.val := by
      funext k; simp [labeledA, labeledAInv]
    rw [he]; exact z.property⟩
  refine ⟨cover.chart n, y, ?_⟩
  change q (cover.chart n) y.val = x
  convert hz using 1
  unfold KPContCotangentOverlapRationalBranches.q ShrunkChart.toBase
  congr 2
  funext k
  simp [y, labeledA, labeledAInv]

 theorem normSquare_zero_point (x : KPFiniteCuspAtlas.rawXU F ζ hζ U) :
    normSquare (0 : Family (U := U) (H := H)) x = 0 := by
  obtain ⟨a, y, rfl⟩ := exists_lift (H := H) x
  rw [normSquare_chart]
  simp [coefficient]

private theorem normSquare_eq_zero_iff (v : Family (U := U) (H := H))
    (x : KPFiniteCuspAtlas.rawXU F ζ hζ U) :
    normSquare v x = 0 ↔ ∀ (a : Chart (U := U) (H := H)) (y : omega a),
      q a y.val = x → coefficient v a y = 0 := by
  constructor
  · intro hv a y hy
    rw [← hy, normSquare_chart] at hv
    simpa only [pow_eq_zero_iff (by decide : 2 ≠ 0), nnnorm_eq_zero] using hv
  · intro hv
    obtain ⟨a, y, hy⟩ := exists_lift (H := H) x
    rw [← hy, normSquare_chart, hv a y hy]
    simp

 theorem normSquare_add_zero (v w : Family (U := U) (H := H))
    (x : KPFiniteCuspAtlas.rawXU F ζ hζ U) (hv : normSquare v x = 0)
    (hw : normSquare w x = 0) : normSquare (v + w) x = 0 := by
  apply (normSquare_eq_zero_iff _ _).mpr
  intro a y hy
  have h1 := (normSquare_eq_zero_iff v x).mp hv a y hy
  have h2 := (normSquare_eq_zero_iff w x).mp hw a y hy
  change coefficient v a y + coefficient w a y = 0
  rw [h1, h2, add_zero]

 theorem normSquare_smul_zero (c : ℂ) (v : Family (U := U) (H := H))
    (x : KPFiniteCuspAtlas.rawXU F ζ hζ U) (hv : normSquare v x = 0) :
    normSquare (c • v) x = 0 := by
  apply (normSquare_eq_zero_iff _ _).mpr
  intro a y hy
  change c • coefficient v a y = 0
  rw [(normSquare_eq_zero_iff v x).mp hv a y hy, smul_zero]

 theorem normSquare_add_bound (v w : Family (U := U) (H := H))
    (x : KPFiniteCuspAtlas.rawXU F ζ hζ U) :
    (normSquare (v + w) x : ℝ) ≤ 2 * ((normSquare v x : ℝ) + (normSquare w x : ℝ)) := by
  obtain ⟨a, y, rfl⟩ := exists_lift (H := H) x
  rw [normSquare_chart, normSquare_chart, normSquare_chart]
  simp only [NNReal.coe_pow, coe_nnnorm]
  have he := parallelogram_law_with_norm ℂ (coefficient v a y) (coefficient w a y)
  change ‖coefficient v a y + coefficient w a y‖ ^ 2 ≤ _
  nlinarith [sq_nonneg ‖coefficient v a y - coefficient w a y‖]

 theorem normSquare_smul_point (c : ℂ) (v : Family (U := U) (H := H))
    (x : KPFiniteCuspAtlas.rawXU F ζ hζ U) :
    (normSquare (c • v) x : ℝ) = ‖c‖ ^ 2 * (normSquare v x : ℝ) := by
  obtain ⟨a, y, rfl⟩ := exists_lift (H := H) x
  rw [normSquare_chart, normSquare_chart]
  simp only [NNReal.coe_pow, coe_nnnorm]
  change ‖c • coefficient v a y‖ ^ 2 = _
  rw [norm_smul, mul_pow]

def squareFinite (v : Family (U := U) (H := H)) : Prop :=
  (∫⁻ x, ENNReal.ofReal ((normSquare v x : ℝ)) ∂(baseMeasure (R := R) (P := P) (U := U))) < ⊤

def squareFiniteSubmodule : Submodule ℂ (Family (U := U) (H := H)) where
  carrier := {v | squareFinite v}
  zero_mem' := by
    change squareFinite (0 : Family (U := U) (H := H))
    unfold squareFinite
    simp only [normSquare_zero_point, NNReal.coe_zero, ENNReal.ofReal_zero, lintegral_zero]
    exact ENNReal.zero_lt_top
  add_mem' := by
    intro v w hv hw
    unfold squareFinite at hv hw ⊢
    have hbound : ∀ x, ENNReal.ofReal ((normSquare (v + w) x : ℝ)) ≤
        2 * (ENNReal.ofReal ((normSquare v x : ℝ)) + ENNReal.ofReal ((normSquare w x : ℝ))) := by
      intro x
      calc
        _ ≤ ENNReal.ofReal (2 * ((normSquare v x : ℝ) + (normSquare w x : ℝ))) :=
          ENNReal.ofReal_le_ofReal (normSquare_add_bound v w x)
        _ = _ := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]
          norm_num
    apply lt_of_le_of_lt (lintegral_mono hbound)
    rw [lintegral_const_mul, lintegral_add_left]
    · exact ENNReal.mul_lt_top (by norm_num) (ENNReal.add_lt_top.mpr ⟨hv, hw⟩)
    · exact (measurable_normSquare v).coe_nnreal_real.ennreal_ofReal
    · exact ((measurable_normSquare v).coe_nnreal_real.ennreal_ofReal).add
        ((measurable_normSquare w).coe_nnreal_real.ennreal_ofReal)
  smul_mem' := by
    intro c v hv
    unfold squareFinite at hv ⊢
    change (∫⁻ x, ENNReal.ofReal ((normSquare (c • v) x : ℝ)) ∂baseMeasure) < ⊤
    simp_rw [normSquare_smul_point, ENNReal.ofReal_mul (sq_nonneg ‖c‖)]
    rw [lintegral_const_mul]
    · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hv
    · exact (measurable_normSquare v).coe_nnreal_real.ennreal_ofReal

abbrev SquareFiniteFamily := ↥(squareFiniteSubmodule (U := U) (H := H))

def AeEquivalent (v w : Family (U := U) (H := H)) : Prop :=
  ∀ᵐ x ∂(baseMeasure (R := R) (P := P) (U := U)), normSquare (v - w) x = 0

def nullSubmodule : Submodule ℂ (SquareFiniteFamily (U := U) (H := H)) where
  carrier := {v | AeEquivalent v.val 0}
  zero_mem' := by
    change ∀ᵐ x ∂baseMeasure, normSquare (0 - 0 : Family (U := U) (H := H)) x = 0
    simp only [sub_self]
    exact Filter.Eventually.of_forall normSquare_zero_point
  add_mem' := by
    intro v w hv hw
    change ∀ᵐ x ∂baseMeasure, normSquare (v.val + w.val - 0) x = 0
    change ∀ᵐ x ∂baseMeasure, normSquare (v.val - 0) x = 0 at hv
    change ∀ᵐ x ∂baseMeasure, normSquare (w.val - 0) x = 0 at hw
    simp only [sub_zero] at hv hw ⊢
    filter_upwards [hv, hw] with x hx hy
    exact normSquare_add_zero _ _ x hx hy
  smul_mem' := by
    intro c v hv
    change ∀ᵐ x ∂baseMeasure, normSquare (c • v.val - 0) x = 0
    change ∀ᵐ x ∂baseMeasure, normSquare (v.val - 0) x = 0 at hv
    simp only [sub_zero] at hv ⊢
    filter_upwards [hv] with x hx
    exact normSquare_smul_zero c _ x hx

abbrev CotangentAeQuotient :=
  Quotient (Submodule.quotientRel (R := ℂ)
    (M := SquareFiniteFamily (U := U) (H := H)) (nullSubmodule (U := U) (H := H)))

instance quotientAddCommGroup : AddCommGroup (CotangentAeQuotient (U := U) (H := H)) := by
  exact @Submodule.Quotient.addCommGroup ℂ (SquareFiniteFamily (U := U) (H := H))
    _ (Submodule.addCommGroup (squareFiniteSubmodule (U := U) (H := H)))
    (Submodule.module (squareFiniteSubmodule (U := U) (H := H))) nullSubmodule

instance quotientModule : Module ℂ (CotangentAeQuotient (U := U) (H := H)) := by
  exact @Submodule.Quotient.module ℂ (SquareFiniteFamily (U := U) (H := H))
    _ (Submodule.addCommGroup (squareFiniteSubmodule (U := U) (H := H)))
    (Submodule.module (squareFiniteSubmodule (U := U) (H := H))) nullSubmodule

def toAeQuotient : SquareFiniteFamily (U := U) (H := H) →ₗ[ℂ] CotangentAeQuotient (U := U) (H := H) where
  toFun := Quotient.mk''
  map_add' := by intro v w; rfl
  map_smul' := by intro c v; rfl

theorem toAeQuotient_surjective :
    Function.Surjective (toAeQuotient (U := U) (H := H)) := by
  intro q
  exact Quotient.inductionOn q (fun v => ⟨v, rfl⟩)

theorem toAeQuotient_add (v w : SquareFiniteFamily (U := U) (H := H)) :
    toAeQuotient (v + w) = toAeQuotient v + toAeQuotient w := by
  exact map_add toAeQuotient v w

theorem toAeQuotient_smul (c : ℂ) (v : SquareFiniteFamily (U := U) (H := H)) :
    toAeQuotient (c • v) = c • toAeQuotient v := by
  exact map_smul toAeQuotient c v

theorem toAeQuotient_eq_iff (v w : SquareFiniteFamily (U := U) (H := H)) :
    toAeQuotient v = toAeQuotient w ↔ AeEquivalent v.val w.val := by
  change Submodule.Quotient.mk v = Submodule.Quotient.mk w ↔ _
  rw [Submodule.Quotient.eq]
  change AeEquivalent (v - w).val 0 ↔ AeEquivalent v.val w.val
  simp only [AeEquivalent, Submodule.coe_sub, sub_zero]

theorem aeEquivalent_iff_all_charts (v w : Family (U := U) (H := H)) :
    AeEquivalent v w ↔ ∀ a : Chart (U := U) (H := H),
      ∀ᵐ x ∂chartMeasure a, coefficient v a x = coefficient w a x := by
  have hzero (a : Chart (U := U) (H := H)) (x : omega a) :
      normSquare (v - w) (q a x.val) = 0 ↔ coefficient v a x = coefficient w a x := by
    rw [normSquare_chart]
    simp only [pow_eq_zero_iff (by decide : 2 ≠ 0), nnnorm_eq_zero]
    change coefficient v a x - coefficient w a x = 0 ↔ _
    exact sub_eq_zero
  have hmeas : MeasurableSet {x | normSquare (v - w) x = 0} :=
    measurableSet_eq_fun (measurable_normSquare (v - w)) measurable_const
  constructor
  · intro h a
    have ha := (KPContActualCotangentMeasurableMeasure.ae_chart_iff a
      (fun x => normSquare (v - w) x = 0) hmeas).mpr (ae_restrict_of_ae h)
    exact ha.mono fun x hx => (hzero a x).mp hx
  · intro h
    let cover := Classical.choice
      (kp_cont_actual_cotangent_countable_shrinking F ζ hζ U R P H).2
    apply (KPContActualCotangentMeasurableMeasure.ae_cover_iff cover
      (fun x => normSquare (v - w) x = 0) hmeas).mpr
    intro n
    exact (h (cover.chart n)).mono fun x hx => (hzero (cover.chart n) x).mpr hx

end DedekindZetaZeroFree.KPContActualCotangentMeasurableFamilies

namespace DedekindZetaZeroFree

open KPContActualCotangentMeasurableFamilies

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.CuspDivergence.RadialAndTangentialComponents
section






noncomputable section
open MeasureTheory
open scoped Classical Topology

namespace DedekindZetaZeroFree.KPCompactGreen.ScalarFluxDisintegration.Slice
open KPMeanZeroWeightedEnergy HyperbolicChart

def radialCoefficient (F : Type) [Field F] [NumberField F]
    (W : Space (KPCuspLogShape.dimension F) → Cotangent (KPCuspLogShape.dimension F))
    (c : KPCuspCharts.Cross F) (t : ℝ) : ℝ :=
  (∑ i : Fin (KPCuspLogShape.dimension F),
    (W (real (KPCuspLogShape.dimension F) (KPCuspCharts.toArch F (c, t))) i 0).re) /
      (KPCuspLogShape.dimension F : ℝ)

def tangentialDivergence (F : Type) [Field F] [NumberField F]
    (W : Space (KPCuspLogShape.dimension F) → Cotangent (KPCuspLogShape.dimension F))
    (c : KPCuspCharts.Cross F) (t : ℝ) : ℝ :=
  let d := KPCuspLogShape.dimension F
  let x := real d (KPCuspCharts.toArch F (c, t))
  ∑ i : Fin d,
    ((coordinateDerivative d i 2 (fun q => W q i 0) x).re -
      (∑ j : Fin d, (coordinateDerivative d j 2 (fun q => W q i 0) x).re) / (d : ℝ) +
      ((Real.exp (x (i, 2)) : ℂ) *
        coordinateDerivative d i 0 (fun q => W q i 1) x).re +
      ((Real.exp (x (i, 2)) : ℂ) *
        coordinateDerivative d i 1 (fun q => W q i 2) x).re)

end DedekindZetaZeroFree.KPCompactGreen.ScalarFluxDisintegration.Slice

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.CuspDivergence.TangentialRegularity
section






noncomputable section
open MeasureTheory
open scoped Classical Topology
namespace DedekindZetaZeroFree.KPCompactGreen.ScalarFluxDisintegration.Slice
open KPMeanZeroWeightedEnergy HyperbolicChart

private theorem smooth_real (d : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (real d) := by
  apply (contDiff_piLp 2).mpr
  intro ⟨i,k⟩
  fin_cases k
  · simpa [real, Function.comp_def] using Complex.reCLM.contDiff.comp
      (contDiff_fst.comp (contDiff_apply ℝ (fun _ => KPArch.H3) i))
  · simpa [real, Function.comp_def] using Complex.imCLM.contDiff.comp
      (contDiff_fst.comp (contDiff_apply ℝ (fun _ => KPArch.H3) i))
  · simpa [real, Function.comp_def] using contDiff_snd.comp (contDiff_apply ℝ (fun _ => KPArch.H3) i)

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
private theorem differential_smoothAt (d : ℕ) (g : Space d → ℂ) (x : Space d)
    (hg : ContDiffAt ℝ (⊤ : ℕ∞) g x) (i : Fin d) (k : Fin 3) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun q => differential d g q i k) x := by
  have hd (k : Fin 3) : ContDiffAt ℝ (⊤ : ℕ∞) (coordinateDerivative d i k g) x :=
    (hg.fderiv_right (by simp)).clm_apply contDiffAt_const
  have he : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : Space d => (Real.exp (q (i,2)) : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x
      ((EuclideanSpace.proj (𝕜 := ℝ) (i, (2 : Fin 3))).contDiff.contDiffAt.exp)
  fin_cases k
  · simpa [differential] using hd 2
  · simpa [differential] using he.mul (hd 0)
  · simpa [differential] using he.mul (hd 1)

private theorem flux_component_contDiff
    (d : ℕ) {T : ℝ} (u : KPArch.Space d → ℝ)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) u {z | T < KPCuspLogShape.meanHeight d z})
    (a : ℝ → ℝ) (ha : CompactRadialTest T a) (i : Fin d) (k : Fin 3) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : Space d =>
      (a (KPCuspLogShape.meanHeight d (arch d x)) : ℂ) *
        differential d (fun q => (u (arch d q) : ℂ)) x i k) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  let h : Space d → ℝ := fun x => KPCuspLogShape.meanHeight d (arch d x)
  have hh : ContDiff ℝ (⊤ : ℕ∞) h := (smooth_mean d).comp (smooth_arch d)
  by_cases hx : h x ∈ tsupport a
  · have hopen : IsOpen {z : KPArch.Space d | T < KPCuspLogShape.meanHeight d z} :=
      isOpen_lt continuous_const (smooth_mean d).continuous
    have hxT : T < h x := ha.2.2 hx
    have hu' : ContDiffAt ℝ (⊤ : ℕ∞) (fun q => (u (arch d q) : ℂ)) x :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp x
        ((hu.contDiffAt (hopen.mem_nhds hxT)).comp x (smooth_arch d).contDiffAt)
    exact (Complex.ofRealCLM.contDiff.comp (ha.1.comp hh)).contDiffAt.mul
      (differential_smoothAt d _ x hu' i k)
  · have hn : (tsupport a)ᶜ ∈ 𝓝 (h x) := (isClosed_tsupport a).isOpen_compl.mem_nhds hx
    have he : (fun q : Space d => (a (h q) : ℂ) *
        differential d (fun q => (u (arch d q) : ℂ)) q i k) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hh.continuous.continuousAt.preimage_mem_nhds hn] with q hq
      simp [image_eq_zero_of_notMem_tsupport hq]
    exact contDiffAt_const.congr_of_eventuallyEq he

theorem cutoff_flux_component_contDiff
    (d : ℕ) {T : ℝ} (u : KPArch.Space d → ℝ)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) u {z | T < KPCuspLogShape.meanHeight d z})
    (a : ℝ → ℝ) (ha : CompactRadialTest T a) (i : Fin d) (k : Fin 3) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => cutoffScalarFlux d u a x i k) :=
  flux_component_contDiff d u hu a ha i k

theorem cutoff_tangentialDivergence_contDiff
    {F : Type} [Field F] [NumberField F]
    {T : ℝ} (u : KPArch.Space (KPCuspLogShape.dimension F) → ℝ)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) u
      {z | T < KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F) z})
    (a : ℝ → ℝ) (ha : CompactRadialTest T a) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : KPCuspCharts.Coordinates F =>
      tangentialDivergence F (cutoffScalarFlux (KPCuspLogShape.dimension F) u a) p.1 p.2) := by
  let d := KPCuspLogShape.dimension F
  let W := cutoffScalarFlux d u a
  have hw (i : Fin d) (k : Fin 3) : ContDiff ℝ (⊤ : ℕ∞) (fun x => W x i k) :=
    flux_component_contDiff d u hu a ha i k
  have hc (i j : Fin d) (k : Fin 3) : ContDiff ℝ (⊤ : ℕ∞)
      (coordinateDerivative d j k (fun x => W x i 0)) :=
    ((hw i 0).fderiv_right (by simp)).clm_apply contDiff_const
  have hc' (i : Fin d) (j k : Fin 3) : ContDiff ℝ (⊤ : ℕ∞)
      (coordinateDerivative d i j (fun x => W x i k)) :=
    ((hw i k).fderiv_right (by simp)).clm_apply contDiff_const
  have he (i : Fin d) : ContDiff ℝ (⊤ : ℕ∞) (fun x : Space d => (Real.exp (x (i,2)) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      ((EuclideanSpace.proj (𝕜 := ℝ) (i, (2 : Fin 3))).contDiff.exp)
  have hx : ContDiff ℝ (⊤ : ℕ∞) (fun p : KPCuspCharts.Coordinates F =>
      real d (KPCuspCharts.toArch F p)) :=
    (smooth_real d).comp ((KPCuspCharts.toArch_contDiff F).of_le (by simp))
  unfold tangentialDivergence
  apply ContDiff.sum
  intro i hi
  have hs : ContDiff ℝ (⊤ : ℕ∞) (fun x : Space d =>
      ∑ j : Fin d, (coordinateDerivative d j 2 (fun q => W q i 0) x).re) := by
    apply ContDiff.sum
    intro j hj
    exact Complex.reCLM.contDiff.comp (hc i j 2)
  exact (((Complex.reCLM.contDiff.comp (hc i i 2)).sub (hs.div_const _)).add
    (Complex.reCLM.contDiff.comp ((he i).mul (hc' i 0 1)))).add
      (Complex.reCLM.contDiff.comp ((he i).mul (hc' i 1 2))) |>.comp hx

private theorem arch_real (d : ℕ) (z : KPArch.Space d) : arch d (real d z) = z := by
  ext i <;> simp [arch, real]

theorem cutoff_tangentialDivergence_eq_zero_of_notMem_tsupport
    {F : Type} [Field F] [NumberField F]
    (hd : 0 < KPCuspLogShape.dimension F)
    (u : KPArch.Space (KPCuspLogShape.dimension F) → ℝ)
    (a : ℝ → ℝ) (c : KPCuspCharts.Cross F) (t : ℝ)
    (ht : t ∉ tsupport a) :
    tangentialDivergence F (cutoffScalarFlux (KPCuspLogShape.dimension F) u a) c t = 0 := by
  let d := KPCuspLogShape.dimension F
  let x := real d (KPCuspCharts.toArch F (c,t))
  have hmean : KPCuspLogShape.meanHeight d (arch d x) = t := by
    rw [arch_real]
    exact KPCuspCharts.toArch_meanHeight F hd (c,t)
  have hh : Continuous (fun q : Space d => KPCuspLogShape.meanHeight d (arch d q)) := by
    unfold KPCuspLogShape.meanHeight
    apply Continuous.div_const
    apply continuous_finsetSum
    intro i hi
    exact (EuclideanSpace.proj (𝕜 := ℝ) (i, (2 : Fin 3))).continuous
  have he : (fun q : Space d => a (KPCuspLogShape.meanHeight d (arch d q)))
      =ᶠ[nhds x] (fun _ => 0) := by
    have hat := notMem_tsupport_iff_eventuallyEq.mp ht
    apply hat.comp_tendsto
    rw [← hmean]
    exact hh.continuousAt
  have hw (i : Fin d) (k : Fin 3) :
      (fun q => cutoffScalarFlux d u a q i k) =ᶠ[nhds x] (fun _ => 0) := by
    filter_upwards [he] with q hq
    simp only [cutoffScalarFlux, hq, Complex.ofReal_zero, zero_mul]
  have hder (i j : Fin d) (k l : Fin 3) :
      coordinateDerivative d j l (fun q => cutoffScalarFlux d u a q i k) x = 0 := by
    unfold coordinateDerivative
    rw [(hw i k).fderiv_eq]
    simp
  simp [tangentialDivergence, hder, d, x]

end DedekindZetaZeroFree.KPCompactGreen.ScalarFluxDisintegration.Slice

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.MetaplecticSectionCovariance
section






noncomputable section
open scoped NumberField Classical Topology
open NumberField MeasureTheory ValuativeRel
namespace DedekindZetaZeroFree.KPLiteralExceptionalResidue
open KPLiteralRaw

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

theorem norm_realLogPower (r : ℝ) (hr : 0 < r) (u : ℂ) :
    ‖KPGlobalExceptionalParameter.realLogPower r u‖ = r ^ u.re := by
  rw [KPGlobalExceptionalParameter.realLogPower, Complex.norm_exp, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Real.rpow_def_of_pos hr]
  ring_nf

theorem lambdaR_norm_eq (r : KPGlobalCenterRationalCharacter.R F ζ hζ) :
    ‖((KPGlobalCenterRationalCharacter.lambdaR F ζ hζ r : ℂˣ) : ℂ)‖ =
      (((KPGlobalTorusFunctionData.delta F ζ hζ r.val : NNReal) : ℝ)) ^ ((1 : ℝ) / 6) := by
  rw [KPGlobalCenterRationalCharacter.lambdaR_norm,
    KPGlobalCenterRationalCharacter.nu_formula]
  simp only [KPGlobalTorusFunctionData.delta, MonoidHom.comp_apply]

private theorem delta_pos (r : KPGlobalCenterRationalCharacter.R F ζ hζ) :
    (0 : ℝ) < ((KPGlobalTorusFunctionData.delta F ζ hζ r.val : NNReal) : ℝ) :=
  NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr
    (Units.ne_zero (KPGlobalTorusFunctionData.delta F ζ hζ r.val)))

theorem norm_val_covariance (K : Subgroup (G F ζ hζ)) (f : Flat F ζ hζ K) (s : ℂ)
    (r : KPGlobalCenterRationalCharacter.R F ζ hζ) (x : KPAdeles F) (g : G F ζ hζ) :
    ‖f.val s ((r.val.val * KPGlobalTorusFunctionData.N F ζ hζ x) * g)‖ =
      (((KPGlobalTorusFunctionData.delta F ζ hζ r.val : NNReal) : ℝ)) ^
        ((2 : ℝ) / 3 + s.re) * ‖f.val s g‖ := by
  rw [(f.property.1 s).2 r x g, norm_mul, norm_mul,
    norm_realLogPower _ (delta_pos F ζ hζ r) _, lambdaR_norm_eq F ζ hζ r]
  rw [← Real.rpow_add (delta_pos F ζ hζ r)]
  have hexp : ((1 / 2 + s).re + 1 / 6 : ℝ) = 2 / 3 + s.re := by
    rw [Complex.add_re]; norm_num; ring
  rw [hexp]

theorem val_N_invariant (K : Subgroup (G F ζ hζ)) (f : Flat F ζ hζ K) (s : ℂ)
    (x : KPAdeles F) (g : G F ζ hζ) :
    f.val s (KPGlobalTorusFunctionData.N F ζ hζ x * g) = f.val s g := by
  have h := (f.property.1 s).2 (1 : KPGlobalCenterRationalCharacter.R F ζ hζ) x g
  simpa [KPGlobalExceptionalParameter.realLogPower] using h

end DedekindZetaZeroFree.KPLiteralExceptionalResidue

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.RationalBorelCovariance
section








noncomputable section
open scoped NumberField Classical
namespace DedekindZetaZeroFree.KPLiteralExceptionalResidue
open KPLiteralRaw

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

theorem rationalLift_eq_constructed (γ : Matrix.ProjGenLinGroup (Fin 2) F) :
    rationalLift F ζ hζ γ =
      (KPGlobalResidualConstruction.ElementaryOutputs.rationalSplitting F ζ hζ).lift γ := by
  have h := (KPGlobalResidualConstruction.ElementaryOutputs.rationalSplitting F ζ hζ).on_matrix
    (Quotient.out γ)
  change _ = _ at h
  have he : Matrix.ProjGenLinGroup.mk (Quotient.out γ) = γ := Quotient.out_eq γ
  rw [he] at h
  exact h.symm

theorem rationalLift_mul (a b : Matrix.ProjGenLinGroup (Fin 2) F) :
    rationalLift F ζ hζ (a * b) = rationalLift F ζ hζ a * rationalLift F ζ hζ b := by
  simp only [rationalLift_eq_constructed, map_mul]

theorem rationalLift_diagonal (y : Fˣ) :
    rationalLift F ζ hζ
      (Matrix.ProjGenLinGroup.mk (KPGlobalTorusFunctionData.rationalDiagonal F y)) =
      (KPGlobalTorusFunctionData.s F ζ hζ y).val := by
  rw [rationalLift_eq_constructed]
  rfl

theorem rationalLift_unipotent (t : F) :
    rationalLift F ζ hζ (KPChamberBruhatTwoCells.rationalUnipotent F t) =
      KPGlobalTorusFunctionData.N F ζ hζ
        (algebraMap F (KPGlobalTorusFunctionData.Adeles F) t) := by
  rw [rationalLift_eq_constructed]
  change KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
    (KPAdelicCoverRestrictedProduct.rationalSection F ζ hζ (KubotaRankTwo.n F t)) = _
  exact congrArg (KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ)
    (KPRationalAdelicSplitting.N_rational F ζ hζ t).symm

theorem val_rational_diagonal_invariant (K : Subgroup (G F ζ hζ))
    (f : Flat F ζ hζ K) (s : ℂ) (y : Fˣ) (g : G F ζ hζ) :
    f.val s ((KPGlobalTorusFunctionData.s F ζ hζ y).val * g) = f.val s g := by
  let r := KPGlobalTorusPeriodizationInverse.rationalLift F ζ hζ y
  have h := (f.property.1 s).2 r 0 g
  have hN : KPGlobalTorusFunctionData.N F ζ hζ 0 = 1 :=
    (KPGlobalTorusFunctionData.Nhom F ζ hζ).map_one
  have hchar := KPGlobalCenterRationalCharacter.lambdaR_rational F ζ hζ y r rfl
  rw [hchar] at h
  simpa only [r, KPGlobalTorusPeriodizationInverse.rationalLift, hN, mul_one,
    KPGlobalTorusBorelTwistCompatibility.delta_rational, Units.val_one, NNReal.coe_one,
    KPGlobalExceptionalParameter.realLogPower, Real.log_one, Complex.ofReal_zero,
    mul_zero, Complex.exp_zero, one_mul] using h

private theorem upper_matrix_factorization (b : KPRationalFlag.borel F) :
    ∃ (y : Fˣ) (t : F), Matrix.ProjGenLinGroup.mk b.val =
      Matrix.ProjGenLinGroup.mk (KPGlobalTorusFunctionData.rationalDiagonal F y) *
        KPChamberBruhatTwoCells.rationalUnipotent F t := by
  have hb : b.val 1 0 = 0 := b.property
  have hdet : b.val 0 0 * b.val 1 1 ≠ 0 := by
    have h := Units.ne_zero (Matrix.GeneralLinearGroup.det b.val)
    simpa [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, hb] using h
  have ha := (mul_ne_zero_iff.mp hdet).1
  have hd := (mul_ne_zero_iff.mp hdet).2
  let y : Fˣ := Units.mk0 (b.val 0 0 / b.val 1 1) (div_ne_zero ha hd)
  refine ⟨y, b.val 0 1 / b.val 0 0, ?_⟩
  unfold KPChamberBruhatTwoCells.rationalUnipotent
  rw [← map_mul]
  apply Eq.symm
  apply Matrix.ProjGenLinGroup.mk_eq_mk_iff.mpr
  refine ⟨Units.mk0 (b.val 1 1) hd, ?_⟩
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [KPGlobalTorusFunctionData.rationalDiagonal, y,
      Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_scalar,
      Matrix.mul_apply, Fin.sum_univ_two, hb] <;> field_simp <;> ring

theorem val_rational_borel_invariant (K : Subgroup (G F ζ hζ))
    (f : Flat F ζ hζ K) (s : ℂ)
    (b : KPChamberBruhatTwoCells.rationalBorel F) (g : G F ζ hζ) :
    f.val s (rationalLift F ζ hζ b.val * g) = f.val s g := by
  obtain ⟨B, hB, he⟩ := b.property
  obtain ⟨y, t, ht⟩ := upper_matrix_factorization F ⟨B, hB⟩
  rw [← he, ht, rationalLift_mul, rationalLift_diagonal, rationalLift_unipotent, mul_assoc]
  rw [val_rational_diagonal_invariant, val_N_invariant]

theorem literal_scalar_rational_borel_invariant (K : Subgroup (G F ζ hζ))
    (f : Flat F ζ hζ K) (s : ℂ) :
    KPChamberBruhatTwoCells.ScalarRationalBorelInvariant F
      (KPGlobalResidualConstruction.ElementaryOutputs.rationalSplitting F ζ hζ).lift
      (f.val s) := by
  intro b g
  rw [← rationalLift_eq_constructed]
  exact val_rational_borel_invariant F ζ hζ K f s b g

theorem val_rationalCoset_out_eq (K : Subgroup (G F ζ hζ))
    (f : Flat F ζ hζ K) (s : ℂ)
    (a : Matrix.ProjGenLinGroup (Fin 2) F) (g : G F ζ hζ) :
    f.val s (rationalLift F ζ hζ
      (Quotient.out (KPChamberBruhatTwoCells.rationalCoset F a)) * g) =
      f.val s (rationalLift F ζ hζ a * g) := by
  simp only [rationalLift_eq_constructed]
  exact KPChamberBruhatTwoCells.rationalTerm_eq F _ (f.val s)
    (literal_scalar_rational_borel_invariant F ζ hζ K f s) g a

end DedekindZetaZeroFree.KPLiteralExceptionalResidue

end

section

noncomputable section
open scoped Classical NumberField
namespace DedekindZetaZeroFree.KPGlobalResidualKernel.ChamberNorm.Actual
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

 abbrev rational :=
  (KPGlobalResidualConstruction.ElementaryOutputs.rationalSplitting F ζ hζ).lift

private theorem section_unipotent_invariant (s : ℂ)
    (v : KPMsRationalCompactCrossPairing.Source F ζ hζ s)
    (a : KPGlobalTorusFunctionData.Adeles F)
    (g : KPGlobalTorusFunctionData.G F ζ hζ) :
    v.val (KPGlobalTorusFunctionData.N F ζ hζ a * g) = v.val g := by
  have h := v.property 1 a g
  simpa [KPGlobalTorusFunctionData.deltaHalf] using h

private theorem rational_unipotent (t : F) :
    rational F ζ hζ (KPChamberBruhatTwoCells.rationalUnipotent F t) =
      KPGlobalTorusFunctionData.Nhom F ζ hζ
        (Multiplicative.ofAdd (algebraMap F (KPGlobalTorusFunctionData.Adeles F) t)) := by
  change KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
    (KPAdelicCoverRestrictedProduct.rationalSection F ζ hζ (KubotaRankTwo.n F t)) = _
  change KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ _ =
    KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
      (KPRationalAdelicSplitting.N F ζ hζ _)
  exact congrArg (KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ)
    (KPRationalAdelicSplitting.N_rational F ζ hζ t).symm

 theorem compatible_unipotent :
    KPChamberBruhatTwoCells.CompatibleUnipotentLift F (rational F ζ hζ)
      (KPGlobalTorusFunctionData.Nhom F ζ hζ) := rational_unipotent F ζ hζ

private theorem unsigned_weyl :
    rational F ζ hζ (Matrix.ProjGenLinGroup.mk (KPStandardLocalRootLifts.weylSwap F)) =
      KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
        (KPCubicCoverConstruction.adelicW F ζ hζ) := by
  change KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
    (KPAdelicCoverRestrictedProduct.rationalSection F ζ hζ _) = _
  exact congrArg (KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ)
    (KPRationalAdelicSplitting.W_rational F ζ hζ).symm

private theorem section_rational_diagonal_invariant (s : ℂ)
    (v : KPMsRationalCompactCrossPairing.Source F ζ hζ s)
    (y : Fˣ) (g : KPGlobalTorusFunctionData.G F ζ hζ) :
    v.val ((KPGlobalTorusFunctionData.s F ζ hζ y).val * g) = v.val g := by
  let t : (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ s).H :=
    KPGlobalTorusPeriodizationInverse.rationalLift F ζ hζ y
  have h := v.property t 0 g
  have hN : KPGlobalTorusFunctionData.N F ζ hζ 0 = 1 :=
    (KPGlobalTorusFunctionData.Nhom F ζ hζ).map_one
  have hchar : ((KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ s).character t : ℂ) = 1 := by
    change ((KPGlobalCenterRationalCharacter.lambdaR F ζ hζ
      (KPGlobalTorusPeriodizationInverse.rationalLift F ζ hζ y) *
      KPGlobalTorusBorelTwistCompatibility.normCharacter F ζ hζ s
        (KPGlobalTorusFunctionData.s F ζ hζ y)) : ℂ) = 1
    rw [(KPGlobalTorusPeriodizationInverse.rational_representative_character F ζ hζ y).1,
      KPGlobalTorusBorelTwistCompatibility.normCharacter_rational]
    simp
  rw [hchar] at h
  simpa only [t, KPGlobalTorusPeriodizationInverse.rationalLift, hN, mul_one,
    KPGlobalTorusFunctionData.deltaHalf,
    KPGlobalTorusBorelTwistCompatibility.delta_rational, Units.val_one,
    NNReal.coe_one, Real.sqrt_one, Complex.ofReal_one, hchar, one_mul] using h

 theorem section_signed_weyl (s : ℂ)
    (v : KPMsRationalCompactCrossPairing.Source F ζ hζ s)
    (g : KPGlobalTorusFunctionData.G F ζ hζ) :
    v.val (rational F ζ hζ (KPChamberBruhatTwoCells.rationalWeyl F) * g) =
      v.val (KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
        (KPCubicCoverConstruction.adelicW F ζ hζ) * g) := by
  have hmatrix : KPChamberBruhatTwoCells.rationalWeyl F =
      Matrix.ProjGenLinGroup.mk (KPGlobalTorusFunctionData.rationalDiagonal F (-1)) *
        Matrix.ProjGenLinGroup.mk (KPStandardLocalRootLifts.weylSwap F) := by
    rw [← map_mul]
    unfold KPChamberBruhatTwoCells.rationalWeyl
    congr 1
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [KPChamberBruhatTwoCells.rationalWeyl,
        KPGlobalTorusFunctionData.rationalDiagonal, KPStandardLocalRootLifts.weylSwap,
        Matrix.mul_apply, Fin.sum_univ_two]
  rw [hmatrix, map_mul, unsigned_weyl, mul_assoc]
  change v.val ((KPGlobalTorusFunctionData.s F ζ hζ (-1)).val * _) = _
  exact section_rational_diagonal_invariant F ζ hζ s v (-1) _

private theorem upper_matrix_factorization
    (b : KPRationalFlag.borel F) :
    ∃ (y : Fˣ) (t : F), Matrix.ProjGenLinGroup.mk b.val =
      Matrix.ProjGenLinGroup.mk (KPGlobalTorusFunctionData.rationalDiagonal F y) *
        KPChamberBruhatTwoCells.rationalUnipotent F t := by
  have hb : b.val 1 0 = 0 := b.property
  have hdet : b.val 0 0 * b.val 1 1 ≠ 0 := by
    have h := Units.ne_zero (Matrix.GeneralLinearGroup.det b.val)
    simpa [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, hb] using h
  have ha := (mul_ne_zero_iff.mp hdet).1
  have hd := (mul_ne_zero_iff.mp hdet).2
  let y : Fˣ := Units.mk0 (b.val 0 0 / b.val 1 1) (div_ne_zero ha hd)
  refine ⟨y, b.val 0 1 / b.val 0 0, ?_⟩
  unfold KPChamberBruhatTwoCells.rationalUnipotent
  rw [← map_mul]
  apply Eq.symm
  apply Matrix.ProjGenLinGroup.mk_eq_mk_iff.mpr
  refine ⟨Units.mk0 (b.val 1 1) hd, ?_⟩
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [KPGlobalTorusFunctionData.rationalDiagonal, y,
      Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_scalar,
      Matrix.mul_apply, Fin.sum_univ_two, hb] <;> field_simp <;> ring

 theorem scalar_rational_borel_invariant (s : ℂ)
    (v : KPMsRationalCompactCrossPairing.Source F ζ hζ s) :
    KPChamberBruhatTwoCells.ScalarRationalBorelInvariant F (rational F ζ hζ) v.val := by
  intro b g
  obtain ⟨B, hB, he⟩ := b.property
  obtain ⟨y, t, ht⟩ := upper_matrix_factorization F ⟨B, hB⟩
  rw [← he, ht, map_mul, rational_unipotent, mul_assoc]
  change v.val ((KPGlobalTorusFunctionData.s F ζ hζ y).val *
    (KPGlobalTorusFunctionData.N F ζ hζ _ * g)) = _
  rw [section_rational_diagonal_invariant, section_unipotent_invariant]

end DedekindZetaZeroFree.KPGlobalResidualKernel.ChamberNorm.Actual

end
end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.NormalizedTorusProfiles
section






noncomputable section
open scoped NumberField Classical Topology
namespace DedekindZetaZeroFree.KPLiteralExceptionalResidue
open KPLiteralRaw

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

def normalizedTorusProfile (K : Subgroup (G F ζ hζ)) (f : Flat F ζ hζ K)
    (t : KPGlobalTorusFunctionData.E F ζ hζ) (k : K) : ℝ :=
  ‖f.val 0 (t.val * k.val)‖ /
    (((KPGlobalTorusFunctionData.delta F ζ hζ t : NNReal) : ℝ)) ^ ((2 : ℝ) / 3)

private theorem torus_delta_pos (t : KPGlobalTorusFunctionData.E F ζ hζ) :
    (0 : ℝ) < ((KPGlobalTorusFunctionData.delta F ζ hζ t : NNReal) : ℝ) :=
  NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr
    (Units.ne_zero (KPGlobalTorusFunctionData.delta F ζ hζ t)))

theorem normalizedTorusProfile_R_invariant (K : Subgroup (G F ζ hζ))
    (f : Flat F ζ hζ K) (r : R F ζ hζ)
    (t : KPGlobalTorusFunctionData.E F ζ hζ) (k : K) :
    normalizedTorusProfile F ζ hζ K f (r.val * t) k =
      normalizedTorusProfile F ζ hζ K f t k := by
  have hN : KPGlobalTorusFunctionData.N F ζ hζ 0 = 1 :=
    (KPGlobalTorusFunctionData.Nhom F ζ hζ).map_one
  have h := norm_val_covariance F ζ hζ K f 0 r 0 (t.val * k.val)
  simp only [hN, mul_one, Complex.zero_re, add_zero] at h
  unfold normalizedTorusProfile
  rw [Subgroup.coe_mul, mul_assoc, h, map_mul, Units.val_mul, NNReal.coe_mul,
    Real.mul_rpow (torus_delta_pos F ζ hζ r.val).le (torus_delta_pos F ζ hζ t).le]
  exact mul_div_mul_left _ _ (ne_of_gt (Real.rpow_pos_of_pos
    (torus_delta_pos F ζ hζ r.val) _))

theorem normalizedTorusProfile_continuous (K : Subgroup (G F ζ hζ))
    (f : Flat F ζ hζ K) :
    Continuous (fun p : KPGlobalTorusFunctionData.E F ζ hζ × K =>
      normalizedTorusProfile F ζ hζ K f p.1 p.2) := by
  have hn : Continuous (fun t : KPGlobalTorusFunctionData.E F ζ hζ =>
      ((KPGlobalCenterRationalCharacter.nu F ζ hζ t : NNReal) : ℝ)) :=
    NNReal.continuous_coe.comp (Units.continuous_val.comp
      (KPGlobalCenterRationalCharacter.nu_continuous F ζ hζ))
  have hd : Continuous (fun t : KPGlobalTorusFunctionData.E F ζ hζ =>
      ((KPGlobalTorusFunctionData.delta F ζ hζ t : NNReal) : ℝ)) := by
    have he : (fun t : KPGlobalTorusFunctionData.E F ζ hζ =>
        ((KPGlobalTorusFunctionData.delta F ζ hζ t : NNReal) : ℝ)) =
        (fun t => ((KPGlobalCenterRationalCharacter.nu F ζ hζ t : NNReal) : ℝ) ^
          (6 : ℝ)) := by
      funext t
      rw [KPGlobalCenterRationalCharacter.nu_formula]
      change _ = (((KPGlobalTorusFunctionData.delta F ζ hζ t : NNReal) : ℝ) ^
        ((1 : ℝ) / 6)) ^ (6 : ℝ)
      rw [← Real.rpow_mul (torus_delta_pos F ζ hζ t).le]
      norm_num
    rw [he]
    exact hn.rpow_const (fun t => Or.inl (ne_of_gt
      (KPGlobalCenterRationalCharacter.nu_positive F ζ hζ t)))
  unfold normalizedTorusProfile
  apply Continuous.div
  · exact ((f.property.1 0).1.1.comp
      ((continuous_subtype_val.comp continuous_fst).mul
        (continuous_subtype_val.comp continuous_snd))).norm
  · exact (hd.comp continuous_fst).rpow_const (fun p => Or.inl
      (ne_of_gt (torus_delta_pos F ζ hζ p.1)))
  · intro p
    exact ne_of_gt (Real.rpow_pos_of_pos (torus_delta_pos F ζ hζ p.1) _)

theorem norm_val_torus_compact (K : Subgroup (G F ζ hζ)) (f : Flat F ζ hζ K)
    (s : ℂ) (t : KPGlobalTorusFunctionData.E F ζ hζ) (k : K) :
    ‖f.val s (t.val * k.val)‖ =
      (((KPGlobalTorusFunctionData.delta F ζ hζ t : NNReal) : ℝ)) ^
        ((2 : ℝ) / 3 + s.re) * normalizedTorusProfile F ζ hζ K f t k := by
  rw [f.property.2.1 s t k, norm_mul, norm_realLogPower _
    (torus_delta_pos F ζ hζ t), normalizedTorusProfile,
    Real.rpow_add (torus_delta_pos F ζ hζ t)]
  field_simp

end DedekindZetaZeroFree.KPLiteralExceptionalResidue

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.RationalInvariance
section






noncomputable section
open scoped NumberField Classical Topology
open NumberField MeasureTheory ValuativeRel
namespace DedekindZetaZeroFree.KPLiteralExceptionalResidue.ResidueAutomorphy
open KPLiteralRaw

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

 def cosetRight (γ : Matrix.ProjGenLinGroup (Fin 2) F) :
    KPChamberBruhatTwoCells.RationalQuotient F ≃
      KPChamberBruhatTwoCells.RationalQuotient F :=
  Quotient.congr (Equiv.mulRight γ) (by
    intro a b
    simp only [QuotientGroup.rightRel_apply]
    change b * a⁻¹ ∈ KPChamberBruhatTwoCells.rationalBorel F ↔
      (b * γ) * (a * γ)⁻¹ ∈ KPChamberBruhatTwoCells.rationalBorel F
    simp only [mul_inv_rev, mul_assoc, mul_inv_cancel_left])

theorem eisenstein_rational (K : Subgroup (G F ζ hζ))
    (f : Flat F ζ hζ K) (s : ℂ) (hs : (1 : ℝ) / 3 < s.re)
    (γ : Matrix.ProjGenLinGroup (Fin 2) F) (g : G F ζ hζ) :
    eisenstein F ζ hζ K f s (rationalLift F ζ hζ γ * g) =
      eisenstein F ζ hζ K f s g := by
  let e := cosetRight F γ
  unfold eisenstein
  rw [← e.tsum_eq (fun c => f.val s (rationalLift F ζ hζ (Quotient.out c) * g))]
  apply tsum_congr
  intro c
  have he : e c = KPChamberBruhatTwoCells.rationalCoset F (Quotient.out c * γ) := by
    change (cosetRight F γ) c = _
    conv_lhs => rw [← Quotient.out_eq c]
    rfl
  rw [he, val_rationalCoset_out_eq, rationalLift_mul, mul_assoc]

end DedekindZetaZeroFree.KPLiteralExceptionalResidue.ResidueAutomorphy

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Whittaker.CompactRepresentativePeriods
section







noncomputable section
open scoped Classical NumberField Topology
open NumberField MeasureTheory

namespace DedekindZetaZeroFree.KPLiteralPeriod.ConstantTermCovariance.CompactPeriodDescent

theorem extension_of_compact_period
    {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (q : C(X, Y)) (hq : Function.Surjective q)
    (μ : Measure Y) [IsFiniteMeasure μ] :
    ∃ L : C(X, ℂ) →L[ℂ] ℂ, ∀ f : C(Y, ℂ),
      L (f.comp q) = ∫ y, f y ∂μ := by
  let T : C(Y, ℂ) →L[ℂ] C(X, ℂ) := ContinuousMap.compCLM ℂ ℂ q
  have hT : Function.Injective T := by
    intro f g h
    apply ContinuousMap.ext
    intro y
    obtain ⟨x, rfl⟩ := hq y
    exact congrArg (fun a : C(X, ℂ) => a x) h
  let inv : T.toLinearMap.range →ₗ[ℂ] C(Y, ℂ) :=
    (LinearEquiv.ofInjective T.toLinearMap hT).symm.toLinearMap
  have heq (f : T.toLinearMap.range) (x : X) : inv f (q x) = f.val x := by
    have h := (LinearEquiv.ofInjective T.toLinearMap hT).apply_symm_apply f
    exact congrArg (fun a : T.toLinearMap.range => a.val x) h
  let l : T.toLinearMap.range →ₗ[ℂ] ℂ :=
    { toFun := fun f => ∫ y, inv f y ∂μ
      map_add' := by
        intro f g
        simp only [map_add, ContinuousMap.coe_add, Pi.add_apply]
        exact integral_add
          ((inv f).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          ((inv g).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      map_smul' := by
        intro z f
        simp only [map_smul, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul]
        exact integral_const_mul z _ }
  have hb (f : T.toLinearMap.range) : ‖l f‖ ≤ μ.real Set.univ * ‖f‖ := by
    change ‖∫ y, inv f y ∂μ‖ ≤ μ.real Set.univ * ‖f‖
    rw [mul_comm]
    apply norm_integral_le_of_norm_le_const
    apply Filter.Eventually.of_forall
    intro y
    obtain ⟨x, rfl⟩ := hq y
    rw [heq]
    exact f.val.norm_coe_le_norm x
  let lc := l.mkContinuous (μ.real Set.univ) hb
  obtain ⟨L, hL, _⟩ := exists_extension_norm_eq T.toLinearMap.range lc
  refine ⟨L, fun f => ?_⟩
  have h := hL ((LinearEquiv.ofInjective T.toLinearMap hT) f)
  change L (T f) = ∫ y, inv ((LinearEquiv.ofInjective T.toLinearMap hT) f) y ∂μ at h
  have hi : inv ((LinearEquiv.ofInjective T.toLinearMap hT) f) = f :=
    (LinearEquiv.ofInjective T.toLinearMap hT).symm_apply_apply f
  rw [hi] at h
  exact h

end DedekindZetaZeroFree.KPLiteralPeriod.ConstantTermCovariance.CompactPeriodDescent

namespace DedekindZetaZeroFree.KPLiteralPeriod.ConstantTermCovariance.QuotientUpperOrbit
open KPLiteralRaw

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

theorem upper_fiber_eq (θ : Functions F ζ hζ)
    (hθ : ∀ (γ : Matrix.ProjGenLinGroup (Fin 2) F) g, θ (rationalLift F ζ hζ γ * g) = θ g)
    (g : G F ζ hζ) (x : KPAdeles F) :
    θ (KPGlobalTorusFunctionData.N F ζ hζ
        (Quotient.out (QuotientAddGroup.mk x : KPAdditiveQuotient F)) * g) =
      θ (KPGlobalTorusFunctionData.N F ζ hζ x * g) := by
  obtain ⟨r, hr⟩ := QuotientAddGroup.mk_out_eq_add
    (AdeleRing.principalSubgroup (𝓞 F) F) x
  obtain ⟨t, ht⟩ := r.property
  rw [hr, ← ht, add_comm, KPGlobalTorusFunctionData.N_add, mul_assoc,
    ← KPLiteralExceptionalResidue.rationalLift_unipotent]
  exact hθ _ _

theorem compact_additive_representatives :
    ∃ X : Set (KPAdeles F), IsCompact X ∧
      (QuotientAddGroup.mk : KPAdeles F → KPAdditiveQuotient F) '' X = Set.univ := by
  obtain ⟨B, hB, hcover⟩ := KPAdelicQuotient.exists_compact_infinite_cover F
  let X : Set (KPAdeles F) :=
    B ×ˢ (KPAdelicTopology.integralAdeles F : Set (KPAdelicTopology.FiniteAdeles F))
  refine ⟨X, hB.prod (KPAdelicTopology.integralAdeles_isCompact F), ?_⟩
  change KPAdelicQuotient.quotientMap F '' X = Set.univ
  exact hcover

end DedekindZetaZeroFree.KPLiteralPeriod.ConstantTermCovariance.QuotientUpperOrbit

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Torus.RationalQuotientCompactnessAndProfiles
section






noncomputable section
open scoped NumberField Classical Topology
open NumberField
namespace DedekindZetaZeroFree.KPLiteralExceptionalResidue
open KPLiteralRaw
open KPGlobalTorusFunctionData
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

theorem actualTorusProjection_surjective :
    Function.Surjective (KPGlobalTorusFunctionData.p F ζ hζ) := by
  intro y
  obtain ⟨g, hg⟩ := KPAdelicCoverRestrictedProduct.pglProjection_surjective F ζ hζ
    (KPGlobalCubicIdelePairing.diagonalPGL F y)
  let A := KPGlobalCubicIdelePairing.diagonalMatrix F y
  have hm : g ∈ KPGlobalTorusFunctionData.E F ζ hζ := by
    change KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ g ∈
      KPGlobalTorusFunctionData.ordinaryTorus F
    rw [hg]
    exact ⟨A, rfl, by simp [A, KPGlobalCubicIdelePairing.diagonalMatrix],
      by simp [A, KPGlobalCubicIdelePairing.diagonalMatrix]⟩
  refine ⟨⟨g, hm⟩, ?_⟩
  apply Units.ext
  change (KPGlobalTorusFunctionData.torusRatio F
    ⟨KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ g, hm⟩ : KPAdeles F) = _
  have h10 : A 1 0 = 0 := by simp [A, KPGlobalCubicIdelePairing.diagonalMatrix]
  have h01 : A 0 1 = 0 := by simp [A, KPGlobalCubicIdelePairing.diagonalMatrix]
  have hA : QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F) A =
      KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ g := hg.symm
  rw [KPGlobalTorusFunctionData.ratio_formula F
    ⟨KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ g, hm⟩ A hA h10 h01]
  have h11 : (KPGlobalTorusFunctionData.diagonal_entries_units F A h10 h01).2.unit = 1 := by
    apply Units.ext
    rw [IsUnit.unit_spec]
    simp [A, KPGlobalCubicIdelePairing.diagonalMatrix]
  rw [h11, inv_one, Units.val_one, mul_one, IsUnit.unit_spec]
  rfl

private theorem ratio_val_formula (A : KPGlobalTorusFunctionData.AdelicMatrixGroup F) (h10 : A 1 0 = 0) (h01 : A 0 1 = 0) :
    ((diagonal_entries_units F A h10 h01).1.unit : Adeles F) *
      ↑((diagonal_entries_units F A h10 h01).2.unit)⁻¹ = A 0 0 * A⁻¹ 1 1 := by
  have hi : (A⁻¹ : KPGlobalTorusFunctionData.AdelicMatrixGroup F) 1 1 =
      ↑((diagonal_entries_units F A h10 h01).2.unit)⁻¹ := by
    have hh := congrArg (fun M : Matrix (Fin 2) (Fin 2) (Adeles F) => M 1 1) A.val_inv
    simp only [Matrix.mul_apply, Fin.sum_univ_two, h10, zero_mul, zero_add,
      Matrix.one_apply_eq] at hh
    apply (diagonal_entries_units F A h10 h01).2.mul_left_cancel
    change A.val 1 1 * A.inv 1 1 = _
    calc
      _ = 1 := hh
      _ = _ := by
        simpa only [IsUnit.unit_spec] using
          ((diagonal_entries_units F A h10 h01).2.unit.mul_inv).symm
  rw [hi, IsUnit.unit_spec]

private theorem ratio_inverse_formula (A : KPGlobalTorusFunctionData.AdelicMatrixGroup F) (h10 : A 1 0 = 0) (h01 : A 0 1 = 0) :
    (↑(((diagonal_entries_units F A h10 h01).1.unit *
      ((diagonal_entries_units F A h10 h01).2.unit)⁻¹)⁻¹) : Adeles F) = A 1 1 * A⁻¹ 0 0 := by
  have hi : (A⁻¹ : KPGlobalTorusFunctionData.AdelicMatrixGroup F) 0 0 =
      ↑((diagonal_entries_units F A h10 h01).1.unit)⁻¹ := by
    have hh := congrArg (fun M : Matrix (Fin 2) (Fin 2) (Adeles F) => M 0 0) A.val_inv
    simp only [Matrix.mul_apply, Fin.sum_univ_two, h01, zero_mul, add_zero,
      Matrix.one_apply_eq] at hh
    apply (diagonal_entries_units F A h10 h01).1.mul_left_cancel
    change A.val 0 0 * A.inv 0 0 = _
    calc
      _ = 1 := hh
      _ = _ := by
        simpa only [IsUnit.unit_spec] using
          ((diagonal_entries_units F A h10 h01).1.unit.mul_inv).symm
  simp only [mul_inv_rev, inv_inv, Units.val_mul]
  rw [hi, IsUnit.unit_spec]

 def ordinaryDiagonal (y : Ideles F) : ordinaryTorus F :=
  ⟨KPGlobalCubicIdelePairing.diagonalPGL F y,
    ⟨KPGlobalCubicIdelePairing.diagonalMatrix F y, rfl, by
      simp [KPGlobalCubicIdelePairing.diagonalMatrix], by
      simp [KPGlobalCubicIdelePairing.diagonalMatrix]⟩⟩

 theorem ordinaryRatio_diagonal (y : Ideles F) :
    torusRatio F (ordinaryDiagonal F y) = y := by
  apply Units.ext
  rw [ratio_formula F _ (KPGlobalCubicIdelePairing.diagonalMatrix F y) rfl
    (by simp [KPGlobalCubicIdelePairing.diagonalMatrix])
    (by simp [KPGlobalCubicIdelePairing.diagonalMatrix])]
  rw [ratio_val_formula F _ (by simp [KPGlobalCubicIdelePairing.diagonalMatrix])
    (by simp [KPGlobalCubicIdelePairing.diagonalMatrix])]
  simp [KPGlobalCubicIdelePairing.diagonalMatrix]

 theorem ordinaryDiagonal_continuous : Continuous (ordinaryDiagonal F) := by
  apply Continuous.subtype_mk
  apply QuotientGroup.continuous_mk.comp
  apply Units.continuous_iff.mpr
  constructor
  · exact continuous_matrix (fun i j => by
      fin_cases i <;> fin_cases j <;>
        simp [KPGlobalCubicIdelePairing.diagonalPGL,
          KPGlobalCubicIdelePairing.diagonalHom,
          KPGlobalCubicIdelePairing.diagonalMatrix] <;> fun_prop)
  · exact continuous_matrix (fun i j => by
      fin_cases i <;> fin_cases j <;>
        simp [KPGlobalCubicIdelePairing.diagonalPGL,
          KPGlobalCubicIdelePairing.diagonalHom,
          KPGlobalCubicIdelePairing.diagonalMatrix] <;> fun_prop)

private theorem diagonal_preimage (A : KPGlobalTorusFunctionData.AdelicMatrixGroup F)
    (hA : QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F) A ∈
      ordinaryTorus F) : A 1 0 = 0 ∧ A 0 1 = 0 := by
  obtain ⟨B, he, h10, h01⟩ := hA
  obtain ⟨c, hc, rfl⟩ := (QuotientGroup.mk'_eq_mk' _).mp he
  obtain ⟨u, rfl⟩ := hc
  constructor <;> simp [Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar, Matrix.diagonal, h10, h01]

 theorem ordinaryRatio_continuous : Continuous (torusRatio F) := by
  let q := QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F)
  have hq := (QuotientGroup.isOpenQuotientMap_mk (N :=
    KPAdelicCoverRestrictedProduct.scalarSubgroup F)).restrictPreimage
      (ordinaryTorus F : Set (KPAdelicCoverRestrictedProduct.AdelicPGL2 F))
  apply hq.isQuotientMap.continuous_iff.mpr
  apply Units.continuous_iff.mpr
  constructor
  · change Continuous (fun a : {A : KPGlobalTorusFunctionData.AdelicMatrixGroup F // q A ∈ ordinaryTorus F} =>
        (torusRatio F ⟨q a.val, a.property⟩ : Adeles F))
    have he : (fun a : {A : KPGlobalTorusFunctionData.AdelicMatrixGroup F // q A ∈ ordinaryTorus F} =>
        (torusRatio F ⟨q a.val, a.property⟩ : Adeles F)) =
        (fun a => a.val 0 0 * a.val⁻¹ 1 1) := by
      funext a
      rw [ratio_formula F _ a.val rfl (diagonal_preimage F a.val a.property).1
        (diagonal_preimage F a.val a.property).2, ratio_val_formula F _
          (diagonal_preimage F a.val a.property).1
          (diagonal_preimage F a.val a.property).2]
    rw [he]
    have hv : Continuous (fun a : KPGlobalTorusFunctionData.AdelicMatrixGroup F =>
        (a.val : Matrix (Fin 2) (Fin 2) (Adeles F))) := Units.continuous_val
    have hi : Continuous (fun a : KPGlobalTorusFunctionData.AdelicMatrixGroup F =>
        (a.inv : Matrix (Fin 2) (Fin 2) (Adeles F))) := Units.continuous_coe_inv
    exact ((hv.comp continuous_subtype_val).matrix_elem 0 0).mul
      ((hi.comp continuous_subtype_val).matrix_elem 1 1)
  · change Continuous (fun a : {A : KPGlobalTorusFunctionData.AdelicMatrixGroup F // q A ∈ ordinaryTorus F} =>
        (↑((torusRatio F ⟨q a.val, a.property⟩)⁻¹) : Adeles F))
    have he : (fun a : {A : KPGlobalTorusFunctionData.AdelicMatrixGroup F // q A ∈ ordinaryTorus F} =>
        (↑((torusRatio F ⟨q a.val, a.property⟩)⁻¹) : Adeles F)) =
        (fun a => a.val 1 1 * a.val⁻¹ 0 0) := by
      funext a
      have hf : torusRatio F ⟨q a.val, a.property⟩ =
        (diagonal_entries_units F a.val (diagonal_preimage F a.val a.property).1
          (diagonal_preimage F a.val a.property).2).1.unit *
        ((diagonal_entries_units F a.val (diagonal_preimage F a.val a.property).1
          (diagonal_preimage F a.val a.property).2).2.unit)⁻¹ := by
        apply Units.ext
        exact ratio_formula F _ a.val rfl (diagonal_preimage F a.val a.property).1
          (diagonal_preimage F a.val a.property).2
      rw [hf, ratio_inverse_formula F _
        (diagonal_preimage F a.val a.property).1
        (diagonal_preimage F a.val a.property).2]
    rw [he]
    have hv : Continuous (fun a : KPGlobalTorusFunctionData.AdelicMatrixGroup F =>
        (a.val : Matrix (Fin 2) (Fin 2) (Adeles F))) := Units.continuous_val
    have hi : Continuous (fun a : KPGlobalTorusFunctionData.AdelicMatrixGroup F =>
        (a.inv : Matrix (Fin 2) (Fin 2) (Adeles F))) := Units.continuous_coe_inv
    exact ((hv.comp continuous_subtype_val).matrix_elem 1 1).mul
      ((hi.comp continuous_subtype_val).matrix_elem 0 0)

 theorem ordinaryDiagonal_ratio (t : ordinaryTorus F) :
    ordinaryDiagonal F (torusRatio F t) = t := by
  obtain ⟨A, hA, h10, h01⟩ := t.property
  have hf : torusRatio F t = (diagonal_entries_units F A h10 h01).1.unit *
      ((diagonal_entries_units F A h10 h01).2.unit)⁻¹ := by
    apply Units.ext
    exact ratio_formula F t A hA h10 h01
  apply Subtype.ext
  change KPGlobalCubicIdelePairing.diagonalPGL F (torusRatio F t) = t.val
  rw [hf, ← hA]
  apply (QuotientGroup.mk'_eq_mk' _).mpr
  refine ⟨Matrix.GeneralLinearGroup.scalar (Fin 2)
    (diagonal_entries_units F A h10 h01).2.unit, ⟨_, rfl⟩, ?_⟩
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [KPGlobalCubicIdelePairing.diagonalMatrix,
      KPGlobalCubicIdelePairing.diagonalPGL, KPGlobalCubicIdelePairing.diagonalHom,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.GeneralLinearGroup.coe_scalar,
      Matrix.scalar, Matrix.diagonal, h10, h01, IsUnit.unit_spec]
  rw [mul_assoc]
  have hc := (diagonal_entries_units F A h10 h01).2.unit.inv_mul
  rw [IsUnit.unit_spec] at hc
  rw [hc, mul_one]

 def ordinaryTorusHomeomorph : ordinaryTorus F ≃ₜ Ideles F where
  toFun := torusRatio F
  invFun := ordinaryDiagonal F
  left_inv := ordinaryDiagonal_ratio F
  right_inv := ordinaryRatio_diagonal F
  continuous_toFun := ordinaryRatio_continuous F
  continuous_invFun := ordinaryDiagonal_continuous F

theorem actualTorusProjection_topology :
    Continuous (KPGlobalTorusFunctionData.p F ζ hζ) ∧
      IsOpenMap (KPGlobalTorusFunctionData.p F ζ hζ) := by
  have hc := (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.2
  have hr := hc.isOpenMap.restrictPreimage
    (ordinaryTorus F : Set (KPAdelicCoverRestrictedProduct.AdelicPGL2 F))
  have ht := hc.continuous.restrictPreimage
    (s := (ordinaryTorus F : Set (KPAdelicCoverRestrictedProduct.AdelicPGL2 F)))
  exact ⟨(ordinaryRatio_continuous F).comp ht,
    (ordinaryTorusHomeomorph F).isOpenMap.comp hr⟩

theorem actualR_normal : (KPGlobalCenterRationalCharacter.R F ζ hζ).Normal := by
  rw [KPGlobalCenterRationalCharacter.R_eq_principal_preimage F ζ hζ]
  infer_instance

theorem actualR_cocompact :
    CompactSpace (KPGlobalTorusFunctionData.E F ζ hζ ⧸
      KPGlobalCenterRationalCharacter.R F ζ hζ) := by
  letI := actualR_normal F ζ hζ
  have hp := actualTorusProjection_surjective F ζ hζ
  have ht := actualTorusProjection_topology F ζ hζ
  apply KPCubicIdele.coveringTorus_quotient_compact F _
    (KPGlobalTorusFunctionData.p F ζ hζ) ht.1 ht.2 hp
    (KPGlobalCenterRationalCharacter.R F ζ hζ)
  · intro x hx
    rw [KPGlobalCenterRationalCharacter.R_eq_principal_preimage F ζ hζ]
    change QuotientGroup.mk' (CubicCharacters.cubes (KPGlobalTorusFunctionData.Ideles F))
      (KPGlobalTorusFunctionData.p F ζ hζ x) ∈ KPGlobalPrincipalCubicLagrangian.A F
    rw [MonoidHom.mem_ker.mp hx, map_one]
    exact Subgroup.one_mem _
  · rintro y ⟨a, rfl⟩
    obtain ⟨x, hx⟩ := hp (IdeleGroup.unitEmbedding (𝓞 F) F a)
    refine Subgroup.mem_map.mpr ⟨x, ?_, hx⟩
    rw [KPGlobalCenterRationalCharacter.R_eq_principal_preimage F ζ hζ]
    change QuotientGroup.mk' (CubicCharacters.cubes (KPGlobalTorusFunctionData.Ideles F))
      (KPGlobalTorusFunctionData.p F ζ hζ x) ∈ KPGlobalPrincipalCubicLagrangian.A F
    rw [hx]
    exact ⟨a, rfl⟩
  · rintro y ⟨a, rfl⟩
    obtain ⟨x, hx⟩ := hp (a ^ 3)
    refine Subgroup.mem_map.mpr ⟨x, ?_, hx⟩
    rw [KPGlobalCenterRationalCharacter.R_eq_principal_preimage F ζ hζ]
    change QuotientGroup.mk' (CubicCharacters.cubes (KPGlobalTorusFunctionData.Ideles F))
      (KPGlobalTorusFunctionData.p F ζ hζ x) ∈ KPGlobalPrincipalCubicLagrangian.A F
    rw [hx]
    have he : QuotientGroup.mk' (CubicCharacters.cubes
        (KPGlobalTorusFunctionData.Ideles F)) (a ^ 3) = 1 :=
      (QuotientGroup.eq_one_iff (N := CubicCharacters.cubes
        (KPGlobalTorusFunctionData.Ideles F)) (a ^ 3)).mpr ⟨a, rfl⟩
    rw [he]
    exact Subgroup.one_mem _

theorem normalizedTorusProfile_bounded (K : Subgroup (KPLiteralRaw.G F ζ hζ))
    (hK : IwasawaCompact F ζ hζ K) (f : Flat F ζ hζ K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (t : KPGlobalTorusFunctionData.E F ζ hζ) (k : K),
      normalizedTorusProfile F ζ hζ K f t k ≤ B := by
  letI := actualR_normal F ζ hζ
  letI := actualR_cocompact F ζ hζ
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK.1
  let Q := KPGlobalTorusFunctionData.E F ζ hζ ⧸ KPGlobalCenterRationalCharacter.R F ζ hζ
  let u : Q → K → ℝ := Quotient.lift
    (fun t k => normalizedTorusProfile F ζ hζ K f t k) (by
      intro a b hab
      funext k
      have hr : a⁻¹ * b ∈ KPGlobalCenterRationalCharacter.R F ζ hζ :=
        QuotientGroup.leftRel_apply.mp hab
      have hr' : b * a⁻¹ ∈ KPGlobalCenterRationalCharacter.R F ζ hζ := by
        simpa only [← mul_assoc, mul_inv_cancel, one_mul] using
          (actualR_normal F ζ hζ).conj_mem (a⁻¹ * b) hr a
      have he := normalizedTorusProfile_R_invariant F ζ hζ K f
        ⟨b * a⁻¹, hr'⟩ a k
      simpa only [mul_assoc, inv_mul_cancel, mul_one] using he.symm)
  have hu : Continuous (fun p : Q × K => u p.1 p.2) := by
    have hid : IsOpenQuotientMap (id : K → K) :=
      ⟨Function.surjective_id, continuous_id, IsOpenMap.id⟩
    apply (QuotientGroup.isOpenQuotientMap_mk.prodMap hid).isQuotientMap.continuous_iff.mpr
    exact normalizedTorusProfile_continuous F ζ hζ K f
  obtain ⟨B, hB⟩ := (isCompact_univ.image hu).bddAbove
  refine ⟨max 0 B, le_max_left _ _, fun t k => ?_⟩
  exact (hB ⟨(QuotientGroup.mk t, k), Set.mem_univ _, rfl⟩).trans (le_max_right _ _)

end DedekindZetaZeroFree.KPLiteralExceptionalResidue

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.Height.IwasawaNormBounds
section






noncomputable section
open scoped NumberField Classical
open NumberField
namespace DedekindZetaZeroFree.KPLiteralExceptionalResidue
open KPGlobalTorusFunctionData KPAdelicCoverRestrictedProduct
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

private theorem N_eq_pglN (x : KPAdeles F) :
    KPGlobalTorusFunctionData.N F ζ hζ x = KPRationalAdelicSplitting.pglN F ζ hζ x := by
  rfl

private theorem projection_pglA (y : KPGlobalTorusFunctionData.Ideles F) :
    pglProjection F ζ hζ (KPRationalAdelicSplitting.pglA F ζ hζ y) =
      KPGlobalCubicIdelePairing.diagonalPGL F y := by
  change QuotientGroup.mk' (scalarSubgroup F)
    (projection F ζ hζ (KPRationalAdelicSplitting.A F ζ hζ y)) = _
  change QuotientGroup.mk' (scalarSubgroup F) _ = QuotientGroup.mk' (scalarSubgroup F) _
  congr 1
  have hd (v : KPHilbert.Place F) : matrixEval F v (KPGlobalCubicIdelePairing.diagonalHom F y) =
      KubotaRankTwo.d (KPHilbert.Completion F v) (Units.map (adeleEval F v) y) 1 := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matrixEval, KPGlobalCubicIdelePairing.diagonalHom,
        KPGlobalCubicIdelePairing.diagonalMatrix, KubotaRankTwo.d]
  apply Units.ext
  ext i j
  apply Prod.ext
  · funext w
    have h := (KPRationalAdelicSplitting.projection_A F ζ hζ y (Sum.inl w)).trans (hd (Sum.inl w)).symm
    exact congrArg (fun M : KPLocalCover.LocalGL2 F (Sum.inl w) => M i j) h
  · apply Subtype.ext
    funext q
    have h := (KPRationalAdelicSplitting.projection_A F ζ hζ y (Sum.inr q)).trans (hd (Sum.inr q)).symm
    exact congrArg (fun M : KPLocalCover.LocalGL2 F (Sum.inr q) => M i j) h

private theorem torus_projection_diagonal (t : E F ζ hζ) :
    pglProjection F ζ hζ t.val = KPGlobalCubicIdelePairing.diagonalPGL F (p F ζ hζ t) := by
  obtain ⟨A, hA, h10, h01⟩ := t.property
  have hf : p F ζ hζ t = (diagonal_entries_units F A h10 h01).1.unit *
      ((diagonal_entries_units F A h10 h01).2.unit)⁻¹ := by
    apply Units.ext
    exact ratio_formula F _ A hA h10 h01
  rw [hf, ← hA]
  symm
  apply (QuotientGroup.mk'_eq_mk' _).mpr
  refine ⟨Matrix.GeneralLinearGroup.scalar (Fin 2)
    (diagonal_entries_units F A h10 h01).2.unit, ⟨_, rfl⟩, ?_⟩
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [KPGlobalCubicIdelePairing.diagonalMatrix,
      KPGlobalCubicIdelePairing.diagonalPGL, KPGlobalCubicIdelePairing.diagonalHom,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.GeneralLinearGroup.coe_scalar,
      Matrix.scalar, Matrix.diagonal, h10, h01, IsUnit.unit_spec]
  rw [mul_assoc]
  have hc := (diagonal_entries_units F A h10 h01).2.unit.inv_mul
  rw [IsUnit.unit_spec] at hc
  rw [hc, mul_one]

theorem actual_torus_root_reorder (t : E F ζ hζ) (x : KPAdeles F) :
    ∃ y : KPAdeles F, t.val * KPGlobalTorusFunctionData.N F ζ hζ x =
      KPGlobalTorusFunctionData.N F ζ hζ y * t.val := by
  let a := KPRationalAdelicSplitting.pglA F ζ hζ (p F ζ hζ t)
  have hc : t.val * a⁻¹ ∈ Subgroup.center (G F ζ hζ) := by
    apply pglCentralInjection_central F ζ hζ
    rw [pglCentralInjection_kernel]
    change pglProjection F ζ hζ (t.val * a⁻¹) = 1
    rw [map_mul, map_inv, torus_projection_diagonal F ζ hζ t,
      projection_pglA F ζ hζ]
    exact mul_inv_cancel _
  refine ⟨x * (p F ζ hζ t : KPAdeles F), ?_⟩
  have hn := KPRationalAdelicSplitting.quotient_upper_diagonal F ζ hζ
    (x * (p F ζ hζ t : KPAdeles F)) (p F ζ hζ t)
  have hp : (x * (p F ζ hζ t : KPAdeles F)) * (↑(p F ζ hζ t)⁻¹ : KPAdeles F) = x := by
    rw [mul_assoc]
    have hu : (p F ζ hζ t : KPAdeles F) * (↑(p F ζ hζ t)⁻¹ : KPAdeles F) = 1 :=
      (p F ζ hζ t).mul_inv
    rw [hu, mul_one]
  rw [hp, ← N_eq_pglN, ← N_eq_pglN] at hn
  have hcomm := Subgroup.mem_center_iff.mp hc (KPGlobalTorusFunctionData.N F ζ hζ
    (x * (p F ζ hζ t : KPAdeles F)))
  calc
    t.val * KPGlobalTorusFunctionData.N F ζ hζ x =
      (t.val * a⁻¹) * (a * KPGlobalTorusFunctionData.N F ζ hζ x) := by group
    _ = (t.val * a⁻¹) * (KPGlobalTorusFunctionData.N F ζ hζ
      (x * (p F ζ hζ t : KPAdeles F)) * a) := by rw [← hn]
    _ = KPGlobalTorusFunctionData.N F ζ hζ (x * (p F ζ hζ t : KPAdeles F)) * t.val := by
      rw [← mul_assoc, ← hcomm]
      group

theorem val_torus_root_compact (K : Subgroup (G F ζ hζ))
    (f : KPLiteralRaw.Flat F ζ hζ K) (s : ℂ) (t : E F ζ hζ)
    (x : KPAdeles F) (k : K) :
    f.val s ((t.val * KPGlobalTorusFunctionData.N F ζ hζ x) * k.val) =
      f.val s (t.val * k.val) := by
  obtain ⟨y, hy⟩ := actual_torus_root_reorder F ζ hζ t x
  rw [hy, mul_assoc, val_N_invariant]

theorem norm_val_iwasawa_bound (K : Subgroup (G F ζ hζ))
    (hK : KPLiteralRaw.IwasawaCompact F ζ hζ K) (f : KPLiteralRaw.Flat F ζ hζ K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (s : ℂ) (t : E F ζ hζ) (x : KPAdeles F) (k : K),
      ‖f.val s ((t.val * KPGlobalTorusFunctionData.N F ζ hζ x) * k.val)‖ ≤
        B * (((KPGlobalTorusFunctionData.delta F ζ hζ t : NNReal) : ℝ)) ^
          ((2 : ℝ) / 3 + s.re) := by
  obtain ⟨B, hB, hb⟩ := normalizedTorusProfile_bounded F ζ hζ K hK f
  refine ⟨B, hB, fun s t x k => ?_⟩
  rw [val_torus_root_compact F ζ hζ K f s t x k, norm_val_torus_compact]
  rw [mul_comm B]
  apply mul_le_mul_of_nonneg_left (hb t k)
  exact Real.rpow_nonneg (NNReal.coe_nonneg _) _
end DedekindZetaZeroFree.KPLiteralExceptionalResidue

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.PGLAdelicRowHeight
section







section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace DedekindZetaZeroFree.KPChamberRowProducts

open NumberField IsDedekindDomain Matrix
open scoped Classical

variable (F : Type) [Field F] [NumberField F]

set_option synthInstance.maxHeartbeats 160000 in
def finiteRowFactor (r : Fin 2 → F)
    (A : GL (Fin 2) (AdeleRing (RingOfIntegers F) F))
    (v : HeightOneSpectrum (RingOfIntegers F)) : ℝ :=
  let ev := (RestrictedProduct.evalRingHom _ v).comp (RingHom.snd _ _)
  let A_v := GeneralLinearGroup.map ev A
  let r_v := fun i => (algebraMap F (v.adicCompletion F)) (r i)
  (max (‖∑ i : Fin 2, r_v i * A_v.val i 0‖)
    (‖∑ i : Fin 2, r_v i * A_v.val i 1‖)) /
    Real.sqrt ‖(GeneralLinearGroup.det A_v : v.adicCompletion F)‖

def infiniteRowFactor (r : Fin 2 → F)
    (A : GL (Fin 2) (AdeleRing (RingOfIntegers F) F))
    (v : InfinitePlace F) : ℝ :=
  let ev := (Pi.evalRingHom (fun w : InfinitePlace F => w.Completion) v).comp
    (RingHom.fst _ _)
  let A_v := GeneralLinearGroup.map ev A
  let r_v := fun i => (algebraMap F v.Completion) (r i)
  (Real.sqrt ((‖∑ i : Fin 2, r_v i * (A_v : Matrix (Fin 2) (Fin 2) _) i 0‖)^2 +
      (‖∑ i : Fin 2, r_v i * (A_v : Matrix (Fin 2) (Fin 2) _) i 1‖)^2) /
    Real.sqrt ‖(GeneralLinearGroup.det A_v : v.Completion)‖) ^
      (if NumberField.InfinitePlace.IsReal v then 1 else 2)

def rowProduct (r : Fin 2 → F)
    (A : GL (Fin 2) (AdeleRing (RingOfIntegers F) F)) : ℝ :=
  (∏ v : InfinitePlace F, infiniteRowFactor F r A v) *
    ∏ᶠ v : HeightOneSpectrum (RingOfIntegers F), finiteRowFactor F r A v

 def mx {K : Type*} [NormedField K] (r : Fin 2 → K) : ℝ := max ‖r 0‖ ‖r 1‖
 def en {K : Type*} [NormedField K] (r : Fin 2 → K) : ℝ := Real.sqrt (‖r 0‖ ^ 2 + ‖r 1‖ ^ 2)
 def eb {K : Type*} [NormedField K] (A : GL (Fin 2) K) : ℝ :=
  max 1 (max (max ‖A 0 0‖ ‖A 0 1‖) (max ‖A 1 0‖ ‖A 1 1‖))
private lemma eb_one {K : Type*} [NormedField K] (A : GL (Fin 2) K) : 1 ≤ eb A := le_max_left _ _
private lemma eb_entry {K : Type*} [NormedField K] (A : GL (Fin 2) K) (i j : Fin 2) : ‖A i j‖ ≤ eb A := by
  fin_cases i <;> fin_cases j <;> unfold eb <;> bound
private lemma mx_nonneg {K : Type*} [NormedField K] (r : Fin 2 → K) : 0 ≤ mx r := (norm_nonneg _).trans (le_max_left _ _)
private lemma mx_le_en {K : Type*} [NormedField K] (r : Fin 2 → K) : mx r ≤ en r := by
  apply max_le <;> apply Real.le_sqrt_of_sq_le <;> nlinarith [sq_nonneg ‖r 0‖, sq_nonneg ‖r 1‖]
private lemma en_le_two_mx {K : Type*} [NormedField K] (r : Fin 2 → K) : en r ≤ 2 * mx r := by
  have h0 : ‖r 0‖ ≤ mx r := le_max_left _ _
  have h1 : ‖r 1‖ ≤ mx r := le_max_right _ _
  apply Real.sqrt_le_iff.mpr
  constructor
  · exact mul_nonneg (by norm_num) (mx_nonneg r)
  · nlinarith [norm_nonneg (r 0), norm_nonneg (r 1), mx_nonneg r]
private lemma mx_mul {K : Type*} [NormedField K] (r : Fin 2 → K) (A : GL (Fin 2) K) :
    mx (r ᵥ* (A : Matrix (Fin 2) (Fin 2) K)) ≤ 2 * eb A * mx r := by
  suffices h : ∀ j : Fin 2, ‖(r ᵥ* (A : Matrix (Fin 2) (Fin 2) K)) j‖ ≤ 2 * eb A * mx r from max_le (h 0) (h 1)
  intro j
  dsimp [vecMul, dotProduct]
  rw [Fin.sum_univ_two]
  all_goals
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul]
    have h0 : ‖r 0‖ ≤ mx r := le_max_left _ _
    have h1 : ‖r 1‖ ≤ mx r := le_max_right _ _
    have he0 := eb_entry A 0 j
    have he1 := eb_entry A 1 j
    have hb : 0 ≤ eb A := (by norm_num : (0:ℝ) ≤ 1).trans (eb_one A)
    nlinarith [mul_le_mul h0 he0 (norm_nonneg _) (mx_nonneg r), mul_le_mul h1 he1 (norm_nonneg _) (mx_nonneg r)]
private lemma mx_mul_ultra {K : Type*} [NormedField K] [IsUltrametricDist K]
    (r : Fin 2 → K) (A : GL (Fin 2) K) :
    mx (r ᵥ* (A : Matrix (Fin 2) (Fin 2) K)) ≤ eb A * mx r := by
  apply max_le <;> dsimp [vecMul, dotProduct] <;> rw [Fin.sum_univ_two]
  all_goals
    apply (IsUltrametricDist.norm_add_le_max _ _).trans
    apply max_le <;> rw [norm_mul]
    · exact (mul_le_mul (show ‖r 0‖ ≤ mx r from le_max_left _ _) (eb_entry A 0 _) (norm_nonneg _) (mx_nonneg r)).trans_eq (mul_comm _ _)
    · exact (mul_le_mul (show ‖r 1‖ ≤ mx r from le_max_right _ _) (eb_entry A 1 _) (norm_nonneg _) (mx_nonneg r)).trans_eq (mul_comm _ _)
private lemma en_mul {K : Type*} [NormedField K] (r : Fin 2 → K) (A : GL (Fin 2) K) :
    en (r ᵥ* (A : Matrix (Fin 2) (Fin 2) K)) ≤ 4 * eb A * en r := by
  calc
    _ ≤ 2 * mx (r ᵥ* (A : Matrix (Fin 2) (Fin 2) K)) := en_le_two_mx _
    _ ≤ 2 * (2 * eb A * mx r) := mul_le_mul_of_nonneg_left (mx_mul r A) (by norm_num)
    _ ≤ 4 * eb A * en r := by nlinarith [mul_le_mul_of_nonneg_left (mx_le_en r) (show 0 ≤ eb A by linarith [eb_one A])]
 def dn {K : Type*} [NormedField K] (A : GL (Fin 2) K) : ℝ := Real.sqrt ‖(GeneralLinearGroup.det A : K)‖
private lemma dn_pos {K : Type*} [NormedField K] (A : GL (Fin 2) K) : 0 < dn A := Real.sqrt_pos.mpr (norm_pos_iff.mpr (Units.ne_zero _))
 def cc {K : Type*} [NormedField K] (A : GL (Fin 2) K) : ℝ := max 1 (max (eb A / dn A) (eb A⁻¹ * dn A))
private lemma cc_one {K : Type*} [NormedField K] (A : GL (Fin 2) K) : 1 ≤ cc A := le_max_left _ _
private lemma mx_bounds {K : Type*} [NormedField K] [IsUltrametricDist K]
    (r : Fin 2 → K) (A : GL (Fin 2) K) :
    mx r ≤ cc A * (mx (r ᵥ* (A : Matrix (Fin 2) (Fin 2) K)) / dn A) ∧
    mx (r ᵥ* (A : Matrix (Fin 2) (Fin 2) K)) / dn A ≤ cc A * mx r := by
  have h1 : eb A / dn A ≤ cc A := (le_max_left _ _).trans (le_max_right _ _)
  have h2 : eb A⁻¹ * dn A ≤ cc A := (le_max_right _ _).trans (le_max_right _ _)
  have hp := dn_pos A
  constructor
  · have hh := mx_mul_ultra (r ᵥ* (A : Matrix (Fin 2) (Fin 2) K)) A⁻¹
    rw [vecMul_vecMul, A.mul_inv, vecMul_one] at hh
    calc
      _ ≤ eb A⁻¹ * mx (r ᵥ* (A : Matrix (Fin 2) (Fin 2) K)) := hh
      _ = (eb A⁻¹ * dn A) * (mx (r ᵥ* (A : Matrix (Fin 2) (Fin 2) K)) / dn A) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 (div_nonneg (mx_nonneg _) hp.le)
  · calc
      _ ≤ eb A * mx r / dn A := div_le_div_of_nonneg_right (mx_mul_ultra r A) hp.le
      _ = (eb A / dn A) * mx r := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 (mx_nonneg r)
private lemma en_nonneg {K : Type*} [NormedField K] (r : Fin 2 → K) : 0 ≤ en r := Real.sqrt_nonneg _
private lemma en_bounds {K : Type*} [NormedField K]
    (r : Fin 2 → K) (A : GL (Fin 2) K) :
    en r ≤ (4 * cc A) * (en (r ᵥ* (A : Matrix (Fin 2) (Fin 2) K)) / dn A) ∧
    en (r ᵥ* (A : Matrix (Fin 2) (Fin 2) K)) / dn A ≤ (4 * cc A) * en r := by
  have h1 : eb A / dn A ≤ cc A := (le_max_left _ _).trans (le_max_right _ _)
  have h2 : eb A⁻¹ * dn A ≤ cc A := (le_max_right _ _).trans (le_max_right _ _)
  have hp := dn_pos A
  constructor
  · have hh := en_mul (r ᵥ* (A : Matrix (Fin 2) (Fin 2) K)) A⁻¹
    rw [vecMul_vecMul, A.mul_inv, vecMul_one] at hh
    calc
      _ ≤ 4 * eb A⁻¹ * en (r ᵥ* (A : Matrix (Fin 2) (Fin 2) K)) := hh
      _ = (4 * (eb A⁻¹ * dn A)) * (en (r ᵥ* (A : Matrix (Fin 2) (Fin 2) K)) / dn A) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by norm_num)) (div_nonneg (en_nonneg _) hp.le)
  · calc
      _ ≤ 4 * eb A * en r / dn A := div_le_div_of_nonneg_right (en_mul r A) hp.le
      _ = (4 * (eb A / dn A)) * en r := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) (en_nonneg r)
private lemma cc_good {K : Type*} [NormedField K] (A : GL (Fin 2) K)
    (h : ∀ i j, ‖A i j‖ ≤ 1) (hi : ∀ i j, ‖A⁻¹ i j‖ ≤ 1)
    (hd : ‖(GeneralLinearGroup.det A : K)‖ = 1) : cc A = 1 := by
  have he : eb A = 1 := max_eq_left (max_le (max_le (h 0 0) (h 0 1)) (max_le (h 1 0) (h 1 1)))
  have hei : eb A⁻¹ = 1 := max_eq_left (max_le (max_le (hi 0 0) (hi 0 1)) (max_le (hi 1 0) (hi 1 1)))
  have hdn : dn A = 1 := by unfold dn; rw [hd, Real.sqrt_one]
  simp only [cc, he, hei, hdn, div_one, mul_one, max_self]
private lemma continuous_cc {K : Type*} [NormedField K] : Continuous (cc (K := K)) := by
  have hentry (i j : Fin 2) : Continuous (fun A : GL (Fin 2) K => ‖A i j‖) :=
    (Units.continuous_val.matrix_elem i j).norm
  have he : Continuous (eb (K := K)) := continuous_const.max (((hentry 0 0).max (hentry 0 1)).max ((hentry 1 0).max (hentry 1 1)))
  have hd : Continuous (dn (K := K)) := by unfold dn; fun_prop
  exact continuous_const.max ((he.div hd (fun A => ne_of_gt (dn_pos A))).max ((he.comp continuous_inv).mul hd))

 abbrev V := HeightOneSpectrum (RingOfIntegers F)
 abbrev AG := GL (Fin 2) (AdeleRing (RingOfIntegers F) F)
 def fe (v : V F) : AdeleRing (RingOfIntegers F) F →+* v.adicCompletion F :=
  (RestrictedProduct.evalRingHom _ v).comp (RingHom.snd _ _)
 def ae (v : InfinitePlace F) : AdeleRing (RingOfIntegers F) F →+* v.Completion :=
  (Pi.evalRingHom _ v).comp (RingHom.fst _ _)
 def fc (A : AG F) (v : V F) : ℝ := cc (GeneralLinearGroup.map (fe F v) A)
 def ac (A : AG F) (v : InfinitePlace F) : ℝ :=
  (4 * cc (GeneralLinearGroup.map (ae F v) A)) ^ (if v.IsReal then 1 else 2)
private lemma finite_one (r : Fin 2 → F) (v : V F) :
    finiteRowFactor F r 1 v = mx (fun i => algebraMap F (v.adicCompletion F) (r i)) := by
  simp [finiteRowFactor, mx, Fin.sum_univ_two, Matrix.one_apply]
private lemma infinite_one (r : Fin 2 → F) (v : InfinitePlace F) :
    infiniteRowFactor F r 1 v = en (fun i => algebraMap F v.Completion (r i)) ^ (if v.IsReal then 1 else 2) := by
  simp [infiniteRowFactor, en, Fin.sum_univ_two, Matrix.one_apply]
private lemma finite_nonneg (r : Fin 2 → F) (A : AG F) (v : V F) : 0 ≤ finiteRowFactor F r A v := by
  exact div_nonneg ((norm_nonneg _).trans (le_max_left _ _)) (Real.sqrt_nonneg _)
private lemma infinite_nonneg (r : Fin 2 → F) (A : AG F) (v : InfinitePlace F) : 0 ≤ infiniteRowFactor F r A v := by
  exact pow_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) _
private lemma finite_bounds (r : Fin 2 → F) (A : AG F) (v : V F) :
    finiteRowFactor F r 1 v ≤ fc F A v * finiteRowFactor F r A v ∧
    finiteRowFactor F r A v ≤ fc F A v * finiteRowFactor F r 1 v := by
  rw [finite_one]
  exact mx_bounds _ _
private lemma infinite_bounds (r : Fin 2 → F) (A : AG F) (v : InfinitePlace F) :
    infiniteRowFactor F r 1 v ≤ ac F A v * infiniteRowFactor F r A v ∧
    infiniteRowFactor F r A v ≤ ac F A v * infiniteRowFactor F r 1 v := by
  rw [infinite_one]
  change en (fun i => algebraMap F v.Completion (r i)) ^ (if v.IsReal then 1 else 2) ≤ ac F A v * (en ((fun i => algebraMap F v.Completion (r i)) ᵥ* (GeneralLinearGroup.map (ae F v) A : Matrix (Fin 2) (Fin 2) v.Completion)) / dn (GeneralLinearGroup.map (ae F v) A)) ^ (if v.IsReal then 1 else 2) ∧ (en ((fun i => algebraMap F v.Completion (r i)) ᵥ* (GeneralLinearGroup.map (ae F v) A : Matrix (Fin 2) (Fin 2) v.Completion)) / dn (GeneralLinearGroup.map (ae F v) A)) ^ (if v.IsReal then 1 else 2) ≤ ac F A v * en (fun i => algebraMap F v.Completion (r i)) ^ (if v.IsReal then 1 else 2)
  have h := en_bounds (fun i => algebraMap F v.Completion (r i)) (GeneralLinearGroup.map (ae F v) A)
  constructor
  · simpa only [ac, infiniteRowFactor, en, dn, ae, vecMul, dotProduct, ← mul_pow] using pow_le_pow_left₀ (en_nonneg _) h.1 (if v.IsReal then 1 else 2)
  · simpa only [ac, infiniteRowFactor, en, dn, ae, vecMul, dotProduct, ← mul_pow] using pow_le_pow_left₀ (div_nonneg (en_nonneg _) (dn_pos _).le) h.2 (if v.IsReal then 1 else 2)
private lemma finite_baseline_support (r : Fin 2 → F) (hr : r ≠ 0) :
    ∀ᶠ v : V F in Filter.cofinite, finiteRowFactor F r 1 v = 1 := by
  have hn (a : F) (ha : a ≠ 0) : ∀ᶠ v : V F in Filter.cofinite,
      ‖algebraMap F (v.adicCompletion F) a‖ = 1 := by
    exact Filter.eventually_cofinite.mpr
      (Function.HasFiniteMulSupport.fun_comp_of_injective
        FinitePlace.equivHeightOneSpectrum.symm.injective
        (FinitePlace.hasFiniteMulSupport ha))
  have hb (a : F) : ∀ᶠ v : V F in Filter.cofinite,
      ‖algebraMap F (v.adicCompletion F) a‖ ≤ 1 := by
    by_cases ha : a = 0
    · simp [ha]
    · exact (hn a ha).mono (fun _ h => h.le)
  obtain ⟨i, hi⟩ : ∃ i, r i ≠ 0 := Function.ne_iff.mp hr
  filter_upwards [hb (r 0), hb (r 1), hn (r i) hi] with v h0 h1 hi
  rw [finite_one]
  apply le_antisymm (max_le h0 h1)
  fin_cases i
  · rw [← hi]; exact le_max_left _ _
  · rw [← hi]; exact le_max_right _ _
private lemma integral_norm (v : V F) (x : v.adicCompletion F)
    (h : x ∈ v.adicCompletionIntegers F) : ‖x‖ ≤ 1 := by
  rw [FinitePlace.norm_def]
  rw [HeightOneSpectrum.mem_adicCompletionIntegers] at h
  exact_mod_cast (WithZeroMulInt.toNNReal_le_one_iff (by exact_mod_cast HeightOneSpectrum.one_lt_absNorm v)).mpr h
 def gd (S : Finset (V F)) (B : AG F) : Prop :=
  (∀ i j v, v ∉ S → (B i j).2 v ∈ v.adicCompletionIntegers F) ∧
  (∀ i j v, v ∉ S → (B⁻¹ i j).2 v ∈ v.adicCompletionIntegers F) ∧
  (∀ v, v ∉ S → ((GeneralLinearGroup.det B : AdeleRing (RingOfIntegers F) F).2 v) ∈ v.adicCompletionIntegers F) ∧
  (∀ v, v ∉ S → ((GeneralLinearGroup.det B⁻¹ : AdeleRing (RingOfIntegers F) F).2 v) ∈ v.adicCompletionIntegers F)
private lemma gd_cc (S : Finset (V F)) (B : AG F) (h : gd F S B) (v : V F) (hv : v ∉ S) : fc F B v = 1 := by
  apply cc_good
  · intro i j; exact integral_norm F v _ (h.1 i j v hv)
  · intro i j; exact integral_norm F v _ (h.2.1 i j v hv)
  · have hd := integral_norm F v _ (h.2.2.1 v hv)
    have hi := integral_norm F v _ (h.2.2.2 v hv)
    have he : ‖(GeneralLinearGroup.det (GeneralLinearGroup.map (fe F v) B) : v.adicCompletion F)‖ *
        ‖(GeneralLinearGroup.det (GeneralLinearGroup.map (fe F v) B⁻¹) : v.adicCompletion F)‖ = 1 := by
      rw [← norm_mul]
      have hh := (GeneralLinearGroup.det (GeneralLinearGroup.map (fe F v) B)).mul_inv
      simpa [← Units.val_mul, ← map_mul] using congrArg (fun x : v.adicCompletion F => ‖x‖) hh
    change ‖(GeneralLinearGroup.det (GeneralLinearGroup.map (fe F v) B) : v.adicCompletion F)‖ ≤ 1 at hd
    change ‖(GeneralLinearGroup.det (GeneralLinearGroup.map (fe F v) B⁻¹) : v.adicCompletion F)‖ ≤ 1 at hi
    nlinarith [norm_nonneg (GeneralLinearGroup.det (GeneralLinearGroup.map (fe F v) B) : v.adicCompletion F)]
private lemma exists_gd (A : AG F) : ∃ S, gd F S A := by
  have h : ∀ᶠ v : V F in Filter.cofinite,
      (∀ i j, (A i j).2 v ∈ v.adicCompletionIntegers F) ∧
      (∀ i j, (A⁻¹ i j).2 v ∈ v.adicCompletionIntegers F) ∧
      (GeneralLinearGroup.det A : AdeleRing (RingOfIntegers F) F).2 v ∈ v.adicCompletionIntegers F ∧
      (GeneralLinearGroup.det A⁻¹ : AdeleRing (RingOfIntegers F) F).2 v ∈ v.adicCompletionIntegers F := by
    exact (Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (fun j => (A i j).2.property))).and
      ((Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (fun j => (A⁻¹ i j).2.property))).and
        ((GeneralLinearGroup.det A : AdeleRing (RingOfIntegers F) F).2.property.and
          (GeneralLinearGroup.det A⁻¹ : AdeleRing (RingOfIntegers F) F).2.property))
  obtain ⟨S, hS⟩ := Filter.eventually_cofinite.mp h |>.exists_finset
  refine ⟨S, ?_⟩
  have hh (v : V F) (hv : v ∉ S) := not_not.mp (show ¬ ¬ _ from fun hn => hv ((hS v).mpr hn))
  exact ⟨fun i j v hv => (hh v hv).1 i j, fun i j v hv => (hh v hv).2.1 i j,
    fun v hv => (hh v hv).2.2.1, fun v hv => (hh v hv).2.2.2⟩

private lemma finite_support (r : Fin 2 → F) (hr : r ≠ 0) (A : AG F) :
    (finiteRowFactor F r A).HasFiniteMulSupport := by
  obtain ⟨S, hS⟩ := exists_gd F A
  apply Filter.eventually_cofinite.mp
  filter_upwards [finite_baseline_support F r hr, (S.finite_toSet.compl_mem_cofinite)] with v hv hvS
  have h := finite_bounds F r A v
  rw [gd_cc F S A hS v hvS, hv, one_mul, one_mul] at h
  exact le_antisymm h.2 h.1
private lemma continuous_fc (v : V F) : Continuous (fun B : AG F => fc F B v) := by
  apply continuous_cc.comp
  apply Units.continuous_iff.mpr
  constructor
  · apply continuous_matrix
    intro i j
    exact (RestrictedProduct.continuous_eval v).comp (continuous_snd.comp (Units.continuous_val.matrix_elem i j))
  · apply continuous_matrix
    intro i j
    exact (RestrictedProduct.continuous_eval v).comp (continuous_snd.comp (Units.continuous_coe_inv.matrix_elem i j))
private lemma continuous_ac (v : InfinitePlace F) : Continuous (fun B : AG F => ac F B v) := by
  have h : Continuous (fun B : AG F => GeneralLinearGroup.map (ae F v) B) := by
    apply Units.continuous_iff.mpr
    constructor
    · apply continuous_matrix
      intro i j
      exact (continuous_apply v).comp (continuous_fst.comp (Units.continuous_val.matrix_elem i j))
    · apply continuous_matrix
      intro i j
      exact (continuous_apply v).comp (continuous_fst.comp (Units.continuous_coe_inv.matrix_elem i j))
  exact (continuous_const.mul (continuous_cc.comp h)).pow _
private lemma gd_open (S : Finset (V F)) : IsOpen {B : AG F | gd F S B} := by
  have hopen : IsOpen {a : FiniteAdeleRing (RingOfIntegers F) F |
      ∀ v, v ∉ S → a v ∈ v.adicCompletionIntegers F} :=
    RestrictedProduct.isOpen_forall_imp_mem (KPAdelicTopology.completionIntegers_isOpen F)
  have he (i j : Fin 2) : IsOpen {B : AG F | ∀ v, v ∉ S → (B i j).2 v ∈ v.adicCompletionIntegers F} :=
    hopen.preimage (continuous_snd.comp (Units.continuous_val.matrix_elem i j))
  have hei (i j : Fin 2) : IsOpen {B : AG F | ∀ v, v ∉ S → (B⁻¹ i j).2 v ∈ v.adicCompletionIntegers F} :=
    hopen.preimage (continuous_snd.comp (Units.continuous_coe_inv.matrix_elem i j))
  have hd : Continuous (fun B : AG F => (GeneralLinearGroup.det B : AdeleRing (RingOfIntegers F) F)) := by
    simp_rw [GeneralLinearGroup.val_det_apply]
    exact Units.continuous_val.matrix_det
  have ho := hopen.preimage (continuous_snd.comp hd)
  have hoi := hopen.preimage (continuous_snd.comp (hd.comp continuous_inv))
  unfold gd
  simp only [Set.setOf_and, Set.setOf_forall]
  simpa only [Set.setOf_forall, Function.comp_def, Set.preimage_setOf_eq, Set.preimage_iInter] using
    (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite (he i)).inter
      ((isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite (hei i)).inter (ho.inter hoi))
 def gc (S : Finset (V F)) (B : AG F) : ℝ := (∏ v : InfinitePlace F, ac F B v) * ∏ v ∈ S, fc F B v
private lemma gc_one (S : Finset (V F)) (B : AG F) : 1 ≤ gc F S B := by
  have hf (v : V F) : 1 ≤ fc F B v := cc_one _
  have ha (v : InfinitePlace F) : 1 ≤ ac F B v := one_le_pow₀ (by linarith [cc_one (GeneralLinearGroup.map (ae F v) B)])
  exact one_le_mul_of_one_le_of_one_le
    (Finset.one_le_prod₀ (fun v _ => ha v)) (Finset.one_le_prod₀ (fun v _ => hf v))
private lemma continuous_gc (S : Finset (V F)) : Continuous (gc F S) :=
  (continuous_finsetProd _ (fun v _ => continuous_ac F v)).mul
    (continuous_finsetProd _ (fun v _ => continuous_fc F v))
private lemma global_bounds (S : Finset (V F)) (B : AG F) (hB : gd F S B)
    (r : Fin 2 → F) (hr : r ≠ 0) :
    rowProduct F r 1 ≤ gc F S B * rowProduct F r B ∧
    rowProduct F r B ≤ gc F S B * rowProduct F r 1 := by
  have hf : (fc F B).HasFiniteMulSupport := by
    apply Set.Finite.subset S.finite_toSet
    intro v hv
    by_contra h
    exact hv (gd_cc F S B hB v h)
  have he : ∏ᶠ v, fc F B v = ∏ v ∈ S, fc F B v := finprod_eq_prod_of_mulSupport_subset _ (by
    intro v hv
    by_contra h
    exact hv (gd_cc F S B hB v h))
  have hs := finite_support F r hr B
  have hs1 := finite_support F r hr 1
  have hfc (v : V F) : 0 ≤ fc F B v := le_trans (by norm_num) (cc_one _)
  have hac (v : InfinitePlace F) : 0 ≤ ac F B v := pow_nonneg (by linarith [cc_one (GeneralLinearGroup.map (ae F v) B)]) _
  have hn : 0 ≤ ∏ᶠ v, finiteRowFactor F r B v := finprod_nonneg (finite_nonneg F r B)
  have hn1 : 0 ≤ ∏ᶠ v, finiteRowFactor F r 1 v := finprod_nonneg (finite_nonneg F r 1)
  have hna : 0 ≤ ∏ v : InfinitePlace F, infiniteRowFactor F r B v := Finset.prod_nonneg (fun v _ => infinite_nonneg F r B v)
  have hna1 : 0 ≤ ∏ v : InfinitePlace F, infiniteRowFactor F r 1 v := Finset.prod_nonneg (fun v _ => infinite_nonneg F r 1 v)
  have hb1 : ∏ᶠ v, finiteRowFactor F r 1 v ≤ (∏ v ∈ S, fc F B v) * ∏ᶠ v, finiteRowFactor F r B v := by
    rw [← he, ← finprod_mul_distrib hf hs]
    exact finprod_le_finprod₀ hs1 (finite_nonneg F r 1) (hf.mul hs) (fun v => (finite_bounds F r B v).1)
  have hb2 : ∏ᶠ v, finiteRowFactor F r B v ≤ (∏ v ∈ S, fc F B v) * ∏ᶠ v, finiteRowFactor F r 1 v := by
    rw [← he, ← finprod_mul_distrib hf hs1]
    exact finprod_le_finprod₀ hs (finite_nonneg F r B) (hf.mul hs1) (fun v => (finite_bounds F r B v).2)
  have ha1 : (∏ v : InfinitePlace F, infiniteRowFactor F r 1 v) ≤ (∏ v : InfinitePlace F, ac F B v) * ∏ v : InfinitePlace F, infiniteRowFactor F r B v := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun v _ => infinite_nonneg F r 1 v) (fun v _ => (infinite_bounds F r B v).1)
  have ha2 : (∏ v : InfinitePlace F, infiniteRowFactor F r B v) ≤ (∏ v : InfinitePlace F, ac F B v) * ∏ v : InfinitePlace F, infiniteRowFactor F r 1 v := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun v _ => infinite_nonneg F r B v) (fun v _ => (infinite_bounds F r B v).2)
  constructor
  · simpa only [gc, rowProduct, mul_mul_mul_comm] using mul_le_mul ha1 hb1 hn1 (mul_nonneg (Finset.prod_nonneg (fun v _ => hac v)) hna)
  · simpa only [gc, rowProduct, mul_mul_mul_comm] using mul_le_mul ha2 hb2 hn (mul_nonneg (Finset.prod_nonneg (fun v _ => hac v)) hna1)

theorem local_rowProduct_bounds
    (A : GL (Fin 2) (AdeleRing (RingOfIntegers F) F)) :
    ∃ U : Set (GL (Fin 2) (AdeleRing (RingOfIntegers F) F)),
      IsOpen U ∧ A ∈ U ∧ ∃ m M : ℝ, 0 < m ∧ m ≤ M ∧
        ∀ (r : Fin 2 → F), r ≠ 0 → ∀ B ∈ U,
          m * rowProduct F r 1 ≤ rowProduct F r B ∧
            rowProduct F r B ≤ M * rowProduct F r 1 := by
  obtain ⟨S, hS⟩ := exists_gd F A
  let C := gc F S A + 1
  have hC : 1 ≤ C := by dsimp [C]; linarith [gc_one F S A]
  have hCp : 0 < C := lt_of_lt_of_le (by norm_num) hC
  let U : Set (AG F) := {B | gd F S B} ∩ {B | gc F S B < C}
  refine ⟨U, (gd_open F S).inter (isOpen_lt (continuous_gc F S) continuous_const),
    ⟨hS, by dsimp [C]; linarith⟩, C⁻¹, C, inv_pos.mpr hCp, ?_, ?_⟩
  · exact (inv_le_one_of_one_le₀ hC).trans hC
  · intro r hr B hB
    have h := global_bounds F S B hB.1 r hr
    have hn : 0 ≤ rowProduct F r B := mul_nonneg
      (Finset.prod_nonneg (fun v _ => infinite_nonneg F r B v))
      (finprod_nonneg (finite_nonneg F r B))
    have hn1 : 0 ≤ rowProduct F r 1 := mul_nonneg
      (Finset.prod_nonneg (fun v _ => infinite_nonneg F r 1 v))
      (finprod_nonneg (finite_nonneg F r 1))
    constructor
    · have hh : rowProduct F r 1 ≤ C * rowProduct F r B := h.1.trans (mul_le_mul_of_nonneg_right hB.2.le hn)
      exact (inv_mul_le_iff₀ hCp).mpr hh
    · exact h.2.trans (mul_le_mul_of_nonneg_right hB.2.le hn1)

end DedekindZetaZeroFree.KPChamberRowProducts

end

end

section

namespace DedekindZetaZeroFree.KPChamberRowProducts

open Matrix

noncomputable instance projectiveTopology
    (n : Type*) [Fintype n] [DecidableEq n]
    (R : Type*) [CommRing R] [TopologicalSpace R] :
    TopologicalSpace (ProjGenLinGroup n R) := by
  unfold ProjGenLinGroup
  infer_instance

theorem projective_mk_isOpenMap
    (n : Type*) [Fintype n] [DecidableEq n]
    (R : Type*) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] :
    IsOpenMap (ProjGenLinGroup.mk : GL n R → ProjGenLinGroup n R) := by
  change IsOpenMap (QuotientGroup.mk : GL n R → GL n R ⧸ Subgroup.center (GL n R))
  exact QuotientGroup.isOpenMap_coe

end DedekindZetaZeroFree.KPChamberRowProducts

end

section

namespace DedekindZetaZeroFree.KPChamberRowProducts

theorem compact_bounds_of_local
    {X Y : Type*} [TopologicalSpace Y]
    (base : X → ℝ) (hbase : ∀ x, 0 ≤ base x) (h : X → Y → ℝ)
    (hloc : ∀ y : Y, ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧
      ∃ m M : ℝ, 0 < m ∧ m ≤ M ∧
        ∀ x : X, ∀ z ∈ U,
          m * base x ≤ h x z ∧ h x z ≤ M * base x)
    (C : Set Y) (hC : IsCompact C) :
    ∃ m M : ℝ, 0 < m ∧ m ≤ M ∧
      ∀ x : X, ∀ y ∈ C,
        m * base x ≤ h x y ∧ h x y ≤ M * base x := by
  classical
  choose U hU hy m M hm hmM hb using hloc
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover U hU
    (fun y _ => Set.mem_iUnion.mpr ⟨y, hy y⟩)
  have hf : ∀ s : Finset Y, ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧
      ∀ i ∈ s, ∀ x : X, ∀ z ∈ U i,
        a * base x ≤ h x z ∧ h x z ≤ b * base x := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        exact ⟨1, 1, zero_lt_one, le_rfl, by simp⟩
    | @insert i s hi ih =>
        obtain ⟨a, b, ha, hab, hs⟩ := ih
        refine ⟨min (m i) a, max (M i) b, lt_min (hm i) ha,
          le_trans (min_le_left _ _) (le_trans (hmM i) (le_max_left _ _)), ?_⟩
        intro j hj x z hz
        rcases Finset.mem_insert.mp hj with rfl | hj
        · obtain ⟨hl, hu⟩ := hb j x z hz
          exact ⟨le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (hbase x)) hl,
            le_trans hu (mul_le_mul_of_nonneg_right (le_max_left _ _) (hbase x))⟩
        · obtain ⟨hl, hu⟩ := hs j hj x z hz
          exact ⟨le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (hbase x)) hl,
            le_trans hu (mul_le_mul_of_nonneg_right (le_max_right _ _) (hbase x))⟩
  obtain ⟨a, b, ha, hab, hs⟩ := hf t
  refine ⟨a, b, ha, hab, ?_⟩
  intro x y hyC
  obtain ⟨i, hi, hyi⟩ := Set.mem_iUnion₂.mp (ht hyC)
  exact hs i hi x y hyi

end DedekindZetaZeroFree.KPChamberRowProducts

end

section

noncomputable section

namespace DedekindZetaZeroFree.KPChamberHeight

open NumberField IsDedekindDomain Matrix
open scoped Classical

variable (F : Type) [Field F] [NumberField F]

abbrev RatGL := GL (Fin 2) F
abbrev RatPGL := ProjGenLinGroup (Fin 2) F
abbrev Adele := AdeleRing (RingOfIntegers F) F
abbrev AdelGL := GL (Fin 2) (Adele F)
abbrev AdelPGL := ProjGenLinGroup (Fin 2) (Adele F)
abbrev Line := Projectivization F (Fin 2 → F)

noncomputable instance adelPGLTopology : TopologicalSpace (AdelPGL F) := by
  unfold AdelPGL ProjGenLinGroup
  infer_instance

noncomputable def rationalDiagonal : RatPGL F →* AdelPGL F :=
  ProjGenLinGroup.map (algebraMap F (Adele F))

 def liftRat (g : RatPGL F) : RatGL F := Quotient.out g
 def liftAdel (g : AdelPGL F) : AdelGL F := Quotient.out g

 theorem row_ne_zero (A : RatGL F) :
    (fun i : Fin 2 => (A : Matrix (Fin 2) (Fin 2) F) 1 i) ≠ 0 := by
  intro h
  have hi := congrArg (fun M : Matrix (Fin 2) (Fin 2) F => M 1 1) A.mul_inv
  have hz : ∀ i, (A : Matrix (Fin 2) (Fin 2) F) 1 i = 0 :=
    fun i => congrFun h i
  simpa [Matrix.mul_apply, hz] using hi

noncomputable def bottomRow (g : RatPGL F) : Line F :=
  Projectivization.mk F
    (fun i => ((liftRat F g : Matrix (Fin 2) (Fin 2) F) 1 i))
    (row_ne_zero F (liftRat F g))

def borel : Subgroup (RatPGL F) :=
  Subgroup.closure
    {g | ∃ A : RatGL F, ProjGenLinGroup.mk A = g ∧
      (A : Matrix (Fin 2) (Fin 2) F) 1 0 = 0}

abbrev BruhatIndex := Quotient (QuotientGroup.rightRel (borel F))

theorem bottomRow_mk (A : RatGL F) :
    bottomRow F (ProjGenLinGroup.mk A) =
      Projectivization.mk F (fun i => (A : Matrix (Fin 2) (Fin 2) F) 1 i)
        (row_ne_zero F A) := by
  have h : ProjGenLinGroup.mk (liftRat F (ProjGenLinGroup.mk A)) =
      ProjGenLinGroup.mk A := Quotient.out_eq _
  obtain ⟨u, hu⟩ := ProjGenLinGroup.mk_eq_mk_iff.mp h
  unfold bottomRow
  apply (Projectivization.mk_eq_mk_iff F _ _ _ _).mpr
  refine ⟨u⁻¹, ?_⟩
  funext i
  have hi := congrArg (fun B : RatGL F =>
    (B : Matrix (Fin 2) (Fin 2) F) 1 i) hu
  change (↑u⁻¹ : F) * (A : Matrix (Fin 2) (Fin 2) F) 1 i = _
  have hi' : (liftRat F (ProjGenLinGroup.mk A) : Matrix (Fin 2) (Fin 2) F) 1 i *
      (u : F) = (A : Matrix (Fin 2) (Fin 2) F) 1 i := by
    simpa [GeneralLinearGroup.coe_scalar, Matrix.scalar, Matrix.mul_diagonal] using hi
  rw [← hi']
  simp [mul_comm, mul_left_comm, mul_assoc]
private theorem upperTri_mul_row (A G : RatGL F)
    (hA : (A : Matrix (Fin 2) (Fin 2) F) 1 0 = 0) :
    (fun j => ((A * G : RatGL F) : Matrix (Fin 2) (Fin 2) F) 1 j)
      = (A : Matrix (Fin 2) (Fin 2) F) 1 1 •
        (fun j => (G : Matrix (Fin 2) (Fin 2) F) 1 j) := by
  funext j
  fin_cases j <;>
    simp [GeneralLinearGroup.coe_mul, Matrix.mul_apply, hA, Fin.sum_univ_two]

private theorem upperTri_11_ne_zero (A : RatGL F)
    (hA : (A : Matrix (Fin 2) (Fin 2) F) 1 0 = 0) :
    (A : Matrix (Fin 2) (Fin 2) F) 1 1 ≠ 0 := by
  have hd := GeneralLinearGroup.det_ne_zero A
  rw [Matrix.det_fin_two] at hd
  intro h
  exact hd (by rw [hA, h]; ring)

private theorem bottomRow_borel_mul (b x : RatPGL F) (hb : b ∈ borel F) :
    bottomRow F (b * x) = bottomRow F x := by
  refine Subgroup.closure_induction
    (k := {g | ∃ A : RatGL F, ProjGenLinGroup.mk A = g ∧
      (A : Matrix (Fin 2) (Fin 2) F) 1 0 = 0})
    (p := fun b _ => ∀ y, bottomRow F (b * y) = bottomRow F y)
    ?_ ?_ ?_ ?_ hb x
  · rintro g ⟨A, rfl, hA⟩ y
    rw [show y = ProjGenLinGroup.mk (liftRat F y) from (Quotient.out_eq y).symm, ← map_mul,
      bottomRow_mk, bottomRow_mk]
    refine (Projectivization.mk_eq_mk_iff F _ _ _ _).2
      ⟨Units.mk0 _ (upperTri_11_ne_zero F A hA), (upperTri_mul_row F A (liftRat F y) hA).symm⟩
  · intro y; simp
  · intro p q _ _ hp hq y
    rw [mul_assoc, hp (q * y), hq y]
  · intro p _ hp y
    have h := hp (p⁻¹ * y)
    rw [← mul_assoc, mul_inv_cancel, one_mul] at h
    exact h.symm

private theorem bottomRow_respect (x y : RatPGL F)
    (h : QuotientGroup.rightRel (borel F) x y) :
    bottomRow F x = bottomRow F y := by
  have hb : y * x⁻¹ ∈ borel F := (QuotientGroup.rightRel_apply).1 h
  have hy : y = (y * x⁻¹) * x := by group
  rw [hy, bottomRow_borel_mul F _ x hb]

theorem rational_bruhat_index :
    ∃ e : BruhatIndex F ≃ Line F,
      ∀ g : RatPGL F, e (Quotient.mk (QuotientGroup.rightRel (borel F)) g) = bottomRow F g := by
  let f : BruhatIndex F → Line F :=
    Quotient.lift (fun g => bottomRow F g) (fun a b h => bottomRow_respect F a b h)
  have hf : ∀ g, f (Quotient.mk (QuotientGroup.rightRel (borel F)) g) = bottomRow F g :=
    fun g => Quotient.lift_mk _ _ g
  have hinj : Function.Injective f := by
    intro x y hxy
    rw [← Quotient.out_eq x, ← Quotient.out_eq y] at hxy
    simp only [hf] at hxy
    have hrow : Projectivization.mk F
        (fun i => (liftRat F (Quotient.out x) : Matrix (Fin 2) (Fin 2) F) 1 i)
        (row_ne_zero F (liftRat F (Quotient.out x))) =
        Projectivization.mk F
        (fun i => (liftRat F (Quotient.out y) : Matrix (Fin 2) (Fin 2) F) 1 i)
        (row_ne_zero F (liftRat F (Quotient.out y))) := by
      have hx' : ProjGenLinGroup.mk (liftRat F (Quotient.out x)) = Quotient.out x := Quotient.out_eq _
      have hy' : ProjGenLinGroup.mk (liftRat F (Quotient.out y)) = Quotient.out y := Quotient.out_eq _
      have e1 : Projectivization.mk F
          (fun i => (liftRat F (Quotient.out x) : Matrix (Fin 2) (Fin 2) F) 1 i)
          (row_ne_zero F (liftRat F (Quotient.out x))) = bottomRow F (Quotient.out x) :=
        (bottomRow_mk F (liftRat F (Quotient.out x))).symm.trans (congrArg (bottomRow F) hx')
      have e2 : Projectivization.mk F
          (fun i => (liftRat F (Quotient.out y) : Matrix (Fin 2) (Fin 2) F) 1 i)
          (row_ne_zero F (liftRat F (Quotient.out y))) = bottomRow F (Quotient.out y) :=
        (bottomRow_mk F (liftRat F (Quotient.out y))).symm.trans (congrArg (bottomRow F) hy')
      exact e1.trans (hxy.trans e2.symm)
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff F _ _ _ _).1 hrow
    have hmem : Quotient.out y * (Quotient.out x)⁻¹ ∈ borel F := by
      let G : RatGL F := liftRat F (Quotient.out x)
      let G' : RatGL F := liftRat F (Quotient.out y)
      have hG : ProjGenLinGroup.mk G = Quotient.out x := Quotient.out_eq _
      have hG' : ProjGenLinGroup.mk G' = Quotient.out y := Quotient.out_eq _
      have hB : ProjGenLinGroup.mk (G' * G⁻¹) = Quotient.out y * (Quotient.out x)⁻¹ := by
        rw [map_mul, map_inv, hG, hG']
      rw [← hB]
      apply Subgroup.subset_closure
      refine ⟨G' * G⁻¹, rfl, ?_⟩
      rw [GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
      have hrow' : ∀ j, (G' : Matrix (Fin 2) (Fin 2) F) 1 j =
          (a : F)⁻¹ * (G : Matrix (Fin 2) (Fin 2) F) 1 j := by
        intro j
        have hh := congrFun ha j
        simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul] at hh
        rw [← hh, ← mul_assoc, inv_mul_cancel₀ (Units.ne_zero a), one_mul]
      rw [hrow' 0, hrow' 1]
      have hgg : (G : Matrix (Fin 2) (Fin 2) F) 1 0 * (G⁻¹ : Matrix (Fin 2) (Fin 2) F) 0 0
          + (G : Matrix (Fin 2) (Fin 2) F) 1 1 * (G⁻¹ : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 := by
        have hh2 := congrArg (fun M : RatGL F => (M : Matrix (Fin 2) (Fin 2) F) 1 0)
          (mul_inv_cancel G)
        rw [GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
          GeneralLinearGroup.coe_one, Matrix.one_apply] at hh2
        norm_num at hh2
        exact hh2
      rw [GeneralLinearGroup.coe_inv]
      linear_combination (a : F)⁻¹ * hgg
    rw [← Quotient.out_eq x, ← Quotient.out_eq y]
    exact Quotient.sound ((QuotientGroup.rightRel_apply).2 hmem)
  have hsurj : Function.Surjective f := by
    intro ℓ
    obtain ⟨r, hr, rfl⟩ : ∃ r hr, Projectivization.mk F r hr = ℓ :=
      ⟨ℓ.rep, ℓ.rep_nonzero, ℓ.mk_rep⟩
    by_cases h1 : r 1 = 0
    · refine ⟨Quotient.mk _ (ProjGenLinGroup.mk
        (GeneralLinearGroup.mkOfDetNeZero !![0, 1; r 0, r 1] ?_)), ?_⟩
      · have h0 : r 0 ≠ 0 := by
          intro h0
          exact hr (by funext i; fin_cases i <;> simp [h1, h0])
        simpa [Matrix.det_fin_two, h1] using h0
      · rw [hf, bottomRow_mk]
        refine (Projectivization.mk_eq_mk_iff F _ _ _ _).2 ⟨1, ?_⟩
        funext i
        fin_cases i <;> simp
    · refine ⟨Quotient.mk _ (ProjGenLinGroup.mk
        (GeneralLinearGroup.mkOfDetNeZero !![1, 0; r 0, r 1] ?_)), ?_⟩
      · simpa [Matrix.det_fin_two] using h1
      · rw [hf, bottomRow_mk]
        refine (Projectivization.mk_eq_mk_iff F _ _ _ _).2 ⟨1, ?_⟩
        funext i
        fin_cases i <;> simp
  refine ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, fun g => ?_⟩
  change f (Quotient.mk (QuotientGroup.rightRel (borel F)) g) = bottomRow F g
  exact hf g

def rowAction {R : Type*} [CommRing R]
    (r : Fin 2 → R) (A : GL (Fin 2) R) (j : Fin 2) : R :=
  ∑ i : Fin 2, r i * (A : Matrix (Fin 2) (Fin 2) R) i j

def infiniteEval (v : InfinitePlace F) : Adele F →+* v.Completion :=
  (Pi.evalRingHom (fun w : InfinitePlace F => w.Completion) v).comp (RingHom.fst _ _)

def finiteEval (v : HeightOneSpectrum (RingOfIntegers F)) :
    Adele F →+* v.adicCompletion F :=
  (RestrictedProduct.evalRingHom _ v).comp (RingHom.snd _ _)

noncomputable def finiteFactor (r : Fin 2 → F) (A : AdelGL F)
    (v : HeightOneSpectrum (RingOfIntegers F)) : ℝ :=
  let A_v := GeneralLinearGroup.map (finiteEval F v) A
  let r_v := fun i => (algebraMap F (v.adicCompletion F)) (r i)
  (max (‖rowAction r_v A_v 0‖) (‖rowAction r_v A_v 1‖)) /
    Real.sqrt (‖((GeneralLinearGroup.det A_v : (v.adicCompletion F)ˣ) : v.adicCompletion F)‖)

noncomputable def infiniteDegree (v : InfinitePlace F) : ℕ :=
  if NumberField.InfinitePlace.IsReal v then 1 else 2

noncomputable def infiniteFactor (r : Fin 2 → F) (A : AdelGL F)
    (v : InfinitePlace F) : ℝ :=
  let A_v := GeneralLinearGroup.map (infiniteEval F v) A
  let r_v := fun i => (algebraMap F v.Completion) (r i)
  (Real.sqrt (‖rowAction r_v A_v 0‖ ^ 2 + ‖rowAction r_v A_v 1‖ ^ 2) /
    Real.sqrt (‖((GeneralLinearGroup.det A_v : v.Completionˣ) : v.Completion)‖)) ^
      infiniteDegree F v

private theorem eventual_entry (x : Adele F) : ∀ᶠ v : HeightOneSpectrum (RingOfIntegers F) in Filter.cofinite,
    ‖finiteEval F v x‖ ≤ 1 := by
  filter_upwards [FiniteAdeleRing.cofinite_mem_adicCompletionIntegers x.2] with v hv
  rw [FinitePlace.norm_def]
  rw [HeightOneSpectrum.mem_adicCompletionIntegers] at hv
  exact_mod_cast (WithZeroMulInt.toNNReal_le_one_iff (by exact_mod_cast HeightOneSpectrum.one_lt_absNorm v)).mpr hv
private theorem eventual_unit (x : (Adele F)ˣ) : ∀ᶠ v : HeightOneSpectrum (RingOfIntegers F) in Filter.cofinite,
    ‖finiteEval F v x‖ = 1 := by
  have h := (FiniteAdeleRing.isUnit_iff.mp ((RingHom.snd _ _).isUnit_map x.isUnit)).2
  filter_upwards [h] with v hv
  rw [FinitePlace.norm_def]
  change Valued.v (finiteEval F v (x : Adele F)) = 1 at hv
  rw [hv]
  simp
private theorem row_le {K : Type*} [NormedField K] [IsUltrametricDist K]
    (r : Fin 2 → K) (A : GL (Fin 2) K) (hA : ∀ i j, ‖(A : Matrix (Fin 2) (Fin 2) K) i j‖ ≤ 1) :
    ∀ j, ‖rowAction r A j‖ ≤ max ‖r 0‖ ‖r 1‖ := by
  intro j
  simp only [rowAction, Fin.sum_univ_two]
  apply (IsUltrametricDist.norm_add_le_max _ _).trans
  apply max_le
  · rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hA 0 j)).trans (le_max_left _ _)
  · rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hA 1 j)).trans (le_max_right _ _)
private theorem row_norm_eq {K : Type*} [NormedField K] [IsUltrametricDist K]
    (r : Fin 2 → K) (A : GL (Fin 2) K)
    (hA : ∀ i j, ‖(A : Matrix (Fin 2) (Fin 2) K) i j‖ ≤ 1)
    (hiA : ∀ i j, ‖((A⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) i j‖ ≤ 1) :
    max ‖rowAction r A 0‖ ‖rowAction r A 1‖ = max ‖r 0‖ ‖r 1‖ := by
  apply le_antisymm (max_le (row_le r A hA 0) (row_le r A hA 1))
  have he : rowAction (rowAction r A) A⁻¹ = r := by
    change ((r ᵥ* (A : Matrix (Fin 2) (Fin 2) K)) ᵥ* ((A⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)) = r
    rw [Matrix.vecMul_vecMul, A.mul_inv, Matrix.vecMul_one]
  have h0 := row_le (rowAction r A) A⁻¹ hiA 0
  have h1 := row_le (rowAction r A) A⁻¹ hiA 1
  rw [he] at h0 h1
  exact max_le h0 h1

theorem finiteFactor_eventually_one (r : Fin 2 → F) (hr : r ≠ 0)
    (A : AdelGL F) :
    ∀ᶠ v : HeightOneSpectrum (RingOfIntegers F) in Filter.cofinite,
      finiteFactor F r A v = 1 := by
  have hn (a : F) (ha : a ≠ 0) : ∀ᶠ v : HeightOneSpectrum (RingOfIntegers F) in Filter.cofinite,
      ‖algebraMap F (v.adicCompletion F) a‖ = 1 := by
    exact Filter.eventually_cofinite.mpr
      (Function.HasFiniteMulSupport.fun_comp_of_injective
        FinitePlace.equivHeightOneSpectrum.symm.injective
        (FinitePlace.hasFiniteMulSupport ha))
  have hb (a : F) : ∀ᶠ v : HeightOneSpectrum (RingOfIntegers F) in Filter.cofinite,
      ‖algebraMap F (v.adicCompletion F) a‖ ≤ 1 := by
    by_cases ha : a = 0
    · simp [ha]
    · exact (hn a ha).mono (fun _ h => h.le)
  obtain ⟨i, hi⟩ : ∃ i, r i ≠ 0 := Function.ne_iff.mp hr
  have hm : ∀ᶠ v : HeightOneSpectrum (RingOfIntegers F) in Filter.cofinite,
      max ‖algebraMap F (v.adicCompletion F) (r 0)‖
        ‖algebraMap F (v.adicCompletion F) (r 1)‖ = 1 := by
    filter_upwards [hb (r 0), hb (r 1), hn (r i) hi] with v h0 h1 hi
    apply le_antisymm (max_le h0 h1)
    fin_cases i
    · rw [← hi]; exact le_max_left _ _
    · rw [← hi]; exact le_max_right _ _
  have hA : ∀ᶠ v : HeightOneSpectrum (RingOfIntegers F) in Filter.cofinite,
      ∀ i j, ‖finiteEval F v ((A : Matrix (Fin 2) (Fin 2) (Adele F)) i j)‖ ≤ 1 := by
    exact Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (fun j =>
      eventual_entry F ((A : Matrix (Fin 2) (Fin 2) (Adele F)) i j)))
  have hiA : ∀ᶠ v : HeightOneSpectrum (RingOfIntegers F) in Filter.cofinite,
      ∀ i j, ‖finiteEval F v (((A⁻¹ : AdelGL F) : Matrix (Fin 2) (Fin 2) (Adele F)) i j)‖ ≤ 1 := by
    exact Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (fun j =>
      eventual_entry F (((A⁻¹ : AdelGL F) : Matrix (Fin 2) (Fin 2) (Adele F)) i j)))
  filter_upwards [hm, hA, hiA, eventual_unit F (GeneralLinearGroup.det A)] with v hm hA hiA hd
  unfold finiteFactor
  dsimp only
  have hiAv : ∀ i j, ‖(((GeneralLinearGroup.map (finiteEval F v) A)⁻¹ : GL (Fin 2) (v.adicCompletion F)) : Matrix (Fin 2) (Fin 2) (v.adicCompletion F)) i j‖ ≤ 1 := by
    rw [← map_inv]
    exact hiA
  rw [row_norm_eq _ _ hA hiAv, hm]
  have hdv : ‖(GeneralLinearGroup.det (GeneralLinearGroup.map (finiteEval F v) A) : v.adicCompletion F)‖ = 1 := by
    change ‖((finiteEval F v).mapMatrix (A : Matrix (Fin 2) (Fin 2) (Adele F))).det‖ = 1
    rw [← RingHom.map_det]
    exact hd
  rw [hdv, Real.sqrt_one, div_one]

noncomputable def rowHeight (r : Fin 2 → F) (A : AdelGL F) : ℝ :=
  (∏ v : InfinitePlace F, infiniteFactor F r A v) *
    ∏ᶠ v : HeightOneSpectrum (RingOfIntegers F), finiteFactor F r A v

noncomputable def height (ℓ : Line F) (g : AdelPGL F) : ℝ :=
  rowHeight F ℓ.rep (liftAdel F g)

private theorem row_smul {K : Type*} [Field K] (f : F →+* K)
    (r : Fin 2 → F) (a : F) (A : GL (Fin 2) K) (i : Fin 2) :
    rowAction (fun j => f ((a • r) j)) A i = f a * rowAction (fun j => f (r j)) A i := by
  simp [rowAction, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum, mul_assoc]
  ring

private theorem finiteFactor_smul (r : Fin 2 → F) (a : F) (A : AdelGL F)
    (v : HeightOneSpectrum (RingOfIntegers F)) :
    finiteFactor F (a • r) A v =
      ‖algebraMap F (v.adicCompletion F) a‖ * finiteFactor F r A v := by
  unfold finiteFactor
  dsimp only
  rw [row_smul, row_smul, norm_mul, norm_mul, ← mul_max_of_nonneg _ _ (norm_nonneg _)]
  ring

private theorem infiniteFactor_smul (r : Fin 2 → F) (a : F) (A : AdelGL F)
    (v : InfinitePlace F) :
    infiniteFactor F (a • r) A v =
      (v a) ^ v.mult * infiniteFactor F r A v := by
  unfold infiniteFactor
  dsimp only
  rw [row_smul, row_smul, norm_mul, norm_mul]
  have he : ∀ b c d : ℝ, (b*c)^2+(b*d)^2 = b^2*(c^2+d^2) := by intros; ring
  rw [he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  rw [mul_div_assoc, mul_pow]
  have hn : ‖algebraMap F v.Completion a‖ = v a := by
    rw [AbsoluteValue.Completion.algebraMap_def, AbsoluteValue.Completion.norm_coe] <;> rfl
  rw [hn]
  rfl

theorem rowHeight_smul (r : Fin 2 → F) (hr : r ≠ 0)
    (a : F) (ha : a ≠ 0) (A : AdelGL F) :
    rowHeight F (a • r) A = rowHeight F r A := by
  have hf : Function.HasFiniteMulSupport (finiteFactor F r A) :=
    Filter.eventually_cofinite.mp (finiteFactor_eventually_one F r hr A)
  have ha' : Function.HasFiniteMulSupport
      (fun v : HeightOneSpectrum (RingOfIntegers F) =>
        ‖algebraMap F (v.adicCompletion F) a‖) :=
    Function.HasFiniteMulSupport.fun_comp_of_injective
      FinitePlace.equivHeightOneSpectrum.symm.injective
      (FinitePlace.hasFiniteMulSupport ha)
  have hp : (∏ v : InfinitePlace F, v a ^ v.mult) *
      (∏ᶠ v : HeightOneSpectrum (RingOfIntegers F),
        ‖algebraMap F (v.adicCompletion F) a‖) = 1 := by
    rw [← finprod_comp_equiv (FinitePlace.equivHeightOneSpectrum (K := F))]
    have he : ∀ v : FinitePlace F,
        ‖algebraMap F ((FinitePlace.equivHeightOneSpectrum v).adicCompletion F) a‖ = v a := by
      intro v
      change FinitePlace.equivHeightOneSpectrum.symm (FinitePlace.equivHeightOneSpectrum v) a = v a
      rw [Equiv.symm_apply_apply]
    simp_rw [he]
    exact NumberField.prod_abs_eq_one ha
  unfold rowHeight
  simp_rw [finiteFactor_smul, infiniteFactor_smul]
  rw [Finset.prod_mul_distrib, finprod_mul_distrib ha' hf]
  calc
    _ = ((∏ v : InfinitePlace F, v a ^ v.mult) *
        (∏ᶠ v : HeightOneSpectrum (RingOfIntegers F),
          ‖algebraMap F (v.adicCompletion F) a‖)) *
        ((∏ v : InfinitePlace F, infiniteFactor F r A v) *
          ∏ᶠ v : HeightOneSpectrum (RingOfIntegers F), finiteFactor F r A v) := by ring
    _ = _ := by rw [hp, one_mul]

private theorem row_scalar {K : Type*} [CommRing K]
    (r : Fin 2 → K) (A : GL (Fin 2) K) (u : Kˣ) (i : Fin 2) :
    rowAction r (A * GeneralLinearGroup.scalar (Fin 2) u) i =
      (u : K) * rowAction r A i := by
  simp [rowAction, GeneralLinearGroup.coe_scalar, Matrix.scalar, Matrix.mul_diagonal,
    Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]
  ring
private theorem det_scalar_norm {K : Type*} [NormedField K]
    (A : GL (Fin 2) K) (u : Kˣ) :
    Real.sqrt ‖((GeneralLinearGroup.det (A * GeneralLinearGroup.scalar (Fin 2) u)) : K)‖ =
      ‖(u : K)‖ * Real.sqrt ‖((GeneralLinearGroup.det A) : K)‖ := by
  simp only [map_mul, GeneralLinearGroup.det_scalar, Fintype.card_fin,
    Units.val_mul, Units.val_pow_eq_pow_val, norm_mul, norm_pow]
  rw [Real.sqrt_mul (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  ring
private theorem finite_scalar {F : Type} [Field F] [NumberField F]
    (r : Fin 2 → F) (A : AdelGL F) (u : (Adele F)ˣ)
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)) :
    finiteFactor F r (A * GeneralLinearGroup.scalar (Fin 2) u) v =
      finiteFactor F r A v := by
  unfold finiteFactor
  rw [(GeneralLinearGroup.map _).map_mul, GeneralLinearGroup.map_scalar]
  dsimp only
  rw [row_scalar, row_scalar, det_scalar_norm, norm_mul, norm_mul,
    ← mul_max_of_nonneg _ _ (norm_nonneg _)]
  exact mul_div_mul_left _ _ (norm_ne_zero_iff.mpr (Units.ne_zero _))
private theorem infinite_scalar {F : Type} [Field F] [NumberField F]
    (r : Fin 2 → F) (A : AdelGL F) (u : (Adele F)ˣ)
    (v : NumberField.InfinitePlace F) :
    infiniteFactor F r (A * GeneralLinearGroup.scalar (Fin 2) u) v =
      infiniteFactor F r A v := by
  unfold infiniteFactor
  rw [(GeneralLinearGroup.map _).map_mul, GeneralLinearGroup.map_scalar]
  dsimp only
  rw [row_scalar, row_scalar, det_scalar_norm, norm_mul, norm_mul]
  have he : ∀ a b c : ℝ, (a*b)^2+(a*c)^2 = a^2*(b^2+c^2) := by intros; ring
  rw [he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  rw [mul_div_mul_left _ _ (norm_ne_zero_iff.mpr (Units.ne_zero _))]

theorem rowHeight_scalar_invariant (r : Fin 2 → F) (A B : AdelGL F)
    (h : ProjGenLinGroup.mk A = ProjGenLinGroup.mk B) :
    (∀ v, finiteFactor F r A v = finiteFactor F r B v) ∧
      (∀ v, infiniteFactor F r A v = infiniteFactor F r B v) := by
  obtain ⟨u, hu⟩ := ProjGenLinGroup.mk_eq_mk_iff.mp h
  subst B
  exact ⟨fun v => (finite_scalar r A u v).symm,
    fun v => (infinite_scalar r A u v).symm⟩

theorem height_mk (r : Fin 2 → F) (hr : r ≠ 0) (A : AdelGL F) :
    height F (Projectivization.mk F r hr) (ProjGenLinGroup.mk A) =
      rowHeight F r A := by
  obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep F r hr
  have hA : ProjGenLinGroup.mk (liftAdel F (ProjGenLinGroup.mk A)) =
      ProjGenLinGroup.mk A := Quotient.out_eq _
  obtain ⟨hfin, hinf⟩ := rowHeight_scalar_invariant F r _ A hA
  have h₁ : rowHeight F r (liftAdel F (ProjGenLinGroup.mk A)) = rowHeight F r A := by
    unfold rowHeight
    rw [Finset.prod_congr rfl (fun i _ => hinf i), finprod_congr hfin]
  unfold height
  rw [← hu]
  change rowHeight F ((u : F) • r) _ = _
  rw [rowHeight_smul F r hr (u : F) u.ne_zero, h₁]

private theorem local_row_ne_zero {K : Type*} [Field K]
    (f : F →+* K) (r : Fin 2 → F) (hr : r ≠ 0) (A : GL (Fin 2) K) :
    rowAction (fun i => f (r i)) A ≠ 0 := by
  intro h
  have he : (fun i => f (r i)) = 0 :=
    Matrix.eq_zero_of_vecMul_eq_zero (GeneralLinearGroup.det_ne_zero A) h
  apply hr
  funext i
  exact f.injective (by simpa using congrFun he i)

private theorem norm_max_pos {K : Type*} [NormedField K]
    (r : Fin 2 → K) (hr : r ≠ 0) : 0 < max ‖r 0‖ ‖r 1‖ := by
  have hn : r 0 ≠ 0 ∨ r 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hr
    funext i
    fin_cases i <;> simp [h]
  rcases hn with hn | hn
  · exact lt_of_lt_of_le (norm_pos_iff.mpr hn) (le_max_left _ _)
  · exact lt_of_lt_of_le (norm_pos_iff.mpr hn) (le_max_right _ _)

private theorem finiteFactor_pos (r : Fin 2 → F) (hr : r ≠ 0) (A : AdelGL F)
    (v : HeightOneSpectrum (RingOfIntegers F)) : 0 < finiteFactor F r A v := by
  unfold finiteFactor
  exact div_pos
    (norm_max_pos _ (local_row_ne_zero F (algebraMap F _) r hr _))
    (Real.sqrt_pos.mpr (norm_pos_iff.mpr (Units.ne_zero _)))

private theorem infiniteFactor_pos (r : Fin 2 → F) (hr : r ≠ 0) (A : AdelGL F)
    (v : InfinitePlace F) : 0 < infiniteFactor F r A v := by
  unfold infiniteFactor
  apply pow_pos
  apply div_pos
  · apply Real.sqrt_pos.mpr
    have hp := norm_max_pos _
      (local_row_ne_zero F (algebraMap F v.Completion) r hr
        (GeneralLinearGroup.map (infiniteEval F v) A))
    have h0 := norm_nonneg
      (rowAction (fun i => (algebraMap F v.Completion) (r i))
        (GeneralLinearGroup.map (infiniteEval F v) A) 0)
    have h1 := norm_nonneg
      (rowAction (fun i => (algebraMap F v.Completion) (r i))
        (GeneralLinearGroup.map (infiniteEval F v) A) 1)
    rcases lt_max_iff.mp hp with h | h <;> nlinarith
  · exact Real.sqrt_pos.mpr (norm_pos_iff.mpr (Units.ne_zero _))

theorem rowHeight_pos (r : Fin 2 → F) (hr : r ≠ 0) (A : AdelGL F) :
    0 < rowHeight F r A := by
  unfold rowHeight
  exact mul_pos (Finset.prod_pos (fun v _ => infiniteFactor_pos F r hr A v))
    (finprod_induction (fun x : ℝ => 0 < x) zero_lt_one
      (fun _ _ => mul_pos) (fun v => finiteFactor_pos F r hr A v))

theorem height_pos (ℓ : Line F) (g : AdelPGL F) : 0 < height F ℓ g := by
  exact rowHeight_pos F ℓ.rep ℓ.rep_nonzero (liftAdel F g)

private theorem fin_one (r : Fin 2 → F) (v : HeightOneSpectrum (RingOfIntegers F)) :
  finiteFactor F r 1 v = max ((FinitePlace.equivHeightOneSpectrum.symm v) (r 0)) ((FinitePlace.equivHeightOneSpectrum.symm v) (r 1)) := by
  simp [finiteFactor, rowAction, GeneralLinearGroup.coe_one, Matrix.one_apply]
  rfl
private theorem inf_one (r : Fin 2 → F) (v : InfinitePlace F) :
  infiniteFactor F r 1 v = (Real.sqrt ((v (r 0))^2 + (v (r 1))^2)) ^ v.mult := by
  have hn (a : F) : ‖algebraMap F v.Completion a‖ = v a := by
    rw [AbsoluteValue.Completion.algebraMap_def, AbsoluteValue.Completion.norm_coe] <;> rfl
  simp [infiniteFactor, rowAction, GeneralLinearGroup.coe_one, Matrix.one_apply, hn]
  rfl
private theorem mulHeight_formula (r : Fin 2 → F) (hr : r ≠ 0) :
    Height.mulHeight r = (∏ v : InfinitePlace F, (max (v (r 0)) (v (r 1))) ^ v.mult) *
      ∏ᶠ v : HeightOneSpectrum (RingOfIntegers F), max ((FinitePlace.equivHeightOneSpectrum.symm v) (r 0)) ((FinitePlace.equivHeightOneSpectrum.symm v) (r 1)) := by
  rw [NumberField.mulHeight_eq hr]
  have hs (f : Fin 2 → ℝ) : (⨆ i, f i) = max (f 0) (f 1) := by
    apply le_antisymm
    · apply ciSup_le; intro i; fin_cases i
      · exact le_max_left _ _
      · exact le_max_right _ _
    · exact max_le (le_ciSup (Set.finite_range f).bddAbove 0) (le_ciSup (Set.finite_range f).bddAbove 1)
  simp only [hs]
  rw [← finprod_comp_equiv (FinitePlace.equivHeightOneSpectrum (K := F))]
  congr 1
  apply finprod_congr
  intro v
  rw [Equiv.symm_apply_apply]
private theorem euclidean_bounds (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    max a b ≤ Real.sqrt (a^2 + b^2) ∧
    Real.sqrt (a^2 + b^2) ≤ 2 * max a b := by
  have hm : 0 ≤ max a b := ha.trans (le_max_left _ _)
  have hs := Real.sq_sqrt (show 0 ≤ a^2+b^2 by positivity)
  have hs0 := Real.sqrt_nonneg (a^2+b^2)
  have hma := le_max_left a b
  have hmb := le_max_right a b
  constructor
  · apply max_le <;> nlinarith [sq_nonneg a, sq_nonneg b]
  · nlinarith [sq_nonneg (max a b - a), sq_nonneg (max a b - b)]

theorem height_one_compare :
    ∃ C_F : ℝ, 0 < C_F ∧ ∀ ℓ : Line F,
      1 ≤ height F ℓ 1 ∧
        Projectivization.mulHeight ℓ ≤ height F ℓ 1 ∧
        height F ℓ 1 ≤ C_F * Projectivization.mulHeight ℓ := by
  let CF : ℝ := ∏ v : InfinitePlace F, (2 : ℝ)^v.mult
  refine ⟨CF, Finset.prod_pos (fun _ _ => by positivity), ?_⟩
  intro ℓ
  induction ℓ using Projectivization.ind with
  | h r hr =>
    rw [← ProjGenLinGroup.mk_one (n := Fin 2) (R := Adele F), height_mk,
      Projectivization.mulHeight_mk]
    have hp : 0 ≤ ∏ᶠ v : HeightOneSpectrum (RingOfIntegers F),
        max ((FinitePlace.equivHeightOneSpectrum.symm v) (r 0))
          ((FinitePlace.equivHeightOneSpectrum.symm v) (r 1)) := by
      exact finprod_nonneg (fun v => (AbsoluteValue.nonneg _ _).trans (le_max_left _ _))
    have hl : Height.mulHeight r ≤ rowHeight F r 1 := by
      rw [mulHeight_formula F r hr]
      unfold rowHeight
      simp_rw [fin_one, inf_one]
      apply mul_le_mul_of_nonneg_right _ hp
      apply Finset.prod_le_prod₀
      · intro v _; positivity
      · intro v _
        exact pow_le_pow_left₀ (by positivity)
          (euclidean_bounds _ _ (AbsoluteValue.nonneg _ _) (AbsoluteValue.nonneg _ _)).1 _
    have hu : rowHeight F r 1 ≤ CF * Height.mulHeight r := by
      rw [mulHeight_formula F r hr]
      unfold rowHeight
      simp_rw [fin_one, inf_one]
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ hp
      change _ ≤ (∏ v : InfinitePlace F, (2 : ℝ)^v.mult) * _
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_le_prod₀
      · intro v _; positivity
      · intro v _
        rw [← mul_pow]
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _)
          (euclidean_bounds _ _ (AbsoluteValue.nonneg _ _) (AbsoluteValue.nonneg _ _)).2 _
    exact ⟨(Height.one_le_mulHeight r).trans hl, hl, hu⟩

theorem compact_uniform_height (C : Set (AdelPGL F)) (hC : IsCompact C) :
    ∃ m M : ℝ, 0 < m ∧ m ≤ M ∧
      ∀ (ℓ : Line F) (g : AdelPGL F), g ∈ C →
        m * height F ℓ 1 ≤ height F ℓ g ∧
          height F ℓ g ≤ M * height F ℓ 1 := by
  apply KPChamberRowProducts.compact_bounds_of_local
    (fun ℓ : Line F => height F ℓ 1)
    (fun ℓ => (height_pos F ℓ 1).le) (height F) ?_ C hC
  intro g
  let A : AdelGL F := liftAdel F g
  have hA : ProjGenLinGroup.mk A = g := Quotient.out_eq _
  obtain ⟨U, hU, hAU, m, M, hm, hmM, hb⟩ :=
    KPChamberRowProducts.local_rowProduct_bounds F A
  refine ⟨ProjGenLinGroup.mk '' U, ?_, ?_, m, M, hm, hmM, ?_⟩
  · exact KPChamberRowProducts.projective_mk_isOpenMap
      (Fin 2) (Adele F) U hU
  · exact ⟨A, hAU, hA⟩
  · intro ℓ z hz
    obtain ⟨B, hBU, rfl⟩ := hz
    induction ℓ using Projectivization.ind with
    | h r hr =>
      have he (D : AdelGL F) : KPChamberRowProducts.rowProduct F r D =
          rowHeight F r D := rfl
      have h := hb r hr B hBU
      rw [he 1, he B] at h
      rw [height_mk,
        ← ProjGenLinGroup.mk_one (n := Fin 2) (R := Adele F), height_mk]
      exact h

end DedekindZetaZeroFree.KPChamberHeight

end

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Ideals.PrincipalPrimePowerChineseRemainder
section






open scoped NumberField Classical
open NumberField IsDedekindDomain

noncomputable section
namespace DedekindZetaZeroFree.MaskedPrimePowerCRTFactorization
open LocalFiniteSums
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F]
variable {A : SArithmeticData F} {σ : F →+* ℂ}
variable {η : RayClassCharacter F A.modulus} {hS : A.ContainsTraceBadPlaces}

abbrev exponent (p : ExteriorPrime A) (I : A.Exterior) : ℕ :=
  idealPrimeExponent p.val.asIdeal I.val

abbrev PrimePowerProduct (C : A.GeneralArithmeticContext σ η hS)
    (I : A.Exterior) (P : Finset (ExteriorPrime A)) :=
  (p : P) → Residue C p.val (exponent p.val I)

open UniqueFactorizationMonoid

private theorem support_factor_aux (I : A.Exterior) (P : Finset (ExteriorPrime A))
    (hP : ∀ p : ExteriorPrime A, exponent p I ≠ 0 → p ∈ P) :
    I.val = ∏ p ∈ P, p.val.asIdeal ^ exponent p I := by
  let Q := P.image (fun p => p.val.asIdeal)
  have hsub : idealPrimeSupport I.val ⊆ Q := by
    intro p hp
    have hp' : p ∈ normalizedFactors I.val := Multiset.mem_toFinset.mp hp
    have hprime := prime_of_normalized_factor p hp'
    let v : HeightOneSpectrum (𝓞 F) := ⟨p, Ideal.isPrime_of_prime hprime, hprime.ne_zero⟩
    have hv : p ⊔ A.cS = ⊤ := by
      apply top_unique
      rw [← I.property.2]
      exact sup_le_sup_right (Ideal.dvd_iff_le.mp (dvd_of_mem_normalizedFactors hp')) _
    let ep : ExteriorPrime A := ⟨v, hv⟩
    have hep : ep ∈ P := hP ep (Multiset.count_ne_zero.mpr hp')
    exact Finset.mem_image.mpr ⟨ep, hep, rfl⟩
  have hq : I.val = ∏ p ∈ Q, p ^ idealPrimeExponent p I.val := by
    calc
      I.val = ∏ p ∈ idealPrimeSupport I.val, p ^ idealPrimeExponent p I.val :=
        ((Finset.prod_multiset_count (normalizedFactors I.val)).symm.trans
          (Ideal.prod_normalizedFactors_eq_self I.property.1)).symm
      _ = ∏ p ∈ Q, p ^ idealPrimeExponent p I.val := by
        apply Finset.prod_subset hsub
        intro p hp hpn
        rw [show idealPrimeExponent p I.val = 0 from Multiset.count_eq_zero.mpr
          (by simpa only [idealPrimeSupport, Multiset.mem_toFinset] using hpn), pow_zero]
  refine hq.trans ?_
  exact Finset.prod_image (f := fun p => p ^ idealPrimeExponent p I.val)
    (g := fun p : ExteriorPrime A => p.val.asIdeal) (fun a ha b hb hab => by
      apply Subtype.ext
      exact HeightOneSpectrum.asIdeal_injective hab)

 theorem principal_span_factorization (C : A.GeneralArithmeticContext σ η hS)
    (I : A.Exterior) (x : A.R) (hx : A.Generates I x)
    (P : Finset (ExteriorPrime A))
    (hP : ∀ p : ExteriorPrime A, exponent p I ≠ 0 → p ∈ P) :
    Ideal.span ({x} : Set A.R) =
      ∏ p ∈ P, Ideal.span ({generator C p ^ exponent p I} : Set A.R) := by
  rw [hx.2]
  unfold SArithmeticData.extendIdeal
  rw [support_factor_aux I P hP]
  change Ideal.mapHom (algebraMap (𝓞 F) A.R) _ = _
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro p hp
  change Ideal.map (algebraMap (𝓞 F) A.R) (p.val.asIdeal ^ exponent p I) = _
  rw [Ideal.map_pow]
  change A.extendIdeal (primeIdeal p) ^ exponent p I = _
  rw [← (generator_generates C p).2, Ideal.span_singleton_pow]

 theorem prime_power_spans_coprime (C : A.GeneralArithmeticContext σ η hS)
    (p q : ExteriorPrime A) (hpq : p ≠ q) (k t : ℕ) :
    IsCoprime (Ideal.span ({generator C p ^ k} : Set A.R))
      (Ideal.span ({generator C q ^ t} : Set A.R)) := by
  rw [← Ideal.span_singleton_pow, ← Ideal.span_singleton_pow,
    (generator_generates C p).2, (generator_generates C q).2]
  apply IsCoprime.pow
  rw [Ideal.isCoprime_iff_sup_eq]
  unfold SArithmeticData.extendIdeal
  rw [← Ideal.map_sup]
  have hne : p.val ≠ q.val := fun h => hpq (Subtype.ext h)
  change Ideal.map (algebraMap (𝓞 F) A.R) (p.val.asIdeal ⊔ q.val.asIdeal) = ⊤
  rw [(HeightOneSpectrum.isCoprime_of_ne _ _ hne).sup_eq, Ideal.map_top]

 def quotientPiEquiv (C : A.GeneralArithmeticContext σ η hS)
    (I : A.Exterior) (x : A.R) (hx : A.Generates I x)
    (P : Finset (ExteriorPrime A))
    (hP : ∀ p : ExteriorPrime A, exponent p I ≠ 0 → p ∈ P) :
    FiniteTransform.Residue A.R.toSubring x ≃+*
      ((p : P) → Residue C p.val (exponent p.val I)) := by
  let f : P → Ideal A.R := fun p => Ideal.span {generator C p.val ^ exponent p.val I}
  have hc : Pairwise (fun p q => IsCoprime (f p) (f q)) := by
    intro p q hpq
    exact prime_power_spans_coprime C p.val q.val (fun h => hpq (Subtype.ext h)) _ _
  have he : Ideal.span ({x} : Set A.R) = ⨅ p, f p := by
    rw [principal_span_factorization C I x hx P hP, ← Finset.prod_coe_sort]
    simpa only [Finset.mem_univ, iInf_true] using
      (Ideal.prod_eq_iInf_of_pairwise_isCoprime (hc.set_pairwise (↑(Finset.univ : Finset P))))
  exact (Ideal.quotEquivOfEq he).trans (Ideal.quotientInfRingEquivPiQuotient f hc)

private theorem quotientPiEquiv_mk (C : A.GeneralArithmeticContext σ η hS)
    (I : A.Exterior) (x : A.R) (hx : A.Generates I x)
    (P : Finset (ExteriorPrime A))
    (hP : ∀ p : ExteriorPrime A, exponent p I ≠ 0 → p ∈ P) (y : A.R) :
    quotientPiEquiv C I x hx P hP (FiniteTransform.residueMap A.R.toSubring x y) =
      fun p : P => Ideal.Quotient.mk
        (Ideal.span ({generator C p.val ^ exponent p.val I} : Set A.R)) y := by
  ext p
  change Ideal.Quotient.mk _ y = Ideal.Quotient.mk _ y
  rfl

theorem quotient_crt (C : A.GeneralArithmeticContext σ η hS)
    (I : A.Exterior) (s : A.R) (hs : A.Generates I s)
    (P : Finset (ExteriorPrime A))
    (hSupport : ∀ p : ExteriorPrime A, exponent p I ≠ 0 → p ∈ P) :
    ∃ E : FiniteTransform.Residue A.R.toSubring s ≃+* PrimePowerProduct C I P,
      ∀ (r : A.R) (p : P),
        E (FiniteTransform.residueMap A.R.toSubring s r) p =
          LocalFiniteSums.residueMap C p.val (exponent p.val I) r := by
  refine ⟨quotientPiEquiv C I s hs P hSupport, ?_⟩
  intro r p
  exact congrFun (quotientPiEquiv_mk C I s hs P hSupport r) p

end DedekindZetaZeroFree.MaskedPrimePowerCRTFactorization

end

end

-- Begin source: DedekindZetaZeroFree.CharacterSums.Gauss.TracePhaseChineseRemainder
section






open scoped NumberField Classical
open NumberField IsDedekindDomain
noncomputable section
namespace DedekindZetaZeroFree.MaskedPrimePowerCRTFactorization
open LocalFiniteSums
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F]
variable {A : SArithmeticData F} {σ : F →+* ℂ}
variable {η : RayClassCharacter F A.modulus} {hS : A.ContainsTraceBadPlaces}

 theorem prime_outside (p : ExteriorPrime A) : p.val ∉ A.Sf := by
  intro hp
  have hc : A.cS ≤ p.val.asIdeal := Ideal.IsPrime.prod_le p.val.isPrime |>.mpr ⟨p.val, hp, le_rfl⟩
  apply p.val.isPrime.ne_top
  apply top_le_iff.mp
  calc
    ⊤ = p.val.asIdeal ⊔ A.cS := p.property.symm
    _ ≤ p.val.asIdeal := sup_le le_rfl hc

 def boundIdeal (p : ExteriorPrime A) (n : ℕ) : Ideal A.R where
  carrier := {a | p.val.valuation F (a : F) ≤ WithZero.exp (-(n : ℤ))}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change p.val.valuation F ((a : F) + (b : F)) ≤ _
    exact (ValuationClass.map_add_le_max _ _ _).trans (max_le ha hb)
  smul_mem' := by
    intro a b hb
    change p.val.valuation F ((a : F) * (b : F)) ≤ _
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_right (a.property p.val (prime_outside p)) zero_le).trans (by simpa using hb)

private theorem generates_valuation (p : ExteriorPrime A)
    (I : A.Exterior) (r : A.R) (hr : A.Generates I r) :
    p.val.valuation F (r : F) = WithZero.exp (-(exponent p I : ℤ)) := by
  let n := exponent p I
  have hdvd (k : ℕ) : p.val.asIdeal ^ k ∣ I.val ↔ k ≤ n := by
    rw [pow_dvd_iff_le_emultiplicity,
      UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors p.val.irreducible I.property.1]
    simp [n, exponent, idealPrimeExponent]
  have hIn : I.val ≤ p.val.asIdeal ^ n := Ideal.dvd_iff_le.mp ((hdvd n).mpr le_rfl)
  have hnot : ¬ I.val ≤ p.val.asIdeal ^ (n + 1) := by
    rw [← Ideal.dvd_iff_le, hdvd]; omega
  have hmap : A.extendIdeal I ≤ boundIdeal p n := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    change p.val.valuation F (a : F) ≤ WithZero.exp (-(n : ℤ))
    rw [p.val.valuation_of_algebraMap]
    exact (p.val.intValuation_le_pow_iff_mem a n).mpr (hIn ha)
  have hrv : p.val.valuation F (r : F) ≤ WithZero.exp (-(n : ℤ)) := by
    apply hmap
    rw [← hr.2]
    exact Ideal.subset_span (Set.mem_singleton r)
  obtain ⟨a, ha, han⟩ : ∃ a : 𝓞 F, a ∈ I.val ∧ a ∉ p.val.asIdeal ^ (n + 1) := by
    contrapose! hnot
    exact hnot
  have ham : algebraMap (𝓞 F) A.R a ∈ Ideal.span ({r} : Set A.R) := by
    rw [hr.2]
    exact Ideal.mem_map_of_mem _ ha
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp ham
  have hav : p.val.valuation F (a : F) ≤ p.val.valuation F (r : F) := by
    have hh := congrArg (fun t : A.R => (t : F)) hy
    change (a : F) = (r : F) * (y : F) at hh
    rw [hh, map_mul]
    exact (mul_le_mul_of_nonneg_left (y.property p.val (prime_outside p)) zero_le).trans (by simp)
  have hrv' : ¬ p.val.valuation F (r : F) ≤ WithZero.exp (-((n + 1 : ℕ) : ℤ)) := by
    intro h
    apply han
    apply (p.val.intValuation_le_pow_iff_mem a (n + 1)).mp
    rw [← p.val.valuation_of_algebraMap (K := F)]
    exact hav.trans h
  have hnz : p.val.valuation F (r : F) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr (by exact_mod_cast hr.1)
  rw [← WithZero.exp_log hnz, WithZero.exp_le_exp] at hrv hrv'
  have hv : WithZero.log (p.val.valuation F (r : F)) = -(n : ℤ) := by
    push_cast at hrv'
    omega
  rw [← WithZero.exp_log hnz, hv]

private theorem fieldTrace_eq_exterior_product (hS : A.ContainsTraceBadPlaces)
    (P : Finset (ExteriorPrime A)) (x : F)
    (hx : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ A.Sf →
      (∀ p ∈ P, p.val ≠ v) →
      algebraMap F (v.adicCompletion F) x ∈ v.adicCompletionIntegers F) :
    A.fieldTraceCharacter x =
      ∏ p ∈ P, negativeTrace p (algebraMap F (LocalField p) x) := by
  let f := fun v : HeightOneSpectrum (𝓞 F) =>
    ResidueTrace.localTraceCharacter v (algebraMap F (v.adicCompletion F) x)
  let Q := P.image (fun p => p.val)
  have hdisj : Disjoint Q A.Sf := by
    apply Finset.disjoint_left.mpr
    intro v hv hvS
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
    have hc : A.cS ≤ p.val.asIdeal := Ideal.IsPrime.prod_le p.val.isPrime |>.mpr ⟨p.val, hvS, le_rfl⟩
    apply p.val.isPrime.ne_top
    exact ((sup_eq_left.mpr hc).symm.trans p.property)
  have hprod : (∏ᶠ v, f v) = (∏ v ∈ Q, f v) * ∏ v ∈ A.Sf, f v := by
    rw [finprod_eq_prod_of_mulSupport_subset f (s := Q ∪ A.Sf), Finset.prod_union hdisj]
    intro v hv
    by_contra hn
    have hvs : v ∉ A.Sf := fun h => hn (Finset.mem_union_right Q h)
    have hvq : ∀ p ∈ P, p.val ≠ v := by
      intro p hp he
      exact hn (Finset.mem_union_left A.Sf (Finset.mem_image.mpr ⟨p, hp, he⟩))
    have h := (hS v hvs _).2 (hx v hvs hvq)
    exact hv (by simpa [f] using h (1 : v.adicCompletionIntegers F))
  have hglobal := ResidueTrace.diagonal_product_formula x
  rw [hprod] at hglobal
  have hfield : A.fieldTraceCharacter x = (∏ v ∈ Q, f v)⁻¹ := by
    change (∏ w : InfinitePlace F, archTraceCharacter w (algebraMap F w.Completion x)) *
      (∏ v : A.Sf, f v.val) = _
    rw [Finset.prod_coe_sort]
    apply (eq_inv_iff_mul_eq_one).mpr
    convert hglobal using 1 <;> ac_rfl
  rw [hfield, ← Finset.prod_inv_distrib]
  change (∏ v ∈ Q, (f v)⁻¹) = _
  rw [Finset.prod_image (fun p hp q hq he => Subtype.ext he)]
  apply Finset.prod_congr rfl
  intro p hp
  simp [f, negativeTrace, AddChar.map_neg_eq_inv]

private theorem phase_integral_outside_support (C : A.GeneralArithmeticContext σ η hS)
    (Is Ia : A.Exterior) (s a : A.R)
    (hs : A.Generates Is s) (ha : A.Generates Ia a)
    (P : Finset (ExteriorPrime A))
    (hSupportS : ∀ p : ExteriorPrime A, exponent p Is ≠ 0 → p ∈ P)
    (hSupportA : ∀ p : ExteriorPrime A, exponent p Ia ≠ 0 → p ∈ P)
    (n : A.R) (v : HeightOneSpectrum (𝓞 F)) (hv : v ∉ A.Sf)
    (hvP : ∀ p ∈ P, p.val ≠ v) :
    algebraMap F (v.adicCompletion F) ((n : F) / ((s : F) * (a : F))) ∈
      v.adicCompletionIntegers F := by
  have hc : v.asIdeal ⊔ A.cS = ⊤ := by
    apply Ideal.sup_prod_eq_top
    intro w hw
    exact (HeightOneSpectrum.isCoprime_of_ne v w (fun h => hv (h.symm ▸ hw))).sup_eq
  let p : ExteriorPrime A := ⟨v, hc⟩
  have hp : p ∉ P := fun h => hvP p h rfl
  have hs0 : exponent p Is = 0 := by
    by_contra hn
    exact hp (hSupportS p hn)
  have ha0 : exponent p Ia = 0 := by
    by_contra hn
    exact hp (hSupportA p hn)
  have hvs := generates_valuation p Is s hs
  have hva := generates_valuation p Ia a ha
  simp only [hs0, ha0, Nat.cast_zero, neg_zero, WithZero.exp_zero] at hvs hva
  rw [HeightOneSpectrum.mem_adicCompletionIntegers,
    HeightOneSpectrum.algebraMap_adicCompletion]
  simp only [Function.comp_apply, Algebra.algebraMap_self]
  rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
  change p.val.valuation F ((n : F) / ((s : F) * (a : F))) ≤ 1
  rw [map_div₀, map_mul, hvs, hva, one_mul, div_one]
  exact n.property v hv

private lemma uniformizer_ne_zero (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) : uniformizer C p ≠ 0 := by
  rw [uniformizer]
  exact (map_ne_zero (algebraMap F (LocalField p))).mpr
    (by exact_mod_cast (generator_generates C p).1)

private lemma congruent_of_residueMap_eq_generator (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (n : ℕ) (x y : A.R)
    (h : residueMap C p n x = residueMap C p n y) :
    CompatiblePrimeRawLocal.Congruent C p n (algebraMap F (LocalField p) (x : F))
      (algebraMap F (LocalField p) (y : F)) := by
  have hmem : x - y ∈ Ideal.span ({generator C p ^ n} : Set A.R) :=
    Ideal.Quotient.eq.mp h
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hmem
  refine ⟨⟨algebraMap F (LocalField p) (r : F),
    CompatiblePrimeRawLocal.sInteger_local_integral p r⟩, ?_⟩
  simp only [Subtype.coe_mk]
  rw [← map_sub, ← Subalgebra.coe_sub, hr, Subalgebra.coe_mul, Subalgebra.coe_pow,
    map_mul, map_pow, uniformizer]

private lemma negTrace_congr (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) {x y : LocalField p}
    (h : x - y ∈ p.val.adicCompletionIntegers F) :
    negativeTrace p x = negativeTrace p y := by
  have hxy : x = y + (x - y) := by ring
  rw [hxy, AddChar.map_add_eq_mul,
    CompatiblePrimeRawLocal.negativeTrace_integer C p ⟨x - y, h⟩, mul_one]

private lemma unit_val_inv_mem (p : ExteriorPrime A) (u : (LocalIntegers p)ˣ) :
    ((u.val : LocalField p))⁻¹ ∈ p.val.adicCompletionIntegers F := by
  have hmul : (u.val : LocalField p) * ((u⁻¹).val : LocalField p) = 1 := by
    exact congrArg (fun z : LocalIntegers p => (z : LocalField p)) (Units.mul_inv u)
  rw [inv_eq_of_mul_eq_one_right hmul]
  exact ((u⁻¹).val).2

theorem phase_crt (C : A.GeneralArithmeticContext σ η hS)
    (Is Ia Ih : A.Exterior) (s a h : A.R)
    (hs : A.Generates Is s) (ha : A.Generates Ia a)
    (P : Finset (ExteriorPrime A))
    (hSupportS : ∀ p : ExteriorPrime A, exponent p Is ≠ 0 → p ∈ P)
    (hSupportA : ∀ p : ExteriorPrime A, exponent p Ia ≠ 0 → p ∈ P)
    (Es : FiniteTransform.Residue A.R.toSubring s ≃+* PrimePowerProduct C Is P)
    (Ea : FiniteTransform.Residue A.R.toSubring a ≃+* PrimePowerProduct C Ia P)
    (hEs : ∀ (r : A.R) (p : P),
      Es (FiniteTransform.residueMap A.R.toSubring s r) p =
        LocalFiniteSums.residueMap C p.val (exponent p.val Is) r)
    (hEa : ∀ (r : A.R) (p : P),
      Ea (FiniteTransform.residueMap A.R.toSubring a r) p =
        LocalFiniteSums.residueMap C p.val (exponent p.val Ia) r)
    (sU aU hU : (p : P) → (LocalIntegers p.val)ˣ)
    (hsU : ∀ p : P, ((sU p).val : LocalField p.val) =
      algebraMap F (LocalField p.val) (s : F) / uniformizer C p.val ^ exponent p.val Is)
    (haU : ∀ p : P, ((aU p).val : LocalField p.val) =
      algebraMap F (LocalField p.val) (a : F) / uniformizer C p.val ^ exponent p.val Ia)
    (hhU : ∀ p : P, ((hU p).val : LocalField p.val) =
      algebraMap F (LocalField p.val) (h : F) / uniformizer C p.val ^ exponent p.val Ih)
    (d : FiniteTransform.Residue A.R.toSubring s)
    (v : FiniteTransform.Residue A.R.toSubring a)
    (hc : FiniteTransform.residueMap A.R.toSubring s h =
      FiniteTransform.residueMap A.R.toSubring s a * d) :
    (Circle.coeHom.compAddChar A.fieldTraceCharacter)
      (((h : F) - (a : F) * ((FiniteTransform.canonicalLifts A.R.toSubring s).val d : F)) *
        ((FiniteTransform.canonicalLifts A.R.toSubring a).val v : F) /
        ((s : F) * (a : F))) =
      ∏ p : P, CompatiblePrimeRawLocal.rawPhase C p.val
        (exponent p.val Ia) (exponent p.val Is) (exponent p.val Ih)
        (sU p) (aU p) (hU p)
        (CompatiblePrimeRawLocal.canonicalLocalRepresentative C p.val (exponent p.val Is) (Es d p))
        (CompatiblePrimeRawLocal.canonicalLocalRepresentative C p.val (exponent p.val Ia) (Ea v p)) := by
  classical
  set d' : A.R := (FiniteTransform.canonicalLifts A.R.toSubring s).val d with hd'def
  set v' : A.R := (FiniteTransform.canonicalLifts A.R.toSubring a).val v with hv'def
  let X : F := (((h : F) - (a : F) * (d' : F)) * (v' : F)) / ((s : F) * (a : F))
  change (Circle.coeHom.compAddChar A.fieldTraceCharacter) X = _
  have hx : ∀ w : HeightOneSpectrum (𝓞 F), w ∉ A.Sf → (∀ p ∈ P, p.val ≠ w) →
      algebraMap F (w.adicCompletion F) X ∈ w.adicCompletionIntegers F := by
    intro w hw hwP
    have h := phase_integral_outside_support C Is Ia s a hs ha P hSupportS hSupportA
      ((h - a * d') * v') w hw hwP
    dsimp only [X]
    exact h
  have hfield := fieldTrace_eq_exterior_product hS P X hx
  change (Circle.coeHom (A.fieldTraceCharacter X)) = _
  rw [hfield, map_prod, ← Finset.prod_coe_sort]
  apply Finset.prod_congr rfl
  intro p _
  set π := uniformizer C p.val with hπdef
  set H : LocalField p.val := algebraMap F (LocalField p.val) (h : F) with hHdef
  set A' : LocalField p.val := algebraMap F (LocalField p.val) (a : F) with hA'def
  set S : LocalField p.val := algebraMap F (LocalField p.val) (s : F) with hSdef
  set Dp : LocalField p.val := CompatiblePrimeRawLocal.canonicalLocalRepresentative C p.val
      (exponent p.val Is) (Es d p) with hDpdef
  set Vp : LocalField p.val := CompatiblePrimeRawLocal.canonicalLocalRepresentative C p.val
      (exponent p.val Ia) (Ea v p) with hVpdef
  set D'' : LocalField p.val := algebraMap F (LocalField p.val) (d' : F) with hD''def
  set V'' : LocalField p.val := algebraMap F (LocalField p.val) (v' : F) with hV''def
  have hπ : π ≠ 0 := by rw [hπdef]; exact uniformizer_ne_zero C p.val
  have hsU' : ((sU p).val : LocalField p.val) = S / π ^ exponent p.val Is := by
    rw [hsU p]
  have haU' : ((aU p).val : LocalField p.val) = A' / π ^ exponent p.val Ia := by
    rw [haU p]
  have hhU' : ((hU p).val : LocalField p.val) = H / π ^ exponent p.val Ih := by
    rw [hhU p]
  have hraw : CompatiblePrimeRawLocal.rawPhase C p.val (exponent p.val Ia) (exponent p.val Is)
      (exponent p.val Ih) (sU p) (aU p) (hU p) Dp Vp
      = (negativeTrace p.val ((H - A' * Dp) * Vp / (S * A')) : ℂ) := by
    have harg : (((hU p).val : LocalField p.val) * π ^ exponent p.val Ih -
          ((aU p).val : LocalField p.val) * π ^ exponent p.val Ia * Dp) * Vp /
          (((sU p).val : LocalField p.val) * ((aU p).val : LocalField p.val) *
            π ^ (exponent p.val Is + exponent p.val Ia))
        = (H - A' * Dp) * Vp / (S * A') := by
      rw [hsU', haU', hhU']
      rw [div_mul_cancel₀ _ (pow_ne_zero _ hπ)]
      rw [div_mul_cancel₀ _ (pow_ne_zero _ hπ)]
      have hden : (S / π ^ exponent p.val Is) * (A' / π ^ exponent p.val Ia) *
            π ^ (exponent p.val Is + exponent p.val Ia) = S * A' := by
        rw [div_mul_div_comm, ← pow_add, div_mul_cancel₀ _ (pow_ne_zero _ hπ)]
      rw [hden]
    simp only [CompatiblePrimeRawLocal.rawPhase]
    exact congrArg (fun z : LocalField p.val => (negativeTrace p.val z : ℂ)) harg
  rw [hraw]
  have hX : algebraMap F (LocalField p.val) X = (H - A' * D'') * V'' / (S * A') := by
    dsimp only [X]
    simp only [map_div₀, map_mul, map_sub]
    rfl
  rw [hX]
  have hEsd : Es d p = LocalFiniteSums.residueMap C p.val (exponent p.val Is) d' :=
    (congrArg (fun z => Es z p)
      ((FiniteTransform.canonicalLifts A.R.toSubring s).property d)).symm.trans (hEs d' p)
  have hEav : Ea v p = LocalFiniteSums.residueMap C p.val (exponent p.val Ia) v' :=
    (congrArg (fun z => Ea z p)
      ((FiniteTransform.canonicalLifts A.R.toSubring a).property v)).symm.trans (hEa v' p)
  obtain ⟨e, he⟩ : ∃ e : LocalIntegers p.val,
      Dp - D'' = π ^ exponent p.val Is * (e : LocalField p.val) :=
    congruent_of_residueMap_eq_generator C p.val (exponent p.val Is)
      ((lifts C p.val (exponent p.val Is)).val (Es d p)) d'
      (((lifts C p.val (exponent p.val Is)).property (Es d p)).trans hEsd)
  obtain ⟨w, hw⟩ : ∃ w : LocalIntegers p.val,
      Vp - V'' = π ^ exponent p.val Ia * (w : LocalField p.val) :=
    congruent_of_residueMap_eq_generator C p.val (exponent p.val Ia)
      ((lifts C p.val (exponent p.val Ia)).val (Ea v p)) v'
      (((lifts C p.val (exponent p.val Ia)).property (Ea v p)).trans hEav)
  obtain ⟨c, hc'⟩ : ∃ c : A.R, h - a * d' = s * c := by
    have hres : FiniteTransform.residueMap A.R.toSubring s (h - a * d') = 0 := by
      rw [map_sub, map_mul,
        (FiniteTransform.canonicalLifts A.R.toSubring s).property d, hc, sub_self]
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hres)
  have hHAD : H - A' * D'' = S * (algebraMap F (LocalField p.val) (c : F)) := by
    have h1 := congrArg (fun z : A.R => algebraMap F (LocalField p.val) (z : F)) hc'
    simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, map_sub, map_mul] at h1
    exact h1
  have hA'mul : ((aU p).val : LocalField p.val) * π ^ exponent p.val Ia = A' := by
    rw [haU', div_mul_cancel₀ _ (pow_ne_zero _ hπ)]
  have hSmul : ((sU p).val : LocalField p.val) * π ^ exponent p.val Is = S := by
    rw [hsU', div_mul_cancel₀ _ (pow_ne_zero _ hπ)]
  have hZ : (H - A' * D'') * V'' / (S * A') - (H - A' * Dp) * Vp / (S * A')
      = -(algebraMap F (LocalField p.val) (c : F) * (w : LocalField p.val)) *
          ((aU p).val : LocalField p.val)⁻¹ +
        ((e : LocalField p.val) * Vp) * ((sU p).val : LocalField p.val)⁻¹ := by
    rw [← sub_div]
    have hnum : (H - A' * D'') * V'' - (H - A' * Dp) * Vp
        = -S * (algebraMap F (LocalField p.val) (c : F)) * π ^ exponent p.val Ia *
            (w : LocalField p.val) +
          A' * π ^ exponent p.val Is * (e : LocalField p.val) * Vp := by
      have h2 : H - A' * Dp =
          S * (algebraMap F (LocalField p.val) (c : F)) -
            A' * (π ^ exponent p.val Is * (e : LocalField p.val)) := by
        have h4 : H - A' * Dp = (H - A' * D'') - A' * (Dp - D'') := by ring
        rw [h4, hHAD, he]
      have h3 : V'' = Vp - π ^ exponent p.val Ia * (w : LocalField p.val) := by
        rw [← hw]; ring
      rw [hHAD, h2, h3]
      ring
    rw [hnum, ← hA'mul, ← hSmul]
    have haU0 : ((aU p).val : LocalField p.val) ≠ 0 := by
      intro h0; exact (aU p).ne_zero (Subtype.coe_injective h0)
    have hsU0 : ((sU p).val : LocalField p.val) ≠ 0 := by
      intro h0; exact (sU p).ne_zero (Subtype.coe_injective h0)
    field_simp [hπ, haU0, hsU0]
  have hdiff : (H - A' * D'') * V'' / (S * A') - (H - A' * Dp) * Vp / (S * A') ∈
      LocalIntegers p.val := by
    rw [hZ]
    have hCmem : algebraMap F (LocalField p.val) (c : F) ∈ LocalIntegers p.val :=
      CompatiblePrimeRawLocal.sInteger_local_integral p.val c
    have hwmem : (w : LocalField p.val) ∈ LocalIntegers p.val := w.2
    have hemem : (e : LocalField p.val) ∈ LocalIntegers p.val := e.2
    have hVpmem : Vp ∈ LocalIntegers p.val := by
      rw [hVpdef]
      exact CompatiblePrimeRawLocal.sInteger_local_integral p.val
        ((lifts C p.val (exponent p.val Ia)).val (Ea v p))
    exact add_mem (mul_mem (neg_mem (mul_mem hCmem hwmem)) (unit_val_inv_mem p.val (aU p)))
      (mul_mem (mul_mem hemem hVpmem) (unit_val_inv_mem p.val (sU p)))
  rw [negTrace_congr C p.val hdiff]
  rfl

end DedekindZetaZeroFree.MaskedPrimePowerCRTFactorization

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.LocalFields.Residues.ArtinModelEquivalence
section







open scoped NumberField Classical ValuativeRel
open NumberField IsDedekindDomain
noncomputable section
namespace DedekindZetaZeroFree.LocalFiniteSumCompatibility
open LocalFiniteSums
variable {F : Type} [Field F] [NumberField F] {A : SArithmeticData F}
local instance cftResidueValuativeRel (p : ExteriorPrime A) : ValuativeRel (LocalField p) := ClassFieldTheory.finitePlaceCompletionValuativeRel F p.val

def integerRingEquiv (p : ExteriorPrime A) : LocalIntegers p ≃+* (ValuativeRel.valuation (LocalField p)).integer := by
  letI : (Valued.v : Valuation (LocalField p) (WithZero (Multiplicative ℤ))).Compatible := Valuation.Compatible.ofValuation _
  have he := (Valuation.isEquiv_iff_valuationSubring _ _).mp (ValuativeRel.isEquiv (Valued.v : Valuation (LocalField p) (WithZero (Multiplicative ℤ))) (ValuativeRel.valuation (LocalField p)))
  exact RingEquiv.restrict (RingEquiv.refl _) _ _ (fun x => by change x ∈ (Valued.v : Valuation (LocalField p) (WithZero (Multiplicative ℤ))).valuationSubring ↔ x ∈ (ValuativeRel.valuation (LocalField p)).valuationSubring; rw [he])

local instance cftResidueLocalField (p : ExteriorPrime A) : IsNonarchimedeanLocalField (LocalField p) := ClassFieldTheory.finitePlaceCompletionIsNonarchimedeanLocalField F p.val

def cftResidueEquiv (p : ExteriorPrime A) : (A.R ⧸ A.extendIdeal (primeIdeal p)) ≃+* IsLocalRing.ResidueField (ValuativeRel.valuation (LocalField p)).integer :=
  (A.exteriorLocalResidueEquiv (primeIdeal p) p.val rfl).trans (IsLocalRing.ResidueField.mapEquiv (integerRingEquiv p))

theorem cftResidueEquiv_mk (p : ExteriorPrime A) (x : A.R) :
    cftResidueEquiv p (Ideal.Quotient.mk _ x) = IsLocalRing.residue _ (integerRingEquiv p (integerMap p x)) := by
  unfold cftResidueEquiv
  rw [RingEquiv.trans_apply, A.exteriorLocalResidueEquiv_apply (primeIdeal p) p.val rfl x,
    IsLocalRing.ResidueField.mapEquiv_apply, IsLocalRing.ResidueField.map_residue]
  rfl

theorem rootReduction (p : ExteriorPrime A)
    (hn : ValuativeRel.valuation (LocalField p) (6 : LocalField p) = 1)
    (hmu : (primitiveRoots 6 (LocalField p)).Nonempty) (z : KummerTheory.nthRootsSubgroup (LocalField p) 6)
    (w : (ValuativeRel.valuation (LocalField p)).integer)
    (hw : (w : LocalField p) = (z.val : LocalField p)) :
    (((LocalClassFieldTheory.Kummer.localNthRootsReductionEquiv (LocalField p) 6
      hn hmu z).val) : _) =
      IsLocalRing.residue _ w := by
  change IsLocalRing.residue _ (LocalClassFieldTheory.Kummer.nthRootIntegerUnit (LocalField p) 6 z).val = _
  congr 1
  apply Subtype.ext
  have h := congrArg Units.val (LocalClassFieldTheory.Kummer.integerUnitsToFieldUnits_nthRootIntegerUnit (LocalField p) 6 z)
  exact h.trans hw.symm

end DedekindZetaZeroFree.LocalFiniteSumCompatibility

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.ResidueSymbols.Sextic.LocalCharacterCompatibility
section






open scoped NumberField Classical ValuativeRel
open NumberField IsDedekindDomain
noncomputable section
namespace DedekindZetaZeroFree.LocalFiniteSumCompatibility
open LocalFiniteSums
variable {F : Type} [Field F] [NumberField F]
variable {A : SArithmeticData F} {σ : F →+* ℂ}
variable {η : RayClassCharacter F A.modulus} {hS : A.ContainsTraceBadPlaces}
local instance (p : ExteriorPrime A) : ValuativeRel (LocalField p) :=
  ClassFieldTheory.finitePlaceCompletionValuativeRel F p.val

theorem exterior_tame (p : ExteriorPrime A) :
    ValuativeRel.valuation (LocalField p) (6 : LocalField p) = 1 := by
  exact (KPHilbert.tame_place_iff F p.val).mpr
    (fun h => exterior_notMem p (A.above_six p.val h))

theorem chi_exact_order (p : ExteriorPrime A) : orderOf (chi (σ := σ) p) = 6 :=
  intrinsic_chi_order p

local instance (p : ExteriorPrime A) : IsNonarchimedeanLocalField (LocalField p) :=
  ClassFieldTheory.finitePlaceCompletionIsNonarchimedeanLocalField F p.val

theorem sexticPower_eq_chi_pow (p : ExteriorPrime A) (a : ℤ) :
    A.sexticResiduePowerChar σ (primeIdeal p) a =
      chi (σ := σ) p ^ SArithmeticData.sexticExponent a := by
  simp [chi, SArithmeticData.sexticResiduePowerChar, SArithmeticData.sexticExponent]

theorem maskedPower_eq_reduction (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (n : ℕ) (hn : n ≠ 0) (a : ℤ) (x : Residue C p n) :
    maskedPower C p n a x =
      (chi (σ := σ) p ^ SArithmeticData.sexticExponent a) (reduction C p n hn x) := by
  unfold maskedPower
  rw [dif_neg hn, ← sexticPower_eq_chi_pow]
  by_cases hx : IsUnit x
  · exact if_pos hx
  · rw [if_neg hx]
    exact (A.sexticResiduePowerChar_nonunit σ (primeIdeal p) a _
      (fun h => hx ((reduction_isUnit C p n hn x).mp h))).symm

theorem maskedPower_nonunit (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (n : ℕ) (hn : n ≠ 0) (a : ℤ) (x : Residue C p n)
    (hx : ¬ IsUnit x) : maskedPower C p n a x = 0 := by
  simp [maskedPower, hn, hx]

theorem maskedPower_zero_depth (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (a : ℤ) (x : Residue C p 0) :
    maskedPower C p 0 a x = 1 := by
  simp [maskedPower]

end DedekindZetaZeroFree.LocalFiniteSumCompatibility

end

end

-- Begin source: DedekindZetaZeroFree.CharacterSums.Gauss.LocalUnitRescaling
section







open scoped NumberField Classical
open NumberField IsDedekindDomain

noncomputable section
namespace DedekindZetaZeroFree.CompatiblePrimeRawLocal
open LocalFiniteSums LocalFiniteSumCompatibility
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F]
variable {A : SArithmeticData F} {σ : F →+* ℂ}
variable {η : RayClassCharacter F A.modulus} {hS : A.ContainsTraceBadPlaces}

theorem localReduction_exists_unique (p : ExteriorPrime A) :
    ∃! ρ : LocalIntegers p →+* (A.R ⧸ A.extendIdeal (primeIdeal p)),
      ∀ x : A.R,
        ρ ⟨algebraMap F (LocalField p) (x : F), sInteger_local_integral p x⟩ =
          Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) x := by
 let e := A.exteriorLocalResidueEquiv (primeIdeal p) p.val rfl
 let i := A.exteriorIntegerMap (primeIdeal p) p.val rfl
 let res := IsLocalRing.residue (LocalIntegers p)
 let ρ := e.symm.toRingHom.comp res
 have hi (x : A.R) : i x = ⟨algebraMap F (LocalField p) (x : F), sInteger_local_integral p x⟩ := by rfl
 have hρ (x : A.R) : ρ (i x) = Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) x := by
   apply e.injective
   change e (e.symm (res (i x))) = _
   rw [e.apply_symm_apply]
   exact (A.exteriorLocalResidueEquiv_apply (primeIdeal p) p.val rfl x).symm
 refine ⟨ρ, fun x => by rw [← hi]; exact hρ x, ?_⟩
 intro τ hτ
 have hfield : IsField (A.R ⧸ A.extendIdeal (primeIdeal p)) := e.toMulEquiv.isField (Field.toIsField _)
 letI := hfield.toField
 letI : (RingHom.ker τ).IsPrime := RingHom.ker_isPrime τ
 have hk : RingHom.ker τ ≠ ⊥ := by
   obtain ⟨z, hz, hz0⟩ := (Submodule.ne_bot_iff _).mp p.val.ne_bot
   let x : A.R := algebraMap (𝓞 F) A.R z
   have hx : τ (i x) = 0 := by
     rw [hi, hτ, Ideal.Quotient.eq_zero_iff_mem]
     exact Ideal.mem_map_of_mem _ hz
   intro he
   have hzero : i x = 0 := by
     rw [← Ideal.mem_bot, ← he]
     exact hx
   have hi0 := congrArg (fun y : LocalIntegers p => (y : LocalField p)) hzero
   have hzF : (z : F) = 0 := by
     apply (algebraMap F (LocalField p)).injective
     simpa [i, x, SArithmeticData.exteriorIntegerMap] using hi0
   exact hz0 (RingOfIntegers.ext hzF)
 have hmax : RingHom.ker τ = IsLocalRing.maximalIdeal (LocalIntegers p) := by
   letI : (RingHom.ker τ).IsMaximal := Ring.DimensionLEOne.maximalOfPrime hk inferInstance
   exact IsLocalRing.eq_maximalIdeal inferInstance
 apply RingHom.ext
 intro x
 obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (e.symm (res x))
 have hr : res (i z) = res x := by
   have he := A.exteriorLocalResidueEquiv_apply (primeIdeal p) p.val rfl z
   change e (Ideal.Quotient.mk _ z) = res (i z) at he
   rw [hz, e.apply_symm_apply] at he
   exact he.symm
 have hd : x - i z ∈ RingHom.ker τ := by
   rw [hmax, ← IsLocalRing.residue_eq_zero_iff, map_sub, hr, sub_self]
 have ht : τ x = τ (i z) := by
   have hh : τ (x - i z) = 0 := hd
   simpa only [map_sub, sub_eq_zero] using hh
 rw [ht, hi, hτ]
 change Ideal.Quotient.mk _ z = e.symm (res x)
 exact hz

def localReduction (p : ExteriorPrime A) :
    LocalIntegers p →+* (A.R ⧸ A.extendIdeal (primeIdeal p)) :=
  Classical.choose (localReduction_exists_unique p)

theorem localReduction_sInteger (p : ExteriorPrime A) (x : A.R) :
    localReduction p
      ⟨algebraMap F (LocalField p) (x : F), sInteger_local_integral p x⟩ =
        Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) x := by
  exact (Classical.choose_spec (localReduction_exists_unique p)).1 x

def chiOnUnits (p : ExteriorPrime A) (u : (LocalIntegers p)ˣ) : ℂ :=
  chi (σ := σ) p (localReduction p u.val)

theorem chiOnUnits_ne_zero (p : ExteriorPrime A) (u : (LocalIntegers p)ˣ) :
    chiOnUnits (σ := σ) p u ≠ 0 := by
  exact MulChar.apply_ne_zero_iff.mpr (u.isUnit.map (localReduction p))

theorem chiOnUnits_pow_six (p : ExteriorPrime A) (u : (LocalIntegers p)ˣ) :
    chiOnUnits (σ := σ) p u ^ (6 : ℕ) = 1 := by
  let v := Units.map (localReduction p).toMonoidHom u
  change (A.sexticResiduePowerChar σ (primeIdeal p) 1) (v : _) ^ 6 = 1
  have he : SArithmeticData.sexticExponent 1 = 1 := by decide
  rw [SArithmeticData.sexticResiduePowerChar, he, pow_one, MulChar.ofUnitHom_coe]
  change σ ((A.sexticResidueFamily (primeIdeal p) v : Fˣ) : F) ^ 6 = 1
  rw [← map_pow]
  have h := congrArg (fun x : Fˣ => (x : F))
    (A.sexticResidueFamily_normalized.1 (primeIdeal p) v)
  simpa using congrArg σ h

 def quo (C : A.GeneralArithmeticContext σ η hS) (p : ExteriorPrime A) (n : ℕ) : LocalIntegers p →+* Residue C p n :=
  (residueEquiv C p n).symm.toRingHom.comp (Ideal.Quotient.mk _)
private lemma quo_integer (C : A.GeneralArithmeticContext σ η hS) (p : ExteriorPrime A) (n : ℕ) (x : A.R) :
 quo C p n (integerMap p x) = residueMap C p n x := by
  apply (residueEquiv C p n).injective
  change (residueEquiv C p n) ((residueEquiv C p n).symm (Ideal.Quotient.mk _ (integerMap p x))) = _
  rw [RingEquiv.apply_symm_apply]
  exact (residueEquiv_mk C p n x).symm
private lemma quo_eq_iff (C : A.GeneralArithmeticContext σ η hS) (p : ExteriorPrime A) (n : ℕ) (x y : LocalIntegers p) :
 quo C p n x = quo C p n y ↔ Congruent C p n (x : LocalField p) (y : LocalField p) := by
  change (residueEquiv C p n).symm (Ideal.Quotient.mk _ x) = (residueEquiv C p n).symm (Ideal.Quotient.mk _ y) ↔ _
  rw [(residueEquiv C p n).symm.injective.eq_iff, Ideal.Quotient.eq]
  rw [Ideal.mem_span_singleton']
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r, ?_⟩
    have hh := congrArg (fun z : LocalIntegers p => (z : LocalField p)) hr
    simpa [localUniformizer, integerMap, uniformizer, mul_comm] using hh.symm
  · rintro ⟨r, hr⟩
    refine ⟨r, ?_⟩
    apply Subtype.ext
    simpa [localUniformizer, integerMap, uniformizer, mul_comm] using hr.symm
 lemma quo_lift (C : A.GeneralArithmeticContext σ η hS) (p : ExteriorPrime A) (n : ℕ) (x : Residue C p n) :
 quo C p n (integerMap p ((lifts C p n).val x)) = x := by
  rw [quo_integer]
  exact (lifts C p n).property x
private lemma reduction_quo (C : A.GeneralArithmeticContext σ η hS) (p : ExteriorPrime A)
 (n : ℕ) (hn : n ≠ 0) (x : LocalIntegers p) :
 reduction C p n hn (quo C p n x) = localReduction p x := by
 have hh : (reduction C p n hn).comp (quo C p n) = localReduction p := by
   apply (Classical.choose_spec (localReduction_exists_unique p)).2
   intro z
   rw [← show (integerMap p z) = ⟨algebraMap F (LocalField p) (z : F), sInteger_local_integral p z⟩ from Subtype.ext rfl]
   simp only [RingHom.comp_apply, quo_integer]
   exact Ideal.Quotient.factor_mk _ z
 exact congrArg (fun f : LocalIntegers p →+* (A.R ⧸ A.extendIdeal (primeIdeal p)) => f x) hh
lemma quo_congruent (C : A.GeneralArithmeticContext σ η hS) (p : ExteriorPrime A) (n : ℕ)
 (x : LocalIntegers p) (y : Residue C p n) :
 Congruent C p n (x : LocalField p) (canonicalLocalRepresentative C p n y) ↔ quo C p n x = y := by
 change Congruent C p n (x : LocalField p) ((integerMap p ((lifts C p n).val y) : LocalIntegers p) : LocalField p) ↔ _
 rw [← quo_eq_iff, quo_lift]
 def resUnit (C : A.GeneralArithmeticContext σ η hS) (p : ExteriorPrime A) (n : ℕ)
 (u : (LocalIntegers p)ˣ) : (Residue C p n)ˣ := Units.map (quo C p n).toMonoidHom u
private lemma chi_power_nat (p : ExteriorPrime A) (n : ℕ) (u : (LocalIntegers p)ˣ) :
 A.sexticResiduePowerChar σ (primeIdeal p) (n : ℤ) (localReduction p u.val) = chiOnUnits (σ := σ) p u ^ n := by
 rw [sexticPower_eq_chi_pow]
 rw [← show ((Units.map (localReduction p).toMonoidHom u : (A.R ⧸ A.extendIdeal (primeIdeal p))ˣ) : _) = localReduction p u.val from rfl]
 rw [MulChar.pow_apply_coe]
 change chiOnUnits (σ := σ) p u ^ SArithmeticData.sexticExponent (n : ℤ) = _
 have h : SArithmeticData.sexticExponent (n : ℤ) = n % 6 := by
   simp [SArithmeticData.sexticExponent, Int.toNat_emod (Int.natCast_nonneg n) (by decide : (0 : ℤ) ≤ 6)]
 rw [h]
 exact pow_eq_pow_mod _ (chiOnUnits_pow_six p u) |>.symm
private lemma mask_resUnit (C : A.GeneralArithmeticContext σ η hS) (p : ExteriorPrime A) (n : ℕ)
 (u : (LocalIntegers p)ˣ) (x : Residue C p n) :
 maskedPower C p n n ((resUnit C p n u : Residue C p n) * x) =
 chiOnUnits (σ := σ) p u ^ n * maskedPower C p n n x := by
 by_cases hn : n = 0
 · subst n; simp [maskedPower]
 · have hu : IsUnit (resUnit C p n u : Residue C p n) := Units.isUnit _
   have hux : IsUnit ((resUnit C p n u : Residue C p n) * x) ↔ IsUnit x := by rw [IsUnit.mul_iff]; simp [hu]
   simp only [maskedPower, dif_neg hn, hux]
   by_cases hx : IsUnit x
   · simp only [if_pos hx]
     rw [map_mul, map_mul]
     have hh : reduction C p n hn (resUnit C p n u : Residue C p n) = localReduction p u.val := reduction_quo C p n hn u.val
     rw [hh, chi_power_nat]
   · simp [hx]
 def perm (C : A.GeneralArithmeticContext σ η hS) (p : ExteriorPrime A) (n : ℕ)
 (u : (LocalIntegers p)ˣ) : Equiv.Perm (Residue C p n) := (resUnit C p n u).mulLeft
 def scaledLifts (C : A.GeneralArithmeticContext σ η hS) (p : ExteriorPrime A) (n : ℕ)
 (u : (LocalIntegers p)ˣ) : LocalLifts C p n where
 val x := (u.val : LocalField p) * canonicalLocalRepresentative C p n ((perm C p n u).symm x)
 integral x := (LocalIntegers p).mul_mem _ _ u.val.property (sInteger_local_integral p _)
 congruent x := by
   let z := u.val * integerMap p ((lifts C p n).val ((perm C p n u).symm x))
   change Congruent C p n (z : LocalField p) _
   rw [quo_congruent]
   change quo C p n (u.val * _) = _
   rw [map_mul, quo_lift]
   exact (perm C p n u).apply_symm_apply x
private lemma scaledLifts_apply (C : A.GeneralArithmeticContext σ η hS) (p : ExteriorPrime A) (n : ℕ)
 (u : (LocalIntegers p)ˣ) (x : Residue C p n) :
 (scaledLifts C p n u).val (perm C p n u x) =
 (u.val : LocalField p) * canonicalLocalRepresentative C p n x := by
 simp [scaledLifts]
private lemma congruent_mul_unit (C : A.GeneralArithmeticContext σ η hS) (p : ExteriorPrime A) (n : ℕ)
 (u : (LocalIntegers p)ˣ) (x y : LocalField p) :
 Congruent C p n ((u.val : LocalField p) * x) ((u.val : LocalField p) * y) ↔ Congruent C p n x y := by
 constructor
 · rintro ⟨r, hr⟩
   refine ⟨u.inv * r, ?_⟩
   have hu : (u.inv : LocalField p) * (u.val : LocalField p) = 1 := by
     exact_mod_cast u.inv_val
   have hh := congrArg (fun z => (u.inv : LocalField p) * z) hr
   calc
    x - y = (u.inv : LocalField p) * ((u.val : LocalField p) * x - (u.val : LocalField p) * y) := by rw [← mul_sub, ← mul_assoc, hu, one_mul]
    _ = _ := by simpa [mul_assoc, mul_left_comm, mul_comm] using hh
 · rintro ⟨r, hr⟩
   refine ⟨u.val * r, ?_⟩
   calc
    (u.val : LocalField p) * x - (u.val : LocalField p) * y = (u.val : LocalField p) * (x-y) := (mul_sub _ _ _).symm
    _ = _ := by rw [hr]; simp [mul_assoc, mul_left_comm, mul_comm]
private lemma phase_substitute (C : A.GeneralArithmeticContext σ η hS) (p : ExteriorPrime A)
 (t k J : ℕ) (s a h : (LocalIntegers p)ˣ) (d v : LocalField p) :
 rawPhase C p t k J s a h (((h / a).val : LocalField p) * d) (((s * a / h).val : LocalField p) * v) =
 rawPhase C p t k J 1 1 1 d v := by
 have ha : (a.val : LocalField p) ≠ 0 := by exact_mod_cast a.ne_zero
 have hh : (h.val : LocalField p) ≠ 0 := by exact_mod_cast h.ne_zero
 have hs : (s.val : LocalField p) ≠ 0 := by exact_mod_cast s.ne_zero
 have hi (u : (LocalIntegers p)ˣ) : (((u⁻¹).val : LocalIntegers p) : LocalField p) = (u.val : LocalField p)⁻¹ := by
   apply eq_inv_of_mul_eq_one_left
   exact_mod_cast u.inv_val
 unfold rawPhase
 congr 2
 simp only [div_eq_mul_inv, Units.val_mul]
 simp
 simp only [hi]
 field_simp
 <;> ring
private lemma numerator_substitute (C : A.GeneralArithmeticContext σ η hS) (p : ExteriorPrime A)
 (t k J : ℕ) (a h : (LocalIntegers p)ˣ) (d : LocalField p) :
 numeratorCongruence C p t k J a h (((h / a).val : LocalField p) * d) ↔
 numeratorCongruence C p t k J 1 1 d := by
 have ha : (a.val : LocalField p) * (((a⁻¹).val : LocalIntegers p) : LocalField p) = 1 := by exact_mod_cast a.val_inv
 have he : (a.val : LocalField p) * uniformizer C p ^ t * (((h/a).val : LocalField p) * d) =
  (h.val : LocalField p) * (uniformizer C p ^ t * d) := by
  simp only [div_eq_mul_inv, Units.val_mul]
  simp
  calc
   (a.val : LocalField p) * uniformizer C p ^ t * ((h.val : LocalField p) * (((a⁻¹).val : LocalIntegers p) : LocalField p) * d) =
    ((a.val : LocalField p) * (((a⁻¹).val : LocalIntegers p) : LocalField p)) * ((h.val : LocalField p) * (uniformizer C p ^ t * d)) := by ring
   _ = _ := by rw [ha, one_mul]
 unfold numeratorCongruence
 rw [he, congruent_mul_unit]
 simp
private lemma chi_mul (p : ExteriorPrime A) (u v : (LocalIntegers p)ˣ) :
 chiOnUnits (σ := σ) p (u * v) = chiOnUnits (σ := σ) p u * chiOnUnits (σ := σ) p v := by
 simp only [chiOnUnits, Units.val_mul, map_mul]
private lemma chi_inv (p : ExteriorPrime A) (u : (LocalIntegers p)ˣ) :
 chiOnUnits (σ := σ) p u⁻¹ = (chiOnUnits (σ := σ) p u)⁻¹ := by
 apply eq_inv_of_mul_eq_one_left
 rw [← chi_mul, inv_mul_cancel]
 simp [chiOnUnits]
private lemma chi_div (p : ExteriorPrime A) (u v : (LocalIntegers p)ˣ) :
 chiOnUnits (σ := σ) p (u / v) = chiOnUnits (σ := σ) p u / chiOnUnits (σ := σ) p v := by
 rw [div_eq_mul_inv, chi_mul, chi_inv, div_eq_mul_inv]
set_option backward.isDefEq.respectTransparency false in
private lemma R_substitute (C : A.GeneralArithmeticContext σ η hS) (p : ExteriorPrime A)
 (t k J : ℕ) (s a h : (LocalIntegers p)ˣ) :
 R C p t k J s a h = chiOnUnits (σ := σ) p (h/a) ^ k * chiOnUnits (σ := σ) p (s*a/h) ^ t * R C p t k J 1 1 1 := by
 unfold R
 rw [RWithLifts_independent C p t k J s a h (canonicalLocalLifts C p k) (scaledLifts C p k (h/a)) (canonicalLocalLifts C p t) (scaledLifts C p t (s*a/h))]
 unfold RWithLifts
 rw [← Equiv.sum_comp (perm C p k (h/a))]
 dsimp only [canonicalLocalLifts]
 simp only [scaledLifts_apply, numerator_substitute]
 rw [Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro d hd
 split_ifs with hc
 · rw [← Equiv.sum_comp (perm C p t (s*a/h))]
   simp only [scaledLifts_apply, phase_substitute]
   rw [show maskedPower C p k k (perm C p k (h/a) d) = chiOnUnits (σ := σ) p (h/a) ^ k * maskedPower C p k k d from mask_resUnit C p k (h/a) d]
   have hh : (∑ v : Residue C p t, maskedPower C p t t (perm C p t (s*a/h) v) * rawPhase C p t k J 1 1 1 (canonicalLocalRepresentative C p k d) (canonicalLocalRepresentative C p t v)) =
    chiOnUnits (σ := σ) p (s*a/h) ^ t * (∑ v : Residue C p t, maskedPower C p t t v * rawPhase C p t k J 1 1 1 (canonicalLocalRepresentative C p k d) (canonicalLocalRepresentative C p t v)) := by
     rw [Finset.mul_sum]
     apply Finset.sum_congr rfl
     intro v hv
     rw [show maskedPower C p t t (perm C p t (s*a/h) v) = chiOnUnits (σ := σ) p (s*a/h) ^ t * maskedPower C p t t v from mask_resUnit C p t (s*a/h) v]
     ring
   rw [hh]
   ring
 · simp
private lemma factor_expand (p : ExteriorPrime A) (t k : ℕ) (s a h : (LocalIntegers p)ˣ) :
 chiOnUnits (σ := σ) p (h/a) ^ k * chiOnUnits (σ := σ) p (s*a/h) ^ t =
 chiOnUnits (σ := σ) p h ^ ((k : ℤ)-(t : ℤ)) * chiOnUnits (σ := σ) p s ^ (t : ℤ) * chiOnUnits (σ := σ) p a ^ ((t : ℤ)-(k : ℤ)) := by
 rw [chi_div, chi_div, chi_mul]
 rw [zpow_sub₀ (chiOnUnits_ne_zero p h), zpow_sub₀ (chiOnUnits_ne_zero p a)]
 simp only [zpow_natCast, div_pow, mul_pow]
 ring

theorem R_unit_rescale (C : A.GeneralArithmeticContext σ η hS)
    (p : ExteriorPrime A) (t k J : ℕ) (s a h : (LocalIntegers p)ˣ) :
    R C p t k J s a h =
      chiOnUnits (σ := σ) p h ^ ((k : ℤ) - (t : ℤ)) *
        chiOnUnits (σ := σ) p s ^ (t : ℤ) *
        chiOnUnits (σ := σ) p a ^ ((t : ℤ) - (k : ℤ)) * Ctk C p t k J := by
  rw [R_substitute, factor_expand, R_one_eq_Ctk]

end DedekindZetaZeroFree.CompatiblePrimeRawLocal

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Units.BalancedProjectivePairs
section






noncomputable section

namespace DedekindZetaZeroFree.KPChamberUnitBalancedPairs

open NumberField NumberField.mixedEmbedding
open NumberField.mixedEmbedding.fundamentalCone
open scoped nonZeroDivisors

variable (F : Type) [Field F] [NumberField F]

theorem archimedean_balance :
    ∃ C : ℝ, 0 < C ∧ ∀ a : InfinitePlace F → ℝ,
      (∀ v, 0 < a v) → ∃ u : (RingOfIntegers F)ˣ,
        ∀ v, v (u : RingOfIntegers F) * a v ≤
          C * (∏ w, a w ^ w.mult) ^ (1 / (Module.finrank ℚ F : ℝ)) := by
  classical
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (isBounded_normLeOne F)
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro a ha
  let x := mixedSpaceOfRealSpace a
  have hxv (v : InfinitePlace F) : normAtPlace v x = a v :=
    normAtPlace_mixedSpaceOfRealSpace (ha v).le
  have hx : 0 < mixedEmbedding.norm x := by
    rw [mixedEmbedding.norm_apply]
    exact Finset.prod_pos fun v _ => pow_pos (by rw [hxv]; exact ha v) _
  let t : ℝ := (mixedEmbedding.norm x) ^ (1 / (Module.finrank ℚ F : ℝ))
  have ht : 0 < t := Real.rpow_pos_of_pos hx _
  have htp : t ^ Module.finrank ℚ F = mixedEmbedding.norm x := by
    dsimp [t]
    rw [one_div]
    exact Real.rpow_inv_natCast_pow hx.le (show Module.finrank ℚ F ≠ 0 from (Module.finrank_pos (R := ℚ) (M := F)).ne')
  have hy : mixedEmbedding.norm (t⁻¹ • x) = 1 := by
    rw [mixedEmbedding.norm_smul, abs_of_pos (inv_pos.mpr ht), inv_pow, htp,
      inv_mul_cancel₀ hx.ne']
  obtain ⟨u, hu⟩ := exists_unit_smul_mem (hy ▸ one_ne_zero)
  refine ⟨u, ?_⟩
  have humem : u • (t⁻¹ • x) ∈ normLeOne F :=
    mem_normLeOne.mpr ⟨hu, by rw [norm_unit_smul, hy]⟩
  intro v
  have hvle : normAtPlace v (u • (t⁻¹ • x)) ≤ max C 1 := by
    apply le_trans _ ((hC _ humem).trans (le_max_left _ _))
    rw [norm_eq_sup'_normAtPlace]
    exact Finset.le_sup' (fun w => normAtPlace w (u • (t⁻¹ • x))) (Finset.mem_univ v)
  rw [unitSMul_smul, map_mul, normAtPlace_apply, normAtPlace_smul,
    abs_of_pos (inv_pos.mpr ht), hxv] at hvle
  have hv := (mul_le_mul_of_nonneg_left hvle ht.le)
  have eqt : t = (∏ w, a w ^ w.mult) ^ (1 / (Module.finrank ℚ F : ℝ)) := by
    simp only [t, mixedEmbedding.norm_apply, hxv]
  rw [← eqt]
  convert hv using 1 <;> field_simp <;> ring

private theorem row_isup (v : AbsoluteValue F ℝ) (r : Fin 2 → F) :
    (⨆ i, v (r i)) = max (v (r 0)) (v (r 1)) := by
  apply eq_of_forall_ge_iff
  intro x
  simp [ciSup_le_iff (show BddAbove (Set.range (fun i => v (r i))) from Set.finite_range _ |>.bddAbove), Fin.forall_fin_two]

theorem row_archimedean_product (r : Fin 2 → RingOfIntegers F)
    (hr : (fun i => (r i : F)) ≠ 0) :
    (∏ v : InfinitePlace F, (max (v (r 0 : F)) (v (r 1 : F))) ^ v.mult) =
      (Ideal.span (Set.range r)).absNorm *
        Projectivization.mulHeight (Projectivization.mk F (fun i => (r i : F)) hr) := by
  classical
  have hr' : r ≠ 0 := by intro h; apply hr; ext i; simp [h]
  have hN := absNorm_mul_finprod_finitePlace_eq_one hr'
  rw [Projectivization.mulHeight_mk, NumberField.mulHeight_eq hr, ← mul_assoc,
    mul_comm ((Ideal.span (Set.range r)).absNorm : ℝ)]
  have hisup (v : InfinitePlace F) : (⨆ i, v (r i : F)) = max (v (r 0 : F)) (v (r 1 : F)) := row_isup F v.val _
  simp_rw [hisup]
  rw [mul_assoc, hN, mul_one]

theorem exists_unit_balanced_row :
    ∃ C : ℝ, 0 < C ∧ ∀ (r : Fin 2 → RingOfIntegers F)
      (hr : (fun i => (r i : F)) ≠ 0),
      ∃ u : (RingOfIntegers F)ˣ, ∀ σ : F →+* ℂ,
        max ‖σ (((u : RingOfIntegers F) * r 0 : RingOfIntegers F) : F)‖
            ‖σ (((u : RingOfIntegers F) * r 1 : RingOfIntegers F) : F)‖ ≤
          C * ((Ideal.span (Set.range r)).absNorm *
            Projectivization.mulHeight (Projectivization.mk F (fun i => (r i : F)) hr)) ^
              (1 / (Module.finrank ℚ F : ℝ)) := by
  classical
  obtain ⟨C, hC, hb⟩ := archimedean_balance F
  refine ⟨C, hC, ?_⟩
  intro r hr
  have hp (v : InfinitePlace F) : 0 < max (v (r 0 : F)) (v (r 1 : F)) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hr
    have hi' : 0 < v (r i : F) := (v.pos_iff).mpr hi
    have he : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases he with rfl | rfl
    · exact hi'.trans_le (le_max_left _ _)
    · exact hi'.trans_le (le_max_right _ _)
  obtain ⟨u, hu⟩ := hb (fun v => max (v (r 0 : F)) (v (r 1 : F))) hp
  refine ⟨u, ?_⟩
  intro σ
  have hv := hu (InfinitePlace.mk σ)
  rw [row_archimedean_product F r hr] at hv
  change ‖σ (u : RingOfIntegers F)‖ * max ‖σ (r 0 : F)‖ ‖σ (r 1 : F)‖ ≤ _ at hv
  simpa [map_mul, norm_mul, ← mul_max_of_nonneg _ _ (norm_nonneg (σ (u : RingOfIntegers F))),
    RingOfIntegers.coe_eq_algebraMap] using hv

theorem integral_representative (ℓ : KPChamberHeight.Line F) :
    ∃ (r : Fin 2 → RingOfIntegers F) (hr : (fun i => (r i : F)) ≠ 0),
      Projectivization.mk F (fun i => (r i : F)) hr = ℓ := by
  classical
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (RingOfIntegers F)) ℓ.rep
  choose r h using hb
  have hb0 : (b : RingOfIntegers F) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b.prop
  have hbF : ((b : RingOfIntegers F) : F) ≠ 0 := by exact_mod_cast hb0
  have he : (fun i => (r i : F)) = ((b : RingOfIntegers F) : F) • ℓ.rep := by
    ext i; simpa [Algebra.smul_def, RingOfIntegers.coe_eq_algebraMap] using h i
  have hr : (fun i => (r i : F)) ≠ 0 := by
    rw [he]; exact smul_ne_zero hbF ℓ.rep_nonzero
  refine ⟨r, hr, ?_⟩
  rw [← ℓ.mk_rep, Projectivization.mk_eq_mk_iff']
  exact ⟨((b : RingOfIntegers F) : F), he.symm⟩

private theorem span_mul_range (a : RingOfIntegers F) (r : Fin 2 → RingOfIntegers F) :
    Ideal.span {a} * Ideal.span (Set.range r) = Ideal.span (Set.range (fun i => a * r i)) := by
  rw [Ideal.span_mul_span]
  congr 1
  ext z
  simp only [Set.mem_mul, Set.mem_singleton_iff, Set.mem_range, exists_eq_left]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩; exact ⟨r i, ⟨i, rfl⟩, rfl⟩

theorem ideal_representative
    (J : ClassGroup (RingOfIntegers F) → (Ideal (RingOfIntegers F))⁰)
    (hJ : ∀ j, ClassGroup.mk0 (J j) = j)
    (ℓ : KPChamberHeight.Line F) :
    ∃ (j : ClassGroup (RingOfIntegers F)) (r : Fin 2 → RingOfIntegers F)
      (hr : (fun i => (r i : F)) ≠ 0),
      Projectivization.mk F (fun i => (r i : F)) hr = ℓ ∧
        Ideal.span (Set.range r) = (J j : Ideal (RingOfIntegers F)) := by
  classical
  obtain ⟨r, hr, hℓ⟩ := integral_representative F ℓ
  have hI : Ideal.span (Set.range r) ≠ ⊥ := by
    intro h
    apply hr
    ext i
    have hi := Ideal.mem_span_range_self (f := r) (x := i)
    rw [h, Ideal.mem_bot] at hi
    simp [hi]
  let I : (Ideal (RingOfIntegers F))⁰ :=
    ⟨Ideal.span (Set.range r), mem_nonZeroDivisors_iff_ne_zero.mpr hI⟩
  let j := ClassGroup.mk0 I
  obtain ⟨x, y, hx, hy, hxy⟩ := ClassGroup.mk0_eq_mk0_iff.mp (hJ j).symm
  have hm (i : Fin 2) : x * r i ∈ Ideal.span {y} * (J j : Ideal (RingOfIntegers F)) := by
    rw [← hxy]
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self x) (Ideal.mem_span_range_self (f := r))
  have hd (i : Fin 2) : y ∣ x * r i := by
    apply Ideal.mem_span_singleton.mp
    exact (Ideal.mul_le_left : Ideal.span {y} * (J j : Ideal (RingOfIntegers F)) ≤ _) (hm i)
  choose s hs using hd
  have he : (fun i => y * s i : Fin 2 → RingOfIntegers F) = (fun i => x * r i) := funext fun i => (hs i).symm
  have hspan : Ideal.span (Set.range s) = (J j : Ideal (RingOfIntegers F)) := by
    have he' : Ideal.span {y} * Ideal.span (Set.range s) =
        Ideal.span {y} * (J j : Ideal (RingOfIntegers F)) := by
      rw [span_mul_range F, he, ← span_mul_range F]
      exact hxy
    exact mul_left_cancel₀ (by simpa [Ideal.span_singleton_eq_bot] using hy) he'
  have hxF : (x : F) ≠ 0 := by exact_mod_cast hx
  have hyF : (y : F) ≠ 0 := by exact_mod_cast hy
  have heF : (fun i => (s i : F)) = ((x : F) / (y : F)) • (fun i => (r i : F)) := by
    ext i
    have hh : (y : F) * (s i : F) = (x : F) * (r i : F) := by exact_mod_cast congrFun he i
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
    simpa [mul_comm] using hh
  have hs0 : (fun i => (s i : F)) ≠ 0 := by
    rw [heF]; exact smul_ne_zero (div_ne_zero hxF hyF) hr
  refine ⟨j, s, hs0, ?_, hspan⟩
  rw [← hℓ, Projectivization.mk_eq_mk_iff']
  exact ⟨(x : F) / (y : F), heF.symm⟩

theorem exists_unit_balanced_pair
    (J : ClassGroup (RingOfIntegers F) → (Ideal (RingOfIntegers F))⁰)
    (hJ : ∀ j, ClassGroup.mk0 (J j) = j) :
    ∃ C_F : ℝ, 0 < C_F ∧
      ∀ (B : ℝ), 1 ≤ B → ∀ ℓ : KPChamberHeight.Line F,
        Projectivization.mulHeight ℓ ≤ B →
        ∃ (j : ClassGroup (RingOfIntegers F))
          (r : Fin 2 → RingOfIntegers F)
          (hr : (fun i => (r i : F)) ≠ 0),
          Projectivization.mk F (fun i => (r i : F)) hr = ℓ ∧
          Ideal.span (Set.range r) = (J j : Ideal (RingOfIntegers F)) ∧
          ∀ σ : F →+* ℂ,
            max ‖σ (r 0 : F)‖ ‖σ (r 1 : F)‖ ≤
              C_F * B ^ (1 / (Module.finrank ℚ F : ℝ)) := by
  classical
  obtain ⟨C, hC, hb⟩ := exists_unit_balanced_row F
  let N : ℝ := 1 + ∑ j, ((J j : Ideal (RingOfIntegers F)).absNorm : ℝ)
  have hN : 0 < N := by
    dsimp [N]
    positivity
  let e : ℝ := 1 / (Module.finrank ℚ F : ℝ)
  have he : 0 ≤ e := by dsimp [e]; positivity
  refine ⟨C * N ^ e, mul_pos hC (Real.rpow_pos_of_pos hN _), ?_⟩
  intro B hB ℓ hH
  obtain ⟨j, r, hr, hℓ, hJr⟩ := ideal_representative F J hJ ℓ
  obtain ⟨u, hu⟩ := hb r hr
  let s : Fin 2 → RingOfIntegers F := fun i => (u : RingOfIntegers F) * r i
  have huF : ((u : RingOfIntegers F) : F) ≠ 0 := by
    exact_mod_cast u.ne_zero
  have hs : (fun i => (s i : F)) = ((u : RingOfIntegers F) : F) • (fun i => (r i : F)) := by
    ext i
    simp [s, Algebra.smul_def, RingOfIntegers.coe_eq_algebraMap]
  have hs0 : (fun i => (s i : F)) ≠ 0 := by
    rw [hs]
    exact smul_ne_zero huF hr
  refine ⟨j, s, hs0, ?_, ?_, ?_⟩
  · rw [← hℓ, Projectivization.mk_eq_mk_iff']
    exact ⟨((u : RingOfIntegers F) : F), hs.symm⟩
  · rw [show s = (fun i => (u : RingOfIntegers F) * r i) from rfl,
      ← span_mul_range F, Ideal.span_singleton_eq_top.mpr u.isUnit, Ideal.top_mul, hJr]
  · intro σ
    have hNj : ((J j : Ideal (RingOfIntegers F)).absNorm : ℝ) ≤ N := by
      have hsum := Finset.single_le_sum
        (fun k (_ : k ∈ (Finset.univ : Finset (ClassGroup (RingOfIntegers F)))) =>
          (show 0 ≤ ((J k : Ideal (RingOfIntegers F)).absNorm : ℝ) by positivity))
        (Finset.mem_univ j)
      exact hsum.trans (by dsimp [N]; linarith)
    have hH0 : 0 ≤ Projectivization.mulHeight ℓ :=
      (Projectivization.mulHeight_pos ℓ).le
    have hn0 : 0 ≤ ((J j : Ideal (RingOfIntegers F)).absNorm : ℝ) := by positivity
    have hbound : ((J j : Ideal (RingOfIntegers F)).absNorm : ℝ) *
        Projectivization.mulHeight ℓ ≤ N * B :=
      mul_le_mul hNj hH hH0 hN.le
    have hv := hu σ
    rw [hJr, hℓ] at hv
    refine hv.trans ?_
    change C * (((J j : Ideal (RingOfIntegers F)).absNorm : ℝ) *
      Projectivization.mulHeight ℓ) ^ e ≤ (C * N ^ e) * B ^ e
    rw [mul_assoc, ← Real.mul_rpow hN.le (by linarith)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (mul_nonneg hn0 hH0) hbound he) hC.le

end DedekindZetaZeroFree.KPChamberUnitBalancedPairs

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.ProjectiveHeightCounts
section







noncomputable section

namespace DedekindZetaZeroFree.KPChamberProjectiveCount

variable (F : Type) [Field F] [NumberField F]

theorem relativeHeight_count :
    ∃ C_F : ℝ, 0 < C_F ∧ ∀ B : ℝ, 1 ≤ B →
      {ℓ : KPChamberHeight.Line F | Projectivization.mulHeight ℓ ≤ B}.Finite ∧
        ({ℓ : KPChamberHeight.Line F | Projectivization.mulHeight ℓ ≤ B}.ncard : ℝ) ≤
          C_F * B ^ 2 := by
  classical
  let J : ClassGroup (NumberField.RingOfIntegers F) →
      ↥(nonZeroDivisors (Ideal (NumberField.RingOfIntegers F))) :=
    fun j => Classical.choose (ClassGroup.mk0_surjective j)
  have hJ : ∀ j, ClassGroup.mk0 (J j) = j :=
    fun j => Classical.choose_spec (ClassGroup.mk0_surjective j)
  obtain ⟨C, hC, hbalanced⟩ :=
    KPChamberUnitBalancedPairs.exists_unit_balanced_pair F J hJ
  let I := fun j => ((J j : Ideal (NumberField.RingOfIntegers F)) :
    FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers F)) F)
  have hI : ∀ j, I j ≠ 0 := by
    intro j
    apply FractionalIdeal.coeIdeal_ne_zero.mpr
    exact nonZeroDivisors.coe_ne_zero (J j)
  choose D hD hbox using fun j => kp_chamber_lattice_box_count F (I j) (hI j)
  let d := Module.finrank ℚ F
  have hd : d ≠ 0 := ne_of_gt (Module.finrank_pos)
  let A : ℝ := C + 1
  have hA : 1 ≤ A := by dsimp [A]; linarith
  have hApos : 0 < A := lt_of_lt_of_le zero_lt_one hA
  let K : ℝ := (∑ j, D j) * A ^ (2 * d)
  have hK : 0 < K := by
    dsimp [K]
    exact mul_pos (Finset.sum_pos (fun j _ => hD j) Finset.univ_nonempty)
      (pow_pos hApos _)
  refine ⟨K, hK, ?_⟩
  intro B hB
  let R : ℝ := A * B ^ (1 / (d : ℝ))
  have hroot : 1 ≤ B ^ (1 / (d : ℝ)) :=
    Real.one_le_rpow hB (by positivity)
  have hR : 1 ≤ R := by
    dsimp [R]
    nlinarith
  have hpow : R ^ (2 * d) = A ^ (2 * d) * B ^ 2 := by
    dsimp [R]
    rw [mul_pow, Nat.mul_comm 2 d, one_div]
    rw [pow_mul (B ^ (d : ℝ)⁻¹),
      Real.rpow_inv_natCast_pow (by linarith : 0 ≤ B) hd]
  let row : F × F → Fin 2 → F := fun p => ![p.1, p.2]
  let toLine : F × F → KPChamberHeight.Line F := fun p =>
    if h : row p ≠ 0 then Projectivization.mk F (row p) h
    else Projectivization.mk F (fun _ : Fin 2 => (1 : F))
      (by intro he; have he0 := congrFun he 0; simpa using he0)
  let boxes := fun j => KPChamberLattice.idealPairBox F (I j) R
  let lines := fun j => toLine '' boxes j
  have hbfin : ∀ j, (boxes j).Finite := fun j => (hbox j R hR).1
  have hlfin : (⋃ j, lines j).Finite := Set.finite_iUnion fun j => (hbfin j).image toLine
  have hsub : {ℓ : KPChamberHeight.Line F | Projectivization.mulHeight ℓ ≤ B} ⊆
      ⋃ j, lines j := by
    intro ℓ hℓ
    obtain ⟨j, r, hr, heq, hspan, harch⟩ := hbalanced B hB ℓ hℓ
    let p : F × F := ((r 0 : F), (r 1 : F))
    have hrow : row p = fun i => (r i : F) := by
      funext i
      fin_cases i <;> rfl
    have hp : p ∈ boxes j := by
      refine ⟨?_, ?_, ?_⟩
      · apply FractionalIdeal.mem_coeIdeal_of_mem
        rw [← hspan]
        exact Ideal.mem_span_range_self
      · apply FractionalIdeal.mem_coeIdeal_of_mem
        rw [← hspan]
        exact Ideal.mem_span_range_self
      · intro σ
        have hm : C * B ^ (1 / (Module.finrank ℚ F : ℝ)) ≤ R := by
          dsimp [R, A, d]
          nlinarith [Real.rpow_nonneg (by linarith : 0 ≤ B)
            (1 / (Module.finrank ℚ F : ℝ))]
        exact ⟨(le_max_left _ _).trans ((harch σ).trans hm),
          (le_max_right _ _).trans ((harch σ).trans hm)⟩
    apply Set.mem_iUnion.mpr
    refine ⟨j, p, hp, ?_⟩
    have hpnonzero : row p ≠ 0 := by rw [hrow]; exact hr
    simpa only [toLine, dif_pos hpnonzero, hrow] using heq
  refine ⟨hlfin.subset hsub, ?_⟩
  calc
    ({ℓ : KPChamberHeight.Line F | Projectivization.mulHeight ℓ ≤ B}.ncard : ℝ) ≤
        ((⋃ j, lines j).ncard : ℝ) := by
      exact_mod_cast Set.ncard_le_ncard hsub hlfin
    _ ≤ ∑ j, ((lines j).ncard : ℝ) := by
      exact_mod_cast Set.ncard_iUnion_le_of_fintype lines
    _ ≤ ∑ j, D j * R ^ (2 * d) := by
      apply Finset.sum_le_sum
      intro j _
      calc
        ((lines j).ncard : ℝ) ≤ ((boxes j).ncard : ℝ) := by
          exact_mod_cast Set.ncard_image_le (hbfin j)
        _ ≤ D j * R ^ (2 * d) := (hbox j R hR).2
    _ = K * B ^ 2 := by rw [← Finset.sum_mul, hpow]; dsimp [K]; ring

end DedekindZetaZeroFree.KPChamberProjectiveCount

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.ProjectiveHeightSeries
section






namespace DedekindZetaZeroFree.KPHeightSeries

noncomputable section

abbrev P1 (F : Type) [Field F] := Projectivization F (Fin 2 → F)

def compactExponent (T : Set ℂ) : ℝ :=
  2 / 3 + sInf (Complex.re '' T)

def term {F : Type} [Field F] (H : P1 F → ℝ) (a : ℝ) (ℓ : P1 F) : ℝ :=
  (H ℓ) ^ (-2 * a)

def tail {F : Type} [Field F] (H : P1 F → ℝ) (a B : ℝ) : ℝ :=
  ∑' ℓ : {ℓ : P1 F // B < H ℓ}, term H a ℓ.1

private lemma shell_identity (C B a : ℝ) (hB : 0 < B) (n : ℕ) :
    C * ((2 : ℝ) ^ (n + 1) * B) ^ 2 * ((2 : ℝ) ^ n * B) ^ (-2 * a) =
      (4 * C * B ^ (2 - 2 * a)) * ((2 : ℝ) ^ (2 - 2 * a)) ^ n := by
  have hb : B ^ (2 - 2 * a) = B ^ 2 * B ^ (-2 * a) := by
    rw [sub_eq_add_neg, Real.rpow_add hB]; norm_num
  have ht : (2 : ℝ) ^ (2 - 2 * a) = 4 * (2 : ℝ) ^ (-2 * a) := by
    rw [sub_eq_add_neg, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; norm_num
  rw [hb, ht, mul_pow, Real.mul_rpow (by positivity) hB.le,
    ← Real.rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 2), pow_succ (2 : ℝ) n, mul_pow]
  rw [← pow_mul, mul_comm n 2, pow_mul]
  norm_num
  ring

private lemma finite_sum_bound {α : Type*} (H : α → ℝ) (C a B : ℝ)
    (hC : 0 < C) (ha : 1 < a) (hB : 1 ≤ B)
    (hcount : ∀ R : ℝ, 1 ≤ R → {x : α | H x ≤ R}.Finite ∧
      ({x : α | H x ≤ R}.ncard : ℝ) ≤ C * R ^ 2)
    (u : Finset α) (hu : ∀ x ∈ u, B ≤ H x) :
    ∑ x ∈ u, (H x) ^ (-2 * a) ≤
      (4 * C / (1 - (2 : ℝ) ^ (2 - 2 * a))) * B ^ (2 - 2 * a) := by
  classical
  have hBp : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hex : ∀ x : α, ∃ n : ℕ, B ≤ H x →
      (2 : ℝ) ^ n * B ≤ H x ∧ H x < (2 : ℝ) ^ (n + 1) * B := by
    intro x
    by_cases hx : B ≤ H x
    · obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near
        ((le_div_iff₀ hBp).2 (by simpa using hx)) (by norm_num : (1 : ℝ) < 2)
      exact ⟨n, fun _ => ⟨(le_div_iff₀ hBp).1 hn, (div_lt_iff₀ hBp).1 hn'⟩⟩
    · exact ⟨0, fun h => (hx h).elim⟩
  choose k hk using hex
  let r : ℝ := (2 : ℝ) ^ (2 - 2 * a)
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hsum : Summable (fun n : ℕ => r ^ n) := summable_geometric_of_lt_one hr0 hr1
  have hshell : ∀ n ∈ u.image k,
      ∑ x ∈ u with k x = n, (H x) ^ (-2 * a) ≤
        (4 * C * B ^ (2 - 2 * a)) * r ^ n := by
    intro n hn
    have hR : 1 ≤ (2 : ℝ) ^ (n + 1) * B := by
      calc
        1 ≤ B := hB
        _ ≤ (2 : ℝ) ^ (n + 1) * B := by
          simpa using mul_le_mul_of_nonneg_right
            (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) : 1 ≤ (2 : ℝ) ^ (n + 1)) hBp.le
    obtain ⟨hfin, hcard⟩ := hcount _ hR
    have hcard' : ((u.filter (fun x => k x = n)).card : ℝ) ≤
        ({x : α | H x ≤ (2 : ℝ) ^ (n + 1) * B}.ncard : ℝ) := by
      rw [Set.ncard_eq_toFinset_card _ hfin]
      exact_mod_cast Finset.card_le_card (show u.filter (fun x => k x = n) ⊆ hfin.toFinset from by
        intro x hx
        obtain ⟨hxu, hxn⟩ := Finset.mem_filter.mp hx
        apply hfin.mem_toFinset.mpr
        exact (hxn ▸ (hk x (hu x hxu)).2).le)
    calc
      _ ≤ ∑ x ∈ u with k x = n, ((2 : ℝ) ^ n * B) ^ (-2 * a) := by
        apply Finset.sum_le_sum
        intro x hx
        obtain ⟨hxu, hxn⟩ := Finset.mem_filter.mp hx
        exact Real.rpow_le_rpow_of_nonpos (by positivity)
          (hxn ▸ (hk x (hu x hxu)).1) (by linarith)
      _ = ((u.filter (fun x => k x = n)).card : ℝ) *
          ((2 : ℝ) ^ n * B) ^ (-2 * a) := by simp
      _ ≤ (C * ((2 : ℝ) ^ (n + 1) * B) ^ 2) *
          ((2 : ℝ) ^ n * B) ^ (-2 * a) :=
        mul_le_mul_of_nonneg_right (hcard'.trans hcard) (by positivity)
      _ = _ := shell_identity C B a hBp n
  calc
    _ = ∑ n ∈ u.image k, ∑ x ∈ u with k x = n, (H x) ^ (-2 * a) :=
      (Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_image_of_mem k hx) _).symm
    _ ≤ ∑ n ∈ u.image k, (4 * C * B ^ (2 - 2 * a)) * r ^ n :=
      Finset.sum_le_sum hshell
    _ = (4 * C * B ^ (2 - 2 * a)) * ∑ n ∈ u.image k, r ^ n := by
      rw [Finset.mul_sum]
    _ ≤ (4 * C * B ^ (2 - 2 * a)) * ∑' n : ℕ, r ^ n :=
      mul_le_mul_of_nonneg_left (hsum.sum_le_tsum _ (fun _ _ => pow_nonneg hr0 _)) (by positivity)
    _ = _ := by rw [tsum_geometric_of_lt_one hr0 hr1]; dsimp [r]; ring

private lemma series_of_count {α : Type*} (H : α → ℝ) (a : ℝ) (ha : 1 < a)
    (hH : ∀ x, 1 ≤ H x)
    (hcount : ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R → {x : α | H x ≤ R}.Finite ∧
      ({x : α | H x ≤ R}.ncard : ℝ) ≤ C * R ^ 2) :
    Summable (fun x => (H x) ^ (-2 * a)) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 1 ≤ B →
        (∑' x : {x : α // B < H x}, (H x.1) ^ (-2 * a)) ≤ C * B ^ (2 - 2 * a) := by
  classical
  obtain ⟨C, hC, hc⟩ := hcount
  have hn : ∀ x, 0 ≤ (H x) ^ (-2 * a) := fun x =>
    Real.rpow_nonneg (by linarith [hH x]) _
  have hr : (2 : ℝ) ^ (2 - 2 * a) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  refine ⟨summable_of_sum_le (c := 4 * C / (1 - (2 : ℝ) ^ (2 - 2 * a))) hn (fun u => ?_),
    4 * C / (1 - (2 : ℝ) ^ (2 - 2 * a)), by positivity, ?_⟩
  · simpa using finite_sum_bound H C a 1 hC ha le_rfl hc u (fun x _ => hH x)
  · intro B hB
    apply Real.tsum_le_of_sum_le (fun x : {x : α // B < H x} => hn x.1)
    intro u
    let e : {x : α // B < H x} ↪ α := ⟨Subtype.val, Subtype.val_injective⟩
    have hb := finite_sum_bound H C a B hC ha hB hc (u.map e) (by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
      exact y.2.le)
    simpa [e, Finset.sum_map] using hb

theorem relativeHeight_summable_tail (F : Type) [Field F] [NumberField F]
    (a : ℝ) (ha : 1 < a) :
    Summable (term (Projectivization.mulHeight (K := F)) a) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 1 ≤ B →
        tail (Projectivization.mulHeight (K := F)) a B ≤ C * B ^ (2 - 2 * a) := by
  exact series_of_count _ a ha Projectivization.one_le_mulHeight
    (KPChamberProjectiveCount.relativeHeight_count F)

end
end DedekindZetaZeroFree.KPHeightSeries

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Kummer.ConductorArtinCharacter
section









namespace DedekindZetaZeroFree.RMKummerConductor

noncomputable section
open scoped NumberField Classical
open IsDedekindDomain

abbrev E (F : Type) [Field F] [NumberField F]
    (_h12 : (primitiveRoots 12 F).Nonempty) (x : Fˣ) :
    IntermediateField F (SeparableClosure F) :=
  KummerTheory.chosenSimpleKummerExtension F (2 : ℕ+) (rmKummerTwo_ne_zero F) x

instance extensionFiniteDimensional (F : Type) [Field F] [NumberField F]
    (h12 : (primitiveRoots 12 F).Nonempty) (x : Fˣ) :
    FiniteDimensional F (E F h12 x) :=
  KummerTheory.chosenSimpleKummerExtension_finiteDimensional F (2 : ℕ+)
    (rmKummerTwo_ne_zero F) x

instance extensionNumberField (F : Type) [Field F] [NumberField F]
    (h12 : (primitiveRoots 12 F).Nonempty) (x : Fˣ) :
    NumberField (E F h12 x) :=
  NumberField.of_module_finite F (E F h12 x)

instance extensionAbelianGalois (F : Type) [Field F] [NumberField F]
    (h12 : (primitiveRoots 12 F).Nonempty) (x : Fˣ) :
    IsAbelianGalois F (E F h12 x) :=
  KummerTheory.chosenSimpleKummerExtension_isAbelianGalois F (2 : ℕ+)
    (rmKummerTwo_ne_zero F) (rmKummerPrimitiveTwo F h12) x

def kappa (F : Type) [Field F] [NumberField F]
    (h12 : (primitiveRoots 12 F).Nonempty) (x : Fˣ) :
    (E F h12 x ≃ₐ[F] E F h12 x) →* ℂˣ :=
  (rmKummerQuadraticRootsComplexMap F h12 (E F h12 x)).comp
    ((KummerTheory.nthRootsSubgroupEquivRootsOfUnity (E F h12 x) 2).toMonoidHom.comp
      (KummerTheory.chosenSimpleKummerRootCharacter F (2 : ℕ+)
        (rmKummerTwo_ne_zero F) (rmKummerPrimitiveTwo F h12) x))

theorem totallyComplex (F : Type) [Field F] [NumberField F]
    (h12 : (primitiveRoots 12 F).Nonempty) : NumberField.IsTotallyComplex F :=
  primitive12_totallyComplex F h12.choose
    ((mem_primitiveRoots (by decide)).1 h12.choose_spec)

def m (F : Type) [Field F] [NumberField F]
    (h12 : (primitiveRoots 12 F).Nonempty) (x : Fˣ) : Ideal (𝓞 F) :=
  let c := ClassFieldTheory.GlobalClassFieldComparison.normConductorRayClassModulus
    F (E F h12 x)
  c.finitePart.support.prod (fun v => v.asIdeal ^ c.finitePart v)

theorem m_ne_bot (F : Type) [Field F] [NumberField F]
    (h12 : (primitiveRoots 12 F).Nonempty) (x : Fˣ) : m F h12 x ≠ ⊥ := by
  exact PrimitiveRay.modulusIdeal_ne_bot _

theorem modulus_eq_normConductor (F : Type) [Field F] [NumberField F]
    (h12 : (primitiveRoots 12 F).Nonempty) (x : Fˣ) :
    M F (m F h12 x) (m_ne_bot F h12 x) =
      ClassFieldTheory.GlobalClassFieldComparison.normConductorRayClassModulus
        F (E F h12 x) := by
  exact KummerConductorProduct.modulus_eq F (totallyComplex F h12) _

theorem isAbelianConductor (F : Type) [Field F] [NumberField F]
    (h12 : (primitiveRoots 12 F).Nonempty) (x : Fˣ) :
    ClassFieldTheory.IsAbelianConductor F (E F h12 x)
      (M F (m F h12 x) (m_ne_bot F h12 x)) := by
  rw [modulus_eq_normConductor F h12 x]
  exact KummerConductorLeast.publicIsAbelianConductor F (E F h12 x)
    (totallyComplex F h12)

@[simp] theorem conductor_infinitePart (F : Type) [Field F] [NumberField F]
    (h12 : (primitiveRoots 12 F).Nonempty) (x : Fˣ) :
    (M F (m F h12 x) (m_ne_bot F h12 x)).infinitePart = ∅ := rfl

def arithmeticArtin (F : Type) [Field F] [NumberField F]
    (h12 : (primitiveRoots 12 F).Nonempty) (x : Fˣ) :
    ClassFieldTheory.RayClassGroup (M F (m F h12 x) (m_ne_bot F h12 x)) →*
      (E F h12 x ≃ₐ[F] E F h12 x) :=
  (modulus_eq_normConductor F h12 x).symm ▸
    ClassFieldTheory.GlobalClassFieldComparison.normConductorArtin F (E F h12 x)

def rho (F : Type) [Field F] [NumberField F]
    (h12 : (primitiveRoots 12 F).Nonempty) (x : Fˣ) :
    ClassFieldTheory.RayClassGroup (M F (m F h12 x) (m_ne_bot F h12 x)) →* ℂˣ :=
  (kappa F h12 x).comp (arithmeticArtin F h12 x)

def Xi (F : Type) [Field F] [NumberField F]
    (h12 : (primitiveRoots 12 F).Nonempty) (x : Fˣ) :
    RayClassCharacter F (m F h12 x) :=
  frozenRay F (totallyComplex F h12) (m F h12 x) (m_ne_bot F h12 x) (rho F h12 x)

theorem rho_prime (F : Type) [Field F] [NumberField F]
    (h12 : (primitiveRoots 12 F).Nonempty) (x : Fˣ)
    (v : HeightOneSpectrum (𝓞 F))
    (hv : v ∉ (M F (m F h12 x) (m_ne_bot F h12 x)).finitePart.support)
    (w : HeightOneSpectrum (𝓞 (E F h12 x)))
    (hw : w.asIdeal.LiesOver v.asIdeal) :
    rho F h12 x
        (ClassFieldTheory.rayClassOfFinitePrime
          (M F (m F h12 x) (m_ne_bot F h12 x)) v hv) =
      kappa F h12 x (ClassFieldTheory.arithmeticFrobeniusAt (K := F) w) := by
  change kappa F h12 x (arithmeticArtin F h12 x
    (ClassFieldTheory.rayClassOfFinitePrime
      (M F (m F h12 x) (m_ne_bot F h12 x)) v hv)) = _
  unfold arithmeticArtin
  rw [KummerConductorFrobenius.transport_prime (modulus_eq_normConductor F h12 x)]
  rw [KummerConductorFrobenius.normConductorArtin_prime F (E F h12 x) v _ w hw]

end
end DedekindZetaZeroFree.RMKummerConductor

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Kummer.LocalNorms.QuadraticRootCharacter
section






namespace DedekindZetaZeroFree.RMKummerLocalNormRoot
noncomputable section
open scoped NumberField Classical

theorem kappa_injective (F : Type) [Field F] [NumberField F]
    (h12 : (primitiveRoots 12 F).Nonempty) (x : Fˣ) :
    Function.Injective (RMKummerConductor.kappa F h12 x) :=
  (rmKummerQuadraticRootsComplexMap_injective F h12 (RMKummerConductor.E F h12 x)).comp
    ((KummerTheory.nthRootsSubgroupEquivRootsOfUnity (RMKummerConductor.E F h12 x) 2).injective.comp
      (KummerTheory.chosenSimpleKummerRootCharacter_injective F (2 : ℕ+)
        (rmKummerTwo_ne_zero F) (rmKummerPrimitiveTwo F h12) x))

theorem kappa_continuous (F : Type) [Field F] [NumberField F]
    (h12 : (primitiveRoots 12 F).Nonempty) (x : Fˣ) :
    Continuous (RMKummerConductor.kappa F h12 x) :=
  continuous_of_discreteTopology

theorem kappa_pow_two (F : Type) [Field F] [NumberField F]
    (h12 : (primitiveRoots 12 F).Nonempty) (x : Fˣ)
    (σ : RMKummerConductor.E F h12 x ≃ₐ[F] RMKummerConductor.E F h12 x) :
    RMKummerConductor.kappa F h12 x σ ^ 2 = 1 :=
  rmKummerQuadraticRootsComplexMap_pow_two F h12 (RMKummerConductor.E F h12 x) _

end
end DedekindZetaZeroFree.RMKummerLocalNormRoot

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Kummer.LocalNormCharacter
section







set_option maxRecDepth 2048

namespace DedekindZetaZeroFree.RMKummerLocalNormCharacter

noncomputable section
open scoped NumberField TensorProduct Classical
open IsDedekindDomain

def lambda (F : Type) [Field F] [NumberField F]
    (h12 : (primitiveRoots 12 F).Nonempty) (x : Fˣ)
    (v : HeightOneSpectrum (𝓞 F)) : (v.adicCompletion F)ˣ →* ℂˣ :=
  (RMKummerConductor.kappa F h12 x).comp
    (GlobalClassFieldTheory.Reciprocity.arithmeticChosenFinitePlaceArtinMonoidHom
      F (RMKummerConductor.E F h12 x) v)

def localToRay (F : Type) [Field F] [NumberField F]
    (h12 : (primitiveRoots 12 F).Nonempty) (x : Fˣ)
    (v : HeightOneSpectrum (𝓞 F)) :
    (v.adicCompletion F)ˣ →*
      ClassFieldTheory.RayClassGroup
        (M F (RMKummerConductor.m F h12 x)
          (RMKummerConductor.m_ne_bot F h12 x)) :=
  let m := M F (RMKummerConductor.m F h12 x)
    (RMKummerConductor.m_ne_bot F h12 x)
  (ClassFieldTheory.GlobalClassFieldComparison.rayClassGroupEquivOriginalIdele F m).symm.toMonoidHom.comp
    ((QuotientGroup.mk'
      (ClassFieldTheory.GlobalClassFieldComparison.rayClassModulusToOriginal F m).congruenceSubgroup).comp
        (IdeleGroup.finitePlaceIdeleClass v))

private theorem localArtin_comp_continuous (F E : Type) [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsAbelianGalois F E]
    (v : HeightOneSpectrum (𝓞 F)) (κ : (E ≃ₐ[F] E) →* ℂˣ) :
    Continuous (κ.comp
      (GlobalClassFieldTheory.Reciprocity.arithmeticChosenFinitePlaceArtinMonoidHom F E v)) := by
  rw [MonoidHom.coe_comp]
  have hκ : Continuous κ := continuous_of_discreteTopology
  exact hκ.comp (RMKummerLocalNormArtin.arithmeticLocalArtin_continuous F E v)

set_option maxHeartbeats 4000000 in
theorem lambda_continuous (F : Type) [Field F] [NumberField F]
    (h12 : (primitiveRoots 12 F).Nonempty) (x : Fˣ)
    (v : HeightOneSpectrum (𝓞 F)) :
    Continuous (lambda F h12 x v : (v.adicCompletion F)ˣ → ℂˣ) := by
  exact localArtin_comp_continuous F (RMKummerConductor.E F h12 x) v
    (RMKummerConductor.kappa F h12 x)

theorem lambda_ker (F : Type) [Field F] [NumberField F]
    (h12 : (primitiveRoots 12 F).Nonempty) (x : Fˣ)
    (v : HeightOneSpectrum (𝓞 F)) :
    (lambda F h12 x v).ker =
      ClassFieldTheory.finitePlaceTensorNormSubgroup F (RMKummerConductor.E F h12 x) v := by
  unfold lambda
  rw [MonoidHom.ker_comp_of_injective _ _ (RMKummerLocalNormRoot.kappa_injective F h12 x)]
  exact RMKummerLocalNormArtin.arithmeticLocalArtin_ker F (RMKummerConductor.E F h12 x) v

theorem lambda_ker_eq_norm_range (F : Type) [Field F] [NumberField F]
    (h12 : (primitiveRoots 12 F).Nonempty) (x : Fˣ)
    (v : HeightOneSpectrum (𝓞 F)) :
    (lambda F h12 x v).ker =
      (Units.map (Algebra.norm (v.adicCompletion F)
        (S := v.adicCompletion F ⊗[F] (RMKummerConductor.E F h12 x)))).range := by
  exact lambda_ker F h12 x v

theorem lambda_pow_two (F : Type) [Field F] [NumberField F]
    (h12 : (primitiveRoots 12 F).Nonempty) (x : Fˣ)
    (v : HeightOneSpectrum (𝓞 F)) (t : (v.adicCompletion F)ˣ) :
    lambda F h12 x v t ^ 2 = 1 := by
  exact RMKummerLocalNormRoot.kappa_pow_two F h12 x _

set_option maxHeartbeats 4000000 in
theorem rho_localToRay (F : Type) [Field F] [NumberField F]
    (h12 : (primitiveRoots 12 F).Nonempty) (x : Fˣ)
    (v : HeightOneSpectrum (𝓞 F)) (t : (v.adicCompletion F)ˣ) :
    RMKummerConductor.rho F h12 x (localToRay F h12 x v t) =
      lambda F h12 x v t := by
  have h := RMKummerLocalNormArtin.transported_normConductorArtin_local F
    (RMKummerConductor.E F h12 x)
    (M F (RMKummerConductor.m F h12 x) (RMKummerConductor.m_ne_bot F h12 x))
    (RMKummerConductor.modulus_eq_normConductor F h12 x) v t
  have hk := congrArg (RMKummerConductor.kappa F h12 x) h
  unfold RMKummerConductor.rho lambda
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply]
  unfold RMKummerConductor.arithmeticArtin localToRay
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  exact hk

end
end DedekindZetaZeroFree.RMKummerLocalNormCharacter

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Kummer.LocalHilbertSymbolComparison
section






namespace DedekindZetaZeroFree.RMKummerLocalHilbertComparison

noncomputable section
open scoped NumberField Classical
open IsDedekindDomain Topology

theorem localTwo_ne_zero (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) : (2 : v.adicCompletion F) ≠ 0 := by
  intro h
  apply rmKummerTwo_ne_zero F
  apply (algebraMap F (v.adicCompletion F)).injective
  simpa only [map_ofNat, map_zero] using h

def localPrimitiveTwo (F : Type) [Field F] [NumberField F]
    (h12 : (primitiveRoots 12 F).Nonempty) (v : HeightOneSpectrum (𝓞 F)) :
    (primitiveRoots 2 (v.adicCompletion F)).Nonempty := by
  obtain ⟨ζ, hζ⟩ := rmKummerPrimitiveTwo F h12
  refine ⟨algebraMap F (v.adicCompletion F) ζ, ?_⟩
  exact (mem_primitiveRoots (by decide)).2
    (((mem_primitiveRoots (by decide)).1 hζ).map_of_injective
      (algebraMap F (v.adicCompletion F)).injective)

private theorem quadratic_eq (a b : ℂˣ) (ha : a ^ 2 = 1) (hb : b ^ 2 = 1)
    (h : a = 1 ↔ b = 1) : a = b := by
  apply Units.ext
  have ha' : (a : ℂ) ^ 2 = 1 := by exact congrArg Units.val ha
  have hb' : (b : ℂ) ^ 2 = 1 := by exact congrArg Units.val hb
  rcases sq_eq_one_iff.mp ha' with ha' | ha'
  · have ha1 : a = 1 := Units.ext ha'
    simpa [ha1, h.mp ha1]
  · rcases sq_eq_one_iff.mp hb' with hb' | hb'
    · have hb1 : b = 1 := Units.ext hb'
      simpa [h.mpr hb1, hb1]
    · exact ha'.trans hb'.symm

private theorem continuous_of_open_ker {G H : Type*} [Group G] [Group H]
    [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace H]
    (f : G →* H) (h : IsOpen (f.ker : Set G)) : Continuous f := by
  apply IsLocallyConstant.continuous
  apply IsLocallyConstant.iff_isOpen_fiber_apply.mpr
  intro x
  have heq : f ⁻¹' {f x} = (fun y => y * x⁻¹) ⁻¹' (f.ker : Set G) := by
    ext y
    change f y = f x ↔ f (y * x⁻¹) = 1
    rw [map_mul, map_inv, mul_inv_eq_one]
  rw [heq]
  exact h.preimage (continuous_id.mul continuous_const)

private theorem dense_units (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) :
    DenseRange (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom) := by
  apply dense_iff_inter_open.mpr
  intro U hU hUne
  have hval : IsOpenEmbedding (Units.val : (v.adicCompletion F)ˣ → v.adicCompletion F) :=
    IsOpenUnits.isOpenEmbedding_unitsVal
  obtain ⟨a, ha⟩ := (v.denseRange_algebraMap F).exists_mem_open
    (hval.isOpenMap U hU) (hUne.image _)
  obtain ⟨u, hu, hau⟩ := ha
  have hane : a ≠ 0 := by
    intro h
    have : (u : v.adicCompletion F) = 0 := by simpa [h] using hau
    exact u.ne_zero this
  refine ⟨u, hu, Units.mk0 a hane, ?_⟩
  apply Units.ext
  exact hau.symm
set_option maxRecDepth 4000
set_option maxHeartbeats 1000000
open GlobalClassFieldTheory.Reciprocity KummerTheory
set_option maxHeartbeats 4000000 in
private theorem global_trivial (F : Type) [Field F] [NumberField F]
    (h12 : (primitiveRoots 12 F).Nonempty) (x a : Fˣ)
    (v : HeightOneSpectrum (𝓞 F)) :
    RMKummerLocalNormCharacter.lambda F h12 x v
      (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom a) = 1 ↔
    finitePlaceHilbertSymbol F 2 (rmKummerTwo_ne_zero F) (rmKummerPrimitiveTwo F h12)
      v a x = 1 := by
  rw [← finitePlaceKummerRootCharacter_localGlobal F 2 (rmKummerTwo_ne_zero F)
    (rmKummerPrimitiveTwo F h12) v a x]
  unfold RMKummerLocalNormCharacter.lambda
  rw [MonoidHom.comp_apply, arithmeticChosenFinitePlaceArtinMonoidHom_apply, map_inv,
    inv_eq_one]
  let L := RMKummerConductor.E F h12 x
  let c := chosenSimpleKummerRootCharacter F 2 (rmKummerTwo_ne_zero F)
    (rmKummerPrimitiveTwo F h12) x
      (chosenFinitePlaceArtinMonoidHom (K := F) (L := L) v
        (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom a))
  let e := nthRootsSubgroupEquivRootsOfUnity L 2
  let d := (nthRootsSubgroupEquivOfPrimitiveRoots F L 2 (rmKummerPrimitiveTwo F h12)).symm
  unfold finitePlaceKummerRootCharacter finitePlaceKummerRootCharacterOfExtension
    finitePlaceKummerRootCharacterOfArtinHom RMKummerConductor.kappa
  erw [MonoidHom.comp_apply, MonoidHom.comp_apply]
  change rmKummerQuadraticRootsComplexMap F h12 L (e c) = 1 ↔ d c = 1
  rw [← map_one (rmKummerQuadraticRootsComplexMap F h12 L),
    (rmKummerQuadraticRootsComplexMap_injective F h12 L).eq_iff]
  erw [← map_one e, e.injective.eq_iff, ← map_one d, d.injective.eq_iff]
  rfl
open ClassFieldTheory
private theorem global_local_trivial (F : Type) [Field F] [NumberField F]
    (h12 : (primitiveRoots 12 F).Nonempty) (x a : Fˣ)
    (v : HeightOneSpectrum (𝓞 F)) :
    letI : ValuativeRel (v.adicCompletion F) := finitePlaceCompletionValuativeRel F v
    letI : IsNonarchimedeanLocalField (v.adicCompletion F) :=
      finitePlaceCompletionIsNonarchimedeanLocalField F v
    finitePlaceHilbertSymbol F 2 (rmKummerTwo_ne_zero F) (rmKummerPrimitiveTwo F h12)
      v a x = 1 ↔
    localHilbertSymbol (v.adicCompletion F) 2 (localTwo_ne_zero F v)
      (localPrimitiveTwo F h12 v)
      (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom a)
      (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom x) = 1 := by
  letI : ValuativeRel (v.adicCompletion F) := finitePlaceCompletionValuativeRel F v
  letI : IsNonarchimedeanLocalField (v.adicCompletion F) :=
    finitePlaceCompletionIsNonarchimedeanLocalField F v
  let B := finitePlaceAdicHilbertPairingFamily F 2 (rmKummerPrimitiveTwo F h12)
  let e := nthRootsSubgroupEquivRootsOfUnity F 2
  have hh := finitePlaceAdicHilbertPairingFamily_finiteFactor F 2
    (rmKummerTwo_ne_zero F) (rmKummerPrimitiveTwo F h12) v a x
  change GlobalHilbertPairingFamily.finiteFactor F B (rmKummerPrimitiveTwo F h12) v a x =
    e (finitePlaceHilbertSymbol F 2 (rmKummerTwo_ne_zero F) (rmKummerPrimitiveTwo F h12) v a x) at hh
  have he : finitePlaceHilbertSymbol F 2 (rmKummerTwo_ne_zero F) (rmKummerPrimitiveTwo F h12) v a x = 1 ↔
      GlobalHilbertPairingFamily.finiteFactor F B (rmKummerPrimitiveTwo F h12) v a x = 1 := by
    erw [hh, ← map_one e]
    exact e.injective.eq_iff.symm
  rw [he]
  let d := rootsOfUnityEquivOfPrimitiveRoots (algebraMap F (v.adicCompletion F)).injective
    (rmKummerPrimitiveTwo F h12)
  change d.symm (B v (powerClass _ 2 _) (powerClass _ 2 _)) = 1 ↔ _
  erw [← map_one d.symm, d.symm.injective.eq_iff]
  exact ((finitePlaceAdicHilbertPairingFamily_isLocallyHilbert F 2
    (rmKummerPrimitiveTwo F h12) v).2.2.2 _ _).trans
      (localHilbertSymbol_eq_one_iff_isKummerNorm _ 2 _ _ _ _).symm
private theorem hilbert_complex_continuous (F : Type) [Field F] [NumberField F]
    (h12 : (primitiveRoots 12 F).Nonempty) (x : Fˣ)
    (v : HeightOneSpectrum (𝓞 F)) :
    letI : ValuativeRel (v.adicCompletion F) := finitePlaceCompletionValuativeRel F v
    letI : IsNonarchimedeanLocalField (v.adicCompletion F) :=
      finitePlaceCompletionIsNonarchimedeanLocalField F v
    Continuous (fun t => rmKummerQuadraticRootsComplexMap F h12 (v.adicCompletion F)
      (localHilbertSymbol (v.adicCompletion F) 2 (localTwo_ne_zero F v)
        (localPrimitiveTwo F h12 v) t
        (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom x))) := by
  letI : ValuativeRel (v.adicCompletion F) := finitePlaceCompletionValuativeRel F v
  letI : IsNonarchimedeanLocalField (v.adicCompletion F) :=
    finitePlaceCompletionIsNonarchimedeanLocalField F v
  let K := v.adicCompletion F
  let b := Units.map (algebraMap F K).toMonoidHom x
  let H := LocalClassFieldTheory.Kummer.localHilbertSymbolHom K 2
    (localTwo_ne_zero F v) (localPrimitiveTwo F h12 v) b
  let e := nthRootsSubgroupEquivRootsOfUnity K 2
  let f := (rmKummerQuadraticRootsComplexMap F h12 K).comp (e.toMonoidHom.comp H)
  change Continuous f
  apply continuous_of_open_ker
  have he : f.ker = H.ker := by
    erw [MonoidHom.ker_comp_of_injective _ _
      (rmKummerQuadraticRootsComplexMap_injective F h12 K),
      MonoidHom.ker_comp_of_injective _ _ e.injective]
  rw [he]
  erw [LocalClassFieldTheory.Kummer.localHilbertSymbolHom_ker K 2
    (localTwo_ne_zero F v) (localPrimitiveTwo F h12 v) b]
  let L := chosenSimpleKummerExtension K 2 (localTwo_ne_zero F v) b
  letI : FiniteDimensional K L := chosenSimpleKummerExtension_finiteDimensional K 2 _ b
  letI : IsAbelianGalois K L := chosenSimpleKummerExtension_isAbelianGalois K 2 _
    (localPrimitiveTwo F h12 v) b
  exact LocalClassFieldTheory.localNormSubgroup_isOpen K L

theorem lambda_eq_inverse_localHilbertSymbol
    (F : Type) [Field F] [NumberField F]
    (h12 : (primitiveRoots 12 F).Nonempty) (x : Fˣ)
    (v : HeightOneSpectrum (𝓞 F)) (t : (v.adicCompletion F)ˣ) :
    letI : ValuativeRel (v.adicCompletion F) :=
      ClassFieldTheory.finitePlaceCompletionValuativeRel F v
    letI : IsNonarchimedeanLocalField (v.adicCompletion F) :=
      ClassFieldTheory.finitePlaceCompletionIsNonarchimedeanLocalField F v
    RMKummerLocalNormCharacter.lambda F h12 x v t =
      (rmKummerQuadraticRootsComplexMap F h12 (v.adicCompletion F)
        (ClassFieldTheory.localHilbertSymbol (v.adicCompletion F) (2 : ℕ+)
          (localTwo_ne_zero F v) (localPrimitiveTwo F h12 v) t
          (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom x)))⁻¹ := by
  letI : ValuativeRel (v.adicCompletion F) := finitePlaceCompletionValuativeRel F v
  letI : IsNonarchimedeanLocalField (v.adicCompletion F) :=
    finitePlaceCompletionIsNonarchimedeanLocalField F v
  let f := RMKummerLocalNormCharacter.lambda F h12 x v
  let g := fun t => rmKummerQuadraticRootsComplexMap F h12 (v.adicCompletion F)
    (localHilbertSymbol (v.adicCompletion F) 2 (localTwo_ne_zero F v)
      (localPrimitiveTwo F h12 v) t
      (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom x))
  have hglobal (a : Fˣ) : f (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom a) =
      (g (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom a))⁻¹ := by
    let z := localHilbertSymbol (v.adicCompletion F) 2 (localTwo_ne_zero F v)
      (localPrimitiveTwo F h12 v)
      (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom a)
      (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom x)
    apply quadratic_eq
    · exact RMKummerLocalNormCharacter.lambda_pow_two F h12 x v _
    · rw [inv_pow]
      exact congrArg Inv.inv (rmKummerQuadraticRootsComplexMap_pow_two F h12 _ z)
    · rw [inv_eq_one]
      have he : rmKummerQuadraticRootsComplexMap F h12 _ z = 1 ↔ z = 1 := by
        erw [← map_one (rmKummerQuadraticRootsComplexMap F h12 (v.adicCompletion F)),
          (rmKummerQuadraticRootsComplexMap_injective F h12 (v.adicCompletion F)).eq_iff]
        rfl
      exact (global_trivial F h12 x a v).trans ((global_local_trivial F h12 x a v).trans he.symm)
  have heq : (f : (v.adicCompletion F)ˣ → ℂˣ) = fun t => (g t)⁻¹ :=
    (dense_units F v).equalizer
      (RMKummerLocalNormCharacter.lambda_continuous F h12 x v)
      (hilbert_complex_continuous F h12 x v).inv (funext hglobal)
  exact congrFun heq t

end
end DedekindZetaZeroFree.RMKummerLocalHilbertComparison

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Kummer.LeastLocalConductorExponent
section






namespace DedekindZetaZeroFree.RMKummerLeastLocalExponent

noncomputable section
open scoped NumberField Classical
open IsDedekindDomain

theorem finiteExponent_isLeast (F : Type) [Field F] [NumberField F]
    (h12 : (primitiveRoots 12 F).Nonempty) (x : Fˣ)
    (v : HeightOneSpectrum (𝓞 F)) :
    IsLeast {n : ℕ |
      ClassFieldTheory.rayLocalHigherUnitGroup v n ≤
        (RMKummerLocalNormCharacter.lambda F h12 x v).ker}
      ((M F (RMKummerConductor.m F h12 x)
        (RMKummerConductor.m_ne_bot F h12 x)).finitePart v) := by
  have h := ClassFieldTheory.IsAbelianConductor.finiteExponent_isLeast_tensorNorm
    (K := F) (L := RMKummerConductor.E F h12 x)
    (c := M F (RMKummerConductor.m F h12 x) (RMKummerConductor.m_ne_bot F h12 x))
    (RMKummerConductor.isAbelianConductor F h12 x) v
  simpa only [RMKummerLocalNormCharacter.lambda_ker_eq_norm_range] using h

theorem finiteExponent_eq_ord (F : Type) [Field F] [NumberField F]
    (h12 : (primitiveRoots 12 F).Nonempty) (x : Fˣ)
    (v : HeightOneSpectrum (𝓞 F)) :
    (M F (RMKummerConductor.m F h12 x)
      (RMKummerConductor.m_ne_bot F h12 x)).finitePart v =
      idealPrimeExponent v.asIdeal (RMKummerConductor.m F h12 x) := by
  exact M_finitePart F (RMKummerConductor.m F h12 x) (RMKummerConductor.m_ne_bot F h12 x) v

theorem lambda_trivial_on_conductor_units (F : Type) [Field F] [NumberField F]
    (h12 : (primitiveRoots 12 F).Nonempty) (x : Fˣ)
    (v : HeightOneSpectrum (𝓞 F))
    (t : (v.adicCompletion F)ˣ)
    (ht : t ∈ ClassFieldTheory.rayLocalHigherUnitGroup v
      (idealPrimeExponent v.asIdeal (RMKummerConductor.m F h12 x))) :
    RMKummerLocalNormCharacter.lambda F h12 x v t = 1 := by
  have hle := (finiteExponent_isLeast F h12 x v).1
  rw [finiteExponent_eq_ord F h12 x v] at hle
  exact MonoidHom.mem_ker.mp (hle ht)

theorem lambda_nontrivial_below_conductor (F : Type) [Field F] [NumberField F]
    (h12 : (primitiveRoots 12 F).Nonempty) (x : Fˣ)
    (v : HeightOneSpectrum (𝓞 F)) (k : ℕ)
    (hk : k < idealPrimeExponent v.asIdeal (RMKummerConductor.m F h12 x)) :
    ∃ t : (v.adicCompletion F)ˣ,
      t ∈ ClassFieldTheory.rayLocalHigherUnitGroup v k ∧
        RMKummerLocalNormCharacter.lambda F h12 x v t ≠ 1 := by
  have hnot : ¬ (ClassFieldTheory.rayLocalHigherUnitGroup v k ≤
      (RMKummerLocalNormCharacter.lambda F h12 x v).ker) := by
    intro hh
    have h2 := (finiteExponent_isLeast F h12 x v).2 hh
    rw [finiteExponent_eq_ord F h12 x v] at h2
    exact absurd h2 (not_le.mpr hk)
  obtain ⟨t, ht, htk⟩ := Set.not_subset.mp hnot
  exact ⟨t, ht, htk⟩

theorem higherUnitGroup_zero (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) :
    ClassFieldTheory.rayLocalHigherUnitGroup v 0 =
      (v.adicCompletionIntegers F).units :=
  ClassFieldTheory.rayLocalHigherUnitGroup_zero v

end
end DedekindZetaZeroFree.RMKummerLeastLocalExponent

end
