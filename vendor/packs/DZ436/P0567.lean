-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0556
public import DZ436.P0395
public import DZ436.P0362
public import DZ436.P0429
public import DZ436.P0505
public import DZ436.P0558
public import DZ436.P0560
public import DZ436.P0299
public import DZ436.P0470
public import DZ436.P0571
public import DZ436.P0331
public import DZ436.P0354
public import DZ436.P0537
public import DZ436.P0549
public import DZ436.P0535
public import DZ436.P0484
public import DZ436.P0427
public import DZ436.P0481
public import DZ436.P0519
public import DZ436.P0548
public import DZ436.P0526
public import DZ436.P0559
public import DZ436.P0503
public import DZ436.P0394
public import DZ436.P0460
public import DZ436.P0338

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.RationalFibers.ModifiedHaarIntegration
section






noncomputable section
open scoped Classical NumberField TensorProduct
open NumberField MeasureTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace DedekindZetaZeroFree.FourierContinuation.FaithfulSource.RepairedInducing
open MomentSources TensorActionSource KPGlobalTorusFiniteStages
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann
open _root_.DedekindZetaZeroFree.KPLocalStoneVonNeumann renaming inducedCosetEquiv → inducedCosetEquiv
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η) (N : TraceHaarTransport R)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)

abbrev InducingCoordinate : KPHilbert.Place F → Type
  | .inl _ => Unit
  | .inr q => actualTorus F R.A.zeta12 R.A.primitive_zeta12 q ⧸
      (C.polarization q).L.comap (C.canonical q).heisenberg.π
instance inducingCoordinateFinite (p : KPHilbert.Place F) : Finite (InducingCoordinate R P C p) := by
  cases p <;> infer_instance
instance inducingCoordinateFintype (p : KPHilbert.Place F) : Fintype (InducingCoordinate R P C p) := Fintype.ofFinite _
instance inducingCoordinateDecidableEq (p : KPHilbert.Place F) : DecidableEq (InducingCoordinate R P C p) := Classical.decEq _

def inducingCoordinates : ∀ p, Fiber R P C p ≃ₗ[ℂ] (InducingCoordinate R P C p → ℂ)
  | .inl _ => (LinearEquiv.piUnique ℂ (fun _ : Unit => ℂ)).symm
  | .inr q => inducedCosetEquiv ((C.polarization q).L.comap (C.canonical q).heisenberg.π)
      (C.polarization q).ωL.toMonoidHom

def localMinusValue : ∀ p, KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 p →
    actualLocal R (imageData R N P C) p →ₗ[ℂ] Fiber R P C p
  | .inl w, a =>
    { toFun f := (KPSourceConvention.ordinaryGenuineCharacter F R.A.zeta12
        R.A.primitive_zeta12 a.epsilon : ℂ) * f.val.val (complexMatrix R w a)
      map_add' _ _ := mul_add _ _ _
      map_smul' _ _ := mul_left_comm _ _ _ }
  | .inr q, a =>
    { toFun f := f.val.val (KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (.inr q) a)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }

def localSignedIntegrand : ∀ p, KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 p →
    RootPoint R p → Plus R N P C p →ₗ[ℂ] Fiber R P C p
  | .inl w, a, x =>
    { toFun f := (KPSourceConvention.ordinaryGenuineCharacter F R.A.zeta12
        R.A.primitive_zeta12 a.epsilon : ℂ) * f.val.val
          (KPCplxCharacterHaar.weyl * KPCplxCharacterHaar.upperUnipotent x * complexMatrix R w a)
      map_add' _ _ := mul_add _ _ _
      map_smul' _ _ := mul_left_comm _ _ _ }
  | .inr q, a, x =>
    { toFun f := f.val ((imageData R N P C q).inducing.borel.liftedW⁻¹ *
        (imageData R N P C q).inducing.borel.upperRoot (Multiplicative.ofAdd x) *
        KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (.inr q) a)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }

def arithmeticQuotient (p : KPHilbert.Place F) : Plus R N P C p →ₗ[ℂ] actualLocal R (imageData R N P C) p :=
  (arithmeticRootScale R p : ℂ) • sourceQuotient R (imageData R N P C) p

def reflectedStage (s : RestrictedTensorSimple.Level (bad R P C)) (a : Raw R) :
    RestrictedTensorSimple.Stage (actualLocal R (imageData R N P C)) s.val →ₗ[ℂ]
      KPGlobalResidualConstruction.smoothRationalFiber F R.A.zeta12 R.A.primitive_zeta12 :=
  (comparisonSmooth R P C).comp
    ((RestrictedTensorSimple.stageInclusion (Fiber R P C) (reference R P C) (bad R P C) s).comp
      (PiTensorProduct.map (fun j : s.val => localMinusValue R N P C j (a j))))

end DedekindZetaZeroFree.FourierContinuation.FaithfulSource.RepairedInducing

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.RationalFibers.ReflectedSeparation
section






noncomputable section
open scoped Classical NumberField TensorProduct
open NumberField MeasureTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace DedekindZetaZeroFree.FourierContinuation.FaithfulSource.RepairedInducing
open MomentSources TensorActionSource KPGlobalTorusFiniteStages

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η) (N : TraceHaarTransport R)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)

theorem arithmetic_tensor (s : Finset (KPHilbert.Place F))
    (y : RestrictedTensorSimple.Stage (Plus R N P C) s) :
    PiTensorProduct.map (fun j : s => arithmeticQuotient R N P C j) y =
      (arithmeticStageScale R s : ℂ) • sourceStageQuotient R (imageData R N P C) s y := by
  induction y using PiTensorProduct.induction_on with
  | smul_tprod c y =>
    simp only [map_smul, PiTensorProduct.map_tprod, arithmeticQuotient, LinearMap.smul_apply,
      sourceStageQuotient]
    rw [(PiTensorProduct.tprod ℂ).map_smul_univ]
    simp only [RingHom.id_apply, arithmeticStageScale, Complex.ofReal_prod]
    exact smul_comm _ _ _
  | add y z hy hz => simp only [map_add, hy, hz, smul_add]

end DedekindZetaZeroFree.FourierContinuation.FaithfulSource.RepairedInducing

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Kubota.ArchimedeanChartMultiplication
section






noncomputable section
open scoped NumberField Classical Topology ContDiff Matrix
namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.NativeChartProduct
open KPGlobalResidualConstruction KPLiteralChamber NumberField
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

 def product (p : ArchCoordinates F × ArchCoordinates F) : ArchCoordinates F := fun q =>
  ![p.1 q 0 + p.1 q 1 * p.2 q 0 / (1 + p.1 q 2 * p.2 q 0),
    p.1 q 1 * p.2 q 1 / (1 + p.1 q 2 * p.2 q 0)^2,
    p.2 q 2 + p.1 q 2 * p.2 q 1 / (1 + p.1 q 2 * p.2 q 0)]
private theorem product_coordinate (y x : Fin 3 → ℂ) (hy : y 1 ≠ 0) (hx : x 1 ≠ 0)
    (hden : 1+y 2*x 0 ≠ 0) :
    rightCoordinates (rightMatrix y * rightMatrix x).val =
    ![y 0+y 1*x 0/(1+y 2*x 0), y 1*x 1/(1+y 2*x 0)^2,
      x 2+y 2*x 1/(1+y 2*x 0)] := by
  rw [Units.val_mul, rightMatrix_val y hy, rightMatrix_val x hx]
  ext i
  fin_cases i <;> simp [rightCoordinates, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals field_simp [hden, add_comm (y 2*x 0) 1] <;> ring

 theorem product_chart (y x : ArchCoordinates F) (hy : y ∈ archDomain F)
    (hx : x ∈ archDomain F) (hden : ∀w, 1+y w 2*x w 0 ≠ 0) :
    archChart F ζ hζ (product F (y,x)) = archChart F ζ hζ y * archChart F ζ hζ x := by
  rw [right_insertion, right_insertion, right_insertion,
    ← (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.1]
  congr 1
  funext w
  change Matrix.ProjGenLinGroup.mk (rightMatrix (product F (y,x) w)) =
    Matrix.ProjGenLinGroup.mk (rightMatrix (y w)) * Matrix.ProjGenLinGroup.mk (rightMatrix (x w))
  rw [← map_mul]
  rw [show product F (y,x) w = rightCoordinates (rightMatrix (y w)*rightMatrix (x w)).val from
    (product_coordinate (y w) (x w) (hy w) (hx w) (hden w)).symm]
  apply rightCoordinates_reconstruct
  simpa [Units.val_mul, rightMatrix_val _ (hy w), rightMatrix_val _ (hx w),
    Matrix.mul_apply, Fin.sum_univ_two, add_comm] using hden w
 theorem domain_open : IsOpen (archDomain F) := by
  have he : archDomain F = ⋂ w : InfinitePlace F, {x : ArchCoordinates F | x w 1 ≠ 0} := by
    ext x; simp [archDomain]
  rw [he]
  apply isOpen_iInter_of_finite
  intro w
  exact isOpen_ne_fun (by fun_prop) continuous_const
private theorem base_domain : archBase F ∈ archDomain F := by
  intro w
  simp [archBase]
 theorem choose_domain : ∃ V : Set (ArchCoordinates F), IsOpen V ∧ archBase F ∈ V ∧
    V ⊆ archDomain F ∧ ∀y∈V, ∀x∈V, ∀w, 1+y w 2*x w 0 ≠ 0 := by
  let O : Set (ArchCoordinates F × ArchCoordinates F) :=
    ⋂ w : InfinitePlace F, {p | 1+p.1 w 2*p.2 w 0 ≠ 0}
  have hO : IsOpen O := by
    apply isOpen_iInter_of_finite
    intro w
    exact isOpen_ne_fun (by fun_prop) continuous_const
  have hb : (archBase F,archBase F) ∈ O := by simp [O,archBase]
  have hn := hO.mem_nhds hb
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hn
  obtain ⟨S₁,h₁,S₂,h₂,hs⟩ := hn
  obtain ⟨W₁,hW₁,ho₁,hb₁⟩ := mem_nhds_iff.mp h₁
  obtain ⟨W₂,hW₂,ho₂,hb₂⟩ := mem_nhds_iff.mp h₂
  refine ⟨W₁∩W₂∩archDomain F, (ho₁.inter ho₂).inter (domain_open F),
    ⟨⟨hb₁,hb₂⟩,base_domain F⟩, Set.inter_subset_right, ?_⟩
  intro y hy x hx w
  have hp : (y,x) ∈ O := hs (show (y,x) ∈ S₁ ×ˢ S₂ from ⟨hW₁ hy.1.1, hW₂ hx.1.2⟩)
  exact Set.mem_iInter.mp hp w
 theorem product_smooth (V : Set (ArchCoordinates F))
    (hden : ∀y∈V, ∀x∈V, ∀w, 1+y w 2*x w 0 ≠ 0) :
    ContDiffOn ℝ (⊤ : ℕ∞) (product F) (V ×ˢ V) := by
  apply contDiffOn_pi.mpr
  intro w
  apply contDiffOn_pi.mpr
  intro i
  have hd : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ArchCoordinates F × ArchCoordinates F =>
      1+p.1 w 2*p.2 w 0) (V ×ˢ V) := by fun_prop
  have hn : ∀p∈V ×ˢ V, 1+p.1 w 2*p.2 w 0 ≠ 0 := fun p hp => hden p.1 hp.1 p.2 hp.2 w
  have hinv := hd.inv hn
  have hc₁ (k : Fin 3) : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ArchCoordinates F × ArchCoordinates F => p.1 w k) (V ×ˢ V) := by fun_prop
  have hc₂ (k : Fin 3) : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ArchCoordinates F × ArchCoordinates F => p.2 w k) (V ×ˢ V) := by fun_prop
  fin_cases i <;> simp [product, div_eq_mul_inv, inv_pow]
  · exact (hc₁ 0).add (((hc₁ 1).mul (hc₂ 0)).mul hinv)
  · exact ((hc₁ 1).mul (hc₂ 1)).mul ((hd.pow 2).inv (fun p hp => pow_ne_zero _ (hn p hp)))
  · exact (hc₂ 2).add (((hc₁ 2).mul (hc₂ 1)).mul hinv)

end DedekindZetaZeroFree.KPGlobalResidualConstruction.NativeChartProduct

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.PositiveNativeCharts
section










noncomputable section
open scoped NumberField Classical
namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.NativePositiveChart
open KPGlobalResidualConstruction KPContActualSphericalRightFieldIdentification
open KPSmoothAutomorphicEvaluation.AmbientApproximation.OrbitSmoothing.Reconstruction.LocalSobolev.Scalar.CoordinateSource
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

 def rightDerivative (b : KPSmoothActualFlowData.B F)
    (u : G F ζ hζ → ℂ) (g : G F ζ hζ) : ℂ :=
  deriv (fun t : ℝ => u (g * KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
    (KPSmoothActualFlowData.flow F b t))) 0

 theorem word_reindex (w : List (Fin (groupDimension F)))
    (u : G F ζ hζ → ℂ) :
    actualRightWord F ζ hζ w u =
      (w.map (fun b => actualBasisReindex F (lieEnumeration F b))).foldr
        (fun b v => rightDerivative F ζ hζ b v) u := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change actualRight F ζ hζ b (actualRightWord F ζ hζ w u) = _
    rw [ih]
    funext g
    change deriv (fun t : ℝ => _) 0 = deriv (fun t : ℝ => _) 0
    congr 1
    funext t
    rw [actual_frame_ray_eq_flow F]

end DedekindZetaZeroFree.KPGlobalResidualConstruction.NativePositiveChart

end

section

noncomputable section
open scoped NumberField Classical Topology ContDiff Matrix Matrix.Norms.Operator
namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.NativePositiveChart
open Filter KPGlobalResidualConstruction
open KPContActualSphericalRightFieldIdentification
open KPSmoothAutomorphicEvaluation.AmbientApproximation.OrbitSmoothing.Reconstruction.LocalSobolev.Scalar.CoordinateSource
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.NativeChartProduct renaming product → product
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.NativeChartProduct renaming choose_domain → choose_domain
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.NativeChartProduct renaming product_smooth → product_smooth
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.NativeChartProduct renaming product_chart → product_chart
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

private def flowMatrix (b : KPSmoothActualFlowData.B F) (t : ℝ)
    (v : NumberField.InfinitePlace F) : Matrix.GeneralLinearGroup (Fin 2) ℂ :=
  KPSmoothActualFlowData.matrixExponential
    (KPSmoothActualFlowData.sl2Matrix (fun j => if (v,j) = b then t else 0))
private def theta (b : KPSmoothActualFlowData.B F) (t : ℝ) : ArchCoordinates F :=
  fun v => KPLiteralChamber.rightCoordinates (flowMatrix F b t v).val
private theorem flowMatrix_zero (b : KPSmoothActualFlowData.B F) (v : NumberField.InfinitePlace F) :
    flowMatrix F b 0 v = 1 := by
  apply Units.ext
  change (NormedSpace.exp _) = (1 : Matrix (Fin 2) (Fin 2) ℂ)
  rw [show KPSmoothActualFlowData.sl2Matrix (fun j => if (v,j) = b then (0 : ℝ) else 0) = 0 by
    ext i j; fin_cases i <;> fin_cases j <;> simp [KPSmoothActualFlowData.sl2Matrix]]
  exact NormedSpace.exp_zero
private theorem theta_zero (b : KPSmoothActualFlowData.B F) : theta F b 0 = archBase F := by
  funext v i
  rw [theta, flowMatrix_zero]
  fin_cases i <;> simp [KPLiteralChamber.rightCoordinates, archBase]
private theorem flowEntry_smooth (b : KPSmoothActualFlowData.B F)
    (v : NumberField.InfinitePlace F) (i j : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t => (flowMatrix F b t v).val i j) := by
  letI : NormedAddCommGroup (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.linftyOpNormedAddCommGroup
  letI : NormedSpace ℝ (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.linftyOpNormedSpace
  letI : NormedRing (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℝ (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.linftyOpNormedAlgebra
  let L : ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
    { toFun := fun t => KPSmoothActualFlowData.sl2Matrix (fun j => if (v,j) = b then t else 0)
      map_add' := by intro x y; ext i j; fin_cases i <;> fin_cases j <;>
        simp [KPSmoothActualFlowData.sl2Matrix]; all_goals split_ifs <;> simp <;> ring
      map_smul' := by intro x y; ext i j; fin_cases i <;> fin_cases j <;>
        simp [KPSmoothActualFlowData.sl2Matrix]; all_goals split_ifs <;> simp <;> ring }
  let ev : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun M => M i j
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have he : ContDiff ℝ (⊤ : ℕ∞) (NormedSpace.exp : Matrix (Fin 2) (Fin 2) ℂ → _) :=
    (show AnalyticOnNhd ℝ (NormedSpace.exp : Matrix (Fin 2) (Fin 2) ℂ → _) Set.univ from fun _ _ => NormedSpace.exp_analytic _).contDiff
  exact ev.toContinuousLinearMap.contDiff.comp (he.comp L.toContinuousLinearMap.contDiff)

private theorem theta_smooth (b : KPSmoothActualFlowData.B F) :
    ContDiffAt ℝ (⊤ : ℕ∞) (theta F b) 0 := by
  apply contDiffAt_pi.mpr; intro v
  apply contDiffAt_pi.mpr; intro i
  have hc (i j : Fin 2) : ContDiffAt ℝ (⊤ : ℕ∞) (fun t => (flowMatrix F b t v).val i j) 0 :=
    (flowEntry_smooth F b v i j).contDiffAt
  have hn : (flowMatrix F b 0 v).val 1 1 ≠ 0 := by rw [flowMatrix_zero]; simp
  fin_cases i <;> simp only [theta, KPLiteralChamber.rightCoordinates, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two]
  · change ContDiffAt ℝ (⊤ : ℕ∞) (fun t => (flowMatrix F b t v).val 0 1 / (flowMatrix F b t v).val 1 1) 0
    simpa only [div_eq_mul_inv] using! (hc 0 1).mul ((hc 1 1).inv hn)
  · change ContDiffAt ℝ (⊤ : ℕ∞) (fun t => (flowMatrix F b t v).val.det / (flowMatrix F b t v).val 1 1 ^ 2) 0
    simp only [Matrix.det_fin_two]
    simpa only [div_eq_mul_inv] using! (((hc 0 0).mul (hc 1 1)).sub ((hc 0 1).mul (hc 1 0))).mul
      (((hc 1 1).pow 2).inv (pow_ne_zero _ hn))
  · change ContDiffAt ℝ (⊤ : ℕ∞) (fun t => (flowMatrix F b t v).val 1 0 / (flowMatrix F b t v).val 1 1) 0
    simpa only [div_eq_mul_inv] using! (hc 1 0).mul ((hc 1 1).inv hn)
private theorem theta_chart (b : KPSmoothActualFlowData.B F) :
    ∀ᶠ t in nhds (0 : ℝ), KPGlobalResidualConstruction.archChart F ζ hζ (theta F b t) =
      KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (KPSmoothActualFlowData.flow F b t) := by
  have hn : ∀ᶠ t in nhds (0 : ℝ), ∀ v : NumberField.InfinitePlace F,
      (flowMatrix F b t v).val 1 1 ≠ 0 := by
    rw [Filter.eventually_all]
    intro v
    have hc : ContinuousAt (fun t => (flowMatrix F b t v).val 1 1) 0 :=
      (flowEntry_smooth F b v 1 1).continuous.continuousAt
    exact hc.eventually_ne (by rw [flowMatrix_zero]; simp)
  filter_upwards [hn] with t ht
  rw [KPLiteralChamber.right_insertion]
  congr 1
  funext v
  exact KPLiteralChamber.rightCoordinates_reconstruct (flowMatrix F b t v) (ht v)
private def chartProduct (p : ArchCoordinates F × ArchCoordinates F) : ArchCoordinates F :=
  product F p
private theorem chartProduct_base_right (x : ArchCoordinates F) :
    chartProduct F (x,archBase F) = x := by
  funext q i
  fin_cases i <;> simp [chartProduct, product, archBase]
private def transport (b : KPSmoothActualFlowData.B F) (p : ArchCoordinates F × ℝ) : ArchCoordinates F :=
  chartProduct F (p.1, theta F b p.2)
private def field (b : KPSmoothActualFlowData.B F) (x : ArchCoordinates F) : ArchCoordinates F :=
  fderiv ℝ (transport F b) (x,0) (0,1)
private theorem transport_zero (b : KPSmoothActualFlowData.B F) (x : ArchCoordinates F) :
    transport F b (x,0) = x := by
  simp [transport, theta_zero, chartProduct_base_right]
private theorem transport_smooth (b : KPSmoothActualFlowData.B F)
    (V : Set (ArchCoordinates F)) (hVo : IsOpen V) (hb : archBase F ∈ V)
    (hμ : ContDiffOn ℝ (⊤ : ℕ∞) (chartProduct F) (V ×ˢ V)) (x : ArchCoordinates F) (hx : x ∈ V) :
    ContDiffAt ℝ (⊤ : ℕ∞) (transport F b) (x,0) := by
  have hpair : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ArchCoordinates F × ℝ => (p.1,theta F b p.2)) (x,0) :=
    contDiffAt_fst.prodMk ((theta_smooth F b).comp (x,0) contDiffAt_snd)
  exact (hμ.contDiffAt ((hVo.prod hVo).mem_nhds ⟨hx, by simpa [theta_zero] using hb⟩)).comp (x,0) hpair
private theorem field_smooth (b : KPSmoothActualFlowData.B F)
    (V : Set (ArchCoordinates F)) (hVo : IsOpen V) (hb : archBase F ∈ V)
    (hμ : ContDiffOn ℝ (⊤ : ℕ∞) (chartProduct F) (V ×ˢ V)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (field F b) V := by
  intro x hx
  have ht := transport_smooth F b V hVo hb hμ x hx
  have hd := (ht.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).comp x
    (contDiffAt_id.prodMk contDiffAt_const)
  exact (hd.clm_apply contDiffAt_const).contDiffWithinAt
private theorem transport_hasDeriv (b : KPSmoothActualFlowData.B F)
    (V : Set (ArchCoordinates F)) (hVo : IsOpen V) (hb : archBase F ∈ V)
    (hμ : ContDiffOn ℝ (⊤ : ℕ∞) (chartProduct F) (V ×ˢ V)) (x : ArchCoordinates F) (hx : x ∈ V) :
    HasDerivAt (fun t => transport F b (x,t)) (field F b x) 0 := by
  have ht := (transport_smooth F b V hVo hb hμ x hx).differentiableAt (by simp)
  exact ht.hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_const 0 x).prodMk (hasDerivAt_id 0))

private def coordWord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} (fields : ι → E → E) : List ι → (E → ℂ) → E → ℂ
  | [], u => u
  | b :: w, u => fun x => fderiv ℝ (coordWord fields w u) x (fields b x)
private theorem coordWord_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} (fields : ι → E → E) (U : Set E)
    (hU : IsOpen U) (hf : ∀ b, ContDiffOn ℝ (⊤ : ℕ∞) (fields b) U)
    (w : List ι) (u : E → ℂ) (hu : ContDiffOn ℝ (⊤ : ℕ∞) u U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (coordWord fields w u) U := by
  induction w with
  | nil => exact hu
  | cons b w ih => exact (ih.fderiv_of_isOpen hU (by simp)).clm_apply (hf b)

private theorem scalar_word_in_chart
    (u : KPGlobalResidualConstruction.G F ζ hζ → ℂ)
    (huAll : ∀ g, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => u (g * archChart F ζ hζ x)) (archDomain F))
    (V : Set (ArchCoordinates F)) (hVo : IsOpen V) (hb : archBase F ∈ V)
    (hVD : V ⊆ archDomain F)
    (hμ : ContDiffOn ℝ (⊤ : ℕ∞) (chartProduct F) (V ×ˢ V))
    (hprod : ∀ y ∈ V, ∀ x ∈ V, archChart F ζ hζ (chartProduct F (y,x)) =
      archChart F ζ hζ y * archChart F ζ hζ x)
    (w : List (KPSmoothActualFlowData.B F)) (g : KPGlobalResidualConstruction.G F ζ hζ) :
    ∀ x ∈ V,
      w.foldr (fun b v => rightDerivative F ζ hζ b v)
        (u) (g * archChart F ζ hζ x) =
      coordWord (field F) w (fun y => u (g * archChart F ζ hζ y)) x := by
  have hu : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => u (g * archChart F ζ hζ y)) V :=
    (huAll g).mono hVD
  have hf := fun b => field_smooth F b V hVo hb hμ
  induction w with
  | nil => intro x hx; rfl
  | cons b w ih =>
    intro x hx
    let u₀ := fun y => u (g * archChart F ζ hζ y)
    let q := coordWord (field F) w u₀
    have hq : ContDiffOn ℝ (⊤ : ℕ∞) q V := coordWord_smooth (field F) V hVo hf w u₀ hu
    have hqt := ((hq.contDiffAt (hVo.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    have htr := transport_hasDeriv F b V hVo hb hμ x hx
    have htr0 := transport_zero F b x
    have hder : HasDerivAt (fun t => q (transport F b (x,t)))
        (fderiv ℝ q x (field F b x)) 0 := by
      have hh := (show HasFDerivAt q (fderiv ℝ q x) (transport F b (x,0)) from htr0.symm ▸ hqt).comp_hasDerivAt 0 htr
      simpa only [htr0, Function.comp_def] using! hh
    have he : (fun t : ℝ =>
        w.foldr (fun b v => rightDerivative F ζ hζ b v)
          (u) ((g * archChart F ζ hζ x) *
            KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (KPSmoothActualFlowData.flow F b t)))
        =ᶠ[nhds 0] (fun t => q (transport F b (x,t))) := by
      have htV : ∀ᶠ t in nhds (0 : ℝ), theta F b t ∈ V :=
        (theta_smooth F b).continuousAt.eventually (by simpa [theta_zero] using hVo.mem_nhds hb)
      have hpV : ∀ᶠ t in nhds (0 : ℝ), transport F b (x,t) ∈ V :=
        htr.continuousAt.eventually (by simpa only [htr0] using (show ∀ᶠ y in nhds x, y ∈ V from hVo.mem_nhds hx))
      filter_upwards [theta_chart F ζ hζ b, htV, hpV] with t ht htV hpV
      rw [← ht, mul_assoc, ← hprod x hx (theta F b t) htV]
      exact ih (transport F b (x,t)) hpV
    change deriv _ 0 = fderiv ℝ q x (field F b x)
    rw [he.deriv_eq]
    exact hder.deriv

private theorem directional_map {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : Type*} (fields : B → E → E) (f : A → B) (w : List A) (u : E → ℂ) :
    RightFrame.PullbackWords.directionalWord fields (w.map f) u =
      RightFrame.PullbackWords.directionalWord (fun a => fields (f a)) w u := by
  induction w with
  | nil => rfl
  | cons a w ih => simp only [List.map_cons, RightFrame.PullbackWords.directionalWord, ih]

theorem actual_rightWord_chart_realization :
    ∃ (O : Set (ArchCoordinates F))
      (fields : Fin (groupDimension F) → ArchCoordinates F → ArchCoordinates F),
      IsOpen O ∧ archBase F ∈ O ∧ O ⊆ archDomain F ∧
      (∀ b, ContDiffOn ℝ (⊤ : ℕ∞) (fields b) O) ∧
      ∀ (u : G F ζ hζ → ℂ),
        (∀ g, ContDiffOn ℝ (⊤ : ℕ∞)
          (fun x => u (g * archChart F ζ hζ x)) (archDomain F)) →
        ∀ (w : List (Fin (groupDimension F))) (g : G F ζ hζ) (x : ArchCoordinates F),
          x ∈ O → actualRightWord F ζ hζ w u (g * archChart F ζ hζ x) =
            RightFrame.PullbackWords.directionalWord fields w
              (fun y => u (g * archChart F ζ hζ y)) x := by
  obtain ⟨O, hOo, hb, hOD, hden⟩ := choose_domain F
  have hμ : ContDiffOn ℝ (⊤ : ℕ∞) (chartProduct F) (O ×ˢ O) :=
    product_smooth F O hden
  have hprod : ∀ y ∈ O, ∀ x ∈ O, archChart F ζ hζ (chartProduct F (y,x)) =
      archChart F ζ hζ y * archChart F ζ hζ x :=
    fun y hy x hx => product_chart F ζ hζ y x (hOD hy) (hOD hx)
      (hden y hy x hx)
  let reindex := fun b => actualBasisReindex F (lieEnumeration F b)
  refine ⟨O, fun b => field F (reindex b), hOo, hb, hOD,
    fun b => field_smooth F (reindex b) O hOo hb hμ, ?_⟩
  intro u hu w g x hx
  rw [word_reindex]
  have he : coordWord (field F) (w.map reindex) =
      RightFrame.PullbackWords.directionalWord (field F) (w.map reindex) := by
    generalize w.map reindex = r
    induction r with
    | nil => rfl
    | cons b r ih => simp only [coordWord, RightFrame.PullbackWords.directionalWord, ih]
  rw [← directional_map (field F) reindex w, ← he]
  exact scalar_word_in_chart F ζ hζ u hu O hOo hb hOD hμ hprod (w.map reindex) g x hx

end DedekindZetaZeroFree.KPGlobalResidualConstruction.NativePositiveChart

end
end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.ActualNativeWordIdentification
section







noncomputable section
open scoped NumberField Classical
namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.NativeWordAction
open KPGlobalResidualConstruction KPContActualSphericalRightFieldIdentification
open _root_.DedekindZetaZeroFree.KPMsClearedTruncationL2.NativeStageJets renaming word → word
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.NativePositiveChart renaming word_reindex → word_reindex
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

 theorem actual_eq_word (w : List (Fin (groupDimension F))) (u : G F ζ hζ → ℂ) :
    actualRightWord F ζ hζ w u =
      word F ζ hζ (w.map (fun b =>
        KPSmoothAutomorphicEvaluation.AmbientApproximation.OrbitSmoothing.Reconstruction.LocalSobolev.Scalar.CoordinateSource.actualBasisReindex F (lieEnumeration F b))) u := by
  rw [word_reindex]
  induction w with
  | nil => rfl
  | cons b w ih =>
    simp only [List.map_cons, List.foldr_cons, word] at *
    rw [← ih]
    rfl

end DedekindZetaZeroFree.KPGlobalResidualConstruction.NativeWordAction

end

section

noncomputable section
open scoped NumberField Classical

namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.NativeWordAction

open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open Filter KPGlobalResidualConstruction KPContActualSphericalRightFieldIdentification
open KPLiteralChamber
open _root_.DedekindZetaZeroFree.KPMsClearedTruncationL2.NativeStageJets renaming word → word
open _root_.DedekindZetaZeroFree.KPMsClearedTruncationL2.NativeStageJets renaming rightWord_level → rightWord_level
open _root_.DedekindZetaZeroFree.KPMsClearedTruncationL2.NativeStageJets renaming rightWord_continuous_of_chart_smooth → rightWord_continuous_of_chart_smooth
open _root_.DedekindZetaZeroFree.KPMsClearedTruncationL2.NativeStageJets renaming word_add → word_add
open _root_.DedekindZetaZeroFree.KPMsClearedTruncationL2.NativeStageJets renaming word_smul → word_smul
open _root_.DedekindZetaZeroFree.KPMsClearedTruncationL2.NativeStageJets renaming rightWord_hasDerivAt_of_chart_smooth → rightWord_hasDerivAt_of_chart_smooth
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.NativePositiveChart renaming word_reindex → word_reindex
open _root_.DedekindZetaZeroFree.RightFrame.PullbackWords renaming word_smooth → word_smooth
open _root_.DedekindZetaZeroFree.KPLiteralChamber renaming rightCoordinates_nonzero → rightCoordinates_nonzero
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.NativeChartProduct renaming domain_open → domain_open
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

 theorem chart_base : archChart F ζ hζ (archBase F) = 1 := by
  rw [right_insertion]
  have hh : (fun v : NumberField.InfinitePlace F => Matrix.ProjGenLinGroup.mk
      (rightMatrix (archBase F v))) = 1 := by
    funext v
    have hm : rightMatrix (archBase F v) = 1 := by
      apply Units.ext
      rw [rightMatrix_val _ (by simp [archBase])]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [archBase]
    rw [hm, map_one]
    rfl
  rw [hh]
  exact (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).1

private theorem recenter (O : Set (ArchCoordinates F)) (hO : IsOpen O)
    (hb : archBase F ∈ O) (x₀ : ArchCoordinates F) (hx₀ : x₀ ∈ archDomain F) :
    ∃ (V : Set (ArchCoordinates F)) (q : ArchCoordinates F → ArchCoordinates F),
      IsOpen V ∧ x₀ ∈ V ∧ ContDiffOn ℝ (⊤ : ℕ∞) q V ∧ Set.MapsTo q V O ∧
      ∀ x ∈ V, archChart F ζ hζ x = archChart F ζ hζ x₀ * archChart F ζ hζ (q x) := by
  let m := fun (x : ArchCoordinates F) (v : NumberField.InfinitePlace F) =>
    (rightMatrix (x₀ v))⁻¹ * rightMatrix (x v)
  let D := archDomain F
  let A := D ∩ {x | ∀ v, (m x v).val 1 1 ≠ 0}
  let q := fun x v => rightCoordinates (m x v).val
  have hm0 (v) : m x₀ v = 1 := by dsimp [m]; simp
  have hq0 : q x₀ = archBase F := by
    funext v i
    simp only [q, hm0]
    fin_cases i <;> simp [rightCoordinates, archBase]
  have hm (v) : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (m x v).val) D := by
    let P := fun x : ArchCoordinates F => ((rightMatrix (x₀ v))⁻¹).val *
      (!![x v 1 + x v 0*x v 2, x v 0; x v 2, 1])
    have hp : ContDiff ℝ (⊤ : ℕ∞) P := by
      dsimp [P]
      apply contDiff_pi.mpr; intro i
      apply contDiff_pi.mpr; intro j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> fun_prop
    exact hp.contDiffOn.congr (by intro x hx; simp only [m, Units.val_mul, rightMatrix_val _ (hx v)]; rfl)
  have he (v) (i j : Fin 2) : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (m x v).val i j) D :=
    (contDiffOn_pi.mp (contDiffOn_pi.mp (hm v) i)) j
  have hA : IsOpen A := by
    have ho : IsOpen (⋂ v, D ∩ {x | (m x v).val 1 1 ≠ 0}) := by
      apply isOpen_iInter_of_finite
      intro v
      exact (he v 1 1).continuousOn.isOpen_inter_preimage (domain_open F)
        (isOpen_ne_fun continuous_id continuous_const)
    convert ho using 1
    ext x
    simp only [A, Set.mem_iInter, Set.mem_inter_iff, Set.mem_setOf_eq]
    constructor
    · intro hx v; exact ⟨hx.1, hx.2 v⟩
    · intro hx; exact ⟨(hx (Classical.choice inferInstance)).1, fun v => (hx v).2⟩
  have hxA : x₀ ∈ A := ⟨hx₀, by intro v; simp [hm0]⟩
  have hq : ContDiffOn ℝ (⊤ : ℕ∞) q A := by
    apply contDiffOn_pi.mpr; intro v
    apply contDiffOn_pi.mpr; intro i
    have hn : ∀ x ∈ A, (m x v).val 1 1 ≠ 0 := fun x hx => hx.2 v
    have hentry (i j : Fin 2) := (he v i j).mono (show A ⊆ D from fun _ hx => hx.1)
    have hdet : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (m x v).val.det) A := by
      simp only [Matrix.det_fin_two]
      exact ((hentry 0 0).mul (hentry 1 1)).sub ((hentry 0 1).mul (hentry 1 0))
    fin_cases i <;> simp [q, rightCoordinates, div_eq_mul_inv]
    · exact (hentry 0 1).mul ((hentry 1 1).inv hn)
    · exact hdet.mul (((hentry 1 1).pow 2).inv (fun x hx => pow_ne_zero _ (hn x hx)))
    · exact (hentry 1 0).mul ((hentry 1 1).inv hn)
  let V := A ∩ q ⁻¹' O
  refine ⟨V, q, hq.continuousOn.isOpen_inter_preimage hA hO,
    ⟨hxA, by change q x₀ ∈ O; rw [hq0]; exact hb⟩, hq.mono Set.inter_subset_left, fun x hx => hx.2, ?_⟩
  intro x hx
  rw [right_insertion, right_insertion, right_insertion,
    ← (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.1]
  congr 1
  funext v
  change Matrix.ProjGenLinGroup.mk (rightMatrix (x v)) =
    Matrix.ProjGenLinGroup.mk (rightMatrix (x₀ v)) * Matrix.ProjGenLinGroup.mk (rightMatrix (q x v))
  rw [rightCoordinates_reconstruct (m x v) (hx.1.2 v), ← map_mul]
  dsimp [m]
  simp

 theorem native_word_smooth (u : G F ζ hζ → ℂ)
    (hu : ∀ g, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => u (g * archChart F ζ hζ x)) (archDomain F))
    (w : List (Fin (groupDimension F))) :
    ∀ g, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => actualRightWord F ζ hζ w u (g * archChart F ζ hζ x)) (archDomain F) := by
  obtain ⟨O, fields, hO, hb, hOD, hf, hreal⟩ := NativePositiveChart.actual_rightWord_chart_realization F ζ hζ
  intro g
  apply contDiffOn_of_locally_contDiffOn
  intro x₀ hx₀
  obtain ⟨V, q, hV, hxV, hq, hqO, he⟩ := recenter F ζ hζ O hO hb x₀ hx₀
  have hs := word_smooth O hO fields hf w _ ((hu (g * archChart F ζ hζ x₀)).mono hOD)
  refine ⟨V, hV, hxV, ((hs.comp hq hqO).mono Set.inter_subset_right).congr ?_⟩
  intro x hx
  rw [he x hx.2, ← mul_assoc]
  exact hreal u hu w (g * archChart F ζ hζ x₀) (q x) (hqO hx.2)

end DedekindZetaZeroFree.KPGlobalResidualConstruction.NativeWordAction

end
end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.RightDifferentialWords.CompactSeminormBounds
section







noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
open scoped NumberField Classical BigOperators Topology

namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualWordSeminorm

section FieldExpansion
open RightFrame.PullbackWords
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E] {A : Type*}

private theorem word_smooth (O : Set E) (hO : IsOpen O) (fields : A → E → E)
    (hfields : ∀ a, ContDiffOn ℝ (⊤ : ℕ∞) (fields a) O)
    (w : List A) (u : E → ℂ) (hu : ContDiffOn ℝ (⊤ : ℕ∞) u O) :
    ContDiffOn ℝ (⊤ : ℕ∞) (directionalWord fields w u) O := by
  induction w with
  | nil => exact hu
  | cons a w ih =>
    exact (ih.fderiv_of_isOpen hO (by simp)).clm_apply (hfields a)

private theorem sum_derivative {T : Type*} (ts : List T) (f : T → E → ℂ)
    (x : E) (hf : ∀ t ∈ ts, DifferentiableAt ℝ (f t) x) :
    HasFDerivAt (fun y => (ts.map (fun t => f t y)).sum)
      (ts.map (fun t => fderiv ℝ (f t) x)).sum x := by
  induction ts with
  | nil => simpa using hasFDerivAt_const (𝕜 := ℝ) (0 : ℂ) x
  | cons t ts ih =>
    exact (hf t (by simp)).hasFDerivAt.fun_add (ih (fun r hr => hf r (by simp [hr])))

 theorem list_expansion (O : Set E) (hO : IsOpen O)
    (fields : A → E → E) (hfields : ∀ a, ContDiffOn ℝ (⊤ : ℕ∞) (fields a) O)
    (w : List A) :
    let e := Module.finBasis ℝ E
    ∃ ts : List ((E → ℝ) × List (Fin (Module.finrank ℝ E))),
      (∀ t ∈ ts, ContDiffOn ℝ (⊤ : ℕ∞) t.1 O) ∧
      ∀ u : E → ℂ, ContDiffOn ℝ (⊤ : ℕ∞) u O → ∀ x ∈ O,
        directionalWord fields w u x =
          (ts.map (fun t => t.1 x • directionalWord (fun b _ => e b) t.2 u x)).sum := by
  classical
  dsimp only
  let e := Module.finBasis ℝ E
  let basisFields := fun b (_ : E) => e b
  have hbf : ∀ b, ContDiffOn ℝ (⊤ : ℕ∞) (basisFields b) O := fun _ => contDiffOn_const
  induction w with
  | nil =>
    refine ⟨[(fun _ => 1, [])], ?_, ?_⟩
    · intro t ht; simp only [List.mem_singleton] at ht; subst t; exact contDiffOn_const
    · intro u hu x hx; simp [directionalWord]
  | cons a w ih =>
    obtain ⟨ts, hts, heq⟩ := ih
    let coeff : Fin (Module.finrank ℝ E) → E → ℝ := fun b x => e.repr (fields a x) b
    have hcoeff b : ContDiffOn ℝ (⊤ : ℕ∞) (coeff b) O :=
      (e.coord b).toContinuousLinearMap.contDiff.comp_contDiffOn (hfields a)
    let expand : ((E → ℝ) × List (Fin (Module.finrank ℝ E))) →
        List ((E → ℝ) × List (Fin (Module.finrank ℝ E))) := fun t =>
      (fun x => fderiv ℝ t.1 x (fields a x), t.2) ::
      Finset.univ.toList.map (fun b => (fun x => t.1 x * coeff b x, b :: t.2))
    refine ⟨ts.flatMap expand, ?_, ?_⟩
    · intro t ht
      obtain ⟨r, hr, ht⟩ := List.mem_flatMap.mp ht
      simp only [expand, List.mem_cons, List.mem_map] at ht
      rcases ht with rfl | ⟨b, hb, rfl⟩
      · exact ((hts r hr).fderiv_of_isOpen hO (by simp)).clm_apply (hfields a)
      · exact (hts r hr).mul (hcoeff b)
    · intro u hu x hx
      have he : directionalWord fields w u =ᶠ[𝓝 x]
          (fun y => (ts.map (fun t => t.1 y • directionalWord basisFields t.2 u y)).sum) :=
        Filter.Eventually.mono (hO.mem_nhds hx) (fun y hy => heq u hu y hy)
      change fderiv ℝ (directionalWord fields w u) x (fields a x) = _
      rw [he.fderiv_eq]
      have ht (t) (hm : t ∈ ts) : DifferentiableAt ℝ
          (fun y => t.1 y • directionalWord basisFields t.2 u y) x :=
        (((hts t hm).smul (word_smooth O hO basisFields hbf t.2 u hu)).contDiffAt
          (hO.mem_nhds hx)).differentiableAt (by simp)
      rw [(sum_derivative ts _ x ht).fderiv]
      have hterm (t) (hm : t ∈ ts) :
          fderiv ℝ (fun y => t.1 y • directionalWord basisFields t.2 u y) x (fields a x) =
          ((expand t).map (fun r => r.1 x • directionalWord basisFields r.2 u x)).sum := by
        have hc := ((hts t hm).contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
        have hd := ((word_smooth O hO basisFields hbf t.2 u hu).contDiffAt
          (hO.mem_nhds hx)).differentiableAt (by simp)
        change fderiv ℝ (t.1 • directionalWord basisFields t.2 u) x (fields a x) = _
        rw [(hc.hasFDerivAt.smul hd.hasFDerivAt).fderiv]
        simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.smul_apply]
        have hdecomp : fderiv ℝ (directionalWord basisFields t.2 u) x (fields a x) =
            ∑ b, e.repr (fields a x) b • fderiv ℝ (directionalWord basisFields t.2 u) x (e b) := by
          conv_lhs => arg 2; rw [← e.sum_repr (fields a x)]
          rw [map_sum]
          simp only [map_smul]
        rw [hdecomp]
        simp only [Finset.smul_sum, smul_smul]
        simp only [expand, List.map_cons, List.sum_cons, List.map_map,
          Function.comp_def, Finset.sum_toList, directionalWord, basisFields, coeff]
        rw [Finset.sum_map_toList]
        exact add_comm _ _
      rw [show ((ts.map (fun t => fderiv ℝ
          (fun y => t.1 y • directionalWord basisFields t.2 u y) x)).sum) (fields a x) =
          (ts.map (fun t => fderiv ℝ (fun y => t.1 y • directionalWord basisFields t.2 u y)
            x (fields a x))).sum by
        simpa only [List.map_map, Function.comp_def, ContinuousLinearMap.apply_apply] using
          map_list_sum (ContinuousLinearMap.apply ℝ ℂ (fields a x))
            (ts.map (fun t => fderiv ℝ (fun y => t.1 y • directionalWord basisFields t.2 u y) x))]
      rw [show (ts.flatMap expand).map (fun t => t.1 x • directionalWord (fun b _ => e b) t.2 u x) =
          (ts.map (fun t => (expand t).map (fun r => r.1 x • directionalWord basisFields r.2 u x))).flatten by
        simp [List.flatMap, List.map_flatten, List.map_map, Function.comp_def, basisFields]]
      rw [List.sum_flatten, List.map_map]
      apply congrArg List.sum
      apply List.map_congr_left
      intro t ht
      exact hterm t ht

 theorem constant_word_iterated (O : Set E) (hO : IsOpen O)
    (u : E → ℂ) (hu : ContDiffOn ℝ (⊤ : ℕ∞) u O)
    (n : ℕ) (v : Fin n → E) (x : E) (hx : x ∈ O) :
    constantDirectionWord (List.ofFn v) u x = iteratedFDeriv ℝ n u x v := by
  induction n generalizing x with
  | zero => simp [constantDirectionWord, directionalWord]
  | succ n ih =>
    rw [((hu x hx).contDiffAt (hO.mem_nhds hx)).differentiableAt_iteratedFDeriv
      (m := n) (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n)) |>.iteratedFDeriv_succ_apply_left']
    have he : (fun y => constantDirectionWord (List.ofFn (Fin.tail v)) u y) =ᶠ[𝓝 x]
        (fun y => iteratedFDeriv ℝ n u y (Fin.tail v)) :=
      Filter.Eventually.mono (hO.mem_nhds hx) (fun y hy => ih (Fin.tail v) y hy)
    simp only [List.ofFn_succ, constantDirectionWord, directionalWord]
    change fderiv ℝ (fun y => constantDirectionWord (List.ofFn (Fin.tail v)) u y) x (v 0) = _
    rw [he.fderiv_eq]

end FieldExpansion

section WordAlgebra
open RightFrame.PullbackWords
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 theorem directional_map {A B : Type*} (fields : B → E → E)
    (f : A → B) (w : List A) (u : E → ℂ) :
    directionalWord fields (w.map f) u = directionalWord (fun a => fields (f a)) w u := by
  induction w with
  | nil => rfl
  | cons a w ih => simp only [List.map_cons, directionalWord, ih]

end WordAlgebra

end DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualWordSeminorm

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.RightWordOperators
section







noncomputable section
open scoped Classical NumberField Topology ContDiff
namespace DedekindZetaZeroFree.SharedSource
open KPGlobalResidualConstruction KPContSectorSmoothFramesSupport
open KPContActualCommonDiskRightHolomorphy
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.NativeWordAction renaming actual_eq_word → actual_eq_word
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.NativeWordAction renaming native_word_smooth → native_word_smooth
open _root_.DedekindZetaZeroFree.KPMsClearedTruncationL2.NativeStageJets renaming rightWord_continuous_of_chart_smooth → rightWord_continuous_of_chart_smooth
open _root_.DedekindZetaZeroFree.KPMsClearedTruncationL2.NativeStageJets renaming rightWord_level → rightWord_level
open _root_.DedekindZetaZeroFree.KPMsClearedTruncationL2.NativeStageJets renaming word_add → word_add
open _root_.DedekindZetaZeroFree.KPMsClearedTruncationL2.NativeStageJets renaming word_smul → word_smul
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}

theorem sectionLift_smooth
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (u : smoothSections F ζ hζ U R P H) :
    KPLiteralRaw.Smooth F ζ hζ (lift F ζ hζ U R P H u.val) :=
  ⟨ActualSectionLift.lift_continuous F ζ hζ U R P H u,
    ActualSectionLift.lift_arch_smooth F ζ hζ U R P H u,
    ActualSectionLift.nativeLevel F ζ hζ U,
    ActualSectionLift.lift_native_level F ζ hζ U R P H u.val⟩

theorem actualRightWord_smooth (u : KPLiteralRaw.Functions F ζ hζ)
    (hu : KPLiteralRaw.Smooth F ζ hζ u)
    (w : List (Fin (KPContActualSphericalRightFieldIdentification.groupDimension F))) :
    KPLiteralRaw.Smooth F ζ hζ
      (KPContActualSphericalRightFieldIdentification.actualRightWord F ζ hζ w u) := by
  obtain ⟨U, hU⟩ := hu.2.2
  obtain ⟨O, hOo, hb, hOD, hμ, hmaps, hprod, hthick, hcomm⟩ :=
    KPLiteralChamber.JointProfile.ArchChartProduct.actual_archChart_product F ζ hζ
  refine ⟨?_, native_word_smooth F ζ hζ u hu.2.1 w, U, ?_⟩
  · rw [actual_eq_word]
    exact rightWord_continuous_of_chart_smooth F ζ hζ U u hu.2.1
      (fun g a => hU g a.val a.property) _
  · intro g a ha
    rw [actual_eq_word]
    exact rightWord_level F ζ hζ u a (fun x => hcomm U a ha x)
      (fun g => hU g a ha) _ g

theorem actualRightWord_add (u v : KPLiteralRaw.Functions F ζ hζ)
    (hu : KPLiteralRaw.Smooth F ζ hζ u) (hv : KPLiteralRaw.Smooth F ζ hζ v)
    (w : List (Fin (KPContActualSphericalRightFieldIdentification.groupDimension F))) :
    KPContActualSphericalRightFieldIdentification.actualRightWord F ζ hζ w (u + v) =
      KPContActualSphericalRightFieldIdentification.actualRightWord F ζ hζ w u +
      KPContActualSphericalRightFieldIdentification.actualRightWord F ζ hζ w v := by
  simp_rw [actual_eq_word]
  exact word_add F ζ hζ u v hu.2.1 hv.2.1 _

theorem actualRightWord_smul (c : ℂ) (u : KPLiteralRaw.Functions F ζ hζ)
    (hu : KPLiteralRaw.Smooth F ζ hζ u)
    (w : List (Fin (KPContActualSphericalRightFieldIdentification.groupDimension F))) :
    KPContActualSphericalRightFieldIdentification.actualRightWord F ζ hζ w (c • u) =
      c • KPContActualSphericalRightFieldIdentification.actualRightWord F ζ hζ w u := by
  simp_rw [actual_eq_word]
  exact word_smul F ζ hζ c u hu.2.1 _

end DedekindZetaZeroFree.SharedSource

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.RightWordFiniteSums
section







noncomputable section
open scoped Classical NumberField Topology BigOperators
namespace DedekindZetaZeroFree.SharedSource
open _root_.DedekindZetaZeroFree.KPLiteralPeriod.SpanAutomorphy renaming smooth_zero → smooth_zero
open _root_.DedekindZetaZeroFree.KPLiteralPeriod.SpanAutomorphy renaming smooth_add → smooth_add
open _root_.DedekindZetaZeroFree.KPLiteralPeriod.SpanAutomorphy renaming smooth_smul → smooth_smul
open _root_.DedekindZetaZeroFree.KPLiteralPeriod.SpanAutomorphy renaming finite_level_exists → finite_level_exists
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}

theorem nativeSmooth_finset_sum {ι : Type*} (I : Finset ι)
    (u : ι → KPLiteralRaw.Functions F ζ hζ)
    (hu : ∀ i ∈ I, KPLiteralRaw.Smooth F ζ hζ (u i)) :
    KPLiteralRaw.Smooth F ζ hζ (∑ i ∈ I, u i) := by
  obtain ⟨U⟩ := finite_level_exists F ζ hζ
  induction I using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using smooth_zero F ζ hζ U
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi]
    exact smooth_add F ζ hζ _ _ (hu i (Finset.mem_insert_self i I))
      (ih (fun j hj => hu j (Finset.mem_insert_of_mem hj)))

theorem actualRightWord_finset_sum {ι : Type*} (I : Finset ι)
    (u : ι → KPLiteralRaw.Functions F ζ hζ)
    (hu : ∀ i ∈ I, KPLiteralRaw.Smooth F ζ hζ (u i))
    (w : List (Fin (KPContActualSphericalRightFieldIdentification.groupDimension F))) :
    KPContActualSphericalRightFieldIdentification.actualRightWord F ζ hζ w (∑ i ∈ I, u i) =
      ∑ i ∈ I, KPContActualSphericalRightFieldIdentification.actualRightWord F ζ hζ w (u i) := by
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    induction w with
    | nil => rfl
    | cons i w ih =>
      simp only [KPContActualSphericalRightFieldIdentification.actualRightWord, ih]
      funext g
      exact deriv_const _ _
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      actualRightWord_add _ _ (hu i (Finset.mem_insert_self i I))
        (nativeSmooth_finset_sum I u (fun j hj => hu j (Finset.mem_insert_of_mem hj))),
      ih (fun j hj => hu j (Finset.mem_insert_of_mem hj))]

end DedekindZetaZeroFree.SharedSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.ChamberCasimir
section









noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
open scoped Classical Matrix.Norms.Elementwise Topology ContDiff
namespace DedekindZetaZeroFree.KPMsSameContinuationGreen.CanonicalNativeChamberCasimir
open RepresentationTheory.KPSmoothCoreCasimirEnergy.InfinitesimalAction KPSmoothActualFlowData

private theorem pauli_native_matrix (j : Fin 3) :
    noncompactMatrix j = (Real.sqrt 2)⁻¹ •
      (![basisMatrix 0, basisMatrix 2 + basisMatrix 4, basisMatrix 3 - basisMatrix 5] j) ∧
    compactMatrix j = (Real.sqrt 2)⁻¹ •
      (![basisMatrix 1, basisMatrix 3 + basisMatrix 5, -basisMatrix 2 + basisMatrix 4] j) := by
  fin_cases j <;> constructor <;> ext i k <;> fin_cases i <;> fin_cases k <;>
    simp [noncompactMatrix, compactMatrix, basisMatrix, sl2Matrix, Complex.real_smul] <;>
    ring_nf <;> simp [Complex.I_sq]

private theorem quadratic_contraction
    (Q : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℂ)
    (g : Matrix (Fin 2) (Fin 2) ℂ) :
    (∑ j : Fin 3, Q (g * noncompactMatrix j) (g * noncompactMatrix j)) -
      (∑ j : Fin 3, Q (g * compactMatrix j) (g * compactMatrix j)) =
    (1 / 2 : ℂ) *
      (Q (g * basisMatrix 0) (g * basisMatrix 0) -
       Q (g * basisMatrix 1) (g * basisMatrix 1) +
       2 * (Q (g * basisMatrix 2) (g * basisMatrix 4) +
         Q (g * basisMatrix 4) (g * basisMatrix 2) -
         Q (g * basisMatrix 3) (g * basisMatrix 5) -
         Q (g * basisMatrix 5) (g * basisMatrix 3))) := by
  have hn (j : Fin 3) := (pauli_native_matrix j).1
  have hc (j : Fin 3) := (pauli_native_matrix j).2
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, hn, hc, Matrix.mul_smul,
    Matrix.mul_add, Matrix.mul_sub, Matrix.mul_neg, map_smul, map_add, map_sub,
    map_neg, smul_apply, add_apply, sub_apply, neg_apply,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Complex.real_smul, Complex.ofReal_inv]
  have hs : ((Real.sqrt 2)⁻¹ : ℂ) ^ 2 = (1 / 2 : ℂ) := by
    norm_cast
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  linear_combination (Q (g * basisMatrix 0) (g * basisMatrix 0) -
    Q (g * basisMatrix 1) (g * basisMatrix 1) + 2 *
      (Q (g * basisMatrix 2) (g * basisMatrix 4) + Q (g * basisMatrix 4) (g * basisMatrix 2) -
        Q (g * basisMatrix 3) (g * basisMatrix 5) - Q (g * basisMatrix 5) (g * basisMatrix 3))) * hs

set_option backward.isDefEq.respectTransparency.types false in
open scoped Matrix.Norms.Operator in
private theorem exp_path_hasDeriv_components (g X : Matrix (Fin 2) (Fin 2) ℂ)
    (i j : Fin 2) :
    HasDerivAt (fun t : ℝ => (g * NormedSpace.exp ((t : ℂ) • X)) i j) ((g * X) i j) 0 := by
  letI : @CompleteSpace (Matrix (Fin 2) (Fin 2) ℂ)
      (inferInstance : NormedRing (Matrix (Fin 2) (Fin 2) ℂ)).toUniformSpace := by
    change CompleteSpace (Fin 2 → Fin 2 → ℂ)
    infer_instance
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) X 0
  simp only [Complex.ofReal_zero, RCLike.ofReal_zero, zero_smul,
    NormedSpace.exp_zero, one_mul, RCLike.real_smul_eq_coe_smul (K := ℂ)] at h
  have hh := h.const_mul g
  have hi := (ContinuousLinearMap.proj i : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] Fin 2 → ℂ).hasFDerivAt.comp_hasDerivAt 0 hh
  have hj := (ContinuousLinearMap.proj j : (Fin 2 → ℂ) →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt 0 hi
  exact hj

 theorem exp_path_hasDeriv (g X : Matrix (Fin 2) (Fin 2) ℂ) :
    HasDerivAt (fun t : ℝ => g * NormedSpace.exp ((t : ℂ) • X)) (g * X) 0 :=
  hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => exp_path_hasDeriv_components g X i j

 def matrixRightDerivative (X : Matrix (Fin 2) (Fin 2) ℂ)
    (φ : Matrix (Fin 2) (Fin 2) ℂ → ℂ) (g : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  deriv (fun t : ℝ => φ (g * NormedSpace.exp ((t : ℂ) • X))) 0

 theorem matrixRightDerivative_eq_fderiv
    (X : Matrix (Fin 2) (Fin 2) ℂ) (φ : Matrix (Fin 2) (Fin 2) ℂ → ℂ)
    (g : Matrix (Fin 2) (Fin 2) ℂ) (hφ : DifferentiableAt ℝ φ g) :
    matrixRightDerivative X φ g = fderiv ℝ φ g (g * X) := by
  exact (hφ.hasFDerivAt.comp_hasDerivAt_of_eq 0 (exp_path_hasDeriv g X) (by simp)).deriv

private theorem matrixRightDerivative_twice
    (X Y : Matrix (Fin 2) (Fin 2) ℂ) (φ : Matrix (Fin 2) (Fin 2) ℂ → ℂ)
    {O : Set (Matrix (Fin 2) (Fin 2) ℂ)} (hO : IsOpen O)
    (hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ O) (g : Matrix (Fin 2) (Fin 2) ℂ) (hg : g ∈ O) :
    matrixRightDerivative Y (matrixRightDerivative X φ) g =
      fderiv ℝ (fderiv ℝ φ) g (g * Y) (g * X) +
        fderiv ℝ φ g (g * (Y * X)) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) g :=
    ((hφ.fderiv_of_isOpen hO (m := (⊤ : ℕ∞)) (by simp)).differentiableOn
      (by simp)).differentiableAt (hO.mem_nhds hg)
  let R : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun y => y * X
        map_add' := fun y z => Matrix.add_mul y z X
        map_smul' := fun a y => Matrix.smul_mul a y X }
  have hmul : HasFDerivAt (fun y : Matrix (Fin 2) (Fin 2) ℂ => y * X) R g := R.hasFDerivAt
  have he : matrixRightDerivative X φ =ᶠ[nhds g]
      (fun y : Matrix (Fin 2) (Fin 2) ℂ => fderiv ℝ φ y (y * X)) := by
    filter_upwards [hO.mem_nhds hg] with y hy
    exact matrixRightDerivative_eq_fderiv X φ y
      ((hφ.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hy))
  have hh := hd.hasFDerivAt.clm_apply hmul
  rw [matrixRightDerivative_eq_fderiv Y _ g
    (hh.differentiableAt.congr_of_eventuallyEq he), he.fderiv_eq]
  have hf := congrArg (fun D : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℂ => D (g * Y)) hh.fderiv
  change (fderiv ℝ (fun y => fderiv ℝ φ y (y * X)) g) (g * Y) = _
  apply hf.trans
  change fderiv ℝ φ g ((g * Y) * X) + fderiv ℝ (fderiv ℝ φ) g (g * Y) (g * X) = _
  rw [Matrix.mul_assoc, add_comm]

set_option backward.isDefEq.respectTransparency.types false in
open scoped Matrix.Norms.Operator in
private theorem exp_left_path_hasDeriv_components (g X : Matrix (Fin 2) (Fin 2) ℂ)
    (i j : Fin 2) :
    HasDerivAt (fun t : ℝ => (NormedSpace.exp ((t : ℂ) • X) * g) i j) ((X * g) i j) 0 := by
  letI : @CompleteSpace (Matrix (Fin 2) (Fin 2) ℂ)
      (inferInstance : NormedRing (Matrix (Fin 2) (Fin 2) ℂ)).toUniformSpace := by
    change CompleteSpace (Fin 2 → Fin 2 → ℂ)
    infer_instance
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) X 0
  simp only [Complex.ofReal_zero, RCLike.ofReal_zero, zero_smul,
    NormedSpace.exp_zero, one_mul, RCLike.real_smul_eq_coe_smul (K := ℂ)] at h
  have hh := h.mul_const g
  have hi := (ContinuousLinearMap.proj i : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] Fin 2 → ℂ).hasFDerivAt.comp_hasDerivAt 0 hh
  have hj := (ContinuousLinearMap.proj j : (Fin 2 → ℂ) →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt 0 hi
  exact hj

private theorem exp_left_path_hasDeriv (g X : Matrix (Fin 2) (Fin 2) ℂ) :
    HasDerivAt (fun t : ℝ => NormedSpace.exp ((t : ℂ) • X) * g) (X * g) 0 :=
  hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => exp_left_path_hasDeriv_components g X i j

 def matrixLeftDerivative (X : Matrix (Fin 2) (Fin 2) ℂ)
    (φ : Matrix (Fin 2) (Fin 2) ℂ → ℂ) (g : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  deriv (fun t : ℝ => φ (NormedSpace.exp ((t : ℂ) • X) * g)) 0

private theorem matrixLeftDerivative_eq_fderiv
    (X : Matrix (Fin 2) (Fin 2) ℂ) (φ : Matrix (Fin 2) (Fin 2) ℂ → ℂ)
    (g : Matrix (Fin 2) (Fin 2) ℂ) (hφ : DifferentiableAt ℝ φ g) :
    matrixLeftDerivative X φ g = fderiv ℝ φ g (X * g) := by
  exact (hφ.hasFDerivAt.comp_hasDerivAt_of_eq 0 (exp_left_path_hasDeriv g X) (by simp)).deriv

private theorem matrixLeftDerivative_twice
    (X Y : Matrix (Fin 2) (Fin 2) ℂ) (φ : Matrix (Fin 2) (Fin 2) ℂ → ℂ)
    {O : Set (Matrix (Fin 2) (Fin 2) ℂ)} (hO : IsOpen O)
    (hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ O) (g : Matrix (Fin 2) (Fin 2) ℂ) (hg : g ∈ O) :
    matrixLeftDerivative Y (matrixLeftDerivative X φ) g =
      fderiv ℝ (fderiv ℝ φ) g (Y * g) (X * g) +
        fderiv ℝ φ g ((X * Y) * g) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) g :=
    ((hφ.fderiv_of_isOpen hO (m := (⊤ : ℕ∞)) (by simp)).differentiableOn
      (by simp)).differentiableAt (hO.mem_nhds hg)
  let L : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun y => X * y
        map_add' := fun y z => Matrix.mul_add X y z
        map_smul' := fun a y => Matrix.mul_smul X a y }
  have hmul : HasFDerivAt (fun y : Matrix (Fin 2) (Fin 2) ℂ => X * y) L g := L.hasFDerivAt
  have he : matrixLeftDerivative X φ =ᶠ[nhds g]
      (fun y : Matrix (Fin 2) (Fin 2) ℂ => fderiv ℝ φ y (X * y)) := by
    filter_upwards [hO.mem_nhds hg] with y hy
    exact matrixLeftDerivative_eq_fderiv X φ y
      ((hφ.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hy))
  have hh := hd.hasFDerivAt.clm_apply hmul
  rw [matrixLeftDerivative_eq_fderiv Y _ g
    (hh.differentiableAt.congr_of_eventuallyEq he), he.fderiv_eq]
  have hf := congrArg (fun D : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℂ => D (Y * g)) hh.fderiv
  change (fderiv ℝ (fun y => fderiv ℝ φ y (X * y)) g) (Y * g) = _
  apply hf.trans
  change fderiv ℝ φ g (X * (Y * g)) + fderiv ℝ (fderiv ℝ φ) g (Y * g) (X * g) = _
  rw [← Matrix.mul_assoc, add_comm]

 theorem matrixRightDerivative_smooth
    (X : Matrix (Fin 2) (Fin 2) ℂ) (φ : Matrix (Fin 2) (Fin 2) ℂ → ℂ)
    {O : Set (Matrix (Fin 2) (Fin 2) ℂ)} (hO : IsOpen O)
    (hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ O) :
    ContDiffOn ℝ (⊤ : ℕ∞) (matrixRightDerivative X φ) O := by
  have hm : ContDiff ℝ (⊤ : ℕ∞) (fun y : Matrix (Fin 2) (Fin 2) ℂ => y * X) := by
    change ContDiff ℝ (⊤ : ℕ∞) (fun y : Matrix (Fin 2) (Fin 2) ℂ => fun i j => ∑ k, y i k * X k j)
    fun_prop
  apply ((hφ.fderiv_of_isOpen hO (m := (⊤ : ℕ∞)) (by simp)).clm_apply hm.contDiffOn).congr
  intro g hg
  exact matrixRightDerivative_eq_fderiv X φ g
    ((hφ.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hg))

private theorem matrixLeftDerivative_smooth
    (X : Matrix (Fin 2) (Fin 2) ℂ) (φ : Matrix (Fin 2) (Fin 2) ℂ → ℂ)
    {O : Set (Matrix (Fin 2) (Fin 2) ℂ)} (hO : IsOpen O)
    (hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ O) :
    ContDiffOn ℝ (⊤ : ℕ∞) (matrixLeftDerivative X φ) O := by
  have hm : ContDiff ℝ (⊤ : ℕ∞) (fun y : Matrix (Fin 2) (Fin 2) ℂ => X * y) := by
    change ContDiff ℝ (⊤ : ℕ∞) (fun y : Matrix (Fin 2) (Fin 2) ℂ => fun i j => ∑ k, X i k * y k j)
    fun_prop
  apply ((hφ.fderiv_of_isOpen hO (m := (⊤ : ℕ∞)) (by simp)).clm_apply hm.contDiffOn).congr
  intro g hg
  exact matrixLeftDerivative_eq_fderiv X φ g
    ((hφ.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hg))

private theorem matrix_mixed_left_right
    (X Y : Matrix (Fin 2) (Fin 2) ℂ) (φ : Matrix (Fin 2) (Fin 2) ℂ → ℂ)
    {O : Set (Matrix (Fin 2) (Fin 2) ℂ)} (hO : IsOpen O)
    (hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ O) (g : Matrix (Fin 2) (Fin 2) ℂ) (hg : g ∈ O) :
    matrixLeftDerivative X (matrixRightDerivative Y φ) g =
      matrixRightDerivative Y (matrixLeftDerivative X φ) g := by
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) g :=
    ((hφ.fderiv_of_isOpen hO (m := (⊤ : ℕ∞)) (by simp)).differentiableOn
      (by simp)).differentiableAt (hO.mem_nhds hg)
  let R : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun y => y * Y
        map_add' := fun y z => Matrix.add_mul y z Y
        map_smul' := fun a y => Matrix.smul_mul a y Y }
  let L : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun y => X * y
        map_add' := fun y z => Matrix.mul_add X y z
        map_smul' := fun a y => Matrix.mul_smul X a y }
  have heR : matrixRightDerivative Y φ =ᶠ[nhds g]
      (fun y : Matrix (Fin 2) (Fin 2) ℂ => fderiv ℝ φ y (y * Y)) := by
    filter_upwards [hO.mem_nhds hg] with y hy
    exact matrixRightDerivative_eq_fderiv Y φ y
      ((hφ.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hy))
  have heL : matrixLeftDerivative X φ =ᶠ[nhds g]
      (fun y : Matrix (Fin 2) (Fin 2) ℂ => fderiv ℝ φ y (X * y)) := by
    filter_upwards [hO.mem_nhds hg] with y hy
    exact matrixLeftDerivative_eq_fderiv X φ y
      ((hφ.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hy))
  have hR := hd.hasFDerivAt.clm_apply R.hasFDerivAt
  have hL := hd.hasFDerivAt.clm_apply L.hasFDerivAt
  change HasFDerivAt (fun y : Matrix (Fin 2) (Fin 2) ℂ => fderiv ℝ φ y (y * Y))
    (fderiv ℝ φ g ∘L R + (fderiv ℝ (fderiv ℝ φ) g).flip (g*Y)) g at hR
  change HasFDerivAt (fun y : Matrix (Fin 2) (Fin 2) ℂ => fderiv ℝ φ y (X * y))
    (fderiv ℝ φ g ∘L L + (fderiv ℝ (fderiv ℝ φ) g).flip (X*g)) g at hL
  rw [matrixLeftDerivative_eq_fderiv X _ g
      ((matrixRightDerivative_smooth Y φ hO hφ).differentiableOn (by simp) |>.differentiableAt (hO.mem_nhds hg)),
    matrixRightDerivative_eq_fderiv Y _ g
      ((matrixLeftDerivative_smooth X φ hO hφ).differentiableOn (by simp) |>.differentiableAt (hO.mem_nhds hg)),
    heR.fderiv_eq, heL.fderiv_eq, hR.fderiv, hL.fderiv]
  change fderiv ℝ φ g ((X*g)*Y) + fderiv ℝ (fderiv ℝ φ) g (X*g) (g*Y) =
    fderiv ℝ φ g (X*(g*Y)) + fderiv ℝ (fderiv ℝ φ) g (g*Y) (X*g)
  rw [Matrix.mul_assoc, (hφ.contDiffAt (hO.mem_nhds hg)).isSymmSndFDerivAt (by simp)]

private theorem native_acceleration :
    basisMatrix 0 * basisMatrix 0 - basisMatrix 1 * basisMatrix 1 +
      (2 : ℝ) • (basisMatrix 4 * basisMatrix 2 + basisMatrix 2 * basisMatrix 4 -
        basisMatrix 5 * basisMatrix 3 - basisMatrix 3 * basisMatrix 5) =
          (6 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [basisMatrix, sl2Matrix, Complex.real_smul] <;> ring

private theorem acceleration_contraction
    (L : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℂ) (g : Matrix (Fin 2) (Fin 2) ℂ) :
    (∑ j : Fin 3, L (g * (noncompactMatrix j * noncompactMatrix j))) -
      (∑ j : Fin 3, L (g * (compactMatrix j * compactMatrix j))) =
    (1 / 2 : ℂ) *
      (L (g * (basisMatrix 0 * basisMatrix 0)) - L (g * (basisMatrix 1 * basisMatrix 1)) +
       2 * (L (g * (basisMatrix 4 * basisMatrix 2)) + L (g * (basisMatrix 2 * basisMatrix 4)) -
         L (g * (basisMatrix 5 * basisMatrix 3)) - L (g * (basisMatrix 3 * basisMatrix 5)))) := by
  have hp := RepresentationTheory.KPSmoothCoreCasimirEnergy.CasimirHessian.pauli_square_sum
  have hh := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℂ => L (g * m)) hp
  have hn := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℂ => L (g * m)) native_acceleration
  simp only [Matrix.mul_sub, Matrix.mul_sum, Matrix.mul_add, Matrix.mul_smul, map_sub, map_add,
    map_sum, map_smul, Complex.real_smul, mul_one] at hh hn
  rw [hh]
  have he : L ((3 : ℂ) • g) = (3 : ℂ) * L g := by
    change L ((3 : ℝ) • g) = _
    simp [Complex.real_smul]
  rw [he]
  norm_num only [Complex.ofReal_ofNat] at hn
  linear_combination -((1 / 2 : ℂ) * hn)

 theorem six_flow_pauli_normalization
    (φ : Matrix (Fin 2) (Fin 2) ℂ → ℂ)
    {O : Set (Matrix (Fin 2) (Fin 2) ℂ)} (hO : IsOpen O)
    (hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ O) (g : Matrix (Fin 2) (Fin 2) ℂ) (hg : g ∈ O) :
    -((1 : ℂ) / 4) *
      (matrixRightDerivative (basisMatrix 0) (matrixRightDerivative (basisMatrix 0) φ) g -
       matrixRightDerivative (basisMatrix 1) (matrixRightDerivative (basisMatrix 1) φ) g +
       2 * (matrixRightDerivative (basisMatrix 2) (matrixRightDerivative (basisMatrix 4) φ) g +
         matrixRightDerivative (basisMatrix 4) (matrixRightDerivative (basisMatrix 2) φ) g -
         matrixRightDerivative (basisMatrix 3) (matrixRightDerivative (basisMatrix 5) φ) g -
         matrixRightDerivative (basisMatrix 5) (matrixRightDerivative (basisMatrix 3) φ) g)) =
    -((1 : ℂ) / 2) *
      ((∑ j : Fin 3, matrixRightDerivative (noncompactMatrix j)
        (matrixRightDerivative (noncompactMatrix j) φ) g) -
      (∑ j : Fin 3, matrixRightDerivative (compactMatrix j)
        (matrixRightDerivative (compactMatrix j) φ) g)) := by
  simp_rw [matrixRightDerivative_twice _ _ φ hO hφ g hg]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [show (∑ j : Fin 3, fderiv ℝ (fderiv ℝ φ) g (g * noncompactMatrix j) (g * noncompactMatrix j)) +
      (∑ j : Fin 3, fderiv ℝ φ g (g * (noncompactMatrix j * noncompactMatrix j))) -
      ((∑ j : Fin 3, fderiv ℝ (fderiv ℝ φ) g (g * compactMatrix j) (g * compactMatrix j)) +
        ∑ j : Fin 3, fderiv ℝ φ g (g * (compactMatrix j * compactMatrix j))) =
      ((∑ j : Fin 3, fderiv ℝ (fderiv ℝ φ) g (g * noncompactMatrix j) (g * noncompactMatrix j)) -
        ∑ j : Fin 3, fderiv ℝ (fderiv ℝ φ) g (g * compactMatrix j) (g * compactMatrix j)) +
      ((∑ j : Fin 3, fderiv ℝ φ g (g * (noncompactMatrix j * noncompactMatrix j))) -
        ∑ j : Fin 3, fderiv ℝ φ g (g * (compactMatrix j * compactMatrix j))) by ring]
  rw [quadratic_contraction, acceleration_contraction]
  ring

private theorem native_normalized_induction_casimir
    (s : ℝ) (f : KPCplxPrincipalSeriesCharts.PrincipalSeries s)
    (g : KPCplxCharacterHaar.ComplexGL2) :
    let φ := KPCplxPrincipalSeriesCharts.matrixFunction f.val;
    -((1 : ℂ) / 4) *
      (matrixRightDerivative (basisMatrix 0) (matrixRightDerivative (basisMatrix 0) φ) g.val -
       matrixRightDerivative (basisMatrix 1) (matrixRightDerivative (basisMatrix 1) φ) g.val +
       2 * (matrixRightDerivative (basisMatrix 2) (matrixRightDerivative (basisMatrix 4) φ) g.val +
         matrixRightDerivative (basisMatrix 4) (matrixRightDerivative (basisMatrix 2) φ) g.val -
         matrixRightDerivative (basisMatrix 3) (matrixRightDerivative (basisMatrix 5) φ) g.val -
         matrixRightDerivative (basisMatrix 5) (matrixRightDerivative (basisMatrix 3) φ) g.val)) =
    ((1 - 4 * s^2 : ℝ) : ℂ) * f g := by
  dsimp only
  let O := {m : Matrix (Fin 2) (Fin 2) ℂ | m.det ≠ 0}
  have hO : IsOpen O := by
    apply isOpen_ne.preimage
    fun_prop
  have hf := ((KPCplxPrincipalSeriesCharts.principalSeries_mem_iff s f.val).mp f.property).2
  have hg : g.val ∈ O := Matrix.GeneralLinearGroup.det_ne_zero g
  rw [six_flow_pauli_normalization _ hO hf _ hg]
  have hn (j : Fin 3) :
      matrixRightDerivative (noncompactMatrix j)
        (matrixRightDerivative (noncompactMatrix j) (KPCplxPrincipalSeriesCharts.matrixFunction f.val)) g.val =
      localDerivative s (false,j) (localDerivative s (false,j) f) g := by
    rw [matrixRightDerivative_twice _ _ _ hO hf _ hg]
    exact (RepresentationTheory.KPSmoothCoreCasimirEnergy.CasimirHessian.localDerivative_twice_fderiv s (false,j) f g).symm
  have hc (j : Fin 3) :
      matrixRightDerivative (compactMatrix j)
        (matrixRightDerivative (compactMatrix j) (KPCplxPrincipalSeriesCharts.matrixFunction f.val)) g.val =
      localDerivative s (true,j) (localDerivative s (true,j) f) g := by
    rw [matrixRightDerivative_twice _ _ _ hO hf _ hg]
    exact (RepresentationTheory.KPSmoothCoreCasimirEnergy.CasimirHessian.localDerivative_twice_fderiv s (true,j) f g).symm
  simp_rw [hn, hc]
  have he := congrArg (fun v : KPCplxPrincipalSeriesCharts.PrincipalSeries s => v g)
    (RepresentationTheory.KPSmoothCoreCasimirEnergy.CasimirHessian.normalized_casimir s f)
  simp only [Submodule.coe_sub, Submodule.coe_sum, Pi.sub_apply, Finset.sum_apply,
    SetLike.val_smul, Pi.smul_apply, smul_eq_mul] at he
  rw [he]
  push_cast
  ring

private theorem native_induction_spectral_coordinate
    (x : ℝ) (f : KPCplxPrincipalSeriesCharts.PrincipalSeries (1/6+x))
    (g : KPCplxCharacterHaar.ComplexGL2) :
    let φ := KPCplxPrincipalSeriesCharts.matrixFunction f.val;
    -((1 : ℂ) / 4) *
      (matrixRightDerivative (basisMatrix 0) (matrixRightDerivative (basisMatrix 0) φ) g.val -
       matrixRightDerivative (basisMatrix 1) (matrixRightDerivative (basisMatrix 1) φ) g.val +
       2 * (matrixRightDerivative (basisMatrix 2) (matrixRightDerivative (basisMatrix 4) φ) g.val +
         matrixRightDerivative (basisMatrix 4) (matrixRightDerivative (basisMatrix 2) φ) g.val -
         matrixRightDerivative (basisMatrix 3) (matrixRightDerivative (basisMatrix 5) φ) g.val -
         matrixRightDerivative (basisMatrix 5) (matrixRightDerivative (basisMatrix 3) φ) g.val)) =
    KPContinuation.spectralCoordinate 1 (x : ℂ) * f g := by
  dsimp only
  rw [native_normalized_induction_casimir]
  unfold KPContinuation.spectralCoordinate
  push_cast
  ring

 def rightOmega (φ : Matrix (Fin 2) (Fin 2) ℂ → ℂ) : Matrix (Fin 2) (Fin 2) ℂ → ℂ :=
  fun g => (∑ j : Fin 3, matrixRightDerivative (noncompactMatrix j)
    (matrixRightDerivative (noncompactMatrix j) φ) g) -
    ∑ j : Fin 3, matrixRightDerivative (compactMatrix j)
      (matrixRightDerivative (compactMatrix j) φ) g
 def leftOmega (φ : Matrix (Fin 2) (Fin 2) ℂ → ℂ) : Matrix (Fin 2) (Fin 2) ℂ → ℂ :=
  fun g => (∑ j : Fin 3, matrixLeftDerivative (noncompactMatrix j)
    (matrixLeftDerivative (noncompactMatrix j) φ) g) -
    ∑ j : Fin 3, matrixLeftDerivative (compactMatrix j)
      (matrixLeftDerivative (compactMatrix j) φ) g

 theorem matrix_omega_left_right
    (φ : Matrix (Fin 2) (Fin 2) ℂ → ℂ)
    {O : Set (Matrix (Fin 2) (Fin 2) ℂ)} (hO : IsOpen O)
    (hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ O) (g : KPCplxCharacterHaar.ComplexGL2) (hg : g.val ∈ O) :
    rightOmega φ g.val = leftOmega φ g.val := by
  unfold rightOmega leftOmega
  simp_rw [matrixRightDerivative_twice _ _ φ hO hφ g.val hg,
    matrixLeftDerivative_twice _ _ φ hO hφ g.val hg]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hp := RepresentationTheory.KPSmoothCoreCasimirEnergyHessianCovariance.PauliContraction.pauli_contraction_left_right
    (fderiv ℝ (fderiv ℝ φ) g.val) g
  have haccR : (∑ j : Fin 3, fderiv ℝ φ g.val (g.val * (noncompactMatrix j * noncompactMatrix j))) -
      (∑ j : Fin 3, fderiv ℝ φ g.val (g.val * (compactMatrix j * compactMatrix j))) =
      fderiv ℝ φ g.val ((3 : ℝ) • g.val) := by
    rw [← map_sum, ← map_sum, ← map_sub, ← Matrix.mul_sum, ← Matrix.mul_sum,
      ← Matrix.mul_sub, RepresentationTheory.KPSmoothCoreCasimirEnergy.CasimirHessian.pauli_square_sum,
      Matrix.mul_smul, mul_one]
    rfl
  have haccL : (∑ j : Fin 3, fderiv ℝ φ g.val ((noncompactMatrix j * noncompactMatrix j) * g.val)) -
      (∑ j : Fin 3, fderiv ℝ φ g.val ((compactMatrix j * compactMatrix j) * g.val)) =
      fderiv ℝ φ g.val ((3 : ℝ) • g.val) := by
    rw [← map_sum, ← map_sum, ← map_sub, ← Matrix.sum_mul, ← Matrix.sum_mul,
      ← Matrix.sub_mul, RepresentationTheory.KPSmoothCoreCasimirEnergy.CasimirHessian.pauli_square_sum,
      Matrix.smul_mul, one_mul]
    rfl
  linear_combination hp + haccR - haccL

private theorem matrixRightDerivative_leftOmega
    (X : Matrix (Fin 2) (Fin 2) ℂ) (φ : Matrix (Fin 2) (Fin 2) ℂ → ℂ)
    {O : Set (Matrix (Fin 2) (Fin 2) ℂ)} (hO : IsOpen O)
    (hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ O) (g : Matrix (Fin 2) (Fin 2) ℂ) (hg : g ∈ O) :
    matrixRightDerivative X (leftOmega φ) g =
      (∑ j : Fin 3, matrixRightDerivative X (matrixLeftDerivative (noncompactMatrix j)
        (matrixLeftDerivative (noncompactMatrix j) φ)) g) -
      ∑ j : Fin 3, matrixRightDerivative X (matrixLeftDerivative (compactMatrix j)
        (matrixLeftDerivative (compactMatrix j) φ)) g := by
  have hd (Y : Matrix (Fin 2) (Fin 2) ℂ) :
      HasDerivAt (fun t : ℝ => matrixLeftDerivative Y (matrixLeftDerivative Y φ)
        (g * NormedSpace.exp ((t:ℂ) • X)))
          (matrixRightDerivative X (matrixLeftDerivative Y (matrixLeftDerivative Y φ)) g) 0 := by
    have hs := matrixLeftDerivative_smooth Y _ hO (matrixLeftDerivative_smooth Y φ hO hφ)
    have hdiff := (hs.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hg)
    rw [matrixRightDerivative_eq_fderiv X _ g hdiff]
    exact hdiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 (exp_path_hasDeriv g X) (by simp)
  have he := (HasDerivAt.fun_sum (fun j (_hj : j ∈ Finset.univ) => hd (noncompactMatrix j))).sub
    (HasDerivAt.fun_sum (fun j (_hj : j ∈ Finset.univ) => hd (compactMatrix j)))
  exact he.deriv

private theorem matrix_leftOmega_right_commutes
    (X : Matrix (Fin 2) (Fin 2) ℂ) (φ : Matrix (Fin 2) (Fin 2) ℂ → ℂ)
    {O : Set (Matrix (Fin 2) (Fin 2) ℂ)} (hO : IsOpen O)
    (hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ O) (g : Matrix (Fin 2) (Fin 2) ℂ) (hg : g ∈ O) :
    leftOmega (matrixRightDerivative X φ) g = matrixRightDerivative X (leftOmega φ) g := by
  rw [matrixRightDerivative_leftOmega X φ hO hφ g hg]
  unfold leftOmega
  have he (Y : Matrix (Fin 2) (Fin 2) ℂ) :
      matrixLeftDerivative Y (matrixLeftDerivative Y (matrixRightDerivative X φ)) g =
      matrixRightDerivative X (matrixLeftDerivative Y (matrixLeftDerivative Y φ)) g := by
    have heq : matrixLeftDerivative Y (matrixRightDerivative X φ) =ᶠ[nhds g]
        matrixRightDerivative X (matrixLeftDerivative Y φ) := by
      filter_upwards [hO.mem_nhds hg] with a ha
      exact matrix_mixed_left_right Y X φ hO hφ a ha
    have hds := matrixRightDerivative_smooth X _ hO (matrixLeftDerivative_smooth Y φ hO hφ)
    have hdiff := (hds.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hg)
    have hds' := matrixLeftDerivative_smooth Y _ hO (matrixRightDerivative_smooth X φ hO hφ)
    have hdiff' := (hds'.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hg)
    rw [matrixLeftDerivative_eq_fderiv Y _ g hdiff', heq.fderiv_eq,
      ← matrixLeftDerivative_eq_fderiv Y _ g hdiff]
    exact matrix_mixed_left_right Y X (matrixLeftDerivative Y φ) hO
      (matrixLeftDerivative_smooth Y φ hO hφ) g hg
  simp_rw [he]

private theorem matrix_omega_germ_left_right
    (φ : Matrix (Fin 2) (Fin 2) ℂ → ℂ)
    {O : Set (Matrix (Fin 2) (Fin 2) ℂ)} (hO : IsOpen O)
    (hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ O) (g : KPCplxCharacterHaar.ComplexGL2) (hg : g.val ∈ O) :
    rightOmega φ =ᶠ[nhds g.val] leftOmega φ := by
  have hGL : ∀ᶠ a : Matrix (Fin 2) (Fin 2) ℂ in nhds g.val, a.det ≠ 0 := by
    apply (isOpen_ne.preimage (by fun_prop : Continuous (fun a : Matrix (Fin 2) (Fin 2) ℂ => a.det))).mem_nhds
    exact Matrix.GeneralLinearGroup.det_ne_zero g
  filter_upwards [hO.mem_nhds hg, hGL] with a ha hdet
  exact matrix_omega_left_right φ hO hφ (Matrix.GeneralLinearGroup.mkOfDetNeZero a hdet) ha

 theorem matrix_omega_smooth
    (φ : Matrix (Fin 2) (Fin 2) ℂ → ℂ)
    {O : Set (Matrix (Fin 2) (Fin 2) ℂ)} (hO : IsOpen O)
    (hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ O) : ContDiffOn ℝ (⊤ : ℕ∞) (rightOmega φ) O := by
  apply ContDiffOn.sub <;> apply ContDiffOn.sum <;> intro j hj
  · exact matrixRightDerivative_smooth _ _ hO (matrixRightDerivative_smooth _ φ hO hφ)
  · exact matrixRightDerivative_smooth _ _ hO (matrixRightDerivative_smooth _ φ hO hφ)

private theorem matrix_leftOmega_smooth
    (φ : Matrix (Fin 2) (Fin 2) ℂ → ℂ)
    {O : Set (Matrix (Fin 2) (Fin 2) ℂ)} (hO : IsOpen O)
    (hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ O) : ContDiffOn ℝ (⊤ : ℕ∞) (leftOmega φ) O := by
  apply ContDiffOn.sub <;> apply ContDiffOn.sum <;> intro j hj
  · exact matrixLeftDerivative_smooth _ _ hO (matrixLeftDerivative_smooth _ φ hO hφ)
  · exact matrixLeftDerivative_smooth _ _ hO (matrixLeftDerivative_smooth _ φ hO hφ)

 theorem matrix_omega_right_commutes
    (X : Matrix (Fin 2) (Fin 2) ℂ) (φ : Matrix (Fin 2) (Fin 2) ℂ → ℂ)
    {O : Set (Matrix (Fin 2) (Fin 2) ℂ)} (hO : IsOpen O)
    (hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ O) (g : KPCplxCharacterHaar.ComplexGL2) (hg : g.val ∈ O) :
    rightOmega (matrixRightDerivative X φ) g.val = matrixRightDerivative X (rightOmega φ) g.val := by
  rw [matrix_omega_left_right _ hO (matrixRightDerivative_smooth X φ hO hφ) g hg,
    matrix_leftOmega_right_commutes X φ hO hφ g.val hg,
    matrixRightDerivative_eq_fderiv X _ g.val
      ((matrix_leftOmega_smooth φ hO hφ).differentiableOn (by simp) |>.differentiableAt (hO.mem_nhds hg)),
    matrixRightDerivative_eq_fderiv X _ g.val
      ((matrix_omega_smooth φ hO hφ).differentiableOn (by simp) |>.differentiableAt (hO.mem_nhds hg)),
    (matrix_omega_germ_left_right φ hO hφ g hg).fderiv_eq]

open KPCplxPrincipalSeriesCharts KPCplxCharacterHaar
open KPReferenceChange.StandardComplexImage.FamilyCorrect
private theorem matrix_function_at_GL (f : ComplexGL2 → ℂ) (g : ComplexGL2) :
    matrixFunction f g.val = f g := by
  simp only [matrixFunction]
  rw [dite_eq_left (Matrix.GeneralLinearGroup.det_ne_zero g)]
  congr 1
  exact Units.ext rfl

private theorem matrix_function_derivative (X : Matrix (Fin 2) (Fin 2) ℂ)
    (f : ComplexGL2 → ℂ) (g : ComplexGL2) :
    matrixRightDerivative X (matrixFunction f) g.val =
      deriv (fun t : ℝ => f (g * KPSmoothActualFlowData.matrixExponential ((t : ℂ) • X))) 0 := by
  unfold matrixRightDerivative
  congr 1
  funext t
  exact matrix_function_at_GL f (g * KPSmoothActualFlowData.matrixExponential ((t : ℂ) • X))

private theorem matrix_function_derivative_twice (X Y : Matrix (Fin 2) (Fin 2) ℂ)
    (f : ComplexGL2 → ℂ) (g : ComplexGL2) :
    matrixRightDerivative X (matrixRightDerivative Y (matrixFunction f)) g.val =
      deriv (fun t : ℝ => deriv (fun u : ℝ => f
        ((g * KPSmoothActualFlowData.matrixExponential ((t : ℂ) • X)) *
          KPSmoothActualFlowData.matrixExponential ((u : ℂ) • Y))) 0) 0 := by
  unfold matrixRightDerivative
  congr 1
  funext t
  exact matrix_function_derivative Y f (g * KPSmoothActualFlowData.matrixExponential ((t : ℂ) • X))

 def nativeMatrixCasimir (f : Matrix (Fin 2) (Fin 2) ℂ → ℂ)
    (g : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  -((1 : ℂ) / 4) *
    (matrixRightDerivative (KPSmoothActualFlowData.basisMatrix 0)
      (matrixRightDerivative (KPSmoothActualFlowData.basisMatrix 0) f) g -
     matrixRightDerivative (KPSmoothActualFlowData.basisMatrix 1)
      (matrixRightDerivative (KPSmoothActualFlowData.basisMatrix 1) f) g +
     2 * (matrixRightDerivative (KPSmoothActualFlowData.basisMatrix 2)
      (matrixRightDerivative (KPSmoothActualFlowData.basisMatrix 4) f) g +
      matrixRightDerivative (KPSmoothActualFlowData.basisMatrix 4)
      (matrixRightDerivative (KPSmoothActualFlowData.basisMatrix 2) f) g -
      matrixRightDerivative (KPSmoothActualFlowData.basisMatrix 3)
      (matrixRightDerivative (KPSmoothActualFlowData.basisMatrix 5) f) g -
      matrixRightDerivative (KPSmoothActualFlowData.basisMatrix 5)
      (matrixRightDerivative (KPSmoothActualFlowData.basisMatrix 3) f) g))

private theorem real_twisted_casimir (f : PrincipalSeries positiveParameter)
    (r : ℝ) (g : ComplexGL2) :
    nativeMatrixCasimir (matrixFunction (plusValue f r)) g.val =
      KPContinuation.spectralCoordinate 1 r * plusValue f r g := by
  exact native_induction_spectral_coordinate r
    (show PrincipalSeries (1/6+r) from realTwisted f r) g

open _root_.DedekindZetaZeroFree.KPContHolomorphicKGeneration renaming invDomain → invDomain
open _root_.DedekindZetaZeroFree.KPContHolomorphicKGeneration renaming inv_open → inv_open
open _root_.DedekindZetaZeroFree.KPContHolomorphicKGeneration renaming phase → phase
open _root_.DedekindZetaZeroFree.KPContHolomorphicKGeneration renaming phase_smooth → phase_smooth
open _root_.DedekindZetaZeroFree.KPContHolomorphicKGeneration renaming exponent → exponent
open _root_.DedekindZetaZeroFree.KPContHolomorphicKGeneration renaming atom → KPContHolomorphicKGeneration.atom
open _root_.DedekindZetaZeroFree.KPContHolomorphicKGeneration renaming Separated → Separated
open _root_.DedekindZetaZeroFree.KPContHolomorphicKGeneration renaming separated_smooth → separated_smooth
open _root_.DedekindZetaZeroFree.KPContHolomorphicKGeneration renaming separated_analytic → separated_analytic
open _root_.DedekindZetaZeroFree.KPContHolomorphicKGeneration renaming separated_derivative → separated_derivative
open _root_.DedekindZetaZeroFree.KPContHolomorphicKGeneration renaming direction → direction
open _root_.DedekindZetaZeroFree.KPContHolomorphicKGeneration renaming matrix_eventually_eq → matrix_eventually_eq

private theorem plusValue_separated (f : PrincipalSeries positiveParameter) :
    ∃ H : ℂ → Matrix (Fin 2) (Fin 2) ℂ → ℂ,
      Separated H ∧ ∀ s g, plusValue f s g = H s g.val := by
  let B := matrixFunction (sphericalSection positiveParameter)
  let A := matrixFunction f
  let b := fun m => A m / B m
  have hA := ((principalSeries_mem_iff _ _).mp f.property).2
  have hB := ((principalSeries_mem_iff _ _).mp (sphericalSection positiveParameter).property).2
  have hn : ∀ m ∈ invDomain, B m ≠ 0 := by
    intro m hm
    let g := Matrix.GeneralLinearGroup.mkOfDetNeZero m hm
    change matrixFunction (sphericalSection positiveParameter) g.val ≠ 0
    rw [matrix_function_at_GL, ← KPContHolomorphicKGeneration.complexSpherical_zero]
    exact Complex.exp_ne_zero _
  have hb : ContDiffOn ℝ ∞ b invDomain := by
    dsimp only [b]
    simp only [div_eq_mul_inv]
    exact hA.mul (hB.inv hn)
  refine ⟨KPContHolomorphicKGeneration.atom (fun _ => 1) b,
    Separated.atom _ _ analyticOnNhd_const hb, ?_⟩
  intro s g
  have hlog : (Real.log (height g) : ℂ) = 2 * phase g.val := by
    unfold height phase
    rw [Real.log_pow]
    push_cast
    rfl
  have hbase : B g.val = Complex.exp (exponent 0 * phase g.val) := by
    dsimp only [B]
    rw [matrix_function_at_GL, ← KPContHolomorphicKGeneration.complexSpherical_zero]
    rfl
  have hcoeff : exponent s = s * 2 + exponent 0 := by
    unfold exponent
    ring
  dsimp only [KPContHolomorphicKGeneration.atom, b]
  rw [hcoeff, add_mul, Complex.exp_add, ← hbase]
  dsimp only [A]
  rw [matrix_function_at_GL]
  have hg : B g.val ≠ 0 := hn g.val (Matrix.GeneralLinearGroup.det_ne_zero g)
  unfold plusValue twist
  rw [hlog]
  field_simp

private theorem separated_matrix_derivative {φ : ℂ → Matrix (Fin 2) (Fin 2) ℂ → ℂ}
    {H : ℂ → Matrix (Fin 2) (Fin 2) ℂ → ℂ} (hH : Separated H)
    (he : ∀ s m, m ∈ invDomain → φ s m = H s m) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ H', Separated H' ∧ ∀ s m, m ∈ invDomain →
      matrixRightDerivative X (φ s) m = H' s m := by
  obtain ⟨H',hH',hd⟩ := separated_derivative hH X
  refine ⟨H',hH',?_⟩
  intro s m hm
  have hgerm : φ s =ᶠ[nhds m] H s :=
    Filter.Eventually.mono (inv_open.mem_nhds hm) (fun a ha => he s a ha)
  have hdiff := ((separated_smooth hH s).contDiffAt (inv_open.mem_nhds hm)).differentiableAt (by simp)
  rw [matrixRightDerivative_eq_fderiv X _ m (hdiff.congr_of_eventuallyEq hgerm),
    hgerm.fderiv_eq]
  exact (hd s m hm).symm

private theorem plusValue_matrix_word_separated (f : PrincipalSeries positiveParameter)
    (w : List (Matrix (Fin 2) (Fin 2) ℂ)) :
    ∃ H : ℂ → Matrix (Fin 2) (Fin 2) ℂ → ℂ, Separated H ∧
      ∀ s m, m ∈ invDomain →
        w.foldr matrixRightDerivative (matrixFunction (plusValue f s)) m = H s m := by
  induction w with
  | nil =>
    obtain ⟨H,hH,he⟩ := plusValue_separated f
    refine ⟨H,hH,?_⟩
    intro s m hm
    let g := Matrix.GeneralLinearGroup.mkOfDetNeZero m hm
    exact (matrix_function_at_GL (plusValue f s) g).trans (he s g)
  | cons X w ih =>
    obtain ⟨H,hH,he⟩ := ih
    exact separated_matrix_derivative hH he X

private theorem plusValue_matrix_word_analytic (f : PrincipalSeries positiveParameter)
    (w : List (Matrix (Fin 2) (Fin 2) ℂ)) (g : ComplexGL2) :
    AnalyticOnNhd ℂ (fun s => w.foldr matrixRightDerivative
      (matrixFunction (plusValue f s)) g.val) Set.univ := by
  obtain ⟨H,hH,he⟩ := plusValue_matrix_word_separated f w
  simp_rw [he _ _ (Matrix.GeneralLinearGroup.det_ne_zero g)]
  exact separated_analytic hH _

open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualRaisingLocal renaming entire_of_real → entire_of_real

private theorem complex_twisted_casimir (f : PrincipalSeries positiveParameter)
    (s : ℂ) (g : ComplexGL2) :
    nativeMatrixCasimir (matrixFunction (plusValue f s)) g.val =
      KPContinuation.spectralCoordinate 1 s * plusValue f s g := by
  have hL : AnalyticOnNhd ℂ (fun s => nativeMatrixCasimir (matrixFunction (plusValue f s)) g.val) Set.univ := by
    unfold nativeMatrixCasimir
    have hw (i j : Fin 6) := plusValue_matrix_word_analytic f
      [KPSmoothActualFlowData.basisMatrix i,KPSmoothActualFlowData.basisMatrix j] g
    simp only [List.foldr_cons, List.foldr_nil] at hw
    fun_prop
  have hR : AnalyticOnNhd ℂ (fun s => KPContinuation.spectralCoordinate 1 s * plusValue f s g) Set.univ := by
    have hspec : AnalyticOnNhd ℂ (KPContinuation.spectralCoordinate 1) Set.univ := by
      unfold KPContinuation.spectralCoordinate
      fun_prop
    have hp : AnalyticOnNhd ℂ (fun s => plusValue f s g) Set.univ := by
      unfold plusValue twist
      exact ((analyticOnNhd_id.mul analyticOnNhd_const).cexp).mul analyticOnNhd_const
    exact hspec.mul hp
  exact congrFun (entire_of_real hL hR (fun r => real_twisted_casimir f r g)) s

open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualRaisingGeometry renaming insertion_commutes_finite → insertion_commutes_finite
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualRaisingGeometry renaming update_mul_single → update_mul_single
open KPSmoothActualFlowData

 theorem native_flow_single (F : Type) [Field F] [NumberField F]
    (w : NumberField.InfinitePlace F) (j : Fin 6) (t : ℝ) :
    flow F (w,j) t = Function.update (fun _ => (1 : Matrix.ProjGenLinGroup (Fin 2) ℂ)) w
      (Matrix.ProjGenLinGroup.mk (matrixExponential ((t : ℂ) • basisMatrix j))) := by
  funext v
  unfold flow exponential
  have hM : sl2Matrix (fun k => if (v,k) = (w,j) then t else 0) =
      if v = w then (t : ℂ) • basisMatrix j else 0 := by
    by_cases hv : v = w
    · subst v
      fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;>
        simp [sl2Matrix, basisMatrix, mul_comm]
    · ext a b
      fin_cases a <;> fin_cases b <;> simp [sl2Matrix, hv]
  rw [hM]
  by_cases hv : v = w
  · subst v; simp
  · simp [hv, matrixExponential]

private theorem native_slice_derivative
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (w : NumberField.InfinitePlace F) (j : Fin 6) (a : GInfinity F)
    (c : KPGlobalTorusFunctionData.finitePart F ζ hζ)
    (h : KPGlobalTorusFunctionData.G F ζ hζ → ℂ) (f : ComplexGL2 → ℂ)
    (hf : ∀ g, h (archimedeanInsertion F ζ hζ
      (Function.update a w (Matrix.ProjGenLinGroup.mk g)) * c.val) = f g)
    (g : ComplexGL2) :
    KPMsGreenFlux.rightDerivative F ζ hζ w j h
      (archimedeanInsertion F ζ hζ
        (Function.update a w (Matrix.ProjGenLinGroup.mk g)) * c.val) =
      matrixRightDerivative (basisMatrix j) (matrixFunction f) g.val := by
  rw [matrix_function_derivative]
  unfold KPMsGreenFlux.rightDerivative
  congr 1
  funext t
  rw [native_flow_single]
  let e := Matrix.ProjGenLinGroup.mk (matrixExponential ((t : ℂ) • basisMatrix j))
  have hc := insertion_commutes_finite F ζ hζ (Function.update (fun _ => 1) w e) c
  have hm := (archimedean_insertion_properties F ζ hζ).2.1
  rw [mul_assoc, hc.eq.symm, ← mul_assoc, ← hm, update_mul_single, ← map_mul]
  exact hf _

private theorem native_slice_twice
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (w : NumberField.InfinitePlace F) (i j : Fin 6) (a : GInfinity F)
    (c : KPGlobalTorusFunctionData.finitePart F ζ hζ)
    (h : KPGlobalTorusFunctionData.G F ζ hζ → ℂ) (f : ComplexGL2 → ℂ)
    (hf : ∀ g, h (archimedeanInsertion F ζ hζ
      (Function.update a w (Matrix.ProjGenLinGroup.mk g)) * c.val) = f g)
    (g : ComplexGL2) :
    KPMsGreenFlux.rightDerivative F ζ hζ w i
      (KPMsGreenFlux.rightDerivative F ζ hζ w j h)
      (archimedeanInsertion F ζ hζ
        (Function.update a w (Matrix.ProjGenLinGroup.mk g)) * c.val) =
      matrixRightDerivative (basisMatrix i)
        (matrixRightDerivative (basisMatrix j) (matrixFunction f)) g.val := by
  rw [matrix_function_derivative_twice]
  unfold KPMsGreenFlux.rightDerivative
  congr 1
  funext t
  rw [native_flow_single]
  let e := Matrix.ProjGenLinGroup.mk (matrixExponential ((t : ℂ) • basisMatrix i))
  have hc := insertion_commutes_finite F ζ hζ (Function.update (fun _ => 1) w e) c
  have hm := (archimedean_insertion_properties F ζ hζ).2.1
  rw [mul_assoc, hc.eq.symm, ← mul_assoc, ← hm, update_mul_single, ← map_mul]
  exact (native_slice_derivative F ζ hζ w j a c h f hf
    (g * matrixExponential ((t : ℂ) • basisMatrix i))).trans
      (matrix_function_derivative _ f _)

private theorem matrix_derivative_sum {ι : Type*} [Fintype ι]
    (X : Matrix (Fin 2) (Fin 2) ℂ)
    (f : ι → Matrix (Fin 2) (Fin 2) ℂ → ℂ)
    {O : Set (Matrix (Fin 2) (Fin 2) ℂ)} (hO : IsOpen O)
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) O)
    (g : Matrix (Fin 2) (Fin 2) ℂ) (hg : g ∈ O) :
    matrixRightDerivative X (fun a => ∑ i, f i a) g =
      ∑ i, matrixRightDerivative X (f i) g := by
  rw [matrixRightDerivative_eq_fderiv X _ g
    (((ContDiffOn.sum (fun i _ => hf i)).contDiffAt (hO.mem_nhds hg)).differentiableAt (by simp))]
  have hd (i : ι) := ((hf i).contDiffAt (hO.mem_nhds hg)).differentiableAt (by simp)
  have hs : HasFDerivAt (fun a => ∑ i, f i a) (∑ i, fderiv ℝ (f i) g) g :=
    HasFDerivAt.fun_sum (fun i _ => (hd i).hasFDerivAt)
  rw [hs.fderiv]
  simp only [sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact (matrixRightDerivative_eq_fderiv X _ g (hd i)).symm

private theorem matrix_derivative_const_mul (X : Matrix (Fin 2) (Fin 2) ℂ)
    (c : ℂ) (f : Matrix (Fin 2) (Fin 2) ℂ → ℂ) :
    matrixRightDerivative X (fun a => c * f a) = fun a => c * matrixRightDerivative X f a := by
  funext a
  exact deriv_const_mul_field c

private theorem matrix_casimir_sum {ι : Type*} [Fintype ι]
    (f : ι → Matrix (Fin 2) (Fin 2) ℂ → ℂ)
    {O : Set (Matrix (Fin 2) (Fin 2) ℂ)} (hO : IsOpen O)
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) O)
    (g : Matrix (Fin 2) (Fin 2) ℂ) (hg : g ∈ O) :
    nativeMatrixCasimir (fun a => ∑ i, f i a) g = ∑ i, nativeMatrixCasimir (f i) g := by
  have hh (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
      matrixRightDerivative X (matrixRightDerivative Y (fun a => ∑ i, f i a)) g =
        ∑ i, matrixRightDerivative X (matrixRightDerivative Y (f i)) g := by
    have hs : matrixRightDerivative Y (fun a => ∑ i, f i a) =ᶠ[nhds g]
        (fun a => ∑ i, matrixRightDerivative Y (f i) a) := by
      filter_upwards [hO.mem_nhds hg] with a ha
      exact matrix_derivative_sum Y f hO hf a ha
    have hsum : ContDiffOn ℝ ∞ (fun a => ∑ i, f i a) O := ContDiffOn.sum (fun i _ => hf i)
    have hA := matrixRightDerivative_smooth Y _ hO hsum
    have hB : ContDiffOn ℝ ∞ (fun a => ∑ i, matrixRightDerivative Y (f i) a) O :=
      ContDiffOn.sum (fun i _ => matrixRightDerivative_smooth Y _ hO (hf i))
    rw [matrixRightDerivative_eq_fderiv X _ g
      ((hA.contDiffAt (hO.mem_nhds hg)).differentiableAt (by simp)), hs.fderiv_eq,
      ← matrixRightDerivative_eq_fderiv X _ g
        ((hB.contDiffAt (hO.mem_nhds hg)).differentiableAt (by simp))]
    exact matrix_derivative_sum X _ hO
      (fun i => matrixRightDerivative_smooth Y _ hO (hf i)) g hg
  unfold nativeMatrixCasimir
  simp only [hh]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_add_distrib, Finset.mul_sum]

private theorem matrix_casimir_const_mul (c : ℂ) (f : Matrix (Fin 2) (Fin 2) ℂ → ℂ)
    (g : Matrix (Fin 2) (Fin 2) ℂ) :
    nativeMatrixCasimir (fun a => c * f a) g = c * nativeMatrixCasimir f g := by
  unfold nativeMatrixCasimir
  simp_rw [matrix_derivative_const_mul]
  ring

private theorem matrixFunction_sum {ι : Type*} [Fintype ι] (f : ι → ComplexGL2 → ℂ) :
    matrixFunction (fun g => ∑ i, f i g) = fun m => ∑ i, matrixFunction (f i) m := by
  funext m
  unfold matrixFunction
  split_ifs <;> simp

private theorem matrixFunction_const_mul (c : ℂ) (f : ComplexGL2 → ℂ) :
    matrixFunction (fun g => c * f g) = fun m => c * matrixFunction f m := by
  funext m
  unfold matrixFunction
  split_ifs <;> simp

private theorem plusValue_matrix_smooth (f : PrincipalSeries positiveParameter) (s : ℂ) :
    ContDiffOn ℝ ∞ (matrixFunction (plusValue f s)) invDomain := by
  obtain ⟨H,hH,he⟩ := plusValue_separated f
  apply (separated_smooth hH s).congr
  intro m hm
  let g := Matrix.GeneralLinearGroup.mkOfDetNeZero m hm
  exact (matrix_function_at_GL (plusValue f s) g).trans (he s g)

private theorem native_flat_slot_casimir
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (t : KPMsRationalCompactCrossPairing.Vplus F ζ hζ (KPContFlatSourceRecipe.D F ζ hζ))
    (s : ℂ) (w : NumberField.InfinitePlace F)
    (a : NumberField.InfinitePlace F → ComplexGL2)
    (c : KPGlobalTorusFunctionData.finitePart F ζ hζ) :
    let h := (KPContFlatSourceRecipe.flatR F ζ hζ s t).val;
    let g := archimedeanInsertion F ζ hζ (fun v => Matrix.ProjGenLinGroup.mk (a v)) * c.val;
    -((1 : ℂ) / 4) *
      (KPMsGreenFlux.rightDerivative F ζ hζ w 0 (KPMsGreenFlux.rightDerivative F ζ hζ w 0 h) g -
       KPMsGreenFlux.rightDerivative F ζ hζ w 1 (KPMsGreenFlux.rightDerivative F ζ hζ w 1 h) g +
       2 * (KPMsGreenFlux.rightDerivative F ζ hζ w 2 (KPMsGreenFlux.rightDerivative F ζ hζ w 4 h) g +
        KPMsGreenFlux.rightDerivative F ζ hζ w 4 (KPMsGreenFlux.rightDerivative F ζ hζ w 2 h) g -
        KPMsGreenFlux.rightDerivative F ζ hζ w 3 (KPMsGreenFlux.rightDerivative F ζ hζ w 5 h) g -
        KPMsGreenFlux.rightDerivative F ζ hζ w 5 (KPMsGreenFlux.rightDerivative F ζ hζ w 3 h) g)) =
      KPContinuation.spectralCoordinate 1 s * h g := by
  obtain ⟨U,n,v,f,_,_,he⟩ := KPGlobalResidualConstruction.ActualRaisingGeometry.actual_source_flat_finite_pure_core F ζ hζ t
  let h := (KPContFlatSourceRecipe.flatR F ζ hζ s t).val
  let A : GInfinity F := fun u => Matrix.ProjGenLinGroup.mk (a u)
  let d : Fin n → ℂ := fun j => (KPContFlatSourceRecipe.flatR F ζ hζ s (v j).val).val c.val *
    ∏ u ∈ Finset.univ.erase w, plusValue (f j u) s (a u)
  let ψ : ComplexGL2 → ℂ := fun g => ∑ j, d j * plusValue (f j w) s g
  have hs : ∀ g : ComplexGL2,
      h (archimedeanInsertion F ζ hζ (Function.update A w (Matrix.ProjGenLinGroup.mk g)) * c.val) = ψ g := by
    intro g
    have hupdate : Function.update A w (Matrix.ProjGenLinGroup.mk g) =
        fun u => Matrix.ProjGenLinGroup.mk ((Function.update a w g) u) := by
      funext u
      by_cases hu : u = w <;> simp [A,hu]
    rw [hupdate]
    change (KPContFlatSourceRecipe.flatR F ζ hζ s t).val _ = _
    rw [he]
    apply Finset.sum_congr rfl
    intro j _
    have htw (u : NumberField.InfinitePlace F) (g : ComplexGL2) :
        Complex.exp (s * (KPContFlatLogNormSmooth.complexMatrixLogNorm g.val : ℂ)) * f j u g =
          plusValue (f j u) s g := rfl
    simp_rw [htw]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w)]
    simp only [Function.update_self]
    have herase : (∏ u ∈ Finset.univ.erase w, plusValue (f j u) s ((Function.update a w g) u)) =
        ∏ u ∈ Finset.univ.erase w, plusValue (f j u) s (a u) := by
      apply Finset.prod_congr rfl
      intro u hu
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hu)]
    rw [herase]
    dsimp only [ψ,d]
    ring
  have hA : Function.update A w (Matrix.ProjGenLinGroup.mk (a w)) = A := by
    exact Function.update_eq_self w A
  have hh (i j : Fin 6) : KPMsGreenFlux.rightDerivative F ζ hζ w i
      (KPMsGreenFlux.rightDerivative F ζ hζ w j h)
      (archimedeanInsertion F ζ hζ A * c.val) =
      matrixRightDerivative (basisMatrix i) (matrixRightDerivative (basisMatrix j) (matrixFunction ψ)) (a w).val := by
    simpa only [hA] using native_slice_twice F ζ hζ w i j A c h ψ hs (a w)
  dsimp only
  change -((1 : ℂ)/4) *
    (KPMsGreenFlux.rightDerivative F ζ hζ w 0 (KPMsGreenFlux.rightDerivative F ζ hζ w 0 h) (archimedeanInsertion F ζ hζ A * c.val) -
     KPMsGreenFlux.rightDerivative F ζ hζ w 1 (KPMsGreenFlux.rightDerivative F ζ hζ w 1 h) (archimedeanInsertion F ζ hζ A * c.val) +
     2 * (KPMsGreenFlux.rightDerivative F ζ hζ w 2 (KPMsGreenFlux.rightDerivative F ζ hζ w 4 h) (archimedeanInsertion F ζ hζ A * c.val) +
      KPMsGreenFlux.rightDerivative F ζ hζ w 4 (KPMsGreenFlux.rightDerivative F ζ hζ w 2 h) (archimedeanInsertion F ζ hζ A * c.val) -
      KPMsGreenFlux.rightDerivative F ζ hζ w 3 (KPMsGreenFlux.rightDerivative F ζ hζ w 5 h) (archimedeanInsertion F ζ hζ A * c.val) -
      KPMsGreenFlux.rightDerivative F ζ hζ w 5 (KPMsGreenFlux.rightDerivative F ζ hζ w 3 h) (archimedeanInsertion F ζ hζ A * c.val))) = _
  simp_rw [hh]
  change nativeMatrixCasimir (matrixFunction ψ) (a w).val = _
  have hψ : matrixFunction ψ = fun m => ∑ j, d j * matrixFunction (plusValue (f j w) s) m := by
    dsimp only [ψ]
    rw [matrixFunction_sum]
    simp_rw [matrixFunction_const_mul]
  rw [hψ, matrix_casimir_sum _ inv_open
    (fun j => contDiffOn_const.mul (plusValue_matrix_smooth (f j w) s)) _
      (Matrix.GeneralLinearGroup.det_ne_zero (a w))]
  simp_rw [matrix_casimir_const_mul, complex_twisted_casimir]
  have hval := hs (a w)
  rw [hA] at hval
  change _ = KPContinuation.spectralCoordinate 1 s * h (archimedeanInsertion F ζ hζ A * c.val)
  rw [hval]
  dsimp only [ψ]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem actual_finite_pgl_factorization
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (g : KPGlobalTorusFunctionData.G F ζ hζ) :
    ∃ (a : NumberField.InfinitePlace F → ComplexGL2)
      (c : KPGlobalTorusFunctionData.finitePart F ζ hζ),
      g = archimedeanInsertion F ζ hζ (fun w => Matrix.ProjGenLinGroup.mk (a w)) * c.val := by
  obtain ⟨e,he,_⟩ := PGLComplex.AdelicSlicesRaw.actualArchFiniteSplitting F ζ hζ
  let p := e.symm g
  let a : NumberField.InfinitePlace F → ComplexGL2 := fun w => (p.1 w).out
  have hc : p.2.val ∈ KPGlobalTorusFunctionData.finitePart F ζ hζ := by
    obtain ⟨x,hx,hxe⟩ := p.2.property
    refine Subgroup.mem_map.mpr ⟨x,?_,hxe⟩
    apply Subgroup.mem_iInf.mpr
    intro w
    exact hx w
  refine ⟨a,⟨p.2.val,hc⟩,?_⟩
  have ha : (fun w => Matrix.ProjGenLinGroup.mk (a w)) = p.1 := by
    funext w
    exact Quotient.out_eq _
  rw [ha]
  exact (e.apply_symm_apply g).symm.trans (he p.1 p.2)

 theorem native_flat_casimir
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (t : KPMsRationalCompactCrossPairing.Vplus F ζ hζ (KPContFlatSourceRecipe.D F ζ hζ))
    (s : ℂ) (g : KPGlobalTorusFunctionData.G F ζ hζ) :
    KPMsGreenFlux.casimir F ζ hζ (KPContFlatSourceRecipe.flatR F ζ hζ s t).val g =
      KPContinuation.spectralCoordinate (KPCuspLogShape.dimension F : ℤ) s *
        (KPContFlatSourceRecipe.flatR F ζ hζ s t).val g := by
  obtain ⟨a,c,rfl⟩ := actual_finite_pgl_factorization F ζ hζ g
  unfold KPMsGreenFlux.casimir
  simp_rw [native_flat_slot_casimir F ζ hζ t s _ a c]
  rw [Finset.sum_const, nsmul_eq_mul]
  have hd : KPCuspLogShape.dimension F = Fintype.card (NumberField.InfinitePlace F) := by
    change NumberField.InfinitePlace.nrComplexPlaces F = Fintype.card (NumberField.InfinitePlace F)
    exact (KPContFlatArchDiagonalMultiplier.complexDimension_eq F ζ hζ).symm.trans
      (KPContFlatArchDiagonalMultiplier.complexDimension_eq_card F ζ hζ)
  unfold KPContinuation.spectralCoordinate
  rw [hd]
  simp only [Finset.card_univ]
  push_cast
  ring

open KPGlobalResidualConstruction KPContActualSphericalRightFieldIdentification
open RightFrame.PullbackWords
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualWordSeminorm renaming list_expansion → list_expansion
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualWordSeminorm renaming constant_word_iterated → constant_word_iterated
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualWordSeminorm renaming directional_map → directional_map

 theorem native_word_chart_jets
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (w : List (Fin (groupDimension F))) :
    ∃ (m : ℕ) (c : Fin m → ℂ) (j : Fin m → Jet F),
      ∀ u : KPGlobalResidualConstruction.G F ζ hζ → ℂ,
        (∀ g, ContDiffOn ℝ ∞ (fun x => u (g * archChart F ζ hζ x)) (archDomain F)) →
        ∀ g, actualRightWord F ζ hζ w u g =
          ∑ k, c k * iteratedFDeriv ℝ (j k).1
            (fun x => u (g * archChart F ζ hζ x)) (archBase F) (j k).2 := by
  obtain ⟨O,fields,hO,hb,hOD,hfields,hreal⟩ := NativePositiveChart.actual_rightWord_chart_realization F ζ hζ
  obtain ⟨ts,_,hexp⟩ := list_expansion O hO fields hfields w
  let e := Module.finBasis ℝ (ArchCoordinates F)
  let j : Fin ts.length → Jet F := fun k => ⟨(ts.get k).2.length, fun i => e ((ts.get k).2.get i)⟩
  refine ⟨ts.length,fun k => ((ts.get k).1 (archBase F) : ℂ),j,?_⟩
  intro u hu g
  have hf : ContDiffOn ℝ ∞ (fun x => u (g * archChart F ζ hζ x)) O := (hu g).mono hOD
  have hbase : archChart F ζ hζ (archBase F) = 1 := by
    exact KPInterface.ResidueConstruction.Raw.archChart_base F ζ hζ
  have hr := hreal u hu w g (archBase F) hb
  rw [hbase,mul_one] at hr
  rw [hr, hexp _ hf _ hb]
  conv_lhs => rw [← List.ofFn_get ts, List.map_ofFn, List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro k _
  have hlist : directionalWord (fun b _ => e b) (ts.get k).2 =
      constantDirectionWord (List.ofFn (fun i => e ((ts.get k).2.get i))) := by
    rw [show List.ofFn (fun i => e ((ts.get k).2.get i)) = ((ts.get k).2).map e by
      change List.ofFn (e ∘ (ts.get k).2.get) = _
      rw [← List.map_ofFn,List.ofFn_get]]
    unfold constantDirectionWord
    funext u x
    rw [directional_map]
  change ((ts.get k).1 (archBase F)) • _ = _
  rw [hlist, constant_word_iterated O hO _ hf _ _ _ hb]
  rfl

open KPSmoothAutomorphicEvaluation.AmbientApproximation.OrbitSmoothing.Reconstruction.LocalSobolev.Scalar.CoordinateSource
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.NativePositiveChart renaming word_reindex → word_reindex
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.NativePositiveChart renaming rightDerivative → rightDerivative
 def nativeIndex (F : Type) [Field F] [NumberField F] (b : KPSmoothActualFlowData.B F) : Fin (groupDimension F) :=
  (lieEnumeration F).symm ((actualBasisReindex F).symm b)

 theorem native_second_word
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (w : NumberField.InfinitePlace F) (i j : Fin 6)
    (u : KPGlobalResidualConstruction.G F ζ hζ → ℂ) (g : KPGlobalResidualConstruction.G F ζ hζ) :
    actualRightWord F ζ hζ [nativeIndex F (w,i), nativeIndex F (w,j)] u g =
      KPMsGreenFlux.rightDerivative F ζ hζ w i
        (KPMsGreenFlux.rightDerivative F ζ hζ w j u) g := by
  rw [word_reindex]
  simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,nativeIndex,
    Equiv.apply_symm_apply]
  rfl

open KPGlobalResidualConstruction

end DedekindZetaZeroFree.KPMsSameContinuationGreen.CanonicalNativeChamberCasimir

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Torus.CompatibleCharacterAdjustment
section







noncomputable section
open scoped NumberField Classical
open NumberField IsDedekindDomain
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace DedekindZetaZeroFree.EisensteinReferenceSections.FrozenAdjustment
open ProductPolarization
open ProductPolarization.FiniteAdjustmentSupport
variable {F : Type} [Field F] [NumberField F] (A : SArithmeticData F)
local notation "ζ" => A.zeta12
local notation "hζ" => A.primitive_zeta12
open _root_.DedekindZetaZeroFree.ProductPolarization.FiniteAdjustmentSupport renaming local_discrete → local_discrete
open _root_.DedekindZetaZeroFree.ProductPolarization.FiniteAdjustmentSupport renaming local_finite → local_finite
open _root_.DedekindZetaZeroFree.ProductPolarization.FiniteAdjustmentSupport renaming trivialAdjustment → trivialAdjustment
open _root_.DedekindZetaZeroFree.ProductPolarization.FiniteAdjustmentSupport renaming rawProjection_coord → rawProjection_coord
open _root_.DedekindZetaZeroFree.ProductPolarization.FiniteAdjustmentSupport renaming pD_one_center → pD_one_center
open _root_.DedekindZetaZeroFree.KPGlobalProductPolarizationCharacter renaming toRawData → toRawData
open _root_.DedekindZetaZeroFree.KPGlobalProductPolarizationCharacter renaming fromRawAdjustment → fromRawAdjustment

private theorem adjustment_product_frozen (P : CompatibleLocalData F ζ hζ)
    (ψ : ((q : A.Sf) → (P.localData (Sum.inr q.val)).L) →* ℂˣ) :
    ∃ T : FiniteAdjustment F ζ hζ P, T.S = A.Sf ∧
      ∀ x : rawB F ζ hζ P,
        rawProduct F ζ hζ P T x =
          rawProduct F ζ hζ P (trivialAdjustment F ζ hζ P) x *
            ψ (fun q => ⟨localProjection F ζ hζ (Sum.inr q.val)
              (rawCoordinate F ζ hζ P x (Sum.inr q.val)).val,
                (rawCoordinate F ζ hζ P x (Sum.inr q.val)).property⟩) := by
  let S := A.Sf
  let chi (v : KPHilbert.Place F) : (P.localData v).L →* ℂˣ :=
    match v with
    | Sum.inl _ => 1
    | Sum.inr q => if h : q ∈ S then
        ψ.comp (MonoidHom.mulSingle (fun q : S => (P.localData (Sum.inr q.val)).L) ⟨q, h⟩)
      else 1
  letI : ∀ v, DiscreteTopology (LocalD F v) := local_discrete F
  let T : FiniteAdjustment F ζ hζ P := {
    S := S
    chi := fun v => { toMonoidHom := chi v, continuous_toFun := continuous_of_discreteTopology }
    unitary := by
      intro v x
      letI : Finite (LocalD F v) := local_finite F v
      exact ((Units.coeHom ℂ).comp (chi v) |>.isOfFinOrder
        (isOfFinOrder_of_finite x)).norm_eq_one
    complex_unchanged := by intro w; rfl
    outside_unchanged := by intro q hq; ext x; change (chi (Sum.inr q) x : ℂ) = 1; simp [chi, hq] }
  refine ⟨T, rfl, ?_⟩
  intro x
  let c (v : KPHilbert.Place F) := T.chi v
    ⟨localProjection F ζ hζ v (rawCoordinate F ζ hζ P x v).val,
      (rawCoordinate F ζ hζ P x v).property⟩
  have hc : Function.mulSupport c ⊆ (S.image Sum.inr : Finset (KPHilbert.Place F)) := by
    intro v hv
    cases v with
    | inl w => exact (hv rfl).elim
    | inr q =>
      have hq : q ∈ S := by
        by_contra hq
        exact hv (by change chi (Sum.inr q) _ = 1; simp [chi, hq])
      exact Finset.mem_image.mpr ⟨q, hq, rfl⟩
  have hcf : Function.HasFiniteMulSupport c := (S.image Sum.inr).finite_toSet.subset hc
  have hprod : (∏ᶠ v, c v) = ψ (fun q =>
      ⟨localProjection F ζ hζ (Sum.inr q.val)
        (rawCoordinate F ζ hζ P x (Sum.inr q.val)).val,
          (rawCoordinate F ζ hζ P x (Sum.inr q.val)).property⟩) := by
    rw [finprod_eq_prod_of_mulSupport_subset c hc,
      Finset.prod_image (by intro a ha b hb h; exact Sum.inr_injective h)]
    rw [← Finset.prod_coe_sort]
    simp only [c, T, chi, dif_pos (Subtype.property _)]
    change (∏ q : S, ψ (Pi.mulSingle q
      (⟨localProjection F ζ hζ (Sum.inr q.val)
        (rawCoordinate F ζ hζ P x (Sum.inr q.val)).val,
          (rawCoordinate F ζ hζ P x (Sum.inr q.val)).property⟩ :
            (P.localData (Sum.inr q.val)).L))) = _
    rw [← map_prod, Finset.univ_prod_mulSingle]
  have hi := rawProduct_finiteSupport F ζ hζ P (trivialAdjustment F ζ hζ P) x
  change (∏ᶠ v, (P.localData v).lambda (rawCoordinate F ζ hζ P x v) * c v) = _
  have hi' : Function.HasFiniteMulSupport
      (fun v => (P.localData v).lambda (rawCoordinate F ζ hζ P x v)) := by
    simpa [adjustedLocalValue, trivialAdjustment] using hi
  rw [finprod_mul_distrib hi' hcf, hprod]
  congr 1
  simp [rawProduct, adjustedLocalValue, trivialAdjustment]

theorem exists_adjustment
    (hCl : Subsingleton (ClassGroup A.R))
    (P₀ : KPGlobalProductPolarizationCharacter.CompatibleLocalData F ζ hζ)
    (hP : ∀ q ∉ A.Sf, (P₀.localData (Sum.inr q)).L = KPGlobalCubicIdelePairing.U F (Sum.inr q)) :
    ∃ T : KPGlobalProductPolarizationCharacter.FiniteAdjustment F ζ hζ P₀,
      T.S = A.Sf ∧ ∀ (b : KPGlobalProductPolarizationCharacter.B F ζ hζ P₀)
      (r : KPGlobalCenterRationalCharacter.R F ζ hζ), b.val = r.val →
      KPGlobalProductPolarizationCharacter.lambdaB F ζ hζ P₀ T b =
        KPGlobalCenterRationalCharacter.lambdaR F ζ hζ r := by
  let P := toRawData F ζ hζ P₀
  let T₀ := trivialAdjustment F ζ hζ P
  let H := KPGlobalCenterRationalCharacter.R F ζ hζ ⊓ B F ζ hζ P
  let b : H →* B F ζ hζ P := Subgroup.inclusion inf_le_right
  let r : H →* KPGlobalCenterRationalCharacter.R F ζ hζ := Subgroup.inclusion inf_le_left
  let δ : H →* ℂˣ :=
    (KPGlobalCenterRationalCharacter.lambdaR F ζ hζ).toMonoidHom.comp r /
      (lambdaB F ζ hζ P T₀).toMonoidHom.comp b
  let S := A.Sf
  let V := (q : S) → (P.localData (Sum.inr q.val)).L
  let f : H →* V := MonoidHom.pi (fun q =>
    { toFun := fun h => ⟨KPGlobalCubicIdelePairing.classComparison F
        (pD F ζ hζ h.val) (Sum.inr q.val), h.property.2 (Sum.inr q.val)⟩
      map_one' := by apply Subtype.ext; simp
      map_mul' := by intro x y; apply Subtype.ext; simp })
  have hk : f.ker ≤ δ.ker := by
    intro h hh
    have hd : pD F ζ hζ h.val = 1 := by
      apply FrozenTorus.principal_eq_one_of_frozen_coordinates A hCl
      · have hr := h.property.1
        rw [KPGlobalCenterRationalCharacter.R_eq_principal_preimage F ζ hζ] at hr
        exact hr
      · intro q hq
        exact congrArg Subtype.val (congrFun (show f h = 1 from hh) ⟨q,hq⟩)
      · intro q hq
        rw [← hP q hq]
        exact h.property.2 (Sum.inr q)
    have hz := pD_one_center F ζ hζ h.val hd
    let z : KPGlobalCenterRationalCharacter.Z F ζ hζ := ⟨h.val, hz⟩
    have hb : lambdaB F ζ hζ P T₀ (b h) = KPGlobalCenterRationalCharacter.omegaA F ζ hζ z := by
      apply (product_character_values F ζ hζ P T₀
        (lambdaValue F ζ hζ P T₀) (lambdaValue_raw_formula F ζ hζ P T₀)).1 (b h) z rfl
    have hr : KPGlobalCenterRationalCharacter.lambdaR F ζ hζ (r h) =
        KPGlobalCenterRationalCharacter.omegaA F ζ hζ z :=
      KPGlobalCenterRationalCharacter.lambdaR_formula F ζ hζ (r h) 1 z (by simp [z, r])
    change KPGlobalCenterRationalCharacter.lambdaR F ζ hζ (r h) / lambdaB F ζ hζ P T₀ (b h) = 1
    rw [hr, hb, div_self']
  let d : f.range →* ℂˣ := f.rangeRestrict.liftOfSurjective
    f.rangeRestrict_surjective ⟨δ, by simpa using hk⟩
  letI : ∀ v, Finite (LocalD F v) := local_finite F
  obtain ⟨ψ, hψ⟩ := MonoidHom.domRestrict_surjective ℂ f.range d
  have hψf (h : H) : ψ (f h) = δ h := by
    change ψ (f.rangeRestrict h).val = δ h
    have hh := DFunLike.congr_fun hψ (f.rangeRestrict h)
    change ψ (f.rangeRestrict h).val = d (f.rangeRestrict h) at hh
    rw [hh]
    exact MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _
  obtain ⟨T, hTS, hT⟩ := adjustment_product_frozen A P ψ
  have hraw : ∀ (x : rawB F ζ hζ P) (rr : KPGlobalCenterRationalCharacter.R F ζ hζ),
      KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
        (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ x.val) = rr.val.val →
      rawProduct F ζ hζ P T x = KPGlobalCenterRationalCharacter.lambdaR F ζ hζ rr := by
    intro x rr hx
    let bb := rawProjection F ζ hζ P x
    have he : bb.val = rr.val := Subtype.ext hx
    let h : H := ⟨rr.val, rr.property, he ▸ bb.property⟩
    have hc : (fun q : S =>
        (⟨localProjection F ζ hζ (Sum.inr q.val)
          (rawCoordinate F ζ hζ P x (Sum.inr q.val)).val,
            (rawCoordinate F ζ hζ P x (Sum.inr q.val)).property⟩ :
              (P.localData (Sum.inr q.val)).L)) = f h := by
      funext q
      apply Subtype.ext
      change localProjection F ζ hζ (Sum.inr q.val)
        (rawCoordinate F ζ hζ P x (Sum.inr q.val)).val =
          KPGlobalCubicIdelePairing.classComparison F (pD F ζ hζ h.val) (Sum.inr q.val)
      rw [rawProjection_coord]
      change KPGlobalCubicIdelePairing.classComparison F (pD F ζ hζ bb.val) _ = _
      rw [he]
    rw [hT x, hc, hψf]
    have hi : rawProduct F ζ hζ P T₀ x = lambdaB F ζ hζ P T₀ (b h) := by
      symm
      apply lambdaValue_raw_formula
      exact hx
    change rawProduct F ζ hζ P T₀ x = _ at hi
    rw [hi]
    change lambdaB F ζ hζ P T₀ (b h) *
      (KPGlobalCenterRationalCharacter.lambdaR F ζ hζ (r h) / lambdaB F ζ hζ P T₀ (b h)) = _
    rw [mul_comm, div_mul_cancel]
    rfl
  refine ⟨fromRawAdjustment F ζ hζ P₀ T, hTS, ?_⟩
  intro b r hbr
  obtain ⟨x, hx⟩ := KPGlobalProductPolarizationCharacter.B_has_raw_lift F ζ hζ P₀ b
  rw [KPGlobalProductPolarizationCharacter.lambdaB_raw_formula F ζ hζ P₀ _ b x hx]
  exact hraw x r (hx.trans (congrArg Subtype.val hbr))

theorem exists_model (hCl : Subsingleton (ClassGroup A.R)) :
    ∃ P : KPGlobalTorusFiniteStages.CompatibleModelData F ζ hζ,
      P.adjustment.S = A.Sf ∧ ∀ q ∉ A.Sf,
        KPGlobalProductPolarizationCharacter.IsUnramified F ζ hζ q
          (P.localData.localData (Sum.inr q)) := by
  obtain ⟨P, hP⟩ := FrozenChoices.exists_initial A
  obtain ⟨T, hT, hcompat⟩ := exists_adjustment A hCl P
    (fun q hq => (hP q hq).2.1)
  exact ⟨⟨P, T, hcompat⟩, hT, hP⟩

end DedekindZetaZeroFree.EisensteinReferenceSections.FrozenAdjustment

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Torus.CompatibleCharacterFibers
section







noncomputable section
open scoped NumberField Classical
open NumberField IsDedekindDomain
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace DedekindZetaZeroFree.EisensteinReferenceSections.FrozenFibers
open KPGlobalTorusFiniteStages KPGlobalTorusTensorFibers KPLocalStoneVonNeumann
variable {F : Type} [Field F] [NumberField F] (A : SArithmeticData F)
local notation "ζ" => A.zeta12
local notation "hζ" => A.primitive_zeta12

theorem exists_fibers (P : CompatibleModelData F ζ hζ)
    (hS : P.adjustment.S = A.Sf)
    (hP : ∀ q ∉ A.Sf, KPGlobalProductPolarizationCharacter.IsUnramified F ζ hζ q
      (P.localData.localData (Sum.inr q))) :
    ∃ C : LocalFiberData F ζ hζ P, C.exceptional = A.Sf := by
  choose M hM using KPGlobalTorusFiniteStagesLocalSteps.canonical_good_compact_model_exists F ζ hζ
  choose psi hpsi using fun q : HeightOneSpectrum (𝓞 F) =>
    KPGlobalTorusFiniteStagesLocalSteps.adjusted_local_character_exists F ζ hζ
      (Sum.inr q) (P.localData.localData (Sum.inr q)) (P.adjustment.chi (Sum.inr q))
  have hpsi_center : ∀ q
      (b : KPGlobalProductPolarizationCharacter.localPreimage F ζ hζ (Sum.inr q)
        (P.localData.localData (Sum.inr q)).L)
      (z : KPGlobalProductPolarizationCharacter.localCenter F ζ hζ (Sum.inr q)),
      b.val = z.val → psi q b =
        KPGlobalProductPolarizationCharacter.localOmega F ζ hζ (Sum.inr q) z := by
    intro q b z hbz
    rw [hpsi q b]
    exact adjustedLocalValue_preserves_center F ζ hζ P.localData P.adjustment (Sum.inr q) b z hbz
  choose B hB hCB chi hchi hsub hchar using fun q =>
    KPGlobalTorusFiniteStagesLocalSteps.transport_local_polarization_character F ζ hζ
      q (M q) (P.localData.localData (Sum.inr q)) (psi q) (hpsi_center q)
  choose Q hQ hQchar using fun q =>
    polarization_matching_maximal_abelian (M q).heisenberg (B q)
      (hB q) (hCB q) (chi q) (hchi q)
  have hmatched : ∀ q,
      ((Q q).L.comap (M q).heisenberg.π).map
        (KPLocalExceptionalConstruction.actualTorus F ζ hζ q).subtype =
      (KPGlobalProductPolarizationCharacter.localPreimage F ζ hζ (Sum.inr q)
        (P.localData.localData (Sum.inr q)).L).map
        (KPGlobalProductPolarizationCharacter.localTorus F ζ hζ (Sum.inr q)).subtype := by
    intro q
    rw [hQ q]
    exact hsub q
  have hcharacters : ∀ q
      (a : (Q q).L.comap (M q).heisenberg.π)
      (b : KPGlobalProductPolarizationCharacter.localPreimage F ζ hζ (Sum.inr q)
        (P.localData.localData (Sum.inr q)).L),
      a.val.val = b.val.val → (Q q).ωL a = psi q b := by
    intro q a b hab
    let a' : B q := ⟨a.val, (le_of_eq (hQ q)) a.property⟩
    exact (hQchar q a a' rfl).trans (hchar q a' b hab)
  have htrivial : ∀ q ∉ A.Sf, ∀ b : KPGlobalProductPolarizationCharacter.localPreimage
      F ζ hζ (Sum.inr q) (P.localData.localData (Sum.inr q)).L,
      b.val.val ∈ KPAdelicCoverRestrictedProduct.pglCompact F ζ hζ (Sum.inr q) →
        psi q b = 1 := by
    intro q hq b hb
    rw [hpsi q b]
    change KPGlobalProductPolarizationCharacter.adjustedLocalValue F ζ hζ
      P.localData P.adjustment (Sum.inr q) b = 1
    rw [KPGlobalProductPolarizationCharacter.adjustedLocalValue_outside F ζ hζ
      P.localData P.adjustment q (by simpa [hS] using hq)]
    exact (hP q hq).2.2 b hb
  refine ⟨{
    canonical := M
    polarization := Q
    subgroup_matches := hmatched
    character_matches := ?_
    exceptional := A.Sf
    unramified := ?_
    actual_compact := ?_ }, rfl⟩
  · intro q a b hab
    exact (hcharacters q a b hab).trans (hpsi q b)
  · intro q hq
    obtain ⟨ht, hc, hr⟩ := hM q (hP q hq).1
    apply KPGlobalTorusFiniteStagesLocalSteps.unramified_of_local_matching F ζ hζ
      q (M q) (Q q) (P.localData.localData (Sum.inr q)) (psi q)
      (hP q hq).1 (hP q hq).2.1 ⟨ht, hc⟩ hr (hmatched q) (hcharacters q)
    exact htrivial q hq
  · intro q hq
    obtain ⟨ht, hc, _⟩ := hM q (hP q hq).1
    exact ⟨ht, hc⟩

theorem exists_model_fibers (hCl : Subsingleton (ClassGroup A.R)) :
    ∃ (P : CompatibleModelData F ζ hζ) (C : LocalFiberData F ζ hζ P),
      P.adjustment.S = A.Sf ∧ C.exceptional = A.Sf := by
  obtain ⟨P, hS, hP⟩ := FrozenAdjustment.exists_model A hCl
  obtain ⟨C, hC⟩ := exists_fibers A P hS hP
  exact ⟨P, C, hS, hC⟩

end DedekindZetaZeroFree.EisensteinReferenceSections.FrozenFibers

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.ExceptionalTorusSphericalSeed
section








noncomputable section
namespace DedekindZetaZeroFree.ThetaExpansion
open MomentSources NumberField
open scoped Classical NumberField Topology
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

structure InducedSourceSeed (R : PrincipalMellin.ActualRecipe S η) where
  value : Functions R
  induced : KPLiteralRaw.Induced F R.A.zeta12 R.A.primitive_zeta12 0 value
  kfinite : KPLiteralRaw.KFinite F R.A.zeta12 R.A.primitive_zeta12 (fullProductCompact R) value
  level : KPGlobalTorusFunctionData.FiniteLevel F R.A.zeta12 R.A.primitive_zeta12
  level_le : KPGlobalTorusFunctionData.globalLevel F R.A.zeta12 R.A.primitive_zeta12 level ≤ fullProductCompact R
  fixed : ∀ g u, u ∈ KPGlobalTorusFunctionData.globalLevel F R.A.zeta12 R.A.primitive_zeta12 level →
    value (g * u) = value g
  spherical : ∀ (p : KPFinitePlace F), p ∉ R.A.Sf →
    ∀ k : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p),
    k ∈ KPAdelicCoverRestrictedProduct.compact F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) →
    ∀ g, value (g * KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
      (KPAdelicCoverRestrictedProduct.localInjection F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) k)) = value g
  at_one : value 1 ≠ 0

theorem induced_source_seed_exists (R : PrincipalMellin.ActualRecipe S η) (hR : RootAligned R) :
    Nonempty (InducedSourceSeed R) := by
  obtain ⟨P, C, _, hC⟩ := EisensteinReferenceSections.FrozenFibers.exists_model_fibers R.A R.classKilled
  exact ⟨{
    value := EisensteinReferenceSections.RawSource.scalarValue F R.A.zeta12 R.A.primitive_zeta12 P C
    induced := EisensteinReferenceSections.SourceSmooth.scalar_induced F R.A.zeta12 R.A.primitive_zeta12 P C
    kfinite := EisensteinReferenceSections.SourceKFinite.scalar_kfinite R P C
    level := EisensteinReferenceSections.SourceLevels.level F R.A.zeta12 R.A.primitive_zeta12 P C
    level_le := EisensteinReferenceSections.CompactSource.sourceLevel_le R P C
    fixed := EisensteinReferenceSections.SourceLevels.scalar_fixed F R.A.zeta12 R.A.primitive_zeta12 P C
    spherical := EisensteinReferenceSections.CompactSource.scalar_spherical R P C hC
    at_one := by rw [EisensteinReferenceSections.RawSource.scalarValue_one]; exact one_ne_zero }⟩

end DedekindZetaZeroFree.ThetaExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.LocalProducts.CompactChangeAnalyticity
section







noncomputable section
open scoped Classical NumberField Topology
open MeasureTheory ValuativeRel
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option linter.style.haveILetI false
namespace DedekindZetaZeroFree.KPGlobalResidualKernel.IntertwinerRegularization.FactorizationSources.NormalizedCoordinateAnalyticity.CorrectedOutputAnalytic
open KPLocalPrincipalSeries KPLocalExceptionalConstruction KPLocalStoneVonNeumann
open KPRankOneShellRepair KPRankOneShellContinuation ActualOutputAnalytic
open KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue
open ActualCofactor LocalCompactChange
open _root_.DedekindZetaZeroFree.KPGlobalResidualKernel.IntertwinerRegularization.FactorizationSources.NormalizedCoordinateAnalyticity.ActualOutputAnalytic renaming multilinear_coordinate_analytic → multilinear_coordinate_analytic
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue.ActualCofactor renaming actualFiberCoordinates → actualFiberCoordinates

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

theorem finite_corrected_full_right_coordinate_analytic
    (q : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
    (J : IwasawaData S.borel)
    (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
    (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1)
    (φ : compactPicture S.borel P S.iwasawa .plus)
    (g : ActualCover F ζ hζ q) (t : actualTorus F ζ hζ q) :
    AnalyticOnNhd ℂ (fun s =>
      ((transportToSections (LocalField F q) S.borel P S.iwasawa .plus s
        (actualCanonicalContinued F q ζ hζ S P μ hμ .plus s)
        (compactTrivialization S.borel P S.iwasawa .plus s
          (correctedCompact F ζ hζ q S S.iwasawa J P s φ))).val g).val t)
      KPContinuation.spectralDomain := by
  let M (s : ℂ) : compactPicture S.borel P S.iwasawa .plus →ₗ[ℂ] ℂ :=
    { toFun := fun ψ =>
        ((transportToSections (LocalField F q) S.borel P S.iwasawa .plus s
          (actualCanonicalContinued F q ζ hζ S P μ hμ .plus s)
          (compactTrivialization S.borel P S.iwasawa .plus s ψ)).val g).val t
      map_add' := by intro ψ χ; simp only [map_add]; rfl
      map_smul' := by intro c ψ; simp only [map_smul]; rfl }
  let N := correctionSpectrum F ζ hζ q S S.iwasawa J
  let v (r : ℝ) := correctionComponent F ζ hζ q S S.iwasawa J P r φ
  have he (s : ℂ) : M s (correctedCompact F ζ hζ q S S.iwasawa J P s φ) =
      ∑ r ∈ N, Complex.exp (s * (r : ℂ)) * M s (v r) := by
    rw [correctedCompact_expansion, map_sum]
    simp only [map_smul, smul_eq_mul]
    rfl
  have hf : (fun s => M s (correctedCompact F ζ hζ q S S.iwasawa J P s φ)) =
      (fun s => ∑ r ∈ N, Complex.exp (s * (r : ℂ)) * M s (v r)) := funext he
  change AnalyticOnNhd ℂ (fun s => M s (correctedCompact F ζ hζ q S S.iwasawa J P s φ)) _
  rw [hf]
  intro s hs
  apply Finset.analyticAt_fun_sum
  intro r _
  exact (show AnalyticAt ℂ (fun s => Complex.exp (s * (r : ℂ))) s by fun_prop).mul
    (finite_full_right_coordinate_analytic F ζ hζ q S P μ hμ (v r) g t s hs)

variable (P₀ : KPGlobalTorusFiniteStages.CompatibleModelData F ζ hζ)
variable (C₀ : KPGlobalTorusFiniteStages.LocalFiberData F ζ hζ P₀)
variable (E : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) (hE : C₀.exceptional ⊆ E)
variable (J : ∀ q : E, IwasawaData (C₀.canonical q.val).borel)
variable (φfin : ∀ q : E, compactPicture (C₀.canonical q.val).borel (C₀.polarization q.val)
  (C₀.canonical q.val).iwasawa .plus)
variable (gfin : ∀ q : E, ActualCover F ζ hζ q.val)
variable (t : KPGlobalTorusFunctionData.E F ζ hζ)

variable (φarch : {w : NumberField.InfinitePlace F // w.IsComplex} →
  KPComplexIntertwinerParameterMajorant.CompactPicture)
variable (garch : {w : NumberField.InfinitePlace F // w.IsComplex} → KPCplxCharacterHaar.ComplexGL2)

end DedekindZetaZeroFree.KPGlobalResidualKernel.IntertwinerRegularization.FactorizationSources.NormalizedCoordinateAnalyticity.CorrectedOutputAnalytic

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.RationalFibers.AnalyticParameterKernel
section







noncomputable section
open scoped Classical NumberField TensorProduct Topology
open NumberField MeasureTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace DedekindZetaZeroFree.FourierContinuation.FaithfulSource.RepairedInducing
open MomentSources TensorActionSource KPGlobalTorusFiniteStages
open KPLocalPrincipalSeries KPLocalExceptionalConstruction KPLocalStoneVonNeumann
open KPRankOneShellRepair KPRankOneShellContinuation
open KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue
open KPComplexIntertwinerParameterMajorant KPComplexStandardIntertwinerGerm
open KPCplxPrincipalSeriesCharts

 def complexZeroLinear : CompactPicture →ₗ[ℂ] PrincipalSeries positiveParameter where
  toFun := zeroForward
  map_add' φ ψ := by
    apply Subtype.ext
    funext g
    exact mul_add _ _ _
  map_smul' c φ := by
    apply Subtype.ext
    funext g
    change _ * (c * φ _) = c * (_ * φ _)
    ring

def complexInput : PrincipalSeries positiveParameter →ₗ[ℂ] CompactPicture :=
  (LinearEquiv.ofBijective complexZeroLinear zero_model_identifications.1).symm.toLinearMap

theorem complexInput_zero (f : PrincipalSeries positiveParameter) :
    zeroForward (complexInput f) = f :=
  (LinearEquiv.ofBijective complexZeroLinear zero_model_identifications.1).apply_symm_apply f

theorem complexInput_forward (f : PrincipalSeries positiveParameter) (z : ℂ)
    (g : KPCplxCharacterHaar.ComplexGL2) :
    forwardSection z (complexInput f) g =
      Complex.exp (2*z*(Real.log (rowRatio g) : ℂ)) * f g := by
  have he : forwardSection 0 (complexInput f) g = f g :=
    congrArg (fun v : PrincipalSeries positiveParameter => v g) (complexInput_zero f)
  rw [← he]
  unfold forwardSection
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  ring

def complexParameterOutput (z : ℂ) (g : KPCplxCharacterHaar.ComplexGL2) :
    CompactPicture →ₗ[ℂ] ℂ :=
  if hz : z ∈ KPComplexStandardIntertwinerGerm.halfPlane then
    { toFun φ := (4 * Real.pi : ℝ) * haarIntegral 1 z φ g
      map_add' φ ψ := by
        have he : ∀ h, forwardSection z (φ + ψ) h =
            forwardSection z φ h + forwardSection z ψ h := fun _ => mul_add _ _ _
        unfold haarIntegral
        simp_rw [he]
        rw [integral_add (haarIntegral_integrable 1 z hz φ g)
          (haarIntegral_integrable 1 z hz ψ g)]
        ring
      map_smul' c φ := by
        have he : ∀ h, forwardSection z (c • φ) h = c * forwardSection z φ h := by
          intro h
          change _ * (c * φ _) = c * (_ * φ _)
          ring
        unfold haarIntegral
        simp_rw [he]
        rw [integral_const_mul]
        change _ * (c * _) = c * (_ * _)
        ring }
  else 0

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η) (N : TraceHaarTransport R)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)

def finiteParameterInput (q : KPFinitePlace F) (J : IwasawaData (C.canonical q).borel)
    (z : ℂ) : Plus R N P C (.inr q) →ₗ[ℂ]
      sectionSpace (C.canonical q).borel (C.polarization q) .plus z :=
  (compactTrivialization (C.canonical q).borel (C.polarization q)
    (C.canonical q).iwasawa .plus z).toLinearMap.comp
    ((LocalCompactChange.correctedCompact F R.A.zeta12 R.A.primitive_zeta12 q
      (C.canonical q) (C.canonical q).iwasawa J (C.polarization q) z).comp
      (compactTrivialization (C.canonical q).borel (C.polarization q)
        (C.canonical q).iwasawa .plus 0).symm.toLinearMap)

theorem finiteParameterInput_displacement (q : KPFinitePlace F)
    (J : IwasawaData (C.canonical q).borel) (z : ℂ)
    (f : Plus R N P C (.inr q)) (g : ActualCover F R.A.zeta12 R.A.primitive_zeta12 q) :
    (finiteParameterInput R N P C q J z f).val g =
      Complex.exp (z * (Real.log (LocalCompactChange.forwardAbs F R.A.zeta12
        R.A.primitive_zeta12 q (C.canonical q) J g) : ℂ)) • f.val g := by
  change (compactTrivialization (C.canonical q).borel (C.polarization q)
    (C.canonical q).iwasawa .plus z
    (LocalCompactChange.correctedCompact F R.A.zeta12 R.A.primitive_zeta12 q
      (C.canonical q) (C.canonical q).iwasawa J (C.polarization q) z
      ((compactTrivialization (C.canonical q).borel (C.polarization q)
        (C.canonical q).iwasawa .plus 0).symm f))).val g = _
  rw [LocalCompactChange.correctedCompact_displacement, LinearEquiv.apply_symm_apply]

def parameterOutput (J : ∀ q, IwasawaData (C.canonical q).borel)
    (p : KPHilbert.Place F)
    (a : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 p) (z : ℂ) :
    Plus R N P C p →ₗ[ℂ] Fiber R P C p :=
  match p with
  | .inl w =>
    (KPSourceConvention.ordinaryGenuineCharacter F R.A.zeta12 R.A.primitive_zeta12 a.epsilon : ℂ) •
      ((complexParameterOutput z (complexMatrix R w a)).comp
        (complexInput.comp KPLiteralTensor.harmonicPlus.subtype))
  | .inr q =>
    (arithmeticRootScale R (.inr q) : ℂ) •
      { toFun f := ((transportToSections (LocalField F q) (C.canonical q).borel
          (C.polarization q) (C.canonical q).iwasawa .plus z
          (actualCanonicalContinued F q R.A.zeta12 R.A.primitive_zeta12 (C.canonical q)
            (C.polarization q) (integerHaar R N q) (integerHaar_integer R N q) .plus z))
          (finiteParameterInput R N P C q (J q) z f)).val
            (KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (.inr q) a)
        map_add' f h := by simp only [map_add]; rfl
        map_smul' c f := by simp only [map_smul]; rfl }

theorem parameterOutput_zero (J : ∀ q, IwasawaData (C.canonical q).borel)
    (p : KPHilbert.Place F)
    (a : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 p)
    (f : Plus R N P C p) :
    parameterOutput R N P C J p a 0 f =
      localMinusValue R N P C p a (arithmeticQuotient R N P C p f) := by
  cases p with
  | inl w =>
    have h0 : (0 : ℂ) ∈ KPComplexStandardIntertwinerGerm.halfPlane := by
      norm_num [KPComplexStandardIntertwinerGerm.halfPlane]
    have he : forwardSection 0 (complexInput f.val) = f.val.val :=
      congrArg Subtype.val (complexInput_zero f.val)
    simp only [parameterOutput, LinearMap.smul_apply, LinearMap.comp_apply,
      complexParameterOutput, dite_eq_left h0]
    unfold KPComplexStandardIntertwinerGerm.haarIntegral
    change _ * ((4 * Real.pi : ℝ) *
      ∫ x : ℂ, forwardSection 0 (complexInput f.val)
        (KPCplxCharacterHaar.weyl * KPCplxCharacterHaar.upperUnipotent x * complexMatrix R w a)
        ∂KPCplxCharacterHaar.characterHaar 1) = _
    rw [he]
    rfl
  | inr q =>
    simp only [parameterOutput, LinearMap.smul_apply, finiteParameterInput,
      LinearMap.comp_apply, LocalCompactChange.correctedCompact_zero]
    change (arithmeticRootScale R (.inr q) : ℂ) •
      ((transportToSections (LocalField F q) (C.canonical q).borel (C.polarization q)
        (C.canonical q).iwasawa .plus 0
        (actualCanonicalContinued F q R.A.zeta12 R.A.primitive_zeta12 (C.canonical q)
          (C.polarization q) (integerHaar R N q) (integerHaar_integer R N q) .plus 0))
        ((compactTrivialization (C.canonical q).borel (C.polarization q)
          (C.canonical q).iwasawa .plus 0)
          ((compactTrivialization (C.canonical q).borel (C.polarization q)
            (C.canonical q).iwasawa .plus 0).symm f))).val _ = _
    rw [LinearEquiv.apply_symm_apply]
    unfold transportToSections
    simp only [LinearMap.comp_apply]
    change (arithmeticRootScale R (.inr q) : ℂ) •
      ((compactTrivialization (C.canonical q).borel (C.polarization q)
        (C.canonical q).iwasawa .minus (-0)) _).val _ = _
    rw [neg_zero]
    change _ = (arithmeticRootScale R (.inr q) : ℂ) •
      ((actualCanonicalForwardLinear F R.A.zeta12 R.A.primitive_zeta12 q
        (imageData R N P C q).inducing
        (imageData R N P C q).inducing.polarization
        (imageData R N P C q).haar
        (imageData R N P C q).haar_integer f).val
        (KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (.inr q) a))
    rw [forwardIntegralLinear_eq_continuationWitness]
    rfl

theorem parameterOutput_coordinate_analytic
    (J : ∀ q, IwasawaData (C.canonical q).borel) (p : KPHilbert.Place F)
    (a : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 p)
    (f : Plus R N P C p) (j : InducingCoordinate R P C p) :
    AnalyticOnNhd ℂ (fun z => inducingCoordinates R P C p
      (parameterOutput R N P C J p a z f) j) KPContinuation.spectralDomain := by
  cases p with
  | inl w =>
    intro z hz
    have he : (fun u => inducingCoordinates R P C (.inl w)
        (parameterOutput R N P C J (.inl w) a u f) j) =ᶠ[𝓝 z]
        (fun u => (KPSourceConvention.ordinaryGenuineCharacter F R.A.zeta12
          R.A.primitive_zeta12 a.epsilon : ℂ) * (4 * Real.pi : ℝ) *
          haarIntegral 1 u (complexInput f.val) (complexMatrix R w a)) := by
      filter_upwards [KPContinuation.spectralDomain_isOpen.mem_nhds hz] with u hu
      have hu' : u ∈ KPComplexStandardIntertwinerGerm.halfPlane := by
        simpa only [KPContinuation.spectralDomain, KPComplexStandardIntertwinerGerm.halfPlane,
          neg_div] using hu
      simp only [parameterOutput, LinearMap.smul_apply, LinearMap.comp_apply,
        complexParameterOutput, dite_eq_left hu', inducingCoordinates]
      change _ * ((4 * Real.pi : ℝ) *
        haarIntegral 1 u (complexInput f.val) (complexMatrix R w a)) = _
      ring
    have ha : AnalyticOnNhd ℂ
        (fun u => haarIntegral 1 u (complexInput f.val) (complexMatrix R w a))
        KPContinuation.spectralDomain := by
      simpa only [KPContinuation.spectralDomain, KPComplexStandardIntertwinerGerm.halfPlane,
        neg_div] using (haarIntegral_holomorphic 1 (complexInput f.val) (complexMatrix R w a)).analyticOnNhd
          halfPlane_open_connected.1
    exact ((analyticAt_const.mul analyticAt_const).mul (ha z hz)).congr he.symm
  | inr q =>
    have ha := KPGlobalResidualKernel.IntertwinerRegularization.FactorizationSources.NormalizedCoordinateAnalyticity.CorrectedOutputAnalytic.finite_corrected_full_right_coordinate_analytic
      F R.A.zeta12 R.A.primitive_zeta12 q (C.canonical q) (C.polarization q) (J q)
      (integerHaar R N q) (integerHaar_integer R N q)
      ((compactTrivialization (C.canonical q).borel (C.polarization q)
        (C.canonical q).iwasawa .plus 0).symm f)
      (KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (.inr q) a)
      (Function.surjInv (QuotientGroup.mk'_surjective
        ((C.polarization q).L.comap (C.canonical q).heisenberg.π)) j)
    intro z hz
    convert (analyticAt_const (v := (arithmeticRootScale R (.inr q) : ℂ))).mul (ha z hz) using 1
    funext u
    change (arithmeticRootScale R (.inr q) : ℂ) * _ = _
    rfl

def parameterKernel (J : ∀ q, IwasawaData (C.canonical q).borel)
    (p : KPHilbert.Place F)
    (a : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 p)
    (z : ℂ) (x : RootPoint R p) : Plus R N P C p →ₗ[ℂ] Fiber R P C p :=
  match p with
  | .inl w =>
    { toFun f := (KPSourceConvention.ordinaryGenuineCharacter F R.A.zeta12
        R.A.primitive_zeta12 a.epsilon : ℂ) *
        forwardSection z (complexInput f.val)
          (KPCplxCharacterHaar.weyl * KPCplxCharacterHaar.upperUnipotent x * complexMatrix R w a)
      map_add' f h := by
        simp only [Submodule.coe_add, map_add]
        unfold forwardSection
        change _ * (_ * ((complexInput f.val) _ + (complexInput h.val) _)) = _
        ring
      map_smul' c f := by
        simp only [Submodule.coe_smul, map_smul]
        change _ * (_ * (c * (complexInput f.val) _)) = c * (_ * (_ * (complexInput f.val) _))
        ring }
  | .inr q =>
    { toFun f := (finiteParameterInput R N P C q (J q) z f).val
        ((C.canonical q).borel.liftedW⁻¹ * (C.canonical q).borel.upperRoot (Multiplicative.ofAdd x) *
          KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (.inr q) a)
      map_add' f h := by simp only [map_add]; rfl
      map_smul' c f := by simp only [map_smul]; rfl }

theorem parameterKernel_integrable
    (J : ∀ q, IwasawaData (C.canonical q).borel) (p : KPHilbert.Place F)
    (a : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 p)
    (z : ℂ) (hz : z ∈ KPContinuation.spectralDomain)
    (f : Plus R N P C p) (j : InducingCoordinate R P C p) :
    Integrable (fun x => inducingCoordinates R P C p
      (parameterKernel R N P C J p a z x f) j) (arithmeticRootMeasure R N p) := by
  cases p with
  | inl w =>
    have hz' : z ∈ KPComplexStandardIntertwinerGerm.halfPlane := by
      simpa only [KPContinuation.spectralDomain, KPComplexStandardIntertwinerGerm.halfPlane,
        neg_div] using hz
    have hi := (haarIntegral_integrable 1 z hz' (complexInput f.val) (complexMatrix R w a)).const_mul
      (KPSourceConvention.ordinaryGenuineCharacter F R.A.zeta12 R.A.primitive_zeta12 a.epsilon : ℂ)
    rw [arithmeticRootMeasure_eq R N (imageData R N P C) (.inl w)]
    exact hi.smul_measure ENNReal.ofReal_ne_top
  | inr q =>
    have hz' : convergenceHalfPlane .plus z := by
      simpa [convergenceHalfPlane, KPContinuation.spectralDomain, neg_div] using hz
    have hi := actualCanonicalContinued_integrable F q R.A.zeta12 R.A.primitive_zeta12
      (C.canonical q) (C.polarization q) (integerHaar R N q) (integerHaar_integer R N q)
      .plus z hz' (finiteParameterInput R N P C q (J q) z f)
      (KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (.inr q) a)
      (Function.surjInv (QuotientGroup.mk'_surjective
        ((C.polarization q).L.comap (C.canonical q).heisenberg.π)) j)
    rw [arithmeticRootMeasure_eq R N (imageData R N P C) (.inr q)]
    exact hi.smul_measure ENNReal.ofReal_ne_top

theorem parameterKernel_integral
    (J : ∀ q, IwasawaData (C.canonical q).borel) (p : KPHilbert.Place F)
    (a : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 p)
    (z : ℂ) (hz : z ∈ KPContinuation.spectralDomain)
    (f : Plus R N P C p) (j : InducingCoordinate R P C p) :
    (∫ x, inducingCoordinates R P C p (parameterKernel R N P C J p a z x f) j
      ∂arithmeticRootMeasure R N p) =
      inducingCoordinates R P C p (parameterOutput R N P C J p a z f) j := by
  rw [arithmeticRootMeasure_eq R N (imageData R N P C) p, integral_smul_measure,
    ENNReal.toReal_ofReal (arithmeticRootScale_pos R p).le]
  cases p with
  | inl w =>
    have hz' : z ∈ KPComplexStandardIntertwinerGerm.halfPlane := by
      simpa only [KPContinuation.spectralDomain, KPComplexStandardIntertwinerGerm.halfPlane,
        neg_div] using hz
    change (4 * Real.pi : ℝ) • (∫ x : ℂ,
      (KPSourceConvention.ordinaryGenuineCharacter F R.A.zeta12 R.A.primitive_zeta12 a.epsilon : ℂ) *
        forwardSection z (complexInput f.val)
          (KPCplxCharacterHaar.weyl * KPCplxCharacterHaar.upperUnipotent x * complexMatrix R w a)
          ∂KPCplxCharacterHaar.characterHaar 1) = _
    rw [integral_const_mul]
    simp only [parameterOutput, LinearMap.smul_apply, LinearMap.comp_apply,
      complexParameterOutput, dite_eq_left hz']
    change (4 * Real.pi : ℝ) •
      ((KPSourceConvention.ordinaryGenuineCharacter F R.A.zeta12 R.A.primitive_zeta12 a.epsilon : ℂ) *
        haarIntegral 1 z (complexInput f.val) (complexMatrix R w a)) =
      (KPSourceConvention.ordinaryGenuineCharacter F R.A.zeta12 R.A.primitive_zeta12 a.epsilon : ℂ) *
        ((4 * Real.pi : ℝ) * haarIntegral 1 z (complexInput f.val) (complexMatrix R w a))
    simp only [Complex.real_smul]
    ring
  | inr q =>
    let φ := LocalCompactChange.correctedCompact F R.A.zeta12 R.A.primitive_zeta12 q
      (C.canonical q) (C.canonical q).iwasawa (J q) (C.polarization q) z
      ((compactTrivialization (C.canonical q).borel (C.polarization q)
        (C.canonical q).iwasawa .plus 0).symm f)
    have hz' : convergenceHalfPlane .plus z := by
      simpa [convergenceHalfPlane, KPContinuation.spectralDomain, neg_div] using hz
    have he := actualCanonicalContinued_chamber F q R.A.zeta12 R.A.primitive_zeta12
      (C.canonical q) (C.polarization q) (integerHaar R N q) (integerHaar_integer R N q)
      .plus z hz' φ
      (KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (.inr q) a)
      (Function.surjInv (QuotientGroup.mk'_surjective
        ((C.polarization q).L.comap (C.canonical q).heisenberg.π)) j)
    change (arithmeticRootScale R (.inr q) : ℂ) *
      standardIntegralCoordinate (LocalField F q) (C.canonical q).borel (C.polarization q)
        (C.canonical q).iwasawa (integerHaar R N q) .plus z φ _ _ = _
    rw [← he]
    rfl

end DedekindZetaZeroFree.FourierContinuation.FaithfulSource.RepairedInducing

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.RationalFibers.FiniteStageParameterKernel
section






noncomputable section
open scoped Classical NumberField TensorProduct Topology
open NumberField MeasureTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace DedekindZetaZeroFree.FourierContinuation.FaithfulSource.RepairedInducing
open MomentSources TensorActionSource KPGlobalTorusFiniteStages KPLocalPrincipalSeries
open _root_.DedekindZetaZeroFree.KPGlobalResidualKernel.IntertwinerRegularization.FactorizationSources.NormalizedCoordinateAnalyticity.ActualOutputAnalytic renaming multilinear_coordinate_analytic → multilinear_coordinate_analytic
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η) (N : TraceHaarTransport R)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)

def parameterStage (J : ∀ q, IwasawaData (C.canonical q).borel)
    (s : RestrictedTensorSimple.Level (bad R P C)) (a : Raw R) (z : ℂ) :
    RestrictedTensorSimple.Stage (Plus R N P C) s.val →ₗ[ℂ]
      KPGlobalResidualConstruction.smoothRationalFiber F R.A.zeta12 R.A.primitive_zeta12 :=
  (comparisonSmooth R P C).comp
    ((RestrictedTensorSimple.stageInclusion (Fiber R P C) (reference R P C) (bad R P C) s).comp
      (PiTensorProduct.map (fun j : s.val => parameterOutput R N P C J j (a j) z)))

def parameterStageIntegrand (J : ∀ q, IwasawaData (C.canonical q).borel)
    (s : RestrictedTensorSimple.Level (bad R P C)) (a : Raw R)
    (t : KPGlobalTorusFunctionData.E F R.A.zeta12 R.A.primitive_zeta12) (z : ℂ)
    (y : RestrictedTensorSimple.Stage (Plus R N P C) s.val)
    (x : ∀ j : s.val, RootPoint R j) : ℂ :=
  (comparisonSmooth R P C ((RestrictedTensorSimple.stageInclusion (Fiber R P C) (reference R P C)
    (bad R P C) s) (PiTensorProduct.map (fun j : s.val => parameterKernel R N P C J j (a j) z (x j)) y))).val.val t

theorem parameterStage_analytic
    (J : ∀ q, IwasawaData (C.canonical q).borel)
    (s : RestrictedTensorSimple.Level (bad R P C)) (a : Raw R)
    (t : KPGlobalTorusFunctionData.E F R.A.zeta12 R.A.primitive_zeta12)
    (y : RestrictedTensorSimple.Stage (Plus R N P C) s.val) :
    AnalyticOnNhd ℂ (fun z => (parameterStage R N P C J s a z y).val.val t)
      KPContinuation.spectralDomain := by
  let ev : KPGlobalResidualConstruction.smoothRationalFiber F R.A.zeta12 R.A.primitive_zeta12 →ₗ[ℂ] ℂ :=
    { toFun f := f.val.val t
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  let L : MultilinearMap (RingHom.id ℂ) (fun j : s.val => Fiber R P C j) ℂ :=
    ((ev.comp (comparisonSmooth R P C)).comp
      (RestrictedTensorSimple.stageInclusion (Fiber R P C) (reference R P C) (bad R P C) s)).compMultilinearMap
      (PiTensorProduct.tprod ℂ)
  induction y using PiTensorProduct.induction_on with
  | smul_tprod c f =>
    have ha := multilinear_coordinate_analytic (fun j : s.val => inducingCoordinates R P C j) L
      (fun z j => parameterOutput R N P C J j (a j) z (f j)) KPContinuation.spectralDomain
      (fun j r => parameterOutput_coordinate_analytic R N P C J j (a j) (f j) r)
    intro z hz
    convert analyticAt_const.mul (ha z hz) using 1
    funext u
    simp only [parameterStage, map_smul, LinearMap.comp_apply, PiTensorProduct.map_tprod,
      Submodule.coe_smul, Pi.smul_apply]
    rfl
  | add y z hy hz =>
    have he : (fun u => (parameterStage R N P C J s a u (y+z)).val.val t) =
        (fun u => (parameterStage R N P C J s a u y).val.val t +
          (parameterStage R N P C J s a u z).val.val t) := by
      funext u
      simp only [map_add, Submodule.coe_add, Pi.add_apply]
    rw [he]
    exact hy.add hz

theorem parameterStage_zero
    (J : ∀ q, IwasawaData (C.canonical q).borel)
    (s : RestrictedTensorSimple.Level (bad R P C)) (a : Raw R)
    (y : RestrictedTensorSimple.Stage (Plus R N P C) s.val) :
    parameterStage R N P C J s a 0 y =
      (arithmeticStageScale R s.val : ℂ) •
        reflectedStage R N P C s a (sourceStageQuotient R (imageData R N P C) s.val y) := by
  have he : PiTensorProduct.map (fun j : s.val => parameterOutput R N P C J j (a j) 0) =
      (PiTensorProduct.map (fun j : s.val => localMinusValue R N P C j (a j))).comp
        (PiTensorProduct.map (fun j : s.val => arithmeticQuotient R N P C j)) := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro f
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, PiTensorProduct.map_tprod]
    congr 1
    funext j
    exact parameterOutput_zero R N P C J j (a j) (f j)
  unfold parameterStage
  rw [LinearMap.comp_apply, LinearMap.comp_apply, he, LinearMap.comp_apply, arithmetic_tensor]
  simp only [map_smul]
  rfl

end DedekindZetaZeroFree.FourierContinuation.FaithfulSource.RepairedInducing

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Iwasawa.IntegralCompact
section






noncomputable section
open scoped Classical NumberField Matrix
open NumberField IsDedekindDomain
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace DedekindZetaZeroFree.FourierContinuation.FaithfulSource.RepairedInducing
open MomentSources KPGlobalTorusFiniteStages KPLocalPrincipalSeries KPLocalExceptionalConstruction
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)

private theorem canonical_projection (q : KPFinitePlace F)
    (g : ActualCover F R.A.zeta12 R.A.primitive_zeta12 q) :
    (C.canonical q).borel.projection g =
      KPLocalSmoothRepresentation.projection F R.A.zeta12 R.A.primitive_zeta12 q g := by
  induction g using QuotientGroup.induction_on with
  | _ g => exact ((C.canonical q).openCell (C.polarization q)).projection_eq g

theorem canonical_borel_ratio (q : KPFinitePlace F) (b : (C.canonical q).borel.B)
    (hb : (b : ActualCover F R.A.zeta12 R.A.primitive_zeta12 q) ∈
      KPLocalSmoothRepresentation.Borel F R.A.zeta12 R.A.primitive_zeta12 q) :
    (C.canonical q).borel.coordinate ((C.canonical q).borel.retract b) =
      KPRankOneInduction.borelRatio F q
        ⟨KPLocalSmoothRepresentation.projection F R.A.zeta12 R.A.primitive_zeta12 q b, hb⟩ := by
  let B := C.canonical q
  let r := (KPRankOneInduction.borelRatio F q).comp
    ((KPRankOneInduction.borelProjection F q
      (KPLocalSmoothRepresentation.projection F R.A.zeta12 R.A.primitive_zeta12 q)).comp
      { toFun := fun b : B.borel.B =>
          (⟨b.val, by
            change b.val ∈ actualBorel F R.A.zeta12 R.A.primitive_zeta12 q
            rw [← B.borel_eq]
            exact b.property⟩ :
            KPLocalSmoothRepresentation.Borel F R.A.zeta12 R.A.primitive_zeta12 q)
        map_one' := rfl
        map_mul' := fun _ _ => rfl })
  have ht (t : actualTorus F R.A.zeta12 R.A.primitive_zeta12 q) :
      r (B.borel.torus t) = B.borel.coordinate t := by
    apply Units.ext
    have hp := B.borel.torus_projection t
    rw [canonical_projection R P C] at hp
    dsimp only [r, MonoidHom.comp_apply]
    rw [KPRankOneInduction.borelRatio_eq F q _
      (KubotaRankTwo.d (LocalField F q) (B.borel.coordinate t) 1) hp.symm]
    · simp [KubotaRankTwo.d, Matrix.GeneralLinearGroup.mkOfDetNeZero]
    · simp [KubotaRankTwo.d, Matrix.GeneralLinearGroup.mkOfDetNeZero]
  have hn (x : Multiplicative (LocalField F q)) : r (B.borel.upperRoot x) = 1 := by
    apply Units.ext
    have hp := B.borel.upperRoot_projection x
    rw [canonical_projection R P C] at hp
    dsimp only [r, MonoidHom.comp_apply]
    rw [KPRankOneInduction.borelRatio_eq F q _
      (KubotaRankTwo.n (LocalField F q) x.toAdd) hp.symm]
    · simp [KubotaRankTwo.n, Matrix.GeneralLinearGroup.mkOfDetNeZero]
    · simp [KubotaRankTwo.n, Matrix.GeneralLinearGroup.mkOfDetNeZero]
  change _ = r b
  obtain ⟨x, hx⟩ := B.borel.borel_decomposition b
  conv_rhs => rw [hx, map_mul, ht, hn, mul_one]

theorem fullCompact_exists (q : KPFinitePlace F) :
    ∃ J : IwasawaData (C.canonical q).borel,
      (J.compact.toOpenSubgroup : Subgroup (ActualCover F R.A.zeta12 R.A.primitive_zeta12 q)) =
        KPRankOneCartanGeometry.coveredK0 F R.A.zeta12 R.A.primitive_zeta12 q := by
  obtain ⟨J, hJ⟩ := ActualFiniteBorel.actual_compact_iwasawa F R.A.zeta12 R.A.primitive_zeta12 q
    (ActualFiniteBorel.chartDepth F R.A.zeta12 R.A.primitive_zeta12 q)
    (ActualFiniteBorel.chartDepth_admissible F R.A.zeta12 R.A.primitive_zeta12 q)
    (C.canonical q).heisenberg (C.canonical q).borel (C.canonical q).borel_eq
    (canonical_borel_ratio R P C q)
  exact ⟨J, by rw [hJ]; rfl⟩

def fullCompact (q : KPFinitePlace F) : IwasawaData (C.canonical q).borel :=
  (fullCompact_exists R P C q).choose

theorem fullCompact_eq (q : KPFinitePlace F) :
    ((fullCompact R P C q).compact.toOpenSubgroup :
      Subgroup (ActualCover F R.A.zeta12 R.A.primitive_zeta12 q)) =
        KPRankOneCartanGeometry.coveredK0 F R.A.zeta12 R.A.primitive_zeta12 q :=
  (fullCompact_exists R P C q).choose_spec

end DedekindZetaZeroFree.FourierContinuation.FaithfulSource.RepairedInducing

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Induction.NormalizedPlusSections
section






noncomputable section
open scoped Classical NumberField
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.KPActualReflectionData.CanonicalPlusReferences
open KPLocalPrincipalSeries KPLocalStoneVonNeumann KPLocalGoodSphericalImage
variable {K : Type*} [Field K] [CharZero K] [ValuativeRel K]
 [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {G H D : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
 [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CommGroup D] [Finite D]
variable {T : LocalHeisenbergData H D}
private theorem value_one_fixed (B : LocalBorelData (K := K) (G := G) T)
 (P : Polarization T) (I : IwasawaData B)
 (f : sectionSpace B P .plus 0)
 (hf : f ∈ fixedSubmodule (IPlus B P) I.compact.toOpenSubgroup) :
 f.val 1 ∈ fixedSubmodule (tau P) (compactTorus B I) := by
 intro j
 have hj : (B.torus j.val : G) ∈ I.compact.toOpenSubgroup := j.property
 have hfix := congrArg (fun u : sectionSpace B P .plus 0 => u.val 1)
   (hf ⟨B.torus j.val, hj⟩)
 have hcov := f.property.1 (B.torus j.val) 1
 have hs : inducingScalar B 0 (B.torus j.val) = 1 := by
   simp [inducingScalar, deltaHalf, normPower, I.intersection_norm _ hj]
 change f.val (1 * B.torus j.val) = f.val 1 at hfix
 rw [mul_one] at hcov
 rw [one_mul] at hfix
 change f.val (B.torus j.val) =
   inducingScalar B 0 (B.torus j.val) • tau P (B.retract (B.torus j.val)) (f.val 1) at hcov
 rw [hs, one_smul] at hcov
 rw [B.retract_torus] at hcov
 exact hcov.symm.trans hfix

variable {F : Type} [Field F] [NumberField F] (A : SArithmeticData F)
variable (P : KPGlobalTorusFiniteStages.CompatibleModelData F A.zeta12 A.primitive_zeta12)
variable (C : KPGlobalTorusFiniteStages.LocalFiberData F A.zeta12 A.primitive_zeta12 P)
local notation "ζ" => A.zeta12
local notation "hζ" => A.primitive_zeta12

theorem normalized_canonical_section (q : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
 (hq : q ∉ C.exceptional) :
 ∃ f : sectionSpace (C.canonical q).borel (C.polarization q) .plus 0,
   f ∈ fixedSubmodule (IPlus (C.canonical q).borel (C.polarization q))
     (C.canonical q).iwasawa.compact.toOpenSubgroup ∧
   f.val 1 = KPGlobalTorusFiniteStages.localReference F ζ hζ P C q := by
 obtain ⟨f, hf, _⟩ := normalized_plus_spherical_vector (C.canonical q).borel
   (C.polarization q) (C.canonical q).iwasawa (C.unramified q hq)
 refine ⟨f, hf.1, ?_⟩
 exact (KPGlobalTorusFiniteStages.referenceGoodSpherical F ζ hζ P C q hq).2.2
   (f.val 1) (value_one_fixed _ _ _ f hf.1) hf.2

def sectionCongr (q : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
 (S T : KPLocalExceptionalConstruction.CanonicalFiniteInducingData F ζ hζ q)
 (h : S = T) :
 sectionSpace S.borel S.polarization .plus 0 ≃ₗ[ℂ]
 sectionSpace T.borel T.polarization .plus 0 := by
 cases h
 exact LinearEquiv.refl ℂ _

end DedekindZetaZeroFree.KPActualReflectionData.CanonicalPlusReferences

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Profiles.NormalizedExteriorReference
section







noncomputable section
open scoped NumberField Classical
namespace DedekindZetaZeroFree.FourierContinuation.CurrentExteriorReference
open KPLocalPrincipalSeries KPLocalGoodSphericalImage KPGlobalTorusFiniteStages
open KPActualReflectionData
variable {F : Type} [Field F] [NumberField F]
variable (A : SArithmeticData F)
variable (P : CompatibleModelData F A.zeta12 A.primitive_zeta12)
variable (C : LocalFiberData F A.zeta12 A.primitive_zeta12 P)
set_option backward.isDefEq.respectTransparency false
 theorem plusReference_eq_normalized (q : KPFinitePlace F) (hq : q ∉ C.exceptional) :
    LiteralSource.plusReference A P C (Sum.inr q) =
      (CanonicalPlusReferences.normalized_canonical_section A P C q hq).choose := by
  simp only [LiteralSource.plusReference, dite_eq_left hq]
 def profile (q : KPFinitePlace F) (hq : q ∉ C.exceptional) :
    compactPicture (C.canonical q).borel (C.polarization q) (C.canonical q).iwasawa .plus :=
  (compactTrivialization (C.canonical q).borel (C.polarization q)
    (C.canonical q).iwasawa .plus 0).symm
      (CanonicalPlusReferences.normalized_canonical_section A P C q hq).choose
 theorem profile_zero (q : KPFinitePlace F) (hq : q ∉ C.exceptional) :
    compactTrivialization (C.canonical q).borel (C.polarization q)
      (C.canonical q).iwasawa .plus 0 (profile A P C q hq) =
        LiteralSource.plusReference A P C (Sum.inr q) := by
  rw [profile, LinearEquiv.apply_symm_apply, plusReference_eq_normalized A P C q hq]
end DedekindZetaZeroFree.FourierContinuation.CurrentExteriorReference

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Torus.CuspFrames.LogNormNormalization
section







noncomputable section
open scoped Classical NumberField NNReal BigOperators
open NumberField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
namespace DedekindZetaZeroFree.Shift81AngularSourceRecipe
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

theorem actual_cusp_frame_log_norm
    (σ : KPCuspArithmetic.PGL2 F)
    (a : KPSmoothActualFlowData.GInfinity F)
    (c : KPFiniteCuspAtlas.FiniteCover F ζ hζ)
    (p : KPCuspCharts.Cross F) (t : ℝ)
    (ha : KPMsFixedHaarDisintegration.archBasepoint F a =
      KPCuspSiegel.action F σ (KPCuspCharts.toArch F (p,t))) :
    KPContFlatFullProductIwasawa.alpha F ζ hζ
      ((KPMsActualCuspSource.rationalLift F ζ hζ σ)⁻¹ *
        (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a * c.val)) =
      2 * (KPCuspLogShape.dimension F : ℝ) * t +
        KPContFlatLogNormSmooth.finiteLogNorm F ζ hζ
          ((KPMsActualCuspSource.rationalLift F ζ hζ σ)⁻¹ *
            (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a * c.val)) := by
  let g : KPGlobalTorusFunctionData.G F ζ hζ :=
    (KPMsActualCuspSource.rationalLift F ζ hζ σ)⁻¹ *
      (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a * c.val)
  have hc : PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ c.val = 1 := by
    funext w
    rw [KPMsActualCuspSource.projection_compare]
    have h := MonoidHom.mem_ker.mp c.property
    rw [h]
    exact map_one _
  have hg : PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ g =
      (KPMsActualCuspSource.archRational F σ)⁻¹ * a := by
    dsimp only [g]
    rw [map_mul, map_inv, map_mul,
      KPMsActualCuspSource.rationalLift_archProjection,
      show KPSmoothActualFlowData.archimedeanInsertion F ζ hζ =
        PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ from rfl,
      PGLComplex.AdelicSlicesRaw.archProjection_archimedeanInsertion,
      hc, mul_one]
  have hb : KPMsFixedHaarDisintegration.archBasepoint F
      (PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ g) =
      KPCuspCharts.toArch F (p,t) := by
    rw [hg, KPMsActualAngularRootAlgebraSource.archBasepoint_mul]
    rw [← KPMsActualAngularRootAlgebraSource.archRational_action σ] at ha
    funext i
    change KPArch.action
      ((KPMsActualAngularRootAlgebraSource.archRational σ
        (KPCusp.complexPlace F i))⁻¹).out
      (KPMsFixedHaarDisintegration.archBasepoint F a i) = _
    rw [ha]
    exact KPMsActualAngularRootAlgebraSource.projective_action_inv_cancel _ _
  have hl : ∀ q : Matrix.ProjGenLinGroup (Fin 2) ℂ,
      KPContFlatLogNormSmooth.complexProjectiveLogNorm q =
        2 * (KPArch.action q.out (0,0)).2 := by
    intro q
    simp [KPContFlatLogNormSmooth.complexProjectiveLogNorm,
      KPContFlatLogNormSmooth.complexMatrixLogNorm, Real.log_pow,
      KPArch.action, KPArch.actionDenominator, KPArch.height, add_comm]
  let e : InfinitePlace F ≃ Fin (KPCuspLogShape.dimension F) :=
    { toFun := fun w => Fintype.equivFin {w : InfinitePlace F // w.IsComplex}
        ⟨w, KPHilbert.infinite_isComplex F ζ hζ w⟩
      invFun := KPCusp.complexPlace F
      left_inv := by intro w; exact congrArg Subtype.val (Equiv.symm_apply_apply _ _)
      right_inv := by
        intro i
        exact (Fintype.equivFin {w : InfinitePlace F // w.IsComplex}).apply_symm_apply i }
  change KPContFlatFullProductIwasawa.alpha F ζ hζ g =
    2 * (KPCuspLogShape.dimension F : ℝ) * t +
      KPContFlatLogNormSmooth.finiteLogNorm F ζ hζ g
  rw [KPContFlatLogNormSmooth.alpha_eq_arch_sum_add_finite]
  congr 1
  rw [← e.symm.sum_comp (fun w => KPContFlatLogNormSmooth.complexProjectiveLogNorm
    (PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ g w))]
  simp only [hl]
  change (∑ i : Fin (KPCuspLogShape.dimension F),
    2 * (KPMsFixedHaarDisintegration.archBasepoint F
      (PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ g) i).2) = _
  rw [hb]
  have hp : ∑ i, (p.2 : Fin (KPCuspLogShape.dimension F) → ℝ) i = 0 :=
    p.2.property
  simp only [KPCuspCharts.toArch, ← Finset.mul_sum,
    Finset.sum_add_distrib, hp, add_zero, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end DedekindZetaZeroFree.Shift81AngularSourceRecipe

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Torus.CuspFrames.NormFactorization
section







noncomputable section
open scoped Classical NumberField NNReal Topology BigOperators
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.KPMsAngularSourceRecipe
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

private theorem finiteComponent_mul (x y : G F ζ hζ) :
    finiteComponent F ζ hζ (x * y) =
      finiteComponent F ζ hζ x * finiteComponent F ζ hζ y := by
  have hx : finiteComponent F ζ hζ x ∈
      (PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ).ker := by
    rw [MonoidHom.mem_ker]
    unfold finiteComponent
    rw [map_mul, map_inv,
      PGLComplex.AdelicSlicesRaw.archProjection_archimedeanInsertion]
    simp
  have hc : Commute
      (PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ
        (PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ y))
      (finiteComponent F ζ hζ x) :=
    RepresentationTheory.ArchFiniteSplitting.insertion_commutes_finite F ζ hζ _
      ⟨_, RepresentationTheory.ArchFiniteSplitting.arch_kernel_le_finite F ζ hζ hx⟩
  have hmul : ∀ (a b : PGLComplex.AdelicSlicesRaw.ArchGroup F),
      PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ (a * b) =
        PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ a *
          PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ b :=
    (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.1
  calc
    finiteComponent F ζ hζ (x * y) =
        (PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ
          (PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ y))⁻¹ *
          (finiteComponent F ζ hζ x * y) := by
      unfold finiteComponent
      rw [map_mul, hmul, mul_inv_rev]
      group
    _ = finiteComponent F ζ hζ x * finiteComponent F ζ hζ y := by
      rw [← mul_assoc, hc.inv_left.eq, mul_assoc]
      rfl

theorem actual_frame_norm_factorization
    (σ : KPCuspArithmetic.PGL2 F) (a : KPSmoothActualFlowData.GInfinity F)
    (c : KPFiniteCuspAtlas.FiniteCover F ζ hζ)
    (p : KPCuspCharts.Cross F) (t : ℝ)
    (ha : KPMsFixedHaarDisintegration.archBasepoint F a =
      KPCuspSiegel.action F σ (KPCuspCharts.toArch F (p,t))) :
    ((KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ (D F ζ hζ)
      ((KPMsActualCuspSource.rationalLift F ζ hζ σ)⁻¹ * frame F ζ hζ a c.val) : ℝ≥0) : ℝ) =
      (finiteOffset F ζ hζ (KPMsActualCuspSource.rationalLift F ζ hζ σ) c.val).val *
        Real.exp (2 * (KPCuspLogShape.dimension F : ℝ) * t) := by
  have hi : finiteComponent F ζ hζ
      (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a) = 1 := by
    unfold finiteComponent
    rw [show KPSmoothActualFlowData.archimedeanInsertion F ζ hζ =
      PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ from rfl,
      PGLComplex.AdelicSlicesRaw.archProjection_archimedeanInsertion,
      inv_mul_cancel]
  have hf : finiteComponent F ζ hζ
      ((KPMsActualCuspSource.rationalLift F ζ hζ σ)⁻¹ * frame F ζ hζ a c.val) =
      finiteComponent F ζ hζ
        ((KPMsActualCuspSource.rationalLift F ζ hζ σ)⁻¹ * c.val) := by
    simp only [frame, finiteComponent_mul, hi, one_mul]
  have hl := Shift81AngularSourceRecipe.actual_cusp_frame_log_norm F ζ hζ σ a c p t ha
  change KPContFlatFullProductIwasawa.alpha F ζ hζ
    ((KPMsActualCuspSource.rationalLift F ζ hζ σ)⁻¹ * frame F ζ hζ a c.val) =
    2 * (KPCuspLogShape.dimension F : ℝ) * t +
      KPContFlatLogNormSmooth.finiteLogNorm F ζ hζ
        ((KPMsActualCuspSource.rationalLift F ζ hζ σ)⁻¹ * frame F ζ hζ a c.val) at hl
  change KPContFlatFullProductIwasawa.alpha F ζ hζ _ =
    2 * (KPCuspLogShape.dimension F : ℝ) * t +
      KPContFlatFullProductIwasawa.alpha F ζ hζ (finiteComponent F ζ hζ _) at hl
  rw [hf] at hl
  have hn : 0 < ((KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ
      (D F ζ hζ) ((KPMsActualCuspSource.rationalLift F ζ hζ σ)⁻¹ *
        frame F ζ hζ a c.val) : ℝ≥0) : ℝ) :=
    NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Units.ne_zero _))
  have ho : 0 < (finiteOffset F ζ hζ
      (KPMsActualCuspSource.rationalLift F ζ hζ σ) c.val).val :=
    (finiteOffset F ζ hζ _ _).property
  have he := congrArg Real.exp hl
  change Real.exp (Real.log _) =
    Real.exp (2 * (KPCuspLogShape.dimension F : ℝ) * t +
      Real.log (finiteOffset F ζ hζ
        (KPMsActualCuspSource.rationalLift F ζ hζ σ) c.val).val) at he
  rw [Real.exp_log hn, Real.exp_add, Real.exp_log ho, mul_comm] at he
  exact he
end DedekindZetaZeroFree.KPMsAngularSourceRecipe

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.CuspFrames.FiniteOffsetConstruction
section







noncomputable section
open scoped Classical NumberField NNReal Topology BigOperators
namespace DedekindZetaZeroFree.KPMsAngularSourceRecipe
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

theorem exists_offset_source_recipe
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P) :
    Nonempty (OffsetSourceRecipe F ζ hζ R P H) := by
  obtain ⟨L, hL⟩ := matching_levels F ζ hζ
  refine ⟨{ atlasLevel := L, level_matching := hL, height_normalized := ?_ }⟩
  intro U j a p t ε u ha
  have hu : u.val ∈ (L U).toOpenSubgroup.toSubgroup.map
      (KPFiniteCuspAtlas.FiniteCover F ζ hζ).subtype := by
    rw [← hL U]
    exact u.property
  obtain ⟨v, hv, he⟩ := Subgroup.mem_map.mp hu
  change v.val = u.val at he
  have hcentral : (KPCuspGenuineMonodromy.central F ζ hζ ε).val =
      KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε := rfl
  simpa only [Subgroup.coe_mul, hcentral, he] using
    (actual_frame_norm_factorization F ζ hζ
      (((H.atlas (L U)).cuspAtlas j.1).representative j.2) a
      ((H.atlas (L U)).representative j.1 *
        KPCuspGenuineMonodromy.central F ζ hζ ε * v) p t ha)

end DedekindZetaZeroFree.KPMsAngularSourceRecipe

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.CuspShells.Definitions
section









noncomputable section
open scoped Classical NumberField Topology ENNReal NNReal BigOperators
open MeasureTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace DedekindZetaZeroFree.KPMsNativeOffsetMass
open KPMsActualAngularSource
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)

abbrev nativeFamily := KPMsActualNativeHaarFamily.family F ζ hζ R P

abbrev NativeRecipe := KPMsAngularSourceRecipe.OffsetSourceRecipe F ζ hζ R P
  (nativeFamily F ζ hζ R P)

def nativeRecipe : NativeRecipe F ζ hζ R P :=
  Classical.choice (KPMsAngularSourceRecipe.exists_offset_source_recipe F ζ hζ R P
    (nativeFamily F ζ hζ R P))

abbrev cofinalLevel (V : Level F ζ hζ) := KPShift81CoherentLevel.level F ζ hζ V

abbrev nativeDatum := KPMsAngularSourceRecipe.D F ζ hζ

variable (S : NativeRecipe F ζ hζ R P) (V : Level F ζ hζ)

abbrev nativeAtlas := (nativeFamily F ζ hζ R P).atlas
  (S.atlasLevel (cofinalLevel F ζ hζ V))
abbrev nativeDisintegration := (nativeFamily F ζ hζ R P).disintegration
  (S.atlasLevel (cofinalLevel F ζ hζ V))
abbrev NativeCusp := KPMsFixedHaarDisintegration.CuspIndex (nativeAtlas F ζ hζ R P S V)

def cuspOffset (j : NativeCusp F ζ hζ R P S V) : KPMsFixedHaarDisintegration.Radius :=
  KPMsAngularSourceRecipe.finiteOffset F ζ hζ
    (KPMsActualCuspSource.rationalLift F ζ hζ
      (((nativeAtlas F ζ hζ R P S V).cuspAtlas j.1).representative j.2))
    ((nativeAtlas F ζ hζ R P S V).representative j.1).val

def OffsetAdmissible (Y : ℝ) : Prop :=
  ∀ j : NativeCusp F ζ hζ R P S V,
    KPMsFixedHaarDisintegration.AdmissibleCutoff (nativeAtlas F ζ hζ R P S V)
      (Y / (cuspOffset F ζ hζ R P S V j).val)

def cuspShell (j : NativeCusp F ζ hζ R P S V) (Y : ℝ) :
    Set (KPSmoothLocalQuotientCharts.X F ζ hζ) :=
  KPMsActualCuspSource.cuspEnd (H := nativeFamily F ζ hζ R P)
      (S.atlasLevel (cofinalLevel F ζ hζ V)) j
      (Y / (cuspOffset F ζ hζ R P S V j).val) ∩
    {x | Y / (cuspOffset F ζ hζ R P S V j).val <
      (nativeDisintegration F ζ hζ R P S V).modulus
        (P.projection (S.atlasLevel (cofinalLevel F ζ hζ V)) x) ∧
      (nativeDisintegration F ζ hζ R P S V).modulus
        (P.projection (S.atlasLevel (cofinalLevel F ζ hζ V)) x) ≤
          2 * Y / (cuspOffset F ζ hζ R P S V j).val}

def actualFrame (j : NativeCusp F ζ hζ R P S V) (Y : ℝ)
    (x : KPSmoothLocalQuotientCharts.X F ζ hζ) : G F ζ hζ :=
  if hx : x ∈ KPMsActualCuspSource.cuspEnd (H := nativeFamily F ζ hζ R P)
      (S.atlasLevel (cofinalLevel F ζ hζ V)) j
      (Y / (cuspOffset F ζ hζ R P S V j).val) then
    Classical.choose (KPMsActualCuspSource.cusp_lift_exists
      (H := nativeFamily F ζ hζ R P)
      (S.atlasLevel (cofinalLevel F ζ hζ V)) (S.level_matching _) j
      (Y / (cuspOffset F ζ hζ R P S V j).val) x hx)
  else Quotient.out x

def fullCoordinate (j : NativeCusp F ζ hζ R P S V) (Y : ℝ)
    (x : KPSmoothLocalQuotientCharts.X F ζ hζ) : FullOmega F ζ hζ (nativeDatum F ζ hζ) :=
  Quotient.mk _ (⟨framedNormalization F ζ hζ (nativeDatum F ζ hζ)
    (nativeDisintegration F ζ hζ R P S V).radial
    (KPMsActualCuspSource.rationalLift F ζ hζ
      (((nativeAtlas F ζ hζ R P S V).cuspAtlas j.1).representative j.2))
    (actualFrame F ζ hζ R P S V j Y x),
    (framedNormalization_normOne_continuous F ζ hζ (nativeDatum F ζ hζ)
      (nativeDisintegration F ζ hζ R P S V).radial _).1 _⟩ :
        NormOne F ζ hζ (nativeDatum F ζ hζ))

def fullShell (Y : ℝ) : Measure (FullOmega F ζ hζ (nativeDatum F ζ hζ)) :=
  ∑ j : NativeCusp F ζ hζ R P S V,
    ENNReal.ofReal (2 * Y) • Measure.map (fullCoordinate F ζ hζ R P S V j Y)
      (R.quotientHaar.restrict (cuspShell F ζ hζ R P S V j Y))

def weightedBeta : Measure (KPMsFixedHaarDisintegration.Omega (nativeAtlas F ζ hζ R P S V)) :=
  (nativeDisintegration F ζ hζ R P S V).beta.withDensity
    (fun ω => ENNReal.ofReal (cuspOffset F ζ hζ R P S V ω.1).val)

end DedekindZetaZeroFree.KPMsNativeOffsetMass

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.CuspShells.CoordinateMeasurability
section







noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open scoped Classical NumberField Topology ENNReal NNReal
open MeasureTheory
namespace DedekindZetaZeroFree.KPMsNativeOffsetMass
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (S : NativeRecipe F ζ hζ R P) (V : KPMsActualAngularSource.Level F ζ hζ)

namespace CoordinateProof
open KPMsActualAngularSource KPMsActualCuspSource
open KPMsActualAngularDomainSource KPMsActualAngularTransitionSource KPMsActualAngularDescentSource
open KPMsResidualTailRestoration.SharpConstantTerm
open KPMsResidualTailRestoration.OutgoingTailL2.CoordinateDescent
open KPAdelicCoverRestrictedProduct

 def nativeFullDomain (j : NativeCusp F ζ hζ R P S V) (Y : ℝ) : Set (KPMsActualAngularSource.G F ζ hζ) :=
  {g | ∃ (a : KPSmoothActualFlowData.GInfinity F) (p : KPCuspCharts.Cross F)
    (t : ℝ) (ε : rootsOfUnity 3 F)
    (u : KPGlobalTorusFunctionData.globalLevel F ζ hζ (cofinalLevel F ζ hζ V)),
    KPMsFixedHaarDisintegration.logHeight (F := F) Y < t ∧
    KPMsFixedHaarDisintegration.archBasepoint F a =
      KPCuspSiegel.action F
        (((nativeAtlas F ζ hζ R P S V).cuspAtlas j.1).representative j.2)
        (KPCuspCharts.toArch F (p,t)) ∧
    g = KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a *
      ((nativeAtlas F ζ hζ R P S V).representative j.1).val *
      KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε * u.val}

 theorem nativeDomainProjects
    (j : NativeCusp F ζ hζ R P S V) (Y : ℝ)
    (g : KPMsActualAngularSource.G F ζ hζ) (hg : g ∈ nativeFullDomain F ζ hζ R P S V j Y) :
    KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g ∈ KPMsActualCuspSource.cuspEnd (H := nativeFamily F ζ hζ R P) (S.atlasLevel (cofinalLevel F ζ hζ V)) j Y := by
  obtain ⟨a,p,t,ε,u,ht,ha,rfl⟩ := hg
  have hu : (u.val : KPMsActualAngularSource.G F ζ hζ) ∈ (S.atlasLevel (cofinalLevel F ζ hζ V)).toOpenSubgroup.toSubgroup.map
      (KPFiniteCuspAtlas.FiniteCover F ζ hζ).subtype := by
    simpa only [← S.level_matching (cofinalLevel F ζ hζ V)] using u.property
  obtain ⟨v,hv,hu⟩ := hu
  let v' : (S.atlasLevel (cofinalLevel F ζ hζ V)).toOpenSubgroup := ⟨v,hv⟩
  let c : KPFiniteCuspAtlas.FiniteCover F ζ hζ :=
    (nativeAtlas F ζ hζ R P S V).representative j.1 *
      KPCuspGenuineMonodromy.central F ζ hζ ε * v
  have he : KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a *
      ((nativeAtlas F ζ hζ R P S V).representative j.1).val *
      KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε * u.val =
        KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a * c.val := by
    rw [← hu]
    simp only [c, Subgroup.coe_mul, mul_assoc]
    rfl
  rw [he]
  unfold KPMsActualCuspSource.cuspEnd
  simp only [Set.mem_preimage]
  rw [P.formula]
  have hc : (Quotient.mk (KPFiniteCuspAtlas.sphericalRelation F ζ hζ (S.atlasLevel (cofinalLevel F ζ hζ V)))
      (KPMsFixedHaarDisintegration.archBasepoint F a,c)) =
      Quotient.mk _ (KPMsFixedHaarDisintegration.archBasepoint F a,
        (nativeAtlas F ζ hζ R P S V).representative j.1) := by
    apply Eq.symm
    apply Quotient.sound
    refine ⟨1, ε, v', by simp, ?_⟩
    simp only [map_one, one_mul]
    change c = KPCuspGenuineMonodromy.central F ζ hζ ε *
      (nativeAtlas F ζ hζ R P S V).representative j.1 * v
    unfold c
    congr 1
    apply Subtype.ext
    exact Subgroup.mem_center_iff.mp
      (KPAdelicCoverRestrictedProduct.pglCentralInjection_central F ζ hζ
        ⟨ε, rfl⟩) _
  rw [hc]
  refine ⟨KPCuspSiegel.projection F _
    (KPMsFixedHaarDisintegration.archBasepoint F a), ?_, rfl⟩
  refine ⟨KPMsFixedHaarDisintegration.archBasepoint F a, ?_, rfl⟩
  refine ⟨KPCuspCharts.toArch F (p,t), ?_, ha.symm⟩
  change KPMsFixedHaarDisintegration.logHeight (F := F) Y <
    KPCuspLogShape.meanHeight _ (KPCuspCharts.toArch F (p,t))
  rw [KPCuspCharts.toArch_meanHeight F (KPCuspLogShape.dimension_pos F (nativeFamily F ζ hζ R P).totallyComplex)]
  exact ht

private theorem nativeArchConstraint
    (j : NativeCusp F ζ hζ R P S V) (Y : ℝ)
    (a : KPSmoothActualFlowData.GInfinity F) :
    (∃ (p : KPCuspCharts.Cross F) (t : ℝ),
      KPMsFixedHaarDisintegration.logHeight (F := F) Y < t ∧
      KPMsFixedHaarDisintegration.archBasepoint F a =
        KPCuspSiegel.action F
          (((nativeAtlas F ζ hζ R P S V).cuspAtlas j.1).representative j.2)
          (KPCuspCharts.toArch F (p,t))) ↔
    KPMsFixedHaarDisintegration.archBasepoint F a ∈
      KPCuspSiegel.highCusp F
        (((nativeAtlas F ζ hζ R P S V).cuspAtlas j.1).representative j.2)
        (KPMsFixedHaarDisintegration.logHeight (F := F) Y) := by
  have hd := KPCuspLogShape.dimension_pos F (nativeFamily F ζ hζ R P).totallyComplex
  constructor
  · rintro ⟨p,t,ht,ha⟩
    refine ⟨KPCuspCharts.toArch F (p,t), ?_, ha.symm⟩
    change KPMsFixedHaarDisintegration.logHeight (F := F) Y <
      KPCuspLogShape.meanHeight _ (KPCuspCharts.toArch F (p,t))
    rwa [KPCuspCharts.toArch_meanHeight F hd]
  · rintro ⟨z,hz,he⟩
    let c := (KPCuspCharts.toArchHomeomorph F hd).symm z
    have hc : KPCuspCharts.toArch F c = z :=
      (KPCuspCharts.toArchHomeomorph F hd).apply_symm_apply z
    refine ⟨c.1,c.2,?_,?_⟩
    · rw [← KPCuspCharts.toArch_meanHeight F hd c, hc]
      exact hz
    · rw [show (c.1,c.2) = c from rfl, hc]
      exact he.symm

private theorem nativeArchOpen
    (j : NativeCusp F ζ hζ R P S V) (Y : ℝ) :
    IsOpen {a : KPSmoothActualFlowData.GInfinity F |
      ∃ (p : KPCuspCharts.Cross F) (t : ℝ),
        KPMsFixedHaarDisintegration.logHeight (F := F) Y < t ∧
        KPMsFixedHaarDisintegration.archBasepoint F a =
          KPCuspSiegel.action F
            (((nativeAtlas F ζ hζ R P S V).cuspAtlas j.1).representative j.2)
            (KPCuspCharts.toArch F (p,t))} := by
  have he : {a : KPSmoothActualFlowData.GInfinity F |
      ∃ (p : KPCuspCharts.Cross F) (t : ℝ),
        KPMsFixedHaarDisintegration.logHeight (F := F) Y < t ∧
        KPMsFixedHaarDisintegration.archBasepoint F a =
          KPCuspSiegel.action F
            (((nativeAtlas F ζ hζ R P S V).cuspAtlas j.1).representative j.2)
            (KPCuspCharts.toArch F (p,t))} =
      KPMsFixedHaarDisintegration.archBasepoint F ⁻¹'
        KPCuspSiegel.highCusp F
          (((nativeAtlas F ζ hζ R P S V).cuspAtlas j.1).representative j.2)
          (KPMsFixedHaarDisintegration.logHeight (F := F) Y) := by
    ext a
    exact nativeArchConstraint F ζ hζ R P S V j Y a
  rw [he]
  exact (KPCuspSiegel.isOpen_highCusp F _ _).preimage continuous_archBasepoint

 def nativeFiniteDomain (j : NativeCusp F ζ hζ R P S V) : Set (KPFiniteCuspAtlas.FiniteCover F ζ hζ) :=
  ⋃ ε : rootsOfUnity 3 F,
    (fun u => (nativeAtlas F ζ hζ R P S V).representative j.1 *
      KPCuspGenuineMonodromy.central F ζ hζ ε * u) ''
        ((S.atlasLevel (cofinalLevel F ζ hζ V)).toOpenSubgroup : Set (KPFiniteCuspAtlas.FiniteCover F ζ hζ))

private theorem nativeFiniteOpen (j : NativeCusp F ζ hζ R P S V) :
    IsOpen (nativeFiniteDomain F ζ hζ R P S V j) := by
  letI : IsTopologicalGroup (KPMsActualAngularSource.G F ζ hζ) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
  apply isOpen_iUnion
  intro ε
  exact (Homeomorph.mulLeft _).isOpenMap _ (S.atlasLevel (cofinalLevel F ζ hζ V)).toOpenSubgroup.isOpen

private theorem nativeDomainProduct (j : NativeCusp F ζ hζ R P S V) (Y : ℝ)
    (e : (KPSmoothActualFlowData.GInfinity F × KPFiniteCuspAtlas.FiniteCover F ζ hζ) ≃ₜ* KPMsActualAngularSource.G F ζ hζ)
    (he : ∀ a c, e (a,c) = KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a * c.val) :
    nativeFullDomain F ζ hζ R P S V j Y = e ''
      ({a | ∃ (p : KPCuspCharts.Cross F) (t : ℝ),
        KPMsFixedHaarDisintegration.logHeight (F := F) Y < t ∧
        KPMsFixedHaarDisintegration.archBasepoint F a =
          KPCuspSiegel.action F (((nativeAtlas F ζ hζ R P S V).cuspAtlas j.1).representative j.2)
            (KPCuspCharts.toArch F (p,t))} ×ˢ nativeFiniteDomain F ζ hζ R P S V j) := by
  ext g
  constructor
  · rintro ⟨a,p,t,ε,u,ht,ha,hg⟩
    have hu : (u.val : KPMsActualAngularSource.G F ζ hζ) ∈ (S.atlasLevel (cofinalLevel F ζ hζ V)).toOpenSubgroup.toSubgroup.map
        (KPFiniteCuspAtlas.FiniteCover F ζ hζ).subtype := by
      simpa only [← S.level_matching (cofinalLevel F ζ hζ V)] using u.property
    obtain ⟨v,hv,hu⟩ := hu
    refine ⟨(a, (nativeAtlas F ζ hζ R P S V).representative j.1 *
      KPCuspGenuineMonodromy.central F ζ hζ ε * v), ⟨⟨p,t,ht,ha⟩, ?_⟩, ?_⟩
    · exact Set.mem_iUnion.mpr ⟨ε, ⟨v,hv,rfl⟩⟩
    · rw [he, hg, ← hu]
      simp only [Subgroup.coe_mul, mul_assoc]
      rfl
  · rintro ⟨⟨a,c⟩,⟨⟨p,t,ht,ha⟩,hc⟩,rfl⟩
    obtain ⟨ε,v,hv,hc⟩ := Set.mem_iUnion.mp hc
    have hu : v.val ∈ KPGlobalTorusFunctionData.globalLevel F ζ hζ (cofinalLevel F ζ hζ V) := by
      rw [S.level_matching (cofinalLevel F ζ hζ V)]
      exact ⟨v,hv,rfl⟩
    refine ⟨a,p,t,ε,⟨v.val,hu⟩,ht,ha,?_⟩
    change (nativeAtlas F ζ hζ R P S V).representative j.1 *
      KPCuspGenuineMonodromy.central F ζ hζ ε * v = c at hc
    rw [he, ← hc]
    simp only [Subgroup.coe_mul, mul_assoc]
    rfl

 theorem nativeDomainOpen (j : NativeCusp F ζ hζ R P S V) (Y : ℝ) :
    IsOpen (nativeFullDomain F ζ hζ R P S V j Y) := by
  obtain ⟨e,he⟩ := product_splitting (F := F) (ζ := ζ) (hζ := hζ)
  rw [nativeDomainProduct F ζ hζ R P S V j Y e he]
  exact e.toHomeomorph.isOpenMap _
    ((nativeArchOpen F ζ hζ R P S V j Y).prod (nativeFiniteOpen F ζ hζ R P S V j))

private theorem nativeLevelProjection (u : KPGlobalTorusFunctionData.globalLevel F ζ hζ (cofinalLevel F ζ hζ V)) :
    KPCuspGenuineMonodromy.finiteProjection F ζ hζ u.val ∈
      (S.atlasLevel (cofinalLevel F ζ hζ V)).toOpenSubgroup.toSubgroup.map (KPCuspGenuineMonodromy.finiteBase F ζ hζ) := by
  have hu : u.val ∈ (S.atlasLevel (cofinalLevel F ζ hζ V)).toOpenSubgroup.toSubgroup.map
      (KPFiniteCuspAtlas.FiniteCover F ζ hζ).subtype := by
    simpa only [← S.level_matching (cofinalLevel F ζ hζ V)] using u.property
  obtain ⟨w, hw, hwu⟩ := hu
  exact ⟨w, hw, congrArg (KPCuspGenuineMonodromy.finiteProjection F ζ hζ) hwu⟩

private theorem nativeFrameComponent
    (j : NativeCusp F ζ hζ R P S V)
    (a₁ a₂ : KPSmoothActualFlowData.GInfinity F)
    (ε₁ ε₂ : rootsOfUnity 3 F)
    (u₁ u₂ : KPGlobalTorusFunctionData.globalLevel F ζ hζ (cofinalLevel F ζ hζ V))
    (γ : KPCuspArithmetic.PGL2 F)
    (he : rationalLift F ζ hζ γ *
      (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a₁ *
        ((nativeAtlas F ζ hζ R P S V).representative j.1).val *
        KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε₁ * u₁.val) =
      KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a₂ *
        ((nativeAtlas F ζ hζ R P S V).representative j.1).val *
        KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε₂ * u₂.val) :
    γ ∈ KPCuspGenuineMonodromy.Component F ζ hζ (S.atlasLevel (cofinalLevel F ζ hζ V))
      ((nativeAtlas F ζ hζ R P S V).representative j.1) := by
  have hp := congrArg (KPCuspGenuineMonodromy.finiteProjection F ζ hζ) he
  simp only [map_mul, KPMsActualCuspSource.finiteProjection_rationalLift, KPMsActualCuspSource.finiteProjection_insertion,
    KPMsActualAngularTransitionSource.finiteProjection_centre, one_mul, mul_one] at hp
  let c := KPCuspGenuineMonodromy.finiteBase F ζ hζ
    ((nativeAtlas F ζ hζ R P S V).representative j.1)
  let w := KPCuspGenuineMonodromy.finiteProjection F ζ hζ u₂.val *
    (KPCuspGenuineMonodromy.finiteProjection F ζ hζ u₁.val)⁻¹
  change KPFiniteComponents.diagonal F γ ∈
    (((S.atlasLevel (cofinalLevel F ζ hζ V)).toOpenSubgroup.toSubgroup.map (KPCuspGenuineMonodromy.finiteBase F ζ hζ)).map
      (MulAut.conj c).toMonoidHom)
  refine ⟨w, ?_, ?_⟩
  · exact Subgroup.mul_mem _ (nativeLevelProjection F ζ hζ R P S V u₂)
      (Subgroup.inv_mem _ (nativeLevelProjection F ζ hζ R P S V u₁))
  · change c * w * c⁻¹ = KPFiniteComponents.diagonal F γ
    change KPFiniteComponents.diagonal F γ * (c * _) = c * _ at hp
    dsimp [w]
    calc
      _ = (c * KPCuspGenuineMonodromy.finiteProjection F ζ hζ u₂.val) *
          (c * KPCuspGenuineMonodromy.finiteProjection F ζ hζ u₁.val)⁻¹ := by group
      _ = KPFiniteComponents.diagonal F γ := by rw [← hp]; group

private theorem nativeHighTransition
    (j : NativeCusp F ζ hζ R P S V) (Y : ℝ)
    (hY : KPMsFixedHaarDisintegration.AdmissibleCutoff (nativeAtlas F ζ hζ R P S V) Y)
    (a₁ a₂ : KPSmoothActualFlowData.GInfinity F)
    (p₁ p₂ : KPCuspCharts.Cross F) (t₁ t₂ : ℝ)
    (ε₁ ε₂ : rootsOfUnity 3 F)
    (u₁ u₂ : KPGlobalTorusFunctionData.globalLevel F ζ hζ (cofinalLevel F ζ hζ V))
    (ht₁ : KPMsFixedHaarDisintegration.logHeight (F := F) Y < t₁)
    (ht₂ : KPMsFixedHaarDisintegration.logHeight (F := F) Y < t₂)
    (ha₁ : KPMsFixedHaarDisintegration.archBasepoint F a₁ =
      KPCuspSiegel.action F (((nativeAtlas F ζ hζ R P S V).cuspAtlas j.1).representative j.2)
        (KPCuspCharts.toArch F (p₁,t₁)))
    (ha₂ : KPMsFixedHaarDisintegration.archBasepoint F a₂ =
      KPCuspSiegel.action F (((nativeAtlas F ζ hζ R P S V).cuspAtlas j.1).representative j.2)
        (KPCuspCharts.toArch F (p₂,t₂)))
    (γ : KPCuspArithmetic.PGL2 F)
    (he : rationalLift F ζ hζ γ *
      (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a₁ *
        ((nativeAtlas F ζ hζ R P S V).representative j.1).val *
        KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε₁ * u₁.val) =
      KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a₂ *
        ((nativeAtlas F ζ hζ R P S V).representative j.1).val *
        KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε₂ * u₂.val) :
    γ • (((nativeAtlas F ζ hζ R P S V).cuspAtlas j.1).cusp j.2) =
      (((nativeAtlas F ζ hζ R P S V).cuspAtlas j.1).cusp j.2) := by
  let c := (nativeAtlas F ζ hζ R P S V).representative j.1
  have hlevel_arch (u : KPGlobalTorusFunctionData.globalLevel F ζ hζ (cofinalLevel F ζ hζ V)) :
      PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ u.val = 1 := by
    have hu : u.val ∈ (S.atlasLevel (cofinalLevel F ζ hζ V)).toOpenSubgroup.toSubgroup.map
        (KPFiniteCuspAtlas.FiniteCover F ζ hζ).subtype := by
      simpa only [← S.level_matching (cofinalLevel F ζ hζ V)] using u.property
    obtain ⟨w, hw, hwu⟩ := hu
    change PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ u.val = 1
    rw [← hwu]
    change PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ w.val = 1
    funext v
    rw [KPMsActualCuspSource.projection_compare]
    have h := MonoidHom.mem_ker.mp w.property
    rw [h]
    exact map_one _
  have hfinite_arch (w : KPFiniteCuspAtlas.FiniteCover F ζ hζ) :
      PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ w.val = 1 := by
    funext v
    rw [KPMsActualCuspSource.projection_compare]
    rw [MonoidHom.mem_ker.mp w.property]
    exact map_one _
  have hcentre_arch (ε : rootsOfUnity 3 F) :
      PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ
        (KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε) = 1 :=
    hfinite_arch (KPCuspGenuineMonodromy.central F ζ hζ ε)
  have hp := congrArg (PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ) he
  simp only [map_mul, KPMsActualCuspSource.rationalLift_archProjection,
    PGLComplex.AdelicSlicesRaw.archProjection_archimedeanInsertion,
    hfinite_arch, hlevel_arch, hcentre_arch, mul_one] at hp
  have hi (a : KPSmoothActualFlowData.GInfinity F) :
      PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ
        (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a) = a :=
    PGLComplex.AdelicSlicesRaw.archProjection_archimedeanInsertion F ζ hζ a
  rw [hi, hi] at hp
  have hbp : KPCuspSiegel.action F γ (KPMsFixedHaarDisintegration.archBasepoint F a₁) =
      KPMsFixedHaarDisintegration.archBasepoint F a₂ := by
    rw [← hp, KPMsActualCuspSource.archBasepoint_rational_mul]
  have hγ := nativeFrameComponent F ζ hζ R P S V j a₁ a₂ ε₁ ε₂ u₁ u₂ γ he
  apply atlas_high_overlap_stabilizes_cusp (nativeAtlas F ζ hζ R P S V) j Y hY
    ⟨γ, hγ⟩ (KPMsFixedHaarDisintegration.archBasepoint F a₁)
  · rw [ha₁]
    refine ⟨KPCuspCharts.toArch F (p₁,t₁), ?_, rfl⟩
    change KPMsFixedHaarDisintegration.logHeight (F := F) Y < _
    rw [KPCuspCharts.toArch_meanHeight F (KPCuspLogShape.dimension_pos F (nativeFamily F ζ hζ R P).totallyComplex)]
    exact ht₁
  · change KPCuspSiegel.action F γ _ ∈ _
    rw [hbp, ha₂]
    refine ⟨KPCuspCharts.toArch F (p₂,t₂), ?_, rfl⟩
    change KPMsFixedHaarDisintegration.logHeight (F := F) Y < _
    rw [KPCuspCharts.toArch_meanHeight F (KPCuspLogShape.dimension_pos F (nativeFamily F ζ hζ R P).totallyComplex)]
    exact ht₂

 theorem nativeFrameInvariant (j : NativeCusp F ζ hζ R P S V) (Y : ℝ)
    (hY : KPMsFixedHaarDisintegration.AdmissibleCutoff (nativeAtlas F ζ hζ R P S V) Y)
    (a b : KPMsActualAngularSource.G F ζ hζ) (ha : a ∈ nativeFullDomain F ζ hζ R P S V j Y) (hb : b ∈ nativeFullDomain F ζ hζ R P S V j Y)
    (he : KPSmoothLocalQuotientCharts.quotientMap F ζ hζ a =
      KPSmoothLocalQuotientCharts.quotientMap F ζ hζ b) :
    framedFullAngular F ζ hζ (nativeDatum F ζ hζ) (nativeDisintegration F ζ hζ R P S V).radial
        (KPMsActualCuspSource.rationalLift F ζ hζ (((nativeAtlas F ζ hζ R P S V).cuspAtlas j.1).representative j.2)) a =
      framedFullAngular F ζ hζ (nativeDatum F ζ hζ) (nativeDisintegration F ζ hζ R P S V).radial
        (KPMsActualCuspSource.rationalLift F ζ hζ (((nativeAtlas F ζ hζ R P S V).cuspAtlas j.1).representative j.2)) b := by
  obtain ⟨η,rfl⟩ := (full_quotient_eq_iff_rational_left a b).mp he
  obtain ⟨a₁,p₁,t₁,ε₁,u₁,ht₁,ha₁,he₁⟩ := ha
  obtain ⟨a₂,p₂,t₂,ε₂,u₂,ht₂,ha₂,he₂⟩ := hb
  have hfix := nativeHighTransition F ζ hζ R P S V j Y hY a₁ a₂ p₁ p₂ t₁ t₂
    ε₁ ε₂ u₁ u₂ ht₁ ht₂ ha₁ ha₂ η (he₁ ▸ he₂)
  let σ := ((nativeAtlas F ζ hζ R P S V).cuspAtlas j.1).representative j.2
  obtain ⟨y,x,hupper⟩ := rational_upper_literal_factorization F ζ hζ (σ⁻¹ * η * σ)
    (KPMsActualAngularTransitionSource.cusp_fixing_upper F _ σ η
      (((nativeAtlas F ζ hζ R P S V).cuspAtlas j.1).representative_formula j.2) hfix)
  apply Eq.symm
  apply framedFullAngular_upper_transition F ζ hζ (nativeDatum F ζ hζ)
    (nativeDisintegration F ζ hζ R P S V).radial (KPMsActualCuspSource.rationalLift F ζ hζ (((nativeAtlas F ζ hζ R P S V).cuspAtlas j.1).representative j.2)) a _ y x
  rw [← hupper, KPMsActualAngularTransitionSource.rationalLift_mul, KPMsActualAngularTransitionSource.rationalLift_mul, KPMsActualAngularTransitionSource.rationalLift_inv]
  dsimp [σ]
  group

 theorem actualFrame_spec (j : NativeCusp F ζ hζ R P S V) (Y : ℝ)
    (x : KPSmoothLocalQuotientCharts.X F ζ hζ)
    (hx : x ∈ KPMsActualCuspSource.cuspEnd (H := nativeFamily F ζ hζ R P)
      (S.atlasLevel (cofinalLevel F ζ hζ V)) j (Y / (cuspOffset F ζ hζ R P S V j).val)) :
    KPSmoothLocalQuotientCharts.quotientMap F ζ hζ (actualFrame F ζ hζ R P S V j Y x) = x ∧
      actualFrame F ζ hζ R P S V j Y x ∈ nativeFullDomain F ζ hζ R P S V j
        (Y / (cuspOffset F ζ hζ R P S V j).val) := by
  rw [actualFrame, dif_pos hx]
  exact (Classical.choose_spec (KPMsActualCuspSource.cusp_lift_exists
    (H := nativeFamily F ζ hζ R P) (S.atlasLevel (cofinalLevel F ζ hζ V))
    (S.level_matching (cofinalLevel F ζ hζ V)) j _ x hx)).2

 theorem nativeDomainImage (j : NativeCusp F ζ hζ R P S V) (Y : ℝ) :
    KPSmoothLocalQuotientCharts.quotientMap F ζ hζ '' nativeFullDomain F ζ hζ R P S V j
      (Y / (cuspOffset F ζ hζ R P S V j).val) =
    KPMsActualCuspSource.cuspEnd (H := nativeFamily F ζ hζ R P)
      (S.atlasLevel (cofinalLevel F ζ hζ V)) j (Y / (cuspOffset F ζ hζ R P S V j).val) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨g,hg,rfl⟩
    exact nativeDomainProjects F ζ hζ R P S V j _ g hg
  · intro x hx
    have hf := actualFrame_spec F ζ hζ R P S V j Y x hx
    exact ⟨actualFrame F ζ hζ R P S V j Y x,hf.2,hf.1⟩

 theorem fullCoordinate_continuousOn_end
    (j : NativeCusp F ζ hζ R P S V) (Y : ℝ)
    (hY : OffsetAdmissible F ζ hζ R P S V Y) :
    ContinuousOn (fullCoordinate F ζ hζ R P S V j Y)
      (KPMsActualCuspSource.cuspEnd (H := nativeFamily F ζ hζ R P)
        (S.atlasLevel (cofinalLevel F ζ hζ V)) j (Y / (cuspOffset F ζ hζ R P S V j).val)) := by
  letI : IsTopologicalGroup (KPMsActualAngularSource.G F ζ hζ) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
  let q := KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
  let Z := Y / (cuspOffset F ζ hζ R P S V j).val
  have hq : Continuous q := continuous_quotient_mk'
  have hqo : IsOpenMap q := isOpenMap_quotient_mk'_mul
  have hs : ∀ x ∈ q '' nativeFullDomain F ζ hζ R P S V j Z,
      actualFrame F ζ hζ R P S V j Y x ∈ nativeFullDomain F ζ hζ R P S V j Z ∧
      q (actualFrame F ζ hζ R P S V j Y x) = x := by
    intro x hx
    rw [nativeDomainImage F ζ hζ R P S V j Y] at hx
    exact ⟨(actualFrame_spec F ζ hζ R P S V j Y x hx).2,
      (actualFrame_spec F ζ hζ R P S V j Y x hx).1⟩
  have hc := continuousOn_section_of_fiber_invariance hq hqo
    (nativeDomainOpen F ζ hζ R P S V j Z) hs
    (framedFullAngular_continuous F ζ hζ (nativeDatum F ζ hζ)
      (nativeDisintegration F ζ hζ R P S V).radial
      (KPMsActualCuspSource.rationalLift F ζ hζ
        (((nativeAtlas F ζ hζ R P S V).cuspAtlas j.1).representative j.2))).continuousOn
    (fun a ha b hb he => nativeFrameInvariant F ζ hζ R P S V j Z (hY j) a b ha hb he)
  rw [nativeDomainImage F ζ hζ R P S V j Y] at hc
  exact hc

end CoordinateProof

theorem fullCoordinate_aemeasurable
    (j : NativeCusp F ζ hζ R P S V) (Y : ℝ)
    (hY : OffsetAdmissible F ζ hζ R P S V Y) :
    AEMeasurable (fullCoordinate F ζ hζ R P S V j Y)
      (R.quotientHaar.restrict (cuspShell F ζ hζ R P S V j Y)) := by
  have hc := CoordinateProof.fullCoordinate_continuousOn_end F ζ hζ R P S V j Y hY
  letI : BorelSpace (KPMsActualAngularSource.FullOmega F ζ hζ (nativeDatum F ζ hζ)) := ⟨rfl⟩
  have he : IsOpen (KPMsActualCuspSource.cuspEnd (H := nativeFamily F ζ hζ R P)
      (S.atlasLevel (cofinalLevel F ζ hζ V)) j (Y / (cuspOffset F ζ hζ R P S V j).val)) := by
    rw [← CoordinateProof.nativeDomainImage F ζ hζ R P S V j Y]
    letI : IsTopologicalGroup (KPMsActualAngularSource.G F ζ hζ) :=
      (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
    exact isOpenMap_quotient_mk'_mul _ (CoordinateProof.nativeDomainOpen F ζ hζ R P S V j _)
  exact (hc.aemeasurable he.measurableSet).mono_set (fun _ hx => hx.1)

end DedekindZetaZeroFree.KPMsNativeOffsetMass

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.ComplexTraceMeasureParameters
section








noncomputable section
open scoped NumberField Classical ENNReal
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.TraceHaarTransport
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem traceHaarTransport_exists (R : PrincipalMellin.ActualRecipe S η) :
    Nonempty (MomentSources.TraceHaarTransport R) := by
  obtain ⟨μ, ν, hμ, hν, he⟩ := probe_polar_factors R
  letI : ∀ p, (μ p).IsHaarMeasure := hμ
  letI : ∀ w, (ν w).IsHaarMeasure := hν
  refine ⟨{
    signedUniformizer := signedUniformizer R
    finiteHaar := localNormalizedHaar F
    finiteHaar_add := fun p => inferInstance
    finite_mass := finite_trace_mass
    complexHaar := KPCplxCharacterHaar.characterHaar standardComplexParameter
    complex_mass := standard_complex_mass
    finiteMultHaar := μ
    finiteMultHaar_isHaar := hμ
    angularHaar := ν
    angularHaar_isHaar := hν
    groupHaar := ThetaPositiveSheetMellin.productHaar R.A μ ν
    groupHaar_isHaar := inferInstance
    polar_transport := rfl
    disintegration := he
    section_independent := section_integral R }⟩
end DedekindZetaZeroFree.TraceHaarTransport

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.TraceCharactersAndGaussShifts
section







namespace DedekindZetaZeroFree.ThetaExpansion
open MomentSources
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem trace_haar_transport_exists (R : PrincipalMellin.ActualRecipe S η)
    (hR : RootAligned R) : Nonempty (TraceHaarTransport R) := by
  exact TraceHaarTransport.traceHaarTransport_exists R

end DedekindZetaZeroFree.ThetaExpansion

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.OrdinaryAndGenuineFlatSections
section









noncomputable section
namespace DedekindZetaZeroFree.ThetaExpansion
open MomentSources NumberField MeasureTheory
open scoped Classical NumberField Topology
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

 theorem height_borel (R : PrincipalMellin.ActualRecipe S η)
    (t : KPGlobalTorusFunctionData.E F R.A.zeta12 R.A.primitive_zeta12) (x : KPAdeles F) (g : Group R) :
    iwasawaLogHeight R ((t.val * KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 x) * g) =
      Real.log ((KPGlobalTorusFunctionData.delta F R.A.zeta12 R.A.primitive_zeta12 t : NNReal) : ℝ) + iwasawaLogHeight R g := by
  unfold iwasawaLogHeight
  rw [KPGlobalTorusBorelTwistCompatibility.iwasawaNorm_borel_mul]
  simp only [Units.val_mul, NNReal.coe_mul]
  exact Real.log_mul (by exact_mod_cast Units.ne_zero _) (by exact_mod_cast Units.ne_zero _)

 theorem height_compact (R : PrincipalMellin.ActualRecipe S η)
    (g : Group R) (k : fullProductCompact R) : iwasawaLogHeight R (g * k.val) = iwasawaLogHeight R g := by
  unfold iwasawaLogHeight
  have h := KPGlobalTorusBorelTwistCompatibility.iwasawaNorm_right_compact F R.A.zeta12 R.A.primitive_zeta12 (fullProductIwasawaData R) g k
  rw [h]

 theorem height_one (R : PrincipalMellin.ActualRecipe S η) : iwasawaLogHeight R 1 = 0 := by
  unfold iwasawaLogHeight
  have h := KPGlobalTorusBorelTwistCompatibility.iwasawaNorm_compact F R.A.zeta12 R.A.primitive_zeta12 (fullProductIwasawaData R) (1 : fullProductCompact R)
  change KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F R.A.zeta12 R.A.primitive_zeta12 (fullProductIwasawaData R) 1 = 1 at h
  rw [h]; simp

private theorem finite_compact_mem (R : PrincipalMellin.ActualRecipe S η)
    (p : KPFinitePlace F)
    (k : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p))
    (hk : k ∈ KPAdelicCoverRestrictedProduct.compact F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p)) :
    KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
      (KPAdelicCoverRestrictedProduct.localInjection F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) k) ∈ fullProductCompact R := by
  refine Subgroup.mem_map.mpr ⟨KPAdelicCoverRestrictedProduct.localToRestricted F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) k, ?_, rfl⟩
  intro v
  rw [KPAdelicCoverRestrictedProduct.localToRestricted, RestrictedProduct.mulSingleMonoidHom_apply,
    RestrictedProduct.coe_mulSingle_apply]
  rcases eq_or_ne v (Sum.inr p) with rfl | hne
  · rw [Pi.mulSingle_eq_same]; exact finite_compact_le_iwasawa_compact_factor R p hk
  · rw [Pi.mulSingle_eq_of_ne hne]; exact (iwasawaCompactFactor R v).one_mem

 def seedTwist (R : PrincipalMellin.ActualRecipe S η) (b : InducedSourceSeed R) (s : ℂ) : Functions R :=
  fun g => Complex.exp (s * (iwasawaLogHeight R g : ℂ)) * b.value g

 theorem twist_zero (R : PrincipalMellin.ActualRecipe S η) (b : InducedSourceSeed R) : seedTwist R b 0 = b.value := by
  ext g; simp [seedTwist]

private theorem twist_level (R : PrincipalMellin.ActualRecipe S η) (b : InducedSourceSeed R)
    (s : ℂ) (g u : Group R)
    (hu : u ∈ KPGlobalTorusFunctionData.globalLevel F R.A.zeta12 R.A.primitive_zeta12 b.level) :
    seedTwist R b s (g * u) = seedTwist R b s g := by
  unfold seedTwist
  rw [height_compact R g ⟨u, b.level_le hu⟩, b.fixed g u hu]

 theorem twist_induced (R : PrincipalMellin.ActualRecipe S η) (b : InducedSourceSeed R) (s : ℂ) :
    KPLiteralRaw.Induced F R.A.zeta12 R.A.primitive_zeta12 s (seedTwist R b s) := by
  refine ⟨⟨?_, ?_, b.level, twist_level R b s⟩, ?_⟩
  · exact ((continuous_const.mul (Complex.continuous_ofReal.comp (iwasawa_log_height_regular R).1)).cexp).mul b.induced.1.1
  · intro g
    exact ((contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((iwasawa_log_height_regular R).2 g))).cexp).mul (b.induced.1.2.1 g)
  · intro r x g
    unfold seedTwist
    rw [height_borel, b.induced.2 r x g]
    unfold KPGlobalExceptionalParameter.realLogPower
    rw [Complex.ofReal_add, mul_add, Complex.exp_add]
    simp only [add_zero]
    rw [show (1 / 2 + s) * (Real.log ((KPGlobalTorusFunctionData.delta F R.A.zeta12 R.A.primitive_zeta12 r.val : NNReal) : ℝ) : ℂ) =
      s * (Real.log ((KPGlobalTorusFunctionData.delta F R.A.zeta12 R.A.primitive_zeta12 r.val : NNReal) : ℝ) : ℂ) +
      (1 / 2) * (Real.log ((KPGlobalTorusFunctionData.delta F R.A.zeta12 R.A.primitive_zeta12 r.val : NNReal) : ℝ) : ℂ) by ring,
      Complex.exp_add]
    ring

 def seedFlat (R : PrincipalMellin.ActualRecipe S η) (b : InducedSourceSeed R) :
    KPLiteralRaw.Flat F R.A.zeta12 R.A.primitive_zeta12 (fullProductCompact R) := by
  refine ⟨seedTwist R b, twist_induced R b, ?_, ?_⟩
  · intro s t k
    have hN : KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 0 = 1 :=
      (KPGlobalTorusFunctionData.Nhom F R.A.zeta12 R.A.primitive_zeta12).map_one
    have hk : iwasawaLogHeight R k.val = 0 := by
      simpa [height_one] using height_compact R 1 k
    have ht := height_borel R t 0 k.val
    simp only [hN, mul_one, hk, add_zero] at ht
    rw [twist_zero]
    simp only [seedTwist, ht, KPGlobalExceptionalParameter.realLogPower]
  · rw [twist_zero]; exact b.kfinite

theorem induced_ordinary_central_covariance (R : PrincipalMellin.ActualRecipe S η)
    (s : ℂ) (f : Functions R)
    (hf : KPLiteralRaw.Induced F R.A.zeta12 R.A.primitive_zeta12 s f)
    (ε : rootsOfUnity 3 F) (g : Group R) :
    f (KPAdelicCoverRestrictedProduct.pglCentralInjection F R.A.zeta12 R.A.primitive_zeta12 ε * g) =
      (KPGlobalTorusFunctionData.iota F R.A.zeta12 R.A.primitive_zeta12 ε : ℂ) * f g := by
  let z := KPGlobalCenterRationalCharacter.centralRoot F R.A.zeta12 R.A.primitive_zeta12 ε
  let r : KPGlobalCenterRationalCharacter.R F R.A.zeta12 R.A.primitive_zeta12 :=
    ⟨z.val, Subgroup.mem_sup_right z.property⟩
  have hd : KPGlobalTorusFunctionData.delta F R.A.zeta12 R.A.primitive_zeta12 z.val = 1 := by
    apply Units.val_injective
    apply NNReal.rpow_left_injective (show (1 / 6 : ℝ) ≠ 0 by norm_num)
    change (KPGlobalCenterRationalCharacter.nu F R.A.zeta12 R.A.primitive_zeta12 z.val : NNReal) = (1 : NNReal) ^ (1 / 6 : ℝ)
    rw [KPGlobalCenterRationalCharacter.nu_centralRoot]; simp
  have hc := KPGlobalCenterRationalCharacter.lambdaR_genuine F R.A.zeta12 R.A.primitive_zeta12 ε r rfl
  have h := hf.2 r 0 g
  have hN : KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 0 = 1 :=
    (KPGlobalTorusFunctionData.Nhom F R.A.zeta12 R.A.primitive_zeta12).map_one
  have hz : z.val.val = KPAdelicCoverRestrictedProduct.pglCentralInjection F R.A.zeta12 R.A.primitive_zeta12 ε :=
    KPGlobalCenterRationalCharacter.centralRoot_formula F R.A.zeta12 R.A.primitive_zeta12 ε
  simpa only [r, hz, hN, mul_one,
    KPGlobalExceptionalParameter.realLogPower, hd, hc, Units.val_one, NNReal.coe_one,
    Real.log_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] using h

theorem additive_quotient_probability_haar_exists : ∃ dq : Measure (KPAdditiveQuotient F),
    dq.IsAddHaarMeasure ∧ dq Set.univ = 1 := by
  let dq : Measure (KPAdditiveQuotient F) := Measure.addHaarMeasure ⊤
  exact ⟨dq, inferInstance, Measure.addHaarMeasure_self (K₀ := ⊤)⟩

theorem admissible_flat_sources
    (R : PrincipalMellin.ActualRecipe S η) (hR : RootAligned R)
    (N : TraceHaarTransport R) : Nonempty (JointRootAlignedSources R N) := by
  obtain ⟨b⟩ := induced_source_seed_exists R hR
  obtain ⟨dq, hdq, hprob⟩ := additive_quotient_probability_haar_exists (F := F)
  refine ⟨{ aligned := hR, transport := N, transport_exact := rfl, sources := {
    K := fullProductCompact R
    iwasawa := full_product_compact_iwasawa R
    flat := fun _ => seedFlat R b
    finite_companions := ?_
    level := b.level
    common_level := fun _ => twist_level R b
    ordinary := fun _ s => induced_ordinary_central_covariance R s _ (twist_induced R b s)
    exterior_spherical := ?_
    dq := dq, quotientHaar := hdq, probability := hprob } }⟩
  · letI := SArithmeticData.sunitSixthPowerQuotient_finite F R.A
    exact Finite.of_equiv (PowerQuotient R.A.Rˣ 6)
      (LocalFieldTheory.nthPowerQuotientEquivOfMulEquiv R.A.U R.A.Rˣ 6 R.A.unitEquiv).symm.toEquiv
  · intro v s p hp k hk g
    change seedTwist R b s _ = seedTwist R b s g
    unfold seedTwist
    rw [height_compact R g ⟨_, finite_compact_mem R p k hk⟩, b.spherical p hp k hk g]
end DedekindZetaZeroFree.ThetaExpansion

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.Archimedean.FiniteDimensionalCompactOrbit
section






noncomputable section
open scoped Classical NumberField TensorProduct
open NumberField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
namespace DedekindZetaZeroFree.FourierContinuation.FaithfulSource.RepairedInducing
open MomentSources TensorActionSource KPGlobalTorusFiniteStages KPAdelicCoverRestrictedProduct
open KPCplxPrincipalSeriesCharts KPCplxIntertwinerEigenvalues
open _root_.DedekindZetaZeroFree.ThetaExpansion renaming archSectionHom → archSectionHom
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η) (N : TraceHaarTransport R)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)

theorem archCompact_has_su2 (w : InfinitePlace F)
    (k : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inl w))
    (hk : k ∈ ThetaExpansion.complexSU2Compact R w) :
    ∃ u : KPCplxCharacterHaar.ComplexSU2,
      k.epsilon = 1 ∧ complexMatrix R w k = KPCplxCharacterHaar.complexSU2Embedding u := by
  have hs : {x | ∃ u : KPCplxCharacterHaar.ComplexSU2, x = archSectionHom R w u} =
      ((archSectionHom R w).range : Set _) := by
    ext x
    exact ⟨fun ⟨u, hu⟩ => ⟨u, hu.symm⟩, fun ⟨u, hu⟩ => ⟨u, hu.symm⟩⟩
  change k ∈ Subgroup.closure {x | ∃ u, x = archSectionHom R w u} at hk
  rw [hs, Subgroup.closure_eq] at hk
  obtain ⟨u, rfl⟩ := hk
  refine ⟨u, rfl, ?_⟩
  apply Units.ext
  ext i j
  simp [complexMatrix, archSectionHom, Matrix.GeneralLinearGroup.map_apply]

def archFunction (w : InfinitePlace F) : PrincipalSeries positiveParameter →ₗ[ℂ] (Raw R → ℂ) where
  toFun f g := (KPSourceConvention.ordinaryGenuineCharacter F R.A.zeta12
    R.A.primitive_zeta12 (g (Sum.inl w)).epsilon : ℂ) * f (complexMatrix R w (g (Sum.inl w)))
  map_add' := by intros; ext g; exact mul_add _ _ _
  map_smul' := by intros; ext g; exact mul_left_comm _ _ _

theorem archValue_finite_space (w : InfinitePlace F) (f : Plus R N P C (Sum.inl w)) :
    ∃ U : Submodule ℂ (Raw R → ℂ), Module.Finite ℂ U ∧
      ∀ k : ThetaExpansion.fullProductCompactPreimage R,
        (fun g : Raw R => localValue R N P C (Sum.inl w) ((g * k.val) (Sum.inl w)) f) ∈ U := by
  obtain ⟨V, hV, hf, hstable, _⟩ := KPLiteralScalarArchHarmonicCore.finite_invariant_subspace
    positiveParameter f.val f.property
  letI := hV
  refine ⟨V.map (archFunction R w), inferInstance, ?_⟩
  intro k
  obtain ⟨u, he, hm⟩ := archCompact_has_su2 R w (k.val (Sum.inl w)) (k.property (Sum.inl w))
  let a : compactSubgroup := ⟨Matrix.ProjGenLinGroup.mk (KPCplxCharacterHaar.complexSU2Embedding u), ⟨u, rfl⟩⟩
  refine Submodule.mem_map.mpr ⟨KPCplxPrincipalSeriesCharts.pi positiveParameter a f.val, hstable a f.val hf, ?_⟩
  funext g
  change _ = localValue R N P C (Sum.inl w) (g (Sum.inl w) * k.val (Sum.inl w)) f
  have hmatrix : complexMatrix R w (g (Sum.inl w) * k.val (Sum.inl w)) =
      complexMatrix R w (g (Sum.inl w)) * KPCplxCharacterHaar.complexSU2Embedding u := by
    have hmul : complexMatrix R w (g (Sum.inl w) * k.val (Sum.inl w)) =
        complexMatrix R w (g (Sum.inl w)) * complexMatrix R w (k.val (Sum.inl w)) := by
      unfold complexMatrix
      change Matrix.GeneralLinearGroup.map _ (_ * _) = _
      exact map_mul _ _ _
    exact hmul.trans (congrArg (fun v => complexMatrix R w (g (Sum.inl w)) * v) hm)
  have heps : (g (Sum.inl w) * k.val (Sum.inl w)).epsilon = (g (Sum.inl w)).epsilon := by
    rw [KPLocalCover.mul_epsilon, KPLocalChartTopology.complex_sigmaTwo_eq_one, he]
    simp
  simp only [archFunction, LinearMap.coe_mk, AddHom.coe_mk, a, pi_mk, localValue]
  rw [hmatrix, heps]
  rfl

theorem pureArchProduct_finite_space (s : RestrictedTensorSimple.Level (bad R P C))
    (f : ∀ p : s.val, Plus R N P C p) :
    ∃ U : Submodule ℂ (Raw R → ℂ), Module.Finite ℂ U ∧
      ∀ k : ThetaExpansion.fullProductCompactPreimage R,
        (fun g : Raw R => pureArchProduct R N P C s f (g * k.val)) ∈ U := by
  choose U hU hmem using fun w => archValue_finite_space R N P C w
    (f ⟨Sum.inl w, s.property (arch_bad R P C w)⟩)
  obtain ⟨V, hV, hv⟩ := finite_product_space Finset.univ U (fun w _ => hU w)
  refine ⟨V, hV, ?_⟩
  intro k
  convert hv (fun w g => localValue R N P C (Sum.inl w) ((g * k.val) (Sum.inl w))
    (f ⟨Sum.inl w, s.property (arch_bad R P C w)⟩)) (fun w _ => hmem w k) using 1
  ext g
  simp [pureArchProduct]

end DedekindZetaZeroFree.FourierContinuation.FaithfulSource.RepairedInducing

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.RationalPeriodization.KFiniteness
section







noncomputable section
open scoped Classical NumberField TensorProduct
open NumberField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
namespace DedekindZetaZeroFree.FourierContinuation.FaithfulSource.RepairedInducing
open MomentSources TensorActionSource KPGlobalTorusFiniteStages KPAdelicCoverRestrictedProduct
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η) (N : TraceHaarTransport R)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "π₀" => fun g : Raw R => scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
  (amalgamation F R.A.zeta12 R.A.primitive_zeta12 g)

def rawPullback : Functions R →ₗ[ℂ] (Raw R → ℂ) where
  toFun f g := f (π₀ g)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem rawPullback_injective : Function.Injective (rawPullback R) := by
  intro f h he
  funext g
  induction g using QuotientGroup.induction_on with
  | H g =>
    induction g using QuotientGroup.induction_on with
    | H g => exact congrFun he g

private theorem finiteQuotient_val_mul (g h : Raw R) :
    (EisensteinReferenceSections.FiniteSourceTopology.finiteQuotient F R.A.zeta12 R.A.primitive_zeta12 (g*h)).val =
      (EisensteinReferenceSections.FiniteSourceTopology.finiteQuotient F R.A.zeta12 R.A.primitive_zeta12 g).val *
      (EisensteinReferenceSections.FiniteSourceTopology.finiteQuotient F R.A.zeta12 R.A.primitive_zeta12 h).val := by
  change (scalarQuotient F R.A.zeta12 R.A.primitive_zeta12)
    ((amalgamation F R.A.zeta12 R.A.primitive_zeta12)
      ((EisensteinReferenceSections.FiniteSourceTopology.finiteProjection F R.A.zeta12 R.A.primitive_zeta12) (g*h))) = _
  rw [map_mul, map_mul, map_mul]
  rfl

theorem finiteComponent_finite_space (x : PlusCore R N P C) :
    ∃ V : Submodule ℂ (Raw R → ℂ), Module.Finite ℂ V ∧
      ∀ k : ThetaExpansion.fullProductCompactPreimage R,
        (fun g : Raw R => scalarSourceEvaluator R N P C x
          (EisensteinReferenceSections.FiniteSourceTopology.finiteQuotient F R.A.zeta12 R.A.primitive_zeta12 (g*k.val)).val) ∈ V := by
  let J := EisensteinReferenceSections.FiniteSourceTopology.finiteQuotient F R.A.zeta12 R.A.primitive_zeta12 ''
    (ThetaExpansion.fullProductCompactPreimage R : Set _)
  let L : Functions R →ₗ[ℂ] (Raw R → ℂ) :=
    { toFun := fun f g => f (EisensteinReferenceSections.FiniteSourceTopology.finiteQuotient F R.A.zeta12 R.A.primitive_zeta12 g).val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let O := Set.range (fun b : J => KPLiteralRaw.rightAction F R.A.zeta12 R.A.primitive_zeta12
    b.val.val (scalarSourceEvaluator R N P C x))
  have hO : O.Finite := scalarSource_finiteOrbit_finite R N P C x
  let V := (Submodule.span ℂ O).map L
  letI : Module.Finite ℂ (Submodule.span ℂ O) := Module.Finite.of_fg (Submodule.fg_span hO)
  refine ⟨V, inferInstance, ?_⟩
  intro k
  let b : J := ⟨EisensteinReferenceSections.FiniteSourceTopology.finiteQuotient F R.A.zeta12 R.A.primitive_zeta12 k.val, ⟨k.val, k.property, rfl⟩⟩
  refine Submodule.mem_map.mpr ⟨_, Submodule.subset_span ⟨b, rfl⟩, ?_⟩
  funext g
  change scalarSourceEvaluator R N P C x (_ * _) = _
  rw [finiteQuotient_val_mul]

theorem pureSource_raw_finite_space (s : RestrictedTensorSimple.Level (bad R P C))
    (f : ∀ p : s.val, Plus R N P C p) :
    ∃ U : Submodule ℂ (Raw R → ℂ), Module.Finite ℂ U ∧
      ∀ k : ThetaExpansion.fullProductCompactPreimage R,
        (fun g : Raw R => scalarSourceEvaluator R N P C
          (RestrictedTensorSimple.stageInclusion _ _ _ s (PiTensorProduct.tprod ℂ f)) (π₀ (g*k.val))) ∈ U := by
  obtain ⟨A, hA, ha⟩ := pureArchProduct_finite_space R N P C s f
  obtain ⟨B, hB, hb⟩ := finiteComponent_finite_space R N P C
    (RestrictedTensorSimple.stageInclusion _ _ _ s (PiTensorProduct.tprod ℂ (finitePure R N P C s f)))
  letI := hA
  letI := hB
  refine ⟨functionProduct A B, functionProduct_finite _ _, ?_⟩
  intro k
  convert mul_mem_functionProduct A B (ha k) (hb k) using 1
  ext g
  exact scalarSource_pure_raw_factor R N P C s f (g*k.val)

theorem scalarSource_raw_finite_space (x : PlusCore R N P C) :
    ∃ U : Submodule ℂ (Raw R → ℂ), Module.Finite ℂ U ∧
      ∀ k : ThetaExpansion.fullProductCompactPreimage R,
        (fun g : Raw R => scalarSourceEvaluator R N P C x (π₀ (g*k.val))) ∈ U := by
  letI : Nonempty (RestrictedTensorSimple.Level (bad R P C)) := ⟨⟨bad R P C, le_rfl⟩⟩
  obtain ⟨s, z, rfl⟩ := Module.DirectLimit.exists_of x
  change ∃ U : Submodule ℂ (Raw R → ℂ), Module.Finite ℂ U ∧
    ∀ k : ThetaExpansion.fullProductCompactPreimage R,
      (fun g : Raw R => scalarSourceEvaluator R N P C (RestrictedTensorSimple.stageInclusion _ _ _ s z) (π₀ (g*k.val))) ∈ U
  induction z using PiTensorProduct.induction_on with
  | smul_tprod c f =>
    obtain ⟨U, hU, hu⟩ := pureSource_raw_finite_space R N P C s f
    refine ⟨U, hU, ?_⟩
    intro k
    convert U.smul_mem c (hu k) using 1
    ext g
    simp only [map_smul, Pi.smul_apply]
  | add x y hx hy =>
    obtain ⟨U, hU, hu⟩ := hx
    obtain ⟨V, hV, hv⟩ := hy
    letI := hU
    letI := hV
    refine ⟨U ⊔ V, inferInstance, ?_⟩
    intro k
    convert (U ⊔ V).add_mem
      (Submodule.mem_sup_left (hu k)) (Submodule.mem_sup_right (hv k)) using 1
    ext g
    simp only [map_add, Pi.add_apply]

theorem scalarSource_kfinite (x : PlusCore R N P C) :
    KPLiteralRaw.KFinite F R.A.zeta12 R.A.primitive_zeta12 (ThetaExpansion.fullProductCompact R)
      (scalarSourceEvaluator R N P C x) := by
  let f := scalarSourceEvaluator R N P C x
  let O := Set.range (fun k : ThetaExpansion.fullProductCompact R =>
    KPLiteralRaw.rightAction F R.A.zeta12 R.A.primitive_zeta12 k.val f)
  let W := Submodule.span ℂ O
  obtain ⟨U, hU, hu⟩ := scalarSource_raw_finite_space R N P C x
  letI := hU
  have hle : W.map (rawPullback R) ≤ U := by
    rw [Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨v, ⟨k, rfl⟩, rfl⟩
    obtain ⟨a, ha, he⟩ := k.property
    have heq : rawPullback R (KPLiteralRaw.rightAction F R.A.zeta12 R.A.primitive_zeta12 k.val f) =
        (fun g : Raw R => scalarSourceEvaluator R N P C x (π₀ (g*a))) := by
      funext g
      change f (π₀ g * k.val) = f (π₀ (g*a))
      rw [← he]
      change f ((scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
        (amalgamation F R.A.zeta12 R.A.primitive_zeta12 g)) *
        scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
        (amalgamation F R.A.zeta12 R.A.primitive_zeta12 a)) =
        f (scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
          (amalgamation F R.A.zeta12 R.A.primitive_zeta12 (g*a)))
      rw [map_mul, map_mul]
    rw [heq]
    exact hu ⟨a, ha⟩
  haveI : Module.Finite ℂ (W.map (rawPullback R)) := Submodule.finiteDimensional_of_le hle
  haveI : Module.Finite ℂ W := FiniteDimensional.of_injective
    (((rawPullback R).comp W.subtype).codRestrict (W.map (rawPullback R))
      (fun w => Submodule.mem_map.mpr ⟨w.val, w.property, rfl⟩))
    (by
      intro u v h
      apply Subtype.ext
      apply rawPullback_injective R
      exact congrArg Subtype.val h)
  refine ⟨W, inferInstance, ?_, ?_⟩
  · have h : KPLiteralRaw.rightAction F R.A.zeta12 R.A.primitive_zeta12
        (1 : ThetaExpansion.fullProductCompact R).val f ∈ W := Submodule.subset_span ⟨1, rfl⟩
    simpa using h
  · intro k v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨l, rfl⟩ := hv
      apply Submodule.subset_span
      refine ⟨k*l, ?_⟩
      change KPLiteralRaw.rightAction F R.A.zeta12 R.A.primitive_zeta12 (k.val*l.val) f =
        KPLiteralRaw.rightAction F R.A.zeta12 R.A.primitive_zeta12 k.val
          (KPLiteralRaw.rightAction F R.A.zeta12 R.A.primitive_zeta12 l.val f)
      rw [map_mul, Module.End.mul_apply]
    | zero => simpa using W.zero_mem
    | add a b ha hb hia hib => simpa using W.add_mem hia hib
    | smul c a ha hi => simpa using W.smul_mem c hi

end DedekindZetaZeroFree.FourierContinuation.FaithfulSource.RepairedInducing

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.FlatSections.CompactLevelAndTwists
section







noncomputable section
open scoped Classical NumberField Topology
open NumberField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
namespace DedekindZetaZeroFree.FourierContinuation.FaithfulSource.RepairedInducing
open MomentSources TensorActionSource KPGlobalTorusFiniteStages KPAdelicCoverRestrictedProduct ThetaExpansion
open _root_.DedekindZetaZeroFree.ThetaExpansion renaming height_borel → height_borel
open _root_.DedekindZetaZeroFree.ThetaExpansion renaming height_compact → height_compact
open _root_.DedekindZetaZeroFree.ThetaExpansion renaming height_one → height_one
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η) (N : TraceHaarTransport R)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)

theorem scalarSource_has_compact_level (x : PlusCore R N P C) :
    ∃ U : KPGlobalTorusFunctionData.FiniteLevel F R.A.zeta12 R.A.primitive_zeta12,
      KPGlobalTorusFunctionData.globalLevel F R.A.zeta12 R.A.primitive_zeta12 U ≤ fullProductCompact R ∧
      ∀ g u, u ∈ KPGlobalTorusFunctionData.globalLevel F R.A.zeta12 R.A.primitive_zeta12 U →
        scalarSourceEvaluator R N P C x (g*u) = scalarSourceEvaluator R N P C x g := by
  obtain ⟨U, hu⟩ := scalarSource_has_level R N P C x
  let V := EisensteinReferenceSections.SourceLevels.level F R.A.zeta12 R.A.primitive_zeta12 P C
  let W : KPGlobalTorusFunctionData.FiniteLevel F R.A.zeta12 R.A.primitive_zeta12 :=
    ⟨U.toOpenSubgroup ⊓ V.toOpenSubgroup, U.isCompact.inter_right V.toOpenSubgroup.isClosed⟩
  have hV : KPGlobalTorusFunctionData.globalLevel F R.A.zeta12 R.A.primitive_zeta12 V ≤ fullProductCompact R := by
    rw [EisensteinReferenceSections.SourceLevels.globalLevel_eq]
    exact EisensteinReferenceSections.SourceLevels.refined_compact_le R P C
  have hWU : KPGlobalTorusFunctionData.globalLevel F R.A.zeta12 R.A.primitive_zeta12 W ≤
      KPGlobalTorusFunctionData.globalLevel F R.A.zeta12 R.A.primitive_zeta12 U :=
    Subgroup.map_mono inf_le_left
  have hWV : KPGlobalTorusFunctionData.globalLevel F R.A.zeta12 R.A.primitive_zeta12 W ≤
      KPGlobalTorusFunctionData.globalLevel F R.A.zeta12 R.A.primitive_zeta12 V :=
    Subgroup.map_mono inf_le_right
  exact ⟨W, hWV.trans hV, fun g u h => hu g u (hWU h)⟩

def sourceTwist (x : PlusCore R N P C) (s : ℂ) : Functions R :=
  fun g => Complex.exp (s * (iwasawaLogHeight R g : ℂ)) * scalarSourceEvaluator R N P C x g

@[simp] theorem sourceTwist_zero (x : PlusCore R N P C) :
    sourceTwist R N P C x 0 = scalarSourceEvaluator R N P C x := by
  ext g
  simp [sourceTwist]

theorem sourceTwist_induced (x : PlusCore R N P C) (s : ℂ) :
    KPLiteralRaw.Induced F R.A.zeta12 R.A.primitive_zeta12 s (sourceTwist R N P C x s) := by
  obtain ⟨U, hU, hf⟩ := scalarSource_has_compact_level R N P C x
  have h0 := scalarSource_induced R N P C x
  refine ⟨⟨?_, ?_, U, ?_⟩, ?_⟩
  · exact ((continuous_const.mul (Complex.continuous_ofReal.comp (iwasawa_log_height_regular R).1)).cexp).mul h0.1.1
  · intro g
    exact ((contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((iwasawa_log_height_regular R).2 g))).cexp).mul (h0.1.2.1 g)
  · intro g u hu
    unfold sourceTwist
    rw [height_compact R g ⟨u, hU hu⟩, hf g u hu]
  · intro r y g
    unfold sourceTwist
    rw [height_borel, h0.2 r y g]
    unfold KPGlobalExceptionalParameter.realLogPower
    rw [Complex.ofReal_add, mul_add, Complex.exp_add]
    simp only [add_zero]
    rw [show (1/2+s) * (Real.log ((KPGlobalTorusFunctionData.delta F R.A.zeta12
      R.A.primitive_zeta12 r.val : NNReal) : ℝ) : ℂ) =
        s * (Real.log ((KPGlobalTorusFunctionData.delta F R.A.zeta12
          R.A.primitive_zeta12 r.val : NNReal) : ℝ) : ℂ) +
        (1/2) * (Real.log ((KPGlobalTorusFunctionData.delta F R.A.zeta12
          R.A.primitive_zeta12 r.val : NNReal) : ℝ) : ℂ) by ring, Complex.exp_add]
    ring

def sourceFlat (x : PlusCore R N P C) :
    KPLiteralRaw.Flat F R.A.zeta12 R.A.primitive_zeta12 (fullProductCompact R) := by
  refine ⟨sourceTwist R N P C x, sourceTwist_induced R N P C x, ?_, ?_⟩
  · intro s t k
    have hN : KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 0 = 1 :=
      (KPGlobalTorusFunctionData.Nhom F R.A.zeta12 R.A.primitive_zeta12).map_one
    have hk : iwasawaLogHeight R k.val = 0 := by
      simpa [height_one] using height_compact R 1 k
    have ht := height_borel R t 0 k.val
    simp only [hN, mul_one, hk, add_zero] at ht
    rw [sourceTwist_zero]
    simp only [sourceTwist, ht, KPGlobalExceptionalParameter.realLogPower]
  · rw [sourceTwist_zero]
    exact scalarSource_kfinite R N P C x

@[simp] theorem sourceFlat_zero (x : PlusCore R N P C) :
    (sourceFlat R N P C x).val 0 = scalarSourceEvaluator R N P C x := sourceTwist_zero R N P C x

theorem sourceFlat_value (x : PlusCore R N P C) (s : ℂ) (g : Group R) :
    (sourceFlat R N P C x).val s g =
      Complex.exp (s * (iwasawaLogHeight R g : ℂ)) * scalarSourceEvaluator R N P C x g := rfl

end DedekindZetaZeroFree.FourierContinuation.FaithfulSource.RepairedInducing

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Iwasawa.GlobalLogarithmicModulus
section







noncomputable section
open scoped Classical NumberField Matrix NNReal
open NumberField IsDedekindDomain
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace DedekindZetaZeroFree.FourierContinuation.FaithfulSource.RepairedInducing
open MomentSources KPGlobalTorusFiniteStages KPLocalPrincipalSeries KPLocalExceptionalConstruction
open KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue
open ThetaExpansion KPAdelicCoverRestrictedProduct
open _root_.DedekindZetaZeroFree.ThetaExpansion renaming height_compact → height_compact
open _root_.DedekindZetaZeroFree.KPGlobalTorusBorelTwistCompatibility renaming borel_root → borel_root
open _root_.DedekindZetaZeroFree.KPLocalTameValuationWhittakerBasis.RawSectionBridge renaming localAbs_norm → localAbs_norm
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)

private theorem projected_raw (raw : Raw R) :
    pglProjection F R.A.zeta12 R.A.primitive_zeta12
      (scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
        (amalgamation F R.A.zeta12 R.A.primitive_zeta12 raw)) =
    QuotientGroup.mk' (scalarSubgroup F)
      (restrictedProjection F R.A.zeta12 R.A.primitive_zeta12 raw) := by
  simp only [pglProjection, scalarQuotient, projection_amalgamation,
    QuotientGroup.mk'_apply, QuotientGroup.lift_mk', MonoidHom.comp_apply]

 theorem raw_borel_upper (raw : Raw R)
    (hb : scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
      (amalgamation F R.A.zeta12 R.A.primitive_zeta12 raw) ∈
        KPGlobalTorusFunctionData.borel F R.A.zeta12 R.A.primitive_zeta12) :
    (restrictedProjection F R.A.zeta12 R.A.primitive_zeta12 raw) 1 0 = 0 := by
  obtain ⟨B, hB, hB10⟩ := hb
  have he : QuotientGroup.mk' (scalarSubgroup F)
      (restrictedProjection F R.A.zeta12 R.A.primitive_zeta12 raw) =
        QuotientGroup.mk' (scalarSubgroup F) B := by
    rw [← projected_raw R, hB]
  obtain ⟨z, hz, hzA⟩ := (QuotientGroup.mk'_eq_mk' (N := scalarSubgroup F)).mp he
  obtain ⟨s, rfl⟩ := hz
  have h := congrArg (fun M : AdelicGL2 F => M 1 0) hzA
  simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_scalar,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply, Matrix.diagonal_apply,
    hB10, mul_zero, add_zero, Fin.isValue, Fin.reduceEq, ↓reduceIte] at h
  exact (IsUnit.mul_left_eq_zero ⟨s, rfl⟩).mp h

 theorem raw_upper_eval (raw : Raw R)
    (hu : (restrictedProjection F R.A.zeta12 R.A.primitive_zeta12 raw) 1 0 = 0)
    (v : KPHilbert.Place F) : (raw v).g 1 0 = 0 := by
  have h := restrictedProjection_eval F R.A.zeta12 R.A.primitive_zeta12 raw v
  have he := congrArg (fun M : KPLocalCover.LocalGL2 F v => M 1 0) h
  change adeleEval F v ((restrictedProjection F R.A.zeta12 R.A.primitive_zeta12 raw) 1 0) =
    (raw v).g 1 0 at he
  rw [hu, map_zero] at he
  exact he.symm

 theorem upperRatio_eval (raw : Raw R)
    (hu : (restrictedProjection F R.A.zeta12 R.A.primitive_zeta12 raw) 1 0 = 0)
    (v : KPHilbert.Place F) :
    (KPGlobalCubicIdelePairing.ideleEval F v
      (KPGlobalTorusBorelTwistCompatibility.iwasawaUpperRatio F
        (restrictedProjection F R.A.zeta12 R.A.primitive_zeta12 raw) hu) :
        KPHilbert.Completion F v) = (raw v).g 0 0 / (raw v).g 1 1 := by
  let A := restrictedProjection F R.A.zeta12 R.A.primitive_zeta12 raw
  have hentry (i j : Fin 2) : adeleEval F v (A i j) = (raw v).g i j := by
    have h := restrictedProjection_eval F R.A.zeta12 R.A.primitive_zeta12 raw v
    have he := congrArg (fun M : KPLocalCover.LocalGL2 F v => M i j) h
    simpa only [A, matrixEval, Matrix.GeneralLinearGroup.map_apply,
      KPLocalCover.projection_apply] using he
  change ((Units.map (adeleEval F v).toMonoidHom)
    (KPGlobalTorusBorelTwistCompatibility.iwasawaUpperRatio F A hu) : KPHilbert.Completion F v) = _
  unfold KPGlobalTorusBorelTwistCompatibility.iwasawaUpperRatio
  rw [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val]
  simp only [Units.coe_map, IsUnit.unit_spec]
  change adeleEval F v (A 0 0) * (adeleEval F v (A 1 1))⁻¹ = _
  exact (congrArg₂ (fun a b : KPHilbert.Completion F v => a*b⁻¹)
    (hentry 0 0) (hentry 1 1)).trans (div_eq_mul_inv _ _).symm

 theorem canonical_coordinate_upperRatio (q : KPFinitePlace F) (raw : Raw R)
    (hu : (restrictedProjection F R.A.zeta12 R.A.primitive_zeta12 raw) 1 0 = 0)
    (b : (C.canonical q).borel.B)
    (hb : (b : ActualCover F R.A.zeta12 R.A.primitive_zeta12 q) =
      KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (.inr q) (raw (.inr q))) :
    (C.canonical q).borel.coordinate ((C.canonical q).borel.retract b) =
      KPGlobalCubicIdelePairing.ideleEval F (.inr q)
        (KPGlobalTorusBorelTwistCompatibility.iwasawaUpperRatio F
          (restrictedProjection F R.A.zeta12 R.A.primitive_zeta12 raw) hu) := by
  have hmem : (b : ActualCover F R.A.zeta12 R.A.primitive_zeta12 q) ∈
      KPLocalSmoothRepresentation.Borel F R.A.zeta12 R.A.primitive_zeta12 q := by
    change _ ∈ actualBorel F R.A.zeta12 R.A.primitive_zeta12 q
    rw [← (C.canonical q).borel_eq]
    exact b.property
  rw [canonical_borel_ratio R P C q b hmem]
  apply Units.ext
  rw [upperRatio_eval R]
  apply KPRankOneInduction.borelRatio_eq F q _ (raw (.inr q)).g
  · change Matrix.ProjGenLinGroup.mk (raw (.inr q)).g =
      KPLocalSmoothRepresentation.projection F R.A.zeta12 R.A.primitive_zeta12 q b
    rw [hb]; rfl
  · exact raw_upper_eval R raw hu (.inr q)

 theorem raw_upper_forwardAbs (q : KPFinitePlace F) (J : IwasawaData (C.canonical q).borel)
    (raw : Raw R) (hu : (restrictedProjection F R.A.zeta12 R.A.primitive_zeta12 raw) 1 0 = 0) :
    LocalCompactChange.forwardAbs F R.A.zeta12 R.A.primitive_zeta12 q (C.canonical q) J
      (KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (.inr q) (raw (.inr q))) =
    ((KPGlobalCenterRationalCharacterModulus.localAbsUnit F (.inr q)
      (KPGlobalCubicIdelePairing.ideleEval F (.inr q)
        (KPGlobalTorusBorelTwistCompatibility.iwasawaUpperRatio F
          (restrictedProjection F R.A.zeta12 R.A.primitive_zeta12 raw) hu)) : ℝ≥0) : ℝ) := by
  have hmem : KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (.inr q)
      (raw (.inr q)) ∈ (C.canonical q).borel.B := by
    rw [(C.canonical q).borel_eq]
    exact ⟨(raw (.inr q)).g, rfl, raw_upper_eval R raw hu (.inr q)⟩
  let b : (C.canonical q).borel.B := ⟨_, hmem⟩
  have hf := LocalCompactChange.forwardAbs_factorization F R.A.zeta12 R.A.primitive_zeta12 q
    (C.canonical q) J b (1 : J.compact.toOpenSubgroup)
  simp only [Subgroup.coe_one, mul_one] at hf
  rw [hf, canonical_coordinate_upperRatio R P C q raw hu b rfl, localAbs_norm F q]
  rfl

 theorem raw_borel_norm_product (raw : Raw R)
    (hb : scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
      (amalgamation F R.A.zeta12 R.A.primitive_zeta12 raw) ∈
        KPGlobalTorusFunctionData.borel F R.A.zeta12 R.A.primitive_zeta12) :
    let hu := raw_borel_upper R raw hb
    let u := KPGlobalTorusBorelTwistCompatibility.iwasawaUpperRatio F
      (restrictedProjection F R.A.zeta12 R.A.primitive_zeta12 raw) hu
    Function.HasFiniteMulSupport (fun v => KPGlobalCenterRationalCharacterModulus.localAbsUnit F v
      (KPGlobalCubicIdelePairing.ideleEval F v u)) ∧
    KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F R.A.zeta12 R.A.primitive_zeta12
      (fullProductIwasawaData R) (scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
        (amalgamation F R.A.zeta12 R.A.primitive_zeta12 raw)) =
    ∏ᶠ v, KPGlobalCenterRationalCharacterModulus.localAbsUnit F v
      (KPGlobalCubicIdelePairing.ideleEval F v u) := by
  dsimp only
  let g := scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
    (amalgamation F R.A.zeta12 R.A.primitive_zeta12 raw)
  let hu := raw_borel_upper R raw hb
  let u := KPGlobalTorusBorelTwistCompatibility.iwasawaUpperRatio F
    (restrictedProjection F R.A.zeta12 R.A.primitive_zeta12 raw) hu
  obtain ⟨t, x, ht⟩ := KPGlobalTorusBorelTwistCompatibility.actual_borel_factorization
    F R.A.zeta12 R.A.primitive_zeta12 ⟨g, hb⟩
  have hr : u = KPGlobalTorusFunctionData.p F R.A.zeta12 R.A.primitive_zeta12 t := by
    apply KPGlobalTorusBorelTwistCompatibility.iwasawaUpperRatio_torus_root
      F R.A.zeta12 R.A.primitive_zeta12 t x
    rw [← ht]
    exact (projected_raw R raw).symm
  have hp := KPGlobalCenterRationalCharacterModulus.idele_abs_finite_product F
    (InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt (by norm_num) R.A.primitive_zeta12) u
  refine ⟨hp.1, ?_⟩
  rw [hp.2, hr]
  change KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F R.A.zeta12 R.A.primitive_zeta12
    (fullProductIwasawaData R) g = _
  have hnorm := KPGlobalTorusBorelTwistCompatibility.iwasawaNorm_formula
    F R.A.zeta12 R.A.primitive_zeta12 (fullProductIwasawaData R) t x (1 : fullProductCompact R)
  simpa only [Subgroup.coe_one, mul_one, KPGlobalTorusFunctionData.delta,
    MonoidHom.comp_apply, ← ht] using hnorm

 theorem upper_arch_abs_eq_rowRatio_sq (raw : Raw R)
    (hu : (restrictedProjection F R.A.zeta12 R.A.primitive_zeta12 raw) 1 0 = 0)
    (w : InfinitePlace F) :
    ((KPGlobalCenterRationalCharacterModulus.localAbsUnit F (.inl w)
      (KPGlobalCubicIdelePairing.ideleEval F (.inl w)
        (KPGlobalTorusBorelTwistCompatibility.iwasawaUpperRatio F
          (restrictedProjection F R.A.zeta12 R.A.primitive_zeta12 raw) hu)) : ℝ≥0) : ℝ) =
      KPComplexIntertwinerParameterMajorant.rowRatio (complexMatrix R w (raw (.inl w))) ^ 2 := by
  let E := InfinitePlace.Completion.ringEquivComplexOfIsComplex
    (KPHilbert.infinite_isComplex F R.A.zeta12 R.A.primitive_zeta12 w)
  let g := complexMatrix R w (raw (.inl w))
  have hn (z : w.Completion) : ‖E z‖ = ‖z‖ :=
    (InfinitePlace.Completion.isometryEquivComplexOfIsComplex
      (KPHilbert.infinite_isComplex F R.A.zeta12 R.A.primitive_zeta12 w)).isometry.norm_map_of_map_zero (map_zero E) z
  have h10 : g 1 0 = 0 := by
    change E ((raw (.inl w)).g 1 0) = 0
    rw [raw_upper_eval R raw hu, map_zero]
  change ‖(KPGlobalCubicIdelePairing.ideleEval F (.inl w)
    (KPGlobalTorusBorelTwistCompatibility.iwasawaUpperRatio F
      (restrictedProjection F R.A.zeta12 R.A.primitive_zeta12 raw) hu) : w.Completion)‖ ^ 2 = _
  rw [upperRatio_eval R, ← hn, map_div₀]
  change ‖g 0 0 / g 1 1‖ ^ 2 = (KPComplexIntertwinerParameterMajorant.rowRatio g)^2
  congr 1
  unfold KPComplexIntertwinerParameterMajorant.rowRatio KPCplxPrincipalSeriesCharts.bottomRowNormSq
  change ‖g 0 0 / g 1 1‖ = ‖(g : Matrix (Fin 2) (Fin 2) ℂ).det‖ / (‖g 1 0‖^2 + ‖g 1 1‖^2)
  rw [Matrix.det_fin_two, h10]
  simp only [mul_zero, sub_zero, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add, norm_mul, norm_div]
  field_simp

private theorem finsum_places_split (f : KPHilbert.Place F → ℝ)
    (hf : Function.HasFiniteSupport f) :
    (∑ᶠ v, f v) = (∑ w : InfinitePlace F, f (.inl w)) + ∑ᶠ q : KPFinitePlace F, f (.inr q) := by
  let T := hf.toFinset
  have hs : Function.support f ⊆ (T : Set (KPHilbert.Place F)) := fun _ h => hf.mem_toFinset.mpr h
  rw [finsum_eq_sum_of_support_subset _ hs, Finset.sum_sum_eq_sum_toLeft_add_sum_toRight]
  congr 1
  · apply Finset.sum_subset (Finset.subset_univ _)
    intro w hw hnot
    by_contra hn
    exact hnot (Finset.mem_toLeft.mpr (hs hn))
  · symm
    apply finsum_eq_sum_of_support_subset
    intro q hq
    exact Finset.mem_toRight.mpr (hs hq)

theorem raw_borel_height_local_logs (raw : Raw R)
    (hb : scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
      (amalgamation F R.A.zeta12 R.A.primitive_zeta12 raw) ∈
        KPGlobalTorusFunctionData.borel F R.A.zeta12 R.A.primitive_zeta12) :
    iwasawaLogHeight R (scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
      (amalgamation F R.A.zeta12 R.A.primitive_zeta12 raw)) =
      (∑ w : InfinitePlace F, 2 * Real.log
        (KPComplexIntertwinerParameterMajorant.rowRatio (complexMatrix R w (raw (.inl w))))) +
      ∑ᶠ q : KPFinitePlace F, Real.log
        (LocalCompactChange.forwardAbs F R.A.zeta12 R.A.primitive_zeta12 q (C.canonical q)
          (fullCompact R P C q)
          (KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (.inr q) (raw (.inr q)))) := by
  let hu := raw_borel_upper R raw hb
  let u := KPGlobalTorusBorelTwistCompatibility.iwasawaUpperRatio F
    (restrictedProjection F R.A.zeta12 R.A.primitive_zeta12 raw) hu
  let a v := KPGlobalCenterRationalCharacterModulus.localAbsUnit F v
    (KPGlobalCubicIdelePairing.ideleEval F v u)
  let f v := Real.log ((a v : ℝ≥0) : ℝ)
  have ha : Function.HasFiniteMulSupport a := (raw_borel_norm_product R raw hb).1
  have hf : Function.HasFiniteSupport f := by
    apply ha.subset
    intro v hv
    contrapose! hv
    have h : a v = 1 := by simpa only [Function.mem_mulSupport, not_not] using hv
    simp [f, h]
  unfold iwasawaLogHeight
  rw [(raw_borel_norm_product R raw hb).2]
  have hc := MonoidHom.map_finprod
    (NNReal.toRealHom.toMonoidHom.comp (Units.coeHom ℝ≥0)) ha
  change (((∏ᶠ v, a v : (ℝ≥0)ˣ) : ℝ≥0) : ℝ) = ∏ᶠ v, ((a v : ℝ≥0) : ℝ) at hc
  change Real.log (((∏ᶠ v, a v : (ℝ≥0)ˣ) : ℝ≥0) : ℝ) = _
  rw [hc, Real.log_finprod (fun v => by exact_mod_cast (pos_iff_ne_zero.mpr (Units.ne_zero (a v))))]
  change (∑ᶠ v, f v) = _
  rw [finsum_places_split f hf]
  congr 1
  · apply Finset.sum_congr rfl
    intro w _
    dsimp only [f, a, u]
    rw [upper_arch_abs_eq_rowRatio_sq R raw hu w]
    exact Real.log_pow _ 2
  · apply finsum_congr
    intro q
    dsimp only [f, a, u]
    rw [raw_upper_forwardAbs R P C q (fullCompact R P C q) raw hu]

 def complexMatrixHom (w : InfinitePlace F) :
    KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (.inl w) →*
      KPCplxCharacterHaar.ComplexGL2 :=
  (Matrix.GeneralLinearGroup.map
    (InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (KPHilbert.infinite_isComplex F R.A.zeta12 R.A.primitive_zeta12 w)).toRingHom).comp
    (KPLocalCover.projection F R.A.zeta12 R.A.primitive_zeta12 (.inl w))

private theorem arch_compact_matrix_mem_su2 (w : InfinitePlace F)
    (k : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (.inl w))
    (hk : k ∈ complexSU2Compact R w) :
    complexMatrixHom R w k ∈ KPCplxCharacterHaar.complexSU2Embedding.range := by
  have hle : complexSU2Compact R w ≤
      KPCplxCharacterHaar.complexSU2Embedding.range.comap (complexMatrixHom R w) := by
    apply (Subgroup.closure_le _).mpr
    rintro x ⟨u, rfl⟩
    refine ⟨u, ?_⟩
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    change (KPCplxCharacterHaar.complexSU2Embedding u) i j =
      (InfinitePlace.Completion.ringEquivComplexOfIsComplex
        (KPHilbert.infinite_isComplex F R.A.zeta12 R.A.primitive_zeta12 w))
        ((InfinitePlace.Completion.ringEquivComplexOfIsComplex
          (KPHilbert.infinite_isComplex F R.A.zeta12 R.A.primitive_zeta12 w)).symm
          ((KPCplxCharacterHaar.complexSU2Embedding u) i j))
    exact (RingEquiv.apply_symm_apply _ _).symm
  exact hle hk

 theorem rowRatio_mul_compact (w : InfinitePlace F)
    (g k : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (.inl w))
    (hk : k ∈ complexSU2Compact R w) :
    KPComplexIntertwinerParameterMajorant.rowRatio (complexMatrix R w (g*k)) =
      KPComplexIntertwinerParameterMajorant.rowRatio (complexMatrix R w g) := by
  obtain ⟨u, hu⟩ := arch_compact_matrix_mem_su2 R w k hk
  change KPComplexIntertwinerParameterMajorant.rowRatio (complexMatrixHom R w (g*k)) = _
  rw [map_mul, ← hu]
  exact RepresentationTheory.KPComplexStandardIntertwinerGermProve.rowRatio_mul_su2 _ u

 theorem finite_compact_mem_full (q : KPFinitePlace F)
    (k : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (.inr q))
    (hk : k ∈ iwasawaCompactFactor R (.inr q)) :
    KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (.inr q) k ∈
      (fullCompact R P C q).compact.toOpenSubgroup := by
  change _ ∈ (fullCompact R P C q).compact.toOpenSubgroup.toSubgroup
  rw [fullCompact_eq R P C q]
  by_cases hq : Bad F q
  · simp only [iwasawaCompactFactor, if_pos hq] at hk
    obtain ⟨u, hu⟩ := hk
    change KPPGLLocalCover.projection F R.A.zeta12 R.A.primitive_zeta12 (.inr q) _ ∈ KPRankOneCartanGeometry.K0 F q
    rw [KPPGLLocalCover.projection_coverQuotient]
    exact ⟨u, congrArg (KPPGLLocalCover.baseQuotient F (.inr q)) hu⟩
  · simp only [iwasawaCompactFactor, if_neg hq, finiteCompact, dif_neg hq, MonoidHom.mem_range] at hk
    obtain ⟨u, rfl⟩ := hk
    change KPPGLLocalCover.projection F R.A.zeta12 R.A.primitive_zeta12 (.inr q) _ ∈ KPRankOneCartanGeometry.K0 F q
    rw [KPPGLLocalCover.projection_coverQuotient]
    exact ⟨u, rfl⟩

theorem height_raw_local_logs (raw : Raw R) :
    iwasawaLogHeight R (scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
      (amalgamation F R.A.zeta12 R.A.primitive_zeta12 raw)) =
      (∑ w : InfinitePlace F, 2 * Real.log
        (KPComplexIntertwinerParameterMajorant.rowRatio (complexMatrix R w (raw (.inl w))))) +
      ∑ᶠ q : KPFinitePlace F, Real.log
        (LocalCompactChange.forwardAbs F R.A.zeta12 R.A.primitive_zeta12 q (C.canonical q)
          (fullCompact R P C q)
          (KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (.inr q) (raw (.inr q)))) := by
  obtain ⟨t, x, k, hg⟩ := (fullProductIwasawaData R).decomposition
    (scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
      (amalgamation F R.A.zeta12 R.A.primitive_zeta12 raw))
  obtain ⟨rk, hrk, hr⟩ := k.property
  change scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
    (amalgamation F R.A.zeta12 R.A.primitive_zeta12 rk) = k.val at hr
  let b := raw*rk⁻¹
  have he : raw = b*rk := by simp [b]
  have hb : scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
      (amalgamation F R.A.zeta12 R.A.primitive_zeta12 b) ∈
      KPGlobalTorusFunctionData.borel F R.A.zeta12 R.A.primitive_zeta12 := by
    dsimp only [b]
    rw [map_mul, map_inv, map_mul, map_inv, hr, hg, mul_assoc, mul_inv_cancel, mul_one]
    have ht : t.val ∈ KPGlobalTorusFunctionData.borel F R.A.zeta12 R.A.primitive_zeta12 := by
      obtain ⟨A, hA, h10, h01⟩ := t.property
      exact ⟨A, hA, h10⟩
    have hx : KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 x ∈
        KPGlobalTorusFunctionData.borel F R.A.zeta12 R.A.primitive_zeta12 := by
      exact borel_root F R.A.zeta12 R.A.primitive_zeta12 x
    exact Subgroup.mul_mem _ ht hx
  rw [he, map_mul, map_mul, hr, height_compact R _ k]
  refine (raw_borel_height_local_logs R P C b hb).trans ?_
  congr 1
  · apply Finset.sum_congr rfl
    intro w _
    change 2 * Real.log _ = 2 * Real.log (KPComplexIntertwinerParameterMajorant.rowRatio
      (complexMatrix R w (b (.inl w)*rk (.inl w))))
    rw [rowRatio_mul_compact R w _ _ (hrk (.inl w))]
  · apply finsum_congr
    intro q
    have hm : KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (.inr q) ((b*rk) (.inr q)) =
        KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (.inr q) (b (.inr q)) *
        KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (.inr q) (rk (.inr q)) := map_mul _ _ _
    rw [hm, LocalCompactChange.forwardAbs_mul_compact F R.A.zeta12 R.A.primitive_zeta12 q
      (C.canonical q) (fullCompact R P C q) _ ⟨_, finite_compact_mem_full R P C q _ (hrk (.inr q))⟩]

end DedekindZetaZeroFree.FourierContinuation.FaithfulSource.RepairedInducing

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Iwasawa.LogarithmicModulusSupport
section






noncomputable section
open scoped Classical NumberField TensorProduct
open NumberField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace DedekindZetaZeroFree.FourierContinuation.FaithfulSource.RepairedInducing
open MomentSources KPGlobalTorusFiniteStages KPLocalPrincipalSeries
open KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)

def localLog (g : Raw R) : KPHilbert.Place F → ℝ
  | .inl w => 2 * Real.log (KPComplexIntertwinerParameterMajorant.rowRatio (complexMatrix R w (g (.inl w))))
  | .inr q => Real.log (LocalCompactChange.forwardAbs F R.A.zeta12 R.A.primitive_zeta12 q
      (C.canonical q) (fullCompact R P C q)
      (KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (.inr q) (g (.inr q))))

theorem height_eq_stage_localLog (s : RestrictedTensorSimple.Level (bad R P C))
    (g : Raw R) (htail : ∀ p, p ∉ s.val → localLog R P C g p = 0) :
    ThetaExpansion.iwasawaLogHeight R
      (KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
        (KPAdelicCoverRestrictedProduct.amalgamation F R.A.zeta12 R.A.primitive_zeta12 g)) =
      ∑ j : s.val, localLog R P C g j := by
  have hglobal := height_raw_local_logs R P C g
  have hf : (∑ᶠ q : KPFinitePlace F, localLog R P C g (.inr q)) =
      ∑ q ∈ s.val.toRight, localLog R P C g (.inr q) := by
    apply finsum_eq_sum_of_support_subset
    intro q hq
    by_contra h
    exact hq (htail (.inr q) (fun hv => h (Finset.mem_toRight.mpr hv)))
  rw [Finset.sum_coe_sort, Finset.sum_sum_eq_sum_toLeft_add_sum_toRight, stage_toLeft R P C]
  change _ = (∑ w : InfinitePlace F, localLog R P C g (.inl w)) +
    ∑ q ∈ s.val.toRight, localLog R P C g (.inr q)
  rw [← hf]
  exact hglobal

end DedekindZetaZeroFree.FourierContinuation.FaithfulSource.RepairedInducing

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.FlatSections.ParameterEvaluation
section






noncomputable section
open scoped Classical NumberField TensorProduct
open NumberField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace DedekindZetaZeroFree.FourierContinuation.FaithfulSource.RepairedInducing
open MomentSources KPGlobalTorusFiniteStages KPLocalPrincipalSeries
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η) (N : TraceHaarTransport R)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)

def parameterValue (g : Raw R) (z : ℂ) (p : KPHilbert.Place F) :
    Plus R N P C p →ₗ[ℂ] Fiber R P C p :=
  Complex.exp (z * (localLog R P C g p : ℂ)) • localValue R N P C p (g p)

theorem parameterValue_tensor (s : RestrictedTensorSimple.Level (bad R P C))
    (g : Raw R) (z : ℂ) (y : RestrictedTensorSimple.Stage (Plus R N P C) s.val) :
    PiTensorProduct.map (fun j : s.val => parameterValue R N P C g z j) y =
      Complex.exp (z * ((∑ j : s.val, localLog R P C g j) : ℂ)) •
        PiTensorProduct.map (fun j : s.val => localValue R N P C j (g j)) y := by
  have hmap : PiTensorProduct.map (fun j : s.val => parameterValue R N P C g z j) =
      (∏ j : s.val, Complex.exp (z * (localLog R P C g j : ℂ))) •
        PiTensorProduct.map (fun j : s.val => localValue R N P C j (g j)) := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro f
    simp only [LinearMap.compMultilinearMap_apply, PiTensorProduct.map_tprod,
      LinearMap.smul_apply, parameterValue]
    exact (PiTensorProduct.tprod ℂ).map_smul_univ _ _
  rw [hmap, LinearMap.smul_apply]
  congr 1
  push_cast
  rw [Finset.mul_sum, Complex.exp_sum]

theorem parameterValue_finite (g : Raw R) (z : ℂ) (q : KPFinitePlace F)
    (f : Plus R N P C (.inr q)) :
    parameterValue R N P C g z (.inr q) f =
      (finiteParameterInput R N P C q (fullCompact R P C q) z f).val
        (KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (.inr q) (g (.inr q))) :=
  (finiteParameterInput_displacement R N P C q (fullCompact R P C q) z f _).symm

theorem parameterValue_complex (g : Raw R) (z : ℂ) (w : InfinitePlace F)
    (f : Plus R N P C (.inl w)) :
    parameterValue R N P C g z (.inl w) f =
      (KPSourceConvention.ordinaryGenuineCharacter F R.A.zeta12 R.A.primitive_zeta12
        (g (.inl w)).epsilon : ℂ) *
      KPComplexIntertwinerParameterMajorant.forwardSection z (complexInput f.val)
        (complexMatrix R w (g (.inl w))) := by
  rw [complexInput_forward]
  change Complex.exp (z * (↑(2 * Real.log _) : ℂ)) * (_ * _) =
    _ * (Complex.exp (2*z*(Real.log _ : ℂ)) * _)
  push_cast
  ring

theorem sourceFlat_parameter_raw (s : RestrictedTensorSimple.Level (bad R P C))
    (g : Raw R) (hg : ∀ p, p ∉ s.val →
      localValue R N P C p (g p) (plusReference R N P C p) = reference R P C p)
    (htail : ∀ p, p ∉ s.val → localLog R P C g p = 0)
    (z : ℂ) (y : RestrictedTensorSimple.Stage (Plus R N P C) s.val) :
    (sourceFlat R N P C (RestrictedTensorSimple.stageInclusion _ _ _ s y)).val z
      (KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
        (KPAdelicCoverRestrictedProduct.amalgamation F R.A.zeta12 R.A.primitive_zeta12 g)) =
      (comparisonSmooth R P C (RestrictedTensorSimple.stageInclusion _ _ _ s
        (PiTensorProduct.map (fun j : s.val => parameterValue R N P C g z j) y))).val.val 1 := by
  have he : scalarSourceEvaluator R N P C
      (RestrictedTensorSimple.stageInclusion _ _ _ s y)
      (KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
        (KPAdelicCoverRestrictedProduct.amalgamation F R.A.zeta12 R.A.primitive_zeta12 g)) =
      (comparisonSmooth R P C (RestrictedTensorSimple.stageInclusion _ _ _ s
        (PiTensorProduct.map (fun j : s.val => localValue R N P C j (g j)) y))).val.val 1 := by
    change (comparisonSmooth R P C (quotientCoreVector R N P C
      (RestrictedTensorSimple.stageInclusion _ _ _ s y)
      (KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
        (KPAdelicCoverRestrictedProduct.amalgamation F R.A.zeta12 R.A.primitive_zeta12 g)))).val.val 1 = _
    rw [quotientCoreVector_raw, rawCoreVector_stage R N P C s g hg]
    rfl
  rw [sourceFlat_value, height_eq_stage_localLog R P C s g htail, he, parameterValue_tensor]
  simp only [map_smul, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sum]

end DedekindZetaZeroFree.FourierContinuation.FaithfulSource.RepairedInducing

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.CompactPicture.HarmonicTensorFiniteness
section






noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct Classical
namespace DedekindZetaZeroFree.KPLiteralScalarArchTensor
open KPCplxPrincipalSeriesCharts KPCplxIntertwinerEigenvalues

local instance {ι : Type} : AddCommGroup
    (PiTensorProduct ℂ (fun _ : ι => KPLiteralTensor.harmonicPlus)) :=
  Module.addCommMonoidToAddCommGroup ℂ

def compactAction (k : compactSubgroup) :
    KPLiteralTensor.harmonicPlus →ₗ[ℂ] KPLiteralTensor.harmonicPlus where
  toFun f := ⟨KPCplxPrincipalSeriesCharts.pi positiveParameter k f.val, by
    obtain ⟨U, _, hf, hinv, hle⟩ :=
      KPLiteralScalarArchHarmonicCore.finite_invariant_subspace
        positiveParameter f.val f.property
    exact hle (hinv k f.val hf)⟩
  map_add' f g := by
    apply Subtype.ext
    change KPCplxPrincipalSeriesCharts.pi positiveParameter k (f.val + g.val) =
      KPCplxPrincipalSeriesCharts.pi positiveParameter k f.val + KPCplxPrincipalSeriesCharts.pi positiveParameter k g.val
    induction k.val using Quotient.inductionOn with
    | h a => rfl
  map_smul' c f := by
    apply Subtype.ext
    change KPCplxPrincipalSeriesCharts.pi positiveParameter k (c • f.val) = c • KPCplxPrincipalSeriesCharts.pi positiveParameter k f.val
    induction k.val using Quotient.inductionOn with
    | h a => rfl

theorem finite_local_subspace (f : KPLiteralTensor.harmonicPlus) :
    ∃ U : Submodule ℂ KPLiteralTensor.harmonicPlus,
      Module.Finite ℂ U ∧ f ∈ U ∧
        ∀ k (v : KPLiteralTensor.harmonicPlus), v ∈ U → compactAction k v ∈ U := by
  obtain ⟨V, hV, hfV, hinv, hle⟩ :=
    KPLiteralScalarArchHarmonicCore.finite_invariant_subspace
      positiveParameter f.val f.property
  let : Module.Finite ℂ V := hV
  let inc : V →ₗ[ℂ] KPLiteralTensor.harmonicPlus :=
    V.inclusion hle
  refine ⟨inc.range, inferInstance, ?_, ?_⟩
  · exact ⟨⟨f.val, hfV⟩, Subtype.ext rfl⟩
  · intro k v hv
    obtain ⟨w, rfl⟩ := hv
    exact ⟨⟨KPCplxPrincipalSeriesCharts.pi positiveParameter k w.val, hinv k w.val w.property⟩, Subtype.ext rfl⟩

end DedekindZetaZeroFree.KPLiteralScalarArchTensor

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.ScalarSections.LocalMaximalCompactActions
section









noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Classical NumberField
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open NumberField IsDedekindDomain KPGlobalTorusFiniteStages KPLocalPrincipalSeries
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)

local instance rawTopology (q : KPFinitePlace F) :
    TopologicalSpace (KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q)) :=
  KPAdelicCoverRestrictedProduct.localTopology F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q)

def finiteMaxAction (q : KPFinitePlace F) :
    Representation ℂ (ThetaExpansion.iwasawaCompactFactor R (Sum.inr q))
      (Plus R.A P C (Sum.inr q)) :=
  (IPlus (C.canonical q).borel (C.polarization q)).comp
    ((KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q)).comp
      (ThetaExpansion.iwasawaCompactFactor R (Sum.inr q)).subtype)

def finiteMaxOrbit (q : KPFinitePlace F) (f : Plus R.A P C (Sum.inr q)) :
    Submodule ℂ (Plus R.A P C (Sum.inr q)) :=
  Submodule.span ℂ (Set.range (fun k => finiteMaxAction R P C q k f))

theorem finiteMaxOrbit_finite (q : KPFinitePlace F) (f : Plus R.A P C (Sum.inr q)) :
    Module.Finite ℂ (finiteMaxOrbit R P C q f) := by
  let : CompactSpace (ThetaExpansion.iwasawaCompactFactor R (Sum.inr q)) :=
    isCompact_iff_compactSpace.mp (ThetaExpansion.iwasawa_compact_factor_is_compact R (Sum.inr q))
  apply Module.Finite.span_of_finite
  have h := KPLocalInducedCompactPairing.smooth_orbit_locallyConstant
    (IPlus (C.canonical q).borel (C.polarization q)) f
    (principalSeries_smooth (C.canonical q).borel (C.polarization q) .plus 0 f)
  have hq : Continuous (KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q)) :=
    QuotientGroup.continuous_mk
  exact (h.comp_continuous (hq.comp continuous_subtype_val)).range_finite

theorem mem_finiteMaxOrbit (q : KPFinitePlace F) (f : Plus R.A P C (Sum.inr q)) :
    f ∈ finiteMaxOrbit R P C q f := by
  apply Submodule.subset_span
  refine ⟨1, ?_⟩
  change finiteMaxAction R P C q 1 f = f
  rw [map_one]
  rfl

theorem finiteMaxOrbit_stable (q : KPFinitePlace F) (f : Plus R.A P C (Sum.inr q))
    (k : ThetaExpansion.iwasawaCompactFactor R (Sum.inr q)) :
    ∀ x ∈ finiteMaxOrbit R P C q f, finiteMaxAction R P C q k x ∈ finiteMaxOrbit R P C q f := by
  apply Submodule.span_induction
  · rintro x ⟨j, rfl⟩
    rw [← Module.End.mul_apply, ← map_mul]
    exact Submodule.subset_span ⟨k * j, rfl⟩
  · simp
  · intro x y hx hy hix hiy
    simpa only [map_add] using Submodule.add_mem _ hix hiy
  · intro c x hx hix
    simpa only [map_smul] using Submodule.smul_mem _ c hix

theorem finiteMaxAction_value (q : KPFinitePlace F)
    (k : ThetaExpansion.iwasawaCompactFactor R (Sum.inr q))
    (g : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q))
    (f : Plus R.A P C (Sum.inr q)) :
    localValue R.A P C (Sum.inr q) g (finiteMaxAction R P C q k f) =
      localValue R.A P C (Sum.inr q) (g * k.val) f := by
  change f.val (_ * _) = f.val (KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) (g * k.val))
  rw [map_mul]
  rfl

theorem finiteMax_reference (q : KPFinitePlace F) (hq : q ∉ C.exceptional)
    (hbad : ¬ KPAdelicCoverRestrictedProduct.Bad F q)
    (k : ThetaExpansion.iwasawaCompactFactor R (Sum.inr q)) :
    finiteMaxAction R P C q k (plusReference R.A P C (Sum.inr q)) =
      plusReference R.A P C (Sum.inr q) := by
  have hk := k.property
  change k.val ∈ (if KPAdelicCoverRestrictedProduct.Bad F q then _
    else KPAdelicCoverRestrictedProduct.finiteCompact F R.A.zeta12 R.A.primitive_zeta12 q) at hk
  rw [if_neg hbad, KPAdelicCoverRestrictedProduct.finiteCompact, dite_eq_right hbad] at hk
  obtain ⟨l, hl⟩ := hk
  have hmem : KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) k.val ∈
      (C.canonical q).iwasawa.compact.toOpenSubgroup := by
    have hm : KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) k.val ∈
        (KPLocalExceptionalConstruction.actualGoodCompactSplit F R.A.zeta12 R.A.primitive_zeta12 q
          (C.actual_compact q hq).choose).range := by
      refine ⟨l, ?_⟩
      change KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q)
        (KPGoodCompactSplitting.kStar F R.A.zeta12 R.A.primitive_zeta12 q _ l) = _
      rw [hl]
    exact Eq.mpr (congrArg (fun K : Subgroup
      (KPLocalExceptionalConstruction.ActualCover F R.A.zeta12 R.A.primitive_zeta12 q) =>
        KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) k.val ∈ K)
          (C.actual_compact q hq).choose_spec) hm
  exact plusReference_fixed R.A P C q hq ⟨_, hmem⟩

open KPCplxPrincipalSeriesCharts KPReferenceChange.StandardComplexImage

theorem archMax_matrix (w : InfinitePlace F)
    (g : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inl w))
    (hg : g ∈ ThetaExpansion.iwasawaCompactFactor R (Sum.inl w)) :
    rawMatrix R.A w g ∈ compactSubgroup := by
  apply (show ThetaExpansion.complexSU2Compact R w ≤
    compactSubgroup.comap (rawMatrix R.A w) from ?_) hg
  apply (Subgroup.closure_le _).mpr
  rintro g ⟨k, rfl⟩
  change rawMatrix R.A w _ ∈
    (Matrix.ProjGenLinGroup.mk.comp KPCplxCharacterHaar.complexSU2Embedding).range
  apply MonoidHom.mem_range.mpr
  refine ⟨k, ?_⟩
  change Matrix.ProjGenLinGroup.mk (KPCplxCharacterHaar.complexSU2Embedding k) =
    Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map (coordinate R.A w).toRingHom
      (Matrix.GeneralLinearGroup.map (coordinate R.A w).symm.toRingHom
        (KPCplxCharacterHaar.complexSU2Embedding k)))
  congr 1
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  exact (RingEquiv.apply_symm_apply (coordinate R.A w) _).symm

def archMaxAction (w : InfinitePlace F)
    (k : ThetaExpansion.iwasawaCompactFactor R (Sum.inl w)) :
    Plus R.A P C (Sum.inl w) →ₗ[ℂ] Plus R.A P C (Sum.inl w) :=
  (rawCentralCharacter R.A w k.val : ℂ) • KPLiteralScalarArchTensor.compactAction
    ⟨rawMatrix R.A w k.val, archMax_matrix R w k.val k.property⟩

theorem archMax_finite_subspace (w : InfinitePlace F) (f : Plus R.A P C (Sum.inl w)) :
    ∃ U : Submodule ℂ (Plus R.A P C (Sum.inl w)),
      Module.Finite ℂ U ∧ f ∈ U ∧
        ∀ k x, x ∈ U → archMaxAction R P C w k x ∈ U := by
  obtain ⟨U, hU, hf, hinv⟩ := KPLiteralScalarArchTensor.finite_local_subspace f
  exact ⟨U, hU, hf, fun k x hx => U.smul_mem _ (hinv _ x hx)⟩

theorem archMaxAction_value (w : InfinitePlace F)
    (k : ThetaExpansion.iwasawaCompactFactor R (Sum.inl w))
    (g : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inl w))
    (f : Plus R.A P C (Sum.inl w)) :
    localValue R.A P C (Sum.inl w) g (archMaxAction R P C w k f) =
      localValue R.A P C (Sum.inl w) (g * k.val) f := by
  change (KPSourceConvention.ordinaryGenuineCharacter F R.A.zeta12 R.A.primitive_zeta12 g.epsilon : ℂ) *
    ((KPSourceConvention.ordinaryGenuineCharacter F R.A.zeta12 R.A.primitive_zeta12 k.val.epsilon : ℂ) *
      f.val (complexMatrix R.A w g * complexMatrix R.A w k.val)) =
    (KPSourceConvention.ordinaryGenuineCharacter F R.A.zeta12 R.A.primitive_zeta12 (g * k.val).epsilon : ℂ) *
      f.val (complexMatrix R.A w (g * k.val))
  have he : (g * k.val).epsilon = g.epsilon * k.val.epsilon := by
    rw [KPLocalCover.mul_epsilon, KPLocalChartTopology.complex_sigmaTwo_eq_one, mul_one]
  have hm : complexMatrix R.A w (g * k.val) = complexMatrix R.A w g * complexMatrix R.A w k.val := map_mul _ _ _
  rw [he, hm, map_mul, Units.val_mul, mul_assoc]

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.ScalarSections.TensorMaximalCompactActions
section






noncomputable section
open scoped Classical NumberField TensorProduct
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open NumberField IsDedekindDomain KPGlobalTorusFiniteStages
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)

def localMaxAction (v : KPHilbert.Place F) :
    ThetaExpansion.iwasawaCompactFactor R v → Plus R.A P C v →ₗ[ℂ] Plus R.A P C v :=
  match v with
  | Sum.inl w => archMaxAction R P C w
  | Sum.inr q => fun k => finiteMaxAction R P C q k

theorem localMax_finite_subspace (v : KPHilbert.Place F) (f : Plus R.A P C v) :
    ∃ U : Submodule ℂ (Plus R.A P C v), Module.Finite ℂ U ∧ f ∈ U ∧
      ∀ k x, x ∈ U → localMaxAction R P C v k x ∈ U := by
  cases v with
  | inl w => exact archMax_finite_subspace R P C w f
  | inr q =>
    exact ⟨finiteMaxOrbit R P C q f, finiteMaxOrbit_finite R P C q f,
      mem_finiteMaxOrbit R P C q f, finiteMaxOrbit_stable R P C q f⟩

def stageMaxAction (s : RestrictedTensorSimple.Level (bad R.A P C))
    (k : ∀ j : s.val, ThetaExpansion.iwasawaCompactFactor R j.val) :
    RestrictedTensorSimple.Stage (Plus R.A P C) s.val →ₗ[ℂ]
      RestrictedTensorSimple.Stage (Plus R.A P C) s.val :=
  PiTensorProduct.map (fun j => localMaxAction R P C j.val (k j))

theorem stageMax_finite_subspace (s : RestrictedTensorSimple.Level (bad R.A P C))
    (x : RestrictedTensorSimple.Stage (Plus R.A P C) s.val) :
    ∃ U : Submodule ℂ (RestrictedTensorSimple.Stage (Plus R.A P C) s.val),
      Module.Finite ℂ U ∧ x ∈ U ∧
        ∀ k y, y ∈ U → stageMaxAction R P C s k y ∈ U := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    choose U hfinite hx hstable using fun j : s.val => localMax_finite_subspace R P C j.val (x j)
    let : ∀ j, Module.Finite ℂ (U j) := hfinite
    refine ⟨(PiTensorProduct.mapIncl U).range, inferInstance, ?_, ?_⟩
    · apply Submodule.smul_mem
      exact ⟨PiTensorProduct.tprod ℂ (fun j => (⟨x j, hx j⟩ : U j)), by
        simp [PiTensorProduct.mapIncl, PiTensorProduct.map_tprod]⟩
    · intro k y hy
      obtain ⟨z, rfl⟩ := hy
      let act (j : s.val) : U j →ₗ[ℂ] U j :=
        (localMaxAction R P C j.val (k j)).restrict (fun y hy => hstable j (k j) y hy)
      refine ⟨PiTensorProduct.map act z, ?_⟩
      change (PiTensorProduct.map (fun j => (U j).subtype)) (PiTensorProduct.map act z) =
        (PiTensorProduct.map (fun j => localMaxAction R P C j.val (k j)))
          ((PiTensorProduct.map (fun j => (U j).subtype)) z)
      rw [← LinearMap.comp_apply, ← PiTensorProduct.map_comp,
        ← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
      rfl
  | add x y hx hy =>
    obtain ⟨U, hU, hxU, hUs⟩ := hx
    obtain ⟨V, hV, hyV, hVs⟩ := hy
    let : Module.Finite ℂ U := hU
    let : Module.Finite ℂ V := hV
    refine ⟨U ⊔ V, inferInstance, Submodule.add_mem_sup hxU hyV, ?_⟩
    intro k z hz
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hz
    rw [map_add]
    exact Submodule.add_mem_sup (hUs k u hu) (hVs k v hv)

theorem localMaxAction_value (v : KPHilbert.Place F)
    (k : ThetaExpansion.iwasawaCompactFactor R v)
    (g : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 v)
    (f : Plus R.A P C v) :
    localValue R.A P C v g (localMaxAction R P C v k f) =
      localValue R.A P C v (g * k.val) f := by
  cases v with
  | inl w => exact archMaxAction_value R P C w k g f
  | inr q => exact finiteMaxAction_value R P C q k g f

theorem rawStageValue_maxAction (s : RestrictedTensorSimple.Level (bad R.A P C))
    (k : ThetaExpansion.fullProductCompactPreimage R) (g : Raw R.A)
    (x : RestrictedTensorSimple.Stage (Plus R.A P C) s.val) :
    rawStageValue R.A P C s g
      (stageMaxAction R P C s (fun j => ⟨k.val j.val, k.property j.val⟩) x) =
      rawStageValue R.A P C s (g * k.val) x := by
  have hm : (fun j : s.val =>
      (localValueMap R.A P C j.val (g j.val)).comp
        (localMaxAction R P C j.val ⟨k.val j.val, k.property j.val⟩)) =
      (fun j : s.val => localValueMap R.A P C j.val ((g * k.val) j.val)) := by
    funext j
    ext f
    exact localMaxAction_value R P C j.val ⟨_, k.property j.val⟩ (g j.val) f
  unfold rawStageValue stageMaxAction
  simp only [LinearMap.comp_apply]
  apply congrArg (fun y => rationalEvaluation R.A (comparison R.A P C
    (RestrictedTensorSimple.stageInclusion (Fiber R.A P C) (reference R.A P C) (bad R.A P C) s y)))
  rw [← LinearMap.comp_apply, ← PiTensorProduct.map_comp, hm]

theorem stageMaxAction_transition (s t : RestrictedTensorSimple.Level (bad R.A P C))
    (hst : s ≤ t) (k : ThetaExpansion.fullProductCompactPreimage R)
    (hfix : ∀ v, v ∉ s.val →
      localMaxAction R P C v ⟨k.val v, k.property v⟩ (plusReference R.A P C v) =
        plusReference R.A P C v)
    (x : RestrictedTensorSimple.Stage (Plus R.A P C) s.val) :
    stageMaxAction R P C t (fun j => ⟨k.val j.val, k.property j.val⟩)
      (RestrictedTensorSimple.transition (Plus R.A P C) (plusReference R.A P C) (bad R.A P C) s t hst x) =
    RestrictedTensorSimple.transition (Plus R.A P C) (plusReference R.A P C) (bad R.A P C) s t hst
      (stageMaxAction R P C s (fun j => ⟨k.val j.val, k.property j.val⟩) x) := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    simp only [map_smul]
    congr 1
    simp only [stageMaxAction, RestrictedTensorSimple.transition,
      RestrictedTensorSimple.insert_pure, PiTensorProduct.map_tprod]
    congr 1
    funext j
    by_cases hj : j.val ∈ s.val
    · simp only [dite_eq_left hj]
    · simpa only [dite_eq_right hj] using hfix j.val hj
  | add x y hx hy => simp only [map_add, hx, hy]

theorem rawCoreInsertion_maxAction (s : RestrictedTensorSimple.Level (bad R.A P C))
    (k : ThetaExpansion.fullProductCompactPreimage R) (g : Raw R.A)
    (hfix : ∀ v, v ∉ s.val →
      localMaxAction R P C v ⟨k.val v, k.property v⟩ (plusReference R.A P C v) =
        plusReference R.A P C v)
    (x : RestrictedTensorSimple.Stage (Plus R.A P C) s.val) :
    rawCoreInsertion R.A P C (RestrictedTensorSimple.stageInclusion (Plus R.A P C)
      (plusReference R.A P C) (bad R.A P C) s
      (stageMaxAction R P C s (fun j => ⟨k.val j.val, k.property j.val⟩) x)) g =
    rawCoreInsertion R.A P C (RestrictedTensorSimple.stageInclusion (Plus R.A P C)
      (plusReference R.A P C) (bad R.A P C) s x) (g * k.val) := by
  obtain ⟨u, hu⟩ := exists_reference_stage R.A P C g
  obtain ⟨v, hv⟩ := exists_reference_stage R.A P C (g * k.val)
  let t : RestrictedTensorSimple.Level (bad R.A P C) := ⟨s.val ∪ u.val ∪ v.val,
    (s.property.trans Finset.subset_union_left).trans Finset.subset_union_left⟩
  have hst : s ≤ t := Finset.subset_union_left.trans Finset.subset_union_left
  have ht : ∀ j, j ∉ t.val → localValue R.A P C j (g j) (plusReference R.A P C j) = reference R.A P C j :=
    fun j hj => hu j (fun h => hj (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
  have ht' : ∀ j, j ∉ t.val → localValue R.A P C j ((g * k.val) j)
      (plusReference R.A P C j) = reference R.A P C j :=
    fun j hj => hv j (fun h => hj (Finset.mem_union_right _ h))
  have hstep (y : RestrictedTensorSimple.Stage (Plus R.A P C) s.val) :
      RestrictedTensorSimple.stageInclusion (Plus R.A P C) (plusReference R.A P C) (bad R.A P C) s y =
      RestrictedTensorSimple.stageInclusion (Plus R.A P C) (plusReference R.A P C) (bad R.A P C) t
        (RestrictedTensorSimple.transition (Plus R.A P C) (plusReference R.A P C) (bad R.A P C) s t hst y) :=
    Module.DirectLimit.of_f.symm
  rw [hstep, hstep, rawCoreInsertion_stage R.A P C t _ g ht,
    rawCoreInsertion_stage R.A P C t _ (g * k.val) ht',
    ← stageMaxAction_transition R P C s t hst k hfix]
  exact rawStageValue_maxAction R P C t k g _

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.ScalarSections.KFiniteEvaluators
section






noncomputable section
open scoped Classical NumberField
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open NumberField IsDedekindDomain KPGlobalTorusFiniteStages
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)

def stageScalarInsertion (s : RestrictedTensorSimple.Level (bad R.A P C)) :
    RestrictedTensorSimple.Stage (Plus R.A P C) s.val →ₗ[ℂ]
      KPLiteralRaw.Functions F R.A.zeta12 R.A.primitive_zeta12 :=
  (quotientCoreEvaluator R.A P C).comp
    (RestrictedTensorSimple.stageInclusion (Plus R.A P C) (plusReference R.A P C) (bad R.A P C) s)

theorem stageScalarInsertion_maxAction (s : RestrictedTensorSimple.Level (bad R.A P C))
    (k : ThetaExpansion.fullProductCompactPreimage R)
    (hfix : ∀ v, v ∉ s.val →
      localMaxAction R P C v ⟨k.val v, k.property v⟩ (plusReference R.A P C v) =
        plusReference R.A P C v)
    (x : RestrictedTensorSimple.Stage (Plus R.A P C) s.val) :
    KPLiteralRaw.rightAction F R.A.zeta12 R.A.primitive_zeta12
      (KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
        (KPAdelicCoverRestrictedProduct.amalgamation F R.A.zeta12 R.A.primitive_zeta12 k.val))
      (stageScalarInsertion R P C s x) =
    stageScalarInsertion R P C s
      (stageMaxAction R P C s (fun j => ⟨k.val j.val, k.property j.val⟩) x) := by
  funext g
  induction g using QuotientGroup.induction_on with
  | H g =>
    induction g using QuotientGroup.induction_on with
    | H g =>
      change quotientCoreValue R.A P C
        (RestrictedTensorSimple.stageInclusion _ _ _ s x)
        (KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
          (KPAdelicCoverRestrictedProduct.amalgamation F R.A.zeta12 R.A.primitive_zeta12 g) *
        KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
          (KPAdelicCoverRestrictedProduct.amalgamation F R.A.zeta12 R.A.primitive_zeta12 k.val)) = _
      rw [← map_mul, ← map_mul]
      exact (rawCoreInsertion_maxAction R P C s k g hfix x).symm

theorem reference_fixed_outside (s : RestrictedTensorSimple.Level (bad R.A P C))
    (hgood : ∀ q : KPFinitePlace F, Sum.inr q ∉ s.val → ¬ KPAdelicCoverRestrictedProduct.Bad F q)
    (k : ThetaExpansion.fullProductCompactPreimage R) :
    ∀ v, v ∉ s.val →
      localMaxAction R P C v ⟨k.val v, k.property v⟩ (plusReference R.A P C v) =
        plusReference R.A P C v := by
  intro v hv
  have hb : v ∉ bad R.A P C := fun h => hv (s.property h)
  cases v with
  | inl w => simp [bad, KPGlobalResidualConstruction.ScalarAbsorption.fullBad] at hb
  | inr q =>
    apply finiteMax_reference R P C q
    · simpa [bad, KPGlobalResidualConstruction.ScalarAbsorption.fullBad] using hb
    · exact hgood q hv

theorem stageScalarInsertion_kFinite (s : RestrictedTensorSimple.Level (bad R.A P C))
    (hgood : ∀ q : KPFinitePlace F, Sum.inr q ∉ s.val → ¬ KPAdelicCoverRestrictedProduct.Bad F q)
    (x : RestrictedTensorSimple.Stage (Plus R.A P C) s.val) :
    KPLiteralRaw.KFinite F R.A.zeta12 R.A.primitive_zeta12 (ThetaExpansion.fullProductCompact R)
      (stageScalarInsertion R P C s x) := by
  obtain ⟨U, hU, hx, hstable⟩ := stageMax_finite_subspace R P C s x
  let : Module.Finite ℂ U := hU
  let inc := (stageScalarInsertion R P C s).comp U.subtype
  refine ⟨inc.range, inferInstance, ⟨⟨x, hx⟩, rfl⟩, ?_⟩
  intro k y hy
  obtain ⟨z, rfl⟩ := hy
  obtain ⟨a, ha, hak⟩ := Subgroup.mem_map.mp k.property
  let ak : ThetaExpansion.fullProductCompactPreimage R := ⟨a, ha⟩
  let ks (j : s.val) : ThetaExpansion.iwasawaCompactFactor R j.val := ⟨ak.val j.val, ak.property j.val⟩
  refine ⟨⟨stageMaxAction R P C s ks z.val, hstable ks z.val z.property⟩, ?_⟩
  change stageScalarInsertion R P C s (stageMaxAction R P C s ks z.val) =
    KPLiteralRaw.rightAction F R.A.zeta12 R.A.primitive_zeta12 k.val
      (stageScalarInsertion R P C s z.val)
  rw [← hak]
  exact (stageScalarInsertion_maxAction R P C s ak (reference_fixed_outside R P C s hgood ak) z.val).symm

theorem quotientCoreEvaluator_kFinite
    (x : RestrictedTensorSimple.Core (Plus R.A P C) (plusReference R.A P C) (bad R.A P C)) :
    KPLiteralRaw.KFinite F R.A.zeta12 R.A.primitive_zeta12 (ThetaExpansion.fullProductCompact R)
      (quotientCoreEvaluator R.A P C x) := by
  let : Nonempty (RestrictedTensorSimple.Level (bad R.A P C)) := ⟨⟨bad R.A P C, le_rfl⟩⟩
  induction x using Module.DirectLimit.induction_on with
  | ih s x =>
    let E : Finset (KPHilbert.Place F) := (KPAdelicCoverRestrictedProduct.bad_finite F).toFinset.image Sum.inr
    let t : RestrictedTensorSimple.Level (bad R.A P C) :=
      ⟨s.val ∪ E, s.property.trans Finset.subset_union_left⟩
    have hst : s ≤ t := Finset.subset_union_left
    have hgood : ∀ q : KPFinitePlace F, Sum.inr q ∉ t.val → ¬ KPAdelicCoverRestrictedProduct.Bad F q := by
      intro q hq hb
      exact hq (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨q, (Set.Finite.mem_toFinset _).mpr hb, rfl⟩))
    change KPLiteralRaw.KFinite _ _ _ _ (stageScalarInsertion R P C s x)
    have he : stageScalarInsertion R P C s x = stageScalarInsertion R P C t
        (RestrictedTensorSimple.transition (Plus R.A P C) (plusReference R.A P C) (bad R.A P C) s t hst x) :=
      congrArg (quotientCoreEvaluator R.A P C) Module.DirectLimit.of_f.symm
    rw [he]
    exact stageScalarInsertion_kFinite R P C t hgood _

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.ScalarSections.TensorFiberContraction
section






noncomputable section
open scoped Classical NumberField NNReal
open NumberField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPGlobalTorusFiniteStages KPGlobalResidualConstruction
open _root_.DedekindZetaZeroFree.FourierContinuation.LiteralSource renaming referenceStage → referenceStage
open _root_.DedekindZetaZeroFree.FourierContinuation.LiteralSource renaming expand → expand
open _root_.DedekindZetaZeroFree.FourierContinuation.LiteralSource renaming le_expand → le_expand
open _root_.DedekindZetaZeroFree.FourierContinuation.LiteralSource renaming expand_mono → expand_mono
open _root_.DedekindZetaZeroFree.FourierContinuation.LiteralSource renaming expand_tail → expand_tail
variable {F : Type} [Field F] [NumberField F] (A : SArithmeticData F)
variable (P : CompatibleModelData F A.zeta12 A.primitive_zeta12)
variable (C : LocalFiberData F A.zeta12 A.primitive_zeta12 P)
local notation "ζ" => A.zeta12
local notation "hζ" => A.primitive_zeta12

def productComparison : RestrictedTensorSimple.Core (Fiber A P C) (reference A P C) (bad A P C) →ₗ[ℂ]
    KPGlobalTorusPeriodizationInverse.ProductUnitary F ζ hζ P :=
  (finiteTensorMap A P C).comp (ScalarAbsorption.absorb
    (A := InfinitePlace F) (LocalFiber F ζ hζ P C) (localReference F ζ hζ P C) C.exceptional)

def rawStageFiber (s : RestrictedTensorSimple.Level (bad A P C)) (g : Raw A) :
    RestrictedTensorSimple.Stage (Plus A P C) s.val →ₗ[ℂ]
      KPGlobalTorusPeriodizationInverse.ProductUnitary F ζ hζ P :=
  ((productComparison A P C).comp
    (RestrictedTensorSimple.stageInclusion (Fiber A P C) (reference A P C) (bad A P C) s)).comp
      (PiTensorProduct.map (fun j => localValueMap A P C j.val (g j.val)))

private theorem rawStageFiber_transition (s t : RestrictedTensorSimple.Level (bad A P C))
    (hst : s ≤ t) (g : Raw A)
    (hnew : ∀ v ∈ t.val, v ∉ s.val →
      localValue A P C v (g v) (plusReference A P C v) = reference A P C v)
    (x : RestrictedTensorSimple.Stage (Plus A P C) s.val) :
    rawStageFiber A P C t g (RestrictedTensorSimple.transition (Plus A P C)
      (plusReference A P C) (bad A P C) s t hst x) = rawStageFiber A P C s g x := by
  have hm : PiTensorProduct.map (fun j : t.val => localValueMap A P C j.val (g j.val))
      (RestrictedTensorSimple.insert (Plus A P C) (plusReference A P C) s.val t.val hst x) =
      RestrictedTensorSimple.insert (Fiber A P C) (reference A P C) s.val t.val hst
        (PiTensorProduct.map (fun j : s.val => localValueMap A P C j.val (g j.val)) x) := by
    induction x using PiTensorProduct.induction_on with
    | smul_tprod c x =>
      simp only [map_smul]
      congr 1
      rw [RestrictedTensorSimple.insert_pure, PiTensorProduct.map_tprod,
        PiTensorProduct.map_tprod, RestrictedTensorSimple.insert_pure]
      congr 1
      funext j
      by_cases hj : j.val ∈ s.val
      · simp [hj, localValueMap]
      · simpa [hj, localValueMap] using hnew j.val j.property hj
    | add x y hx hy => simp only [map_add, hx, hy]
  unfold rawStageFiber
  simp only [LinearMap.comp_apply, RestrictedTensorSimple.transition]
  rw [hm]
  exact congrArg (productComparison A P C) Module.DirectLimit.of_f

 def stageFiberLift (s : RestrictedTensorSimple.Level (bad A P C)) (g : Raw A) :
    RestrictedTensorSimple.Stage (Plus A P C) s.val →ₗ[ℂ]
      KPGlobalTorusPeriodizationInverse.ProductUnitary F ζ hζ P :=
  (rawStageFiber A P C (expand A P C s g) g).comp
    (RestrictedTensorSimple.transition (Plus A P C) (plusReference A P C)
      (bad A P C) s (expand A P C s g) (le_expand A P C s g))

 theorem stageFiberLift_transition (s t : RestrictedTensorSimple.Level (bad A P C))
    (hst : s ≤ t) (g : Raw A) (x : RestrictedTensorSimple.Stage (Plus A P C) s.val) :
    stageFiberLift A P C t g (RestrictedTensorSimple.transition (Plus A P C)
      (plusReference A P C) (bad A P C) s t hst x) = stageFiberLift A P C s g x := by
  dsimp only [stageFiberLift, LinearMap.comp_apply]
  rw [(RestrictedTensorSimple.directedSystem (Plus A P C) (plusReference A P C)
    (bad A P C)).map_map hst (le_expand A P C t g)]
  rw [← (RestrictedTensorSimple.directedSystem (Plus A P C) (plusReference A P C)
    (bad A P C)).map_map (le_expand A P C s g) (expand_mono A P C hst g)]
  exact rawStageFiber_transition A P C _ _ (expand_mono A P C hst g) g
    (fun v _ hv => expand_tail A P C s g v hv) _

def rawCoreFiber (g : Raw A) :
    RestrictedTensorSimple.Core (Plus A P C) (plusReference A P C) (bad A P C) →ₗ[ℂ]
      KPGlobalTorusPeriodizationInverse.ProductUnitary F ζ hζ P :=
  Module.DirectLimit.lift ℂ _ _ _ (fun s => stageFiberLift A P C s g)
    (fun s t hst x => stageFiberLift_transition A P C s t hst g x)

theorem rawCoreFiber_stage (s : RestrictedTensorSimple.Level (bad A P C))
    (x : RestrictedTensorSimple.Stage (Plus A P C) s.val) (g : Raw A)
    (htail : ∀ v, v ∉ s.val → localValue A P C v (g v) (plusReference A P C v) = reference A P C v) :
    rawCoreFiber A P C g (RestrictedTensorSimple.stageInclusion (Plus A P C)
      (plusReference A P C) (bad A P C) s x) = rawStageFiber A P C s g x := by
  unfold rawCoreFiber RestrictedTensorSimple.stageInclusion
  rw [Module.DirectLimit.lift_of]
  exact rawStageFiber_transition A P C s _ (le_expand A P C s g) g (fun v _ hv => htail v hv) x

theorem rawCoreValue_fiber (g : Raw A)
    (x : RestrictedTensorSimple.Core (Plus A P C) (plusReference A P C) (bad A P C)) :
    rawCoreValue A P C g x = rationalEvaluation A
      (PrincipalOfKP.ResidueCoreBridge.CanonicalBinding.productUnitaryToRational F ζ hζ P
        (rawCoreFiber A P C g x)) := by
  letI : Nonempty (RestrictedTensorSimple.Level (bad A P C)) := ⟨⟨bad A P C, le_rfl⟩⟩
  induction x using Module.DirectLimit.induction_on with
  | ih s x =>
    change rawCoreValue A P C g (RestrictedTensorSimple.stageInclusion _ _ _ s x) =
      rationalEvaluation A (PrincipalOfKP.ResidueCoreBridge.CanonicalBinding.productUnitaryToRational F ζ hζ P
        (rawCoreFiber A P C g (RestrictedTensorSimple.stageInclusion (Plus A P C)
          (plusReference A P C) (bad A P C) s x)))
    let t := expand A P C s g
    have he : RestrictedTensorSimple.stageInclusion (Plus A P C) (plusReference A P C) (bad A P C) s x =
        RestrictedTensorSimple.stageInclusion (Plus A P C) (plusReference A P C) (bad A P C) t
          (RestrictedTensorSimple.transition (Plus A P C) (plusReference A P C) (bad A P C) s t
            (le_expand A P C s g) x) := Module.DirectLimit.of_f.symm
    rw [he, rawCoreFiber_stage A P C t _ g (expand_tail A P C s g)]
    exact rawCoreInsertion_stage A P C t
      (RestrictedTensorSimple.transition (Plus A P C) (plusReference A P C) (bad A P C) s t
        (le_expand A P C s g) x) g (expand_tail A P C s g)

theorem rawStageFiber_pure (s : RestrictedTensorSimple.Level (bad A P C))
    (x : ∀ j : s.val, Plus A P C j.val) (g : Raw A) :
    rawStageFiber A P C s g (PiTensorProduct.tprod ℂ x) =
      (∏ w : s.val.toLeft, localValue A P C (Sum.inl w.val) (g (Sum.inl w.val))
        (x ⟨Sum.inl w.val, Finset.mem_toLeft.mp w.property⟩)) •
      finiteTensorRealization F ζ hζ P C s.val.toRight
        (ScalarAbsorption.rightLevel C.exceptional s).property
        (PiTensorProduct.tprod ℂ (fun q : s.val.toRight =>
          localValue A P C (Sum.inr q.val) (g (Sum.inr q.val))
            (x ⟨Sum.inr q.val, Finset.mem_toRight.mp q.property⟩))) := by
  unfold rawStageFiber productComparison
  simp only [LinearMap.comp_apply, PiTensorProduct.map_tprod, ScalarAbsorption.absorb_stage,
    ScalarAbsorption.stageEquiv_pure, map_smul]
  rw [finiteTensorMap_stage]
  rfl

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.ScalarSections.FiberProductFormula
section






noncomputable section
open scoped Classical NumberField NNReal BigOperators
open NumberField IsDedekindDomain
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPGlobalTorusFiniteStages KPAdelicCoverRestrictedProduct KPGlobalResidualConstruction
variable {F : Type} [Field F] [NumberField F] (A : SArithmeticData F)
variable (P : CompatibleModelData F A.zeta12 A.primitive_zeta12)
variable (C : LocalFiberData F A.zeta12 A.primitive_zeta12 P)
local notation "ζ" => A.zeta12
local notation "hζ" => A.primitive_zeta12

def pureSections (s : RestrictedTensorSimple.Level (bad A P C))
    (x : ∀ j : s.val, Plus A P C j.val) (v : KPHilbert.Place F) : Plus A P C v :=
  if h : v ∈ s.val then x ⟨v, h⟩ else plusReference A P C v

def archValues (f : ∀ v, Plus A P C v) (g : Raw A) : ℂ :=
  ∏ w, localValue A P C (Sum.inl w) (g (Sum.inl w)) (f (Sum.inl w))

def fiberEvaluation (f : ∀ v, Plus A P C v) (g : Raw A) (q : KPFinitePlace F)
    (t : KPLocalExceptionalConstruction.actualTorus F ζ hζ q) : ℂ :=
  localUntwistedEvaluation F ζ hζ P C q (localValue A P C (Sum.inr q) (g (Sum.inr q))
    (f (Sum.inr q))) t

private theorem all_arch_mem (s : RestrictedTensorSimple.Level (bad A P C)) (w : InfinitePlace F) :
    Sum.inl w ∈ s.val := s.property (by simp [bad, ScalarAbsorption.fullBad])

theorem rawCoreFiber_pure_formula (s : RestrictedTensorSimple.Level (bad A P C))
    (x : ∀ j : s.val, Plus A P C j.val) (g raw : Raw A)
    (t : ∀ q, KPLocalExceptionalConstruction.actualTorus F ζ hζ q)
    (e : KPGlobalTorusFunctionData.E F ζ hζ)
    (hg : ∀ v, v ∉ s.val → localValue A P C v (g v) (plusReference A P C v) = reference A P C v)
    (ht : ∀ q, (t q).val = KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (raw (Sum.inr q)))
    (he : scalarQuotient F ζ hζ (amalgamation F ζ hζ raw) = e.val) :
    (rawCoreFiber A P C g (RestrictedTensorSimple.stageInclusion (Plus A P C)
      (plusReference A P C) (bad A P C) s (PiTensorProduct.tprod ℂ x))).val.val e =
      archValues A P C (pureSections A P C s x) g *
        (∏ w, (KPSourceConvention.ordinaryGenuineCharacter F ζ hζ (raw (Sum.inl w)).epsilon : ℂ)) *
        ∏ᶠ q, fiberEvaluation A P C (pureSections A P C s x) g q (t q) := by
  rw [rawCoreFiber_stage A P C s _ g hg, rawStageFiber_pure]
  change (∏ w : s.val.toLeft, localValue A P C (Sum.inl w.val) (g (Sum.inl w.val))
      (x ⟨Sum.inl w.val, Finset.mem_toLeft.mp w.property⟩)) * _ = _
  rw [EisensteinReferenceSections.FullTorusFormula.finiteTensorRealization_full_raw_formula F ζ hζ P C
    s.val.toRight (ScalarAbsorption.rightLevel C.exceptional s).property
    (fun q => localValue A P C (Sum.inr q.val) (g (Sum.inr q.val))
      (x ⟨Sum.inr q.val, Finset.mem_toRight.mp q.property⟩)) raw t e ht he]
  have ha : (∏ w : s.val.toLeft, localValue A P C (Sum.inl w.val) (g (Sum.inl w.val))
      (x ⟨Sum.inl w.val, Finset.mem_toLeft.mp w.property⟩)) =
      archValues A P C (pureSections A P C s x) g := by
    have hl : s.val.toLeft = Finset.univ := Finset.eq_univ_of_forall
      (fun w => Finset.mem_toLeft.mpr (all_arch_mem A P C s w))
    have hp : (∏ w : s.val.toLeft, localValue A P C (Sum.inl w.val) (g (Sum.inl w.val))
        (x ⟨Sum.inl w.val, Finset.mem_toLeft.mp w.property⟩)) =
        ∏ w : s.val.toLeft, localValue A P C (Sum.inl w.val) (g (Sum.inl w.val))
          (pureSections A P C s x (Sum.inl w.val)) := by
      apply Finset.prod_congr rfl
      intro w _
      simp only [pureSections, dif_pos (all_arch_mem A P C s w.val)]
    rw [hp]
    exact (Finset.prod_coe_sort s.val.toLeft (fun w => localValue A P C (Sum.inl w)
      (g (Sum.inl w)) (pureSections A P C s x (Sum.inl w)))).trans (by rw [hl]; rfl)
  rw [ha, mul_assoc]
  congr 2
  apply finprod_congr
  intro q
  unfold fiberEvaluation
  congr 1
  by_cases hq : Sum.inr q ∈ s.val
  · simp [pureSections, hq, Finset.mem_toRight.mpr hq]
  · have hn : q ∉ s.val.toRight := fun h => hq (Finset.mem_toRight.mp h)
    simp only [dif_neg hn, pureSections, dif_neg hq]
    exact (hg (Sum.inr q) hq).symm

theorem fiberEvaluation_finiteSupport (s : RestrictedTensorSimple.Level (bad A P C))
    (x : ∀ j : s.val, Plus A P C j.val) (g raw : Raw A)
    (t : ∀ q, KPLocalExceptionalConstruction.actualTorus F ζ hζ q)
    (hg : ∀ v, v ∉ s.val → localValue A P C v (g v) (plusReference A P C v) = reference A P C v)
    (ht : ∀ q, (t q).val = KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (raw (Sum.inr q))) :
    Function.HasFiniteMulSupport (fun q => fiberEvaluation A P C (pureSections A P C s x) g q (t q)) := by
  have hs := local_evaluation_finiteSupport F ζ hζ P C s.val.toRight
    (ScalarAbsorption.rightLevel C.exceptional s).property
    (fun q => localValue A P C (Sum.inr q.val) (g (Sum.inr q.val))
      (x ⟨Sum.inr q.val, Finset.mem_toRight.mp q.property⟩)) raw t ht
  convert hs using 1
  funext q
  unfold fiberEvaluation
  congr 1
  by_cases hq : Sum.inr q ∈ s.val
  · simp [pureSections, hq, Finset.mem_toRight.mpr hq]
  · have hn : q ∉ s.val.toRight := fun h => hq (Finset.mem_toRight.mp h)
    simp only [dif_neg hn, pureSections, dif_neg hq]
    exact hg (Sum.inr q) hq
end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Torus.ScalarSections.FiberCovariance
section






noncomputable section
open scoped Classical NumberField NNReal BigOperators
open NumberField IsDedekindDomain
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPGlobalTorusFiniteStages KPAdelicCoverRestrictedProduct KPGlobalResidualConstruction
variable {F : Type} [Field F] [NumberField F] (A : SArithmeticData F)
variable (P : CompatibleModelData F A.zeta12 A.primitive_zeta12)
variable (C : LocalFiberData F A.zeta12 A.primitive_zeta12 P)
local notation "ζ" => A.zeta12
local notation "hζ" => A.primitive_zeta12

theorem fiberEvaluation_left (f : ∀ v, Plus A P C v) (u g : Raw A) (q : KPFinitePlace F)
    (x t : KPLocalExceptionalConstruction.actualTorus F ζ hζ q)
    (ht : t.val = KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (u (Sum.inr q))) :
    fiberEvaluation A P C f (u * g) q x =
      (Real.rpow (KPGlobalCenterRationalCharacter.localAbs F (Sum.inr q)
        ((C.canonical q).borel.coordinate t)) (2/3 : ℝ) : ℂ) *
      fiberEvaluation A P C f g q (x * t) := by
  unfold fiberEvaluation
  change localUntwistedEvaluation F ζ hζ P C q
    (localValue A P C (Sum.inr q) (u (Sum.inr q) * g (Sum.inr q)) (f (Sum.inr q))) x = _
  rw [localValue_finite_torus A P C q _ _ _ t ht, EisensteinReferenceSections.LocalTorus.finite_deltaHalf]
  change (Real.rpow _ (1/2 : ℝ) : ℂ) *
    ((localTau F ζ hζ P C q t _).val x) / _ = _
  rw [mul_div_assoc]
  change (Real.rpow _ (1/2 : ℝ) : ℂ) * localUntwistedEvaluation F ζ hζ P C q
    (localTau F ζ hζ P C q t _) x = _
  rw [EisensteinReferenceSections.SourceTorusEvaluation.untwisted_tau]
  have hpos : 0 < ((KPGlobalCenterRationalCharacter.localAbs F (Sum.inr q)
      ((C.canonical q).borel.coordinate t) : ℝ≥0) : ℝ) := by
    exact_mod_cast KPGlobalCenterRationalCharacter.localAbs_pos F _ _
  have hh := EisensteinReferenceSections.SourceTorusCovariance.rpow_factor _ hpos
  rw [← hh]
  ring

private theorem archValues_left (f : ∀ v, Plus A P C v) (u g : Raw A)
    (a d : InfinitePlace F → ℂˣ) (b : InfinitePlace F → ℂ)
    (hp : ∀ w, complexMatrix A w (u (Sum.inl w)) =
      KPCplxPrincipalSeriesCharts.upperTriangular (a w) (d w) (b w)) :
    archValues A P C f (u * g) =
      (∏ w, (Real.rpow (KPCplxPrincipalSeriesCharts.complexAbs ((a w : ℂ)/(d w : ℂ))) (2/3 : ℝ) : ℂ)) *
      (∏ w, (KPSourceConvention.ordinaryGenuineCharacter F ζ hζ (u (Sum.inl w)).epsilon : ℂ)) *
      archValues A P C f g := by
  unfold archValues
  simp_rw [show ∀ w, (u*g) (Sum.inl w) = u (Sum.inl w)*g (Sum.inl w) from fun _ => rfl,
    localValue_arch_torus A P C _ _ _ _ _ _ _ (hp _)]
  simp only [KPCplxPrincipalSeriesCharts.inductionWeight, KPCplxPrincipalSeriesCharts.positiveParameter]
  norm_num
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]

theorem rawCoreFiber_pure_torus (s : RestrictedTensorSimple.Level (bad A P C))
    (x : ∀ j : s.val, Plus A P C j.val) (u g : Raw A)
    (t : ∀ q, KPLocalExceptionalConstruction.actualTorus F ζ hζ q)
    (a d : InfinitePlace F → ℂˣ) (b : InfinitePlace F → ℂ)
    (e : KPGlobalTorusFunctionData.E F ζ hζ)
    (hg : ∀ v, v ∉ s.val → localValue A P C v (g v) (plusReference A P C v) = reference A P C v)
    (hug : ∀ v, v ∉ s.val → localValue A P C v ((u*g) v) (plusReference A P C v) = reference A P C v)
    (ht : ∀ q, (t q).val = KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (u (Sum.inr q)))
    (hp : ∀ w, complexMatrix A w (u (Sum.inl w)) =
      KPCplxPrincipalSeriesCharts.upperTriangular (a w) (d w) (b w))
    (he : scalarQuotient F ζ hζ (amalgamation F ζ hζ u) = e.val) :
    rawCoreFiber A P C (u*g) (RestrictedTensorSimple.stageInclusion (Plus A P C)
      (plusReference A P C) (bad A P C) s (PiTensorProduct.tprod ℂ x)) =
      (KPGlobalTorusFunctionData.deltaHalf F ζ hζ e *
        ((KPGlobalCenterRationalCharacter.nu F ζ hζ e : ℝ≥0) : ℂ)) •
      KPGlobalTorusPeriodizationInverse.rightAction F ζ hζ (productModel F ζ hζ P) e
        (rawCoreFiber A P C g (RestrictedTensorSimple.stageInclusion (Plus A P C)
          (plusReference A P C) (bad A P C) s (PiTensorProduct.tprod ℂ x))) := by
  apply Subtype.ext
  apply Subtype.ext
  funext z
  obtain ⟨raw, tz, az, dz, htz, hpz, hez⟩ := EisensteinReferenceSections.TorusNorms.raw_lifts F ζ hζ z
  have hmul q : (tz q*t q).val = KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)
      ((raw*u) (Sum.inr q)) := by
    change (tz q).val*(t q).val = _
    rw [htz, ht, ← map_mul]
    rfl
  have hemul : scalarQuotient F ζ hζ (amalgamation F ζ hζ (raw*u)) = (z*e).val := by
    rw [map_mul, map_mul, hez, he]
    rfl
  change _ = (KPGlobalTorusFunctionData.deltaHalf F ζ hζ e *
    ((KPGlobalCenterRationalCharacter.nu F ζ hζ e : ℝ≥0) : ℂ)) * _
  rw [KPGlobalTorusPeriodizationInverse.rightAction_formula]
  rw [rawCoreFiber_pure_formula A P C s x (u*g) raw tz z hug htz hez,
    rawCoreFiber_pure_formula A P C s x g (raw*u) (fun q => tz q*t q) (z*e) hg hmul hemul,
    archValues_left A P C _ u g a d b hp, EisensteinReferenceSections.SourceTorusEvaluation.phase_mul]
  let n q : ℂ := (Real.rpow (EisensteinReferenceSections.TorusNorms.localNorm F ζ hζ P C t a d (Sum.inr q)) (2/3 : ℝ) : ℂ)
  have hl q : fiberEvaluation A P C (pureSections A P C s x) (u*g) q (tz q) =
      n q * fiberEvaluation A P C (pureSections A P C s x) g q (tz q*t q) :=
    fiberEvaluation_left A P C _ u g q _ _ (ht q)
  simp_rw [hl]
  have hp' : ∀ w, EisensteinReferenceSections.LocalCovariance.complexMatrix F ζ hζ w (u (Sum.inl w)) =
      KPCplxPrincipalSeriesCharts.upperTriangular (a w) (d w) (b w) := hp
  have hs := (EisensteinReferenceSections.TorusNorms.given_raw_norm F ζ hζ P C u t a d b e ht hp' he).1
  have hns : Function.HasFiniteMulSupport n :=
    (hs.comp (g := fun r : ℝ => (Real.rpow r (2/3 : ℝ) : ℂ)) (by norm_num)).comp_of_injective Sum.inr_injective
  have hvs := fiberEvaluation_finiteSupport A P C s x g (raw*u) (fun q => tz q*t q) hg hmul
  rw [finprod_mul_distrib hns hvs]
  have hm := EisensteinReferenceSections.SourceTorusCovariance.multiplier F ζ hζ P C u t a d b e ht hp' he
  change (∏ w, (Real.rpow (KPCplxPrincipalSeriesCharts.complexAbs ((a w : ℂ)/(d w : ℂ))) (2/3 : ℝ) : ℂ)) *
    ∏ᶠ q, n q = _ at hm
  rw [← hm]
  ring
end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.ScalarSections.RationalInduction
section






noncomputable section
open scoped Classical NumberField NNReal BigOperators
open NumberField IsDedekindDomain
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPGlobalTorusFiniteStages KPAdelicCoverRestrictedProduct KPGlobalResidualConstruction
open KPGlobalTorusPeriodizationInverse hiding productModel
attribute [local instance] KPGlobalTorusPeriodizationInverse.modelTopology
variable {F : Type} [Field F] [NumberField F] (A : SArithmeticData F)
variable (P : CompatibleModelData F A.zeta12 A.primitive_zeta12)
variable (C : LocalFiberData F A.zeta12 A.primitive_zeta12 P)
local notation "ζ" => A.zeta12
local notation "hζ" => A.primitive_zeta12

private theorem pure_rawCoreFiber_torus (s : RestrictedTensorSimple.Level (bad A P C))
    (x : ∀ j : s.val, Plus A P C j.val) (u g : Raw A)
    (t : ∀ q, KPLocalExceptionalConstruction.actualTorus F ζ hζ q)
    (a d : InfinitePlace F → ℂˣ) (b : InfinitePlace F → ℂ)
    (e : KPGlobalTorusFunctionData.E F ζ hζ)
    (ht : ∀ q, (t q).val = KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (u (Sum.inr q)))
    (hp : ∀ w, complexMatrix A w (u (Sum.inl w)) =
      KPCplxPrincipalSeriesCharts.upperTriangular (a w) (d w) (b w))
    (he : scalarQuotient F ζ hζ (amalgamation F ζ hζ u) = e.val) :
    rawCoreFiber A P C (u*g) (RestrictedTensorSimple.stageInclusion (Plus A P C)
      (plusReference A P C) (bad A P C) s (PiTensorProduct.tprod ℂ x)) =
      (KPGlobalTorusFunctionData.deltaHalf F ζ hζ e *
        ((KPGlobalCenterRationalCharacter.nu F ζ hζ e : ℝ≥0) : ℂ)) •
      rightAction F ζ hζ (productModel F ζ hζ P) e
        (rawCoreFiber A P C g (RestrictedTensorSimple.stageInclusion (Plus A P C)
          (plusReference A P C) (bad A P C) s (PiTensorProduct.tprod ℂ x))) := by
  obtain ⟨v, hv⟩ := exists_reference_stage A P C g
  obtain ⟨w, hw⟩ := exists_reference_stage A P C (u*g)
  let z : RestrictedTensorSimple.Level (bad A P C) := ⟨s.val ∪ v.val ∪ w.val,
    (s.property.trans Finset.subset_union_left).trans Finset.subset_union_left⟩
  have hsz : s ≤ z := Finset.subset_union_left.trans Finset.subset_union_left
  let y : ∀ j : z.val, Plus A P C j.val := fun j => pureSections A P C s x j.val
  have hi : RestrictedTensorSimple.stageInclusion (Plus A P C) (plusReference A P C) (bad A P C) z
      (PiTensorProduct.tprod ℂ y) = RestrictedTensorSimple.stageInclusion _ _ _ s (PiTensorProduct.tprod ℂ x) := by
    have hins := RestrictedTensorSimple.insert_pure (Plus A P C) (plusReference A P C) s.val z.val hsz x
    have hins' := congrArg (RestrictedTensorSimple.stageInclusion (Plus A P C)
      (plusReference A P C) (bad A P C) z) hins
    convert hins'.symm.trans Module.DirectLimit.of_f using 1
    · congr 2
      funext j
      change (if h : j.val ∈ s.val then x ⟨j.val, h⟩ else plusReference A P C j.val) = _
      split_ifs <;> rfl
    · rfl
  rw [← hi]
  apply rawCoreFiber_pure_torus A P C z y u g t a d b e
  · intro p hp
    exact hv p (fun h => hp (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
  · intro p hp
    exact hw p (fun h => hp (Finset.mem_union_right _ h))
  · exact ht
  · exact hp
  · exact he

theorem rawCoreFiber_torus
    (x : RestrictedTensorSimple.Core (Plus A P C) (plusReference A P C) (bad A P C))
    (u g : Raw A) (t : ∀ q, KPLocalExceptionalConstruction.actualTorus F ζ hζ q)
    (a d : InfinitePlace F → ℂˣ) (b : InfinitePlace F → ℂ)
    (e : KPGlobalTorusFunctionData.E F ζ hζ)
    (ht : ∀ q, (t q).val = KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (u (Sum.inr q)))
    (hp : ∀ w, complexMatrix A w (u (Sum.inl w)) =
      KPCplxPrincipalSeriesCharts.upperTriangular (a w) (d w) (b w))
    (he : scalarQuotient F ζ hζ (amalgamation F ζ hζ u) = e.val) :
    rawCoreFiber A P C (u*g) x = (KPGlobalTorusFunctionData.deltaHalf F ζ hζ e *
        ((KPGlobalCenterRationalCharacter.nu F ζ hζ e : ℝ≥0) : ℂ)) •
      rightAction F ζ hζ (productModel F ζ hζ P) e (rawCoreFiber A P C g x) := by
  letI : Nonempty (RestrictedTensorSimple.Level (bad A P C)) := ⟨⟨bad A P C, le_rfl⟩⟩
  induction x using Module.DirectLimit.induction_on with
  | ih s x =>
    change rawCoreFiber A P C (u*g) (RestrictedTensorSimple.stageInclusion _ _ _ s x) = _
    induction x using PiTensorProduct.induction_on with
    | smul_tprod c x =>
      simp only [map_smul]
      rw [pure_rawCoreFiber_torus A P C s x u g t a d b e ht hp he]
      exact smul_comm _ _ _
    | add x y hx hy => simp only [map_add, hx, hy, smul_add]

private theorem rational_contraction_torus (r : KPGlobalCenterRationalCharacter.R F ζ hζ)
    (f : ProductUnitary F ζ hζ P) :
    rationalEvaluation A
      (PrincipalOfKP.ResidueCoreBridge.CanonicalBinding.productUnitaryToRational F ζ hζ P
        ((KPGlobalTorusFunctionData.deltaHalf F ζ hζ r.val *
          ((KPGlobalCenterRationalCharacter.nu F ζ hζ r.val : ℝ≥0) : ℂ)) •
          rightAction F ζ hζ (productModel F ζ hζ P) r.val f)) =
      KPGlobalExceptionalParameter.realLogPower
        (((KPGlobalTorusFunctionData.delta F ζ hζ r.val : NNReal) : ℝ)) (1/2 : ℂ) *
      (KPGlobalCenterRationalCharacter.lambdaR F ζ hζ r : ℂ) *
      rationalEvaluation A
        (PrincipalOfKP.ResidueCoreBridge.CanonicalBinding.productUnitaryToRational F ζ hζ P f) := by
  rw [map_smul, map_smul]
  change (KPGlobalTorusFunctionData.deltaHalf F ζ hζ r.val *
      ((KPGlobalCenterRationalCharacter.nu F ζ hζ r.val : ℝ≥0) : ℂ)) *
      ((untwistRational F ζ hζ).symm (unitaryPeriodization F ζ hζ P
        (rightAction F ζ hζ (productModel F ζ hζ P) r.val f))).val.val 1 =
    KPGlobalExceptionalParameter.realLogPower
      (((KPGlobalTorusFunctionData.delta F ζ hζ r.val : NNReal) : ℝ)) (1/2 : ℂ) *
      (KPGlobalCenterRationalCharacter.lambdaR F ζ hζ r : ℂ) *
      ((untwistRational F ζ hζ).symm (unitaryPeriodization F ζ hζ P f)).val.val 1
  rw [unitaryPeriodization_intertwines, retwistRational_formula, rightAction_formula,
    one_mul, retwistRational_formula]
  have hc := (unitaryPeriodization F ζ hζ P f).val.property r 1
  change _ = (rationalUnitCharacter F ζ hζ r : ℂ) * _ at hc
  rw [mul_one] at hc
  have hpos := KPGlobalCenterRationalCharacter.nu_positive F ζ hζ r.val
  have hn : ((KPGlobalCenterRationalCharacter.nu F ζ hζ r.val : ℝ≥0) : ℂ) ≠ 0 := by
    exact_mod_cast hpos.ne'
  have hchar : (rationalUnitCharacter F ζ hζ r : ℂ) =
      (KPGlobalCenterRationalCharacter.lambdaR F ζ hζ r : ℂ) /
        ((KPGlobalCenterRationalCharacter.nu F ζ hζ r.val : ℝ≥0) : ℂ) := by
    change ((rationalUnitValue F ζ hζ r : ℂˣ) : ℂ) = _
    simp [rationalUnitValue, Units.val_div_eq_div_val, KPGlobalCenterRationalCharacter.positiveComplex]
  have hd : KPGlobalTorusFunctionData.deltaHalf F ζ hζ r.val =
      KPGlobalExceptionalParameter.realLogPower
        (((KPGlobalTorusFunctionData.delta F ζ hζ r.val : NNReal) : ℝ)) (1/2 : ℂ) := by
    unfold KPGlobalTorusFunctionData.deltaHalf KPGlobalExceptionalParameter.realLogPower
    have hδ : 0 < (((KPGlobalTorusFunctionData.delta F ζ hζ r.val : NNReal) : ℝ)) := by
      exact_mod_cast (pos_iff_ne_zero.mpr (Units.ne_zero _))
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hδ, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [hc, hchar, hd]
  simp only [map_one, Units.val_one, NNReal.coe_one, Complex.ofReal_one, smul_eq_mul,
    Submodule.coe_smul_of_tower, Pi.smul_apply]
  field_simp

theorem quotientCoreEvaluator_rational_torus
    (x : RestrictedTensorSimple.Core (Plus A P C) (plusReference A P C) (bad A P C))
    (r : KPGlobalCenterRationalCharacter.R F ζ hζ) (g : G F ζ hζ) :
    quotientCoreEvaluator A P C x (r.val.val*g) =
      KPGlobalExceptionalParameter.realLogPower
        (((KPGlobalTorusFunctionData.delta F ζ hζ r.val : NNReal) : ℝ)) (1/2 : ℂ) *
      (KPGlobalCenterRationalCharacter.lambdaR F ζ hζ r : ℂ) * quotientCoreEvaluator A P C x g := by
  obtain ⟨u,t,a,d,ht,hp,he⟩ := EisensteinReferenceSections.TorusNorms.raw_lifts F ζ hζ r.val
  induction g using QuotientGroup.induction_on with
  | H g =>
    induction g using QuotientGroup.induction_on with
    | H g =>
      change quotientCoreValue A P C x (r.val.val * scalarQuotient F ζ hζ (amalgamation F ζ hζ g)) = _
      rw [← he, ← map_mul, ← map_mul, quotientCoreValue_raw]
      change rawCoreValue A P C (u*g) x = _ * _ * rawCoreValue A P C g x
      rw [rawCoreValue_fiber, rawCoreValue_fiber,
        rawCoreFiber_torus A P C x u g t a d (fun _ => 0) r.val ht hp he]
      exact rational_contraction_torus A P r _

theorem quotientCoreEvaluator_induced
    (x : RestrictedTensorSimple.Core (Plus A P C) (plusReference A P C) (bad A P C)) :
    KPLiteralRaw.Induced F ζ hζ 0 (quotientCoreEvaluator A P C x) := by
  refine ⟨quotientCoreEvaluator_smooth A P C x, ?_⟩
  intro r y g
  rw [mul_assoc, quotientCoreEvaluator_rational_torus, quotientCoreEvaluator_upper]
  simp
end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end
